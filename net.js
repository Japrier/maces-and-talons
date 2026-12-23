/*
 * Maces and Talons: online play (host-authoritative, one reliable connection).
 *
 * Loads in a <script> tag as `Net` and in Node with require(). Needs the rules engine passed in,
 * so it never touches the DOM. UI code talks to createHost() / createGuest() only.
 *
 * TRANSPORT (anything with this shape works; PeerJS and an in-memory loopback are provided)
 *   transport.listen(code, onConnection) -> Promise<{ close() }>   host claims a room code;
 *                                           rejects { collision: true } if the code is taken
 *   transport.connect(code)              -> Promise<Connection>    guest dials; rejects { unreachable: true }
 *   Connection: send(msg) · onMessage(fn) · onClose(fn) · close() · isOpen()
 *   Messages are plain JSON objects.
 *
 * PROTOCOL v1 (field `type`)
 *   hello   both          { v, name }                    version check, display name
 *   start   host -> guest { state, yourSide }            new game, or the current game after a reconnect
 *   intent  guest -> host { id, action }                 the host validates with opts.side from the connection
 *   state   host -> guest { rev, state, lastAction, ack?, resync?, yourSide? }
 *   reject  host -> guest { id, reason }
 *   resync  guest -> host {}                             host answers with a state message
 *   resign  guest -> host {}                             same as intent { action: { kind: 'resign' } }
 *   ping    either way {}                                heartbeat; a link silent for 15 s is closed
 */
(function (root, factory) {
  const api = factory();
  if (typeof module === 'object' && module.exports) module.exports = api;
  else root.Net = api;
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  // ======================================================================== CONFIG
  // ICE servers used by PeerJS. Google's public STUN works for most home networks. Strict
  // networks (corporate Wi-Fi, some mobile carriers) need a TURN relay as well: sign up for a
  // free TURN account (for example Open Relay at metered.ca, or Xirsys) and paste the URL,
  // username and credential it gives you into the commented line below.
  const ICE_SERVERS = [
    { urls: 'stun:stun.l.google.com:19302' },
    { urls: 'stun:stun1.l.google.com:19302' },
    // { urls: 'turn:YOUR-TURN-HOST:3478', username: 'YOUR-USERNAME', credential: 'YOUR-CREDENTIAL' },
  ];
  // PeerJS broker. Empty = the free public broker at 0.peerjs.com. To self-host, run `peerjs`
  // and set { host: 'your.host', port: 443, path: '/', secure: true }.
  const PEER_SERVER = {};
  // ===================================================================================

  const PROTOCOL_VERSION = 1;
  const CODE_ALPHABET = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789';   // no I, L, O, 0, 1
  const CODE_LENGTH = 6;
  const ID_PREFIX = 'mat-';
  const HOST_KEY = 'mat.host';

  const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
  const isSide = (s) => s === 'vikings' || s === 'marauders';
  const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));
  const cleanName = (n) => String(n == null ? '' : n).replace(/[\u0000-\u001f<>]/g, '').trim().slice(0, 24) || 'Player';
  const cloneJson = (v) => JSON.parse(JSON.stringify(v));

  function generateCode(random) {
    const limit = 256 - (256 % CODE_ALPHABET.length);
    let out = '';
    while (out.length < CODE_LENGTH) {
      let byte;
      if (random) byte = Math.floor(random() * 256);
      else if (typeof crypto !== 'undefined' && crypto.getRandomValues) byte = crypto.getRandomValues(new Uint8Array(1))[0];
      else byte = Math.floor(Math.random() * 256);
      if (byte < limit) out += CODE_ALPHABET[byte % CODE_ALPHABET.length];
    }
    return out;
  }

  /** Cleans what a person typed or pasted; returns a valid code or null. */
  function normalizeCode(text) {
    const code = String(text || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
    return code.length === CODE_LENGTH && [...code].every((c) => CODE_ALPHABET.includes(c)) ? code : null;
  }

  // ===================================================================== TRANSPORTS

  function wrapDataConnection(conn, ownedPeer) {
    let onMsg = () => {};
    let onClose = () => {};
    let closed = false;
    const shut = () => {
      if (closed) return;
      closed = true;
      if (ownedPeer) setTimeout(() => { try { ownedPeer.destroy(); } catch (e) { /* already gone */ } }, 50);
      onClose();
    };
    conn.on('data', (data) => onMsg(data));
    conn.on('close', shut);
    conn.on('error', shut);
    return {
      send(msg) { if (conn.open) conn.send(msg); },
      onMessage(fn) { onMsg = fn; },
      onClose(fn) { onClose = fn; },
      close() { try { conn.close(); } catch (e) { /* ignore */ } shut(); },
      isOpen() { return conn.open && !closed; },
    };
  }

  /** PeerJS transport. `PeerLib` is the global `Peer` constructor from peerjs.min.js. */
  function createPeerTransport(PeerLib, options = {}) {
    const peerOptions = {
      ...PEER_SERVER, ...(options.server || {}),
      config: { iceServers: options.iceServers || ICE_SERVERS },
      debug: options.debug == null ? 1 : options.debug,
    };
    return {
      listen(code, onConnection) {
        return new Promise((resolve, reject) => {
          const peer = new PeerLib(ID_PREFIX + code, peerOptions);
          let settled = false;
          peer.on('open', () => { settled = true; resolve({ close() { peer.destroy(); } }); });
          peer.on('error', (err) => {
            if (settled) return;
            settled = true;
            try { peer.destroy(); } catch (e) { /* ignore */ }
            reject(err && err.type === 'unavailable-id' ? { collision: true } : { error: err && err.type, message: String(err) });
          });
          peer.on('connection', (conn) => onConnection(wrapDataConnection(conn)));
          peer.on('disconnected', () => { if (!peer.destroyed) peer.reconnect(); });
        });
      },
      connect(code) {
        return new Promise((resolve, reject) => {
          const peer = new PeerLib(peerOptions);
          let done = false;
          const fail = (e) => {
            if (done) return;
            done = true;
            try { peer.destroy(); } catch (err) { /* ignore */ }
            reject(e);
          };
          const timer = setTimeout(() => fail({ timeout: true }), options.connectTimeoutMs || 15000);
          peer.on('error', (err) => fail({ unreachable: !!err && err.type === 'peer-unavailable', error: err && err.type, message: String(err) }));
          peer.on('open', () => {
            const conn = peer.connect(ID_PREFIX + code, { reliable: true, serialization: 'json' });
            conn.on('open', () => { if (done) return; done = true; clearTimeout(timer); resolve(wrapDataConnection(conn, peer)); });
            conn.on('error', fail);
            conn.on('close', () => fail({ error: 'closed' }));
          });
        });
      },
    };
  }

  /** Heartbeat: a link that has been silent for deadMs is closed so both sides notice a vanished peer. */
  function keepAlive(conn, options) {
    const pingMs = (options && options.pingMs) || 4000;
    const deadMs = (options && options.deadMs) || 15000;
    let last = Date.now();
    const timer = setInterval(() => {
      if (!conn.isOpen()) { clearInterval(timer); return; }
      if (Date.now() - last > deadMs) { clearInterval(timer); conn.close(); return; }
      conn.send({ type: 'ping' });
    }, pingMs);
    if (timer && timer.unref) timer.unref();
    return () => { last = Date.now(); };
  }

  /**
   * In-memory transport for tests. Messages are JSON-cloned and delivered asynchronously.
   * Fault injection on a Connection: dropNext(type), dropIf(fn), sever().
   */
  function createLoopbackHub(opts = {}) {
    const delay = opts.delay || 0;
    const rooms = new Map();

    function makeEnd() {
      const end = {
        open: true, peer: null, dropper: null, sent: [],
        handlers: { msg: () => {}, close: () => {} },
        send(msg) {
          if (!end.open) return;
          const copy = cloneJson(msg);
          end.sent.push(copy);
          if (end.dropper && end.dropper(copy)) return;
          const target = end.peer;
          setTimeout(() => { if (target.open) target.handlers.msg(cloneJson(copy)); }, delay);
        },
        onMessage(fn) { end.handlers.msg = fn; },
        onClose(fn) { end.handlers.close = fn; },
        isOpen() { return end.open; },
        close() {
          if (!end.open) return;
          end.open = false;
          const target = end.peer;
          setTimeout(() => { end.handlers.close(); }, 0);   // like PeerJS: both ends get 'close'
          setTimeout(() => { if (target.open) { target.open = false; target.handlers.close(); } }, delay);
        },
        sever() { end.close(); },
        dropIf(fn) { end.dropper = fn; },
        dropNext(type) {
          end.dropper = (m) => { if (m.type === type) { end.dropper = null; return true; } return false; };
        },
      };
      return end;
    }

    return {
      rooms,
      transport: {
        listen(code, onConnection) {
          if (rooms.has(code)) return Promise.reject({ collision: true });
          rooms.set(code, { onConnection });
          return Promise.resolve({ close() { rooms.delete(code); } });
        },
        connect(code) {
          const room = rooms.get(code);
          if (!room) return Promise.reject({ unreachable: true });
          const guestEnd = makeEnd(); const hostEnd = makeEnd();
          guestEnd.peer = hostEnd; hostEnd.peer = guestEnd;
          setTimeout(() => room.onConnection(hostEnd), delay);
          return Promise.resolve(guestEnd);
        },
      },
    };
  }

  // ========================================================================== HOST

  /** Saved host game, if any (and not finished). */
  function loadSavedHost(storage) {
    try {
      const saved = JSON.parse(storage.getItem(HOST_KEY));
      if (saved && saved.v === PROTOCOL_VERSION && normalizeCode(saved.code) && isSide(saved.hostSide) &&
          isObj(saved.state) && saved.state.phase !== 'over') return saved;
    } catch (e) { /* corrupt entry */ }
    return null;
  }
  function clearSavedHost(storage) { try { storage.removeItem(HOST_KEY); } catch (e) { /* ignore */ } }

  /**
   * options: { transport, engine, name, storage?, onState, onStatus, hostSide?, resume?, random?,
   *            resumeTries?, resumeRetryMs? }
   * onState({ state, lastAction, kind: 'start' | 'update', resumed? })
   * onStatus({ role:'host', code, started, connected, peerName, hostSide, mySide, error })
   */
  function createHost(options) {
    const E = options.engine;
    const storage = options.storage || null;
    const S = {
      code: null, name: cleanName(options.name), guestName: null,
      hostSide: isSide(options.hostSide) ? options.hostSide : 'vikings',
      state: null, conn: null, listener: null, connected: false, closed: false, error: null,
    };
    if (options.resume) {
      S.code = options.resume.code; S.hostSide = options.resume.hostSide;
      S.state = options.resume.state; S.guestName = options.resume.guestName || null;
    }
    const guestSide = () => E.opponent(S.hostSide);

    function status() {
      return {
        role: 'host', code: S.code, started: !!S.state, connected: S.connected, peerName: S.guestName,
        hostSide: S.hostSide, mySide: S.hostSide, error: S.error,
      };
    }
    const emitStatus = () => { if (!S.closed && options.onStatus) options.onStatus(status()); };
    const send = (msg) => { if (S.conn && S.conn.isOpen()) S.conn.send(msg); };

    function save() {
      if (!storage || !S.state) return;
      try {
        storage.setItem(HOST_KEY, JSON.stringify({
          v: PROTOCOL_VERSION, code: S.code, hostSide: S.hostSide, name: S.name, guestName: S.guestName, state: S.state,
        }));
      } catch (e) { /* storage full or blocked: the game still works */ }
    }

    function commit(state, action, ack) {
      S.state = state;
      save();
      if (options.onState) options.onState({ state, lastAction: action, kind: 'update' });
      send({ type: 'state', rev: state.rev, state, lastAction: action, ack: ack === undefined ? null : ack });
    }

    function handleIntent(msg) {
      const id = typeof msg.id === 'number' || typeof msg.id === 'string' ? msg.id : null;
      const refuse = (reason) => send({ type: 'reject', id, reason });
      if (!S.state) { refuse('The game has not started yet.'); return; }
      if (!isObj(msg.action)) { refuse('Malformed action.'); return; }
      // The side comes from the connection, never from the message.
      const res = E.applyMove(S.state, msg.action, { side: guestSide() });
      if (res.error) { refuse(res.error); return; }
      commit(res.state, msg.action, id);
    }

    function sendStart() { send({ type: 'start', state: S.state, yourSide: guestSide() }); }

    function onMessage(conn, msg) {
      if (S.conn !== conn || !isObj(msg) || typeof msg.type !== 'string') return;
      if (msg.type === 'hello') {
        if (msg.v !== PROTOCOL_VERSION) {
          conn.send({ type: 'reject', id: null, reason: `Version mismatch: host runs protocol ${PROTOCOL_VERSION}, you run ${msg.v}. Reload both pages.` });
          S.error = `The opponent runs a different version (protocol ${msg.v}). Reload both pages.`;
          S.conn = null; S.connected = false; conn.close(); emitStatus();
          return;
        }
        S.guestName = cleanName(msg.name);
        S.connected = true; S.error = null;
        conn.send({ type: 'hello', v: PROTOCOL_VERSION, name: S.name });
        if (S.state) sendStart();
        save();
        emitStatus();
        return;
      }
      if (!S.connected) return;           // nothing else before a valid hello
      if (msg.type === 'intent') handleIntent(msg);
      else if (msg.type === 'resign') handleIntent({ id: null, action: { kind: 'resign' } });
      else if (msg.type === 'resync' && S.state) {
        send({ type: 'state', rev: S.state.rev, state: S.state, lastAction: null, resync: true, yourSide: guestSide() });
      }
    }

    function onConnection(conn) {
      if (S.closed) { conn.close(); return; }
      if (S.conn && S.conn !== conn) { const old = S.conn; S.conn = null; old.close(); }   // a refreshed guest replaces its old link
      S.conn = conn; S.connected = false;
      const seen = keepAlive(conn, options);
      conn.onMessage((msg) => { seen(); onMessage(conn, msg); });
      conn.onClose(() => {
        if (S.conn !== conn) return;
        S.conn = null; S.connected = false;
        emitStatus();
      });
    }

    const api = {
      /** Claim a room code (or the saved one when resuming). Resolves with the code. */
      async open() {
        const resuming = !!options.resume;
        const tries = resuming ? (options.resumeTries || 20) : 12;
        for (let i = 0; i < tries && !S.closed; i++) {
          const code = resuming ? S.code : generateCode(options.random);
          try {
            S.listener = await options.transport.listen(code, onConnection);
            S.code = code;
            if (S.closed) { S.listener.close(); throw new Error('closed'); }
            emitStatus();
            if (resuming && options.onState) options.onState({ state: S.state, lastAction: null, kind: 'start', resumed: true });
            return code;
          } catch (e) {
            if (e && e.collision) { if (resuming) await sleep(options.resumeRetryMs == null ? 1500 : options.resumeRetryMs); continue; }
            throw e;
          }
        }
        throw new Error(resuming ? 'The saved room code is still in use. Try again in a minute.' : 'Could not reserve a room code.');
      },
      setHostSide(side) {
        if (S.state || !isSide(side)) return false;
        S.hostSide = side; emitStatus(); return true;
      },
      start() {
        if (S.state) return { error: 'The game has already started.' };
        if (!S.connected) return { error: 'No opponent is connected.' };
        S.state = E.createGame();
        save();
        sendStart();
        if (options.onState) options.onState({ state: S.state, lastAction: null, kind: 'start' });
        emitStatus();
        return { ok: true };
      },
      /** The host's own action. Returns { ok } or { error }. */
      submit(action) {
        if (!S.state) return { error: 'The game has not started yet.' };
        const res = E.applyMove(S.state, action, { side: S.hostSide });
        if (res.error) return { error: res.error };
        commit(res.state, action, undefined);
        return { ok: true };
      },
      resign() { return api.submit({ kind: 'resign' }); },
      leave(opts = {}) {
        S.closed = true;
        if (S.conn) { const c = S.conn; S.conn = null; c.close(); }
        if (S.listener) S.listener.close();
        if (storage && !opts.keepSave) clearSavedHost(storage);
      },
      get state() { return S.state; },
      get mySide() { return S.hostSide; },
      get code() { return S.code; },
      get connected() { return S.connected; },
      get peerName() { return S.guestName; },
      get name() { return S.name; },
      get conn() { return S.conn; },
      get pending() { return false; },
      status,
    };
    return api;
  }

  // ======================================================================== GUEST

  /**
   * options: { transport, engine, name, code, onState, onStatus, onReject, retryMs?, pendingTimeoutMs? }
   * The guest never applies an action itself: it sends an intent and waits for the host's state.
   */
  function createGuest(options) {
    const S = {
      code: options.code, name: cleanName(options.name), hostName: null, state: null, mySide: null,
      conn: null, connected: false, pending: null, nextId: 1, closed: false, error: null, retryTimer: null,
      attempts: 0,
    };
    const retryMs = options.retryMs == null ? 2000 : options.retryMs;
    const pendingTimeoutMs = options.pendingTimeoutMs == null ? 5000 : options.pendingTimeoutMs;
    let firstConnect = null;

    function status() {
      return {
        role: 'guest', code: S.code, started: !!S.state, connected: S.connected, peerName: S.hostName,
        mySide: S.mySide, pending: !!S.pending, error: S.error, attempts: S.attempts,
      };
    }
    const emitStatus = () => { if (!S.closed && options.onStatus) options.onStatus(status()); };
    const send = (msg) => { if (S.conn && S.conn.isOpen()) S.conn.send(msg); };

    function clearPending() {
      if (!S.pending) return;
      clearTimeout(S.pending.timer);
      S.pending = null;
    }

    function fatal(message) {
      S.error = message; S.closed = true;
      clearPending();
      if (S.conn) { const c = S.conn; S.conn = null; c.close(); }
      S.connected = false;
      if (options.onStatus) options.onStatus(status());
      if (firstConnect) firstConnect.reject(new Error(message));
    }

    function onMessage(conn, msg) {
      if (S.conn !== conn || !isObj(msg) || typeof msg.type !== 'string') return;
      switch (msg.type) {
        case 'hello':
          if (msg.v !== PROTOCOL_VERSION) {
            fatal(`Version mismatch: the host runs protocol ${msg.v}, you run ${PROTOCOL_VERSION}. Reload both pages.`);
            return;
          }
          S.hostName = cleanName(msg.name); S.connected = true; S.error = null;
          emitStatus();
          if (firstConnect) { firstConnect.resolve(); firstConnect = null; }
          if (S.state) api.resync();       // reconnecting into a game we already know
          break;
        case 'start':
          if (!isObj(msg.state) || !isSide(msg.yourSide)) return;
          S.state = msg.state; S.mySide = msg.yourSide;
          clearPending();
          emitStatus();
          if (options.onState) options.onState({ state: S.state, lastAction: null, kind: 'start' });
          break;
        case 'state': {
          if (!isObj(msg.state) || !Number.isInteger(msg.state.rev)) return;
          if (msg.resync || (S.pending && msg.ack === S.pending.id)) clearPending();
          if (!S.mySide) { if (isSide(msg.yourSide)) S.mySide = msg.yourSide; else return; }
          if (S.state && msg.state.rev <= S.state.rev) { emitStatus(); return; }   // not newer: ignore
          S.state = msg.state;
          emitStatus();
          if (options.onState) options.onState({ state: S.state, lastAction: msg.lastAction || null, kind: msg.resync ? 'resync' : 'update' });
          break;
        }
        case 'reject':
          if (!S.connected) { fatal(typeof msg.reason === 'string' ? msg.reason : 'The host refused the connection.'); return; }
          if (msg.id == null || (S.pending && S.pending.id === msg.id)) clearPending();
          emitStatus();
          if (options.onReject) options.onReject(typeof msg.reason === 'string' ? msg.reason : 'Rejected by the host.');
          break;
        default:
      }
    }

    function scheduleRetry() {
      if (S.closed) return;
      clearTimeout(S.retryTimer);
      S.retryTimer = setTimeout(attempt, retryMs);
    }

    function attempt() {
      if (S.closed) return;
      S.attempts += 1;
      options.transport.connect(S.code).then((conn) => {
        if (S.closed) { conn.close(); return; }
        S.conn = conn; S.error = null;
        const seen = keepAlive(conn, options);
        conn.onMessage((msg) => { seen(); onMessage(conn, msg); });
        conn.onClose(() => {
          if (S.conn !== conn) return;
          S.conn = null; S.connected = false;
          clearPending();
          emitStatus();
          scheduleRetry();
        });
        conn.send({ type: 'hello', v: PROTOCOL_VERSION, name: S.name });
      }).catch((e) => {
        if (S.closed) return;
        S.error = e && e.unreachable ? 'No game found with that code yet. Retrying…' : 'Could not reach the host. Retrying…';
        emitStatus();
        scheduleRetry();
      });
    }

    const api = {
      /** Start connecting (and keep retrying). Resolves after the first hello from the host. */
      join() {
        const promise = new Promise((resolve, reject) => { firstConnect = { resolve, reject }; });
        promise.catch(() => {});
        attempt();
        return promise;
      },
      submit(action) {
        if (!S.connected || !S.state) return { error: 'Not connected to the host.' };
        if (S.pending) return { error: 'Waiting for the host to answer the last move.' };
        const id = S.nextId++;
        const timer = setTimeout(() => {
          if (S.pending && S.pending.id === id) api.resync();   // no answer: ask for the current state
        }, pendingTimeoutMs);
        S.pending = { id, timer };
        send({ type: 'intent', id, action });
        emitStatus();
        return { ok: true, id };
      },
      resign() { return api.submit({ kind: 'resign' }); },
      resync() { send({ type: 'resync' }); },
      leave() {
        S.closed = true;
        clearTimeout(S.retryTimer); clearPending();
        if (S.conn) { const c = S.conn; S.conn = null; c.close(); }
        S.connected = false;
      },
      get state() { return S.state; },
      get mySide() { return S.mySide; },
      get code() { return S.code; },
      get connected() { return S.connected; },
      get peerName() { return S.hostName; },
      get name() { return S.name; },
      get conn() { return S.conn; },
      get pending() { return !!S.pending; },
      status,
    };
    return api;
  }

  return Object.freeze({
    PROTOCOL_VERSION, ICE_SERVERS, PEER_SERVER, CODE_ALPHABET, CODE_LENGTH, HOST_KEY,
    generateCode, normalizeCode, cleanName,
    createPeerTransport, createLoopbackHub, createHost, createGuest, loadSavedHost, clearSavedHost,
  });
});
