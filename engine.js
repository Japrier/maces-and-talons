/*
 * Maces and Talons: rules engine.
 *
 * Pure functions over a plain JSON state. No DOM, network, timers or randomness.
 * Loads in a <script> tag or importScripts() as `Engine`, and in Node with require().
 *
 * Coordinates are [col, row], zero-based: A1 = [0,0], M13 = [12,12].
 * terrain is indexed terrain[row][col] and holds 'L' or 'W'.
 *
 * STATE
 *   {
 *     rev, turnNo,                       rev +1 per action; turnNo +1 per turn passed
 *     phase: 'setup' | 'play' | 'over',
 *     turn: 'vikings' | 'marauders',
 *     winner: null | side,
 *     winReason: null | 'mace' | 'shipClock' | 'noMoves' | 'resign',
 *     pendingSecond: null | 'n_accomplice',   set between a reveal and the Accomplice move
 *     traitorUsed: boolean,
 *     options: { traitor: 'A7' | 'M7', maceCanCaptureOnKingship: boolean },
 *     terrain: [13][13] of 'L' | 'W',
 *     pieces: { id: { type, owner, pos:[c,r], mace:boolean, ship:null|shipId } },
 *         type  'hunter'|'chief'|'dragon'|'traitor'|'accomplice'
 *         owner 'vikings'|'marauders'|'neutral'
 *         ids   v_h1..v_h8, v_chief, m_h1..m_h8, m_chief, n_dragon, n_traitor, n_accomplice
 *     ships: { v_long, v_king, m_long, m_king:
 *         { type:'longship'|'kingship', owner, cells:[[c,r]...], slots:[pieceId|null...] } },
 *     maces: [ { pos:[c,r], ship:null|shipId } ],   dropped Maces only
 *     clock: { vikings:{shipTurns, cooldown}, marauders:{shipTurns, cooldown} },
 *     history: [ { rev, turn, side, action, captured:[id], converted:[id], suicide:[id], pickup, note } ]
 *   }
 *
 * ACTIONS
 *   { kind:'place',  shipId, cells }     setup only; order v_long, v_king, m_long, m_king
 *   { kind:'move',   pieceId, to }
 *   { kind:'ship',   shipId, cells }     cells[0] = front, cells[1] = back
 *   { kind:'drop',   pieceId }
 *   { kind:'reveal', targetId }          Traitor replaces an enemy Hunter; a Mace it
 *                                        carried drops on that square, Traitor does not take it
 *   { kind:'resign' }                    resigning side loses at once; legal in any phase
 *                                        but 'over', and out of turn when opts.side is given
 *
 * FUNCTIONS
 *   createGame({ terrain?, traitor? }) -> state   (terrain defaults to Engine.DEFAULT_MAP)
 *   legalMoves(state, pieceId)           -> [[c,r], ...]   side to move only; a Mace carrier's
 *                                        list includes the enemy Chief's square (a capture = win)
 *   pieceDestinations(state, pieceId)    -> [[c,r], ...]   ignores turn (AI evaluation)
 *   legalShipPlacements(state, shipId)   -> [cells, ...]
 *   legalActions(state)                  -> [action, ...]  never includes resign
 *   applyMove(state, action, opts?)      -> { state } | { error }
 *       opts.side    must equal state.turn, except for resign where it names the resigner
 *       opts.record  false skips the history entry (AI search)
 *   stateAt(state, rev)                  -> earlier state, replayed from history
 *   controls(state, side, shipId) -> boolean      canDrop(state, pieceId) -> boolean
 *   canReveal(state) -> boolean                   nextSetupShip(state) -> shipId | null
 *   occupancy(state) -> { piece[169], ship[169], mace[169] }   index = row*13 + col
 *   parseTerrain(rows) -> [13][13]   square('G7') -> [6,6]   squareName([6,6]) -> 'G7'
 *   opponent(side) -> side           isHunterLike(piece) -> boolean
 */
(function (root, factory) {
  const api = factory();
  if (typeof module === 'object' && module.exports) module.exports = api;
  else root.Engine = api;
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  // ---------------------------------------------------------------- constants

  const SIZE = 13;
  const VIKINGS = 'vikings';
  const MARAUDERS = 'marauders';
  const NEUTRAL = 'neutral';
  const SHIP_LIMIT = 3;       // the Chief dies when shipTurns reaches this
  const SHIP_COOLDOWN = 1;    // owner turns without boarding after disembarking (disembark on turn N: no boarding on N+1, boarding again on N+2)
  const CHIEF_ID = Object.freeze({ vikings: 'v_chief', marauders: 'm_chief' });
  const SETUP_ORDER = Object.freeze(['v_long', 'v_king', 'm_long', 'm_king']);
  const ORTHOGONAL = [[0, -1], [1, 0], [0, 1], [-1, 0]];
  const ALL_DIRECTIONS = ORTHOGONAL.concat([[1, -1], [1, 1], [-1, 1], [-1, -1]]);

  // Row 1 = Marauders' back rank (top), row 13 = Vikings' (bottom). Rotation-symmetric.
  const DEFAULT_MAP = Object.freeze([
    'WWLLLLLLLLLWW', //  1
    'WWLLLLLLLLLWW', //  2
    'WWLLLLLLWLLWW', //  3
    'WWWLLLLWWWWWW', //  4
    'LWWWWWWWWWWWL', //  5
    'LLWLLLLLLLWLL', //  6
    'LLWLLLLLLLWLL', //  7
    'LLWLLLLLLLWLL', //  8
    'LWWWWWWWWWWWL', //  9
    'WWWWWWLLLLWWW', // 10
    'WWLLWLLLLLLWW', // 11
    'WWLLLLLLLLLWW', // 12
    'WWLLLLLLLLLWW', // 13
  ]);

  // ------------------------------------------------------------------ helpers

  const index = (col, row) => row * SIZE + col;
  const onBoard = (col, row) => col >= 0 && col < SIZE && row >= 0 && row < SIZE;
  const samePos = (a, b) => a[0] === b[0] && a[1] === b[1];
  const opponent = (side) => (side === VIKINGS ? MARAUDERS : VIKINGS);
  const has = (obj, key) =>
    typeof key === 'string' && Object.prototype.hasOwnProperty.call(obj, key);
  const isPos = (p) =>
    Array.isArray(p) && p.length === 2 &&
    Number.isInteger(p[0]) && Number.isInteger(p[1]) && onBoard(p[0], p[1]);
  const isHunterLike = (piece) =>
    piece.owner !== NEUTRAL &&
    (piece.type === 'hunter' || piece.type === 'traitor' || piece.type === 'accomplice');

  /** 'G7' -> [6, 6] */
  function square(name) {
    const match = /^([A-M])(1[0-3]|[1-9])$/.exec(String(name).toUpperCase());
    if (!match) throw new Error(`Bad square name: ${name}`);
    return [match[1].charCodeAt(0) - 65, Number(match[2]) - 1];
  }

  /** [6, 6] -> 'G7' */
  function squareName(pos) {
    return String.fromCharCode(65 + pos[0]) + (pos[1] + 1);
  }

  /** Accepts 13 strings or 13 arrays of 'L'/'W' and returns a 13x13 array. */
  function parseTerrain(source) {
    if (!Array.isArray(source) || source.length !== SIZE) {
      throw new Error(`Terrain needs ${SIZE} rows`);
    }
    return source.map((line, row) => {
      const cells = Array.from(line);
      if (cells.length !== SIZE || cells.some((c) => c !== 'L' && c !== 'W')) {
        throw new Error(`Terrain row ${row + 1} must be ${SIZE} cells of L or W`);
      }
      return cells;
    });
  }

  // -------------------------------------------------------------------- setup

  /**
   * options.terrain            13 rows (strings or arrays); defaults to DEFAULT_MAP
   * options.traitor            'A7' (default) or 'M7'; the Accomplice takes the other
   * options.maceCanCaptureOnKingship   default false: Hunters never enter kingships, so a Chief aboard one is safe from the Mace
     */
  function createGame(options = {}) {
    const terrain = parseTerrain(options.terrain || DEFAULT_MAP);
    const traitorAt = String(options.traitor || 'A7').toUpperCase();
    if (traitorAt !== 'A7' && traitorAt !== 'M7') {
      throw new Error("options.traitor must be 'A7' or 'M7'");
    }

    const pieces = {};
    const add = (id, type, owner, name) => {
      const pos = square(name);
      if (terrain[pos[1]][pos[0]] !== 'L') {
        throw new Error(`Start square ${name} (${id}) must be land`);
      }
      pieces[id] = { type, owner, pos, mace: false, ship: null };
    };

    for (const [prefix, owner, rank] of [['v', VIKINGS, 13], ['m', MARAUDERS, 1]]) {
      Array.from('CDEFHIJK').forEach((col, i) =>
        add(`${prefix}_h${i + 1}`, 'hunter', owner, col + rank));
      add(`${prefix}_chief`, 'chief', owner, 'G' + rank);
    }
    add('n_dragon', 'dragon', NEUTRAL, 'G7');
    add('n_traitor', 'traitor', NEUTRAL, traitorAt);
    add('n_accomplice', 'accomplice', NEUTRAL, traitorAt === 'A7' ? 'M7' : 'A7');

    const maces = ['G2', 'G12'].map((name) => {
      const pos = square(name);
      if (terrain[pos[1]][pos[0]] !== 'L') throw new Error(`Mace square ${name} must be land`);
      return { pos, ship: null };
    });

    const ship = (type, owner) => ({
      type, owner, cells: [], slots: type === 'longship' ? [null, null] : [null],
    });

    return {
      rev: 0,
      turnNo: 1,
      phase: 'setup',
      turn: VIKINGS,
      winner: null,
      winReason: null,
      pendingSecond: null,
      traitorUsed: false,
      options: {
        traitor: traitorAt,
        maceCanCaptureOnKingship: Boolean(options.maceCanCaptureOnKingship),  // false: a Chief aboard a kingship cannot be hit
      },
      terrain,
      pieces,
      ships: {
        v_long: ship('longship', VIKINGS),
        v_king: ship('kingship', VIKINGS),
        m_long: ship('longship', MARAUDERS),
        m_king: ship('kingship', MARAUDERS),
      },
      maces,
      clock: {
        vikings: { shipTurns: 0, cooldown: 0 },
        marauders: { shipTurns: 0, cooldown: 0 },
      },
      history: [],
    };
  }

  // Terrain and history entries never change, so successive states share them.
  function cloneState(state) {
    const pieces = {};
    for (const id in state.pieces) {
      const p = state.pieces[id];
      pieces[id] = { type: p.type, owner: p.owner, pos: p.pos.slice(), mace: p.mace, ship: p.ship };
    }
    const ships = {};
    for (const id in state.ships) {
      const s = state.ships[id];
      ships[id] = {
        type: s.type, owner: s.owner,
        cells: s.cells.map((c) => c.slice()), slots: s.slots.slice(),
      };
    }
    return {
      ...state,
      options: { ...state.options },
      pieces,
      ships,
      maces: state.maces.map((m) => ({ pos: m.pos.slice(), ship: m.ship })),
      clock: {
        vikings: { ...state.clock.vikings },
        marauders: { ...state.clock.marauders },
      },
      history: state.history.slice(),
    };
  }

  /** Derived index: board square -> piece id, ship id, dropped Mace flag. */
  function occupancy(state) {
    const piece = new Array(SIZE * SIZE).fill(null);
    const ship = new Array(SIZE * SIZE).fill(null);
    const mace = new Array(SIZE * SIZE).fill(false);
    for (const id in state.pieces) {
      const p = state.pieces[id].pos;
      piece[index(p[0], p[1])] = id;
    }
    for (const id in state.ships) {
      for (const c of state.ships[id].cells) ship[index(c[0], c[1])] = id;
    }
    for (const m of state.maces) mace[index(m.pos[0], m.pos[1])] = true;
    return { piece, ship, mace };
  }

  // ----------------------------------------------------------------- movement

  const kingshipCapture = (state, shipId) =>
    state.ships[shipId].type === 'kingship' && Boolean(state.options.maceCanCaptureOnKingship);

  function hunterDestinations(state, occ, piece) {
    const out = [];
    for (const [dc, dr] of ORTHOGONAL) {
      let col = piece.pos[0] + dc;
      let row = piece.pos[1] + dr;
      for (; onBoard(col, row); col += dc, row += dr) {
        const i = index(col, row);
        if (occ.piece[i]) {
          // A Mace carrier may end its slide ON the enemy Chief: that captures it.
          // A Chief aboard a kingship is out of reach unless options.maceCanCaptureOnKingship is set.
          const other = state.pieces[occ.piece[i]];
          if (piece.mace && other.type === 'chief' && other.owner === opponent(piece.owner) &&
              (!occ.ship[i] || kingshipCapture(state, occ.ship[i]))) {
            out.push([col, row]);
          }
          break;
        }
        if (occ.mace[i]) {                 // may end here to pick it up
          if (!piece.mace) out.push([col, row]);
          break;
        }
        if (occ.ship[i]) {                 // longship: stepping stone, not a bridge; kingship: blocked like water
          if (state.ships[occ.ship[i]].type === 'longship') out.push([col, row]);
          break;
        }
        if (state.terrain[row][col] === 'W') break;
        out.push([col, row]);
      }
    }
    return out;
  }

  function chiefDestinations(state, occ, piece) {
    const out = [];
    for (const [dc, dr] of ALL_DIRECTIONS) {
      const col = piece.pos[0] + dc;
      const row = piece.pos[1] + dr;
      if (!onBoard(col, row)) continue;
      const i = index(col, row);
      if (occ.piece[i] || occ.mace[i]) continue;
      const shipId = occ.ship[i];
      if (shipId) {
        if (state.ships[shipId].type === 'kingship' && state.clock[piece.owner].cooldown === 0) {
          out.push([col, row]);
        }
      } else if (state.terrain[row][col] === 'L') {
        out.push([col, row]);
      }
    }
    return out;
  }

  function dragonDestinations(state, occ, piece) {
    const out = [];
    for (const [dc, dr] of ALL_DIRECTIONS) {
      let col = piece.pos[0] + dc;
      let row = piece.pos[1] + dr;
      let crossedWater = false;
      for (; onBoard(col, row); col += dc, row += dr) {
        const i = index(col, row);
        if (occ.piece[i]) break;                       // an occupied ship cell blocks like any piece
        if (occ.ship[i]) {                             // an empty ship cell is an optional stop; flying on counts as crossing water
          out.push([col, row]);
          crossedWater = true;
          continue;
        }
        if (state.terrain[row][col] === 'W') {
          crossedWater = true;
          continue;
        }
        out.push([col, row]);
        if (crossedWater) break;
      }
    }
    return out;
  }

  function destinations(state, occ, pieceId) {
    const piece = state.pieces[pieceId];
    if (piece.owner === NEUTRAL) return [];
    if (piece.type === 'chief') return chiefDestinations(state, occ, piece);
    if (piece.type === 'dragon') return dragonDestinations(state, occ, piece);
    return hunterDestinations(state, occ, piece);
  }

  /** Where a piece could go, ignoring whose turn it is. Useful for AI evaluation. */
  function pieceDestinations(state, pieceId) {
    return has(state.pieces, pieceId) ? destinations(state, occupancy(state), pieceId) : [];
  }

  /** Where the side to move may send this piece right now. */
  function legalMoves(state, pieceId) {
    if (state.phase !== 'play' || !has(state.pieces, pieceId)) return [];
    if (state.pieces[pieceId].owner !== state.turn) return [];
    if (state.pendingSecond && state.pendingSecond !== pieceId) return [];
    return destinations(state, occupancy(state), pieceId);
  }

  // -------------------------------------------------------------------- ships

  /** True if `side` may move this ship (regardless of whose turn it is). */
  function controls(state, side, shipId) {
    if (!has(state.ships, shipId)) return false;
    const ship = state.ships[shipId];
    if (ship.cells.length === 0) return false;
    // Crew only: Hunters on a longship, a Chief on a kingship. A Dragon never counts.
    const aboard = ship.slots.filter((id) => id && state.pieces[id].type !== 'dragon').map((id) => state.pieces[id].owner);
    if (!aboard.includes(side)) return false;
    return ship.owner === side || !aboard.includes(ship.owner);
  }

  function nextSetupShip(state) {
    return SETUP_ORDER.find((id) => state.ships[id].cells.length === 0) || null;
  }

  // Open water, or a square this same ship already covers.
  function freeForShip(state, occ, shipId, col, row) {
    if (!onBoard(col, row) || state.terrain[row][col] !== 'W') return false;
    const there = occ.ship[index(col, row)];
    return there === null || there === shipId;
  }

  // Same squares in the same order would be a pass, so it is not a move.
  const unchanged = (ship, cells) =>
    ship.cells.length === cells.length && cells.every((c, i) => samePos(c, ship.cells[i]));

  function placements(state, occ, shipId) {
    const ship = state.ships[shipId];
    const out = [];
    for (let row = 0; row < SIZE; row++) {
      for (let col = 0; col < SIZE; col++) {
        if (!freeForShip(state, occ, shipId, col, row)) continue;
        if (ship.type === 'kingship') {
          const cells = [[col, row]];
          if (!unchanged(ship, cells)) out.push(cells);
          continue;
        }
        for (const [dc, dr] of ORTHOGONAL) {
          if (!freeForShip(state, occ, shipId, col + dc, row + dr)) continue;
          const cells = [[col, row], [col + dc, row + dr]];
          if (!unchanged(ship, cells)) out.push(cells);
        }
      }
    }
    return out;
  }

  function isPlacement(state, occ, shipId, cells) {
    const ship = state.ships[shipId];
    if (!Array.isArray(cells) || cells.length !== ship.slots.length) return false;
    if (!Array.from(cells).every((c) => isPos(c) && freeForShip(state, occ, shipId, c[0], c[1]))) {
      return false;
    }
    if (cells.length === 2) {
      const gap = Math.abs(cells[0][0] - cells[1][0]) + Math.abs(cells[0][1] - cells[1][1]);
      if (gap !== 1) return false;
    }
    return !unchanged(ship, cells);
  }

  /** Placements available right now for this ship (setup or play). */
  function legalShipPlacements(state, shipId) {
    if (!has(state.ships, shipId)) return [];
    if (state.phase === 'setup') {
      if (nextSetupShip(state) !== shipId) return [];
    } else if (state.phase !== 'play' || state.pendingSecond ||
               !controls(state, state.turn, shipId)) {
      return [];
    }
    return placements(state, occupancy(state), shipId);
  }

  // ---------------------------------------------------------- special actions

  function canDrop(state, pieceId) {
    if (state.phase !== 'play' || state.pendingSecond || !has(state.pieces, pieceId)) return false;
    const piece = state.pieces[pieceId];
    return piece.owner === state.turn && isHunterLike(piece) && piece.mace;
  }

  /** The Reveal preconditions: both neutrals owned by the side to move, unused. */
  function canReveal(state) {
    if (state.phase !== 'play' || state.pendingSecond || state.traitorUsed) return false;
    const { n_traitor: traitor, n_accomplice: accomplice } = state.pieces;
    return Boolean(traitor && accomplice &&
      traitor.owner === state.turn && accomplice.owner === state.turn);
  }

  const isRevealTarget = (state, id) =>
    has(state.pieces, id) && state.pieces[id].type === 'hunter' &&
    state.pieces[id].owner === opponent(state.turn);

  function* actions(state) {
    if (state.phase === 'over') return;
    const occ = occupancy(state);

    if (state.phase === 'setup') {
      const shipId = nextSetupShip(state);
      for (const cells of placements(state, occ, shipId)) {
        yield { kind: 'place', shipId, cells };
      }
      return;
    }

    for (const pieceId in state.pieces) {
      if (state.pieces[pieceId].owner !== state.turn) continue;
      if (state.pendingSecond && state.pendingSecond !== pieceId) continue;
      for (const to of destinations(state, occ, pieceId)) {
        yield { kind: 'move', pieceId, to };
      }
    }
    if (state.pendingSecond) return;

    for (const shipId in state.ships) {
      if (!controls(state, state.turn, shipId)) continue;
      for (const cells of placements(state, occ, shipId)) {
        yield { kind: 'ship', shipId, cells };
      }
    }
    for (const pieceId in state.pieces) {
      if (canDrop(state, pieceId)) yield { kind: 'drop', pieceId };
    }
    if (canReveal(state)) {
      for (const targetId in state.pieces) {
        if (isRevealTarget(state, targetId)) yield { kind: 'reveal', targetId };
      }
    }
  }

  /** Every action the side to move may take. */
  function legalActions(state) {
    return Array.from(actions(state));
  }

  // --------------------------------------------------------------- validation

  // Returns { action } (a clean copy) or { error }. Never trusts the input shape.
  function validate(state, action) {
    if (!action || typeof action !== 'object') return { error: 'Missing action' };
    const fail = (error) => ({ error });
    const { kind, pieceId, shipId, targetId, to, cells } = action;
    const copyCells = () => cells.map((c) => [c[0], c[1]]);

    if (state.phase === 'setup') {
      if (kind !== 'place') return fail('Ships must be placed first');
      if (shipId !== nextSetupShip(state)) return fail('That ship is not next to be placed');
      if (!isPlacement(state, occupancy(state), shipId, cells)) return fail('Illegal ship placement');
      return { action: { kind, shipId, cells: copyCells() } };
    }

    if (state.pendingSecond && !(kind === 'move' && pieceId === state.pendingSecond)) {
      return fail('The Accomplice must move now');
    }

    switch (kind) {
      case 'move':
        if (!has(state.pieces, pieceId)) return fail('No such piece');
        if (state.pieces[pieceId].owner !== state.turn) return fail('Not your piece');
        if (!isPos(to) || !legalMoves(state, pieceId).some((d) => samePos(d, to))) {
          return fail('Illegal move');
        }
        return { action: { kind, pieceId, to: [to[0], to[1]] } };

      case 'ship':
        if (!has(state.ships, shipId)) return fail('No such ship');
        if (!controls(state, state.turn, shipId)) return fail('You do not control that ship');
        if (!isPlacement(state, occupancy(state), shipId, cells)) return fail('Illegal ship move');
        return { action: { kind, shipId, cells: copyCells() } };

      case 'drop':
        if (!canDrop(state, pieceId)) return fail('That piece cannot drop a Mace');
        return { action: { kind, pieceId } };

      case 'reveal':
        if (!canReveal(state)) return fail('The Traitor cannot be revealed');
        if (!isRevealTarget(state, targetId)) return fail('Target must be an enemy Hunter');
        return { action: { kind, targetId } };

      default:
        return fail('Unknown action');
    }
  }

  // ------------------------------------------------- state changes (on a copy)

  function leaveShip(state, pieceId) {
    const piece = state.pieces[pieceId];
    if (!piece.ship) return;
    const slots = state.ships[piece.ship].slots;
    slots[slots.indexOf(pieceId)] = null;
    piece.ship = null;
  }

  // Puts a piece on a square: boards any ship there and picks up any Mace.
  function arrive(state, ctx, pieceId, to) {
    const piece = state.pieces[pieceId];
    leaveShip(state, pieceId);
    piece.pos = [to[0], to[1]];
    for (const shipId in state.ships) {
      const slot = state.ships[shipId].cells.findIndex((c) => samePos(c, to));
      if (slot >= 0) {
        state.ships[shipId].slots[slot] = pieceId;
        piece.ship = shipId;
      }
    }
    if (isHunterLike(piece) && !piece.mace && !ctx.noPickup) {
      const found = state.maces.findIndex((m) => samePos(m.pos, to));
      if (found >= 0) {
        state.maces.splice(found, 1);
        piece.mace = true;
        ctx.pickup = pieceId;
      }
    }
  }

  function dropMace(state, piece) {
    piece.mace = false;
    state.maces.push({ pos: piece.pos.slice(), ship: piece.ship });
  }

  function removePiece(state, ctx, pieceId) {
    const piece = state.pieces[pieceId];
    if (piece.mace) dropMace(state, piece);
    leaveShip(state, pieceId);
    delete state.pieces[pieceId];
    ctx.captured.push(pieceId);
  }

  function moveShip(state, shipId, cells) {
    const ship = state.ships[shipId];
    for (const mace of state.maces) {
      if (mace.ship !== shipId) continue;
      const slot = ship.cells.findIndex((c) => samePos(c, mace.pos));
      mace.pos = cells[slot].slice();
    }
    ship.slots.forEach((pieceId, slot) => {
      if (pieceId) state.pieces[pieceId].pos = cells[slot].slice();
    });
    ship.cells = cells.map((c) => c.slice());
  }

  // End-of-turn sandwiches, scanned over the whole board (so ship moves and Accomplice moves are covered).
  // Step 1: the mover's captures (enemy non-Chiefs between two of the mover's pieces; neutrals won by Hunter + Chief).
  // Step 2: the mover's own non-Chiefs still between two enemy pieces are removed too ("suicide").
  // Chiefs always count as jaws and are never removed by a sandwich. Neutral pieces are never victims or jaws, except
  // that a neutral between the mover's Hunter and Chief is won. All judgements in a step are made before any change.
  function resolveCaptures(state, ctx) {
    const me = ctx.side;
    const foe = opponent(me);
    const rank = (p) => (p.type === 'chief' ? 'chief' : isHunterLike(p) ? 'hunter' : 'dragon');
    const lines = () => {
      const occ = occupancy(state);
      const out = [];
      for (let r = 0; r < SIZE; r++) {
        for (let c = 0; c < SIZE; c++) {
          const mid = occ.piece[index(c, r)];
          if (!mid) continue;
          for (const [dc, dr] of [[1, 0], [0, 1]]) {
            if (!onBoard(c - dc, r - dr) || !onBoard(c + dc, r + dr)) continue;
            const a = occ.piece[index(c - dc, r - dr)];
            const b = occ.piece[index(c + dc, r + dr)];
            if (a && b) out.push([mid, a, b]);
          }
        }
      }
      return out;
    };

    const kills = new Set();
    const converts = new Set();
    for (const [mid, a, b] of lines()) {
      const v = state.pieces[mid]; const ja = state.pieces[a]; const jb = state.pieces[b];
      if (ja.owner !== me || jb.owner !== me) continue;
      if (v.owner === foe) { if (v.type !== 'chief') kills.add(mid); }
      else if (v.owner === NEUTRAL) {
        if ([rank(ja), rank(jb)].sort().join('+') === 'chief+hunter') converts.add(mid);  // two Hunters: no effect
      }
    }
    for (const id of converts) { state.pieces[id].owner = me; ctx.converted.push(id); }
    for (const id of kills) removePiece(state, ctx, id);

    const suicides = new Set();
    for (const [mid, a, b] of lines()) {
      const v = state.pieces[mid];
      if (v.owner === me && v.type !== 'chief' && state.pieces[a].owner === foe && state.pieces[b].owner === foe) suicides.add(mid);
    }
    for (const id of suicides) { removePiece(state, ctx, id); ctx.suicides.push(id); ctx.notes.push(`${id} removed: moved between two enemies`); }
  }

  function finish(state, ctx, winner, reason) {
    state.phase = 'over';
    state.winner = winner;
    state.winReason = reason;
    state.pendingSecond = null;
    const text = { resign: 'Resignation', mace: 'Chief captured by the Mace', shipClock: 'Chief died on the ship clock', noMoves: 'No legal move' };
    ctx.notes.push(`${text[reason]}: ${winner} win`);
  }

  function passTurn(state, ctx, next) {
    state.turn = next;
    state.turnNo += 1;
    if (state.phase === 'play' && actions(state).next().done) {
      finish(state, ctx, opponent(next), 'noMoves');
    }
  }

  // Ship clock and boarding cooldown for the Chief of the side ending its turn.
  function endTurn(state, ctx) {
    const clock = state.clock[ctx.side];
    const chiefId = CHIEF_ID[ctx.side];
    const chief = state.pieces[chiefId];

    if (ctx.disembarked) clock.cooldown = SHIP_COOLDOWN;
    else if (clock.cooldown > 0) clock.cooldown -= 1;

    if (chief && chief.ship) {
      clock.shipTurns += 1;
      if (clock.shipTurns >= SHIP_LIMIT) {
        removePiece(state, ctx, chiefId);
        finish(state, ctx, opponent(ctx.side), 'shipClock');
        return;
      }
    } else {
      clock.shipTurns = 0;
    }
    passTurn(state, ctx, opponent(ctx.side));
  }

  function resign(state, action, opts) {
    const loser = opts.side !== undefined ? opts.side : action.side !== undefined ? action.side : state.turn;
    if (loser !== VIKINGS && loser !== MARAUDERS) return { error: 'Unknown side' };
    const next = cloneState(state);
    const ctx = { notes: [] };
    finish(next, ctx, opponent(loser), 'resign');
    next.rev += 1;
    if (opts.record !== false) {
      next.history.push({
        rev: next.rev, turn: state.turnNo, side: loser,
        action: { kind: 'resign', side: loser },
        captured: [], converted: [], pickup: null, note: ctx.notes.join('; '),
      });
    }
    return { state: next };
  }

  /** Validate and apply one action. The input state is never modified. */
  function applyMove(state, action, opts = {}) {
    if (state.phase === 'over') return { error: 'The game is over' };
    if (action && action.kind === 'resign') return resign(state, action, opts);
    if (opts.side !== undefined && opts.side !== state.turn) return { error: 'Not your turn' };
    const checked = validate(state, action);
    if (checked.error) return { error: checked.error };

    const act = checked.action;
    const next = cloneState(state);
    const ctx = {
      side: state.turn, captured: [], converted: [], suicides: [], pickup: null,
      disembarked: false, notes: [],
    };

    switch (act.kind) {
      case 'place':
        next.ships[act.shipId].cells = act.cells.map((c) => c.slice());
        break;
      case 'move': {
        const piece = next.pieces[act.pieceId];
        const wasAboard = piece.ship !== null;
        const hit = occupancy(next).piece[index(act.to[0], act.to[1])];
        if (hit && next.pieces[hit].type === 'chief') {  // validated: only a Mace carrier gets here
          ctx.chiefCaptured = hit;
          removePiece(next, ctx, hit);
        }
        arrive(next, ctx, act.pieceId, act.to);
        ctx.disembarked = piece.type === 'chief' && wasAboard && piece.ship === null;
        break;
      }
      case 'ship':
        moveShip(next, act.shipId, act.cells);
        break;
      case 'drop':
        dropMace(next, next.pieces[act.pieceId]);
        break;
      case 'reveal': {
        const to = next.pieces[act.targetId].pos.slice();
        removePiece(next, ctx, act.targetId);
        ctx.noPickup = true;  // a dropped Mace stays on the square
        arrive(next, ctx, 'n_traitor', to);
        next.traitorUsed = true;
        ctx.notes.push('Traitor revealed');
        break;
      }
    }

    if (next.phase === 'play' && !ctx.chiefCaptured) resolveCaptures(next, ctx);  // after the Mace win, before the clock

    if (next.phase === 'setup') {
      const upcoming = nextSetupShip(next);
      if (!upcoming) next.phase = 'play';
      passTurn(next, ctx, upcoming ? next.ships[upcoming].owner : VIKINGS);
    } else if (ctx.chiefCaptured) {
      finish(next, ctx, ctx.side, 'mace');  // beats the ship clock
    } else if (act.kind === 'reveal' &&
               destinations(next, occupancy(next), 'n_accomplice').length > 0) {
      next.pendingSecond = 'n_accomplice';  // same turn continues
    } else {
      if (act.kind === 'reveal') ctx.notes.push('Accomplice cannot move');
      next.pendingSecond = null;
      endTurn(next, ctx);
    }

    next.rev += 1;
    if (opts.record !== false) {
      next.history.push({
        rev: next.rev,
        turn: state.turnNo,
        side: ctx.side,
        action: act,
        captured: ctx.captured,
        converted: ctx.converted,
        suicide: ctx.suicides,
        pickup: ctx.pickup,
        note: ctx.notes.join('; '),
      });
    }
    return { state: next };
  }

  /** The position after `rev` actions, replayed from state.history. */
  function stateAt(state, rev) {
    if (!Number.isInteger(rev) || rev < 0 || rev > state.history.length) {
      throw new Error(`No snapshot for rev ${rev}`);
    }
    let current = createGame({ ...state.options, terrain: state.terrain });
    for (let i = 0; i < rev; i++) {
      const result = applyMove(current, state.history[i].action);
      if (result.error) throw new Error(`Replay failed at rev ${i + 1}: ${result.error}`);
      current = result.state;
    }
    return current;
  }

  return Object.freeze({
    SIZE, VIKINGS, MARAUDERS, NEUTRAL, SHIP_LIMIT, SHIP_COOLDOWN,
    CHIEF_ID, SETUP_ORDER, DEFAULT_MAP,
    createGame, parseTerrain, square, squareName, opponent, isHunterLike,
    occupancy, controls, nextSetupShip, canDrop, canReveal,
    pieceDestinations, legalMoves, legalShipPlacements, legalActions,
    applyMove, stateAt,
  });
});
