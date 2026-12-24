/*
 * Maces and Talons: AI opponent.
 *
 * Pure functions over the engine's plain JSON state. No DOM, no timers, no globals besides
 * the export. Loads in a <script> tag or importScripts() as `MatAI`, and in Node with require().
 * Needs Engine (engine.js) loaded first in the browser.
 *
 * API
 *   chooseAction(state, side, opts) -> action          one legal action for `side` (state.turn)
 *       opts.level   'easy' | 'medium' | 'hard'          default 'medium'
 *       opts.timeMs  think-time budget in ms              default 1500 (medium and hard; easy ignores it)
 *       opts.seed    integer, same seed = same choice     default 1
 *       opts.info    optional object, filled with { level, depth, nodes, ms, score, timedOut, moves }
 *   createSearch(state, side, opts) -> { step(sliceMs) -> {done, action?, info?}, cancel(), info }
 *       the same search, resumable: run it in slices on the main thread when no Worker is available.
 *   WEIGHTS                                               evaluation weights (tunable)
 *
 * Levels
 *   easy    random among sampled legal actions; always takes an immediate Mace win or a forced
 *           ship-clock win; never walks into a loss or an immediate Mace capture if an alternative
 *           exists; prefers captures, pickups and neutral wins slightly.
 *   medium  depth-2 alpha-beta (own move + reply), move ordering, static evaluation.
 *   hard    iterative deepening alpha-beta to timeMs, move ordering, transposition table,
 *           quiescence on captures and Mace threats, double-threat bonus.
 *
 * Search shape
 *   The search is written as generators that yield every few dozen nodes, so the same code runs
 *   to completion in a Worker and in slices on the main thread. Scores are always from the
 *   searching side's point of view; a position is maximising when it is that side's turn (a Traitor
 *   reveal keeps the same side on move for the forced Accomplice move, so this is not negamax).
 *
 * Ship moves
 *   A ship may land on any free water, so enumerating them blindly would swamp the tree. Search
 *   levels keep only the best-scored placements, scored by: a clear rook line from a Mace carrier
 *   aboard to the enemy Chief, blocking an enemy carrier's line to our Chief, a passenger Hunter
 *   with a clear ray to a loose Mace or a neutral piece, standing next to our Chief or Hunters
 *   (stepping stones), and closeness to the enemy Chief. At the root the top 8 plus 3 seeded
 *   random placements per ship are searched; deeper in the tree only ships that carry a Mace
 *   (top 3 placements) are considered, and none in quiescence.
 */
(function (root, factory) {
  let engine;
  if (typeof module === 'object' && module.exports) engine = require('./engine.js');
  else engine = root.Engine;
  const api = factory(engine);
  if (typeof module === 'object' && module.exports) module.exports = api;
  else root.MatAI = api;
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  // ------------------------------------------------------------------ weights

  const WEIGHTS = {
    WIN: 1000000,          // a won game; the search subtracts the ply so faster wins score higher
    hunter: 100,           // per Hunter-like piece (Hunters, owned Traitor and Accomplice)
    carrier: 220,          // holding a Mace (the objective)
    threat: 260,           // carrier has a clear line to the enemy Chief (the other side must answer)
    threatToMove: 6000,    // the side to move has such a line: it captures next
    doubleThreat: 2500,    // two carriers threaten at once
    lineBlocked: 25,       // carrier shares a row or column with the enemy Chief, line blocked
    advance: 4,            // per square closer a carrier is to the enemy Chief
    pressure: 3,           // per square a Hunter is closer to the enemy Chief (drives contact and captures)
    nearThreat: 170,       // a carrier can slide onto a square with a clear line to the enemy Chief
    board: 80,             // a carrier can step onto a ship it could control
    sail: 260,             // a carrier aboard a ship its side controls (it can teleport to a line)
    teleport: 55,          // per open water end of a Chief's lines, against a carrier that can sail
    looseFirst: 60,        // reaches a loose Mace first (a clear ray to it)
    approach: 9,           // per square nearer to a loose Mace than the other side, capped
    dragon: 95, dragonOnKing: 40,            // owning the Dragon
    neutral: 30,           // owning the Traitor or Accomplice, on top of the Hunter count
    revealReady: 70,       // owns both Traitor and Accomplice and the reveal is unused
    clock: [15, 90, 520],  // own Chief aboard a kingship with 0, 1, 2 turns already used
    chiefMobility: 6,      // free land squares around the Chief
    mobility: 1.2,         // squares Hunters can slide to (both sides)
  };

  const TACTICAL = 2000;   // move-order score at or above which a move is searched in quiescence

  // ------------------------------------------------------------------ helpers

  const SIZE = 13;
  const DIRS = [[0, -1], [1, 0], [0, 1], [-1, 0]];
  const idx = (c, r) => r * SIZE + c;
  const inb = (c, r) => c >= 0 && c < SIZE && r >= 0 && r < SIZE;
  const TIMEOUT = { timeout: true };
  const now = () => (typeof performance !== 'undefined' ? performance.now() : Date.now());

  function makeRng(seed) {
    let a = (seed | 0) || 1;
    return function () {
      a = (a + 0x6D2B79F5) | 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  const copyAction = (a) => {
    if (a.kind === 'move') return { kind: 'move', pieceId: a.pieceId, to: [a.to[0], a.to[1]] };
    if (a.kind === 'ship' || a.kind === 'place') return { kind: a.kind, shipId: a.shipId, cells: a.cells.map((c) => [c[0], c[1]]) };
    if (a.kind === 'drop') return { kind: 'drop', pieceId: a.pieceId };
    if (a.kind === 'reveal') return { kind: 'reveal', targetId: a.targetId };
    return { kind: a.kind };
  };

  const moveKey = (a) => a.kind + ':' + (a.pieceId || a.shipId || a.targetId || '') + ':' +
    (a.to ? a.to[0] + ',' + a.to[1] : a.cells ? a.cells.map((c) => c[0] + ',' + c[1]).join(';') : '');

  const rankOf = (p) => (p.type === 'chief' ? 'chief' : E.isHunterLike(p) ? 'hunter' : 'dragon');

  // True when a Mace carrier on `a` could slide to `b` (same row or column, every square between
  // is free land: no piece, no loose Mace, no ship). The same rule as the engine's slide.
  function lineClear(state, occ, a, b, ignoreShip) {
    const dc = Math.sign(b[0] - a[0]); const dr = Math.sign(b[1] - a[1]);
    if ((dc !== 0) === (dr !== 0)) return false;
    let c = a[0] + dc; let r = a[1] + dr;
    while (c !== b[0] || r !== b[1]) {
      const i = idx(c, r);
      if (occ.piece[i] || occ.mace[i] || (occ.ship[i] && occ.ship[i] !== ignoreShip) || state.terrain[r][c] === 'W') return false;
      c += dc; r += dr;
    }
    return true;
  }

  // A Chief aboard a kingship cannot be hit by the Mace (Hunters never enter kingships), unless the option is on.
  const hittable = (state, chief) => !!chief && (!chief.ship || state.ships[chief.ship].type !== 'kingship' || !!state.options.maceCanCaptureOnKingship);

  // The Mace capture available to the side to move, or null.
  function findMaceWin(state, occ) {
    if (state.phase !== 'play') return null;
    const side = state.turn;
    const chief = state.pieces[E.CHIEF_ID[E.opponent(side)]];
    if (!hittable(state, chief)) return null;
    for (const id in state.pieces) {
      const p = state.pieces[id];
      if (p.owner !== side || !p.mace || !E.isHunterLike(p)) continue;
      if (state.pendingSecond && state.pendingSecond !== id) continue;
      occ = occ || E.occupancy(state);
      if (lineClear(state, occ, p.pos, chief.pos)) return { kind: 'move', pieceId: id, to: [chief.pos[0], chief.pos[1]] };
    }
    return null;
  }

  // Water squares at the open end of the Chief's rook lines: where a sailing carrier could land.
  function waterEnds(state, occ, pos) {
    let n = 0;
    for (const [dc, dr] of DIRS) {
      let c = pos[0] + dc; let r = pos[1] + dr;
      while (inb(c, r)) {
        const i = idx(c, r);
        if (occ.piece[i] || occ.mace[i] || occ.ship[i]) break;
        if (state.terrain[r][c] === 'W') { n += 1; break; }
        c += dc; r += dr;
      }
    }
    return n;
  }

  // Enemy carriers with a clear line to `side`'s Chief: the squares between (blockers) and their own squares.
  function threatInfo(state, occ, side) {
    const out = { threatened: false, block: new Set(), carriers: new Set() };
    const chief = state.pieces[E.CHIEF_ID[side]];
    if (!hittable(state, chief)) return out;
    for (const id in state.pieces) {
      const p = state.pieces[id];
      if (p.owner !== E.opponent(side) || !p.mace || !E.isHunterLike(p)) continue;
      if (!lineClear(state, occ, p.pos, chief.pos)) continue;
      out.threatened = true;
      out.carriers.add(idx(p.pos[0], p.pos[1]));
      const dc = Math.sign(chief.pos[0] - p.pos[0]); const dr = Math.sign(chief.pos[1] - p.pos[1]);
      for (let c = p.pos[0] + dc, r = p.pos[1] + dr; c !== chief.pos[0] || r !== chief.pos[1]; c += dc, r += dr) out.block.add(idx(c, r));
    }
    return out;
  }

  // ------------------------------------------------------------------ evaluation

  function slideCount(state, occ, pos) {
    let n = 0;
    for (const [dc, dr] of DIRS) {
      let c = pos[0] + dc; let r = pos[1] + dr;
      while (inb(c, r)) {
        const i = idx(c, r);
        if (occ.piece[i] || occ.mace[i]) break;
        if (occ.ship[i]) { if (state.ships[occ.ship[i]].type === 'longship') n += 1; break; }
        if (state.terrain[r][c] === 'W') break;
        n += 1; c += dc; r += dr;
      }
    }
    return n;
  }

  // Land squares from which a carrier would have a clear line to the Chief at `pos`.
  function lineSquares(state, occ, pos) {
    const set = new Set();
    for (const [dc, dr] of DIRS) {
      let c = pos[0] + dc; let r = pos[1] + dr;
      while (inb(c, r)) {
        const i = idx(c, r);
        if (occ.piece[i] || occ.mace[i] || occ.ship[i] || state.terrain[r][c] === 'W') break;
        set.add(i); c += dc; r += dr;
      }
    }
    return set;
  }

  // What one slide of the carrier at `pos` can do: reach a square in `lines`, step onto a ship.
  function carrierPlan(state, occ, pos, lines, side) {
    let near = false; let board = false;
    for (const [dc, dr] of DIRS) {
      let c = pos[0] + dc; let r = pos[1] + dr;
      while (inb(c, r)) {
        const i = idx(c, r);
        if (occ.piece[i] || occ.mace[i]) break;
        if (occ.ship[i]) { if (state.ships[occ.ship[i]].type === 'longship' && (E.controls(state, side, occ.ship[i]) || !state.ships[occ.ship[i]].slots.some(Boolean))) board = true; break; }
        if (state.terrain[r][c] === 'W') break;
        if (lines.has(i)) near = true;
        c += dc; r += dr;
      }
    }
    return { near, board };
  }

  /** Static score for `me`; positive is good for `me`. */
  function evaluate(state, me) {
    const W = WEIGHTS;
    if (state.phase === 'over') return state.winner === me ? W.WIN : state.winner ? -W.WIN : 0;
    const opp = E.opponent(me);
    const P = state.pieces;
    const occ = E.occupancy(state);
    const stm = state.turn;
    let s = 0;
    const carriers = [];
    const hunterPos = { [me]: [], [opp]: [] };

    for (const id in P) {
      const p = P[id];
      if (p.owner === 'neutral') continue;
      const sign = p.owner === me ? 1 : -1;
      if (p.type === 'chief') {
        if (p.ship) s -= sign * W.clock[Math.min(2, state.clock[p.owner].shipTurns)];
        let free = 0;
        for (let dc = -1; dc <= 1; dc++) {
          for (let dr = -1; dr <= 1; dr++) {
            const c = p.pos[0] + dc; const r = p.pos[1] + dr;
            if ((dc || dr) && inb(c, r) && state.terrain[r][c] === 'L' && !occ.piece[idx(c, r)]) free += 1;
          }
        }
        s += sign * W.chiefMobility * free;
        continue;
      }
      if (p.type === 'dragon') {
        s += sign * W.dragon;
        // A Dragon aboard a kingship keeps every Chief off it, including its owner's.
        if (p.ship && state.ships[p.ship].type === 'kingship') s -= sign * W.dragonOnKing;
        continue;
      }
      s += sign * W.hunter;
      if (p.type !== 'hunter') s += sign * W.neutral;
      s += sign * W.mobility * slideCount(state, occ, p.pos);
      if (p.mace) { s += sign * W.carrier; carriers.push(id); } else hunterPos[p.owner].push(p.pos);
      const ec = P[E.CHIEF_ID[E.opponent(p.owner)]];
      if (ec && !p.mace) s -= sign * W.pressure * Math.min(10, Math.abs(p.pos[0] - ec.pos[0]) + Math.abs(p.pos[1] - ec.pos[1]));
    }
    const tr = P.n_traitor; const ac = P.n_accomplice;
    if (!state.traitorUsed && tr && ac && tr.owner === ac.owner && tr.owner !== 'neutral') {
      s += (tr.owner === me ? 1 : -1) * W.revealReady;
    }

    // Mace lines.
    const myChief = P[E.CHIEF_ID[me]]; const oppChief = P[E.CHIEF_ID[opp]];
    let mineThreat = 0; let theirThreat = 0;
    const lineSets = {};
    for (const id of carriers) {
      const p = P[id];
      const mine = p.owner === me;
      const target = mine ? oppChief : myChief;
      if (!target) continue;
      const sign = mine ? 1 : -1;
      const dist = Math.abs(p.pos[0] - target.pos[0]) + Math.abs(p.pos[1] - target.pos[1]);
      s -= sign * W.advance * dist;
      if (!hittable(state, target)) continue;   // a Chief aboard a kingship is out of the Mace's reach
      if (lineClear(state, occ, p.pos, target.pos)) {
        if (p.owner === stm) s += sign * W.threatToMove; else s += sign * W.threat;
        if (mine) mineThreat += 1; else theirThreat += 1;
      } else {
        if (p.pos[0] === target.pos[0] || p.pos[1] === target.pos[1]) s += sign * W.lineBlocked;
        const lines = lineSets[mine ? 'opp' : 'me'] || (lineSets[mine ? 'opp' : 'me'] = lineSquares(state, occ, target.pos));
        const plan = carrierPlan(state, occ, p.pos, lines, p.owner);
        if (plan.near) s += sign * W.nearThreat;
        if (plan.board && !p.ship) s += sign * W.board;
      }
      const ends = waterEnds(state, occ, target.pos);
      s += sign * W.teleport * ends * (p.ship ? 1 : 0.3);
      if (p.ship && ends > 0 && E.controls(state, p.owner, p.ship)) s += sign * W.sail;
    }
    if (mineThreat >= 2) s += W.doubleThreat;
    if (theirThreat >= 2) s -= W.doubleThreat;

    // Loose Maces: who gets there first.
    for (const m of state.maces) {
      let rMe = false; let rOpp = false;
      for (const [dc, dr] of DIRS) {
        let c = m.pos[0] + dc; let r = m.pos[1] + dr;
        while (inb(c, r)) {
          const i = idx(c, r);
          if (occ.piece[i]) {
            const q = P[occ.piece[i]];
            if (q.owner !== 'neutral' && E.isHunterLike(q) && !q.mace) { if (q.owner === me) rMe = true; else rOpp = true; }
            break;
          }
          if (occ.mace[i] || occ.ship[i] || state.terrain[r][c] === 'W') break;
          c += dc; r += dr;
        }
      }
      if (rMe !== rOpp) s += (rMe ? 1 : -1) * W.looseFirst;
      else if (rMe && rOpp) s += (stm === me ? 1 : -1) * W.looseFirst * 0.6;
      let dMe = 99; let dOpp = 99;
      for (const q of hunterPos[me]) dMe = Math.min(dMe, Math.abs(q[0] - m.pos[0]) + Math.abs(q[1] - m.pos[1]));
      for (const q of hunterPos[opp]) dOpp = Math.min(dOpp, Math.abs(q[0] - m.pos[0]) + Math.abs(q[1] - m.pos[1]));
      s += W.approach * Math.max(-6, Math.min(6, dOpp - dMe));
    }
    return s;
  }

  // ------------------------------------------------------------- move generation

  // Sandwich results of moving `p` from `from` to `to` (a read-only look at the engine's end-of-turn rule):
  // kills and conversions through the landing square, and whether the piece itself would be removed
  // (non-Chief between two enemy pieces, unless the move captures one of the two jaws).
  function sandwich(state, occ, p, from, to, side) {
    const fromIdx = idx(from[0], from[1]);
    const at = (c, r) => { if (!inb(c, r)) return null; const i = idx(c, r); return i === fromIdx ? null : occ.piece[i]; };
    const foe = E.opponent(side);
    let kills = 0; let conv = 0;
    const killedDir = new Set();
    DIRS.forEach(([dc, dr], d) => {
      const vId = at(to[0] + dc, to[1] + dr); const jId = at(to[0] + 2 * dc, to[1] + 2 * dr);
      if (!vId || !jId) return;
      const v = state.pieces[vId]; const j = state.pieces[jId];
      if (j.owner !== side) return;
      if (v.owner === foe) { if (v.type !== 'chief') { kills += 1; killedDir.add(d); } }
      else if (v.owner === 'neutral' && [rankOf(p), rankOf(j)].sort().join('+') === 'chief+hunter') conv += 1;
    });
    let suicide = false;
    if (p.type !== 'chief') {
      DIRS.forEach(([dc, dr], d) => {
        const e = DIRS.findIndex(([c2, r2]) => c2 === -dc && r2 === -dr);
        if (e < d || suicide || killedDir.has(d) || killedDir.has(e)) return;
        const a = at(to[0] + dc, to[1] + dr); const b = at(to[0] - dc, to[1] - dr);
        if (a && b && state.pieces[a].owner === foe && state.pieces[b].owner === foe) suicide = true;
      });
    }
    return { kills, conv, suicide };
  }

  function moveScore(state, occ, id, p, to, th, enemyChief, side) {
    const ti = idx(to[0], to[1]);
    const hit = occ.piece[ti];
    if (hit && state.pieces[hit].type === 'chief') return 1e7;
    let s = 0;
    if (occ.mace[ti] && !p.mace && E.isHunterLike(p)) s += 5000;
    const g = sandwich(state, occ, p, p.pos, to, side);
    s += g.kills * 4000 + g.conv * 3500;
    if (g.suicide) s -= 6000;   // the piece would be removed at end of turn
    if (th.threatened) {
      if (p.type === 'chief') s += 2500;
      if (th.block.has(ti)) s += 2200;
    }
    if (p.mace && enemyChief) {
      if (to[0] === enemyChief.pos[0] || to[1] === enemyChief.pos[1]) {
        const fi = idx(p.pos[0], p.pos[1]);
        const save = occ.piece[fi]; occ.piece[fi] = null;
        const clear = lineClear(state, occ, to, enemyChief.pos);
        occ.piece[fi] = save;
        s += clear ? 2000 : 150;
      }
      s -= (Math.abs(to[0] - enemyChief.pos[0]) + Math.abs(to[1] - enemyChief.pos[1]));
    } else if (E.isHunterLike(p) && state.maces.length) {
      let d = 99;
      for (const m of state.maces) d = Math.min(d, Math.abs(to[0] - m.pos[0]) + Math.abs(to[1] - m.pos[1]));
      s += 30 - 2 * d;
    }
    if (p.type === 'chief' && occ.ship[ti]) s -= 100;
    return s;
  }

  // Ship placements worth searching (see the header). Returns [{a, s}] best first.
  function shipMoves(ctx, state, ply, occ, th, enemyChief) {
    const side = state.turn; const P = state.pieces;
    const out = [];
    for (const shipId in state.ships) {
      if (!E.controls(state, side, shipId)) continue;
      const ship = state.ships[shipId];
      const pass = ship.slots.map((id) => (id ? P[id] : null));
      const carrierAboard = pass.some((p) => p && p.mace);
      if (ply > 0 && !carrierAboard) continue;
      const placements = E.legalShipPlacements(state, shipId);
      if (!placements.length) continue;
      const scored = placements.map((cells) => {
        let s = ctx.rng() * 2;
        for (let i = 0; i < cells.length; i++) {
          const pos = cells[i]; const p = pass[i];
          if (p && p.mace && enemyChief) {
            if (pos[0] === enemyChief.pos[0] || pos[1] === enemyChief.pos[1]) {
              s += lineClear(state, occ, pos, enemyChief.pos, shipId) ? 2200 : 60;
            }
            s -= 4 * (Math.abs(pos[0] - enemyChief.pos[0]) + Math.abs(pos[1] - enemyChief.pos[1]));
          }
          if (th.threatened && th.block.has(idx(pos[0], pos[1]))) s += 2300;
          // Rays over free land from each cell: what a passenger could reach, who could step aboard.
          for (const [dc, dr] of DIRS) {
            let c = pos[0] + dc; let r = pos[1] + dr;
            while (inb(c, r)) {
              const j = idx(c, r);
              if (occ.piece[j]) {
                const q = P[occ.piece[j]];
                if (q.owner === side) s += q.mace ? 90 : q.type === 'chief' ? 12 : 25;
                else if (q.owner === 'neutral' && p && E.isHunterLike(p)) s += 25;
                break;
              }
              if (occ.mace[j]) { if (p && E.isHunterLike(p) && !p.mace) s += 60; break; }
              if (occ.ship[j] || state.terrain[r][c] === 'W') break;
              c += dc; r += dr;
            }
          }
        }
        return { a: { kind: 'ship', shipId, cells }, s: 300 + s };
      });
      scored.sort((x, y) => y.s - x.s);
      const keep = ply === 0 ? 8 : 3;
      const top = scored.slice(0, keep);
      if (ply === 0) {
        for (let k = 0; k < 3 && scored.length > keep; k++) top.push(scored[keep + Math.floor(ctx.rng() * (scored.length - keep))]);
      }
      for (const m of top) out.push(m);
    }
    return out;
  }

  // Candidate moves for the side to move, best first. tacticalOnly: quiescence set.
  function genMoves(ctx, state, ply, tacticalOnly) {
    const side = state.turn; const opp = E.opponent(side);
    const P = state.pieces;
    const occ = E.occupancy(state);
    const enemyChief = hittable(state, P[E.CHIEF_ID[opp]]) ? P[E.CHIEF_ID[opp]] : null;
    const th = threatInfo(state, occ, side);
    const out = [];
    const pending = state.pendingSecond;
    for (const id in P) {
      const p = P[id];
      if (p.owner !== side || (pending && id !== pending)) continue;
      for (const to of E.legalMoves(state, id)) {
        out.push({ a: { kind: 'move', pieceId: id, to }, s: moveScore(state, occ, id, p, to, th, enemyChief, side) });
      }
    }
    if (!pending) {
      for (const id in P) {
        if (E.canDrop(state, id)) out.push({ a: { kind: 'drop', pieceId: id }, s: th.threatened ? 2600 : 40 });
      }
      if (E.canReveal(state)) {
        for (const id in P) {
          if (P[id].type === 'hunter' && P[id].owner === opp) out.push({ a: { kind: 'reveal', targetId: id }, s: 4500 });
        }
      }
      if (!tacticalOnly) for (const m of shipMoves(ctx, state, ply, occ, th, enemyChief)) out.push(m);
    }
    out.sort((x, y) => y.s - x.s);
    const res = tacticalOnly ? out.filter((m) => m.s >= TACTICAL) : out;
    res.threatened = th.threatened;
    return res;
  }

  const apply = (state, action) => E.applyMove(state, action, { record: false });

  // ---------------------------------------------------------------------- search

  function ttKey(state) {
    let k = state.turn[0] + (state.pendingSecond ? 'p' : '') + (state.traitorUsed ? 'u' : '') +
      state.clock.vikings.shipTurns + state.clock.vikings.cooldown + state.clock.marauders.shipTurns + state.clock.marauders.cooldown + '|';
    for (const id in state.pieces) {
      const p = state.pieces[id];
      k += id + p.owner[0] + p.pos[0] + ',' + p.pos[1] + (p.mace ? 'm' : '') + ';';
    }
    for (const id in state.ships) { const c = state.ships[id].cells; k += c.length ? c[0][0] + ',' + c[0][1] + (c[1] ? ',' + c[1][0] + ',' + c[1][1] : '') + ';' : '-;'; }
    for (const m of state.maces) k += 'M' + m.pos[0] + ',' + m.pos[1] + ';';
    return k;
  }

  const terminalScore = (ctx, state, ply) => (state.winner === ctx.side ? ctx.W.WIN - ply : state.winner ? -(ctx.W.WIN - ply) : 0);

  function* tick(ctx) {
    ctx.nodes += 1;
    if ((ctx.nodes & 31) === 0) {
      if (now() > ctx.deadline) throw TIMEOUT;
      yield 0;
    }
  }

  function* quiesce(ctx, state, alpha, beta, ply, qd) {
    yield* tick(ctx);
    if (state.phase === 'over') return terminalScore(ctx, state, ply);
    const maxim = state.turn === ctx.side;
    if (findMaceWin(state)) return maxim ? ctx.W.WIN - ply - 1 : -(ctx.W.WIN - ply - 1);
    const moves = genMoves(ctx, state, ply, true);
    const lost = maxim ? -(ctx.W.WIN - ply - 2) : ctx.W.WIN - ply - 2;
    if (moves.threatened && !moves.length) return lost;      // no way to answer the Mace line
    let best = evaluate(state, ctx.side);
    if (moves.threatened) best = lost;                        // cannot stand pat while threatened
    else {
      if (qd <= 0) return best;
      if (maxim) { if (best >= beta) return best; if (best > alpha) alpha = best; }
      else { if (best <= alpha) return best; if (best < beta) beta = best; }
    }
    if (qd <= 0) return evaluate(state, ctx.side);
    for (const m of moves) {
      const r = apply(state, m.a);
      if (r.error) continue;
      const v = yield* quiesce(ctx, r.state, alpha, beta, ply + 1, r.state.pendingSecond ? qd : qd - 1);
      if (maxim) { if (v > best) best = v; if (best > alpha) alpha = best; }
      else { if (v < best) best = v; if (best < beta) beta = best; }
      if (alpha >= beta) break;
    }
    return best;
  }

  function* alphabeta(ctx, state, depth, alpha, beta, ply, x) {
    yield* tick(ctx);
    if (state.phase === 'over') return terminalScore(ctx, state, ply);
    const maxim = state.turn === ctx.side;
    if (findMaceWin(state)) return maxim ? ctx.W.WIN - ply - 1 : -(ctx.W.WIN - ply - 1);
    if (depth <= 0) return ctx.qd > 0 ? yield* quiesce(ctx, state, alpha, beta, ply, ctx.qd) : evaluate(state, ctx.side);

    let key = null; let hint = null;
    if (ctx.tt) {
      key = ttKey(state);
      const e = ctx.tt.get(key);
      if (e) {
        hint = e.mv;
        if (e.d >= depth) {
          if (e.f === 0) return e.v;
          if (e.f === 1 && e.v >= beta) return e.v;
          if (e.f === 2 && e.v <= alpha) return e.v;
        }
      }
    }
    let moves = genMoves(ctx, state, ply, false);
    let ext = 0;
    if (moves.threatened) {
      // Only an answer to the Mace line can survive: Chief moves, blocks, captures of the carrier.
      moves = moves.filter((m) => m.s >= TACTICAL - 1);
      if (!moves.length) return maxim ? -(ctx.W.WIN - ply - 2) : ctx.W.WIN - ply - 2;
      if (ctx.ext && x < ctx.ext) ext = 1;
    }
    else if (ctx.beam && ply > 0 && moves.length > ctx.beam) moves = moves.filter((m, i) => i < ctx.beam || m.s >= TACTICAL);
    if (hint) { const i = moves.findIndex((m) => moveKey(m.a) === hint); if (i > 0) moves.unshift(moves.splice(i, 1)[0]); }

    const a0 = alpha; const b0 = beta;
    let best = maxim ? -Infinity : Infinity; let bestMove = null;
    for (const m of moves) {
      const r = apply(state, m.a);
      if (r.error) continue;
      const v = yield* alphabeta(ctx, r.state, r.state.pendingSecond || ext ? depth : depth - 1, alpha, beta, ply + 1, ext ? x + 1 : x);
      if (maxim) { if (v > best) { best = v; bestMove = m; } if (best > alpha) alpha = best; }
      else { if (v < best) { best = v; bestMove = m; } if (best < beta) beta = best; }
      if (alpha >= beta) break;
    }
    if (best === Infinity || best === -Infinity) return evaluate(state, ctx.side);
    if (ctx.tt && bestMove) {
      if (ctx.tt.size > 300000) ctx.tt.clear();
      ctx.tt.set(key, { d: depth, v: best, f: best <= a0 ? 2 : best >= b0 ? 1 : 0, mv: moveKey(bestMove.a) });
    }
    return best;
  }

  const LEVELS = {
    // eps: root moves within this many points of the best are treated as equal and picked at random.
    // beam: below the root, quiet moves beyond the best `beam` are not searched (tactical moves always are).
    medium: { fixedDepth: 2, qd: 0, tt: false, ext: 0, beam: 0, eps: 4 },
    hard: { fixedDepth: 0, qd: 2, tt: true, ext: 4, beam: 10, eps: 2 },
  };

  function* searchGen(state0, side, opts, info) {
    const level = LEVELS[opts.level];
    const t0 = now();
    const timeMs = opts.timeMs > 0 ? opts.timeMs : 1500;
    const ctx = {
      side, W: WEIGHTS, rng: makeRng(opts.seed), nodes: 0, deadline: t0 + timeMs,
      qd: level.qd, ext: level.ext, beam: level.beam, tt: level.tt ? new Map() : null,
    };
    // History is not needed by the search and only slows every clone.
    const state = { ...state0, history: [] };

    // A cheap guaranteed fallback: the best-ordered move.
    const rootMoves = genMoves(ctx, state, 0, false).map((m) => ({ a: m.a, s: m.s, v: -Infinity, child: null }));
    let best = rootMoves[0];
    const win = findMaceWin(state);
    if (win) { info.depth = 0; info.score = ctx.W.WIN; return win; }
    for (const m of rootMoves) {
      const r = apply(state, m.a);
      m.child = r.error ? null : r.state;
    }
    const live = rootMoves.filter((m) => m.child);
    info.moves = live.length;
    let depthDone = 0; let finalMoves = null; let finalBest = null; let timedOut = false;
    const maxDepth = level.fixedDepth || 24;
    try {
      for (let depth = 1; depth <= maxDepth; depth++) {
        let bestV = -Infinity;
        for (const m of live) {
          // Window starts below the best so far by eps so that near-equal moves get exact scores.
          const lo = bestV === -Infinity ? -Infinity : bestV - level.eps;
          const child = m.child;
          const nd = child.pendingSecond ? depth : depth - 1;
          const v = yield* alphabeta(ctx, child, nd, lo, Infinity, 1, 0);
          m.nv = v;
          if (v > bestV) bestV = v;
        }
        depthDone = depth;
        for (const m of live) m.v = m.nv;
        finalMoves = live.slice(); finalBest = bestV;
        live.sort((x, y) => y.v - x.v);          // best first next iteration (stable)
        if (Math.abs(bestV) >= ctx.W.WIN - 200) break;   // forced win or loss found
      }
    } catch (e) {
      if (e !== TIMEOUT) throw e;
      timedOut = true;
    }
    info.depth = depthDone; info.nodes = ctx.nodes; info.timedOut = timedOut; info.ms = now() - t0;
    if (!finalMoves) return copyAction(best.a);
    info.score = finalBest;
    const ties = finalMoves.filter((m) => m.v >= finalBest - level.eps);
    best = ties[Math.floor(ctx.rng() * ties.length)];
    return copyAction(best.a);
  }

  // ------------------------------------------------------------------ setup phase

  function setupAction(state, side, level, rng) {
    const shipId = E.nextSetupShip(state);
    const ship = state.ships[shipId];
    const placements = E.legalShipPlacements(state, shipId);
    if (level === 'easy') return { kind: 'place', shipId, cells: placements[Math.floor(rng() * placements.length)] };
    const own = state.pieces[E.CHIEF_ID[side]].pos;
    const enemy = state.pieces[E.CHIEF_ID[E.opponent(side)]].pos;
    const river = side === 'vikings' ? 8 : 4;
    const dist = (a, b) => Math.abs(a[0] - b[0]) + Math.abs(a[1] - b[1]);
    let bestScore = -Infinity; let pick = placements[0];
    for (const cells of placements) {
      let s = rng() * 2;
      if (ship.type === 'longship') {
        // near the centre line, on the river in front of our Hunters, lying along it
        s -= 3 * Math.abs(cells[0][0] - 6) + 2 * Math.abs(cells[0][1] - river);
        if (cells[0][1] === cells[1][1]) s += 2;
      } else {
        // a kingship stays on our side of the board, near our Chief and away from the enemy
        s -= dist(cells[0], own) - 0.3 * dist(cells[0], enemy);
      }
      for (const id in state.ships) {
        const o = state.ships[id];
        if (id === shipId || o.owner === side) continue;
        for (const c of o.cells) for (const d of cells) if (dist(c, d) <= 1) s -= 3;
      }
      if (s > bestScore) { bestScore = s; pick = cells; }
    }
    return { kind: 'place', shipId, cells: pick };
  }

  // ------------------------------------------------------------------------ easy

  function easyAction(state, side, rng, info) {
    const t0 = now();
    const win = findMaceWin(state);
    if (win) { info.score = WEIGHTS.WIN; return win; }
    const occ = E.occupancy(state);
    // Sample the ship moves instead of listing every square of water.
    const all = [];
    const P = state.pieces;
    const th = threatInfo(state, occ, side);
    const enemyChief = hittable(state, P[E.CHIEF_ID[E.opponent(side)]]) ? P[E.CHIEF_ID[E.opponent(side)]] : null;
    for (const id in P) {
      const p = P[id];
      if (p.owner !== side || (state.pendingSecond && id !== state.pendingSecond)) continue;
      for (const to of E.legalMoves(state, id)) all.push({ a: { kind: 'move', pieceId: id, to }, s: moveScore(state, occ, id, p, to, th, enemyChief, side) });
    }
    if (!state.pendingSecond) {
      for (const id in P) if (E.canDrop(state, id)) all.push({ a: { kind: 'drop', pieceId: id }, s: 0 });
      if (E.canReveal(state)) for (const id in P) if (P[id].type === 'hunter' && P[id].owner !== side) all.push({ a: { kind: 'reveal', targetId: id }, s: 4500 });
      for (const shipId in state.ships) {
        if (!E.controls(state, side, shipId)) continue;
        const pl = E.legalShipPlacements(state, shipId);
        for (let k = 0; k < 3 && pl.length; k++) all.push({ a: { kind: 'ship', shipId, cells: pl[Math.floor(rng() * pl.length)] }, s: 0 });
      }
    }
    const oppChief = P[E.CHIEF_ID[E.opponent(side)]];
    const hurry = oppChief && oppChief.ship && state.clock[E.opponent(side)].shipTurns >= 2;
    const weight = (m) => (m.s >= TACTICAL ? 3 : 1);
    const pool = all.map((m) => ({ m, w: weight(m) }));
    let first = null;
    // Forced ship-clock win: the enemy Chief must leave its kingship next turn and cannot.
    if (hurry) {
      for (const { m } of pool) {
        const r = apply(state, m.a);
        if (!r.error && r.state.phase === 'play' && forcedClockLoss(r.state)) { info.score = WEIGHTS.WIN; return copyAction(m.a); }
      }
    }
    const countOwn = (s) => { let n = 0; for (const id in s.pieces) if (s.pieces[id].owner === side) n += 1; return n; };
    const before = countOwn(state);
    const deferred = [];   // moves that lose one of our own pieces to a sandwich: only if nothing else is left
    for (let pass = 0; pass < 2; pass++) {
      if (pass === 1) { for (const m of deferred) pool.push({ m, w: 1 }); deferred.length = 0; }
    while (pool.length) {
      let total = 0; for (const e of pool) total += e.w;
      let x = rng() * total; let k = 0;
      for (; k < pool.length - 1; k++) { x -= pool[k].w; if (x < 0) break; }
      const m = pool.splice(k, 1)[0].m;
      if (!first) first = m;
      const r = apply(state, m.a);
      if (r.error) continue;
      if (r.state.phase === 'over' && r.state.winner !== side) continue;
      if (r.state.phase === 'play' && E.opponent(side) === r.state.turn && findMaceWin(r.state)) continue;
      if (pass === 0 && countOwn(r.state) < before) { deferred.push(m); continue; }
      info.ms = now() - t0;
      return copyAction(m.a);
    }
    }
    info.ms = now() - t0;
    return copyAction(first.a);
  }

  // After our move: the enemy Chief sits on a kingship with two turns used and has no way off.
  function forcedClockLoss(state) {
    const side = state.turn;
    const chief = state.pieces[E.CHIEF_ID[side]];
    if (!chief || !chief.ship || state.clock[side].shipTurns < 2) return false;
    if (findMaceWin(state)) return false;
    const occ = E.occupancy(state);
    return !E.legalMoves(state, E.CHIEF_ID[side]).some((to) => !occ.ship[idx(to[0], to[1])]);
  }

  // ------------------------------------------------------------------ public API

  function normalise(state, side, opts) {
    if (!state || state.phase === 'over') throw new Error('The game is over');
    if (state.turn !== side) throw new Error(`It is not ${side}'s turn`);
    const level = opts && opts.level ? opts.level : 'medium';
    if (level !== 'easy' && level !== 'medium' && level !== 'hard') throw new Error('Unknown level ' + level);
    return { level, timeMs: opts && opts.timeMs > 0 ? opts.timeMs : 1500, seed: opts && Number.isFinite(opts.seed) ? opts.seed : 1 };
  }

  function createSearch(state, side, optsIn) {
    const opts = normalise(state, side, optsIn);
    const info = (optsIn && optsIn.info) || {};
    info.level = opts.level;
    let gen;
    let cancelled = false;
    if (state.phase === 'setup') {
      const rng = makeRng(opts.seed + state.rev * 7919);
      gen = (function* () { yield 0; return setupAction(state, side, opts.level, rng); })();
    } else if (opts.level === 'easy') {
      const rng = makeRng(opts.seed + state.rev * 7919);
      gen = (function* () { yield 0; return easyAction(state, side, rng, info); })();
    } else {
      gen = searchGen(state, side, { ...opts, seed: opts.seed + state.rev * 7919 }, info);
    }
    return {
      info,
      cancel() { cancelled = true; },
      step(sliceMs) {
        if (cancelled) return { done: true, cancelled: true };
        const t0 = now();
        for (;;) {
          const r = gen.next();
          if (r.done) return { done: true, action: r.value, info };
          if (now() - t0 >= sliceMs) return { done: false };
        }
      },
    };
  }

  /** One legal action for `side`. */
  function chooseAction(state, side, opts) {
    const s = createSearch(state, side, opts);
    const r = s.step(Infinity);
    return r.action;
  }

  return { chooseAction, createSearch, evaluate, findMaceWin, WEIGHTS, LEVELS: ['easy', 'medium', 'hard'] };
});
