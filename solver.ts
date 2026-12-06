// Two-phase solver (Kociemba's algorithm) tuned for short solutions.
//
// Phase 1 drives a cube into the subgroup G1 (corners untwisted, edges
// unflipped, the four slice edges in their slice); phase 2 solves inside
// G1 with the ten G1 moves. The search iterates the phase-1 depth
// upward from its lower bound; at each G1 state it runs phase 2 with
// iterative deepening up to the incumbent bound (bestLen - 1 - d1), so
// all work focuses on beating the incumbent. When an incumbent
// improves, the bound tightens in place: phase-1 levels already
// completed were searched with a looser phase-2 bound, which covers
// the tighter one, so progress is monotone and nothing is re-explored.
//
// What makes this version materially stronger than a textbook port:
//
//   1. Phase 1 searches coordinates only (twist/flip/slice transitions
//      from move tables). The cubie state is materialised once per G1
//      state reached, by replaying the phase-1 path, instead of being
//      mutated and undone at every node.
//   2. Moves are tried in order of the child's pruning distance, and
//      G1 children in order of their phase-2 distance, so good totals
//      surface early.
//   3. The search runs on all three G1 axes (UD, FB, RL, via whole-cube
//      rotations) and on the inverse cube: six orientations whose
//      phase splits differ, keeping the shortest verified total.
//   4. Pruning uses combined tables: (twist,slice), (flip,slice) and
//      (twist,flip) for phase 1; (corner-perm,slice-perm) and
//      (edge-perm,slice-perm) for phase 2; plus exact BFS endgame
//      tables (full (twist,flip,slice) near G1, (corner-perm,
//      edge-perm) near solved) that strengthen both bounds near the
//      goal, where most nodes live.
//   5. Phase 2 memoises proven failure bounds in a transposition table
//      shared by every search, so work spent proving one bound is
//      reused at every tighter bound and in every orientation.
//   6. Phase 1 runs on an explicit, resumable stack held in typed
//      arrays: a node slice can stop mid-tree and the next slice
//      continues exactly there, with no re-exploration and no per-node
//      allocation. Work is budgeted in node counts (never the clock,
//      so two runs write identical bytes) and allocated round-robin
//      across cubes and orientations.
//
// Every candidate solution is verified by replaying it on the original
// cube before it can become the incumbent.

import {
  applyMove, BASIC, cloneCube, cpOf, epOf, flipOf, invertCube, invertMoves,
  permFromIndex, rotateCube, sliceOf, slicePermOf, slicePositions,
  solvedCube, solvesCube, twistOf, unrotateMoves, AXIS_ROTATIONS,
} from './cube.ts';

// Edge permutation of each of the 18 moves: after move m, the edge at
// position `to` is the one previously at EP_PERM[m][to]. Lets phase 1
// maintain the full edge arrangement in typed buffers, so a G1 state's
// phase-2 coordinates are read off directly instead of replaying the
// phase-1 path on a cloned cube.
const EP_PERM = [];
for (let m = 0; m < 18; m++) {
  const q = BASIC[(m / 3) | 0].ep;
  let p = q.slice();
  for (let k = 0; k < m % 3; k++) p = p.map((to) => q[to]);
  EP_PERM.push(p);
}

// Phase-2 moves (U U2 U' D D2 D' R2 L2 F2 B2) as move numbers.
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const IN_P2 = new Uint8Array(18);
for (const m of P2_MOVES) IN_P2[m] = 1;
// Opposite faces commute; trying each commuting pair in one canonical
// order only (and never the same face twice running) prunes the tree
// without losing any solution.
const OPP = [3, 4, 5, 0, 1, 2];
// Slice coordinate of the solved cube (combinadic rank of 8,9,10,11).
const SOLVED_SLICE = 494;
const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const IDX10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
const MAXD = 64;

// ------------------------------------------------------------- hash tables

// Open-addressing hash from uint32 keys (stored as key+1; 0 = empty)
// to int8 values, in typed arrays: fast and memory-lean.
function makeU32Hash(capPow) {
  const cap = 1 << capPow;
  return { keys: new Uint32Array(cap), vals: new Int8Array(cap), mask: cap - 1, count: 0, cap };
}
function hashGetU32(h, key) {
  const want = key + 1;
  let i = (Math.imul(key, 2654435761) >>> 0) & h.mask;
  for (;;) {
    const k = h.keys[i];
    if (k === 0) return -1;
    if (k === want) return h.vals[i];
    i = (i + 1) & h.mask;
  }
}
function hashSetU32(h, key, val) {
  const want = key + 1;
  let i = (Math.imul(key, 2654435761) >>> 0) & h.mask;
  for (;;) {
    const k = h.keys[i];
    if (k === 0) { h.keys[i] = want; h.vals[i] = val; h.count++; return; }
    if (k === want) { h.vals[i] = val; return; }
    i = (i + 1) & h.mask;
  }
}

// Same idea for the phase-2 transposition table, whose keys exceed
// 32 bits: float64 keys (exact for integers below 2^53), stored +1.
function makeF64Hash(capPow) {
  const cap = 1 << capPow;
  return { keys: new Float64Array(cap), vals: new Int8Array(cap), mask: cap - 1, count: 0, cap };
}
function hashIdxF64(h, key) {
  const hi = Math.floor(key / 4294967296);
  const lo = key - hi * 4294967296;
  return ((Math.imul(lo, 2654435761) ^ Math.imul(hi, 40503)) >>> 0) & h.mask;
}
function hashGetF64(h, key) {
  const want = key + 1;
  let i = hashIdxF64(h, key);
  for (;;) {
    const k = h.keys[i];
    if (k === 0) return -1;
    if (k === want) return h.vals[i];
    i = (i + 1) & h.mask;
  }
}
function hashSetF64(h, key, val) {
  const want = key + 1;
  let i = hashIdxF64(h, key);
  for (;;) {
    const k = h.keys[i];
    if (k === 0) { h.keys[i] = want; h.vals[i] = val; h.count++; return; }
    if (k === want) { h.vals[i] = val; return; }
    i = (i + 1) & h.mask;
  }
}

// ------------------------------------------------------------ move tables

function buildTwistMove() {
  const t = new Uint16Array(2187 * 18);
  for (let i = 0; i < 2187; i++) {
    const c = solvedCube();
    let v = i, s = 0;
    for (let k = 6; k >= 0; k--) { c.co[k] = v % 3; v = (v / 3) | 0; s += c.co[k]; }
    c.co[7] = (3 - (s % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const d = cloneCube(c);
      applyMove(d, m);
      t[i * 18 + m] = twistOf(d);
    }
  }
  return t;
}

function buildFlipMove() {
  const t = new Uint16Array(2048 * 18);
  for (let i = 0; i < 2048; i++) {
    const c = solvedCube();
    let v = i, s = 0;
    for (let k = 10; k >= 0; k--) { c.eo[k] = v % 2; v = (v / 2) | 0; s += c.eo[k]; }
    c.eo[11] = s % 2;
    for (let m = 0; m < 18; m++) {
      const d = cloneCube(c);
      applyMove(d, m);
      t[i * 18 + m] = flipOf(d);
    }
  }
  return t;
}

function buildSliceMove() {
  const t = new Uint16Array(495 * 18);
  for (let i = 0; i < 495; i++) {
    const pos = slicePositions(i);
    const c = solvedCube();
    let si = 0, oi = 0;
    for (let p = 0; p < 12; p++) c.ep[p] = pos.includes(p) ? 8 + si++ : oi++;
    for (let m = 0; m < 18; m++) {
      const d = cloneCube(c);
      applyMove(d, m);
      t[i * 18 + m] = sliceOf(d);
    }
  }
  return t;
}

function buildCpMove() {
  const t = new Uint16Array(40320 * 18);
  for (let i = 0; i < 40320; i++) {
    const c = solvedCube();
    c.cp = permFromIndex(i, 8);
    for (let m = 0; m < 18; m++) {
      const d = cloneCube(c);
      applyMove(d, m);
      t[i * 18 + m] = cpOf(d);
    }
  }
  return t;
}

function buildEpMove() {
  const t = new Uint16Array(40320 * 10);
  for (let i = 0; i < 40320; i++) {
    const c = solvedCube();
    const p = permFromIndex(i, 8);
    for (let k = 0; k < 8; k++) c.ep[k] = p[k];
    for (let j = 0; j < 10; j++) {
      const d = cloneCube(c);
      applyMove(d, P2_MOVES[j]);
      t[i * 10 + j] = epOf(d);
    }
  }
  return t;
}

function buildSpMove() {
  const t = new Uint8Array(24 * 10);
  for (let i = 0; i < 24; i++) {
    const c = solvedCube();
    const p = permFromIndex(i, 4);
    for (let k = 0; k < 4; k++) c.ep[8 + k] = 8 + p[k];
    for (let j = 0; j < 10; j++) {
      const d = cloneCube(c);
      applyMove(d, P2_MOVES[j]);
      t[i * 10 + j] = slicePermOf(d);
    }
  }
  return t;
}

// --------------------------------------------------------- pruning tables

/** BFS distances over a pair of coordinates (state = a*sizeB + b). */
function buildPrunePair(sizeA, sizeB, nMoves, tableA, strideA, idxA, tableB, strideB, idxB, startA, startB) {
  const size = sizeA * sizeB;
  const prun = new Int8Array(size).fill(-1);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  const start = startA * sizeB + startB;
  prun[start] = 0;
  queue[tail++] = start;
  while (head < tail) {
    const cur = queue[head++];
    const nd = prun[cur] + 1;
    const a = (cur / sizeB) | 0, b = cur - a * sizeB;
    const baseA = a * strideA, baseB = b * strideB;
    for (let j = 0; j < nMoves; j++) {
      const nxt = tableA[baseA + idxA[j]] * sizeB + tableB[baseB + idxB[j]];
      if (prun[nxt] < 0) { prun[nxt] = nd; queue[tail++] = nxt; }
    }
  }
  return prun;
}

/**
 * Exact phase-1 distances near G1: BFS over (twist, flip, slice) from
 * the G1 coordinate, a few levels deep. States inside the table get
 * their true distance (stronger than any pair table); states outside
 * fall back to the pair tables. Key: (twist*2048 + flip)*495 + slice.
 */
function buildP1Exact(twistMove, flipMove, sliceMove) {
  const DEPTH = 7;
  const h = makeU32Hash(24);
  hashSetU32(h, SOLVED_SLICE, 0);
  let frontier = [SOLVED_SLICE];
  for (let d = 1; d <= DEPTH; d++) {
    const next = [];
    for (const key of frontier) {
      const slice = key % 495;
      const tf = (key / 495) | 0;
      const flip = tf % 2048;
      const twist = (tf / 2048) | 0;
      const tB = twist * 18, fB = flip * 18, sB = slice * 18;
      for (let m = 0; m < 18; m++) {
        const nk = (twistMove[tB + m] * 2048 + flipMove[fB + m]) * 495 + sliceMove[sB + m];
        if (hashGetU32(h, nk) < 0) { hashSetU32(h, nk, d); next.push(nk); }
      }
    }
    frontier = next;
  }
  return h;
}

/**
 * Exact (corner-perm, edge-perm) projected phase-2 distances near the
 * solved state: BFS over (cp, ep) under the ten phase-2 moves. The
 * projection ignores slice-perm, so its distance never exceeds the
 * true phase-2 distance and is a valid lower bound; near the goal it
 * is far stronger than the pair tables. Key: cp*40320 + ep.
 */
function buildP2Exact(cpMove, epMove) {
  const DEPTH = 8;
  const h = makeU32Hash(23);
  hashSetU32(h, 0, 0);
  let frontier = [0];
  for (let d = 1; d <= DEPTH; d++) {
    const next = [];
    for (const key of frontier) {
      const ep = key % 40320;
      const cp = (key / 40320) | 0;
      const cB = cp * 18, eB = ep * 10;
      for (let j = 0; j < 10; j++) {
        const nk = cpMove[cB + P2_MOVES[j]] * 40320 + epMove[eB + j];
        if (hashGetU32(h, nk) < 0) { hashSetU32(h, nk, d); next.push(nk); }
      }
    }
    frontier = next;
  }
  return h;
}

export function buildTables() {
  const twistMove = buildTwistMove();
  const flipMove = buildFlipMove();
  const sliceMove = buildSliceMove();
  const cpMove = buildCpMove();
  const epMove = buildEpMove();
  const spMove = buildSpMove();
  const twistSlicePrun = buildPrunePair(2187, 495, 18, twistMove, 18, ALL18, sliceMove, 18, ALL18, 0, SOLVED_SLICE);
  const flipSlicePrun = buildPrunePair(2048, 495, 18, flipMove, 18, ALL18, sliceMove, 18, ALL18, 0, SOLVED_SLICE);
  const twistFlipPrun = buildPrunePair(2187, 2048, 18, twistMove, 18, ALL18, flipMove, 18, ALL18, 0, 0);
  const cpSlicePrun = buildPrunePair(40320, 24, 10, cpMove, 18, P2_MOVES, spMove, 10, IDX10, 0, 0);
  const epSlicePrun = buildPrunePair(40320, 24, 10, epMove, 10, IDX10, spMove, 10, IDX10, 0, 0);
  const p1Exact = buildP1Exact(twistMove, flipMove, sliceMove);
  const p2Exact = buildP2Exact(cpMove, epMove);
  return {
    twistMove, flipMove, sliceMove, cpMove, epMove, spMove,
    twistSlicePrun, flipSlicePrun, twistFlipPrun, cpSlicePrun, epSlicePrun,
    p1Exact, p2Exact,
  };
}

// ------------------------------------------------------------------ solver

export class Solver {
  constructor() {
    this.T = buildTables();
    this.path = new Int8Array(MAXD);
    // Phase-2 failure memo, shared by every search: key packs
    // (cp, ep, sp, lastFace); value is a proven lower bound on the
    // state's phase-2 distance. Insertion stops at a fixed load so
    // behaviour stays deterministic and memory bounded.
    this.tt2 = makeF64Hash(23);
    // Phase-2 candidate buffers, one row of 10 per depth.
    this.p2M = new Int8Array(MAXD * 10);
    this.p2Cp = new Int32Array(MAXD * 10);
    this.p2Ep = new Int32Array(MAXD * 10);
    this.p2Sp = new Int8Array(MAXD * 10);
    this.p2D = new Int8Array(MAXD * 10);
  }

  dist1(twist, flip, slice) {
    const T = this.T;
    let d = T.twistSlicePrun[twist * 495 + slice];
    const b = T.flipSlicePrun[flip * 495 + slice];
    if (b > d) d = b;
    const e = T.twistFlipPrun[twist * 2048 + flip];
    if (e > d) d = e;
    const exact = hashGetU32(T.p1Exact, (twist * 2048 + flip) * 495 + slice);
    if (exact > d) d = exact;
    return d;
  }

  dist2(cp, ep, sp) {
    const T = this.T;
    let d = T.cpSlicePrun[cp * 24 + sp];
    const b = T.epSlicePrun[ep * 24 + sp];
    if (b > d) d = b;
    const exact = hashGetU32(T.p2Exact, cp * 40320 + ep);
    if (exact > d) d = exact;
    return d;
  }

  /**
   * Create a search job for one cube: six orientations (3 axes x
   * normal/inverse) sharing one incumbent. Each orientation iterates
   * its phase-1 depth level upward from its lower bound; phase 2 at a
   * G1 state is bounded by bestLen - 1 - d1. `lowerBound` is a valid
   * lower bound on the optimal length: the max over axes of the
   * phase-1 distance, since every solution's first G1 prefix on any
   * axis is at least that long.
   */
  newJob(cube) {
    const orientations = [];
    let lowerBound = 0;
    for (let axis = 0; axis < 3; axis++) {
      const rotated = rotateCube(cube, AXIS_ROTATIONS[axis]);
      const d1 = this.dist1(twistOf(rotated), flipOf(rotated), sliceOf(rotated));
      if (d1 > lowerBound) lowerBound = d1;
      for (let inv = 0; inv < 2; inv++) {
        const oc = inv ? invertCube(rotated) : rotated;
        const tw = twistOf(oc), fl = flipOf(oc), sl = sliceOf(oc);
        orientations.push({
          axis, inv: inv === 1, cube: oc,
          twist0: tw, flip0: fl, slice0: sl,
          d1level: this.dist1(tw, fl, sl),
          sp: 0, proven: false, st: null,
        });
      }
    }
    return {
      cube, orientations, lowerBound,
      best: null, bestLen: 31, nodes: 0, done: false,
      verifyFails: 0, g1states: 0,
    };
  }

  /** Map an orientation-space solution back and verify it on the original. */
  acceptCandidate(job, o, moves) {
    let mapped = o.inv ? invertMoves(moves) : moves.slice();
    mapped = unrotateMoves(mapped, AXIS_ROTATIONS[o.axis]);
    if (mapped.length >= job.bestLen) return false;
    if (!solvesCube(job.cube, mapped)) { job.verifyFails++; return false; }
    job.best = mapped;
    job.bestLen = mapped.length;
    // Orientation stacks are NOT reset: phase-1 levels already
    // completed were searched with a looser phase-2 bound, which
    // covers the tighter one, and the current level simply continues
    // with the new bound. Progress is monotone.
    if (job.bestLen <= job.lowerBound) job.done = true;
    return true;
  }

  /**
   * Advance one orientation by up to `cap` nodes, resuming its
   * phase-1 stack where the last slice stopped. Returns nodes used.
   * Sets o.proven when every phase-1 level below the incumbent bound
   * is exhausted. Returns early when a solution beats the incumbent.
   */
  runOrientation(job, o, cap) {
    const T = this.T;
    const path = this.path;
    const twistMove = T.twistMove, flipMove = T.flipMove, sliceMove = T.sliceMove;
    const cpMove = T.cpMove, epMove = T.epMove, spMove = T.spMove;
    const tsPrun = T.twistSlicePrun, fsPrun = T.flipSlicePrun, tfPrun = T.twistFlipPrun;
    const csPrun = T.cpSlicePrun, esPrun = T.epSlicePrun;
    const p1Exact = T.p1Exact, p2Exact = T.p2Exact;
    const tt2 = this.tt2;
    const p2M = this.p2M, p2Cp = this.p2Cp, p2Ep = this.p2Ep, p2Sp = this.p2Sp, p2D = this.p2D;
    let used = 0;
    let cut = false;
    const self = this;

    if (o.st === null) {
      o.st = {
        twist: new Int32Array(MAXD), flip: new Int32Array(MAXD), slice: new Int32Array(MAXD),
        lastFace: new Int8Array(MAXD), lastMove: new Int8Array(MAXD),
        kidIdx: new Int8Array(MAXD), kidCount: new Int8Array(MAXD),
        kidsReady: new Uint8Array(MAXD), g1done: new Uint8Array(MAXD),
        g1ready: new Uint8Array(MAXD),
        cp: new Int32Array(MAXD), ep: new Int32Array(MAXD),
        sp: new Int8Array(MAXD), d2: new Int8Array(MAXD),
        epArr: new Int8Array(MAXD * 12),
        kM: new Int8Array(MAXD * 18), kTwist: new Int32Array(MAXD * 18),
        kFlip: new Int32Array(MAXD * 18), kSlice: new Int32Array(MAXD * 18),
        kCd: new Int8Array(MAXD * 18), kCp: new Int32Array(MAXD * 18),
        kEp: new Int32Array(MAXD * 18), kSp: new Int8Array(MAXD * 18),
        kD2: new Int8Array(MAXD * 18),
      };
    }
    const st = o.st;
    const p1Keys = p1Exact.keys, p1Vals = p1Exact.vals, p1Mask = p1Exact.mask;
    const p2Keys = p2Exact.keys, p2Vals = p2Exact.vals, p2Mask = p2Exact.mask;
    const ttKeys = tt2.keys, ttVals = tt2.vals, ttMask = tt2.mask;
    const epScratch = new Int8Array(12);

    function dist2Inline(cp, ep, sp, limit) {
      let d = csPrun[cp * 24 + sp];
      const b = esPrun[ep * 24 + sp];
      if (b > d) d = b;
      if (d <= limit && d <= 8) {
        const key = cp * 40320 + ep;
        const want = key + 1;
        let i = (Math.imul(key, 2654435761) >>> 0) & p2Mask;
        for (;;) {
          const k = p2Keys[i];
          if (k === 0) break;
          if (k === want) { if (p2Vals[i] > d) d = p2Vals[i]; break; }
          i = (i + 1) & p2Mask;
        }
      }
      return d;
    }

    // Phase-2 coordinates from a full edge arrangement at `base`.
    function epCoordOf(base) {
      let idx = 0;
      for (let i = 0; i < 8; i++) {
        let cnt = 0;
        const v = st.epArr[base + i];
        for (let j = i + 1; j < 8; j++) if (st.epArr[base + j] < v) cnt++;
        idx += cnt * [5040, 720, 120, 24, 6, 2, 1, 1][i];
      }
      return idx;
    }
    function spCoordOf(base) {
      const a = st.epArr[base + 8] - 8, b = st.epArr[base + 9] - 8, c = st.epArr[base + 10] - 8, d = st.epArr[base + 11] - 8;
      return (b < a ? 1 : 0) * 6 + (c < a ? 1 : 0) * 6 + (d < a ? 1 : 0) * 6 +
        ((c < b ? 1 : 0) + (d < b ? 1 : 0)) * 2 + (d < c ? 1 : 0);
    }

    // Phase-2 DFS at a fixed remaining depth: returns the solution
    // length found (<= togo; solved-at-entry counts as 0), or -1.
    function phase2(cp, ep, sp, depth, togo, lastFace, curDist) {
      if (++used > cap) { cut = true; return -1; }
      if (curDist === 0) return 0;
      if (curDist > togo) return -1;
      const cpEp = cp * 40320 + ep;
      const key = (cpEp * 24 + sp) * 7 + lastFace;
      const want = key + 1;
      let ti = ((Math.imul(cpEp, 2654435761) ^ Math.imul(sp * 7 + lastFace, 40503)) >>> 0) & ttMask;
      let memo = -1;
      for (;;) {
        const k = ttKeys[ti];
        if (k === 0) break;
        if (k === want) { memo = ttVals[ti]; break; }
        ti = (ti + 1) & ttMask;
      }
      if (memo > togo) return -1;
      const base = depth * 10;
      let n = 0;
      const cBase = cp * 18, eBase = ep * 10, sBase = sp * 10;
      for (let j = 0; j < 10; j++) {
        const m = P2_MOVES[j];
        const face = (m / 3) | 0;
        if (face === lastFace) continue;
        if (face === OPP[lastFace] && face < lastFace) continue;
        const ncp = cpMove[cBase + m];
        const nep = epMove[eBase + j];
        const nsp = spMove[sBase + j];
        const nd = dist2Inline(ncp, nep, nsp, togo - 1);
        if (nd > togo - 1) continue;
        p2M[base + n] = m; p2Cp[base + n] = ncp; p2Ep[base + n] = nep; p2Sp[base + n] = nsp; p2D[base + n] = nd;
        n++;
      }
      for (let i = 1; i < n; i++) {
        const m = p2M[base + i], a = p2Cp[base + i], b = p2Ep[base + i], c = p2Sp[base + i], d = p2D[base + i];
        let k = i - 1;
        while (k >= 0 && (p2D[base + k] > d || (p2D[base + k] === d && p2M[base + k] > m))) {
          p2M[base + k + 1] = p2M[base + k]; p2Cp[base + k + 1] = p2Cp[base + k];
          p2Ep[base + k + 1] = p2Ep[base + k]; p2Sp[base + k + 1] = p2Sp[base + k]; p2D[base + k + 1] = p2D[base + k];
          k--;
        }
        p2M[base + k + 1] = m; p2Cp[base + k + 1] = a; p2Ep[base + k + 1] = b; p2Sp[base + k + 1] = c; p2D[base + k + 1] = d;
      }
      for (let i = 0; i < n; i++) {
        path[depth] = p2M[base + i];
        const r = phase2(p2Cp[base + i], p2Ep[base + i], p2Sp[base + i], depth + 1, togo - 1, (p2M[base + i] / 3) | 0, p2D[base + i]);
        if (r >= 0) return r + 1;
        if (cut) return -1;
      }
      if (memo < togo + 1) {
        if (memo < 0) {
          if (tt2.count >= tt2.cap * 0.7) return -1;
          ttKeys[ti] = want; // ti already sits on the empty slot
          tt2.count++;
        }
        ttVals[ti] = togo + 1;
      }
      return -1;
    }

    // Read a G1 frame's phase-2 coordinates off its maintained cubie
    // state. Charged a flat 2 nodes (two Lehmer codes).
    function readG1Coords(depth) {
      used += 2;
      if (used > cap) { cut = true; return false; }
      const base = depth * 12;
      st.ep[depth] = epCoordOf(base);
      st.sp[depth] = spCoordOf(base);
      st.d2[depth] = dist2Inline(st.cp[depth], st.ep[depth], st.sp[depth], 99);
      st.g1ready[depth] = 1;
      job.g1states++;
      return true;
    }

    // Try phase 2 at the G1 frame at `depth`: iterative deepening on
    // the phase-2 depth from its lower bound to the incumbent bound's
    // remainder. Returns true when a solution was accepted.
    function tryG1(depth) {
      const d2min = st.d2[depth];
      const last = depth === 0 ? 6 : (path[depth - 1] / 3) | 0;
      for (let d2 = d2min; depth + d2 < job.bestLen; d2++) {
        const r = phase2(st.cp[depth], st.ep[depth], st.sp[depth], depth, d2, last, d2min);
        if (r >= 0) return self.acceptCandidate(job, o, Array.from(path.subarray(0, depth + r)));
        if (cut) return false;
      }
      return false;
    }

    // Generate and order the children of the frame at `depth` for the
    // orientation's current phase-1 level: a child survives only when
    // its distance fits the remaining depth, which forces the search
    // toward G1. Children landing exactly on the level depth are G1
    // states; they are materialised now so siblings can be ordered by
    // phase-2 distance. A cut mid-generation leaves kidsReady unset
    // and generation is redone on resume (cheap, deterministic).
    function genKids(depth) {
      const togo = o.d1level - depth;
      if (togo <= 0) { st.kidCount[depth] = 0; st.kidsReady[depth] = 1; return; }
      const twist = st.twist[depth], flip = st.flip[depth], slice = st.slice[depth];
      const lastFace = st.lastFace[depth];
      const cpHere = st.cp[depth];
      const base = depth * 18;
      const tBase = twist * 18, fBase = flip * 18, sBase = slice * 18, cBase = cpHere * 18;
      const lim = togo - 1;
      let n = 0;
      for (let m = 0; m < 18; m++) {
        const face = (m / 3) | 0;
        if (face === lastFace) continue;
        if (face === OPP[lastFace] && face < lastFace) continue;
        const ct = twistMove[tBase + m];
        const cs = sliceMove[sBase + m];
        let cd = tsPrun[ct * 495 + cs];
        if (cd > lim) continue;
        const cf = flipMove[fBase + m];
        const b = fsPrun[cf * 495 + cs];
        if (b > cd) cd = b;
        if (cd > lim) continue;
        const e = tfPrun[ct * 2048 + cf];
        if (e > cd) cd = e;
        if (cd > lim) continue;
        if (cd <= 7) {
          const key = (ct * 2048 + cf) * 495 + cs;
          const want = key + 1;
          let i = (Math.imul(key, 2654435761) >>> 0) & p1Mask;
          for (;;) {
            const k = p1Keys[i];
            if (k === 0) break;
            if (k === want) { cd = p1Vals[i]; break; }
            i = (i + 1) & p1Mask;
          }
          if (cd > lim) continue;
        }
        st.kM[base + n] = m; st.kTwist[base + n] = ct; st.kFlip[base + n] = cf; st.kSlice[base + n] = cs;
        st.kCd[base + n] = cd; st.kCp[base + n] = cpMove[cBase + m]; st.kEp[base + n] = -1; st.kD2[base + n] = 99;
        n++;
      }
      if (togo === 1) {
        const epBase = depth * 12;
        for (let i = 0; i < n; i++) {
          if (IN_P2[st.kM[base + i]]) continue; // canonical: covered by a shorter level
          used += 2;
          if (used > cap) { cut = true; return; }
          const perm = EP_PERM[st.kM[base + i]];
          for (let to = 0; to < 12; to++) epScratch[to] = st.epArr[epBase + perm[to]];
          // Lehmer codes of the child's edge arrangement (in G1).
          let epIdx = 0;
          for (let a = 0; a < 8; a++) {
            let cnt = 0;
            const v = epScratch[a];
            for (let j = a + 1; j < 8; j++) if (epScratch[j] < v) cnt++;
            epIdx += cnt * [5040, 720, 120, 24, 6, 2, 1, 1][a];
          }
          const sa = epScratch[8] - 8, sb = epScratch[9] - 8, sc = epScratch[10] - 8, sd = epScratch[11] - 8;
          const spIdx = ((sb < sa ? 1 : 0) + (sc < sa ? 1 : 0) + (sd < sa ? 1 : 0)) * 6 +
            ((sc < sb ? 1 : 0) + (sd < sb ? 1 : 0)) * 2 + (sd < sc ? 1 : 0);
          st.kEp[base + i] = epIdx; st.kSp[base + i] = spIdx;
          st.kD2[base + i] = dist2Inline(st.kCp[base + i], epIdx, spIdx, 99);
          job.g1states++;
        }
      }
      for (let i = 1; i < n; i++) {
        const m = st.kM[base + i], tw = st.kTwist[base + i], fl = st.kFlip[base + i], sl = st.kSlice[base + i];
        const cd = st.kCd[base + i], cp = st.kCp[base + i], ep = st.kEp[base + i], sp = st.kSp[base + i], d2 = st.kD2[base + i];
        let k = i - 1;
        while (k >= 0 && (st.kCd[base + k] > cd ||
          (st.kCd[base + k] === cd && (st.kD2[base + k] > d2 || (st.kD2[base + k] === d2 && st.kM[base + k] > m))))) {
          st.kM[base + k + 1] = st.kM[base + k]; st.kTwist[base + k + 1] = st.kTwist[base + k];
          st.kFlip[base + k + 1] = st.kFlip[base + k]; st.kSlice[base + k + 1] = st.kSlice[base + k];
          st.kCd[base + k + 1] = st.kCd[base + k]; st.kCp[base + k + 1] = st.kCp[base + k];
          st.kEp[base + k + 1] = st.kEp[base + k]; st.kSp[base + k + 1] = st.kSp[base + k]; st.kD2[base + k + 1] = st.kD2[base + k];
          k--;
        }
        st.kM[base + k + 1] = m; st.kTwist[base + k + 1] = tw; st.kFlip[base + k + 1] = fl; st.kSlice[base + k + 1] = sl;
        st.kCd[base + k + 1] = cd; st.kCp[base + k + 1] = cp; st.kEp[base + k + 1] = ep; st.kSp[base + k + 1] = sp; st.kD2[base + k + 1] = d2;
      }
      st.kidCount[depth] = n;
      st.kidsReady[depth] = 1;
    }

    // Write the frame at `depth` for the state reached by `lastMove`
    // (path[depth-1] already set), maintaining the corner-perm
    // coordinate and the full edge arrangement from the parent frame.
    // preEp >= 0 carries a G1 child's phase-2 coordinates from the
    // parent's generation. Only frames landing exactly on the level
    // depth run phase 2; G1 states met earlier along a path were
    // handled at their own (shorter) level with a looser bound.
    function makeFrame(depth, twist, flip, slice, lastFace, lastMove, cpCoord, preEp, preSp, preD2) {
      st.twist[depth] = twist; st.flip[depth] = flip; st.slice[depth] = slice;
      st.lastFace[depth] = lastFace; st.lastMove[depth] = lastMove;
      st.kidIdx[depth] = 0; st.kidsReady[depth] = 0; st.g1done[depth] = 0; st.g1ready[depth] = 0;
      st.cp[depth] = cpCoord; st.d2[depth] = 99;
      const epBase = depth * 12;
      if (depth === 0) {
        for (let i = 0; i < 12; i++) st.epArr[epBase + i] = o.cube.ep[i];
      } else {
        const perm = EP_PERM[lastMove];
        const pBase = (depth - 1) * 12;
        for (let to = 0; to < 12; to++) st.epArr[epBase + to] = st.epArr[pBase + perm[to]];
      }
      if (depth === o.d1level && twist === 0 && flip === 0 && slice === SOLVED_SLICE &&
          (depth === 0 || !IN_P2[lastMove])) {
        if (preEp >= 0) {
          st.ep[depth] = preEp; st.sp[depth] = preSp; st.d2[depth] = preD2; st.g1ready[depth] = 1;
        } else {
          readG1Coords(depth);
        }
      } else {
        st.g1done[depth] = 1;
      }
      genKids(depth);
    }

    while (used < cap) {
      if (o.d1level >= job.bestLen) { o.proven = true; break; }
      if (o.sp === 0) {
        makeFrame(0, o.twist0, o.flip0, o.slice0, 6, -1, cpOf(o.cube), -1, 0, 99);
        o.sp = 1;
        if (cut) break;
      }
      // Restore the path prefix for the resumed stack.
      for (let i = 1; i < o.sp; i++) path[i - 1] = st.lastMove[i];
      while (o.sp > 0) {
        if (used >= cap) break;
        const depth = o.sp - 1;
        if (!st.kidsReady[depth]) {
          genKids(depth);
          if (cut) break;
          continue;
        }
        if (!st.g1done[depth]) {
          st.g1done[depth] = 1;
          if (!st.g1ready[depth] && !readG1Coords(depth)) { st.g1done[depth] = 0; break; }
          if (tryG1(depth)) { job.nodes += used; return used; }
          if (cut) { st.g1done[depth] = 0; break; }
          continue;
        }
        if (st.kidIdx[depth] >= st.kidCount[depth]) { o.sp--; continue; }
        const base = depth * 18;
        const i = st.kidIdx[depth]++;
        used++;
        path[depth] = st.kM[base + i];
        makeFrame(depth + 1, st.kTwist[base + i], st.kFlip[base + i], st.kSlice[base + i],
          (st.kM[base + i] / 3) | 0, st.kM[base + i],
          st.kCp[base + i], st.kEp[base + i], st.kSp[base + i], st.kD2[base + i]);
        o.sp = depth + 2;
        if (cut) break;
      }
      if (cut || used >= cap) break;
      if (o.sp === 0) o.d1level++;
      else break;
    }
    if (o.d1level >= job.bestLen) o.proven = true;
    job.nodes += used;
    return used;
  }

  /**
   * Advance a job by up to `slice` nodes, cycling its orientations.
   * Sets job.done when every orientation is proven (the incumbent is
   * then optimal) or the incumbent meets the lower bound.
   */
  runJob(job, slice) {
    let remaining = slice;
    let quantum = 500000;
    while (remaining > 0 && !job.done) {
      let progressed = false;
      for (const o of job.orientations) {
        if (remaining <= 0) break;
        if (o.proven) continue;
        progressed = true;
        const used = this.runOrientation(job, o, Math.min(quantum, remaining));
        remaining -= used;
        if (job.done) break;
      }
      if (!progressed) break;
      quantum *= 2;
      if (job.orientations.every((o) => o.proven)) job.done = true;
    }
    if (job.orientations.every((o) => o.proven)) job.done = true;
    return slice - remaining;
  }

  /**
   * Guaranteed first solution: the UD orientation with no node cap.
   * Two-phase search is complete (phase 1 reaches G1 within 12 moves,
   * phase 2 solves G1 within 18), so this always returns a valid
   * solution. Used only if the budgeted search somehow produced none.
   */
  solveGuaranteed(cube) {
    const job = this.newJob(cube);
    const o = job.orientations[0];
    this.runOrientation(job, o, Number.MAX_SAFE_INTEGER);
    if (job.best === null) throw new Error('two-phase search found no solution');
    return job.best;
  }
}
