// Cubie model of the 3x3x3 cube in Kociemba's numbering, matching the
// competition kit's generator/subject/cube.mjs exactly: faces U R F D L B,
// corners URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB
// FR FL BL BR. A move number is face*3 + power (0 quarter, 1 half,
// 2 counter-quarter) in the half-turn metric. Plain JavaScript in a .ts
// file; Node 22 runs it as-is (erasable syntax only).
//
// Beyond the basic model this file carries the coordinate helpers the
// solver searches over, whole-cube rotations (for the three G1 axes) and
// the group inverse (for inverse-cube search). Rotations are built from
// 3D facelet geometry derived from the kit's net drawing, and every
// solution they help produce is re-verified against the original cube
// before it is accepted, so a convention slip can only lose a candidate,
// never emit a wrong answer.

export const FACES = 'URFDLB';
export const MOVE_NAMES = [
  'U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'",
  'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'",
];

// The six clockwise quarter turns. cp[to] names the corner cubie that
// moves into position `to`; co[to] is the twist it gains there. Edges
// likewise with eo[to] the flip gained. (cubejs's Cube.moves.)
export const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Per-face 4-cycles derived from BASIC: a quarter turn of face f sends
// the cubie at cycle[k+1] to cycle[k], adding the listed orientation
// delta at cycle[k]. Lets applyMove run allocation-free.
function deriveCycles() {
  const out = [];
  for (let f = 0; f < 6; f++) {
    const b = BASIC[f];
    const cyc = (perm, n) => {
      const moved = [];
      for (let to = 0; to < n; to++) if (perm[to] !== to) moved.push(to);
      const c = [moved[0]];
      for (let k = 1; k < 4; k++) c.push(perm[c[k - 1]]);
      return c;
    };
    const cc = cyc(b.cp, 8), ec = cyc(b.ep, 12);
    out.push({
      cp: cc, co: cc.map((p) => b.co[p]),
      ep: ec, eo: ec.map((p) => b.eo[p]),
    });
  }
  return out;
}
const CYC = deriveCycles();

export function solvedCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

export function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}

function quarterTurn(c, face) {
  const y = CYC[face];
  const cp = c.cp, co = c.co, ep = c.ep, eo = c.eo;
  const a = y.cp[0], b = y.cp[1], d = y.cp[2], e = y.cp[3];
  let t = cp[a]; cp[a] = cp[b]; cp[b] = cp[d]; cp[d] = cp[e]; cp[e] = t;
  t = co[a];
  co[a] = (co[b] + y.co[0]) % 3; co[b] = (co[d] + y.co[1]) % 3;
  co[d] = (co[e] + y.co[2]) % 3; co[e] = (t + y.co[3]) % 3;
  const p = y.ep[0], q = y.ep[1], r = y.ep[2], s = y.ep[3];
  t = ep[p]; ep[p] = ep[q]; ep[q] = ep[r]; ep[r] = ep[s]; ep[s] = t;
  t = eo[p];
  eo[p] = (eo[q] + y.eo[0]) & 1; eo[q] = (eo[r] + y.eo[1]) & 1;
  eo[r] = (eo[s] + y.eo[2]) & 1; eo[s] = (t + y.eo[3]) & 1;
}

/** Apply move number m to cube c, in place. */
export function applyMove(c, m) {
  const face = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) quarterTurn(c, face);
}

export function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

/** True when applying `moves` to a copy of `cube` solves it. */
export function solvesCube(cube, moves) {
  const c = cloneCube(cube);
  for (let i = 0; i < moves.length; i++) applyMove(c, moves[i]);
  return isSolved(c);
}

// ------------------------------------------------------------- facelets

const fIdx = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fIdx('U', 9), fIdx('R', 1), fIdx('F', 3)], [fIdx('U', 7), fIdx('F', 1), fIdx('L', 3)],
  [fIdx('U', 1), fIdx('L', 1), fIdx('B', 3)], [fIdx('U', 3), fIdx('B', 1), fIdx('R', 3)],
  [fIdx('D', 3), fIdx('F', 9), fIdx('R', 7)], [fIdx('D', 1), fIdx('L', 9), fIdx('F', 7)],
  [fIdx('D', 7), fIdx('B', 9), fIdx('L', 7)], [fIdx('D', 9), fIdx('R', 9), fIdx('B', 7)],
];
const EDGE_FACELET = [
  [fIdx('U', 6), fIdx('R', 2)], [fIdx('U', 8), fIdx('F', 2)], [fIdx('U', 4), fIdx('L', 2)], [fIdx('U', 2), fIdx('B', 2)],
  [fIdx('D', 6), fIdx('R', 8)], [fIdx('D', 2), fIdx('F', 8)], [fIdx('D', 4), fIdx('L', 8)], [fIdx('D', 8), fIdx('B', 8)],
  [fIdx('F', 6), fIdx('R', 4)], [fIdx('F', 4), fIdx('L', 6)], [fIdx('B', 6), fIdx('L', 4)], [fIdx('B', 4), fIdx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

export function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++)
    out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++)
    out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

/** Parse a 54-letter facelet string, or null when it names no cube. */
export function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j; c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

// ------------------------------------------------------------ coordinates

export const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

export function cnk(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i > n - k; i--, j++) { s *= i; s /= j; }
  return s;
}

/** Corner twist 0..2186: base-3 digits of co[0..6]. */
export function twistOf(c) {
  let t = 0;
  for (let i = 0; i < 7; i++) t = t * 3 + c.co[i];
  return t;
}

/** Edge flip 0..2047: bits of eo[0..10]. */
export function flipOf(c) {
  let f = 0;
  for (let i = 0; i < 11; i++) f = f * 2 + c.eo[i];
  return f;
}

/** Slice 0..494: combinadic rank of the positions holding slice edges 8..11. */
export function sliceOf(c) {
  let a = -1, b = -1, d = -1, e = -1;
  for (let i = 0; i < 12; i++) {
    if (c.ep[i] >= 8) {
      if (a < 0) a = i; else if (b < 0) b = i; else if (d < 0) d = i; else e = i;
    }
  }
  return cnk(a, 1) + cnk(b, 2) + cnk(d, 3) + cnk(e, 4);
}

/** Lehmer-code rank of a permutation of 0..n-1. */
export function permIndex(p) {
  let idx = 0;
  const n = p.length;
  for (let i = 0; i < n; i++) {
    let cnt = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++;
    idx += cnt * FACT[n - 1 - i];
  }
  return idx;
}

export function cpOf(c) { return permIndex(c.cp); }

/** U/D edge permutation 0..40319; meaningful in G1 (ep[0..7] permutes 0..7). */
export function epOf(c) {
  return permIndex([c.ep[0], c.ep[1], c.ep[2], c.ep[3], c.ep[4], c.ep[5], c.ep[6], c.ep[7]]);
}

/** Slice-edge permutation 0..23; meaningful in G1. */
export function slicePermOf(c) {
  return permIndex([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]);
}

export function permFromIndex(idx, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const out = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    out[i] = avail.splice(q, 1)[0];
  }
  return out;
}

/** Ascending positions of the slice edges for a slice coordinate. */
export function slicePositions(idx) {
  const pos = new Array(4);
  for (let k = 4; k >= 1; k--) {
    let c = k - 1;
    while (cnk(c + 1, k) <= idx) c++;
    pos[k - 1] = c;
    idx -= cnk(c, k);
  }
  return pos;
}

// ------------------------------------------------------- inverse + rotate

/** Group inverse of a cube. */
export function invertCube(c) {
  const inv = solvedCube();
  for (let i = 0; i < 8; i++) {
    inv.cp[c.cp[i]] = i;
    inv.co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    inv.ep[c.ep[i]] = i;
    inv.eo[c.ep[i]] = c.eo[i];
  }
  return inv;
}

/** Inverse of a move sequence: reversed order, each move inverted. */
export function invertMoves(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    out[i] = m - (m % 3) + (2 - (m % 3));
  }
  return out;
}

// Facelet geometry for rotations. Coordinates: x toward R, y toward U,
// z toward F. Each facelet gets a cubie position and an outward normal,
// following the kit's net (U up for R/F/L/B, F at the bottom of U's
// picture and at the top of D's).
function faceletGeometry() {
  const pos = new Array(54), nor = new Array(54);
  const put = (face, r, c, p, n) => { const i = 9 * face + 3 * r + c; pos[i] = p; nor[i] = n; };
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    put(0, r, c, [c - 1, 1, r - 1], [0, 1, 0]);        // U: rows B->F, cols L->R
    put(1, r, c, [1, 1 - r, 1 - c], [1, 0, 0]);        // R: cols F->B
    put(2, r, c, [c - 1, 1 - r, 1], [0, 0, 1]);        // F: cols L->R
    put(3, r, c, [c - 1, -1, 1 - r], [0, -1, 0]);      // D: rows F->B, cols L->R
    put(4, r, c, [-1, 1 - r, c - 1], [-1, 0, 0]);      // L: cols B->F
    put(5, r, c, [1 - c, 1 - r, -1], [0, 0, -1]);      // B: cols R->L
  }
  return { pos, nor };
}

// Face index by normal direction.
const FACE_OF_DIR = new Map([
  ['0,1,0', 0], ['1,0,0', 1], ['0,0,1', 2],
  ['0,-1,0', 3], ['-1,0,0', 4], ['0,0,-1', 5],
]);

/**
 * Build a rotation from a 3x3 signed permutation matrix (rows map the
 * input vector). Returns { perm, faceMap, invFaceMap } where perm sends
 * facelet i to perm[i] (sticker moves there, colour renamed by the same
 * rotation so centres stay home), and faceMap[f] is the face that face
 * f's normal rotates to. A solution s' of the rotated cube maps back to
 * the original cube by sending each move's face through invFaceMap.
 */
export function makeRotation(mat) {
  const { pos, nor } = faceletGeometry();
  const rot = (v) => [
    mat[0][0] * v[0] + mat[0][1] * v[1] + mat[0][2] * v[2],
    mat[1][0] * v[0] + mat[1][1] * v[1] + mat[1][2] * v[2],
    mat[2][0] * v[0] + mat[2][1] * v[1] + mat[2][2] * v[2],
  ];
  const indexOf = new Map();
  for (let i = 0; i < 54; i++) indexOf.set(pos[i].join(',') + '|' + nor[i].join(','), i);
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) {
    perm[i] = indexOf.get(rot(pos[i]).join(',') + '|' + rot(nor[i]).join(','));
  }
  const faceMap = new Array(6), invFaceMap = new Array(6);
  const dirs = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
  for (let f = 0; f < 6; f++) {
    faceMap[f] = FACE_OF_DIR.get(rot(dirs[f]).join(','));
    invFaceMap[faceMap[f]] = f;
  }
  return { perm, faceMap, invFaceMap };
}

/** Rotate a cube: stickers move by perm, colours renamed by faceMap. */
export function rotateCube(cube, rotation) {
  const s = toFacelets(cube);
  const out = new Array(54);
  for (let i = 0; i < 54; i++) {
    out[rotation.perm[i]] = FACES[rotation.faceMap[FACES.indexOf(s[i])]];
  }
  return fromFacelets(out.join(''));
}

/** Map a solution of the rotated cube back to the original cube. */
export function unrotateMoves(moves, rotation) {
  return moves.map((m) => rotation.invFaceMap[(m / 3) | 0] * 3 + (m % 3));
}

// The three G1 axes. UD is the identity. FB rotates the UD axis onto the
// FB axis (quarter turn about the R-L axis: y -> z, z -> -y). RL
// rotates it onto the RL axis (quarter turn about the F-B axis:
// x -> y, y -> -x). Each is a proper rotation (det +1).
export const AXIS_ROTATIONS = [
  makeRotation([[1, 0, 0], [0, 1, 0], [0, 0, 1]]),
  makeRotation([[1, 0, 0], [0, 0, -1], [0, 1, 0]]),
  makeRotation([[0, -1, 0], [1, 0, 0], [0, 0, 1]]),
];
