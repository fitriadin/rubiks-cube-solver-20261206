// Two-phase Rubik's Cube solver core in C, compiled to WebAssembly
// (clang --target=wasm32, freestanding). Same algorithm, tables and
// node accounting as the JavaScript reference in ../solver.ts, with
// the phase-1 exact-distance table deepened to 8 moves.
//
// Interface (all int):
//   init()                       build every table (call once)
//   inputPtr() / outputPtr()     IO buffer addresses in linear memory
//   newJob(job)                  read 54 facelet indices from inputPtr
//   runJob(job, slice) -> used   advance the job by up to `slice` nodes
//   jobBestLenOf / jobDoneOf / jobLowerBoundOf
//   getSolution(job) -> len      write incumbent moves to outputPtr
//   solveGuaranteed(job) -> len  uncapped first-solution search

typedef unsigned char u8;
typedef signed char i8;
typedef unsigned short u16;
typedef short i16;
typedef unsigned int u32;
typedef int i32;
typedef double f64;
typedef unsigned long long u64;
typedef long long i64;

#define MAXD 64
#define MAXJOBS 16
#define MAXW 9
// Per-instance worker identity derived from the shadow-stack region:
// JS sets __stack_pointer to STACK_BASE + (w+1)*STACK_SIZE per instance.
#define STACK_BASE 0x36000000
#define STACK_SHIFT 21
static inline i32 getW(void) {
  i32 marker;
  return (i32)(((unsigned int)(void *)&marker - STACK_BASE) >> STACK_SHIFT);
}
#define workerId getW()
static i32 gUsedW[MAXW], gCapW[MAXW], gCutW[MAXW], gJobW[MAXW], gOrientW[MAXW];
#define gUsed gUsedW[workerId]
#define gCap gCapW[workerId]
#define gCut gCutW[workerId]
#define gJob gJobW[workerId]
#define gOrient gOrientW[workerId]
static i32 gP2NodesW[MAXW], gP1PushesW[MAXW], gTryG1CallsW[MAXW], gGenKidsCallsW[MAXW];
#define gP2Nodes gP2NodesW[workerId]
#define gP1Pushes gP1PushesW[workerId]
#define gTryG1Calls gTryG1CallsW[workerId]
#define gGenKidsCalls gGenKidsCallsW[workerId]
#define ORIENTS 6
#define REPLICAS 1
#define SOLVED_SLICE 494

static u8 inputBuf[128];
static u8 outputBuf[128];

__attribute__((visibility("default"))) int inputPtr(void) { return (int)inputBuf; }
__attribute__((visibility("default"))) int outputPtr(void) { return (int)outputBuf; }

// ------------------------------------------------------------- cube model

static const i8 BASIC_CP[48] = {
  3,0,1,2,4,5,6,7, 4,1,2,0,7,5,6,3, 1,5,2,3,0,4,6,7,
  0,1,2,3,5,6,7,4, 0,2,6,3,4,1,5,7, 0,1,3,7,4,5,2,6,
};
static const i8 BASIC_CO[48] = {
  0,0,0,0,0,0,0,0, 2,0,0,1,1,0,0,2, 1,2,0,0,2,1,0,0,
  0,0,0,0,0,0,0,0, 0,1,2,0,0,2,1,0, 0,0,1,2,0,0,2,1,
};
static const i8 BASIC_EP[72] = {
  3,0,1,2,4,5,6,7,8,9,10,11, 8,1,2,3,11,5,6,7,4,9,10,0,
  0,9,2,3,4,8,6,7,1,5,10,11, 0,1,2,3,5,6,7,4,8,9,10,11,
  0,1,10,3,4,5,9,7,8,2,6,11, 0,1,2,11,4,5,6,10,8,9,3,7,
};
static const i8 BASIC_EO[72] = {
  0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0,0,
  0,1,0,0,0,1,0,0,1,1,0,0, 0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,1,0,0,0,1,0,0,1,1,
};

static i8 CYC_CP[24], CYC_CO[24], CYC_EP[24], CYC_EO[24];
static i8 EP_PERM[18 * 12];
static const i8 P2_MOVES[10] = {0, 1, 2, 9, 10, 11, 4, 13, 7, 16};
static u8 IN_P2[18];
static const i8 OPP[6] = {3, 4, 5, 0, 1, 2};
static const i32 FACT[9] = {1, 1, 2, 6, 24, 120, 720, 5040, 40320};

static i32 sCp[8], sCo[8], sEp[12], sEo[12];
static i32 tCpW[MAXW * 8], tCoW[MAXW * 8], tEpW[MAXW * 12], tEoW[MAXW * 12];
#define tCp (tCpW + workerId * 8)
#define tCo (tCoW + workerId * 8)
#define tEp (tEpW + workerId * 12)
#define tEo (tEoW + workerId * 12)

static void solvedInto(i32 *cp, i32 *co, i32 *ep, i32 *eo) {
  for (int i = 0; i < 8; i++) { cp[i] = i; co[i] = 0; }
  for (int i = 0; i < 12; i++) { ep[i] = i; eo[i] = 0; }
}

static void quarterTurn(i32 *cp, i32 *co, i32 *ep, i32 *eo, int face) {
  int b = face * 4;
  int a = CYC_CP[b], bb = CYC_CP[b + 1], d = CYC_CP[b + 2], e = CYC_CP[b + 3];
  i32 t = cp[a]; cp[a] = cp[bb]; cp[bb] = cp[d]; cp[d] = cp[e]; cp[e] = t;
  t = co[a];
  co[a] = (co[bb] + CYC_CO[b]) % 3; co[bb] = (co[d] + CYC_CO[b + 1]) % 3;
  co[d] = (co[e] + CYC_CO[b + 2]) % 3; co[e] = (t + CYC_CO[b + 3]) % 3;
  int p = CYC_EP[b], q = CYC_EP[b + 1], r = CYC_EP[b + 2], s = CYC_EP[b + 3];
  t = ep[p]; ep[p] = ep[q]; ep[q] = ep[r]; ep[r] = ep[s]; ep[s] = t;
  t = eo[p];
  eo[p] = (eo[q] + CYC_EO[b]) & 1; eo[q] = (eo[r] + CYC_EO[b + 1]) & 1;
  eo[r] = (eo[s] + CYC_EO[b + 2]) & 1; eo[s] = (t + CYC_EO[b + 3]) & 1;
}

static void applyMove(i32 *cp, i32 *co, i32 *ep, i32 *eo, int m) {
  int face = m / 3;
  int times = (m % 3) + 1;
  for (int k = 0; k < times; k++) quarterTurn(cp, co, ep, eo, face);
}

static int isSolved(i32 *cp, i32 *co, i32 *ep, i32 *eo) {
  for (int i = 0; i < 8; i++) if (cp[i] != i || co[i] != 0) return 0;
  for (int i = 0; i < 12; i++) if (ep[i] != i || eo[i] != 0) return 0;
  return 1;
}

// ------------------------------------------------------------ coordinates

static i32 cnk(i32 n, i32 k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  i32 s = 1;
  for (i32 i = n, j = 1; i > n - k; i--, j++) s = s * i / j;
  return s;
}

static i32 twistOf(i32 *co) {
  i32 t = 0;
  for (int i = 0; i < 7; i++) t = t * 3 + co[i];
  return t;
}

static i32 flipOf(i32 *eo) {
  i32 f = 0;
  for (int i = 0; i < 11; i++) f = f * 2 + eo[i];
  return f;
}

static i32 sliceOf(i32 *ep) {
  i32 a = -1, b = -1, d = -1, e = -1;
  for (int i = 0; i < 12; i++) {
    if (ep[i] >= 8) {
      if (a < 0) a = i; else if (b < 0) b = i; else if (d < 0) d = i; else e = i;
    }
  }
  return cnk(a, 1) + cnk(b, 2) + cnk(d, 3) + cnk(e, 4);
}

static i32 permIndex8(i32 *p) {
  i32 idx = 0;
  for (int i = 0; i < 8; i++) {
    i32 cnt = 0;
    i32 v = p[i];
    for (int j = i + 1; j < 8; j++) if (p[j] < v) cnt++;
    idx += cnt * FACT[7 - i];
  }
  return idx;
}

static i32 cpOf(i32 *cp) { return permIndex8(cp); }
static i32 epOf(i32 *ep) { return permIndex8(ep); }

static i32 slicePermOf(i32 *ep) {
  i32 a = ep[8] - 8, b = ep[9] - 8, c = ep[10] - 8, d = ep[11] - 8;
  return ((b < a) + (c < a) + (d < a)) * 6 + ((c < b) + (d < b)) * 2 + (d < c);
}

static void permFromIndex(i32 idx, i32 n, i32 *out) {
  i32 avail[12];
  for (int i = 0; i < n; i++) avail[i] = i;
  i32 left = n;
  for (int i = 0; i < n; i++) {
    i32 f = FACT[n - 1 - i];
    i32 q = idx / f;
    idx -= q * f;
    out[i] = avail[q];
    for (int j = q; j < left - 1; j++) avail[j] = avail[j + 1];
    left--;
  }
}

static void slicePositions(i32 idx, i32 *out) {
  for (int k = 4; k >= 1; k--) {
    i32 c = k - 1;
    while (cnk(c + 1, k) <= idx) c++;
    out[k - 1] = c;
    idx -= cnk(c, k);
  }
}

// ------------------------------------------------------------- facelets

#define FIDX(face, n) ((face) * 9 + (n) - 1)
static const i8 CORNER_FACELET[24] = {
  FIDX(0,9), FIDX(1,1), FIDX(2,3), FIDX(0,7), FIDX(2,1), FIDX(4,3),
  FIDX(0,1), FIDX(4,1), FIDX(5,3), FIDX(0,3), FIDX(5,1), FIDX(1,3),
  FIDX(3,3), FIDX(2,9), FIDX(1,7), FIDX(3,1), FIDX(4,9), FIDX(2,7),
  FIDX(3,7), FIDX(5,9), FIDX(4,7), FIDX(3,9), FIDX(1,9), FIDX(5,7),
};
static const i8 EDGE_FACELET[24] = {
  FIDX(0,6), FIDX(1,2), FIDX(0,8), FIDX(2,2), FIDX(0,4), FIDX(4,2), FIDX(0,2), FIDX(5,2),
  FIDX(3,6), FIDX(1,8), FIDX(3,2), FIDX(2,8), FIDX(3,4), FIDX(4,8), FIDX(3,8), FIDX(5,8),
  FIDX(2,6), FIDX(1,4), FIDX(2,4), FIDX(4,6), FIDX(5,6), FIDX(4,4), FIDX(5,4), FIDX(1,6),
};
static const i8 CORNER_COLOR[24] = {
  0,1,2, 0,2,4, 0,4,5, 0,5,1, 3,2,1, 3,4,2, 3,5,4, 3,1,5,
};
static const i8 EDGE_COLOR[24] = {
  0,1, 0,2, 0,4, 0,5, 3,1, 3,2, 3,4, 3,5, 2,1, 2,4, 5,4, 5,1,
};

static i32 faceletScratch[54];

static void toFacelets(i32 *cp, i32 *co, i32 *ep, i32 *eo, i32 *out) {
  for (int i = 0; i < 6; i++) out[9 * i + 4] = i;
  for (int i = 0; i < 8; i++)
    for (int n = 0; n < 3; n++)
      out[CORNER_FACELET[i * 3 + (n + co[i]) % 3]] = CORNER_COLOR[cp[i] * 3 + n];
  for (int i = 0; i < 12; i++)
    for (int n = 0; n < 2; n++)
      out[EDGE_FACELET[i * 2 + (n + eo[i]) % 2]] = EDGE_COLOR[ep[i] * 2 + n];
}

static int fromFacelets(i32 *s, i32 *cp, i32 *co, i32 *ep, i32 *eo) {
  for (int i = 0; i < 6; i++) if (s[9 * i + 4] != i) return 0;
  u8 seenC[8] = {0};
  u8 seenE[12] = {0};
  for (int i = 0; i < 8; i++) {
    int ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i * 3 + ori]] != 0 && s[CORNER_FACELET[i * 3 + ori]] != 3) ori++;
    if (ori == 3) return 0;
    i32 c0 = s[CORNER_FACELET[i * 3 + ori]];
    i32 c1 = s[CORNER_FACELET[i * 3 + (ori + 1) % 3]];
    i32 c2 = s[CORNER_FACELET[i * 3 + (ori + 2) % 3]];
    int j = -1;
    for (int k = 0; k < 8; k++)
      if (CORNER_COLOR[k * 3] == c0 && CORNER_COLOR[k * 3 + 1] == c1 && CORNER_COLOR[k * 3 + 2] == c2) { j = k; break; }
    if (j < 0 || seenC[j]) return 0;
    seenC[j] = 1;
    cp[i] = j; co[i] = ori;
  }
  for (int i = 0; i < 12; i++) {
    i32 a = s[EDGE_FACELET[i * 2]], b = s[EDGE_FACELET[i * 2 + 1]];
    int j = -1, o = 0;
    for (int k = 0; k < 12; k++)
      if (EDGE_COLOR[k * 2] == a && EDGE_COLOR[k * 2 + 1] == b) { j = k; break; }
    if (j < 0) {
      for (int k = 0; k < 12; k++)
        if (EDGE_COLOR[k * 2] == b && EDGE_COLOR[k * 2 + 1] == a) { j = k; break; }
      o = 1;
    }
    if (j < 0 || seenE[j]) return 0;
    seenE[j] = 1;
    ep[i] = j; eo[i] = o;
  }
  toFacelets(cp, co, ep, eo, faceletScratch);
  for (int i = 0; i < 54; i++) if (faceletScratch[i] != s[i]) return 0;
  return 1;
}

// ------------------------------------------------------- inverse + rotate

static void invertCube(i32 *cp, i32 *co, i32 *ep, i32 *eo,
                       i32 *icp, i32 *ico, i32 *iep, i32 *ieo) {
  for (int i = 0; i < 8; i++) { icp[cp[i]] = i; ico[cp[i]] = (3 - co[i]) % 3; }
  for (int i = 0; i < 12; i++) { iep[ep[i]] = i; ieo[ep[i]] = eo[i]; }
}

static i8 ROT_PERM[3 * 54];
static i8 ROT_FACE[3 * 6];
static i8 ROT_IFACE[3 * 6];

static void buildRotations(void) {
  i32 pos[54 * 3], nor[54 * 3];
  for (int r = 0; r < 3; r++) {
    for (int c = 0; c < 3; c++) {
      int i = 0 * 9 + r * 3 + c;
      pos[i*3]=c-1; pos[i*3+1]=1; pos[i*3+2]=r-1; nor[i*3]=0; nor[i*3+1]=1; nor[i*3+2]=0;
      i = 1 * 9 + r * 3 + c;
      pos[i*3]=1; pos[i*3+1]=1-r; pos[i*3+2]=1-c; nor[i*3]=1; nor[i*3+1]=0; nor[i*3+2]=0;
      i = 2 * 9 + r * 3 + c;
      pos[i*3]=c-1; pos[i*3+1]=1-r; pos[i*3+2]=1; nor[i*3]=0; nor[i*3+1]=0; nor[i*3+2]=1;
      i = 3 * 9 + r * 3 + c;
      pos[i*3]=c-1; pos[i*3+1]=-1; pos[i*3+2]=1-r; nor[i*3]=0; nor[i*3+1]=-1; nor[i*3+2]=0;
      i = 4 * 9 + r * 3 + c;
      pos[i*3]=-1; pos[i*3+1]=1-r; pos[i*3+2]=c-1; nor[i*3]=-1; nor[i*3+1]=0; nor[i*3+2]=0;
      i = 5 * 9 + r * 3 + c;
      pos[i*3]=1-c; pos[i*3+1]=1-r; pos[i*3+2]=-1; nor[i*3]=0; nor[i*3+1]=0; nor[i*3+2]=-1;
    }
  }
  static const i8 mats[27] = {
    1,0,0, 0,1,0, 0,0,1,
    1,0,0, 0,0,-1, 0,1,0,
    0,-1,0, 1,0,0, 0,0,1,
  };
  static const i8 dirs[18] = {0,1,0, 1,0,0, 0,0,1, 0,-1,0, -1,0,0, 0,0,-1};
  for (int axis = 0; axis < 3; axis++) {
    int mb = axis * 9;
    for (int i = 0; i < 54; i++) {
      i32 px = pos[i*3], py = pos[i*3+1], pz = pos[i*3+2];
      i32 nx = nor[i*3], ny = nor[i*3+1], nz = nor[i*3+2];
      i32 rx = mats[mb]*px + mats[mb+1]*py + mats[mb+2]*pz;
      i32 ry = mats[mb+3]*px + mats[mb+4]*py + mats[mb+5]*pz;
      i32 rz = mats[mb+6]*px + mats[mb+7]*py + mats[mb+8]*pz;
      i32 qx = mats[mb]*nx + mats[mb+1]*ny + mats[mb+2]*nz;
      i32 qy = mats[mb+3]*nx + mats[mb+4]*ny + mats[mb+5]*nz;
      i32 qz = mats[mb+6]*nx + mats[mb+7]*ny + mats[mb+8]*nz;
      for (int j = 0; j < 54; j++) {
        if (pos[j*3]==rx && pos[j*3+1]==ry && pos[j*3+2]==rz &&
            nor[j*3]==qx && nor[j*3+1]==qy && nor[j*3+2]==qz) {
          ROT_PERM[axis * 54 + i] = (i8)j;
          break;
        }
      }
    }
    for (int f = 0; f < 6; f++) {
      i32 dx = dirs[f*3], dy = dirs[f*3+1], dz = dirs[f*3+2];
      i32 rx = mats[mb]*dx + mats[mb+1]*dy + mats[mb+2]*dz;
      i32 ry = mats[mb+3]*dx + mats[mb+4]*dy + mats[mb+5]*dz;
      i32 rz = mats[mb+6]*dx + mats[mb+7]*dy + mats[mb+8]*dz;
      for (int g = 0; g < 6; g++) {
        if (dirs[g*3]==rx && dirs[g*3+1]==ry && dirs[g*3+2]==rz) {
          ROT_FACE[axis * 6 + f] = (i8)g;
          ROT_IFACE[axis * 6 + g] = (i8)f;
          break;
        }
      }
    }
  }
}

static i32 rotFacelets[54];

static void rotateCube(i32 *cp, i32 *co, i32 *ep, i32 *eo, int axis,
                       i32 *rcp, i32 *rco, i32 *rep, i32 *reo) {
  toFacelets(cp, co, ep, eo, faceletScratch);
  for (int i = 0; i < 54; i++)
    rotFacelets[ROT_PERM[axis * 54 + i]] = ROT_FACE[axis * 6 + faceletScratch[i]];
  fromFacelets(rotFacelets, rcp, rco, rep, reo);
}

// ------------------------------------------------------------- hash tables

#define P2_CAP_POW 24
#define P2_CAP (1 << P2_CAP_POW)
static u32 p2Keys[P2_CAP];
static i8 p2Vals[P2_CAP];
static i32 p2Count;

static inline i32 p2Get(u32 key) {
  u32 want = key + 1;
  u32 i = (key * 2654435761u) & (P2_CAP - 1);
  for (;;) {
    u32 k = p2Keys[i];
    if (k == 0) return -1;
    if (k == want) return p2Vals[i];
    i = (i + 1) & (P2_CAP - 1);
  }
}

static void p2Set(u32 key, i32 val) {
  u32 want = key + 1;
  u32 i = (key * 2654435761u) & (P2_CAP - 1);
  for (;;) {
    u32 k = p2Keys[i];
    if (k == 0) { p2Keys[i] = want; p2Vals[i] = (i8)val; p2Count++; return; }
    if (k == want) { p2Vals[i] = (i8)val; return; }
    i = (i + 1) & (P2_CAP - 1);
  }
}

// Phase-2 transposition table, partitioned per job (worker-count independent).
#define TT_CAP (1 << 20)
static f64 ttKeys[10 * TT_CAP];
static i8 ttVals[10 * TT_CAP];
static i32 ttCount[10];

// ------------------------------------------------------------ move tables

static u16 twistMove[2187 * 18];
static u16 flipMove[2048 * 18];
static u16 sliceMove[495 * 18];
static u16 cpMove[40320 * 18];
static u16 epMove[40320 * 10];
static u8 spMove[24 * 10];
static i8 csPrun[40320 * 24];
static i8 esPrun[40320 * 24];

static void copyScratch(void) {
  for (int k = 0; k < 8; k++) { tCp[k] = sCp[k]; tCo[k] = sCo[k]; }
  for (int k = 0; k < 12; k++) { tEp[k] = sEp[k]; tEo[k] = sEo[k]; }
}

static void buildTwistMove(void) {
  for (int i = 0; i < 2187; i++) {
    solvedInto(sCp, sCo, sEp, sEo);
    i32 v = i, s = 0;
    for (int k = 6; k >= 0; k--) { sCo[k] = v % 3; v /= 3; s += sCo[k]; }
    sCo[7] = (3 - (s % 3)) % 3;
    for (int m = 0; m < 18; m++) {
      copyScratch();
      applyMove(tCp, tCo, tEp, tEo, m);
      twistMove[i * 18 + m] = (u16)twistOf(tCo);
    }
  }
}

static void buildFlipMove(void) {
  for (int i = 0; i < 2048; i++) {
    solvedInto(sCp, sCo, sEp, sEo);
    i32 v = i, s = 0;
    for (int k = 10; k >= 0; k--) { sEo[k] = v % 2; v /= 2; s += sEo[k]; }
    sEo[11] = s % 2;
    for (int m = 0; m < 18; m++) {
      copyScratch();
      applyMove(tCp, tCo, tEp, tEo, m);
      flipMove[i * 18 + m] = (u16)flipOf(tEo);
    }
  }
}

static void buildSliceMove(void) {
  i32 pos[4];
  for (int i = 0; i < 495; i++) {
    slicePositions(i, pos);
    solvedInto(sCp, sCo, sEp, sEo);
    i32 si = 0, oi = 0;
    for (int p = 0; p < 12; p++) {
      int isSlice = 0;
      for (int k = 0; k < 4; k++) if (pos[k] == p) isSlice = 1;
      sEp[p] = isSlice ? 8 + si++ : oi++;
    }
    for (int m = 0; m < 18; m++) {
      copyScratch();
      applyMove(tCp, tCo, tEp, tEo, m);
      sliceMove[i * 18 + m] = (u16)sliceOf(tEp);
    }
  }
}

static void buildCpMove(void) {
  for (int i = 0; i < 40320; i++) {
    solvedInto(sCp, sCo, sEp, sEo);
    permFromIndex(i, 8, sCp);
    for (int m = 0; m < 18; m++) {
      copyScratch();
      applyMove(tCp, tCo, tEp, tEo, m);
      cpMove[i * 18 + m] = (u16)cpOf(tCp);
    }
  }
}

static void buildEpMove(void) {
  i32 p[8];
  for (int i = 0; i < 40320; i++) {
    solvedInto(sCp, sCo, sEp, sEo);
    permFromIndex(i, 8, p);
    for (int k = 0; k < 8; k++) sEp[k] = p[k];
    for (int j = 0; j < 10; j++) {
      copyScratch();
      applyMove(tCp, tCo, tEp, tEo, P2_MOVES[j]);
      epMove[i * 10 + j] = (u16)epOf(tEp);
    }
  }
}

static void buildSpMove(void) {
  i32 p[4];
  for (int i = 0; i < 24; i++) {
    solvedInto(sCp, sCo, sEp, sEo);
    permFromIndex(i, 4, p);
    for (int k = 0; k < 4; k++) sEp[8 + k] = 8 + p[k];
    for (int j = 0; j < 10; j++) {
      copyScratch();
      applyMove(tCp, tCo, tEp, tEo, P2_MOVES[j]);
      spMove[i * 10 + j] = (u8)slicePermOf(tEp);
    }
  }
}

static i32 bfsQueue[2187 * 2048];

static void buildPrunePair(i8 *prun, i32 sizeA, i32 sizeB, i32 nMoves,
                           u16 *tableA, i32 strideA, const i8 *idxA,
                           u16 *tableB, i32 strideB, const i8 *idxB,
                           i32 startA, i32 startB) {
  i32 size = sizeA * sizeB;
  for (i32 i = 0; i < size; i++) prun[i] = -1;
  i32 head = 0, tail = 0;
  i32 start = startA * sizeB + startB;
  prun[start] = 0;
  bfsQueue[tail++] = start;
  while (head < tail) {
    i32 cur = bfsQueue[head++];
    i32 nd = prun[cur] + 1;
    i32 a = cur / sizeB;
    i32 b = cur - a * sizeB;
    i32 baseA = a * strideA, baseB = b * strideB;
    for (int j = 0; j < nMoves; j++) {
      i32 nxt = tableA[baseA + idxA[j]] * sizeB + tableB[baseB + idxB[j]];
      if (prun[nxt] < 0) { prun[nxt] = (i8)nd; bfsQueue[tail++] = nxt; }
    }
  }
}

// Exact phase-1 distances to depth 8. BFS by scanning hash slots in
// chunks (entries with val == d form the current shell), so no large
// frontier buffers are needed.
static u32 scanBuf[1 << 22];

static void buildP2Exact(void) {
  const int DEPTH = 9;
  p2Set(0, 0);
  for (int d = 1; d <= DEPTH; d++) {
    for (u32 chunkStart = 0; chunkStart < P2_CAP; chunkStart += (1 << 22)) {
      i32 n = 0;
      for (u32 i = chunkStart; i < chunkStart + (1 << 22) && i < P2_CAP; i++) {
        if (p2Keys[i] != 0 && p2Vals[i] == d - 1) scanBuf[n++] = p2Keys[i] - 1;
      }
      for (i32 fi = 0; fi < n; fi++) {
        u32 key = scanBuf[fi];
        i32 ep = (i32)(key % 40320);
        i32 cp = (i32)(key / 40320);
        i32 cB = cp * 18, eB = ep * 10;
        for (int j = 0; j < 10; j++) {
          u32 nk = (u32)cpMove[cB + P2_MOVES[j]] * 40320 + epMove[eB + j];
          if (p2Get(nk) < 0) p2Set(nk, d);
        }
      }
    }
  }
}

static i8 cpDist[40320];
static i8 cpF2[21 * 40320];

static i8 twistDist[2187];
static i8 flipDist[2048];
static i8 sliceDist[495];

static void buildCoordDists(void) {
  // Min moves to zero each phase-1 coordinate alone (cheap pre-filter).
  struct { i8 *dist; i32 n; u16 *mv; i32 goal; } tabs[3] = {
    { twistDist, 2187, twistMove, 0 },
    { flipDist, 2048, flipMove, 0 },
    { sliceDist, 495, sliceMove, SOLVED_SLICE },
  };
  for (int t = 0; t < 3; t++) {
    for (int i = 0; i < tabs[t].n; i++) tabs[t].dist[i] = -1;
    i32 head = 0, tail = 0;
    tabs[t].dist[tabs[t].goal] = 0;
    bfsQueue[tail++] = tabs[t].goal;
    while (head < tail) {
      i32 cur = bfsQueue[head++];
      i32 nd = tabs[t].dist[cur] + 1;
      for (int m = 0; m < 18; m++) {
        i32 nxt = tabs[t].mv[cur * 18 + m];
        if (tabs[t].dist[nxt] < 0) { tabs[t].dist[nxt] = (i8)nd; bfsQueue[tail++] = nxt; }
      }
    }
  }
}

static void buildCpBound(void) {
  // cpDist: min phase-2 moves to solve the corner permutation alone.
  for (int i = 0; i < 40320; i++) cpDist[i] = -1;
  i32 head = 0, tail = 0;
  cpDist[0] = 0;
  bfsQueue[tail++] = 0;
  while (head < tail) {
    i32 cur = bfsQueue[head++];
    i32 nd = cpDist[cur] + 1;
    for (int j = 0; j < 10; j++) {
      i32 nxt = cpMove[cur * 18 + P2_MOVES[j]];
      if (cpDist[nxt] < 0) { cpDist[nxt] = (i8)nd; bfsQueue[tail++] = nxt; }
    }
  }
  // cpMinExact[L][cp]: min cpDist reachable in exactly L arbitrary moves.
  static i8 mn[21 * 40320];
  for (int i = 0; i < 40320; i++) mn[i] = cpDist[i];
  for (int L = 1; L <= 20; L++) {
    for (int cp = 0; cp < 40320; cp++) {
      i32 best = 99;
      i32 base = cp * 18;
      for (int m = 0; m < 18; m++) {
        i32 v = mn[(L - 1) * 40320 + cpMove[base + m]];
        if (v < best) best = v;
      }
      mn[L * 40320 + cp] = (i8)best;
    }
  }
  // F2[k][cp] = min over L>=k of (L + cpMinExact[L][cp]); cap L at 20 (value >= 20 there).
  for (int cp = 0; cp < 40320; cp++) {
    i32 best = 20;
    for (int L = 20; L >= 0; L--) {
      i32 v = L + mn[L * 40320 + cp];
      if (v < best) best = v;
      cpF2[L * 40320 + cp] = (i8)best;
    }
  }
}


// Edge-order bound: coord8 = relative order of the 8 UD edge cubies
// (defined for any state). epDist8 = min phase-2 moves to restore the
// solved relative order; epF2[k][c] = min over paths of length >= k of
// (len + epDist8[end]) — a valid lower bound on remaining moves.
static u16 trans8[40320 * 18];
static i8 epDist8[40320];

static i32 coord8OfArr(i8 *epArr) {
  i32 seq[8], n = 0;
  for (int i = 0; i < 12; i++) if (epArr[i] < 8) seq[n++] = epArr[i];
  return permIndex8(seq);
}

static void buildEpBound(void) {
  i32 seq[8];
  for (int c = 0; c < 40320; c++) {
    permFromIndex(c, 8, seq);
    i8 arr[12];
    for (int i = 0; i < 8; i++) arr[i] = (i8)seq[i];
    for (int i = 8; i < 12; i++) arr[i] = (i8)i;
    for (int m = 0; m < 18; m++) {
      i8 nxt[12];
      for (int to = 0; to < 12; to++) nxt[to] = arr[EP_PERM[m * 12 + to]];
      trans8[c * 18 + m] = (u16)coord8OfArr(nxt);
    }
  }
  for (int i = 0; i < 40320; i++) epDist8[i] = -1;
  i32 head = 0, tail = 0;
  epDist8[0] = 0;
  bfsQueue[tail++] = 0;
  while (head < tail) {
    i32 cur = bfsQueue[head++];
    i32 nd = epDist8[cur] + 1;
    for (int j = 0; j < 10; j++) {
      i32 nxt = trans8[cur * 18 + P2_MOVES[j]];
      if (epDist8[nxt] < 0) { epDist8[nxt] = (i8)nd; bfsQueue[tail++] = nxt; }
    }
  }
}
// ------------------------------------------------- symmetry pruning (UD)
// Joint (twist, flip, slice) symmetry classes under the 16 symmetries
// preserving the UD axis. distJ is the EXACT phase-1 distance computed
// by BFS on the class quotient: neighbor classes of a class are the
// classes of the 18 moves applied to any representative (conjugation
// permutes moves, so one representative suffices). Class index:
// canonical (twist, flip) pair (min over symmetries) x canonical slice
// (min over the symmetries achieving the canonical pair).

static i8 SYM_PERM[16 * 54];
static i8 SYM_FACE[16 * 6];

static void buildSymmetries(void) {
  i32 pos[54 * 3], nor[54 * 3];
  for (int r = 0; r < 3; r++) {
    for (int c = 0; c < 3; c++) {
      int i = 0 * 9 + r * 3 + c;
      pos[i*3]=c-1; pos[i*3+1]=1; pos[i*3+2]=r-1; nor[i*3]=0; nor[i*3+1]=1; nor[i*3+2]=0;
      i = 1 * 9 + r * 3 + c;
      pos[i*3]=1; pos[i*3+1]=1-r; pos[i*3+2]=1-c; nor[i*3]=1; nor[i*3+1]=0; nor[i*3+2]=0;
      i = 2 * 9 + r * 3 + c;
      pos[i*3]=c-1; pos[i*3+1]=1-r; pos[i*3+2]=1; nor[i*3]=0; nor[i*3+1]=0; nor[i*3+2]=1;
      i = 3 * 9 + r * 3 + c;
      pos[i*3]=c-1; pos[i*3+1]=-1; pos[i*3+2]=1-r; nor[i*3]=0; nor[i*3+1]=-1; nor[i*3+2]=0;
      i = 4 * 9 + r * 3 + c;
      pos[i*3]=-1; pos[i*3+1]=1-r; pos[i*3+2]=c-1; nor[i*3]=-1; nor[i*3+1]=0; nor[i*3+2]=0;
      i = 5 * 9 + r * 3 + c;
      pos[i*3]=1-c; pos[i*3+1]=1-r; pos[i*3+2]=-1; nor[i*3]=0; nor[i*3+1]=0; nor[i*3+2]=-1;
    }
  }
  static const i8 d4[8 * 4] = {
    1,0,0,1,  0,1,-1,0,  -1,0,0,-1,  0,-1,1,0,
    1,0,0,-1,  -1,0,0,1,  0,1,1,0,  0,-1,-1,0,
  };
  static const i8 dirs[18] = {0,1,0, 1,0,0, 0,0,1, 0,-1,0, -1,0,0, 0,0,-1};
  for (int sym = 0; sym < 16; sym++) {
    i32 a = d4[(sym & 7) * 4], b = d4[(sym & 7) * 4 + 1];
    i32 c = d4[(sym & 7) * 4 + 2], d = d4[(sym & 7) * 4 + 3];
    i32 ys = (sym & 8) ? -1 : 1;
    for (int i = 0; i < 54; i++) {
      i32 px = pos[i*3], py = pos[i*3+1], pz = pos[i*3+2];
      i32 nx = nor[i*3], ny = nor[i*3+1], nz = nor[i*3+2];
      i32 rx = a*px + b*pz, ry = ys*py, rz = c*px + d*pz;
      i32 qx = a*nx + b*nz, qy = ys*ny, qz = c*nx + d*nz;
      for (int j = 0; j < 54; j++) {
        if (pos[j*3]==rx && pos[j*3+1]==ry && pos[j*3+2]==rz &&
            nor[j*3]==qx && nor[j*3+1]==qy && nor[j*3+2]==qz) {
          SYM_PERM[sym * 54 + i] = (i8)j;
          break;
        }
      }
    }
    for (int f = 0; f < 6; f++) {
      i32 dx = dirs[f*3], dy = dirs[f*3+1], dz = dirs[f*3+2];
      i32 rx = a*dx + b*dz, ry = ys*dy, rz = c*dx + d*dz;
      for (int g = 0; g < 6; g++) {
        if (dirs[g*3]==rx && dirs[g*3+1]==ry && dirs[g*3+2]==rz) {
          SYM_FACE[sym * 6 + f] = (i8)g;
          break;
        }
      }
    }
  }
}

static i32 symFacelets[54];

static i32 gSymCubeFail;
static void symCube(i32 *cp, i32 *co, i32 *ep, i32 *eo, int sym,
                    i32 *rcp, i32 *rco, i32 *rep, i32 *reo) {
  toFacelets(cp, co, ep, eo, faceletScratch);
  for (int i = 0; i < 54; i++)
    symFacelets[SYM_PERM[sym * 54 + i]] = SYM_FACE[sym * 6 + faceletScratch[i]];
  if (!fromFacelets(symFacelets, rcp, rco, rep, reo)) gSymCubeFail++;
}

// Class index: (twistClass, f*, s*) where f* = min over the symmetries
// achieving the canonical twist of F_sigma(f, s), s* = min over those
// achieving f* of sliceSym. The flip conjugation F_sigma(f, s) =
// flipSym[sigma][f] XOR flipAdj[sigma][s]: the edge-orientation
// adjustment under a symmetry depends on which positions hold slice
// cubies (the slice coordinate), captured by flipAdj.
static i32 twistSym[16 * 2187];
static i32 flipSym[16 * 2048];
static i32 sliceSymT[16 * 495];
static i32 twistClass[2187];
static i32 twistTieMask[2187];
static i8 twistSymList[2187 * 16];
static i8 twistSymCnt[2187];
static i32 twistRep[256];
static i32 nTwistClass;
static i32 flipAdj[16 * 495];
static i32 conjMove[16 * 18];
#define NCLASS (192 * 2048 * 495)
static i8 distJ[NCLASS];
static inline i32 distJGet(i32 idx) {
  return ((u8)distJ[idx >> 1] >> ((idx & 1) << 2)) & 15;
}

__attribute__((visibility("default"))) void packDistJ(void) {
  // In-place nibble packing (write index <= read index, forward pass).
  i32 total = nTwistClass * 2048 * 495;
  for (i32 i = 0; i < total; i += 2) {
    i32 lo = distJ[i] & 15;
    i32 hi = (i + 1 < total ? distJ[i + 1] : 0) & 15;
    distJ[i >> 1] = (i8)(lo | (hi << 4));
  }
}
static i32 maxDistJ;
static i32 gSymViol;
static u64 transC[192 * 2048 * 18]; // tc2 | tieMask2<<8 | f2<<24
static i32 mask2Idx[65536];
static i32 nMask2;
static i32 mask2Val[512];
static void nbBuildRow(i32 mi, i32 f2, i32 *row) {
  i32 mask = mask2Val[mi];
  i32 syms[16];
  i32 aVal[16];
  i32 nSym = 0;
  for (int sym = 0; sym < 16; sym++) {
    if (!(mask & (1 << sym))) continue;
    syms[nSym] = sym;
    aVal[nSym] = flipSym[sym * 2048 + f2];
    nSym++;
  }
  for (int s2 = 0; s2 < 495; s2++) {
    i32 fStar = 0x7FFFFFFF;
    i32 sStar = 0x7FFFFFFF;
    for (int k = 0; k < nSym; k++) {
      i32 sym = syms[k];
      i32 v = aVal[k] ^ flipAdj[sym * 495 + s2];
      if (v < fStar) { fStar = v; sStar = sliceSymT[sym * 495 + s2]; }
      else if (v == fStar) {
        i32 sv = sliceSymT[sym * 495 + s2];
        if (sv < sStar) sStar = sv;
      }
    }
    row[s2] = fStar | (sStar << 11);
  }
}

static inline i32 classIdxOf(i32 t, i32 f, i32 s) {
  i32 tc = twistClass[t];
  i32 cnt = twistSymCnt[t];
  i8 *lst = &twistSymList[t * 16];
  i32 fStar = 0x7FFFFFFF;
  i32 sStar = 0x7FFFFFFF;
  for (int k = 0; k < cnt; k++) {
    i32 sym = lst[k];
    i32 v = flipSym[sym * 2048 + f] ^ flipAdj[sym * 495 + s];
    if (v < fStar) { fStar = v; sStar = sliceSymT[sym * 495 + s]; }
    else if (v == fStar) {
      i32 sv = sliceSymT[sym * 495 + s];
      if (sv < sStar) sStar = sv;
    }
  }
  return (tc * 2048 + fStar) * 495 + sStar;
}

static void bfsSetup(void);
static void buildSymPruning(void) {
  buildSymmetries();
  i32 rcp[8], rco[8], rep[12], reo[12];
  for (int t = 0; t < 2187; t++) {
    solvedInto(sCp, sCo, sEp, sEo);
    i32 v = t, sm = 0;
    for (int k = 6; k >= 0; k--) { sCo[k] = v % 3; v /= 3; sm += sCo[k]; }
    sCo[7] = (3 - (sm % 3)) % 3;
    for (int sym = 0; sym < 16; sym++) {
      symCube(sCp, sCo, sEp, sEo, sym, rcp, rco, rep, reo);
      twistSym[sym * 2187 + t] = twistOf(rco);
    }
  }
  for (int f = 0; f < 2048; f++) {
    solvedInto(sCp, sCo, sEp, sEo);
    i32 sm = 0;
    for (int k = 0; k < 11; k++) { sEo[k] = (f >> (10 - k)) & 1; sm += sEo[k]; }
    sEo[11] = sm & 1;
    for (int sym = 0; sym < 16; sym++) {
      symCube(sCp, sCo, sEp, sEo, sym, rcp, rco, rep, reo);
      flipSym[sym * 2048 + f] = flipOf(reo);
    }
  }
  static i8 slicePos[495 * 4];
  for (int a = 0; a < 12; a++) for (int b = a + 1; b < 12; b++)
    for (int d = b + 1; d < 12; d++) for (int e = d + 1; e < 12; e++) {
      i32 coord = cnk(a, 1) + cnk(b, 2) + cnk(d, 3) + cnk(e, 4);
      slicePos[coord * 4] = (i8)a; slicePos[coord * 4 + 1] = (i8)b;
      slicePos[coord * 4 + 2] = (i8)d; slicePos[coord * 4 + 3] = (i8)e;
    }
  for (int s = 0; s < 495; s++) {
    solvedInto(sCp, sCo, sEp, sEo);
    i32 ud = 0, sl = 8;
    i32 p0 = slicePos[s * 4], p1 = slicePos[s * 4 + 1], p2 = slicePos[s * 4 + 2], p3 = slicePos[s * 4 + 3];
    for (int i = 0; i < 12; i++) {
      if (i == p0 || i == p1 || i == p2 || i == p3) sEp[i] = sl++;
      else sEp[i] = ud++;
    }
    i32 inv = 0;
    for (int i = 0; i < 12; i++) for (int j = i + 1; j < 12; j++) if (sEp[j] < sEp[i]) inv++;
    if (inv & 1) {
      i32 first = -1;
      for (int i = 0; i < 12; i++) {
        if (i == p0 || i == p1 || i == p2 || i == p3) continue;
        if (first < 0) first = i;
        else { i32 tmp = sEp[first]; sEp[first] = sEp[i]; sEp[i] = tmp; break; }
      }
    }
    for (int sym = 0; sym < 16; sym++) {
      symCube(sCp, sCo, sEp, sEo, sym, rcp, rco, rep, reo);
      sliceSymT[sym * 495 + s] = sliceOf(rep);
      flipAdj[sym * 495 + s] = flipOf(reo);
    }
  }
  // Conjugate moves: sigma * m * sigma^-1 identified by cubie state.
  {
    i32 mcp[8], mco[8], mep[12], meo[12];
    i32 scp[8], sco[8], sep[12], seo[12];
    for (int sym = 0; sym < 16; sym++) {
      for (int m = 0; m < 18; m++) {
        solvedInto(mcp, mco, mep, meo);
        applyMove(mcp, mco, mep, meo, m);
        symCube(mcp, mco, mep, meo, sym, scp, sco, sep, seo);
        conjMove[sym * 18 + m] = -1;
        for (int cand = 0; cand < 18; cand++) {
          solvedInto(mcp, mco, mep, meo);
          applyMove(mcp, mco, mep, meo, cand);
          int eq = 1;
          for (int i = 0; i < 8; i++) if (mcp[i] != scp[i] || mco[i] != sco[i]) eq = 0;
          for (int i = 0; i < 12; i++) if (mep[i] != sep[i] || meo[i] != seo[i]) eq = 0;
          if (eq) { conjMove[sym * 18 + m] = cand; break; }
        }
      }
    }
  }
  // Twist classes + tie masks.
  {
    static i32 classIdxOfRep[2187];
    for (int t = 0; t < 2187; t++) classIdxOfRep[t] = -1;
    nTwistClass = 0;
    for (int t = 0; t < 2187; t++) {
      i32 mn = t;
      i32 mask = 0;
      for (int sym = 0; sym < 16; sym++) {
        i32 v = twistSym[sym * 2187 + t];
        if (v < mn) { mn = v; mask = 1 << sym; }
        else if (v == mn) mask |= 1 << sym;
      }
      if (classIdxOfRep[mn] < 0) { classIdxOfRep[mn] = nTwistClass; twistRep[nTwistClass] = mn; nTwistClass++; }
      twistClass[t] = classIdxOfRep[mn];
      twistTieMask[t] = mask;
      i32 cnt = 0;
      for (int sym = 0; sym < 16; sym++) if (mask & (1 << sym)) twistSymList[t * 16 + cnt++] = (i8)sym;
      twistSymCnt[t] = (i8)cnt;
    }
  }
  // Transitions per (twistClass, f*) representative.
  for (int tc = 0; tc < nTwistClass; tc++) {
    i32 tRep = twistRep[tc];
    for (int f = 0; f < 2048; f++) {
      for (int m = 0; m < 18; m++) {
        i32 t2 = twistMove[tRep * 18 + m];
        i32 f2 = flipMove[f * 18 + m];
        transC[(tc * 2048 + f) * 18 + m] =
          (u64)twistClass[t2] | ((u64)twistTieMask[t2] << 8) | ((u64)f2 << 24);
      }
    }
  }
  // Index distinct tie masks for the neighbor-row cache.
  for (int i = 0; i < 65536; i++) mask2Idx[i] = -1;
  nMask2 = 0;
  for (int t = 0; t < 2187; t++) {
    i32 mask = twistTieMask[t];
    if (mask2Idx[mask] < 0) { mask2Idx[mask] = nMask2; mask2Val[nMask2] = mask; nMask2++; }
  }
  bfsSetup();
}

// BFS over classes, bitset frontiers grouped by (twistClass, f*).
// Split for parallel execution: bfsCollect (single-threaded) groups
// frontier work by neighbor-table row; bfsExpand runs per participant
// on disjoint row ranges (atomic OR into nextMask); bfsMerge runs per
// participant on disjoint group ranges.
static u64 curMask[192 * 2048 * 8];
static u64 nextMaskW[8 * 192 * 2048 * 8];
static u64 visMask[192 * 2048 * 8];
static i32 itGM2[192 * 2048 * 18];
static i32 rowStart[512 * 2048];
static i32 rowUsed[512 * 2048];
static i32 rowBufW[MAXW * 495];
static i32 gBfsNUsed, gBfsNItems, gBfsLevel;
static i32 bfsAnyW[MAXW];

// (twistClass, cp) and (twistClass, c8) pair bounds: min over relaxed
// paths (twist-class transitions are set-valued: any class reachable
// from some twist in the class) of (len + goalDist[end]). Valid lower
// bounds on remaining moves; tables are 168x40320 bytes (cache-sized).
static i32 tcPrevOverflow;
static i8 GtcCp[192 * 40320];
static i8 GtcEp[192 * 40320];

static void buildTcBounds(void) {
  // tcPrev[tc'][m]: list of tc with some t in tc, twistMove[t][m] in tc'.
  static i8 tcPrevCnt[192 * 18];
  static i16 tcPrevList[192 * 18 * 32];
  for (int i = 0; i < 192 * 18; i++) tcPrevCnt[i] = 0;
  for (int t = 0; t < 2187; t++) {
    i32 tc = twistClass[t];
    for (int m = 0; m < 18; m++) {
      i32 tc2 = twistClass[twistMove[t * 18 + m]];
      i32 base = tc2 * 18 + m;
      int found = 0;
      for (int k = 0; k < tcPrevCnt[base]; k++) if (tcPrevList[base * 32 + k] == tc) found = 1;
      if (!found) { if (tcPrevCnt[base] < 32) tcPrevList[base * 32 + tcPrevCnt[base]++] = (i16)tc; else tcPrevOverflow++; }
    }
  }
  static u16 cpInv[40320 * 18];
  static u16 c8Inv[40320 * 18];
  for (int c = 0; c < 40320; c++) for (int m = 0; m < 18; m++) cpInv[cpMove[c * 18 + m] * 18 + m] = (u16)c;
  for (int c = 0; c < 40320; c++) for (int m = 0; m < 18; m++) c8Inv[trans8[c * 18 + m] * 18 + m] = (u16)c;
  i32 tc0 = twistClass[0];
  for (int which = 0; which < 2; which++) {
    i8 *G = which == 0 ? GtcCp : GtcEp;
    i8 *goalDist = which == 0 ? cpDist : epDist8;
    u16 *inv = which == 0 ? cpInv : c8Inv;
    i32 total = nTwistClass * 40320;
    for (int i = 0; i < total; i++) G[i] = 99;
    // Multi-source BFS by distance layers (unit edges): layer d holds
    // states whose min (goalDist + path length) equals d. Frontier
    // arrays borrow nextMaskW (zeroed again below for the class BFS).
    i32 *frontA = (i32 *)nextMaskW;
    i32 *frontB = (i32 *)nextMaskW + 16 * 1024 * 1024;
    i32 nB = 0;
    for (int d = 0; d < 64; d++) {
      i32 nA = 0;
      for (int i = 0; i < nB; i++) frontA[nA++] = frontB[i];
      nB = 0;
      for (int c = 0; c < 40320; c++) {
        if (goalDist[c] != d) continue;
        i32 st = tc0 * 40320 + c;
        if (G[st] == 99) { G[st] = (i8)d; frontA[nA++] = st; }
      }
      for (int i = 0; i < nA; i++) {
        i32 cur = frontA[i];
        i32 tc = cur / 40320, c = cur % 40320;
        for (int m = 0; m < 18; m++) {
          i32 pc = inv[c * 18 + m];
          i32 base = tc * 18 + m;
          for (int k = 0; k < tcPrevCnt[base]; k++) {
            i32 pred = tcPrevList[base * 32 + k] * 40320 + pc;
            if (G[pred] == 99) {
              G[pred] = (i8)(d + 1);
              frontB[nB++] = pred;
            }
          }
        }
      }
      if (nA == 0 && d > 20) break;
    }
  }
  // Queue borrowed nextMaskW; restore it to zeros for the class BFS.
  for (int i = 0; i < 8 * 192 * 2048 * 8; i++) nextMaskW[i] = 0;
}

static void bfsSetup(void) {
  i32 nGroups = nTwistClass * 2048;
  i32 total = nGroups * 495;
  for (i32 i = 0; i < total; i++) distJ[i] = -1;
  // Precompute all (group, move) items sorted by neighbor-table row.
  {
    static i32 rowCount[512 * 2048];
    i32 nUsed = 0;
    for (int g = 0; g < nGroups; g++) {
      for (int m = 0; m < 18; m++) {
        u64 tr = transC[g * 18 + m];
        i32 rowKey = mask2Idx[(i32)((tr >> 8) & 0xFFFF)] * 2048 + (i32)(tr >> 24);
        if (rowCount[rowKey] == 0) rowUsed[nUsed++] = rowKey;
        rowCount[rowKey]++;
      }
    }
    i32 sum = 0;
    for (int i = 0; i < nUsed; i++) {
      i32 rk = rowUsed[i];
      rowStart[rk] = sum;
      sum += rowCount[rk];
      rowCount[rk] = 0;
    }
    // rowStart[rk] = start; use a scratch copy of starts for scattering.
    static i32 rowPos[512 * 2048];
    for (int i = 0; i < nUsed; i++) rowPos[rowUsed[i]] = rowStart[rowUsed[i]];
    for (int g = 0; g < nGroups; g++) {
      for (int m = 0; m < 18; m++) {
        u64 tr = transC[g * 18 + m];
        i32 rowKey = mask2Idx[(i32)((tr >> 8) & 0xFFFF)] * 2048 + (i32)(tr >> 24);
        itGM2[rowPos[rowKey]++] = g * 18 + m;
      }
    }
    gBfsNUsed = nUsed;
    gBfsNItems = sum;
  }
  i32 startIdx = classIdxOf(0, 0, SOLVED_SLICE);
  distJ[startIdx] = 0;
  i32 startG = startIdx / 495, startS = startIdx % 495;
  curMask[startG * 8 + (startS >> 6)] |= (u64)1 << (startS & 63);
  visMask[startG * 8 + (startS >> 6)] |= (u64)1 << (startS & 63);
  maxDistJ = 0;
  gBfsLevel = 0;
}

__attribute__((visibility("default"))) void bfsCollect(void) {
  // Items are precomputed in bfsSetup; nothing to do per level.
}

__attribute__((visibility("default"))) void bfsExpand(int participants) {
  i32 *rowBuf = &rowBufW[workerId * 495];
  u64 *nextMask = &nextMaskW[workerId * 192 * 2048 * 8];
  for (int i = 0; i < gBfsNUsed; i++) {
    if (i % participants != workerId) continue;
    i32 rk = rowUsed[i];
    i32 startPos = rowStart[rk];
    i32 endPos = (i + 1 < gBfsNUsed) ? rowStart[rowUsed[i + 1]] : gBfsNItems;
    int anyActive = 0;
    for (i32 j = startPos; j < endPos; j++) {
      u64 *cm = &curMask[(itGM2[j] / 18) * 8];
      if (cm[0] | cm[1] | cm[2] | cm[3] | cm[4] | cm[5] | cm[6] | cm[7]) { anyActive = 1; break; }
    }
    if (!anyActive) continue;
    nbBuildRow(rk / 2048, rk % 2048, rowBuf);
    for (i32 j = startPos; j < endPos; j++) {
      i32 gm = itGM2[j];
      i32 g = gm / 18;
      u64 *cm = &curMask[g * 8];
      if (!(cm[0] | cm[1] | cm[2] | cm[3] | cm[4] | cm[5] | cm[6] | cm[7])) continue;
      i32 m = gm % 18;
      i32 tc2 = (i32)(transC[gm] & 0xFF);
      for (int w = 0; w < 8; w++) {
        u64 word = cm[w];
        while (word) {
          int s = w * 64 + __builtin_ctzll(word);
          word &= word - 1;
          if (s >= 495) continue;
          i32 s2 = sliceMove[s * 18 + m];
          i32 v = rowBuf[s2];
          i32 g2 = tc2 * 2048 + (v & 2047);
          i32 sStar = v >> 11;
          nextMask[g2 * 8 + (sStar >> 6)] |= (u64)1 << (sStar & 63);
        }
      }
    }
  }
}

__attribute__((visibility("default"))) void bfsMerge(int participants) {
  i32 nGroups = nTwistClass * 2048;
  i32 g0 = (i32)((i64)nGroups * workerId / participants);
  i32 g1 = (i32)((i64)nGroups * (workerId + 1) / participants);
  int any = 0;
  for (int g = g0; g < g1; g++) {
    for (int w = 0; w < 8; w++) {
      u64 acc = 0;
      for (int k = 0; k < participants; k++) {
        acc |= nextMaskW[(k * 192 * 2048 + g) * 8 + w];
        nextMaskW[(k * 192 * 2048 + g) * 8 + w] = 0;
      }
      u64 nb = acc & ~visMask[g * 8 + w];
      visMask[g * 8 + w] |= nb;
      curMask[g * 8 + w] = nb;
      if (nb) any = 1;
      u64 word = nb;
      while (word) {
        int s = w * 64 + __builtin_ctzll(word);
        word &= word - 1;
        if (s < 495) distJ[g * 495 + s] = (i8)(gBfsLevel + 1);
      }
    }
  }
  bfsAnyW[workerId] = any;
}

__attribute__((visibility("default"))) void bfsFinish(int depthCap) {
  // Classes not reached within the BFS depth cap get the sentinel bound
  // depthCap+1 (their true distance is >= depthCap+1, a valid lower bound;
  // with depthCap 11 and phase-1 diameter 12 this is exact everywhere).
  i32 total = nTwistClass * 2048 * 495;
  i32 sentinel = depthCap + 1;
  for (i32 i = 0; i < total; i++) if (distJ[i] < 0) distJ[i] = (i8)sentinel;
  if (maxDistJ < sentinel) maxDistJ = sentinel;
}

__attribute__((visibility("default"))) int bfsNextLevel(int participants) {
  int any = 0;
  for (int i = 0; i < participants; i++) if (bfsAnyW[i]) any = 1;
  if (any) { maxDistJ = gBfsLevel + 1; gBfsLevel++; }
  return any;
}

static inline i32 dist1(i32 twist, i32 flip, i32 slice) {
  return distJGet(classIdxOf(twist, flip, slice));
}

static inline i32 dist2Inline(i32 cp, i32 ep, i32 sp, i32 limit) {
  i32 d = csPrun[cp * 24 + sp];
  i32 b = esPrun[ep * 24 + sp];
  if (b > d) d = b;
  if (d <= limit && d <= 8) {
    i32 e = p2Get((u32)cp * 40320 + (u32)ep);
    if (e > d) d = e;
  }
  return d;
}

// ------------------------------------------------------------- job state

static i32 jobCp[MAXJOBS * 8];
static i32 jobCo[MAXJOBS * 8];
static i32 jobEp[MAXJOBS * 12];
static i32 jobEo[MAXJOBS * 12];
static i32 jobBest[MAXJOBS * MAXD];
static i32 jobBestLen[MAXJOBS];
static i32 jobLB[MAXJOBS];
static u8 jobDone[MAXJOBS];

static i32 oCp[MAXJOBS * REPLICAS * ORIENTS * 8];
static i32 oCo[MAXJOBS * REPLICAS * ORIENTS * 8];
static i32 oEp[MAXJOBS * REPLICAS * ORIENTS * 12];
static i32 oEo[MAXJOBS * REPLICAS * ORIENTS * 12];
static i32 oTwist0[MAXJOBS * REPLICAS * ORIENTS];
static i32 oFlip0[MAXJOBS * REPLICAS * ORIENTS];
static i32 oSlice0[MAXJOBS * REPLICAS * ORIENTS];
static i32 oSpent[MAXJOBS * REPLICAS * ORIENTS];
static i32 repSeed[MAXJOBS * REPLICAS];
static i32 repSpent[MAXJOBS * REPLICAS];
static i32 repQuantum[MAXJOBS * REPLICAS];
static i32 gSeedW[MAXW];
#define gSeed gSeedW[workerId]
static i32 oLevelStart[MAXJOBS * REPLICAS * ORIENTS];
static i32 oLastLevelCost[MAXJOBS * REPLICAS * ORIENTS];
static i32 oD1[MAXJOBS * REPLICAS * ORIENTS];
static i32 oSp[MAXJOBS * REPLICAS * ORIENTS];
static u8 oProven[MAXJOBS * REPLICAS * ORIENTS];
static i32 oAxis[MAXJOBS * REPLICAS * ORIENTS];
static u8 oInv[MAXJOBS * REPLICAS * ORIENTS];

static i32 stTwist[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static i32 stFlip[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static i32 stSlice[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static i8 stLastFace[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static i8 stLastMove[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static i8 stKidIdx[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static i8 stKidCount[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static u8 stKidsReady[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static u8 stG1done[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static u8 stG1ready[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static i32 st8[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static i32 stCp[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static i32 stEp[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static i8 stSp[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static i8 stD2[MAXJOBS * REPLICAS * ORIENTS * MAXD];
static i8 stEpArr[MAXJOBS * REPLICAS * ORIENTS * MAXD * 12];

static i8 kM[MAXJOBS * REPLICAS * ORIENTS * MAXD * 18];
static i32 kC8[MAXJOBS * REPLICAS * ORIENTS * MAXD * 18];
static i32 kTwist[MAXJOBS * REPLICAS * ORIENTS * MAXD * 18];
static i32 kFlip[MAXJOBS * REPLICAS * ORIENTS * MAXD * 18];
static i32 kSlice[MAXJOBS * REPLICAS * ORIENTS * MAXD * 18];
static i8 kCd[MAXJOBS * REPLICAS * ORIENTS * MAXD * 18];
static i8 kCdP[MAXJOBS * REPLICAS * ORIENTS * MAXD * 18];
static i8 kOrd[MAXJOBS * REPLICAS * ORIENTS * MAXD * 18];
static i32 kCp[MAXJOBS * REPLICAS * ORIENTS * MAXD * 18];
static i32 kEp[MAXJOBS * REPLICAS * ORIENTS * MAXD * 18];
static i8 kSp[MAXJOBS * REPLICAS * ORIENTS * MAXD * 18];
static i8 kD2[MAXJOBS * REPLICAS * ORIENTS * MAXD * 18];

static i8 p2MW[MAXW * MAXD * 10], p2SpW[MAXW * MAXD * 10], p2DW[MAXW * MAXD * 10];
static i32 p2CpW[MAXW * MAXD * 10], p2EpW[MAXW * MAXD * 10];
#define p2M (p2MW + workerId * MAXD * 10)
#define p2Sp (p2SpW + workerId * MAXD * 10)
#define p2D (p2DW + workerId * MAXD * 10)
#define p2Cp (p2CpW + workerId * MAXD * 10)
#define p2Ep (p2EpW + workerId * MAXD * 10)

static i32 pathW[MAXW * MAXD];
static i8 epScratchW[MAXW * 12];
static i32 candScratchW[MAXW * MAXD];
static i32 sortCntW[MAXW * 512];
static i8 sortMW[MAXW * 18], sortCdW[MAXW * 18], sortCdPW[MAXW * 18], sortOrdW[MAXW * 18];
#define path (pathW + workerId * MAXD)
#define epScratch (epScratchW + workerId * 12)
#define candScratch (candScratchW + workerId * MAXD)
#define sortCnt (sortCntW + workerId * 512)
#define sortM (sortMW + workerId * 18)
#define sortCd (sortCdW + workerId * 18)
#define sortCdP (sortCdPW + workerId * 18)
#define sortOrd (sortOrdW + workerId * 18)
static i32 sortTwW[MAXW * 18], sortFlW[MAXW * 18], sortSlW[MAXW * 18], sortCpW[MAXW * 18], sortC8W[MAXW * 18];
#define sortTw (sortTwW + workerId * 18)
#define sortFl (sortFlW + workerId * 18)
#define sortSl (sortSlW + workerId * 18)
#define sortCp (sortCpW + workerId * 18)
#define sortC8 (sortC8W + workerId * 18)


static int solvesCube(i32 job, i32 *moves, i32 len) {
  for (int i = 0; i < 8; i++) { tCp[i] = jobCp[job * 8 + i]; tCo[i] = jobCo[job * 8 + i]; }
  for (int i = 0; i < 12; i++) { tEp[i] = jobEp[job * 12 + i]; tEo[i] = jobEo[job * 12 + i]; }
  for (int i = 0; i < len; i++) applyMove(tCp, tCo, tEp, tEo, moves[i]);
  return isSolved(tCp, tCo, tEp, tEo);
}

static int acceptCandidate(i32 len) {
  i32 job = gJob;
  i32 o = gOrient;
  i32 axis = oAxis[o];
  int inv = oInv[o] != 0;
  if (len >= jobBestLen[job]) return 0;
  if (inv) {
    for (int i = 0; i < len; i++) {
      i32 m = path[len - 1 - i];
      candScratch[i] = m - (m % 3) + (2 - (m % 3));
    }
  } else {
    for (int i = 0; i < len; i++) candScratch[i] = path[i];
  }
  for (int i = 0; i < len; i++) {
    i32 m = candScratch[i];
    candScratch[i] = ROT_IFACE[axis * 6 + m / 3] * 3 + (m % 3);
  }
  if (!solvesCube(job, candScratch, len)) return 0;
  for (int i = 0; i < len; i++) jobBest[job * MAXD + i] = candScratch[i];
  jobBestLen[job] = len;
  if (len <= jobLB[job]) jobDone[job] = 1;
  return 1;
}

static i32 phase2(i32 cp, i32 ep, i32 sp, i32 depth, i32 togo, i32 lastFace, i32 curDist) {
  gP2Nodes++;
  gUsed++;
  if (gUsed > gCap) { gCut = 1; return -1; }
  if (curDist == 0) return 0;
  if (curDist > togo) return -1;
  i32 cpEp = cp * 40320 + ep;
  f64 key = ((f64)cpEp * 24 + sp) * 7 + lastFace;
  f64 want = key + 1;
  u32 ttBase = (u32)gJob * TT_CAP;
  u32 ti = ttBase + (((u32)(cpEp * -1640531535) ^ (u32)((sp * 7 + lastFace) * 40503)) & (TT_CAP - 1));
  i32 memo = -1;
  for (;;) {
    f64 k = ttKeys[ti];
    if (k == 0) break;
    if (k == want) { memo = ttVals[ti]; break; }
    ti = ttBase + ((ti - ttBase + 1) & (TT_CAP - 1));
  }
  if (memo > togo) return -1;
  i32 base = depth * 10;
  i32 n = 0;
  i32 cBase = cp * 18, eBase = ep * 10, sBase = sp * 10;
  for (int j = 0; j < 10; j++) {
    i32 m = P2_MOVES[j];
    i32 face = m / 3;
    if (face == lastFace) continue;
    if (lastFace < 6 && face == OPP[lastFace] && face < lastFace) continue;
    i32 ncp = cpMove[cBase + m];
    i32 nep = epMove[eBase + j];
    i32 nsp = spMove[sBase + j];
    i32 nd = dist2Inline(ncp, nep, nsp, togo - 1);
    if (nd > togo - 1) continue;
    p2M[base + n] = (i8)m; p2Cp[base + n] = ncp; p2Ep[base + n] = nep; p2Sp[base + n] = (i8)nsp; p2D[base + n] = (i8)nd;
    n++;
  }
  for (int i = 1; i < n; i++) {
    i32 m = p2M[base + i], a = p2Cp[base + i], b = p2Ep[base + i], c = p2Sp[base + i], d = p2D[base + i];
    i32 k = i - 1;
    while (k >= 0 && (p2D[base + k] > d || (p2D[base + k] == d && p2M[base + k] > m))) {
      p2M[base + k + 1] = p2M[base + k]; p2Cp[base + k + 1] = p2Cp[base + k];
      p2Ep[base + k + 1] = p2Ep[base + k]; p2Sp[base + k + 1] = p2Sp[base + k]; p2D[base + k + 1] = p2D[base + k];
      k--;
    }
    p2M[base + k + 1] = (i8)m; p2Cp[base + k + 1] = a; p2Ep[base + k + 1] = b; p2Sp[base + k + 1] = (i8)c; p2D[base + k + 1] = (i8)d;
  }
  for (int i = 0; i < n; i++) {
    path[depth] = p2M[base + i];
    i32 r = phase2(p2Cp[base + i], p2Ep[base + i], p2Sp[base + i], depth + 1, togo - 1, p2M[base + i] / 3, p2D[base + i]);
    if (r >= 0) return r + 1;
    if (gCut) return -1;
  }
  if (memo < togo + 1) {
    if (memo < 0) {
      if (ttCount[gJob] >= (i32)(TT_CAP * 0.7)) return -1;
      ttKeys[ti] = want;
      ttCount[gJob]++;
    }
    ttVals[ti] = (i8)(togo + 1);
  }
  return -1;
}

static inline i32 epCoordOfArr(i8 *arr, i32 base) {
  i32 idx = 0;
  for (int i = 0; i < 8; i++) {
    i32 cnt = 0;
    i32 v = arr[base + i];
    for (int j = i + 1; j < 8; j++) if (arr[base + j] < v) cnt++;
    idx += cnt * FACT[7 - i];
  }
  return idx;
}

static inline i32 spCoordOfArr(i8 *arr, i32 base) {
  i32 a = arr[base + 8] - 8, b = arr[base + 9] - 8, c = arr[base + 10] - 8, d = arr[base + 11] - 8;
  return ((b < a) + (c < a) + (d < a)) * 6 + ((c < b) + (d < b)) * 2 + (d < c);
}

static int readG1Coords(i32 o, i32 depth) {
  gUsed += 2;
  if (gUsed > gCap) { gCut = 1; return 0; }
  i32 si = o * MAXD + depth;
  i32 base = si * 12;
  stEp[si] = epCoordOfArr(stEpArr, base);
  stSp[si] = (i8)spCoordOfArr(stEpArr, base);
  stD2[si] = (i8)dist2Inline(stCp[si], stEp[si], stSp[si], 99);
  stG1ready[si] = 1;
  return 1;
}

static int tryG1(i32 o, i32 depth) {
  gTryG1Calls++;
  i32 si = o * MAXD + depth;
  i32 d2min = stD2[si];
  i32 last = depth == 0 ? 6 : path[depth - 1] / 3;
  for (i32 d2 = d2min; depth + d2 < jobBestLen[gJob]; d2++) {
    i32 r = phase2(stCp[si], stEp[si], stSp[si], depth, d2, last, d2min);
    if (r >= 0) return acceptCandidate(depth + r);
    if (gCut) return 0;
  }
  return 0;
}

static void genKids(i32 o, i32 depth) {
  gGenKidsCalls++;
  i32 si = o * MAXD + depth;
  i32 togo = oD1[o] - depth;
  if (togo <= 0) { stKidCount[si] = 0; stKidsReady[si] = 1; return; }
  i32 twist = stTwist[si], flip = stFlip[si], slice = stSlice[si];
  i32 lastFace = stLastFace[si];
  i32 cpHere = stCp[si];
  i32 base = si * 18;
  i32 tBase = twist * 18, fBase = flip * 18, sBase = slice * 18, cBase = cpHere * 18;
  i32 lim = togo - 1;
  i32 n = 0;
  // Phase A: compute kid coordinates + class indices (cache-resident tables).
  // Phase B: distJ loads (DRAM) issued back-to-back for memory-level parallelism.
  i32 aM[18], aT[18], aF[18], aS[18], aIdx[18];
  i32 aN = 0;
  for (int m = 0; m < 18; m++) {
    i32 face = m / 3;
    if (face == lastFace) continue;
    if (lastFace < 6 && face == OPP[lastFace] && face < lastFace) continue;
    i32 ct = twistMove[tBase + m];
    i32 cs = sliceMove[sBase + m];
    i32 cf = flipMove[fBase + m];
    i32 lb0 = twistDist[ct];
    if (flipDist[cf] > lb0) lb0 = flipDist[cf];
    if (sliceDist[cs] > lb0) lb0 = sliceDist[cs];
    if (lb0 > lim) continue;
    aM[aN] = m; aT[aN] = ct; aF[aN] = cf; aS[aN] = cs;
    aIdx[aN] = classIdxOf(ct, cf, cs);
    aN++;
  }
  for (int i = 0; i < aN; i++) {
    i32 cd = distJGet(aIdx[i]);
    if (cd > lim) continue;
    i32 m = aM[i];
    i32 kcp = cpMove[cBase + m];
    i32 cdi = cd > 20 ? 20 : cd;
    i32 f2v = cpF2[cdi * 40320 + kcp];
    if (depth + 1 + f2v >= jobBestLen[gJob]) continue;
    kM[base + n] = (i8)m; kTwist[base + n] = aT[i]; kFlip[base + n] = aF[i]; kSlice[base + n] = aS[i];
    kCd[base + n] = (i8)cd; kCdP[base + n] = (i8)cd; kOrd[base + n] = (i8)f2v; kCp[base + n] = kcp; kEp[base + n] = -1; kD2[base + n] = 99;
    n++;
  }
  if (togo == 2) {
    // Lookahead: prune kids whose best G1 grandchild cannot beat the incumbent.
    i32 epBase = si * 12;
    i32 w = 0;
    for (int i = 0; i < n; i++) {
      int prune = 0;
      if (kCd[base + i] == 1) {
        gUsed += 4;
        if (gUsed > gCap) { gCut = 1; return; }
        i32 permBase = (i32)kM[base + i] * 12;
        i8 kidEp[12];
        for (int to = 0; to < 12; to++) kidEp[to] = stEpArr[epBase + EP_PERM[permBase + to]];
        i32 kidFace = kM[base + i] / 3;
        i32 bound = jobBestLen[gJob] - depth - 2;
        i32 minD2 = 99;
        for (int m2 = 0; m2 < 18; m2++) {
          i32 face2 = m2 / 3;
          if (face2 == kidFace) continue;
          if (face2 == OPP[kidFace] && face2 < kidFace) continue;
          i32 ct2 = twistMove[kTwist[base + i] * 18 + m2];
          i32 cf2 = flipMove[kFlip[base + i] * 18 + m2];
          i32 cs2 = sliceMove[kSlice[base + i] * 18 + m2];
          if (distJGet(classIdxOf(ct2, cf2, cs2)) != 0) continue;
          if (IN_P2[m2] != 0) continue;
          i32 permBase2 = m2 * 12;
          for (int to = 0; to < 12; to++) epScratch[to] = kidEp[EP_PERM[permBase2 + to]];
          i32 epIdx = epCoordOfArr(epScratch, 0);
          i32 spIdx = spCoordOfArr(epScratch, 0);
          i32 d2 = dist2Inline(cpMove[kCp[base + i] * 18 + m2], epIdx, spIdx, bound);
          if (d2 < minD2) minD2 = d2;
          if (minD2 < bound) break;
        }
        if (minD2 >= bound) prune = 1;
        else kOrd[base + i] = (i8)(1 + minD2);
      }
      if (!prune) {
        if (w != i) {
          kM[base + w] = kM[base + i]; kTwist[base + w] = kTwist[base + i];
          kFlip[base + w] = kFlip[base + i]; kSlice[base + w] = kSlice[base + i];
          kCd[base + w] = kCd[base + i]; kCdP[base + w] = kCdP[base + i]; kOrd[base + w] = kOrd[base + i];
          kCp[base + w] = kCp[base + i]; kC8[base + w] = kC8[base + i]; kEp[base + w] = kEp[base + i];
          kSp[base + w] = kSp[base + i]; kD2[base + w] = kD2[base + i];
        }
        w++;
      }
    }
    n = w;
  }
  if (togo == 3) {
    // Lookahead: prune kids whose best G1 great-grandchild cannot beat
    // the incumbent; order survivors by that estimate.
    i32 epBase = si * 12;
    i32 w = 0;
    for (int i = 0; i < n; i++) {
      int prune = 0;
      if (kCd[base + i] == 2) {
        gUsed += 8;
        if (gUsed > gCap) { gCut = 1; return; }
        i32 permBase = (i32)kM[base + i] * 12;
        i8 kidEp[12];
        for (int to = 0; to < 12; to++) kidEp[to] = stEpArr[epBase + EP_PERM[permBase + to]];
        i32 kidFace = kM[base + i] / 3;
        i32 bound = jobBestLen[gJob] - depth - 3;
        i32 minD2 = 99;
        for (int m2 = 0; m2 < 18 && minD2 >= bound; m2++) {
          i32 face2 = m2 / 3;
          if (face2 == kidFace) continue;
          if (face2 == OPP[kidFace] && face2 < kidFace) continue;
          i32 ct2 = twistMove[kTwist[base + i] * 18 + m2];
          i32 cf2 = flipMove[kFlip[base + i] * 18 + m2];
          i32 cs2 = sliceMove[kSlice[base + i] * 18 + m2];
          if (distJGet(classIdxOf(ct2, cf2, cs2)) != 1) continue;
          i32 permBase2 = m2 * 12;
          i8 gcEp[12];
          for (int to = 0; to < 12; to++) gcEp[to] = kidEp[EP_PERM[permBase2 + to]];
          i32 cp2 = cpMove[kCp[base + i] * 18 + m2];
          for (int m3 = 0; m3 < 18; m3++) {
            i32 face3 = m3 / 3;
            if (face3 == face2) continue;
            if (face3 == OPP[face2] && face3 < face2) continue;
            if (IN_P2[m3] != 0) continue;
            i32 ct3 = twistMove[ct2 * 18 + m3];
            i32 cf3 = flipMove[cf2 * 18 + m3];
            i32 cs3 = sliceMove[cs2 * 18 + m3];
            if (distJGet(classIdxOf(ct3, cf3, cs3)) != 0) continue;
            i32 permBase3 = m3 * 12;
            for (int to = 0; to < 12; to++) epScratch[to] = gcEp[EP_PERM[permBase3 + to]];
            i32 epIdx = epCoordOfArr(epScratch, 0);
            i32 spIdx = spCoordOfArr(epScratch, 0);
            i32 d2 = dist2Inline(cpMove[cp2 * 18 + m3], epIdx, spIdx, bound);
            if (d2 < minD2) minD2 = d2;
            if (minD2 < bound) break;
          }
        }
        if (minD2 >= bound) prune = 1;
        else kOrd[base + i] = (i8)(2 + minD2);
      }
      if (!prune) {
        if (w != i) {
          kM[base + w] = kM[base + i]; kTwist[base + w] = kTwist[base + i];
          kFlip[base + w] = kFlip[base + i]; kSlice[base + w] = kSlice[base + i];
          kCd[base + w] = kCd[base + i]; kCdP[base + w] = kCdP[base + i]; kOrd[base + w] = kOrd[base + i];
          kCp[base + w] = kCp[base + i]; kC8[base + w] = kC8[base + i]; kEp[base + w] = kEp[base + i];
          kSp[base + w] = kSp[base + i]; kD2[base + w] = kD2[base + i];
        }
        w++;
      }
    }
    n = w;
  }
  if (togo == 1) {
    i32 epBase = si * 12;
    for (int i = 0; i < n; i++) {
      if (IN_P2[kM[base + i]] != 0) continue;
      gUsed += 2;
      if (gUsed > gCap) { gCut = 1; return; }
      i32 permBase = (i32)kM[base + i] * 12;
      for (int to = 0; to < 12; to++) epScratch[to] = stEpArr[epBase + EP_PERM[permBase + to]];
      i32 epIdx = epCoordOfArr(epScratch, 0);
      i32 spIdx = spCoordOfArr(epScratch, 0);
      kEp[base + i] = epIdx; kSp[base + i] = (i8)spIdx;
      kD2[base + i] = (i8)dist2Inline(kCp[base + i], epIdx, spIdx, 99);
    }
  }
  if (togo > 1) {
    // Insertion sort by (kOrd, kCd, seeded tie-break): n <= 18, far
    // cheaper than a 512-bucket counting sort at this size. The seed
    // advances every 4M nodes per job, diversifying dive order over
    // time without affecting completeness.
    i32 kKey[18];
    for (int i = 0; i < n; i++) {
      u32 h = (u32)kTwist[base + i] * 2654435761u ^ (u32)kFlip[base + i] * 40503u ^
              (u32)kSlice[base + i] * 65599u ^ (u32)kCp[base + i] * 31u ^ (u32)gSeed * 974711u;
      kKey[i] = (kOrd[base + i] * 16 + kCd[base + i]) * 1024 + (gSeed == 0 ? 0 : (i32)((h >> 16) & 0x3FF));
    }
    for (int i = 1; i < n; i++) {
      i32 key = kKey[i];
      i32 m = kM[base + i], tw = kTwist[base + i], fl = kFlip[base + i], sl = kSlice[base + i];
      i32 cd = kCd[base + i], cdP = kCdP[base + i], cp = kCp[base + i], c8 = kC8[base + i], ord = kOrd[base + i];
      i32 k = i - 1;
      while (k >= 0 && kKey[k] > key) {
        kKey[k + 1] = kKey[k];
        kM[base + k + 1] = kM[base + k]; kTwist[base + k + 1] = kTwist[base + k];
        kFlip[base + k + 1] = kFlip[base + k]; kSlice[base + k + 1] = kSlice[base + k];
        kCd[base + k + 1] = kCd[base + k]; kCdP[base + k + 1] = kCdP[base + k];
        kCp[base + k + 1] = kCp[base + k]; kC8[base + k + 1] = kC8[base + k];
        kOrd[base + k + 1] = kOrd[base + k];
        kEp[base + k + 1] = -1; kD2[base + k + 1] = 99;
        k--;
      }
      kM[base + k + 1] = (i8)m; kTwist[base + k + 1] = tw; kFlip[base + k + 1] = fl; kSlice[base + k + 1] = sl;
      kCd[base + k + 1] = (i8)cd; kCdP[base + k + 1] = (i8)cdP; kCp[base + k + 1] = cp; kC8[base + k + 1] = c8;
      kOrd[base + k + 1] = (i8)ord; kEp[base + k + 1] = -1; kD2[base + k + 1] = 99;
      kKey[k + 1] = key;
    }
  } else {
    for (int i = 1; i < n; i++) {
      i32 m = kM[base + i], tw = kTwist[base + i], fl = kFlip[base + i], sl = kSlice[base + i];
      i32 cd = kCd[base + i], cdP = kCdP[base + i], cp = kCp[base + i], c8 = kC8[base + i], ep = kEp[base + i], sp = kSp[base + i], d2 = kD2[base + i];
      i32 k = i - 1;
      while (k >= 0 && (kCd[base + k] > cd ||
        (kCd[base + k] == cd && (kD2[base + k] > d2 || (kD2[base + k] == d2 && kM[base + k] > m))))) {
        kM[base + k + 1] = kM[base + k]; kTwist[base + k + 1] = kTwist[base + k];
        kFlip[base + k + 1] = kFlip[base + k]; kSlice[base + k + 1] = kSlice[base + k];
        kCd[base + k + 1] = kCd[base + k]; kCdP[base + k + 1] = kCdP[base + k]; kCp[base + k + 1] = kCp[base + k]; kC8[base + k + 1] = kC8[base + k];
        kEp[base + k + 1] = kEp[base + k]; kSp[base + k + 1] = kSp[base + k]; kD2[base + k + 1] = kD2[base + k];
        k--;
      }
      kM[base + k + 1] = (i8)m; kTwist[base + k + 1] = tw; kFlip[base + k + 1] = fl; kSlice[base + k + 1] = sl;
      kCd[base + k + 1] = (i8)cd; kCdP[base + k + 1] = (i8)cdP; kCp[base + k + 1] = cp; kC8[base + k + 1] = c8; kEp[base + k + 1] = ep; kSp[base + k + 1] = (i8)sp; kD2[base + k + 1] = (i8)d2;
    }
  }
  stKidCount[si] = (i8)n;
  stKidsReady[si] = 1;
}

static void makeFrame(i32 o, i32 depth, i32 twist, i32 flip, i32 slice,
                      i32 lastFace, i32 lastMove, i32 cpCoord,
                      i32 preEp, i32 preSp, i32 preD2) {
  i32 si = o * MAXD + depth;
  stTwist[si] = twist; stFlip[si] = flip; stSlice[si] = slice;
  stLastFace[si] = (i8)lastFace; stLastMove[si] = (i8)lastMove;
  stKidIdx[si] = 0; stKidsReady[si] = 0; stG1done[si] = 0; stG1ready[si] = 0;
  stCp[si] = cpCoord; stD2[si] = 99;
  i32 epBase = si * 12;
  if (depth == 0) {
    for (int i = 0; i < 12; i++) stEpArr[epBase + i] = (i8)oEp[o * 12 + i];
  } else if (depth >= oD1[o] - 3) {
    if (depth == oD1[o] - 3) {
      // Parent epArr is stale (not maintained at shallow depths): replay.
      for (int i = 0; i < 12; i++) stEpArr[epBase + i] = (i8)oEp[o * 12 + i];
      for (int d = 1; d <= depth; d++) {
        i32 mv = d == depth ? lastMove : stLastMove[o * MAXD + d];
        i32 permBase = mv * 12;
        for (int to = 0; to < 12; to++) epScratch[to] = stEpArr[epBase + EP_PERM[permBase + to]];
        for (int to = 0; to < 12; to++) stEpArr[epBase + to] = epScratch[to];
      }
    } else {
      i32 parentBase = (si - 1) * 12;
      i32 permBase = lastMove * 12;
      for (int to = 0; to < 12; to++) stEpArr[epBase + to] = stEpArr[parentBase + EP_PERM[permBase + to]];
    }
  }
  if (depth == oD1[o] && twist == 0 && flip == 0 && slice == SOLVED_SLICE &&
      (depth == 0 || IN_P2[lastMove] == 0)) {
    if (preEp >= 0) {
      stEp[si] = preEp; stSp[si] = (i8)preSp; stD2[si] = (i8)preD2; stG1ready[si] = 1;
    } else {
      readG1Coords(o, depth);
    }
  } else {
    stG1done[si] = 1;
  }
  genKids(o, depth);
}

static i32 cpOfOrient(i32 o) {
  i32 idx = 0;
  for (int i = 0; i < 8; i++) {
    i32 cnt = 0;
    i32 v = oCp[o * 8 + i];
    for (int j = i + 1; j < 8; j++) if (oCp[o * 8 + j] < v) cnt++;
    idx += cnt * FACT[7 - i];
  }
  return idx;
}

static i32 runOrientation(i32 o, i32 cap) {
  gOrient = o;
  gUsed = 0;
  gCap = cap;
  gCut = 0;
  i32 job = gJob;
  while (gUsed < cap) {
    if (oD1[o] >= jobBestLen[job]) { oProven[o] = 1; break; }
    if (oSp[o] == 0) {
      makeFrame(o, 0, oTwist0[o], oFlip0[o], oSlice0[o], 6, -1, cpOfOrient(o), -1, 0, 99);
      oSp[o] = 1;
      if (gCut) break;
    }
    for (int i = 1; i < oSp[o]; i++) path[i - 1] = stLastMove[o * MAXD + i];
    while (oSp[o] > 0) {
      if (gUsed >= cap) break;
      i32 depth = oSp[o] - 1;
      i32 si = o * MAXD + depth;
      if (stKidsReady[si] == 0) {
        genKids(o, depth);
        if (gCut) break;
        continue;
      }
      if (stG1done[si] == 0) {
        stG1done[si] = 1;
        if (stG1ready[si] == 0 && !readG1Coords(o, depth)) { stG1done[si] = 0; break; }
        if (tryG1(o, depth)) { oSpent[o] += gUsed; return gUsed; }
        if (gCut) { stG1done[si] = 0; break; }
        continue;
      }
      if (stKidIdx[si] >= stKidCount[si]) { oSp[o]--; continue; }
      i32 base = si * 18;
      i32 i = stKidIdx[si]++;
      if (depth + 1 + cpF2[(kCdP[base + i] > 20 ? 20 : kCdP[base + i]) * 40320 + kCp[base + i]] >= jobBestLen[job]) continue;
      gUsed++;
      path[depth] = kM[base + i];
      makeFrame(o, depth + 1, kTwist[base + i], kFlip[base + i], kSlice[base + i],
        kM[base + i] / 3, kM[base + i],
        kCp[base + i], kEp[base + i], kSp[base + i], kD2[base + i]);
      oSp[o] = depth + 2;
      if (gCut) break;
    }
    if (gCut || gUsed >= cap) break;
    if (oSp[o] == 0) {
      oLastLevelCost[o] = oSpent[o] + gUsed - oLevelStart[o];
      oLevelStart[o] = oSpent[o] + gUsed;
      oD1[o]++;
    } else break;
  }
  if (oD1[o] >= jobBestLen[job]) oProven[o] = 1;
  oSpent[o] += gUsed;
  return gUsed;
}

// --------------------------------------------------------------- exports

__attribute__((visibility("default"))) void init(void) {
  for (int j = 0; j < 10; j++) IN_P2[P2_MOVES[j]] = 1;
  for (int f = 0; f < 6; f++) {
    int first = -1;
    for (int to = 0; to < 8; to++) if (BASIC_CP[f * 8 + to] != to) { first = to; break; }
    int cur = first;
    for (int k = 0; k < 4; k++) {
      CYC_CP[f * 4 + k] = (i8)cur;
      CYC_CO[f * 4 + k] = BASIC_CO[f * 8 + cur];
      cur = BASIC_CP[f * 8 + cur];
    }
    first = -1;
    for (int to = 0; to < 12; to++) if (BASIC_EP[f * 12 + to] != to) { first = to; break; }
    cur = first;
    for (int k = 0; k < 4; k++) {
      CYC_EP[f * 4 + k] = (i8)cur;
      CYC_EO[f * 4 + k] = BASIC_EO[f * 12 + cur];
      cur = BASIC_EP[f * 12 + cur];
    }
  }
  for (int m = 0; m < 18; m++) {
    int q = (m / 3) * 12;
    for (int to = 0; to < 12; to++) EP_PERM[m * 12 + to] = BASIC_EP[q + to];
    for (int k = 0; k < m % 3; k++) {
      for (int to = 0; to < 12; to++) {
        i32 prev = EP_PERM[m * 12 + to];
        EP_PERM[m * 12 + to] = BASIC_EP[q + prev];
      }
    }
  }
  buildRotations();
  buildTwistMove();
  buildFlipMove();
  buildSliceMove();
  buildCpMove();
  buildEpMove();
  buildSpMove();
  static const i8 ALL18[18] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17};
  static const i8 IDX10[10] = {0,1,2,3,4,5,6,7,8,9};
  static u16 spMoveW[24 * 10];
  for (int i = 0; i < 240; i++) spMoveW[i] = spMove[i];
  buildPrunePair(csPrun, 40320, 24, 10, cpMove, 18, P2_MOVES, spMoveW, 10, IDX10, 0, 0);
  buildPrunePair(esPrun, 40320, 24, 10, epMove, 10, IDX10, spMoveW, 10, IDX10, 0, 0);
  buildP2Exact();
  buildCoordDists();
  buildCpBound();
  buildEpBound();
  buildSymPruning();
}

__attribute__((visibility("default"))) int newJob(int job) {
  i32 fl[54];
  for (int i = 0; i < 54; i++) fl[i] = inputBuf[i];
  i32 cp[8], co[8], ep[12], eo[12];
  if (!fromFacelets(fl, cp, co, ep, eo)) return -1;
  for (int i = 0; i < 8; i++) { jobCp[job * 8 + i] = cp[i]; jobCo[job * 8 + i] = co[i]; }
  for (int i = 0; i < 12; i++) { jobEp[job * 12 + i] = ep[i]; jobEo[job * 12 + i] = eo[i]; }
  jobBestLen[job] = 31;
  jobDone[job] = 0;
  for (int rp = 0; rp < REPLICAS; rp++) {
    repSeed[job * REPLICAS + rp] = rp * 7919;
    repSpent[job * REPLICAS + rp] = 0;
    repQuantum[job * REPLICAS + rp] = 500000;
  }
  i32 lb = 0;
  i32 rcp[8], rco[8], rep[12], reo[12];
  i32 icp[8], ico[8], iep[12], ieo[12];
  for (int axis = 0; axis < 3; axis++) {
    rotateCube(cp, co, ep, eo, axis, rcp, rco, rep, reo);
    i32 d1 = dist1(twistOf(rco), flipOf(reo), sliceOf(rep));
    if (d1 > lb) lb = d1;
    for (int inv = 0; inv < 2; inv++) {
      for (int rp = 0; rp < REPLICAS; rp++) {
      i32 o = (job * REPLICAS + rp) * ORIENTS + axis * 2 + inv;
      if (inv == 1) invertCube(rcp, rco, rep, reo, icp, ico, iep, ieo);
      i32 *scp = inv == 1 ? icp : rcp;
      i32 *sco = inv == 1 ? ico : rco;
      i32 *sep = inv == 1 ? iep : rep;
      i32 *seo = inv == 1 ? ieo : reo;
      for (int i = 0; i < 8; i++) { oCp[o * 8 + i] = scp[i]; oCo[o * 8 + i] = sco[i]; }
      for (int i = 0; i < 12; i++) { oEp[o * 12 + i] = sep[i]; oEo[o * 12 + i] = seo[i]; }
      oTwist0[o] = twistOf(sco);
      oFlip0[o] = flipOf(seo);
      oSlice0[o] = sliceOf(sep);
      oD1[o] = dist1(oTwist0[o], oFlip0[o], oSlice0[o]);
      oSpent[o] = 0; oLevelStart[o] = 0; oLastLevelCost[o] = 1000;
      oSp[o] = 0;
      oProven[o] = 0;
      oAxis[o] = axis;
      oInv[o] = (u8)inv;
      }
    }
  }
  jobLB[job] = lb;
  return 0;
}

static i32 runReplica(i32 job, i32 rep, i32 slice) {
  i32 remaining = slice;
  i32 rIdx = job * REPLICAS + rep;
  gSeed = repSeed[rIdx];
  while (remaining > 0) {
    int progressed = 0;
    for (int oi = 0; oi < ORIENTS; oi++) {
      if (remaining <= 0) break;
      i32 o = rIdx * ORIENTS + oi;
      if (oProven[o] != 0) continue;
      progressed = 1;
      i32 cap = repQuantum[rIdx] < remaining ? repQuantum[rIdx] : remaining;
      i32 used = runOrientation(o, cap);
      remaining -= used;
      repSpent[rIdx] += used;
      if (repSpent[rIdx] >= (repSeed[rIdx] - rep * 7919 + 1) * 4000000) {
        repSeed[rIdx]++;
        gSeed = repSeed[rIdx];
      }
    }
    if (!progressed) break;
    if (repQuantum[rIdx] < 32000000) repQuantum[rIdx] *= 2;
  }
  return slice - remaining;
}

__attribute__((visibility("default"))) int runJob(int job, int slice) {
  gJob = job;
  if (jobDone[job] != 0) return 0;
  repQuantum[job * REPLICAS] = 500000;
  i32 used = runReplica(job, 0, slice);
  int allProven = 1;
  for (int o = job * REPLICAS * ORIENTS; o < (job + 1) * REPLICAS * ORIENTS; o++)
    if (oProven[o] == 0) allProven = 0;
  if (allProven) jobDone[job] = 1;
  return used;
}

__attribute__((visibility("default"))) int jobBestLenOf(int job) { return jobBestLen[job]; }
__attribute__((visibility("default"))) int jobDoneOf(int job) { return jobDone[job]; }
__attribute__((visibility("default"))) int jobLowerBoundOf(int job) { return jobLB[job]; }

__attribute__((visibility("default"))) int getSolution(int job) {
  i32 len = jobBestLen[job];
  if (len > 30) return -1;
  for (int i = 0; i < len; i++) outputBuf[i] = (u8)jobBest[job * MAXD + i];
  return len;
}

__attribute__((visibility("default"))) int solveGuaranteed(int job) {
  gJob = job;
  runOrientation(job * REPLICAS * ORIENTS, 2147483647);
  return getSolution(job);
}

__attribute__((visibility("default"))) int dbgP2Count(void) { return p2Count; }
__attribute__((visibility("default"))) int dbgTcPrevOverflow(void) { return tcPrevOverflow; }
__attribute__((visibility("default"))) int dbgGtc(int tc, int c, int which) { return which == 0 ? GtcCp[tc * 40320 + c] : GtcEp[tc * 40320 + c]; }
__attribute__((visibility("default"))) int dbgTcOf(int t) { return twistClass[t]; }
__attribute__((visibility("default"))) int dbgC8Of(int job, int orient) { return coord8OfArr(&stEpArr[(job * REPLICAS * ORIENTS + orient) * MAXD * 12]); }
__attribute__((visibility("default"))) int dbgRootTcCp(int job, int orient) {
  i32 o = job * REPLICAS * ORIENTS + orient;
  return twistClass[oTwist0[o]] * 100000 + cpOfOrient(o);
}
static int gViolA, gViolB;
__attribute__((visibility("default"))) int dbgCheckJoint(void) {
  int viol = 0;
  gViolA = 0; gViolB = 0;
  // Canonical classes: classIdxOf(rep) == index; all canonical reached;
  // BFS consistency: neighbor class with d-1 exists.
  for (int tc = 0; tc < nTwistClass; tc++) {
    i32 tRep = twistRep[tc];
    for (int f = 0; f < 2048; f++) {
      for (int s = 0; s < 495; s++) {
        i32 idx = (tc * 2048 + f) * 495 + s;
        i32 d = distJ[idx];
        int canonical = (classIdxOf(tRep, f, s) == idx);
        if (canonical && d < 0) { gViolA++; continue; }
        if (!canonical && d >= 0) { gViolB++; continue; }
        if (d <= 0) continue;
        int ok = 0;
        for (int m = 0; m < 18 && !ok; m++) {
          i32 t2 = twistMove[tRep * 18 + m];
          i32 f2 = flipMove[f * 18 + m];
          i32 s2 = sliceMove[s * 18 + m];
          if (distJ[classIdxOf(t2, f2, s2)] == d - 1) ok = 1;
        }
        if (!ok) viol++;
      }
    }
  }
  return viol;
}
__attribute__((visibility("default"))) int dbgSymViol(void) { return gSymViol; }
__attribute__((visibility("default"))) int dbgSelfCheck(void) {
  gSymViol = 0;
for (int sym = 0; sym < 16; sym++) {
  for (int m = 0; m < 18; m++) {
    i32 mp = conjMove[sym * 18 + m];
    if (mp < 0) { gSymViol++; continue; }
    for (int f = 0; f < 2048; f += 3) {
      for (int s = 0; s < 495; s += 5) {
        i32 lhs = flipSym[sym * 2048 + flipMove[f * 18 + m]] ^ flipAdj[sym * 495 + sliceMove[s * 18 + m]];
        i32 rhs = flipMove[(flipSym[sym * 2048 + f] ^ flipAdj[sym * 495 + s]) * 18 + mp];
        if (lhs != rhs) gSymViol++;
      }
    }
  }
}
for (int sym = 0; sym < 16; sym++) {
  for (int t = 0; t < 2187; t += 7) {
    for (int f = 0; f < 2048; f += 11) {
      for (int s = 0; s < 495; s += 13) {
        i32 a = classIdxOf(t, f, s);
        i32 b = classIdxOf(twistSym[sym * 2187 + t],
                           flipSym[sym * 2048 + f] ^ flipAdj[sym * 495 + s],
                           sliceSymT[sym * 495 + s]);
        if (a != b) gSymViol++;
      }
    }
  }
}

  return gSymViol;
}
__attribute__((visibility("default"))) int dbgSymCubeFail(void) { return gSymCubeFail; }
static i32 gLawFail[288];
__attribute__((visibility("default"))) int dbgLawFailAt(int i) { return gLawFail[i]; }
static i32 gFlipDepFirst[52];
__attribute__((visibility("default"))) int dbgFlipDepFirst(int i) { return gFlipDepFirst[i]; }
__attribute__((visibility("default"))) int dbgFlipDep(int sym) {
  gFlipDepFirst[0] = -1;
  // Count states where flip(sigma(state)) != flipSym[sym][flip(state)].
  int viol = 0;
  i32 rcp[8], rco[8], rep[12], reo[12];
  static i8 slicePos2[495 * 4];
  for (int a = 0; a < 12; a++) for (int b = a + 1; b < 12; b++)
    for (int d = b + 1; d < 12; d++) for (int e = d + 1; e < 12; e++) {
      i32 coord = cnk(a, 1) + cnk(b, 2) + cnk(d, 3) + cnk(e, 4);
      slicePos2[coord * 4] = (i8)a; slicePos2[coord * 4 + 1] = (i8)b;
      slicePos2[coord * 4 + 2] = (i8)d; slicePos2[coord * 4 + 3] = (i8)e;
    }
  for (int f = 0; f < 2048; f += 5) {
    for (int sl = 0; sl < 495; sl += 7) {
      solvedInto(sCp, sCo, sEp, sEo);
      i32 sm = 0;
      for (int k = 0; k < 11; k++) { sEo[k] = (f >> (10 - k)) & 1; sm += sEo[k]; }
      sEo[11] = sm & 1;
      i32 p0 = slicePos2[sl * 4], p1 = slicePos2[sl * 4 + 1], p2 = slicePos2[sl * 4 + 2], p3 = slicePos2[sl * 4 + 3];
      i32 ud = 0, slc = 8;
      for (int i = 0; i < 12; i++) {
        if (i == p0 || i == p1 || i == p2 || i == p3) sEp[i] = slc++;
        else sEp[i] = ud++;
      }
      i32 inv = 0;
      for (int i = 0; i < 12; i++) for (int j = i + 1; j < 12; j++) if (sEp[j] < sEp[i]) inv++;
      if (inv & 1) {
        i32 first = -1;
        for (int i = 0; i < 12; i++) {
          if (i == p0 || i == p1 || i == p2 || i == p3) continue;
          if (first < 0) first = i;
          else { i32 tmp = sEp[first]; sEp[first] = sEp[i]; sEp[i] = tmp; break; }
        }
      }
      symCube(sCp, sCo, sEp, sEo, sym, rcp, rco, rep, reo);
      if (flipOf(reo) != flipSym[sym * 2048 + f]) {
        viol++;
        if (gFlipDepFirst[0] < 0) {
          gFlipDepFirst[0] = f; gFlipDepFirst[1] = sl;
          gFlipDepFirst[2] = flipOf(reo); gFlipDepFirst[3] = flipSym[sym * 2048 + f];
          for (int i = 0; i < 12; i++) { gFlipDepFirst[4 + i] = sEp[i]; gFlipDepFirst[16 + i] = sEo[i]; gFlipDepFirst[28 + i] = rep[i]; gFlipDepFirst[40 + i] = reo[i]; }
        }
      }
    }
  }
  return viol;
}
__attribute__((visibility("default"))) int dbgSymLaw(int which) {
  // Count (sym,m) pairs with no conjugate move m' consistent across all
  // three coordinates (twist, flip, slice).
  int viol = 0;
  for (int sym = 0; sym < 16; sym++) {
    for (int m = 0; m < 18; m++) {
      int found = 0;
      for (int cand = 0; cand < 18 && !found; cand++) {
        int ok = 1;
        for (int t = 0; t < 2187 && ok; t++)
          if (twistSym[sym * 2187 + twistMove[t * 18 + m]] != twistMove[twistSym[sym * 2187 + t] * 18 + cand]) ok = 0;
        for (int f = 0; f < 2048 && ok; f++)
          if (flipSym[sym * 2048 + flipMove[f * 18 + m]] != flipMove[flipSym[sym * 2048 + f] * 18 + cand]) ok = 0;
        for (int sl = 0; sl < 495 && ok; sl++)
          if (sliceSymT[sym * 495 + sliceMove[sl * 18 + m]] != sliceMove[sliceSymT[sym * 495 + sl] * 18 + cand]) ok = 0;
        if (ok) found = 1;
      }
      if (!found) { if (viol < 288) gLawFail[viol] = sym * 18 + m; viol++; }
    }
  }
  return viol;
}
__attribute__((visibility("default"))) int dbgViolA(void) { return gViolA; }
__attribute__((visibility("default"))) int dbgViolB(void) { return gViolB; }
__attribute__((visibility("default"))) int dbgNTf(void) { return nTwistClass; }
__attribute__((visibility("default"))) int dbgSplit(int which) {
  if (which == 0) return gP1Pushes;
  if (which == 1) return gP2Nodes;
  if (which == 2) return gTryG1Calls;
  return gGenKidsCalls;
}
__attribute__((visibility("default"))) double dbgCountLevel(int job, int orient, int level) {
  // Count phase-1 nodes in the level tree (exact dist1 pruning, move rules).
  i32 t0 = oTwist0[job * REPLICAS * ORIENTS + orient];
  i32 f0 = oFlip0[job * REPLICAS * ORIENTS + orient];
  i32 s0 = oSlice0[job * REPLICAS * ORIENTS + orient];
  static i32 stT[32], stF[32], stS[32], stM[32], stI[32];
  static i32 kT[32 * 18], kF[32 * 18], kS[32 * 18], kMv[32 * 18], kN[32];
  double count = 0;
  int depth = 0;
  stT[0] = t0; stF[0] = f0; stS[0] = s0; stM[0] = 6; stI[0] = 0;
  // generate kids for frame 0
  for (;;) {
    if (depth == level) { count += 1; depth--; if (depth < 0) break; continue; }
    if (stI[depth] == 0) {
      int n = 0;
      int lim = level - depth - 1;
      int lastFace = stM[depth];
      for (int m = 0; m < 18; m++) {
        int face = m / 3;
        if (face == lastFace) continue;
        if (lastFace < 6 && face == OPP[lastFace] && face < lastFace) continue;
        i32 ct = twistMove[stT[depth] * 18 + m];
        i32 cf = flipMove[stF[depth] * 18 + m];
        i32 cs = sliceMove[stS[depth] * 18 + m];
        if (distJ[classIdxOf(ct, cf, cs)] > lim) continue;
        kT[depth * 18 + n] = ct; kF[depth * 18 + n] = cf; kS[depth * 18 + n] = cs; kMv[depth * 18 + n] = m;
        n++;
      }
      kN[depth] = n;
    }
    if (stI[depth] < kN[depth]) {
      int i = stI[depth]++;
      count += 1;
      depth++;
      stT[depth] = kT[(depth - 1) * 18 + i];
      stF[depth] = kF[(depth - 1) * 18 + i];
      stS[depth] = kS[(depth - 1) * 18 + i];
      stM[depth] = kMv[(depth - 1) * 18 + i] / 3;
      stI[depth] = 0;
    } else {
      depth--;
      if (depth < 0) break;
    }
  }
  return count;
}
__attribute__((visibility("default"))) int dbgNMask2(void) { return nMask2; }
__attribute__((visibility("default"))) int dbgDistinctMasks(void) {
  static i8 seen[65536];
  int n = 0;
  for (int t = 0; t < 2187; t++) if (!seen[twistTieMask[t]]) { seen[twistTieMask[t]] = 1; n++; }
  return n;
}
__attribute__((visibility("default"))) int dbgMaxDistJ(void) { return maxDistJ; }
__attribute__((visibility("default"))) int dbgDistJ(int t, int f, int s) { return distJ[classIdxOf(t, f, s)]; }

__attribute__((visibility("default"))) void *memset(void *dst, int c, unsigned long n) {
  u8 *d = (u8 *)dst;
  for (unsigned long i = 0; i < n; i++) d[i] = (u8)c;
  return dst;
}
__attribute__((visibility("default"))) void *memcpy(void *dst, const void *src, unsigned long n) {
  u8 *d = (u8 *)dst;
  const u8 *s = (const u8 *)src;
  for (unsigned long i = 0; i < n; i++) d[i] = s[i];
  return dst;
}
__attribute__((visibility("default"))) void *memmove(void *dst, const void *src, unsigned long n) {
  u8 *d = (u8 *)dst;
  const u8 *s = (const u8 *)src;
  if (d < s) { for (unsigned long i = 0; i < n; i++) d[i] = s[i]; }
  else { for (unsigned long i = n; i > 0; i--) d[i - 1] = s[i - 1]; }
  return dst;
}
