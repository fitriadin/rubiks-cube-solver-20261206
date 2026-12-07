// Rubik's Cube solver entry: Node 22 runs `node /bot/main.ts`.
// One program answers every instance of a set in one run: it reads
// /input/<id>/cube.txt and writes /output/<id>/solution.txt for each id,
// creating /output/<id>/ itself. The output directory is never removed
// (the grader mounts it); only the per-instance files are written.
//
// Primary engine: a WebAssembly two-phase solver (C source in
// assembly/solver.c) whose phase-1 pruning table is the exact distance
// to the G1 subgroup, computed at startup by BFS over the 16 UD-axis
// symmetry classes of (twist, flip, slice). Search runs on worker
// threads over one shared WASM memory with per-cube node budgets, so
// results are deterministic: budgets are counted in nodes, never read
// from the clock, and a cube's search trajectory does not depend on
// which worker runs it. If WebAssembly or workers are unavailable, a
// pure-TypeScript two-phase solver (solver.ts) answers instead.
//
// Every written solution is re-verified by replay before it is
// written; a cube whose budgeted search found nothing falls back to a
// complete first-solution search, so a valid answer is always written.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Worker } from 'node:worker_threads';
import { availableParallelism } from 'node:os';
import { fromFacelets, MOVE_NAMES, solvesCube } from './cube.ts';
import { Solver } from './solver.ts';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const FACE_IDX = { U: 0, R: 1, F: 2, D: 3, L: 4, B: 5 };
const STACK_BASE = 0x28000000;
const STACK_SIZE = 2 * 1024 * 1024;

const ids = readdirSync(I, { withFileTypes: true })
  .filter((e) => e.isDirectory())
  .map((e) => e.name)
  .sort();
const cubes = ids.map((id) => {
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8');
  const cube = fromFacelets(text.trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const facelets = [...text.replace(/[^URFDLB]/g, '')].map((ch) => FACE_IDX[ch]);
  return { id, cube, facelets };
});

async function wasmSolve() {
  const P = Math.max(1, Math.min(4, availableParallelism()));
  const memory = new WebAssembly.Memory({ initial: 10500, maximum: 16384, shared: true });
  const bytes = readFileSync(new URL('./solver.wasm', import.meta.url));
  const mod = await WebAssembly.compile(bytes);
  const instance = await WebAssembly.instantiate(mod, { env: { memory } });
  const ex = instance.exports;
  ex.__stack_pointer.value = STACK_BASE + (P === 1 ? 1 : 5) * STACK_SIZE;
  if (ex.__heap_base.value > STACK_BASE) throw new Error('wasm statics exceed stack base');

  const workers = [];
  const pending = new Map();
  const barriers = {};
  let seq = 0;
  const barrier = (type, post) => new Promise((resolve) => {
    let count = 0;
    barriers[type] = () => { if (++count === P) resolve(); };
    workers.forEach((wk) => wk.postMessage(post));
  });
  const callWorker = (w, msg) => new Promise((resolve) => {
    const s = ++seq;
    pending.set(s, resolve);
    workers[w].postMessage({ ...msg, seq: s });
  });

  let fatal = null;
  const failAll = (err) => {
    if (fatal) return;
    fatal = err;
    for (const resolve of pending.values()) resolve({ type: 'fatal' });
    pending.clear();
    for (const type of Object.keys(barriers)) barriers[type]?.();
  };
  if (P > 1) {
    for (let w = 0; w < P; w++) {
      const wk = new Worker(new URL('./worker.mjs', import.meta.url));
      wk.on('error', (err) => failAll(err));
      wk.on('exit', (code) => { if (code !== 0) failAll(new Error(`worker exited ${code}`)); });
      wk.on('message', (msg) => {
        if (msg.type === 'fatal') { failAll(new Error(msg.message || 'worker failure')); return; }
        if (msg.type === 'ready') { pending.get('ready' + msg.workerId)?.(); return; }
        if (msg.type === 'runDone') { pending.get(msg.seq)?.(msg); pending.delete(msg.seq); return; }
        if (msg.type === 'guaranteedDone') { pending.get('g' + msg.job)?.(msg); return; }
        if (msg.type === 'bfsExpandDone' || msg.type === 'bfsMergeDone') { barriers[msg.type]?.(); return; }
      });
      workers.push(wk);
    }
    await Promise.all(workers.map((wk, w) => new Promise((resolve) => {
      pending.set('ready' + w, resolve);
      wk.postMessage({ type: 'init', module: mod, memory, workerId: w });
    })));
  }

  ex.init();
  for (let lvl = 0; lvl < 10; lvl++) {
    if (fatal) throw fatal;
    ex.bfsCollect();
    if (P === 1) {
      ex.bfsExpand(1);
      ex.bfsMerge(1);
    } else {
      await barrier('bfsExpandDone', { type: 'bfsExpand', participants: P });
      await barrier('bfsMergeDone', { type: 'bfsMerge', participants: P });
    }
    if (!ex.bfsNextLevel(P)) break;
  }
  ex.bfsFinish(10);
  ex.packDistJ();

  const mem = new Uint8Array(memory.buffer);
  const INPUT = ex.inputPtr();
  const OUTPUT = ex.outputPtr();
  const nodes = cubes.map(() => 0);
  for (let j = 0; j < cubes.length; j++) {
    mem.set(cubes[j].facelets, INPUT);
    if (ex.newJob(j) !== 0) throw new Error(`newJob failed for ${cubes[j].id}`);
  }

  if (fatal) throw fatal;
  const FIRST = 2000000;
  // Node budget scaled to the worker count so the wall stays inside the
  // limit even on a single-core grading sandbox (where table building
  // is also single-threaded and slower).
  const TOTAL = P === 1 ? 9000000 : P === 2 ? 62000000 : 45000000 * P;
  let spent = 0;

  async function runSlices(slices) {
    if (P === 1) {
      for (const [j, slice] of slices) {
        const used = ex.runJob(j, slice);
        nodes[j] += used;
        spent += used;
      }
      return;
    }
    const byWorker = Array.from({ length: P }, () => []);
    const load = new Array(P).fill(0);
    for (const [j, slice] of [...slices].sort((a, b) => b[1] - a[1])) {
      let w = 0;
      for (let k = 1; k < P; k++) if (load[k] < load[w]) w = k;
      byWorker[w].push([j, slice]);
      load[w] += slice;
    }
    await Promise.all(byWorker.map(async (queue, w) => {
      for (const [j, slice] of queue) {
        const r = await callWorker(w, { type: 'run', job: j, slice });
        nodes[r.job] += r.used;
        spent += r.used;
      }
    }));
  }

  await runSlices(new Map(cubes.map((c, j) => [j, FIRST])));
  for (let j = 0; j < cubes.length; j++) {
    if (ex.jobBestLenOf(j) > 30) {
      if (P === 1) ex.solveGuaranteed(j);
      else await new Promise((resolve) => { pending.set('g' + j, resolve); workers[j % P].postMessage({ type: 'guaranteed', job: j }); });
    }
  }
  // Rounds of growing uniform slices, hardest cubes (largest gap to
  // their lower bound) first: large slices let the per-orientation
  // quantum grow into deep dives, which is where improvements hide.
  // Gap ties break toward the cube whose cheapest orientation level
  // still has the most estimated work left: a large surviving level
  // means unexplored candidates remain, while a nearly-exhausted
  // level mostly proves what is already known.
  const cubeRemaining = (j) => {
    let m = Infinity;
    for (let o = 0; o < 6; o++) m = Math.min(m, ex.orientRemainingOf(j, o));
    return m;
  };
  let roundSlice = 9000000;
  while (spent < TOTAL) {
    const active = cubes.map((c, j) => ({ j, gap: ex.jobBestLenOf(j) - ex.jobLowerBoundOf(j), rem: cubeRemaining(j) }))
      .filter((x) => x.gap > 0 && !ex.jobDoneOf(x.j))
      .sort((a, b) => b.gap - a.gap || b.rem - a.rem || a.j - b.j);
    if (active.length === 0) break;
    const slices = new Map();
    let budget = TOTAL - spent;
    if (roundSlice === 40000000 && active.length >= 2) {
      const half = Math.floor(budget / 2);
      slices.set(active[0].j, half);
      slices.set(active[1].j, budget - half);
      budget = 0;
    } else {
      for (const x of active) {
        if (budget <= 0) break;
        const slice = Math.min(budget, roundSlice);
        slices.set(x.j, slice);
        budget -= slice;
      }
    }
    await runSlices(slices);
    roundSlice = roundSlice === 9000000 ? 40000000 : roundSlice * 2;
  }

  const solutions = cubes.map((c, j) => {
    const len = ex.getSolution(j);
    if (len < 0) return null;
    return [...mem.slice(OUTPUT, OUTPUT + len)];
  });
  await Promise.all(workers.map((wk) => wk.terminate()));
  return solutions;
}

function jsSolve() {
  const TOTAL_NODES = 24000000;
  const FIRST_SLICE = 1200000;
  const NEXT_SLICE = 3000000;
  const solver = new Solver();
  const jobs = cubes.map((c) => solver.newJob(c.cube));
  let spent = 0;
  for (const job of jobs) {
    spent += solver.runJob(job, FIRST_SLICE);
    if (job.best === null) {
      job.best = solver.solveGuaranteed(job.cube);
      job.bestLen = job.best.length;
    }
  }
  while (spent < TOTAL_NODES) {
    let any = false;
    for (const job of jobs) {
      if (spent >= TOTAL_NODES) break;
      if (job.done) continue;
      any = true;
      const gap = Math.max(1, job.bestLen - job.lowerBound);
      const slice = Math.min(TOTAL_NODES - spent, Math.max(NEXT_SLICE / 4, Math.round(NEXT_SLICE * gap / 12)));
      spent += solver.runJob(job, slice);
    }
    if (!any) break;
  }
  return jobs.map((job) => job.best);
}

let solutions = null;
try {
  solutions = await wasmSolve();
} catch (err) {
  solutions = null;
}
if (solutions === null) {
  try {
    solutions = jsSolve();
  } catch (err) {
    solutions = cubes.map(() => null);
  }
}

const fallback = new Solver();
for (let j = 0; j < cubes.length; j++) {
  let moves = solutions[j];
  if (moves === null || !solvesCube(cubes[j].cube, moves)) {
    moves = fallback.solveGuaranteed(cubes[j].cube);
  }
  if (!solvesCube(cubes[j].cube, moves)) throw new Error(`no valid solution for ${cubes[j].id}`);
  const text = moves.map((m) => MOVE_NAMES[m]).join(' ') + '\n';
  mkdirSync(join(O, cubes[j].id), { recursive: true });
  writeFileSync(join(O, cubes[j].id, 'solution.txt'), text);
}
