// Rubik's Cube solver entry: Node 22 runs `node /bot/main.ts`.
// One program answers every instance of a set in one run: it reads
// /input/<id>/cube.txt and writes /output/<id>/solution.txt for each id,
// creating /output/<id>/ itself. The output directory is never removed
// (the grader mounts it); only the per-instance files are written.
//
// The search budget is counted in nodes, never read from the clock, so
// two executions write byte-identical outputs. Allocation is adaptive:
// a first slice gives every cube a safe verified solution, then further
// slices cycle through the cubes weighted by the gap between each
// incumbent and its lower bound. Every written solution is re-verified
// by replay before it is written; a cube whose budgeted search found
// nothing falls back to a complete first-solution search, so a valid
// answer is always written.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { fromFacelets, MOVE_NAMES, solvesCube } from './cube.ts';
import { Solver } from './solver.ts';

// Total node budget for the set, and the slice sizes. Tuned so the whole
// run (table build included) finishes well inside the 60-second wall on
// one CPU, with margin for a slower grading sandbox.
const TOTAL_NODES = 24000000;
const FIRST_SLICE = 1200000;
const NEXT_SLICE = 3000000;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const solver = new Solver();
const jobs = [];
for (const id of readdirSync(I).sort()) {
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  jobs.push({ id, job: solver.newJob(cube) });
}

let spent = 0;
for (const { job } of jobs) {
  spent += solver.runJob(job, FIRST_SLICE);
  if (job.best === null) {
    job.best = solver.solveGuaranteed(job.cube);
    job.bestLen = job.best.length;
  }
}
while (spent < TOTAL_NODES) {
  let any = false;
  for (const { job } of jobs) {
    if (spent >= TOTAL_NODES) break;
    if (job.done) continue;
    any = true;
    const gap = Math.max(1, job.bestLen - job.lowerBound);
    const slice = Math.min(TOTAL_NODES - spent, Math.max(NEXT_SLICE / 4, Math.round(NEXT_SLICE * gap / 12)));
    spent += solver.runJob(job, slice);
  }
  if (!any) break;
}

for (const { id, job } of jobs) {
  if (job.best === null || !solvesCube(job.cube, job.best)) {
    job.best = solver.solveGuaranteed(job.cube);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), job.best.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
}
