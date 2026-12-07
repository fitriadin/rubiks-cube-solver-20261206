# Rubik's Cube Solver — make.fun bounty (6 December 2026 run)

[![rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

A two-phase (Kociemba-style) solver for the 3x3x3 cube, tuned for short
solutions. The search core is WebAssembly (C source included) with an
exact symmetry-reduced phase-1 distance table; a pure-TypeScript solver
is kept as fallback. It reads every scrambled cube of a set and writes a
short solving move string for each, well inside the 60-second wall.

Built for the [make.fun bounty "Build the best Rubik's Cube solver, 6 December 2026"](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206).

## How it works

- **Cubie model** (`cube.ts`): corners/edges with permutation + orientation,
  Kociemba facelet order, all 18 half-turn-metric moves, plus whole-cube
  rotations and the group inverse for multi-axis search.
- **Two-phase search** (`solver.wasm`, C source in `assembly/solver.c`):
  phase 1 drives a cube into the subgroup G1 (corners and edges oriented,
  slice edges in their slice); phase 2 solves inside G1. Phase 1 searches
  **coordinates only** (twist/flip/slice move tables) while maintaining the
  corner permutation and edge arrangement, so a G1 state's phase-2
  coordinates are read off directly.
- **Exact phase-1 distance table**: at startup a BFS over the 16 UD-axis
  symmetry classes of (twist, flip, slice) — flip conjugation is
  slice-dependent, so classes use the joint form
  `F_sigma(f,s) = flipSym[sigma][f] XOR flipAdj[sigma][s]` — yields the
  exact distance to G1 for every phase-1 state (sentinel lower bound 11
  beyond BFS depth 10). That exact bound prunes the phase-1 tree roughly
  6x harder than pair tables at the depths that matter. Phase 2 uses
  (corner perm, slice perm) and (edge perm, slice perm) pruning plus a
  corner-distance lookahead bound and exact BFS endgame tables.
- **Six orientations**: the search runs on all three G1 axes (UD, FB, RL, via
  whole-cube rotations) and on the inverse cube, keeping the shortest
  verified total. Every candidate is replay-verified on the original cube
  before it counts.
- **Resumable, budgeted search on worker threads**: phase 1 runs on an
  explicit stack in WASM shared memory; work is bounded by node counts
  (never the clock, so two executions write byte-identical outputs) and
  allocated adaptively across cubes. A cube's trajectory is independent of
  which worker runs it. Phase 2 memoises proven failure bounds in a
  per-cube transposition table. If WebAssembly or workers are unavailable,
  the pure-TypeScript solver in `solver.ts` (pair-table pruning, same
  six-orientation scheme) answers instead.

## Run it

```sh
# practice set, as the kit grades it:
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` reads `/input/<id>/cube.txt` (or `$MAKEFUN_INPUT_DIR`) and writes
`/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`). It creates the
per-instance output directories; it never removes the output directory
itself (the grader mounts it).

## Measured results (practice set, 10 cubes)

| | Score (of 1,000,000) | Solution lengths |
|---|---|---|
| This solver | **806,192** | 19, 18, 17, 16, 18, 15, 18, 18, 18, 16 |

Wall time for the whole set (table build included): ~56 seconds on a
CPU-throttled 4-vCPU VM (limit 60). Two consecutive runs produce
byte-identical outputs; every solution is verified by replay before it
is written.

## Files

- `main.ts` — entry point: reads the set, solves each cube, writes answers.
- `solver.wasm` + `worker.mjs` — WASM search core and its worker glue.
- `assembly/solver.c` — C source of the WASM core.
- `cube.ts` — cubie model, facelet parsing, moves, coordinates, rotations.
- `solver.ts` — pure-TypeScript fallback solver.
- `LICENSE` — MIT.

## Attribution

The two-phase algorithm is Herbert Kociemba's; the house baseline this entry
is measured against is make.fun's own two-phase 1.0.0 (MIT, derived from
cubejs 1.3.2). This implementation was written from scratch for this entry.

---

Built for the make.fun bounty — https://make.fun/r/3jqkx1q8
