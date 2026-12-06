# Rubik's Cube Solver — make.fun bounty (6 December 2026 run)

[![rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

A two-phase (Kociemba-style) solver for the 3x3x3 cube, written in plain
JavaScript for Node 22 and tuned for short solutions. It reads every
scrambled cube of a set and writes a short solving move string for each,
well inside the 60-second wall.

Built for the [make.fun bounty "Build the best Rubik's Cube solver, 6 December 2026"](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206).

## How it works

- **Cubie model** (`cube.ts`): corners/edges with permutation + orientation,
  Kociemba facelet order, all 18 half-turn-metric moves, plus whole-cube
  rotations and the group inverse for multi-axis search.
- **Two-phase search** (`solver.ts`): phase 1 drives a cube into the subgroup
  G1 (corners and edges oriented, slice edges in their slice); phase 2 solves
  inside G1. Phase 1 searches **coordinates only** (twist/flip/slice move
  tables) while maintaining the corner permutation and edge arrangement, so
  a G1 state's phase-2 coordinates are read off directly. Pruning uses
  combined tables — (twist, slice), (flip, slice), (twist, flip) for phase 1;
  (corner perm, slice perm), (edge perm, slice perm) for phase 2 — plus
  exact BFS endgame tables near G1 and near solved.
- **Six orientations**: the search runs on all three G1 axes (UD, FB, RL, via
  whole-cube rotations) and on the inverse cube, keeping the shortest
  verified total. Every candidate is replay-verified on the original cube
  before it counts.
- **Resumable, budgeted search**: phase 1 runs on an explicit typed-array
  stack; work is bounded by node counts (never the clock, so two executions
  write byte-identical outputs) and allocated adaptively across cubes.
  Phase 2 memoises proven failure bounds in a shared transposition table.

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
| This solver | **705,768** | 19, 20, 19, 19, 19, 19, 20, 19, 20, 16 |

Single-core wall time for the whole set (table build included): ~28 seconds
(limit 60). Two consecutive runs produce byte-identical outputs; every
solution is verified by replay before it is written.

## Files

- `main.ts` — entry point: reads the set, solves each cube, writes answers.
- `cube.ts` — cubie model, facelet parsing, moves, coordinates, rotations.
- `solver.ts` — move/pruning tables and the two-phase search.
- `LICENSE` — MIT.

## Attribution

The two-phase algorithm is Herbert Kociemba's; the house baseline this entry
is measured against is make.fun's own two-phase 1.0.0 (MIT, derived from
cubejs 1.3.2). This implementation was written from scratch for this entry.

---

Built for the make.fun bounty — https://make.fun/r/3jqkx1q8
