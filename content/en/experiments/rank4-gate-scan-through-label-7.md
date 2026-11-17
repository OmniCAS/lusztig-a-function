## Question

Among the connected rank-4 Coxeter groups whose off-diagonal labels are taken from \(\{2,3,4,5,6,7,\infty\}\), is there a counterexample in the sense of [[sandwich-necessary]]?

## Method

Research repository `sagecode/maximal_spherical_gate_scan.py`; for each matrix:

1. compute all proper spherical subsets attaining \(N(W)\);
2. build the Brink–Howlett automaton and minimize it to cone types ([[cone-type-automaton]]);
3. check whether the shortest cone representative with right descent set exactly \(I\) is unique ([[sandwich-cone-type]]);
4. if it is not unique, reconstruct and verify an exact counterexample witness.

Each decision covers all word lengths. There were two runs: the full layer \(\{2,3,4,5,6,\infty\}\), and `--require-label 7`, which enumerates only the new matrices containing an edge with label 7.

## Scale and parameters

| Layer | Isomorphism classes of connected matrices | Decided | Largest elementary / cone states |
|---|---:|---:|---:|
| labels \(\le6\) | 2,380 | 2,375 (plus 5 finite groups) | 687 / 578 |
| new, with a 7-edge | 3,346 | 3,346 | 344 / 304 |
| total | 5,726 | 5,721 | — |

The 5 finite cases are \(A_4,B_4,D_4,F_4,H_4\) ([[finite-coxeter-classification]]), where the proposition is trivial. State limits root 10,000 / state 50,000, 0 overflows.

## Result

All 5,721 nontrivial infinite cases satisfy gate uniqueness: 0 sandwich counterexamples. A connected rank-4 counterexample, if one exists, must contain a finite label \(\ge8\).

## Conclusions and limitations

- A computer classification on a finite parameter box; within the box the conclusion covers all word lengths. It is not a general proof for arbitrary labels.
- This is the starting point of [[rank4-frontier]]; for the later layer-by-layer extension see [[rank4-frontier-labels-8-15]].
- The JSON stores, case by case, the matrix, the maximizers and the state counts, but does not record running times.

## Reproduction

```bash
cd research
sage -python sagecode/maximal_spherical_gate_scan.py --labels 2,3,4,5,6,inf --keep-going
sage -python sagecode/maximal_spherical_gate_scan.py --labels 2,3,4,5,6,7,inf \
  --require-label 7 --keep-going --output reports/maximal-spherical-gate-scan-label-7.json
```

## Sources

- Research repository `reports/maximal-spherical-gate-scan.json` (`generated_at` 2026-09-01T10:13Z), `reports/maximal-spherical-gate-scan-label-7.json` (10:41Z)
- Research repository `research/sandwich/two-sided-exploration.md` §6.4–§6.5
- Research repository `reports/maximal-spherical-sandwich.md`, “Current reliable status”; `sagecode/README.md`
- Main project `progress.md` 2026-09-01
