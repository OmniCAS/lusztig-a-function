## Question

All one-vertex extensions in rank 4 are safe. Can a sandwich counterexample be produced by adding a second outside direction (rank 5), or by letting the only nontrivial interface of Example 5.3 interact with an arbitrary second interface?

## Method

Two groups of all-length cone-gate decisions ([[sandwich-cone-type]]), checking all \(N(W)\)-maximizing spherical cores of each matrix:

- **Two single wings**: fix the \(A_3\) core \(\{3,4,5\}\); each outside vertex is joined to the core by only one non-commuting edge (with a label from 5 values), and the edge between the two outside vertices is arbitrary in \(\{2,3,4,5,6,\infty\}\).
- **Branching interface**: one outside vertex is fixed to the interface \((6,2,2)\) of Example 5.3; for the other outside vertex, the three edges to the core and the edge between the two outside vertices are arbitrary in \(\{2,3,4,5,6,\infty\}\).

In both groups duplicates are removed under arbitrary relabelling of the generators, and only matrices in which the \(A_3\) core still attains \(N(W)\) are kept.

## Scale and parameters

| Family | Raw parameters | Matrix classes | Eligible | Largest elementary / cone states |
|---|---:|---:|---:|---:|
| two single wings | 1,350 | 395 | 29 | 386 / 202 |
| branching interface | 1,296 | 755 (connected) | 367 | 534 / 294 |

The eligible sets of the two groups overlap in 12 classes; in total there are 384 distinct rank-5 matrix classes.

## Result

All 384 decided, 0 counterexamples, 0 overflows of the state limit.

## Conclusions and limitations

- Neither “only adding a second outside direction” nor “letting the bridge interface of Example 5.3 interact with an arbitrary second interface” is enough to produce a counterexample.
- The next step suggested by the report was to give both outside vertices nontrivial multi-edge interfaces, or to switch to largest cores \(B_3/H_3/I_2(m)\). The project then turned to large labels in rank 4 ([[rank4-frontier-labels-8-15]]); these rank-5 directions were not pursued and remain unfinished leads.

## Reproduction

```bash
cd research
sage -python sagecode/sandwich_rank5_two_wing_scan.py --keep-going
sage -python sagecode/sandwich_rank5_branched_scan.py --keep-going
```

## Sources

- Research repository `reports/sandwich-rank5-two-wing-scan.json`, `reports/sandwich-rank5-branched-scan.json` (field `summary`, `generated_at` 2026-09-01T10:42Z / 10:45Z)
- Research repository `research/sandwich/two-sided-exploration.md` §6.6
- Research repository `reports/maximal-spherical-sandwich.md`, “Current reliable status”
- Main project `progress.md` 2026-09-01 (“completed two groups of directed all-length scans in rank five”)
