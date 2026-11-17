## Question

A rank-4 counterexample, if one exists, must contain a finite label \(\ge8\). Adding a new largest finite label \(k=8,9,\dots,15\) layer by layer (\(\infty\) allowed), does a sandwich counterexample appear?

## Method

- The main project's sharding wrapper `scripts/rank4_label8_shard_scan.py`: it reuses `maximal_spherical_gate_scan.inspect_matrix` from the research repository, enumerates the canonical connected rank-4 matrices with labels in \(\{2,\dots,k,\infty\}\) containing \(k\), and assigns them to shards by global position modulo the number of shards. Each shard must first enumerate the complete canonical list, so this becomes slow at large scale (from label 16 on, sharding is done over the raw edge space instead).
- The merge script `scripts/merge_rank4_label_layer.py` asserts: all shards present, 0 duplicate/missing positions, 0 overflows, 0 counterexamples.
- The decision method is the same as in [[rank4-gate-scan-through-label-7]] (all-length cone-gate decision, [[cone-type-automaton]]).

## Scale and parameters

| New label | Connected canonical matrices | Shards | Largest elementary / cone states | Run (CST) |
|---:|---:|---:|---:|---|
| 8 | 6,622 | 16 | 346 / 306 | 01:09–01:11 |
| 9 | 12,102 | 32 | 348 / 308 | 01:16–01:18 |
| 10 | 20,760 | 32 | 350 / 310 | 01:21–01:23 |
| 11 | 33,825 | 32 | 352 / 312 | 01:25–01:30 |
| 12 | 52,811 | 32 | 354 / 314 | 01:32–01:40 |
| 13 | 79,547 | 32 | 356 / 316 | 01:45–01:56 |
| 14 | 116,207 | 64 | 358 / 318 | 02:00–02:11 |
| 15 | 165,340 | 64 | 360 / 320 | 02:18–02:34 |

Date 2026-09-06, compute node (374 CPUs), SageMath 10.9, root limit 10,000, state limit 50,000. 487,214 classes in total.

## Result

- All decided, 0 counterexamples, 0 overflows; the largest state counts grow by 2 per layer, with no blow-up.
- Label 15 is a critical layer: the longest elements of \(I_2(15)\) and \(H_3\) both have length 15.
- Stage reports: through-11, through-12 (labels 8–12, 126,120 classes; cumulative 131,846), through-15, through-16.

## Conclusions and limitations

- The frontier advanced to “a rank-4 counterexample needs a finite label \(\ge16\)” (\(\ge17\) after merging with [[rank4-frontier-label-16-raw]]). Part of [[rank4-frontier]].
- The first run of the 9-edge layer scanned only a sublayer because of a wrong runner default, see [[rank4-label9-require8-misscan]].
- The per-case JSON was at one point copied into the research repository as `reports/maximal-spherical-gate-scan-label-{8..16}.json` (the largest single file 207 MB); before committing, it was moved into the main project's `.trash/core-large-json-20260906-051320/`; the research repository keeps only the compact reports.

## Reproduction

```bash
cd project
# example: shard i (of 16) of the label-8 layer
sage -python scripts/rank4_label8_shard_scan.py \
  --labels 2,3,4,5,6,7,8,inf --require-label 8 --shard-index i --shard-count 16 \
  --output playground/rank4-label8-full/shard-i.json
python3 scripts/merge_rank4_label_layer.py --help   # merging and completeness assertions
```

The exact parameter names are those given by `--help`; the above was compiled from the logs and the script defaults.

## Sources

- Main project `progress.md` 2026-09-06 (items 3–14)
- Main project `playground/rank4-label{8..15}-full/` (`run-status.txt` records start and end times; the `summary` of the label-8 merged file `rank4-label8-full-combined.json`)
- Main project `reports/rank4-finite-label-frontier-through-11.md`, `-12.md`, `-15.md`, `-16.md`
- Research repository `reports/rank-four-finite-label-frontier-through-22.md`, “Layer summary”
- Main project `.trash/core-large-json-20260906-051320/`
