## Question

Continue the layer-by-layer scan with largest finite label 17–23: does a sandwich counterexample appear? And what structural statistics can these layers provide for the large-label tail ([[large-label-tail]])?

## Method

- The summary-only runner over the raw edge space, `scripts/rank4_label_raw_summary_shard_scan.py`: per-case JSON is too large, so only the summary, counterexamples, overflow cases and a few structural samples (top-state, omits-required-edge and rank-3 maximizer samples, at most 8 of each kind) are kept.
- The launch/resume script `scripts/run_rank4_raw_summary_label_layer.py` (completed shards are skipped); the read-only monitor `scripts/monitor_merge_summary_layer.py`; the merger `scripts/merge_rank4_raw_summary_label_layer.py`, which checks that all 128 shards are present, that the intervals have no gaps, and that attempted = decided.
- The runner and the merger were first smoke-tested on a small 2-shard example with label 4.

## Scale and parameters

| Label | Raw assignments | Connected canonical classes | Largest elementary / cone | Maximizer instances without the required edge | Run (CST) |
|---:|---:|---:|---:|---:|---|
| 17 | \(17^6\) | 313,276 | 364 / 324 | 392 | 09-06 05:21–07:03 |
| 18 | \(18^6\) | 419,322 | 366 / 326 | 442 | 09-06 07:05–09:29 |
| 19 | \(19^6\) | 552,387 | 368 / 328 | 495 | 09-06 09:39–13:06 |
| 20 | \(20^6\) | 717,345 | 370 / 330 | 551 | 09-06 13:09–17:54 |
| 21 | \(21^6\) | 919,625 | 372 / 332 | 610 | 09-06 17:58 – 09-07 00:20 |
| 22 | \(22^6=113{,}379{,}904\) | 1,165,241 | 374 / 336 | 672 | 09-07 00:28–09:02 |
| 23 | \(23^6=148{,}035{,}889\) | 1,460,822 | 376 / 340 | 737 | 09-07 09:11–22:03 |

128 shards per layer, root/state limits 10,000 / 50,000, SageMath 10.9, a dedicated compute node.

## Result

- Every layer completely decided, 0 counterexamples, 0 overflows, no gaps in the intervals.
- Structural statistics: in every layer \(N(W)\in\{M,M+1\}\) (for example 1,159,949 / 5,292 in the 22 layer), and maximizers have rank only 2 or 3; instances “without the required edge” keep occurring, and the kept samples are all of the tie type \(A_1\times I_2(M-1)\) with a unique cone representative (see [[tail-structural-example-classification]]). This refutes the inductive statement “a maximizer must contain the designated largest edge” ([[tail-max-edge-containment-refuted]]).
- Cumulative coverage: 5,726 with labels \(\le7\) + 487,214 in layers 8–15 + 229,900 in layer 16 + 5,548,018 in layers 17–23 = 6,270,858 classes. A rank-4 counterexample, if one exists, has largest finite label at least 24.

## Conclusions and limitations

- This is the current boundary of [[rank4-frontier]]; on 2026-10-15 the Burnside counting ([[rank4-class-counting]]) independently reproduced the total of each layer.
- The research repository's report goes only up to label 22 (4,810,036 classes cumulatively, “\(\ge23\)”); the label-23 layer is recorded only in the addendum of 2026-10-15 in the main project's `progress.md`, and has not yet been written into the research repository.
- During the scan the monitor process was killed and SSH connections dropped several times; the records show that the underlying shard processes were not affected, and nothing was rerun or overwritten.
- Scans of finitely many layers give no conclusion for \(M\to\infty\); the tail needs a parametrized proof (from [[tail-maximizer-reduction]] on).

## Reproduction

```bash
cd project
sage -python scripts/run_rank4_raw_summary_label_layer.py \
  --label 23 --outdir playground/rank4-label23-summary-full --shard-count 128
python3 scripts/merge_rank4_raw_summary_label_layer.py \
  --outdir playground/rank4-label23-summary-full --expected-shards 128 --label 23
```

Single-shard command (taken from the shard logs): `sage -python scripts/rank4_label_raw_summary_shard_scan.py --labels 2,...,23,inf --require-label 23 --shard-index i --shard-count 128 --root-limit 10000 --state-limit 50000 --example-limit 8 --output playground/rank4-label23-summary-full/shard-i.json`.

## Sources

- Research repository `reports/rank-four-finite-label-frontier-through-22.md` (the layer table, the label-22 summary and the structural counters; commit `c1d9dd4`)
- Research repository `reports/rank-four-finite-label-frontier-through-21.md` (commit `7de30b4`)
- Main project `playground/rank4-label{17..23}-summary-full/*-combined.json` (label 23: `conjectural_bound_counts`, `maximizer_contains_required_counts`) and each layer's `run-status.txt`, `logs/`
- Main project `progress.md`, second half of 2026-09-06 and the first entry of 2026-10-15 (the label-23 addendum)
