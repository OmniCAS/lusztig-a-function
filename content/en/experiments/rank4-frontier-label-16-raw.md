## Question

The label-16 layer is a critical layer: the longest element of the reducible core \(I_2(15)\times A_1\) with smaller labels has length 16, a tie with \(I_2(16)\) (see the 315 exceptional templates of [[tail-template-classification-m16]]). Is there a sandwich counterexample in this layer?

## Method

- The old sharding method made every shard enumerate the complete canonical list again, which is too slow at the scale of label 16. The new runner `scripts/rank4_label_raw_shard_scan.py` shards by intervals of raw edge assignments: each shard decodes the 6-tuples in its own interval and keeps only the canonical, connected matrices containing 16, so that all shards together traverse the raw space only once.
- The merger `scripts/merge_rank4_raw_label_layer.py` checks that the intervals have no gaps and that no raw position is duplicated.
- The decision is the same as in [[rank4-gate-scan-through-label-7]].

## Scale and parameters

- \(16^6=16{,}777{,}216\) raw assignments, 64 intervals;
- 229,900 connected canonical classes;
- 2026-09-06 02:55–05:10 CST, root/state limits 10,000 / 50,000.

## Result

229,900/229,900 decided, 0 counterexamples, 0 overflows; largest elementary / cone states 362 / 322. A rank-4 counterexample, if one exists, has largest finite label at least 17.

## Conclusions and limitations

- It covers all tied cases with \(M=16\), so that the analysis of the large-label tail can start at \(M\ge17\) ([[large-label-tail]]).
- The merged result keeps only a summary (468 bytes); the per-case data are in the individual shard JSON files. Part of [[rank4-frontier]].

## Reproduction

```bash
cd project
sage -python scripts/rank4_label_raw_shard_scan.py --help   # 64 shards, one raw interval each
python3 scripts/merge_rank4_raw_label_layer.py --help
```

## Sources

- Main project `progress.md` 2026-09-06 (“to cover the critical tied case m=16 …” and the next entry)
- Main project `playground/rank4-label16-raw-full/rank4-label16-raw-combined.json`, `run-status.txt`
- Main project `reports/rank4-finite-label-frontier-through-16.md`
- Research repository `reports/rank-four-finite-label-frontier-through-22.md`
