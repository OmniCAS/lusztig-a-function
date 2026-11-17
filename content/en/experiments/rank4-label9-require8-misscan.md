## Question

The intention was to scan the full 9-edge layer: all connected rank-4 classes with labels in \(\{2,\dots,9,\infty\}\) containing 9.

## Method

Run in shards with `scripts/rank4_label8_shard_scan.py`. The default value of this runner's `--require-label` still contained 8, so in fact only the sublayer “containing both 8 and 9” was enumerated.

## Scale and parameters

16 shards, 5,480 matrix classes; 2026-09-06 01:13–01:14 CST.

## Result

- 5,480/5,480 decided, 0 counterexamples, 0 overflows — but this does not represent the full 9-edge layer (which should have 12,102 classes).
- Once this was noticed, the runner's default `require-label` was changed to empty, and the full 9-edge layer was rerun with 32 shards; the directory of the misscan was renamed and kept as evidence for the sublayer.

## Conclusions and limitations

- Superseded by the full 9-edge layer in [[rank4-frontier-labels-8-15]].
- This mistake led to the general merging/completeness-check script `scripts/merge_rank4_label_layer.py`; from then on the total number of classes was checked for every layer. On 2026-10-15 the totals of all layers were rechecked once more, layer by layer, by Burnside counting (see [[tail-literature-coverage]]). Part of the process record of [[rank4-frontier]].

## Reproduction

No reproduction needed; the saved shard outputs can be read directly.

## Sources

- Main project `progress.md` 2026-09-06 (“the first 9-edge sharding exposed a problem with the runner's parameters”)
- Main project `playground/rank4-label9-require-8-and-9-20260906-011522/` (16 shard JSON files with 5,480 cases in all; `run-status.txt`)
