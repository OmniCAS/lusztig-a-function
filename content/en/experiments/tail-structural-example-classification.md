## Question

The large-label summary scans kept a few structural samples of the kinds “without the required edge” and “rank-3 maximizer”. Do they all have the shapes predicted by [[tail-maximizer-reduction]]?

## Method

Read `omits_required_edge_examples` and `rank3_maximizer_examples` from the merged summaries of the label-19, 20 and 21 layers, and reclassify the maximizer subset of each sample by the lengths of finite types.

## Scale and parameters

16 samples per layer, 48 in all.

## Result

All 48 are of the tie type \(A_1\times I_2(M-1)\), 0 failures; the corresponding total numbers of instances “without the required edge” in these layers are 495, 551, 610. The first version gave wrong verdicts because the checker numbered the subsets from 0; after switching to numbering from 1 it passed.

## Conclusions and limitations

- Consistent with the structural statistics of [[rank4-frontier-labels-17-23-summary]]: the exceptions come from the tie family and are not new shapes. Evidence for [[large-label-tail]].
- Only the kept samples are checked (at most 8 per kind per layer), not all exceptional instances.

## Reproduction

```bash
cd project
python3 scripts/classify_tail_structural_examples.py --labels 19,20,21
```

## Sources

- Main project `reports/large-label-tail-structural-example-classification.md`
- Main project `playground/large-label-tail-structural-example-classification.json`
- Main project `progress.md` 2026-09-06 (“wrote and ran scripts/classify_tail_structural_examples.py” and “extended … --labels 19,20,21”)
