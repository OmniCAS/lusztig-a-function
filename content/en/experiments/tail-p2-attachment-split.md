## Question

Can the 3,190 rows of attachment obligations in P2 be split cleanly by guard into two independent semantic lemmas, instead of one vague “invariance under attachment”?

## Method

- Extract the D1 (bounded finite non-commuting attachment) and D2 (attachment with an \(\infty\)-edge) rows from the v2 incidence layer, as independent proof inputs;
- cross-classify them by dependency, guard and target shape, and check that dependencies and guards correspond one to one. The first version of the checker failed because the two spellings of the infinite label, `inf` / `∞`, were inconsistent; after it was fixed to accept both, it passed.

## Scale and parameters

3,190 rows; 2026-09-07 03:39 (extraction) and 13:59–14:00 (split index).

## Result

- D1 is exactly `outside-small-finite-noncommuting`: 1,568 rows (\(I_2(M)\) 1,490, \(A_1\times I_2(M)\) 78).
- D2 is exactly `outside-has-infinite-edge`: 1,622 rows (\(I_2(M)\) 1,570, \(A_1\times I_2(M)\) 52).
- In the Lean manifest the split corresponds to the only closed field, `p2Coverage`.

## Conclusions and limitations

- The split (bookkeeping) is closed; neither semantic lemma is proved: D1 needs “a duplicate cone representative of the same target ⇒ a bounded spherical competitor”, and D2 needs root-chain escape witnesses for infinite edges. Part P2 of [[tail-obligations]].
- In the literature coverage of 2026-10-15, 536 rows of D1 and 347 rows of D2 fall into mixed graph classes (see [[tail-literature-coverage]]).

## Reproduction

```bash
cd project
python3 scripts/build_tail_attachment_obligations_all_outside_v2.py
python3 scripts/build_tail_p2_attachment_proof_split_index_all_outside_v2.py
```

## Sources

- Main project `reports/large-label-tail-attachment-obligations-all-outside-v2.md`
- Main project `reports/large-label-tail-p2-attachment-proof-split-index-all-outside-v2.md`
- Main project `reports/large-label-tail-exportable-certificate-manifest-all-outside-v2.md` (`closed fields: p2Coverage`)
- Main project `progress.md`, section 2026-09-06 (the two entries on attachment obligations v2 and “continue the forward closure”)
