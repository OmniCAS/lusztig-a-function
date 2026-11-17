## Question

[[lean-tail-skeleton]] reduces the semantic bridge of P0/P3 to an exportable transition signature table “cone block × generator”. Can Sage export such tables and verify their semantics? Are the size and the structure of the table affine in \(M\), so that there is hope of writing them as symbolic families uniform in \(M\)?

## Method

- `export_rank4_signature_table_sample.py`: for a single matrix, export the minimal cone partition and the four-column block transition table; check that every elementary-inversion state has a block number, that the four-generator signature of every block is stable, and that concrete ascent transitions land in the recorded successor block; and verify the elementary-inversion semantics: transition undefined \(\iff\) right descent \(\iff\) the bit of the corresponding simple root is in the state ([[elementary-roots]], [[cone-type-automaton]]).
- On the tail sample \([15,15,15,15,M,M-1]\) take \(M=17,25,40\), compare the counts, and bucket by the support of the representative word and by the right descent set.

## Scale and parameters

| Sample | States = blocks | Transition rows | Semantic checks |
|---|---:|---:|---:|
| \([3,3,3,3,6,6]\) | 47 | 136 | 188 |
| \(M=17\) | 185 | 550 | 740 |
| \(M=25\) | 217 | 646 | 868 |
| \(M=40\) | 277 | 826 | 1,108 |

## Result

- 0 failures on all samples; the block signatures are stable.
- The three values of \(M\) fit affine formulas: states = blocks = \(4M+117\), transitions \(12M+346\), checks \(16M+468\), largest word length \(M+1\); 15 support buckets and 11 right-descent buckets.
- The support buckets that vary with \(M\) are exactly two families of alternating words: support \((1,3)\), count \(2M-3\), largest length \(M\); support \((2,3)\), count \(2M-5\), largest length \(M-1\); at each intermediate length there are two alternating words, and at the top only one.
- These finite samples and affine counts were encoded in Lean (`Rank4SignatureTableMultiMStabilityEvidence.lean` and others, `closed=false`), and the parametrized family of alternating words `Rank4AlternatingTailSymbolicFamily.lean` was defined.

## Conclusions and limitations

- This moves the manifest fields `signatureTable` and `elementaryInversion` from “completely missing” to “single-matrix exporter and semantic smoke test verified”, but signature tables have still not been generated for all rows of the tail certificate, and the Sage partitions have not been imported as Lean witnesses. Part of the evidence layer of [[large-label-tail]].
- An affine fit at three values of \(M\) is not a proof for all \(M\).

## Reproduction

```bash
cd project
sage -python scripts/export_rank4_signature_table_sample.py --help   # --edges gives the labels of the six edges
python3 scripts/build_rank4_signature_table_multiM_stability.py
python3 scripts/analyze_rank4_signature_table_symbolic_tail_patterns.py
python3 scripts/analyze_rank4_signature_table_alternating_tail_families.py
```

## Sources

- Main project `reports/large-label-tail-rank4-signature-table-sample.md`, `-sample-M17.md`, `-sample-M25.md`, `-sample-M40.md`
- Main project `reports/large-label-tail-rank4-signature-table-multiM-stability.md`
- Main project `reports/large-label-tail-rank4-signature-table-symbolic-tail-patterns.md`, `-alternating-tail-families.md`
- Main project `formalization/lean-tail-certificate/LeanTailCertificate/Rank4SignatureTable*.lean`, `Rank4AlternatingTailSymbolicFamily.lean`
- Main project `progress.md`, section 2026-09-06, the entry “continue the forward closure” (file times 2026-09-07 15:39–16:16)
