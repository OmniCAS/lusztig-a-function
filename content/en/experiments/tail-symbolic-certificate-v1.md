## Question

Can the cone-gate uniqueness of the three tail families ([[tail-maximizer-reduction]]) be split, according to “how the outside vertices are attached to the target parabolic subgroup”, into finitely many proof obligations, which are then closed one by one into a symbolic certificate uniform in \(M\)?

## Method

A pipeline processed layer by layer (all pure Python enumeration and checking, no Sage runs):

1. enumerate the rank-4 templates containing \(M\) over the symbolic alphabet \(\{2,3,4,5,15,M-2,M-1,M,\infty\}\), take canonical forms under \(S_4\), and divide them into three families by the shape of the maximizer;
2. compress them into signature classes by “labels inside the target + labels attaching the outside vertex”;
3. generate the transition guard index (outside vertex commuting with everything, bounded finite non-commuting, containing an \(\infty\)-edge, containing an \(M-1\) edge, containing an \(M-2\) edge, containing another \(M\)-edge);
4. certificate skeleton → schema of 6 kinds of proof clauses (G0 commutation absorption, G1 small finite domination, G2 escape through infinite attachments, G3 tie separation, G4 near-tail gap, G5 decomposition of multi-\(M\) targets) → closure checklist → candidate closure entries;
5. partial certificate (closing only G0) → dependency graph D1–D5 → extractors for each dependency, the G5 target-index check, the unified gap layer and the strict-length certificate.

## Scale and parameters

- Representative value \(M=25\); 12,155 canonical templates: 405 \(A_1\times I_2(M)\)-dominant, 11,651 \(I_2(M)\)-dominant, 99 tie.
- Signature classes 165 / 44 / 52; 16 guard rows; 16,428 maximizer-target incidences (tie templates and multi-target templates contribute several incidences, so there are more incidences than templates).
- Time: 2026-09-06 18:48 to 2026-09-07 03:09.

## Result

- The partial certificate closes only 1 row (\(A_1\times I_2(M)\)-dominant / outside vertex commuting with everything, 2 incidences); 15 rows remain open, compressed into five dependencies: D1 bounded non-commuting attachments (3 rows, 6,718 incidences), D2 escape through infinite attachments (3 rows, 2,351), D3 tie separation (after correction 1 row, 21 incidences), D4 near-tail strict gap (5 rows, 4,386), D5 multiple \(M\)-targets (2,950 incidences, of which 2,873 are genuine D5 and 77 were reassigned to D3).
- The G5 target-index rule closes 2,795 incidences, leaving 78 strict-gap residues of \(A_1\times I_2(M)\) against an outside \(I_2(M)\).
- Unified gap layer 4,464 = 2,266 strict length differences + 2,198 equal-bound non-tie cases; the earlier claim that all 4,464 are strict gaps has been corrected. The strict-length sublemma holds only for the 2,266.

## Conclusions and limitations

- Superseded by [[tail-symbolic-certificate-v2]]: [[tail-guard-index-all-outside-audit]] found that the attachment signatures of step 2 looked at only one outside vertex; 8,388 of the 16,428 incidences were misclassified, and none of the downstream layers is authoritative any more.
- The structure of the pipeline (guard → clauses → dependencies → extractors → checkers) was taken over unchanged by v2; the conceptual framework of [[tail-obligations]] also comes from here.
- Marked `not_a_proof_yet` throughout; no cone-language lemma was closed.

## Reproduction

The scripts can be rerun directly (the first one with `--M 25`, see below; they read and write the main project's `playground/` and `reports/`), but the results have been superseded by v2 and should not be relied on:

```bash
cd project
python3 scripts/enumerate_tail_attachment_obligations.py --M 25
```

## Sources

- Main project `reports/large-label-tail-attachment-obligations.md`, `-attachment-signatures.md`, `-transition-guard-index.md`, `-symbolic-certificate-skeleton.md`, `-guard-clause-schema.md`, `-certificate-closure-checklist.md`, `-candidate-closure-entries.md`, `-partial-symbolic-certificate.md`, `-open-dependency-graph.md`, `-g5-target-indexed-decomposition.md`, `-unified-strict-gap-obligations.md`, `-symbolic-certificate-status.md`
- Main project `progress.md`, section 2026-09-06, from the entry “wrote and ran lightweight `scripts/enumerate_tail_attachment_obligations.py --M 25`” to the entry “wrote and ran `scripts/extract_tail_equal_bound_non_tie_obligations.py`”
