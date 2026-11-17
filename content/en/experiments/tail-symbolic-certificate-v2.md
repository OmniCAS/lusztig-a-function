## Question

After the tail symbolic certificate has been rebuilt with all-outside semantics, which obligations can be closed directly by combinatorial or indexing rules, and which must depend on cone-language lemmas?

## Method

Rerun the pipeline structure of v1, but with the all-outside incidence layer as the only input:

- rebuild the transition guard index, the certificate skeleton, the clause schema, the incidence extraction and the status report;
- reverify the sublemmas that can be closed combinatorially: D0 commutation absorption (all edges from the outside vertex to the target are 2-edges), the D5 target-index decomposition, the D3 target-index separation, and the pure length sublemma of the gap layer;
- the master checker `verify_tail_symbolic_certificate_artifacts.py` checks the consistency of all artifacts.

## Scale and parameters

12,155 canonical templates, 16,428 incidences, 16 guard rows (the same input space as v1); 2026-09-07 03:19–03:54.

## Result

Corrected dependency counts: D0 commutation 2, D1 bounded non-commuting 1,568, D2 infinite attachment 1,622, D3 tie 63, D4 equal-bound non-tie 3,857, D4 near-tail gap 2,732, D5 multiple \(M\) 6,584.

Closed or reverified:

- D0: 2/2 closed;
- D5: the target-index decomposition closes 6,483/6,584; the 101 residues are all strict gaps of \(A_1\times I_2(M)\) against an outside \(I_2(M)\), and are moved to the gap layer;
- D3: 63/63 target-index rows separated (`complete_D3_cone_uniqueness_closed = false`);
- gap layer, 6,690 rows: strict length differences 2,833 (D4 near-tail 2,732 + G5 residue 101), for which the pure length sublemma holds 2,833/2,833; the 3,857 equal-bound rows of D4 remain open.

## Conclusions and limitations

- The status report states explicitly that the partial closures of v1 cannot be carried over directly and must be reverified on the v2 incidence layer. For the complete certificate, `complete_certificate = false`.
- The 3,857 equal-bound rows were then classified more finely, see [[tail-equal-bound-refinement]]; the open obligations were finally summarized as P0–P3, see [[tail-open-obligation-priority-index]]. Part of [[tail-obligations]].
- All closures are at the combinatorial / bookkeeping level; not a single exclusion of duplicates in the cone language has been proved.

## Reproduction

```bash
cd project
python3 scripts/verify_tail_symbolic_certificate_artifacts.py     # master checker (including py_compile and count assertions)
```

## Sources

- Main project `reports/large-label-tail-symbolic-certificate-status-all-outside-v2.md` (dependency counts and reverification status)
- Main project `reports/large-label-tail-transition-guard-index-all-outside-v2.md`, `-g5-target-indexed-decomposition-all-outside-v2.md`, `-d0-commuting-absorption-all-outside-v2.md`, `-d3-tie-separation-all-outside-v2.md`, `-gap-obligations-all-outside-v2.md`
- Main project `progress.md`, section 2026-09-06 (“wrote and ran the all-outside v2 proof-side chain” and the four entries after it)
