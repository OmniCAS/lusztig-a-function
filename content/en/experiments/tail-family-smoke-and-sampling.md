## Question

Do the three tail shapes left by [[tail-maximizer-reduction]] keep gate uniqueness for large \(M\)? Do the automaton sizes and the cone representative words show regularities that can be parametrized, and so support a proof uniform in \(M\)?

## Method

- Run the cone-gate checker ([[cone-type-automaton]]) on representative matrices of the three families: edge signature \((M,3,4,3,4,5)\) for the \(I_2(M)\) family; \((M,2,3,2,4,5)\) for the \(A_1\times I_2(M)\) family; \((M-1,2,M,2,3,4)\) for the tie family.
- Have the checker output the cone representative words of the maximizing parabolic subgroups, and check whether they are the expected alternating/product longest words.
- At \(M=20\), sample bounded attachment templates for each family, as a stress test of “the way of attaching does not affect uniqueness”.

## Scale and parameters

- \(M\in\{17,18,19,20,25,30,40,60\}\) × 3 families = 24 matrices.
- \(M=20\), at most 10 per family: 10 genuine tail cases were checked, and 20 cases that are finite or have no proper maximizer were skipped.

## Result

- All 24 matrices decided, each with 1 cone representative, 0 counterexamples; largest elementary / cone states 414 / 412.
- The state counts are strictly linear in \(M\): for the \(I_2(M)\) family elementary = cone = \(2M+37\); for the \(A_1\times I_2(M)\) family \(4M+138\) / \(4M+136\); for the tie family \(6M+54\) / \(6M+52\).
- The unique cone representative words: for \(I_2(M)\), the alternating word of length \(M\); for \(A_1\times I_2(M)\), the alternating word together with the commuting generator, of length \(M+1\); in the tie family, each of the two maximizers has its own representative (both of length \(M\)).
- Sampling: 0 failures. The first version of the sampler counted “finite or no proper maximizer” as failures; after changing this to skipping, it was rerun.

## Conclusions and limitations

- Supports the existence of a structure in [[large-label-tail]] that is uniform in \(M\), and provides concrete invariants for the later draft of a parametric proof (normal form of the alternating longest word, linear growth of the state counts).
- These are only representative families and small samples, and they do not cover all attachment patterns; “invariance under attachment” is exactly the gap that the later symbolic certificate had to address.
- The \(M\) in the representative families are concrete numbers; the conclusions cannot be extrapolated to all \(M\).

## Reproduction

```bash
cd project
sage -python scripts/smoke_large_label_cone_families.py
sage -python scripts/extract_large_label_cone_words.py
sage -python scripts/sample_large_label_attachment_templates.py --M 20 --per-family-limit 10
```

## Sources

- Main project `playground/large-label-tail-cone-family-smoke.json` (24 rows, 0 failures)
- Main project `reports/large-label-tail-cone-word-patterns.md` and `playground/large-label-tail-cone-word-patterns.json`
- Main project `playground/large-label-tail-attachment-sample-M20.json`
- Main project `reports/large-label-tail-parameter-proof-draft.md` §3–§4
- Main project `progress.md` 2026-09-06 (the three entries on the smoke test, the cone words and the attachment sampler)
