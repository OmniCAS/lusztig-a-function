## Question

Before [[example-5-3-finite-state-certificate]] was obtained, there were attempts to prove the optimal bound for Example 5.3 from simpler combinatorial properties. Do these shortcuts hold?

## Method

Four candidate properties were tested, on Example 5.3 and on examples of finite type. The research repository keeps only a summary record, with no corresponding scripts or logs.

## Scale and parameters

The exact scale was not recorded.

## Result

None of the four holds:

1. **Any inversion set contains at most six pairwise intersecting walls.** In Example 5.3 there can be seven or eight pairwise intersecting walls, but they need not be realizable along a single Hecke deletion path. This coexists with \(N'(W)\ge7\) ([[intersecting-invariant]]) without giving a counterexample: an intersecting set need not correspond to a [[deletion-sequence]].
2. **The greedy descending path attains the largest number of stays.** Tests in finite type already gave examples where the greedy path is not optimal.
3. **Six stays must form a single spherical terminal packet.** There are already non-spherical local shapes with four stays; the budget can be redistributed across local blocks.
4. **Keeping only the 100-state minimal DFA of reduced words.** This quotient automaton produces spurious seventh stays: language equivalence of DFAs does not preserve the deletion history, so the Hecke certificate must use the 174-state elementary-inversion automaton ([[cone-type-automaton]]).

## Conclusions and limitations

- A counterexample cannot start from “many walls” or “long words” alone; it must satisfy three constraints at once: reduced input, descending branches, and a completable suffix. This led directly to the certificate design of a product automaton with max-plus potential functions.
- Item 1 also answers the question of Q4 “can the seven walls be realized by a deletion sequence”: by the certificate, Example 5.3 has no term of degree 7, so they cannot (a review comment of the concept site; the main project's report has not been updated).
- The concrete examples for items 1–3 are not kept in the repository; for them there is only a conclusion, with no artifact that can be rechecked.

## Reproduction

No saved script. Item 4 can be rechecked indirectly through the certificate design: the last paragraph of `certificates/README.md` in the research repository explains why the 100-state quotient automaton cannot be used.

## Sources

- Research repository `research/sandwich/two-sided-exploration.md` §6.1 “Shortcuts that were falsified”
- Research repository `certificates/README.md`, last paragraph of “Example 5.3 sandwich inclusion”
- Research repository `reports/conjectures-and-next-questions.md` §6 direction 1, §7 (the original formulation of the seven-walls question)
- Concept-site project `progress.md` 2026-10-15, the item “to be followed up by the main project”
