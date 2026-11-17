## Question

What exactly do Chen–Hu (arXiv:2503.06432, read in v9 at the time) prove? How far is it from [[lusztig-conjecture-13-4]]? The first step of the project was to sort out the definitions, the main theorem and the dependencies of the proof, and to keep “proved in the paper”, “earlier results” and “derived by LeanProver” apart.

## Method

- Read the v9 PDF and the arXiv source section by section, and write four question-and-answer reports: the problem and the main result (Q1), definitions and theorems (Q2), the main line of the proof (Q3), open questions (Q4).
- On the next day, add a report on the strong conjecture (Q5), spelling out the quantifiers of Conjecture 13.4, the lower bound behind optimality, and the equivalent formulation via “deletion sequences”.
- Collect 7 initial reference PDFs by Lusztig, Xi, Zhou, Gao, Belolipetsky, Hu and others, and separate the historical results into “existence results” and “optimal-bound results”.

## Scale and parameters

Reading and organizing only, no computation. Output: 5 reports; the main line of the proof is organized as [[deletion-expansion]] → [[intersecting-set]] → [[ramsey-gram]].

## Result

- Confirmed that the main result of the paper is [[chen-hu-main-theorem]]: every positively weighted Coxeter system of finite rank has some bound \(N'_L(W)\) ([[intersecting-invariant]]); the proof has the structure [[chen-hu-thm-1-4]] + [[chen-hu-thm-1-5]], in which [[prop-3-11]] is the longest geometric argument.
- Made explicit that \(N'_L(W)\) must not be confused with the \(N_L(W)\) of Conjecture 13.4; Example 5.3 gives \(N'(W)\ge7>N(W)=6\).
- Q4 lists follow-up directions (studying only realizable intersecting sets, weighted intersecting invariants, replacing the coarse Ramsey bound, classifying the minimal phenomena with \(N'(W)>N(W)\), computational experiments); see [[open-directions]].

## Conclusions and limitations

- This is a close reading and a reconstruction, not an independent verification. The progress log of 2026-08-30 listed “line-by-line verification of Theorem 1.4 / Proposition 3.11” as the next stage; there is no later record that this verification was completed. In the reports the corresponding statements are uniformly labelled “proved in the paper”.
- Q5 presents level A (the a-function is bounded) and level B (the structure constants have some bound) as successively stronger statements; the concept-site review pointed out that the two are equivalent, with the same constant (see [[bound-hierarchy]]). The main project's report has not yet been corrected.
- The reports use the v9 numbering; for the comparison with the v10 numbering see [[chen-hu-v10-comparison]].

## Reproduction

Nothing executable. The reading material is in the research repository, `reference/2503.06432v9.pdf` and `reference/source-v9/`.

## Sources

- Research repository `reports/paper-overview.md`, `reports/definitions-and-theorems.md`, `reports/proof-strategy.md`, `reports/conjectures-and-next-questions.md` (commit `ca8490d`, 2026-08-30)
- Research repository `reports/lusztig-strong-conjecture.md` (commit `a932055`, 2026-08-31)
- Main project `progress.md`, entries of 2026-08-30 and 2026-08-31
- Concept-site project `progress.md` 2026-10-15, the item “to be followed up by the main project” (the wording of levels A/B)
