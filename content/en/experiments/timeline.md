This page lists all attempts made in the research project in chronological order. The times are taken from the main project's `progress.md`, the commit times of the research repository, the timestamps of output files and the shard logs (CST, UTC+8). The labels in the result column: **Proved** (confirmed: proved within the stated scope), **Refuted** (refuted), **Evidence** (evidence), **Partial** (partial), **Ongoing** (ongoing), **Superseded** (superseded), **Abandoned** (abandoned).

## 2026-08-30 — Reading the paper

| Time | Attempt | Result | Entry |
|---|---|---|---|
| 08-30 | Close reading of Chen–Hu v9; definitions, main theorems and the main line of proof organized (Q1–Q4); \(N'_L(W)\) distinguished from \(N_L(W)\) | Partial: the line-by-line check was not completed | [[chen-hu-proof-reconstruction]] |

## 2026-08-31 — Computing structure constants directly

| Time | Attempt | Result | Entry |
|---|---|---|---|
| 08-31 | Independent Sage verifier; exhaustive for \(A_2,A_3,B_3\) | Proved: largest degrees 3 / 6 / 12 = \(N_L(W)\) | [[hecke-finite-exhaustive]] |
| 08-31 | Universal rank 3, \(L=(1,2,3)\), \(\ell(x),\ell(y)\le6\) | Evidence: no counterexample in the box | [[hecke-universal-rank3-truncated]] |
| 08-31 → 09-01 | Truncated box for Example 5.3, \(\ell(x)\le6,\ell(y)\le8\) | Superseded: reclassified the next day as a regression test that cannot go beyond 6 | [[example-5-3-truncated-hecke-box]] |

## 2026-09-01 — The sandwich necessary condition, the Example 5.3 certificates and the first all-length scans

| Time | Attempt | Result | Entry |
|---|---|---|---|
| 09-01 | Comparison of five earlier optimal-bound proofs, locating where they fail for Example 5.3 (Q7) | Partial: the handwritten route was only proposed, not carried out | [[historical-methods-comparison]] |
| 09-01 | Proof of “\(N(W)\) is a bound ⇒ the maximal spherical sandwich is additive” (Q8) | Proved | [[sandwich-necessity-proof]] |
| 09-01 | Affine \(\widetilde C_2\): does the relaxation to “inclusion-maximal” hold? | Refuted | [[affine-c2-negative-control]] |
| 09-01 | Sandwich box search with \(\ell\le8\) for the two cores of Example 5.3 (21,941 pairs) | Superseded | [[example-5-3-sandwich-box-search]] |
| 09-01 | Brink–Howlett automaton prototype outside the repository (23 roots / 174 states / 100 cone states) | Superseded: moved into the repository the same day | [[example-5-3-automaton-prototype]] |
| ≤ 09-01 | Deletion shortcuts: number of intersecting walls, greedy paths, a single packet, the 100-state quotient, etc. | Refuted | [[hecke-deletion-shortcuts-refuted]] |
| 09-01 | Certificate: Hecke deletion product automaton + max-plus potential functions | Proved: \(\deg f\le\max\{3a+3b,6b\}\) for all positive weights | [[example-5-3-finite-state-certificate]] |
| 09-01 | Sandwich regular-language inclusion (126 / 127 product states) | Proved: additive at all word lengths | [[example-5-3-sandwich-automaton]] |
| 09-01 | \(A_3\) core with one outside vertex: 86 cases | Proved: 0 counterexamples | [[a3-one-node-family-scan]] |
| 09-01 | \(I_2(m)\) double-wing family, \(6\le m\le12\) | Proved: 0 counterexamples | [[i2-double-wing-family-scan]] |
| 09-01 | Sandwich ⇔ cone-type equality ⇔ gate uniqueness | Proved | [[sandwich-cone-type-equivalence]] |
| 09-01 | Exhaustive rank-4 cone-gate scan: labels \(\le6\) and the new 7-edges, 5,726 classes in all | Proved: 0 counterexamples | [[rank4-gate-scan-through-label-7]] |
| 09-01 | Strengthened lemma “a bad gate contains a longer spherical prefix” (250 classes) | Refuted: 2 counterexamples in \(\widetilde C_3\) | [[gate-prefix-lemma-refuted]] |
| 09-01 | Rank 5: 29 with two single wings + 367 with a branching interface (384 classes after removing 12 overlaps) | Proved: 0 counterexamples | [[rank5-directed-scans]] |

## 2026-09-04 to 09-05 — Rechecking and migration

| Time | Attempt | Result | Entry |
|---|---|---|---|
| 09-04 → 09-05 | Recheck in the original environment; Sage 10.9 built from source in a new environment, and everything rechecked | Proved: certificates and 19 tests reproduced | [[reverification-and-migration]] |

## Date not recorded (before 2026-09-06)

| Time | Attempt | Result | Entry |
|---|---|---|---|
| ≤ 09-06 | Small slice with labels \(\{2,3,4,8,\infty\}\) on an earlier compute node (605 classes) | Superseded: no outputs on the local machine | [[rank4-label8-slice]] |

## 2026-09-06 — Advancing the rank-4 frontier and reducing the tail

| Time | Attempt | Result | Entry |
|---|---|---|---|
| 01:09–02:34 | Complete layers 8–15 (487,214 classes) | Proved: 0 counterexamples | [[rank4-frontier-labels-8-15]] |
| 01:13–01:14 | The first run of the 9-edge layer mistakenly covered only the sublayer “containing both 8 and 9” (5,480 classes) | Superseded: rerun after the fix | [[rank4-label9-require8-misscan]] |
| 02:46 / 06:03 | Classification of interface templates (192,241, critical \(M=16\); output times of the fast version / the slow Sage version) | Superseded | [[tail-template-classification-m16]] |
| 02:55–05:10 | Raw edge-space scan of the critical layer, label 16 (229,900 classes) | Proved: 0 counterexamples | [[rank4-frontier-label-16-raw]] |
| 05:21 → 09-07 22:03 | Summary-only scans of labels 17–23 (5,548,018 classes) | Proved: 0 counterexamples, frontier \(\ge24\) | [[rank4-frontier-labels-17-23-summary]] |
| 07:03 | Layer 17 shows 392 maximizers not containing the required edge | Refuted: the inductive statement “must contain the largest edge” | [[tail-max-edge-containment-refuted]] |
| 09:41 | Shapes of the maximizers for \(M\ge17\) reduced to three families | Proved | [[tail-maximizer-reduction]] |
| 10:32–13:51 | 24 representative matrices of the three families, cone representative words, attachment sampling at \(M=20\) | Evidence: state counts linear in \(M\) | [[tail-family-smoke-and-sampling]] |
| 18:06 → 09-07 00:31 | Classification of the 48 samples kept in layers 19–21 | Evidence: all of the tie type \(A_1\times I_2(M-1)\) | [[tail-structural-example-classification]] |
| 18:48 → 09-07 03:09 | First version of the symbolic certificate (single-outside-vertex guard, 12,155 templates / 16,428 incidences) | Superseded | [[tail-symbolic-certificate-v1]] |
| 18:48 → 09-07 13:17 | Natural-language proof drafts and lemma decomposition (including the three subagents that timed out) | Ongoing | [[tail-proof-drafts]] |

## 2026-09-07 — Rebuilding the certificate, P0–P3 and formalization

On the same day there was also an [[agent-assistance-attempt|attempt to connect an agent to assist with the tail proof]]: 6 smoke-test calls did not succeed; the attempt was abandoned and work returned to the main line of research.

| Time | Attempt | Result | Entry |
|---|---|---|---|
| 03:17 | All-outside audit of the first guard index | Refuted: 8,388 / 16,428 misclassified | [[tail-guard-index-all-outside-audit]] |
| 03:19–03:54 | All-outside v2 rebuild; reverification of D0, of the D3 / D5 indexing and of the length sublemma | Partial | [[tail-symbolic-certificate-v2]] |
| 03:50–03:51 | Fine classification of the 3,857 equal-length-bound rows → 3,353 strict + 504 genuinely equal-length | Partial | [[tail-equal-bound-refinement]] |
| 03:53–04:21 | P0: pairing witnesses for 504 rows, right-descent separation, checks of 756 cases | Partial: cone-language separation not closed | [[tail-p0-residual-equal-i2m]] |
| 03:39 → 14:00 | P2: split into D1 1,568 / D2 1,622 | Partial: the semantic lemmas are not proved | [[tail-p2-attachment-split]] |
| 04:28–07:56 | P1: coverage index and finite-\(M\) checks of 18,045 cases | Evidence | [[tail-p1-strict-gap-smoke]] |
| 04:53–04:56 | Priority index of the open obligations: P0 504 / P1 6,167 / P2 3,190 / P3 63 | Ongoing: 9,924 rows open | [[tail-open-obligation-priority-index]] |
| 05:15–09:29 | P1 representative words, linear growth, blueprints and the interface quotient with 329 classes | Evidence | [[tail-p1-structure-audits]] |
| 05:35–05:37 | Target-preserving raw pattern quotient of P1 (6,103 patterns) | Abandoned: almost no compression | [[tail-p1-pattern-quotient]] |
| 11:38–16:16 | Lean 4 tail-certificate skeleton (35 modules) | Ongoing: 1 / 8 manifest fields closed | [[lean-tail-certificate-skeleton]] |
| 12:29–14:09 | P1 transition fingerprints (27 of them) and their stability at \(M=17,25,40\) | Evidence | [[tail-p1-transition-fingerprints]] |
| 15:39–16:12 | Export of rank-4 cone signature tables, and affine patterns across several \(M\) | Evidence | [[tail-signature-table-exports]] |
| 22:03 | Label-23 layer completed (see the 2026-09-06 row) | — | [[rank4-frontier-labels-17-23-summary]] |

## 2026-10-15 — Rereading and checking the literature

| Time | Attempt | Result | Entry |
|---|---|---|---|
| 10-15 | Rereading Xi / Zhou / Shi–Yang / Li–Shi; statistics of how far the literature covers the obligations and the scans | Partial: 80.5% of the open rows covered by graph classes, 1,940 mixed rows left | [[tail-literature-coverage]] |
| 10-15 | Comparison of v9 → v10 of the main paper, check of the published version | Proved: numbering unchanged | [[chen-hu-v10-comparison]] |
| 10-15 | Search of a public library of formalized mathematics for related material | Partial: no related results; the Lean library is reusable | [[public-math-library-scan]] |

## 2026-11-17 — Testing the statements P1–P15

| Time | Attempt | Result | Entry |
|---|---|---|---|
| 11-17 | Direct computation on small groups to test P1–P15 as written in Lean, and the auxiliary statement \(\tilde P\) | Evidence: P1–P15 hold, the wrong variants fail; \(\tilde P\) has counterexamples for unequal parameters | [[p1-p15-small-groups]] |
| 11-17 | Tests of the generalizations and conjectures proposed after the sharp bound: the local sharp bound, the shape of extremal triples, leading coefficients, \(\tilde P_=\) | Evidence: no counterexample to the local sharp bound or to the shape of extremal triples; in \(\tilde A_2\) the leading coefficient can be 2; \(\tilde P_=\) has counterexamples for one weight function on \(B_3\) (not checked by hand; reproduced by an independent program on 11-19, and one of them then certified in Lean) | [[extensions-numerics]] |

## Current status

**Proved (including computer-assisted proofs)**

- [[sandwich-necessary]]: Lusztig's optimal bound implies that the maximal spherical sandwich attaining \(N(W)\) is length-additive; together with its equivalent cone-type / gate-uniqueness formulation [[sandwich-cone-type]].
- [[example-5-3-certificate]]: Chen–Hu's Example 5.3 satisfies \(\deg f_{x,y,z}\le N_L(W)=\max\{3a+3b,6b\}\) for all positive weights, and so is not a counterexample to Conjecture 13.4; the sandwich for its two largest cores holds at all word lengths.
- Rank-4 finite-label frontier ([[rank4-frontier]]): all 6,270,858 connected rank-4 classes with finite labels \(\le23\) (\(\infty\) allowed) satisfy gate uniqueness; a rank-4 counterexample, if one exists, has largest finite label at least 24. The research repository's reports go only up to 22. In addition, 93 (system, core) decisions from the targeted families (92 distinct systems) and 384 rank-5 classes pass at all lengths.
- Shape reduction for the large-label tail: for \(M\ge17\) a maximizer can only be \(I_2(M)\), \(A_1\times I_2(M)\), or \(I_2(M)\) tied with \(A_1\times I_2(M-1)\).

**Refuted and abandoned**

- “Inclusion-maximal” cannot replace “attains \(N(W)\)” (\(\widetilde C_2\)); “a bad gate contains a longer spherical prefix” is false (\(\widetilde C_3\)); “a maximizer must contain the designated largest edge” is false (the tie family); the four Hecke deletion shortcuts do not hold; the first version of the tail certificate was discarded entirely because of the single-outside-vertex guard error; the target-preserving pattern quotient was abandoned.

**Still open as of 2026-10-15**

- The general Lusztig Conjecture 13.4 and the general maximal spherical sandwich proposition. Resolved in November 2026: Tang's preprint proved the conjecture, the Lean formalization of this site verified it, and the sandwich proposition follows ([[sandwich-open-question]]).
- The rank-4 large-label tail ([[tail-obligations]]): 9,924 open rows. The key semantic bridges are, for P1, “bad duplicate representative ⇒ outside competitor of length \(\ge\ell(w_I)\)” and the stability of the 27 transition fingerprints for all \(M\); for P0 / P3, “the same cone preserves the right descent set”; and for P2, the D1 / D2 attachment lemmas. Of these rows, 7,984 fall into graph classes already covered by the literature; the real gap is the 1,940 mixed rows.
- The Lean skeleton ([[lean-tail-skeleton]]) has only interfaces and finite bookkeeping; 1 of the 8 manifest fields is closed.
- In rank 5, the directions in which both outside vertices have nontrivial multi-edge interfaces, or in which the largest core is \(B_3/H_3/I_2(m)\), have not been started, and neither have systematic scans in rank \(\ge5\).
