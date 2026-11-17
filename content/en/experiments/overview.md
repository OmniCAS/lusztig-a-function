This section collects the computational experiments and proof attempts made between 2026-08-30 and 2026-10-15 around [[lusztig-conjecture-13-4|Lusztig's conjecture]] and the [[sandwich-necessary|sandwich necessary condition]]: 47 items in 10 categories. Most of the computation uses SageMath 10.9 (the research repository's `sagecode/` and the main project's `scripts/`); the certificates and checkers for Example 5.3 use only the Python standard library. Each item has its own page giving the question, the method, the scale, the result, the limitations and the commands to reproduce it. The outcome labels are relative to each item's own question. All these experiments predate November 2026: afterwards Lusztig's conjecture (Conjecture 13.4) was proved in Tang's preprint and verified by the Lean formalization of this site ([[lusztig-conjecture-13-4]]), and the general sandwich proposition follows ([[sandwich-open-question]]). What is described below as “still open” records the state as of 2026-10-15. Two entries were added in November 2026: a numerical test of P1–P15 as written in Lean ([[p1-p15-small-groups]]), and numerical experiments on the generalizations and conjectures proposed after the sharp bound ([[extensions-numerics]]; see [Where the problem goes next](#/extensions-guide)).

## How much was verified

| Line of experiments | Scale | Result |
|---|---|---|
| Direct expansion of structure constants | All products for the finite types \(A_2\), \(A_3\), \(B_3\) (\(L=(1,1,2)\)): 36 / 576 / 2,304; a truncated box for universal rank 3 with \(L=(1,2,3)\): 36,100 products | Largest degrees in finite type 3 / 6 / 12, exactly \(N_L(W)\); no counterexample in the truncated box |
| Example 5.3 | Hecke deletion product automaton with 30,276 states and 112,744 edges | Proves \(\deg f_{x,y,z}\le N_L(W)=\max\{3a+3b,6b\}\) for **all positive weights**, and the bound is attained |
| Sandwich family scans (all word lengths) | \(A_3\) core with one outside vertex: 86; \(I_2(m)\) double-wing family: 7; targeted rank 5: 384 classes | All pass, 0 counterexamples |
| Rank-4 finite-label frontier (all word lengths) | 5,726 classes with labels \(\le7\); layer-by-layer scans of labels 8 to 23; 6,270,858 connected matrix classes in all | 0 counterexamples, 0 state overflows; a rank-4 counterexample, if one exists, must contain a finite label \(\ge24\) |
| Large-label tail | Reduced to 3 parametric families; 12,155 templates, 16,428 incidences; checks at finitely many \(M\), for example 18,045 cases for P1 | 0 failures in the samples at finitely many \(M\); for general \(M\), 9,924 obligations remain unproved |

## How it was verified

1. **Direct expansion of structure constants** ([[hecke-finite-exhaustive]]). An independent implementation of the weighted Hecke algebra computes \(T_xT_y=\sum_z f_{x,y,z}T_z\) product by product. Finite groups can be treated exhaustively; infinite groups only by truncation, and one must first make sure that the truncated box is able to go beyond the conjectured bound. The truncated box for Example 5.3, for instance, cannot contain terms of degree 7 because \(\deg f\le\min\{L(x),L(y)\}\), and it was therefore reclassified as a regression test ([[example-5-3-truncated-hecke-box]]).
2. **Finite-state certificate** ([[example-5-3-finite-state-certificate]]). By the Brink–Howlett theorem, reduced words are recognized by a finite automaton: Example 5.3 has 23 elementary roots and 174 states. The [[deletion-expansion|deletion expansion]] is simulated as paths in a product automaton, and max-plus potential functions prove that every deletion path satisfies \(A+B\le6\) and \(A\le3\), which gives the optimal bound for all positive weights. The checker reruns in about 0.2 seconds.
3. **All-length decision of the sandwich** ([[sandwich-cone-type-equivalence]]). When \(\ell(w_I)=N(W)\), the sandwich proposition is equivalent to “\(w_I\) is the unique shortest [[cone-types|cone type]] representative with right descent set exactly \(I\)”. This can be decided on the automaton and covers all word lengths at once, instead of a truncated search. The family scans and the rank-4 and rank-5 scans all use this decision.
4. **Tail reduction and symbolic certificate** ([[tail-maximizer-reduction]], [[tail-symbolic-certificate-v2]]). The label \(M\) can be arbitrarily large, so the values cannot be scanned one by one. First a combinatorial argument reduces the shapes of the maximizers to three parametric families; then guard rules divide the obligations into D0–D5, which are closed class by class, and the part not closed is arranged as P0–P3; what remains is supported by evidence from finite samples such as \(M\in\{17,25,40\}\) ([[tail-open-obligation-priority-index]]).

## Results

**Proved**

- The maximal spherical sandwich necessary condition ([[sandwich-necessity-proof]]) and its cone-type reformulation.
- Example 5.3 satisfies the optimal bound for all positive weights: a certificate with an independent checker, rechecked twice on different machines ([[reverification-and-migration]]).
- In rank 4 with finite labels \(\le23\) there is no sandwich counterexample ([[rank4-frontier-labels-17-23-summary]]); all family scans give 0 counterexamples.
- The reduction of the shapes of the tail maximizers.

**Refuted**

- “\(\ell(w_I)=N(W)\)” cannot be relaxed to “\(I\) is a spherical subset maximal under inclusion”: there is a counterexample in \(\widetilde C_2\) ([[affine-c2-negative-control]]).
- The strengthened lemma “a bad gate contains a longer spherical prefix”: 2 counterexamples in \(\widetilde C_3\) ([[gate-prefix-lemma-refuted]]).
- The inductive statement “a maximizer must contain the designated largest edge” ([[tail-max-edge-containment-refuted]]); several deletion shortcuts ([[hecke-deletion-shortcuts-refuted]]).
- The first version of the tail certificate: an audit found that 8,388 of the 16,428 incidences were misclassified, and it was rebuilt entirely ([[tail-guard-index-all-outside-audit]]).

**Still open at the time** (as of 2026-10-15. Since the proof of the conjecture, these obligations no longer decide whether the sandwich proposition is true; they only bear on whether an independent combinatorial proof can be given.)

- The tail still has 9,924 obligations: P0 504, P1 6,167, P2 3,190, P3 63. They are stuck on a few semantic lemmas that have to hold uniformly for all \(M\) ([[tail-proof-drafts]]).
- 80.5% of them fall into graph classes covered by published theorems; the real gap is the 1,940 mixed rows ([[tail-literature-coverage]]).
- Only 1 of the 8 fields of the Lean skeleton is closed ([[lean-tail-certificate-skeleton]]).

## What these experiments show

The sandwich is a **necessary** condition for the optimal bound, not a sufficient one. Failing to find a counterexample in a scan only shows that this necessary condition holds in the corresponding range; it does not prove Lusztig's conjecture. The only results that prove something about \(\deg f\) itself are the exhaustive computations in finite type and the certificate for Example 5.3. Truncated searches count only as evidence, and they are meaningful only when the truncated box is able to go beyond the conjectured bound.
