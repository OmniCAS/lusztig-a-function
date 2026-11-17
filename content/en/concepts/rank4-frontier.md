## Content

**Status (November 2026).** The maximal spherical sandwich proposition now holds for every Coxeter group of finite rank: it follows from Conjecture 13.4, which was proved in Tang's preprint and verified by the Lean formalization of this site ([[sandwich-open-question]]). This page records earlier work (up to 2026-10-15) on finding a counterexample or a combinatorial proof in rank 4; “open” here only means that no independent combinatorial proof exists.

**Result (LeanProver computational evidence).** The connected rank-4 Coxeter matrices all of whose finite labels are at most 23 (\(\infty\) allowed) form 6,270,858 classes up to renumbering of the vertices. Every class has been decided by a cone-gate decision procedure that covers all word lengths: 0 maximal spherical sandwich counterexamples, and 0 cases exceeding the state limit. Hence, if a sandwich counterexample exists in rank 4, its Coxeter matrix must have a finite label \(\ge24\).

**What the scan decides.** For each matrix, the program (research repository `sagecode/maximal_spherical_gate_scan.py` and its sharding wrapper) in turn:

1. finds all proper spherical subsets \(I\) attaining \(N(W)\);
2. builds the Brink–Howlett automaton (elementary-inversion states);
3. minimizes it to cone types (see [[cone-type-automaton]]);
4. checks whether \(w_I\) is the unique shortest cone representative whose right descent set is exactly \(I\);
5. if it is not unique, reconstructs an explicit counterexample witness.

By [[sandwich-cone-type]], step 4 decides the sandwich proposition for all \(x\in W^I\), \(y\in{}^IW\) (of any length) for that matrix. “Decided” means that the run finished within the limits `root_limit=10000`, `state_limit=50000`.

**The precise meaning of “0 counterexamples”**: for each class and each \(I\) attaining \(N(W)\), uniqueness holds. That is, for these 6,270,858 concrete Coxeter groups, the sandwich proposition holds at all word lengths. It does **not** concern:

- rank-4 matrices with a finite label \(\ge24\);
- rank \(\ge5\) (in rank 5 only a targeted scan of 384 classes was done);
- disconnected matrices (they reduce to their components, see [[parabolic-heredity]]);
- Conjecture 13.4 itself (the sandwich is only a necessary condition);
- a proof in the formal sense (it depends on the correctness of the Sage implementation).

## Intuition

Each matrix is a different infinite group. The cone-type equivalence turns “for all \(x,y\)” on each group into a check of a finite automaton, so a single matrix can be decided completely; scanning layer by layer by the largest label is a systematic search for counterexamples. But there are infinitely many layers, and the number of classes per layer keeps growing (the label-23 layer already has 1.46 million classes), so the scan can only give a lower bound, and the job has to be finished by the uniform proof of [[large-label-tail]].

## Evidence and scope

| Range | Classes | Status | Where recorded |
|---|---:|---|---|
| labels \(\le7\) | 5,726 | 5,721 nontrivial infinite cases pass; the other 5 are the finite groups \(A_4,B_4,D_4,F_4,H_4\), where the statement is trivial | research repository `maximal-spherical-sandwich.md` |
| labels 8–22 | 4,804,310 | all decided, 0 counterexamples | research repository `rank-four-finite-label-frontier-through-22.md` |
| label 23 | 1,460,822 | all decided, 0 counterexamples | only main project `progress.md` 2026-10-15 and playground JSON |
| total | 6,270,858 | 0 counterexamples, 0 over the limit | |

- **The label-23 layer** finished running on 2026-09-07 (\(23^6=148{,}035{,}889\) raw assignments, 128 shards), but **has not yet been written into the research repository's reports**. The repository report stops at 22, with the conclusion “a counterexample needs a finite label \(\ge23\)”; only with the 23 layer added does it become “\(\ge24\)”.
- The automaton size grows very slowly: the largest number of elementary states / minimal cone states is 346/306 in the label-8 layer, 374/336 in the 22 layer, and 376/340 in the 23 layer.
- From label 17 on, only summaries are kept (counts, counterexamples, cases over the limit and a few structural samples); the decision results for individual matrices are not archived one by one.
- Of the scanned classes, 5,975,551 (95.3%) contain no label 2 or no label 3, and for them the sandwich already follows from results in the literature (see [[literature-coverage]]). On this part the scan amounts to a positive control; the genuinely new evidence is the 295,307 mixed classes.
- The class counts are checked independently, layer by layer, by the Burnside counting of [[rank4-class-counting]].
- The structural statistics already show the shape of the tail. Taking the label-22 layer as an example: 1,159,949 classes have \(N(W)=22\), and 5,292 classes have \(N(W)=23\) (i.e. \(A_1\times I_2(22)\)); 672 maximizing parabolic subgroups contain no edge with label 22, and they all belong to the tie family with \(A_1\times I_2(21)\).

## Role in the problem

- This is the project's main counterexample search, and it established “a rank-4 counterexample needs a finite label \(\ge24\)”.
- The tail reduction holds for largest label \(M\ge17\), which overlaps with the scanned range. So once the tail proof uniform in \(M\) is completed ([[tail-obligations]]), the sandwich proposition in rank 4 is completely settled; continuing the scan with label 24 is useful only for finding counterexamples.
- Once rank 4 is settled, by [[parabolic-heredity]] a rank-5 counterexample must have full support.

## Common pitfalls

- A finite scan is not a theorem: “no counterexample up to \(\le23\)” does not imply that the sandwich holds in rank 4.
- “Decided” does not mean checking a box of word lengths; every decision covers all word lengths of that matrix.
- Large scan numbers do not mean a lot of new evidence: 95% of the classes are in graph classes already covered by the literature.

## Sources

- Research repository report `reports/rank-four-finite-label-frontier-through-22.md`
- Research repository report `reports/maximal-spherical-sandwich.md`, section “Current reliable status” (the label-\(\le7\) layer and the 384 classes in rank 5)
- Main project `progress.md`, the entries of 2026-09-06 (labels 8–22, layer by layer) and the 2026-10-15 addendum (label 23)
- Main project `playground/rank4-label23-summary-full/rank4-label23-raw-summary-combined.json`
- Main project report `reports/large-label-tail-literature-coverage-all-outside-v2.md`
- Research repository `sagecode/maximal_spherical_gate_scan.py`, `sagecode/README.md`
