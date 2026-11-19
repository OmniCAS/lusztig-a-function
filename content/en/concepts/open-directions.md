## Content

**After the proof of the sharp bound (November 2026).** [[sharp-bound-theorem|The sharp bound]] is now proved by the Lean formalization of this site, and the focus of the problem moves. The page [Where the problem goes next](#/extensions-guide) collects four kinds of follow-up material, each with its status:

- **Generalizations that can be proved** (proof sketches only, not formalized): the local sharp bound \(\deg f_{x,y,z}\le N_L(W_{\mathrm{supp}(x)\cap\mathrm{supp}(y)})\), arbitrary rank, a multi-parameter form with Newton polytopes;
- **Results that are now unconditional**: every positively weighted \((W,S,L)\) of finite rank has a [[lowest-two-sided-cell|lowest two-sided cell]] (from the sharp bound and the deductions of Xi and Xie; the deduction itself is not formalized); problem (c) of Lusztig 2020 is now meaningful in all finite ranks;
- **Related existing conjectures**: P1–P15, Xi's conjectures on the lowest two-sided cell, Lusztig's conjecture that there are only finitely many two-sided cells, Bonnafé's semicontinuity conjecture, conjectures on cone types and automata;
- **Conjectures and questions of this project**: whether the \(z\) of every \(f_{x,y,z}\) of maximal degree has the form \(x\cdot w_I\cdot y\) (with numerical evidence); the leading coefficient can be 2; a local bound for the \(a\)-function; the version of \(\tilde P\) restricted to equal \(a\)-values also has counterexamples (certified in Lean (a kernel computation, [formalization item](#/lean/item/conj-p-tilde-eq-b3)); that there are exactly 8 counterexamples is only a computation, reproduced by two independent programs).

**Earlier directions: improving Chen–Hu's method (written before the proof of the sharp bound).** What follows collects directions proposed at the time by LeanProver that are **not yet verified**. They are research suggestions, not theorems, and not formal conjectures either. The background: the bound given by [[chen-hu-main-theorem]] is \(N'_L(W)=N'(W)\cdot\max_sL(s)\), whereas [[lusztig-conjecture-13-4]] asks for \(N_L(W)\) (the latter is now proved, by a different method, see [[sharp-bound-theorem|the sharp bound theorem]]; the directions below are about improving Chen–Hu's method itself). Between the two there are two losses of information:

1. “the walls that can really be realized by Hecke deletions” are relaxed to “all pairwise intersecting walls” ([[chen-hu-thm-1-4]] has only the one direction “deletion sequence \(\Rightarrow\) intersecting set”);
2. the true weight \(L(s_{i_n})\) of each deletion is relaxed to \(\max_sL(s)\).

**Direction 1: study only realizable intersecting sets.** Define \(N_{\mathrm{real}}(W)\) as the supremum of the lengths of realizable deletion sequences; possibly \(N_{\mathrm{real}}(W)<N'(W)\). Example 5.3 already has an answer: by [[example-5-3-certificate]], every deletion path stays at most 6 times, so there \(N_{\mathrm{real}}(W)=6<7\le N'(W)\), and Chen–Hu's seven walls cannot be realized by a deletion sequence. How to characterize “realizable” in general is still open.

**Direction 2: weighted intersection invariants.** Control \(\sum_nL(s_{i_n})\) directly: give each wall the weight \(\mathrm{wt}(H_n)=L(s_{i_n})\), look for upper bounds on weighted cliques and compare them with \(N_L(W)\), instead of first controlling the number of deletions and then multiplying by \(\max_sL(s)\).

**Direction 3: replace the coarse Ramsey bound.** [[ramsey-gram]] uses only “finitely many inner-product colours”. One can try spectral methods for Gram matrices, bounds for finite distance sets and spherical codes, forbidden subgraphs of Coxeter graphs, reflection subgroups and finite parabolic closures, and Helly-type or oriented-matroid methods. The goal is not only an explicit bound but also an explanation of the structure of extremal intersecting sets.

**Direction 4: classify the minimal phenomena with \(N'(W)>N(W)\).** Is rank 4 the first rank in which the strict inequality can occur? Is \(N'(W)\) for Example 5.3 exactly 7, or larger? Which Coxeter graphs allow one more wall, still pairwise intersecting, outside a maximal spherical root set? Is such an extra wall always unrealizable?

**Direction 5: the continuation of the sandwich line of research.** The general maximal spherical sandwich proposition (see [[sandwich-necessary]]) was still unresolved in October 2026; it now follows from the proof of Conjecture 13.4 ([[sandwich-open-question]]). The next steps below were written before that; they no longer decide whether the proposition is true, only whether an independent combinatorial proof can be given:

- complete the rank-4 tail proof uniform in \(M\) ([[tail-obligations]]), handling the 1,940 mixed rows first;
- formalize the root table, the state table and the potential inequalities of Example 5.3 in a proof assistant, and try to compress the 174-state potential function into one handwritten lemma;
- change the counterexample search to varying the interface of the Coxeter graph (the depth and branching of the elementary roots outside the core), for example rank-5 systems in which both outside vertices form multi-edge interfaces, instead of enlarging the word-length box for \((x,y)\).

**Direction 6: new ideas from the 2026-10-15 discussion (all unverified).**

- Use the dominance antichains of Appendix B of v10 as a necessary-condition filter for the mixed cases, see [[dominance-antichain-filter]].
- Check whether the \(\mathcal Q_z\) constructed in Appendix B can always be chosen “globally finite” (the reflections in it generate a finite group), rather than only pairwise finite. If so, \(\mathcal Q_z\) lies in some finite reflection subgroup, and one may hope to get \(|\mathcal Q_z|\le N(W)\). Example 5.3 shows that “pairwise finite” alone is not enough.
- Rerun the argument of Li–Shi Lemma 2.10 / Theorem 3.5 for an \(I_2(M)\) core, adding analysis only for “deletion pairs with label 3”, and borrowing Zhou's local lemmas (see [[literature-coverage]]).

## Intuition

Directions 1–4 concern the Chen–Hu method itself: which relaxation step loses optimality, and whether it can be recovered. Directions 5–6 concern LeanProver's necessary-condition route: first prove or disprove the sandwich proposition on larger and larger families of groups, then look for mechanisms by which degree accumulates across several spherical blocks.

## Examples

Example 5.3 is the common touchstone of all directions: \(N(W)=6\), \(N'(W)\ge7\), while the number of deletions that can really be realized is 6. Direction 1 asks exactly whether this phenomenon, “intersecting geometrically but not realizable algebraically”, is common, and whether it can be characterized by some local structure.

## Role in the problem

These directions mark possible paths from “some bound exists” (Chen–Hu) to “the optimal bound \(N_L(W)\)” (Lusztig); see also [[bound-hierarchy]]. None of directions 1–6 has produced a new general theorem; the sharp bound was proved by a different method (Tang's paths and cones).

## Common pitfalls

- None of these are proved results. Only the sentence about Example 5.3 in direction 1 follows rigorously from the project's certificate.
- For the second item of direction 6, even if “globally finite” can always be achieved, deriving \(|\mathcal Q_z|\le N(W)\) still requires a standard fact of the kind “a finite reflection subgroup is contained in a conjugate of some finite parabolic subgroup”; this step has not been written out.

## Sources

- Research repository report `reports/conjectures-and-next-questions.md` §6–§8 (directions 1–4 and the “current layering of conclusions”)
- Research repository report `reports/lusztig-strong-conjecture.md` §8 (the two losses of information)
- Research repository reports `reports/computational-verification.md` §12, `reports/maximal-spherical-sandwich.md` (last section), `reports/example-5.3-finite-state-proof.md`, section “What is not yet solved?” (direction 5)
- LeanProver discussion, 2026-10-15 (direction 6, not yet written into a report)
