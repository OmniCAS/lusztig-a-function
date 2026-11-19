This site explains two results: the boundedness of Lusztig's \(a\)-function, proved by Chen–Hu, and the sharp bound of Lusztig's Conjecture 13.4; both are formalized in Lean 4. This page says what the results are, who proved them and how far they are verified, and then describes how the book is organized.

## The problem

For a Coxeter system \((W,S)\) of finite rank and a positive weight function \(L\), the weighted Hecke algebra has \(T_xT_y=\sum_z f_{x,y,z}T_z\). Lusztig's conjecture (Lusztig 2003 Conjecture 13.4): every \(f_{x,y,z}\) has \(v\)-degree at most \(N_L(W)=\max\{L(w_I)\mid I\subseteq S,\ W_I\ \text{finite}\}\), so the \(a\)-function is bounded by \(N_L(W)\).

## The results

- **Boundedness** (Chen–Hu, Invent. Math. 2026, Theorem 1.3): some uniform bound \(N'_L(W)\) exists, so the \(a\)-function is bounded. \(N'_L(W)\) can be strictly larger than \(N_L(W)\) (Example 5.3).
- **The sharp bound**: \(N_L(W)\) is a bound, and it is the least one; that is, Conjecture 13.4 holds. The proof follows Qiyue Tang's preprint (hexagon:2611.00210, not yet refereed), with the part leading to Proposition 5.5 (Lemma 4.5 to Theorem 5.4) replaced by a shorter direct induction found during the formalization.
- **The \(a\)-function**: the Kazhdan–Lusztig basis exists and is unique, Lusztig 2003 Lemma 13.5 holds, and \(a(z)\le N_L(W)\), with equality for some \(z\).

## How far they are verified

All three groups of results are proved in the Lean formalization of this site and checked by comparator ({{certified}} statements in all, including the main intermediate results of the paper). The sharp bound, and \(a(z)\le N_L(W)\) which depends on it, are at present confirmed by this machine-checked proof; they are not yet settled in the literature. The statements of the replaced part are verified as well: Propositions 4.6, 5.1 and Theorem 5.4 are proved by the direct induction, and Lemma 4.5, Lemma 5.2 and the existence part of Lemma 5.3 separately; of the paper's own proofs, only those of Lemma 4.5 and of the existence part of Lemma 5.3 are formalized.

Lusztig's conjectures P1–P15 are written as Lean statements, without proofs. What comparator checks is that the data they depend on (the Kazhdan–Lusztig basis, \(h_{x,y,z}\), \(a\)) exists and is unique, the 13 basic facts of the book, and Lusztig's deductions of P4–P14 from \(\tilde P\), P1, P2 and P3; these deductions are implications, and the premises themselves are not proved.

How to read these Lean statements is explained in [Appendix A](#/lean-reading); all the items are listed under [Lean](#/lean).

## Results of this project

None of the theorems above is this project's. Beyond the formalization, LeanProver obtained: a shorter proof of Tang's Proposition 5.5 (certified in Lean), counterexamples to Lusztig's auxiliary statement \(\tilde P\) for unequal parameters, a premise missing from §14.13 of Lusztig 2003, and a few generalizations. How reliable each one is, and whether the literature has it, is on [Our own results](#/own-results).

## How the book is organized

- Part I is preliminaries: Coxeter groups, the geometric representation and roots, Hecke algebras and the Kazhdan–Lusztig basis.
- Part II is the problem: the \(a\)-function and Lusztig's conjecture, and the cases known before Chen–Hu.
- Part III is the proof of boundedness by Chen–Hu: first the deletions in a product become an intersecting set, then the size of intersecting sets is bounded.
- Part IV is the proof of the sharp bound: closed coefficients and fold paths, continuation cones and boundary roots, the parabolic decomposition and compression.
- Part V is cells and P1–P15; Part VI first lists the results of this project, then the generalizations and conjectures that follow.
- Appendix A explains how to read the Lean statements, Appendix B collects general tools, and Appendix C records the exploration before the conjecture was proved.

Every chapter has an opening page that says what it is about; on the right of every section are its outline, its Lean status, and the sections it uses and that use it. Readers who know Coxeter groups and Hecke algebras can start with Part III or Part IV.
