## Statement

**Theorem 1.3** (Chen–Hu v10). For every positively weighted Coxeter group \((W,S,L)\) of finite rank, there exists a constant \(N'_L(W)\) such that \(N'_L(W)\) is a bound for \((W,S,L)\) ([[boundedness-property]]). That is, for all \(x,y,z\in W\),

\[
v^{-N'_L(W)}f_{x,y,z}\in\mathbb{Z}[v^{-1}],\qquad\text{equivalently}\quad \deg f_{x,y,z}\le N'_L(W).
\]

One can take \(N'_L(W)=N'(W)\cdot\max_{s\in S}L(s)\) ([[intersecting-invariant]]). The abstract states: in particular, Lusztig's a-function is bounded.

Here “finite rank” means \(|S|<\infty\), while the group \(W\) itself may be infinite; “positive weight” means \(L(s)>0\), with \(L\) additive whenever lengths add.

## Intuition

The order of quantifiers is \(\exists N\ \forall x,y,z\). For fixed \(x,y\), \(\deg f_{x,y,z}\le L(y)\) is trivial; the difficulty is whether the degrees remain uniformly bounded as \(x,y\) run through an infinite group. The proof has three steps:

1. **[[deletion-sequence]]:** \(T_xT_y=\sum_I\xi_IT_{z_I}\), with \(\deg\xi_I\le pL_m\). The problem becomes: the number of deletions \(p\) is uniformly bounded.
2. **[[chen-hu-thm-1-4]]:** every admissible deletion sequence gives an intersecting set of size \(p\), so \(p\le N'(W)\).
3. **[[chen-hu-thm-1-5]]:** \(N'(W)<R(|S|+2;m)<\infty\) ([[ramsey-gram]]).

Together: \(\deg f_{x,y,z}\le pL_m\le N'(W)L_m\). Steps 2 and 3 depend only on \((W,S)\); the weight function appears only in Step 1.

## Evidence and scope

- **Scope.** The paper proves the result for all positively weighted Coxeter groups of finite rank, with no restriction on the Coxeter graph or the type. The earlier optimal-bound results each concerned a special class (finite, affine, rank 3, complete graph, no label 3, etc.).
- **When it is the optimal bound.** For equal parameters, finite type, affine type and hyperbolic type of rank 3 all have \(N'(W)=N(W)\), and in these cases the theorem gives exactly the optimal bound (§5, [[chen-hu-special-cases]]). For unequal parameters, \(N'_L(W)\) is in general larger than \(N_L(W)\), for example for \(I_2(m)\).
- **Example 5.3 (equal parameters).** The Chen–Hu bound is at least 7, while \(N(W)=6\). LeanProver's finite-state certificate proves that in this example the true maximal degree does not exceed \(N_L(W)\) ([[example-5-3-certificate]]).
- **Formalization.** The theorem and its proof have been formalized in Lean 4 (Mathlib): Theorem 1.3 itself, the expansion (1.2), Theorems 1.4 and 1.5, the lemmas of §2–§3, and the statements of Appendix A and Appendix B are all checked by the comparator in the form in which the paper states them. The corollary that the a-function is bounded is formalized too: the bar involution, the Kazhdan–Lusztig basis (Theorem 5.2) and Lemma 13.5 follow Lusztig's book, and together with the sharp bound they give \(a(z)\le N_L(W)\) ([item](#/lean/item/a-function)). What is not formalized is §5.2–5.3. For an item-by-item comparison see the [formalization overview](#/lean).
- **A small example.** In \(A_2\), \(f_{w_0,w_0,w_0}=\xi+\xi^3\), of degree \(3=N'(A_2)=N(A_2)\) (equal parameters).

## Role in the problem

- **It answers the existence question.** Problem (b) of Lusztig 2020 asks whether some bound exists ([[lusztig-problem-existence]]); Theorem 1.3 answers it in the affirmative. In [[bound-hierarchy]], it reaches Level B.
- **It implies that the a-function is bounded** ([[a-function-vs-degree]]), so that Lusztig's theory, which presupposes boundedness, can get started. §1.1 of the paper explains: for equal parameters, under the boundedness assumption, P1–P15 have been verified (the paper cites Lusztig 2003 §15 and Lusztig 1987; the proof uses KL positivity, proved by Elias–Williamson); the definition of the asymptotic ring \(J\) additionally requires P1–P15 ([[lusztig-p1-p15]]).
- **It does not prove Conjecture 13.4** ([[lusztig-conjecture-13-4]]), because \(N'_L(W)\) can be larger than \(N_L(W)\).

## Common pitfalls

- **Theorem 1.3 is not Conjecture 13.4.** The former only says that some bound exists; the latter specifies the bound \(N_L(W)\).
- **It is not only that the a-function is bounded.** The paper proves a uniform degree bound for the structure constants \(f_{x,y,z}\) of the standard basis; the boundedness of the a-function is a corollary.
- **The bound depends on \(W\).** There is no constant that works uniformly for all Coxeter groups.

## Sources

- Chen–Hu v10 abstract, Theorem 1.3, §1.1 (background and consequences), §1.2 (reduction to Theorems 1.4 and 1.5), §5.
- Lusztig 2003 Conjecture 13.4; Lusztig 2020 Problem (b) (Remark 1.2 of the paper).
- Project reports paper-overview.md, conjectures-and-next-questions.md §1–2.
