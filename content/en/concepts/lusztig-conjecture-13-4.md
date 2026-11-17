## Statement

**Lusztig 2003 Conjecture 13.4.** In the general case, \((W,L)\) has the bound \(N=\max_I L(w_0^I)\), where \(I\) runs over the subsets for which \(W_I\) is finite, and \(w_0^I\) is the longest element of \(W_I\).

**Status (November 2026).** The conjecture has been proved. Qiyue Tang's preprint *Lusztig's sharp bound for Hecke algebras* (hexagon:2611.00210, not refereed) gives a proof; the Lean formalization of this site follows that proof (with the part leading to Proposition 5.5 replaced by a direct induction; the statements of Propositions 4.6, 5.1 and Theorem 5.4 in that part are also proved by this induction and certified, while Tang's proofs of them are not formalized), verifies it completely and is certified by comparator: \(N_L(W)\) is a bound, and it is the least bound (see the [formalization item](#/lean/item/sharp-bound)). It uses Chen–Hu's Theorem 1.3. The statement is verified by the formalization, not settled by published literature; how the proof goes is explained in the guide [The proof of the sharp bound](#/sharp-guide) and on [[sharp-bound-theorem|the sharp bound theorem]]. The rest of this page was written before the proof appeared.

**Chen–Hu v10 Conjecture 1.1** (the same conjecture, restricted to finite rank): for every positively weighted Coxeter group \((W,S,L)\) of finite rank, [[nlw-candidate|\(N_L(W)\)]] is a bound, i.e.

\[
v^{-N_L(W)}f_{x,y,z}\in\mathbb Z[v^{-1}]\qquad\text{for all }x,y,z\in W .
\]

Equivalent formulations:

1. \(\deg f_{x,y,z}\le N_L(W)\) for all \(x,y,z\);
2. the smallest bound equals \(N_L(W)\) (since \(N_L(W)\) is always a lower bound, see [[nlw-lower-bound]]);
3. \(\max_z a(z)=N_L(W)\) (see [[a-function-vs-degree]]). For equal parameters this is Xi 1994 Question 1.13(iv), and Chen–Hu say that the two are equivalent when \(L=\ell\);
4. deletion form: in the [[deletion-expansion]], every set of deletion positions \(\{i_1<\cdots<i_p\}\) satisfying the descent condition has \(\sum_jL(s_{i_j})\le N_L(W)\). This uses the fact that leading coefficients are \(+1\) and do not cancel (project report `lusztig-strong-conjecture.md` §6).

## Intuition

The quantifiers are \(\forall(W,S,L)\ \forall x,y,z\), whereas the bound reads off only finitely many finite parabolic subgroups. The conjecture is a statement of the type “local controls global”: for arbitrarily long products in an infinite group, the total weight of the stays never exceeds the \(L(w_I)\) of the largest finite block. The difficulty is that \(x,y\) can be far from any fixed finite block, and whether a position can stay depends on the earlier choices.

## Evidence and scope

According to the survey in Chen–Hu v10 §1.1, the conjecture has been proved in the following cases (“proved” refers to the specific bound \(N_L(W)\)):

- \(W\) finite, arbitrary positive weights (Lusztig 2003 Lemma 13.3, see [[finite-type-known]]);
- affine Weyl groups: \(L=\ell\) proved by Lusztig 1985; Lusztig points out below Conjecture 13.4 that the same proof works in the weighted case ([[lusztig-1985-affine]]);
- right-angled (\(m_{st}\in\{2,\infty\}\)), \(L=\ell\): Belolipetsky;
- complete graphs, \(L=\ell\): Xi 2012 ([[xi-2012-complete-graph]]); weighted: Shi–Yang 2016 ([[shi-yang-2016-weighted-complete]]);
- rank 3, \(L=\ell\): Zhou 2013 ([[zhou-2013-rank-three]]); weighted: Gao 2022;
- weighted universal Coxeter groups (\(m_{st}=\infty\)): Shi–Yang 2015;
- weighted, no label 3: Li–Shi 2019 ([[li-shi-2019-no-three]]).

In addition, Chen–Hu §5 obtain with their own method \(N'(W)=N(W)\) for equal parameters in finite type, affine type and rank 3 (some details omitted), and Remark 5.2 says that this also works for arbitrary weights (details omitted). In Example 5.3 their method does not give the optimal bound; LeanProver's finite-state certificate proves that this example satisfies the conjecture for all positive weights ([[example-5-3-certificate]], a LeanProver certificate, not a result from the literature). The general case is open.

## Role in the problem

This is one of the target problems of the whole site. Chen–Hu proved that “some bound exists” ([[lusztig-problem-existence]]), but not this specific bound. For the gap between the two see [[bound-hierarchy]]. LeanProver approaches it from two sides: necessary conditions ([[sandwich-necessary]]) and rank-4 computations.

## Common pitfalls

- Example 5.3 is **not** a counterexample. \(N'(W)>N(W)\) only shows that Chen–Hu's geometric upper bound is larger than the conjectured bound; to disprove the conjecture one needs specific \(x,y,z\) with \(\deg f_{x,y,z}>N_L(W)\).
- Conjecture 13.4 is stronger than Lusztig 2020 Problem (b): the latter does not specify the bound.
- Lusztig 2003 writes “in the general case” and does not state a finite-rank restriction; for infinite \(S\) the maximum may not exist. Chen–Hu add finite rank; Shi–Yang 2016 and Li–Shi 2019 allow infinite \(S\), but assume that the candidate bound is finite.

## Sources

- Lusztig 2003 (arXiv v2) Conjecture 13.4 and the remarks below it, Lemma 13.3.
- Chen–Hu v10 Conjecture 1.1, Remark 1.2, the list of known cases in §1.1, §5, Remark 5.2, Example 5.3.
- Xi 1994 Question 1.13(iv) (as cited by Chen–Hu).
- Project reports `lusztig-strong-conjecture.md` §1–§9, `conjectures-and-next-questions.md` §2–§4, `example-5.3-finite-state-proof.md`.
