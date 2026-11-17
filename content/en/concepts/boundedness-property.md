## Definition

Let \((W,S)\) be a Coxeter system, \(L\) a [[weight-function|positive weight function]] (\(L(s)>0\)), \(\mathcal H\) the corresponding weighted Hecke algebra, and \(\mathcal A=\mathbb Z[v,v^{-1}]\). The [[structure-constants-f|structure constants of the standard basis]] are the coefficients defined by

\[
T_xT_y=\sum_{z\in W}f_{x,y,z}T_z,\qquad f_{x,y,z}\in\mathcal A
\]

- An integer \(N\ge 0\) is called a **bound** for \((W,S,L)\) if
\[
v^{-N}f_{x,y,z}\in\mathbb Z[v^{-1}]\qquad\text{for all }x,y,z\in W .
\]
Equivalently: the highest \(v\)-degree of every nonzero \(f_{x,y,z}\) satisfies \(\deg f_{x,y,z}\le N\) (with the convention \(\deg 0=-\infty\)).
- \((W,S,L)\) is called **bounded** if it has at least one bound.

The order of the quantifiers is \(\exists N\ \forall x,y,z\): one and the same \(N\) has to control all triples. Bounds are closed upwards, so when \((W,S,L)\) is bounded there is a smallest bound, namely \(\max_{x,y,z}\deg f_{x,y,z}\) (denoted \(b(W)\) by Shi–Yang 2016).

## Intuition

For fixed \(x,y\) only finitely many \(z\) have \(f_{x,y,z}\ne 0\), and \(\deg f_{x,y,z}\le\min\{L(x),L(y),L(z)\}\) ([[naive-degree-bound]]). So “each single product is bounded” is trivial; the problem is that when \(W\) is infinite, \(x,y\) can be arbitrarily long, and this trivial bound grows with them.

From the point of view of the [[deletion-expansion]]: write \(y\) as a reduced word and multiply on the right one letter at a time; at each “length decrease” one may choose to stay, which leaves a factor \(\xi_s=v^{L(s)}-v^{-L(s)}\) of top degree \(L(s)\). The contribution of each path is a product of some \(\xi_s\), all with leading coefficient \(+1\), so they do not cancel each other, and \(\deg f_{x,y,z}\) is the maximum, over the paths reaching \(z\), of the total weight of the stays. Boundedness says: however long \(x,y\) are, the achievable total weight of stays has a uniform upper limit.

## Examples

**Rank 1.** \(S=\{s\}\), \(L(s)=a\). The only nonzero structure constants are \(f_{e,e,e}=f_{e,s,s}=f_{s,e,s}=f_{s,s,e}=1\) and \(f_{s,s,s}=v^a-v^{-a}\), because \(T_s^2=T_e+(v^a-v^{-a})T_s\). The smallest bound is \(a\).

**Finite groups.** When \(W\) is finite, \(L(w_0)\) is a bound (Lusztig 2003 Lemma 13.3); see [[finite-type-known]].

**The infinite dihedral group.** \(m_{s_1s_2}=\infty\), \(L_i=L(s_i)\). Lusztig 2003 §13.4 writes down all products between alternating words \(a_k=s_as_{a'}s_a\cdots\) (\(k\) letters): if the last letter of \(a_k\) differs from the first letter of \(b_{k'}\), the lengths add, and \(T_{a_k}T_{b_{k'}}=T_{a_{k+k'}}\); if they are equal, then
\[
T_{a_k}T_{b_{k'}}=T_{a_kb_{k'}}+\sum_{u=1}^{\min(k,k')}\xi_{(u)}\,T_{a_{k+k'-2u+1}},
\]
where each \(\xi_{(u)}\) is either \(v^{L_1}-v^{-L_1}\) or \(v^{L_2}-v^{-L_2}\). Each term carries at most one \(\xi\), so \(\max(L_1,L_2)\) is a bound; by \(T_{s_i}^2\) it is also the smallest bound. This is the simplest example of “\(W\) infinite but bounded”.

## Role in the problem

- The whole theory of Chapters 13–18 of Lusztig 2003 presupposes boundedness: the \(a\)-function (§13.6) is defined only under boundedness, and P1–P15 (§14.1) and the asymptotic ring \(J\) (§18.1) also assume it. See [[a-function]], [[lusztig-p1-p15]], [[asymptotic-ring-j]].
- [[lusztig-problem-existence|Lusztig 2020 Problem (b)]] asks precisely “is it bounded?”; [[chen-hu-main-theorem|Chen–Hu Theorem 1.3]] answers in the affirmative: every positively weighted Coxeter group of finite rank has the bound \(N'_L(W)\).
- Every bound is at least \(N_L(W)\) ([[nlw-lower-bound]]); [[lusztig-conjecture-13-4]] asserts that \(N_L(W)\) itself is a bound. For how the three relate, see [[bound-hierarchy]].

## Common pitfalls

- “Bounded for each \(x,y\)” is not boundedness; that always holds. Boundedness requires an \(N\) independent of \(x,y,z\).
- “Bounded” only says that some bound exists, without specifying which number; specifying \(N_L(W)\) is the content of Conjecture 13.4.
- The definition in Lusztig 2003 §13.2 makes sense for arbitrary \(S\); Chen–Hu and Conjecture 1.1 restrict to \(|S|<\infty\). Shi–Yang 2016 and Li–Shi 2019 allow infinite \(S\), but assume that the candidate bound is finite.

## Sources

- Lusztig 2003 (arXiv math/0208154v2) §13.1–13.2, Lemma 13.3, §13.4 (the multiplication formula for the infinite dihedral group).
- Chen–Hu v10 §1.1 (equation (1.1) and the definition before Conjecture 1.1).
- Shi–Yang 2016 §3.2 (the notation \(b(W)\)).
- Project report `paper-overview.md` §2.
