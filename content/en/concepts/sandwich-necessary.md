## Statement

Let \((W,S)\) be a Coxeter system of finite rank, take equal parameters \(L=\ell\), and set
\[
N(W)=\max\{\ell(w_I): I\subseteq S,\ W_I\text{ finite}\}.
\]
For \(I\subseteq S\), let \(W^I=\{x\in W:\ell(xs)>\ell(x)\ \forall s\in I\}\) be the set of minimal left coset representatives and \({}^IW=\{y\in W:\ell(sy)>\ell(y)\ \forall s\in I\}\) the set of minimal right coset representatives (see [[coset-representatives]]). For spherical \(I\) they can also be written using \(w_I\) alone:
\[
W^I=\{x\in W:\ell(xw_I)=\ell(x)+\ell(w_I)\},\qquad {}^IW=\{y\in W:\ell(w_Iy)=\ell(w_I)+\ell(y)\}.
\]
Reason: if \(x\) has no right descent in \(I\), then \(\ell(xu)=\ell(x)+\ell(u)\) for all \(u\in W_I\); take \(u=w_I\). Conversely, if some \(s\in I\) satisfies \(\ell(xs)<\ell(x)\), then \(\ell(sw_I)=\ell(w_I)-1\) gives \(\ell(xw_I)=\ell(xs\cdot sw_I)\le\ell(x)+\ell(w_I)-2\). The same holds for \({}^IW\).

**Theorem (LeanProver).** If \(N(W)\) is a bound for \((W,S,\ell)\), i.e. \(\deg_v f_{a,b,z}\le N(W)\) for all \(a,b,z\in W\), then for every spherical subset \(I\) with \(\ell(w_I)=N(W)\) and all \(x\in W^I\), \(y\in{}^IW\),
\[
\boxed{\ \ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y).\ }
\]

The length additivity in the conclusion is itself called the **maximal spherical sandwich proposition**. The theorem above says: [[lusztig-conjecture-13-4]] for equal parameters implies the sandwich proposition. Conjecture 13.4 has since been proved (Tang's preprint, verified by the Lean formalization of this site), so the sandwich proposition holds for every Coxeter system of finite rank ([[sandwich-open-question]]).

### Proof

Write \(w=w_I\), \(N=\ell(w)=N(W)\), \(\xi=v-v^{-1}\). For equal parameters the quadratic relation is \(T_s^2=1+\xi T_s\).

1. **Positivity.** By induction with the [[hecke-multiplication-rule]], after expanding any \(T_aT_b\) every coefficient lies in \(\mathbb N[\xi]\), i.e. is a polynomial in \(\xi\) with nonnegative integer coefficients. The leading \(v\)-term of \(\xi^k\) is \(v^k\), with coefficient \(+1\); nonnegative combinations cannot cancel leading terms, so \(\deg_v f\) equals the degree of \(f\) as a polynomial in \(\xi\).
2. **The leading term of \(T_w^2\).** Take a reduced word \(w=s_1\cdots s_N\); then \(T_wT_w=T_wT_{s_1}\cdots T_{s_N}\). Every \(s_j\in I\) is a right descent of \(w\), so at every step \(T_wT_{s_j}=T_{ws_j}+\xi T_w\). Taking the stay branch at every step gives the term \(\xi^NT_w\). Hence \(T_w^2=\xi^NT_w+R\), where the coefficients of \(R\) also all lie in \(\mathbb N[\xi]\) (see [[longest-element-square]]).
3. **Additivity on both sides.** \(x\in W^I\) implies \(\ell(xw)=\ell(x)+\ell(w)\), so \(T_{xw}=T_xT_w\); likewise \(T_{wy}=T_wT_y\). Hence
\[
T_{xw}T_{wy}=T_xT_w^2T_y=\xi^N\,T_{xw}T_y+T_xRT_y.
\]
4. **Producing a term of degree \(N+1\).** Suppose \(\ell(xwy)<\ell(xw)+\ell(y)\). Take a reduced word \(y=t_1\cdots t_k\) and compute \(T_{xw}T_{t_1}\cdots T_{t_k}\) along the path that “moves at every step”. If every step increased the length, we would get \(\ell(xwy)=\ell(xw)+k\), a contradiction. So there is a first \(j\) such that \(g=xw\,t_1\cdots t_{j-1}\) satisfies \(\ell(gt_j)<\ell(g)\). At this step choose the stay branch \(\xi T_g\) instead, and afterwards any branch at each step; this gives some \(T_z\) whose coefficient in \(T_{xw}T_y\) contains a monomial of \(\xi\)-degree \(\ge1\). After multiplying by \(\xi^N\), the coefficient of \(T_z\) in \(T_{xw}T_{wy}\) contains a monomial of \(\xi\)-degree \(\ge N+1\); all other contributions lie in \(\mathbb N[\xi]\) and cannot cancel it. By step 1, \(\deg_v f_{xw,wy,z}\ge N(W)+1\), contradicting the assumption that \(N(W)\) is a bound. \(\square\)

### General weights

The same argument works for every positive weight function \(L\), with \(\xi\) replaced by \(\xi_s=v^{L(s)}-v^{-L(s)}\):

- The quadratic relation is \(T_s^2=1+\xi_sT_s\), so the coefficients of an expansion lie in \(\mathbb N[\xi_s:s\in S]\). The leading \(v\)-term of a monomial \(\prod_s\xi_s^{k_s}\) is \(v^{\sum_sk_sL(s)}\) with coefficient \(+1\), so nonnegative combinations still cannot cancel leading terms.
- The term \(\xi_{s_1}\cdots\xi_{s_N}T_w\) of step 2 has degree \(L(w_I)\). The extra stay of step 4 adds \(L(t_j)\ge1\), so the result is a term of degree at least \(L(w_I)+1\).

**Conclusion.** If \(W_I\) is finite and \(L(w_I)\) is a bound for \((W,S,L)\) (and then necessarily \(L(w_I)=N_L(W)\)), then \(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\) for all \(x\in W^I\) and \(y\in{}^IW\).

- The argument involves only finitely many generators, so it also holds when \(S\) is infinite.
- With [[sharp-bound-theorem|the sharp bound]], the conclusion holds for every positive weight \(L\) and every \(I\) with \(L(w_I)=N_L(W)\). So the sandwich of any \(I\) that is maximal for some positive weight is length-additive.
- This form is proved in Lean and certified by comparator: `sandwich_of_isBound` and `sandwich`, without assuming \(S\) finite ([formalization item](#/lean/item/ext-sandwich)).

### Two qualifications that cannot be dropped

**1. \(I\) must attain \(N(W)\).** Step 4 only gives a term of degree \(\ell(w_I)+1\). When \(\ell(w_I)<N(W)\), this degree may still not exceed the conjectured bound, so “\(I\) is maximal under inclusion” cannot replace “\(\ell(w_I)=N(W)\)”. The affine \(\widetilde C_2\) contains a counterexample: take \(m_{12}=m_{23}=4\), \(m_{13}=2\), and let \(I=\{1,3\}\). \(I\) is maximal under inclusion (adding \(s_2\) gives the whole infinite group), but \(\ell(w_I)=2<N(W)=4\) (\(\{1,2\}\) and \(\{2,3\}\) are both \(B_2\)). Take
\[
x=s_2s_1s_2,\qquad w_I=s_3s_1,\qquad y=s_2s_3s_2,
\]
then \(\ell(xw_I)=5\), \(\ell(w_Iy)=5\), but \(\ell(xw_Iy)=6<3+2+3\).

**2. Necessary, not sufficient.** Even if all maximal spherical sandwiches are length-additive, this rules out only one mechanism for producing high-degree terms, namely “the full leading term of \(T_{w_I}^2\) plus one more deletion”. A general deletion path may accumulate degree across several smaller spherical local blocks, so Conjecture 13.4 cannot be derived from the sandwich proposition alone.

## Intuition

Inside a finite parabolic subgroup, \(T_{w_I}T_{w_I}\) is the most “expensive” product: its leading term already uses up the whole budget \(N(W)\) (this is exactly the argument of [[nlw-lower-bound]]). When \(w_I\) is sandwiched between \(x\) and \(y\), both sides are length-additive with \(w_I\); if the whole still shortens, there is one more deletion and the budget is overspent. So the conjecture requires the largest \(w_I\) to act like a wall through which length cancellation cannot pass.

This has the same shape as Shi's result on the [[lowest-two-sided-cell]] in affine Weyl groups: there, the elements on which \(a\) takes its maximal value are exactly the length-additive \(x\cdot w_J\cdot y\).

## Examples

In the infinite dihedral group \(W=\langle s,t\rangle\) (\(m_{st}=\infty\)), \(N(W)=1\). Take \(I=\{s\}\), \(w_I=s\). \(W^I\) consists of the elements whose reduced word does not end with \(s\), and \({}^IW\) of those whose reduced word does not begin with \(s\), so \(xsy\) is always an alternating word, always reduced, and the sandwich holds.

Check the computation of the proof with \(x=y=t\):
\[
T_{ts}T_{st}=T_tT_s^2T_t=T_tT_t+\xi\,T_{ts}T_t=1+\xi T_t+\xi T_{tst},
\]
whose highest degree is \(1=N(W)\). Here \(\xi T_{tst}\) is exactly the \(\xi^N T_{xw}T_y\) of step 3; since \(ts\cdot t\) is length-additive, no second \(\xi\) appears.

## Role in the problem

- It turns Conjecture 13.4, a statement about all Hecke products, into a Coxeter-combinatorial condition involving only lengths. Any sandwich counterexample gives an explicit counterexample \((xw_I,\,w_Iy,\,z)\) to the conjecture, of degree \(\ge N(W)+1\), which can be checked independently.
- It is the starting point of LeanProver's line of research: first rewrite it as [[sandwich-cone-type]], then decide it with finite automata ([[sandwich-language-certificate]], [[rank4-frontier]]), and finally try to prove it uniformly in the parameters in [[large-label-tail]].
- Used in the other direction: for every class of graphs for which the literature has proved that \(N(W)\) is a bound (complete graphs, no label 3, rank 3), the sandwich proposition holds automatically. This is the basis of [[literature-coverage]] and [[parabolic-heredity]].

## Common pitfalls

- The sandwich proposition is not an equivalent form of Conjecture 13.4, only a necessary condition.
- If several \(I\) attain \(N(W)\) (for example \(I_2(6)\) and \(A_3\) in Example 5.3), each must be checked separately.
- The project report only treats the equal-parameter version. The same argument gives, for a general positive weight \(L\): if \(N_L(W)\) is a bound and \(L(w_I)=N_L(W)\), then the same length additivity holds, because the extra stay contributes \(L(t)\ge1\). This point is added on this page and does not appear in the project report.

## Sources

- Research repository report `reports/maximal-spherical-sandwich.md` (Q8: candidate statement, proof of necessity, the two qualifications, the boundary example \(\widetilde C_2\))
- Research repository report `reports/lusztig-strong-conjecture.md` §4 (the argument that the leading term of \(T_{w_I}\) is not cancelled)
- Main project `memory.md`, section “Current direction”
- Lusztig 2003 §13.4 (the candidate bound \(N_L(W)\)) and Proposition 13.8 (\(a(w_0)=L(w_0)\) for finite groups, the source of the lower bound)
