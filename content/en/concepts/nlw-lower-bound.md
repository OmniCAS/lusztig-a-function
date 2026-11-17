## Statement

Let \((W,S,L)\) satisfy \(L(s)>0\), and let \(I\subseteq S\) with \(W_I\) finite. Then

\[
\deg f_{w_I,w_I,w_I}=L(w_I),
\]

and more generally \(\deg f_{w_I,w_I,z}=L(z)\) for all \(z\in W_I\). Hence every bound \(N\) satisfies \(N\ge L(w_I)\), and taking all spherical \(I\) gives

\[
N\ge N_L(W).
\]

If \((W,S,L)\) is bounded, [[a-function-vs-degree]] moreover gives \(\max_z a(z)\ge N_L(W)\). The formulation at the beginning of Chen–Hu §5 is: every upper bound of the \(a\)-function is \(\ge N(W)\).

## Intuition

Take a reduced expression \(s_1\cdots s_m\) of \(w_I\). Since \(w_I^{-1}=w_I\),
\[
T_{w_I}T_{w_I}=T_{w_I}T_{s_1}T_{s_2}\cdots T_{s_m}.
\]
Multiply on the right one letter at a time, using the [[deletion-expansion]]. Every \(s\in I\) is a right descent of \(w_I\), so at every step one may “stay” at \(w_I\), picking up the factor \(\xi_{s_j}=v^{L(s_j)}-v^{-L(s_j)}\). The path that stays at every step gives \(\prod_j\xi_{s_j}\cdot T_{w_I}\), of top degree \(\sum_jL(s_j)=L(w_I)\). Every other path stays at least once less, and has strictly lower degree; and the contribution of each path is a product of \(\xi\)'s with leading coefficient \(+1\), so nothing cancels. So this top-degree term survives. This is the content of [[longest-element-square]].

## Examples

**Rank 1.** \(T_s^2=T_e+\xi_sT_s\), \(\deg f_{s,s,s}=L(s)\).

**\(A_2\), equal parameters** (\(\xi=v-v^{-1}\), \(w_0=sts\)). Expanding \(T_{w_0}T_sT_tT_s\) step by step gives
\[
T_{w_0}^2=(\xi^3+\xi)\,T_{w_0}+\xi^2\,(T_{st}+T_{ts})+\xi\,(T_s+T_t)+T_e .
\]
The coefficient of \(T_{w_0}\) has degree \(3=N(A_2)\); \(\xi^3\) comes from the path that stays at every step; the other \(\xi\) comes from a path that stays only once: the first step goes from \(w_0\) to \(st\), the second stays at \(st\), and the third increases the length back to \(sts=w_0\).

**\(B_2\), \(L(s)=a\), \(L(t)=b\).** \(\deg f_{w_0,w_0,w_0}=2a+2b=N_L(B_2)\).

## Role in the problem

- It shows that [[lusztig-conjecture-13-4]], if true, is optimal: the smallest bound is exactly \(N_L(W)\). The conjecture is therefore equivalent to “the smallest bound \(=N_L(W)\)”.
- The proof of LeanProver's [[sandwich-necessary|sandwich necessary condition]] splices this top-degree path in \(T_{xw_I}T_{w_Iy}=T_xT_{w_I}^2T_y\) with one extra stay, which gives a coefficient of degree \(\ge L(w_I)+1\).
- Since \(N'_L(W)\) is a bound, it implies \(N'_L(W)\ge N_L(W)\).

## Common pitfalls

- This is a lower bound. That some \(f\) attains \(N_L(W)\) does not show that the other \(f\) do not exceed it; the latter is the conjecture.
- “Nothing cancels” relies on the structure constants of the standard basis being polynomials in the \(\xi_s\) with nonnegative integer coefficients. The KL structure constants have no such positivity for unequal parameters.
- \(w_I\) exists only when \(W_I\) is finite; for an \(I\) that is maximal under inclusion but does not attain the maximum, \(L(w_I)+1\) need not exceed \(N_L(W)\).

## Sources

- Lusztig 2003 (arXiv v2) Lemma 10.4(c), Lemma 13.3, Prop. 13.8.
- Li–Shi 2019 Lemma 2.1(2)–(3); Shi–Yang 2016 equations (3.5.2)–(3.5.3) and Lemma 3.6.
- Chen–Hu v10, beginning of §5.
- Project reports `lusztig-strong-conjecture.md` §4, `maximal-spherical-sandwich.md` “proof of necessity”.
