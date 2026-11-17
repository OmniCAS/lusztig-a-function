## Content

\(\mathcal A=\mathbb Z[v,v^{-1}]\) is the ring of Laurent polynomials with integer coefficients; its elements are finite sums \(f=\sum_{n\in\mathbb Z}a_nv^n\), \(a_n\in\mathbb Z\). For \(f\ne0\), the top \(v\)-degree (degree) is

\[
\deg f=\max\{n:a_n\ne0\},
\]

with the convention \(\deg0=-\infty\). Basic rules: \(\deg(fg)=\deg f+\deg g\) (\(\mathbb Z\) has no zero divisors, so the product of the leading coefficients is nonzero); \(\deg(f+g)\le\max(\deg f,\deg g)\), and when the degrees are equal, cancellation may make it strictly smaller.

Lusztig 2003 §5.1 writes \(\mathcal A_{\le n}=\bigoplus_{m\le n}\mathbb Zv^m\); in particular \(\mathcal A_{\le0}=\mathbb Z[v^{-1}]\). Hence

\[
\deg f\le N\iff v^{-N}f\in\mathbb Z[v^{-1}] .
\]

The ring involution \(\overline{f}(v)=f(v^{-1})\) is the coefficient part of the [[bar-involution]].

## Intuition

The boundedness problem only looks at the highest power of \(v\). “\(v^{-N}f\in\mathbb Z[v^{-1}]\)” is just a compact way of writing “\(\deg f\le N\)”.

## Examples

- \(\xi_s=v^{L(s)}-v^{-L(s)}\): \(\deg\xi_s=L(s)\), and \(\overline{\xi_s}=-\xi_s\).
- The product \(\xi_{s_1}\cdots\xi_{s_p}\) has degree \(\sum_iL(s_i)\le p\max_sL(s)\).
- Cancellation: \((v-v^{-1})+(-v+1)=1-v^{-1}\), and the degree drops from 1 to 0. Summation can lower the degree but never raise it.

## Role in the problem

- [[structure-constants-f]] \(f_{x,y,z}\in\mathcal A\); [[boundedness-property]]: \(N\) is a bound if and only if \(\deg f_{x,y,z}\le N\) for all \(x,y,z\) (Lusztig 2003 §13.2).
- [[deletion-expansion]]: each term \(\xi_I\) has degree \(\sum_nL(s_{i_n})\le pL_m\), and summation does not raise the degree, so it suffices to control the number \(p\) of deletions uniformly (Chen–Hu v10 §1.2). This argument only needs an upper bound and is not affected by cancellation.
- Conversely, to prove that some high-degree term **really occurs**, one has to rule out cancellation. LeanProver's proof of the necessity of sandwich uses the nonnegativity of the expansion coefficients as polynomials in \(\xi\) (project report `maximal-spherical-sandwich.md`).
- [[a-function]]: \(a(z)\) is the least integer such that \(h_{x,y,z}\in v^{a(z)}\mathbb Z[v^{-1}]\) for all \(x,y\).

## Sources

- Lusztig 2003 §3.1 (\(\mathcal A\) and \(v_s=v^{L(s)}\)), §5.1 (\(\mathcal A_{\le n}\)), §13.2.
- Chen–Hu v10 §1.1–1.2.
