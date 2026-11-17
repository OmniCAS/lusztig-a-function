## Definition

Let \((W,S,L)\) be a weighted Coxeter system, with notation as in [[hecke-algebra]]: \(\xi_s=v^{L(s)}-v^{-L(s)}\), \(T_s^{-1}=T_s-\xi_s\). The [[bar-involution]] sends \(T_w\) to \(\overline{T_w}=T_{w^{-1}}^{-1}\). Lusztig 2003 §4.3 writes it in the standard basis as

\[
\overline{T_w}=\sum_{y\in W}\overline{r_{y,w}}\,T_y,\qquad r_{y,w}\in\mathcal A=\mathbb Z[v,v^{-1}],
\]

and the \(r_{y,w}\) are called **R-polynomials**. Note that the bar is written on the coefficients, so \(r_{1,s}=\xi_s\), whereas the coefficient of \(T_1\) in \(\overline{T_s}\) is \(-\xi_s\).

Properties (Lusztig 2003 Lemma 4.4–Proposition 4.7, §4.9):

1. \(r_{w,w}=1\); \(r_{y,w}\ne0\) only if \(y\le w\) ([[bruhat-order]]).
2. **Recursion**: if \(sw<w\), then
\[
r_{y,w}=\begin{cases}r_{sy,sw}, & sy<y,\\ r_{sy,sw}+\xi_s\,r_{y,sw}, & sy>y.\end{cases}
\]
Derivation: \(\overline{T_w}=T_s^{-1}\,\overline{T_{sw}}=(T_s-\xi_s)\sum_y\overline{r_{y,sw}}\,T_y\); use \(T_sT_y=T_{sy}\) (\(sy>y\)) or \(T_{sy}+\xi_sT_y\) (\(sy<y\)), compare coefficients, and then apply the bar (\(\overline{\xi_s}=-\xi_s\)). The right-handed version is analogous: if \(ws<w\), replace \(sy,sw\) in the formula by \(ys,ws\).
3. \(\overline{r_{y,w}}=(-1)^{\ell(y)+\ell(w)}r_{y,w}\); \(\sum_y\overline{r_{x,y}}\,r_{y,z}=\delta_{x,z}\) (the bar map is an involution); \(r_{y^{-1},w^{-1}}=r_{y,w}\).
4. If all \(L(s)>0\) and \(y\le w\), then \(r_{y,w}=v^{L(w)-L(y)}+(\text{lower-order terms})\).

By induction along the recursion, \(r_{y,w}\) is a polynomial in the \(\xi_s\) with nonnegative integer coefficients.

## Intuition

Substituting a reduced word of \(w\), \(\overline{T_w}=(T_{s_1}-\xi_{s_1})\cdots(T_{s_q}-\xi_{s_q})\). In the expansion, each factor either keeps its letter \(s_i\) or is replaced by \(-\xi_{s_i}\), i.e. the letter is deleted. So only subwords of \(w\) occur, and after simplification with the quadratic relation everything still lies in \([e,w]\). This is why \(r_{y,w}\) is nonzero only for \(y\le w\). The R-polynomials record how far the bar map moves \(T_w\) away from itself; what the [[kl-basis]] does is to compensate for this deviation with lower terms.

## Examples

**Rank 1**: \(\overline{T_s}=T_s-\xi_s\), so \(r_{s,s}=1\) and \(r_{1,s}=\xi_s=v^{L(s)}-v^{-L(s)}\) (Lusztig 5.5).

**A₂**, equal parameters, \(\xi=v-v^{-1}\). Rows are \(y\), columns are \(w\), and empty cells are 0 (obtained by a LeanProver script that expands \(\overline{T_w}\) directly):

| \(y\backslash w\) | \(e\) | \(s\) | \(t\) | \(st\) | \(ts\) | \(sts\) |
|---|---|---|---|---|---|---|
| \(e\) | \(1\) | \(\xi\) | \(\xi\) | \(\xi^2\) | \(\xi^2\) | \(\xi^3+\xi\) |
| \(s\) | | \(1\) | \(0\) | \(\xi\) | \(\xi\) | \(\xi^2\) |
| \(t\) | | | \(1\) | \(\xi\) | \(\xi\) | \(\xi^2\) |
| \(st\) | | | | \(1\) | \(0\) | \(\xi\) |
| \(ts\) | | | | | \(1\) | \(\xi\) |
| \(sts\) | | | | | | \(1\) |

Checking the only non-monomial entry with the recursion: take \(s\) (\(s\cdot sts=ts<sts\)); for \(y=e\) we have \(sy>y\), so
\[
r_{e,sts}=r_{s,ts}+\xi\,r_{e,ts}=\xi+\xi^3=v^3-2v+2v^{-1}-v^{-3}.
\]

**Classical notation** (equal parameters). Kazhdan–Lusztig 1979 take \(q=v^2\), \(\tilde T_w=v^{\ell(w)}T_w\), \(\varepsilon_y=(-1)^{\ell(y)}\), and define \(R_{y,w}\in\mathbb Z[q]\) by \(\tilde T_{w^{-1}}^{-1}=\varepsilon_wq^{-\ell(w)}\sum_y\varepsilon_yR_{y,w}(q)\tilde T_y\). Substituting gives (derived on this page; checked term by term by a script in A₂, \(I_2(m)\) and \(S_4\))
\[
r_{y,w}=v^{\ell(y)-\ell(w)}R_{y,w}(v^2),
\]
which has the same form as \(p_{y,w}=v^{\ell(y)-\ell(w)}P_{y,w}(v^2)\). For example, \(R_{e,s}=q-1\) and \(R_{e,sts}=(q-1)(q^2-q+1)\).

## Role in the problem

The R-polynomials are the central input of the existence proof of the KL basis. Lusztig's Theorem 5.2 proceeds by induction on \(\ell(w)-\ell(x)\) and constructs \(u_x\in v^{-1}\mathbb Z[v^{-1}]\) such that

\[
\overline{u_x}-u_x=a_x:=\sum_{x<y\le w}r_{x,y}\,u_y .
\]

By property 3 and the induction hypothesis, \(\overline{a_x}=-a_x\), so it suffices to take \(u_x=-(\text{the negative-degree part of }a_x)\), and then to set \(c_w=\sum_yu_yT_y\). Example: for \(w=s\), \(a_1=\xi_s\), which gives \(u_1=v^{-L(s)}\), i.e. \(c_s=T_s+v^{-L(s)}\). In A₂, for \(w=st\) and \(x=e\), \(a_e=2\xi v^{-1}+\xi^2=v^2-v^{-2}\), which gives \(u_e=v^{-2}\), in agreement with \(c_{st}\) on the KL basis page.

Likewise, the lowest term \(v^{-L(w)+L(y)}\) of \(p_{y,w}\) (and hence the fact that the support of \(c_w\) is exactly \([e,w]\)) is deduced from property 4 (Lusztig Proposition 5.4). The KL basis then defines the [[kl-structure-constants]], the [[a-function]] and the cells, so all objects on the KL-basis side start from the R-polynomials. Chen–Hu's proof works only in the standard basis and does not compute \(r_{y,w}\).

## Common pitfalls

- Where the bar goes: if one writes \(\overline{T_w}=\sum_y r'_{y,w}T_y\), then \(r'_{y,w}=\overline{r_{y,w}}=(-1)^{\ell(w)-\ell(y)}r_{y,w}\), and the signs differ. Check the convention before quoting the recursion.
- R-polynomials are not KL polynomials: the leading term of \(r_{y,w}\) has positive degree, \(v^{L(w)-L(y)}\), whereas \(p_{y,w}\in v^{-1}\mathbb Z[v^{-1}]\). In A₂ all \(P_{y,w}=1\), but \(r_{e,sts}\) is not trivial.
- The classical \(R_{y,w}(q)\) on this page is defined only for equal parameters; for unequal parameters use Lusztig's \(r_{y,w}\), e.g. \(r_{1,s}=v^{L(s)}-v^{-L(s)}\).

## Sources

- Lusztig 2003, §4.3, Lemma 4.4 (recursion), Lemma 4.5, Lemma 4.6, Proposition 4.7, §4.9(a), the proof of Theorem 5.2, §5.3, Proposition 5.4, §5.5.
- Kazhdan–Lusztig, Invent. Math. 53 (1979) §2 (the classical \(R_{y,w}(q)\)).
- Björner–Brenti 2005, Chapter 5 (the recursion for R-polynomials in §5.1).
- LeanProver script `scripts/verify_kl_examples.py` (the A₂ table, the recursion, the symmetries, and the conversion to the classical \(R_{y,w}\)).
