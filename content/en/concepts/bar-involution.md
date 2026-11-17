## Definition

On \(\mathcal{A}=\mathbb{Z}[v,v^{-1}]\) write \(\bar{\ }\) for the ring involution \(v^n\mapsto v^{-n}\). Lusztig Lemma 4.2: there is a unique ring homomorphism \(\bar{\ }:\mathcal{H}\to\mathcal{H}\) that is semilinear with respect to \(\bar{\ }\) on \(\mathcal{A}\), i.e.

\[
\overline{\textstyle\sum_w a_wT_w}=\sum_w\bar a_w\,\overline{T_w},
\]

and satisfies \(\overline{T_s}=T_s^{-1}\) (\(s\in S\)). It is an involution, and \(\overline{T_w}=T_{w^{-1}}^{-1}\). This is the **bar involution** of the [[hecke-algebra]].

Writing \(\overline{T_w}=\sum_y\overline{r_{y,w}}\,T_y\) (with the conjugation on the coefficients, see [[r-polynomials]]), one has \(r_{w,w}=1\), and \(r_{y,w}\ne0\) only if \(y\le w\) ([[bruhat-order]], Lusztig 4.3, 4.7).

## Intuition

Why it is well defined: under “\(T_s\mapsto T_s^{-1}\), \(v\mapsto v^{-1}\)” the quadratic relation \((T_s-v_s)(T_s+v_s^{-1})=0\) (\(v_s=v^{L(s)}\)) becomes \((T_s^{-1}-v_s^{-1})(T_s^{-1}+v_s)=0\), which still holds; the braid relations are preserved as well.

The bar involution is a “self-duality” of \(\mathcal{H}\). The standard basis \(T_w\) is not bar-invariant: \(\overline{T_s}=T_s-\xi_s\) has an extra term. The KL basis is exactly the basis that strikes the unique balance between the two requirements “bar-invariant” and “as close as possible to \(T_w\)” ([[kl-basis]]).

Note that \(\overline{\xi_s}=v^{-L(s)}-v^{L(s)}=-\xi_s\), so the structure constants \(f_{x,y,z}\) of the standard basis are in general not bar-invariant, whereas the KL structure constants \(h_{x,y,z}\) are bar-invariant ([[kl-structure-constants]]).

## Examples

- \(\overline{T_s}=T_s^{-1}=T_s-\xi_s=T_s-v^{L(s)}+v^{-L(s)}\). Check that it is an involution: \(\overline{T_s-\xi_s}=T_s-\xi_s-\overline{\xi_s}=T_s\).
- \(c_s=T_s+v^{-L(s)}\) is bar-invariant: \(\overline{c_s}=T_s-v^{L(s)}+v^{-L(s)}+v^{L(s)}=c_s\).
- In any rank 2, \(\overline{T_{st}}=\overline{T_s}\,\overline{T_t}=(T_s-\xi_s)(T_t-\xi_t)=T_{st}-\xi_tT_s-\xi_sT_t+\xi_s\xi_t\), which contains only terms with \(y\le st\), in agreement with the triangularity of \(r_{y,w}\).

## Role in the problem

It is the indispensable tool for defining the KL basis, and through it the KL structure constants, the \(a\)-function and the cells ([[a-function]], [[cells]]). Chen–Hu's proof itself works only in the standard basis and does not use the bar involution; the bar involution enters in the step “a bound for the standard basis implies that the \(a\)-function is bounded” ([[a-function-vs-degree]]).

## Common pitfalls

- The bar map is a **ring homomorphism**, not an \(\mathcal{A}\)-linear map: it also replaces \(v\) by \(v^{-1}\) in the coefficients.
- \(\overline{T_w}=T_{w^{-1}}^{-1}\), not \(T_w^{-1}\); but \(T_{w^{-1}}^{-1}=T_{s_1}^{-1}\cdots T_{s_q}^{-1}\) (\(w=s_1\cdots s_q\)), so one simply inverts letter by letter.
- It is different from the anti-automorphism \(T_w\mapsto T_{w^{-1}}\); the two commute (Lusztig 4.9).

## Sources

- Lusztig 2003, §4.1, Lemma 4.2, §4.3, §4.7, §4.9.
- Kazhdan–Lusztig, Invent. Math. 53 (1979) (the involution in the \(q\)-notation).
