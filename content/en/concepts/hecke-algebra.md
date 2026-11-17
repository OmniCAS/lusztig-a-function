## Definition

Let \((W,S,L)\) be a Coxeter group with a [[weight-function]], \(\mathcal{A}=\mathbb{Z}[v,v^{-1}]\) ([[laurent-polynomial]]), and for \(s\in S\) write

\[
\xi_s=v^{L(s)}-v^{-L(s)} .
\]

The **Iwahori–Hecke algebra** \(\mathcal{H}=\mathcal{H}(W,S,L)\) is the unital \(\mathcal{A}\)-algebra defined by generators \(T_s\) (\(s\in S\)) and the following relations (Lusztig §3.2):

1. the quadratic relation \((T_s-v^{L(s)})(T_s+v^{-L(s)})=0\), i.e. \(T_s^2=\xi_sT_s+1\);
2. the braid relations \(T_sT_tT_s\cdots=T_tT_sT_t\cdots\) (with \(m_{st}\) factors on each side), for \(m_{st}<\infty\).

For a reduced expression \(w=s_1\cdots s_q\) set \(T_w=T_{s_1}\cdots T_{s_q}\); by the braid relations and the [[matsumoto-theorem]] this does not depend on the reduced expression, and \(T_e=1\). Lusztig Proposition 3.3: \(\{T_w : w\in W\}\) is an \(\mathcal{A}\)-basis of \(\mathcal{H}\).

Chen–Hu §1.1 use an equivalent formulation: \(\mathcal{H}\) is the free \(\mathcal{A}\)-module with basis \(\{T_w\}\), and the rules

\[
T_wT_{w'}=T_{ww'}\ \ (\ell(ww')=\ell(w)+\ell(w')),\qquad T_s^2=\xi_sT_s+T_e
\]

determine the multiplication.

## Intuition

\(\mathcal{H}\) is a “deformation” of the group algebra \(\mathbb{Z}[W]\): setting \(v=1\) gives \(\xi_s=0\) and \(T_s^2=1\), and we are back in the group algebra. The deformation changes only one thing: \(T_s\) is no longer an involution, and \(T_s^2\) acquires the extra term \(\xi_sT_s\). When lengths add, the multiplication is the same as in the group; only when the length “decreases” does an extra term with \(\xi_s\) appear — and this is the only source of positive degrees in the structure constants ([[hecke-multiplication-rule]]).

By the quadratic relation, \(T_s\) is invertible: \(T_s^{-1}=T_s-\xi_s\), and hence every \(T_w\) is invertible.

**Relation to the classical notation** (equal parameters): setting \(q=v^2\) and \(\tilde T_w=v^{\ell(w)}T_w\), one has \((\tilde T_s-q)(\tilde T_s+1)=0\), which is the notation of Kazhdan–Lusztig 1979. Then a “degree in \(v\)” is twice the corresponding “degree in \(q\)”; this conversion has to be kept in mind when reading the literature.

## Examples

**Rank 1**: \(\mathcal{H}=\mathcal{A}\oplus\mathcal{A}T_s\), \(T_s^2=1+\xi_sT_s\).

**A₂** (equal parameters, \(\xi=v-v^{-1}\)): the basis is \(T_e,T_s,T_t,T_{st},T_{ts},T_{sts}\), with the braid relation \(T_sT_tT_s=T_tT_sT_t\). For example,

\[
T_{st}T_s=T_{sts},\qquad T_{st}T_t=T_sT_t^2=T_s(\xi T_t+1)=\xi T_{st}+T_s .
\]

**Ã₁**: there is no braid relation; the basis consists of the alternating words \(T_e,T_s,T_t,T_{st},T_{ts},\dots\), and the two parameters \(\xi_s,\xi_t\) may differ.

## Role in the problem

The object studied by the boundedness problem is precisely the multiplication of the standard basis of \(\mathcal{H}\): \(T_xT_y=\sum_z f_{x,y,z}T_z\) ([[structure-constants-f]]). A key feature of the multiplication rule is **positivity**: each right multiplication by \(T_s\) gives either just \(T_{ws}\) or \(T_{ws}+\xi_sT_w\), and no minus sign ever appears. Hence, if the \(\xi_s\) are regarded as formal variables, all \(f_{x,y,z}\) are polynomials in the \(\xi_s\) with nonnegative integer coefficients, and the top-degree terms do not cancel ([[deletion-expansion]]). The KL basis and the \(a\)-function are also defined in \(\mathcal{H}\) ([[kl-basis]]).

## Common pitfalls

- The normalizations are not uniform: Lusztig and Chen–Hu use \(v\) and \(T_s^2=\xi_sT_s+1\); other references may use \(q\) and \((T_s-q)(T_s+1)=0\). Degree bounds have to be converted accordingly.
- \(T_w\) is defined as a product only for **reduced** expressions; a \(T\)-product along a non-reduced word has to be expanded using the quadratic relation.

## Sources

- Lusztig 2003, §3.1–3.3 (definition and basis theorem), §3.5 (\(T_s^{-1}\)).
- Chen–Hu, arXiv:2503.06432v10, §1.1.
- Kazhdan–Lusztig, Invent. Math. 53 (1979) (the \(q\)-notation).
- Project report `definitions-and-theorems.md` Definition 4.
