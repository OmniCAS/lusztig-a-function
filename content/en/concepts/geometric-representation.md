## Definition

Let \((W,S)\) be a [[coxeter-system]] and \(m_{st}\) the order of \(st\). Let \(V\) be the real vector space with basis \(\Delta=\{\alpha_s : s\in S\}\), and define on \(V\) the symmetric bilinear form ([[bilinear-form]])

\[
B(\alpha_s,\alpha_t)=\begin{cases}-\cos\dfrac{\pi}{m_{st}}, & m_{st}<\infty,\\[4pt] -1, & m_{st}=\infty.\end{cases}
\]

In particular \(B(\alpha_s,\alpha_s)=-\cos\pi=1\). Each \(s\in S\) acts as the [[linear-reflection]] with respect to \(B\)

\[
s(v)=v-2B(\alpha_s,v)\,\alpha_s,\qquad v\in V .
\]

Classical fact: these linear maps satisfy the Coxeter relations, and therefore give a group homomorphism \(\sigma:W\to GL(V)\), called the **geometric representation** of \(W\). It preserves \(B\) and is **faithful**. Chen–Hu abbreviate \(\sigma(w)v\) to \(wv\).

## Intuition

The geometric representation realizes the abstract relations \((st)^{m_{st}}=e\) among the generators as genuine “mirror reflections”. On the plane \(\operatorname{span}\{\alpha_s,\alpha_t\}\):

- if \(m_{st}<\infty\), \(B\) restricted to this plane is positive definite, the angle between \(\alpha_s,\alpha_t\) is \(\pi-\pi/m_{st}\), and so \(st\) is the rotation by \(2\pi/m_{st}\), of order exactly \(m_{st}\);
- if \(m_{st}=\infty\), \(B\) restricted to the plane is positive semidefinite and degenerate, \(\alpha_s+\alpha_t\) lies in the radical, and \(st\) acts like a “translation”, of infinite order.

Note that \(B\) is in general **not** an inner product: it is degenerate in affine type and indefinite in hyperbolic type. Precisely for this reason, chambers and the Tits cone have to be discussed in the dual space \(V^*\) (see [[root-hyperplanes]]).

## Examples

**A₂** (\(m_{st}=3\)): \(B(\alpha_s,\alpha_t)=-\tfrac12\), so

\[
s(\alpha_t)=\alpha_t+\alpha_s,\qquad t(\alpha_s)=\alpha_s+\alpha_t,\qquad s(\alpha_s)=-\alpha_s .
\]

**The infinite dihedral group Ã₁** (\(m_{st}=\infty\)): \(B(\alpha_s,\alpha_t)=-1\). Let \(\delta=\alpha_s+\alpha_t\); then \(B(\alpha_s,\delta)=B(\alpha_t,\delta)=0\), so \(s,t\) both fix \(\delta\). A direct computation gives

\[
t(\alpha_s)=\alpha_s+2\alpha_t,\qquad (st)(\alpha_s)=3\alpha_s+2\alpha_t=\alpha_s+2\delta,
\]

and by induction \((st)^n\alpha_s=\alpha_s+2n\delta\); hence \(st\) has infinite order, consistent with \(m_{st}=\infty\).

**I₂(m)**: \(B(\alpha_s,\alpha_t)=-\cos(\pi/m)\), \(B\) is positive definite, and \(W\) is the dihedral group of order \(2m\) of the plane ([[dihedral-coxeter-i2m]]).

## Role in the problem

All the geometric arguments of Chen–Hu take place in this representation: roots, root hyperplanes and the Tits cone are all defined by it; whether two hyperplanes “intersect in \(U^\circ\)” is decided by the values of \(B\) ([[dihedral-criterion]]). The Ramsey–Gram argument ([[ramsey-gram]]) uses \(\dim V=|S|=r\) at the end: \(r+2\) roots with equal pairwise inner products have a Gram matrix of rank at least \(r+1\), which exceeds \(\dim V\), a contradiction.

## Common pitfalls

- In the literature, some authors also take other values \(B(\alpha_s,\alpha_t)\le -1\) when \(m_{st}=\infty\); Chen–Hu always take \(-1\), and this site follows that convention throughout.
- “Reflection” means reflection relative to \(B\), not Euclidean reflection; when \(B\) is indefinite there is no Euclidean geometry available.

## Sources

- Chen–Hu, arXiv:2503.06432v10, §2.1, equation (2.1) and the paragraph after it (faithfulness and invariance of \(B\)).
- Humphreys, *Reflection Groups and Coxeter Groups* (1990), §5.3 (definition), §5.4 (faithfulness).
- Project report `definitions-and-theorems.md`, Definition 10.
