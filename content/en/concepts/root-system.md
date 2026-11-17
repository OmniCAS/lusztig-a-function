## Definition

In the [[geometric-representation]] \(V\), the **root system** is the set of all images of the simple roots under the action of \(W\):

\[
\Phi=\{w\alpha_s : w\in W,\ s\in S\}.
\]

Classical theorem: every root is either a nonnegative or a nonpositive combination of the simple roots. Write

\[
\Phi^+=\Phi\cap\sum_{s\in S}\mathbb{R}_{\ge0}\,\alpha_s,\qquad \Phi^-=-\Phi^+,\qquad \Phi=\Phi^+\sqcup\Phi^- .
\]

Since \(W\) preserves \(B\), every root satisfies \(B(\alpha,\alpha)=1\). For \(\alpha=w\alpha_s\in\Phi^+\), let \(\sigma_\alpha=wsw^{-1}\); then

\[
\sigma_\alpha(v)=v-2B(v,\alpha)\,\alpha ,
\]

so \(\sigma_\alpha\) does not depend on the choice of \(w,s\). The map \(\alpha\mapsto\sigma_\alpha\) is a bijection from \(\Phi^+\) onto the set of [[reflections]] \(T=\bigcup_w wSw^{-1}\).

## Intuition

Roots are “normal vectors of mirrors”. Each mirror (reflection) has two unit normal vectors \(\pm\alpha\), and the “positive root” is the side chosen by convention. The dichotomy between positive and negative is the switch of the whole theory: which positive roots an element \(w\) turns into negative roots records precisely the length and the descent directions of \(w\) (see [[inversion-set]], [[descent-root-criterion]]).

In general the root system is **not** the set of all vectors of the lattice with \(B(\alpha,\alpha)=1\), nor is it closed under addition; it is just the union of the \(W\)-orbits of the simple roots.

## Examples

**A₂**: \(\Phi^+=\{\alpha_s,\ \alpha_t,\ \alpha_s+\alpha_t\}\), corresponding to the reflections \(s,\ t,\ sts\). For example \(s(\alpha_t)=\alpha_s+\alpha_t\), so \(\sigma_{\alpha_s+\alpha_t}=sts\). The number of positive roots is \(3=\ell(w_0)\).

**Ã₁**: let \(\delta=\alpha_s+\alpha_t\) (both \(s,t\) fix it). The positive roots are

\[
\Phi^+=\{\alpha_s+k\delta,\ \alpha_t+k\delta : k\ge0\},
\]

for example \(s\alpha_t=\alpha_s+\delta\), \(t\alpha_s=\alpha_t+\delta\), \(st\alpha_s=\alpha_s+2\delta\). There are infinitely many positive roots, corresponding to infinitely many reflections. Note that \(\delta\) itself is **not** a root, because \(B(\delta,\delta)=0\ne1\).

**I₂(m)**: \(B\) is positive definite, and the positive roots are \(m\) unit vectors in the plane, with angle \(\pi/m\) between adjacent ones.

## Role in the problem

The root system is the basic vocabulary of the geometric part of Chen–Hu: positive roots \(\leftrightarrow\) reflections \(\leftrightarrow\) root hyperplanes \(\mathfrak{P}\) ([[root-hyperplanes]]) are in one-to-one correspondence; the “colours” of an intersecting set are the values of \(B\) between positive roots ([[finite-cosine-set]]); Lemma 2.2(3) uses the signs of roots to decide length decreases in Hecke multiplication. Appendix B works directly within the set of positive roots.

## Common pitfalls

- \(\Phi^+\) is in one-to-one correspondence with the reflections, but \(\Phi\) corresponds to the reflections two-to-one (\(\pm\alpha\) give the same reflection).
- For finite type \(|\Phi^+|=\ell(w_0)\); for infinite type \(\Phi^+\) is infinite, but each \(w\) flips only finitely many positive roots.

## Sources

- Chen–Hu, arXiv:2503.06432v10, §2.1 (root system, positive and negative roots, the formula for \(\sigma_\alpha\)).
- Humphreys 1990, §5.4 (positivity and negativity of roots), §5.7 (roots and reflections).
- Björner–Brenti, *Combinatorics of Coxeter Groups* (2005), §4.2.
