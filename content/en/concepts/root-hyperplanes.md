## Definition

Let \(V^*\) be the dual space of the [[geometric-representation]] \(V\), and \(\langle-,-\rangle:V^*\times V\to\mathbb{R}\) the natural pairing. The contragredient action of \(W\) on \(V^*\) is characterized by \(\langle wf,wv\rangle=\langle f,v\rangle\). For each root \(\alpha\in\Phi\), let

\[
H_\alpha=\{f\in V^* : \langle f,\alpha\rangle=0\}.
\]

Then \(H_\alpha=H_\beta\iff\alpha=\pm\beta\), and \(wH_\alpha=H_{w\alpha}\). The set of all **root hyperplanes** is written

\[
\mathfrak{P}=\{H_\alpha : \alpha\in\Phi^+\}.
\]

For \(H\in\mathfrak{P}\), write \(\alpha_H\) for the corresponding positive root and \(\sigma_H=\sigma_{\alpha_H}\) for the corresponding reflection; \(\sigma_H\) fixes \(H\) pointwise. If \(\langle f,\alpha_H\rangle\langle g,\alpha_H\rangle<0\), \(H\) is said to **separate** \(f\) and \(g\).

## Intuition

\(\Phi^+\), the set of reflections \(T\) and \(\mathfrak{P}\) are in one-to-one correspondence: a mirror, its reflection and its positive normal vector are three ways of writing the same object. On \(V^*\), \(\sigma_\alpha\) acts by

\[
\sigma_\alpha f=f-2\langle f,\alpha\rangle\,B(\alpha,-),
\]

which fixes \(H_\alpha\) and turns \(B(\alpha,-)\in V^*\) into its negative, so it is indeed the reflection in \(H_\alpha\).

Why go to \(V^*\)? Because \(B\) may be degenerate (affine type), and then \(V\) cannot be identified with \(V^*\); even when \(B\) is nondegenerate but indefinite (hyperbolic type), there is no Euclidean structure to use; and chambers are defined by “taking positive values on all simple roots”, which makes them objects of \(V^*\) by nature ([[chambers-tits-cone]]). The relative positions of these hyperplanes in \(V^*\) are described in the language of [[convex-cone]].

## Examples

Take the dual basis \(\omega_s,\omega_t\) of \(V^*\) (\(\langle\omega_s,\alpha_t\rangle=\delta_{st}\)), and write \(f=a\,\omega_s+b\,\omega_t\).

**A₂**: the three lines \(H_{\alpha_s}:a=0\), \(H_{\alpha_t}:b=0\), \(H_{\alpha_s+\alpha_t}:a+b=0\) pass through the origin and divide the plane into 6 chambers.

**Ã₁** (\(\delta=\alpha_s+\alpha_t\)): \(H_{\alpha_s+k\delta}\) is \((k+1)a+kb=0\), and \(H_{\alpha_t+k\delta}\) is \(ka+(k+1)b=0\). Restricting to the affine line \(a+b=1\) and using the coordinate \(a\):

\[
H_{\alpha_s+k\delta}\leftrightarrow a=-k,\qquad H_{\alpha_t+k\delta}\leftrightarrow a=1+k\qquad(k\ge0),
\]

which are exactly all the integer points. This is the familiar picture of the infinite dihedral group as “the affine reflection group of a line”: \(s\) is the reflection in \(a=0\), and \(t\) the reflection in \(a=1\).

## Role in the problem

\(\mathfrak{P}\) is the ambient set of the intersecting sets of Chen–Hu: an [[intersecting-set]] is a subset of \(\mathfrak{P}\). In the deletion expansion, the \(n\)-th deletion corresponds to the wall \(H_n\in\mathfrak{P}\) crossed by the gallery ([[chamber-path]]), and the repair construction moves walls with the reflections \(\sigma_n=\sigma_{H_n}\). The word “separate” runs through all the lemmas of §2.2–§3.

## Common pitfalls

\(H_\alpha\) lies in \(V^*\); it is not the \(B\)-orthogonal complement of \(\alpha\) in \(V\). The two can be identified only when \(B\) is nondegenerate.

## Sources

- Chen–Hu, arXiv:2503.06432v10, §2.1 (definitions of \(V^*\), \(H_\alpha\), \(\mathfrak{P}\), \(\alpha_H\), \(\sigma_H\) and “separate”).
- Humphreys 1990, §5.13 (the contragredient representation).
- Project report `definitions-and-theorems.md`, Definition 11.
