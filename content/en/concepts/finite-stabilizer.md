## Statement

(Chen–Hu Lemma 2.3) Let \(f\in U\). Then

\[
\operatorname{Stab}_W(f)\ \text{is finite}\iff f\in U^\circ .
\]

(Corollary 2.4) For every \(H\in\mathfrak{P}\), \(H\cap U^\circ\ne\varnothing\).

Proof of the corollary: write \(H=wH_{\alpha_s}\). The face \(wC_{\{s\}}\) lies in \(H\); take a point \(f\) of it. Its stabilizer is \(wW_{\{s\}}w^{-1}=\{e,wsw^{-1}\}\), which is finite, so \(f\in U^\circ\).

## Intuition

Every point of \(U\) lies on some face \(wC_I\) of some closed chamber, and its stabilizer is the conjugate parabolic subgroup \(wW_Iw^{-1}\) ([[chambers-tits-cone]]). So the lemma is equivalent to:

\[
f\in wC_I\ \text{lies in}\ U^\circ\iff W_I\ \text{is finite},
\]

i.e. \(I\) is a [[spherical-subset|spherical subset]]. Intuitively, if a point is surrounded by only finitely many chambers, it is an interior point of \(U\); if infinitely many chambers converge to it (infinite stabilizer), it lies on the boundary of \(U\). In particular, points inside a chamber have trivial stabilizer, so every chamber lies in \(U^\circ\).

## Examples

**Ã₁**: \(U=\{a+b>0\}\cup\{0\}\). The stabilizer of the origin is the whole of \(W\) (infinite), and the origin is not in \(U^\circ=\{a+b>0\}\). The root hyperplane \(H_{\alpha_s+k\delta}\) is the point \(a=-k\) on the affine line \(a+b=1\); its stabilizer is the two-element group \(\{e,\sigma_{\alpha_s+k\delta}\}\), and it does lie in \(U^\circ\) — which verifies Corollary 2.4.

**A₂**: \(U=V^*\); the stabilizer of the origin is \(W\) itself, which is finite, and the origin lies in \(U^\circ=V^*\).

**General finite type**: \(U=V^*\), and every point has a finite stabilizer.

## Role in the problem

- It is one half of the proof of the [[dihedral-criterion]] (Lemma 2.5): if \(P\cap Q\cap U^\circ\) contains a point \(f\), then \(\sigma_P,\sigma_Q\) both fix \(f\), and the group they generate is contained in the finite group \(\operatorname{Stab}_W(f)\).
- Corollary 2.4 guarantees that a single hyperplane is always an “intersecting set” (Remark 2.9(1)), i.e. \(N'(W)\ge1\), so the definition of intersecting sets is not vacuous.
- It also explains why intersections are required to lie in \(U^\circ\) and not in all of \(V^*\): in \(V^*\) any two hyperplanes through the origin meet at the origin, which carries no information.

## Common pitfalls

The lemma only makes assertions about \(f\in U\); points of \(V^*\setminus U\) are outside its scope.

## Sources

- Chen–Hu, arXiv:2503.06432v10, Lemma 2.3 (citing Proposition 2.2.5 of Krammer's thesis), Corollary 2.4 and its proof, Remark 2.9(1).
- The remark in Chen–Hu v10 §2.1 that the stabilizer of the face \(C_I\) is \(W_I\).
