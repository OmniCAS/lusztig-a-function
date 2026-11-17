## Definition

**Definition 2.8** (Chen–Hu v10). A subset \(\mathfrak{Q}\subseteq\mathfrak{P}\) is called an **intersecting set** if \(\mathfrak{Q}\) [[pairwise-intersection|intersects pairwise]] with itself, that is,

\[
H_1\mathbin{\overset{\circ}{\cap}}H_2\neq\varnothing\qquad\text{for all } H_1,H_2\in\mathfrak{Q}.
\]

In particular, \(\varnothing\) is an intersecting set.

By Lemma 2.5, for two distinct walls of \(\mathfrak{Q}\) the condition is equivalent to \(|B(\alpha_P,\alpha_Q)|<1\). So \(\mathfrak{Q}\) is an intersecting set if and only if its set of positive roots \(\{\alpha_P:P\in\mathfrak{Q}\}\) is a [[two-spherical-set|2-spherical set]] (the terminology of Appendix B).

**Remark 2.9.**

1. A single wall \(\{H\}\) is an intersecting set, because \(H\cap U^\circ\neq\varnothing\) (Corollary 2.4). The definition allows \(H_1=H_2\), which is why this item is needed.
2. If \(\mathfrak{Q}\) is an intersecting set, then so is \(w(\mathfrak{Q})=\{wP:P\in\mathfrak{Q}\}\) for every \(w\in W\), because \(U^\circ\) is invariant under the action of \(W\).

## Intuition

An intersecting set is a family of walls “whose pairwise intersections are visible inside the Tits cone”; equivalently, a family of reflections any two of which generate a finite dihedral group.

It is only a **pairwise** condition: the intersection points of different pairs of walls may lie in different places, and the whole family is not required to have a common point in \(U^\circ\). Requiring a common point would be much stronger. Directly from the facts in §2.1 of the paper: if the walls of \(\mathfrak{Q}\) have a common point \(f\) in \(U^\circ\), then \(f\) lies in some \(wC_I\), whose stabilizer \(wW_Iw^{-1}\) is finite (Lemma 2.3). Every \(\sigma_P\) (\(P\in\mathfrak{Q}\)) is a reflection in this finite group, so

\[
|\mathfrak{Q}|\le |\Phi_I^+|=\ell(w_I)\le N(W).
\]

Hence, once an intersecting set has more than \(N(W)\) walls, it necessarily has no common point. [[example-5-3]] is exactly this situation.

## Examples

**Finite \(W\).** \(U^\circ=V^*\), and the whole of \(\mathfrak{P}\) is an intersecting set, of size \(|\Phi^+|=\ell(w_0)\). For example, the three walls \(H_{\alpha_s},H_{\alpha_t},H_{\alpha_s+\alpha_t}\) of \(A_2\) all pass through the origin.

**Arbitrary \(W\) and a spherical subset \(I\).** The \(\ell(w_I)\) walls of \(W_I\) all contain the face \(C_I\). The stabilizer of a point of \(C_I\) is the finite group \(W_I\), so these points lie in \(U^\circ\). Hence these walls form an intersecting set with a common point. This is the fact used in Example 5.3.

**Affine \(\widetilde A_2\).** The walls \(H_{\alpha_r},H_{\alpha_s},H_{\alpha_t}\) containing the three sides of the fundamental alcove are pairwise non-parallel and form an intersecting set of size 3. But the three reflections generate the whole infinite group, so by Lemma 2.3 they have no common point in \(U^\circ\). Remark 5.1 of the paper also uses this example. By §5.2, the walls of an intersecting set in \(\widetilde A_2\) have pairwise distinct directions, and there are only three directions, so a maximal intersecting set has size 3.

**Infinite dihedral.** No two distinct walls intersect, and a maximal intersecting set consists of a single wall.

## Role in the problem

Intersecting sets are the central objects of the Chen–Hu proof:

- [[chen-hu-thm-1-4]] turns every admissible deletion sequence of length \(p\) into an intersecting set of size \(p\);
- [[chen-hu-thm-1-5]] proves that the sizes of intersecting sets are uniformly bounded;
- together they define [[intersecting-invariant|N'(W)]] and give the main theorem.

The definition of an intersecting set does not depend on the weight function \(L\).

## Common pitfalls

- **Pairwise intersection is not the same as having a common point.** An intersecting set with a common point has size at most \(N(W)\). The intersecting set of size 7 in Example 5.3 has no common point.
- **Not every intersecting set comes from a deletion sequence.** Theorem 1.4 gives only the one direction “deletion sequence \(\Rightarrow\) intersecting set”.
- **An intersecting set is not an arbitrary subset of walls.** In \(V^*\) walls always meet at the origin; the point of the condition is that the intersection must lie in \(U^\circ\).

## Sources

- Chen–Hu v10 Definition 2.8, Remark 2.9, Corollary 2.4, Lemma 2.3, Lemma 2.5.
- Chen–Hu v10 §2.1: the faces \(C_I\) and the stabilizers \(wW_Iw^{-1}\).
- Chen–Hu v10 §5.1–5.2, Remark 5.1, Example 5.3.
- Chen–Hu v10 Appendix B: the equivalent formulation with 2-spherical sets.
