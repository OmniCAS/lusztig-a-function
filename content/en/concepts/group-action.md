## Content

A (left) action of a group \(G\) on a set \(X\) (group action) is a map \(G\times X\to X,\ (g,x)\mapsto gx\) satisfying \(ex=x\) and \(g(hx)=(gh)x\).

- The **orbit** \(Gx=\{gx:g\in G\}\); \(X\) is the disjoint union of the orbits.
- The **stabilizer** \(\operatorname{Stab}_G(x)=\{g\in G:gx=x\}\) is a subgroup.
- **Orbit–stabilizer relation**: \(g\operatorname{Stab}_G(x)\mapsto gx\) is a bijection \(G/\operatorname{Stab}_G(x)\to Gx\); when \(G\) is finite, \(|Gx|=|G|/|\operatorname{Stab}_G(x)|\).
- **Conjugation formula**: \(\operatorname{Stab}_G(gx)=g\operatorname{Stab}_G(x)g^{-1}\).
- The action is **simply transitive** if there is only one orbit and the stabilizers are trivial; then, for a fixed \(x_0\), \(g\mapsto gx_0\) is a bijection \(G\to X\).
- **Fundamental domain**: a subset \(D\) such that every orbit meets \(D\) in exactly one point.

When \(X=V\) is a vector space and each \(g\) acts linearly, this is a linear representation; the contragredient action on the dual space is determined by \(\langle gf,gv\rangle=\langle f,v\rangle\).

## Intuition

Orbits put together the points that are “the same up to symmetry”; the stabilizer measures “how symmetric” a point is. The more symmetric a point, the smaller its orbit.

## Examples

\(S_3\) acting on an equilateral triangle: a point in general position has trivial stabilizer and an orbit of 6 points; a general point on the perpendicular bisector of an edge is fixed by one reflection and has an orbit of 3 points; the center is fixed by the whole group. The three axes of symmetry divide the plane into 6 regions, and \(S_3\) acts simply transitively on these 6 regions — these are the 6 chambers of \(A_2\).

## Role in the problem

- [[chambers-tits-cone]]: \(W\) acts on \(V^*\) by the contragredient action, simply transitively on the chambers \(\{wC\}\); \(\overline C\) is a fundamental domain for the Tits cone \(U\). For a point \(f\) of the face \(C_I\), \(\operatorname{Stab}_W(f)=W_I\); the stabilizer of a point of \(wC_I\) is \(wW_Iw^{-1}\), which is exactly the conjugation formula above (Chen–Hu v10 §2.1).
- [[finite-stabilizer]]: Lemma 2.3 says that the stabilizer of \(f\in U\) is finite if and only if \(f\in U^\circ\).
- \(W\) also acts on the set \(\mathfrak P\) of positive-root hyperplanes: \(wH_\alpha=H_{w\alpha}\); Remark 2.9(2) uses this to show that an intersecting set remains an intersecting set under the action of \(W\).
- [[burnside-lemma]]: \(S_4\) acts on rank-4 Coxeter matrices by relabeling the generators, and the isomorphism classes are exactly the orbits.

## Sources

- Standard algebra textbooks (group actions, the orbit–stabilizer theorem).
- Chen–Hu v10 §2.1 (chambers, stabilizers of the faces \(C_I\)), Lemma 2.3, Remark 2.9.
