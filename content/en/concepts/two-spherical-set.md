## Definition

(Chen–Hu v10 Appendix B) A subset of positive roots \(\mathcal{Q}\subseteq\Phi^+\) is called **2-spherical** if any two **distinct** roots \(\alpha,\beta\) of \(\mathcal{Q}\) satisfy

\[
|B(\alpha,\beta)|<1 .
\]

Convention: \(\varnothing\) and the singletons \(\{\alpha\}\) (\(\alpha\in\Phi^+\)) are 2-spherical.

By the [[dihedral-criterion]] (Lemma 2.5), this is equivalent to \(\{H_\alpha:\alpha\in\mathcal{Q}\}\) being an [[intersecting-set|intersecting set]]. The map \(\alpha\mapsto H_\alpha\) gives a size-preserving bijection between 2-spherical sets and intersecting sets. It is also equivalent to: the reflections corresponding to any two of the roots generate a finite dihedral group.

## Intuition

The “2” in the name means “pairwise”: the rank-2 reflection subgroup spanned by any two of the roots is finite (spherical). Once the language of hyperplanes is replaced by the language of roots, the tools of root systems become directly available, such as inversion sets and the dominance order.

## Examples

- **Finite parabolic subgroups.** The set \(\Phi_I^+\) of all positive roots of a finite \(W_I\) is 2-spherical, of size \(\ell(w_I)\).
- **\(A_2\).** \(\Phi^+=\{\alpha_s,\alpha_t,\alpha_s+\alpha_t\}\), with pairwise inner products \(-\tfrac12,\tfrac12,\tfrac12\).
- **Infinite dihedral.** Only \(\varnothing\) and the singletons: the inner product of two distinct positive roots is \(\le-1\) or \(\ge1\), e.g. \(B(\alpha_t,\alpha_s+2\alpha_t)=1\).
- **[[example-5-3]].** The 7 roots \(\{\alpha_1,\beta_1,\dots,\beta_6\}\): \(B(\alpha_1,\beta_i)\in\{0,-\tfrac{\sqrt3}{2}\}\), and the inner products among the \(\beta_i\) lie in \(\{0,\pm\tfrac12\}\).

## Role in the problem

[[appendix-b-theorem]] of Appendix B restates Theorem 1.4 in terms of 2-spherical sets and locates them inside \(N(y)\cap N(z)\). Inside one and the same inversion set, 2-spherical is equivalent to being a dominance antichain ([[inversion-set-inner-products]]); this is the starting point of LeanProver's [[dominance-antichain-filter]].

## Common pitfalls

- It is not the same thing as a “2-spherical Coxeter system” (all \(m_{st}<\infty\)): here it is a property of a set of roots.
- The condition concerns only distinct roots; \(B(\alpha,\alpha)=1\) is not a violation.
- In a general set of positive roots, the condition can be violated in two ways: \(B\ge1\) or \(B\le-1\). Inside one and the same inversion set only the former remains (Lemma B.3).

## Sources

- Chen–Hu v10 Appendix B: the definition and the convention, Lemma 2.5, Lemma B.3.
