## Definition

Let \((W,S)\) be irreducible (with connected Coxeter graph) of rank \(n=|S|\), and let \(\operatorname{B}\) be the bilinear form of the [[geometric-representation]], with Gram matrix \((-\cos(\pi/m_{st}))\) (\(-1\) where \(m_{st}=\infty\)).

- **Finite type**: \(\operatorname{B}\) is positive definite. Equivalent to \(W\) being finite ([[finite-coxeter-classification]]).
- **Affine type**: \(\operatorname{B}\) is positive semidefinite and degenerate (in the irreducible case the radical is one-dimensional). These groups are exactly the irreducible affine Weyl groups: \(\widetilde A_n\ (n\ge1)\), \(\widetilde B_n\), \(\widetilde C_n\), \(\widetilde D_n\), \(\widetilde E_6,\widetilde E_7,\widetilde E_8\), \(\widetilde F_4\), \(\widetilde G_2\), where \(\widetilde A_1\) is the infinite dihedral group.
- **Hyperbolic type**: in rank 3, Chen–Hu §5.3 use “irreducible, of neither finite nor affine type”; then \(\operatorname{B}\) has signature \((2,1)\). For general rank, Humphreys 1990 Chapter 6 uses a stricter definition: \(\operatorname{B}\) is nondegenerate and not positive definite, and the subgraph obtained by removing any one vertex is of finite or affine type. Then the signature of \(\operatorname{B}\) is necessarily \((n-1,1)\) (\(\operatorname{B}\) is positive semidefinite on the \(n-1\)-dimensional subspace obtained by removing a vertex, so there is at most one negative eigenvalue), and such groups exist only in rank \(\le10\). In rank 3 the two definitions agree.
- In the remaining cases \(\operatorname{B}\) can have other signatures, or signature \((n-1,1)\) without satisfying the strict definition.

In the reducible case one decides component by component: \(\operatorname{B}\) is the orthogonal sum over the components, and \(W\) is finite if and only if each component is finite.

## Intuition

Finite type corresponds to the sphere (the chambers are spherical simplices), affine type to Euclidean space (the chambers are alcoves), and hyperbolic type to hyperbolic space. The Tits cone of the geometric representation differs accordingly: for finite type \(U=V^*\); for affine type \(U^\circ\) is the open half-space \(\{f:\langle f,\delta\rangle>0\}\) (\(\delta\) the positive generator of the radical; a classical fact), and on the slice \(\langle f,\delta\rangle=1\) the root hyperplanes become affine hyperplanes; for hyperbolic type, after identifying \(V^*\) with \(V\) via \(\operatorname{B}\), \(U^\circ\subseteq\{v:\operatorname{B}(v,v)<0\}\) (Chen–Hu v10 §5.3, citing Bourbaki).

## Examples

- Finite type: \(A_2\), \(I_2(m)\).
- Affine type: \(\widetilde A_1\) (Gram matrix \(\begin{pmatrix}1&-1\\-1&1\end{pmatrix}\), radical spanned by \(\alpha_s+\alpha_t\)); \(\widetilde A_2\) (all three labels equal to 3, eigenvalues \(0,\tfrac32,\tfrac32\)); \(\widetilde C_2=\widetilde B_2\) (labels 4, 4, 2); \(\widetilde G_2\) (labels 6, 3, 2).
- Hyperbolic of rank 3: the \((2,3,7)\) triangle group; the universal Coxeter group with all three labels equal to \(\infty\).
- Chen–Hu Example 5.3: the subgraphs obtained by removing one vertex are \(\widetilde G_2\) (twice, affine), \(A_3\) and \(A_1^3\) (finite); a direct computation shows that \(\operatorname{B}\) has signature \((3,1)\), so it is hyperbolic in the strict sense.
- The universal Coxeter group of rank 4: the Gram matrix is \(2I-J\), with eigenvalues \(2,2,2,-2\) and signature \((3,1)\), but removing a vertex gives the universal group of rank 3, which is neither finite nor affine, so the strict definition is not satisfied.

## Role in the problem

- The earlier results advanced type by type: finite type (Lusztig 2003 Lemma 13.3), affine type (Lusztig 1985 for equal parameters; Lusztig 2003 points out after Conjecture 13.4 that the proof also works in the weighted affine case), rank 3 (Zhou 2013 for equal parameters, Gao with weights). See [[finite-type-known]], [[lusztig-1985-affine]], [[zhou-2013-rank-three]].
- [[chen-hu-special-cases]] (Chen–Hu v10 §5, \(L=\ell\)): for finite type \(|\mathfrak P|=|\Phi^+|=N(W)\); in affine type, two root hyperplanes intersect in \(U^\circ\) if and only if the corresponding affine hyperplanes have different directions, so an intersecting set has size \(\le|\Phi_0^+|=N(W)\); for hyperbolic type in rank 3, the root hyperplanes are viewed as lines in \(\mathbb H^2\), and an estimate of the angular gaps gives \(N'(W)=N(W)\).
- [[example-5-3]] is hyperbolic of rank 4, and there \(N'(W)>N(W)\), which shows that the methods above do not generalize directly.
- LeanProver's rank-4 scan covers all connected rank-4 matrices, without distinguishing types ([[rank4-frontier]]).

## Common pitfalls

- The statement of Chen–Hu §5.3, “rank 3, not \(A_3,B_3,H_3\), not \(\widetilde A_2,\widetilde B_2,\widetilde G_2\), hence hyperbolic”, tacitly assumes that \(W\) is irreducible. The reducible \(A_1\times\widetilde A_1\) (labels 2, 2, \(\infty\)) has \(\operatorname{B}\) positive semidefinite and degenerate, of signature \((2,0)\), and is not hyperbolic.
- Signature \((n-1,1)\) is not the same as hyperbolic type in the sense of Humphreys (see the universal group of rank 4).
- The affine types \(\widetilde B_2\) and \(\widetilde C_2\) have the same Coxeter graph.

## Sources

- Humphreys 1990 §6.4 (finite type), §6.5 onwards (affine and hyperbolic types; the exact subsection containing the definition of hyperbolic type has not been checked individually).
- Chen–Hu v10 §5 (§5.1–5.3; §5.2 cites Humphreys §6.5, §5.3 cites Humphreys §6.7).
- Lusztig 2003 §1.11 (tame), §1.12–1.15 (affine Weyl groups), Lemma 13.3, §13.4.
