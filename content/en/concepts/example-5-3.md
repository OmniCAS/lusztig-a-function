## Content

**Coxeter graph** (Chen–Hu v10 Example 5.3): an edge labeled 6 joins \(s_1\) and \(s_2\); \(s_2\) and \(s_3\), and \(s_2\) and \(s_4\), are each joined by an edge whose label 3 is omitted by convention; the other pairs are not joined (\(m=2\)). In the order \(s_1,s_2,s_3,s_4\), the [[coxeter-matrix|Coxeter matrix]] is

\[
\begin{pmatrix}1&6&2&2\\6&1&3&3\\2&3&1&2\\2&3&2&1\end{pmatrix}.
\]

**\(N(W)=6\) and the two maximal cores.** The paper only writes down \(I=\{s_2,s_3,s_4\}\) and \(N(W)=\ell(w_I)=6\). Checking the subsets one by one shows that exactly two spherical subsets attain 6:

- \(\{s_1,s_2\}\cong I_2(6)\), \(\ell(w_I)=6\);
- \(\{s_2,s_3,s_4\}\cong A_3\), \(\ell(w_I)=6\).

The other subsets: \(\{s_1,s_2,s_3\}\) and \(\{s_1,s_2,s_4\}\) are chains with labels \((6,3)\), i.e. of type \(\widetilde G_2\), and infinite (their Gram matrices are positive semidefinite and degenerate); \(\{s_1,s_3,s_4\}\cong A_1^3\), \(\ell=3\); the remaining two-element subsets have \(\ell(w_I)\le3\); the whole \(W\) is infinite. The project report example-5.3-finite-state-proof.md also lists these two cores.

**Type.** Computed for this page: the Gram matrix of \(B\) has determinant \(-\tfrac14\) and signature \((3,1)\); removing any one generator gives a finite type (\(A_3\), \(A_1^3\)) or an affine type (\(\widetilde G_2\)). By the definition of hyperbolic type in Humphreys 1990 §6.8 (\(B\) is nondegenerate and not positive definite, and removing any one vertex leaves a graph of positive type, i.e. positive definite or positive semidefinite), this is a hyperbolic Coxeter group, and it is noncompact because it has proper parabolic subgroups of affine type. So the conclusion “\(N'(W)=N(W)\) for hyperbolic type of rank 3” of §5.3 does not extend to hyperbolic type of rank 4.

**The intersecting set of size 7** (the argument of the paper). The positive roots of \(W_I\) (\(I=\{s_2,s_3,s_4\}\)) are

\[
\beta_1=\alpha_3,\ \beta_2=\alpha_2,\ \beta_3=\alpha_4,\ \beta_4=\alpha_3+\alpha_2,\ \beta_5=\alpha_2+\alpha_4,\ \beta_6=\alpha_3+\alpha_2+\alpha_4 .
\]

Since \(W_I\) is finite, \(\{H_{\beta_i}\}_{1\le i\le6}\) is an intersecting set. Let \(b_i=B(\alpha_1,\beta_i)\). From \(B(\alpha_1,\alpha_2)=-\cos\frac{\pi}{6}=-\frac{\sqrt3}{2}\) and \(B(\alpha_1,\alpha_3)=B(\alpha_1,\alpha_4)=0\) one gets

\[
b_1=b_3=0,\qquad b_2=b_4=b_5=b_6=-\tfrac{\sqrt3}{2}.
\]

Every \(|b_i|<1\), so by Lemma 2.5, \(H_{\alpha_1}\) intersects each \(H_{\beta_i}\) in \(U^\circ\). Hence \(\{H_{\alpha_1},H_{\beta_1},\dots,H_{\beta_6}\}\) is an intersecting set of size 7, and \(N'(W)\ge7>6=N(W)\).

**No common point** (follows directly from Lemma 2.3; not written in the paper). These 7 walls include \(H_{\alpha_1},\dots,H_{\alpha_4}\). If they had a common point \(f\) in \(U^\circ\), then \(s_1,\dots,s_4\) would all lie in the finite group \(\operatorname{Stab}_W(f)\); but they generate the infinite group \(W\), a contradiction. This is a concrete instance of “pairwise intersection is not the same as having a common point”: an intersecting set with a common point has size at most \(N(W)\) ([[intersecting-set]]).

**Remark 5.4.** Let \(W_I\) satisfy \(\ell(w_I)=N(W)\), and let \(\mathfrak{P}_I\) be the walls corresponding to the roots of \(W_I\). Example 5.3 shows that \(\mathfrak{P}\setminus\mathfrak{P}_I\) may contain a wall that intersects every wall of \(\mathfrak{P}_I\) in \(U^\circ\). The paper points out that no such wall exists in the affine case. The reason can be understood as follows: in the affine case the \(N(W)=|\Phi_0^+|\) walls of \(\mathfrak{P}_I\) pass through one vertex with pairwise distinct directions, using up all directions, so any other wall is parallel to one of them.

## Intuition

The mechanism is simple. \(s_1\) commutes with \(s_3,s_4\) of \(A_3\) and makes an angle \(\pi/6\) with \(s_2\). So the inner products of \(\alpha_1\) with the six positive roots of \(A_3\) take only the two values \(0\) and \(-\sqrt3/2\), both in \((-1,1)\). Hence \(H_{\alpha_1}\) meets each of the six walls of \(A_3\), but at intersection points scattered in different places. An intersecting set only tests “each pair”, so it can be larger than the family of walls of any finite parabolic subgroup.

## Evidence and scope

- **What the paper proves.** \(N'(W)\ge7>N(W)=6\). Hence in this example the Chen–Hu bound \(N'_L(W)\) is strictly larger than \(N_L(W)\); for equal parameters it is “at least 7 against 6”.
- **What the paper does not say.** The paper does not give the exact value of \(N'(W)\), nor does it claim that there is a triple with \(\deg f_{x,y,z}>6\).
- **It is not a counterexample to Conjecture 13.4.** To refute the conjecture one would have to find \(x,y,z\) with \(\deg f_{x,y,z}>N_L(W)\). LeanProver's finite-state certificate proves the opposite ([[example-5-3-certificate]]): for every positive weight function with \(L(s_1)=a\), \(L(s_2)=L(s_3)=L(s_4)=b\),
  \[
  \deg f_{x,y,z}\le\max\{3a+3b,\ 6b\}=N_L(W)\qquad\text{for all } x,y,z\in W .
  \]
  (\(s_2,s_3,s_4\) are joined by edges with odd labels and are conjugate to each other, so they have the same weight; between \(s_1\) and them there are only edges with even labels.) The certificate controls the number of deletions along every expansion path: at most 6 in total, of which at most 3 at \(s_1\).
- **A consequence.** By the certificate, every admissible deletion sequence in this example satisfies \(p\le6\). So the intersecting sets produced by Theorem 1.4 all have size at most 6, and the intersecting set of size 7 does not come from any deletion sequence. The loss in Chen–Hu occurs at the step where “all intersecting sets” are larger than “the realizable intersecting sets”.
- **Sandwich.** The sandwich additivity of the two maximal cores has also been verified for all lengths by a regular-language certificate ([[sandwich-language-certificate]]).

## Role in the problem

This is the only example in the paper with \(N'(W)>N(W)\), and it shows that the Chen–Hu method by itself does not reach [[lusztig-conjecture-13-4]]. It is also a touchstone for LeanProver: here the conjecture has been confirmed by an all-length certificate. The directions for improvement are to count only realizable intersecting sets, or to weight the walls ([[open-directions]]).

## Common pitfalls

- **\(N'(W)>N(W)\) is not a counterexample to the conjecture.** It only shows that the paper's upper bound is not the optimal bound.
- **Both cores must be considered.** The paper only writes down the core \(A_3\); \(I_2(6)\) also attains 6, and both must be taken into account when discussing properties such as the sandwich.
- **Do not confuse it with §5.3.** §5.3 is the subsection “hyperbolic type of rank 3”; this example is in §5.4.
- **For unequal parameters, which core is largest depends on the weights.** \(N_L(W)=\max\{3a+3b,6b\}\): it is attained by \(I_2(6)\) when \(a\ge b\), and by \(A_3\) when \(a\le b\).

## Sources

- Chen–Hu v10 Example 5.3, Remark 5.4, §5.4, Lemma 2.3, Lemma 2.5.
- Project report example-5.3-finite-state-proof.md: the Coxeter matrix, \(N_L(W)=\max\{3a+3b,6b\}\), the two maximal cores, the conclusions of the certificate; certificate file certificates/example-5.3-finite-state.json.
- Project report conjectures-and-next-questions.md §3: why it is not a counterexample.
