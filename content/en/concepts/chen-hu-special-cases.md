## Statement

Chen–Hu v10 §5 assumes \(L=\ell\) and writes \(N(W)=\max\{\ell(w_I):W_I\ \text{finite}\}\). By Theorems 1.4 and 1.5, \(N'(W)\) is a bound, hence \(N'(W)\ge N(W)\). The paper explains (saying that “some details are omitted”) that in the following three classes \(N'(W)\le N(W)\), hence \(N'(W)=N(W)\), i.e. the paper's method gives the optimal bound.

**Finite type (§5.1).** \(|\mathfrak{P}|=|\Phi^+|=N(W)\).

**Affine Weyl groups (§5.2).** Let \(\Phi_0\) be the corresponding finite root system. \(\mathfrak{P}\) is in one-to-one correspondence with the affine hyperplanes \(L_{\alpha,k}=\{x\in E:\langle\alpha,x\rangle=k\}\) (\(\alpha\in\Phi_0^+\), \(k\in\mathbb{Z}\)). Two distinct walls intersect in \(U^\circ\) if and only if the corresponding affine hyperplanes have different directions. So \(|\mathfrak{Q}|\le|\Phi_0^+|=N(W)\).

**Hyperbolic type of rank 3 (§5.3).** Let \(m,n,p\) be the orders of the products of the three pairs of generators. \(B\) has signature \((2,1)\). The paper lists five facts:

1. \(N(W)\) equals the largest finite value among \(\{m,n,p\}\);
2. every wall corresponds to a line in the hyperbolic plane \(\mathbb{H}^2\);
3. two distinct walls that intersect in \(U^\circ\) correspond to lines that intersect in \(\mathbb{H}^2\);
4. the angles of intersection belong to \(\{k\pi/N:\ N\in\{m,n,p\}\setminus\{\infty\},\ 0<k<N\}\);
5. the angle sum of a hyperbolic triangle is less than \(\pi\).

Take \(\mathfrak{Q}=\{P_0,\dots,P_{t-1}\}\), \(a_i=P_i\cap P_0\), points \(b_i\) on \(P_i\) all lying on the same side of \(P_0\), and \(a\in P_0\) such that all the \(a_i\) lie on the same side of \(a\); let \(\theta_i=\angle b_ia_ia\). The paper proves the mingap estimate (equation (5.1))

\[
|\theta_i-\theta_j|\ge\frac{\pi}{N(W)}\qquad(i\neq j).
\]

There are three cases: when the three lines are concurrent, the difference is an angle of intersection; when \(P_i\cap P_j\) lies on one side of \(P_0\), one uses that the angle sum of a triangle is less than \(\pi\). Hence one may assume \(0<\theta_1<\cdots<\theta_{t-1}<\pi\) with consecutive differences \(\ge\pi/N(W)\), which gives \((t-1)\pi/N(W)\le\theta_{t-1}<\pi\), i.e. \(t\le N(W)\).

**Remark 5.1.** In hyperbolic type of rank 3, equality in (5.1) can only occur when the three lines are concurrent, so if \(|\mathfrak{Q}|=N(W)\) the lines of \(\mathfrak{Q}\) must be concurrent. This fails in \(\widetilde A_2\), for example for the three sides of the fundamental alcove.

**Remark 5.2.** After more detailed verification, this method gives the conjectured bound \(N_L(W)\) in the finite, affine and rank-3 cases for every weight function \(L\). Since these cases already have proofs in the literature, the paper omits the details.

## Intuition

The three cases say the same thing: the walls of an intersecting set “have pairwise distinct directions”, and the number of directions is controlled by the largest finite parabolic subgroup.

- Finite type: direct counting;
- affine type: counting parallel classes;
- hyperbolic type of rank 3: the spacing of angles under negative curvature.

In these cases the paper's bound loses nothing. The loss appears in higher rank ([[example-5-3]], rank 4).

## Examples

- **\(B_2\), unequal parameters \(L(s)=a\neq b=L(t)\).** \(N'(W)=N(W)=4\), but \(N'_L(W)=4\max(a,b)>2a+2b=N_L(W)\). So the “more detailed verification” of Remark 5.2 must use the weights of the individual walls; \(N'(W)L_m\) alone does not suffice.
- **\(\widetilde A_2\).** \(N(W)=3\). A maximal intersecting set consists of three lines with different directions, which need not be concurrent, for example the three sides of the fundamental alcove (Remark 5.1).
- **Hyperbolic type of rank 3 with \((m,n,p)=(2,3,7)\).** \(N(W)=7\). The mingap estimate gives at most 7 walls in an intersecting set; the pair of generators whose product has order 7 (\(s_1,s_3\)) generates a parabolic subgroup \(I_2(7)\), whose 7 walls all pass through its fixed point and attain this upper bound.

## Role in the problem

This section shows that the Chen–Hu method loses no information in the cases where the optimal bound is known, and it locates the only known example of a loss in rank 4. For the corresponding historical results see [[finite-type-known]], [[lusztig-1985-affine]], [[zhou-2013-rank-three]].

Since the cases of rank \(\le2\) are trivial (finite dihedral, or infinite dihedral with \(N'(W)=1=N(W)\)), by the argument of this section, for equal parameters \(N'(W)>N(W)\) can first occur in rank 4. This conclusion relies on an argument for which the paper itself says details are omitted.

## Common pitfalls

- **The conclusions of §5 are stated for \(L=\ell\).** For unequal parameters the paper only says in Remark 5.2 that the method works, without details.
- **§5 is a “brief explanation”.** The paper says explicitly that some details are omitted, and it should not be cited as a complete proof.
- **Section numbers and theorem numbers are easily confused.** §5.3 is the subsection “hyperbolic type of rank 3”; Example 5.3 is in §5.4.
- **The classification sentence lists only irreducible types.** The beginning of §5.3 says that a group of rank 3 which is not of type \(A_3,B_3,H_3,\widetilde A_2,\widetilde B_2,\widetilde G_2\) is of hyperbolic type. This lists only the irreducible finite and affine types; a reducible infinite case such as \(A_1\times\widetilde A_1\) is in none of the three classes, and the paper does not discuss it separately. (In that example an intersecting set contains at most one \(\widetilde A_1\) wall plus \(H_{\alpha}\) (\(\alpha\) the simple root of the \(A_1\) factor), so its size is \(\le2=N(W)\); this can be checked directly.)

## Sources

- Chen–Hu v10 the beginning of §5, §5.1, §5.2, §5.3 (equation (5.1), Figures 13–15), Remark 5.1, Remark 5.2.
- Cited in §5.3 of the paper: Humphreys 1990 §6.7, Björner–Brenti 2005 Theorem 4.5.3, Anderson, *Hyperbolic Geometry*, 5.4.
