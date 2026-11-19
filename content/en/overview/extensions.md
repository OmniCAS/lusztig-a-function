Now that the sharp bound is proved, where does the problem go next? This page collects four kinds of material: generalizations that can be proved now; results in the literature that assume “the sharp bound holds” and are now unconditional; related existing conjectures and their status; and conjectures and questions of our own. Each item states where it stands. **Of the generalizations on this page, A1, A2 and the case of nonzero weights in A4 are proved in Lean and certified by comparator; the key inequality of A3 is certified, while the multiparameter statement itself is still a written argument; the conjectures on this page have only numerical evidence (the example of D2 is certified).** The results of this site verified in Lean are only [[sharp-bound-theorem|the sharp bound]] and those listed in the [formalization overview](#/lean). The scripts and outputs of the numerical experiments are in the [computation record](#/exp/extensions-numerics). Which items are this project's own, and what the literature check (2026-11-19) found, is on [Our own results](#/own-results).

## Starting point

Let \((W,S,L)\) be a positively weighted Coxeter group of finite rank, and \(T_xT_y=\sum_zf_{x,y,z}T_z\). The sharp bound says

\[
\max_{x,y,z}\deg f_{x,y,z}=N_L(W)=\max\{L(w_I)\mid I\subseteq S,\ W_I\ \text{finite}\}.
\]

This is Conjecture 1.1 of the Chen–Hu paper, i.e. Lusztig 2003 Conjecture 13.4. The Lean formalization of this site proves it; the proof follows Tang's preprint, which has not been refereed, with one part replaced by a direct induction (see [The proof of the sharp bound](#/sharp-guide)). By Lusztig 2003 Lemma 13.5 it also gives \(a(z)\le N_L(W)\), with equality for some \(z\). Below, “the sharp bound” refers to these two statements.

## Generalizations that can be proved

A1 and A2 are proved in Lean and certified by comparator (2026-11-19), without assuming \(S\) finite; the case of nonzero weights in A4 is certified as well. The key inequality of A3 is certified, but the step from it to the multiparameter Hecke algebra is a written argument that nobody else has read; zero weights in A4 have not been checked. A1 and A2 use only the sharp bound and standard facts on parabolic subgroups.

### A1. A local sharp bound

**Proposition.** For all \(x,y,z\in W\),

\[
\deg f_{x,y,z}\le N_L\big(W_{\mathrm{supp}(x)\cap\mathrm{supp}(y)}\big),
\]

where \(\mathrm{supp}(w)\) is the set of generators occurring in a reduced expression of \(w\) (it does not depend on the reduced expression), and \(N_L(W_K)=\max\{L(w_I)\mid I\subseteq K,\ W_I\ \text{finite}\}\). By the trace symmetry \(f_{x,y,z}=f_{y,z^{-1},x^{-1}}\) ([[closed-coefficient|traces and closed coefficients]]), also \(\deg f_{x,y,z}\le N_L(W_{\mathrm{supp}(y)\cap\mathrm{supp}(z)})\) and \(\deg f_{x,y,z}\le N_L(W_{\mathrm{supp}(z)\cap\mathrm{supp}(x)})\).

**Proof sketch.** Let \(K=\mathrm{supp}(y)\) and write \(x=x'x''\), where \(x'\) is the minimal representative of the coset \(xW_K\) and \(x''\in W_K\). Then \(T_x=T_{x'}T_{x''}\), the product \(T_{x''}T_y\) lies in the Hecke subalgebra of \(W_K\), and \(T_{x'}T_u=T_{x'u}\) for \(u\in W_K\). So \(f_{x,y,z}\) equals a structure constant of \(W_K\) (it is 0 if \(z\notin x'W_K\)). Now let \(K'=\mathrm{supp}(x'')\), which is contained in \(\mathrm{supp}(x)\cap\mathrm{supp}(y)\); the same decomposition on the right, \(y=y_1y_2\) with \(y_1\in W_{K'}\) and \(y_2\) the minimal representative of \(W_{K'}y\), shows that \(f_{x,y,z}\) equals a structure constant of \(W_{K'}\). \(W_{K'}\) is a Coxeter group of finite rank; apply the sharp bound to it.

When two elements with disjoint supports are multiplied there are no folds and \(xy\) is reduced; the bound is then \(N_L(W_\emptyset)=0\). The bound is attained for \(x=y=z=w_I\), but in general it is not sharp: in \(A_2\), \(f_{sts,st,sts}=\xi^2\) has degree 2, while the bound is 3.

**Numerical check.** 16 cases of finite groups and 16 cases of infinite groups (including rank 4), with no violation.

**Lean.** Certified: `local_bound` and its two other forms `local_bound_right` and `local_bound_left`, together with the fact they use, that standard parabolic subgroups are Coxeter systems ([formalization item](#/lean/item/ext-local-bound)).

**Related work.** Affine Weyl groups have a local bound of another kind, depending on \(x,y\): Theorem 2.4 of Guilhot 2008 (arXiv:math/0703764) gives a bound \(c_{x,y}\) computed from separating hyperplanes. We have not seen in the literature a bound of the form above, defined by supports and valid for general Coxeter groups.

### A2. Arbitrary rank

Lusztig 2003 and Chen–Hu both assume that \(S\) is finite. For an arbitrary Coxeter system let

\[
N_L(W)=\sup\{L(w_I)\mid W_I\ \text{finite}\}\in\mathbb N\cup\{\infty\}
\]

(if \(W_I\) is finite then \(I\) is finite).

**Proposition.** \((W,S,L)\) is bounded if and only if \(N_L(W)<\infty\); in that case \(N_L(W)\) is the least bound, \(a(z)\le N_L(W)\), and equality is attained.

**Proof sketch.** The lower bound \(\deg f_{w_I,w_I,w_I}=L(w_I)\) does not depend on the rank ([[nlw-lower-bound|N_L(W) cannot be smaller]]), so \((W,S,L)\) is unbounded when \(N_L(W)=\infty\). The upper bound comes from the proof of A1: every \(f_{x,y,z}\) equals a structure constant of some \(W_{K'}\) of finite rank. Lusztig 2003 Lemma 13.5 does not depend on the rank either.

Examples: the universal Coxeter group on countably many generators (the product of any two generators has infinite order) has only the one-generator finite parabolic subgroups; it is bounded when the weights are bounded, with \(N_L(W)=\max_sL(s)\). In a right-angled Coxeter group (\(m_{st}\in\{2,\infty\}\)) the finite \(W_I\) correspond to cliques of pairwise commuting generators; it is bounded when the clique sizes and the weights are bounded. The group \(S_\infty\) of finitary permutations (type \(A_\infty\)) has \(N(W)=\infty\) and is unbounded. A brief search did not find this statement in the literature; it is a direct consequence of the finite-rank case.

**Lean.** Certified: `isBound_iff_longestWeights_le`, `bounded_iff_bddAbove_longestWeights`, `sharp_bound_isLeast_of_bddAbove`, `klData_exists_iff_bddAbove`, `klData_a_isGreatest` ([formalization item](#/lean/item/ext-arbitrary-rank)).

### A3. Several parameters: Newton polytopes

Let \(c_1,\dots,c_k\) be the conjugacy classes of generators, and define the generic Hecke algebra over \(\mathbb Z[v_1^{\pm1},\dots,v_k^{\pm1}]\) by \(T_s^2=(v_c-v_c^{-1})T_s+1\) for \(s\) in the class \(c\). Let \(e_I\in\mathbb Z_{\ge0}^k\) count the generators of each class in a reduced expression of \(w_I\).

**Proposition (finite rank).** The Newton polytope of every \(f_{x,y,z}\) is contained in \(\mathrm{conv}\{e_I\mid W_I\ \text{finite}\}-\mathbb R_{\ge0}^k\), and this bound is attained at each \(e_I\) by \(f_{w_I,w_I,w_I}\).

**Proof sketch.** An integer weight \(L\) corresponds to a positive linear function \(\lambda\) (\(\lambda_c\) is the weight of the generators in the class \(c\)), and the specialization \(v_c\mapsto v^{\lambda_c}\) gives the Hecke algebra of \((W,S,L)\). For generic \(\lambda\) the monomial of \(f\) maximizing \(\lambda\) is unique, so it is not cancelled by the specialization, and \(\max_{e\in\mathrm{Newt}(f)}\lambda(e)=\deg_Lf\le N_L(W)=\max_I\lambda(e_I)\). This holds for a dense set of positive \(\lambda\), hence by a limit for all positive \(\lambda\), and convex duality gives the inclusion. The one-parameter sharp bound is the projection of this inclusion on each positive direction.

**Lean.** The key inequality is certified: for every positive weight \(L\), every reduced word and every deletion sequence \(I\), the total weight of the letters in \(I\) is at most \(L(w_K)\) for some finite \(W_K\), with equality attained at each \(e_K\) (`deletion_weight_le`, `deletion_weight_longest`, [formalization item](#/lean/item/ext-deletion-weight)). This is the inclusion above read in each positive integer direction. The step from it to the statement about Newton polytopes in the multiparameter Hecke algebra uses that the index set of (1.2) does not depend on \(L\) and that the terms do not cancel; that step is a written argument and is not formalized.

### A4. Zero and negative weights

Negative weights reduce to positive ones: if \(L(s)<0\), replacing \(T_s\) by \(-T_s\) for the generators of that class turns the quadratic relation into the one with weight \(-L(s)\), and the structure constants change only by signs. **Lean.** Certified: for a positive weight \(L\) and a character \(\varepsilon:W\to\{\pm1\}\), the Hecke algebra of the weight \(\varepsilon L\) exists, its structure constants are \(\varepsilon(x)\varepsilon(y)\varepsilon(z)f_{x,y,z}\), and the local sharp bound holds for it ([formalization item](#/lean/item/ext-signed-weights)). “Every integer weight that is nonzero on \(S\) has the form \(\varepsilon L\)” is not formalized. Zero weights (\(L(s)=0\), \(T_s^2=1\)) **have not been checked**: which steps of Tang's argument use \(L(s)>0\) needs to be examined one by one. We expect the result to still hold, but this has not been verified.

## Results that are now unconditional

### B1. The lowest two-sided cell

- Xi 2012 Theorem 1.5 (\(L=\ell\)): if the \(a\)-function is bounded by the length of the longest element \(w_0\) of some finite parabolic subgroup, then the two-sided cell containing \(w_0\) is the lowest two-sided cell, and it contains every \(w\) with \(a(w)=\ell(w_0)\).
- Xi 2012 Corollary 1.6: under the same assumption, \(\{x\mid\ell(xw_0)=\ell(x)-\ell(w_0)\}\) is a left cell.
- As reported in Chen–Hu §1.1(4), Xie 2017 Theorem 2.1 generalizes this result to arbitrary \((W,S,L)\). We have not read Xie's paper.

Together: **every positively weighted \((W,S,L)\) of finite rank has a lowest two-sided cell \(c_0\); it is the two-sided cell containing any \(w_I\) with \(L(w_I)=N_L(W)\), and it contains \(\{z\mid a(z)=N_L(W)\}\)** ([[lowest-two-sided-cell]]).

**Status.** For \(L=\ell\) this already follows from Chen–Hu's Theorem 1.3 together with Hu's work (Chen–Hu §1.1(4)). For general \(L\) it depends on the sharp bound: the sharp bound is proved by the Lean formalization of this site, following Tang's preprint, which has not been refereed; the deduction from the sharp bound to the lowest two-sided cell (Xi's argument, carried over to general weights and any rank) is proved in Lean and certified by comparator (2026-11-19, [formalization item](#/lean/item/ext-lowest-cell)). In the weighted rank-3 case Gao has proved all this unconditionally, with \(c_0=\{w\mid a(w)=N\}=\{x\cdot w_I\cdot y\}\) (arXiv:1607.02286, arXiv:1901.00161). This is not a deduction of this project: Chen–Hu §1.1(4) already points out that the sharp bound (their Conjecture 1.1) implies the existence of the lowest two-sided cell.

### B2. Other consequences

- Lusztig 2020 lists four open problems. Problem (b) is boundedness (Lusztig 2020 §2), solved by Chen–Hu. Problem (c) asks whether the multiplication \(t_xt_y=\sum_z\gamma_{x,y,z^{-1}}t_z\) on \(J\) is associative ([[asymptotic-ring-j]]); it needs the \(a\)-function to be defined first, and is now a well-posed open problem for every \((W,L)\) of finite rank.
- The hypothesis “\((W,S,L)\) is bounded” of P1–P15 now holds in every finite rank, so P1–P15 are meaningful statements in every finite rank. This is written in Lean: `klData_exists` (see [What P1–P15 say](#/p1-p15-guide)).

## Related existing conjectures and their status

Ordered by distance from this problem. **The status comes from the literature we have read and a brief search; it is not exhaustive.**

1. **Lusztig's P1–P15** (Lusztig 2003 Conjectures 14.2, [[lusztig-p1-p15]]). With equal parameters they hold as soon as the group is bounded (Lusztig 2003 §15, using the positivity proved by Elias–Williamson); with Chen–Hu, they hold in every finite rank. The quasisplit case is the same (Lusztig 2003 §16). With unequal parameters the known cases are: the finite types \(I_2(m)\) and \(F_4\) (Geck), the asymptotic case of \(B_n\) (Geck–Iancu, Geck), affine \(\tilde G_2\) (Guilhot–Parkinson), complete graphs (Xie 2021), hyperbolic rank 3 (Gao–Xie 2021), universal groups (Shi–Yang 2015). The general case is open; work of Chapelier-Laget, Guilhot, Little and Parkinson in 2024–2025 still calls it a conjecture. This project has written the statements in Lean; Lusztig's auxiliary statement \(\tilde P\) can fail with unequal parameters (see D4 below).
2. **Xi's conjectures on the lowest two-sided cell** (Xi 2012 §1.8 and §4.2, stated for \(L=\ell\); written here for general weights):
   - (i) \(c_0=\{w\mid a(w)=N\}=\{x\cdot w_I\cdot y\mid L(w_I)=N,\ \ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\}\);
   - (ii) the left cells in \(c_0\) correspond bijectively to a set \(D'\), which also gives the distinguished involutions;
   - (iii) for a connected Coxeter graph, there are only finitely many of these distinguished involutions if and only if \(W\) is finite, an affine Weyl group, or all \(m_{st}=\infty\);
   - (iv) if no two generators commute, the number of two-sided cells is \(|O|+2\), where \(O\) is the set of isomorphism classes of finite parabolic subgroups of rank 2.
   
   Known cases: affine groups (Shi, Bremke, Xi; with unequal parameters \(c_0\) has exactly \(|W_0|\) left cells, Guilhot), complete graphs (Xie 2017), weighted rank 3 (Gao; the number of left cells varies with \(L\) and can be finite or infinite).
3. **Lusztig 2003 §13.12**: every two-sided cell meets some finite \(W_I\); hence there are only finitely many two-sided cells. Known in the affine case, open in general. There can be infinitely many left cells (Bédard); Xi proved that for complete graphs with \(|S|>2\) and some \(st\) of finite order, \(c_0\) has only finitely many left cells if and only if \(W\) is \(\tilde A_2\).
4. **Bonnafé's semicontinuity conjecture**: the cells are piecewise constant in the ratio of the parameters, and the cells on a wall are unions of the cells on both sides. Known for dihedral groups, \(\tilde B_2\), \(\tilde G_2\) (Guilhot) and the lowest cell of affine groups; open in general (Bonnafé's 2017 book).
5. **The other open problems of Lusztig 2020**: (a) Solleveld's algebras and the set \(\Sigma_W\) of weight functions; (c) associativity of \(J\) (see B2); (d) the positive conjugacy classes of \(B_n\) and \(D_n\).
6. **Geck's \(J=\tilde J\)**: at present proved only assuming P1–P15.
7. **Cone types and automata**: Parkinson–Yau 2022 Conjectures 1 and 2, and the conjectures of Hohlweg–Nadeau–Williams and Dyer–Hohlweg cited there. The continuation cone of Tang's proof is the cone type of Parkinson–Yau, and the boundary roots are the same notion ([[cone-types]], [[cone-boundary]]). What this project proved in Lean, “a cone whose boundary roots are all simple is exactly \(C(w_K)\)” (the form of Tang 2026 Theorem 5.4), belongs to this theory and can serve as an interface between the two.

## Conjectures and questions of our own

This section collects conjectures and observations of this project; **they are not theorems**.

### D1. The shape of the extremal triples

Let

\[
\Omega=\{z\mid a(z)=N_L(W)\},\qquad
\Lambda=\{x\cdot w_I\cdot y\mid L(w_I)=N_L(W),\ \ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\}.
\]

Since \(N_L(W)\) is a bound, \(h_{x,y,z}\) and \(f_{x,y,z}\) have the same coefficient of \(v^{N}\) (\(c_w\) and \(T_w\) differ only by terms with negative powers of \(v\)), so \(\Omega=\{z\mid \exists x,y:\ \deg f_{x,y,z}=N\}\). The inclusion \(\Lambda\subseteq\Omega\) is easy: \(f_{xw_I,\,w_Iy,\,xw_Iy}\) has degree \(N\).

**Conjecture D1.** \(\Omega\subseteq\Lambda\), i.e. \(\deg f_{x,y,z}=N_L(W)\Rightarrow z\in\Lambda\).

- It is the half of Xi's conjecture (i) that only involves the standard basis, without cells. The shape of \(\Lambda\) is that of LeanProver's sandwich statement ([[sandwich-necessary]]). The path analysis behind Tang 2026 Proposition 5.5 already shows that “the shortest extremal \(y\) has the form \(u\cdot w_J\)” ([[tang-prop-5-5|\(y=u\cdot w_J\)]]); D1 is a question of the same kind, so the same method might prove it.
- **Evidence.** For 11 groups of rank 3 (affine \(\tilde A_2\), \(\tilde C_2\) with three weight functions, \(\tilde G_2\) with two, the hyperbolic \((3,3,4)\) and \((4,4,4)\), and \((2,4,\infty)\), the universal group, \((3,\infty,\infty)\)), all \(x,y\) of length at most 6 to 8 were tried, with no counterexample. All of these lie in the known range: rank 3 is covered by Gao's theorem. Outside the known range we tested two groups of rank 4: the group of Chen–Hu's Example 5.3 (three weight functions) and a hyperbolic group (four generators in a 4-cycle with labels 4, 3, 3, 3). With \(x,y\) drawn at random from \(\Lambda\) (20,000 pairs per case, pools of 16 to 109 elements, lengths at most 10 or 11), between 1505 and 3854 triples of degree \(N\) appeared (with repetitions), with no counterexample.
- **Limits.** The balls are small; the rank-4 tests are random samples from small balls, not exhaustive searches.

### D2. The leading coefficient is not always 1

In the finite groups we computed, the coefficient of \(v^N\) in \(f_{x,y,z}\) is 1 whenever it occurs. But in affine \(\tilde A_2\) (\(L=\ell\), \(N=3\)), for \(x=s_0s_1s_0s_2s_0s_1s_0\),

\[
f_{x,x,x}=2\xi^3+\xi,\qquad \xi=v-v^{-1},
\]

with leading coefficient 2. This equation is certified in Lean: the contributing deletion sequences are exactly \(\{3\}\), \(\{0,3,6\}\), \(\{2,3,4\}\), and two of them attain the sharp bound 3 ([formalization item](#/lean/item/ext-affine-a2)). In the computation we recomputed it with four different reduced expressions of \(x\) and obtained the same result; in the ball of length at most 8, 15 of the 1419 triples of degree 3 have leading coefficient 2. So “the leading coefficient is always 0 or 1” is false.

**What this coefficient counts.** The literature check (2026-11-19) shows that this is an instance of a known phenomenon. When the bound is \(N\), the coefficients of \(v^N\) in \(f_{x,y,z}\) and in \(h_{x,y,z}\) are equal (see D1; certified in Lean, together with the fact that this coefficient is nonnegative, [formalization item](#/lean/item/ext-top-gamma)), that is, equal to \(\gamma_{x,y,z^{-1}}\). On the lowest two-sided cell of an affine Weyl group the \(\gamma\) are tensor product multiplicities of irreducible representations of the dual group (Xi's work on the based ring of the lowest two-sided cell, e.g. arXiv:1506.00476), and for rank at least 2 these multiplicities can exceed 1: the tensor square of the adjoint representation of \(SL_3\) contains the adjoint representation twice. We did not check which multiplicity this example corresponds to.

### D3. A local bound for the a-function

**Conjecture D3.** \(a(z)\le N_L(W_{\mathrm{supp}(z)})\); in particular \(a(w_I)=L(w_I)\) for every finite \(W_I\).

- P12 together with the sharp bound for \(W_{\mathrm{supp}(z)}\) implies D3, so D3 is weaker than P12. For \(L=\ell\), P12 is known and D3 holds; with unequal parameters it is open.
- \(a(w_I)\ge L(w_I)\) is the easy half; when \(L(w_I)=N_L(W)\), D3 is the proved \(a\le N_L(W)\).
- It agrees with the 16 cases of finite groups we computed. This is only a consistency check: on these groups P12 is either known or was checked directly in the [numerical check of P1–P15](#/exp/p1-p15-small-groups).

### D4. The version with equal a-values fails too

- An earlier computation of this project (checked by hand, and certified in Lean, [formalization item](#/lean/item/conj-p-tilde-b2)): \(\tilde P\) fails for \(B_2\) with \(L(s)=1\), \(L(t)=2\), and also for \(G_2\) and \(B_3\) with unequal parameters (see [What P1–P15 say](#/p1-p15-guide)).
- As we read it, Lusztig 2003 §14.9 and §14.13 use \(\tilde P\) only when \(a(z')=a(z)\), and §14.4 uses it to derive P4. So a natural repair is \(\tilde P_=\): require only the case \(a(z')=a(z)\), and take P4 as a separate hypothesis. On \(B_2\), \(G_2\), \(I_2(8)\) and \(B_3\) with four weight functions, \(\tilde P_=\) holds.
- **But on \(B_3\) with weight 2 on the generator \(t\) of the double bond and weight 1 on the other two generators \(s,u\), there are 8 counterexamples.** For example \((x,y,z,z')=(stsus,\ sust,\ stu,\ tstu)\): \(a(z)=a(z')=3\), \(\gamma_{x,y,z^{-1}}=1\), \(z'\leftarrow_Lz\) and \(z\sim_Lz'\), but \(h_{x',y,z'}=0\) for every \(x'\). **This example is certified in Lean (a kernel computation, [formalization item](#/lean/item/conj-p-tilde-eq-b3)); that there are exactly 8 counterexamples is only a computation, reproduced by two independent programs.**
- This does not contradict Lusztig's reduction itself: the reduction is an implication, and \(\tilde P\) is an auxiliary statement that holds with equal parameters. It only shows that for general weights other auxiliary statements are needed to derive P5–P14. A possible reason is that with equal parameters Kazhdan–Lusztig positivity prevents cancellation under left multiplication, and with unequal parameters there is no such positivity.
- **Question.** Find an auxiliary statement that holds for all positive weights and, together with P1, P2, P3 (and P4), implies P5–P14.

### D5. Chen–Hu's invariant

\(N'(W)\) is the largest size of an intersecting set ([[intersecting-invariant|N'(W)]]); Chen–Hu only prove that it is finite. In Chen–Hu's Example 5.3, \(N'(W)\ge7>N(W)=6\). One can ask: can \(N'(W)\) be computed? Is \(N'(W)/N(W)\) bounded in terms of the rank? When does \(N'(W)=N(W)\) hold? Now that \(N_L(W)\) is known to be the sharp bound, these questions are decoupled from boundedness and are of geometric interest only. Earlier directions for improving Chen–Hu's method itself are in [[open-directions|open research directions]].

## Next steps

Ordered by value and cost.

1. **Lean: the local sharp bound and arbitrary rank (A1, A2). Done (2026-11-19)**: standard parabolic subgroups are Coxeter systems, the local sharp bound, arbitrary rank, and the sandwich property for every positive weight ([[sandwich-necessary]]) are all certified by comparator.
2. **Lean: the lowest two-sided cell (B1). Done (2026-11-19)**: the properties of the top coefficients \(\Gamma\), the left cell of \(w_J\), and the fact that the two-sided cell of \(w_J\) is the lowest and contains \(\{a=N_L(W)\}\) are all certified by comparator ([[lowest-two-sided-cell]]).
3. **Mathematics: prove D1 with Tang's path method.** First test it on more groups with longer elements, which needs a faster implementation.
4. **Lean: the “greatest common suffix” part of Tang 2026 Lemma 5.3.** Lemmas 4.5, 5.2 and the existence part of Lemma 5.3 are proved and certified; the remaining part needs the existence of joins of bounded sets in the weak order.
5. **Numerics:** extend the tests of D1 and D2 to ranks 4 and 5 and to longer elements; this needs a faster implementation (for example in C or Rust, or software such as Coxeter3).
