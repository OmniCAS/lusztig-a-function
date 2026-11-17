Xiaoyu Chen (Shanghai Normal University) and Hongsheng Hu (Hunan University), *Boundedness of Lusztig's a-function for Coxeter groups of finite rank*, [arXiv:2503.06432v10](https://arxiv.org/abs/2503.06432v10) (final version), published in *Inventiones Mathematicae* (online in 2026, [DOI 10.1007/s00222-026-01453-1](https://doi.org/10.1007/s00222-026-01453-1)). The published version is behind a paywall; all theorem, section and equation numbers on this page follow arXiv v10.

The paper proves that for every Coxeter group of finite rank, equipped with any positive weight function, the structure constants of the standard basis of its Hecke algebra have a uniform degree bound that does not depend on the elements. Precisely (Chen–Hu v10 Theorem 1.3), let \((W,S,L)\) be a positively weighted Coxeter group of finite rank, let \(\mathcal H\) be the corresponding Hecke algebra over \(\mathcal A=\mathbb Z[v,v^{-1}]\), and write \(T_xT_y=\sum_{z\in W}f_{x,y,z}T_z\). Then there is a constant \(N'_L(W)\), depending only on \((W,S,L)\), such that

\[
v^{-N'_L(W)}f_{x,y,z}\in\mathbb Z[v^{-1}],\quad\text{i.e.}\quad \deg_v f_{x,y,z}\le N'_L(W)\qquad\text{for all }x,y,z\in W .
\]

In Lusztig's terminology, \((W,S,L)\) is [[boundedness-property|bounded]] ([[chen-hu-main-theorem]]). The paper takes \(N'_L(W)=N'(W)\cdot\max_{s\in S}L(s)\), where \(N'(W)\) is the maximal size of a family of root hyperplanes that intersect pairwise in the interior of the Tits cone (Chen–Hu v10 §1.2). By Lusztig 2003 Lemma 13.5, a bound for the standard basis is also a bound for the structure constants of the Kazhdan–Lusztig basis, so the [[a-function|\(a\)-function]] satisfies \(a(z)\le N'_L(W)\); this is the “boundedness of the \(a\)-function” in the title. It must be stressed that \(N'_L(W)\) is in general **not** the optimal bound \(N_L(W)\) of Lusztig's conjecture, and the two must not be conflated; for where the gap lies, see the last section and the [problem guide](#/problem).

## Why it matters

### A long-standing question

Lusztig introduced the \(a\)-function in 1985 (Lusztig 1985 §2.1, where the value \(\infty\) was then allowed); it later became an important tool for studying Kazhdan–Lusztig cells and related questions in representation theory (Chen–Hu v10 §1.1). The same paper proves that in an affine Weyl group the degrees of all structure constants of the standard basis are at most \(\nu\) (the number of positive roots of the corresponding finite root system), hence \(a\le\nu\) (Lusztig 1985 Theorem 7.2, Corollary 7.3). Xi then asked whether, for a general Coxeter group of finite rank, \(a\) is bounded by the maximum of the lengths of the longest elements of all finite standard parabolic subgroups (Xi 1994 Question 1.13(iv), as cited in Chen–Hu v10 §1.1).

In his monograph on Hecke algebras with unequal parameters, Lusztig extended the question to the weighted setting: Lusztig 2003 §13.2 defines “bound” and “bounded”, Lusztig 2003 Lemma 13.3 treats finite groups, and Lusztig 2003 Conjecture 13.4 asserts that in general \(N_L(W)=\max_IL(w_I)\) (with \(I\) running over the subsets for which \(W_I\) is finite) is a bound ([[lusztig-conjecture-13-4]]). In 2020, among four open problems on Iwahori–Hecke algebras, Lusztig listed “does some bound exist” separately as Problem (b), noting that it is obvious for finite groups and known for affine Weyl groups (Lusztig 2020 §2). Hu's paper calls boundedness in finite rank a long-standing open conjecture (Hu arXiv:2309.00593 §1). Theorem 1.3 of Chen–Hu answers Problem (b) in the affirmative (the paper mentions the problem in Remark 1.2; [[lusztig-problem-existence]]).

### What boundedness supports

Chen–Hu write in their introduction that boundedness is the foundation of much of the research on KL cells and cell representations (Chen–Hu v10 §1.1). Specifically:

- **The \(a\)-function and leading coefficients.** From §13.6 on, Lusztig 2003 assumes boundedness; only then can one define, for each \(z\), the integer \(a(z)\) and the leading coefficients \(\gamma_{x,y,z^{-1}}\) of the KL structure constants \(h_{x,y,z}\) (Lusztig 2003 §13.6).
- **Conjectures P1–P15.** These 15 conjectures on the \(a\)-function and cells presuppose boundedness, but do not require the bound to be \(N_L(W)\) (Lusztig 2003 §14.1). For equal parameters they have been proved under the boundedness assumption, using KL positivity, which was proved by Elias–Williamson (Lusztig 2003 §15); the quasisplit case likewise holds under the boundedness assumption (Lusztig 2003 §16). See [[lusztig-p1-p15]].
- **The asymptotic Hecke algebra \(J\).** The definition of \(J\) requires boundedness and P1–P15 (Lusztig 2003 §18.1); Problem (c) of Lusztig 2020 (whether the multiplication of \(J\) is associative) is posed on the assumption that Problem (b) holds. See [[asymptotic-ring-j]].
- **The lowest two-sided cell.** For equal parameters, Xi proved that if Lusztig 2003 Conjecture 13.4 holds, then the lowest two-sided cell exists, and gave a description of it (Xi 2012 Theorem 1.5); Xie extended this to general weights (Xie 2017 Theorem 2.1, as cited in Chen–Hu v10 §1.1); for equal parameters, Hu proved that the existence of some bound suffices (Hu arXiv:2309.00593 Corollary 2.14). Hu also pointed out that, under boundedness, every irreducible representation is a quotient of the cell representation given by a unique two-sided cell (Hu arXiv:2309.00593 Proposition 2.13). See [[cells]], [[lowest-two-sided-cell]].

After Chen–Hu, the assumption of boundedness above is satisfied by all systems of finite rank. Combining this directly with published results gives: Coxeter groups of finite rank with equal parameters satisfy P1–P15 (Lusztig 2003 §15) and have a lowest two-sided cell (Hu arXiv:2309.00593 Corollary 2.14). The introduction of the paper lists these conditional results, but does not state the combined conclusions as a theorem. As the authors say after Theorem 1.3, in many situations what is really needed is the existence of a bound rather than its explicit value (Chen–Hu v10 §1.1).

### Previously known cases

For finite \(W\), \(N_L(W)\) is a bound (Lusztig 2003 Lemma 13.3; [[finite-type-known]]). For infinite \(W\), the known results listed in Chen–Hu v10 §1.1 all prove the optimal bound \(N_L(W)\), but each covers only one class of groups:

- affine Weyl groups: \(L=\ell\) was proved by Lusztig 1985; the remark below Lusztig 2003 Conjecture 13.4 points out that the same proof works in the weighted case ([[lusztig-1985-affine]]);
- right-angled Coxeter groups (\(m_{st}\in\{2,\infty\}\)), \(L=\ell\): Belolipetsky 2004;
- complete Coxeter graph (\(m_{st}\ge3\) for any two generators), \(L=\ell\): Xi 2012 ([[xi-2012-complete-graph]]); arbitrary positive weights: Shi–Yang 2016 ([[shi-yang-2016-weighted-complete]]);
- rank 3, \(L=\ell\): Zhou 2013 ([[zhou-2013-rank-three]]); arbitrary positive weights: Gao 2022;
- weighted universal Coxeter groups (\(m_{st}=\infty\) for \(s\ne t\)): Shi–Yang 2015;
- no label 3, arbitrary positive weights: Li–Shi 2019 ([[li-shi-2019-no-three]]).

The proof in the affine case uses alcove geometry (Lusztig 1985 §7). The proofs of Xi, Zhou, Shi–Yang and Li–Shi instead analyze the combinatorics of reduced expressions for the given class of graphs, relying on local forbidden-prefix lemmas that involve only three or four generators ([[forbidden-prefix-lemmas]]); the introduction of Li–Shi 2019 says outright that its argument proceeds case by case (“case-by-case”). The arguments for different classes of graphs are independent of one another and cannot be pieced together into a general result.

### What is new in this paper

- **Scope.** The conclusion holds simultaneously for all Coxeter groups of finite rank and all positive weight functions, with no restriction on the Coxeter graph, the type or the weights. Before this, it was not even known in general that “some bound exists”. The price is that the bound is not optimal.
- **Method.** Instead of analyzing the combinatorics of reduced expressions, the paper translates the “deletions” in Hecke multiplication into root hyperplanes in the geometric representation, proves that the hyperplanes corresponding to the deletions can be chosen to intersect pairwise in the interior of the Tits cone (Theorem 1.4), and then uses Ramsey's theorem and the rank of a Gram matrix to prove that the size of such a family of hyperplanes is uniformly bounded (Theorem 1.5). The authors point out that Theorem 1.4 and the definition of intersecting sets are both independent of the weight function, and that Ramsey's theorem simplifies the problem considerably (Chen–Hu v10 §1.2).
- **Finite rank is used in only three places**: \(\max_sL(s)\) exists; the dimension \(|S|\) of the geometric representation is finite; only finitely many inner products of roots occur in \((-1,1)\) (Chen–Hu v10 Lemma 2.6). The argument uses no special combinatorics of any class of graphs.
- **Compatibility with the classical cases.** In an affine Weyl group, pairwise intersecting hyperplanes are exactly affine hyperplanes with pairwise distinct directions, and the paper thereby recovers the bound of Lusztig 1985; finite type and hyperbolic type of rank 3 also give the optimal bound (Chen–Hu v10 §5.1–5.3).

## Outline of the proof

In §1.2 the paper reduces Theorem 1.3 to two theorems that are independent of the weight function: Theorem 1.4 (every deletion sequence gives an intersecting set of the same size) and Theorem 1.5 (the sizes of intersecting sets are uniformly bounded). §2 sets up the geometric language, §3 proves Theorem 1.4, §4 proves Theorem 1.5, §5 discusses special cases and gives an example with \(N'(W)>N(W)\) (Example 5.3), and the two appendices are reformulations supplied by referees. The whole proof can be divided into six steps:

1. **Reduction to the number of deletions** (§1.2): by the deletion expansion (1.2), \(\deg_vf_{x,y,z}\le pL_m\), where \(p\) is the number of deletions satisfying the length-decreasing condition (1.3) and \(L_m=\max_sL(s)\). It suffices to prove that \(p\) is uniformly bounded.
2. **Translation into chambers and walls** (§2.1, §2.3): a reduced word for \(y\) is a gallery from \(xC\) to \(xyC\); the \(n\)-th deletion corresponds to a wall \(H_n\) crossed by the gallery, and the length-decreasing condition becomes “\(H_n\) separates \(x_1C\) and \(e_{n-1}C\)” (Lemma 2.15).
3. **Intersecting sets** (§2.2): families of walls that intersect pairwise in the interior of the Tits cone; two walls intersect inside the cone if and only if the two corresponding reflections generate a finite dihedral group (Lemma 2.5).
4. **Deletions produce intersecting sets** (§3): maintaining five invariants, construct \(\mathfrak Q_1,\dots,\mathfrak Q_p\) step by step (Theorem 3.1). The key ingredients are the repair construction of §3.1 and Proposition 3.11. This gives Theorem 1.4.
5. **Intersecting sets are uniformly bounded** (§4): Ramsey's theorem together with the rank of a Gram matrix gives \(|\mathfrak Q|<R(|S|+2;m)\), which is Theorem 1.5.
6. **Assembly** (§1.2): \(p\le N'(W)\), so \(\deg_vf_{x,y,z}\le N'(W)L_m=N'_L(W)\); then Lusztig 2003 Lemma 13.5 gives the boundedness of \(a\).

Steps 2–5 depend only on \((W,S)\); the weight function appears only in Steps 1 and 6.

### Step 1: reduction to the number of deletions

Fix \(x,y\) and a reduced expression \(y=s_1\cdots s_k\), and expand \(T_xT_y=T_xT_{s_1}\cdots T_{s_k}\) one letter at a time from left to right. By the [[hecke-multiplication-rule|multiplication rule]], when the current element \(u\) meets the letter \(s\): if \(us>u\), it can only move to \(us\); if \(us<u\), it can move to \(us\), or it can “delete” this letter, staying at \(u\) and picking up the factor \(\xi_s=v^{L(s)}-v^{-L(s)}\). Writing \(i_1<\cdots<i_p\) for the deleted positions, one obtains (Chen–Hu v10 equation (1.2))

\[
T_xT_y=\sum_I\xi_I\,T_{z_I},\qquad \xi_I=\prod_{n=1}^{p}\bigl(v^{L(s_{i_n})}-v^{-L(s_{i_n})}\bigr),
\]

where \(z_I\) is the element obtained from \(xs_1\cdots s_k\) by omitting the deleted letters, and the sum runs only over the sequences that satisfy the length-decreasing condition (Chen–Hu v10 equation (1.3)): every deletion takes place at a right descent of **the current element at that moment**. Since \(L(s)>0\), a sequence of length \(p\) satisfies \(v^{-pL_m}\xi_I\in\mathbb Z[v^{-1}]\). So it suffices to prove that the length \(p\) of the admissible deletion sequences has an upper bound that is uniform over all \(x,y\).

The difficulty is that the length-decreasing condition is dynamic: whether a position can be deleted depends on which letters were deleted before. For example, in \(A_2\), the 1st and the 2nd letters of \(T_{st}T_{ts}\) can each be deleted, but not both. The trivial estimate \(p\le\ell(y)\) grows with \(y\) and is useless. The paper needs only the inequality \(\deg_vf\le pL_m\); in fact the leading coefficients of all terms are \(+1\) and do not cancel, and \(\deg_vf_{x,y,z}\) equals exactly the maximum, over the deletion sequences reaching \(z\), of the sum of the weights of the deleted letters ([[deletion-expansion]], [[deletion-sequence]]).

### Step 2: chambers, walls and the length-decreasing condition

The geometric representation \(V\) has the simple roots \(\{\alpha_s\}_{s\in S}\) as a basis and carries the bilinear form \(B(\alpha_s,\alpha_t)=-\cos(\pi/m_{st})\) (taken to be \(-1\) when \(m_{st}=\infty\)); each \(s\) acts as a reflection with respect to \(B\) ([[geometric-representation]]). In the dual space \(V^*\), each positive root \(\alpha\) gives a hyperplane \(H_\alpha\); the set of all of them is denoted \(\mathfrak P\), and they are in bijection with the reflections ([[root-hyperplanes]]). The translates \(wC\) of the fundamental chamber \(C=\{f:\langle f,\alpha_s\rangle>0\ \forall s\}\) are in bijection with the elements of \(W\); the union \(U\) of their closures is a convex cone, called the Tits cone, and its interior is denoted \(U^\circ\) ([[chambers-tits-cone]]). Lemma 2.2 provides the dictionary between algebra and geometry: the number of walls separating \(xC\) and \(yC\) equals \(\ell(y^{-1}x)\); \(xs<x\) if and only if the wall \(xH_{\alpha_s}\) separates \(C\) and \(xC\) ([[chamber-distance]]).

Thus a reduced word \(y=s_1\cdots s_k\) gives a gallery \(xC\to xs_1C\to\cdots\to xyC\) whose walls are pairwise distinct. §2.3 introduces notation: \(x_n=xs_1\cdots s_{i_n-1}\) is the position just before step \(i_n\) when no letter is deleted; \(\sigma_n=x_ns_{i_n}x_n^{-1}\) is the reflection in the wall \(H_n\) crossed at step \(i_n\); \(e_n=\sigma_n\cdots\sigma_1\). Each time a deletion occurs, the actual multiplication path “folds back” at the corresponding wall. Let \(x'_n\) be the current element after the first \(n-1\) deleted letters have been removed, just before the \(i_n\)-th letter is read, i.e. the right-hand side of (1.3); \(e_{n-1}\) unfolds the first \(n-1\) folds and satisfies \(e_{n-1}x'_n=x_n\), and the fundamental chamber \(C\) is moved accordingly to \(e_{n-1}C\). The length-decreasing condition thereby becomes a purely geometric statement ([[chamber-path]]):

- Lemma 2.14: \(x_1C\) and \(x_nC\) lie on the same side of \(H_n\), and \(x_ns_{i_n}C\) lies on the other side;
- Lemma 2.15: \(H_n\) separates \(x_1C\) and \(e_{n-1}C\); this is the geometric form of (1.3);
- Corollary 2.16: \(x_1C\) and \(e_nC\) lie on the same side of \(H_n\) (because \(\sigma_n\) swaps \(e_{n-1}C\) and \(e_nC\)).

These three facts are the entire geometric input of the inductive construction in §3.

### Step 3: intersecting sets and the dihedral criterion

For \(A,B\subseteq V^*\) write \(A\mathbin{\overset{\circ}{\cap}}B=A\cap B\cap U^\circ\). A family of walls \(\mathfrak Q\subseteq\mathfrak P\) is called an **intersecting set** if any two of its walls intersect in \(U^\circ\) (Chen–Hu v10 Definition 2.7, Definition 2.8; [[pairwise-intersection]], [[intersecting-set]]). This is only a pairwise condition; the family as a whole is not required to have a common point. The tool for testing it is Lemma 2.5 ([[dihedral-criterion]]): two distinct walls \(P,Q\) satisfy \(P\mathbin{\overset{\circ}{\cap}}Q\ne\varnothing\) if and only if \(|B(\alpha_P,\alpha_Q)|<1\), if and only if the reflections \(\sigma_P,\sigma_Q\) generate a finite dihedral group. Its proof uses Lemma 2.3: the stabilizer of a point of \(U\) is finite if and only if the point lies in \(U^\circ\) ([[finite-stabilizer]]).

Two examples give a sense of the scale of this notion. For a spherical subset \(I\), the \(\ell(w_I)\) walls of \(W_I\) all contain the face \(C_I\), and the stabilizer of a point of \(C_I\) is the finite group \(W_I\), so these walls form an intersecting set, and \(N'(W)\ge N(W)\). In the infinite dihedral group, the product of any two distinct reflections has infinite order, so no two walls intersect, and a maximal intersecting set consists of a single wall. §2.2 also prepares some tools from convex geometry (Lemmas 2.10–2.13; [[separation-lemmas]]), the most frequently used of which is Lemma 2.12: if four points of the cone lie exactly in the four “quadrants” cut out by \(P\) and \(P'\), then \(P\mathbin{\overset{\circ}{\cap}}P'\ne\varnothing\).

### Step 4: Theorem 1.4, deletions produce intersecting sets

**Theorem 1.4.** Let \(y=s_1\cdots s_k\) be a reduced expression and let \(1\le i_1<\cdots<i_p\le k\) satisfy (1.3). Then there exists an intersecting set of size \(p\) ([[chen-hu-thm-1-4]]).

The most natural candidate is the set \(\{H_1,\dots,H_p\}\) of walls crossed at the deleted steps, but in general these walls do not intersect pairwise: already in affine \(\widetilde A_2\) two parallel walls occur (see the worked example on the [[repair-construction|repair construction]] page). The paper instead proves a stronger statement that can be carried through an induction (Theorem 3.1; [[induction-invariants]]): for each \(n\le p\) there exists \(\mathfrak Q_n\subseteq\mathfrak P\) satisfying

- \(\mathbf C(n)\): \(|\mathfrak Q_n|=n\);
- \(\mathbf I(n)\): \(\mathfrak Q_n\) is an intersecting set;
- \(\mathbf H(n)\): \(H_n\in\mathfrak Q_n\);
- \(\mathbf S(n)\): every wall of \(\mathfrak Q_n\) separates \(x_1C\) and \(x_ns_{i_n}C\);
- \(\mathbf U(n)\): no wall of \(\mathfrak Q_n\) separates \(x_1C\) and \(e_nC\).

Only \(\mathbf C(p)\) and \(\mathbf I(p)\) are used in the end; the other three are bookkeeping of positions that lets the induction continue (Remark 3.2 explains the five letters: cardinality, intersecting, \(H_n\), separate, unilateral). For \(n=1\) the only possible choice is \(\mathfrak Q_1=\{H_1\}\), and the five properties follow from Remark 2.9, Lemma 2.14 and Corollary 2.16.

**Why the new wall meets the old ones.** Let \(P\in\mathfrak Q_{n-1}\). By \(\mathbf U(n-1)\) and Lemma 2.15, \(x_1C\) and \(e_{n-1}C\) lie on the same side of \(P\) and on opposite sides of \(H_n\); in particular \(H_n\notin\mathfrak Q_{n-1}\) (Lemma 3.3(1)), so the newly added wall is indeed new. By \(\mathbf S(n-1)\), \(P\) separates \(x_1C\) and \(x_nC\) (Lemma 3.3(3)); \(H_n\) is the only wall separating the adjacent chambers \(x_nC\) and \(x_ns_{i_n}C\), and \(P\ne H_n\), so \(P\) does not separate them (Lemma 3.3(2)); and by Lemma 2.14, \(x_1C\) and \(x_nC\) lie on the same side of \(H_n\). These chambers therefore lie in the four quadrants cut out by \(P\) and \(H_n\), so Lemma 2.12 gives \(P\mathbin{\overset{\circ}{\cap}}H_n\ne\varnothing\) (Lemma 3.4). This is how the length-decreasing condition enters the construction: through Lemma 2.15.

**The repair construction.** Adding \(H_n\) directly to \(\mathfrak Q_{n-1}\) may break \(\mathbf U(n)\), because \(\mathfrak Q_{n-1}\) may contain walls that separate \(x_1C\) and \(e_nC\). The paper's remedy is to reflect these walls in \(H_n\) (Chen–Hu v10 §3.1, equations (3.1)–(3.2); [[repair-construction|repair construction]]): let \(\mathfrak A_0\) be these bad walls; \(\sigma_n(\mathfrak A_0)\) may fail to intersect some of the remaining walls, which form \(\mathfrak A_1\) and must be reflected as well; this propagates until some layer is empty. Let \(\mathfrak A=\bigsqcup_i\mathfrak A_i\) and \(\mathfrak B=\mathfrak Q_{n-1}\setminus\mathfrak A\), and set

\[
\mathfrak Q_n=\sigma_n(\mathfrak A)\cup\mathfrak B\cup\{H_n\}.
\]

The paper stresses that reflecting only \(\mathfrak A_0\) is not enough; every propagation layer is forced by \(\mathbf U(n)\) and \(\mathbf I(n)\). The verification has three parts: \(\mathbf C(n)\) comes from Lemma 3.3(1) and Lemma 3.8 (the three parts are pairwise disjoint); \(\mathbf I(n)\) comes from the closure definition of \(\mathfrak A\) (Lemma 3.9) together with Lemma 3.4 and Lemma 3.10 (the reflection fixes \(H_n\) and preserves intersection); \(\mathbf S(n)\) and \(\mathbf U(n)\) are checked in three cases, \(P=H_n\), \(P\in\mathfrak B\) and \(P\in\sigma_n(\mathfrak A)\): the first two are direct, and the third needs Proposition 3.11.

**Proposition 3.11** ([[prop-3-11]]). Let \(\mathfrak B_\sigma\) consist of the walls that, once reflected, would separate \(x_1C\) and \(e_nC\), i.e. the \(P\in\mathfrak Q_{n-1}\) such that “\(\sigma_nP\) separates \(x_1C\) and \(e_nC\)”. The proposition asserts \(\mathfrak B_\sigma\subseteq\mathfrak B\): the propagation never drags in a wall that must not be reflected. That the first layer causes no conflict is easy (Lemma 3.6). The difficulty lies in the propagation layers: \(\mathfrak A_i\) (\(i\ge1\)) is forced to be reflected only for the sake of intersection, a reason that has nothing to do with \(\mathbf U(n)\). The proof (§3.4) takes a chain \(P_0\in\mathfrak A_0,\dots,P_i\in\mathfrak A_i\) whose consecutive terms satisfy \(\sigma_nP_j\mathbin{\overset{\circ}{\cap}}P_{j+1}=\varnothing\) (equation (3.4)), uses Lemmas 3.12–3.14 to track the positions of the intersection points along the chain relative to \(H_n\), and finally derives a contradiction from Lemma 2.11. The paper calls this proof “much more involved than all the above lemmas”; it is the technical core of Theorem 1.4.

Taking \(\mathfrak Q=\mathfrak Q_p\) gives Theorem 1.4. The whole construction uses only the convexity of \(U^\circ\), the linear algebra of reflections and the relative positions of chambers, and is independent of the weight function.

### Step 5: Theorem 1.5, Ramsey's theorem and the Gram matrix

**Theorem 1.5.** For a fixed \((W,S)\) of finite rank there is a constant \(M\) such that every intersecting set satisfies \(|\mathfrak Q|\le M\) ([[chen-hu-thm-1-5]]).

The proof (§4; [[ramsey-gram]]) has three steps.

1. **Finitely many colors.** The set \(\mathcal{C}ol=\{B(\alpha,\beta):\alpha,\beta\in\Phi^+,\ |B(\alpha,\beta)|<1\}\) is finite; say it has \(m\) elements (Chen–Hu v10 Lemma 2.6, from Björner–Brenti 2005 Proposition 4.5.5; [[finite-cosine-set]]).
2. **Coloring and Ramsey's theorem.** Regard \(\mathfrak Q\) as the vertex set of a complete graph and color the edge \(PQ\) with \(B(\alpha_P,\alpha_Q)\), which lies in \(\mathcal{C}ol\) by Lemma 2.5. If \(|\mathfrak Q|\ge R(|S|+2;m)\), Ramsey's theorem (Chen–Hu v10 Theorem 4.1; [[ramsey-theorem]]) yields \(q=|S|+2\) walls whose roots have one and the same pairwise inner product \(a\in(-1,1)\).
3. **The rank of the Gram matrix.** The Gram matrix of these \(q\) roots is \((1-a)I+aJ\) (with \(J\) the all-ones matrix), whose eigenvalues are \(1-a>0\) (with multiplicity \(q-1\)) and \(1+(q-1)a\), so its rank is at least \(q-1=|S|+1\). But all these roots lie in a space of dimension \(\dim V=|S|\), and the rank of a family of vectors is at least the rank of its Gram matrix, a contradiction.

Hence \(|\mathfrak Q|<R(|S|+2;m)\), where \(|S|\) and \(m\) depend only on \((W,S)\). The argument uses only the two facts “finitely many colors” and “finite dimension”; it uses none of the additional structure of the construction in Theorem 1.4, and it does not distinguish whether or not an intersecting set comes from a deletion sequence.

### Step 6: assembly, and where the constant comes from

Let \(N'(W):=\max\{|\mathfrak Q|:\mathfrak Q\text{ is intersecting}\}\). By Theorem 1.5 it is finite, and \(N'(W)\le R(|S|+2;m)-1\). For any admissible deletion sequence, Theorem 1.4 gives \(p\le N'(W)\), so

\[
\deg_vf_{x,y,z}\ \le\ pL_m\ \le\ N'(W)\,L_m=:N'_L(W),
\]

which is Theorem 1.3 (Chen–Hu v10 §1.2; [[intersecting-invariant|\(N'(W)\) and \(N'_L(W)\)]]). Then, by Lusztig 2003 Lemma 13.5, the degree of \(h_{x,y,z}\) is also at most \(N'_L(W)\), i.e. \(a(z)\le N'_L(W)\) ([[a-function-vs-degree]]).

**Why this constant is in general not the optimal bound.** Every bound is at least \(N_L(W)\), so \(N_L(W)\le N'_L(W)\). On the way from deletion sequences to \(N'_L(W)\) there are two relaxations:

- **Relaxing the weights.** The true degree is the weight sum \(\sum_nL(s_{i_n})\) of the deleted letters, which is enlarged to \(pL_m\). For example, take \(B_2\) with \(L(s)=1\), \(L(t)=2\): \(N'(W)=N(W)=4\) (Chen–Hu v10 §5.1), but \(N'_L(W)=8>6=N_L(W)\).
- **Relaxing realizability.** Theorem 1.5 controls all intersecting sets, not only those produced by deletion sequences. Example 5.3 has an intersecting set of size 7 while \(N(W)=6\), so for equal parameters \(N'(W)\ge7>6\) ([[example-5-3]]). LeanProver's finite-state certificate shows that in this example every expansion path deletes at most 6 times ([[example-5-3-certificate]], a computer-assisted proof by LeanProver), so that intersecting set of size 7 does not come from any deletion sequence.

Moreover, the explicit estimate \(R(|S|+2;m)\) is far larger than \(N'(W)\) itself. For example, in affine \(\widetilde A_2\) one has \(N'(W)=3\), whereas the estimate gives the two-color Ramsey number \(R(5,5)\), whose exact value is still unknown. It serves only to establish finiteness.

### Dependencies at a glance

- Theorem 1.3 is assembled from equations (1.2)–(1.3), Theorem 1.4 and Theorem 1.5 (§1.2); “the \(a\)-function is bounded” additionally uses Lusztig 2003 Lemma 13.5.
- Theorem 1.4 is the case \(n=p\) of Theorem 3.1.
- Theorem 3.1: the case \(n=1\) uses Remark 2.9, Lemma 2.14 and Corollary 2.16; in the induction step, \(\mathbf C(n)\) uses Lemma 3.3 and Lemma 3.8, \(\mathbf I(n)\) uses Lemmas 3.4, 3.9 and 3.10 (Lemma 3.4 in turn uses Lemma 2.12 and Lemma 2.15), and \(\mathbf S(n)\) and \(\mathbf U(n)\) use Proposition 3.11.
- Proposition 3.11 uses Lemmas 3.5–3.7 (Lemma 3.5 uses Lemma 2.13), Lemmas 3.12–3.14 and Lemma 2.11.
- Theorem 1.5 uses Lemma 2.5, Lemma 2.6 and Ramsey's theorem (Theorem 4.1).
- The geometric dictionary: Lemma 2.15 uses Lemma 2.2 and Lemma 2.14; Lemma 2.5 uses Lemma 2.3.

### Special cases, Example 5.3 and the two appendices

§5 compares \(N'(W)\) with \(N(W)\) for equal parameters \(L=\ell\) ([[chen-hu-special-cases]]). Since every upper bound of the \(a\)-function is at least \(N(W)\), one always has \(N'(W)\ge N(W)\). For the following three classes the paper explains why \(N'(W)\le N(W)\), noting that some details are omitted:

- finite type: \(|\mathfrak P|=|\Phi^+|=N(W)\) (§5.1);
- affine type: walls correspond to affine hyperplanes \(L_{\alpha,k}\), and two walls intersect in \(U^\circ\) if and only if their directions differ, so \(|\mathfrak Q|\le|\Phi_0^+|=N(W)\) (§5.2);
- hyperbolic type of rank 3: walls correspond to lines in the hyperbolic plane, angles of intersection can only be of the form \(k\pi/N\), and the fact that the angle sum of a hyperbolic triangle is less than \(\pi\) yields an estimate for the gaps between angles (equation (5.1)), whence \(|\mathfrak Q|\le N(W)\) (§5.3).

Remark 5.2 states that, after more detailed verification, the method also gives \(N_L(W)\) in these three classes for arbitrary weight functions; the details are omitted.

**Example 5.3** (§5.4) is the only example in the paper that goes the other way. The Coxeter graph has \(s_1\)–\(s_2\) labeled 6 and \(s_2\)–\(s_3\), \(s_2\)–\(s_4\) labeled 3, and the remaining generators commute. \(N(W)=6\), attained by \(\{s_2,s_3,s_4\}\cong A_3\) (\(\{s_1,s_2\}\cong I_2(6)\) attains 6 as well). The inner products of \(\alpha_1\) with the six positive roots of \(A_3\) take only the values \(0\) and \(-\sqrt3/2\), so \(H_{\alpha_1}\) meets each of the six walls of \(A_3\), and the seven walls form an intersecting set. Remark 5.4 points out that such an outside wall, meeting all the walls of a maximal finite block, does not exist in the affine case.

**Appendix A** (from an anonymous referee) uses Lemma A.1 to rewrite the length-decreasing condition as an ascending path \(xy<xt_{i_1}y<\cdots<xt_{i_1}\cdots t_{i_p}y\) in the Bruhat graph, where \(t_i=s_1\cdots s_{i-1}s_is_{i-1}\cdots s_1\) ([[appendix-a-bruhat-paths]], [[bruhat-graph]]). **Appendix B** (with a proof mostly due to another referee) contains Theorem B.1, which asserts: every term \(f_zT_z\) in the expansion of \(T_xT_y\) corresponds to a 2-spherical set of roots \(\mathcal Q_z\subseteq N(y)\cap N(z)\) with \(|\mathcal Q_z|=\deg f_z\) (counting each \(\xi_s\) as degree one). The proof is by induction on \(\ell(y)\) and uses the dominance order on roots in place of chamber geometry ([[appendix-b-theorem]], [[two-spherical-set]], [[dominance-order]]). It is a root-system version of Theorem 1.4, and it locates the intersecting set inside the intersection of two [[inversion-set|inversion sets]].

## Main results

- **Theorem 1.3** (§1.1): every positively weighted Coxeter group of finite rank has the bound \(N'_L(W)=N'(W)\max_sL(s)\); corollary: the \(a\)-function is bounded (abstract).
- **Theorem 1.4** (§1.2, proved in §3): an admissible deletion sequence of length \(p\) gives an intersecting set of size \(p\); the statement is independent of the weight function.
- **Theorem 1.5** (§1.2, proved in §4): the sizes of intersecting sets are uniformly bounded, \(|\mathfrak Q|<R(|S|+2;m)\).
- **Theorem 3.1** (§3): a strengthened version of Theorem 1.4 with the invariants \(\mathbf C,\mathbf I,\mathbf H,\mathbf S,\mathbf U\); for the construction see §3.1, equations (3.1)–(3.2).
- **Proposition 3.11** (stated in §3.3, proved in §3.4): \(\mathfrak B_\sigma\subseteq\mathfrak B\), the key to closing the induction.
- **Lemma 2.5** (§2.1): two walls intersect in \(U^\circ\) if and only if \(|B(\alpha_P,\alpha_Q)|<1\), which reduces the geometric condition to finite dihedral groups.
- **§5.1–5.3**: \(N'(W)=N(W)\) for finite type, affine type and hyperbolic type of rank 3 with equal parameters (some details omitted). **Remark 5.1**: in hyperbolic rank 3, if \(|\mathfrak Q|=N(W)\) then the lines of \(\mathfrak Q\) must be concurrent; this already fails for \(\widetilde A_2\) (e.g. the three lines bounding the fundamental alcove). **Remark 5.2**: after more detailed verification, the method gives the conjectured bound \(N_L(W)\) in the finite, affine and rank-3 cases for arbitrary weights (details omitted).
- **Example 5.3 and Remark 5.4** (§5.4): a rank-4 example with \(N'(W)\ge7>6=N(W)\), showing that the paper's method by itself does not reach the optimal bound.
- **Lemma A.1** (Appendix A) and **Theorem B.1** (Appendix B): two reformulations supplied by referees.
- **Remark 1.2**: Problem (b) of Lusztig 2020 conjectures that some bound exists, without specifying \(N_L(W)\); Theorem 1.3 answers it in the affirmative.

## Limitations and open questions

Write \(b(W)=\max_{x,y,z}\deg_vf_{x,y,z}\) for the smallest bound. It is now known that

\[
N_L(W)\ \le\ b(W)\ \le\ N'_L(W).
\]

The left-hand inequality is the trivial lower bound (obtained from the expansion of \(T_{w_I}^2\)), and the right-hand one is Theorem 1.3. Lusztig 2003 Conjecture 13.4 asserts equality on the left ([[bound-hierarchy]]). Chen–Hu do not prove it in any new case; the equalities \(N'(W)=N(W)\) in §5 all recover known results by the new method. For the full statement of the optimal-bound conjecture and the meaning of each of its symbols, see the [problem guide](#/problem). Beyond this, the following questions remain:

- **The optimal bound (update, November 2026).** Equality on the left was later proved: Qiyue Tang's preprint (hexagon:2611.00210, not refereed) proves Lusztig 2003 Conjecture 13.4, and the Lean formalization of this site follows that proof (with one part replaced by a direct induction), verifies it completely and is certified by comparator ([[lusztig-conjecture-13-4]]). So \(b(W)=N_L(W)\); Chen–Hu's Theorem 1.3 is a premise of that proof. See [The proof of the sharp bound](#/sharp-guide) for how the proof goes.
- **P1–P15 are still conjectures in the general unequal-parameter case.** Theorem 1.3 removes only the hypothesis of “boundedness”. The proof for equal parameters relies on KL positivity (Lusztig 2003 §15.1), whereas for unequal parameters the leading coefficients of the KL structure constants can be negative, for example in \(I_2(4)\) with \(L(s_2)>L(s_1)\) (Lusztig 2003 §13.11). In these cases the associativity of \(J\) remains open as well.
- **The exact value of \(N'(W)\).** The paper does not determine \(N'(W)\); even in Example 5.3 it is only known that \(N'(W)\ge7\).
- **Possible directions for improvement.** Count only the intersecting sets that deletion sequences can actually produce; weight the walls to replace \(pL_m\); replace the crude Ramsey estimate by a finer argument ([[open-directions]], all of them unverified ideas). LeanProver approaches the problem from the other side and has proved a necessary condition for the optimal-bound conjecture ([[sandwich-necessary]]).
