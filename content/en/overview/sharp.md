Qiyue Tang, *Lusztig's sharp bound for Hecke algebras*, preprint hexagon:2611.00210 (not refereed). This preprint gives a proof of Lusztig's sharp bound conjecture (Lusztig 2003 Conjecture 13.4, Conjecture 1.1 in the paper of Chen–Hu). The Lean formalization of this site follows this proof, with one part replaced by a shorter direct induction, and the result is certified by comparator. This page explains the proof: what its steps are, what each step does and why it is needed, and the shorter argument.

## The result and its status

Let \((W,S,L)\) be a positively weighted Coxeter group of finite rank, and write \(T_xT_y=\sum_zf_{x,y,z}T_z\) ([[structure-constants-f]]). Then

\[
\max_{x,y,z\in W}\deg_vf_{x,y,z}\;=\;N_L(W)\;=\;\max\{L(w_I)\mid I\subseteq S,\ W_I\ \text{finite}\}.
\]

In other words, \(N_L(W)\) is a bound, and it is the least bound ([[sharp-bound-theorem|the sharp bound theorem]]). This is exactly the conjecture of the [problem guide](#/problem). By Lusztig 2003 Lemma 13.5 and its converse (both certified in Lean on this site), the same number is also the maximal degree of the structure constants of the Kazhdan–Lusztig basis, so the [[a-function|\(a\)-function]] satisfies \(a(z)\le N_L(W)\), with equality for some \(z\) ([Lean item](#/lean/item/a-function)).

**How this site states the result.** The theorem is proved in Lean and certified by comparator ([Lean item](#/lean/item/sharp-bound)). The proof follows Tang's preprint, with the part of the argument leading to Proposition 5.5 replaced by a direct induction found during the formalization for this site (the section “The short argument” below). No errors were found in the parts that follow Tang. In the replaced part, all statements are now certified by comparator: Propositions 4.6, 5.1 and Theorem 5.4 are proved by the short argument, and Lemmas 4.5, 5.2 and the existence part of Lemma 5.3 are proved separately. Lean confirms these statements; of the paper's own proofs, only those of Lemma 4.5 and of the existence part of Lemma 5.3 are formalized, and we make no judgement about the others. The “greatest common suffix” part of Lemma 5.3 is not formalized. The result is at present verified by the formalization, not settled by published literature.

**What the proof depends on.** Only on Chen–Hu's Theorem 1.3: it guarantees that some bound exists, hence that there is a least bound \(D\) ([[chen-hu-main-theorem]]). From then on the proof works only in the standard basis \(T_w\): it uses neither the Kazhdan–Lusztig basis nor any positivity conjecture, and it treats all positive weight functions alike. So only the two papers together give a complete proof: Chen–Hu say “there is a bound”, and Tang says “the least bound is \(N_L(W)\)”.

## Why it matters

That \(N_L(W)\) cannot be made smaller has long been known: the coefficient of \(T_{w_I}\) in \(T_{w_I}T_{w_I}\) has degree exactly \(L(w_I)\) ([[nlw-lower-bound|\(N_L(W)\) cannot be smaller]], [[longest-element-square|the expansion of \(T_{w_I}^2\)]]). Lusztig conjectured that it is exactly enough, and Xi had separately raised the same question for equal parameters. Chen–Hu proved that there is some bound \(N'_L(W)\), but in Chen–Hu's Example 5.3 this bound is strictly larger than \(N_L(W)\) ([[example-5-3]]). So after Chen–Hu the question changed from “is there a bound?” to “what is the best bound?”. The highest of the [[bound-hierarchy|three levels]] now holds as well.

This matters in two ways. First, it determines the maximum of the \(a\)-function: \(\max_za(z)=N_L(W)\), a number determined by the finite parabolic subgroups alone. Second, the results listed in the [problem guide](#/problem) that assume Lusztig 2003 Conjecture 13.4 (for example Xi's description of the lowest two-sided cell, see [[lowest-two-sided-cell]]) are therefore no longer conditional; these consequences themselves are not formalized on this site. Lusztig's conjectures P1–P15 remain open in the general case of unequal parameters ([[lusztig-p1-p15]]): the sharp bound is only one of the assumptions they need.

## The proof at a glance

Let \(D\) be the actual maximal degree. First find a **closed** coefficient \(f_{a,y,y}\) (the second and third indices are equal) of degree \(D\), and take \(y\) as short as possible. View the expansion of \(T_aT_y\) as paths starting at \(y\); the degree \(D\) comes from a path that returns to \(y\) and makes a number of “folds” of total weight \(D\). The minimality of \(y\) forces \(y\) into a very special form: \(y=u\,w_J\), where \(w_J\) is the longest element of a finite parabolic subgroup, \(u\) is a minimal coset representative, and \(u\,w_J\,u^{-1}\) is reduced. With this form, “compressing” the action of \(T_a\) onto the coset \(uW_J\) and comparing the degrees of \(K\)-th powers gives \(D\le L(w_J)\le N_L(W)\). The other direction, \(D\ge N_L(W)\), has long been known.

## The route of the proof

The whole proof consists of five parts; the table below splits them into ten steps, each with a concept page and a Lean item.

| Step | Content | Concept page | Location in Tang | Lean item |
|---|---|---|---|---|
| A | No cancellation of leading terms | [[degree-no-cancellation]] | Lemma 2.1 | [sharp-positivity](#/lean/item/sharp-positivity) |
| B | Trace, symmetries and closed coefficients | [[closed-coefficient]] | §2, Lemma 2.2 | [sharp-trace](#/lean/item/sharp-trace), [sharp-reduction](#/lean/item/sharp-reduction) |
| C | Paths: crossings and folds | [[fold-paths]] | §2 | [sharp-paths](#/lean/item/sharp-paths) |
| D | The continuation cone and its boundary | [[cone-boundary]] | §3, Lemma 3.1 | [sharp-cone](#/lean/item/sharp-cone) |
| E | The cone is constant along a maximal path | [[maximal-path-cone]] | Lemmas 4.1–4.2 | [sharp-maximal](#/lean/item/sharp-maximal) |
| F | The boundary roots are fold roots | [[boundary-fold-roots]] | Lemmas 4.3–4.4 | [sharp-fold-roots](#/lean/item/sharp-fold-roots) |
| G | The boundary roots are simple (**short argument**) | [[boundary-simple-roots]] | Replaces Lemma 4.5 to Theorem 5.4; the statements of Propositions 4.6, 5.1 and Theorem 5.4 are certified from it | [sharp-simple](#/lean/item/sharp-simple), [4.6](#/lean/item/sharp-prop-4-6), [5.1](#/lean/item/sharp-prop-5-1), [5.4](#/lean/item/sharp-thm-5-4) |
| H | \(y=u\,w_J\) | [[tang-prop-5-5|Proposition 5.5]] | Proposition 5.5 | [sharp-prop-5-5](#/lean/item/sharp-prop-5-5) |
| I | Parabolic compression: \(D\le L(w_J)\) | [[parabolic-compression]] | §6 | [sharp-compression](#/lean/item/sharp-compression) |
| J | Lower bound: \(D\ge N_L(W)\) | [[nlw-lower-bound|\(N_L(W)\) cannot be smaller]] | Lemma 6.1 | [lower-bound](#/lean/item/lower-bound) |

The five parts are:

1. **Closed coefficients and the shortest \(y\)** (A, B): the maximal degree can be attained by a closed coefficient \(f_{a,y,y}\); take the shortest such \(y\).
2. **Paths and cones** (C, D, E): the degree of \(f_{a,y,y}\) comes from a closed path; every state the path passes through has the same continuation cone.
3. **The boundary roots are fold roots** (F): every boundary wall of the cone appears at some fold of the path. This is the first use of the fact that \(y\) is shortest.
4. **The boundary roots are simple** (G, H): so the boundary of the cone consists of simple roots only, and \(y=u\,w_J\).
5. **Compression** (I, J): comparing degrees of powers in the Hecke algebra of \(W_J\) gives \(D\le L(w_J)\). This is the second use of the fact that \(y\) is shortest.

### Step 1: the maximal degree and closed coefficients

All degree arguments rest on [[degree-no-cancellation|no cancellation of leading terms]] (Lemma 2.1): \(\xi_s=v^{L(s)}-v^{-L(s)}\) has leading coefficient \(+1\), and a structure constant is a sum of products of these \(\xi_s\) with nonnegative coefficients. So when structure constants are added, their leading terms do not cancel: the degree of a sum is the maximum of the degrees of the terms, and the degree of a product is the sum of the degrees. Every later sentence of the form “this term has such-and-such degree, so the whole has degree at least that” relies on it.

Let \(\tau(X)\) be the coefficient of \(T_e\) in \(X\). Then \(\tau(XY)=\tau(YX)\), which gives the symmetries of the structure constants \(f_{x,y,z}=f_{y,z^{-1},x^{-1}}=f_{x^{-1},z,y}\). Lemma 2.2 says: if some \(f_{x,y,z}\) has degree \(D\), then there is an \(a\) such that \(f_{a,y,y}\) has degree \(D\). The proof compares the coefficients of \(T_y\) in \(T_{x^{-1}}(T_xT_y)=(T_{x^{-1}}T_x)T_y\):

\[
\sum_zf_{x,y,z}^{\,2}=\sum_af_{x^{-1},x,a}\,f_{a,y,y}.
\]

The left-hand side has degree \(2D\) (no cancellation), and each term on the right has degree at most \(D+D\), so in some term both factors reach \(D\). A closed coefficient is needed because later \(T_a\) is applied repeatedly (taken to a power), and paths can be joined end to end only if the start and the end coincide ([[closed-coefficient]]).

### Step 2: paths and cones

Write \(a=s_m\cdots s_1\) (reduced) and, starting from the state \(y\), multiply on the left by \(s_1,\dots,s_m\) in turn. At the state \(w\), on meeting the letter \(s\), one may **cross**, and the state becomes \(sw\); when \(sw<w\) one may also **fold**: the state stays the same, and a factor \(\xi_s\) is picked up. The coefficient of \(T_z\) in \(T_aT_y\) is the sum of the contributions of all paths from \(y\) to \(z\), and since there is no cancellation, its degree is the largest **fold weight** of such a path (the sum of the \(L(s)\) over its folds). This is the mirror image of Chen–Hu's [[deletion-expansion|deletion expansion]]: Chen–Hu multiply on the right along a reduced word of \(y\), and a “deletion” there is a “fold” here ([[fold-paths]]). So \(\deg f_{a,y,y}=D\) gives a path from \(y\) back to \(y\) of fold weight \(D\), and all the geometry that follows is an analysis of this path.

Tang's **continuation cone** \(C(w)=\{c\mid\ell(wc)=\ell(w)+\ell(c)\}\) is the [[cone-types|cone type]] \(\mathcal T(w)\) of layer L2 of this site: the elements that can be appended to \(w\) on the right without shortening it. This site, Tang and Lean use the same convention \(N(w)=\{\beta>0\mid w\beta<0\}\) ([[inversion-set]]). The **boundary** \(\partial C\) of the cone consists of the walls that enclose this region of chambers: the positive roots \(\gamma=d\alpha_s\) with \(d\in C\) and the adjacent chamber \(ds\notin C\). Lemma 3.1 gives three things: each boundary root has a “witness” that separates it alone, hence \(\partial C\subseteq N(w)\) for every \(w\) with \(C(w)=C\); \(\ell(wr_\gamma)=\ell(w)-1\); and \(C\) is exactly the region enclosed by these walls, i.e. \(c\in C\) if and only if \(c^{-1}\gamma>0\) for all \(\gamma\in\partial C\) ([[cone-boundary]]). The last of these is the one used most often below: **to prove \(c\in C\), it suffices to check that \(c^{-1}\) sends no boundary root to a negative root**, that is, that no boundary wall separates the chamber \(c\) from \(e\).

Lemma 4.1 says: if \(\deg f_{x,b,c}=D\), then \(C(b)=C(c)\). The idea: let \(bs>b\), and compare the coefficients of \(T_c\) in \(T_xT_{bs}=(T_xT_b)T_s\):

\[
f_{x,bs,c}=f_{x,b,cs}+[\,cs<c\,]\;\xi_s\,f_{x,b,c}.
\]

If \(cs<c\), the second term on the right has degree \(D+L(s)>D\), contradicting the fact that \(D\) is a bound. So every right ascent of \(b\) is a right ascent of \(c\); symmetry gives the reverse direction, and proceeding step by step along reduced words shows that the two cones are equal. Lemma 4.2 applies the same argument to “the two pieces of a cut”: write \(a\) as a reduced product \(a=hk\); if \(\deg f_{k,b,d}+\deg f_{h,d,c}=D\), then \(C(b)=C(d)=C(c)\). Cutting a path of fold weight \(D\) at any state \(d\) satisfies exactly this condition, so **every state of this path has the same cone as the start** ([[maximal-path-cone]]).

### Step 3: the boundary roots are fold roots

For a fold at the state \(w\) with the letter \(s\) (\(sw<w\)), \(\eta=-w^{-1}\alpha_s\) is called the **fold root** of this fold; it lies in \(N(w)\), and \(N(sw)=N(w)\setminus\{\eta\}\). Lemma 4.3 says: if \(\gamma\in\partial C\), and \(\eta\) is the fold root of some fold of the path with \(\eta\ne\gamma\), then \(r_\gamma\eta\) is a positive root.

Lemma 4.4 follows from it: **every root of \(\partial C(y)\) is the fold root of some fold of this path**. If some boundary root \(\gamma\) is not a fold root, multiply every state of the path on the right by \(r_\gamma\). Crossings are still crossings; at each fold, by Lemma 4.3, \(s\) is still a left descent of the new state \(wr_\gamma\), so the fold is still allowed, and the weight is unchanged. This gives a path from \(yr_\gamma\) back to \(yr_\gamma\) of fold weight \(D\), i.e. \(\deg f_{a,yr_\gamma,yr_\gamma}=D\). But Lemma 3.1 says \(\ell(yr_\gamma)=\ell(y)-1\), contradicting the minimality of \(y\) ([[boundary-fold-roots]]).

All that this step passes on to the next is one sentence: for every boundary root \(\eta\) there is a \(w\) with \(C(w)=C\) such that \(w\eta=-\alpha_t\) is the negative of a simple root.

### Step 4: the boundary roots are simple

This is the centre of the proof, and the part that this site replaced. Tang's argument studies the boundary as a whole, as the simple system of a finite reflection subgroup; the argument of this site looks at one wall only, and pushes it step by step towards the identity inside a finite “room”. For details see the section “The short argument” below ([[boundary-simple-roots]]).

The conclusion: \(\partial C(y)=\{\alpha_i\mid i\in J\}\), where \(J\) is the right descent set of \(y\), and \(W_J\) is finite. Let \(u=y\,w_J\); it has no right descent in \(J\), so \(y=u\,w_J\) and \(\ell(y)=\ell(u)+\ell(w_J)\). The element \(u\) flips no \(\alpha_i\) (\(i\in J\)), so by Lemma 3.1, \(u^{-1}\in C(y)\):

\[
\ell(u\,w_J\,u^{-1})=\ell(y\,u^{-1})=\ell(y)+\ell(u)=2\ell(u)+\ell(w_J).
\]

This is Proposition 5.5 ([[tang-prop-5-5|Proposition 5.5]]).

### Step 5: compression to a finite parabolic subgroup

Write \(w=w_J\). For \(h\in W_J\) let \(p_h=f_{a,u,uh}\) and \(P=\sum_{h\in W_J}p_hT_h\), an element of the Hecke algebra of \(W_J\). Proposition 6.3 says that the action of \(T_a\) on the coset \(uW_J\) is left multiplication by \(P\) in the Hecke algebra of \(W_J\) (looking only at the part that lands back in the coset): \(f_{a,uk,uh}=\sum_{h'}p_{h'}f_{h',k,h}\).

- **Degree estimate** (Proposition 6.3, based on the estimate of Lemma 6.2 for the coefficients of \(T_uT_hT_{u^{-1}}\)): \(\deg p_h\le D-L(h)\). It comes from the expansion of \(T_yT_{y^{-1}}=T_uT_w^2T_{u^{-1}}\) and from \(\deg f_{w,w,h}=L(h)\).
- **Full support** (Lemma 6.4): equality holds for some \(h\), and the reduced words of any such \(h\) use every letter of \(J\). Otherwise \(h\in W_{I'}\) with \(I'\subsetneq J\), and then \(f_{a,u\,w_{I'},u\,w_{I'}}\) also has degree \(D\), while \(u\,w_{I'}\) is shorter than \(y\). This is the second use of the fact that \(y\) is shortest.
- **Powers** (Lemma 6.5): take \(K=\ell(w)+1\). For such an \(h\), the coefficient of \(T_w\) in \(T_h^K\) is monic of degree \(K\,L(h)-L(w)\) (when multiplying by \(h\) repeatedly, “move if the length goes up, stay if it goes down”, and within \(K\) steps one must reach the longest element). So the coefficient of \(T_w\) in \(P^K\) has degree at least \(K(D-L(h))+K\,L(h)-L(w)=KD-L(w)\).
- **Upper bound** (Proposition 6.6, Lemma 6.7): the coefficient of \(T_w\) in \(P^K\) is controlled by the coefficient of \(T_{uw}\) in \(T_a^KT_u\). By the cyclicity of the trace and since \(u\,w\,u^{-1}\) is reduced, the latter equals the coefficient of \(T_{uwu^{-1}}\) in \(T_a^K\), of degree at most \((K-1)D\): a product of \(K\) factors involves only \(K-1\) multiplications.

Together, \(KD-L(w)\le(K-1)D\), i.e. \(D\le L(w_J)\le N_L(W)\) ([[parabolic-compression]]). The role of Proposition 5.5 here is concrete: if \(u\,w\,u^{-1}\) were not reduced, \(T_uT_{(uw)^{-1}}\) would not be a single basis element, the upper bound would acquire an extra degree of up to \(D\), and the inequality would lose its content.

### Step 6: the lower bound, and conclusion

The reverse direction \(D\ge N_L(W)\) is classical: \(f_{w_I,w_I,w_I}\) is monic of degree \(L(w_I)\) (Lemma 6.1, [[nlw-lower-bound|\(N_L(W)\) cannot be smaller]]). The two directions together are the theorem. The smallest example is the infinite dihedral group \(\widetilde A_1\) with \(L=\ell\): \(D=1\), \(y=s\), \(a=s\), \(f_{s,s,s}=\xi_s\); \(u=e\), \(J=\{s\}\), \(P=T_s\), \(K=2\); the coefficient of \(T_s\) in \(T_s^2\) is \(\xi_s\), of degree \(1=KD-L(w)\), and the upper bound is \((K-1)D=1\): the two sides are equal.

### Dependencies at a glance

A underlies all degree arguments; B and C use A; E uses A, B and D; F uses C, D, E and the minimality of \(y\); G uses D and F; H uses D and G (G's hypothesis comes from F); I uses A, B, H and the minimality of \(y\); the theorem is H, I and J together with Chen–Hu's Theorem 1.3. The minimality of \(y\) is used twice in all: in Lemma 4.4 and in Lemma 6.4. Mathematically, finite rank is used in two places: for \(N_L(W)\) to be a well-defined maximum, and in Chen–Hu's Theorem 1.3 (the maximal degree exists). In Lean, the step “the elements of \(I\) are all right descents of some element, so \(W_I\) is finite” also uses finite rank, but this fact holds in every Coxeter system.

## The short argument: the boundary roots are simple

### Statement

**Proposition.** Let \(C\) be a continuation cone, and suppose that every boundary root \(\eta\in\partial C\) has the form \(-w^{-1}\alpha_t\) with \(C(w)=C\) (this is exactly the conclusion of Step 3 of the route). Then every element of \(\partial C\) is a simple root.

### Intuition

Think of \(C\) as a region of chambers containing the identity \(e\). A boundary root \(\gamma=d\alpha_j\) means: the chamber \(d\) in \(C\) lies against the wall \(\gamma\). What has to be shown is that \(e\) itself lies against this wall, since the walls against \(e\) are exactly the simple roots. The idea is to let \(d\) walk towards \(e\): at \(d\), take a wall \(t\) facing \(e\); together with the walls \(J\) at \(d\) that already lie on the boundary, it spans a finite “room”, namely a coset of \(W_I\). In this room, replace \(d\) by \(c=d\,(w_Iw_J)^{-1}\). It still lies against the wall \(\gamma\): \(\gamma=c\,\alpha_{j'}\), where \(\alpha_{j'}=w_Iw_J\alpha_j\) is a simple root. The only worry is whether \(c\) might leave \(C\). A boundary wall that would make it leave must, seen from \(d\), be a wall of this room; and “every boundary root is a fold root” says precisely that such a wall can only be one of the panels at \(d\) itself, that is, a wall in \(J\), and these are no obstacle. Once \(c\) stays in \(C\), counting lengths shows that \(d=c\cdot w_Iw_J\) is reduced: \(c\) is a prefix of \(d\), namely the chamber of the room closest to \(e\), so the step really moves towards \(e\).

### Proof

Every boundary root can be written as \(\gamma=d\alpha_j\) with \(d\in C\). We prove by induction on \(\ell(d)\): whenever \(d\in C\) and \(d\alpha_j\in\partial C\), \(d\alpha_j\) is a simple root. For \(d=e\) this is clear. Let \(d\ne e\), take a right descent \(t\) of \(d\), and let

\[
J=\{\,i\in S\mid d\alpha_i\in\partial C\,\},\qquad I=J\cup\{t\}.
\]

(\(J\) consists of the walls of the chamber \(d\) that belong to the boundary of \(C\); \(t\notin J\), because \(d\alpha_t<0\).)

**Step 1: \(W_I\) is finite.** Take any \(w\) with \(C(w)=C\). Then \(d\in C(w)\), so \(wd\) is reduced, and \(t\) is still a right descent of \(wd\); for \(i\in J\), \(d\alpha_i\in\partial C\subseteq N(w)\), so \(wd\,\alpha_i<0\). Hence the elements of \(I\) are all right descents of \(wd\), \(W_I\) is finite, and \(wd=q\,w_I\) with \(q\) the minimal representative of the coset \(qW_I\).

**Step 2: let \(u=w_Iw_J\); then \(u\,d^{-1}\eta\) is a positive root for every \(\eta\in\partial C\).** Write \(\beta=d^{-1}\eta\); it is a positive root because \(d\in C\). Since \(u\in W_I\) flips only positive roots of \(W_I\), if \(u\beta<0\) then \(\beta\) is a positive root of \(W_I\). By the hypothesis, take \(w\) with \(C(w)=C\) and \(w\eta=-\alpha_{t'}\), and write \(wd=q\,w_I\) as in Step 1; then

\[
q\,(-w_I\beta)=-wd\,\beta=-w\eta=\alpha_{t'}.
\]

The root \(-w_I\beta\) is a positive root of \(W_I\); write it as \(\sum_{i\in I}c_i\alpha_i\) (\(c_i\ge0\)). Each \(q\alpha_i\) is a positive root, and their nonnegative combination is the simple root \(\alpha_{t'}\), so only one \(c_i\) is nonzero, and \(-w_I\beta=\alpha_i\) is a simple root. The longest element \(w_I\) maps the simple roots of \(I\) to negatives of simple roots of \(I\), so \(\beta=-w_I\alpha_i\) is also a simple root \(\alpha_{i'}\) of \(I\). Hence \(d\alpha_{i'}=\eta\in\partial C\), i.e. \(i'\in J\). But for \(i'\in J\), \(u\alpha_{i'}=w_I(w_J\alpha_{i'})\) is a positive root: \(w_J\alpha_{i'}\) is a negative root of \(W_J\), which \(w_I\) turns back into a positive one. This contradicts \(u\beta<0\).

**Step 3: \(c=d\,u^{-1}\) lies in \(C\) and is shorter.** By Step 2, \(c^{-1}\eta=u\,d^{-1}\eta>0\) for all boundary roots, so by Lemma 3.1, \(c\in C\). Take a representative \(w\) of \(C\) and write \(wd=q\,w_I\) as in Step 1; then \(\ell(wc)=\ell(w)+\ell(c)\). On the other hand \(wc=(wd\,w_I)(w_Iw_Jw_I)=q\cdot(w_Iw_Jw_I)\), of length \(\ell(q)+\ell(w_J)\); and \(\ell(wd)=\ell(w)+\ell(d)=\ell(q)+\ell(w_I)\). Subtracting,

\[
\ell(c)=\ell(d)-\bigl(\ell(w_I)-\ell(w_J)\bigr)<\ell(d).
\]

**Step 4: conclusion.** \(\gamma=d\alpha_j=c\,(u\alpha_j)\), and \(u\alpha_j=w_I(w_J\alpha_j)\) is a simple root \(\alpha_{j'}\), by applying twice the fact that a longest element maps simple roots to negatives of simple roots. So \(\gamma=c\,\alpha_{j'}\) with \(c\in C\) shorter, and by the induction hypothesis \(\gamma\) is a simple root. ∎

The whole argument uses only: Lemma 3.1 (the witnesses and the description by half-spaces), the conclusion of Step 3 of the route, and standard facts on finite parabolic subgroups (the longest element flips all positive roots of \(W_I\); \(\ell(w_Ik)=\ell(kw_I)=\ell(w_I)-\ell(k)\); lengths add for minimal coset representatives; the longest element maps simple roots to negatives of simple roots; if a minimal representative maps a positive root of \(W_I\) to a simple root, then that root is itself simple). These standard facts are proved separately in Lean ([sharp-parabolic-length](#/lean/item/sharp-parabolic-length)).

### Two examples

**Back to \(e\) in one step.** Take \(A_2\), \(S=\{s,t\}\), and the cone \(C=C(s)=\{e,t,ts\}\), with boundary \(\partial C=\{\alpha_s\}\). Its representative \(w=s\) satisfies \(w\alpha_s=-\alpha_s\), so the hypothesis holds. Take \(d=ts\in C\) and \(j=t\): \(d\alpha_t=\alpha_s\in\partial C\). Here \(J=\{t\}\), the right descent of \(d\) is \(s\), \(I=\{s,t\}\), \(w_I=sts\), \(u=w_Iw_J=ts\), \(c=du^{-1}=e\), and \(u\alpha_t=\alpha_s\). In one step we go from \(d=ts\) back to \(e\), and read off that \(\gamma=\alpha_s\) is a simple root.

```widget cone
group: A2
w: s
d: ts
j: t
steps: all
fallback: figures/a2-short-argument.svg
alt: One step of the short argument in A₂
caption: Figure: the shaded region is the cone \(C(s)\), whose boundary is the single wall \(\alpha_s\) (blue). \(d=ts\) lies against this wall; the room \(dW_I\) (dashed purple) is all of \(W\), its chamber closest to \(e\) is \(c=e\), and \(c\) lies against the same wall. “Restart” replays the walk step by step; “A₂: C(st)” is the counterexample below, and Ã₂ has a walk that starts from a chamber of length 10 and reaches \(e\) along the wall in five steps.
```

**The hypothesis cannot be dropped.** Again take \(A_2\), now with the cone \(C=C(st)=\{e,s\}\), whose boundary is \(\partial C=\{\alpha_t,\ \alpha_s+\alpha_t\}\): the chamber \(e\) lies against the wall \(\alpha_t\) (because \(t\notin C\)), and the chamber \(s\) lies against the wall \(s\alpha_t=\alpha_s+\alpha_t\) (because \(st\notin C\)). This cone has only one representative, \(w=st\); its only left descent is \(s\), and the corresponding fold root is \(-(st)^{-1}\alpha_s=\alpha_s+\alpha_t\). So \(\alpha_t\) is not a fold root, the hypothesis of the proposition fails, and the boundary does contain a non-simple root. Hence Step 3 of the route (which uses the minimality of \(y\)) cannot be omitted: for a general cone, the boundary roots need not be simple.

![The cones C(s) and C(st) of A₂ and their boundaries](figures/a2-cone-boundaries.svg)

*Figure: the six chambers and three walls of \(A_2\). Left: the cone \(C(s)=\{e,t,ts\}\), whose boundary is the single simple wall \(\alpha_s\) (blue). Right: the cone \(C(st)=\{e,s\}\), whose boundary consists of the wall \(\alpha_t\) (simple, blue) and the wall \(\alpha_s+\alpha_t\) (not simple, orange). The wall \(\alpha_s+\alpha_t\) lies against the chamber \(s\) only, not against \(e\).*

### Comparison with the route of the paper

Tang's original route first proves that the whole boundary \(\partial C\) is the canonical simple system of a finite reflection subgroup (Lemma 4.5, Proposition 4.6, using Dyer's theory of reflection subgroups and the inversion sets of dihedral reflection subgroups); then, using “a finite subgroup is contained in a conjugate of a finite parabolic subgroup” and a regular functional, writes the boundary as \(d\,\Pi_J\) (Proposition 5.1); then, using the subword property of the Bruhat order (Lemma 5.2) and joins of bounded subsets in the weak order (Lemma 5.3), finally obtains that the boundary is \(\Pi_K\) (Theorem 5.4). None of the classical results cited along the way are in Mathlib. The short argument does not go through reflection subgroups; it uses only a coset of a finite parabolic subgroup and proves directly that every boundary root is simple; in Lean it takes about 460 lines.

| | Tang's route | The short argument |
|---|---|---|
| Object of study | The whole boundary, as the simple system of a reflection subgroup | One wall, walking along chambers towards \(e\) |
| Main tools | Dyer's theory of reflection subgroups, conjugacy of finite subgroups, the Bruhat subword property, joins in the weak order | Lemma 3.1 and standard facts on finite parabolic subgroups |
| Input | Lemma 4.4 | Lemma 4.4 |
| Output | The boundary is \(\Pi_K\) | Every boundary root is simple |

The two routes have the same input and the same output, so the rest of the proof (Proposition 5.5 and §6) is not affected. Conversely, three results on Tang's route can be obtained from the short argument: the statements of Proposition 4.6 and Proposition 5.1 are corollaries of it, and the statement of Theorem 5.4 is proved by the same induction (with the hypothesis “every boundary root is a fold root” replaced by “the boundary has the form \(d\,\Pi_J\)”, for an arbitrary cone). All three statements are certified by comparator. Lemmas 4.5, 5.2 and 5.3 are not needed in the short argument; they have since been proved and certified separately: Lemma 4.5 by the paper's proof, Lemma 5.2 with inversion sets instead, and Lemma 5.3 in its existence part only (“the greatest common suffix” needs joins in the weak order and is not formalized).

## Relation to the Chen–Hu proof

Both papers work in the standard basis, and both study the letters that are “deleted” or “folded” in the expansion of \(T_xT_y\), but they ask different questions. Chen–Hu want to prove that the number of deletions is uniformly bounded: they translate each deletion into a wall, prove that these walls intersect pairwise, and then control the size of families of intersecting walls with Ramsey's theorem and Gram matrices ([paper guide](#/paper-guide)). The bound \(N'(W)\cdot L_m\) obtained in this way is in general not sharp.

Tang does not estimate the number of walls, but uses the fact that the maximal degree already exists: take a closed coefficient of maximal degree and the shortest \(y\), use minimality to force the shape of \(y\), and then compress the problem into a finite parabolic subgroup, where the maximal degree can be read off at once. So Chen–Hu's Theorem 1.3 is used only once here, to guarantee that the maximal degree \(D\) exists; the geometry of Chen–Hu (intersecting sets, Ramsey–Gram) does not enter Tang's proof.

The mirror relation between the two is worth remembering: Chen–Hu **multiply on the right** along a reduced word of \(y\) and record “deletions”; Tang **multiplies on the left** along a reduced word of \(a\) and records “folds”. Both use the same multiplication rule, only in opposite directions.

## The paper and the formalization

The four statements certified by comparator are: `conjecture_1_1` (Chen–Hu's Conjecture 1.1, as a proposition, holds), `sharp_bound` (the same, written out), `sharp_bound_attained` (some \(f_{x,x,x}\) contains \(v^{N_L(W)}\) with coefficient 1) and `sharp_bound_isLeast` (\(N_L(W)\) is the least bound). They depend only on the definitions of the Hecke algebra, the structure constants and \(N_L(W)\) in two trusted definition files, so “what has been proved” can be read directly from these statements, without reading the proof ([Lean item](#/lean/item/sharp-bound)).

Differences from the paper:

- **The replaced part**: Lemma 4.5 to Theorem 5.4 are replaced by the short argument above. All statements of this part are now certified (Lemma 5.3 in its existence part only); of the paper's own proofs, only those of Lemma 4.5 and of the existence part of Lemma 5.3 are formalized.
- **No cancellation**: the property used in Lean is “zero or with positive leading coefficient”, which is weaker than the paper's “polynomial in the \(\xi_s\) with nonnegative coefficients”, but suffices.
- **The rest** (§2, Lemma 3.1, Lemmas 4.1–4.4, §6) follows the paper; no errors were found during the formalization.

The whole proof is about four thousand lines of Lean, spread over a dozen or so files; the Lean item for each step is listed in the route table above, and the concept pages also have Lean panels.

## Notation, and points that are easy to get wrong

- \(N(w)=\{\beta>0\mid w\beta<0\}\), \(\mathrm{Inv}(c)=N(c^{-1})\). Tang, Lean and the [[inversion-set]] page of this site use the same convention.
- Tang's \(C(w)\) is \(\mathcal T(w)\) on this site ([[cone-types]]). The “boundary roots” are the boundary of the cone \(C(y)\), not the inversion set of \(y\): \(\partial C\subseteq N(w)\), and in general it is much smaller than \(N(w)\).
- Paths multiply on the left along \(a\); Chen–Hu's deletion sequences multiply on the right along \(y\).
- The hypothesis of the short argument is the conclusion of Step 3 of the route, not a fact that holds for every cone (see the counterexample above).
- The proof does not re-prove “bounded”; it starts from the result of Chen–Hu.
- \(N_L(W)\), \(N(W)=N_\ell(W)\), \(N'(W)\) and \(N'_L(W)\) are four different quantities: the first two are the sharp bounds (for general weights and for equal parameters), the last two are Chen–Hu's bounds.

## What has not been done

Tang's preprint has not been refereed; the verification on this site is a formal verification and does not replace refereeing. Tang's proofs of Propositions 4.6, 5.1, Lemma 5.2 and Theorem 5.4 are not formalized (these statements are proved and certified by other arguments); the “greatest common suffix” part of Lemma 5.3 is not formalized. §5.2–5.3 of Chen–Hu are not formalized. Lusztig's conjectures P1–P15 remain open in the general case of unequal parameters. The sharp bound also extends to arbitrary rank, to a local form and to several parameters (proof sketches only, not formalized); these generalizations, the results it makes unconditional and the related conjectures are collected in [Where the problem goes next](#/extensions-guide).
