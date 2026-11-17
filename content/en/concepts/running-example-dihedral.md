## Content

This page goes through two rank-2 examples from start to finish: the finite \(A_2\) (\(m_{st}=3\)) and the infinite \(\widetilde A_1\) (\(m_{st}=\infty\)), both of [[dihedral-coxeter-i2m|dihedral type]]. The notation is that of Lusztig 2003: \(\mathcal A=\mathbb Z[v,v^{-1}]\), \(\xi_s=v^{L(s)}-v^{-L(s)}\). Every number on this page was computed by a script of this site in exact integer arithmetic and asserted one by one (see Sources).

### I. \(A_2=S_3\)

**The group and lengths.** The [[coxeter-system]] \(\langle s,t\mid s^2=t^2=(st)^3=e\rangle\), with \(s=(12)\), \(t=(23)\). The [[length-reduced-word|lengths]] and right [[descent-set|descent sets]] of the six elements:

| \(w\) | \(e\) | \(s\) | \(t\) | \(st\) | \(ts\) | \(sts=tst\) |
|---|---|---|---|---|---|---|
| \(\ell(w)\) | 0 | 1 | 1 | 2 | 2 | 3 |
| \(D_R(w)\) | \(\varnothing\) | \(\{s\}\) | \(\{t\}\) | \(\{t\}\) | \(\{s\}\) | \(\{s,t\}\) |

Only \(w_0=sts\) has two reduced words. \(m_{st}=3\) is odd and \(w_0sw_0=t\), so the [[weight-function|weight function]] must satisfy \(L(s)=L(t)=c\), i.e. \(L=c\,\ell\). Below we first take \(c=1\), \(\xi=v-v^{-1}\).

**The two orders.** A comparison of covering relations:

| Covering relation | \(e\lessdot s,\ e\lessdot t\) | \(s\lessdot st,\ t\lessdot ts\) | \(s\lessdot ts,\ t\lessdot st\) | \(st\lessdot sts,\ ts\lessdot sts\) |
|---|---|---|---|---|
| [[bruhat-order]] | yes | yes | yes | yes |
| right [[weak-order|weak order]] | yes | yes | no | yes |

The Bruhat order has 8 covering relations (a subword suffices), the right weak order 6 (it must be a prefix): \(s\le ts\), but \(s\not\le_R ts\).

**Spherical subsets and \(N_L(W)\).** The [[spherical-subset|spherical subsets]] \(\varnothing,\{s\},\{t\},\{s,t\}\) have longest elements \(e,s,t,sts\), with weights \(0,c,c,3c\), so the [[nlw-candidate]] is \(N_L(W)=L(w_0)=3c\), and \(N(W)=3\) for equal parameters.

**The multiplication rule.** By the [[hecke-multiplication-rule]]:
\[
T_{st}T_s=T_{sts},\qquad T_{st}T_t=T_s+\xi T_{st},\qquad T_{st}T_{st}=T_{ts}+\xi T_{sts}.
\]

**Deletion expansion of \(T_{sts}T_{sts}\).** Following the [[deletion-expansion]], multiply \(x=sts\) on the right by the letters of \(y=s\cdot t\cdot s\) (positions 1, 2, 3) one at a time; when the length decreases one may delete, i.e. stay in place and multiply by \(\xi\). Of the 8 subsets, 7 are allowed:

| Deleted positions \(I\) | Evolution of the current element | \(z_I\) | \(\xi_I\) |
|---|---|---|---|
| \(\varnothing\) | \(sts\to st\to s\to e\) | \(e\) | \(1\) |
| \(\{3\}\) | \(sts\to st\to s\to s\) | \(s\) | \(\xi\) |
| \(\{2\}\) | \(sts\to st\to st\to sts\) | \(sts\) | \(\xi\) |
| \(\{1\}\) | \(sts\to sts\to ts\to t\) | \(t\) | \(\xi\) |
| \(\{1,3\}\) | \(sts\to sts\to ts\to ts\) | \(ts\) | \(\xi^2\) |
| \(\{1,2\}\) | \(sts\to sts\to sts\to st\) | \(st\) | \(\xi^2\) |
| \(\{1,2,3\}\) | \(sts\to sts\to sts\to sts\) | \(sts\) | \(\xi^3\) |

\(I=\{2,3\}\) is not allowed: after deleting position 2 the current element is \(st\), and \(st\cdot s\) is length-increasing. Collecting terms,
\[
T_{sts}T_{sts}=T_e+\xi(T_s+T_t)+\xi^2(T_{st}+T_{ts})+(\xi^3+\xi)T_{sts}.
\]
\(\xi^3\) comes from the path that deletes everything; this is exactly the mechanism of [[longest-element-square]].

**Table of degrees.** Running through the [[structure-constants-f|\(f_{x,y,z}\)]] of all 36 pairs \((x,y)\); the second row gives the \(a\)-values computed further below:

| \(z\) | \(e\) | \(s\) | \(t\) | \(st\) | \(ts\) | \(sts\) |
|---|---|---|---|---|---|---|
| \(\max_{x,y}\deg f_{x,y,z}\) | 0 | 1 | 1 | 2 | 2 | 3 |
| \(a(z)\) | 0 | 1 | 1 | 1 | 1 | 3 |

The first row is exactly \(\ell(z)\), and each maximum is attained in \(T_{w_0}T_{w_0}\); the overall maximum is \(3=N(W)\), in agreement with [[nlw-lower-bound]] and [[finite-type-known]]. The [[naive-degree-bound]] is often not sharp: for 10 of the 36 pairs the top degree is strictly smaller than \(\min\{\ell(x),\ell(y)\}\); for example \(T_{st}T_{st}\) has degree only 1.

**The KL basis.** The [[bar-involution]] gives \(\overline{T_s}=T_s^{-1}=T_s-\xi\), so \(c_s=T_s+v^{-1}\) satisfies \(\overline{c_s}=T_s-\xi+v=c_s\). In general \(c_w=\sum_{y\le w}v^{\ell(y)-\ell(w)}T_y\) (Lusztig Prop. 7.3), for example
\[
c_{st}=T_{st}+v^{-1}(T_s+T_t)+v^{-2},\qquad c_{sts}=T_{sts}+v^{-1}(T_{st}+T_{ts})+v^{-2}(T_s+T_t)+v^{-3}.
\]
In the classical notation, all [[kl-polynomials]] are \(P_{y,w}=1\) (\(y\le w\)). The script solves for the [[kl-basis]] again using only bar invariance and the triangularity condition, with the same result.

**\(h_{x,y,z}\) and \(a\).** Some [[kl-structure-constants]]:
\[
c_sc_t=c_{st},\quad c_sc_s=(v+v^{-1})c_s,\quad c_{st}c_s=c_{sts}+c_s,\quad c_{sts}c_{sts}=(v^3+2v+2v^{-1}+v^{-3})c_{sts}.
\]
Running through all 36 pairs gives the second row of the table above ([[a-function]]): \(a(e)=0\), \(a(s)=a(t)=a(st)=a(ts)=1\), \(a(sts)=3\); \(a(st)=1\) is attained by \(c_sc_{st}=(v+v^{-1})c_{st}\). At \(z=st,ts\) the two rows differ: the equivalence of [[a-function-vs-degree]] holds only for the global maxima (both 3 here).

**General \(c\).** The relations for \(L=c\,\ell\) are those for \(c=1\) with \(v\mapsto v^c\) substituted, and by uniqueness the KL basis transforms accordingly. So all degrees and \(a\)-values are multiplied by \(c\) (the script rechecked \(c=2\)).

### II. The infinite dihedral group \(\widetilde A_1\)

**The group and the orders.** \(W=\langle s,t\mid s^2=t^2=e\rangle\). Every element has exactly one reduced word, the alternating word \(e,s,t,st,ts,sts,\dots\); \(\ell\) is the word length, and for \(w\ne e\), \(D_R(w)\) contains only the last letter of \(w\). Bruhat order: \(u<w\iff\ell(u)<\ell(w)\). The right weak order is the prefix order: two infinite chains starting from \(e\), \(e<s<st<sts<\cdots\) and \(e<t<ts<tst<\cdots\). There is no odd label, so \(L(s)\) and \(L(t)\) can be arbitrary positive integers.

**Spherical subsets.** Only \(\varnothing,\{s\},\{t\}\); \(W_{\{s,t\}}=W\) is infinite. So \(N_L(W)=\max\{L(s),L(t)\}\).

**Deletion expansion.**
\[
T_{ts}T_{st}=T_e+\xi_tT_t+\xi_sT_{tst},\qquad T_{sts}T_{sts}=T_e+\xi_sT_s+\xi_tT_{sts}+\xi_sT_{ststs}.
\]
The four terms of the latter come from \(I=\varnothing,\{3\},\{2\},\{1\}\), in this order. Take \(I=\{1\}\) as an example: at \(sts\), delete the \(s\) in position 1 (stay); after that \(sts\cdot t=stst\) and \(stst\cdot s=ststs\) are both length-increasing.

**Why at most one deletion.** Suppose a deletion happens at position \(i\); at that moment the current element \(u\) ends with \(s_i\). The reduced word of \(y\) alternates, so \(s_{i+1}\ne s_i\), hence \(us_{i+1}\) is length-increasing and ends with \(s_{i+1}\); by induction every later step is length-increasing, and no further deletion is possible. So every allowed \(I\) contains at most one position, and \(\deg f_{x,y,z}\le\max\{L(s),L(t)\}=N_L(W)\), with equality attained by \(T_sT_s\) or \(T_tT_t\). This agrees with the explicit formula of Lusztig 2003 §13.4: each \(f_{x,y,z}\) is one of \(0,1,\xi_s,\xi_t\) (see [[boundedness-property]]). Results checked by the script:

| \((L(s),L(t))\) | \((1,1)\) | \((1,2)\) | \((2,1)\) | \((2,3)\) | \((3,5)\) |
|---|---|---|---|---|---|
| \(N_L(W)\) | 1 | 2 | 2 | 3 | 5 |
| \(\max\deg f\), \(\ell(x),\ell(y)\le12\) | 1 | 2 | 2 | 3 | 5 |

For each choice of weights, the maximal number of deletions over the 625 pairs \((x,y)\) is 1, and every nontrivial product agrees term by term with the formula of §13.4.

**Chen–Hu's point of view.** The product of two distinct reflections is some \((st)^k\) or \((ts)^k\) (\(k\ge1\)), of infinite order. By the [[dihedral-criterion]], no two walls meet in \(U^\circ\), the largest [[intersecting-set|intersecting set]] consists of a single wall, and \(N'(W)=1\). So the Chen–Hu bound \(N'(W)L_m=\max\{L(s),L(t)\}\) is the optimal bound here.

**The KL basis and \(a\).** For equal parameters one again has \(c_w=\sum_{y\le w}v^{\ell(y)-\ell(w)}T_y\) (Prop. 7.3 includes \(m=\infty\)). \(a(e)=0\), and \(a(w)=1\) for \(w\ne e\): the lower bound comes from \(sw<w\Rightarrow c_sc_w=(v+v^{-1})c_w\) (Lusztig Theorem 6.6(b)), the upper bound from “1 is a bound” and Lusztig Lemma 13.5. The script rechecks all \(h_{x,y,z}\) with \(\ell(x),\ell(y)\le10\): for \(\ell(z)\le10\), the truncated maximal degrees are exactly these values. For unequal parameters the coefficients of the KL basis are no longer monomials: for example, for \(L(s)=1\), \(L(t)=2\), \(p_{e,sts}=v^{-2}+v^{-4}\); Lusztig §13.10 gives, for \(L(s)\le L(t)\), \(a(s)=L(s)\) and \(a(w)=L(t)\) for all other \(w\ne e\), in agreement with the script's truncated computations for \((1,2)\) and \((2,3)\).

### III. What happens in general

\(A_2\) is saved by finiteness: every \(y\) has \(L(y)\le L(w_0)\), and the trivial bound suffices. \(\widetilde A_1\) is infinite, but deletions are “one-shot”. A general infinite group has both features: it can contain large finite parabolic subgroups (such as \(A_3\) and \(I_2(6)\) in [[example-5-3]]), and deletions may accumulate across several finite blocks; and \(\min\{L(x),L(y)\}\) grows without limit with the length, so it is not a uniform bound. Hence the problem splits into [[bound-hierarchy|three levels]]: “\(a\) is bounded” and “some bound exists” are equivalent, and Chen–Hu proved the latter, with the bound \(N'_L(W)=N'(W)L_m\) ([[chen-hu-main-theorem]]); that \(N_L(W)\) itself is a bound ([[lusztig-conjecture-13-4]]) was open in general at the time of Chen–Hu, and was later proved in Tang's preprint and verified by the Lean formalization of this site. Both examples above have \(N'_L(W)=N_L(W)\) (\(N'(A_2)=3\), \(N'(\widetilde A_1)=1\)); but in Example 5.3, \(N'(W)\ge7>6=N(W)\), so the Chen–Hu bound is not optimal there, and this does not constitute a counterexample to the conjecture either.

## Intuition

The whole difference between the two examples lies in the descent sets. Degrees come only from “staying”, and staying at the current element \(u\) requires the next letter to lie in \(D_R(u)\). In \(A_2\), \(D_R(w_0)=\{s,t\}\): after staying at \(w_0\), every letter is still a descent, so one can keep staying, and \(\ell(w_0)\) deletions are made in full. In \(\widetilde A_1\), every non-identity element has only one right descent, and after one stay the next letter necessarily increases the length. What the conjecture requires is: in any group, the total weight of all stays along one path never exceeds \(N_L(W)\), i.e. the maximum of the \(L(w_I)\) obtained by deleting all letters at once in some finite block \(w_I\).

## Role in the problem

- It brings each definition on the way to [[lusztig-conjecture-13-4]] down to numbers that can be computed by hand: the descent sets decide whether a multiplication branches, branching produces \(\xi_s\), and the weight sum of the deleted letters is the degree.
- \(A_2\) shows the lower-bound mechanism: the path that deletes everything in \(T_{w_0}^2\) forces the degree \(N_L(W)\) to occur; in a finite group it is at the same time the upper bound.
- \(\widetilde A_1\) shows the phenomenon the conjecture expects: the group is infinite, but the dynamic nature of the descent condition prevents deletions from accumulating, and the degree stops at \(N_L(W)\).
- \(A_2\) is the smallest instance in which \(a\) and \(\max\deg f\) differ pointwise but agree globally (in \(\widetilde A_1\) they agree pointwise).

## Common pitfalls

- The \(N_L(W)\) of \(\widetilde A_1\) is not \(L(s)+L(t)\): \(\{s,t\}\) is not a spherical subset, and there is no \(w_{\{s,t\}}\).
- “At most one deletion” relies on reduced words in \(\widetilde A_1\) being unique and alternating; in finite dihedral groups deletions can happen in succession (\(T_{w_0}^2\) in \(A_2\) deletes 3 times).
- In \(A_2\), \(\max_{x,y}\deg f_{x,y,st}=2\), whereas \(a(st)=1\): one cannot replace \(\deg f\) by \(a\) pointwise.
- Deleting means staying in place and multiplying by \(\xi_s\), not moving to \(us\): in the row \(I=\{1\}\) of the table, the second element is still \(sts\).

## Sources

- Lusztig 2003: §3.1 (weight functions), §3.2–3.3 (multiplication rule), Theorem 6.6(b), Proposition 7.3 (the KL basis of dihedral groups with equal parameters), §7.4–7.6 (unequal parameters), Lemma 13.3, §13.4 (the multiplication formula for \(\widetilde A_1\)), Lemma 13.5, Propositions 13.7–13.8, §13.10 (the \(a\)-function of \(\widetilde A_1\)).
- Chen–Hu v10 §1.2 (equations (1.2), (1.3)), Theorem 1.3, Lemma 2.5, Example 5.3.
- Computations of this site: the concept-map project's `scripts/verify_running_example.py` (run log `scripts/verify_running_example.log`). For \(A_2\) all 36 pairs are covered exhaustively; for \(\widetilde A_1\) the truncation ranges are as stated in the text, and “at most one deletion” as well as the \(a\)-values rest in addition on the arguments above or on the literature, independently of the truncation.
