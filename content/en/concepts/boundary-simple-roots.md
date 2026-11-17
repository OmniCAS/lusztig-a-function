## Statement

**Proposition (LeanProver).** Let \(C\) be a [[cone-boundary|continuation cone]], and suppose that every boundary root \(\eta\in\partial C\) has the form \(-w^{-1}\alpha_t\), where \(C(w)=C\) and \(\alpha_t\) is a simple root. Then every element of \(\partial C\) is a simple root.

The hypothesis is exactly the conclusion of [[boundary-fold-roots|the boundary roots are fold roots]] (Tang 2026 Lemma 4.4). This proposition replaces the part of Tang's preprint from Lemma 4.5 to Theorem 5.4: the conclusion is the same, the proof is shorter, and it does not use the theory of reflection subgroups. It is proved in Lean ([Lean item](#/lean/item/sharp-simple)), and is an argument found during the formalization for this site. Of the replaced part, the statements of Proposition 4.6 and Proposition 5.1 follow from it, and the statement of Theorem 5.4 is proved by the same induction; all three statements are certified by comparator ([4.6](#/lean/item/sharp-prop-4-6), [5.1](#/lean/item/sharp-prop-5-1), [5.4](#/lean/item/sharp-thm-5-4)). What Lean confirms are these statements, not Tang's proofs of them.

## Intuition

Think of \(C\) as a region of chambers containing the identity \(e\). The walls against \(e\) are exactly the walls of the simple roots, so what has to be shown is: every enclosing wall of \(C\) lies against \(e\).

A boundary root \(\gamma=d\alpha_j\) means: the chamber \(d\) in \(C\) lies against the wall \(\gamma\). The idea is to let \(d\) walk towards \(e\). At \(d\), take a wall \(t\) facing \(e\) (a right descent of \(d\)); together with the panels \(J\) of \(d\) that already lie on enclosing walls of \(C\), it spans a finite “room”: a coset of the parabolic subgroup \(W_I\), \(I=J\cup\{t\}\). In this room, replace \(d\) by \(c=d\,(w_Iw_J)^{-1}\). It still lies against the wall \(\gamma\): \(\gamma=c\,\alpha_{j'}\), where \(\alpha_{j'}=w_Iw_J\alpha_j\) is a simple root.

The only worry is whether \(c\) might leave \(C\). An enclosing wall that would make it leave must, seen from \(d\), be a wall of this room; and “every boundary root is a fold root” says precisely that such a wall can only be one of the panels at \(d\) itself, that is, a wall in \(J\), and these are no obstacle. Once \(c\) stays in \(C\), counting lengths shows that \(d=c\cdot w_Iw_J\) is reduced: \(c\) is a prefix of \(d\), the element of the coset \(dW_I\) closest to \(e\), so the step really moves towards \(e\). This is exactly what fails in the counterexample below: there \(c\) leaves \(C\) and is no shorter than \(d\).

## Proof

Every boundary root can be written as \(\gamma=d\alpha_j\) with \(d\in C\). We prove by induction on \(\ell(d)\): whenever \(d\in C\) and \(d\alpha_j\in\partial C\), \(d\alpha_j\) is a simple root. For \(d=e\) this is clear. Let \(d\ne e\), take a right descent \(t\) of \(d\), and let

\[
J=\{\,i\in S\mid d\alpha_i\in\partial C\,\},\qquad I=J\cup\{t\}.
\]

(\(t\notin J\), because \(d\alpha_t<0\) is not a positive root.)

**Step 1: \(W_I\) is finite, and every representative \(w\) satisfies \(wd=q\,w_I\).** Take any \(w\) with \(C(w)=C\). Then \(d\in C(w)\), so \(wd\) is a reduced product, and \(t\) is still a right descent of \(wd\); for \(i\in J\), \(d\alpha_i\in\partial C\subseteq N(w)\) ([[cone-boundary|Lemma 3.1]]), so \(wd\,\alpha_i<0\). Hence the elements of \(I\) are all right descents of \(wd\), \(W_I\) is finite ([[spherical-subset]]), and \(wd=q\,w_I\) with \(q\) the minimal representative of the coset \(qW_I\) ([[coset-representatives]]).

**Step 2: let \(u=w_Iw_J\); then \(u\,d^{-1}\eta\) is a positive root for every \(\eta\in\partial C\).** Write \(\beta=d^{-1}\eta\); it is a positive root because \(d\in C\). Since \(u\in W_I\) flips only positive roots of \(W_I\), if \(u\beta<0\) then \(\beta\) is a positive root of \(W_I\). By the hypothesis, take \(w\) with \(C(w)=C\) and \(w\eta=-\alpha_{t'}\), and write \(wd=q\,w_I\) as in Step 1; then

\[
q\,(-w_I\beta)=-wd\,\beta=-w\eta=\alpha_{t'}.
\]

The root \(-w_I\beta\) is a positive root of \(W_I\); write it as \(\sum_{i\in I}c_i\alpha_i\) (\(c_i\ge0\)). Each \(q\alpha_i\) is a positive root, and their nonnegative combination is the simple root \(\alpha_{t'}\), so only one \(c_i\) is nonzero, and \(-w_I\beta=\alpha_i\) is a simple root. The longest element \(w_I\) maps the simple roots of \(I\) to negatives of simple roots of \(I\), so \(\beta=-w_I\alpha_i\) is a simple root \(\alpha_{i'}\) of \(I\). Hence \(d\alpha_{i'}=\eta\in\partial C\), i.e. \(i'\in J\). But for \(i'\in J\), \(u\alpha_{i'}=w_I(w_J\alpha_{i'})\) is a positive root: \(w_J\alpha_{i'}\) is a negative root of \(W_J\), which \(w_I\) turns back into a positive one. This contradicts \(u\beta<0\).

**Step 3: \(c=d\,u^{-1}\in C\), and \(\ell(c)<\ell(d)\).** By Step 2, \(c^{-1}\eta=u\,d^{-1}\eta>0\) for all boundary roots, so by Lemma 3.1, \(c\in C\). Lengths: for a representative \(w\) of \(C\), both \(wc\) and \(wd\) are reduced products, and

\[
wc=(wd\,w_I)(w_Iw_Jw_I)=q\cdot(w_Iw_Jw_I),
\]

which has length \(\ell(q)+\ell(w_J)\); and \(\ell(wd)=\ell(w)+\ell(d)=\ell(q)+\ell(w_I)\). Subtracting the two,

\[
\ell(c)=\ell(d)-\bigl(\ell(w_I)-\ell(w_J)\bigr)<\ell(d),
\]

since \(J\subsetneq I\). This equality also shows that \(d=c\cdot u\) is a reduced decomposition: \(c\) is a prefix of \(d\), and is exactly the shortest element of the coset \(dW_I\).

**Step 4: conclusion.** \(\gamma=d\alpha_j=c\,(u\alpha_j)\), and \(u\alpha_j=w_I(w_J\alpha_j)\): \(w_J\) maps \(\alpha_j\) to the negative of a simple root of \(J\), and \(w_I\) then maps this to a simple root \(\alpha_{j'}\) of \(I\). So \(\gamma=c\,\alpha_{j'}\) with \(c\in C\) shorter, and by the induction hypothesis \(\gamma\) is a simple root. ∎

**All that is used**: Lemma 3.1 (the witnesses and the description by half-spaces), the conclusion of Lemma 4.4, and standard facts on finite parabolic subgroups: the longest element flips all positive roots of \(W_I\); \(\ell(w_Ik)=\ell(kw_I)=\ell(w_I)-\ell(k)\); lengths add for minimal coset representatives; the longest element maps simple roots to negatives of simple roots; if a minimal representative maps a positive root of \(W_I\) to a simple root, then that root is itself simple. These standard facts are proved separately in Lean ([sharp-parabolic-length](#/lean/item/sharp-parabolic-length)).

## Examples

**Back to \(e\) in one step.** Take \(A_2\), \(S=\{s,t\}\), and the cone \(C=C(s)=\{e,t,ts\}\), with boundary \(\partial C=\{\alpha_s\}\). The representative \(w=s\) satisfies \(w\alpha_s=-\alpha_s\), so the hypothesis holds.

- Take \(d=ts\in C\) and \(j=t\): \(d\alpha_t=t(\alpha_s+\alpha_t)=\alpha_s\in\partial C\).
- \(d\alpha_s=-(\alpha_s+\alpha_t)\), so \(J=\{t\}\); the right descent of \(d\) is \(s\) (the \(t\) of the proof), and \(I=\{s,t\}\).
- \(w_I=sts\), \(w_J=t\), \(u=w_Iw_J=ts\), \(c=d\,u^{-1}=e\); the length drops from 2 to 0.
- \(u\alpha_t=ts\,\alpha_t=\alpha_s\), so \(\gamma=c\,\alpha_s=\alpha_s\): we read off that \(\gamma\) is a simple root.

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

**The hypothesis cannot be dropped.** Again take \(A_2\), now with the cone \(C=C(st)=\{e,s\}\), whose boundary is \(\partial C=\{\alpha_t,\ \alpha_s+\alpha_t\}\). This cone has only one representative, \(w=st\); its only left descent \(s\) gives \(-w^{-1}\alpha_s=\alpha_s+\alpha_t\); there is no \(w\) for which \(w\alpha_t\) is the negative of a simple root (\(st\,\alpha_t=-(\alpha_s+\alpha_t)\)). The hypothesis fails, and the boundary does contain the non-simple root \(\alpha_s+\alpha_t\). Let us see where the proof breaks down: take \(d=s\), \(j=t\), \(\gamma=s\alpha_t=\alpha_s+\alpha_t\). Then \(d\alpha_s=-\alpha_s\) and \(d\alpha_t=\gamma\in\partial C\), so \(J=\{t\}\), \(I=\{s,t\}\), \(u=w_Iw_J=ts\). For the boundary root \(\eta=\alpha_t\), \(\beta=d^{-1}\eta=\alpha_s+\alpha_t\), and \(u\beta=ts(\alpha_s+\alpha_t)=-\alpha_t<0\): the conclusion of Step 2 fails, and \(c=du^{-1}=s\cdot st=t\) leaves \(C\).

![The cones C(s) and C(st) of A₂ and their boundaries](figures/a2-cone-boundaries.svg)

*Figure: the six chambers and three walls of \(A_2\). Left: the cone \(C(s)=\{e,t,ts\}\), whose boundary is the single simple wall \(\alpha_s\) (blue). Right: the cone \(C(st)=\{e,s\}\), whose boundary consists of the wall \(\alpha_t\) (simple, blue) and the wall \(\alpha_s+\alpha_t\) (not simple, orange). The wall \(\alpha_s+\alpha_t\) lies against the chamber \(s\) only, not against \(e\).*

## Role in the problem

This is the central step of the proof of the sharp bound. With it, the boundary of \(C(y)\) consists of simple roots only, \(\{\alpha_i\mid i\in J\}\), where \(J\) is the right descent set of \(y\), so \(y=u\,w_J\) ([[tang-prop-5-5|Proposition 5.5]]), and the proof moves on to [[parabolic-compression|parabolic compression]].

**Comparison with Tang's original route.** Tang first proves that the whole boundary \(\partial C\) is the canonical simple system of a finite reflection subgroup (Lemma 4.5, Proposition 4.6, using Dyer's theory of reflection subgroups and the inversion sets of dihedral reflection subgroups); then, using “a finite subgroup is contained in a conjugate of a finite parabolic subgroup” and a regular functional, writes the boundary as \(d\,\Pi_J\) (Proposition 5.1); then, using the subword property of the Bruhat order (Lemma 5.2) and joins of bounded subsets in the weak order (Lemma 5.3), finally obtains that the boundary is \(\Pi_K\) (Theorem 5.4). None of the classical results cited along the way are in Mathlib. The short argument does not go through reflection subgroups and uses only a coset of a finite parabolic subgroup; in Lean it takes about 460 lines (`Simple.lean` 231 lines, `ParabolicLength.lean` 228 lines). The two routes have the same input (Lemma 4.4) and the same output (the boundary consists of simple roots), so the rest of the proof is not affected. All statements of this part are now certified: Propositions 4.6, 5.1 and Theorem 5.4 are proved from the short argument, and Lemmas 4.5, 5.2 and the existence part of Lemma 5.3 are proved separately ([4.5](#/lean/item/sharp-lemma-4-5), [5.2](#/lean/item/sharp-lemma-5-2), [5.3](#/lean/item/sharp-lemma-5-3)). Of Tang's proofs, only those of Lemma 4.5 and of the existence part of Lemma 5.3 are formalized; Lemma 5.2 is proved with inversion sets instead, and the “greatest common suffix” part of Lemma 5.3 is not formalized.

## Common pitfalls

- The hypothesis of the proposition is the conclusion of Lemma 4.4, not a fact that holds for every cone; the \(C(st)\) above is a counterexample.
- The induction is on “the chamber \(d\) lying against the wall \(\gamma\)”, not on a representative \(w\) of the cone; the cone and the wall stay fixed throughout the induction.
- The \(c\) of Step 3 is a prefix of \(d\): \(\ell(d)=\ell(c)+\ell(u)\), and \(d=c\cdot u\) is a reduced decomposition. It is the element of the coset \(dW_I\) closest to \(e\), not the chamber of the room opposite to \(d\).

## Sources

- An argument found during the formalization for this site; Lean: `LusztigBound/Sharp/Simple.lean`, `LusztigBound/Sharp/ParabolicLength.lean`.
- The parts of the paper it replaces: Tang 2026 Lemma 4.5, Proposition 4.6, Proposition 5.1, Lemma 5.2, Lemma 5.3, Theorem 5.4. All statements of this part are certified (Lemma 5.3 in its existence part only); Lean: `Challenge/Boundary.lean`, `LusztigBound/Sharp/Boundary.lean`, `LusztigBound/Sharp/TangLemmas.lean`.
- Standard facts on finite parabolic subgroups: Humphreys 1990 §1.10; Björner–Brenti 2005 §2.4.
