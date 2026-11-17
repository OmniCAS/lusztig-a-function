## Statement

For a fold of a [[fold-paths|path]] at the state \(w\) with the letter \(s\) (\(sw<w\)),

\[
\eta=-w^{-1}\alpha_s
\]

is called the **fold root** of this fold. It lies in \(N(w)\), and \(N(sw)=N(w)\setminus\{\eta\}\).

Let \(D\) be the maximal degree, let \(f_{a,y,y}\) have degree \(D\), with \(y\) shortest among all such elements ([[closed-coefficient]]); fix a path from \(y\) back to \(y\) of fold weight \(D\), and write \(C=C(y)\).

**Tang 2026 Lemma 4.3.** Let \(\gamma\in\partial C\), and let \(\eta\) be the fold root of some fold of this path, with \(\eta\ne\gamma\). Then \(r_\gamma\eta\) is a positive root.

**Tang 2026 Lemma 4.4.** Every root in \(\partial C\) is the fold root of some fold of this path.

**Idea of the proof of Lemma 4.3.** The state \(w\) at which the fold happens satisfies \(C(w)=C\) ([[maximal-path-cone|Lemma 4.2]]). Take the witness \(c_\gamma\) of \(\gamma\) ([[cone-boundary|Lemma 3.1]]); then \(N(w)\cap\mathrm{Inv}(c_\gamma)=\{\gamma\}\), so \(\gamma\) lies in both \(N(sw)\) and \(\mathrm{Inv}(c_\gamma)\), while \(\eta\) lies in neither. If \(\delta=-r_\gamma\eta\) is a positive root, then \(\eta+\delta\) is a positive multiple of \(\gamma\); the complement of an inversion set is closed under positive combinations, which forces \(\delta\) to lie in both \(N(w)\) and \(\mathrm{Inv}(c_\gamma)\), so \(\delta=\gamma\), and then \(\eta=\gamma\), a contradiction.

**Proof of Lemma 4.4.** If some \(\gamma\in\partial C\) is not a fold root, **multiply every state of the path on the right by \(r_\gamma\)**. Left and right multiplication commute, so crossings remain crossings. At each fold, the letter \(s\) is a left descent of the new state \(wr_\gamma\) if and only if \(r_\gamma w^{-1}\alpha_s<0\), i.e. \(r_\gamma\eta>0\), which is exactly Lemma 4.3; so the fold is still allowed, and the fold weight is unchanged. This gives a path from \(yr_\gamma\) back to \(yr_\gamma\) of fold weight \(D\), so \(\deg f_{a,yr_\gamma,yr_\gamma}=D\). But Lemma 3.1 gives \(\ell(yr_\gamma)=\ell(y)-1\), contradicting the minimality of \(y\). ∎

**The conclusion passed on to the next step.** For every \(\eta\in\partial C\) there is a \(w\) with \(C(w)=C\) such that \(w\eta=-\alpha_t\) is the negative of a simple root.

## Intuition

Every enclosing wall of the cone must have been “used” by the path: at some state the path folded once, facing this very wall. If some wall were never used, one could reflect the whole path in this wall and obtain a closed path that is just as heavy but starts from a shorter element. Since \(y\) is already shortest, this is impossible.

## Examples

**\(\widetilde A_1\), \(L=\ell\)**: \(D=1\), \(y=a=s\); the path folds once, at the state \(s\) with the letter \(s\), and the fold root is \(\eta=-s^{-1}\alpha_s=\alpha_s\). The boundary of \(C(s)\) is \(\{\alpha_s\}\), which is indeed a fold root.

**\(A_2\), \(L=\ell\)**: \(D=3\), and the shortest \(y\) is \(w_0\) (the degree does not exceed the length, so \(\ell(y)\ge3\)). All three folds happen at the state \(w_0\), with the letters \(s,t,s\) in turn, and the fold roots are \(-w_0\alpha_s=\alpha_t\), \(-w_0\alpha_t=\alpha_s\), \(\alpha_t\). The boundary of \(C(w_0)=\{e\}\) is \(\{\alpha_s,\alpha_t\}\), and both are fold roots.

**The hypothesis cannot be dropped.** The cone \(C(st)=\{e,s\}\) of \(A_2\) has only one representative, \(st\); the fold root given by its only left descent \(s\) is \(-(st)^{-1}\alpha_s=\alpha_s+\alpha_t\), and the boundary root \(\alpha_t\) is not the fold root of any fold. This cone does not come from a maximal closed path, and Lemma 4.4 does not apply to it.

## Role in the problem

This is the first place in the proof where the minimality of \(y\) is used. Its conclusion is the entire input of [[boundary-simple-roots|the short argument]]: the short argument needs only “every boundary root has the form \(-w^{-1}\alpha_t\) with \(C(w)=C\)”. Tang's original route continues from here with Lemma 4.5 and Proposition 4.6. Lean item: [sharp-fold-roots](#/lean/item/sharp-fold-roots).

## Common pitfalls

- This is a statement about **that maximal closed path** and **the shortest \(y\)**, not a property of arbitrary cones.
- A fold root depends on the state \(w\) at the time of the fold, not on the start \(y\).

## Sources

- Tang 2026 Lemma 4.3, Lemma 4.4.
- Lean: `LusztigBound/Sharp/FoldRoots.lean`.
