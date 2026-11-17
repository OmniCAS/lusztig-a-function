## Statement

Let \(D\) be the maximal degree of the structure constants.

**Tang 2026 Lemma 4.1.** If \(\deg f_{x,b,c}=D\), then \(C(b)=C(c)\) (the [[cone-boundary|continuation cones]] are equal).

**Tang 2026 Lemma 4.2.** Let \(a=hk\) be a reduced product, and suppose that \(\deg f_{k,b,d}+\deg f_{h,d,c}=D\). Then \(C(b)=C(d)=C(c)\).

**Corollary.** For a reduced expression of \(a\), every state that a [[fold-paths|path]] of fold weight \(D\) passes through has the same continuation cone as the start.

**Idea of the proof of Lemma 4.1.** Let \(s\) be a right ascent of \(b\) (\(bs>b\)). Compare the coefficients of \(T_c\) in \(T_xT_{bs}=(T_xT_b)T_s\):

\[
f_{x,bs,c}=f_{x,b,cs}+[\,cs<c\,]\;\xi_s\,f_{x,b,c}.
\]

If \(cs<c\), the second term on the right has degree \(D+L(s)\), so by [[degree-no-cancellation|no cancellation of leading terms]] the whole right-hand side has degree at least \(D+L(s)>D\), contradicting the fact that \(D\) is the maximal degree. So every right ascent of \(b\) is also a right ascent of \(c\); the [[closed-coefficient|symmetry]] \(f_{x,b,c}=f_{x^{-1},c,b}\) gives the reverse direction. For a common right ascent \(s\), the same identity (with \(c\) replaced by \(cs\)) gives \(\deg f_{x,bs,cs}=D\), so one can proceed step by step along a reduced word, and obtain \(C(b)=C(c)\).

**Why a cut of a maximal path satisfies the hypothesis of Lemma 4.2.** Cut the path at the state \(d\): the first piece is a path for \(k\) from \(b\) to \(d\), of fold weight \(n_1\le\deg f_{k,b,d}\); the second piece is a path for \(h\) from \(d\) to \(c\), of fold weight \(n_2\le\deg f_{h,d,c}\); and \(n_1+n_2=D\). On the other hand, \(f_{hk,b,c}=\sum_{d'}f_{k,b,d'}f_{h,d',c}\) has no cancellation, so \(\deg f_{k,b,d}+\deg f_{h,d,c}\le D\). Squeezed from both sides, the sum is exactly \(D\). Note that neither piece needs to reach \(D\) on its own; only the sum of the two is \(D\).

**Idea of the proof of Lemma 4.2.** First, \(\deg f_{hk,b,c}=D\) and Lemma 4.1 give \(C(b)=C(c)\). Then compare the right ascents of \(b\) and of \(d\):

- If \(bs>b\) but \(ds<d\), then \(f_{k,bs,d}\) contains the term \(\xi_sf_{k,b,d}\), and \(f_{hk,bs,c}\) contains \(f_{k,bs,d}f_{h,d,c}\), of degree at least \(D+L(s)\), which is impossible.
- If \(bs<b\) but \(ds>d\) (then \(cs<c\)), the identities \(f_{k,b,d}=f_{k,bs,ds}\) and \(f_{h,ds,c}=f_{h,d,cs}+\xi_sf_{h,d,c}\) show that \(f_{hk,bs,c}\) has a term of degree at least \(D+L(s)\), which is again impossible.

So \(b\) and \(d\) have the same right ascents. For a common right ascent \(s\), \((f_{k,bs,ds},\,f_{h,ds,cs})\) is again a pair whose degrees add up to \(D\), so the comparison can be repeated along a reduced word, giving \(C(b)=C(d)\).

## Intuition

A path that attains the maximal degree “has no slack”: as soon as the state after some step can accept one more letter while the start cannot (or the other way round), one can construct a coefficient of higher degree. So along the whole path, “what can be appended” does not change: all states have the same cone, and hence the same boundary walls.

## Examples

**\(\widetilde A_1\), \(L=\ell\)**, \(D=1\). In the example on [[fold-paths]], \(f_{sts,s,sts}=\xi\) is given by a single path: fold at \(s\), then cross to \(ts\), then cross to \(sts\). These three states all end in \(s\), and their continuation cones are all “the elements that do not begin with \(s\)”, in accordance with the corollary above; the start \(b=s\) and the end \(c=sts\) have the same cone, in accordance with Lemma 4.1.

**\(A_2\), \(L=\ell\)**, \(D=3\). Of the two paths of \(f_{w_0,w_0,w_0}=\xi^3+\xi\), the one of fold weight 3 (three folds) stays at \(w_0\) throughout; the one of fold weight 1 passes through \(ts\), and \(C(ts)=\{e,t\}\ne\{e\}=C(w_0)\). So the corollary holds only for paths whose fold weight reaches \(D\).

## Role in the problem

Lemma 4.2 lets the later arguments speak of “the cone” \(C=C(y)\) only: each fold on the maximal closed path happens at some state \(w\), and \(C(w)=C\). Hence each fold root lies in \(N(w)\), and the witness lemma can be applied to these \(w\); this is the premise of [[boundary-fold-roots|Lemmas 4.3 and 4.4]]. Lean item: [sharp-maximal](#/lean/item/sharp-maximal).

## Common pitfalls

- Both lemmas require the degree (in Lemma 4.2, the sum of the degrees of the two pieces) to be **exactly** the maximal degree \(D\); coefficients or paths of lower degree do not have this property (the \(A_2\) example above).
- The two pieces of a cut need not reach \(D\) individually, so Lemma 4.2 cannot simply be reduced to Lemma 4.1; the argument has to be redone for “a pair of coefficients”.
- Equal cones do not mean equal elements: in \(\widetilde A_1\), \(s,ts,sts,\dots\) all have the same cone.

## Sources

- Tang 2026 Lemma 4.1, Lemma 4.2.
- Lean: `LusztigBound/Sharp/Maximal.lean`; the corollary about paths is in `LusztigBound/Sharp/Paths.lean` (`cone_lend_eq`).
