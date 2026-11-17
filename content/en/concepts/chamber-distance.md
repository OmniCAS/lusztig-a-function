## Statement

(Chen–Hu Lemma 2.2) Let \(x,y\in W\) and \(s\in S\).

1. The **distance** between \(xC\) and \(yC\), i.e. the number of hyperplanes in \(\mathfrak{P}\) separating them, equals \(\ell(y^{-1}x)\).
2. Only one hyperplane separates \(xC\) and \(xsC\), namely \(xH_{\alpha_s}\).
3. The following are equivalent: (a) \(xs<x\); (b) \(x\alpha_s\in\Phi^-\); (c) \(xH_{\alpha_s}\) separates \(C\) and \(xC\).

## Intuition

In one sentence: **length = number of walls crossed**. The heart of the proof is a one-line computation: take \(f\in C\); then \(f\) takes positive values on every positive root; for \(\beta\in\Phi^+\),

\[
\langle wf,\beta\rangle=\langle f,w^{-1}\beta\rangle,
\]

whose sign is exactly the sign of \(w^{-1}\beta\). So the walls separating \(C\) and \(wC\) are exactly \(\{H_\beta:\beta\in N(w^{-1})\}\), and their number is \(|N(w^{-1})|=\ell(w)\) ([[inversion-set]]). By \(W\)-invariance, the distance between \(xC\) and \(yC\) equals the distance \(\ell(y^{-1}x)\) between \(C\) and \(y^{-1}xC\). (2) is the special case of (1) with \(\ell(s)=1\); (3) is the chamber version of the [[descent-root-criterion]].

Corollary: if \(y=s_1\cdots s_k\) is reduced and \(\tilde{x}_j=xs_1\cdots s_j\), then the gallery \(xC\to\tilde{x}_1C\to\cdots\to xyC\) crosses the walls \(\tilde{x}_{j-1}H_{\alpha_{s_j}}\) in turn; these \(k\) walls are pairwise distinct, and each is crossed exactly once.

## Examples

**A₂**: the gallery \(C\to sC\to stC\to stsC\) crosses in turn

\[
H_{\alpha_s},\qquad sH_{\alpha_t}=H_{\alpha_s+\alpha_t},\qquad stH_{\alpha_s}=H_{\alpha_t},
\]

(using \(st\alpha_s=\alpha_t\)), 3 walls in all \(=\ell(sts)\), which are exactly all the root hyperplanes.

```widget chambers
group: A2
w: sts
view: w
caption: Figure: the three walls crossed in turn by the gallery \(C\to sC\to stC\to stsC\), numbered 1, 2, 3. Click another chamber to see its gallery and the walls it crosses; the thick edges are the walls of \(wC\) facing \(C\), and their types are the right descents (part 3). Multiplying on the right is a step, on the left a mirror.
```

**Ã₁**: on the affine line \(a+b=1\) the chambers are unit intervals and the walls are integer points (see [[chambers-tits-cone]]). For example \(C\leftrightarrow(0,1)\) and \(stC\leftrightarrow(-2,-1)\); between them lie two walls, at the integer points \(-1,0\), and \(\ell(st)=2\).

## Role in the problem

This is the first bridge by which Chen–Hu translate the Hecke algebra into geometry. In §2.3: going from \(xC\) to \(xyC\) along the reduced word \(y=s_1\cdots s_k\), the wall crossed at step \(i_n\) is denoted \(H_n\); by this lemma, \(x_1C\) and \(x_nC\) lie on the same side of \(H_n\), while \(x_ns_{i_n}C\) lies on the other side (Lemma 2.14), and the deletion condition (1.3) is in turn equivalent to \(H_n\) separating \(x_1C\) and \(e_{n-1}C\) (Lemma 2.15). These separation relations drive the whole inductive construction ([[chamber-path]], [[induction-invariants]]).

## Sources

- Chen–Hu, arXiv:2503.06432v10, Lemma 2.2; the discussion of galleries crossing walls at the beginning of §2.3, and Lemma 2.14.
- Humphreys 1990, §5.6 (geometric interpretation of length).
