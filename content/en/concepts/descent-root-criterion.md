## Statement

Let \(w\in W\) and \(s\in S\). Then

\[
\ell(ws)>\ell(w)\iff w\alpha_s\in\Phi^+,\qquad \ell(ws)<\ell(w)\iff w\alpha_s\in\Phi^- .
\]

Left multiplication version: \(\ell(sw)<\ell(w)\iff w^{-1}\alpha_s\in\Phi^-\). More generally, for a reflection \(t=\sigma_\alpha\) (\(\alpha\in\Phi^+\)), \(\ell(wt)<\ell(w)\iff w\alpha\in\Phi^-\).

Chen–Hu combine it with the chamber language (Lemma 2.2(3)): for \(x\in W\), \(s\in S\), the following three conditions are equivalent:

1. \(xs<x\);
2. \(x\alpha_s\in\Phi^-\);
3. the hyperplane \(xH_{\alpha_s}\) separates \(C\) and \(xC\).

Here \(xs<x\) refers to the Bruhat order; for \(s\in S\) it is equivalent to \(\ell(xs)<\ell(x)\).

## Intuition

\(\ell(ws)<\ell(w)\) says that \(s\) belongs to the right [[descent-set]]. The criterion turns this combinatorial condition into a linear-algebra condition of “reading off a sign”: move the simple root \(\alpha_s\) by \(w\) and see whether it lands on the positive or the negative side. Outline of the proof (Humphreys §5.4): first prove \(\ell(ws)>\ell(w)\Rightarrow w\alpha_s>0\) by induction on \(\ell(w)\), where the induction splits off part of \(w\) into a rank-2 parabolic subgroup and finishes with a direct computation in the dihedral group; then apply this to \(ws\): if \(\ell(ws)<\ell(w)\), then \((ws)\alpha_s>0\), i.e. \(w\alpha_s=-(ws)\alpha_s<0\); the equivalence follows from \(\Phi=\Phi^+\sqcup\Phi^-\).

Geometrically (Lemma 2.2(3)): \(xH_{\alpha_s}\) is the unique wall between \(xC\) and \(xsC\). \(xs<x\) means that, starting from \(C\), \(xsC\) is nearer than \(xC\), so this wall lies between \(C\) and \(xC\). The criterion can therefore be read as: “length decrease \(\iff\) the next step goes back towards \(C\)”.

## Examples

**A₂**, \(w=st\): \(w\alpha_s=\alpha_t\in\Phi^+\), so \(\ell(sts)=3>2\); \(w\alpha_t=-(\alpha_s+\alpha_t)\in\Phi^-\), so \(\ell(stt)=\ell(s)=1<2\).

**Ã₁**, \(w=(st)^n\): \(w\alpha_s=\alpha_s+2n\delta\in\Phi^+\), so \(\ell(ws)=2n+1\); whereas the reduced word of \(w\) ends in \(t\), and \(w\alpha_t\in\Phi^-\). For example \((st)\alpha_t=-(2\alpha_s+\alpha_t)\).

## Role in the problem

Whether the Hecke multiplication \(T_wT_s\) branches is decided entirely by \(\ell(ws)<\ell(w)\) ([[hecke-multiplication-rule]]). This criterion translates “branching” into the sign of a root, and then, via Lemma 2.2(3), into “whether a wall separates two chambers”. Chen–Hu §2.3 uses exactly this to rewrite the deletion condition (1.3) as Lemma 2.15, “\(H_n\) separates \(x_1C\) and \(e_{n-1}C\)” ([[chamber-path]]). Lemma A.1 of Appendix A and “\(zs<z\iff\alpha_s\in N(z)\)” in Appendix B also use it directly.

## Common pitfalls

Do not mix up the left and right versions: right multiplication looks at \(w\alpha_s\), left multiplication at \(w^{-1}\alpha_s\). Under the convention \(N(w)=\{\alpha>0: w\alpha<0\}\) of [[inversion-set]], a right descent \(s\) corresponds to \(\alpha_s\in N(w)\).

## Sources

- Chen–Hu, arXiv:2503.06432v10, Lemma 2.2(3); proof of Lemma A.1 in Appendix A (citing Humphreys Proposition 5.7).
- Humphreys 1990, §5.4 Theorem (version for simple reflections), Proposition 5.7 (version for general reflections).
- Björner–Brenti 2005, Proposition 4.2.5.
