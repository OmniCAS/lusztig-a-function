## Definition

For \(w\in W\), following the convention of Chen–Hu's Appendix B, the **inversion set** of \(w\) is

\[
N(w)=\{\alpha\in\Phi^+ : w\alpha\in\Phi^-\},
\]

i.e. the set of positive roots that \(w\) turns into negative roots ([[root-system]]). Basic properties:

1. \(|N(w)|=\ell(w)\).
2. If \(w=s_1s_2\cdots s_k\) is a reduced expression, then
\[
N(w)=\{\beta_1,\dots,\beta_k\},\qquad \beta_j=s_k s_{k-1}\cdots s_{j+1}\,\alpha_{s_j}.
\]
3. \(N(w)=\{\alpha\in\Phi^+ : \ell(w\sigma_\alpha)<\ell(w)\}\), i.e. \(N(w)\) corresponds to the “right inversion reflections” of \(w\).
4. If \(\ell(ws)>\ell(w)\), then \(N(ws)=\{\alpha_s\}\sqcup sN(w)\); more generally, when \(\ell(uv)=\ell(u)+\ell(v)\), \(N(uv)=N(v)\sqcup v^{-1}N(u)\).

## Intuition

In the chamber picture in the dual space ([[chambers-tits-cone]]), \(\beta\in N(w)\) if and only if the root hyperplane \(H_\beta\) separates \(C\) and \(w^{-1}C\). So \(N(w)\) is “the set of walls that must be crossed to go from \(C\) to \(w^{-1}C\)”, and the number of walls equals the length. Property 2 says: each step along a reduced word crosses a new wall, without repetition.

Property 4 is a recursion: when multiplying on the right by an \(s\) that increases the length, the old inversion set is moved as a whole by \(s\) (\(s\) turns only \(\alpha_s\) into a negative root, and \(\alpha_s\notin N(w)\), so \(sN(w)\subseteq\Phi^+\)), and then one new member \(\alpha_s\) is added. This recursion is exactly where the transition rule of the Brink–Howlett automaton comes from, and also why step (I) of the induction in Appendix B takes \(\mathcal{Q}'=s\mathcal{Q}_z\). Another frequently used fact is that inversion sets are “closed downward under dominance”: if \(\alpha\in N(w)\) and \(\alpha\) dominates \(\beta\), then \(\beta\in N(w)\) ([[dominance-order]]).

## Examples

**A₂**, \(w=st\): by property 2, \(\beta_1=t\alpha_s=\alpha_s+\alpha_t\) and \(\beta_2=\alpha_t\), so

\[
N(st)=\{\alpha_t,\ \alpha_s+\alpha_t\}.
\]

Check: \(st(\alpha_t)=-(\alpha_s+\alpha_t)\in\Phi^-\), \(st(\alpha_s+\alpha_t)=-\alpha_s\in\Phi^-\), whereas \(st(\alpha_s)=\alpha_t\in\Phi^+\). Also \(N(sts)=\Phi^+\).

```widget chambers
group: A2
w: st
view: winv
caption: Figure: \(w=st\) drawn as the chamber \(w^{-1}C=tsC\); the walls separating it from \(C\) are exactly \(N(st)=\{\alpha_t,\alpha_s+\alpha_t\}\), and the numbers in the picture are the indices \(j\) of \(\beta_j\). Switch to “draw \(wC\)” to see \(N(w^{-1})\) instead; other \(w\), and \(B_2\), \(G_2\), \(\widetilde A_2\), work the same way.
```

**Ã₁** (\(\delta=\alpha_s+\alpha_t\)): \(N(st)=\{\alpha_t,\ \alpha_t+\delta\}\), and in general

\[
N\big((st)^n\big)=\{\alpha_t,\ \alpha_t+\delta,\ \dots,\ \alpha_t+(2n-1)\delta\}.
\]

## Role in the problem

- Theorem B.1 of Appendix B ([[appendix-b-theorem]]) finds 2-spherical sets in \(N(y)\cap N(z)\); Lemma B.3 says that two roots in the same \(N(w)\) satisfy \(B(\alpha,\beta)>-1\) ([[inversion-set-inner-products]]).
- Criterion for length additivity: \(\ell(uv)=\ell(u)+\ell(v)\) if and only if \(N(u)\cap N(v^{-1})=\varnothing\). This is exactly the language of [[cone-types]] and of the sandwich proposition.
- The elementary roots in \(N(w)\) determine the cone type ([[elementary-roots]]).

## Common pitfalls

Conventions differ across the literature. Parkinson–Yau write \(\Phi(w)=\{\alpha\in\Phi^+ : w^{-1}\alpha<0\}\), which equals \(N(w^{-1})\) here (“left inversions”). Before quoting a formula from elsewhere (such as the cone-type formula or the automaton transitions), the conventions must first be converted, or else \(w\) and \(w^{-1}\) get swapped.

## Sources

- Chen–Hu, arXiv:2503.06432v10, Appendix B (definition of \(N(w)\), Theorem B.1, Lemma B.3).
- Humphreys 1990, §5.6 (the number of flipped positive roots equals the length).
- Parkinson–Yau, Adv. Math. 398 (2022), arXiv:2107.09962, Propositions 1.2, 1.14 (using the convention \(\Phi(w)=N(w^{-1})\)).
- Björner–Brenti 2005, §4.4 (conventions not checked item by item).
