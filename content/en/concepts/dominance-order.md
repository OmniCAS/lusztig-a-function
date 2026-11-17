## Definition

For positive roots \(\alpha,\beta\in\Phi^+\), \(\alpha\) is said to **dominate** \(\beta\), written \(\alpha\operatorname{dom}\beta\), if

\[
\forall w\in W:\quad w\alpha\in\Phi^-\ \Longrightarrow\ w\beta\in\Phi^- .
\]

In the language of the [[inversion-set]]: \(\alpha\operatorname{dom}\beta\) if and only if \(\alpha\in N(w)\Rightarrow\beta\in N(w)\) for all \(w\). This is a partial order on \(\Phi^+\) ([[poset]]), introduced by Brink–Howlett. Chen–Hu's Appendix B defines it by the same formula on all of \(\Phi\); Parkinson–Yau call the dominating root \(\beta\): “\(\beta\) dominates \(\alpha\)” means \(w^{-1}\beta<0\Rightarrow w^{-1}\alpha<0\); since \(w\) runs over all of \(W\), after swapping the letters this is the same condition.

Properties collected in Chen–Hu Lemma B.2 (quoted from Fu 2012 Lemma 3.2 and Björner–Brenti Lemma 4.7.4):

1. \(W\)-invariance: \(\alpha\operatorname{dom}\beta\Rightarrow w\alpha\operatorname{dom}w\beta\).
2. \(B(\alpha,\beta)\ge1\iff\alpha\operatorname{dom}\beta\) or \(\beta\operatorname{dom}\alpha\).
3. For \(\beta\in\Phi^+\), \(s\in S\): \(\beta\operatorname{dom}\alpha_s\iff B(\beta,\alpha_s)\ge1\).

(For the range of signs of the roots in property 2, see the conventions of the original.)

## Intuition

In the chamber picture, \(\alpha\in N(w)\) means that the wall \(H_\alpha\) separates \(C\) and \(w^{-1}C\). So \(\alpha\operatorname{dom}\beta\) says: **every chamber that is separated from \(C\) by \(H_\alpha\) is also separated from \(C\) by \(H_\beta\)** — \(H_\beta\) stands between \(C\) and \(H_\alpha\), and the half-space on the far side of \(H_\alpha\) lies entirely inside the half-space on the far side of \(H_\beta\). “The farther wall dominates the nearer wall.”

Two such walls therefore do not intersect in \(U^\circ\), which agrees with property 2 and the [[dihedral-criterion]]: two roots with \(|B|<1\) do not dominate each other.

Two immediate consequences:

- A simple root dominates only itself: if \(\beta\ne\alpha_s\), take \(w=s\); then \(s\alpha_s<0\) whereas \(s\beta>0\).
- Inversion sets are closed downward: if \(\alpha\in N(w)\) and \(\alpha\operatorname{dom}\beta\), then \(\beta\in N(w)\).

## Examples

**A₂** (and any finite type): distinct positive roots have \(|B|<1\), so by property 2 they do not dominate each other, and dominance is the trivial partial order.

**Ã₁** (\(\delta=\alpha_s+\alpha_t\), \(W\) fixes \(\delta\)):

\[
\alpha_s+k\delta\ \operatorname{dom}\ \alpha_s+j\delta\iff k\ge j .
\]

For example \(\alpha_s+\delta\operatorname{dom}\alpha_s\): if \(w(\alpha_s+\delta)=w\alpha_s+\delta\in\Phi^-\), then the coefficients of \(w\alpha_s=(w\alpha_s+\delta)-\delta\) are all negative, so \(w\alpha_s\in\Phi^-\). Conversely, \(\alpha_s\) does not dominate \(\alpha_s+\delta\): \(s\alpha_s=-\alpha_s<0\), but \(s(\alpha_s+\delta)=\alpha_t>0\). Between the two families \(\alpha_s+k\delta\) and \(\alpha_t+j\delta\) one has \(B=-1\), and they are incomparable. Seen on the affine line, the walls on one side form a chain ordered by their distance from \(C\).

## Role in the problem

- The proof in Appendix B (Steps 2–3) repeatedly uses properties 1 and 2 to translate “\(|B|\ge1\)” into “comparable”, and then uses comparability to deduce that certain roots lie in \(N(ys)\) ([[appendix-b-theorem]]).
- Combined with Lemma B.3: the 2-spherical subsets of one inversion set are exactly the dominance antichains ([[inversion-set-inner-products]]).
- The positive roots that are minimal for dominance are exactly the [[elementary-roots]], from which one obtains the finiteness of [[cone-types]] and of the automaton.

## Common pitfalls

- Do not reverse the direction: in “\(\alpha\) dominates \(\beta\)”, \(\alpha\) is the root **farther** from \(C\), the “deeper” one.
- Dominance is not a comparison of the coefficients of roots; in Ã₁ the coefficients of \(\alpha_s+\delta\) are termwise \(\ge\) those of \(\alpha_t\), yet neither dominates the other.

## Sources

- Chen–Hu, arXiv:2503.06432v10, Appendix B (definition of dominance, Lemma B.2).
- Brink–Howlett, Math. Ann. 296 (1993) (introduction of dominance).
- Fu 2012, Lemma 3.2(ii)(v); Björner–Brenti 2005, Lemma 4.7.4 (both as cited by Chen–Hu).
- Parkinson–Yau 2022, arXiv:2107.09962, §1.3 (the half-space formulation).
