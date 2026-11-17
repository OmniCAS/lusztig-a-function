## Question

[[sandwich-necessary]] quantifies over infinitely many \(x,y\) for a fixed \((W,I)\). Can it be rewritten as a finitely decidable problem, so that whole families of Coxeter matrices can be decided at all lengths?

## Method

Let \(\mathcal T(w)=\{u:\ell(wu)=\ell(w)+\ell(u)\}\) ([[cone-types]]).

1. \({}^IW=\mathcal T(w_I)\), and contiguous subwords of a reduced word are still reduced, so \(\mathcal T(xw_I)\subseteq\mathcal T(w_I)\) (\(x\in W^I\)).
2. If \(\ell(w_I)=N(W)\), then \(D_R(xw_I)=I\): right descent sets are always spherical, and a strictly larger one would give a longest element of a finite parabolic subgroup that is longer than \(w_I\) ([[descent-set]], [[spherical-subset]]).
3. Every cone type has a unique shortest representative, and the cone type determines the right descent set (Parkinson–Yau 2022).

## Scale and parameters

Pen-and-paper proof; checked directly on Example 5.3 with the 100-state minimal cone DFA.

## Result

For \(\ell(w_I)=N(W)\):

\[
\text{sandwich}\iff \mathcal T(xw_I)=\mathcal T(w_I)\ (\forall x\in W^I)\iff w_I\text{ is the only one with right descent set exactly }I\text{ among the shortest cone-type representatives}.
\]

This is [[sandwich-cone-type]]. A counterexample is equivalent to a strict cone-type refinement, i.e. another shortest representative \(g=xw_I\ne w_I\) with \(D_R(g)=I\). In Example 5.3 the three elementary-inversion states of the \(A_3\) core belong to the same cone type in the minimal DFA, consistent with the equivalence.

## Conclusions and limitations

- This equivalence turns the problem on each fixed system into a finite check of the gate table of the [[cone-type-automaton]]; it is the basis of the decision in all the scans, such as [[rank4-gate-scan-through-label-7]] and [[rank4-frontier-labels-8-15]].
- It does not give a general proof: whether a maximal spherical descent set can correspond to a non-spherical cone gate is still an open question. The route that tried to prove it in one step via “a bad gate must contain a longer spherical prefix” has been refuted, see [[gate-prefix-lemma-refuted]].

## Reproduction

No separate script; the decision is implemented in the gate-uniqueness check of `sagecode/maximal_spherical_gate_scan.py` in the research repository.

## Sources

- Research repository `reports/maximal-spherical-sandwich.md`, section “An equivalent cone-type formulation”
- Research repository `research/sandwich/two-sided-exploration.md` §3
- Research repository `library/parkinson-yau-2022-cone-types.md` (commit `f71e720`, 2026-09-01)
- Main project `progress.md` 2026-09-01 (the entry “include Parkinson–Yau 2022 … in the Tag”)
