## Statement

**Question (settled, see below).** Let \((W,S)\) be a Coxeter system of finite rank, \(\ell\) the length function, and
\[
N(W)=\max\{\ell(w_I):\ I\subseteq S,\ W_I\text{ finite}\}.
\]
For every \(I\subseteq S\) with \(\ell(w_I)=N(W)\), and all
\[
x\in W^I=\{x\in W:\ell(xw_I)=\ell(x)+\ell(w_I)\},\qquad y\in{}^IW=\{y\in W:\ell(w_Iy)=\ell(w_I)+\ell(y)\},
\]
is it always true that
\[
\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\ ?
\]
Here \(W^I\), \({}^IW\) are just the minimal coset representatives (for the equivalence see [[sandwich-necessary]]). This length additivity is called the **maximal spherical sandwich proposition**.

**Status (November 2026).** The answer is yes. Conjecture 13.4 has been proved ([[lusztig-conjecture-13-4]]: Tang's preprint, verified by the Lean formalization of this site), and [[sandwich-necessary]] shows that the maximal spherical sandwich is always length-additive when \(N(W)\) is a bound; so the proposition holds for every Coxeter group of finite rank. The same argument works for every positive weight \(L\) and every \(I\) with \(L(w_I)=N_L(W)\) (see the section “General weights” of [[sandwich-necessary]]); this general form, in any rank, is certified in Lean ([formalization item](#/lean/item/ext-sandwich)). The rest of this page was written before that and records the search for a counterexample and for a proof.

[[sandwich-necessary]] proves: [[lusztig-conjecture-13-4]] for equal parameters implies the sandwich proposition. Hence:

- A counterexample \((W,I,x,y)\) would give some \(T_z\) in \(T_{xw_I}T_{w_Iy}\) whose coefficient has degree \(\ge N(W)+1\), which directly disproves Conjecture 13.4 and can be checked independently.
- Conversely, the sandwich proposition holding in general would not imply Conjecture 13.4 (necessary, not sufficient).

## Evidence and scope

**Classes where it is known to hold.** For every class on which Conjecture 13.4 with equal parameters has been proved, the sandwich proposition holds automatically:

- Finite Coxeter groups ([[finite-type-known]]). Here \(I=S\), \(W^S={}^SW=\{e\}\), and the proposition is trivial.
- Affine Weyl groups ([[lusztig-1985-affine]]). The conclusion here has the same shape as Shi's description of the [[lowest-two-sided-cell]].
- Rank 3 ([[zhou-2013-rank-three]]).
- Complete graphs, i.e. \(m_{st}\ge3\) for any two generators ([[xi-2012-complete-graph]]; for arbitrary positive weights see [[shi-yang-2016-weighted-complete]]).
- Coxeter matrices without the label 3 ([[li-shi-2019-no-three]]).

**Example 5.3.** The rank-4 example of Chen–Hu with \(N'(W)>N(W)\) ([[example-5-3]]) has two cores attaining \(N(W)=6\), \(I_2(6)\) and \(A_3\). For both, the sandwich has been verified at all lengths by a regular-language certificate ([[sandwich-language-certificate]]); the example as a whole is not a counterexample to the conjecture either ([[example-5-3-certificate]]).

**Rank-4 computation.** All 6,270,858 connected rank-4 classes with finite labels \(\le 23\) (\(\infty\) allowed) have been decided, with 0 counterexamples ([[rank4-frontier]]). So a counterexample in rank 4, if there is one, has largest finite label at least 24.

**The shape of a minimal counterexample.** By [[parabolic-heredity]], a counterexample of minimal rank satisfies: \(I\cup\operatorname{supp}(x)\cup\operatorname{supp}(y)=S\), the Coxeter graph is connected, the rank is \(\ge4\), and the Coxeter matrix contains both the label 2 and the label 3 (a mixed graph). The remaining gap counted by [[literature-coverage]] consists exactly of these mixed cases.

**The restriction cannot be relaxed.** Requiring only that \(I\) be maximal under inclusion is not enough. In the affine \(\widetilde C_2\), \(I=\{1,3\}\) is a maximal spherical subset, but \(\ell(w_I)=2<N(W)=4\); with \(x=s_2s_1s_2\), \(y=s_2s_3s_2\) the lengths do not add up ([[sandwich-necessary]]). When looking for counterexamples, \(I\) must really attain \(N(W)\).

At the time of writing (October 2026) there was neither a known counterexample nor a general proof; the general proof came later from the proof of Conjecture 13.4, see the status above.

## Intuition

The leading term \(\xi^{N}T_{w_I}\) of \(T_{w_I}^2\) already uses up the whole degree budget \(N(W)\). If \(w_I\) is sandwiched between \(x\) and \(y\), both length-additive with it, and the whole still shortens, there is one more deletion and the degree exceeds the budget. The question asks whether the longest spherical block always acts like a wall, so that length cancellation cannot pass from one side to the other.

In the language of cone types ([[sandwich-cone-type]]), the question is equivalent to: is \(\mathcal T(xw_I)=\mathcal T(w_I)\) for all \(x\in W^I\), i.e. does attaching any length-additive prefix on the left of \(w_I\) never shrink the set of what can be attached on the right?

## Role in the problem

- It is the central question of LeanProver's line of research. It turns Conjecture 13.4, a statement about all Hecke products, into a condition involving only lengths, which can be decided for a single Coxeter matrix with finite automata ([[cone-type-automaton]]).
- The remaining work in rank 4 ([[large-label-tail]], [[tail-obligations]]) is to give a proof uniform in the labels for the infinite family with largest finite label \(\ge24\), or to find a counterexample.

## Common pitfalls

- It is not equivalent to Conjecture 13.4. Even if it holds in general, the conjecture could still fail because deletions accumulate across several smaller spherical blocks.
- What LeanProver proved is the implication (conjecture \(\Rightarrow\) sandwich), not the sandwich itself.
- The computational evidence of 0 counterexamples is concentrated in rank 4 with finite labels \(\le23\), and cannot be extrapolated to general rank.

## Sources

- Research repository report `reports/maximal-spherical-sandwich.md` (the statement, the proof of necessity, the boundary example \(\widetilde C_2\)).
- Research repository report `reports/rank-four-finite-label-frontier-through-22.md`; for the label-23 layer see the label-23 addendum in the main project's `progress.md`.
- Main project reports `reports/example-5.3-finite-state-proof.md`, `reports/large-label-tail-literature-coverage-all-outside-v2.md`.
- Proved classes: Lusztig 1985 §7, Zhou 2013, Xi 2012, Shi–Yang 2016, Li–Shi 2019 (see the respective concept pages).
