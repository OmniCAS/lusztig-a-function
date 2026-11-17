## Statement

For \(w\in W\), its (right) cone type is
\[
\mathcal T(w)=\{u\in W:\ \ell(wu)=\ell(w)+\ell(u)\},
\]
i.e. the set of all elements that can be attached after \(w\) without cancellation (see [[cone-types]]). First record two facts that always hold: for spherical \(I\) and \(x\in W^I\),

- (a) \({}^IW=\mathcal T(w_I)\);
- (b) \(\mathcal T(xw_I)\subseteq\mathcal T(w_I)\).

**Theorem (LeanProver).** Let \(I\) be spherical with \(\ell(w_I)=N(W)\). The following three conditions are equivalent:

1. (sandwich) for all \(x\in W^I\), \(y\in{}^IW\), \(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\);
2. for all \(x\in W^I\), \(\mathcal T(xw_I)=\mathcal T(w_I)\);
3. among the shortest representatives of all cone types, \(w_I\) is the only one whose right descent set is exactly \(I\).

The reports call the shortest representative of a cone type its gate, and condition 3 gate uniqueness.

### Proof

**(a)** If \(u\in{}^IW\), then \(w_Iu\) is length-additive by the coset decomposition. Conversely, if some \(s\in I\) satisfies \(su<u\), then \(w_Iu=(w_Is)(su)\) has length at most \(\ell(w_I)+\ell(u)-2\).

**(b)** Let \(u\in\mathcal T(xw_I)\). Since \(\ell(xw_I)=\ell(x)+\ell(w_I)\), concatenating reduced words of \(x,w_I,u\) gives a reduced word; a contiguous subword of a reduced word is still reduced, so \(w_Iu\) is length-additive and \(u\in\mathcal T(w_I)\).

**1 ⇔ 2.** Condition 1 says \({}^IW\subseteq\mathcal T(xw_I)\), i.e. \(\mathcal T(w_I)\subseteq\mathcal T(xw_I)\); together with (b) this gives equality.

**2 ⇔ 3.** In three steps.

- The cone type determines the right descent set: \(s\in D_R(g)\iff\ell(gs)<\ell(g)\iff s\notin\mathcal T(g)\). So elements with the same cone type have the same right descent set.
- Using “attains \(N(W)\)”, \(\{g:D_R(g)=I\}=\{xw_I:x\in W^I\}\). On the one hand, \(D_R(xw_I)\supseteq I\), and right descent sets are always spherical; if \(D_R(xw_I)=K\supsetneq I\), then \(\ell(w_K)>\ell(w_I)=N(W)\), a contradiction. On the other hand, if \(D_R(g)=I\), write \(g=g^Ig_I\) (\(g^I\in W^I\), \(g_I\in W_I\), length-additive); then every element of \(I\) is a right descent of \(g_I\), so \(g_I=w_I\).
- \(w_I\) is the shortest of the elements with right descent set \(I\), hence the shortest representative of its own cone type. Condition 2 is equivalent to “the elements with right descent set \(I\) have only one cone type”, which in turn is equivalent to “no shortest representative of another cone type has right descent set \(I\)”, i.e. condition 3. \(\square\)

## Intuition

Condition 2 says: once \(w_I\) has been read, what can still be attached without cancellation does not depend on the \(x\) in front. The largest \(w_I\) acts like a gate that “absorbs” all the information on the left.

The value of this reformulation is finiteness. The original statement has two infinite quantifiers, over \(x\) and over \(y\); but by the Brink–Howlett theorem a fixed \(W\) has only finitely many cone types, which can be listed one by one after minimizing the [[cone-type-automaton]]. So for each fixed Coxeter matrix, the sandwich proposition becomes a finite decision problem for an automaton, covering all word lengths.

## Examples

**The infinite dihedral group** (\(m_{st}=\infty\), \(N(W)=1\), \(I=\{s\}\)). There are only three cone types: \(\mathcal T(e)=W\); for elements ending in \(s\), the cone type is “the elements not beginning with \(s\)”; similarly for those ending in \(t\). Only one cone type has right descent set \(\{s\}\), and its shortest representative is \(s=w_I\), so the sandwich holds.

**Chen–Hu Example 5.3.** Minimizing the 174 elementary-inversion states gives 100 cone types. Only one cone type has right descent set \(\{1,2\}\) (\(I_2(6)\)), with shortest representative \(s_1s_2s_1s_2s_1s_2\); only one has right descent set \(\{2,3,4\}\) (\(A_3\)) as well, with shortest representative \(s_2s_3s_2s_4s_2s_3\). On the \(A_3\) side there are 3 distinct elementary-inversion states after reading \(w_I\), but in the minimal DFA they belong to the same cone type. This is exactly a finite certificate of condition 3; see [[sandwich-language-certificate]].

**The restriction cannot be dropped.** In the \(\widetilde C_2\) example of [[sandwich-necessary]] (\(\ell(w_I)=2<N(W)=4\)), \(y=s_2s_3s_2\) belongs to \(\mathcal T(w_I)\) but not to \(\mathcal T(xw_I)\). Without “attains \(N(W)\)”, the inclusion (b) can be strict.

## Role in the problem

This is the bridge for all of LeanProver's computations. The all-length decision for Example 5.3, the cone-gate checker used by the rank-4 scan ([[rank4-frontier]]), and the statement “\(w_I\) is the unique shortest cone representative with right descent set \(I\)” to be proved in the large-label tail ([[large-label-tail]], [[tail-obligations]]) are all concrete instances of condition 3. `SameConePreservesRightDescent` in the Lean skeleton formalizes exactly the step “the cone type determines the right descent set” of the proof.

## Common pitfalls

- The inclusion (b) always holds; the real content of the theorem is the equality.
- “Attains \(N(W)\)” is used in the proof to obtain \(D_R(xw_I)=I\). Without it, condition 3 and the sandwich are no longer equivalent.
- A cone type is a set of elements, and different elements can have the same cone type. “Unique representative” means that the shortest representative is unique, not that the cone type has only one element.
- The 100-state minimal cone DFA is suitable only for questions about the language of reduced words; it cannot replace the 174-state automaton needed for the Hecke deletion proof (see [[example-5-3-certificate]]).

## Sources

- Research repository report `reports/maximal-spherical-sandwich.md`, section “An equivalent cone-type formulation”
- Main project `memory.md`, section “Current direction”
- Research repository report `reports/rank-four-finite-label-frontier-through-22.md`, section “Method”
- Research repository `certificates/example-5.3-sandwich-automaton.json` (the 100 cone types and the unique representatives of the two maximal cores)
- Brink–Howlett 1993 (finiteness of cone types); Parkinson–Yau 2022 (cone types and gates)
