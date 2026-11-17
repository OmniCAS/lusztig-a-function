## Content

Fix a Coxeter system \(W\) and a spherical \(I\) with \(\ell(w_I)=N(W)\). The task is to decide the [[sandwich-necessary|sandwich proposition]]: whether \(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\) for all \(x\in W^I\), \(y\in{}^IW\). There are infinitely many pairs \((x,y)\).

**Language reformulation.** Let \(\mathrm{Red}(W)\) be the set of all reduced words of \(W\). A concatenation of several words is still reduced if and only if the elements they represent are length-additive. So the sandwich proposition is equivalent to the language inclusion
\[
\mathrm{Red}(W^I)\cdot\mathrm{Red}(w_I)\cdot\mathrm{Red}({}^IW)\subseteq\mathrm{Red}(W),
\]
where \(\mathrm{Red}(W^I)\) is the set of reduced words of elements of \(W^I\), and similarly for \(\mathrm{Red}({}^IW)\). By the Brink–Howlett theorem, \(\mathrm{Red}(W)\) is a regular language, recognized by the finite-state [[cone-type-automaton]]; the languages of reduced words of the two sets of coset representatives are regular as well. Inclusion of regular languages can be decided on finitely many states (see [[finite-automaton]]).

**Implementation** (research repository `sagecode/sandwich_automaton_certificate.py`). For Example 5.3:

1. Build the Brink–Howlett automaton: 23 elementary roots, 174 states, 408 transitions. “The letter read does not increase the length” leads to an absorbing “non-reduced” state.
2. Recognize \({}^IW\) by the subset construction on the reversed automaton.
3. Run a reachability search on the product states “(state of the whole string \(xw_Iy\) in the Brink–Howlett automaton, subset state of the reversed automaton for \({}^IW\))”, checking whether some legal \(x,w_I,y\) can reach the absorbing non-reduced state.

The result: for \(I=\{1,2\}\cong I_2(6)\), 126 product states were explored, and for \(I=\{2,3,4\}\cong A_3\), 127; in both cases the absorbing non-reduced state is unreachable. The verdict is `proved_for_all_lengths`.

The same script also minimizes the 174 states to 100 cone types, which is used to cross-check the gate uniqueness of [[sandwich-cone-type]]: after reading \(w_I\), \(I_2(6)\) has only 1 state; \(A_3\) has 3 states, but they merge into 1 cone type. In both cases the shortest cone representative with right descent set \(I\) is unique and is exactly the corresponding \(w_I\).

## Intuition

“Is the concatenation reduced” is a regular property. So the infinite statement “all sandwich words are reduced” amounts to checking whether a finite automaton has a path to a bad state, and has nothing to do with checking arbitrarily long strings.

Compare with brute-force search: the research repository's `sandwich_additivity_search.py` enumerated, in the box \(\ell(x),\ell(y)\le8\), \(130^2+71^2=21{,}941\) sandwiches that are additive on each side, with no failure, in about 6 minutes; by the report's rough extrapolation, length 12 would mean about 910,000 pairs and about 4 hours. And no matter how large the box, it cannot yield an all-length conclusion.

## Evidence and scope

- For both maximal cores of Example 5.3, all word lengths are covered.
- This conclusion also has an independent source: [[example-5-3-certificate]] proves that \(N(W)=6\) is a bound, and [[sandwich-necessary]] then gives the sandwich. The two pieces of evidence are independent of each other.
- The large-scale rank-4 scan ([[rank4-frontier]]) does not do a language inclusion for each case, but checks gate uniqueness directly. It rests on the same equivalence theorem and is cheaper to compute.
- This method decides only the sandwich proposition and gives no Hecke degree bound; it also works only for a single fixed Coxeter matrix.
- Trust boundary: the conclusion depends on the correctness of the Python script; it is recorded in a machine-readable certificate and has not been formalized.

## Role in the problem

This is the first all-length proof of the sandwich proposition, and the prototype of the project's decision programs. It shows that for each fixed Coxeter group the sandwich is decidable; from then on, the work shifted from “checking a single group” to “scanning whole families of groups” and “proving uniformly in the parameters”.

## Common pitfalls

- Passing a finite box is not the same as holding at all lengths; only the automaton reachability decision covers all word lengths.
- Using the 100-state minimal cone DFA here is legitimate, because the question involves only the language of reduced words; the Hecke deletion proof, however, must use the 174-state automaton.

## Sources

- Research repository report `reports/example-5.3-finite-state-proof.md`, section “What happens to the sandwich candidate statement in this example?”
- Research repository report `reports/maximal-spherical-sandwich.md`, section “Current reliable status”
- Research repository report `reports/computational-verification.md` §10–§11 (finite-box search and runtime extrapolation)
- Research repository `certificates/example-5.3-sandwich-automaton.json`, `certificates/README.md`
- Research repository `sagecode/sandwich_automaton_certificate.py`, `sagecode/sandwich_additivity_search.py`, `reports/sandwich-search-results.json`
