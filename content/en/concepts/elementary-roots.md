## Statement

**Definition**: a positive root \(\beta\in\Phi^+\) is called an **elementary root** (in the literature also called a small, humble or minimal root) if it dominates no positive root other than itself ([[dominance-order]]). Write \(E\) for the set of all elementary roots, and for \(w\in W\) write

\[
E(w)=N(w)\cap E .
\]

**Theorem** (Brink–Howlett 1993, cited by Parkinson–Yau as [4, Theorem 2.8]): if \((W,S)\) has finite rank, then \(E\) is a finite set. Hence \(E(w)\) takes only finitely many values.

**Transition lemma** (Parkinson–Yau Lemma 1.5, going back to Brink–Howlett; converted here to Chen–Hu's convention for \(N(w)\)): if \(\ell(ws)>\ell(w)\), then

\[
E(ws)=\big(\{\alpha_s\}\sqcup sE(w)\big)\cap E .
\]

From this Brink–Howlett construct a finite automaton recognizing the reduced words, and prove that finitely generated Coxeter groups are automatic groups.

## Intuition

An elementary root is a minimal element for dominance: its wall is not “hidden behind” any other wall. Since inversion sets are closed downward (\(\alpha\in N(w)\) and \(\alpha\operatorname{dom}\beta\) imply \(\beta\in N(w)\)), every root of \(N(w)\) dominates some elementary root in \(N(w)\), so the “boundary information” of \(N(w)\) is concentrated in \(E(w)\).

The transition lemma says: knowing \(E(w)\) and the next letter \(s\), one can compute \(E(ws)\) without remembering all of \(N(w)\). Since \(\alpha_s\in E\), “whether \(ws\) decreases the length” only requires checking whether \(\alpha_s\in E(w)\) ([[descent-root-criterion]]). Finiteness then turns all this into a finite-state computation.

## Examples

- **Finite type** (e.g. A₂): distinct positive roots do not dominate each other, so \(E=\Phi^+\). In A₂, \(E=\{\alpha_s,\alpha_t,\alpha_s+\alpha_t\}\).
- **Ã₁**: \(\alpha_s+k\delta\) (\(k\ge1\)) dominates \(\alpha_s\), and \(\alpha_t+k\delta\) dominates \(\alpha_t\), so \(E=\{\alpha_s,\alpha_t\}\).
- **Ã₂**: \(|E|=6\) (Parkinson–Yau Figure 13), namely exactly the positive roots supported on spherical subsets: \(\alpha_1,\alpha_2,\alpha_3,\alpha_1+\alpha_2,\alpha_2+\alpha_3,\alpha_1+\alpha_3\).
- In general, the positive roots supported on some spherical subset are all elementary, but the inclusion can be strict; Parkinson–Yau quote classification conditions for the two sets to be equal.
- **Example 5.3** (Chen–Hu's rank-4 example): LeanProver's computation gives 23 elementary roots (see project report `lusztig-strong-conjecture.md` §10).

## Role in the problem

Elementary roots are the foundation of all of LeanProver's “finite-state certificates”: the sets \(E(w)\), as states, form the Brink–Howlett automaton and determine the [[cone-types]] (so the sandwich proposition can be reduced to a finite decision), and they also carry the Hecke deletion certificate for Example 5.3 ([[cone-type-automaton]], [[example-5-3-certificate]]). On the side of Appendix B, they are the minimal elements of the dominance order, echoing the antichain characterization of [[two-spherical-set|2-spherical sets]].

## Common pitfalls

- Elementary is not the same as simple, nor the same as “of minimal depth”; in Ã₂, \(\alpha_1+\alpha_2\) is elementary but not simple.
- \(E(w)\) determines the cone type of \(w\), but different \(E(w)\) can give the same cone type (in Example 5.3, the 174 \(E\)-states correspond to only 100 cone types).

## Sources

- Brink–Howlett, *A finiteness property and an automatic structure for Coxeter groups*, Math. Ann. 296 (1993) (definition, finiteness theorem, construction of the automaton).
- Parkinson–Yau, Adv. Math. 398 (2022), arXiv:2107.09962, §1.3, Lemma 1.5, Figure 13.
- Literature note `library/parkinson-yau-2022-cone-types.md`; project report `lusztig-strong-conjecture.md` §10 (the 23 elementary roots and 174 states of Example 5.3).
