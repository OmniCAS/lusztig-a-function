## Content

Let \((W,S)\) have finite rank, and let \(\mathcal{L}(W,S)\) be the language consisting of all reduced words (words over the alphabet \(S\)). For notation see [[cone-types]] (\(\mathcal{T}(w)\), \(\mathbb{T}\)) and [[elementary-roots]] (\(E\), \(E(w)=N(w)\cap E\)).

**Cone-type automaton** (Parkinson–Yau Theorem 1.23, Definition 1.24): the state set is \(\mathbb{T}\), the initial state is \(\mathcal{T}(e)=W\), and the transitions are

\[
\mu(\mathcal{T},s)=\begin{cases}\mathcal{T}(gs), & s\in\mathcal{T},\ \text{where}\ g\ \text{is any element with}\ \mathcal{T}(g)=\mathcal{T},\\ \dagger\ (\text{reject}), & s\notin\mathcal{T}.\end{cases}
\]

It is well defined and recognizes exactly \(\mathcal{L}(W,S)\), and by the Myhill–Nerode theorem it is the unique minimal DFA recognizing \(\mathcal{L}(W,S)\) ([[finite-automaton]]).

**Brink–Howlett automaton** (\(\mathcal{A}_0\) in Parkinson–Yau Theorem 1.25, converted here to the \(N\) convention, with words read from left to right): the states are the sets \(E(w)\), the initial state is \(\varnothing\), and

\[
A\xrightarrow{\ s\ }\begin{cases}(\{\alpha_s\}\cup sA)\cap E, & \alpha_s\notin A,\\ \dagger, & \alpha_s\in A.\end{cases}
\]

After reading a reduced word \(w\) it stops at \(E(w)\). The map \(E(w)\mapsto\mathcal{T}(w)\) maps it surjectively onto the minimal automaton; in general this map is not injective. Parkinson–Yau quote: \(\mathcal{A}_0\) is minimal if and only if \(E\) equals the set of positive roots supported on spherical subsets.

## Intuition

“How a reduced word can still be continued” depends only on its cone type; there are only finitely many cone types, so they can be tracked letter by letter by a finite-state machine. The Brink–Howlett automaton remembers “the nearby walls” \(E(w)\), more information than necessary; the minimal DFA remembers only “the reduced language that can still follow”, exactly as much information as is needed.

## Examples

**Ã₁**: \(E=\{\alpha_s,\alpha_t\}\). The Brink–Howlett states are \(\varnothing,\{\alpha_s\},\{\alpha_t\}\):

\[
\varnothing\xrightarrow{s}\{\alpha_s\}\xrightarrow{t}\{\alpha_t\}\xrightarrow{s}\{\alpha_s\}\xrightarrow{t}\cdots,
\]

where \(\{\alpha_s\}\xrightarrow{t}(\{\alpha_t\}\cup\{\alpha_t+\delta\})\cap E=\{\alpha_t\}\), whereas \(\{\alpha_s\}\xrightarrow{s}\dagger\). What is recognized is exactly the set of alternating words; the 3 states correspond exactly to the 3 cone types, so this is already the minimal DFA.

**A₂**: \(E=\Phi^+\), and the states are just the 6 inversion sets. For example

\[
\varnothing\xrightarrow{s}\{\alpha_s\}\xrightarrow{t}\{\alpha_t,\alpha_s+\alpha_t\}\xrightarrow{s}\Phi^+ ,
\]

and once \(\Phi^+\) (i.e. \(w_0\)) is reached, every letter is rejected.

**Example 5.3**: the Brink–Howlett automaton has 174 states, and after minimization there are 100 cone states (literature note `parkinson-yau-2022-cone-types.md`).

## Role in the problem

This is the underlying machine of LeanProver's “all-length certificates”:

- the sandwich proposition is turned into a language inclusion on product automata, and has been verified at all lengths for the two maximal cores of Example 5.3 ([[sandwich-language-certificate]]);
- the rank-4 scan over finite labels decides each case with the cone gate ([[rank4-frontier]]);
- the Hecke degree certificate for Example 5.3 needs to keep the deletion history, and therefore uses the 174-state Brink–Howlett automaton rather than the 100-state minimal DFA ([[example-5-3-certificate]]).

## Common pitfalls

- The minimal DFA suffices to decide reducedness and the cone type, but it loses the information needed for Hecke deletion paths; “an automaton recognizes the reduced words” is not the same as “an automaton controls the degrees of the structure constants”.
- An automaton is finite only for a fixed \((W,S)\); for a family of groups with labels \(M\to\infty\), the number of states generally grows with \(M\) (for example, the number of cone types of the finite group \(I_2(M)\) equals \(|W|=2M\)). An argument that is uniform in \(M\) is the difficulty of the tail obligations; see [[tail-obligations]].

## Sources

- Brink–Howlett, Math. Ann. 296 (1993), §3 (construction of the automaton).
- Parkinson–Yau, Adv. Math. 398 (2022), arXiv:2107.09962, Theorem 1.23, Definition 1.24, Theorem 1.25, Corollary 1.26, and the statement about the minimality of \(\mathcal{A}_0\) quoted in the proof of Theorem 1.28 (Theorem 1 of their reference [17]).
- Literature note `library/parkinson-yau-2022-cone-types.md`; project report `maximal-spherical-sandwich.md` (126/127 product states, 100 cone types).
