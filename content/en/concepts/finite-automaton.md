## Content

Let the alphabet \(\Sigma\) be finite (on this site \(\Sigma=S\)). A deterministic finite automaton (DFA) \(\mathcal M=(Q,\Sigma,\delta,q_0,F)\) consists of a finite set of states \(Q\), a transition function \(\delta:Q\times\Sigma\to Q\), an initial state \(q_0\) and a set of accepting states \(F\subseteq Q\). It reads the letters one at a time and accepts a word if, once the word has been read, it is in a state of \(F\). The set of accepted words is written \(L(\mathcal M)\). A language recognized by some DFA is called a regular language.

LeanProver uses three standard operations:

- **Product automaton**: state set \(Q_1\times Q_2\), \(\delta((p,q),a)=(\delta_1(p,a),\delta_2(q,a))\); it tracks two machines simultaneously.
- **Language inclusion**: \(L(\mathcal M_1)\subseteq L(\mathcal M_2)\) is decidable — it suffices to check in the product graph that \(F_1\times(Q_2\setminus F_2)\) is unreachable (with \(\mathcal M_2\) a complete DFA).
- **Minimization**: every regular language has a unique minimal DFA, whose states correspond to the Myhill–Nerode equivalence classes (\(u\sim u'\) if and only if for all \(v\), \(uv\in L\Leftrightarrow u'v\in L\)).

## Intuition

A DFA reads arbitrarily long words with a finite memory. So an infinite statement of the kind “holds for words of all lengths” becomes a reachability problem on a finite graph — this is exactly why LeanProver uses automata to turn infinite quantifiers into finite checks.

## Examples

The reduced words of the infinite dihedral group \(\langle s,t\mid s^2,t^2\rangle\) are exactly the words with no two equal adjacent letters. DFA: states \(q_0\) (start), \(q_s\) (the last letter was \(s\)), \(q_t\), and a dead state \(\bot\); \(\delta(q_s,s)=\bot\), \(\delta(q_s,t)=q_t\), symmetrically for \(q_t\), and \(\bot\) absorbs everything; the accepting states are \(\{q_0,q_s,q_t\}\). After a nonempty reduced word has been read, “which words can still follow” depends only on the last letter — this is exactly what [[cone-types]] look like in this group.

## Role in the problem

- [[cone-type-automaton]]: Brink–Howlett proved that the reduced words of any Coxeter group of finite rank form a regular language, with states given by elementary roots; the states of the minimal DFA correspond to cone types.
- [[example-5-3-certificate]]: the Brink–Howlett automaton of Example 5.3 has 174 elementary-inversion states, the product automaton of the Hecke expansion has \(174^2=30{,}276\) states, and a max-plus potential function proves \(A+B\le6\), \(A\le3\) edge by edge (project report `example-5.3-finite-state-proof.md`).
- [[sandwich-language-certificate]]: the language-inclusion checks for the two maximal cores involve 126 and 127 product states respectively, and the minimal DFA has 100 states (project report `maximal-spherical-sandwich.md`).
- Limitation: each automaton corresponds to one fixed Coxeter matrix; an infinite family with a parameter \(M\) needs a semantic bridge that is uniform in \(M\) ([[tail-obligations]]).

## Sources

- Standard textbooks on the theory of computation (e.g. Sipser, *Introduction to the Theory of Computation*, Chapter 1).
- Brink–Howlett 1993.
- Project reports `example-5.3-finite-state-proof.md`, `maximal-spherical-sandwich.md`.
