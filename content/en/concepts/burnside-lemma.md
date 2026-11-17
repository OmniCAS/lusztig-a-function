## Statement

Let a finite group \(G\) act on a finite set \(X\), and let \(X^g=\{x\in X:gx=x\}\). Then the number of orbits is

\[
|X/G|=\frac1{|G|}\sum_{g\in G}|X^g| .
\]

Proof: count the set \(\{(g,x):gx=x\}\) in two ways: \(\sum_g|X^g|=\sum_x|\operatorname{Stab}_G(x)|=\sum_x|G|/|Gx|=|G|\cdot|X/G|\) (using the orbit–stabilizer relation of [[group-action]]).

**Colouring form**: if \(G\) permutes a finite set \(E\) and \(X\) is the set of all maps from \(E\) to \(k\) colours, then \(|X^g|=k^{c(g)}\), where \(c(g)\) is the number of cycles of \(g\) on \(E\).

## Intuition

“The average number of fixed points equals the number of orbits.” There is no need to list the orbits one by one; it suffices to count fixed points by conjugacy class.

## Examples

A rank-4 Coxeter matrix amounts to attaching a label to each of the 6 edges of \(K_4\). Relabeling the generators gives an action of \(S_4\) on these 6 edges, and the isomorphism classes are exactly the orbits. The number of cycles on the edges for each conjugacy class:

- identity (1 element): 6;
- transpositions (6 elements): 4; for example \((12)\) fixes the edges \(\{1,2\},\{3,4\}\) and swaps \(\{1,3\}\leftrightarrow\{2,3\}\), \(\{1,4\}\leftrightarrow\{2,4\}\);
- double transpositions (3 elements): 4;
- 3-cycles (8 elements): 2;
- 4-cycles (6 elements): 2 (one 4-cycle and one 2-cycle).

Hence the number of isomorphism classes with \(k\) labels is \((k^6+9k^4+14k^2)/24\).

- \(k=2\) (labels \(\{2,3\}\)): \((64+144+56)/24=11\), the number of isomorphism classes of graphs on 4 vertices; 6 of them are connected.
- \(k=7\) (labels \(\{2,3,4,5,6,7,\infty\}\)): \(5831\). If one also requires the Coxeter graph to be connected (i.e. \(W\) irreducible), the number reported by LeanProver is 5,726 (`maximal-spherical-sandwich.md`). The set of connected matrices is stable under \(S_4\), so Burnside's lemma applies to it as well.

## Role in the problem

[[rank4-class-counting]]: the main project script `projects/08-30-lusztig-a-function-boundedness/scripts/analyze_tail_literature_coverage_all_outside_v2.py` uses Burnside's lemma to count under \(S_4\), sorting the labels into weighted buckets — 2, 3, the maximal label, the intermediate labels and \(\infty\) — and rechecks, layer by layer, the totals of each scanned layer (main project `progress.md`, entry of 2026-10-15). This provides an independent check of the statistics in [[rank4-frontier]] and [[literature-coverage]].

## Sources

- Standard combinatorics textbooks (Burnside's lemma, also called the Cauchy–Frobenius lemma).
- Main project `scripts/analyze_tail_literature_coverage_all_outside_v2.py` and `progress.md`, entry of 2026-10-15.
- Project report `maximal-spherical-sandwich.md` (5,726 connected rank-4 classes).
