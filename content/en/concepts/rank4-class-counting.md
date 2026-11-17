## Content

**What is counted.** A rank-4 Coxeter matrix is determined by the labels \(m_{st}\in\{2,3,4,\dots\}\cup\{\infty\}\) on its 6 edges (between the 4 vertices, pairwise) (see [[coxeter-matrix]]). Two matrices that differ only by a renumbering of the vertices define the same Coxeter system, so what has to be counted are the orbits under the action of \(S_4\): \(S_4\) permutes the vertices and hence the 6 edges. The scan handles only **connected** matrices, i.e. those whose edges with label \(\ge3\) (including \(\infty\)) form a connected graph. The scan is layered by the “largest finite label”:

- the label-\(\le7\) layer: labels taken from \(\{2,\dots,7,\infty\}\);
- the label-\(k\) layer (\(k\ge8\)): labels taken from \(\{2,\dots,k,\infty\}\), and \(k\) must occur.

**Burnside counting.** By [[burnside-lemma]], for any property \(P\) invariant under the action of \(S_4\),
\[
\#\{\text{orbits satisfying }P\}=\frac1{24}\sum_{g\in S_4}\#\{\text{label assignments fixed by }g\text{ and satisfying }P\}.
\]
An assignment is fixed by \(g\) if and only if it is constant on each cycle of the action of \(g\) on the edges. The cycle structure of \(S_4\) on the 6 edges is: the identity (1 element) has 6 cycles of length 1; transpositions (6 of them) and double transpositions (3) both have 2 cycles of length 1 plus 2 cycles of length 2; 3-cycles (8) have 2 cycles of length 3; 4-cycles (6) have 1 cycle of length 4 plus 1 cycle of length 2.

**The bucketing trick.** The properties used in the counts (connected, contains the label \(k\), contains 2, contains 3) depend only on which “bucket” the label of each edge falls into: \(\{2\}\), \(\{3\}\), \(\{4,\dots,k-1\}\), \(\{k\}\), \(\{\infty\}\). So it suffices to choose a bucket for each cycle and multiply by the sizes of the buckets (the middle bucket has \(k-4\) values). This way each layer needs only a few hundred operations, instead of enumerating the \(k^6\) raw assignments (the label-22 layer has \(22^6=113{,}379{,}904\) of them).

## Intuition

The scanning program enumerates the normal form of each isomorphism class directly, and splits the space of raw assignments into shards that run in parallel. A small mistake in the sharding or the normalization could silently drop a batch of matrices, and “0 counterexamples” cannot reveal such an omission. Burnside counting gives a completely independent total, used to check that “the number of classes scanned” is exactly “the number of classes there should be”. The same counts also give, along the way, how many matrices in each layer are “mixed graphs” (containing both the labels 2 and 3).

## Examples

**Rank 3, labels only from \(\{2,3\}\).** The connected cases are only the path (\(A_3\)) and the triangle (affine \(\widetilde A_2\)), 2 classes in all. Burnside check: the identity fixes 4 connected assignments (3 paths plus 1 triangle); each transposition fixes 2 (the path symmetric in its two edges, and the triangle); each 3-cycle fixes 1 (the triangle). Hence
\[
\frac{4+3\cdot2+2\cdot1}{6}=2.
\]

**Rank 4, labels only from \(\{2,3\}\).** With the cycle structure above, the numbers of fixed connected assignments are 38, 8, 10, 2, 2 in turn, so
\[
\frac{38+6\cdot8+3\cdot10+8\cdot2+6\cdot2}{24}=\frac{144}{24}=6,
\]
which matches exactly the 6 connected simple graphs on 4 vertices. Among them, the path is \(A_4\), the star is \(D_4\), and the 4-cycle is the affine \(\widetilde A_3\).

## Evidence and scope

The main project's script did Burnside counts for the label-\(\le7\) layer and for each layer from 8 to 23, and all 17 layers agree with the scan totals. For example: the \(\le7\) layer 5,726, the label-8 layer 6,622, the label-22 layer 1,165,241, the label-23 layer 1,460,822. In total 6,270,858 classes, of which 295,307 (4.7%) are mixed graphs.

This check only proves that the enumeration is complete (the class counts match); it does not check whether each class was decided correctly.

## Role in the problem

It provides an independent check of “everything was scanned” for [[rank4-frontier]], and yields the statistic in [[literature-coverage]] that “only 4.7% of the scanned classes are not covered by the literature”.

## Sources

- Main project script `scripts/analyze_tail_literature_coverage_all_outside_v2.py` (function `layer_counts`)
- Main project report `reports/large-label-tail-literature-coverage-all-outside-v2.md`, section “Finished rank-four scan layers”
- Main project `progress.md` 2026-10-15
- Burnside's lemma: standard textbooks on combinatorics
