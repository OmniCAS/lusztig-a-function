## Statement

**Theorem 1.5** (Chen–Hu v10). For a fixed Coxeter system \((W,S)\) of finite rank, there is a constant \(M\) such that every [[intersecting-set|intersecting set]] \(\mathfrak{Q}\) satisfies \(|\mathfrak{Q}|\le M\).

What §4 of the paper actually proves is

\[
|\mathfrak{Q}|<R(|S|+2;\,m),\qquad m=|\mathcal{C}ol|,
\]

where \(\mathcal{C}ol\) is the set of inner products of positive roots that occur in the interval \((-1,1)\) (finite, Lemma 2.6), and \(R(l;m)\) is the Ramsey number of Theorem 4.1. Both \(\dim V=|S|\) and \(m\) depend only on \((W,S)\).

## Intuition

The pairwise inner products of the roots in an intersecting set can take only finitely many values. Once the set is large enough, it must contain \(|S|+2\) roots with all pairwise inner products equal, and this is impossible in a space of dimension \(|S|\). For the details of the argument see [[ramsey-gram]].

## Examples

- **Finite type.** \(\mathfrak{P}\) itself is finite, and \(M=|\Phi^+|\) will do (§5.1).
- **Infinite dihedral.** No two distinct walls intersect, and a maximal intersecting set has only 1 wall.
- **Affine \(\widetilde A_2\).** A maximal intersecting set has 3 walls, while the Ramsey bound is \(R(5;2)=R(5,5)\) (\(m=2\)): a huge gap.
- **[[example-5-3]].** There is an intersecting set of size 7. Theorem 1.5 guarantees an upper bound, but the paper does not determine the exact maximum; the project report conjectures-and-next-questions.md lists “is \(N'(W)\) of this example 7 or larger?” as an open question.

## Role in the problem

It guarantees that [[intersecting-invariant|N'(W)]] is finite, and so, combined with [[chen-hu-thm-1-4]], gives [[chen-hu-main-theorem]]. Apart from guaranteeing that \(L_m=\max_sL(s)\) exists, the hypothesis of “finite rank” is used entirely here: the dimension \(|S|\) is finite, and the number of colours is finite.

## Common pitfalls

- \(M\) depends only on \((W,S)\), not on \(x,y\) or on the weight function \(L\).
- It is a bound for **all** intersecting sets, not only for those produced by Theorem 1.4, so it may be far larger than the number of deletions actually needed (Example 5.3).
- The explicit bound \(R(|S|+2;m)\) is numerically enormous and serves only to establish finiteness.

## Sources

- Chen–Hu v10 Theorem 1.5, §4 (Theorem 4.1 and the proof), Lemma 2.6.
- Project reports proof-strategy.md §7, definitions-and-theorems.md §7, conjectures-and-next-questions.md §6.
