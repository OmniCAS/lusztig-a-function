## Content

**Status (November 2026).** The maximal spherical sandwich proposition now holds for every Coxeter group of finite rank: it follows from Conjecture 13.4, which was proved in Tang's preprint and verified by the Lean formalization of this site ([[sandwich-open-question]]). This page records earlier work (up to 2026-10-15) on finding a counterexample or a combinatorial proof in rank 4; “open” here only means that no independent combinatorial proof exists.

**Motivation.** [[rank4-frontier]] scans rank-4 matrices layer by layer by their largest finite label \(M\). There are infinitely many layers, and the number of classes per layer keeps growing, so the scan can never be finished. To settle rank 4 completely, one must give an argument for all sufficiently large \(M\) **at once**, i.e. an argument that does not itself depend on \(M\) (“uniform in \(M\)”), instead of computing each \(M\) separately. The “large-label tail” is the part of the rank-4 matrices whose largest finite label \(M\) is large; the project reports take \(M\ge17\).

**Step 1: reduction by finite types (proved directly from the classification).** Let \(M\ge17\) be the largest finite label of a connected rank-4 matrix. By [[finite-coxeter-classification]]:

- the only irreducible finite types of rank 3 are \(A_3,B_3,H_3\), whose longest elements have lengths 6, 9, 15, all smaller than \(M\);
- the reducible finite types of rank 3 are \(A_1\times I_2(k)\) (length \(k+1\)) and \(A_1^3\) (length 3);
- in rank 2, \(I_2(k)\) has length \(k\le M\) (see [[dihedral-coxeter-i2m]]);
- the connected finite types of rank 4 (\(A_4,B_4,D_4,F_4,H_4\)) all have labels \(\le5\), so \(S\) itself is not spherical.

Hence the only spherical subsets of length \(\ge M\) are \(I_2(M)\) (length \(M\)), \(A_1\times I_2(M-1)\) (length \(M\)) and \(A_1\times I_2(M)\) (length \(M+1\)), and there are two cases:

1. if some edge \(\{a,b\}\) with label \(M\) has an outside vertex \(c\) that commutes with each of \(a,b\) (\(m_{ac}=m_{bc}=2\)), then \(N(W)=M+1\) and the maximizers are of type \(A_1\times I_2(M)\);
2. otherwise \(N(W)=M\), and the maximizers are edges of type \(I_2(M)\), possibly tied with \(A_1\times I_2(M-1)\).

So only three **target shapes** remain: \(I_2(M)\); \(A_1\times I_2(M)\); \(I_2(M)\) tied with \(A_1\times I_2(M-1)\).

**Step 2: what has to be proved.** For each maximizer \(I\) of each shape, and each way of attaching the remaining vertices, prove that \(w_I\) is the unique shortest cone representative whose right descent set is exactly \(I\) (condition 3 of [[sandwich-cone-type]]), with a proof uniform in \(M\). Here \(w_I\) is, respectively, the alternating word of length \(M\) on the \(M\)-edge; the commuting generator \(c\) times the alternating word of length \(M\); and \(c\) times the alternating word of length \(M-1\) on the \(M-1\)-edge.

**Step 3: symbolic templates.** Replacing the concrete labels by the symbolic alphabet \(\{2,3,4,5,15,M-2,M-1,M,\infty\}\) and dividing out the \(S_4\) renumbering gives 12,155 canonical templates containing \(M\): 405 are \(A_1\times I_2(M)\)-dominant, 11,651 are \(I_2(M)\)-dominant, and 99 belong to the tie family. A template can have several maximizers; there are 16,428 “(template, maximizer)” pairs in all, called target incidences. The list of obligations for handling them one by one is in [[tail-obligations]].

## Intuition

When \(M\) is large, the \(I_2(M)\) core is a very long alternating word, and the outside vertices can interact with it only at its two ends. The classification of finite types guarantees that a maximizer always contains this long edge, or contains the second-longest \(M-1\) edge (the tie family). In the numerical experiments the number of automaton states grows strictly linearly with \(M\), which suggests that the automaton contains an “alternating chain” that lengthens with \(M\). What the tail proof aims to do is to replace the numerical computation for each \(M\) by a description containing the parameter \(M\).

## Examples

Take \(M\ge17\), with vertices 1, 2, 3, 4.

- **Tie family**: \(m_{34}=M\), \(m_{23}=M-1\), \(m_{14}=3\), all others 2. \(\{3,4\}\) is \(I_2(M)\); in \(\{1,2,3\}\), vertex 1 commutes with both 2 and 3, so it is \(A_1\times I_2(M-1)\). Both have length \(M\). Among the other three-element subsets, \(\{1,2,4\}\cong A_2\times A_1\) has length 4, while \(\{1,3,4\}\) (labels \(2,3,M\)) and \(\{2,3,4\}\) (labels \(M-1,2,M\)) are both infinite. So \(N(W)=M\), with two tied maximizers.
- **\(A_1\times I_2(M)\)-dominant**: \(m_{34}=M\), \(m_{12}=m_{23}=3\), all others 2. Vertex 1 commutes with both 3 and 4, so \(\{1,3,4\}\cong A_1\times I_2(M)\) and \(N(W)=M+1\).
- **\(I_2(M)\)-dominant**: \(m_{34}=M\), \(m_{14}=m_{24}=3\), all others 2. The unique maximizer is \(\{3,4\}\), and \(N(W)=M\) (\(\{1,2,4\}\cong A_3\) has length only 6). This is exactly the shape of Example 5.3 with the label 6 replaced by \(M\): both outside vertices are joined by 3 to one end of the core and commute with the other end.

## Evidence and scope

- The reduction by finite types is a rigorous argument (report `large-label-tail-maximizer-reduction.md` and its script).
- Representative matrices of the three families, for \(M\in\{17,18,19,20,25,30,40,60\}\), 24 in all, were all decided, and in all of them the shortest cone representative of each maximizer is unique. The state counts are strictly linear: for the \(I_2(M)\) family both the elementary and the minimal cone state counts are \(2M+37\); for the \(A_1\times I_2(M)\) family they are \(4M+138\) / \(4M+136\); for the tie family \(6M+54\) / \(6M+52\).
- The 48 samples kept in the scans of the label-19, 20 and 21 layers in which “the maximizer does not contain the designated \(M\)-edge” all belong to the tie family with \(A_1\times I_2(M-1)\).
- **Not proved**: cone uniqueness uniformly in \(M\). This is the part of [[tail-obligations]] that is still open.
- **Unchecked gap**: the reports do not explain why the labels 6–14 and 16 to \(M-3\) can be replaced by representative values such as 4, 5, 15 from the alphabet. Without this lemma, the 12,155 templates do not necessarily cover all matrices. The rows covered by the literature are not affected, because coverage depends only on whether the labels 2 and 3 occur (see [[literature-coverage]]).

## Role in the problem

It turns the scanning problem with infinitely many layers into finitely many symbolic obligations with the parameter \(M\). The tail argument applies for \(M\ge17\), and the scan has reached 23, so the two ranges overlap; once the tail proof is completed, together with the scan, the sandwich proposition in rank 4 is completely settled.

## Common pitfalls

- “Every maximizer contains a designated \(M\)-edge” is wrong: the \(A_1\times I_2(M-1)\) of the tie family does not contain it.
- Do not forget \(A_1\times I_2(M)\): its length is \(M+1\), not \(M\).
- Numerical checks on representative families cannot serve as a proof for all ways of attaching.
- In \(A_1\times I_2(M)\), the different reduced words produced by commutation represent the same element; they are not different cone representatives.

## Sources

- Main project report `reports/large-label-tail-maximizer-reduction.md` (reduction by finite types)
- Main project report `reports/large-label-tail-proof-obligations.md` (O1–O4, L1–L4 and common pitfalls)
- Main project report `reports/large-label-tail-attachment-obligations.md` (the 12,155 templates and the three buckets)
- Main project report `reports/large-label-tail-symbolic-certificate-input-spec.md` (the domain of the tail)
- Main project `progress.md`, the entries of 2026-09-06 (numerical checks on representative families, linear growth of the state counts, classification of structural samples)
- Research repository report `reports/rank-four-finite-label-frontier-through-22.md`, section “Large-label tail status”
