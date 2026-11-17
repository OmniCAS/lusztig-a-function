## Definition

Let \(S\) be a finite set. A Coxeter matrix on \(S\) is a symmetric matrix \(M=(m_{st})_{s,t\in S}\) satisfying

\[
m_{ss}=1,\qquad m_{st}=m_{ts}\in\{2,3,4,\dots\}\cup\{\infty\}\quad(s\ne t).
\]

\(|S|\) is called the rank. Chen–Hu always assume that the rank is finite.

**Coxeter graph** \(\Gamma(M)\): its vertex set is \(S\); \(s\ne t\) are joined by an edge if and only if \(m_{st}\ge3\), and the edge is labeled \(m_{st}\), with the label 3 usually omitted. Thus \(m_{st}=2\) corresponds exactly to “no edge”. When \(\Gamma(M)\) is connected, \(M\) (and the corresponding Coxeter group) is called irreducible.

Differences in convention: in the case \(m_{st}\in\{2,3,4,6,\infty\}\), Lusztig 2003 §1.1 instead uses single, double, triple and quadruple lines to represent \(m_{st}=3,4,6,\infty\) respectively; Chen–Hu's Example 5.3 writes the numbers directly on the edges.

## Intuition

\(m_{st}\) records the order of \(st\), and the graph only shows the pairs of generators that do not commute. The Coxeter group is completely determined by the matrix; conversely, the order of \(st\) in the group is exactly \(m_{st}\) (Lusztig 2003 Proposition 1.3(b)), so the matrix is also determined by \((W,S)\).

## Examples

- \(A_3\): \(M=\begin{pmatrix}1&3&2\\3&1&3\\2&3&1\end{pmatrix}\), and the graph is the path \(s_1 - s_2 - s_3\).
- \(I_2(m)\): \(M=\begin{pmatrix}1&m\\m&1\end{pmatrix}\), a single edge labeled \(m\); \(m=\infty\) is the infinite dihedral group.
- \(\widetilde A_2\): all three off-diagonal entries are 3, and the graph is a triangle.
- Chen–Hu Example 5.3: \(M=\begin{pmatrix}1&6&2&2\\6&1&3&3\\2&3&1&2\\2&3&2&1\end{pmatrix}\). The graph has \(s_2\) at its center, joined to \(s_1\) (label 6), \(s_3\) and \(s_4\), with no edge between \(s_3,s_4\).

## Role in the problem

- The input of everything: the [[coxeter-system]] is defined by it, and the [[geometric-representation]] uses \(\operatorname{B}(\alpha_s,\alpha_t)=-\cos(\pi/m_{st})\).
- [[finite-cosine-set]]: in finite rank, the root inner products with \(|\operatorname{B}|<1\) take only finitely many values, which provides a finite number of colours for the Ramsey argument.
- LeanProver's rank-4 scan enumerates Coxeter matrices by isomorphism classes under the action of \(S_4\) ([[rank4-class-counting]]), and advances layer by layer according to the “maximal finite label” ([[rank4-frontier]], [[large-label-tail]]).
- The earlier results are stated in terms of the shape of the graph: complete graphs (Xi 2012), no label 3 (Li–Shi 2019), right-angled \(m_{st}\in\{2,\infty\}\) (Belolipetsky). The [[forbidden-prefix-lemmas]] depend only on the labels among a few generators.

## Common pitfalls

- \(m_{st}=2\) means that \(s,t\) commute and are not joined in the graph; it is not “an edge labeled 2”. An edge with the label omitted means 3.
- \(m_{st}=\infty\) means that there is no relation, not that “the order is very large”.

## Sources

- Björner–Brenti 2005 §1.1; Humphreys 1990 §5.1 (general Coxeter matrices), Chapter 2 (Coxeter graphs of finite type).
- Lusztig 2003 §1.1, Proposition 1.3, §1.11.
- Chen–Hu v10 §2.1 (\(m_{st}\) is the order of \(st\)), Example 5.3.
