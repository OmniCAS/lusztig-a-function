## Statement

(Chen–Hu v10 Theorem 4.1, a special case of Ramsey's theorem) For all positive integers \(l,m\) there is a number \(R(l;m)\) such that: for every complete graph \(\Gamma\) with \(\ge R(l;m)\) vertices and every \(m\)-colouring of the edges of \(\Gamma\) (a map from the edge set to \(m\) colours \(\{c_1,\dots,c_m\}\)), there are \(l\) vertices such that all the edges between them have the same colour.

The smallest such \(R(l;m)\) is called a Ramsey number. In the two-colour case it is often written \(R(l,l)\).

## Intuition

Complete disorder is impossible: once a structure is large enough, one can always find a completely uniform substructure in it. The price is that the bounds are enormous; the theorem only guarantees existence.

## Examples

\(R(3;2)=6\). Upper bound: take any vertex \(v\) among 6 vertices; at least 3 of its 5 edges have the same colour, say \(va,vb,vc\) are red; if one of \(ab,bc,ca\) is red, we get a red triangle, otherwise \(abc\) is a blue triangle. Lower bound: colour the edges of the pentagon in \(K_5\) red and the edges of the pentagram blue; there is no monochromatic triangle.

It is known that \(R(3;3)=17\), while the exact value of \(R(5;2)\) is still unknown.

## Role in the problem

This is the core tool of [[chen-hu-thm-1-5]]; see [[ramsey-gram]]. Let \(\mathfrak Q\) be an intersecting set, and colour the edge \(\{P,Q\}\) with the colour \(\operatorname{B}(\alpha_P,\alpha_Q)\). By Lemma 2.6 ([[finite-cosine-set]]), only finitely many colours, \(m\) of them, are possible. If \(|\mathfrak Q|\ge R(r+2;m)\) (\(r=|S|=\dim V\)), we obtain \(r+2\) roots with all pairwise inner products equal, whose Gram matrix has rank at least \(r+1\), contradicting \(\dim V=r\). Hence

\[
|\mathfrak Q|<R(r+2;m),
\]

and \(N'(W)\) is finite.

This bound is extremely crude: even in rank 3 with only two colours, it involves the unknown \(R(5;2)\). So the conclusion of Chen–Hu is purely existential and gives no usable numerical bound; “replacing the crude Ramsey bound” is listed in [[open-directions]].

## Sources

- Chen–Hu v10 Theorem 4.1 and §4.
- Graham–Rothschild–Spencer, *Ramsey Theory*, §1.1 (the place cited by Chen–Hu).
