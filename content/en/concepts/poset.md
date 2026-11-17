## Content

- A **partial order** \(\le\) on a set \(P\) is reflexive, antisymmetric and transitive. A relation that is only required to be reflexive and transitive is called a **preorder**; for a preorder, \(x\le y\le x\) defines an equivalence relation, and the preorder induces a partial order on the equivalence classes.
- \(x<y\) means \(x\le y\) and \(x\ne y\). \(y\) **covers** \(x\) if \(x<y\) and there is no \(z\) with \(x<z<y\); the graph showing only the covering relations is called the Hasse diagram.
- The **interval** \([x,y]=\{z:x\le z\le y\}\).
- A **chain** is a subset of pairwise comparable elements; an **antichain** is a subset of pairwise incomparable elements.
- **Graded**: there is a rank function \(\rho\) such that \(\rho(y)=\rho(x)+1\) whenever \(y\) covers \(x\).

## Intuition

A partial order allows “some elements cannot be compared”. A chain is like a route climbing upward; an antichain is like a group of elements “on the same level, independent of one another”.

## Examples

The Bruhat order on \(S_3=A_2\) (\(s=(12)\), \(t=(23)\)): \(e<s,t<st,ts<sts\); the Hasse diagram has 8 covering edges in all, and the order is graded with the length \(\ell\) as rank function. \(\{s,t\}\) and \(\{st,ts\}\) are antichains, and \(e<s<st<sts\) is a maximal chain.

An example of a preorder: on \(\mathbb Z\), let \(x\preceq y\) if and only if \(|x|\le|y|\); \(1\) and \(-1\) are each \(\preceq\) the other but are not equal, so this is not a partial order.

## Role in the problem

- The [[bruhat-order]] is a graded partial order with length as rank, and its intervals are finite; the KL polynomials are indexed with respect to it.
- The [[dominance-order]] is a partial order on the root system. Appendix B proves that, within one inversion set \(N(w)\), the 2-spherical sets are exactly the dominance antichains ([[inversion-set-inner-products]]); on this basis [[dominance-antichain-filter]] proposes to use long antichains as a filter.
- [[cells]] are defined by the preorders \(\le_L,\le_R,\le_{LR}\); the cells are their equivalence classes.
- Another commonly used partial order is the weak order: \(u\le_R w\) if and only if \(\ell(w)=\ell(u)+\ell(u^{-1}w)\). Cone types and the sandwich proposition use this “length-additive” relation, not the Bruhat order.

## Sources

- Stanley, *Enumerative Combinatorics* Vol. 1, Chapter 3.
- Björner–Brenti 2005 Chapters 2–3 (Bruhat order and weak order).
- Chen–Hu v10 Appendix B (the dominance partial order); Lusztig 2003 Chapter 8 (the cell preorders).
