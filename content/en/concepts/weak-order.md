## Definition

Let \((W,S)\) be a Coxeter system and \(\ell\) the [[length-reduced-word|length function]]. For \(u,w\in W\) define

\[
u\le_R w\iff \ell(w)=\ell(u)+\ell(u^{-1}w),\qquad u\le_L w\iff \ell(w)=\ell(wu^{-1})+\ell(u),
\]

called the **right weak order** and the **left weak order** respectively. Equivalently, \(u\le_R w\) if and only if \(w\) has a reduced word that has some reduced word of \(u\) as a **prefix**, i.e. there are \(s_1,\dots,s_k\in S\) with \(w=us_1\cdots s_k\) and \(\ell(us_1\cdots s_i)=\ell(u)+i\); \(u\le_L w\) corresponds to a **suffix** instead. Taking inverses interchanges the two: \(u\le_L w\iff u^{-1}\le_R w^{-1}\).

Basic properties (Björner–Brenti 2005 §3.1–3.2):

1. Both are [[poset|partial orders]], graded with \(\ell\) as rank function; the covering relations of \(\le_R\) are \(u\lessdot us\) (\(\ell(us)=\ell(u)+1\)).
2. The weak orders are stricter than the [[bruhat-order]] (fewer pairs of elements are comparable): prefixes and suffixes are subwords, so \(u\le_R w\) or \(u\le_L w\) implies \(u\le w\), but not conversely.
3. When \(W\) is finite, \((W,\le_R)\) and \((W,\le_L)\) are both lattices, with minimum \(e\) and maximum \(w_0\) (every \(u\) satisfies \(\ell(w_0)=\ell(u)+\ell(u^{-1}w_0)\)). On a general \(W\) it is a meet semilattice, and when \(W\) is infinite there is no maximum.
4. [[descent-set|Descent sets]]: for \(s\in S\), \(s\in D_R(w)\iff ws\le_R w\iff s\le_L w\), and \(s\in D_L(w)\iff s\le_R w\).
5. In terms of Chen–Hu's [[inversion-set|inversion set]] \(N(w)=\{\alpha>0:w\alpha<0\}\): \(u\le_L w\iff N(u)\subseteq N(w)\) (the reflection-set characterization of Björner–Brenti §3.1 translated into the language of roots; LeanProver checked it pair by pair in \(S_4\)).

## Intuition

\(u\le_R w\) says: in the Cayley graph, going from \(e\) to \(w\) by right multiplications by generators only, there is a shortest path through \(u\). In other words, \(w=u\cdot(u^{-1}w)\) is a length-additive decomposition without any cancellation. The Bruhat order allows deleting letters at arbitrary positions of a reduced word; the weak order only allows cutting off a whole suffix (right weak order) or prefix (left weak order).

The Hecke algebra only recognizes this kind of relation. For positive weights, \(x\le_R xy\) implies \(T_xT_y=T_{xy}\); conversely, if \(\ell(xy)<\ell(x)+\ell(y)\), terms with a factor \(\xi_s\) necessarily appear in the expansion (for the positivity argument see step 4 of the proof in [[sandwich-necessary]]).

## Examples

\(A_2=S_3\), \(s=(12)\), \(t=(23)\). In the diagram below, the right weak order is on the left and the Bruhat order on the right (checked by a LeanProver script):

```
      sts                 sts
     /   \               /   \
   st     ts           st     ts
   |       |           | \   / |
   |       |           |  \ /  |
   |       |           |  / \  |
   s       t           s       t
     \   /               \   /
       e                   e
```

The right weak order has 6 covering edges; it is a hexagon, and also a lattice. The Bruhat order has the two extra edges \(s<ts\), \(t<st\), 8 in all: \(s\) is a subword of \(ts\), but not a prefix. The left weak order contains exactly \(s<ts\), \(t<st\), and not \(s<st\), \(t<ts\).

A cone type is exactly an upper set of the right weak order translated back to \(e\): \(\{x:s\le_R x\}=\{s,st,sts\}=s\cdot\{e,t,ts\}\), in agreement with \(\mathcal T(s)=\{e,t,ts\}\) in [[cone-types]].

## Role in the problem

- **Coset representatives**: \(u\in W^I\iff u\le_R us\ (\forall s\in I)\iff u\le_R uv\ (\forall v\in W_I)\). In the decomposition \(w=u\cdot v\) (\(u\in W^I\), \(v\in W_I\)), \(u\le_R w\) and \(v\le_L w\) ([[coset-representatives]]).
- **Cone types**: \(\mathcal T(w)=\{v:w\le_R wv\}\), so the upper set of \(w\) in the right weak order is exactly \(w\,\mathcal T(w)\).
- **Sandwich**: \(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\) if and only if \(x\le_R xw_I\le_R xw_Iy\) is a chain in the right weak order. \(x\in W^I\) guarantees the first inequality, while \(y\in{}^IW\) only guarantees \(w_I\le_R w_Iy\). The sandwich proposition is about the second inequality, i.e. \(y\in\mathcal T(xw_I)\) ([[sandwich-cone-type]]).

Why the weak order and not the Bruhat order: the proof of sandwich first uses \(T_{xw_I}=T_xT_{w_I}\), \(T_{w_Iy}=T_{w_I}T_y\) to rewrite the product as \(T_xT_{w_I}^2T_y\), and then uses “when \(xw_I\not\le_R xw_Iy\), \(T_{xw_I}T_y\) necessarily contains a \(\xi\)-term” to produce excess degree. Both steps are questions of whether \(a\le_R ab\) holds. A Bruhat relation \(u\le w\) does not control \(\ell(u^{-1}w)\). For example, in \(A_2\), \(s\le ts\), but \(T_sT_{s\cdot ts}=T_sT_{sts}=T_{ts}+\xi T_{sts}\ne T_{ts}\). In KL theory the Bruhat order is used to control supports (\(r_{y,w}\), \(p_{y,w}\) are nonzero only for \(y\le w\)); the bookkeeping of lengths uses the weak order.

## Common pitfalls

- **Notational clash**: Lusztig 2003 §8 uses \(\le_L,\le_R\) for the cell preorders ([[cells]]), which are completely different from the weak orders.
- The names left and right are not used consistently in the literature. This page follows Björner–Brenti: the right weak order multiplies generators on the right, and when \(u\le_R w\), \(u\) is a prefix.
- \(x\le_R xw_I\) and \(w_I\le_R w_Iy\) holding simultaneously does not imply \(xw_I\le_R xw_Iy\); the page on coset representatives gives a counterexample in \(A_3\).

## Sources

- Björner–Brenti 2005 Chapter 3 (§3.1 definition and basic properties, §3.2 lattice properties).
- Lusztig 2003 §8 (notation for the cell preorders).
- Project report `maximal-spherical-sandwich.md` (the cone-type reformulation of sandwich).
- LeanProver script `scripts/verify_kl_examples.py` (the three Hasse diagrams of A₂ and the cone types; the lattice properties, the descent-set characterization and the inversion-set characterization in \(S_3\), \(S_4\)).
