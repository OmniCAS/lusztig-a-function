## Definition

Let \(T\) be the set of [[reflections]]. For \(u,w\in W\), write \(u\to w\) if there is \(t\in T\) with \(w=ut\) and \(\ell(u)<\ell(w)\) (since \(ut=(utu^{-1})u\), this can equally be written as left multiplication by a reflection). The Bruhat order is defined by: \(u\le w\) if and only if there is a chain

\[
u=u_0\to u_1\to\cdots\to u_n=w .
\]

Chen–Hu write it \(\le\), and use \(u<w\) to mean \(u\le w\) and \(u\ne w\). It is a [[poset]].

Equivalent characterizations:

1. **Chain property**: one may require the length to increase by exactly 1 at each step (Lusztig 2003 §2.1 defines it this way).
2. **Subword property**: take any reduced word \(w=s_1\cdots s_q\) of \(w\); then \(u\le w\) if and only if \(u=s_{i_1}\cdots s_{i_r}\) for some subsequence \(i_1<\cdots<i_r\), and one can take \(r=\ell(u)\) (Lusztig 2003 Proposition 2.4).

Basic properties: graded by \(\ell\); intervals \([u,w]\) are finite; \(u\le w\Rightarrow u^{-1}\le w^{-1}\); for \(t\in T\), \(wt<w\iff\ell(wt)<\ell(w)\), i.e. two elements that differ by a reflection are always comparable; lifting property: if \(sz<z\), then \(y\le z\iff sy\le z\) (Lusztig 2003 Corollary 2.5); its restriction to \(W_I\) is the Bruhat order of \(W_I\) itself (Lusztig 2003 §9.6). When \(W\) is finite, \(e\) is the minimum, \(w_0\) the maximum, and \(w\mapsto w_0w\) reverses the order (Lusztig 2003 Lemma 11.3).

## Intuition

\(u\le w\) just means “\(u\) can be obtained by deleting some letters from a reduced word of \(w\)”. The deleted positions can be anywhere, which is much more permissive than the weak order (where one can only delete a prefix or a suffix).

## Examples

- \(A_2\): \(e<s,t<st,ts<sts\), with 8 covering relations in all. \(s\le ts\) (\(s\) is a subword of \(t\cdot s\)), even though \(ts\) does not begin with \(s\).
- \(I_2(m)\) and the infinite dihedral group: \(u<w\iff\ell(u)<\ell(w)\); the shorter elements all lie below the longer ones.
- \(A_3\): \(s_2\) and \(s_1s_3\) are incomparable, because \(s_2\) is not a subword of \(s_1s_3\), even though \(\ell(s_2)<\ell(s_1s_3)\).

## Role in the problem

- Chen–Hu write the length-decreasing condition in Bruhat-order notation (v10 equation (1.3)); Lemma 2.2(3): \(xs<x\iff x\alpha_s\in\Phi^-\iff xH_{\alpha_s}\) separates \(C\) and \(xC\).
- [[bruhat-graph]] and [[appendix-a-bruhat-paths]]: equation (1.3) is equivalent to an ascending path \(xy<xt_{i_1}y<\cdots\) in the Bruhat order.
- [[kl-basis]]: \(c_w=\sum_{y\le w}p_{y,w}T_y\), and the KL polynomials are nonzero only for \(y\le w\); this triangularity is the basis of [[a-function-vs-degree]].

## Common pitfalls

- The Bruhat order differs from the weak order. The right weak order \(u\le_Rw\) means \(\ell(w)=\ell(u)+\ell(u^{-1}w)\) (\(u\) is a prefix of \(w\)). In \(A_2\), \(s\le ts\) but \(s\not\le_Rts\). Cone types and the sandwich proposition use the length additivity of the weak order, not the Bruhat order.
- The Bruhat order is in general not a lattice: in \(A_2\), \(s,t\) have two minimal upper bounds, \(st\) and \(ts\).
- Distinct elements of the same length are never comparable.

## Sources

- Lusztig 2003 §2.1, Lemma 2.2, Proposition 2.4, Corollary 2.5, §9.6, Lemma 11.3.
- Björner–Brenti 2005 Chapter 2 (§2.1 definition, §2.2 subword property); Humphreys 1990 §5.9–5.10.
- Chen–Hu v10 §1.2, Lemma 2.2.
