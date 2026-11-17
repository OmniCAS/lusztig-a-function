## Definition

The set of reflections of a Coxeter system \((W,S)\) is the set of all conjugates of elements of \(S\):

\[
T=\bigcup_{w\in W}wSw^{-1}.
\]

The elements of \(S\) are called simple reflections. Basic facts:

1. Every \(t\in T\) is an involution, and \(\ell(t)\) is odd (\(\operatorname{sgn}(t)=-1\)).
2. Let \(w=s_1\cdots s_k\) be reduced, and let \(t_i=s_1\cdots s_{i-1}s_is_{i-1}\cdots s_1\). Then \(t_1,\dots,t_k\) are pairwise distinct, and
\[
\{t_1,\dots,t_k\}=\{t\in T:\ell(tw)<\ell(w)\}
\]
depends only on \(w\), not on the reduced word (Lusztig 2003 Proposition 1.6, Lemma 2.2). So this set has exactly \(\ell(w)\) elements. The right-hand version is \(\{t\in T:\ell(wt)<\ell(w)\}=\{s_k\cdots s_{i+1}s_is_{i+1}\cdots s_k\}\).
3. Geometrically, \(T\) is in one-to-one correspondence with the set \(\Phi^+\) of positive roots: \(\alpha=w\alpha_s\mapsto\sigma_\alpha=wsw^{-1}\), which acts on \(V\) by \(\sigma_\alpha v=v-2\operatorname{B}(v,\alpha)\alpha\) and is the reflection in \(H_\alpha\) on \(V^*\) (Chen–Hu v10 §2.1). For \(t\in T\): \(wt<w\iff w\alpha_t\in\Phi^-\) (the proof of Chen–Hu Lemma A.1 cites Humphreys Proposition 5.7).

## Intuition

The simple reflections are the walls of the fundamental chamber; the reflections are all the walls of all the chambers. \(t_1,\dots,t_k\) are exactly the reflections corresponding to the walls crossed in turn by the gallery \(C\to s_1C\to s_1s_2C\to\cdots\to wC\).

## Examples

- \(A_2\): \(T=\{s,t,sts\}\), i.e. the three transpositions \((12),(23),(13)\). For \(w=sts\): \(t_1=s\), \(t_2=sts\), \(t_3=ststs=t\); together they form all of \(T\), consistent with \(\ell(sts)=3\).
- \(A_n=S_{n+1}\): \(T\) is the set of all transpositions, \(|T|=n(n+1)/2\).
- \(I_2(m)\): \(T\) consists of the \(m\) elements of odd length; for odd \(m\), \(s\) and \(t\) are conjugate (for \(m=3\), \(s=(ts)\,t\,(ts)^{-1}\)); for even \(m\) they are not. In the infinite dihedral group, \(T\) consists of all the elements of odd length, of which there are infinitely many.

## Role in the problem

- The [[bruhat-order]] and the [[bruhat-graph]] are both defined via \(T\).
- [[appendix-a-bruhat-paths]]: Appendix A of Chen–Hu uses exactly the reflections \(t_i=s_1\cdots s_{i-1}s_is_{i-1}\cdots s_1\) given by a reduced word of \(y\), and defines \(L'(wsw^{-1}):=L(s)\). This is well defined on \(T\), because conjugate simple reflections have equal weights.
- [[root-hyperplanes]]: \(\mathfrak P\leftrightarrow T\leftrightarrow\Phi^+\). The [[inversion-set]] \(N(w)\) corresponds to \(\{t:\ell(wt)<\ell(w)\}\), so \(|N(w)|=\ell(w)\).
- [[chamber-path]]: \(\sigma_n=x_ns_{i_n}x_n^{-1}\in T\) and its wall \(H_n\).
- [[dihedral-criterion]]: two reflections generate a dihedral subgroup.

## Common pitfalls

- \(T\ne S\); for an infinite group, \(T\) is usually infinite.
- An involution is not necessarily a reflection: in \(A_1\times A_1\), \(st\) is an involution but has length 2 (even), so it is not a reflection; the longest element of \(A_3\) is also an involution, of length 6.

## Sources

- Chen–Hu v10 §2.1, Appendix A.
- Lusztig 2003 after Corollary 1.4 (definition of \(T\)), Proposition 1.6, Lemma 2.2, §3.1.
- Björner–Brenti 2005 Chapter 1; Humphreys 1990 §5.7.
