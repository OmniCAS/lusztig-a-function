## Definition

The Bruhat graph of a Coxeter system \((W,S)\) is a directed graph: its vertex set is \(W\), and there is an edge \(u\to w\) if and only if \(w=ut\) (\(t\in T\)) and \(\ell(u)<\ell(w)\). Since \(ut=(utu^{-1})u\), this can also be written \(w=t'u\) (\(t'\in T\)), which is the \(u\to tu\) of the registry summary.

- For each \(t\in T\), there is exactly one edge between \(u\) and \(ut\), pointing towards the end of greater length.
- \(\ell(t)\) is odd, so the length jump \(\ell(w)-\ell(u)\) along each edge is a positive odd number, not necessarily 1.
- The Bruhat order ([[bruhat-order]]) is the reachability relation of this graph; keeping only the edges with length difference 1 gives the Hasse diagram of the Bruhat order.

**The paths of Chen–Hu's Appendix A**. Fix a reduced word \(y=s_1\cdots s_k\) of \(y\), and let \(t_i=s_1\cdots s_{i-1}s_is_{i-1}\cdots s_1\in T\). For \(i_1<\cdots<i_p\), the length-decreasing condition (1.3) holds for all \(n\) if and only if

\[
xy<xt_{i_1}y<xt_{i_1}t_{i_2}y<\cdots<xt_{i_1}\cdots t_{i_p}y
\]

(v10 equation (A.1)). Consecutive terms differ by right multiplication by the reflection \(y^{-1}t_{i_n}y\), so each step is an edge of the Bruhat graph; moreover \(xt_{i_1}\cdots t_{i_p}y=xs_1\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_p}}\cdots s_k=z_I\). Hence

\[
T_xT_y=\sum_P\zeta_PT_{z_P},\qquad\zeta_P=\prod_{n=1}^p\big(v^{L'(t_{i_n})}-v^{-L'(t_{i_n})}\big),
\]

where \(L'(wsw^{-1}):=L(s)\).

## Intuition

The Bruhat graph records all relations of “differing by one reflection”, not just the covering relations. The expansion of \(T_xT_y\) is a sum over certain paths that start at \(xy\) and go up the graph, each step costing a factor of degree \(L'(t)\ge1\). So uniform boundedness is equivalent to: the numbers of steps of these paths are uniformly bounded.

## Examples

- The Bruhat graph of \(A_2=S_3\) has 9 edges: \(e\to s,\ e\to t,\ e\to sts,\ s\to st,\ s\to ts,\ t\to st,\ t\to ts,\ st\to sts,\ ts\to sts\). Every vertex has degree \(|T|=3\). The Hasse diagram has only 8 edges; the extra edge \(e\to sts\) jumps by 3 in length.
- Rank 1, \(x=y=s\): \(t_1=s\). \(I=\varnothing\) gives the path \(\{e\}\) and the term \(T_e\); \(I=(1)\) gives \(e<s\) and the term \(\xi_sT_s\). Together this is \(T_sT_s=T_e+\xi_sT_s\).
- \(A_2\), \(x=s\), \(y=st\): \(t_1=s\), \(t_2=sts\), \(xy=t\). \(I=(1)\) gives \(t<st\), which is allowed; \(I=(2)\) gives \(xt_2y=e\), and \(t<e\) is false, so it is not allowed; \(I=(1,2)\) is not allowed either. So \(T_sT_{st}=T_t+\xi_sT_{st}\), in agreement with the direct computation \((T_e+\xi_sT_s)T_t\).

## Role in the problem

[[appendix-a-bruhat-paths]] is a reformulation given by the referee. The key is Lemma A.1: if \(t\in T\) and \(tu>u\), then \(u't<u'\iff u'tu<u'u\). After the reformulation, the length-decreasing condition no longer depends on “the prefix that remains after deleting certain letters”, and becomes a condition on paths in the Bruhat graph; [[appendix-b-theorem]] then builds on this to give the 2-spherical version. What has to be proved is still that the number \(p\) of steps of such paths is uniformly bounded — which is exactly what [[chen-hu-thm-1-4]] and [[chen-hu-thm-1-5]] achieve together.

## Common pitfalls

- The Bruhat graph is not the Hasse diagram of the Bruhat order; it also has edges with length jumps greater than 1 (such as \(e\to sts\)).
- In the KL-theory literature (Dyer and others), an “increasing path” usually means a path whose edge labels increase with respect to some reflection order; such paths are used for \(R\)-polynomials. The paths of Chen–Hu's Appendix A merely go up step by step in the Bruhat order, with reflections determined by the reduced word of \(y\); the two are not the same concept.

## Sources

- Chen–Hu v10 Appendix A (equation (A.1), Lemma A.1).
- Björner–Brenti 2005 §2.1 (Bruhat graph), Chapter 5 (\(R\)-polynomials and paths in the Bruhat graph).
- Dyer 1991, “On the ‘Bruhat graph’ of a Coxeter system”, Compositio Math. 78.
