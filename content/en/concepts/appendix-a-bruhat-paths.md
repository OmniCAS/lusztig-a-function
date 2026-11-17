## Statement

Chen–Hu v10 Appendix A notes that its content comes from an anonymous referee. Write \(T=\bigcup_{w\in W}wSw^{-1}\) for the set of reflections and \(<\) for the Bruhat order. For a reflection \(r\), \(wr\) and \(w\) are always comparable, and \(wr<w\iff\ell(wr)<\ell(w)\).

**Lemma A.1.** Let \(t\in T\) and \(u,u'\in W\), with \(tu>u\). Then

\[
u't<u'\iff u'tu<u'u .
\]

Proof: the standard fact (Humphreys 1990 Proposition 5.7) is \(wr<w\iff w\alpha_r\in\Phi^-\), where \(\alpha_r\) is the positive root corresponding to \(r\). Write \(u'tu\) as \(u'u\cdot(u^{-1}tu)\). From \(tu>u\) one gets \(\alpha_{u^{-1}tu}=u^{-1}\alpha_t\in\Phi^+\), and \(u'u\cdot u^{-1}\alpha_t=u'\alpha_t\). So \(u'tu<u'u\iff u'\alpha_t\in\Phi^-\iff u't<u'\).

**Rewriting as paths.** Fix a reduced expression \(y=s_1\cdots s_k\) and let

\[
t_i:=s_1\cdots s_{i-1}\,s_i\,s_{i-1}\cdots s_1\in T\qquad(i=1,\dots,k).
\]

A direct computation shows that \(t_iy\) is \(y\) with the \(i\)-th letter deleted; likewise \(xt_{i_1}\cdots t_{i_n}y\) is the element obtained by deleting \(s_{i_1},\dots,s_{i_n}\). Condition (1.3) (for all \(n\)) is equivalent to the increasing path in the Bruhat order (equation (A.1))

\[
P:\quad xy<xt_{i_1}y<xt_{i_1}t_{i_2}y<\cdots<xt_{i_1}t_{i_2}\cdots t_{i_p}y .
\]

Derivation: for each \(n\), take in Lemma A.1

\[
u'=xs_1\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_{n-1}}}\cdots s_{i_n-1},\qquad t=s_{i_n},\qquad u=s_{i_n+1}\cdots s_k .
\]

Since \(y\) is reduced, \(tu>u\). Hence \(u't<u'\) (i.e. (1.3)) if and only if \(xt_{i_1}\cdots t_{i_{n-1}}y<xt_{i_1}\cdots t_{i_n}y\).

Let \(L'(wsw^{-1}):=L(s)\); this is a well-defined function on \(T\). Then (1.2) can be written as

\[
T_xT_y=\sum_P\zeta_P\,T_{z_P},\qquad
z_P=xt_{i_1}\cdots t_{i_p}y,\qquad
\zeta_P=\prod_{n=1}^{p}\bigl(v^{L'(t_{i_n})}-v^{-L'(t_{i_n})}\bigr),
\]

where \(P\) runs over the paths of the form (A.1). Here \(z_P=z_I\) and \(\zeta_P=\xi_I\).

## Intuition

Deleting the \(i\)-th letter amounts to multiplying \(y\) on the left by the reflection \(t_i\). So a deletion sequence is a path that starts at \(xy\) and multiplies by a reflection at each step, each step being an edge of the [[bruhat-graph|Bruhat graph]]; (1.3) says exactly that every step goes up.

A conclusion that seems counterintuitive at first: the more one deletes, the higher the end point is in the Bruhat order. This does not contradict the “descent condition”: what goes down in length is the current element before the deletion, and what goes up is the resulting element. The simplest example is \(T_sT_s=T_e+\xi T_s\): the end point \(s\) of the deletion is higher than the end point \(e\) without deletion.

## Examples

Take \(A_2\), \(x=y=w_0=sts\).

- \(t_1=s\), \(t_2=sts\), \(t_3=ststs=t\).
- \(I=\{1,2,3\}\) corresponds to the path \(e<t<st<sts\): \(xy=e\); deleting \(s_1\) gives \(xs_2s_3=t\); deleting \(s_2\) as well gives \(st\); deleting \(s_3\) as well gives \(sts\).
- \(I=\{2\}\) corresponds to the path \(e<sts\) (\(xt_2y=w_0^3=w_0\)).

This agrees with the \(z_I\) listed in the example on [[deletion-sequence]].

## Role in the problem

Appendix A writes (1.2)–(1.3) in a combinatorial language that does not depend on the chamber picture, which makes it easy to connect with the existing tools of the Bruhat order and of KL theory; it is another point of view for understanding [[deletion-sequence]]. The proof in Appendix B ([[appendix-b-theorem]]) does not depend on Appendix A.

## Common pitfalls

- \(t_i\) depends on the prefix \(s_1\cdots s_{i-1}\) of the reduced expression; it is not \(s_i\) itself.
- The path is increasing, which does not contradict the descent condition (see above).
- \(L'(t_{i_n})=L(s_{i_n})\), because \(t_{i_n}\) and \(s_{i_n}\) are conjugate; so \(\zeta_P\) and \(\xi_I\) are the same quantity.

## Sources

- Chen–Hu v10 Appendix A: Lemma A.1, equation (A.1), \(L'\) and \(\zeta_P\); the beginning of the appendix notes that it comes from an anonymous referee, and the last sentence of §1.3 also says that the content of the appendices was supplied by the referees.
- Humphreys 1990 Proposition 5.7 (the standard fact cited in the paper).
