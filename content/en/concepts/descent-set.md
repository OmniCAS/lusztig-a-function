## Definition

For \(w\in W\), the right and left descent sets are

\[
D_R(w)=\{s\in S:\ell(ws)<\ell(w)\},\qquad D_L(w)=\{s\in S:\ell(sw)<\ell(w)\}.
\]

Clearly \(D_L(w)=D_R(w^{-1})\). Chen–Hu use the Bruhat-order notation \(ws<w\); for \(s\in S\), this is equivalent to \(\ell(ws)<\ell(w)\).

Equivalent characterizations (for \(s\in S\)):

\[
s\in D_R(w)\iff w\text{ has a reduced word ending in }s\iff w\alpha_s\in\Phi^-\iff wH_{\alpha_s}\text{ separates }C\text{ and }wC .
\]

The first equivalence comes from the [[exchange-condition]]; the other two are Chen–Hu Lemma 2.2(3) ([[descent-root-criterion]]).

**Descent sets are always spherical**: let \(J=D_R(w)\); then \(W_J\) is finite, and \(w=u\,w_J\) with \(\ell(w)=\ell(u)+\ell(w_J)\), where \(u\in W^J\) and \(w_J\) is the longest element of \(W_J\). Reason: by [[coset-representatives]], write \(w=uv\) (\(u\in W^J\), \(v\in W_J\), lengths adding); every \(s\in J\) is then also a right descent of \(v\); and as soon as some element of \(W_J\) has every generator of \(J\) as a right descent, \(W_J\) is finite and that element is the longest element (proof of Lusztig 2003 Lemma 9.8).

## Intuition

Descent sets answer the question: which generators can be peeled off on the right (on the left)? The Hecke multiplication \(T_wT_s\) branches exactly when \(s\in D_R(w)\).

## Examples

- \(A_2\): \(D_R(e)=\varnothing\), \(D_R(s)=\{s\}\), \(D_R(st)=\{t\}\), \(D_R(ts)=\{s\}\), \(D_R(sts)=\{s,t\}\); whereas \(D_L(st)=\{s\}\ne D_R(st)\).
- In \(S_n\), \(s_i\in D_R(w)\) if and only if \(w(i)>w(i+1)\), i.e. a “descent position” in one-line notation, whence the name.
- The infinite dihedral group: for \(w\ne e\), \(D_R(w)\) consists exactly of the last letter of the reduced word; \(D_R(w)=\{s,t\}\) never occurs, consistent with \(W\) being infinite.

## Role in the problem

- [[hecke-multiplication-rule]]: when \(s\notin D_R(w)\), \(T_wT_s=T_{ws}\); when \(s\in D_R(w)\), \(T_wT_s=T_{ws}+\xi_sT_w\).
- [[deletion-sequence]]: Chen–Hu v10 equation (1.3) requires each deleted letter to be a right descent of the current element.
- [[spherical-subset]]: \(D_L(w_I)=D_R(w_I)=I\). The gate formulation of [[sandwich-cone-type]] is “\(w_I\) is the unique shortest cone-type representative whose right descent set is exactly \(I\)”; the project report `maximal-spherical-sandwich.md` uses “right descent sets are always spherical” to show that when \(\ell(w_I)=N(W)\), \(D_R(xw_I)\) cannot strictly contain \(I\).
- [[coset-representatives]]: \(W^I=\{w:D_R(w)\cap I=\varnothing\}\).

## Common pitfalls

- Lusztig 2003 §8.5 writes the left and right descent sets as \(L(w)\), \(R(w)\), using the same letter as the weight function \(L\); keep them apart when reading. This site uses \(D_L,D_R\) throughout.
- \(D_L(w)\) and \(D_R(w)\) are in general different (e.g. \(st\) in \(A_2\)); in the sandwich proposition the left side uses \(D_R(x)\cap I=\varnothing\) and the right side uses \(D_L(y)\cap I=\varnothing\), and the directions must not be swapped.

## Sources

- Lusztig 2003 §8.5, Lemmas 9.7–9.8.
- Björner–Brenti 2005 Chapter 1 (the notation \(D_L,D_R\)).
- Chen–Hu v10 Lemma 2.2(3), equation (1.3).
- Project report `maximal-spherical-sandwich.md`.
