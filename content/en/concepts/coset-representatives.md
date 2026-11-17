## Statement

Let \(I\subseteq S\) and let \(W_I\) be the [[parabolic-subgroup]]. Define

\[
W^I=\{w\in W:\ \ell(ws)>\ell(w)\ \ \forall s\in I\},\qquad
{}^IW=\{w\in W:\ \ell(sw)>\ell(w)\ \ \forall s\in I\}.
\]

In the language of [[descent-set]]: \(W^I=\{w:D_R(w)\cap I=\varnothing\}\), \({}^IW=\{w:D_L(w)\cap I=\varnothing\}\), and \({}^IW=(W^I)^{-1}\).

**Theorem** (Lusztig 2003 Lemma 9.7; Björner–Brenti 2005 Proposition 2.4.4).

1. Every left coset \(wW_I\) contains exactly one element of minimal length, and it is also the unique element of the coset that belongs to \(W^I\).
2. Every \(w\in W\) can be written uniquely as
\[
w=u\,v,\qquad u\in W^I,\ v\in W_I,\qquad \ell(w)=\ell(u)+\ell(v).
\]
More strongly, for **any** \(u\in W^I\) and \(v\in W_I\), \(\ell(uv)=\ell(u)+\ell(v)\).
3. Symmetrically, \(w=v'u'\) with \(v'\in W_I\), \(u'\in{}^IW\), \(\ell(w)=\ell(v')+\ell(u')\).
4. If \(W_I\) is finite, the coset \(uW_I\) (\(u\in W^I\)) has exactly one element of maximal length, namely \(uw_I\), and \(\ell(uw_I)=\ell(u)+\ell(w_I)\) (Lusztig 2003 Lemma 9.8, §11.1).
5. Double cosets (Lusztig 2003 Proposition 9.15): each \(W_K\,a\,W_{K'}\) has a unique shortest element \(b\); let \(J=K\cap bK'b^{-1}\); then every element of the double coset can be written uniquely as \(abc\) with \(a\in(W_K)^J\), \(c\in W_{K'}\), and \(\ell(abc)=\ell(a)+\ell(b)+\ell(c)\).

**The language of sandwich**. Let \(I\) be spherical and \(w_I\) the longest element of \(W_I\) ([[spherical-subset]]). By items 2 and 3, for \(x\in W^I\), \(y\in{}^IW\) one always has

\[
\ell(xw_I)=\ell(x)+\ell(w_I),\qquad\ell(w_Iy)=\ell(w_I)+\ell(y).
\]

LeanProver's sandwich proposition asks whether all three terms are additive at once: \(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\). Moreover, \({}^IW\) is exactly the cone type of \(w_I\): \(\mathcal{T}(w_I)=\{v:\ell(w_Iv)=\ell(w_I)+\ell(v)\}={}^IW\).

## Intuition

Every element splits as “the outer part” times “the part inside \(W_I\)”. The shortest representative \(u\) has no descents from \(I\) on the side facing \(W_I\), so whatever element of \(W_I\) is multiplied on that side, no cancellation occurs.

## Examples

- \(A_2\), \(I=\{s\}\): the left cosets are \(\{e,s\}\), \(\{t,ts\}\), \(\{st,sts\}\); \(W^I=\{e,t,st\}\), \({}^IW=\{e,t,ts\}\), with the decompositions \(ts=t\cdot s\), \(sts=st\cdot s\).
- \(A_3\), \(I=\{s_1,s_2\}\) (\(W_I\cong S_3\), \(w_I=s_1s_2s_1\)): \(W^I=\{e,s_3,s_2s_3,s_1s_2s_3\}\), \(24/6=4\) elements in all.
- The three terms need not be additive: in the same \(A_3\) example, take \(x=s_2s_3\in W^I\), \(y=s_3s_2\in{}^IW\); then \(\ell(xw_I)=\ell(w_Iy)=5\), but \(\ell(xw_Iy)=5<2+3+2\) (computed directly on this page). Here \(\ell(w_I)=3<N(A_3)=6\), so this does not conflict with the sandwich proposition. The project report `maximal-spherical-sandwich.md` gives an example in affine \(\widetilde C_2\) where \(I\) is maximal under inclusion but \(\ell(w_I)<N(W)\), and additivity fails as well.

## Role in the problem

- [[sandwich-necessary]] is stated in this language: if \(N(W)\) is a bound, then for \(\ell(w_I)=N(W)\), \(x\in W^I\), \(y\in{}^IW\) the three terms are additive. The proof starts from \(T_{xw_I}=T_xT_{w_I}\), \(T_{w_Iy}=T_{w_I}T_y\), hence \(T_{xw_I}T_{w_Iy}=T_xT_{w_I}^2T_y\) ([[longest-element-square]]).
- [[sandwich-cone-type]]: \(\mathcal{T}(w_I)={}^IW\), and for \(x\in W^I\), \(\mathcal{T}(xw_I)\subseteq \mathcal{T}(w_I)\); so the sandwich proposition is equivalent to \(\mathcal{T}(xw_I)=\mathcal{T}(w_I)\).
- [[lowest-two-sided-cell]]: the lowest two-sided cell that Shi characterized in affine Weyl groups has exactly the shape of length-additive products \(x\cdot w_J\cdot y\).

## Common pitfalls

- Notational clash: Björner–Brenti write the decomposition as \(w=w^J\cdot w_J\), where \(w_J\in W_J\) is the “parabolic component”; whereas the \(w_I\) of Chen–Hu and of this site always denotes the longest element of \(W_I\). This page writes the component as \(v\).
- Direction: \(W^I\) is the set of shortest representatives of the left cosets \(wW_I\) (no \(I\)-descents on the right), and \({}^IW\) is that of the right cosets \(W_Iw\). Lusztig 2003 (after Lemma 9.7) uses the same convention.
- Additivity on each side separately does not imply additivity of all three terms; see the example above.

## Sources

- Lusztig 2003 Lemma 9.7, Lemma 9.8, §11.1, Proposition 9.15.
- Björner–Brenti 2005 Proposition 2.4.4.
- Project report `maximal-spherical-sandwich.md` (the sandwich proposition, the cone-type reformulation, the \(\widetilde C_2\) example).
