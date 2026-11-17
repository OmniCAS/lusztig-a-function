## Content

This is an **unverified idea**: use the root-system language of Appendix B of v10 to find a necessary condition for sandwich counterexamples, which could quickly filter out the cases that cannot produce a counterexample.

**Derivation** (equal parameters). Let \(I\) be spherical with \(\ell(w_I)=N(W)\), \(x\in W^I\), \(y\in{}^IW\), and suppose the sandwich fails.

1. By the proof of [[sandwich-necessary]], in the product \(T_{xw_I}T_{w_Iy}\) the coefficient \(f_z\) of some \(T_z\) has degree \(\ge N(W)+1\) as a polynomial in \(\xi\).
2. Apply [[appendix-b-theorem]] to the right factor \(y'=w_Iy\): there is a [[two-spherical-set|2-spherical set]] \(\mathcal Q_z\subseteq N(y')\cap N(z)\) with \(|\mathcal Q_z|=\deg f_z\ge N(W)+1\). Here \(N(w)=\{\alpha\in\Phi^+:w\alpha\in\Phi^-\}\) is the [[inversion-set]], and \(\deg\) counts each \(\xi_s\) once.
3. By Lemma B.3, any two roots in the same \(N(y')\) satisfy \(B(\alpha,\beta)>-1\); by Lemma B.2(2), \(B(\alpha,\beta)\ge1\) if and only if the two are comparable in the [[dominance-order]]. So a subset of \(N(y')\) is 2-spherical (pairwise \(|B|<1\)) if and only if it is a dominance antichain (see [[inversion-set-inner-products]]).

**Filter condition.** A failure of the sandwich implies
\[
\exists\, z\in W:\quad N(w_Iy)\cap N(z)\ \text{contains a dominance antichain of size}\ \ge N(W)+1.
\]
Conversely, if one can prove that for all \(y\in{}^IW\), \(z\in W\) the antichains in \(N(w_Iy)\cap N(z)\) have at most \(N(W)\) elements, then the sandwich proposition holds for this \(I\).

A caveat: the derivation itself only chains together results already proved; but whether this condition can serve as a practical filtering tool, and how to reduce “for all \(y,z\)” to a finite check, have not been studied yet, and no computation has been done.

## Intuition

Theorem B.1 says that every deletion leaves a “footprint” root in \(N(y)\cap N(z)\), and that any two of these footprints generate only a finite dihedral group; seen inside one inversion set, this means they are pairwise incomparable under dominance. Note that \(N(w_Iy)\supseteq y^{-1}\Phi_I^+\), and the positive roots of the finite group \(W_I\) pairwise satisfy \(|B|<1\), so there is already an antichain of size \(N(W)\) here, corresponding to the full leading term of \(T_{w_I}^2\). The filter asks whether the dominance structure of the inversion set leaves room for one more incomparable root.

## Examples

**The infinite dihedral group** (\(m_{st}=\infty\), \(N(W)=1\)). Any two distinct reflections generate an infinite dihedral group, so any two distinct positive roots have \(|B|\ge1\) ([[dihedral-criterion]]). For example \(N(st)=\{\alpha_t,\ \alpha_s+2\alpha_t\}\) and \(B(\alpha_t,\alpha_s+2\alpha_t)=-1+2=1\), so the two are comparable. Hence every antichain has size 1, and the filter condition is never satisfied; Theorem B.1 directly gives \(\deg f\le1=N(W)\).

**Example 5.3** (\(N(W)=6\)). Chen–Hu's set of roots \(\{\alpha_1,\beta_1,\dots,\beta_6\}\) is a 2-spherical set of size 7 (corresponding to \(N'(W)\ge7\), see [[example-5-3]]). So a global count of the kind “is there a 2-spherical set of size \(N(W)+1\)” cannot rule out counterexamples; only the constraint “lying in one and the same \(N(w_Iy)\cap N(z)\)” can have an effect. One point added on this page: this 7-element set contains all four simple roots, while \(\alpha_s\in N(w)\iff s\in D_R(w)\) and right descent sets are always spherical, so it does not lie in any single inversion set and is not itself a witness for the filter. Whether some \(N(w_Iy)\cap N(z)\) in Example 5.3 contains an antichain of size 7 has not been checked. Even if one does, it does not give a counterexample, because [[example-5-3-certificate]] has proved that there are no coefficients of degree 7 there; Theorem B.1 gives only one direction, “degree \(\le\) size of the antichain”.

## Role in the problem

The envisaged use is a fast root-level necessary condition for the 1,940 mixed rows remaining in [[literature-coverage]], or for the rank-5 search. It also connects Appendix B, supplied by the referee, with the Brink–Howlett / dominance language used by LeanProver's cone automata: both use the same toolkit of elementary roots and dominance.

## Common pitfalls

- This is only a necessary condition: finding a large antichain is not finding a counterexample; it is useful only when none can be found.
- “2-spherical \(\iff\) antichain” holds only inside one inversion set, where it uses \(B>-1\). In a general set of roots, two incomparable roots can also have \(B\le-1\).
- The degree in Theorem B.1 counts each \(\xi_s\) once; for equal parameters it agrees with the \(v\)-degree, for weighted parameters it does not.

## Sources

- Chen–Hu v10 Theorem B.1, Lemma B.2 ((1), (2) cited from Fu 2012 Lemma 3.2(ii), (v), (3) from Björner–Brenti 2005 Lemma 4.7.4), Lemma B.3, Example 5.3
- Research repository report `reports/maximal-spherical-sandwich.md` (the source of the “term of degree \(N(W)+1\)” in the proof of necessity)
- LeanProver discussion, 2026-10-15 (raised while reading Appendix B of v10; not yet written into any report)
