## Statement

**Tang 2026 Proposition 5.5.** Let \(D\) be the maximal degree of the structure constants, let \(f_{a,y,y}\) have degree \(D\), with \(y\) shortest among all such elements. Let \(J\) be the right descent set of \(y\). Then \(W_J\) is finite, and

\[
y=u\,w_J,\qquad \ell(y)=\ell(u)+\ell(w_J),\qquad \ell(u\,w_J\,u^{-1})=2\ell(u)+\ell(w_J),
\]

where \(w_J\) is the longest element of \(W_J\) and \(u\) is the minimal representative of the coset \(yW_J\).

**Proof.** By [[boundary-fold-roots|the boundary roots are fold roots]] and [[boundary-simple-roots|the boundary roots are simple]], every boundary root of \(C(y)\) is a simple root. Which simple roots are boundary roots? \(\alpha_i=e\cdot\alpha_i\) is a boundary root if and only if \(s_i\notin C(y)\), i.e. \(\ell(ys_i)<\ell(y)\), i.e. \(i\in J\). So

\[
\partial C(y)=\{\alpha_i\mid i\in J\}.
\]

The elements of \(J\) are all right descents of \(y\), so \(W_J\) is finite ([[spherical-subset]]), and \(y=u\,w_J\) with lengths adding ([[coset-representatives]]). The element \(u\) has no right descent in \(J\), so it flips no \(\alpha_i\) (\(i\in J\)), i.e. \((u^{-1})^{-1}\alpha_i=u\alpha_i>0\). By the half-space description of [[cone-boundary|Lemma 3.1]], \(u^{-1}\in C(y)\):

\[
\ell(u\,w_J\,u^{-1})=\ell(y\,u^{-1})=\ell(y)+\ell(u)=2\ell(u)+\ell(w_J).\qquad\blacksquare
\]

## Intuition

The shape of \(y\) is “walk to \(u\), then walk to the farthest corner \(u\,w_J\) of a finite room \(uW_J\)”. Proposition 5.5 says moreover: starting from this corner and walking back along \(u^{-1}\), the length keeps increasing; there is no cancellation at all in \(u\,w_J\,u^{-1}\). In other words, \(y\) is “stuck” in the directions of \(J\), and completely free in all other directions.

## Examples

- **\(A_2\), \(L=\ell\)**: the shortest \(y\) is \(w_0\), \(J=S\), \(u=e\).
- **\(\widetilde A_1\), \(L=\ell\)**: the shortest \(y\) is \(s\), \(J=\{s\}\), \(u=e\).

In these small examples \(u=e\). The shape of the conclusion can be seen as follows: in \(A_2\), take \(u=t\) and \(J=\{s\}\); then \(u\,w_J\,u^{-1}=tst\), of length \(3=2\cdot1+1\), which is indeed reduced; whereas \(u=s\), \(J=\{s\}\) does not work (\(u\) has a right descent in \(J\), and \(sss=s\)).

## Role in the problem

That \(u\,w_J\,u^{-1}\) is reduced is exactly what the upper bound in [[parabolic-compression|parabolic compression]] needs: it ensures that \(T_uT_{(uw_J)^{-1}}=T_{uw_Ju^{-1}}\) is a single basis element, so that “the coefficient of \(T_{uw_J}\) in \(T_a^KT_u\)” equals “the coefficient of \(T_{uw_Ju^{-1}}\) in \(T_a^K\)”, and the latter has degree at most \((K-1)D\). Without this, the upper bound would acquire an extra degree of up to \(D\), and the inequality would lose its content. Lean item: [sharp-prop-5-5](#/lean/item/sharp-prop-5-5).

## Common pitfalls

- \(J\) is the **right** descent set of \(y\), not an arbitrary spherical subset; that \(W_J\) is finite is a conclusion, not a hypothesis.
- Proposition 5.5 does not say \(L(w_J)=N_L(W)\); \(D\le L(w_J)\) comes from compression, and \(L(w_J)\le N_L(W)\) holds simply because \(W_J\) is finite.

## Sources

- Tang 2026 Proposition 5.5 (the paper obtains it from Theorem 5.4; this site obtains it from [[boundary-simple-roots|the short argument]]).
- Lean: `LusztigBound/Sharp/Simple.lean`, `LusztigBound/Sharp/Main.lean`; the statement in the paper's form (also with \(C(y)=C(w_J)\)) is certified by comparator, `tang_proposition_5_5` in `Challenge/Boundary.lean` ([Lean item](#/lean/item/sharp-prop-5-5)).
