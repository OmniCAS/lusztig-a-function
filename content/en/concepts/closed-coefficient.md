## Statement

Let \(\tau(X)\) be the coefficient of \(T_e\) in \(X\in\mathcal H\). Then the coefficient of \(T_x\) in \(X\) equals \(\tau(T_{x^{-1}}X)\), and

\[
\tau(XY)=\tau(YX).
\]

This gives the symmetries of the [[structure-constants-f|structure constants]]

\[
f_{x,y,z}=f_{y,z^{-1},x^{-1}}=f_{x^{-1},z,y}.
\]

Let \(D\) be the maximal degree of all the \(f_{x,y,z}\) (it exists by Chen–Hu's Theorem 1.3, see [[chen-hu-main-theorem]]). **Tang 2026 Lemma 2.2**: if some \(f_{x,y,z}\) has degree \(D\), then there is an \(a\in W\) such that the **closed coefficient** \(f_{a,y,y}\) also has degree \(D\).

**Proof.** Compare the coefficients of \(T_y\) on the two sides of \(T_{x^{-1}}(T_xT_y)=(T_{x^{-1}}T_x)T_y\). The left-hand side gives \(\sum_zf_{x,y,z}f_{x^{-1},z,y}\), where \(f_{x^{-1},z,y}=f_{x,y,z}\) by symmetry; the right-hand side gives \(\sum_af_{x^{-1},x,a}f_{a,y,y}\):

\[
\sum_zf_{x,y,z}^{\,2}=\sum_af_{x^{-1},x,a}\,f_{a,y,y}.
\]

By [[degree-no-cancellation|no cancellation of leading terms]], the left-hand side has degree exactly \(2D\). Each term on the right has degree at most \(D+D\), and there is no cancellation on the right either, so in some term both factors have degree \(D\). ∎

## Intuition

“Closed” means that the second and third indices are equal: in the language of [[fold-paths|fold paths]], it corresponds to a path that starts at \(y\) and returns to \(y\). Closed paths can be joined end to end: applying \(T_a\) a total of \(K\) times means traversing the same path \(K\) times. The last step of the proof compares degrees of \(K\)-th powers in exactly this way ([[parabolic-compression]]), so from the outset the maximal degree has to be moved onto a closed coefficient. What Lemma 2.2 does is keep \(y\) and change only the first index.

## Examples

**Checking the identity.** \(A_2\), \(L=\ell\), \(x=y=s\), \(\xi=v-v^{-1}\). We have \(T_sT_s=1+\xi T_s\), so \(f_{s,s,e}=1\) and \(f_{s,s,s}=\xi\). The left-hand side is \(f_{s,s,e}^2+f_{s,s,s}^2=1+\xi^2\); the right-hand side is \(f_{s,s,e}f_{e,s,s}+f_{s,s,s}f_{s,s,s}=1+\xi^2\). The two sides agree.

**The maximal degree on a closed coefficient.** In \(A_2\), \(D=3\), attained by \(f_{w_0,w_0,w_0}=\xi^3+\xi\), which is itself closed. In the infinite dihedral group \(\widetilde A_1\), \(D=1\), attained by \(f_{s,s,s}=\xi\).

## Role in the problem

This is the starting point of the proof. Let \(D\) be the maximal degree, take a closed coefficient \(f_{a,y,y}\) of degree \(D\), and take \(y\) **as short as possible**. The minimality of \(y\) is used twice later: in [[boundary-fold-roots|the boundary roots are fold roots]] and in the full-support lemma of [[parabolic-compression|parabolic compression]].

The symmetries are also used in [[maximal-path-cone|Lemma 4.1]] to turn the argument for one direction into the argument for the other. Lean items: [sharp-trace](#/lean/item/sharp-trace) (trace and symmetries), [sharp-reduction](#/lean/item/sharp-reduction) (Lemma 2.2 and the reduction).

## Common pitfalls

- \(D\) is the “maximal degree actually attained”, which is also the least bound. Its existence needs the theorem of Chen–Hu; Tang's proof does not re-prove “bounded”.
- The \(a\) in the closed coefficient \(f_{a,y,y}\) is in general not the original \(x\).

## Sources

- Tang 2026 §2, Lemma 2.2.
- Lean: `LusztigBound/Sharp/Trace.lean`, `LusztigBound/Sharp/Reduction.lean`.
