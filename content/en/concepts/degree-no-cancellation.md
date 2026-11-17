## Statement

Write \(\xi_s=v^{L(s)}-v^{-L(s)}\) (\(s\in S\), \(L(s)>0\)). An element of \(\mathcal A=\mathbb Z[v,v^{-1}]\) is called a **positive fold polynomial** if it can be written as a sum, with nonnegative integer coefficients, of products of \(\xi_s\) (0 included). Tang 2026 Lemma 2.1:

> A nonzero positive fold polynomial has positive leading coefficient.

So for nonzero positive fold polynomials \(p,q\),

\[
\deg(p+q)=\max(\deg p,\deg q),\qquad \deg(pq)=\deg p+\deg q .
\]

The [[structure-constants-f|structure constants]] \(f_{x,y,z}\) of the standard basis are all positive fold polynomials: by the [[deletion-expansion|deletion expansion]] (or by [[fold-paths|fold paths]]), each is a sum of products of \(\xi_s\), one product for each path.

The proof takes one line: the leading term of \(\prod_i\xi_{s_i}\) is \(v^{\sum_iL(s_i)}\), with coefficient \(+1\). When such products are added with nonnegative integer coefficients, the leading coefficients of the products of highest degree are all positive; adding them only makes the coefficient larger, and nothing cancels.

## Intuition

Each \(\xi_s\) “looks like” \(v^{L(s)}\), with some lower terms attached. When many products are added, the highest terms can only accumulate. So the degree of a structure constant is the largest degree among the products contributing to it, that is, the largest fold weight of a path: to compute a degree one only has to find the “heaviest” path, without worrying about cancellation.

## Examples

**\(A_2\), \(L=\ell\)** ([[running-example-dihedral]]). Write \(\xi=v-v^{-1}\). The coefficient of \(T_{w_0}\) in \(T_{w_0}T_{w_0}\) is \(\xi^3+\xi\); expanding gives

\[
\xi^3+\xi=(v^3-3v+3v^{-1}-v^{-3})+(v-v^{-1})=v^3-2v+2v^{-1}-v^{-3}.
\]

The lower terms \(-3v\) and \(+v\) partly cancel, but the leading term \(v^3\) is untouched, and the degree is \(3=\max(3,1)\).

**Signs matter.** If \(L(s)=L(t)\), then \(\xi_s-\xi_t=0\): with negative coefficients the leading terms can cancel completely. Structure constants do not have this problem because the multiplication rule \(T_sT_w=T_{sw}+\xi_sT_w\) (\(sw<w\)) produces only plus signs.

## Role in the problem

In the proof of the sharp bound, every sentence of the form “this term has such-and-such degree, so the whole has degree at least that” relies on this:

- [[closed-coefficient|Lemma 2.2]]: \(\sum_zf_{x,y,z}^2\) has degree exactly \(2D\);
- [[fold-paths|fold paths]]: the degree of \(f_{a,y,z}\) equals the largest fold weight;
- [[maximal-path-cone|Lemma 4.1]]: the extra term \(\xi_sf_{x,b,c}\) would push the degree up to \(D+L(s)>D\);
- [[parabolic-compression|parabolic compression]]: the lower bound for the degree of a coefficient of \(P^K\).

The property used in Lean is “zero or with positive leading coefficient” (`PosLead`), which is weaker than the paper's “polynomial in the \(\xi_s\) with nonnegative coefficients”, but suffices everywhere it is used ([Lean item](#/lean/item/sharp-positivity)).

## Common pitfalls

- Only the leading terms cannot cancel; lower terms can (the \(-3v+v\) above).
- This applies only to the structure constants of the standard basis. The Kazhdan–Lusztig basis has no comparable positivity for unequal parameters ([[kl-polynomials]]), so the proof stays in the standard basis throughout.

## Sources

- Tang 2026 Lemma 2.1, §2.
- Lean: `LusztigBound/Sharp/Positive.lean`.
