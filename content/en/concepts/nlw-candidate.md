## Definition

Let \((W,S,L)\) be a positively weighted Coxeter system of finite rank. For \(I\subseteq S\) such that the standard parabolic subgroup \(W_I\) is finite ([[spherical-subset|spherical]]), write \(w_I\) for its longest element. Define

\[
N_L(W):=\max\{\,L(w_I)\ :\ I\subseteq S,\ W_I\text{ finite}\,\},
\]

where \(L(w_I)=\sum_{j=1}^{m}L(s_j)\) for any reduced expression \(w_I=s_1\cdots s_m\) (the [[weight-function|weight function]] guarantees independence of the expression). For equal parameters \(L=\ell\) write \(N(W):=\max\ell(w_I)\).

Some remarks:

- \(S\) is finite, so at most \(2^{|S|}\) subsets have to be checked; \(W\) itself may be infinite.
- \(\ell(w_I)\) equals the number of positive roots of \(W_I\) (a standard fact). The values for the irreducible finite types: \(n(n+1)/2\) for \(A_n\), \(n^2\) for \(B_n\), \(n(n-1)\) for \(D_n\), \(m\) for \(I_2(m)\), and \(15,24,60,36,63,120\) for \(H_3,F_4,H_4,E_6,E_7,E_8\), respectively; in the reducible case the values add.
- When \(m_{st}\) is odd, \(L(s)=L(t)\) (Lusztig 2003 §3.1), so \(L\) is determined by its values on the “connected components along odd edges” of the Coxeter graph.

## Intuition

Finite parabolic subgroups are the only “free” source of high degrees: the coefficient of \(T_{w_I}\) in \(T_{w_I}T_{w_I}\) has degree exactly \(L(w_I)\) ([[nlw-lower-bound]]). \(N_L(W)\) collects the largest degree obtainable in all the finite blocks. [[lusztig-conjecture-13-4]] asserts that, however long the products in an infinite group, they never exceed the degree given by the largest finite block.

## Examples

**\(A_2\), equal parameters.** The spherical subsets \(\varnothing,\{s\},\{t\},\{s,t\}\) give \(0,1,1,3\) (\(w_0=sts\)), so \(N(A_2)=3\).

**\(I_2(m)\).** \(N=m\). With weights: for \(m\) odd, \(L(s)=L(t)=a\) and \(N_L=ma\); for \(m\) even with \(L(s)=a\) and \(L(t)=b\), \(w_0=(st)^{m/2}\) and \(N_L=\tfrac m2(a+b)\). In particular \(B_2=I_2(4)\) has \(N_L=2a+2b\); taking \((a,b)=(1,2)\) gives \(6\).

**The infinite dihedral group** (\(m=\infty\)). The only nonempty spherical subsets are \(\{s_1\},\{s_2\}\), and \(N_L=\max(L_1,L_2)\); Lusztig 2003 §13.4 verifies that it is indeed a bound (see [[boundedness-property]]).

**Affine \(\widetilde A_2\).** Three generators, pairwise with \(m=3\). Any two-element subset gives \(A_2\) (length 3), and the whole set is infinite, so \(N(W)=3\), which is exactly the number of positive roots \(\nu=3\) of the finite Weyl group \(A_2\). The three generators are conjugate, so with weights \(N_L=3a\).

**Chen–Hu Example 5.3.** Coxeter matrix
\[
\begin{pmatrix}1&6&2&2\\6&1&3&3\\2&3&1&2\\2&3&2&1\end{pmatrix}.
\]
Two-element subsets: \(\{s_1,s_2\}\) is \(I_2(6)\), of length 6; \(\{s_2,s_3\},\{s_2,s_4\}\) are \(A_2\), of length 3; the other three pairs commute, of length 2. Three-element subsets: \(\{s_2,s_3,s_4\}\) is \(A_3\), of length 6; \(\{s_1,s_3,s_4\}\) is \(A_1^3\), of length 3; \(\{s_1,s_2,s_3\}\) and \(\{s_1,s_2,s_4\}\) are chains with labels 6, 3, i.e. affine \(\widetilde G_2\), and infinite. Hence \(N(W)=6\), attained simultaneously by the two cores \(I_2(6)\) and \(A_3\) (consistent with the source code). With weights, \(s_2,s_3,s_4\) are joined by odd edges and take the same weight \(b\); the weight \(a\) of \(s_1\) is independent, so
\[
N_L(W)=\max\{3a+3b,\ 6b,\ a+2b\}=\max\{3a+3b,\ 6b\}.
\]
For \(a>b\) the maximum comes from \(I_2(6)\), for \(a<b\) from \(A_3\).

## Role in the problem

- The candidate bound of [[lusztig-conjecture-13-4]]; it is a lower bound for every bound ([[nlw-lower-bound]]).
- LeanProver's [[sandwich-necessary|sandwich necessary condition]] concerns only the \(I\) that attain \(N(W)\); for an \(I\) that does not attain \(N(W)\), the same length additivity can fail (the affine \(\widetilde C_2\) example in `maximal-spherical-sandwich.md`).
- Chen–Hu §5 explain that in finite type, affine type and rank 3, their geometric constant \(N'(W)\) equals \(N(W)\) exactly ([[chen-hu-special-cases]]).

## Common pitfalls

- **Do not confuse \(N_L(W)\) with \(N'_L(W)\).** \(N'_L(W)=N'(W)\cdot L_m\) ([[intersecting-invariant]]) is defined by sets of intersecting hyperplanes and the maximal weight; it is the bound proved by Chen–Hu, always \(N'_L(W)\ge N_L(W)\), and it can be strictly larger: in Example 5.3 with equal parameters \(N'(W)\ge 7>6\); even in the finite type \(B_2\) with \((a,b)=(1,2)\), one has \(N'(W)=N(W)=4\) (Chen–Hu §5.1) and \(N'_L=4\cdot 2=8>6=N_L\).
- \(L(w_I)\) is neither \(|I|\cdot L_m\) nor \(\ell(w_I)\cdot L_m\).
- With weights the maximum may be attained at a different \(I\); one cannot first choose \(I\) as for equal parameters and then multiply by the weights.

## Sources

- Lusztig 2003 (arXiv v2) §3.1, Conjecture 13.4, §13.4 (the infinite dihedral group).
- Chen–Hu v10 §1.1 (the definition of \(N_L(W)\)), beginning of §5 (\(N(W)\)), §5.1, Example 5.3.
- Project report `lusztig-strong-conjecture.md` §3, §12.
