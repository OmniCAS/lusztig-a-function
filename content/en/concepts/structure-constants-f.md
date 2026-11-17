## Definition

In the [[hecke-algebra]] \(\mathcal{H}\), for \(x,y\in W\) expand \(T_xT_y\) in the standard basis:

\[
T_xT_y=\sum_{z\in W}f_{x,y,z}\,T_z,\qquad f_{x,y,z}\in\mathcal{A}=\mathbb{Z}[v,v^{-1}],
\]

where for fixed \(x,y\) only finitely many \(z\) have \(f_{x,y,z}\ne0\). These \(f_{x,y,z}\) are the [[algebra-structure-constants|structure constants]] of the standard basis \(\{T_w\}\). Write \(\deg f\) for the highest power of \(v\) in \(f\) ([[laurent-polynomial]]).

Basic properties:

1. \(f_{x,e,z}=f_{e,x,z}=\delta_{x,z}\); if \(\ell(xy)=\ell(x)+\ell(y)\), then \(f_{x,y,z}=\delta_{z,xy}\).
2. \(f_{x,y,z}\ne0\Rightarrow\ell(z)\le\ell(x)+\ell(y)\) (Lusztig 13.1(f)).
3. Symmetry: \(f_{x,y,z}=f_{y^{-1},x^{-1},z^{-1}}\) (via the anti-automorphism \(T_w\mapsto T_{w^{-1}}\)).
4. Trace formula: with \(\tau(T_w)=\delta_{w,e}\), one has \(f_{x,y,z}=\tau(T_xT_yT_{z^{-1}})\) (Lusztig 10.4(a)).
5. Positivity: regarding \(\xi_s=v^{L(s)}-v^{-L(s)}\) as formal variables (with the same variable for conjugate \(s\)), \(f_{x,y,z}\) is a polynomial in the \(\xi_s\) with nonnegative integer coefficients (this is how the beginning of Chen–Hu's Appendix B views \(f_z\)).

## Intuition

\(f_{x,y,z}\) records “in how many ways, and at what cost, \(T_x\) times \(T_y\) lands on \(T_z\)”. By the [[deletion-expansion]], it is the sum of the weights \(\xi_I\) of all deletion paths that reach \(z\); each \(\xi_I\) has leading coefficient \(+1\), so

\[
\deg f_{x,y,z}=\max\Big\{\textstyle\sum_{n}L(s_{i_n}) : I\ \text{an allowed deletion sequence reaching}\ z\Big\}.
\]

The boundedness problem asks exactly whether this maximum can be controlled by a constant depending only on \((W,S,L)\).

## Examples

**Rank 1**: \(T_sT_s=T_e+\xi_sT_s\), so \(f_{s,s,e}=1\) and \(f_{s,s,s}=\xi_s\), of degree \(L(s)\).

**A₂** (equal parameters, \(\xi=v-v^{-1}\)):

\[
T_{st}T_{ts}=T_e+\xi\,T_s+\xi\,T_{sts},
\]

i.e. \(f_{st,ts,e}=1\), \(f_{st,ts,s}=f_{st,ts,sts}=\xi\), and all others are 0 (for the step-by-step derivation see example (3) on the deletion expansion page). Moreover,

\[
T_{sts}T_{sts}=T_e+\xi(T_s+T_t)+\xi^2(T_{st}+T_{ts})+(\xi^3+\xi)\,T_{sts},
\]

so \(f_{w_0,w_0,w_0}=\xi^3+\xi\), of degree \(3=\ell(w_0)\) (see [[longest-element-square]]). This can be checked with the one-dimensional representation \(T_s\mapsto v\): the right-hand side becomes \(v^6\).

## Role in the problem

The [[boundedness-property]] is precisely a uniform degree bound for them: \(N\) is a bound if and only if \(v^{-N}f_{x,y,z}\in\mathbb{Z}[v^{-1}]\) for all \(x,y,z\). Lusztig's Conjecture 13.4 asserts that \(N_L(W)\) is a bound; Chen–Hu prove that the bound \(N'(W)L_m\) exists. A degree bound for the KL structure constants \(h_{x,y,z}\) can be deduced from a degree bound for \(f\) (Lusztig 13.5, see [[kl-structure-constants]]).

## Common pitfalls

- \(\deg\) means the highest degree; \(f\) also has terms of negative degree (as in \(\xi=v-v^{-1}\)), and boundedness concerns only the positive end.
- The “polynomial” in property 5 is relative to the formal variables \(\xi_s\); after substituting specific weights there may be algebraic relations between different \(\xi_s\), but this does not affect the positivity of the leading coefficients.

## Sources

- Lusztig 2003, §13.1 (definition and property (f)), Lemma 10.4(a) (trace formula), §3.4 (the anti-automorphism \(\flat\)).
- Chen–Hu, arXiv:2503.06432v10, equation (1.1); the beginning of Appendix B.
- Project reports `definitions-and-theorems.md` Definition 5; `lusztig-strong-conjecture.md` §6.
