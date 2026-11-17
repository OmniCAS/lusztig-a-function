## Statement

For any \(x,y,z\in W\) in a positively weighted Coxeter group \((W,S,L)\), whenever \(f_{x,y,z}\ne0\) one has

\[
\deg_v f_{x,y,z}\le\min\{L(x),\,L(y)\}.
\]

(Lusztig Lemma 10.4(c) actually gives the stronger \(\deg_v f_{x,y,z}\le\min\{L(x),L(y),L(z)\}\).)

## Intuition

**\(\le L(y)\)**: by the [[deletion-expansion]], \(\deg_vf_{x,y,z}\) is the weight \(\operatorname{wt}(I)=\sum_nL(s_{i_n})\) of some allowed deletion sequence \(I\). The deleted letters occupy some of the positions of the reduced word \(y=s_1\cdots s_k\), and \(L(y)=\sum_{j=1}^kL(s_j)\), so \(\operatorname{wt}(I)\le L(y)\).

**\(\le L(x)\)**: use the anti-automorphism. The Hecke algebra has a unique \(\mathcal A\)-linear involutive anti-automorphism \(h\mapsto h^\flat\) with \(T_s^\flat=T_s\), hence \(T_w^\flat=T_{w^{-1}}\) (the quadratic and braid relations are invariant under reversing the order of products). Applying \(\flat\) to \(T_xT_y=\sum_zf_{x,y,z}T_z\):

\[
T_{y^{-1}}T_{x^{-1}}=\sum_zf_{x,y,z}\,T_{z^{-1}},\qquad\text{i.e.}\quad f_{x,y,z}=f_{y^{-1},x^{-1},z^{-1}} .
\]

Applying the first step to the right-hand side gives \(\deg_vf_{x,y,z}\le L(x^{-1})=L(x)\).

**\(\le L(z)\)** comes from the trace formula \(f_{x,y,z}=\tau(T_xT_yT_{z^{-1}})\) and the cyclicity of the trace (Lusztig 10.4).

## Examples

- **Rank 1**: \(f_{s,s,s}=\xi_s\), of degree \(L(s)=\min\{L(s),L(s)\}\); the bound is attained.
- **A₂**: \(T_{st}T_{ts}=T_e+\xi T_s+\xi T_{sts}\) has top degree 1, while \(\min\{\ell(st),\ell(ts)\}=2\), so the bound is not sharp; the coefficient of \(T_{w_0}\) in \(T_{w_0}T_{w_0}\) has degree \(3=\ell(w_0)\), so there the bound is attained.
- **Ã₁** (\(L(s)=a,\ L(t)=b\)): the explicit formula of Lusztig §13.4 shows that each \(f_{x,y,z}\) can only be \(0\), \(1\), or a single \(\xi_s\) or \(\xi_t\), of degree \(\le\max\{a,b\}\); whereas \(\min\{L(x),L(y)\}\) grows without limit with the length. Here the trivial bound is of no use at all.

## Role in the problem

1. **Finite type**: every \(y\) satisfies \(L(y)\le L(w_0)\), so \(\deg f\le L(w_0)=N_L(W)\), and the conjecture holds for finite groups (Lusztig Lemma 13.3, [[finite-type-known]]).
2. **Scope of computations**: to test \(\deg f\le N(W)\) in a finite box, one must have \(\min\{\ell(x),\ell(y)\}\ge N(W)+1\), since otherwise degrees above \(N(W)\) are excluded in advance by this inequality. For example, in Example 5.3 \(N(W)=6\), and a search in a box with \(\ell(x)\le6\) can never see a term of degree 7; such runs can serve only as regression tests (`computational-verification.md` §7, [[exact-verifier]]).
3. **It is not a uniform bound**: in an infinite group \(L(x),L(y)\) are unbounded, and the real difficulty is to find a bound independent of \(x,y\) ([[boundedness-property]]).

## Common pitfalls

Do not misread “\(\deg f\le L(y)\)” as “\(\deg f\le N_L(W)\)”: the former holds for every product but depends on \(y\); the latter is Lusztig's conjecture.

## Sources

- Lusztig 2003, §3.4 (the anti-automorphism \(\flat\)), Lemma 10.4(a)(c), Lemma 13.3 (the bound in finite type).
- Chen–Hu, arXiv:2503.06432v10, §1.1 (“\(N_L(W)\) is a bound when \(W\) is finite”, citing Lusztig Lemma 13.3).
- Project reports `computational-verification.md` §7; `lusztig-strong-conjecture.md` §12.
