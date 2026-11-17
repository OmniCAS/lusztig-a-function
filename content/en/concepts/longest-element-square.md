## Statement

Let \(I\subseteq S\) be a [[spherical-subset|spherical subset]], \(w_I\) the longest element of \(W_I\), \(N=\ell(w_I)\), and take a reduced expression \(w_I=s_1\cdots s_N\). In

\[
T_{w_I}T_{w_I}=\sum_{z}f_{w_I,w_I,z}\,T_z
\]

we have:

1. every coefficient is a polynomial in the \(\xi_s=v^{L(s)}-v^{-L(s)}\) with nonnegative integer coefficients;
2. \(f_{w_I,w_I,w_I}\) contains the monomial \(\xi_{s_1}\xi_{s_2}\cdots\xi_{s_N}\) with coefficient 1, and every other monomial in any of the coefficients has fewer factors \(\xi\);
3. hence \(\deg_vf_{w_I,w_I,w_I}=L(w_I)\), with leading term \(v^{L(w_I)}\), and all other \(f_{w_I,w_I,z}\) have degree \(<L(w_I)\).

Corollary: every bound \(N_0\) satisfies \(N_0\ge L(w_I)\); taking the maximum over all spherical \(I\) gives \(N_0\ge N_L(W)\) ([[nlw-lower-bound]]).

## Intuition

First look at the smallest cases. In rank 1, \(T_s^2=T_e+\xi_sT_s\): the coefficient of \(T_s\) is exactly \(\xi_s\), of degree \(L(s)\), coming from the only “deletion”. In A₂ the coefficient of \(T_{sts}\) in \(T_{sts}^2\) is \(\xi^3+\xi\) (computed step by step in the example below), and \(\xi^3\) comes from deleting all three letters.

The proof in general is the same kind of [[deletion-expansion]]. Note that \(w_I^{-1}=w_I\), and that the right descent set of \(w_I\) is exactly \(I\), so every \(s_j\in I\) is a right descent of \(w_I\). When expanding \(T_{w_I}T_{s_1}\cdots T_{s_N}\), as long as the current element is still \(w_I\), the next letter decreases the length, so the “delete” branch is always available. The path that **deletes everything** stays at \(w_I\) throughout and contributes \(\xi_{s_1}\cdots\xi_{s_N}T_{w_I}\), of \(v\)-degree \(\sum_jL(s_j)=L(w_I)\). It is the only path that deletes all \(N\) letters; every other path deletes only a proper subset, and since \(L(s)>0\) its degree is strictly smaller. Each \(\xi_I\) has leading coefficient \(+1\), so nothing cancels.

So \(N_L(W)\) is a degree “forced by the finite parabolic subgroups”: however large \(W\) is, as soon as it contains a finite \(W_I\), this degree occurs in its Hecke algebra.

## Examples

**Rank 1**: \(T_s^2=T_e+\xi_sT_s\), \(f_{s,s,s}=\xi_s\), of degree \(L(s)\); \(N_L(W)=L(s)\) is a bound and is attained.

**A₂** (equal parameters, \(\xi=v-v^{-1}\)): multiplying on the right step by step along \(y=s\cdot t\cdot s\), the successive states are

\[
\{sts:1\}\ \to\ \{st:1,\ sts:\xi\}\ \to\ \{s:1,\ st:\xi,\ ts:\xi,\ sts:\xi^2\}
\]

(the second step uses \(sts\cdot t=ts\)), and the last step gives

\[
T_{sts}^2=T_e+\xi(T_s+T_t)+\xi^2(T_{st}+T_{ts})+(\xi^3+\xi)\,T_{sts}.
\]

In the coefficient \(\xi^3+\xi\) of \(T_{sts}\), \(\xi^3\) comes from deleting at all three steps, and \(\xi\) from “keep, delete, keep”. The leading term is \(v^3\), of degree \(3=\ell(w_0)\); the other coefficients have degree \(\le2\). Substituting the one-dimensional representation \(T_s\mapsto v\) (or \(T_s\mapsto-v^{-1}\)) verifies that both sides agree.

```widget folds
group: A2
mode: chenhu
x: sts
y: sts
path: FFF
all: true
caption: Figure: multiplying \(T_{w_0}\) on the right letter by letter along \(y=s\cdot t\cdot s\). It starts with the path that deletes all three letters: it stays at \(w_0\) and contributes \(\xi^3T_{w_0}\). “All paths” groups the paths into \(T_{sts}^2\) above. In \(B_2\) the parameters can be unequal.
```

**Unequal parameters**: in I₂(4) with \(L(s)=a,\ L(t)=b\), \(w_0=stst\), the path that deletes everything contributes \(\xi_s^2\xi_t^2\), of degree \(2a+2b=L(w_0)\).

## Role in the problem

- **Lower bound for the optimal bound**: it shows that \(N_L(W)\) in Lusztig's Conjecture 13.4 cannot be made smaller; what the conjecture asserts is precisely that “this forced degree is already enough” ([[lusztig-conjecture-13-4]]).
- **The sandwich necessary condition**: assume equal parameters and \(\ell(w_I)=N(W)\), with \(x\in W^I\), \(y\in{}^IW\). Then \(T_{xw_I}T_{w_Iy}=T_xT_{w_I}^2T_y\). If \(\ell(xw_Iy)<\ell(x)+\ell(w_I)+\ell(y)\), then some step of the expansion of \(T_{xw_I}T_y\) decreases the length, and choosing the delete branch there gives one more factor \(\xi\); combined with \(\xi^NT_{w_I}\) in \(T_{w_I}^2\), this produces a coefficient of degree at least \(N(W)+1\) in \(T_{xw_I}T_{w_Iy}\), which by positivity cannot be cancelled. So if \(N(W)\) is a bound, the sandwich must be length-additive ([[sandwich-necessary]]).

## Common pitfalls

- What is forced is the coefficient of \(T_{w_I}\), not that of \(T_e\) (the latter is 1).
- \(f_{w_I,w_I,w_I}\) is not just \(\xi^N\); it also has lower-order terms (\(\xi^3+\xi\) in A₂); the argument needs only the leading term.
- This is a lower bound; it does not show that \(N_L(W)\) is an upper bound.

## Sources

- Project reports `lusztig-strong-conjecture.md` §4–5 (the path that deletes everything, and the lower bound); `maximal-spherical-sandwich.md` “proof of necessity”.
- Chen–Hu, arXiv:2503.06432v10, beginning of §5 (“every upper bound of the \(a\)-function is \(\ge N(W)\)”).
- Lusztig 2003, §13.4 (the conjecture); Proposition 13.8 (\(a(w_0)=L(w_0)\) in finite type, the corresponding phenomenon on the KL-basis side).
