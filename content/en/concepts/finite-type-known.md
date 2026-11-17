## Statement

Let \(W\) be finite, \(w_0\) its longest element and \(L\) any positive weight function. Then

1. \(N_L(W)=L(w_0)\): for any \(I\subseteq S\), \(w_0=w_I\cdot(w_Iw_0)\) is length-additive, so \(L(w_I)\le L(w_0)\), with equality for \(I=S\).
2. \(L(w_0)\) is a bound (Lusztig 2003 Lemma 13.3), so [[lusztig-conjecture-13-4]] holds in finite type.
3. It is the smallest bound: \(\deg f_{w_0,w_0,w_0}=L(w_0)\) ([[nlw-lower-bound]]). On the KL-basis side, \(a(w_0)=L(w_0)\), and \(a(w)<L(w_0)\) for \(w\ne w_0\) (Prop. 13.8).

## Intuition

Two one-line proofs:

- Lusztig's proof: \(f_{x,y,z}=\tau(T_xT_yT_{z^{-1}})\), where \(\tau(T_w)=\delta_{w,1}\); Lemma 10.4(c) gives \(\tau(T_xT_yT_z)\in v^{M}\mathbb Z[v^{-1}]\) with \(M=\min\{L(x),L(y),L(z)\}\le L(w_0)\).
- Using the [[naive-degree-bound]]: the positions where the deletion expansion stays are all letters of a reduced word of \(y\), so \(\deg f_{x,y,z}\le L(y)\le L(w_0)\).

This mechanism depends entirely on “the weights of the elements of \(W\) are bounded above by \(L(w_0)\)”. When \(W\) is infinite, \(L(y)\) is unbounded and the trivial bound fails; this is precisely the whole difficulty of the general problem.

## Evidence and scope

### Scope

All finite Coxeter groups (\(A_n,B_n,D_n,E_{6,7,8},F_4,H_3,H_4,I_2(m)\) and their direct products, see [[finite-coxeter-classification]]), with arbitrary positive weights.

### Comparison with the Chen–Hu method

Chen–Hu §5.1 (equal parameters): in finite type there are only \(|\mathfrak P|=|\Phi^+|=N(W)\) root hyperplanes in all, so no [[intersecting-set|intersecting set]] has more than \(N(W)\) elements, which gives \(N'(W)=N(W)\). With weights, however, their explicit bound is \(N'_L(W)=N'(W)\cdot L_m=N(W)\cdot L_m\) (defined in Chen–Hu §1.2), which can exceed \(L(w_0)\). For example (this page's computation), in \(B_2\) with \(L(s)=1\), \(L(t)=2\) one has \(N'_L=8\), whereas \(N_L=6\). Remark 5.2 says that a more careful verification shows that the method also gives \(N_L(W)\) in finite type for arbitrary weights; the details are omitted.

### Examples

\(A_2\), equal parameters: the coefficient of \(T_{w_0}\) in \(T_{w_0}^2\) is \(\xi^3+\xi\), of degree \(3=L(w_0)\). In \(B_2\), \(\deg f_{w_0,w_0,w_0}=2L(s)+2L(t)\).

### Why it does not generalize directly

The proof in finite type uses only the global upper bound \(L(y)\le L(w_0)\). In infinite groups (including Example 5.3) there is no such upper bound, and one has to show that the stays that can be realized in long products can always be absorbed by the \(L(w_I)\) of some finite block. The later results all look for different “charging” mechanisms that achieve this.

## Role in the problem

- It is the starting point of all generalizations: \(N_L(W)\) is just the maximum of this optimal bound over the finite blocks \(W_I\).
- Statements inside finite blocks are used again and again in the proofs for the infinite case. For example, Xi 2012 Lemma 2.7: when \(w,u\) lie in a finite dihedral parabolic subgroup \(P\), \(\deg f_{w,u,v}\le\ell(v)\), and \(f_{w,u,v}=0\) for \(v\notin P\).
- For finite groups the [[exact-verifier|exact verifier]] can exhaust all \(x,y\), which gives a complete check on concrete inputs.

## Sources

- Lusztig 2003 (arXiv v2) Lemma 10.4, Lemma 13.3, Prop. 13.8.
- Lusztig 1985 Lemma 7.4 (\(\deg\le\min\{\ell(x),\ell(y),\ell(z)\}\), equal parameters); Li–Shi 2019 Lemma 2.1(2)–(3).
- Chen–Hu v10 §1.1 (“Clearly, \((W,S,L)\) is bounded if \(W\) is finite … see Lemma 13.3”), §5.1, Remark 5.2.
- Xi 2012 Lemma 2.7.
