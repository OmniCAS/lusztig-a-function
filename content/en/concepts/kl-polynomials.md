## Definition

Take equal parameters \(L=\ell\) and use the notation of Kazhdan–Lusztig 1979: \(q=v^2\), \(\tilde T_w=v^{\ell(w)}T_w\), so that \((\tilde T_s-q)(\tilde T_s+1)=0\) (see [[hecke-algebra]]). KL 1979 Theorem 1.1: for each \(w\in W\) there is a unique bar-invariant element

\[
C'_w=q^{-\ell(w)/2}\sum_{y\le w}P_{y,w}(q)\,\tilde T_y,\qquad P_{w,w}=1,\qquad \deg P_{y,w}\le\frac{\ell(w)-\ell(y)-1}{2}\ \ (y<w),
\]

where \(\le\) is the [[bruhat-order]]; the \(P_{y,w}\in\mathbb Z[q]\) are called **Kazhdan–Lusztig polynomials**, and one sets \(P_{y,w}=0\) when \(y\not\le w\). \(C'_w\) is exactly Lusztig's \(c_w\), with the conversion \(p_{y,w}=v^{\ell(y)-\ell(w)}P_{y,w}(v^2)\) ([[kl-basis]]). The degree bound is equivalent to \(p_{y,w}\in v^{-1}\mathbb Z[v^{-1}]\).

Properties:

1. \(P_{y,w}(0)=1\) for \(y\le w\) (Lusztig 5.4(a)); \(P_{y^{-1},w^{-1}}=P_{y,w}\); if \(sw<w\), then \(P_{y,w}=P_{sy,w}\) (Lusztig 5.6(a), 6.6(c)). By the degree bound, \(P_{y,w}=1\) when \(y\le w\) and \(\ell(w)-\ell(y)\le2\).
2. Relation to the [[r-polynomials]]: \(q^{\ell(w)-\ell(y)}P_{y,w}(q^{-1})=\sum_{y\le z\le w}R_{y,z}(q)P_{z,w}(q)\). This results from comparing coefficients in “\(C'_w\) is bar-invariant”, and is the classical form of Lusztig 5.3; together with the degree bound it determines \(P_{y,w}\) uniquely.
3. \(\mu(y,w)\) is defined as the coefficient of \(q^{(\ell(w)-\ell(y)-1)/2}\) in \(P_{y,w}\) (0 when the length difference is even), which is also the coefficient of \(v^{-1}\) in \(p_{y,w}\) (Lusztig 6.5).
4. **Recursion** (KL 1979 §2): let \(sw<w\) and \(w'=sw\); put \(c=1\) if \(sy<y\), and \(c=0\) otherwise. Then
\[
P_{y,w}=q^{1-c}P_{sy,w'}+q^{c}P_{y,w'}-\sum_{z<w',\ sz<z}\mu(z,w')\,q^{(\ell(w)-\ell(z))/2}P_{y,z}.
\]
It is equivalent to \(c_sc_{w'}=c_w+\sum_{z<w',\,sz<z}\mu(z,w')\,c_z\) (Lusztig Theorem 6.6(a)).
5. **Nonnegativity**: all coefficients of \(P_{y,w}\) are \(\ge0\). For Weyl groups this was proved by Kazhdan–Lusztig 1980: the coefficients are dimensions of local intersection cohomology of Schubert varieties. For arbitrary Coxeter groups it was proved by Elias–Williamson 2014 using Soergel bimodules.

## Intuition

\(c_s c_{w'}\) is bar-invariant, with leading term \(T_w\). But it may have \(v^0\) terms at some \(T_z\), violating the \(v^{-1}\mathbb Z[v^{-1}]\) condition; these \(v^0\) terms are exactly \(\mu(z,w')\), and subtracting \(\mu(z,w')c_z\) repairs them. So \(\mu\) is the only “error-correcting” datum needed in the recursion. \(P_{y,w}\ne1\) says that \(c_w\) deviates from the most naive guess \(\sum_{y\le w}v^{\ell(y)-\ell(w)}T_y\).

## Examples

**Dihedral groups** (including A₂, equal parameters): \(P_{y,w}=1\) for all \(y\le w\) (Lusztig Proposition 7.3; checked by a LeanProver script for \(m=3,\dots,8\)). Hence \(\mu(y,w)\ne0\) if and only if \(y<w\) and \(\ell(w)-\ell(y)=1\).

**A₃ = \(S_4\)** (\(s_i=(i,i{+}1)\)). A script computes all \(P_{y,w}\): there are exactly 6 pairs \(y\le w\) with \(P_{y,w}\ne1\), and all of these values are \(1+q\):

- \(w=s_2s_1s_3s_2\) (one-line notation 3412), \(y\in\{e,\,s_2\}\);
- \(w=s_1s_2s_3s_2s_1\) (4231), \(y\in\{e,\,s_1,\,s_3,\,s_1s_3\}\).

Computing \(P_{s_2,w}\) by hand, with \(w=s_2s_1s_3s_2\): take \(s=s_2\), \(w'=s_1s_3s_2\), \(c=1\). \(P_{s_2,w'}=1\) (length difference 2); \(P_{e,w'}=P_{s_1,w'}=1\) (property 1 with \(s_1\in D_L(w')\), then length difference 2). A correction term requires \(z<w'\), \(s_2z<z\) and an odd length difference, but the elements of length 2 below \(w'\), namely \(s_1s_3,s_1s_2,s_3s_2\), do not have \(s_2\) as a left descent, and \(z=e\) does not satisfy \(s_2z<z\) either. Hence

\[
P_{s_2,w}=P_{e,w'}+q\,P_{s_2,w'}=1+q .
\]

The length difference is 3 and the degree reaches the upper bound 1, so \(\mu(s_2,w)=1\). \(P_{e,w}=P_{s_2,w}=1+q\) follows from property 1 (\(s_2w<w\)), but the length difference is 4, so \(\mu(e,w)=0\). In Lusztig's normalization, \(p_{s_2,w}=v^{-1}+v^{-3}\) and \(p_{e,w}=v^{-2}+v^{-4}\).

**No positivity for unequal parameters**: \(B_2\) with \(L(s_1)=1\), \(L(s_2)=2\). The formulas of Lusztig 7.4–7.6 (the explicit expression for \(m=4\) in the proof of 7.8) give, in \(c_{s_2s_1s_2}\),
\[
p_{s_2,s_2s_1s_2}=v^{-3}-v^{-1},\qquad p_{e,s_2s_1s_2}=v^{-5}-v^{-3},
\]
whose coefficients have minus signs (a script computes the same result independently).

## Role in the problem

- The chain is: KL polynomials → KL basis → [[kl-structure-constants]] \(h_{x,y,z}\) → [[a-function]]. Lemma 13.5 uses only \(p_{y,w}\in\mathbb Z[v^{-1}]\), i.e. the degree bound, and does not need the actual values of \(P_{y,w}\). So Chen–Hu's bound for the standard basis directly implies that \(a\) is bounded ([[a-function-vs-degree]]).
- Positivity for equal parameters, \(p_{y,w}\in\mathbb N[v^{-1}]\) (Lusztig §15.1), is the key input for verifying [[lusztig-p1-p15]]. It also gives \(a(z)\le\ell(z)\) without any boundedness assumption (§15.2). The \(\Delta(z)\) in P1 is read off from \(P_{e,z}\): \(\Delta(z)=\ell(z)-2\deg P_{e,z}\); for example \(\Delta(s_2s_1s_3s_2)=2\).
- For unequal parameters positivity fails (the \(B_2\) example above), which is one of the reasons why P1–P15 are still open for general \(L\).

## Common pitfalls

- \(P_{y,w}\) and \(p_{y,w}\) are normalized differently; “\(\deg P\le(\ell(w)-\ell(y)-1)/2\)” corresponds to “\(p\) contains only negative degrees”.
- \(P_{y,w}\) does not depend only on the length difference: among the intervals of length difference 3 in \(S_4\), only \((s_2,\,s_2s_1s_3s_2)\) and \((s_1s_3,\,s_1s_2s_3s_2s_1)\) give \(1+q\).
- The **combinatorial invariance conjecture** (proposed independently by Lusztig and Dyer) asserts that \(P_{y,w}\) depends only on the isomorphism class of the Bruhat interval \([y,w]\) as a poset. The general case is still an open problem and cannot be used as a known result.

## Sources

- Kazhdan–Lusztig, Invent. Math. 53 (1979) §1 (Theorem 1.1), §2 (recursion); Kazhdan–Lusztig, *Schubert varieties and Poincaré duality*, Proc. Sympos. Pure Math. 36 (1980).
- Lusztig 2003, §5.3, Proposition 5.4, §5.6(a), Corollary 6.5, Theorem 6.6, Proposition 7.3, §7.4–7.8, §15.1–15.2.
- Elias–Williamson, *The Hodge theory of Soergel bimodules*, Ann. of Math. 180 (2014).
- Björner–Brenti 2005, Chapter 5.
- LeanProver script `scripts/verify_kl_examples.py` (all \(P_{y,w}\) for A₂, \(I_2(m)\) and \(S_4\), the recursion and \(\mu\), the unequal-parameter example in \(B_2\)).
