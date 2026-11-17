## Statement

Write \(\mathcal{H}_{\le0}=\bigoplus_w\mathbb{Z}[v^{-1}]\,T_w\) and \(\mathcal{H}_{<0}=\bigoplus_w v^{-1}\mathbb{Z}[v^{-1}]\,T_w\).

**Theorem** (Kazhdan–Lusztig 1979; weighted version Lusztig Theorem 5.2): for each \(w\in W\) there is a unique \(c_w\in\mathcal{H}_{\le0}\) such that

\[
\overline{c_w}=c_w,\qquad c_w\equiv T_w\pmod{\mathcal{H}_{<0}} .
\]

\(\{c_w\}\) is an \(\mathcal{A}\)-basis of \(\mathcal{H}\), called the **Kazhdan–Lusztig basis**. Writing \(c_w=\sum_yp_{y,w}T_y\), one has

\[
p_{w,w}=1,\qquad p_{y,w}=0\ \text{unless}\ y\le w,\qquad p_{y,w}\in v^{-1}\mathbb{Z}[v^{-1}]\ (y<w).
\]

When all \(L(s)>0\), one moreover has \(p_{y,w}=v^{-L(w)+L(y)}+(\text{higher-order terms})\) for \(y\le w\) (Lusztig Proposition 5.4(a)), so the support of \(c_w\) is exactly the Bruhat interval \([e,w]\).

## Intuition

Under the [[bar-involution]], \(T_w\) is not invariant. The KL basis is the “minimal correction” of \(T_w\): it adds only terms with coefficients in \(v^{-1}\mathbb{Z}[v^{-1}]\) and indices smaller than \(w\), so that the result is bar-invariant. Existence comes from a term-by-term construction by induction on \(\ell(w)-\ell(y)\); uniqueness comes from the fact that the only bar-invariant element of \(\mathcal{H}_{<0}\) is 0 (Lusztig 5.2(e)).

Relation to the classical notation (equal parameters): Lusztig's \(c_w\) corresponds to Kazhdan–Lusztig's \(C'_w\), and \(p_{y,w}=v^{\ell(y)-\ell(w)}P_{y,w}(v^2)\), where \(P_{y,w}\) is the KL polynomial. (The normalizations differ, so conversions are needed when quoting.)

## Examples

- **Rank 1**: \(c_s=T_s+v^{-L(s)}\) (Lusztig 5.5).
- **Dihedral groups with equal parameters**: \(c_w=\sum_{y\le w}v^{-\ell(w)+\ell(y)}T_y\) (Lusztig Proposition 7.3). In A₂,
\[
c_{st}=T_{st}+v^{-1}(T_s+T_t)+v^{-2},\qquad c_{sts}=T_{sts}+v^{-1}(T_{st}+T_{ts})+v^{-2}(T_s+T_t)+v^{-3}.
\]
One can verify directly that \(c_{st}=c_sc_t=(T_s+v^{-1})(T_t+v^{-1})\): the right-hand side is a product of bar-invariant elements, and its expansion satisfies exactly the triangularity condition.
- **For unequal parameters** the formulas are different: Lusztig §7.4–7.6 gives explicit formulas for dihedral groups with \(L(s_2)>L(s_1)\).

## Role in the problem

The KL basis is the basis in which the \(a\)-function and the cells are defined: \(c_xc_y=\sum_zh_{x,y,z}c_z\) ([[kl-structure-constants]]). Since \(p_{y,w}\in\mathbb{Z}[v^{-1}]\), a bound \(N\) for the structure constants of the standard basis automatically gives the same bound for the \(h_{x,y,z}\) (Lusztig 13.1, 13.5), so Chen–Hu need only work in the standard basis to deduce that the \(a\)-function is bounded ([[a-function-vs-degree]]).

## Common pitfalls

- \(p_{y,w}\) is not the KL polynomial itself but a normalized version of it; “\(\deg P_{y,w}\le(\ell(w)-\ell(y)-1)/2\)” appears here as \(p_{y,w}\in v^{-1}\mathbb{Z}[v^{-1}]\).
- For equal parameters the KL polynomials have nonnegative coefficients (KL positivity, proved by Elias–Williamson), and this is the key input for verifying P1–P15 for equal parameters; for unequal parameters such positivity is lacking, and P1–P15 remain open in general ([[lusztig-p1-p15]]).

## Sources

- Kazhdan–Lusztig, *Representations of Coxeter groups and Hecke algebras*, Invent. Math. 53 (1979).
- Lusztig 2003, §5.1, Theorem 5.2, §5.3, Proposition 5.4, §5.5, Proposition 7.3, §7.4–7.6, §13.1, Lemma 13.5.
- Project report `definitions-and-theorems.md` Definition 6.
