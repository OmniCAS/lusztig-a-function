## Definition

Let \((W,S,L)\) be bounded (see [[boundedness-property]]), let \(\{c_w\}\) be the [[kl-basis|Kazhdan–Lusztig basis]], and define the [[kl-structure-constants|KL structure constants]] by \(c_xc_y=\sum_z h_{x,y,z}c_z\). Lusztig 2003 §13.6: for each \(z\in W\) there is a unique integer \(a(z)\ge 0\) such that

1. \(h_{x,y,z}\in v^{a(z)}\mathbb Z[v^{-1}]\) for all \(x,y\in W\);
2. \(h_{x,y,z}\notin v^{a(z)-1}\mathbb Z[v^{-1}]\) for some pair \(x,y\).

In other words, \(a(z)=\max_{x,y}\deg h_{x,y,z}\). Existence comes from Lemma 13.5: if \(N\) is a bound, then all \(\deg h_{x,y,z}\le N\); \(a(z)\ge 0\) comes from \(h_{1,z,z}=1\). The leading coefficients are written

\[
h_{x,y,z}\equiv\gamma_{x,y,z^{-1}}\,v^{a(z)}\pmod{v^{a(z)-1}\mathbb Z[v^{-1}]},\qquad \gamma_{x,y,z^{-1}}\in\mathbb Z .
\]

Since the \(c_w\) are all [[bar-involution|bar]]-invariant, \(\overline{h_{x,y,z}}=h_{x,y,z}\), so condition 1 can also be written as \(v^{a(z)}h_{x,y,z}\in\mathbb Z[v]\).

## Intuition

\(a(z)\) measures how high a \(v\)-degree \(c_z\) can occur with in all the products \(c_xc_y\). It is an “asymptotic” quantity: letting \(v\to\infty\) and keeping only the leading terms gives \(\gamma\) and the asymptotic ring [[asymptotic-ring-j|J]]. It is closely tied to the [[cells]]: Conjecture P4 says that \(a\) is constant on two-sided cells and increases going down along \(\le_{LR}\), so the larger \(a\) is, the closer an element is to the “bottom”.

## Examples

**Rank 1.** \(L(s)=a\), \(c_s=T_s+v^{-a}T_e\), \(c_s^2=(v^a+v^{-a})c_s\). Hence \(a(e)=0\) and \(a(s)=a\).

**Finite groups** (Lusztig 2003 Prop. 13.8): \(a(w_0)=L(w_0)\), and \(a(w)<L(w_0)\) for \(w\ne w_0\). The proof uses
\[
c_{w_0}c_{w_0}=\sum_{y\in W}v^{2L(y)-L(w_0)}\,c_{w_0}.
\]

**The infinite dihedral group**, \(L_2\ge L_1\) (§13.10): \(a(1)=0\), \(a(s_1)=L_1\), \(a(s_2)=L_2\), and \(a=L_2\) on all other elements.

**\(B_2=I_2(4)\), \(L_1=L(s_1)=1<L_2=L(s_2)=2\)** (the general formula of §13.11 with \(m=4\)):
\(a(s_1)=1\); \(a(s_2)=a(s_1s_2)=a(s_2s_1)=a(s_1s_2s_1)=2\); \(a(s_2s_1s_2)=\tfrac{4\cdot 2-2\cdot 1}{2}=3\); \(a(w_0)=\tfrac{4(1+2)}{2}=6=L(w_0)\). Note that \(3\) is not any \(L(w_I)\).

## Role in the problem

- Lusztig defines \(a\) through \(h_{x,y,z}\), but controlling the KL basis directly is hard. Lemma 13.5 says that a bound for the standard basis automatically gives \(a(z)\le N\), so [[chen-hu-main-theorem|Chen–Hu Theorem 1.3]] implies \(a\le N'_L(W)\); this is the “boundedness of the \(a\)-function” of the paper's title.
- With the sharp bound, \(a(z)\le N_L(W)\), and the maximum is exactly \(N_L(W)\) ([[sharp-bound-theorem|the sharp bound theorem]]; certified in Lean, [item](#/lean/item/a-function)).
- P1–P15, the theory of cells and the ring \(J\) all use \(a\) as their basic tool.
- The converse also holds: \(a\le c\) everywhere implies that \(c\) is a bound. Hence \(\max_z a(z)\) is exactly the smallest bound, and Conjecture 13.4 is equivalent to \(\max a=N_L(W)\). See [[a-function-vs-degree]].

## Common pitfalls

- In Lusztig 2003, \(a(z)\) is defined only under the assumption of boundedness. For equal parameters this can be circumvented: KL positivity gives \(v^{-\ell(z)}h_{x,y,z}\in\mathbb N[v^{-1}]\) (§15.2), so \(a(z)\le\ell(z)\) without any boundedness assumption. The original definition of Lusztig 1985 §2.1 allows \(a(w)=\infty\).
- \(a\) is a quantity of the KL basis, while \(f_{x,y,z}\) is a quantity of the standard basis; the two agree only in their global maxima and need not be equal pointwise (for an example see [[a-function-vs-degree]]).

## Sources

- Lusztig 2003 (arXiv v2) §13.1, Lemma 13.5, §13.6, Prop. 13.7–13.8, §13.10–13.11, §15.2.
- Lusztig 1985 *Cells in affine Weyl groups* §2.1 (the original definition, equal parameters).
- Chen–Hu v10, abstract and §1.1.
