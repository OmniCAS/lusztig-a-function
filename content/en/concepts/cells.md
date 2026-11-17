## Definition

Following Lusztig 2003 §8.1 (arbitrary positive weights \(L\)). For \(z\in W\), let \(D_z:\mathcal H\to\mathcal A\) be the linear function that takes the coefficient of \(c_z\): \(D_z(c_w)=\delta_{z,w}\), where \(\{c_w\}\) is the [[kl-basis|KL basis]]. For \(w,w'\in W\):

- \(w\leftarrow_L w'\): there is an \(s\in S\) with \(D_w(c_sc_{w'})\ne 0\);
- \(w\leftarrow_R w'\): there is an \(s\in S\) with \(D_w(c_{w'}c_s)\ne 0\).

\(w\le_L w'\) means that there is a chain \(w=w_0\leftarrow_L w_1\leftarrow_L\cdots\leftarrow_L w_n=w'\); \(\le_R\) is analogous; \(\le_{LR}\) allows each step of the chain to be either \(\leftarrow_L\) or \(\leftarrow_R\). These are all [[poset|preorders]], and the equivalence classes of the corresponding equivalence relations \(\sim_L,\sim_R,\sim_{LR}\) are called **left cells, right cells and two-sided cells**, respectively.

Since the \(\{c_s\}\) generate \(\mathcal H\), equivalently: \(w\le_L w'\) if and only if \(c_w\) occurs with nonzero coefficient in some \(hc_{w'}\) (\(h\in\mathcal H\)); hence \(\bigoplus_{w\le_L w'}\mathcal A c_w\) is a left ideal (Lemma 8.2). Basic properties:

- \(w\le_L w'\iff w^{-1}\le_R w'^{-1}\);
- \(w\le_L w'\Rightarrow R(w')\subseteq R(w)\), so the right descent set is constant on a left cell (Lemma 8.6);
- \(h_{x,y,z}\ne 0\Rightarrow z\le_R x,\ z\le_L y\) (§13.1(d)).

For equal parameters, Kazhdan–Lusztig 1979 gave an equivalent original definition in terms of \(\mu(y,w)\) and descent sets.

## Intuition

Cells are the “indecomposable blocks” of the KL basis under multiplication. \(\le_L\) gives a filtration by left ideals, and the quotients of consecutive layers are the cell representations (§8.3). The [[a-function]] is a numerical description of this order: Conjecture P4 says \(z'\le_{LR}z\Rightarrow a(z')\ge a(z)\), so the “lower” a cell, the larger \(a\), and at the very bottom is the [[lowest-two-sided-cell]].

## Examples

**\(I_2(m)\), equal parameters** (§8.7, writing \(1_k=s_1s_2s_1\cdots\) and \(2_k=s_2s_1s_2\cdots\), each with \(k\) letters). The left cells are \(\{e\}\), \(\{w_0\}\), and two blocks separated by their right descent sets, each with \(m-1\) elements; taking \(m\) even as an example, one of them is \(\{2_1,1_2,2_3,\dots,2_{m-1}\}\), i.e. all nontrivial elements other than the longest one that end in \(s_2\). The two-sided cells are \(\{e\}\), \(\{w_0\}\) and \(W\setminus\{e,w_0\}\), with \(a\)-values \(0,m,1\), respectively.

**The infinite dihedral group, equal parameters.** The two-sided cells are \(\{e\}\) and \(W\setminus\{e\}\).

**\(B_2=I_2(4)\), \(L(s_2)>L(s_1)\)** (§8.8). There are now five two-sided cells: \(\{e\}\), \(\{s_1\}\), \(\{s_2s_1s_2\}\), \(\{w_0\}\), and the remaining four elements \(\{s_2,s_1s_2,s_2s_1,s_1s_2s_1\}\). Taking \(L(s_1)=1,L(s_2)=2\), §13.11 gives the \(a\)-values \(0,1,3,6,2\), in this order, constant on each cell. This shows that the cells depend on \(L\).

## Role in the problem

The left, right and two-sided preorders are defined in Lean (Lusztig 2003 8.1), and P1–P15 are stated in terms of them; the cells, \(a\)-values and the set \(\mathcal D\) of \(A_2\) and of \(B_2\) (\(L(s)=1,\ L(t)=2\)) are in [What P1–P15 say](#/p1-p15-guide).

- Boundedness matters to a large extent because the theory of cells needs it: P1–P15 ([[lusztig-p1-p15]]) use \(a\) to control the cells, and the asymptotic ring [[asymptotic-ring-j|J]] decomposes according to two-sided cells.
- Xi 2012 Theorem 1.5 proves, under the assumption that “\(N(W)\) is an upper bound of \(a\)”, that the lowest two-sided cell exists, and relates it to \(w_I\); the shape \(x\cdot w_I\cdot y\) of its elements is exactly the shape of LeanProver's [[sandwich-necessary|sandwich statement]].
- Lusztig 2003 §13.12 conjectures that every two-sided cell meets some finite \(W_I\), so that there are only finitely many two-sided cells.

## Common pitfalls

- Cells depend on the weight function \(L\) (see the \(B_2\) example), not only on \((W,S)\).
- With Lusztig's conventions, what stays constant on a left cell is the **right** descent set \(R(w)\).
- “Lowest” means smallest with respect to \(\le_{LR}\), corresponding to the largest \(a\)-value.

## Sources

- Lusztig 2003 (arXiv v2) §8.1–8.3, Lemma 8.2, Lemma 8.6, §8.7–8.8, §13.1(d), §13.11, §13.12.
- Kazhdan–Lusztig 1979 (the original definition, equal parameters).
- Xi 2012 Theorem 1.5.
