## Statement

A two-sided [[cells|cell]] \(\mathbf c_0\) is called **lowest** if \(\mathbf c_0\le_{LR}w\) for all \(w\in W\). The following results hold under different assumptions and have to be read separately.

**(1) Affine Weyl groups (Shi 1987, 1988; equal parameters).** Let \(W\) be an irreducible affine Weyl group and \(\nu\) the number of positive roots of the corresponding finite root system, so that \(\nu=N(W)\). Let
\[
\mathbf c_0=\{\,x\cdot w_J\cdot y\ :\ W_J\text{ finite},\ \ell(w_J)=\nu,\ \ell(xw_Jy)=\ell(x)+\ell(w_J)+\ell(y)\,\}.
\]
Then \(\mathbf c_0\) is the lowest two-sided cell, and \(\mathbf c_0=\{w:\ a(w)=\nu\}\). Shi's original papers are not available locally; we follow the account in Xi 2012 §1.8: the description of \(\mathbf c_0\) is attributed to Shi; “for crystallographic type, \(a\) is constant on two-sided cells and \(a(w_0)=\ell(w_0)\)” is attributed to Lusztig 1985; \(a\le\nu\) is Lusztig 1985 Corollary 7.3. The theorem numbers in Shi's papers have not been checked.

**(2) General Coxeter groups, under the optimal-bound assumption (Xi 2012 Theorem 1.5, equal parameters).** If \(a\) is bounded above by the length of the longest element \(w_0\) of some finite parabolic subgroup, then the two-sided cell containing \(w_0\) is the lowest one, and it contains all \(w\) with \(a(w)=\ell(w_0)\). Corollary 1.6 further shows that \(\{x:\ \ell(xw_0)=\ell(x)-\ell(w_0)\}\) is a left cell. According to the introduction of Chen–Hu, Xie 2017 Theorem 2.1 extends this result to general \((W,S,L)\) (original not read).

**(3) Boundedness suffices (Hu, equal parameters).** Hu's Corollary 2.14: if \(N:=\max_w a(w)<\infty\), then \(\{w:\ a(w)=N\}\) is the lowest two-sided cell. Combined with [[chen-hu-main-theorem|Chen–Hu Theorem 1.3]], every Coxeter group of finite rank with equal parameters has a lowest two-sided cell; item (4) of the introduction of Chen–Hu lists these two facts.

**(4) Any positive weight, any rank, unconditionally (certified in Lean on this site).** Let \(W_J\) be finite with \(L(w_J)=N_L(W)\). Then the left cell of \(w_J\) is \(\{x\cdot w_J:\ x\in W^J\}\); the two-sided cell containing \(w_J\) is the lowest one, and it contains every \(z\) with \(a(z)=N_L(W)\). Since [[sharp-bound-theorem|the sharp bound]] is proved, this holds unconditionally for every weighted Coxeter group of finite rank; when \(S\) is infinite it holds as long as \(N_L(W)<\infty\). The argument is Xi's from (2), carried over to general weights; according to Chen–Hu, Xie gave the general-weight result first. What is new is only that it now holds unconditionally and is machine-checked ([formalization item](#/lean/item/ext-lowest-cell)). The same batch certifies that the coefficient \(\Gamma(x,y,z)\) of \(v^N\) in \(h_{x,y,z}\) equals the coefficient of \(v^N\) in \(f_{x,y,z}\), is nonnegative and cyclically symmetric, and that \(\Gamma\ne0\) forces all three elements to have \(a\)-value \(N\) ([formalization item](#/lean/item/ext-top-gamma)).

**(5) The \(x\cdot w_I\cdot y\) description is still a conjecture in general.** Xi 2012 §1.8 conjectures that the lowest two-sided cell is \(\{a=\ell(w_0)\}\), and that it consists of all length-additive \(x\cdot w\cdot y\) (where \(w\) is the longest element of a finite parabolic subgroup whose length attains the maximum); Xi 2012 Prop. 3.1(a) proves this in the case of complete graphs.

## Intuition

The lowest cell is where \(a\) takes its maximum value. Each of its elements “sandwiches” the longest element of a finite parabolic subgroup of maximal length, with length additivity on both sides. In the complete-graph case, Xi 2012 Prop. 3.1(d) gives \(c_{zu}c_{uy}=h_{u,u,u}c_{zuy}\) (with \(u\) the longest element of a finite parabolic subgroup of maximal length, and \(zuy\) length-additive). This shows that in the lowest cell the multiplication of the KL basis is almost entirely determined by the longest element in the middle.

## Examples

- **\(I_2(m)\)** (finite): the lowest two-sided cell is \(\{w_0\}\), \(a(w_0)=m\); in \(x\cdot w_0\cdot y\) necessarily \(x=y=e\).
- **The infinite dihedral group, equal parameters**: \(N(W)=1\), \(w_J\in\{s_1,s_2\}\), and the elements of the form \(x\cdot s_i\cdot y\) are exactly all \(w\ne e\); the two-sided cells are \(\{e\}\) and \(W\setminus\{e\}\), the latter is the lowest, and \(a\equiv 1\) on it.
- **\(\widetilde A_2,\widetilde B_2,\widetilde G_2\)**: in Lusztig 1985 §11.6, the part where \(a\) takes the constant value \(\nu=3,4,6\) is a two-sided cell. Xi 2012 Prop. 3.2: for a complete graph with \(|S|>2\) and some finite \(m_{st}\), the lowest two-sided cell contains only finitely many left cells if and only if \(W\) is \(\widetilde A_2\).

## Role in the problem

- The introduction of Chen–Hu lists “existence of the lowest two-sided cell” as an application of boundedness: for equal parameters, existence needs only boundedness (Hu), whereas Xi's description needs the optimal bound.
- The shape \(x\cdot w_I\cdot y\) agrees with LeanProver's [[sandwich-necessary|sandwich statement]]. The sandwich statement says: if \(N(W)\) is a bound, then for \(I\) attaining \(N(W)\), \(x\in W^I\) and \(y\in{}^IW\), the product \(xw_Iy\) must be length-additive. The two go in different directions: the cell description says that all elements of the lowest cell have such a decomposition, while the sandwich statement says that all such products are length-additive.

## Common pitfalls

- Existence is not a description. Hu gives \(\{a=\max a\}\), but does not show that \(\max a=N(W)\) (which is equivalent to Conjecture 13.4), nor does he give the \(x\cdot w_I\cdot y\) shape.
- Shi's description concerns affine Weyl groups with equal parameters. The weighted affine case has not been checked on this page.
- “Lowest” means smallest with respect to \(\le_{LR}\), corresponding to the largest \(a\).

## Sources

- Xi 2012 (arXiv:1106.2424v1) Theorem 1.5, Corollary 1.6, §1.7, §1.8, Prop. 3.1–3.2.
- Shi, *A two-sided cell in an affine Weyl group*, J. London Math. Soc. (2) 36 (1987) 407–420; part II with the same title, 37 (1988) 253–264 (cited via Xi §1.8 and Hu Remark 2.15; the originals have not been checked).
- Lusztig 1985 Corollary 7.3, §11.6.
- Hu, *Representations of Coxeter groups of Lusztig's a-function value 1* (arXiv:2309.00593v3) Corollary 2.14, Remarks 2.15–2.16.
- Chen–Hu v10 §1.1, item (4) of “instances” (Xie 2017 Theorem 2.1 is cited via this).
- Lean: `lowest_left_cell`, `lowest_two_sided_cell`, `top_coeff_eq`, `top_coeff_symm`, `top_coeff_ne_zero` (comparator configuration `lowestcell.json`).
- Project report `conjectures-and-next-questions.md` §5.
