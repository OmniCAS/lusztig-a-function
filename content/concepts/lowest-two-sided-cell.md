## 陈述

双边[[cells|胞腔]] \(\mathbf c_0\) 称为**最低的**，如果对所有 \(w\in W\) 有 \(\mathbf c_0\le_{LR}w\)。以下结果分属不同假设，需分开读。

**(1) 仿射 Weyl 群（Shi 1987、1988；等参数）。** 设 \(W\) 为不可约仿射 Weyl 群，\(\nu\) 为对应有限根系的正根数，于是 \(\nu=N(W)\)。令
\[
\mathbf c_0=\{\,x\cdot w_J\cdot y\ :\ W_J\text{ 有限},\ \ell(w_J)=\nu,\ \ell(xw_Jy)=\ell(x)+\ell(w_J)+\ell(y)\,\}.
\]
则 \(\mathbf c_0\) 是最低双边胞腔，且 \(\mathbf c_0=\{w:\ a(w)=\nu\}\)。本地没有 Shi 原文，这里按 Xi 2012 §1.8 的转述：\(\mathbf c_0\) 的刻画归于 Shi；“晶体型时 \(a\) 在双边胞腔上为常数、\(a(w_0)=\ell(w_0)\)”归于 Lusztig 1985；\(a\le\nu\) 是 Lusztig 1985 Corollary 7.3。Shi 原文的定理编号未核实。

**(2) 一般 Coxeter 群，在最优界假设下（Xi 2012 Theorem 1.5，等参数）。** 若 \(a\) 以某个有限抛物子群最长元 \(w_0\) 的长度为上界，则含 \(w_0\) 的双边胞腔是最低的，并包含所有满足 \(a(w)=\ell(w_0)\) 的 \(w\)。Corollary 1.6 还说明 \(\{x:\ \ell(xw_0)=\ell(x)-\ell(w_0)\}\) 是一个左胞腔。按 Chen–Hu 引言，Xie 2017 Theorem 2.1 把这一结果推广到一般 \((W,S,L)\)（未读原文）。

**(3) 只需有界（Hu，等参数）。** Hu 的 Corollary 2.14：若 \(N:=\max_w a(w)<\infty\)，则 \(\{w:\ a(w)=N\}\) 是最低双边胞腔。结合 [[chen-hu-main-theorem|Chen–Hu Theorem 1.3]]，每个有限秩等参数 Coxeter 群都有最低双边胞腔；Chen–Hu 引言第 (4) 条列出了这两条事实。

**(4) 任意正权、任意秩，无条件（本站 Lean 认证）。** 设 \(W_J\) 有限且 \(L(w_J)=N_L(W)\)。则 \(w_J\) 的左胞腔是 \(\{x\cdot w_J:\ x\in W^J\}\)；含 \(w_J\) 的双边胞腔是最低的，并包含所有 \(a(z)=N_L(W)\) 的 \(z\)。由于[[sharp-bound-theorem|最优界]]已证，这对所有有限秩的带权 Coxeter 群无条件成立；\(S\) 无限时，只要 \(N_L(W)<\infty\) 也成立。论证是 (2) 中 Xi 的论证，搬到一般权；一般权的结论按 Chen–Hu 的转述由 Xie 先给出。新的只是：它现在无条件成立，并经机器核验（[形式化条目](#/lean/item/ext-lowest-cell)）。同一批还认证了：\(h_{x,y,z}\) 中 \(v^N\) 的系数 \(\Gamma(x,y,z)\) 等于 \(f_{x,y,z}\) 中 \(v^N\) 的系数、非负、有循环对称，且 \(\Gamma\ne0\) 时三个元素的 \(a\) 值都是 \(N\)（[形式化条目](#/lean/item/ext-top-gamma)）。

**(5) \(x\cdot w_I\cdot y\) 刻画在一般情形仍是猜想。** Xi 2012 §1.8 猜测最低双边胞腔就是 \(\{a=\ell(w_0)\}\)，并且等于全部长度可加的 \(x\cdot w\cdot y\)（\(w\) 为长度达到最大值的有限抛物最长元）；Xi 2012 Prop. 3.1(a) 在完全图情形证明了它。

## 直观理解

最低胞腔是 \(a\) 取最大值的地方。其中的元素都“夹着”一个达到最大长度的有限抛物最长元，并且两侧长度可加。在完全图情形，Xi 2012 Prop. 3.1(d) 给出 \(c_{zu}c_{uy}=h_{u,u,u}c_{zuy}\)（\(u\) 为达到最大长度的有限抛物最长元，\(zuy\) 长度可加）。这说明在最低胞腔中，KL 基的乘法几乎完全由中间那个最长元决定。

## 例子

- **\(I_2(m)\)**（有限）：最低双边胞腔是 \(\{w_0\}\)，\(a(w_0)=m\)；在 \(x\cdot w_0\cdot y\) 中只能 \(x=y=e\)。
- **无限二面体，等参数**：\(N(W)=1\)，\(w_J\in\{s_1,s_2\}\)，形如 \(x\cdot s_i\cdot y\) 的元素就是全部 \(w\ne e\)；双边胞腔为 \(\{e\}\) 与 \(W\setminus\{e\}\)，后者最低，\(a\equiv 1\)。
- **\(\widetilde A_2,\widetilde B_2,\widetilde G_2\)**：Lusztig 1985 §11.6 中 \(a\) 取常值 \(\nu=3,4,6\) 的那一块是一个双边胞腔。Xi 2012 Prop. 3.2：完全图、\(|S|>2\) 且有某个有限 \(m_{st}\) 时，最低双边胞腔只含有限多个左胞腔当且仅当 \(W\) 是 \(\widetilde A_2\)。

## 在本问题中的作用

- Chen–Hu 引言把“最低双边胞腔存在”列为有界性的一个应用：等参数时，存在性只需要有界（Hu），而 Xi 的描述需要最优界。
- 形状 \(x\cdot w_I\cdot y\) 与 LeanProver 的 [[sandwich-necessary|sandwich 命题]]一致。sandwich 说：若 \(N(W)\) 是 bound，则对达到 \(N(W)\) 的 \(I\)、\(x\in W^I\)、\(y\in{}^IW\)，乘积 \(xw_Iy\) 必长度可加。两者方向不同：胞腔刻画说最低胞腔中的元素都具有这种分解，sandwich 说所有这种乘积都长度可加。

## 常见误区

- 存在性不等于刻画。Hu 给出 \(\{a=\max a\}\)，但不说明 \(\max a=N(W)\)（这等价于 Conjecture 13.4），也不给出 \(x\cdot w_I\cdot y\) 形状。
- Shi 的刻画针对等参数仿射 Weyl 群。加权仿射情形本页未核实。
- “最低”指 \(\le_{LR}\) 下最小，对应 \(a\) 最大。

## 出处

- Xi 2012（arXiv:1106.2424v1）Theorem 1.5，Corollary 1.6，§1.7，§1.8，Prop. 3.1–3.2。
- Shi, *A two-sided cell in an affine Weyl group*, J. London Math. Soc. (2) 36 (1987) 407–420；同题 II，37 (1988) 253–264（经 Xi §1.8 与 Hu Remark 2.15 转引，未核实原文）。
- Lusztig 1985 Corollary 7.3，§11.6。
- Hu, *Representations of Coxeter groups of Lusztig's a-function value 1*（arXiv:2309.00593v3）Corollary 2.14，Remarks 2.15–2.16。
- Chen–Hu v10 §1.1，“instances” 第 (4) 条（Xie 2017 Theorem 2.1 经此转引）。
- Lean：`lowest_left_cell`、`lowest_two_sided_cell`、`top_coeff_eq`、`top_coeff_symm`、`top_coeff_ne_zero`（comparator 配置 `lowestcell.json`）。
- 项目报告 `conjectures-and-next-questions.md` §5。
