## 陈述

**Lusztig 1985, *Cells in affine Weyl groups*, Theorem 7.2 与 Corollary 7.3。** 设 \((W,S)\) 为不可约仿射 Weyl 群，\(\nu\) 为对应（有限、晶体型）根系的正根个数。对任意 \(x,y\in W\)，标准基乘积 \(T_xT_y\) 的每个系数都是 \(\xi=q^{1/2}-q^{-1/2}\) 的非负整系数多项式，次数不超过 \(\nu\)；因此 \(a(z)\le\nu\) 对所有 \(z\) 成立。原文是等参数（单参数 \(q\)）。

- 仿射 Weyl 群中，最大的有限标准抛物子群就是有限 Weyl 群 \(W_0\) 本身（由一个特殊顶点的补集生成），所以 \(\nu=\ell(w_0)=N(W)\)（Chen–Hu §5.2 也写 \(|\Phi_0^+|=N(W)\)）。这正是最优界。
- 加权：Lusztig 2003 在 Conjecture 13.4 下方写道，对 tame 的 \(W\)（有限或仿射），这在 [L7, 7.2] 中对 \(L=\ell\) 已证，且同一证明不需要 \(L=\ell\)。相应的界为 \(N_L(W)=\max_IL(w_I)\)；不等权时不同特殊顶点的稳定子群的权可以不同（例如 \(\widetilde C_2\) 两端权不等时），所以不能只写 \(L(w_0)\)。
- 可约情形按直积处理：结构常数相乘，次数与 \(N_L\) 都相加。

## 直观理解

证明在 alcove（基本区域）几何中进行（§7.5–7.9）：

1. \(W\) 在 alcove 集合 \(X\) 上单可迁地作用。以 alcove 为基的模 \(\mathcal M\) 上，\(T_s\) 的作用只有两种：不带 \(\xi\) 地移到相邻 alcove，或者再加一个 \(\xi\) 项（式 (7.6.1)）。于是 \(T_w\tilde A=\sum_BM_{w,A,B}\tilde B\)，其中 \(M_{w,A,B}\in\mathbb N[\xi]\)。
2. **Lemma 7.7：\(\deg_\xi M_{w,A,B}\le\nu\)。** 在 \(A\) 的闭包中取一个特殊点 \(v\)（过它的超平面个数达到最大值 \(\nu\)）。它的稳定子 \(W_v\) 是由 \(|S|-1\) 个生成元生成的有限标准抛物子群，最长元长度为 \(\nu\)。把 \(w\) 分解为 \(w'\cdot w_1\)（\(w_1\in W_v\)）。\(W_v\) 内部的乘积产生某个 \(w_3\in W_v\)，次数 \(\le\ell(w_3)\)（Lemma 7.4 的平凡界）；随后沿 \(w'\) 的停留次数 \(p\) 满足 \(p\le\nu-\ell(w_3)\)（引 Lusztig 1980, *Hecke algebras and Jantzen's generic decomposition patterns*, 4.3）。两者合计不超过 \(\nu\)。
3. **Lemma 7.8**：对每个 \(y\)，存在 alcove \(A\) 使 \(T_y\tilde A=\widetilde{yA}\)（不产生 \(\xi\)）。
4. **§7.9**：比较 \(T_xT_y\tilde A\) 的两种展开。由于所有系数非负、没有相消，且 \(M_{z,A,zA}\) 的常数项为 1，就把 Lemma 7.7 的界传给了结构常数。

预算来自“有限多个根方向”：过一个特殊点的超平面恰好 \(\nu\) 个，每个方向一个。Chen–Hu §5.2 给出等价的几何重述：\(\mathfrak P\) 与仿射超平面 \(L_{\alpha,k}\)（\(\alpha\in\Phi_0^+\)，\(k\in\mathbb Z\)）一一对应；两个超平面在 Tits 锥内部相交，当且仅当方向 \(\alpha\) 不同。所以任一[[intersecting-set|相交集]]至多 \(|\Phi_0^+|=N(W)\) 个元素。

## 证据与范围

### 适用范围

全部仿射 Weyl 群（\(\widetilde A_n,\widetilde B_n,\widetilde C_n,\widetilde D_n,\widetilde E_{6,7,8},\widetilde F_4,\widetilde G_2\) 及其直积）。原文等参数；加权情形依据 Lusztig 2003 的上述说明，细节未单独写出。Lusztig 2020 在 Problem (b) 后也说仿射 Weyl 群“this is known”。

### 为什么不能直接推广到 Example 5.3

- Example 5.3 不是仿射群：它的 Coxeter 图是以 \(s_2\) 为中心的星形，边标号为 \(6,3,3\)，不在仿射图的列表中；其中 \(\{s_1,s_2,s_3\}\) 生成仿射 \(\widetilde G_2\)。因此没有欧氏 alcove 模型，也没有“有限多个方向”的预算。
- 方向计数在那里确实失效：Chen–Hu Example 5.3 找到 7 个两两相交的超平面，而 \(N(W)=6\)。Remark 5.4 指出，那里有一个 \(\mathfrak P\setminus\mathfrak P_I\) 中的超平面与 \(A_3\) core 的全部 6 个超平面都相交，而这种超平面在仿射情形不存在。所以不存在把相交墙单射到 6 个方向的论证。

## 在本问题中的作用

- 它是第一个无限型的最优界，也是“\(a\)-函数有界”这一问题的来源（Chen–Hu 引言第一段）。
- 由它推出 Shi 的最低双边胞腔刻画（[[lowest-two-sided-cell]]），并间接推出仿射情形的 [[sandwich-necessary|sandwich 可加性]]（library 笔记 `lusztig-1985-affine.md`）。
- Chen–Hu 在仿射情形能恢复最优界，原因正是上述方向计数；Example 5.3 显示这一机制在一般情形会丢失信息，见 [[chen-hu-special-cases]]。

## 常见误区

- 原文 Theorem 7.2 的界写作 \(\nu\)（根系的正根数），不是 \(|S|\) 或 \(\ell(w)\) 的函数。
- “同一证明适用于加权情形”是 Lusztig 2003 的一句说明，并非另一篇写出细节的论文。

## 出处

- Lusztig 1985，Adv. Stud. Pure Math. 6，§7（Theorem 7.2，Corollary 7.3，Lemmas 7.4、7.7、7.8，§7.9）。
- Lusztig 2003（arXiv v2）Conjecture 13.4 下方说明（“tame”的定义见 §1.11）。
- Chen–Hu v10 §1.1 已知情形第 (1) 条，§5.2，Remark 5.4，Example 5.3。
- library 笔记 `lusztig-1985-affine.md`；项目报告 `historical-optimal-bounds.md`。
