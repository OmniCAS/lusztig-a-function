## 陈述

**Xi 2012, *Lusztig's a-function for Coxeter groups with complete graphs*, Bull. Inst. Math. Acad. Sin. (N.S.) 7, 71–90**（本地为 arXiv:1106.2424v1，以下编号按该版本）。

- **假设**：Coxeter 图完全，即任意两个不同的简单反射不交换（\(m_{st}\ge 3\) 或 \(\infty\)）；有限抛物子群的阶有公共上界（有限秩时自动成立）；等参数 \(L=\ell\)。
- **Theorem 2.1**：\(a\)-函数以某个有限抛物子群最长元的长度为上界。§2.9 的证明实际直接证明 \(\deg f_{x,y,z}\le a_0:=\max\ell(w_I)=N(W)\)，即标准基最优界；再用 §1.4(a) 的等价（[[a-function-vs-degree]]）翻译成 \(a\) 的语言。
- **Corollary 2.10**：\(a(w)=a_0\) 当且仅当 \(w=x\cdot u\cdot y\) 长度可加，其中 \(u\) 是某个有限抛物子群的最长元且 \(\ell(u)=a_0\)。

完全图中任意三个两两不交换的生成元都生成无限群（\(\tfrac1{m_1}+\tfrac1{m_2}+\tfrac1{m_3}\le 1\)），所以有限抛物子群的秩至多为 2，\(N(W)\) 就是有限 \(m_{st}\) 中的最大值。

## 直观理解

核心思想：一切正次数贡献都能归入**一个**有限二面体块。

1. **Lemma 2.2（禁止后缀）**：若 \(r,s,t\) 两两标号 \(>2\)，则不存在同时以 \(r\) 和 \(st\) 为约化后缀的元素。见[[forbidden-prefix-lemmas]]。
2. **Lemma 2.3**：完全图中，设 \(t_1\cdots t_m\) 约化，右乘 \(t_1\) 使 \(x\) 降长，中间 \(t_2,\dots,t_{m-1}\) 都升长，乘 \(t_m\) 时再次降长。若对 \(t_1\cdots t_m\) 的每个满足 \(xs_1<x\) 的约化表达式 \(s_1\cdots s_m\) 都有 \(\ell(xs_2\cdots s_{m-1})=\ell(x)+m-2\)，则 \(t_1\cdots t_m\) 落在某个由两个生成元生成的有限抛物子群中。
3. **Lemma 2.5（二面体 sandwich）**：若 \(w\in W_{\{r,s\}}\)，\(\ell(w)\ge 3\)，且 \(r,s\notin R(x)\cup L(y)\)，则 \(\ell(xwy)=\ell(x)+\ell(w)+\ell(y)\)。
4. **Lemma 2.7**：\(w,u\) 在有限二面体 \(P\) 中时 \(\deg f_{w,u,v}\le\ell(v)\)；Corollary 2.6 与 Lemma 2.8 处理 \(\ell(v)=2\) 时剩余部分次数 \(\le 1\)。
5. **§2.9 的归纳**：把 \(x=x_1w\)、\(y=uy_1\) 写成最短陪集代表与 \(P\) 中元素之积，得 \(\tilde T_x\tilde T_y=\sum_{v\in P}f_{w,u,v}\tilde T_{x_1v}\tilde T_{y_1}\)。若 \(\ell(v)\ge 3\)，Lemma 2.5 使 \(\tilde T_{x_1v}\tilde T_{y_1}\) 长度可加，总次数 \(\le\ell(v)\le a_0\)；若 \(\ell(v)=2\)，总次数 \(\le 2+1\le a_0\)；若 \(\ell(v)\le 1\)，用归纳假设。

## 证据与范围

### 适用范围与推广

完全图、等参数、有限抛物子群一致有界（\(S\) 可以无限）。加权推广见 [[shi-yang-2016-weighted-complete]]。同文的 Theorem 1.5 说：在任意 Coxeter 群中，若 \(a\) 以某个有限抛物子群最长元 \(w_0\) 的长度为界，则含 \(w_0\) 的双边胞腔是最低双边胞腔（见[[lowest-two-sided-cell]]）；Prop. 3.1 在完全图情形证明最低双边胞腔恰为 \(\{x\cdot u\cdot y\}\)；Prop. 4.1 说明当所有 \(m_{st}\in\{m,\infty\}\) 时只有三个双边胞腔。

### 为什么不能直接推广到 Example 5.3

- Example 5.3 有三对交换生成元：\(m_{13}=m_{14}=m_{34}=2\)，不是完全图。含交换对的三元组不满足 Lemma 2.2 的假设，而结论确实可能失败：在 \(A_3\)（\(m_{s_1s_3}=2\)）中，\(w=s_1s_2s_3s_1=s_2s_1s_2s_3\) 长度为 4，同时有约化后缀 \(s_1\) 与 \(s_2s_3\)。
- Example 5.3 有秩 3 的有限抛物子群 \(A_3=W_{\{s_2,s_3,s_4\}}\)，而且它达到 \(N(W)=6\)。Lemma 2.3 的“秩 2 化”因此失效；Xi 在 Lemma 2.3 后的 Remark 也用 \(A_3\) 的例子说明该引理一般不成立。
- 可迁移的是策略：把每次抵消定位到一个有限球形块，并用局部禁止后缀阻断其余抵消。要用于 Example 5.3，需要为 \(A_3\) core 建立新的局部目录（library 笔记 `xi-2012-complete-graph.md`）。

## 在本问题中的作用

- 它是第一个非仿射无限族的最优界，并把“\(N(W)\) 是 bound”与最低双边胞腔联系起来。
- 由于证明给出的是 \(\deg f\le N(W)\)，可以经 \(T_{w_I}^2\) 论证直接推出完全图中的 [[sandwich-necessary|sandwich 可加性]]（主项目 `progress.md` 2026-10-15）。
- LeanProver 秩 4 尾部的文献覆盖统计中，无 2 边（完全图）的行由 Xi 与 Shi–Yang 覆盖（[[literature-coverage]]）。

## 出处

- Xi 2012（arXiv:1106.2424v1）§1.1，§1.4(a)，Lemmas 1.2–1.3，Theorem 1.5，Theorem 2.1，Lemmas 2.2–2.8（含 Lemma 2.3 后的 Remark），§2.9，Corollary 2.10，Props. 3.1、3.2、4.1。
- Chen–Hu v10 §1.1 已知情形第 (3) 条。
- library 笔记 `xi-2012-complete-graph.md`；项目报告 `historical-optimal-bounds.md`；主项目 `progress.md` 2026-10-15。
