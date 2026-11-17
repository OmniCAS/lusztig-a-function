## 陈述

**Theorem 1.3**（Chen–Hu v10）。对任意有限秩正权 Coxeter 群 \((W,S,L)\)，存在常数 \(N'_L(W)\)，使 \(N'_L(W)\) 是 \((W,S,L)\) 的一个 bound（[[boundedness-property]]）。即对所有 \(x,y,z\in W\)，

\[
v^{-N'_L(W)}f_{x,y,z}\in\mathbb{Z}[v^{-1}],\qquad\text{等价地}\quad \deg f_{x,y,z}\le N'_L(W).
\]

可取 \(N'_L(W)=N'(W)\cdot\max_{s\in S}L(s)\)（[[intersecting-invariant]]）。摘要中写明：特别地，Lusztig 的 a-函数有界。

这里"有限秩"指 \(|S|<\infty\)，群 \(W\) 本身可以无限；"正权"指 \(L(s)>0\)，并且长度可加时 \(L\) 可加。

## 直观理解

量词顺序是 \(\exists N\ \forall x,y,z\)。对固定的 \(x,y\)，\(\deg f_{x,y,z}\le L(y)\) 是平凡的；困难在于 \(x,y\) 跑遍无限群时，次数是否仍然一致有界。证明分三步：

1. **[[deletion-sequence]]：** \(T_xT_y=\sum_I\xi_IT_{z_I}\)，且 \(\deg\xi_I\le pL_m\)。问题化为：删除个数 \(p\) 一致有界。
2. **[[chen-hu-thm-1-4]]：** 每个允许的删除序列给出大小为 \(p\) 的相交集，所以 \(p\le N'(W)\)。
3. **[[chen-hu-thm-1-5]]：** \(N'(W)<R(|S|+2;m)<\infty\)（[[ramsey-gram]]）。

合起来：\(\deg f_{x,y,z}\le pL_m\le N'(W)L_m\)。第 2、3 步只依赖 \((W,S)\)，权函数只在第 1 步出现。

## 证据与范围

- **适用范围.** 论文证明的是全部有限秩正权 Coxeter 群，不需要对 Coxeter 图或型作任何限制。此前的最优界结果都针对特殊的类（有限、仿射、秩 3、完全图、无 3 边等）。
- **何时就是最优界.** 等参数下，有限型、仿射型、秩 3 双曲型都有 \(N'(W)=N(W)\)，此时定理给出的正是最优界（§5，[[chen-hu-special-cases]]）。不等参数时 \(N'_L(W)\) 一般大于 \(N_L(W)\)，例如 \(I_2(m)\)。
- **Example 5.3（等参数）.** Chen–Hu 的界至少是 7，而 \(N(W)=6\)。LeanProver 的有限状态证书证明，该例的真实最大次数不超过 \(N_L(W)\)（[[example-5-3-certificate]]）。
- **形式化.** 定理和它的证明已在 Lean 4（Mathlib）中形式化：Theorem 1.3 本身、展开式 (1.2)、Theorems 1.4 与 1.5、§2–§3 的引理、附录 A 和附录 B 的陈述都按论文的写法由 comparator 检查。a-函数有界这条推论也已形式化：按 Lusztig 的书做了 bar 对合、Kazhdan–Lusztig 基（Theorem 5.2）与 Lemma 13.5，结合最优界得到 \(a(z)\le N_L(W)\)（[条目](#/lean/item/a-function)）。没有形式化的是 §5.2–5.3。逐条对照见[形式化总览](#/lean)。
- **小例子.** \(A_2\) 中 \(f_{w_0,w_0,w_0}=\xi+\xi^3\)，次数 \(3=N'(A_2)=N(A_2)\)（等参数）。

## 在本问题中的作用

- **回答了存在性问题.** Lusztig 2020 Problem (b) 问是否存在某个 bound（[[lusztig-problem-existence]]），Theorem 1.3 给出肯定回答。在 [[bound-hierarchy]] 中，它达到层级 B。
- **推出 a-函数有界**（[[a-function-vs-degree]]），使 Lusztig 以有界性为前提的理论可以启动。论文 §1.1 说明：等参数时，在有界性假设下，P1–P15 已经验证（论文引 Lusztig 2003 §15 与 Lusztig 1987，证明用到 Elias–Williamson 证明的 KL 正性）；渐近环 \(J\) 的定义还需要 P1–P15（[[lusztig-p1-p15]]）。
- **没有证明 Conjecture 13.4**（[[lusztig-conjecture-13-4]]），因为 \(N'_L(W)\) 可以大于 \(N_L(W)\)。

## 常见误区

- **Theorem 1.3 不是 Conjecture 13.4.** 前者只说存在某个界，后者指定了界 \(N_L(W)\)。
- **不只是 a-函数有界.** 论文证明的是标准基结构常数 \(f_{x,y,z}\) 的一致次数界，a-函数有界是推论。
- **界依赖于 \(W\).** 不存在对所有 Coxeter 群一致的常数。

## 出处

- Chen–Hu v10 摘要、Theorem 1.3、§1.1（背景与后果）、§1.2（归约到 Theorems 1.4、1.5）、§5。
- Lusztig 2003 Conjecture 13.4；Lusztig 2020 Problem (b)（论文 Remark 1.2）。
- 项目报告 paper-overview.md、conjectures-and-next-questions.md §1–2。
