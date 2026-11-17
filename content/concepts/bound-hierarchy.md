## 定义

固定有限秩正权 Coxeter 系统 \((W,S,L)\)。项目报告 `lusztig-strong-conjecture.md` §2 区分三个命题：

- **层级 A**（\(a\)-函数有界）：\(\exists N\ \forall z\in W,\ a(z)\le N\)。不预设有界时，把 \(a(z)\) 理解为 \(\sup_{x,y}\deg h_{x,y,z}\in\mathbb N\cup\{\infty\}\)，如 Lusztig 1985 §2.1。
- **层级 B**（标准基有某个统一界）：\(\exists N\ \forall x,y,z,\ \deg f_{x,y,z}\le N\)，即 \((W,S,L)\) [[boundedness-property|有界]]。
- **层级 C**（指定的界）：\(\forall x,y,z,\ \deg f_{x,y,z}\le N_L(W)\)，即 [[lusztig-conjecture-13-4]]。

用一个数概括：令 \(b(W):=\max_{x,y,z}\deg f_{x,y,z}\)（最小 bound）。已知

\[
N_L(W)\ \le\ b(W)\ \le\ N'_L(W)=N'(W)\cdot L_m ,
\]

左边是[[nlw-lower-bound]]，右边是 [[chen-hu-main-theorem|Chen–Hu Theorem 1.3]]。层级 C 就是 \(b(W)=N_L(W)\)。

## 直观理解

真正的分界线在“存在某个界”与“界就是 \(N_L(W)\)”之间。

- **A 与 B 等价，且常数相同**（[[a-function-vs-degree]]）：Lusztig 2003 Lemma 13.5 给出 B ⇒ A；用同一组基变换可得 A ⇒ B（Xi 2012 §1.4(a)、Zhou 2013 §1.2 在等参数下陈述，Shi–Yang 2016 在加权下使用）。两者仍值得分开写：A 是 KL 基的语言，是历史上的提法（Xi 1994 Question 1.13(iv)）；B 是标准基的语言，可以直接用删除展开处理，Chen–Hu 证明的就是 B。
- **C 比 B 更强**：它除存在性外还给出显式且最优的界。是否所有系统都满足 C 尚不知道。C 也有 \(a\)-函数版本：\(\max_z a(z)=N_L(W)\)。

| 层级 | 陈述 | 当前状态 |
|---|---|---|
| A | \(a\) 一致有界 | 已证（由 B 推出） |
| B | 存在 bound | 已证：Chen–Hu Theorem 1.3，bound 为 \(N'_L(W)\) |
| C | \(N_L(W)\) 是 bound | 已证明（Tang 的预印本，本站 Lean 形式化验证）；见 [[sharp-bound-theorem|最优界定理]] |

## 例子

- **\(B_2\)，\(L(s)=1\)，\(L(t)=2\)。** 有限群满足 C：\(b(W)=N_L(W)=6\)，而 \(N'_L(W)=4\cdot 2=8\)（\(N'(W)=4\)，Chen–Hu §5.1）。即使在有限型，Chen–Hu 的显式界也可能不是最优的。
- **无限二面体。** \(N_L(W)=b(W)=\max(L_1,L_2)\)（Lusztig 2003 §13.4）。
- **Example 5.3，等参数。** \(N(W)=6\)，\(N'(W)\ge 7\)（Chen–Hu）。LeanProver 证书给出 \(b(W)=6\)，C 成立；这是 LeanProver 的计算机辅助证明，不是文献结果（[[example-5-3-certificate]]）。

## 在本问题中的作用

- 准确说明 Chen–Hu 做到了什么：B（从而 A）对全部有限秩系统成立；C 当时一般仍开放，后来由 Tang 的预印本证明，并由本站的 Lean 形式化验证（[[lusztig-conjecture-13-4]]）。
- 从 B 到 C 有两处损失（`lusztig-strong-conjecture.md` §8）：把可实现的删除序列放宽成全部[[intersecting-set|相交集]]（\(N'(W)\) 可以大于 \(N(W)\)，见 [[example-5-3]]）；把真实权重和 \(\sum_jL(s_{i_j})\) 放宽成 \(p\cdot L_m\)。后续方向见 [[open-directions]]。

## 常见误区

- **\(N'_L(W)\) 与 \(N_L(W)\) 不能混写。** 前者是 Chen–Hu 证明的 bound（层级 B），由相交集最大大小乘最大权得到；后者是 Conjecture 13.4 的候选界（层级 C），由有限抛物子群得到。
- 不要把 A 读成比 B 更弱的命题：二者等价。
- Chen–Hu 并没有在任何情形证明 C 的新实例；特殊情形中的 \(N'(W)=N(W)\)（§5）是在用自己的方法重新得到已知结果。

## 出处

- 项目报告 `lusztig-strong-conjecture.md` §2、§8、§12；`conjectures-and-next-questions.md` §1–§2。
- Lusztig 2003（arXiv v2）Lemma 13.5，Conjecture 13.4，§13.4。
- Xi 2012 §1.4(a)；Zhou 2013 §1.2；Shi–Yang 2016 式 (3.2.1)。
- Chen–Hu v10 Theorem 1.3，Conjecture 1.1，§5.1，Example 5.3。
