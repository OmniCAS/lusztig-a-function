## 陈述

对 \(w\in W\)，它的（右）cone type 是
\[
\mathcal T(w)=\{u\in W:\ \ell(wu)=\ell(w)+\ell(u)\},
\]
即所有能接在 \(w\) 后面且不发生抵消的元素（见 [[cone-types]]）。先记两个总成立的事实：对球形 \(I\) 和 \(x\in W^I\)，

- (a) \({}^IW=\mathcal T(w_I)\)；
- (b) \(\mathcal T(xw_I)\subseteq\mathcal T(w_I)\)。

**定理（LeanProver）。** 设 \(I\) 球形且 \(\ell(w_I)=N(W)\)。下列三条等价：

1. （sandwich）对所有 \(x\in W^I\)、\(y\in{}^IW\)，\(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\)；
2. 对所有 \(x\in W^I\)，\(\mathcal T(xw_I)=\mathcal T(w_I)\)；
3. 在所有 cone type 的最短代表元中，右下降集恰为 \(I\) 的只有 \(w_I\) 一个。

报告里把 cone type 的最短代表元称为 gate，条件 3 叫 gate 唯一性。

### 证明

**(a)** 若 \(u\in{}^IW\)，由陪集分解 \(w_Iu\) 长度可加。反之，若某个 \(s\in I\) 使 \(su<u\)，则 \(w_Iu=(w_Is)(su)\) 的长度不超过 \(\ell(w_I)+\ell(u)-2\)。

**(b)** 设 \(u\in\mathcal T(xw_I)\)。因为 \(\ell(xw_I)=\ell(x)+\ell(w_I)\)，把 \(x,w_I,u\) 的约化字拼起来得到约化字；约化字的连续子字仍约化，所以 \(w_Iu\) 长度可加，\(u\in\mathcal T(w_I)\)。

**1 ⇔ 2。** 条件 1 说的是 \({}^IW\subseteq\mathcal T(xw_I)\)，即 \(\mathcal T(w_I)\subseteq\mathcal T(xw_I)\)；再结合 (b) 得到等号。

**2 ⇔ 3。** 分三步。

- cone type 决定右下降集：\(s\in D_R(g)\iff\ell(gs)<\ell(g)\iff s\notin\mathcal T(g)\)。所以同一 cone type 中的元素右下降集相同。
- 利用“达到 \(N(W)\)”，有 \(\{g:D_R(g)=I\}=\{xw_I:x\in W^I\}\)。一方面，\(D_R(xw_I)\supseteq I\)，而右下降集总是球形的；若 \(D_R(xw_I)=K\supsetneq I\)，则 \(\ell(w_K)>\ell(w_I)=N(W)\)，矛盾。另一方面，若 \(D_R(g)=I\)，写 \(g=g^Ig_I\)（\(g^I\in W^I\)，\(g_I\in W_I\)，长度可加），则 \(I\) 中每个元素都是 \(g_I\) 的右下降，所以 \(g_I=w_I\)。
- \(w_I\) 是右下降集为 \(I\) 的元素中最短的那个，因而是它自身 cone type 的最短代表。条件 2 等价于“右下降集为 \(I\) 的元素只有一个 cone type”，也就等价于“没有别的 cone type 的最短代表元以 \(I\) 为右下降集”，即条件 3。\(\square\)

## 直观理解

条件 2 说：读完 \(w_I\) 之后，还能不抵消地接上什么，与前面的 \(x\) 无关。最大的 \(w_I\) 像一道闸门，把左侧信息全部“吸收”了。

这个改写的价值在于有限性。原命题对 \(x\) 和 \(y\) 有两个无穷量词；而由 Brink–Howlett 定理，固定 \(W\) 只有有限多个 cone type，可以由 [[cone-type-automaton]] 最小化后逐个列出。于是对每个固定的 Coxeter 矩阵，sandwich 命题变成一个有限的自动机判定问题，覆盖所有词长。

## 例子

**无限二面体群**（\(m_{st}=\infty\)，\(N(W)=1\)，\(I=\{s\}\)）。cone type 只有三个：\(\mathcal T(e)=W\)；以 \(s\) 结尾的元素，其 cone type 是“不以 \(s\) 开头的元素”；以 \(t\) 结尾的类似。右下降集为 \(\{s\}\) 的 cone type 只有一个，最短代表是 \(s=w_I\)，所以 sandwich 成立。

**Chen–Hu Example 5.3。** 174 个 elementary-inversion 状态最小化后得到 100 个 cone type。右下降集为 \(\{1,2\}\)（\(I_2(6)\)）的 cone type 只有一个，最短代表是 \(s_1s_2s_1s_2s_1s_2\)；右下降集为 \(\{2,3,4\}\)（\(A_3\)）的也只有一个，最短代表是 \(s_2s_3s_2s_4s_2s_3\)。\(A_3\) 那边读完 \(w_I\) 后有 3 个不同的 elementary-inversion 状态，但它们在最小 DFA 中属于同一个 cone type。这正是条件 3 的有限证书，见 [[sandwich-language-certificate]]。

**限定不可省。** 在 [[sandwich-necessary]] 的 \(\widetilde C_2\) 例子中（\(\ell(w_I)=2<N(W)=4\)），\(y=s_2s_3s_2\) 属于 \(\mathcal T(w_I)\) 但不属于 \(\mathcal T(xw_I)\)。没有“达到 \(N(W)\)”，包含关系 (b) 可以是严格的。

## 在本问题中的作用

这是 LeanProver 全部计算的桥梁。Example 5.3 的全长度判定、秩 4 扫描所用的 cone-gate checker（[[rank4-frontier]]）、大标号尾部要证的“\(w_I\) 是右下降集为 \(I\) 的唯一最短 cone 代表”（[[large-label-tail]]、[[tail-obligations]]），都是条件 3 的具体实例。Lean 骨架中的 `SameConePreservesRightDescent` 形式化的就是证明里“cone type 决定右下降集”这一步。

## 常见误区

- 包含关系 (b) 总成立；定理真正的内容是等号。
- “达到 \(N(W)\)”在证明中用于得到 \(D_R(xw_I)=I\)。去掉它，条件 3 与 sandwich 不再等价。
- cone type 是一个元素集合，不同元素可以有相同的 cone type。“唯一代表”指的是最短代表元唯一，不是 cone type 里只有一个元素。
- 100 状态的最小 cone DFA 只适用于约化字语言的问题，不能代替 Hecke 删除证明所需的 174 状态自动机（见 [[example-5-3-certificate]]）。

## 出处

- 研究仓库报告 `reports/maximal-spherical-sandwich.md`，“一个等价的 cone-type 表述”一节
- 主项目 `memory.md`，“Current direction”一节
- 研究仓库报告 `reports/rank-four-finite-label-frontier-through-22.md`，“Method”一节
- 研究仓库 `certificates/example-5.3-sandwich-automaton.json`（100 个 cone type 与两个最大 core 的唯一代表）
- Brink–Howlett 1993（cone type 有限性）；Parkinson–Yau 2022（cone type 与 gate）
