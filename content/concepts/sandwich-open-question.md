## 陈述

**问题（已解决，见下）。** 设 \((W,S)\) 是有限秩 Coxeter 系统，\(\ell\) 为长度函数，
\[
N(W)=\max\{\ell(w_I):\ I\subseteq S,\ W_I\text{ 有限}\}.
\]
对每个满足 \(\ell(w_I)=N(W)\) 的 \(I\subseteq S\)，以及
\[
x\in W^I=\{x\in W:\ell(xw_I)=\ell(x)+\ell(w_I)\},\qquad y\in{}^IW=\{y\in W:\ell(w_Iy)=\ell(w_I)+\ell(y)\},
\]
是否总有
\[
\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\ ?
\]
这里 \(W^I\)、\({}^IW\) 就是最短陪集代表（等价性见 [[sandwich-necessary]]）。这个长度可加性叫**最大球形 sandwich 命题**。

**现状（2026-11）。** 答案是肯定的。Conjecture 13.4 已被证明（[[lusztig-conjecture-13-4]]：Tang 的预印本，本站 Lean 形式化验证），而 [[sandwich-necessary]] 说明 \(N(W)\) 是界时最大球形 sandwich 总是长度可加的，所以对一切有限秩 Coxeter 群都成立。同样的论证对任意正权 \(L\) 与满足 \(L(w_I)=N_L(W)\) 的 \(I\) 也成立（见 [[sandwich-necessary]] 的“一般的权”一节）；这个一般形式，对任意秩，已在 Lean 里认证（[形式化条目](#/lean/item/ext-sandwich)）。本页其余部分写于此之前，记录的是当时寻找反例与证明的工作。

[[sandwich-necessary]] 证明了：等参数的 [[lusztig-conjecture-13-4]] 推出 sandwich 命题。因此：

- 一个反例 \((W,I,x,y)\) 会给出 \(T_{xw_I}T_{w_Iy}\) 中某个 \(T_z\)，其系数次数 \(\ge N(W)+1\)，从而直接否定 Conjecture 13.4，并且可以独立复核。
- 反过来，sandwich 命题普遍成立也推不出 Conjecture 13.4（必要不充分）。

## 证据与范围

**已知成立的类。** 凡是等参数 Conjecture 13.4 已被证明的类，sandwich 命题自动成立：

- 有限 Coxeter 群（[[finite-type-known]]）。此时 \(I=S\)、\(W^S={}^SW=\{e\}\)，命题是平凡的。
- 仿射 Weyl 群（[[lusztig-1985-affine]]）。这里的结论与 Shi 对 [[lowest-two-sided-cell]] 的描述同形。
- 秩 3（[[zhou-2013-rank-three]]）。
- 完全图，即任意两生成元 \(m_{st}\ge3\)（[[xi-2012-complete-graph]]；任意正权见 [[shi-yang-2016-weighted-complete]]）。
- Coxeter 矩阵不含标号 3（[[li-shi-2019-no-three]]）。

**Example 5.3。** Chen–Hu 给出的 \(N'(W)>N(W)\) 秩 4 例子（[[example-5-3]]）有两个达到 \(N(W)=6\) 的 core，\(I_2(6)\) 与 \(A_3\)。两者的 sandwich 都已由正则语言证书在全部长度上验证（[[sandwich-language-certificate]]）；整个例子也不是猜想的反例（[[example-5-3-certificate]]）。

**秩 4 计算。** 有限标号 \(\le 23\) 的 6,270,858 个连通秩 4 类（允许 \(\infty\)）已全部判定，0 个反例（[[rank4-frontier]]）。所以秩 4 若有反例，其最大有限标号至少为 24。

**极小反例的形状。** 由 [[parabolic-heredity]]，秩最小的反例满足：\(I\cup\operatorname{supp}(x)\cup\operatorname{supp}(y)=S\)，Coxeter 图连通，秩 \(\ge4\)，并且 Coxeter 矩阵同时含标号 2 与标号 3（混合图）。[[literature-coverage]] 统计的剩余缺口正是这些混合情形。

**限定不能放宽。** 只要求 \(I\) 按包含关系极大是不够的。仿射 \(\widetilde C_2\) 中 \(I=\{1,3\}\) 是极大球形子集，但 \(\ell(w_I)=2<N(W)=4\)；取 \(x=s_2s_1s_2\)、\(y=s_2s_3s_2\) 时长度不可加（[[sandwich-necessary]]）。寻找反例时，\(I\) 必须真正达到 \(N(W)\)。

写作时（2026-10）既没有已知反例，也没有一般证明；一般证明后来由 Conjecture 13.4 的证明得到，见上面的现状。

## 直观理解

\(T_{w_I}^2\) 的首项 \(\xi^{N}T_{w_I}\) 已经用完全部次数预算 \(N(W)\)。把 \(w_I\) 夹在两侧都与它长度可加的 \(x\)、\(y\) 之间，如果整体仍会缩短，就多出一次删除，次数超出预算。问题问的是：最长的球形块是否总像一堵墙，长度的抵消无法从一侧穿到另一侧。

用 cone type 的语言（[[sandwich-cone-type]]），问题等价于：对所有 \(x\in W^I\)，是否都有 \(\mathcal T(xw_I)=\mathcal T(w_I)\)，即在 \(w_I\) 左边接上任何长度可加的前缀，都不会缩小右侧能接的集合。

## 在本问题中的作用

- 它是 LeanProver 研究线的中心问题。它把关于全部 Hecke 乘积的 Conjecture 13.4 化成一个只涉及长度的条件，可以对单个 Coxeter 矩阵用有限自动机判定（[[cone-type-automaton]]）。
- 秩 4 的剩余工作（[[large-label-tail]]、[[tail-obligations]]）就是对最大有限标号 \(\ge24\) 的无限族给出对标号一致的证明，或者找到反例。

## 常见误区

- 它不等价于 Conjecture 13.4。即使它普遍成立，猜想仍可能因为删除在几个较小的球形块之间累积而失败。
- LeanProver 证明的是蕴含关系（猜想 \(\Rightarrow\) sandwich），不是 sandwich 本身。
- 0 反例的计算证据集中在秩 4、有限标号 \(\le23\)，不能外推到一般秩。

## 出处

- 研究仓库报告 `reports/maximal-spherical-sandwich.md`（命题、必要性证明、\(\widetilde C_2\) 边界例）。
- 研究仓库报告 `reports/rank-four-finite-label-frontier-through-22.md`；标号 23 层见主项目 `progress.md` 的 label 23 补记。
- 研究仓库报告 `reports/example-5.3-finite-state-proof.md`、`reports/large-label-tail-literature-coverage-all-outside-v2.md`。
- 已证类：Lusztig 1985 §7，Zhou 2013，Xi 2012，Shi–Yang 2016，Li–Shi 2019（见各概念页）。
