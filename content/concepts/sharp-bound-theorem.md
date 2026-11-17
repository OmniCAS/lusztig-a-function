## 陈述

设 \((W,S,L)\) 是有限秩正权 Coxeter 群，\(T_xT_y=\sum_zf_{x,y,z}T_z\)。则

\[
\max_{x,y,z\in W}\deg_vf_{x,y,z}=N_L(W)=\max\{L(w_I)\mid I\subseteq S,\ W_I\ \text{有限}\}.
\]

即 \(N_L(W)\) 是界，而且是最小的界：Lusztig 的 Conjecture 13.4（Chen–Hu 论文里的 Conjecture 1.1，见 [[lusztig-conjecture-13-4]]）成立。由 Lusztig 2003 Lemma 13.5 及其反方向（本站在 Lean 中一并认证），同一个数也是 Kazhdan–Lusztig 基结构常数的最大次数，所以 [[a-function|\(a\)-函数]]满足 \(a(z)\le N_L(W)\)，且对某个 \(z\) 取到等号。

**现状。** 定理在 Lean 里证明并通过 comparator 认证（[Lean 条目](#/lean/item/sharp-bound)）。证明沿用 Qiyue Tang 的预印本 *Lusztig's sharp bound for Hecke algebras*（hexagon:2611.00210，未经同行评审），其中通向 Proposition 5.5 的一段换成了本站形式化时找到的直接归纳（[[boundary-simple-roots]]）。照着 Tang 做的部分没有发现错误。被换掉的那一段，现在所有陈述都已认证：Proposition 4.6、5.1 与 Theorem 5.4 由这个归纳证明，Lemma 4.5、5.2 和 Lemma 5.3 的存在性部分单独证明（Lean 确认的是陈述）。论文自己的证明里，只有 Lemma 4.5 和 Lemma 5.3 存在性部分的证明被形式化；Lemma 5.3 中“最大公共后缀”的部分没有形式化。结论由形式化验证，而不是由已发表的文献确立。

## 直观理解

两个方向的来源完全不同。下界是一个具体的计算：\(T_{w_I}T_{w_I}\) 的 \(T_{w_I}\) 系数次数恰是 \(L(w_I)\)（[[nlw-lower-bound]]）。上界是一个极值论证：取一个达到最大次数的闭系数和最短的 \(y\)，极小性把 \(y\) 逼成 \(u\,w_J\) 的形状，再把问题压缩到有限的 \(W_J\) 里，在那里最大次数不可能超过 \(L(w_J)\)。

## 例子

- **有限群**：\(N_L(W)=L(w_0)\)，在 \(T_{w_0}T_{w_0}\) 处取到（Lusztig 2003 Lemma 13.3；\(A_2\) 中 \(f_{w_0,w_0,w_0}=\xi^3+\xi\)）。
- **\(\widetilde A_1\)，\(L(s)=1,\ L(t)=2\)**：\(N_L(W)=L(t)=2\)，在 \(T_tT_t\) 处取到（[案例](#/case/affine-a1-unequal)）。
- **Chen–Hu 的 Example 5.3**：\(N'(W)\ge7>6=N(W)\)，Chen–Hu 的界在那里不是最优的，而最大次数恰是 \(N(W)=6\)（[[example-5-3]]）。

## 在本问题中的作用

这是[[bound-hierarchy|三个层级]]里最高的一层，也是这个网站围绕的问题的答案。证明分五件事、十步，见[最优界的证明](#/sharp-guide)：

1. 闭系数与最短的 \(y\)（[[degree-no-cancellation]]、[[closed-coefficient]]）；
2. 路径与锥（[[fold-paths]]、[[cone-boundary]]、[[maximal-path-cone]]）；
3. 边界根都是折叠根（[[boundary-fold-roots]]）；
4. 边界根都是单根，\(y=u\,w_J\)（[[boundary-simple-roots]]、[[tang-prop-5-5|Proposition 5.5]]）；
5. 抛物压缩（[[parabolic-compression]]）与下界。

证明只用 Chen–Hu 的 Theorem 1.3（[[chen-hu-main-theorem]]）来保证最大次数存在；两篇合起来才是完整的证明。

comparator 认证的四条命题：`conjecture_1_1`、`sharp_bound`、`sharp_bound_attained`、`sharp_bound_isLeast`。\(a\)-函数的推论另有一组认证命题（[Lean 条目](#/lean/item/a-function)）。

## 常见误区

- “Tang 证明了猜想”与“本站验证了猜想”要分开说：预印本未经审稿，本站的验证是形式化验证，并且换掉了其中一段。
- 定理说的是标准基的结构常数；\(a\)-函数的结论还要经过 Lusztig 2003 Lemma 13.5（上界）及其反方向（取到等号）。
- \(N_L(W)\)（最优界）与 \(N'_L(W)\)（Chen–Hu 的界）是不同的量。

## 出处

- Tang 2026 Theorem 1.1、§1.4。
- 猜想：Lusztig 2003 §13.4；存在性：Chen–Hu v10 Theorem 1.3。
- Lean：`LusztigBound/Sharp/Main.lean`，可信陈述在 `Challenge/Sharp.lean`。
