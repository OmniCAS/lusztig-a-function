## 陈述

**Lusztig 2003 Conjecture 13.4.** 一般情形下 \((W,L)\) 有 bound \(N=\max_I L(w_0^I)\)，其中 \(I\) 取遍使 \(W_I\) 有限的子集，\(w_0^I\) 为 \(W_I\) 的最长元。

**现状（2026-11）。** 这个猜想已被证明。Qiyue Tang 的预印本 *Lusztig's sharp bound for Hecke algebras*（hexagon:2611.00210，未经同行评审）给出证明；本站的 Lean 形式化沿用这个证明（其中通向 Proposition 5.5 的一段论证换成了直接的归纳；那一段里 Proposition 4.6、5.1 与 Theorem 5.4 的陈述也由这个归纳证明并认证，Tang 对它们的证明没有形式化），完整地验证了它，并通过 comparator 认证：\(N_L(W)\) 是界，而且是最小的界（见[形式化条目](#/lean/item/sharp-bound)）。它用到 Chen–Hu 的 Theorem 1.3。结论由形式化验证，而不是由已发表的文献确立；证明怎样展开见[最优界的证明](#/sharp-guide)导读与 [[sharp-bound-theorem|最优界定理]]。本页其余部分写于证明出现之前。

**Chen–Hu v10 Conjecture 1.1**（同一猜想，限定有限秩）：对任意有限秩正权 Coxeter 群 \((W,S,L)\)，[[nlw-candidate|\(N_L(W)\)]] 是一个 bound，即

\[
v^{-N_L(W)}f_{x,y,z}\in\mathbb Z[v^{-1}]\qquad\text{对所有 }x,y,z\in W .
\]

等价表述：

1. \(\deg f_{x,y,z}\le N_L(W)\) 对所有 \(x,y,z\)；
2. 最小 bound 等于 \(N_L(W)\)（因 \(N_L(W)\) 总是下界，见[[nlw-lower-bound]]）；
3. \(\max_z a(z)=N_L(W)\)（见[[a-function-vs-degree]]）。等参数时这就是 Xi 1994 Question 1.13(iv)，Chen–Hu 说两者在 \(L=\ell\) 时等价；
4. 删除形式：在[[deletion-expansion]]中，每个满足降长条件的删除位置集合 \(\{i_1<\cdots<i_p\}\) 都有 \(\sum_jL(s_{i_j})\le N_L(W)\)。这里用到首项系数为 \(+1\)、不会相消（项目报告 `lusztig-strong-conjecture.md` §6）。

## 直观理解

量词为 \(\forall(W,S,L)\ \forall x,y,z\)，而界只读取有限个有限抛物子群。猜想说的是“局部控制全局”：无限群中任意长的乘积，其停留总权重都不超过最大有限块的 \(L(w_I)\)。困难在于 \(x,y\) 可以远离任何固定的有限块，而某一位置能否停留又取决于此前的选择。

## 证据与范围

按 Chen–Hu v10 §1.1 的综述，猜想在下列情形已证明（“已证”指 \(N_L(W)\) 这个具体界）：

- \(W\) 有限，任意正权（Lusztig 2003 Lemma 13.3，见[[finite-type-known]]）；
- 仿射 Weyl 群：\(L=\ell\) 由 Lusztig 1985 证明，Lusztig 在 Conjecture 13.4 下方指出同一证明适用于加权情形（[[lusztig-1985-affine]]）；
- right-angled（\(m_{st}\in\{2,\infty\}\)），\(L=\ell\)：Belolipetsky；
- 完全图，\(L=\ell\)：Xi 2012（[[xi-2012-complete-graph]]）；加权：Shi–Yang 2016（[[shi-yang-2016-weighted-complete]]）；
- 秩 3，\(L=\ell\)：Zhou 2013（[[zhou-2013-rank-three]]）；加权：Gao 2022；
- 加权 universal Coxeter 群（\(m_{st}=\infty\)）：Shi–Yang 2015；
- 加权、无标号 3：Li–Shi 2019（[[li-shi-2019-no-three]]）。

另外，Chen–Hu §5 用自己的方法在等参数有限型、仿射型、秩 3 中得到 \(N'(W)=N(W)\)（部分细节省略），Remark 5.2 称对任意权也可行（细节省略）。Example 5.3 中他们的方法给不出最优界；LeanProver 的有限状态证书证明该例对全部正权满足猜想（[[example-5-3-certificate]]，LeanProver 证书，非文献结果）。一般情形开放。

## 在本问题中的作用

这是全站的目标问题之一。Chen–Hu 证明了“存在某个 bound”（[[lusztig-problem-existence]]），没有证明这个具体的界。二者的差距见[[bound-hierarchy]]。LeanProver 从必要条件（[[sandwich-necessary]]）和秩 4 计算两方面逼近它。

## 常见误区

- Example 5.3 **不是**反例。\(N'(W)>N(W)\) 只说明 Chen–Hu 的几何上界大于猜想界；要推翻猜想，需要具体的 \(x,y,z\) 使 \(\deg f_{x,y,z}>N_L(W)\)。
- Conjecture 13.4 比 Lusztig 2020 Problem (b) 强：后者不指定界。
- Lusztig 2003 原文写作“in the general case”，没有写出有限秩限定；\(S\) 无限时最大值可能不存在。Chen–Hu 加上了有限秩；Shi–Yang 2016、Li–Shi 2019 允许 \(S\) 无限，但假设候选界有限。

## 出处

- Lusztig 2003（arXiv v2）Conjecture 13.4 及其下方说明，Lemma 13.3。
- Chen–Hu v10 Conjecture 1.1，Remark 1.2，§1.1 已知情形列表，§5，Remark 5.2，Example 5.3。
- Xi 1994 Question 1.13(iv)（经 Chen–Hu 转引）。
- 项目报告 `lusztig-strong-conjecture.md` §1–§9，`conjectures-and-next-questions.md` §2–§4，`example-5.3-finite-state-proof.md`。
