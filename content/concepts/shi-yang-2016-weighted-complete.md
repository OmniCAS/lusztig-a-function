## 陈述

**Shi–Yang 2016, *The boundedness of the weighted Coxeter group with complete graph*, Proc. Amer. Math. Soc. 144, 4573–4581, Theorem 3.2。**

- **假设 (\(*\))**：Coxeter 图完全（\(s\ne t\Rightarrow m_{st}\ge 3\) 或 \(\infty\)），\(L\) 为任意正权函数，且
\[
b'(W):=\max\{L(u),\ L(w_{s,t})\ :\ u,s,t\in S,\ |W_{s,t}|<\infty\}<\infty .
\]
\(S\) 不必有限。
- **结论**：\((W,S,L)\) 有界，并且 \(a(W)=b'(W)\)，其中 \(a(W):=\max\deg h_{x,y,z}\)。
- 由 (3.2.1) \(a(W)=b(W):=\max\deg f_{x,y,z}\)（引 Shi–Yang 2015 Lemma 2.1），定理等价于 \(b(W)=b'(W)\)。完全图中有限抛物子群秩至多 2，所以 \(b'(W)=N_L(W)\)：这正是 [[lusztig-conjecture-13-4]] 在该类上的精确形式。下界 \(b'(W)\le b(W)\) 是 Lemma 3.6，即 \(T_{w_I}^2\) 论证。

这把 [[xi-2012-complete-graph|Xi 2012]] 的等参数结果推广到任意正权。

## 直观理解

1. **路径展开**（Lemma 3.4，式 (3.5.1)）：固定 \(x=s_r\cdots s_1\) 的约化字，从 \(s_1\) 开始依次左乘到 \(y\) 上；遇到降长（\(s_i\in L(y_{i-1})\)）时可以停留并得因子 \(\xi_{s_i}\)。\(f_{x,y,z}=\sum_\zeta f_\zeta\)，各项是 \(\xi_s\) 的非负整系数单项式，不会相消，所以 \(\deg f_{x,y,z}=\max_\zeta\deg f_\zeta\)。
2. **bc-表达式**：§1–2 用 Shi 2015（完全图的约化表达式）的 braid-connected 表达式描述“接近完整 braid 关系的相邻因子如何相连”。Lemma 2.2 给出：若 \(z=x\cdot w_I\cdot y\)（\(|I|=2\)），则 \(L(z)=L(x\cdot w_I)\)，\(R(z)=R(w_I\cdot y)\)。
3. **Lemma 2.5（二面体 sandwich 失败的完全分类）**：设 \(z\in W_I\)，\(I=\{s,t\}\)，\(2<m_{st}<\infty\)，\(\ell(z)\ge 2\)，\(R(x'),L(y')\subseteq S\setminus I\)。则 \(\ell(x'zy')<\ell(x')+\ell(z)+\ell(y')\) 当且仅当 \(z=st\)（或 \(ts\)），并且 \(x'\)、\(y'\) 分别以涉及第三个生成元 \(t'\) 的特定交错段结尾、开头，其中 \(m_{st'},m_{tt'}<\infty\)。此时长度恰好损失 2。
4. **极小路径论证**（§3.10）：在达到最大次数的路径中取 \(\ell(x)\) 最小的一条。可证第一步就是停留，于是可约化到 \(x=x'\cdot x_1\)、\(y=y_1\cdot y'\)，\(x_1,y_1\in W_I\) 为二面体元；由于二面体部分必须达到其最高可能次数 \(L(z_1)\)，可以取 \(x_1=y_1=w_I\)。若不属于 Lemma 2.5 的例外情形，则 \(\deg=L(z_1)\le L(w_I)\)；若属于，则 \(\deg=L(st)+L(t')\le\max\{L(w_{s,t}),L(w_{s,t'}),L(w_{t,t'})\}\)，这一步用到三对标号都 \(\ge 3\)。

关键在于预算是真实权重之和 \(\sum L(s)\)，不是“停留次数 \(\times L_m\)”。

## 证据与范围

### 适用范围

完全图、任意正权、\(b'(W)<\infty\)。§3.11 进一步给出达到最大次数时 \(x,y,z\) 的形状。

### 为什么不能直接推广到 Example 5.3

- 整个证明依赖“没有交换边”：bc-表达式理论针对完全图，Lemma 2.5 的分类与 §3.10 最后的不等式都用到所有相关标号 \(\ge 3\)。Example 5.3 有 \(m_{13}=m_{14}=m_{34}=2\)，交换可以让 braid 因子相互穿越、重新排列。
- Example 5.3 的最大球形块之一是秩 3 的 \(A_3\)，不是二面体，超出“充入一个二面体 \(w_I\)”的预算框架。
- 可迁移的是框架：极小最高次路径、把停留权重充入一个球形最长元、用 \(L(w_I)\) 做加权预算。需要新增的是处理 \(A_3\) core 与交换字母的状态变量和局部引理（library 笔记）。

## 在本问题中的作用

- 它是完全图类上加权最优界的来源，与 Xi 2012 一起覆盖 LeanProver 秩 4 尾部统计中“无 2 边”的行（[[literature-coverage]]）。
- 它的路径展开保留了停留的次序，比 Chen–Hu 的“无序相交墙”更精细。LeanProver 有限状态证书的思路与之一致（[[example-5-3-certificate]]）。

## 出处

- Shi–Yang 2016 摘要，§1.1–1.5，Lemmas 2.2–2.5，Theorem 3.2，式 (3.2.1)，Lemma 3.4，式 (3.5.1)–(3.5.3)，Lemmas 3.6–3.9，§3.10–3.11。
- Chen–Hu v10 §1.1 已知情形第 (6) 条。
- library 笔记 `shi-yang-2016-weighted-complete.md`；项目报告 `historical-optimal-bounds.md`。
