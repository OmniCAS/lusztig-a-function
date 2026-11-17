## 内容

这是一个**未验证的想法**：用 v10 附录 B 的根系语言，给 sandwich 反例找一个必要条件，用来快速筛掉不可能出反例的情形。

**推导**（等参数）。设 \(I\) 球形、\(\ell(w_I)=N(W)\)，\(x\in W^I\)、\(y\in{}^IW\)，且 sandwich 失败。

1. 由 [[sandwich-necessary]] 的证明，乘积 \(T_{xw_I}T_{w_Iy}\) 中某个 \(T_z\) 的系数 \(f_z\) 作为 \(\xi\) 多项式的次数 \(\ge N(W)+1\)。
2. 对右因子 \(y'=w_Iy\) 用 [[appendix-b-theorem]]：存在 [[two-spherical-set|2-spherical 集]] \(\mathcal Q_z\subseteq N(y')\cap N(z)\)，\(|\mathcal Q_z|=\deg f_z\ge N(W)+1\)。这里 \(N(w)=\{\alpha\in\Phi^+:w\alpha\in\Phi^-\}\) 是 [[inversion-set]]，\(\deg\) 把每个 \(\xi_s\) 记作一次。
3. 由 Lemma B.3，同一个 \(N(y')\) 中任意两根满足 \(B(\alpha,\beta)>-1\)；由 Lemma B.2(2)，\(B(\alpha,\beta)\ge1\) 当且仅当二者在 [[dominance-order]] 下可比。所以 \(N(y')\) 的子集是 2-spherical（两两 \(|B|<1\)），当且仅当它是 dominance 反链（见 [[inversion-set-inner-products]]）。

**筛选条件。** sandwich 失败蕴含
\[
\exists\, z\in W:\quad N(w_Iy)\cap N(z)\ \text{含大小}\ \ge N(W)+1\ \text{的 dominance 反链}.
\]
反过来，如果能证明对所有 \(y\in{}^IW\)、\(z\in W\)，\(N(w_Iy)\cap N(z)\) 中的反链都不超过 \(N(W)\)，那么这个 \(I\) 的 sandwich 命题成立。

需要说明：推导本身只是把已证结果串起来；但这个条件能否当作实际的筛选工具、怎样把“对所有 \(y,z\)”化成有限检查，都还没有研究，也没有任何计算。

## 直观理解

Theorem B.1 说，每一次删除都在 \(N(y)\cap N(z)\) 里留下一个“足迹”根，而且这些足迹两两只生成有限二面体群；放在同一个反演集里看，就是两两 dominance 不可比。注意 \(N(w_Iy)\supseteq y^{-1}\Phi_I^+\)，而有限群 \(W_I\) 的正根两两 \(|B|<1\)，所以这里本来就有一条大小 \(N(W)\) 的反链，对应 \(T_{w_I}^2\) 的满额首项。筛选问的是：反演集的 dominance 结构里，有没有空间再放下一个不可比的根。

## 例子

**无限二面体群**（\(m_{st}=\infty\)，\(N(W)=1\)）。任意两个不同反射生成无限二面体群，所以任意两个不同正根都有 \(|B|\ge1\)（[[dihedral-criterion]]）。例如 \(N(st)=\{\alpha_t,\ \alpha_s+2\alpha_t\}\)，\(B(\alpha_t,\alpha_s+2\alpha_t)=-1+2=1\)，二者可比。于是任何反链大小都是 1，筛选条件永远不满足；由 Theorem B.1 直接得到 \(\deg f\le1=N(W)\)。

**Example 5.3**（\(N(W)=6\)）。Chen–Hu 的根集 \(\{\alpha_1,\beta_1,\dots,\beta_6\}\) 是大小 7 的 2-spherical 集（对应 \(N'(W)\ge7\)，见 [[example-5-3]]）。所以“大小 \(N(W)+1\) 的 2-spherical 集是否存在”这种整体计数不能排除反例；起作用的只能是“落在同一个 \(N(w_Iy)\cap N(z)\) 中”这一约束。本页补充一点：这个 7 元集含全部四个单根，而 \(\alpha_s\in N(w)\iff s\in D_R(w)\)，右下降集总是球形的，所以它不在任何单个反演集里，本身不是筛选见证。Example 5.3 中是否有某个 \(N(w_Iy)\cap N(z)\) 含大小 7 的反链，未检查。即使有，也不构成反例，因为 [[example-5-3-certificate]] 已证明那里没有 7 次系数；Theorem B.1 只给出“次数 \(\le\) 反链大小”这一个方向。

## 在本问题中的作用

设想的用途是给 [[literature-coverage]] 中剩下的 1,940 个混合行，或秩 5 搜索，提供一个根层面的快速必要条件。它也把审稿人给出的附录 B 与 LeanProver cone 自动机所用的 Brink–Howlett / dominance 语言接了起来：两者用的是同一套 elementary root 与 dominance 工具。

## 常见误区

- 这只是必要条件：找到大反链不等于找到反例，找不到才有用。
- “2-spherical \(\iff\) 反链”只在同一个反演集内成立，要用到那里的 \(B>-1\)。一般根集中，不可比的两根也可能有 \(B\le-1\)。
- Theorem B.1 的次数把每个 \(\xi_s\) 记作一次；等参数时它与 \(v\)-次数一致，加权时不一致。

## 出处

- Chen–Hu v10 Theorem B.1，Lemma B.2（(1)(2) 引自 Fu 2012 Lemma 3.2(ii)(v)，(3) 引自 Björner–Brenti 2005 Lemma 4.7.4），Lemma B.3，Example 5.3
- 研究仓库报告 `reports/maximal-spherical-sandwich.md`（必要性证明中“\(N(W)+1\) 次项”的来源）
- LeanProver 2026-10-15 讨论（读 v10 附录 B 时提出，尚未写入任何报告）
