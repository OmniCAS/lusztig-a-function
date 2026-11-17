## 陈述

记 \(\xi_s:=v^{L(s)}-v^{-L(s)}\)（\(s\in S\)）。对 \(x,y\in W\)，Chen–Hu v10 附录 B 写（式 (B.1)）

\[
T_xT_y=\sum_{z\in W}f_zT_z ,
\]

其中 \(f_z\) 是变量 \(\{\xi_s:s\in S\}\) 的多项式。把每个 \(\xi_s\) 记作一次，\(\deg f_z\) 指 \(f_z\) 作为 \(\xi_s\) 的多项式的次数。按 (1.2)，\(f_z=\sum_{z_I=z}\prod_n\xi_{s_{i_n}}\) 是非负整系数多项式，所以 \(\deg f_z\) 就是满足 \(z_I=z\) 的允许删除序列的最大长度 \(p\)，不会因相消而下降。反演集记为 \(N(w)=\{\alpha\in\Phi^+:w\alpha\in\Phi^-\}\)。

**Theorem B.1.** 若 \(f_zT_z\) 是 (B.1) 中的一项，则存在 [[two-spherical-set|2-spherical 集]] \(\mathcal{Q}_z\subseteq N(y)\cap N(z)\)，使 \(|\mathcal{Q}_z|=\deg f_z\)。

论文称之为 Theorem 1.4 的改写。附录 B 开头注明：内容基于另一位匿名审稿人的意见，证明"mostly given by the referee"。

### 证明思路（对 \(\ell(y)\) 归纳）

**起点.** \(y=e\) 时取 \(\mathcal{Q}_z=\varnothing\)；\(y=s\) 时取 \(\mathcal{Q}_z=\varnothing\) 或 \(\{\alpha_s\}\)。

**归纳步.** 设结论对 \(y\) 成立，\(s\in S\) 且 \(ys>y\)（从而 \(\alpha_s\notin N(y)\)）。则

\[
T_xT_{ys}=\sum_zf_zT_{zs}+\sum_{z:\ zs<z}\xi_sf_zT_z .
\]

由于系数非负，合并同类项后的次数等于各项次数的最大值，所以可以逐项处理（这一点论文没有明写）。

**(I) 项 \(f_zT_{zs}\).** 取 \(\mathcal{Q}'=s\mathcal{Q}_z\)。论文把细节留给读者，验证如下：对 \(\alpha\in\mathcal{Q}_z\subseteq N(y)\)，因 \(\alpha_s\notin N(y)\)，有 \(\alpha\neq\alpha_s\)，所以 \(s\alpha\in\Phi^+\)；又 \(ys(s\alpha)=y\alpha\in\Phi^-\)，\(zs(s\alpha)=z\alpha\in\Phi^-\)；而 \(s\) 保持 \(B\)。

**(II) 项 \(\xi_sf_zT_z\)（\(zs<z\)）.** 需要 \(\mathcal{Q}'\) 满足：(i) 2-spherical；(ii) \(|\mathcal{Q}'|=|\mathcal{Q}_z|+1\)；(iii) \(\mathcal{Q}'\subseteq N(ys)\cap N(z)\)。构造与 Theorem 3.1 平行：把 \(\mathcal{Q}_z\) 分成 \(\mathcal{A}\sqcup\mathcal{B}\)，令（式 (B.2)）

\[
\mathcal{Q}':=\mathcal{A}\cup s\mathcal{B}\cup\{\alpha_s\},
\]

\[
\mathcal{A}_0:=\{\alpha\in\mathcal{Q}_z:\ s\alpha\notin N(z)\},\qquad
\mathcal{A}_i:=\{\gamma\in\mathcal{Q}_z\setminus(\mathcal{A}_0\sqcup\cdots\sqcup\mathcal{A}_{i-1}):\ |B(s\gamma,\beta)|\ge1\ \text{对某个}\ \beta\in\mathcal{A}_{i-1}\}.
\]

取最小的 \(l\) 使 \(i>l\) 时 \(\mathcal{A}_i=\varnothing\)，令 \(\mathcal{A}:=\bigsqcup_{i=0}^{l}\mathcal{A}_i\)，\(\mathcal{B}:=\mathcal{Q}_z\setminus\mathcal{A}\)。

这里 \(\mathcal{A}\) 是"必须留在原地"的根：\(\mathcal{A}_0\) 若被 \(s\) 移动，就会离开 \(N(z)\)；\(\mathcal{A}_i\) 若被移动，就会与留下的 \(\mathcal{A}_{i-1}\) 破坏 2-sphericity。三条性质的验证工具全部来自 [[inversion-set-inner-products]]：

- **(i)** 由 \(\mathcal{A}\) 的闭包定义，\(\mathcal{A}\cup s\mathcal{B}\) 是 2-spherical 的。对 \(\alpha\in\mathcal{Q}_z\)：由 \(\alpha,\alpha_s\in N(z)\) 与 Lemma B.3 得 \(B(\alpha,\alpha_s)>-1\)；由 \(y\alpha\in\Phi^-\)、\(y\alpha_s\in\Phi^+\) 与 Lemma B.2(3) 得 \(B(\alpha,\alpha_s)<1\)（否则 \(\alpha\operatorname{dom}\alpha_s\)）。\(s\mathcal{Q}_z\) 中的根同理。
- **(ii)** \(\alpha_s\notin\mathcal{A}\)（因 \(\mathcal{A}\subseteq N(y)\)），\(\alpha_s\notin s\mathcal{B}\)（因 \(\mathcal{B}\subseteq\Phi^+\)）。\(\mathcal{A}_0\cap s\mathcal{B}=\varnothing\) 由 \(\mathcal{A}_0\) 的定义与 \(\mathcal{B}\subseteq N(z)\) 得到；对 \(i>0\)，\(\mathcal{A}_i\cap s\mathcal{B}=\varnothing\) 由 \(\mathcal{A}_i\) 的定义与 \(\mathcal{Q}_z\) 的 2-sphericity 得到。
- **(iii)** 分三步。
  - Step 1：\(\mathcal{A}\subseteq N(z)\)，\(s\mathcal{B}\cup\{\alpha_s\}\subseteq N(ys)\cap N(z)\)。
  - Step 2：\(\mathcal{A}_0\cup\mathcal{A}_1\subseteq N(ys)\)，并得到符号：\(\alpha\in\mathcal{A}_0\) 时 \(B(\alpha,\alpha_s)>0\)（式 (B.3)），\(\beta\in\mathcal{A}_1\) 时 \(B(\beta,\alpha_s)<0\)（式 (B.5)）。
  - Step 3：对 \(i\) 归纳。设 \(\delta\in\mathcal{A}_i\)，\(\gamma\in\mathcal{A}_{i-1}\)，\(|B(\delta,s\gamma)|\ge1\)。若 \(i\) 为偶数，则 \(\delta\operatorname{dom}s\gamma\) 且 \(B(\delta,\alpha_s)>0\)；若 \(i\) 为奇数，则 \(s\gamma\operatorname{dom}\delta\) 且 \(B(\delta,\alpha_s)<0\)；并且总有 \(\delta\in N(ys)\)。dominance 的方向与 \(B(\cdot,\alpha_s)\) 的符号逐层交替。

## 直观理解

Hecke 乘法每右乘一个 \(T_s\)，有两种情况：

- 不删除（(I)）：已有的根全部被 \(s\) 搬走；
- 删除（(II)）：加入新根 \(\alpha_s\)，同时为了留在 \(N(z)\) 中并保持 2-spherical，一部分根原地不动（\(\mathcal{A}\)），其余被 \(s\) 搬走（\(\mathcal{B}\to s\mathcal{B}\)）。

**与 §3 的比较**（本页的观察）。用 \(s\) 作用整个 \(\mathcal{Q}'\)（两两内积不变）得到 \(s\mathcal{A}\cup\mathcal{B}\cup\{-\alpha_s\}\)。对应的超平面集合是 \(\{H_{s\alpha}\}_{\alpha\in\mathcal{A}}\cup\{H_\beta\}_{\beta\in\mathcal{B}}\cup\{H_{\alpha_s}\}\)，恰好是 §3 中 \(\sigma_n(\mathfrak{A})\cup\mathfrak{B}\cup\{H_n\}\) 的形状（[[repair-construction]]）。附录 B 中"不动的是 \(\mathcal{A}\)、被反射的是 \(\mathcal{B}\)"，只是坐标系不同。

**与 Theorem 1.4 的关系.**

- **推出主定理所需的部分.** 任意允许的 \(I\) 满足 \(p\le\deg f_{z_I}=|\mathcal{Q}_{z_I}|\le N'(W)\)，因为 2-spherical 集对应相交集。
- **额外的定位信息.** \(\mathcal{Q}_z\subseteq N(y)\cap N(z)\)。结合推论"同一反演集中 2-spherical \(\iff\) dominance 反链"，得到：\(\deg f_z\) 不超过 \(N(y)\cap N(z)\) 中最长 dominance 反链的长度。
- **粒度不同.** B.1 对每个 \(z\) 只给出一个集合（对应最大的 \(p\)），Theorem 1.4 则对每个删除序列都给出一个。
- **语言不同.** §3 用 chamber 的分隔关系与 \(U^\circ\) 的凸性，附录 B 用反演集与 dominance。

## 例子

**\(A_2\)，\(x=y=w_0\).** 由 [[deletion-sequence]] 的例子：

- \(f_{w_0}=\xi+\xi^3\)，次数 3。\(N(y)\cap N(w_0)=\Phi^+\)，取 \(\mathcal{Q}=\Phi^+\)。
- \(f_{st}=\xi^2\)。\(N(st)=\{\alpha_t,\alpha_s+\alpha_t\}\)，取 \(\mathcal{Q}=N(st)\)。
- \(f_s=\xi\)，取 \(\mathcal{Q}=\{\alpha_s\}\)；\(f_e=1\)，取 \(\mathcal{Q}=\varnothing\)。

**无限二面体，\(x=ts\)，\(y=st\).** \(T_{ts}T_{st}=T_e+\xi T_t+\xi T_{tst}\)。

- \(N(y)=\{\alpha_t,\alpha_s+2\alpha_t\}\)，\(N(tst)=\{\alpha_t,\alpha_s+2\alpha_t,2\alpha_s+3\alpha_t\}\)。
- \(N(y)\cap N(tst)\) 有两个根，但它们在 dominance 下可比（内积为 1），所以最大的 2-spherical 子集只有 1 个元素，恰好等于 \(\deg f_{tst}=1\)。

## 在本问题中的作用

它给出 Theorem 1.4 的根系版本，并带有定位信息 \(\mathcal{Q}_z\subseteq N(y)\cap N(z)\)。对 LeanProver 而言，sandwich 反例需要某个 \(N(y)\cap N(z)\) 中长度 \(\ge N(W)+1\) 的 dominance 反链；这是 [[dominance-antichain-filter]] 的出发点，目前是未验证的想法。

## 常见误区

- **\(\deg f_z\) 是 \(\xi_s\) 多项式的次数**（等于最大删除个数），不是 \(v\)-次数。\(v\)-次数还要乘上各 \(L(s)\)：\(\deg_vf_z\le L_m\deg f_z\)。
- **字母角色与 §3 相反.** 附录 B 中保留不动的是 \(\mathcal{A}\)，被 \(s\) 作用的是 \(\mathcal{B}\)；§3 中被翻动的是 \(\mathfrak{A}\)，保留的是 \(\mathfrak{B}\)。
- **出处.** 它由审稿人提供，作为论文内容发表（论文证明），但不是 Chen–Hu 原始证明的一部分；两种证明彼此独立。

## 出处

- Chen–Hu v10 附录 B：Theorem B.1、式 (B.1)–(B.5)、Lemma B.2、Lemma B.3；附录开头的审稿人说明。
- Chen–Hu v10 §1.3 末句：附录内容由匿名审稿人提供。
