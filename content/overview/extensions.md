最优界证明之后，这个问题往哪里延伸？本页整理四类内容：现在就能证明的推广；文献里以“最优界成立”为前提、现在变成无条件的结论；相关的已有猜想及其现状；我们自己提出的猜想和问题。每一条都标明它处在什么状态。**本页的推广中，A1、A2 与 A4 的非零权情形已在 Lean 里证明并由 comparator 认证；A3 的关键不等式已认证，多参数陈述本身仍是书面论证；本页的猜想只有数值证据（D2 的例子已认证）。** 本站经 Lean 验证的结论只有[[sharp-bound-theorem|最优界]]和[形式化总览](#/lean)里列出的那些。数值实验的脚本与输出见[计算记录](#/exp/extensions-numerics)。哪些是本项目自己的、文献核查（2026-11-19）查到了什么，见[本项目自己的结果](#/own-results)。

## 起点

设 \((W,S,L)\) 是有限秩、正权的 Coxeter 群，\(T_xT_y=\sum_zf_{x,y,z}T_z\)。最优界说

\[
\max_{x,y,z}\deg f_{x,y,z}=N_L(W)=\max\{L(w_I)\mid I\subseteq S,\ W_I\ \text{有限}\}.
\]

这是 Chen–Hu 论文里的 Conjecture 1.1，也就是 Lusztig 2003 Conjecture 13.4。本站的 Lean 形式化证明了它，证明沿用 Tang 未经同行评审的预印本，其中一段换成了直接的归纳（见[最优界的证明](#/sharp-guide)）。再由 Lusztig 2003 Lemma 13.5，\(a(z)\le N_L(W)\)，并且等号对某个 \(z\) 取到。下面说“最优界”时都指这两条。

## 能证明的推广

A1、A2 已在 Lean 里证明并由 comparator 认证（2026-11-19），不假设 \(S\) 有限；A4 的非零权情形也已认证。A3 的关键不等式已认证，但从它到多参数 Hecke 代数的一步是书面论证，没有经过他人审读；A4 的零权情形没有核对。A1、A2 只用到最优界本身和抛物子群的标准事实。

### A1. 局部最优界

**命题。** 对任意 \(x,y,z\in W\)，

\[
\deg f_{x,y,z}\le N_L\big(W_{\mathrm{supp}(x)\cap\mathrm{supp}(y)}\big),
\]

其中 \(\mathrm{supp}(w)\) 是 \(w\) 的约化表达式里出现的生成元的集合（它与约化表达式的选取无关），\(N_L(W_K)=\max\{L(w_I)\mid I\subseteq K,\ W_I\ \text{有限}\}\)。由迹的对称性 \(f_{x,y,z}=f_{y,z^{-1},x^{-1}}\)（[[closed-coefficient|迹与闭系数]]），同样有 \(\deg f_{x,y,z}\le N_L(W_{\mathrm{supp}(y)\cap\mathrm{supp}(z)})\) 和 \(\deg f_{x,y,z}\le N_L(W_{\mathrm{supp}(z)\cap\mathrm{supp}(x)})\)。

**证明思路。** 令 \(K=\mathrm{supp}(y)\)，写 \(x=x'x''\)，其中 \(x'\) 是陪集 \(xW_K\) 的最短代表，\(x''\in W_K\)。于是 \(T_x=T_{x'}T_{x''}\)，\(T_{x''}T_y\) 落在 \(W_K\) 的 Hecke 子代数里，而对 \(u\in W_K\) 有 \(T_{x'}T_u=T_{x'u}\)。所以 \(f_{x,y,z}\) 等于 \(W_K\) 里的一个结构常数（\(z\notin x'W_K\) 时它是 0）。再令 \(K'=\mathrm{supp}(x'')\)，它含于 \(\mathrm{supp}(x)\cap\mathrm{supp}(y)\)；从右边做同样的分解 \(y=y_1y_2\)（\(y_1\in W_{K'}\)，\(y_2\) 是 \(W_{K'}y\) 的最短代表），\(f_{x,y,z}\) 就等于 \(W_{K'}\) 里的一个结构常数。\(W_{K'}\) 是有限秩的 Coxeter 群，对它用最优界即可。

两个支撑不相交的元素相乘时没有折叠，\(xy\) 约化，这时界是 \(N_L(W_\emptyset)=0\)。界在 \(x=y=z=w_I\) 时是精确的，一般不精确：\(A_2\) 里 \(f_{sts,st,sts}=\xi^2\)，次数是 2，而这个界是 3。

**数值检验。** 16 个有限群的情形和 16 个无限群的情形（含秩 4），没有违反。

**Lean。** 已认证：`local_bound` 及另外两个形式 `local_bound_right`、`local_bound_left`，以及它们用到的“标准抛物子群是 Coxeter 系统”（[形式化条目](#/lean/item/ext-local-bound)）。

**相关工作。** 仿射 Weyl 群里有另一种依赖于 \(x,y\) 的局部界：Guilhot 2008（arXiv:math/0703764）Theorem 2.4 用分隔超平面给出界 \(c_{x,y}\)。按支撑定义、对一般 Coxeter 群成立的上面这种形式，我们没有在文献里见到。

### A2. 任意秩

Lusztig 2003 和 Chen–Hu 都假设 \(S\) 有限。对任意 Coxeter 系统，令

\[
N_L(W)=\sup\{L(w_I)\mid W_I\ \text{有限}\}\in\mathbb N\cup\{\infty\}
\]

（\(W_I\) 有限时 \(I\) 自动有限）。

**命题。** \((W,S,L)\) 有界当且仅当 \(N_L(W)<\infty\)；这时 \(N_L(W)\) 是最小的界，\(a(z)\le N_L(W)\)，并且等号取到。

**证明思路。** 下界 \(\deg f_{w_I,w_I,w_I}=L(w_I)\) 与秩无关（[[nlw-lower-bound|N_L(W) 不能再小]]），所以 \(N_L(W)=\infty\) 时无界。上界由 A1 的证明：每个 \(f_{x,y,z}\) 都等于某个有限秩的 \(W_{K'}\) 里的结构常数。Lusztig 2003 Lemma 13.5 也与秩无关。

例子：可数多个生成元的 universal Coxeter 群（任意两个生成元之积的阶都是 \(\infty\)）只有单个生成元的有限抛物子群，权有界时有界，\(N_L(W)=\max_sL(s)\)。right-angled 的 Coxeter 群（\(m_{st}\in\{2,\infty\}\)）里，有限的 \(W_I\) 对应两两交换的生成元组成的团，团的大小与权都有界时有界。有限置换的群 \(S_\infty\)（类型 \(A_\infty\)）的 \(N(W)=\infty\)，无界。我们做了简单的检索，没有在文献里见到这个陈述；它是有限秩情形的直接推论。

**Lean。** 已认证：`isBound_iff_longestWeights_le`、`bounded_iff_bddAbove_longestWeights`、`sharp_bound_isLeast_of_bddAbove`、`klData_exists_iff_bddAbove`、`klData_a_isGreatest`（[形式化条目](#/lean/item/ext-arbitrary-rank)）。

### A3. 多参数：Newton 多面体

设生成元的共轭类是 \(c_1,\dots,c_k\)，在 \(\mathbb Z[v_1^{\pm1},\dots,v_k^{\pm1}]\) 上定义一般的 Hecke 代数：\(s\) 属于类 \(c\) 时 \(T_s^2=(v_c-v_c^{-1})T_s+1\)。记 \(e_I\in\mathbb Z_{\ge0}^k\) 为 \(w_I\) 的约化表达式里各类生成元的个数。

**命题（有限秩）。** 每个 \(f_{x,y,z}\) 的 Newton 多面体含于 \(\mathrm{conv}\{e_I\mid W_I\ \text{有限}\}-\mathbb R_{\ge0}^k\)，并且这个界在每个 \(e_I\) 处由 \(f_{w_I,w_I,w_I}\) 取到。

**证明思路。** 一个整数权 \(L\) 对应一个正的线性函数 \(\lambda\)（\(\lambda_c\) 是类 \(c\) 中生成元的权），特殊化 \(v_c\mapsto v^{\lambda_c}\) 就得到 \((W,S,L)\) 的 Hecke 代数。对一般的 \(\lambda\)，\(f\) 里使 \(\lambda\) 最大的单项式唯一，特殊化后不会被抵消，所以 \(\max_{e\in\mathrm{Newt}(f)}\lambda(e)=\deg_Lf\le N_L(W)=\max_I\lambda(e_I)\)。这对一个稠密的正 \(\lambda\) 集成立，取极限对所有正 \(\lambda\) 成立，再由凸对偶得到包含关系。一个参数的最优界就是这个包含关系在每个正方向上的投影。

**Lean。** 关键不等式已认证：对任意正权 \(L\)、任意约化字与任意删除序列 \(I\)，\(I\) 中字母的权之和不超过某个有限 \(W_K\) 的 \(L(w_K)\)，并且在每个 \(e_K\) 处取到（`deletion_weight_le`、`deletion_weight_longest`，[形式化条目](#/lean/item/ext-deletion-weight)）。这就是上面的包含关系在每个正整数方向上的读法。从它到多参数 Hecke 代数里的 Newton 多面体陈述，要用“(1.2) 的指标集与 \(L\) 无关、各项不相消”，这一步是书面论证，没有形式化。

### A4. 零权与负权

负权可以化成正权：若 \(L(s)<0\)，把这一类生成元的 \(T_s\) 换成 \(-T_s\)，二次关系变成权为 \(-L(s)\) 的形式，结构常数只差符号。**Lean。** 已认证：对正权 \(L\) 与特征 \(\varepsilon:W\to\{\pm1\}\)，权 \(\varepsilon L\) 的 Hecke 代数存在，结构常数是 \(\varepsilon(x)\varepsilon(y)\varepsilon(z)f_{x,y,z}\)，局部最优界对它成立（[形式化条目](#/lean/item/ext-signed-weights)）。“每个在 \(S\) 上非零的整数权都是 \(\varepsilon L\) 的形式”没有形式化。零权（\(L(s)=0\)，\(T_s^2=1\)）**没有核对**：Tang 的论证里哪些步骤用到 \(L(s)>0\)，需要逐条检查。我们倾向于认为结论仍然成立，但这一点没有核实。

## 变成无条件的结论

### B1. 最低双边胞腔

- Xi 2012 Theorem 1.5（\(L=\ell\)）：若 \(a\)-函数以某个有限抛物子群的最长元 \(w_0\) 的长度为界，则含 \(w_0\) 的双边胞腔是最低的双边胞腔，并且它包含所有 \(a(w)=\ell(w_0)\) 的 \(w\)。
- Xi 2012 Corollary 1.6：在同样的假设下，\(\{x\mid\ell(xw_0)=\ell(x)-\ell(w_0)\}\) 是一个左胞腔。
- 按 Chen–Hu §1.1(4) 的转述，Xie 2017 Theorem 2.1 把这个结果推广到了一般的 \((W,S,L)\)。我们没有读 Xie 的原文。

合起来：**每个有限秩、正权的 \((W,S,L)\) 都有最低双边胞腔 \(c_0\)，它是含任一满足 \(L(w_I)=N_L(W)\) 的 \(w_I\) 的双边胞腔，并且包含 \(\{z\mid a(z)=N_L(W)\}\)**（[[lowest-two-sided-cell]]）。

**状态。** \(L=\ell\) 时，这一点已经可以由 Chen–Hu 的 Theorem 1.3 加上 Hu 的工作得到（Chen–Hu §1.1(4)）。一般的 \(L\) 时，它依赖最优界：最优界由本站的 Lean 形式化证明，证明沿用 Tang 未经同行评审的预印本；从最优界到最低双边胞腔的推导（Xi 的论证，搬到一般权与任意秩）已在 Lean 里证明并由 comparator 认证（2026-11-19，[形式化条目](#/lean/item/ext-lowest-cell)）。秩 3 的带权情形，Gao 已经无条件地证明了这些，并给出 \(c_0=\{w\mid a(w)=N\}=\{x\cdot w_I\cdot y\}\)（arXiv:1607.02286，arXiv:1901.00161）。这条结论不是本项目的推论：Chen–Hu §1.1(4) 已经指出，最优界（他们的 Conjecture 1.1）推出最低双边胞腔的存在。

### B2. 其他

- Lusztig 2020 列出四个公开问题。问题 (b) 就是有界性（Lusztig 2020 §2），已由 Chen–Hu 解决。问题 (c) 问 \(J\) 上的乘法 \(t_xt_y=\sum_z\gamma_{x,y,z^{-1}}t_z\) 是否结合（[[asymptotic-ring-j]]）；它要 \(a\)-函数先有定义，现在对所有有限秩的 \((W,L)\) 都是一个良定义的公开问题。
- P1–P15 的前提“\((W,S,L)\) 有界”现在对所有有限秩成立，所以 P1–P15 对所有有限秩都是有意义的命题。这一点已写进 Lean：`klData_exists`（见 [P1–P15 在说什么](#/p1-p15-guide)）。

## 相关的已有猜想与现状

按与本题的距离排列。**现状来自我们读过的文献和一次简单的检索，不完整。**

1. **Lusztig 的 P1–P15**（Lusztig 2003 Conjectures 14.2，[[lusztig-p1-p15]]）。等参数时，只要有界就成立（Lusztig 2003 §15，用 Elias–Williamson 证明的正性）；加上 Chen–Hu，对所有有限秩成立。quasisplit 情形同样成立（Lusztig 2003 §16）。不等参数时，已知的有：有限型 \(I_2(m)\) 与 \(F_4\)（Geck）、\(B_n\) 的渐近情形（Geck–Iancu、Geck）、仿射 \(\tilde G_2\)（Guilhot–Parkinson）、完全图（Xie 2021）、秩 3 双曲（Gao–Xie 2021）、universal（Shi–Yang 2015）。一般情形未解决，Chapelier-Laget、Guilhot、Little 与 Parkinson 在 2024 至 2025 年的工作里仍称之为猜想。本项目把陈述写成了 Lean；Lusztig 的辅助命题 \(\tilde P\) 在不等参数时可以不成立（见下面的 D4）。
2. **Xi 关于最低双边胞腔的猜想**（Xi 2012 §1.8 与 §4.2，对 \(L=\ell\) 提出；下面写成一般权的形式）：
   - (i) \(c_0=\{w\mid a(w)=N\}=\{x\cdot w_I\cdot y\mid L(w_I)=N,\ \ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\}\)；
   - (ii) \(c_0\) 的左胞腔与一个集合 \(D'\) 一一对应，并由此给出 distinguished involution；
   - (iii) Coxeter 图连通时，这些 distinguished involution 只有有限个，当且仅当 \(W\) 有限、是仿射 Weyl 群，或者所有 \(m_{st}=\infty\)；
   - (iv) 任意两个生成元都不交换时，双边胞腔的个数是 \(|O|+2\)，\(O\) 是秩 2 有限抛物子群的同构类的集合。
   
   已知的情形：仿射（Shi、Bremke、Xi；不等参数时 \(c_0\) 恰有 \(|W_0|\) 个左胞腔，Guilhot）、完全图（Xie 2017）、秩 3 带权（Gao；左胞腔的个数随 \(L\) 变化，可以有限也可以无限）。
3. **Lusztig 2003 §13.12**：每个双边胞腔都与某个有限的 \(W_I\) 相交；由此双边胞腔只有有限个。仿射情形已知，一般情形未解决。左胞腔可以有无限多个（Bédard）；Xi 证明，在完全图、\(|S|>2\) 并且有有限阶的 \(st\) 时，\(c_0\) 的左胞腔只有有限个当且仅当 \(W\) 是 \(\tilde A_2\)。
4. **Bonnafé 的半连续性猜想**：胞腔随参数的比值分段不变，墙上的胞腔是两侧胞腔的并。已知的有二面体群、\(\tilde B_2\)、\(\tilde G_2\)（Guilhot）以及仿射群的最低胞腔；一般情形未解决（Bonnafé 2017 的书）。
5. **Lusztig 2020 的其余公开问题**：(a) Solleveld 的代数与权函数的集合 \(\Sigma_W\)；(c) \(J\) 的结合性（见 B2）；(d) \(B_n\)、\(D_n\) 的正共轭类。
6. **Geck 的 \(J=\tilde J\)**：目前要假设 P1–P15 才能证明。
7. **锥型与自动机**：Parkinson–Yau 2022 Conjecture 1、2，以及他们引用的 Hohlweg–Nadeau–Williams 和 Dyer–Hohlweg 的猜想。Tang 证明里的延拓锥就是 Parkinson–Yau 的 cone type，边界根也是同一个概念（[[cone-types]]、[[cone-boundary]]）。本项目在 Lean 里证明的“边界都是单根的锥恰是 \(C(w_K)\)”（Tang 2026 Theorem 5.4 的形式）属于这一套理论，可以作为两边的接口。

## 我们提出的猜想与问题

这一节是本项目提出的猜想与观察，**不是定理**。

### D1. 极值三元组的形状

令

\[
\Omega=\{z\mid a(z)=N_L(W)\},\qquad
\Lambda=\{x\cdot w_I\cdot y\mid L(w_I)=N_L(W),\ \ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\}.
\]

因为 \(N_L(W)\) 是界，\(h_{x,y,z}\) 与 \(f_{x,y,z}\) 里 \(v^{N}\) 的系数相同（\(c_w\) 与 \(T_w\) 只差 \(v\) 的负幂项），所以 \(\Omega=\{z\mid \exists x,y:\ \deg f_{x,y,z}=N\}\)。\(\Lambda\subseteq\Omega\) 是容易的：\(f_{xw_I,\,w_Iy,\,xw_Iy}\) 的次数是 \(N\)。

**猜想 D1.** \(\Omega\subseteq\Lambda\)，即 \(\deg f_{x,y,z}=N_L(W)\Rightarrow z\in\Lambda\)。

- 它是 Xi 的猜想 (i) 中只涉及标准基的那一半，不涉及胞腔。\(\Lambda\) 的形状与 LeanProver 的 sandwich 命题相同（[[sandwich-necessary]]）。Tang 2026 Proposition 5.5 的路径分析已经给出“最短的极值 \(y\) 形如 \(u\cdot w_J\)”（[[tang-prop-5-5|\(y=u\cdot w_J\)]]）；D1 是同一类问题，所以有希望用同样的方法证明。
- **证据。** 11 个秩 3 的群（仿射 \(\tilde A_2\)，\(\tilde C_2\) 的三组权，\(\tilde G_2\) 的两组权，双曲的 \((3,3,4)\)、\((4,4,4)\)，以及 \((2,4,\infty)\)、universal、\((3,\infty,\infty)\)），对长度不超过 6 到 8 的所有 \(x,y\) 穷举，没有反例。这些都在已知的范围内：秩 3 由 Gao 的定理覆盖。已知范围之外，我们检验了秩 4 的两个群：Chen–Hu 的 Example 5.3 的群（三组权）和一个双曲群（四个生成元排成 4-圈，标号 4、3、3、3）。从 \(\Lambda\) 里随机抽取 \(x,y\)（每种情形 2 万对，元素池有 16 到 109 个元素，长度不超过 10 或 11），得到 1505 到 3854 个次数为 \(N\) 的三元组（有重复），没有反例。
- **局限。** 球很小；秩 4 的检验是在小球里的随机抽样，不是穷举。

### D2. 首项系数不总是 1

在我们算过的有限群里，\(f_{x,y,z}\) 中 \(v^N\) 的系数只要出现就是 1。但在仿射 \(\tilde A_2\)（\(L=\ell\)，\(N=3\)）里，取 \(x=s_0s_1s_0s_2s_0s_1s_0\)，算出

\[
f_{x,x,x}=2\xi^3+\xi,\qquad \xi=v-v^{-1},
\]

首项系数是 2。这个等式已在 Lean 里认证：贡献的删除序列恰是 \(\{3\}\)、\(\{0,3,6\}\)、\(\{2,3,4\}\)，最优界 3 由其中两条达到（[形式化条目](#/lean/item/ext-affine-a2)）。计算时我们用 \(x\) 的四个不同的约化表达式重算，结果相同；在长度不超过 8 的球里，1419 个次数为 3 的三元组中有 15 个的首项系数是 2。所以“首项系数总是 0 或 1”不对。

**这个系数数的是什么。** 文献核查（2026-11-19）表明，这是一个已知现象的实例。界为 \(N\) 时，\(f_{x,y,z}\) 与 \(h_{x,y,z}\) 中 \(v^N\) 的系数相同（见 D1；已在 Lean 里认证，并且这个系数非负，[形式化条目](#/lean/item/ext-top-gamma)），也就是 \(\gamma_{x,y,z^{-1}}\)。仿射 Weyl 群的最低双边胞腔上，\(\gamma\) 由对偶群的不可约表示的张量积重数给出（Xi 关于最低双边胞腔的 based ring 的工作，例如 arXiv:1506.00476），而秩不小于 2 时重数可以大于 1：\(SL_3\) 的伴随表示与自身的张量积含两份伴随表示。我们没有逐项核对这个例子对应的是哪一个重数。

### D3. 局部的 a-函数界

**猜想 D3.** \(a(z)\le N_L(W_{\mathrm{supp}(z)})\)；特别地，对每个有限的 \(W_I\) 有 \(a(w_I)=L(w_I)\)。

- 由 P12 加上对 \(W_{\mathrm{supp}(z)}\) 用最优界，可以推出 D3，所以 D3 比 P12 弱。\(L=\ell\) 时 P12 已知，D3 成立；不等参数时未知。
- \(a(w_I)\ge L(w_I)\) 是容易的一边；\(L(w_I)=N_L(W)\) 时，D3 就是已证的 \(a\le N_L(W)\)。
- 与我们算过的 16 个有限群的情形一致。这只是一致性检查：这些群上 P12 或者已知，或者在 [P1–P15 的数值检验](#/exp/p1-p15-small-groups)里直接验证过。

### D4. 连等 a 值的版本也不成立

- 本项目此前的计算（已手算复核，并已在 Lean 里认证，[形式化条目](#/lean/item/conj-p-tilde-b2)）：\(\tilde P\) 在 \(B_2\)、\(L(s)=1\)、\(L(t)=2\) 时不成立，在 \(G_2\)、\(B_3\) 的不等参数情形也不成立（见 [P1–P15 在说什么](#/p1-p15-guide)）。
- 按我们的阅读，Lusztig 2003 §14.9 与 §14.13 只在 \(a(z')=a(z)\) 的情形用到 \(\tilde P\)，§14.4 用它推出 P4。所以一个自然的修补是 \(\tilde P_=\)：只要求 \(a(z')=a(z)\) 的情形，再把 P4 单独作为前提。在 \(B_2\)、\(G_2\)、\(I_2(8)\) 以及 \(B_3\) 的四组权上，\(\tilde P_=\) 都成立。
- **但在 \(B_3\)、双键上的生成元 \(t\) 的权为 2、另外两个生成元 \(s,u\) 的权为 1 时，有 8 个反例。** 例如 \((x,y,z,z')=(stsus,\ sust,\ stu,\ tstu)\)：\(a(z)=a(z')=3\)，\(\gamma_{x,y,z^{-1}}=1\)，\(z'\leftarrow_Lz\) 且 \(z\sim_Lz'\)，但对所有 \(x'\) 都有 \(h_{x',y,z'}=0\)。**这个例子已在 Lean 里认证（内核计算，[形式化条目](#/lean/item/conj-p-tilde-eq-b3)）；反例恰有 8 个这一点只是计算，已由两个独立程序复现。**
- 这与 Lusztig 的归约本身不矛盾：归约是蕴含关系，\(\tilde P\) 是一条在等参数时成立的辅助命题。它说明的只是：一般的权下，要推出 P5–P14，需要别的辅助命题。一个可能的原因是，等参数时 Kazhdan–Lusztig 正性保证左乘不会相消，不等参数时没有这种正性。
- **问题。** 找一条对所有正权都成立的辅助命题，与 P1、P2、P3（以及 P4）一起推出 P5–P14。

### D5. Chen–Hu 的不变量

\(N'(W)\) 是相交集的最大大小（[[intersecting-invariant|N'(W)]]），Chen–Hu 只证明了它有限。在 Chen–Hu 的 Example 5.3 里，\(N'(W)\ge7>N(W)=6\)。可以问：\(N'(W)\) 能否计算？\(N'(W)/N(W)\) 是否有只依赖于秩的上界？\(N'(W)=N(W)\) 何时成立？现在 \(N_L(W)\) 已知是最优界，这些问题与有界性脱钩了，只剩下几何上的兴趣。改进 Chen–Hu 方法本身的更早的几个方向，见[[open-directions|后续研究方向]]。

## 下一步

按价值与成本排列。

1. **Lean：局部最优界与任意秩（A1、A2）。已完成（2026-11-19）**：标准抛物子群是 Coxeter 系统、局部最优界、任意秩，以及对任意正权成立的 sandwich 性质（[[sandwich-necessary]]），都已由 comparator 认证。
2. **Lean：最低双边胞腔（B1）。已完成（2026-11-19）**：最高次系数 \(\Gamma\) 的性质，\(w_J\) 的左胞腔，含 \(w_J\) 的双边胞腔最低并包含 \(\{a=N_L(W)\}\)，都已由 comparator 认证（[[lowest-two-sided-cell]]）。
3. **数学：用 Tang 的路径方法证明 D1。** 先在更多的群上用更长的元素检验，这需要更快的实现。
4. **Lean：Tang 2026 Lemma 5.3 中“最大公共后缀”的部分。** Tang 2026 的 Lemma 4.5、5.2 和 Lemma 5.3 的存在性部分已经证明并认证；剩下的这一部分要用弱序中有上界的集合存在并。
5. **数值：** 把 D1、D2 的检验扩到秩 4 和 5、更长的元素，需要更快的实现（例如 C 或 Rust，或者 Coxeter3 一类的软件）。
