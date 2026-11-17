Xiaoyu Chen（上海师范大学）、Hongsheng Hu（湖南大学），*Boundedness of Lusztig's a-function for Coxeter groups of finite rank*，[arXiv:2503.06432v10](https://arxiv.org/abs/2503.06432v10)（终版），正式发表于 *Inventiones Mathematicae*（2026 年在线发表，[DOI 10.1007/s00222-026-01453-1](https://doi.org/10.1007/s00222-026-01453-1)）。正式版在付费墙后，本页的定理、小节与公式编号一律按 arXiv v10。

这篇论文证明：任何有限秩 Coxeter 群，配上任意正权函数，其 Hecke 代数标准基的结构常数都有一个与元素无关的统一次数界。精确地说（Chen–Hu v10 Theorem 1.3），设 \((W,S,L)\) 是有限秩正权 Coxeter 群，\(\mathcal H\) 是 \(\mathcal A=\mathbb Z[v,v^{-1}]\) 上相应的 Hecke 代数，\(T_xT_y=\sum_{z\in W}f_{x,y,z}T_z\)。则存在只依赖 \((W,S,L)\) 的常数 \(N'_L(W)\)，使得

\[
v^{-N'_L(W)}f_{x,y,z}\in\mathbb Z[v^{-1}],\quad\text{即}\quad \deg_v f_{x,y,z}\le N'_L(W)\qquad\text{对所有 }x,y,z\in W .
\]

用 Lusztig 的术语，\((W,S,L)\) 是[[boundedness-property|有界的]]（[[chen-hu-main-theorem]]）。论文取 \(N'_L(W)=N'(W)\cdot\max_{s\in S}L(s)\)，其中 \(N'(W)\) 是 Tits 锥内部两两相交的根超平面族的最大大小（Chen–Hu v10 §1.2）。由 Lusztig 2003 Lemma 13.5，标准基的界同时是 Kazhdan–Lusztig 基结构常数的界，所以 [[a-function|\(a\)-函数]]满足 \(a(z)\le N'_L(W)\)，这就是标题中的“\(a\)-函数有界”。需要强调：\(N'_L(W)\) 一般**不是** Lusztig 猜想中的最优界 \(N_L(W)\)，两者不能混写；差距在哪里，见最后一节与[问题导读](#/problem)页。

## 为什么重要

### 一个提出已久的问题

Lusztig 在 1985 年引入 \(a\)-函数（Lusztig 1985 §2.1，当时允许取值 \(\infty\)），它后来成为研究 Kazhdan–Lusztig 胞腔与相关表示论问题的重要工具（Chen–Hu v10 §1.1）。同一篇文章证明：仿射 Weyl 群中所有标准基结构常数的次数都不超过 \(\nu\)（对应有限根系的正根个数），从而 \(a\le\nu\)（Lusztig 1985 Theorem 7.2、Corollary 7.3）。随后 Xi 问：对一般有限秩 Coxeter 群，\(a\) 是否以全部有限标准抛物子群中最长元长度的最大值为界（Xi 1994 Question 1.13(iv)，经 Chen–Hu v10 §1.1 转引）。

Lusztig 在关于不等参数 Hecke 代数的专著中把问题推广到带权情形：Lusztig 2003 §13.2 定义“bound”与“有界”，Lusztig 2003 Lemma 13.3 处理有限群，Lusztig 2003 Conjecture 13.4 断言一般情形下 \(N_L(W)=\max_IL(w_I)\)（\(I\) 取遍使 \(W_I\) 有限的子集）就是一个 bound（[[lusztig-conjecture-13-4]]）。2020 年，Lusztig 在关于 Iwahori–Hecke 代数的四个公开问题中，把“是否存在某个 bound”单独列为 Problem (b)，并注明有限群时显然、仿射 Weyl 群时已知（Lusztig 2020 §2）。Hu 的论文称有限秩情形的有界性是一个长期悬而未决的猜想（Hu arXiv:2309.00593 §1）。Chen–Hu 的 Theorem 1.3 正面回答了 Problem (b)（论文在 Remark 1.2 提到这个问题；[[lusztig-problem-existence]]）。

### 有界性支撑着什么

Chen–Hu 在引言中写道，有界性是许多关于 KL 胞腔与胞腔表示的研究的基础（Chen–Hu v10 §1.1）。具体地说：

- **\(a\)-函数与首项系数。** Lusztig 2003 从 §13.6 起假设有界，才能对每个 \(z\) 定义整数 \(a(z)\) 以及 KL 结构常数 \(h_{x,y,z}\) 的首项系数 \(\gamma_{x,y,z^{-1}}\)（Lusztig 2003 §13.6）。
- **猜想 P1–P15。** 这 15 条关于 \(a\)-函数与胞腔的猜想以有界为前提，但不要求界是 \(N_L(W)\)（Lusztig 2003 §14.1）。等参数时，在有界假设下它们已被证明，证明用到 Elias–Williamson 证明的 KL 正性（Lusztig 2003 §15）；quasisplit 情形同样在有界假设下成立（Lusztig 2003 §16）。见 [[lusztig-p1-p15]]。
- **渐近 Hecke 代数 \(J\)。** \(J\) 的定义需要有界与 P1–P15（Lusztig 2003 §18.1）；Lusztig 2020 的 Problem (c)（\(J\) 的乘法是否结合）是在假设 Problem (b) 成立之后提出的。见 [[asymptotic-ring-j]]。
- **最低双边胞腔。** 等参数时，Xi 证明：若 Lusztig 2003 Conjecture 13.4 成立，则最低双边胞腔存在，并给出其描述（Xi 2012 Theorem 1.5），Xie 推广到一般权（Xie 2017 Theorem 2.1，经 Chen–Hu v10 §1.1 转引）；等参数时，Hu 证明只需存在某个 bound（Hu arXiv:2309.00593 Corollary 2.14）。Hu 还指出，有界时每个不可约表示都是由唯一一个双边胞腔给出的胞腔表示的商（Hu arXiv:2309.00593 Proposition 2.13）。见 [[cells]]、[[lowest-two-sided-cell]]。

Chen–Hu 之后，上述“假设有界”对所有有限秩系统都已满足。与已发表的结果直接组合即得：有限秩等参数 Coxeter 群满足 P1–P15（Lusztig 2003 §15），并且有最低双边胞腔（Hu arXiv:2309.00593 Corollary 2.14）。论文引言列出了这些条件性结果，但没有把组合后的结论单列为定理。正如作者在 Theorem 1.3 之后所说，在许多场合真正需要的是界的存在，而不是它的具体数值（Chen–Hu v10 §1.1）。

### 此前已知的情形

\(W\) 有限时 \(N_L(W)\) 是 bound（Lusztig 2003 Lemma 13.3；[[finite-type-known]]）。对无限 \(W\)，Chen–Hu v10 §1.1 列出的已知结果都证明了最优界 \(N_L(W)\)，但每个只覆盖一类群：

- 仿射 Weyl 群：\(L=\ell\) 由 Lusztig 1985 证明；Lusztig 2003 Conjecture 13.4 下方的说明指出，同一证明对加权情形有效（[[lusztig-1985-affine]]）；
- right-angled Coxeter 群（\(m_{st}\in\{2,\infty\}\)），\(L=\ell\)：Belolipetsky 2004；
- Coxeter 图完全（任意两生成元 \(m_{st}\ge3\)），\(L=\ell\)：Xi 2012（[[xi-2012-complete-graph]]）；任意正权：Shi–Yang 2016（[[shi-yang-2016-weighted-complete]]）；
- 秩 3，\(L=\ell\)：Zhou 2013（[[zhou-2013-rank-three]]）；任意正权：Gao 2022；
- 加权 universal Coxeter 群（\(s\ne t\) 时 \(m_{st}=\infty\)）：Shi–Yang 2015；
- 不含标号 3，任意正权：Li–Shi 2019（[[li-shi-2019-no-three]]）。

仿射情形的证明借助 alcove 几何（Lusztig 1985 §7）。Xi、Zhou、Shi–Yang、Li–Shi 的证明则针对给定的图类分析约化表达式的组合，依赖只涉及三四个生成元的局部禁止前缀引理（[[forbidden-prefix-lemmas]]）；Li–Shi 2019 的引言直言其论证是逐个情形进行的（“case-by-case”）。不同图类的论证彼此独立，拼不成一般结果。

### 这篇论文新在哪里

- **范围。** 结论对一切有限秩 Coxeter 群与一切正权函数同时成立，不对 Coxeter 图、型或权作任何限制。在此之前，一般情形下连“存在某个 bound”都不知道。代价是界不是最优的。
- **方法。** 论文不分析约化表达式的组合，而是把 Hecke 乘法中的“删除”翻译成几何表示中的根超平面，证明删除对应的超平面可以选成在 Tits 锥内部两两相交（Theorem 1.4），再用 Ramsey 定理与 Gram 矩阵的秩证明这样的超平面族大小一致有界（Theorem 1.5）。作者指出，Theorem 1.4 与相交集的定义都与权函数无关，而 Ramsey 定理把问题大大简化（Chen–Hu v10 §1.2）。
- **有限秩只用在三处**：\(\max_sL(s)\) 存在；几何表示的维数 \(|S|\) 有限；\((-1,1)\) 中出现的根内积只有有限多个（Chen–Hu v10 Lemma 2.6）。论证没有用到任何图类的特殊组合。
- **与经典情形相容。** 在仿射 Weyl 群中，两两相交的超平面恰好是方向两两不同的仿射超平面，论文由此重新得到 Lusztig 1985 的界；有限型与秩 3 双曲型也给出最优界（Chen–Hu v10 §5.1–5.3）。

## 证明路线

论文在 §1.2 把 Theorem 1.3 归约为两个与权函数无关的定理：Theorem 1.4（每个删除序列给出同样大小的相交集）与 Theorem 1.5（相交集的大小一致有界）。§2 建立几何语言，§3 证明 Theorem 1.4，§4 证明 Theorem 1.5，§5 讨论特殊情形，并给出一个 \(N'(W)>N(W)\) 的例子（Example 5.3），两个附录是审稿人提供的改写。整条证明可以分成六步：

1. **化归到删除个数**（§1.2）：由删除展开式 (1.2)，\(\deg_vf_{x,y,z}\le pL_m\)，其中 \(p\) 是满足降长条件 (1.3) 的删除个数，\(L_m=\max_sL(s)\)。只需证明 \(p\) 一致有界。
2. **翻译成 chamber 与墙**（§2.1、§2.3）：\(y\) 的约化字是一条从 \(xC\) 到 \(xyC\) 的 gallery；第 \(n\) 次删除对应 gallery 穿过的一面墙 \(H_n\)，降长条件变成“\(H_n\) 分隔 \(x_1C\) 与 \(e_{n-1}C\)”（Lemma 2.15）。
3. **相交集**（§2.2）：在 Tits 锥内部两两相交的墙族；两面墙在锥内相交，当且仅当对应的两个反射生成有限二面体群（Lemma 2.5）。
4. **删除产生相交集**（§3）：维持五个不变量，逐步构造 \(\mathfrak Q_1,\dots,\mathfrak Q_p\)（Theorem 3.1）。关键是 §3.1 的修复构造与 Proposition 3.11。由此得到 Theorem 1.4。
5. **相交集一致有界**（§4）：Ramsey 定理加 Gram 矩阵的秩，得 \(|\mathfrak Q|<R(|S|+2;m)\)，即 Theorem 1.5。
6. **组装**（§1.2）：\(p\le N'(W)\)，于是 \(\deg_vf_{x,y,z}\le N'(W)L_m=N'_L(W)\)；再由 Lusztig 2003 Lemma 13.5 得 \(a\) 有界。

第 2–5 步只依赖 \((W,S)\)；权函数只在第 1 步和第 6 步出现。

### 第一步：化归到删除个数

固定 \(x,y\) 与约化表达式 \(y=s_1\cdots s_k\)，把 \(T_xT_y=T_xT_{s_1}\cdots T_{s_k}\) 从左到右逐个展开。由[[hecke-multiplication-rule|乘法规则]]，当前元素 \(u\) 遇到字母 \(s\) 时，若 \(us>u\)，只能走到 \(us\)；若 \(us<u\)，可以走到 \(us\)，也可以“删除”这个字母，停在 \(u\) 并乘上 \(\xi_s=v^{L(s)}-v^{-L(s)}\)。记被删除的位置为 \(i_1<\cdots<i_p\)，得到（Chen–Hu v10 式 (1.2)）

\[
T_xT_y=\sum_I\xi_I\,T_{z_I},\qquad \xi_I=\prod_{n=1}^{p}\bigl(v^{L(s_{i_n})}-v^{-L(s_{i_n})}\bigr),
\]

其中 \(z_I\) 是从 \(xs_1\cdots s_k\) 中略去被删字母所得的元素，求和只取满足降长条件（Chen–Hu v10 式 (1.3)）的序列：每次删除都发生在**当时的当前元素**的右下降处。因为 \(L(s)>0\)，长度为 \(p\) 的序列满足 \(v^{-pL_m}\xi_I\in\mathbb Z[v^{-1}]\)。所以只需证明：对所有 \(x,y\)，允许的删除序列的长度 \(p\) 有统一的上界。

难点在于降长条件是动态的：某个位置能否删除，取决于此前删掉了哪些字母。例如在 \(A_2\) 中，\(T_{st}T_{ts}\) 的第 1、2 个字母各自都可以删除，但不能同时删除。平凡估计 \(p\le\ell(y)\) 随 \(y\) 增长，没有用。论文只需要不等式 \(\deg_vf\le pL_m\)；实际上各项首项系数都是 \(+1\)、不会相消，\(\deg_vf_{x,y,z}\) 恰好等于到达 \(z\) 的删除序列中被删字母权和的最大值（[[deletion-expansion]]、[[deletion-sequence]]）。

### 第二步：chamber、墙与降长条件

几何表示 \(V\) 以单根 \(\{\alpha_s\}_{s\in S}\) 为基，配备双线性型 \(B(\alpha_s,\alpha_t)=-\cos(\pi/m_{st})\)（\(m_{st}=\infty\) 时取 \(-1\)），每个 \(s\) 作为关于 \(B\) 的反射作用（[[geometric-representation]]）。在对偶空间 \(V^*\) 中，每个正根 \(\alpha\) 给出超平面 \(H_\alpha\)，全体记作 \(\mathfrak P\)，它们与反射一一对应（[[root-hyperplanes]]）。基本 chamber \(C=\{f:\langle f,\alpha_s\rangle>0\ \forall s\}\) 的平移 \(wC\) 与 \(W\) 的元素一一对应；它们闭包的并 \(U\) 是凸锥，称为 Tits 锥，其内部记为 \(U^\circ\)（[[chambers-tits-cone]]）。Lemma 2.2 提供了代数与几何之间的字典：分隔 \(xC\) 与 \(yC\) 的墙的个数等于 \(\ell(y^{-1}x)\)；\(xs<x\) 当且仅当墙 \(xH_{\alpha_s}\) 分隔 \(C\) 与 \(xC\)（[[chamber-distance]]）。

于是约化字 \(y=s_1\cdots s_k\) 给出一条 gallery \(xC\to xs_1C\to\cdots\to xyC\)，它穿过的墙两两不同。§2.3 引入记号：\(x_n=xs_1\cdots s_{i_n-1}\) 是不删任何字母时第 \(i_n\) 步之前的位置；\(\sigma_n=x_ns_{i_n}x_n^{-1}\) 是第 \(i_n\) 步所穿之墙 \(H_n\) 的反射；\(e_n=\sigma_n\cdots\sigma_1\)。真实的乘法路径每删除一次，就在相应的墙处“折回”。记 \(x'_n\) 为删去前 \(n-1\) 个被删字母、读到第 \(i_n\) 个字母之前的当前元素，即式 (1.3) 的右边；\(e_{n-1}\) 把前 \(n-1\) 次折叠展开，满足 \(e_{n-1}x'_n=x_n\)，基本 chamber \(C\) 随之被搬到 \(e_{n-1}C\)。降长条件由此变成纯几何的陈述（[[chamber-path]]）：

- Lemma 2.14：\(x_1C\) 与 \(x_nC\) 在 \(H_n\) 的同一侧，\(x_ns_{i_n}C\) 在另一侧；
- Lemma 2.15：\(H_n\) 分隔 \(x_1C\) 与 \(e_{n-1}C\)，这就是式 (1.3) 的几何形式；
- Corollary 2.16：\(x_1C\) 与 \(e_nC\) 在 \(H_n\) 的同一侧（因为 \(\sigma_n\) 交换 \(e_{n-1}C\) 与 \(e_nC\)）。

这三条是 §3 归纳构造的全部几何输入。

### 第三步：相交集与二面体判据

对 \(A,B\subseteq V^*\) 记 \(A\mathbin{\overset{\circ}{\cap}}B=A\cap B\cap U^\circ\)。墙族 \(\mathfrak Q\subseteq\mathfrak P\) 称为**相交集**，如果其中任意两面墙在 \(U^\circ\) 内相交（Chen–Hu v10 Definition 2.7、Definition 2.8；[[pairwise-intersection]]、[[intersecting-set]]）。这只是两两条件，不要求整族墙有公共点。判别它的工具是 Lemma 2.5（[[dihedral-criterion]]）：两面不同的墙 \(P,Q\) 满足 \(P\mathbin{\overset{\circ}{\cap}}Q\ne\varnothing\)，当且仅当 \(|B(\alpha_P,\alpha_Q)|<1\)，当且仅当反射 \(\sigma_P,\sigma_Q\) 生成有限二面体群。它的证明用到 Lemma 2.3：\(U\) 中一点的稳定子有限，当且仅当该点在 \(U^\circ\) 中（[[finite-stabilizer]]）。

两个例子给出这个概念的尺度。对球形子集 \(I\)，\(W_I\) 的 \(\ell(w_I)\) 面墙都包含面 \(C_I\)，而 \(C_I\) 中点的稳定子是有限群 \(W_I\)，所以这些墙构成相交集，\(N'(W)\ge N(W)\)。在无限二面体群中，任意两个不同反射的乘积阶数无限，所以任意两面墙都不相交，最大相交集只有一面墙。§2.2 还准备了凸几何零件（Lemmas 2.10–2.13；[[separation-lemmas]]），其中最常用的是 Lemma 2.12：若锥内四个点恰好分布在 \(P\) 与 \(P'\) 切出的四个“象限”中，则 \(P\mathbin{\overset{\circ}{\cap}}P'\ne\varnothing\)。

### 第四步：Theorem 1.4，删除产生相交集

**Theorem 1.4.** 设 \(y=s_1\cdots s_k\) 是约化表达式，\(1\le i_1<\cdots<i_p\le k\) 满足式 (1.3)，则存在大小为 \(p\) 的相交集（[[chen-hu-thm-1-4]]）。

最自然的候选是被删各步所穿的墙 \(\{H_1,\dots,H_p\}\)，但它们一般不两两相交，仿射 \(\widetilde A_2\) 中就会出现两面平行的墙（见[[repair-construction|修复构造]]页的算例）。论文转而证明一个更强、可以归纳的命题（Theorem 3.1；[[induction-invariants]]）：对每个 \(n\le p\)，存在 \(\mathfrak Q_n\subseteq\mathfrak P\) 满足

- \(\mathbf C(n)\)：\(|\mathfrak Q_n|=n\)；
- \(\mathbf I(n)\)：\(\mathfrak Q_n\) 是相交集；
- \(\mathbf H(n)\)：\(H_n\in\mathfrak Q_n\)；
- \(\mathbf S(n)\)：\(\mathfrak Q_n\) 的每面墙都分隔 \(x_1C\) 与 \(x_ns_{i_n}C\)；
- \(\mathbf U(n)\)：\(\mathfrak Q_n\) 的墙都不分隔 \(x_1C\) 与 \(e_nC\)。

最后只用到 \(\mathbf C(p)\) 与 \(\mathbf I(p)\)；其余三条是让归纳能够继续的位置记账（Remark 3.2 解释了这五个字母：cardinality、intersecting、\(H_n\)、separate、unilateral）。\(n=1\) 时只能取 \(\mathfrak Q_1=\{H_1\}\)，五条性质由 Remark 2.9、Lemma 2.14 与 Corollary 2.16 给出。

**新墙为什么与旧墙相交。** 设 \(P\in\mathfrak Q_{n-1}\)。由 \(\mathbf U(n-1)\) 与 Lemma 2.15，\(x_1C\) 与 \(e_{n-1}C\) 在 \(P\) 的同侧、在 \(H_n\) 的异侧；特别地 \(H_n\notin\mathfrak Q_{n-1}\)（Lemma 3.3(1)），新加入的墙确实是新的。由 \(\mathbf S(n-1)\)，\(P\) 分隔 \(x_1C\) 与 \(x_nC\)（Lemma 3.3(3)）；\(H_n\) 是分隔相邻 chamber \(x_nC\) 与 \(x_ns_{i_n}C\) 的唯一一面墙，而 \(P\ne H_n\)，所以 \(P\) 不分隔它们（Lemma 3.3(2)）；又由 Lemma 2.14，\(x_1C\) 与 \(x_nC\) 在 \(H_n\) 同侧。这几个 chamber 于是落在 \(P\) 与 \(H_n\) 切出的四个象限中，由 Lemma 2.12 得 \(P\mathbin{\overset{\circ}{\cap}}H_n\ne\varnothing\)（Lemma 3.4）。降长条件就是经由 Lemma 2.15 这样进入构造的。

**修复构造。** 直接把 \(H_n\) 加进 \(\mathfrak Q_{n-1}\) 可能破坏 \(\mathbf U(n)\)，因为 \(\mathfrak Q_{n-1}\) 中可能有墙分隔 \(x_1C\) 与 \(e_nC\)。论文的办法是把这些墙关于 \(H_n\) 反射（Chen–Hu v10 §3.1，式 (3.1)–(3.2)；[[repair-construction|修复构造]]）：令 \(\mathfrak A_0\) 为这些坏墙；\(\sigma_n(\mathfrak A_0)\) 可能与留下的某些墙不相交，这些墙组成 \(\mathfrak A_1\)，也必须一起反射；如此传播，直到某层为空。令 \(\mathfrak A=\bigsqcup_i\mathfrak A_i\)，\(\mathfrak B=\mathfrak Q_{n-1}\setminus\mathfrak A\)，

\[
\mathfrak Q_n=\sigma_n(\mathfrak A)\cup\mathfrak B\cup\{H_n\}.
\]

论文特别指出只反射 \(\mathfrak A_0\) 是不够的，各传播层都是 \(\mathbf U(n)\) 与 \(\mathbf I(n)\) 所强制的。验证分三部分：\(\mathbf C(n)\) 来自 Lemma 3.3(1) 与 Lemma 3.8（三部分两两不交）；\(\mathbf I(n)\) 来自 \(\mathfrak A\) 的闭包定义（Lemma 3.9）以及 Lemma 3.4、Lemma 3.10（反射固定 \(H_n\) 并保持相交关系）；\(\mathbf S(n)\) 与 \(\mathbf U(n)\) 按 \(P=H_n\)、\(P\in\mathfrak B\)、\(P\in\sigma_n(\mathfrak A)\) 三种情形验证，前两种是直接的，第三种需要 Proposition 3.11。

**Proposition 3.11**（[[prop-3-11]]）。 令 \(\mathfrak B_\sigma\) 为那些一旦被反射就会分隔 \(x_1C\) 与 \(e_nC\) 的墙，即满足“\(\sigma_nP\) 分隔 \(x_1C\) 与 \(e_nC\)”的 \(P\in\mathfrak Q_{n-1}\)。命题断言 \(\mathfrak B_\sigma\subseteq\mathfrak B\)：传播过程永远不会把不许反射的墙卷进来。第一层不冲突是容易的（Lemma 3.6）。难点在传播层：\(\mathfrak A_i\)（\(i\ge1\)）只是因为相交性才被迫反射，这个理由与 \(\mathbf U(n)\) 毫无关系。证明（§3.4）取一条链 \(P_0\in\mathfrak A_0,\dots,P_i\in\mathfrak A_i\)，相邻两项满足 \(\sigma_nP_j\mathbin{\overset{\circ}{\cap}}P_{j+1}=\varnothing\)（式 (3.4)），用 Lemmas 3.12–3.14 追踪链上交点相对于 \(H_n\) 的位置，最后由 Lemma 2.11 导出矛盾。论文称这个证明“much more involved than all the above lemmas”；它是 Theorem 1.4 的技术核心。

取 \(\mathfrak Q=\mathfrak Q_p\) 即得 Theorem 1.4。整个构造只用到 \(U^\circ\) 的凸性、反射的线性代数与 chamber 的相对位置，与权函数无关。

### 第五步：Theorem 1.5，Ramsey 定理与 Gram 矩阵

**Theorem 1.5.** 对固定的有限秩 \((W,S)\)，存在常数 \(M\)，使任意相交集满足 \(|\mathfrak Q|\le M\)（[[chen-hu-thm-1-5]]）。

证明（§4；[[ramsey-gram]]）分三步。

1. **颜色有限。** 集合 \(\mathcal{C}ol=\{B(\alpha,\beta):\alpha,\beta\in\Phi^+,\ |B(\alpha,\beta)|<1\}\) 是有限集，设有 \(m\) 个元素（Chen–Hu v10 Lemma 2.6，来自 Björner–Brenti 2005 Proposition 4.5.5；[[finite-cosine-set]]）。
2. **染色与 Ramsey 定理。** 把 \(\mathfrak Q\) 看成完全图的顶点集，边 \(PQ\) 染成 \(B(\alpha_P,\alpha_Q)\)，由 Lemma 2.5 它属于 \(\mathcal{C}ol\)。若 \(|\mathfrak Q|\ge R(|S|+2;m)\)，Ramsey 定理（Chen–Hu v10 Theorem 4.1；[[ramsey-theorem]]）给出 \(q=|S|+2\) 面墙，其根两两内积都等于同一个 \(a\in(-1,1)\)。
3. **Gram 矩阵的秩。** 这 \(q\) 个根的 Gram 矩阵是 \((1-a)I+aJ\)（\(J\) 为全 1 矩阵），特征值为 \(1-a>0\)（重数 \(q-1\)）与 \(1+(q-1)a\)，所以秩至少是 \(q-1=|S|+1\)。而这些根都在 \(\dim V=|S|\) 的空间中，向量组的秩不小于 Gram 矩阵的秩，矛盾。

于是 \(|\mathfrak Q|<R(|S|+2;m)\)，其中 \(|S|\) 与 \(m\) 只依赖 \((W,S)\)。论证只用到“颜色有限”和“维数有限”两条，不用 Theorem 1.4 构造中的任何额外结构，也不区分相交集是否来自删除序列。

### 第六步：组装，以及常数从哪里来

令 \(N'(W):=\max\{|\mathfrak Q|:\mathfrak Q\text{ 是相交集}\}\)。由 Theorem 1.5，它是有限的，且 \(N'(W)\le R(|S|+2;m)-1\)。对任意允许的删除序列，Theorem 1.4 给出 \(p\le N'(W)\)，于是

\[
\deg_vf_{x,y,z}\ \le\ pL_m\ \le\ N'(W)\,L_m=:N'_L(W),
\]

这就是 Theorem 1.3（Chen–Hu v10 §1.2；[[intersecting-invariant|\(N'(W)\) 与 \(N'_L(W)\)]]）。再由 Lusztig 2003 Lemma 13.5，\(h_{x,y,z}\) 的次数也不超过 \(N'_L(W)\)，即 \(a(z)\le N'_L(W)\)（[[a-function-vs-degree]]）。

**这个常数为什么一般不是最优界。** 任何 bound 都不小于 \(N_L(W)\)，所以 \(N_L(W)\le N'_L(W)\)。从删除序列到 \(N'_L(W)\) 有两处放宽：

- **权的放宽。** 真实的次数是被删字母的权和 \(\sum_nL(s_{i_n})\)，被放大成了 \(pL_m\)。例如 \(B_2\) 取 \(L(s)=1\)、\(L(t)=2\)：\(N'(W)=N(W)=4\)（Chen–Hu v10 §5.1），但 \(N'_L(W)=8>6=N_L(W)\)。
- **可实现性的放宽。** Theorem 1.5 控制的是全部相交集，而不只是删除序列产生的那些。Example 5.3 中有大小为 7 的相交集，而 \(N(W)=6\)，所以等参数时 \(N'(W)\ge7>6\)（[[example-5-3]]）。LeanProver 的有限状态证书表明，该例中任何展开路径至多删除 6 次（[[example-5-3-certificate]]，LeanProver 的计算机辅助证明），所以那个大小为 7 的相交集不来自任何删除序列。

此外，显式估计 \(R(|S|+2;m)\) 远大于 \(N'(W)\) 本身。例如仿射 \(\widetilde A_2\) 中 \(N'(W)=3\)，而估计给出的是两色 Ramsey 数 \(R(5,5)\)，其精确值至今未知。它只用来说明有限性。

### 依赖关系一览

- Theorem 1.3 由式 (1.2)–(1.3)、Theorem 1.4 与 Theorem 1.5 合成（§1.2）；“\(a\)-函数有界”再加上 Lusztig 2003 Lemma 13.5。
- Theorem 1.4 是 Theorem 3.1 取 \(n=p\) 的情形。
- Theorem 3.1：\(n=1\) 用 Remark 2.9、Lemma 2.14、Corollary 2.16；归纳步中 \(\mathbf C(n)\) 用 Lemma 3.3、Lemma 3.8，\(\mathbf I(n)\) 用 Lemmas 3.4、3.9、3.10（Lemma 3.4 又用 Lemma 2.12 与 Lemma 2.15），\(\mathbf S(n)\) 与 \(\mathbf U(n)\) 用 Proposition 3.11。
- Proposition 3.11 用 Lemmas 3.5–3.7（Lemma 3.5 用 Lemma 2.13）、Lemmas 3.12–3.14 与 Lemma 2.11。
- Theorem 1.5 用 Lemma 2.5、Lemma 2.6 与 Ramsey 定理（Theorem 4.1）。
- 几何字典：Lemma 2.15 用 Lemma 2.2 与 Lemma 2.14；Lemma 2.5 用 Lemma 2.3。

### 特殊情形、Example 5.3 与两个附录

§5 在等参数 \(L=\ell\) 下比较 \(N'(W)\) 与 \(N(W)\)（[[chen-hu-special-cases]]）。由于任何 \(a\)-函数上界都不小于 \(N(W)\)，总有 \(N'(W)\ge N(W)\)。在以下三类中论文说明 \(N'(W)\le N(W)\)，并注明部分细节从略：

- 有限型：\(|\mathfrak P|=|\Phi^+|=N(W)\)（§5.1）；
- 仿射型：墙对应仿射超平面 \(L_{\alpha,k}\)，两面墙在 \(U^\circ\) 内相交当且仅当方向不同，所以 \(|\mathfrak Q|\le|\Phi_0^+|=N(W)\)（§5.2）；
- 秩 3 双曲型：墙对应双曲平面中的直线，交角只能是 \(k\pi/N\) 的形式，由双曲三角形内角和小于 \(\pi\) 得到角度间隔估计（式 (5.1)），从而 \(|\mathfrak Q|\le N(W)\)（§5.3）。

Remark 5.2 称，经过更细的验证，这一方法在这三类中对任意权函数也能给出 \(N_L(W)\)，细节从略。

**Example 5.3**（§5.4）是论文中唯一的反向例子。Coxeter 图为 \(s_1\)–\(s_2\) 标号 6，\(s_2\)–\(s_3\)、\(s_2\)–\(s_4\) 标号 3，其余生成元交换。\(N(W)=6\)，由 \(\{s_2,s_3,s_4\}\cong A_3\) 达到（\(\{s_1,s_2\}\cong I_2(6)\) 同样达到 6）。\(\alpha_1\) 与 \(A_3\) 的六个正根的内积只取 \(0\) 与 \(-\sqrt3/2\)，所以 \(H_{\alpha_1}\) 与 \(A_3\) 的六面墙逐一相交，七面墙构成相交集。Remark 5.4 指出，这种与某个最大有限块的全部墙都相交的外部墙，在仿射情形中不存在。

**附录 A**（来自一位匿名审稿人）用 Lemma A.1 把降长条件改写成 Bruhat 图中的上升路径 \(xy<xt_{i_1}y<\cdots<xt_{i_1}\cdots t_{i_p}y\)，其中 \(t_i=s_1\cdots s_{i-1}s_is_{i-1}\cdots s_1\)（[[appendix-a-bruhat-paths]]、[[bruhat-graph]]）。**附录 B**（证明主要由另一位审稿人给出）的 Theorem B.1 断言：\(T_xT_y\) 展开中每一项 \(f_zT_z\) 都对应一个 2-spherical 根集 \(\mathcal Q_z\subseteq N(y)\cap N(z)\)，且 \(|\mathcal Q_z|=\deg f_z\)（把每个 \(\xi_s\) 记作一次）。证明对 \(\ell(y)\) 归纳，用根的 dominance 序代替 chamber 几何（[[appendix-b-theorem]]、[[two-spherical-set]]、[[dominance-order]]）。它是 Theorem 1.4 的根系版本，并把相交集定位在两个[[inversion-set|反演集]]的交中。

## 主要结论

- **Theorem 1.3**（§1.1）：任意有限秩正权 Coxeter 群有 bound \(N'_L(W)=N'(W)\max_sL(s)\)；推论：\(a\)-函数有界（摘要）。
- **Theorem 1.4**（§1.2，证明在 §3）：长度为 \(p\) 的允许删除序列给出大小为 \(p\) 的相交集；陈述与权函数无关。
- **Theorem 1.5**（§1.2，证明在 §4）：相交集的大小一致有界，\(|\mathfrak Q|<R(|S|+2;m)\)。
- **Theorem 3.1**（§3）：Theorem 1.4 的加强版，带不变量 \(\mathbf C,\mathbf I,\mathbf H,\mathbf S,\mathbf U\)；构造见 §3.1 式 (3.1)–(3.2)。
- **Proposition 3.11**（§3.3 陈述，§3.4 证明）：\(\mathfrak B_\sigma\subseteq\mathfrak B\)，归纳得以闭合的关键。
- **Lemma 2.5**（§2.1）：两面墙在 \(U^\circ\) 内相交当且仅当 \(|B(\alpha_P,\alpha_Q)|<1\)，把几何条件化为有限二面体群。
- **§5.1–5.3**：等参数的有限型、仿射型、秩 3 双曲型中 \(N'(W)=N(W)\)（部分细节从略）。**Remark 5.1**：秩 3 双曲型中若 \(|\mathfrak Q|=N(W)\)，\(\mathfrak Q\) 中的直线必须共点；\(\widetilde A_2\) 中这已不成立（例如围成基本 alcove 的三条线）。**Remark 5.2**：经更细的验证，这一方法在有限型、仿射型与秩 3 的任意权情形都给出猜想中的界 \(N_L(W)\)（细节从略）。
- **Example 5.3 与 Remark 5.4**（§5.4）：一个秩 4 例子，\(N'(W)\ge7>6=N(W)\)，说明论文的方法本身达不到最优界。
- **Lemma A.1**（附录 A）与 **Theorem B.1**（附录 B）：审稿人提供的两种改写。
- **Remark 1.2**：Lusztig 2020 Problem (b) 猜想存在某个 bound，但没有指定 \(N_L(W)\)；Theorem 1.3 正面回答了它。

## 局限与留下的问题

记最小 bound 为 \(b(W)=\max_{x,y,z}\deg_vf_{x,y,z}\)。现在知道

\[
N_L(W)\ \le\ b(W)\ \le\ N'_L(W).
\]

左边是平凡下界（由 \(T_{w_I}^2\) 的展开得到），右边是 Theorem 1.3。Lusztig 2003 Conjecture 13.4 断言左边取等号（[[bound-hierarchy]]）。Chen–Hu 没有在任何新的情形中证明它；§5 中的 \(N'(W)=N(W)\) 都是用新方法重新得到已知结果。最优界猜想的完整陈述与其中每个符号的含义见[问题导读](#/problem)页。除此之外，还留下这些问题：

- **最优界（2026-11 更新）。** 左边的等号后来被证明了：Qiyue Tang 的预印本（hexagon:2611.00210，未经同行评审）证明了 Lusztig 2003 Conjecture 13.4，本站的 Lean 形式化沿用这个证明（其中一段换成了直接的归纳）并完整验证了它，通过 comparator 认证（[[lusztig-conjecture-13-4]]）。所以 \(b(W)=N_L(W)\)；Chen–Hu 的 Theorem 1.3 是这个证明用到的前提。证明怎样展开见[最优界的证明](#/sharp-guide)。
- **P1–P15 在一般不等参数情形仍是猜想。** Theorem 1.3 只去掉了“有界”这一前提。等参数的证明依赖 KL 正性（Lusztig 2003 §15.1），而不等参数时 KL 结构常数的首项系数可以是负数，例如 \(I_2(4)\) 中 \(L(s_2)>L(s_1)\) 的情形（Lusztig 2003 §13.11）。这些情形中 \(J\) 的结合性也随之悬而未决。
- **\(N'(W)\) 的精确值。** 论文没有确定 \(N'(W)\)，即使在 Example 5.3 中也只知道 \(N'(W)\ge7\)。
- **可能的改进方向。** 只统计删除序列真正能产生的相交集；给墙加权以替代 \(pL_m\)；用更精细的论证代替 Ramsey 粗估（[[open-directions]]，均为未验证的想法）。LeanProver 从另一侧入手，证明了最优界猜想的一个必要条件（[[sandwich-necessary]]）。
