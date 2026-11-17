## 陈述

**Theorem 3.1**（Chen–Hu v10）。固定 \(x,y\in W\)、约化表达式 \(y=s_1\cdots s_k\)，以及满足 (1.3) 的 \(1\le i_1<\cdots<i_p\le k\)。记号 \(x_n,\sigma_n,H_n,e_n\) 同 [[chamber-path]]。则对每个 \(n=1,\dots,p\)，存在子集 \(\mathfrak{Q}_n\subseteq\mathfrak{P}\)，满足：

- \(\mathbf{C}(n)\)：\(|\mathfrak{Q}_n|=n\)；
- \(\mathbf{I}(n)\)：\(\mathfrak{Q}_n\) 是[[intersecting-set|相交集]]；
- \(\mathbf{H}(n)\)：\(H_n\in\mathfrak{Q}_n\)；
- \(\mathbf{S}(n)\)：对任意 \(P\in\mathfrak{Q}_n\)，\(P\) 分隔 \(x_1C\) 与 \(x_ns_{i_n}C\)；
- \(\mathbf{U}(n)\)：对任意 \(P\in\mathfrak{Q}_n\)，\(P\) 不分隔 \(x_1C\) 与 \(e_nC\)。

特别地，取 \(\mathfrak{Q}=\mathfrak{Q}_p\) 即得 Theorem 1.4。

Remark 3.2 解释了字母：C、I、H、S、U 分别代表 cardinality、intersecting、\(H_n\) 中的字母 H、separate、unilateral（单侧）。论文强调，真正需要的是 \(\mathbf{C}(n)\) 与 \(\mathbf{I}(n)\)，其余三条是保证归纳能继续的控制量。

### 各条在哪里证明

**\(n=1\).** \(\mathbf{C}(1)\) 与 \(\mathbf{H}(1)\) 迫使 \(\mathfrak{Q}_1=\{H_1\}\)。\(\mathbf{I}(1)\) 由 Remark 2.9(1)，\(\mathbf{S}(1)\) 由 Lemma 2.14，\(\mathbf{U}(1)\) 由 Corollary 2.16。

**\(n\ge2\).** 令 \(\mathfrak{Q}_n=\sigma_n(\mathfrak{A})\cup\mathfrak{B}\cup\{H_n\}\)（[[repair-construction]]）。

- \(\mathbf{H}(n)\)：由定义。
- \(\mathbf{C}(n)\)：Lemma 3.8 给出 \(\sigma_n(\mathfrak{A}_i)\cap\mathfrak{Q}_{n-1}=\varnothing\)，Lemma 3.3(1) 给出 \(H_n\notin\mathfrak{Q}_{n-1}\)。所以三部分两两不交，\(|\mathfrak{Q}_n|=|\mathfrak{A}|+|\mathfrak{B}|+1=n\)。
- \(\mathbf{I}(n)\)：\(\sigma_n(\mathfrak{A})\) 与 \(\mathfrak{B}\) 各自是相交集（由 \(\mathbf{I}(n-1)\) 与 Remark 2.9(2)）；两者之间两两相交是 \(\mathfrak{A}\) 闭包定义的直接结果（Lemma 3.9）；\(H_n\) 与两者两两相交（Lemma 3.4、3.10）。
- \(\mathbf{S}(n)\)、\(\mathbf{U}(n)\)：对 \(P=H_n\)、\(P\in\mathfrak{B}\)、\(P\in\sigma_n(\mathfrak{A})\) 三种情形分别验证，第三种情形要用 [[prop-3-11]]。

## 直观理解

以下按论文的下标，说明 \(n-1\) 步的不变量如何支撑第 \(n\) 步。

**\(\mathbf{S}\) 是位置记账。** 由 §2.3"每面墙只被穿过一次"，\(\mathbf{S}(n-1)\) 说 \(\mathfrak{Q}_{n-1}\) 中的墙都是 gallery 在 \(x_1C\) 与 \(x_{n-1}s_{i_{n-1}}C\) 之间穿过的墙。于是对 \(P\in\mathfrak{Q}_{n-1}\)，\(P\) 也分隔 \(x_1C\) 与 \(x_nC\)，但不分隔相邻的 \(x_nC\) 与 \(x_ns_{i_n}C\)（Lemma 3.3(2)(3)）。

**\(\mathbf{U}\) 保证新墙是新的。** \(\mathbf{U}(n-1)\) 说 \(x_1C\) 与"展开后的基本 chamber"\(e_{n-1}C\) 在 \(\mathfrak{Q}_{n-1}\) 每面墙的同侧；而 Lemma 2.15 说新墙 \(H_n\) 恰好分隔这两个 chamber。所以 \(H_n\notin\mathfrak{Q}_{n-1}\)（Lemma 3.3(1)），\(\mathbf{C}(n)\) 才能增加 1。

**两者合起来给出四象限。** 对 \(P\in\mathfrak{Q}_{n-1}\)：

- \(x_1C\) 与 \(e_{n-1}C\) 在 \(P\) 同侧，在 \(H_n\) 异侧；
- \(x_nC\) 与 \(x_ns_{i_n}C\) 在 \(P\) 同侧，在 \(H_n\) 异侧；
- \(P\) 分隔 \(x_1C\) 与 \(x_nC\)。

四个 chamber 恰好占据 \(P\) 与 \(H_n\) 切出的四个象限。由 Lemma 2.12（[[separation-lemmas]]），\(P\mathbin{\overset{\circ}{\cap}}H_n\neq\varnothing\)（Lemma 3.4）。这就是新墙总能与旧墙相交的原因。

**\(\mathbf{H}\)** 让当前墙留在集合里；验证 \(\mathbf{S}(n)\)、\(\mathbf{U}(n)\) 时的情形 1（\(P=H_n\)）直接由 Lemma 2.14 与 Corollary 2.16 处理。

## 例子

续 [[chamber-path]] 的例子：\(A_2\)，\(x=y=w_0=sts\)，\(I=\{1,2,3\}\)。

- \(\mathfrak{Q}_1=\{H_{\alpha_t}\}\)。
- \(n=2\)：\(e_2C=tsC\)。\(H_{\alpha_t}\) 不分隔 \(w_0C\) 与 \(tsC\)，因为 \(w_0\alpha_t=-\alpha_s\) 与 \(st\alpha_t=-(\alpha_s+\alpha_t)\) 同为负根。所以 \(\mathfrak{A}_0=\varnothing\)，没有墙需要翻，\(\mathfrak{Q}_2=\{H_{\alpha_t},H_{\alpha_s+\alpha_t}\}\)。
- 检验 \(\mathbf{S}(2)\)：\(x_2s_{i_2}=st\cdot t=s\)。两面墙都分隔 \(w_0C\) 与 \(sC\)：\(s\alpha_t=\alpha_s+\alpha_t\) 与 \(s(\alpha_s+\alpha_t)=\alpha_t\) 为正，而 \(w_0\) 把两者都变成负根。
- 检验 \(\mathbf{U}(2)\)：\(st(\alpha_s+\alpha_t)=-\alpha_s\) 为负，与 \(w_0\) 一侧相同。
- \(n=3\)：\(e_3=w_0\)，\(\mathbf{U}(3)\) 自动成立，\(\mathfrak{Q}_3\) 是全部三面墙。

这个有限型例子里没有墙被翻动。真正需要修复的例子（仿射 \(\widetilde A_2\)）见 [[repair-construction]]。

## 在本问题中的作用

Theorem 3.1 是 [[chen-hu-thm-1-4]] 的加强版。论文不直接构造大小为 \(p\) 的相交集，而是维持五个不变量，逐步构造 \(\mathfrak{Q}_1,\dots,\mathfrak{Q}_p\)。Bruhat 降长的信息经 [[chamber-path]] 翻译后，保存在 \(\mathbf{S}\) 与 \(\mathbf{U}\) 两个分隔条件里，并在每一步转化为新墙与旧墙的相交。

## 常见误区

- \(\mathbf{S}(n)\) 与 \(\mathbf{U}(n)\) 不是相交性的一部分，而是位置记账。去掉它们，下一步的 Lemma 3.3、3.4、3.5 都无法证明。
- \(\mathfrak{Q}_n\) 一般不是 \(\{H_1,\dots,H_n\}\)，\(\mathfrak{Q}_{n-1}\) 也不一定是 \(\mathfrak{Q}_n\) 的子集：被翻动的墙换成了它们的镜像。
- 不变量只依赖 \((W,S)\)、\(x\)、\(y\)、约化式与 \(I\)，不涉及权函数 \(L\)。

## 出处

- Chen–Hu v10 Theorem 3.1、Remark 3.2。
- Chen–Hu v10 §3.1（\(n=1\) 与构造）、§3.2（Lemmas 3.3–3.7）、§3.3（\(\mathbf{C},\mathbf{I},\mathbf{S},\mathbf{U}\) 的证明，Lemmas 3.8–3.10）。
- 项目报告 proof-strategy.md §4–5、definitions-and-theorems.md §8。
