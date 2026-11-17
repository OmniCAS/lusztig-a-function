## 陈述

沿用 [[repair-construction]] 的记号（\(n\ge2\)，\(\mathfrak{Q}_{n-1}=\mathfrak{A}\sqcup\mathfrak{B}\)，\(\mathfrak{A}=\bigsqcup_i\mathfrak{A}_i\)），并令

\[
\mathfrak{B}_\sigma:=\{P\in\mathfrak{Q}_{n-1}:\ \sigma_nP\ \text{分隔}\ x_1C\ \text{与}\ e_nC\}.
\]

**Proposition 3.11**（Chen–Hu v10）。\(\mathfrak{B}_\sigma\subseteq\mathfrak{B}\)。等价地 \(\mathfrak{A}\cap\mathfrak{B}_\sigma=\varnothing\)，即（式 (3.3)）

\[
\mathfrak{A}_i\cap\mathfrak{B}_\sigma=\varnothing\qquad\text{对所有 } i\ge0 .
\]

### 证明结构

**\(i=0\).** 这是 Lemma 3.6：若 \(P\in\mathfrak{A}_0\)，Lemma 3.5(2) 说 \(\sigma_nP\) 不分隔 \(x_1C\) 与 \(e_nC\)，所以 \(P\notin\mathfrak{B}_\sigma\)。

**\(i\ge1\)，反证.** 设 \(P_i\in\mathfrak{A}_i\cap\mathfrak{B}_\sigma\)。按 \(\mathfrak{A}_j\) 的定义向前取一条链 \(P_0\in\mathfrak{A}_0,\ P_1\in\mathfrak{A}_1,\ \dots,\ P_i\)，使（式 (3.4)）

\[
\sigma_nP_j\mathbin{\overset{\circ}{\cap}}P_{j+1}=\varnothing\qquad(j=0,\dots,i-1).
\]

这些 \(P_j\) 都在 \(\mathfrak{Q}_{n-1}\) 中，所以两两相交，并且都与 \(H_n\) 相交（Lemma 3.4）。记 \(P^{x_1,-}\) 为 \(V^*\setminus P\) 中不含 \(x_1C\) 的开半空间。证明分三个引理和一个收尾：

- **Lemma 3.12**（\(i\ge2\)，\(2\le j\le i\)）：\(P_{j-2}\mathbin{\overset{\circ}{\cap}}H_n\) 与 \(P_j\mathbin{\overset{\circ}{\cap}}H_n\) 在 \(\sigma_nP_{j-1}\) 的同一侧。理由：由 (3.4)，\(\sigma_nP_{j-1}\) 在 \(U^\circ\) 中完全避开 \(P_j\) 与 \(P_{j-2}\)；而 \(P_j\) 与 \(P_{j-2}\) 在 \(U^\circ\) 中有交点。所以 \(P_j\cap U^\circ\) 与 \(P_{j-2}\cap U^\circ\) 整体落在 \(\sigma_nP_{j-1}\) 的同一侧。
- **Lemma 3.13**（仿射几何）：若存在 \(g_1,g_2\in H_n^{x_1,-}\cap(\sigma_nP_j)^{x_1,-}\) 被 \(P_j\) 分隔，则
  \[
  P_j\cap H_n^{x_1,-}=P_j\cap(\sigma_nP_j)^{x_1,-}.
  \]
- **Lemma 3.14**：对 \(j=1,\dots,i\)，\(P_j\mathbin{\overset{\circ}{\cap}}P_{j-1}\subseteq H_n^{x_1,-}\)。\(j=1\) 用 Lemma 3.5 与 Lemma 3.13；\(j\ge2\) 对 \(j\) 归纳，用 Lemma 3.12 与恒等式（式 (3.7)，对 \(g_\pm\in P_{j-1}\)）
  \[
  \langle g_+,\sigma_n\alpha_{j-1}\rangle\langle g_-,\sigma_n\alpha_{j-1}\rangle
  =4B(\alpha_{j-1},\alpha_H)^2\langle g_+,\alpha_H\rangle\langle g_-,\alpha_H\rangle .
  \]
- **收尾.** 因 \(P_i\in\mathfrak{B}_\sigma\)，由 Lemma 2.15 与 Lemma 3.7，\(P_i\) 分隔 \(e_{n-1}C\) 与 \(\sigma_nx_1C\)，且这两个 chamber 都在 \(H_n^{x_1,-}\cap(\sigma_nP_i)^{x_1,-}\) 中。由 Lemma 3.13，\(P_i\cap H_n^{x_1,-}=P_i\cap(\sigma_nP_i)^{x_1,-}\)。结合 Lemma 3.14，\(P_i\mathbin{\overset{\circ}{\cap}}P_{i-1}\) 中有一点 \(g\in P_{i-1}\) 被 \(\sigma_nP_i\) 与 \(x_1C\) 分隔。又 \(x_1C\) 与 \(x_nC\) 在 \(\sigma_nP_i\) 同侧（Lemma 3.7(2)），而 \(P_{i-1}\) 分隔 \(x_1C\) 与 \(x_nC\)（Lemma 3.3(3)）。由 Lemma 2.11，\(P_{i-1}\mathbin{\overset{\circ}{\cap}}\sigma_nP_i\neq\varnothing\)，与链的选取矛盾。

## 直观理解

\(\mathfrak{B}_\sigma\) 与 \(\mathfrak{A}_0\) 的角色是对偶的：

- \(\mathfrak{A}_0\) 中的墙如果**不翻**，会破坏 \(\mathbf{U}(n)\)；
- \(\mathfrak{B}_\sigma\) 中的墙如果**翻了**，会破坏 \(\mathbf{U}(n)\)，因为翻过来的 \(\sigma_nP\) 分隔 \(x_1C\) 与 \(e_nC\)。

第一层不冲突是容易的（Lemma 3.6）。难点在传播层：\(\mathfrak{A}_i\)（\(i\ge1\)）只因"与 \(\sigma_n(\mathfrak{A}_{i-1})\) 不相交"而被迫翻转，这个理由与 \(\mathbf{U}(n)\) 毫无关系。Proposition 3.11 说"被迫翻的"与"不许翻的"永不重叠。论文称其证明"much more involved than all the above lemmas"，单独占了 §3.4。

**Lemma 3.13 的图像.** \(\sigma_n\) 逐点固定 \(H_n\)，所以 \(H_n\cap P_j=H_n\cap\sigma_nP_j\)。三面墙 \(H_n\)、\(P_j\)、\(\sigma_nP_j\) 绕同一个余维 2 子空间转动，像书页绕着书脊。在 \(P_j\) 内部，\(H_n\) 与 \(\sigma_nP_j\) 沿同一条"书脊"把 \(P_j\) 切成两半；假设中的点 \(g_1,g_2\) 保证两者"远离 \(x_1C\)"的那一半是同一半（论文 Figure 9）。

**Lemma 3.14 的图像.** 链上相邻两面墙的交点全部落在 \(H_n\) 远离 \(x_1C\) 的一侧（Figures 10、11）。

**收尾的图像**（Figure 12）：若 \(P_i\in\mathfrak{B}_\sigma\)，Lemma 3.13 使"远离 \(x_1C\)"对 \(H_n\) 与对 \(\sigma_nP_i\) 在 \(P_i\) 上是一回事。于是 \(P_i\mathbin{\overset{\circ}{\cap}}P_{i-1}\) 被 \(\sigma_nP_i\) 隔在 \(x_1C\) 的对面，而 \(P_{i-1}\) 又穿过 \(x_1C\) 与 \(x_nC\) 之间。这迫使 \(P_{i-1}\) 与 \(\sigma_nP_i\) 在 \(U^\circ\) 中相交，正是链所禁止的。

## 例子

**\(\mathfrak{B}_\sigma\) 非空的例子.** 取 \(A_2\)，\(x=st\)，约化式 \(y=sts\)，\(I=(2,3)\)（\(T_{st}T_{sts}\) 中的 \(\xi^2T_{sts}\) 项）。则 \(x_1=sts\)，\(x_2=ts\)，\(H_1=H_{\alpha_s}\)，\(H_2=H_{\alpha_s+\alpha_t}\)，\(\sigma_2=sts\)，\(e_2=st\)。

- \(\sigma_2H_{\alpha_s}=H_{\alpha_t}\)。它分隔 \(w_0C\) 与 \(stC\)：\(w_0\alpha_t=-\alpha_s\) 为负，\((st)^{-1}\alpha_t=ts\alpha_t=\alpha_s\) 为正。所以 \(\mathfrak{B}_\sigma=\{H_{\alpha_s}\}\)。
- \(H_{\alpha_s}\) 本身不分隔 \(w_0C\) 与 \(stC\)（\(w_0\alpha_s=-\alpha_t\) 与 \(ts\alpha_s=-(\alpha_s+\alpha_t)\) 同为负），所以 \(\mathfrak{A}=\varnothing\)，\(\mathfrak{Q}_2=\{H_{\alpha_s},H_{\alpha_s+\alpha_t}\}\)。

如果错误地把 \(H_{\alpha_s}\) 翻成 \(H_{\alpha_t}\)，得到的 \(\{H_{\alpha_t},H_{\alpha_s+\alpha_t}\}\) 会违反 \(\mathbf{U}(2)\)。

**另一个方向.** 在 [[repair-construction]] 的例子 2（仿射 \(\widetilde A_2\)）中，\(n=3\) 时 \(\mathfrak{A}\) 是整个 \(\mathfrak{Q}_2\)，因而 Proposition 3.11 要求 \(\mathfrak{B}_\sigma=\varnothing\)；直接计算确实如此。

（两个例子都由本页按定义直接计算，不是论文内容。）

## 在本问题中的作用

它是 Theorem 3.1 中 \(\mathbf{S}(n)\) 与 \(\mathbf{U}(n)\) 第三种情形（\(P\in\sigma_n(\mathfrak{A})\)，即 \(\sigma_nP\in\mathfrak{A}\)）唯一缺少的一环。

**在 \(\mathbf{S}(n)\) 中：**

- (a) 由 Proposition 3.11，\(\sigma_nP\notin\mathfrak{B}_\sigma\)，即 \(P\) 不分隔 \(x_1C\) 与 \(e_nC\)；
- (b) 由 \(\mathbf{U}(n-1)\)，\(\sigma_nP\) 不分隔 \(x_1C\) 与 \(e_{n-1}C\)；用 \(\sigma_n\) 作用，得 \(P\) 不分隔 \(\sigma_nx_1C\) 与 \(e_nC\)；
- (c) 由 (a)(b)，\(x_1C\) 与 \(\sigma_nx_1C\) 在 \(P\) 同侧；
- (d) 由 Lemma 3.3(3)，\(\sigma_nP\) 分隔 \(x_1C\) 与 \(x_nC\)；用 \(\sigma_n\) 作用（\(\sigma_nx_n=x_ns_{i_n}\)），得 \(P\) 分隔 \(\sigma_nx_1C\) 与 \(x_ns_{i_n}C\)；
- 由 (c)(d)，\(P\) 分隔 \(x_1C\) 与 \(x_ns_{i_n}C\)。

**在 \(\mathbf{U}(n)\) 中：** (a) 本身就是所需结论。

没有这个命题，归纳在第 \(n\) 步无法闭合，[[chen-hu-thm-1-4]] 也就不成立。项目报告 proof-strategy.md 把它列为 Theorem 1.4 的技术核心。

## 常见误区

- \(\mathfrak{B}_\sigma\) 不是"被移动的墙"，而是"一旦移动就会出错的墙"。命题说的是：它们都不在 \(\mathfrak{A}\) 中。
- 只有 \(\mathbf{S}(n)\)、\(\mathbf{U}(n)\) 的第三种情形用到它；\(\mathbf{C}(n)\)、\(\mathbf{I}(n)\) 不依赖它。
- 证明只用到 \(U^\circ\) 的凸性、反射的线性代数与 chamber 的相对位置，不用 Coxeter 群的分类信息。

## 出处

- Chen–Hu v10 Proposition 3.11、式 (3.3)–(3.8)、Lemma 3.6、Lemma 3.7。
- Chen–Hu v10 §3.4：Lemmas 3.12–3.14 与命题的证明，Figures 8–12。
- Chen–Hu v10 §3.3.3：\(\mathbf{S}(n)\)、\(\mathbf{U}(n)\) 的证明。
- 项目报告 proof-strategy.md §5–6。
