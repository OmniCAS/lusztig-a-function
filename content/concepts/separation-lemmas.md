## 陈述

以下四条都在 Chen–Hu v10 §2.2。"\(P\) 分隔 \(f,g\)"指 \(\langle f,\alpha_P\rangle\langle g,\alpha_P\rangle<0\)；对子集 \(A,B\subseteq V^*\setminus P\)，指 \(A\) 与 \(B\) 分别整体落在 \(P\) 的两侧。

**Lemma 2.10（零点定理）.** 设 \(A\subseteq V^*\) 是凸集，\(P\in\mathfrak{P}\)。若存在 \(f_1,f_2\in A\) 使 \(\langle f_1,\alpha_P\rangle\langle f_2,\alpha_P\rangle\le0\)（特别地，若 \(P\) 分隔 \(f_1,f_2\)），则 \(P\cap A\neq\varnothing\)。

**Lemma 2.11.** 设 \(f_1,f_2\in U^\circ\)，\(P,P'\in\mathfrak{P}\)，且 \(f_1,f_2\notin P\cup P'\)。若

1. \(P'\) 分隔 \(f_1,f_2\)，而 \(P\) 不分隔；
2. 存在 \(g\in P'\cap U^\circ\)，使 \(P\) 分隔 \(g\) 与 \(\{f_1,f_2\}\)，

则 \(P\mathbin{\overset{\circ}{\cap}}P'\neq\varnothing\)。

**Lemma 2.12（四象限判据）.** 设 \(P,P'\in\mathfrak{P}\)，\(f_1,f_2,g_1,g_2\in U^\circ\) 都不在 \(P\cup P'\) 上。若

1. \(P'\) 分隔 \(f_1,f_2\)，而 \(P\) 不分隔；
2. \(P'\) 分隔 \(g_1,g_2\)，而 \(P\) 不分隔；
3. \(P\) 分隔 \(\{f_1,f_2\}\) 与 \(\{g_1,g_2\}\)，

则 \(P\mathbin{\overset{\circ}{\cap}}P'\neq\varnothing\)。

**Lemma 2.13（反射后的同侧性）.** 设 \(P,H\in\mathfrak{P}\)，\(f,g\in U^\circ\)，且 \(f,g\notin P\cup H\)。若

1. \(f,g\) 在 \(H\) 同侧；
2. \(f,g\) 在 \(P\) 异侧；
3. \(f\) 与 \(\sigma_Hf\) 在 \(P\) 异侧，

则 \(g\) 与 \(\sigma_Hg\) 在 \(P\) 同侧。

## 直观理解

**Lemma 2.10** 就是介值定理：线段 \([f_1,f_2]\subseteq A\) 上的线性函数 \(\langle\cdot,\alpha_P\rangle\) 变号。

**Lemma 2.11.** \([f_1,f_2]\) 与 \(P'\) 的交点 \(h\) 在凸集 \(U^\circ\) 中，并且与 \(f_1,f_2\) 同在 \(P\) 的一侧，而 \(g\) 在另一侧。\(h\) 与 \(g\) 都在凸集 \(P'\cap U^\circ\) 中，再用一次 Lemma 2.10 即得结论。

**Lemma 2.12** 说四个点分别落在 \(P\) 与 \(P'\) 切出的四个"象限"里（论文 Figure 2）。把 \([g_1,g_2]\) 与 \(P'\) 的交点当作 Lemma 2.11 中的 \(g\) 即可。在仿射图像中，两条平行线只把平面分成三条带，不可能出现四个象限。所以四象限配置本身就迫使两墙相交，而且由于四个点都在凸集 \(U^\circ\) 中，交点也在 \(U^\circ\) 中。

**Lemma 2.13** 来自一行计算：

\[
\langle\sigma_Hf,\alpha_P\rangle=\langle f,\alpha_P\rangle-2B(\alpha_P,\alpha_H)\langle f,\alpha_H\rangle .
\]

必要时把 \(\alpha_H,\alpha_P\) 换成相反数，可设 \(\langle f,\alpha_H\rangle>0\)、\(\langle f,\alpha_P\rangle>0\)。条件 (3) 迫使 \(B(\alpha_P,\alpha_H)>0\)。对 \(g\) 有 \(\langle g,\alpha_H\rangle>0\)、\(\langle g,\alpha_P\rangle<0\)，代入同一公式得 \(\langle\sigma_Hg,\alpha_P\rangle<0\)。

## 例子

取两面单墙 \(P=H_{\alpha_s}\)、\(P'=H_{\alpha_t}\)。chamber \(wC\) 位于 \(H_{\alpha}\) 的哪一侧，由 \(w^{-1}\alpha\) 的正负决定；而 \(w^{-1}\alpha_s\in\Phi^-\) 当且仅当 \(s\) 是 \(w\) 的左下降。于是：

- 记第一个符号为相对 \(H_{\alpha_s}\) 的侧、第二个为相对 \(H_{\alpha_t}\) 的侧，则 \(C\)、\(sC\)、\(tC\) 分别落在 \((+,+)\)、\((-,+)\)、\((+,-)\) 三个象限；
- 第四个象限 \((-,-)\) 中有 chamber，当且仅当某个 \(w\) 同时以 \(s,t\) 为左下降。按下降集生成有限抛物子群的标准事实，这当且仅当 \(m_{st}<\infty\)（例如取 \(w=w_{\{s,t\}}\)）。

\(m_{st}<\infty\) 时，四个 chamber 中各取一点，Lemma 2.12 给出 \(H_{\alpha_s}\mathbin{\overset{\circ}{\cap}}H_{\alpha_t}\neq\varnothing\)，与 Lemma 2.5 一致。\(m_{st}=\infty\) 时第四象限没有 chamber，两墙也确实不在 \(U^\circ\) 中相交。

## 在本问题中的作用

这四条是 [[induction-invariants]] 归纳中全部的几何零件：

- Lemma 2.12 用于 Lemma 3.4（新墙 \(H_n\) 与 \(\mathfrak{Q}_{n-1}\) 两两相交）：\(x_1C\)、\(e_{n-1}C\)、\(x_nC\)、\(x_ns_{i_n}C\) 恰好落在 \(P\) 与 \(H_n\) 的四个象限（见 [[chamber-path]]）。
- Lemma 2.13 用于 Lemma 3.5，确定 \(\mathfrak{A}_0\) 中的墙及其镜像的位置（[[repair-construction]]）。
- Lemma 2.10 在 Lemmas 3.12–3.14 中反复以"凸集中两点被分隔，所以相交"的形式出现。
- Lemma 2.11 给出 [[prop-3-11]] 证明最后一步的矛盾。

## 常见误区

- 这些引理中的点都取在 \(U^\circ\) 中；结论是在 \(U^\circ\) 中相交，不只是在 \(V^*\) 中相交。
- Lemma 2.13 不是相交判据，它判断的是反射后的点落在哪一侧。

## 出处

- Chen–Hu v10 Lemmas 2.10–2.13，Figures 1–3。
- 用途：Chen–Hu v10 Lemma 3.4、Lemma 3.5、Lemmas 3.12–3.14、Proposition 3.11 的证明。
