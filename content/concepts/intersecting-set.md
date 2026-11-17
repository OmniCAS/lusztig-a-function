## 定义

**Definition 2.8**（Chen–Hu v10）。子集 \(\mathfrak{Q}\subseteq\mathfrak{P}\) 称为**相交集**（intersecting set），如果 \(\mathfrak{Q}\) 与自身[[pairwise-intersection|两两相交]]，即

\[
H_1\mathbin{\overset{\circ}{\cap}}H_2\neq\varnothing\qquad\text{对所有 } H_1,H_2\in\mathfrak{Q}.
\]

特别地，\(\varnothing\) 是相交集。

由 Lemma 2.5，对 \(\mathfrak{Q}\) 中两面不同的墙，条件等价于 \(|B(\alpha_P,\alpha_Q)|<1\)。所以 \(\mathfrak{Q}\) 是相交集，当且仅当其正根集合 \(\{\alpha_P:P\in\mathfrak{Q}\}\) 是[[two-spherical-set|2-spherical 集]]（附录 B 的说法）。

**Remark 2.9.**

1. 单面墙 \(\{H\}\) 是相交集，因为 \(H\cap U^\circ\neq\varnothing\)（Corollary 2.4）。定义中允许 \(H_1=H_2\)，所以需要这一条。
2. 若 \(\mathfrak{Q}\) 是相交集，则对任意 \(w\in W\)，\(w(\mathfrak{Q})=\{wP:P\in\mathfrak{Q}\}\) 也是相交集，因为 \(U^\circ\) 在 \(W\) 作用下不变。

## 直观理解

相交集是一组"在 Tits 锥内部两两看得见交线"的墙，等价地，是一组两两生成有限二面体群的反射。

它只是一个**两两**条件：每一对墙的交点可以在不同位置，不要求整组墙在 \(U^\circ\) 中有公共点。要求公共点会强得多。由论文 §2.1 的事实可以直接推出：若 \(\mathfrak{Q}\) 的墙在 \(U^\circ\) 中有公共点 \(f\)，则 \(f\) 落在某个 \(wC_I\) 中，其稳定子 \(wW_Iw^{-1}\) 有限（Lemma 2.3）。每个 \(\sigma_P\)（\(P\in\mathfrak{Q}\)）都是这个有限群中的反射，所以

\[
|\mathfrak{Q}|\le |\Phi_I^+|=\ell(w_I)\le N(W).
\]

因此，相交集一旦超过 \(N(W)\)，就必然没有公共点。[[example-5-3]] 正是这种情况。

## 例子

**有限 \(W\)。** \(U^\circ=V^*\)，整个 \(\mathfrak{P}\) 就是相交集，大小为 \(|\Phi^+|=\ell(w_0)\)。例如 \(A_2\) 的三面墙 \(H_{\alpha_s},H_{\alpha_t},H_{\alpha_s+\alpha_t}\) 都过原点。

**任意 \(W\) 与球形子集 \(I\)。** \(W_I\) 的 \(\ell(w_I)\) 面墙都包含面 \(C_I\)。\(C_I\) 中点的稳定子是有限群 \(W_I\)，所以这些点在 \(U^\circ\) 中。于是这些墙构成一个有公共点的相交集。Example 5.3 用的就是这个事实。

**仿射 \(\widetilde A_2\)。** 基本 alcove 的三条边所在的墙 \(H_{\alpha_r},H_{\alpha_s},H_{\alpha_t}\) 两两不平行，构成大小为 3 的相交集。但这三个反射生成整个无限群，由 Lemma 2.3，它们在 \(U^\circ\) 中没有公共点。论文 Remark 5.1 也用了这个例子。由 §5.2，\(\widetilde A_2\) 中相交集的墙方向两两不同，而方向只有三个，所以最大相交集的大小是 3。

**无限二面体。** 任意两面不同的墙都不相交，最大相交集只有一面墙。

## 在本问题中的作用

相交集是 Chen–Hu 证明的中心对象：

- [[chen-hu-thm-1-4]] 把每个长度为 \(p\) 的允许删除序列变成大小为 \(p\) 的相交集；
- [[chen-hu-thm-1-5]] 证明相交集的大小一致有界；
- 二者合起来定义了 [[intersecting-invariant|N'(W)]]，并给出主定理。

相交集的定义与权函数 \(L\) 无关。

## 常见误区

- **两两相交不等于有公共交点。** 有公共交点的相交集大小不超过 \(N(W)\)。Example 5.3 中大小为 7 的相交集没有公共交点。
- **不是每个相交集都来自删除序列。** Theorem 1.4 只给出"删除序列 \(\Rightarrow\) 相交集"这一个方向。
- **相交集不是墙的任意子集。** 墙在 \(V^*\) 中总相交于原点，条件的要点在于交点要落在 \(U^\circ\) 中。

## 出处

- Chen–Hu v10 Definition 2.8、Remark 2.9、Corollary 2.4、Lemma 2.3、Lemma 2.5。
- Chen–Hu v10 §2.1：面 \(C_I\) 与稳定子 \(wW_Iw^{-1}\)。
- Chen–Hu v10 §5.1–5.2、Remark 5.1、Example 5.3。
- Chen–Hu v10 附录 B：2-spherical 集的等价说法。
