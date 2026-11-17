## 定义

在 \(V^*\) 中（记号见 [[root-hyperplanes]]），**基本 chamber**（Chen–Hu 称 dominant chamber）是

\[
C=\{f\in V^* : \langle f,\alpha_s\rangle>0\ \text{对所有}\ s\in S\}.
\]

它的平移 \(wC\)（\(w\in W\)）称为 **chambers**。经典事实：

- 不同的 chamber 互不相交，且 \(w\mapsto wC\) 是双射，即 \(W\) 在 chambers 上单可迁（[[group-action]]）；
- 每个 \(wC\) 是开单纯锥，它的墙是 \(wH_{\alpha_s}\)（\(s\in S\)）。

闭包 \(\overline{C}\) 分解为面 \(\overline{C}=\bigsqcup_{I\subseteq S}C_I\)，其中

\[
C_I=\{f : \langle f,\alpha_s\rangle=0\ (s\in I),\ \langle f,\alpha_s\rangle>0\ (s\notin I)\},
\]

且 \(f\in C_I\) 的稳定子恰为标准抛物子群 \(W_I\)。**Tits 锥**是

\[
U=\bigcup_{w\in W}w\overline{C},
\]

记 \(U^\circ\) 为其（欧氏拓扑下的）内部。\(U\) 与 \(U^\circ\) 都是 \(W\)-稳定的凸锥，\(\overline{C}\) 是 \(W\) 在 \(U\) 上的基本区域（每条轨道恰好与 \(\overline{C}\) 交于一点）。

## 直观理解

把根超平面想成墙，chamber 就是墙围出的房间，\(W\) 的元素与房间一一对应；约化字对应一条不走回头路的房间序列（gallery）。Tits 锥是所有闭房间铺满的区域。有限型时房间铺满整个 \(V^*\)；无限型时 \(U\) 只是 \(V^*\) 的一部分，边界上的点（例如 Ã₁ 的原点）有无限稳定子。Chen–Hu 只在 \(U^\circ\) 里谈论“相交”，原因见 [[finite-stabilizer]]。

## 例子

沿用 \(f=a\,\omega_s+b\,\omega_t\) 的坐标。

**A₂**：\(C=\{a>0,b>0\}\)，三条墙线把平面分成 6 个 chamber，对应 \(W\) 的 6 个元素；\(U=U^\circ=V^*\)。

```widget chambers
group: A2
w: st
view: w
caption: 图：\(A_2\) 的 6 个 chamber 与 \(W\) 的 6 个元素一一对应（房间里写着元素）。点一个房间看它的约化字和从 \(C\) 走过去的 gallery。\(\widetilde A_2\) 画的是 Tits 锥与仿射平面 \(\langle f,\delta\rangle=1\)（\(\delta=\alpha_1+\alpha_2+\alpha_3\)）的截面：房间是三角形，只画了长度 \(\le 8\) 的。
```

**Ã₁**：所有 chamber 都含在半平面 \(a+b>0\) 中。在仿射直线 \(a+b=1\) 上，墙是整点，chamber 是单位开区间：\(C\leftrightarrow(0,1)\)，\(sC\leftrightarrow(-1,0)\)，\(tC\leftrightarrow(1,2)\)，\(stC\leftrightarrow(-2,-1)\)，等等。于是

\[
U=\{a+b>0\}\cup\{0\},\qquad U^\circ=\{a+b>0\}.
\]

## 在本问题中的作用

- \(U^\circ\) 是“两两相交”的场所：\(P\cap Q\cap U^\circ\ne\varnothing\)（[[pairwise-intersection]]）。
- \(U^\circ\) 的凸性被反复使用：Lemma 2.5 的平均论证、Lemmas 2.10–2.12 的零点论证（[[separation-lemmas]]）。
- \(U^\circ\) 的 \(W\)-稳定性给出 Remark 2.9(2)：相交集在 \(W\) 作用下仍是相交集；修复构造用反射 \(\sigma_n\) 搬墙时依赖这一点。
- 从 \(xC\) 到 \(xyC\) 的 gallery 是 §2.3 的出发点（[[chamber-path]]）。

## 常见误区

- 一般不能把 \(U^\circ\) 当成 \(U\setminus\{0\}\)（Ã₁ 中恰好相等，但这不是普遍现象）。判断 \(U\) 中一点是否在 \(U^\circ\) 内，要看它的稳定子是否有限（Lemma 2.3）。
- “chamber 两两不交”指开 chamber；闭 chamber 会共享面。

## 出处

- Chen–Hu, arXiv:2503.06432v10, §2.1（\(C\)、chambers、面 \(C_I\) 与稳定子、\(U\)、\(U^\circ\)、Remark 2.1）。
- Humphreys 1990, §5.13（逆步表示中的基本区域与 Tits 锥）。
- 项目报告 `definitions-and-theorems.md` 定义 12。
