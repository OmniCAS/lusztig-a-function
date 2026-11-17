## 陈述

（Chen–Hu Lemma 2.3）设 \(f\in U\)。则

\[
\operatorname{Stab}_W(f)\ \text{有限}\iff f\in U^\circ .
\]

（Corollary 2.4）对任意 \(H\in\mathfrak{P}\)，有 \(H\cap U^\circ\ne\varnothing\)。

推论的证明：写 \(H=wH_{\alpha_s}\)。面 \(wC_{\{s\}}\) 落在 \(H\) 上，取其中一点 \(f\)，它的稳定子是 \(wW_{\{s\}}w^{-1}=\{e,wsw^{-1}\}\)，有限，故 \(f\in U^\circ\)。

## 直观理解

\(U\) 中每一点都落在某个闭 chamber 的某个面 \(wC_I\) 上，其稳定子是共轭抛物子群 \(wW_Iw^{-1}\)（[[chambers-tits-cone]]）。所以引理等价于：

\[
f\in wC_I\ \text{属于}\ U^\circ\iff W_I\ \text{有限},
\]

即 \(I\) 是 [[spherical-subset|球形子集]]。直观上，如果一点周围只围着有限多个 chamber，它就是 \(U\) 的内点；如果无限多个 chamber 汇聚到它（稳定子无限），它就在 \(U\) 的边界上。特别地，chamber 内部的点稳定子平凡，所以每个 chamber 都在 \(U^\circ\) 内。

## 例子

**Ã₁**：\(U=\{a+b>0\}\cup\{0\}\)。原点的稳定子是整个 \(W\)（无限），原点不在 \(U^\circ=\{a+b>0\}\) 中。根超平面 \(H_{\alpha_s+k\delta}\) 在仿射直线 \(a+b=1\) 上是点 \(a=-k\)，它的稳定子是二元群 \(\{e,\sigma_{\alpha_s+k\delta}\}\)，且确实在 \(U^\circ\) 中——这验证了 Corollary 2.4。

**A₂**：\(U=V^*\)，原点的稳定子是 \(W\) 本身，有限，原点在 \(U^\circ=V^*\) 中。

**一般有限型**：\(U=V^*\)，任何点稳定子都有限。

## 在本问题中的作用

- 它是 [[dihedral-criterion]]（Lemma 2.5）的一半证明：若 \(P\cap Q\cap U^\circ\) 中有点 \(f\)，则 \(\sigma_P,\sigma_Q\) 都固定 \(f\)，生成的群含于有限群 \(\operatorname{Stab}_W(f)\) 中。
- Corollary 2.4 保证单个超平面总是“相交集”（Remark 2.9(1)），即 \(N'(W)\ge1\)，相交集的定义不会空洞。
- 它也解释了为什么相交要求在 \(U^\circ\) 内而不是在整个 \(V^*\) 内：在 \(V^*\) 中任意两条过原点的超平面都相交于原点，没有信息量。

## 常见误区

引理只对 \(f\in U\) 断言；\(V^*\setminus U\) 中的点不在讨论范围内。

## 出处

- Chen–Hu, arXiv:2503.06432v10, Lemma 2.3（引用 Krammer 学位论文 Proposition 2.2.5）、Corollary 2.4 及其证明、Remark 2.9(1)。
- Chen–Hu v10 §2.1 关于面 \(C_I\) 稳定子为 \(W_I\) 的说明。
