## 定义

在 [[geometric-representation]] \(V\) 中，**根系**（root system）是单根在 \(W\) 作用下的全部像：

\[
\Phi=\{w\alpha_s : w\in W,\ s\in S\}.
\]

经典定理：每个根要么是单根的非负组合，要么是非正组合。记

\[
\Phi^+=\Phi\cap\sum_{s\in S}\mathbb{R}_{\ge0}\,\alpha_s,\qquad \Phi^-=-\Phi^+,\qquad \Phi=\Phi^+\sqcup\Phi^- .
\]

由于 \(W\) 保持 \(B\)，每个根都满足 \(B(\alpha,\alpha)=1\)。对 \(\alpha=w\alpha_s\in\Phi^+\)，令 \(\sigma_\alpha=wsw^{-1}\)，则

\[
\sigma_\alpha(v)=v-2B(v,\alpha)\,\alpha ,
\]

所以 \(\sigma_\alpha\) 与 \(w,s\) 的选取无关。映射 \(\alpha\mapsto\sigma_\alpha\) 是 \(\Phi^+\) 到 [[reflections]] 集合 \(T=\bigcup_w wSw^{-1}\) 的双射。

## 直观理解

根是“镜子的法向量”。每面镜子（反射）有两个单位法向量 \(\pm\alpha\)，“正根”是约定的一侧。正负二分法是整个理论的开关：一个元素 \(w\) 把哪些正根翻成负根，精确记录了 \(w\) 的长度与下降方向（见 [[inversion-set]]、[[descent-root-criterion]]）。

根系一般**不是**格中全部满足 \(B(\alpha,\alpha)=1\) 的向量，也不对加法封闭；它只是单根的 \(W\)-轨道之并。

## 例子

**A₂**：\(\Phi^+=\{\alpha_s,\ \alpha_t,\ \alpha_s+\alpha_t\}\)，对应反射 \(s,\ t,\ sts\)。例如 \(s(\alpha_t)=\alpha_s+\alpha_t\)，所以 \(\sigma_{\alpha_s+\alpha_t}=sts\)。正根个数 \(3=\ell(w_0)\)。

**Ã₁**：令 \(\delta=\alpha_s+\alpha_t\)（\(s,t\) 都固定它）。正根是

\[
\Phi^+=\{\alpha_s+k\delta,\ \alpha_t+k\delta : k\ge0\},
\]

例如 \(s\alpha_t=\alpha_s+\delta\)，\(t\alpha_s=\alpha_t+\delta\)，\(st\alpha_s=\alpha_s+2\delta\)。正根无限多，对应无限多个反射。注意 \(\delta\) 本身**不是**根，因为 \(B(\delta,\delta)=0\ne1\)。

**I₂(m)**：\(B\) 正定，正根是平面上 \(m\) 个单位向量，相邻两个夹角 \(\pi/m\)。

## 在本问题中的作用

根系是 Chen–Hu 几何部分的基本词汇：正根 \(\leftrightarrow\) 反射 \(\leftrightarrow\) 根超平面 \(\mathfrak{P}\)（[[root-hyperplanes]]）三者一一对应；相交集的“颜色”是正根之间的 \(B\) 值（[[finite-cosine-set]]）；Lemma 2.2(3) 用根的正负判定 Hecke 乘法中的降长。附录 B 直接在正根集合里工作。

## 常见误区

- \(\Phi^+\) 与反射一一对应，但 \(\Phi\) 与反射是二对一（\(\pm\alpha\) 给出同一反射）。
- 有限型时 \(|\Phi^+|=\ell(w_0)\)；无限型时 \(\Phi^+\) 无限，但每个 \(w\) 只翻转有限多个正根。

## 出处

- Chen–Hu, arXiv:2503.06432v10, §2.1（根系、正负根、\(\sigma_\alpha\) 的公式）。
- Humphreys 1990, §5.4（根的正负性）、§5.7（根与反射）。
- Björner–Brenti, *Combinatorics of Coxeter Groups* (2005), §4.2。
