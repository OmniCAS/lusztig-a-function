## 定义

Coxeter 系统 \((W,S)\) 的反射集（set of reflections）是 \(S\) 的全部共轭：

\[
T=\bigcup_{w\in W}wSw^{-1}.
\]

\(S\) 中的元素称为简单反射。基本事实：

1. 每个 \(t\in T\) 是对合，且 \(\ell(t)\) 为奇数（\(\operatorname{sgn}(t)=-1\)）。
2. 设 \(w=s_1\cdots s_k\) 约化，令 \(t_i=s_1\cdots s_{i-1}s_is_{i-1}\cdots s_1\)。则 \(t_1,\dots,t_k\) 两两不同，且
\[
\{t_1,\dots,t_k\}=\{t\in T:\ell(tw)<\ell(w)\}
\]
只依赖 \(w\)，不依赖约化字（Lusztig 2003 Proposition 1.6、Lemma 2.2）。所以这个集合恰有 \(\ell(w)\) 个元素。右边的版本是 \(\{t\in T:\ell(wt)<\ell(w)\}=\{s_k\cdots s_{i+1}s_is_{i+1}\cdots s_k\}\)。
3. 几何上，\(T\) 与正根集 \(\Phi^+\) 一一对应：\(\alpha=w\alpha_s\mapsto\sigma_\alpha=wsw^{-1}\)，它在 \(V\) 上作用为 \(\sigma_\alpha v=v-2\operatorname{B}(v,\alpha)\alpha\)，在 \(V^*\) 中是关于 \(H_\alpha\) 的反射（Chen–Hu v10 §2.1）。对 \(t\in T\)：\(wt<w\iff w\alpha_t\in\Phi^-\)（Chen–Hu Lemma A.1 的证明引用 Humphreys Proposition 5.7）。

## 直观理解

简单反射是基本 chamber 的墙；全部反射是所有 chamber 的所有墙。\(t_1,\dots,t_k\) 恰是 gallery \(C\to s_1C\to s_1s_2C\to\cdots\to wC\) 依次穿过的墙所对应的反射。

## 例子

- \(A_2\)：\(T=\{s,t,sts\}\)，即三个对换 \((12),(23),(13)\)。对 \(w=sts\)：\(t_1=s\)，\(t_2=sts\)，\(t_3=ststs=t\)，三者合起来就是 \(T\)，与 \(\ell(sts)=3\) 一致。
- \(A_n=S_{n+1}\)：\(T\) 是全部对换，\(|T|=n(n+1)/2\)。
- \(I_2(m)\)：\(T\) 是 \(m\) 个奇数长度元素；\(m\) 为奇数时 \(s\) 与 \(t\) 共轭（\(m=3\) 时 \(s=(ts)\,t\,(ts)^{-1}\)），\(m\) 为偶数时不共轭。无限二面体群中 \(T\) 是全部奇数长度元素，有无穷多个。

## 在本问题中的作用

- [[bruhat-order]] 与 [[bruhat-graph]] 都通过 \(T\) 定义。
- [[appendix-a-bruhat-paths]]：Chen–Hu 附录 A 使用的正是 \(y\) 的约化字给出的 \(t_i=s_1\cdots s_{i-1}s_is_{i-1}\cdots s_1\)，并定义 \(L'(wsw^{-1}):=L(s)\)。它在 \(T\) 上良定义，因为共轭的简单反射权相同。
- [[root-hyperplanes]]：\(\mathfrak P\leftrightarrow T\leftrightarrow\Phi^+\)。[[inversion-set]] \(N(w)\) 对应 \(\{t:\ell(wt)<\ell(w)\}\)，所以 \(|N(w)|=\ell(w)\)。
- [[chamber-path]]：\(\sigma_n=x_ns_{i_n}x_n^{-1}\in T\) 及其墙 \(H_n\)。
- [[dihedral-criterion]]：两个反射生成一个二面体子群。

## 常见误区

- \(T\ne S\)；无限群的 \(T\) 通常无限。
- 对合不一定是反射：\(A_1\times A_1\) 中 \(st\) 是对合，但长度为 2（偶数），不是反射；\(A_3\) 的最长元也是对合，长度 6。

## 出处

- Chen–Hu v10 §2.1、附录 A。
- Lusztig 2003 Corollary 1.4 之后（\(T\) 的定义）、Proposition 1.6、Lemma 2.2、§3.1。
- Björner–Brenti 2005 第 1 章；Humphreys 1990 §5.7。
