## 定义

Coxeter 系统 \((W,S)\) 的 Bruhat 图（Bruhat graph）是有向图：顶点集为 \(W\)，当且仅当 \(w=ut\)（\(t\in T\)）且 \(\ell(u)<\ell(w)\) 时有边 \(u\to w\)。因为 \(ut=(utu^{-1})u\)，也可以写成 \(w=t'u\)（\(t'\in T\)），即注册表摘要中的 \(u\to tu\)。

- 对每个 \(t\in T\)，\(u\) 与 \(ut\) 之间恰有一条边，方向朝长度大的一端。
- \(\ell(t)\) 为奇数，所以每条边上长度的跳跃 \(\ell(w)-\ell(u)\) 是正奇数，不一定是 1。
- Bruhat 序（[[bruhat-order]]）是这张图的可达关系；只保留长度差为 1 的边就得到 Bruhat 序的 Hasse 图。

**Chen–Hu 附录 A 的路径**。固定 \(y\) 的约化字 \(y=s_1\cdots s_k\)，令 \(t_i=s_1\cdots s_{i-1}s_is_{i-1}\cdots s_1\in T\)。对 \(i_1<\cdots<i_p\)，降长条件 (1.3) 对所有 \(n\) 成立，当且仅当有

\[
xy<xt_{i_1}y<xt_{i_1}t_{i_2}y<\cdots<xt_{i_1}\cdots t_{i_p}y
\]

（v10 式 (A.1)）。相邻两项相差右乘反射 \(y^{-1}t_{i_n}y\)，所以每一步都是 Bruhat 图的一条边；并且 \(xt_{i_1}\cdots t_{i_p}y=xs_1\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_p}}\cdots s_k=z_I\)。于是

\[
T_xT_y=\sum_P\zeta_PT_{z_P},\qquad\zeta_P=\prod_{n=1}^p\big(v^{L'(t_{i_n})}-v^{-L'(t_{i_n})}\big),
\]

其中 \(L'(wsw^{-1}):=L(s)\)。

## 直观理解

Bruhat 图记录所有“差一个反射”的关系，而不只是覆盖关系。\(T_xT_y\) 的展开是从 \(xy\) 出发、沿图向上走的某些路径之和，每走一步付出一个次数为 \(L'(t)\ge1\) 的因子。所以一致有界等价于：这些路径的步数一致有界。

## 例子

- \(A_2=S_3\) 的 Bruhat 图有 9 条边：\(e\to s,\ e\to t,\ e\to sts,\ s\to st,\ s\to ts,\ t\to st,\ t\to ts,\ st\to sts,\ ts\to sts\)。每个顶点的度都是 \(|T|=3\)。Hasse 图只有 8 条边，多出的 \(e\to sts\) 长度跳 3。
- 秩 1，\(x=y=s\)：\(t_1=s\)。\(I=\varnothing\) 给出路径 \(\{e\}\)，项 \(T_e\)；\(I=(1)\) 给出 \(e<s\)，项 \(\xi_sT_s\)。合起来就是 \(T_sT_s=T_e+\xi_sT_s\)。
- \(A_2\)，\(x=s\)、\(y=st\)：\(t_1=s\)，\(t_2=sts\)，\(xy=t\)。\(I=(1)\) 给出 \(t<st\)，允许；\(I=(2)\) 给出 \(xt_2y=e\)，而 \(e<t\) 不成立，不允许；\(I=(1,2)\) 也不允许。所以 \(T_sT_{st}=T_t+\xi_sT_{st}\)，与直接计算 \((T_e+\xi_sT_s)T_t\) 一致。

## 在本问题中的作用

[[appendix-a-bruhat-paths]] 是审稿人给出的重述。关键是 Lemma A.1：若 \(t\in T\)、\(tu>u\)，则 \(u't<u'\iff u'tu<u'u\)。重述后，降长条件不再依赖“删去哪些字母后剩下的前缀”，而成为 Bruhat 图上的路径条件；随后 [[appendix-b-theorem]] 在此基础上给出 2-spherical 版本。要证明的仍是：这类路径的步数 \(p\) 一致有界——这正是 [[chen-hu-thm-1-4]] 与 [[chen-hu-thm-1-5]] 合起来做到的事。

## 常见误区

- Bruhat 图不是 Bruhat 序的 Hasse 图，它还有长度跳跃大于 1 的边（如 \(e\to sts\)）。
- KL 理论文献（Dyer 等）中的“递增路径”通常指边标号相对某个反射序递增的路径，用于 \(R\)-多项式。Chen–Hu 附录 A 的路径只是在 Bruhat 序中逐步上升，所用反射由 \(y\) 的约化字决定，两者不是同一概念。

## 出处

- Chen–Hu v10 附录 A（式 (A.1)、Lemma A.1）。
- Björner–Brenti 2005 §2.1（Bruhat 图）、第 5 章（\(R\)-多项式与 Bruhat 图中的路径）。
- Dyer 1991, “On the ‘Bruhat graph’ of a Coxeter system”, Compositio Math. 78。
