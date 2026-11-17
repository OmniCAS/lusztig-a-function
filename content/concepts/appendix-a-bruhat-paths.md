## 陈述

Chen–Hu v10 附录 A 注明，其内容来自一位匿名审稿人。记 \(T=\bigcup_{w\in W}wSw^{-1}\) 为反射集，\(<\) 为 Bruhat 序。对反射 \(r\)，\(wr\) 与 \(w\) 总是可比的，且 \(wr<w\iff\ell(wr)<\ell(w)\)。

**Lemma A.1.** 设 \(t\in T\)，\(u,u'\in W\)，且 \(tu>u\)。则

\[
u't<u'\iff u'tu<u'u .
\]

证明：标准事实（Humphreys 1990 Proposition 5.7）是 \(wr<w\iff w\alpha_r\in\Phi^-\)，其中 \(\alpha_r\) 是 \(r\) 对应的正根。把 \(u'tu\) 写成 \(u'u\cdot(u^{-1}tu)\)。由 \(tu>u\) 得 \(\alpha_{u^{-1}tu}=u^{-1}\alpha_t\in\Phi^+\)，而 \(u'u\cdot u^{-1}\alpha_t=u'\alpha_t\)。所以 \(u'tu<u'u\iff u'\alpha_t\in\Phi^-\iff u't<u'\)。

**路径改写.** 固定约化式 \(y=s_1\cdots s_k\)，令

\[
t_i:=s_1\cdots s_{i-1}\,s_i\,s_{i-1}\cdots s_1\in T\qquad(i=1,\dots,k).
\]

直接计算可知 \(t_iy\) 就是 \(y\) 删去第 \(i\) 个字母；同理 \(xt_{i_1}\cdots t_{i_n}y\) 就是删去 \(s_{i_1},\dots,s_{i_n}\) 后的元素。条件 (1.3)（对所有 \(n\)）等价于 Bruhat 序中的递增路径（式 (A.1)）

\[
P:\quad xy<xt_{i_1}y<xt_{i_1}t_{i_2}y<\cdots<xt_{i_1}t_{i_2}\cdots t_{i_p}y .
\]

推导方法：对每个 \(n\)，在 Lemma A.1 中取

\[
u'=xs_1\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_{n-1}}}\cdots s_{i_n-1},\qquad t=s_{i_n},\qquad u=s_{i_n+1}\cdots s_k .
\]

由于 \(y\) 约化，\(tu>u\)。于是 \(u't<u'\)（即 (1.3)）当且仅当 \(xt_{i_1}\cdots t_{i_{n-1}}y<xt_{i_1}\cdots t_{i_n}y\)。

令 \(L'(wsw^{-1}):=L(s)\)，这是 \(T\) 上良定义的函数。则 (1.2) 可以写成

\[
T_xT_y=\sum_P\zeta_P\,T_{z_P},\qquad
z_P=xt_{i_1}\cdots t_{i_p}y,\qquad
\zeta_P=\prod_{n=1}^{p}\bigl(v^{L'(t_{i_n})}-v^{-L'(t_{i_n})}\bigr),
\]

其中 \(P\) 跑遍形如 (A.1) 的路径。这里 \(z_P=z_I\)，\(\zeta_P=\xi_I\)。

## 直观理解

删除第 \(i\) 个字母等于在 \(y\) 左边乘反射 \(t_i\)。所以一个删除序列就是从 \(xy\) 出发、每一步乘一个反射的路径，每一步都是 [[bruhat-graph|Bruhat 图]]中的一条边；(1.3) 恰好说每一步都往上走。

一个初看反直觉的结论是：删得越多，终点在 Bruhat 序中越高。这与"降长条件"并不矛盾：降长的是删除前的当前元素，升高的是最终得到的元素。最简单的例子是 \(T_sT_s=T_e+\xi T_s\)：删除对应的终点 \(s\) 高于不删的终点 \(e\)。

## 例子

取 \(A_2\)，\(x=y=w_0=sts\)。

- \(t_1=s\)，\(t_2=sts\)，\(t_3=ststs=t\)。
- \(I=\{1,2,3\}\) 对应路径 \(e<t<st<sts\)：\(xy=e\)；删去 \(s_1\) 得 \(xs_2s_3=t\)；再删 \(s_2\) 得 \(st\)；再删 \(s_3\) 得 \(sts\)。
- \(I=\{2\}\) 对应路径 \(e<sts\)（\(xt_2y=w_0^3=w_0\)）。

这与 [[deletion-sequence]] 例子中列出的 \(z_I\) 一致。

## 在本问题中的作用

附录 A 把 (1.2)–(1.3) 写成不依赖 chamber 图像的组合语言，便于与 Bruhat 序、KL 理论中已有的工具对接，是理解 [[deletion-sequence]] 的另一个视角。附录 B 的证明（[[appendix-b-theorem]]）不依赖附录 A。

## 常见误区

- \(t_i\) 依赖于约化式的前缀 \(s_1\cdots s_{i-1}\)，不是 \(s_i\) 本身。
- 路径是递增的，与降长条件不矛盾（见上）。
- \(L'(t_{i_n})=L(s_{i_n})\)，因为 \(t_{i_n}\) 与 \(s_{i_n}\) 共轭；所以 \(\zeta_P\) 与 \(\xi_I\) 是同一个量。

## 出处

- Chen–Hu v10 附录 A：Lemma A.1、式 (A.1)、\(L'\) 与 \(\zeta_P\)；附录开头注明来自匿名审稿人，§1.3 末句也说明附录内容由审稿人提供。
- Humphreys 1990 Proposition 5.7（论文所引的标准事实）。
