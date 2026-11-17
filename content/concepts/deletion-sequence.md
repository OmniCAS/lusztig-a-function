## 定义

固定 \(x,y\in W\) 与约化表达式 \(y=s_1s_2\cdots s_k\)（\(s_i\in S\)）。对下标序列 \(I:\ 1\le i_1<\cdots<i_p\le k\)，Chen–Hu v10 §1.2 记

\[
z_I:=x\,s_1\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_p}}\cdots s_k,\qquad
\xi_I:=\prod_{n=1}^{p}\bigl(v^{L(s_{i_n})}-v^{-L(s_{i_n})}\bigr),
\]

其中 \(\widehat{\ \cdot\ }\) 表示省略该字母。称 \(I\) 为**允许的删除序列**，如果对每个 \(n=1,\dots,p\) 都有（v10 式 (1.3)）

\[
x s_1 s_2\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_{n-1}}}\cdots s_{i_n-1}\,s_{i_n}
\;<\;
x s_1 s_2\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_{n-1}}}\cdots s_{i_n-1}.
\]

这里 \(<\) 是 Bruhat 序，两边省略的都是 \(s_{i_1},\dots,s_{i_{n-1}}\)。把右边记为 \(x'_n\)：它是"删去前 \(n-1\) 个被删字母、读到第 \(i_n\) 个字母之前"的当前元素。条件就是 \(x'_ns_{i_n}<x'_n\)。两边只差右乘一个生成元，所以这等价于 \(\ell(x'_ns_{i_n})<\ell(x'_n)\)，即 \(s_{i_n}\) 是 \(x'_n\) 的右下降（[[descent-set]]）。

对 \(k\) 归纳（[[deletion-expansion]]）得到 v10 式 (1.2)：

\[
T_xT_y=\sum_{I\ \text{允许}}\xi_I\,T_{z_I},
\qquad\text{从而}\qquad
f_{x,y,z}=\sum_{I\ \text{允许},\ z_I=z}\xi_I .
\]

### 删除个数 \(p\) 与次数

记 \(L_m:=\max_{s\in S}L(s)\)。因为每个 \(L(s)>0\)，

\[
\deg\xi_I=\sum_{n=1}^{p}L(s_{i_n})\le pL_m,\qquad v^{-pL_m}\xi_I\in\mathbb{Z}[v^{-1}].
\]

又 \(\xi_I=v^{\sum_n L(s_{i_n})}\prod_n\bigl(1-v^{-2L(s_{i_n})}\bigr)\) 的首项系数是 \(+1\)，所以同一个 \(z\) 的各项首项不会相消。由 (1.2) 直接得到（论文只需要其中的不等号）：

\[
\deg f_{x,y,z}=\max\Bigl\{\sum_{n=1}^{p}L(s_{i_n})\ :\ I\ \text{允许},\ z_I=z\Bigr\}
\le L_m\cdot\max\{p: I\ \text{允许},\ z_I=z\}.
\]

因此，要证明结构常数次数一致有界，只需证明：对所有 \(x,y\) 与所有允许的 \(I\)，长度 \(p\) 一致有界。[[chen-hu-thm-1-4]] 说每个允许的 \(I\) 都给出一个大小为 \(p\) 的相交集，所以 \(p\le N'(W)\)；[[chen-hu-thm-1-5]] 说 \(N'(W)<\infty\)。合起来：

\[
\deg f_{x,y,z}\le N'(W)\cdot\max_{s\in S}L(s)=N'_L(W)\qquad\text{对所有 } x,y,z\in W.
\]

## 直观理解

从 \(T_x\) 出发，依次右乘 \(T_{s_1},\dots,T_{s_k}\)。读到 \(s_j\) 时，若当前元素 \(w\) 满足 \(ws_j>w\)，只能走到 \(ws_j\)；若 \(ws_j<w\)，[[hecke-multiplication-rule]] 给出两项：走到 \(ws_j\)，或者"删除"\(s_j\)，停在 \(w\) 并乘上因子 \(v^{L(s_j)}-v^{-L(s_j)}\)。条件 (1.3) 说的正是：每次删除都发生在下降处。

所以 \(f_{x,y,z}\) 的次数只取决于"最多能删几次、删的是哪些字母"。

## 例子

取 \(A_2\)，\(x=y=w_0=sts\)，\(y\) 的约化式为 \(s_1s_2s_3=s\cdot t\cdot s\)。\(A_2\) 中 \(s,t\) 共轭，所以 \(L(s)=L(t)\)；记 \(\xi=v^{L(s)}-v^{-L(s)}\)。逐步展开，全部允许的删除序列为：

- \(I=\varnothing\)：\(z_I=e\)，系数 \(1\)；
- \(I=\{3\}\)：\(z_I=s\)，系数 \(\xi\)；
- \(I=\{2\}\)：\(z_I=sts\)，系数 \(\xi\)；
- \(I=\{1\}\)：\(z_I=t\)，系数 \(\xi\)；
- \(I=\{1,3\}\)：\(z_I=ts\)，系数 \(\xi^2\)；
- \(I=\{1,2\}\)：\(z_I=st\)，系数 \(\xi^2\)；
- \(I=\{1,2,3\}\)：\(z_I=sts\)，系数 \(\xi^3\)。

以 \(I=\{2\}\) 为例：\(x'_1=xs_1=st\)，而 \(x'_1s_2=s<st\)，满足 (1.3)。\(I=\{2,3\}\) 不允许：删去 \(s_2\) 后当前元素仍是 \(st\)，而 \(st\cdot s=sts>st\)。

于是

\[
T_{w_0}T_{w_0}=T_e+\xi(T_s+T_t+T_{w_0})+\xi^2(T_{st}+T_{ts})+\xi^3T_{w_0},
\]

\(f_{w_0,w_0,w_0}=\xi+\xi^3\)，次数为 \(3L(s)=L(w_0)=N_L(A_2)\)。在 \(v=1\)（\(\xi=0\)）时只剩 \(T_e\)，与 \(w_0^2=e\) 一致。

## 在本问题中的作用

这是 Chen–Hu 证明的入口：把"结构常数的次数"化为"删除个数 \(p\)"。

- [[chamber-path]] 把 (1.3) 翻译成墙与 chamber 的位置关系；
- [[chen-hu-thm-1-4]] 把 \(p\) 个删除变成 \(p\) 面墙的相交集；
- [[appendix-a-bruhat-paths]] 把 (1.3) 改写为 Bruhat 序中的递增路径；
- LeanProver 的 [[example-5-3-certificate]] 用有限状态机直接控制删除个数。

## 常见误区

- \(p\) 是删除个数，不是 \(\ell(y)\)。\(\deg\xi_I\) 是被删字母的权之和，\(pL_m\) 只是它的上界；等参数时 \(\deg\xi_I=p\)。
- 降长条件要对删除后的当前元素 \(x'_n\) 检验，而不是对不删字母的 \(x s_1\cdots s_{i_n-1}\) 检验。后者是 [[chamber-path]] 中的 \(x_n\)。
- 一致有界要求 \(p\) 的界与 \(x,y\) 无关。平凡界 \(p\le\ell(y)\) 不够（[[naive-degree-bound]]）。

## 出处

- Chen–Hu v10 §1.2：式 (1.2)（展开）、式 (1.3)（降长条件）、\(L_m\)、\(v^{-pL_m}\xi_I\in\mathbb{Z}[v^{-1}]\)、\(N'_L(W)=N'(W)L_m\)。
- 项目报告 proof-strategy.md §1、§8。
