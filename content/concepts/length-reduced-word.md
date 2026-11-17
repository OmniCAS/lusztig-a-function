## 定义

设 \((W,S)\) 是 [[coxeter-system]]。\(w\in W\) 的长度（length）是

\[
\ell(w)=\min\{q\ge0:\ w=s_1s_2\cdots s_q,\ s_i\in S\}.
\]

乘积为 \(w\) 且字母个数 \(q=\ell(w)\) 的字 \((s_1,\dots,s_q)\) 叫 \(w\) 的约化表达式（reduced expression，也称约化字）。

基本性质：

- \(\ell(e)=0\)，\(\ell(s)=1\)，\(\ell(w^{-1})=\ell(w)\)，\(\ell(ww')\le\ell(w)+\ell(w')\)；
- 对 \(s\in S\)，\(\ell(sw)=\ell(w)\pm1\)，\(\ell(ws)=\ell(w)\pm1\)，永不相等（因为 \(\operatorname{sgn}(w)=(-1)^{\ell(w)}\)，Lusztig 2003 Lemma 1.2）；
- 约化字的任意连续片段仍是约化字。

**长度可加**指 \(\ell(ww')=\ell(w)+\ell(w')\)，等价于：把 \(w\) 与 \(w'\) 的约化字拼接起来，得到 \(ww'\) 的约化字。几何上，\(\ell(w)\) 等于被 \(w\) 翻成负根的正根个数（[[inversion-set]]），也等于分隔 \(C\) 与 \(wC\) 的根超平面个数（[[chamber-distance]]）。

## 直观理解

\(\ell(w)\) 是 Cayley 图中 \(w\) 到 \(e\) 的距离；约化字是一条没有绕路的最短路径。在 chamber 图像里，约化字对应一条从 \(C\) 到 \(wC\) 的 gallery，每一步穿过一面新墙且从不回头；字不约化，就意味着某面墙被穿过了两次，可以把这两步一起删掉——这正是删除条件（[[exchange-condition]]）。

## 例子

- \(A_2=S_3\)，\(s=(12)\)、\(t=(23)\)：\(\ell(st)=\ell(ts)=2\)，\(\ell(sts)=3\)。\(sts=tst\) 是同一元素的两个约化字；\(stts\) 等于 \(e\)，不是约化字。
- \(S_n\) 中 \(\ell(w)\) 等于逆序数 \(\#\{i<j:w(i)>w(j)\}\)。\(A_3\) 的最长元 \(s_1s_2s_1s_3s_2s_1\) 对应排列 4321，逆序数 6。
- 无限二面体群：每个元素恰有一个约化字（交错字），长度无界。

## 在本问题中的作用

- [[weight-function]] 与 [[hecke-algebra]] 都以长度可加为条件：\(\ell(ww')=\ell(w)+\ell(w')\) 时 \(L(ww')=L(w)+L(w')\)，\(T_wT_{w'}=T_{ww'}\)。
- [[deletion-expansion]] 从 \(y\) 的一个约化字 \(y=s_1\cdots s_k\) 出发；[[deletion-sequence]] 的条件是 Chen–Hu v10 式 (1.3)。
- [[cone-types]] \(\mathcal{T}(w)=\{v:\ell(wv)=\ell(w)+\ell(v)\}\) 与 sandwich 命题 \(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\) 都是长度可加的陈述。
- [[nlw-candidate]]：等参数时 \(N(W)=\max\ell(w_I)\)。

## 常见误区

- \(\ell\) 依赖生成集 \(S\)，不是抽象群的不变量。
- “\(\ell(xw_I)=\ell(x)+\ell(w_I)\) 且 \(\ell(w_Iy)=\ell(w_I)+\ell(y)\)”推不出三项可加，见 [[coset-representatives]]。

## 出处

- Lusztig 2003 §1.1、Lemma 1.2。
- Björner–Brenti 2005 第 1 章；Humphreys 1990 §5.2、§5.6。
- Chen–Hu v10 §1.1。
