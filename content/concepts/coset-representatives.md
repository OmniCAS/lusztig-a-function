## 陈述

设 \(I\subseteq S\)，\(W_I\) 是 [[parabolic-subgroup]]。定义

\[
W^I=\{w\in W:\ \ell(ws)>\ell(w)\ \ \forall s\in I\},\qquad
{}^IW=\{w\in W:\ \ell(sw)>\ell(w)\ \ \forall s\in I\}.
\]

用 [[descent-set]] 的语言：\(W^I=\{w:D_R(w)\cap I=\varnothing\}\)，\({}^IW=\{w:D_L(w)\cap I=\varnothing\}\)，且 \({}^IW=(W^I)^{-1}\)。

**定理**（Lusztig 2003 Lemma 9.7；Björner–Brenti 2005 Proposition 2.4.4）。

1. 每个左陪集 \(wW_I\) 恰含一个长度最小的元素，它也是该陪集中唯一属于 \(W^I\) 的元素。
2. 每个 \(w\in W\) 唯一地写成
\[
w=u\,v,\qquad u\in W^I,\ v\in W_I,\qquad \ell(w)=\ell(u)+\ell(v).
\]
更强地，对**任意** \(u\in W^I\)、\(v\in W_I\)，都有 \(\ell(uv)=\ell(u)+\ell(v)\)。
3. 对称地，\(w=v'u'\)，\(v'\in W_I\)，\(u'\in{}^IW\)，\(\ell(w)=\ell(v')+\ell(u')\)。
4. 若 \(W_I\) 有限，陪集 \(uW_I\)（\(u\in W^I\)）恰有一个长度最大的元素，即 \(uw_I\)，且 \(\ell(uw_I)=\ell(u)+\ell(w_I)\)（Lusztig 2003 Lemma 9.8、§11.1）。
5. 双陪集（Lusztig 2003 Proposition 9.15）：每个 \(W_K\,a\,W_{K'}\) 有唯一最短元 \(b\)；令 \(J=K\cap bK'b^{-1}\)，则双陪集中每个元素唯一地写成 \(abc\)，\(a\in(W_K)^J\)，\(c\in W_{K'}\)，且 \(\ell(abc)=\ell(a)+\ell(b)+\ell(c)\)。

**Sandwich 的语言**。设 \(I\) 球形，\(w_I\) 是 \(W_I\) 的最长元（[[spherical-subset]]）。由第 2、3 条，对 \(x\in W^I\)、\(y\in{}^IW\) 总有

\[
\ell(xw_I)=\ell(x)+\ell(w_I),\qquad\ell(w_Iy)=\ell(w_I)+\ell(y).
\]

LeanProver 的 sandwich 命题问的是三项是否同时可加：\(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\)。此外 \({}^IW\) 恰是 \(w_I\) 的 cone type：\(\mathcal{T}(w_I)=\{v:\ell(w_Iv)=\ell(w_I)+\ell(v)\}={}^IW\)。

## 直观理解

每个元素都拆成“外面的部分”乘“\(W_I\) 里面的部分”。最短代表 \(u\) 在靠近 \(W_I\) 的那一侧没有 \(I\) 中的下降，所以无论在那一侧乘上 \(W_I\) 的什么元素，都不会发生抵消。

## 例子

- \(A_2\)，\(I=\{s\}\)：左陪集为 \(\{e,s\}\)、\(\{t,ts\}\)、\(\{st,sts\}\)，\(W^I=\{e,t,st\}\)，\({}^IW=\{e,t,ts\}\)，分解 \(ts=t\cdot s\)、\(sts=st\cdot s\)。
- \(A_3\)，\(I=\{s_1,s_2\}\)（\(W_I\cong S_3\)，\(w_I=s_1s_2s_1\)）：\(W^I=\{e,s_3,s_2s_3,s_1s_2s_3\}\)，共 \(24/6=4\) 个。
- 三项不一定可加：同一个 \(A_3\) 例子中取 \(x=s_2s_3\in W^I\)、\(y=s_3s_2\in{}^IW\)，则 \(\ell(xw_I)=\ell(w_Iy)=5\)，但 \(\ell(xw_Iy)=5<2+3+2\)（本页直接计算）。这里 \(\ell(w_I)=3<N(A_3)=6\)，所以不与 sandwich 命题冲突。项目报告 `maximal-spherical-sandwich.md` 在仿射 \(\widetilde C_2\) 中给出了 \(I\) 按包含关系极大、但 \(\ell(w_I)<N(W)\) 时同样失败的例子。

## 在本问题中的作用

- [[sandwich-necessary]] 用这里的语言陈述：若 \(N(W)\) 是 bound，则对 \(\ell(w_I)=N(W)\)、\(x\in W^I\)、\(y\in{}^IW\) 三项可加。证明的出发点是 \(T_{xw_I}=T_xT_{w_I}\)、\(T_{w_Iy}=T_{w_I}T_y\)，从而 \(T_{xw_I}T_{w_Iy}=T_xT_{w_I}^2T_y\)（[[longest-element-square]]）。
- [[sandwich-cone-type]]：\(\mathcal{T}(w_I)={}^IW\)，且 \(x\in W^I\) 时 \(\mathcal{T}(xw_I)\subseteq \mathcal{T}(w_I)\)，于是 sandwich 命题等价于 \(\mathcal{T}(xw_I)=\mathcal{T}(w_I)\)。
- [[lowest-two-sided-cell]]：Shi 在仿射 Weyl 群中刻画的最低双边胞腔正是长度可加的 \(x\cdot w_J\cdot y\) 形状。

## 常见误区

- 记号冲突：Björner–Brenti 把分解写成 \(w=w^J\cdot w_J\)，其中 \(w_J\in W_J\) 是“抛物分量”；而 Chen–Hu 与本站的 \(w_I\) 永远指 \(W_I\) 的最长元。本页把分量记为 \(v\)。
- 方向：\(W^I\) 是左陪集 \(wW_I\) 的最短代表（右侧无 \(I\)-下降），\({}^IW\) 是右陪集 \(W_Iw\) 的最短代表。Lusztig 2003（Lemma 9.7 之后）采用同样的约定。
- 两侧分别可加推不出三项可加，见上面的例子。

## 出处

- Lusztig 2003 Lemma 9.7、Lemma 9.8、§11.1、Proposition 9.15。
- Björner–Brenti 2005 Proposition 2.4.4。
- 项目报告 `maximal-spherical-sandwich.md`（sandwich 命题、cone-type 改写、\(\widetilde C_2\) 例子）。
