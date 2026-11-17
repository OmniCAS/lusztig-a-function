## 定义

设 \((W,S)\) 是 Coxeter 系统，\(\ell\) 为[[length-reduced-word|长度函数]]。对 \(u,w\in W\) 定义

\[
u\le_R w\iff \ell(w)=\ell(u)+\ell(u^{-1}w),\qquad u\le_L w\iff \ell(w)=\ell(wu^{-1})+\ell(u),
\]

分别称为**右弱序**与**左弱序**（right / left weak order）。等价地，\(u\le_R w\) 当且仅当 \(w\) 有一个约化字以 \(u\) 的某个约化字为**前缀**，即存在 \(s_1,\dots,s_k\in S\) 使 \(w=us_1\cdots s_k\) 且 \(\ell(us_1\cdots s_i)=\ell(u)+i\)；\(u\le_L w\) 则对应**后缀**。取逆互换两者：\(u\le_L w\iff u^{-1}\le_R w^{-1}\)。

基本性质（Björner–Brenti 2005 §3.1–3.2）：

1. 两者都是[[poset|偏序]]，以 \(\ell\) 为秩函数分次；\(\le_R\) 的覆盖关系是 \(u\lessdot us\)（\(\ell(us)=\ell(u)+1\)）。
2. 弱序比 [[bruhat-order]] 更严格（可比的元素对更少）：前缀、后缀都是子词，所以 \(u\le_R w\) 或 \(u\le_L w\) 推出 \(u\le w\)，反之不然。
3. \(W\) 有限时，\((W,\le_R)\) 与 \((W,\le_L)\) 都是格，最小元 \(e\)，最大元 \(w_0\)（任何 \(u\) 都满足 \(\ell(w_0)=\ell(u)+\ell(u^{-1}w_0)\)）。一般 \(W\) 上它是 meet 半格，无限时没有最大元。
4. [[descent-set|下降集]]：对 \(s\in S\)，\(s\in D_R(w)\iff ws\le_R w\iff s\le_L w\)，\(s\in D_L(w)\iff s\le_R w\)。
5. 用 Chen–Hu 的[[inversion-set|反演集]] \(N(w)=\{\alpha>0:w\alpha<0\}\)：\(u\le_L w\iff N(u)\subseteq N(w)\)（Björner–Brenti §3.1 的反射集刻画换成根的语言；LeanProver 在 \(S_4\) 中逐对核对）。

## 直观理解

\(u\le_R w\) 说的是：在 Cayley 图里从 \(e\) 只右乘生成元走到 \(w\)，有一条最短路径经过 \(u\)。也就是说 \(w=u\cdot(u^{-1}w)\) 是没有任何抵消的长度可加分解。Bruhat 序允许在约化字的任意位置删字母；弱序只允许整段砍掉后缀（右弱序）或前缀（左弱序）。

Hecke 代数只认这种关系。正权时，\(x\le_R xy\) 推出 \(T_xT_y=T_{xy}\)；反之若 \(\ell(xy)<\ell(x)+\ell(y)\)，展开中必出现带 \(\xi_s\) 的项（正性论证见 [[sandwich-necessary]] 证明第 4 步）。

## 例子

\(A_2=S_3\)，\(s=(12)\)、\(t=(23)\)。下图左为右弱序，右为 Bruhat 序（LeanProver 脚本核对）：

```
      sts                 sts
     /   \               /   \
   st     ts           st     ts
   |       |           | \   / |
   |       |           |  \ /  |
   |       |           |  / \  |
   s       t           s       t
     \   /               \   /
       e                   e
```

右弱序有 6 条覆盖边，是一个六边形，也是格。Bruhat 序多出 \(s<ts\)、\(t<st\) 两条边，共 8 条：\(s\) 是 \(ts\) 的子词，但不是前缀。左弱序恰好含 \(s<ts\)、\(t<st\)，不含 \(s<st\)、\(t<ts\)。

cone type 就是右弱序的上集平移回 \(e\)：\(\{x:s\le_R x\}=\{s,st,sts\}=s\cdot\{e,t,ts\}\)，与 [[cone-types]] 中 \(\mathcal T(s)=\{e,t,ts\}\) 一致。

## 在本问题中的作用

- **陪集代表**：\(u\in W^I\iff u\le_R us\ (\forall s\in I)\iff u\le_R uv\ (\forall v\in W_I)\)。分解 \(w=u\cdot v\)（\(u\in W^I\)，\(v\in W_I\)）中 \(u\le_R w\)，\(v\le_L w\)（[[coset-representatives]]）。
- **cone type**：\(\mathcal T(w)=\{v:w\le_R wv\}\)，所以 \(w\) 在右弱序中的上集恰为 \(w\,\mathcal T(w)\)。
- **sandwich**：\(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\) 当且仅当 \(x\le_R xw_I\le_R xw_Iy\) 是右弱序中的一条链。\(x\in W^I\) 保证第一个不等号，\(y\in{}^IW\) 只保证 \(w_I\le_R w_Iy\)。sandwich 命题问的是第二个不等号，即 \(y\in\mathcal T(xw_I)\)（[[sandwich-cone-type]]）。

为什么用弱序而不用 Bruhat 序：sandwich 的证明先用 \(T_{xw_I}=T_xT_{w_I}\)、\(T_{w_Iy}=T_{w_I}T_y\) 把乘积改写成 \(T_xT_{w_I}^2T_y\)，再利用“\(xw_I\not\le_R xw_Iy\) 时 \(T_{xw_I}T_y\) 必含 \(\xi\) 项”制造超额次数。两步都是 \(a\le_R ab\) 是否成立的问题。Bruhat 关系 \(u\le w\) 不控制 \(\ell(u^{-1}w)\)。例如 \(A_2\) 中 \(s\le ts\)，但 \(T_sT_{s\cdot ts}=T_sT_{sts}=T_{ts}+\xi T_{sts}\ne T_{ts}\)。Bruhat 序在 KL 理论中用来控制支撑（\(r_{y,w}\)、\(p_{y,w}\) 只在 \(y\le w\) 时非零）；长度记账用的是弱序。

## 常见误区

- **记号冲突**：Lusztig 2003 §8 用 \(\le_L,\le_R\) 表示胞腔预序（[[cells]]），与弱序完全不同。
- 左右的叫法各文献不统一。本页沿用 Björner–Brenti：右弱序在右边乘生成元，\(u\le_R w\) 时 \(u\) 是前缀。
- \(x\le_R xw_I\) 与 \(w_I\le_R w_Iy\) 同时成立，推不出 \(xw_I\le_R xw_Iy\)；陪集代表页给出了 \(A_3\) 中的反例。

## 出处

- Björner–Brenti 2005 第 3 章（§3.1 定义与基本性质，§3.2 格性质）。
- Lusztig 2003 §8（胞腔预序记号）。
- 项目报告 `maximal-spherical-sandwich.md`（sandwich 的 cone-type 改写）。
- LeanProver 脚本 `scripts/verify_kl_examples.py`（A₂ 三种 Hasse 图与 cone type；\(S_3\)、\(S_4\) 中的格性质、下降集刻画、反演集刻画）。
