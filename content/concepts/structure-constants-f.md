## 定义

在 [[hecke-algebra]] \(\mathcal{H}\) 中，对 \(x,y\in W\) 把 \(T_xT_y\) 按标准基展开：

\[
T_xT_y=\sum_{z\in W}f_{x,y,z}\,T_z,\qquad f_{x,y,z}\in\mathcal{A}=\mathbb{Z}[v,v^{-1}],
\]

对固定的 \(x,y\) 只有有限多个 \(z\) 使 \(f_{x,y,z}\ne0\)。这些 \(f_{x,y,z}\) 就是标准基 \(\{T_w\}\) 的[[algebra-structure-constants|结构常数]]。记 \(\deg f\) 为 \(f\) 中 \(v\) 的最高次数（[[laurent-polynomial]]）。

基本性质：

1. \(f_{x,e,z}=f_{e,x,z}=\delta_{x,z}\)；若 \(\ell(xy)=\ell(x)+\ell(y)\)，则 \(f_{x,y,z}=\delta_{z,xy}\)。
2. \(f_{x,y,z}\ne0\Rightarrow\ell(z)\le\ell(x)+\ell(y)\)（Lusztig 13.1(f)）。
3. 对称性：\(f_{x,y,z}=f_{y^{-1},x^{-1},z^{-1}}\)（用反自同构 \(T_w\mapsto T_{w^{-1}}\)）。
4. 迹公式：令 \(\tau(T_w)=\delta_{w,e}\)，则 \(f_{x,y,z}=\tau(T_xT_yT_{z^{-1}})\)（Lusztig 10.4(a)）。
5. 正性：把 \(\xi_s=v^{L(s)}-v^{-L(s)}\) 视为形式变量（共轭的 \(s\) 取同一变量），\(f_{x,y,z}\) 是 \(\xi_s\) 的非负整系数多项式（Chen–Hu 附录 B 开头即这样看待 \(f_z\)）。

## 直观理解

\(f_{x,y,z}\) 记录“\(T_x\) 乘 \(T_y\) 时，有多少种方式、以什么代价落到 \(T_z\)”。由 [[deletion-expansion]]，它等于所有到达 \(z\) 的删除路径的权 \(\xi_I\) 之和；每个 \(\xi_I\) 的首项系数都是 \(+1\)，所以

\[
\deg f_{x,y,z}=\max\Big\{\textstyle\sum_{n}L(s_{i_n}) : I\ \text{为到达}\ z\ \text{的允许删除序列}\Big\}.
\]

有界性问题问的就是这个最大值能否被一个只依赖 \((W,S,L)\) 的常数控制。

## 例子

**秩 1**：\(T_sT_s=T_e+\xi_sT_s\)，所以 \(f_{s,s,e}=1\)，\(f_{s,s,s}=\xi_s\)，次数 \(L(s)\)。

**A₂**（等参数，\(\xi=v-v^{-1}\)）：

\[
T_{st}T_{ts}=T_e+\xi\,T_s+\xi\,T_{sts},
\]

即 \(f_{st,ts,e}=1\)，\(f_{st,ts,s}=f_{st,ts,sts}=\xi\)，其余为 0（逐步推导见删除展开一节的例子 (3)）。又

\[
T_{sts}T_{sts}=T_e+\xi(T_s+T_t)+\xi^2(T_{st}+T_{ts})+(\xi^3+\xi)\,T_{sts},
\]

故 \(f_{w_0,w_0,w_0}=\xi^3+\xi\)，次数 \(3=\ell(w_0)\)（见 [[longest-element-square]]）。可以用一维表示 \(T_s\mapsto v\) 检验：右边化为 \(v^6\)。

## 在本问题中的作用

[[boundedness-property]] 就是对它们的统一次数界：\(N\) 是 bound 当且仅当对所有 \(x,y,z\) 有 \(v^{-N}f_{x,y,z}\in\mathbb{Z}[v^{-1}]\)。Lusztig Conjecture 13.4 断言 \(N_L(W)\) 是 bound；Chen–Hu 证明存在 bound \(N'(W)L_m\)。KL 结构常数 \(h_{x,y,z}\) 的次数界可以从 \(f\) 的次数界推出（Lusztig 13.5，见 [[kl-structure-constants]]）。

## 常见误区

- \(\deg\) 指最高次数；\(f\) 也有负次数项（如 \(\xi=v-v^{-1}\)），有界性只关心正的一端。
- 第 5 条的“多项式”是相对形式变量 \(\xi_s\) 而言；代入具体权后不同的 \(\xi_s\) 之间可能有代数关系，但首项系数为正这一点不受影响。

## 出处

- Lusztig 2003, §13.1（定义与性质 (f)）、Lemma 10.4(a)（迹公式）、§3.4（反自同构 \(\flat\)）。
- Chen–Hu, arXiv:2503.06432v10, 式 (1.1)；附录 B 开头。
- 项目报告 `definitions-and-theorems.md` 定义 5；`lusztig-strong-conjecture.md` §6。
