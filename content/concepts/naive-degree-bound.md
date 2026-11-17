## 陈述

对正权 Coxeter 群 \((W,S,L)\) 的任意 \(x,y,z\in W\)，只要 \(f_{x,y,z}\ne0\)，就有

\[
\deg_v f_{x,y,z}\le\min\{L(x),\,L(y)\}.
\]

（Lusztig Lemma 10.4(c) 实际给出更强的 \(\deg_v f_{x,y,z}\le\min\{L(x),L(y),L(z)\}\)。）

## 直观理解

**\(\le L(y)\)**：由 [[deletion-expansion]]，\(\deg_vf_{x,y,z}\) 是某个允许删除序列 \(I\) 的权 \(\operatorname{wt}(I)=\sum_nL(s_{i_n})\)。被删字母是约化字 \(y=s_1\cdots s_k\) 的一部分位置，而 \(L(y)=\sum_{j=1}^kL(s_j)\)，所以 \(\operatorname{wt}(I)\le L(y)\)。

**\(\le L(x)\)**：用反自同构。Hecke 代数有唯一的 \(\mathcal A\)-线性对合反自同构 \(h\mapsto h^\flat\)，满足 \(T_s^\flat=T_s\)，从而 \(T_w^\flat=T_{w^{-1}}\)（二次关系与辫子关系在反转乘积顺序下不变）。对 \(T_xT_y=\sum_zf_{x,y,z}T_z\) 作用 \(\flat\)：

\[
T_{y^{-1}}T_{x^{-1}}=\sum_zf_{x,y,z}\,T_{z^{-1}},\qquad\text{即}\quad f_{x,y,z}=f_{y^{-1},x^{-1},z^{-1}} .
\]

对右边用第一步，得 \(\deg_vf_{x,y,z}\le L(x^{-1})=L(x)\)。

**\(\le L(z)\)** 的来源是迹公式 \(f_{x,y,z}=\tau(T_xT_yT_{z^{-1}})\) 与迹的循环性（Lusztig 10.4）。

## 例子

- **秩 1**：\(f_{s,s,s}=\xi_s\)，次数 \(L(s)=\min\{L(s),L(s)\}\)，界达到。
- **A₂**：\(T_{st}T_{ts}=T_e+\xi T_s+\xi T_{sts}\)，最高次数 1，而 \(\min\{\ell(st),\ell(ts)\}=2\)，界不紧；\(T_{w_0}T_{w_0}\) 中 \(T_{w_0}\) 的系数次数为 \(3=\ell(w_0)\)，界达到。
- **Ã₁**（\(L(s)=a,\ L(t)=b\)）：Lusztig §13.4 的显式公式表明每个 \(f_{x,y,z}\) 只能是 \(0\)、\(1\) 或单个 \(\xi_s\)、\(\xi_t\)，次数 \(\le\max\{a,b\}\)；而 \(\min\{L(x),L(y)\}\) 随长度无限增长。平凡界在这里毫无用处。

## 在本问题中的作用

1. **有限型**：任何 \(y\) 都满足 \(L(y)\le L(w_0)\)，所以 \(\deg f\le L(w_0)=N_L(W)\)，猜想对有限群成立（Lusztig Lemma 13.3，[[finite-type-known]]）。
2. **计算口径**：要在有限盒中检验 \(\deg f\le N(W)\)，必须让 \(\min\{\ell(x),\ell(y)\}\ge N(W)+1\)，否则超出 \(N(W)\) 的次数被本不等式预先排除。例如 Example 5.3 中 \(N(W)=6\)，在 \(\ell(x)\le6\) 的盒中搜索永远看不到 7 次项，那样的运行只能作回归测试（`computational-verification.md` §7，[[exact-verifier]]）。
3. **它不是一致界**：无限群中 \(L(x),L(y)\) 无界，真正的难点是找到不依赖 \(x,y\) 的界（[[boundedness-property]]）。

## 常见误区

不要把“\(\deg f\le L(y)\)”误读为“\(\deg f\le N_L(W)\)”：前者对每个乘积都成立但依赖 \(y\)；后者是 Lusztig 的猜想。

## 出处

- Lusztig 2003, §3.4（反自同构 \(\flat\)）、Lemma 10.4(a)(c)、Lemma 13.3（有限型的 bound）。
- Chen–Hu, arXiv:2503.06432v10, §1.1（“\(W\) 有限时 \(N_L(W)\) 是 bound”，引用 Lusztig Lemma 13.3）。
- 项目报告 `computational-verification.md` §7；`lusztig-strong-conjecture.md` §12。
