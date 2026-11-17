## 陈述

令 \(\tau(X)\) 为 \(X\in\mathcal H\) 中 \(T_e\) 的系数。则 \(X\) 中 \(T_x\) 的系数等于 \(\tau(T_{x^{-1}}X)\)，并且

\[
\tau(XY)=\tau(YX).
\]

由此得到[[structure-constants-f|结构常数]]的对称性

\[
f_{x,y,z}=f_{y,z^{-1},x^{-1}}=f_{x^{-1},z,y}.
\]

设 \(D\) 是所有 \(f_{x,y,z}\) 的最大次数（它存在，由 Chen–Hu 的 Theorem 1.3，见 [[chen-hu-main-theorem]]）。**Tang 2026 Lemma 2.2**：若某个 \(f_{x,y,z}\) 的次数是 \(D\)，则有 \(a\in W\) 使**闭系数** \(f_{a,y,y}\) 的次数也是 \(D\)。

**证明。** 比较 \(T_{x^{-1}}(T_xT_y)=(T_{x^{-1}}T_x)T_y\) 两边 \(T_y\) 的系数。左边是 \(\sum_zf_{x,y,z}f_{x^{-1},z,y}\)，由对称性 \(f_{x^{-1},z,y}=f_{x,y,z}\)；右边是 \(\sum_af_{x^{-1},x,a}f_{a,y,y}\)：

\[
\sum_zf_{x,y,z}^{\,2}=\sum_af_{x^{-1},x,a}\,f_{a,y,y}.
\]

由[[degree-no-cancellation|次数不相消]]，左边的次数恰是 \(2D\)。右边每一项的次数至多 \(D+D\)，而且右边也不相消，所以某一项的两个因子的次数都是 \(D\)。∎

## 直观理解

“闭”指第二、第三个下标相同：在[[fold-paths|折叠路径]]的语言里，它是一条从 \(y\) 出发又回到 \(y\) 的路径。闭路径可以首尾相接：把 \(T_a\) 作用 \(K\) 次，就是把同一条路径走 \(K\) 遍。证明的最后一步正是这样比较 \(K\) 次幂的次数（[[parabolic-compression]]），所以一开始就要把最大次数挪到一个闭系数上。Lemma 2.2 做的事是：保留 \(y\)，只换掉第一个下标。

## 例子

**验证恒等式。** \(A_2\)，\(L=\ell\)，\(x=y=s\)，\(\xi=v-v^{-1}\)。\(T_sT_s=1+\xi T_s\)，所以 \(f_{s,s,e}=1\)，\(f_{s,s,s}=\xi\)。左边 \(f_{s,s,e}^2+f_{s,s,s}^2=1+\xi^2\)；右边 \(f_{s,s,e}f_{e,s,s}+f_{s,s,s}f_{s,s,s}=1+\xi^2\)。两边相同。

**最大次数在闭系数上。** 在 \(A_2\) 中 \(D=3\)，由 \(f_{w_0,w_0,w_0}=\xi^3+\xi\) 达到，它本身就是闭的。在无限二面体群 \(\widetilde A_1\) 中 \(D=1\)，由 \(f_{s,s,s}=\xi\) 达到。

## 在本问题中的作用

这是证明的起点。取 \(D\) 为最大次数，取一个闭系数 \(f_{a,y,y}\) 达到 \(D\)，并且取 \(y\) **尽量短**。\(y\) 的极小性后面要用两次：[[boundary-fold-roots|边界根都是折叠根]]和[[parabolic-compression|抛物压缩]]里的满支撑引理。

对称性还在 [[maximal-path-cone|Lemma 4.1]] 中用来把一个方向的论证翻到另一个方向。Lean 条目：[sharp-trace](#/lean/item/sharp-trace)（迹与对称性）、[sharp-reduction](#/lean/item/sharp-reduction)（Lemma 2.2 与归约）。

## 常见误区

- \(D\) 是“实际达到的最大次数”，也是最小的界。它的存在要用 Chen–Hu 的定理；Tang 的证明不重新证明“有界”。
- 闭系数 \(f_{a,y,y}\) 里的 \(a\) 一般不是原来的 \(x\)。

## 出处

- Tang 2026 §2、Lemma 2.2。
- Lean：`LusztigBound/Sharp/Trace.lean`、`LusztigBound/Sharp/Reduction.lean`。
