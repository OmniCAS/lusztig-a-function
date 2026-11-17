## 陈述

设 \((W,S,L)\) 满足 \(L(s)>0\)，\(I\subseteq S\) 且 \(W_I\) 有限。则

\[
\deg f_{w_I,w_I,w_I}=L(w_I),
\]

更一般地，对所有 \(z\in W_I\) 有 \(\deg f_{w_I,w_I,z}=L(z)\)。因此任何 bound \(N\) 都满足 \(N\ge L(w_I)\)，取遍所有球形 \(I\) 得

\[
N\ge N_L(W).
\]

若 \((W,S,L)\) 有界，由 [[a-function-vs-degree]] 还得 \(\max_z a(z)\ge N_L(W)\)。Chen–Hu §5 开头的表述是：任何 \(a\)-函数上界都 \(\ge N(W)\)。

## 直观理解

取 \(w_I\) 的约化表达式 \(s_1\cdots s_m\)。因为 \(w_I^{-1}=w_I\)，
\[
T_{w_I}T_{w_I}=T_{w_I}T_{s_1}T_{s_2}\cdots T_{s_m}.
\]
用[[deletion-expansion]]逐个右乘。每个 \(s\in I\) 都是 \(w_I\) 的右下降，所以每一步都可以“停留”在 \(w_I\)，得到因子 \(\xi_{s_j}=v^{L(s_j)}-v^{-L(s_j)}\)。全部停留的路径给出 \(\prod_j\xi_{s_j}\cdot T_{w_I}\)，最高次数 \(\sum_jL(s_j)=L(w_I)\)。其他路径至少少一次停留，次数严格更低；而每条路径的贡献都是 \(\xi\) 的乘积，首项系数为 \(+1\)，不会相消。所以这个最高次项留了下来。这就是 [[longest-element-square]] 的内容。

## 例子

**秩 1。** \(T_s^2=T_e+\xi_sT_s\)，\(\deg f_{s,s,s}=L(s)\)。

**\(A_2\)，等参数**（\(\xi=v-v^{-1}\)，\(w_0=sts\)）。逐步展开 \(T_{w_0}T_sT_tT_s\) 得
\[
T_{w_0}^2=(\xi^3+\xi)\,T_{w_0}+\xi^2\,(T_{st}+T_{ts})+\xi\,(T_s+T_t)+T_e .
\]
\(T_{w_0}\) 的系数次数为 \(3=N(A_2)\)；\(\xi^3\) 来自全部停留的路径；另一个 \(\xi\) 来自只停留一次的路径：第一步从 \(w_0\) 走到 \(st\)，第二步在 \(st\) 处停留，第三步升长回到 \(sts=w_0\)。

**\(B_2\)，\(L(s)=a\)，\(L(t)=b\)。** \(\deg f_{w_0,w_0,w_0}=2a+2b=N_L(B_2)\)。

## 在本问题中的作用

- 它说明 [[lusztig-conjecture-13-4]] 若成立就是最优的：最小 bound 恰为 \(N_L(W)\)。猜想因此等价于“最小 bound \(=N_L(W)\)”。
- LeanProver [[sandwich-necessary|sandwich 必要条件]]的证明把 \(T_{xw_I}T_{w_Iy}=T_xT_{w_I}^2T_y\) 中这条最高次路径与一次额外停留拼接，得到次数 \(\ge L(w_I)+1\) 的系数。
- 由于 \(N'_L(W)\) 是 bound，它推出 \(N'_L(W)\ge N_L(W)\)。

## 常见误区

- 这是下界。某个 \(f\) 达到 \(N_L(W)\) 不说明其他 \(f\) 不超过它；后者才是猜想。
- “不会相消”依赖标准基结构常数是 \(\xi_s\) 的非负整系数多项式。KL 结构常数在不等参数时没有这种正性。
- 只有 \(W_I\) 有限才有 \(w_I\)；按包含关系极大但未达到最大值的 \(I\) 给出的 \(L(w_I)+1\) 不一定越过 \(N_L(W)\)。

## 出处

- Lusztig 2003（arXiv v2）Lemma 10.4(c)，Lemma 13.3，Prop. 13.8。
- Li–Shi 2019 Lemma 2.1(2)–(3)；Shi–Yang 2016 式 (3.5.2)–(3.5.3) 与 Lemma 3.6。
- Chen–Hu v10 §5 开头。
- 项目报告 `lusztig-strong-conjecture.md` §4，`maximal-spherical-sandwich.md`“必要性证明”。
