## 陈述

设 \(I\subseteq S\) 是 [[spherical-subset|球形子集]]，\(w_I\) 为 \(W_I\) 的最长元，\(N=\ell(w_I)\)，取约化表达式 \(w_I=s_1\cdots s_N\)。在

\[
T_{w_I}T_{w_I}=\sum_{z}f_{w_I,w_I,z}\,T_z
\]

中：

1. 每个系数都是 \(\xi_s=v^{L(s)}-v^{-L(s)}\) 的非负整系数多项式；
2. \(f_{w_I,w_I,w_I}\) 含单项式 \(\xi_{s_1}\xi_{s_2}\cdots\xi_{s_N}\)，系数为 1；其余所有系数中的单项式都含更少的 \(\xi\) 因子；
3. 因此 \(\deg_vf_{w_I,w_I,w_I}=L(w_I)\)，首项为 \(v^{L(w_I)}\)，且其余 \(f_{w_I,w_I,z}\) 的次数都 \(<L(w_I)\)。

推论：任何 bound \(N_0\) 都满足 \(N_0\ge L(w_I)\)；对所有球形 \(I\) 取最大，得 \(N_0\ge N_L(W)\)（[[nlw-lower-bound]]）。

## 直观理解

先看最小的情形。秩 1 时 \(T_s^2=T_e+\xi_sT_s\)：\(T_s\) 的系数恰为 \(\xi_s\)，次数 \(L(s)\)，来自唯一一次“删除”。A₂ 中 \(T_{sts}^2\) 里 \(T_{sts}\) 的系数是 \(\xi^3+\xi\)（下面的例子逐步算出），\(\xi^3\) 来自三个字母全部删除。

一般情形的证明是同样的一次 [[deletion-expansion]]。注意 \(w_I^{-1}=w_I\)，且 \(w_I\) 的右下降集恰为 \(I\)，所以每个 \(s_j\in I\) 都是 \(w_I\) 的右下降。展开 \(T_{w_I}T_{s_1}\cdots T_{s_N}\) 时，只要当前元素仍是 \(w_I\)，下一个字母就降长，因而“删除”支总是可选。**全部删除**的路径始终停在 \(w_I\)，贡献 \(\xi_{s_1}\cdots\xi_{s_N}T_{w_I}\)，\(v\)-次数为 \(\sum_jL(s_j)=L(w_I)\)。它是唯一删除了全部 \(N\) 个字母的路径；其他路径只删掉真子集，由 \(L(s)>0\) 次数严格更小。各 \(\xi_I\) 首项系数为 \(+1\)，不会相消。

所以 \(N_L(W)\) 是“有限抛物子群强迫出现”的次数：无论 \(W\) 多大，只要含有有限 \(W_I\)，它的 Hecke 代数里就有这个次数。

## 例子

**秩 1**：\(T_s^2=T_e+\xi_sT_s\)，\(f_{s,s,s}=\xi_s\)，次数 \(L(s)\)；\(N_L(W)=L(s)\) 是 bound 且被达到。

**A₂**（等参数，\(\xi=v-v^{-1}\)）：沿 \(y=s\cdot t\cdot s\) 逐步右乘，状态依次为

\[
\{sts:1\}\ \to\ \{st:1,\ sts:\xi\}\ \to\ \{s:1,\ st:\xi,\ ts:\xi,\ sts:\xi^2\}
\]

（第二步用到 \(sts\cdot t=ts\)），最后一步得到

\[
T_{sts}^2=T_e+\xi(T_s+T_t)+\xi^2(T_{st}+T_{ts})+(\xi^3+\xi)\,T_{sts}.
\]

\(T_{sts}\) 的系数 \(\xi^3+\xi\) 中，\(\xi^3\) 来自三步全删，\(\xi\) 来自“保留、删除、保留”。首项 \(v^3\)，次数 \(3=\ell(w_0)\)；其他系数次数 \(\le2\)。用一维表示 \(T_s\mapsto v\)（或 \(T_s\mapsto-v^{-1}\)）代入可验证两边相等。

```widget folds
group: A2
mode: chenhu
x: sts
y: sts
path: FFF
all: true
caption: 图：沿 \(y=s\cdot t\cdot s\) 逐步右乘 \(T_{w_0}\)。初始是三步全删的路径，它停在 \(w_0\)，贡献 \(\xi^3T_{w_0}\)；“全部路径”合并出上面的 \(T_{sts}^2\)。换成 \(B_2\) 可以设不等参数。
```

**不等参数**：I₂(4) 中 \(L(s)=a,\ L(t)=b\)，\(w_0=stst\)，全删路径贡献 \(\xi_s^2\xi_t^2\)，次数 \(2a+2b=L(w_0)\)。

## 在本问题中的作用

- **最优界的下界**：它说明 Lusztig Conjecture 13.4 中的 \(N_L(W)\) 不能再小，猜想断言的正是“这个被强迫的次数已经足够”（[[lusztig-conjecture-13-4]]）。
- **sandwich 必要条件**：设等参数且 \(\ell(w_I)=N(W)\)，\(x\in W^I\)、\(y\in{}^IW\)。则 \(T_{xw_I}T_{w_Iy}=T_xT_{w_I}^2T_y\)。若 \(\ell(xw_Iy)<\ell(x)+\ell(w_I)+\ell(y)\)，展开 \(T_{xw_I}T_y\) 时必有某步降长，选择删除支多得一个 \(\xi\) 因子；与 \(T_{w_I}^2\) 中的 \(\xi^NT_{w_I}\) 结合，在 \(T_{xw_I}T_{w_Iy}\) 中产生次数至少 \(N(W)+1\) 的系数，由正性不会被抵消。所以若 \(N(W)\) 是 bound，sandwich 必须长度可加（[[sandwich-necessary]]）。

## 常见误区

- 被强迫的是 \(T_{w_I}\) 的系数，不是 \(T_e\) 的系数（后者是 1）。
- \(f_{w_I,w_I,w_I}\) 不只是 \(\xi^N\)，还有低次项（A₂ 中为 \(\xi^3+\xi\)）；论证只需要首项。
- 这里给出的是下界；它不说明 \(N_L(W)\) 是上界。

## 出处

- 项目报告 `lusztig-strong-conjecture.md` §4–5（全删路径与下界）；`maximal-spherical-sandwich.md`“必要性证明”。
- Chen–Hu, arXiv:2503.06432v10, §5 开头（“任何 \(a\)-函数上界 \(\ge N(W)\)”）。
- Lusztig 2003, §13.4（猜想）；Proposition 13.8（有限型 \(a(w_0)=L(w_0)\)，KL 基侧的对应现象）。
