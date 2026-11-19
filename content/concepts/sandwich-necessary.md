## 陈述

设 \((W,S)\) 是有限秩 Coxeter 系统，取等参数 \(L=\ell\)，记
\[
N(W)=\max\{\ell(w_I): I\subseteq S,\ W_I\text{ 有限}\}.
\]
对 \(I\subseteq S\)，记 \(W^I=\{x\in W:\ell(xs)>\ell(x)\ \forall s\in I\}\) 为最短左陪集代表，\({}^IW=\{y\in W:\ell(sy)>\ell(y)\ \forall s\in I\}\) 为最短右陪集代表（见 [[coset-representatives]]）。对球形 \(I\)，它们也可以只用 \(w_I\) 写出：
\[
W^I=\{x\in W:\ell(xw_I)=\ell(x)+\ell(w_I)\},\qquad {}^IW=\{y\in W:\ell(w_Iy)=\ell(w_I)+\ell(y)\}.
\]
理由：若 \(x\) 没有落在 \(I\) 中的右下降，则对一切 \(u\in W_I\) 有 \(\ell(xu)=\ell(x)+\ell(u)\)，取 \(u=w_I\) 即可；反之若某个 \(s\in I\) 满足 \(\ell(xs)<\ell(x)\)，由 \(\ell(sw_I)=\ell(w_I)-1\) 得 \(\ell(xw_I)=\ell(xs\cdot sw_I)\le\ell(x)+\ell(w_I)-2\)。\({}^IW\) 同理。

**定理（LeanProver）。** 若 \(N(W)\) 是 \((W,S,\ell)\) 的一个 bound，即对所有 \(a,b,z\in W\) 都有 \(\deg_v f_{a,b,z}\le N(W)\)，则对每个满足 \(\ell(w_I)=N(W)\) 的球形子集 \(I\)，以及所有 \(x\in W^I\)、\(y\in{}^IW\)，都有
\[
\boxed{\ \ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y).\ }
\]

结论中的长度可加性本身叫**最大球形 sandwich 命题**。上面的定理说的是：等参数的 [[lusztig-conjecture-13-4]] 推出 sandwich 命题。Conjecture 13.4 现已被证明（Tang 的预印本，本站 Lean 形式化验证），所以 sandwich 命题对一切有限秩 Coxeter 系统成立（[[sandwich-open-question]]）。

### 证明

记 \(w=w_I\)，\(N=\ell(w)=N(W)\)，\(\xi=v-v^{-1}\)。等参数时二次关系是 \(T_s^2=1+\xi T_s\)。

1. **正性。** 由 [[hecke-multiplication-rule]] 归纳，任意 \(T_aT_b\) 展开后每个系数都属于 \(\mathbb N[\xi]\)，即 \(\xi\) 的非负整系数多项式。\(\xi^k\) 的 \(v\)-首项是 \(v^k\)、系数为 \(+1\)，非负组合不会抵消首项，所以 \(\deg_v f\) 就等于 \(f\) 作为 \(\xi\) 多项式的次数。
2. **\(T_w^2\) 的首项。** 取约化字 \(w=s_1\cdots s_N\)，则 \(T_wT_w=T_wT_{s_1}\cdots T_{s_N}\)。每个 \(s_j\in I\) 都是 \(w\) 的右下降，所以每步都有 \(T_wT_{s_j}=T_{ws_j}+\xi T_w\)。每步都取停留分支，得到项 \(\xi^NT_w\)。因此 \(T_w^2=\xi^NT_w+R\)，其中 \(R\) 的系数也都在 \(\mathbb N[\xi]\) 中（见 [[longest-element-square]]）。
3. **两侧可加。** \(x\in W^I\) 推出 \(\ell(xw)=\ell(x)+\ell(w)\)，所以 \(T_{xw}=T_xT_w\)；同理 \(T_{wy}=T_wT_y\)。于是
\[
T_{xw}T_{wy}=T_xT_w^2T_y=\xi^N\,T_{xw}T_y+T_xRT_y.
\]
4. **制造 \(N+1\) 次项。** 假设 \(\ell(xwy)<\ell(xw)+\ell(y)\)。取约化字 \(y=t_1\cdots t_k\)，沿“每步都移动”的路径计算 \(T_{xw}T_{t_1}\cdots T_{t_k}\)。如果每一步都升长，就会得到 \(\ell(xwy)=\ell(xw)+k\)，矛盾。所以存在第一个 \(j\)，使 \(g=xw\,t_1\cdots t_{j-1}\) 满足 \(\ell(gt_j)<\ell(g)\)。在这一步改选停留分支 \(\xi T_g\)，之后每步任取一个分支，就得到某个 \(T_z\)，它在 \(T_{xw}T_y\) 中的系数含有 \(\xi\)-次数 \(\ge1\) 的单项。乘以 \(\xi^N\) 后，\(T_{xw}T_{wy}\) 中 \(T_z\) 的系数含有 \(\xi\)-次数 \(\ge N+1\) 的单项；其余贡献都在 \(\mathbb N[\xi]\) 中，无法抵消。由第 1 步，\(\deg_v f_{xw,wy,z}\ge N(W)+1\)，与 \(N(W)\) 是 bound 矛盾。\(\square\)

### 一般的权

同样的论证对任意正权函数 \(L\) 成立，只要把 \(\xi\) 换成 \(\xi_s=v^{L(s)}-v^{-L(s)}\)：

- 二次关系是 \(T_s^2=1+\xi_sT_s\)，所以展开后的系数属于 \(\mathbb N[\xi_s:s\in S]\)。单项 \(\prod_s\xi_s^{k_s}\) 的 \(v\)-首项是 \(v^{\sum_sk_sL(s)}\)，系数为 \(+1\)，非负组合仍不会抵消首项。
- 第 2 步的项 \(\xi_{s_1}\cdots\xi_{s_N}T_w\) 的次数是 \(L(w_I)\)。第 4 步多停留的一次再贡献 \(L(t_j)\ge1\)，所以得到次数至少为 \(L(w_I)+1\) 的项。

**结论。** 若 \(W_I\) 有限，且 \(L(w_I)\) 是 \((W,S,L)\) 的一个界（这时必有 \(L(w_I)=N_L(W)\)），则对所有 \(x\in W^I\)、\(y\in{}^IW\)，都有 \(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\)。

- 论证只涉及有限多个生成元，所以 \(S\) 无限时也成立。
- 加上[[sharp-bound-theorem|最优界]]：对每个正权 \(L\) 和每个满足 \(L(w_I)=N_L(W)\) 的 \(I\)，结论都成立。因此，只要 \(I\) 在某个正权下达到最大，它的 sandwich 就是长度可加的。
- 这一形式已在 Lean 里证明并由 comparator 认证：`sandwich_of_isBound` 与 `sandwich`，不假设 \(S\) 有限（[形式化条目](#/lean/item/ext-sandwich)）。

### 两个不能省略的限定

**1. \(I\) 必须达到 \(N(W)\)。** 第 4 步只给出 \(\ell(w_I)+1\) 次的项。当 \(\ell(w_I)<N(W)\) 时，这个次数可能仍未越过猜想界，所以“\(I\) 按包含关系极大”不能替代“\(\ell(w_I)=N(W)\)”。仿射 \(\widetilde C_2\) 中就有反例：取 \(m_{12}=m_{23}=4\)、\(m_{13}=2\)，令 \(I=\{1,3\}\)。\(I\) 按包含关系极大（再加 \(s_2\) 就是整个无限群），但 \(\ell(w_I)=2<N(W)=4\)（\(\{1,2\}\) 与 \(\{2,3\}\) 都是 \(B_2\)）。取
\[
x=s_2s_1s_2,\qquad w_I=s_3s_1,\qquad y=s_2s_3s_2,
\]
则 \(\ell(xw_I)=5\)、\(\ell(w_Iy)=5\)，但 \(\ell(xw_Iy)=6<3+2+3\)。

**2. 必要不充分。** 即使所有最大球形 sandwich 都长度可加，也只排除了一种制造高次项的机制，即“\(T_{w_I}^2\) 的满额首项再加一次删除”。一般删除路径可能在几个较小的球形局部块之间累积次数，所以不能由 sandwich 命题单独推出 Conjecture 13.4。

## 直观理解

在有限抛物子群内部，\(T_{w_I}T_{w_I}\) 是最“贵”的乘积：它的首项已经用掉了全部预算 \(N(W)\)（这正是 [[nlw-lower-bound]] 的论证）。把 \(w_I\) 夹在 \(x\) 与 \(y\) 之间时，左右两侧都和 \(w_I\) 长度可加；如果整体还会缩短，就多出一次删除，预算超支。所以猜想要求最大的 \(w_I\) 像一堵墙，长度的抵消不能穿过它。

这与仿射 Weyl 群中 Shi 关于 [[lowest-two-sided-cell]] 的结果形状相同：那里 \(a\) 取最大值的元素恰为长度可加的 \(x\cdot w_J\cdot y\)。

## 例子

无限二面体群 \(W=\langle s,t\rangle\)（\(m_{st}=\infty\)）中 \(N(W)=1\)。取 \(I=\{s\}\)，\(w_I=s\)。\(W^I\) 是约化字不以 \(s\) 结尾的元素，\({}^IW\) 是不以 \(s\) 开头的元素，所以 \(xsy\) 总是交错字、总是约化的，sandwich 成立。

用 \(x=y=t\) 验证证明中的计算：
\[
T_{ts}T_{st}=T_tT_s^2T_t=T_tT_t+\xi\,T_{ts}T_t=1+\xi T_t+\xi T_{tst},
\]
最高次数是 \(1=N(W)\)。其中 \(\xi T_{tst}\) 就是第 3 步里的 \(\xi^N T_{xw}T_y\)；因为 \(ts\cdot t\) 长度可加，没有出现第二个 \(\xi\)。

## 在本问题中的作用

- 它把关于全部 Hecke 乘积的 Conjecture 13.4 变成一个只涉及长度的 Coxeter 组合条件。任何 sandwich 反例都会给出一个显式的猜想反例 \((xw_I,\,w_Iy,\,z)\)，其次数 \(\ge N(W)+1\)，可以独立复核。
- 它是 LeanProver 研究线的起点：先改写成 [[sandwich-cone-type]]，再用有限自动机判定（[[sandwich-language-certificate]]、[[rank4-frontier]]），最后在 [[large-label-tail]] 中尝试对参数一致地证明。
- 反过来用：凡是文献已证明 \(N(W)\) 是 bound 的图类（完全图、无标号 3、秩 3），sandwich 命题自动成立。这是 [[literature-coverage]] 与 [[parabolic-heredity]] 的基础。

## 常见误区

- sandwich 命题不是 Conjecture 13.4 的等价形式，只是必要条件。
- 若有多个 \(I\) 都达到 \(N(W)\)（例如 Example 5.3 的 \(I_2(6)\) 与 \(A_3\)），每个都要分别检查。
- 项目报告只写了等参数版本。同样的论证对一般正权 \(L\) 给出：若 \(N_L(W)\) 是 bound 且 \(L(w_I)=N_L(W)\)，则同样长度可加，因为多出的停留贡献 \(L(t)\ge1\)。这一条是本页补充，未见于项目报告。

## 出处

- 研究仓库报告 `reports/maximal-spherical-sandwich.md`（Q8：候选命题、必要性证明、两个限定、\(\widetilde C_2\) 边界例）
- 研究仓库报告 `reports/lusztig-strong-conjecture.md` §4（\(T_{w_I}\) 首项不被抵消的论证）
- 主项目 `memory.md`，“Current direction”一节
- Lusztig 2003 §13.4（候选界 \(N_L(W)\)）与 Proposition 13.8（有限群中 \(a(w_0)=L(w_0)\)，即下界的来源）
