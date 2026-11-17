## 内容

固定 \(x,y\in W\) 与 \(y\) 的一个约化表达式 \(y=s_1s_2\cdots s_k\)。把

\[
T_xT_y=T_x\,T_{s_1}T_{s_2}\cdots T_{s_k}
\]

从左到右逐个右乘 \(T_{s_j}\)。每一步的当前状态是若干“系数 \(\times\) 标准基元素 \(T_u\)”之和；对每一项按 [[hecke-multiplication-rule]] 处理字母 \(s=s_j\)：

- 若 \(us>u\)（升长）：只有一支，\(u\to us\)，系数不变——**保留**字母 \(s_j\)；
- 若 \(us<u\)（降长）：分叉为两支——**保留**：\(u\to us\)，系数不变；**删除**（也叫停留）：\(u\to u\)，系数乘以 \(\xi_{s_j}=v^{L(s_j)}-v^{-L(s_j)}\)。

记被删除的位置为 \(I=\{i_1<\cdots<i_p\}\)，令

\[
z_I=x\,s_1\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_p}}\cdots s_k,\qquad \xi_I=\prod_{n=1}^{p}\xi_{s_{i_n}} .
\]

对 \(k\) 归纳即得 Chen–Hu 式 (1.2)：

\[
T_xT_y=\sum_I\xi_I\,T_{z_I},
\]

其中 \(I\) 取遍满足**降长条件** (1.3) 的序列：对每个 \(n=1,\dots,p\)，删除第 \(i_n\) 个字母时的当前元素 \(u_n=x\,s_1\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_{n-1}}}\cdots s_{i_n-1}\) 满足 \(u_ns_{i_n}<u_n\)。

三个直接推论：

1. **正性**：\(f_{x,y,z}=\sum_{I:\,z_I=z}\xi_I\) 是 \(\xi_s\) 的非负整系数多项式（[[structure-constants-f]]）。
2. **次数公式**：\(\deg_v\xi_I=\sum_nL(s_{i_n})=:\operatorname{wt}(I)\)，首项系数为 \(+1\)。不同 \(I\) 的首项不会相消，所以
\[
\deg_v f_{x,y,z}=\max\{\operatorname{wt}(I) : I\ \text{允许},\ z_I=z\}.
\]
3. **粗估**：\(\operatorname{wt}(I)\le pL_m\)。等参数时次数恰为最大删除数 \(p\)。

## 直观理解

把 \(y\) 的约化字想成一串指令。走到某一步若这条指令“往回走”（降长），你可以照做，也可以**跳过它**并付出一个因子 \(\xi_s\)。最终的 \(T_z\) 是“执行了未被跳过的指令”的结果，次数等于被跳过字母的权之和。于是有界性问题变成一个纯组合问题：**能被合法跳过的字母，权和能有多大？**

难点在于降长条件是**动态**的：某位置能否删除，取决于此前删掉了哪些字母，而不是原来的前缀 \(xs_1\cdots s_{i-1}\)。下面的例子会看到这一点。

## 例子

A₂，等参数，\(\xi=v-v^{-1}\)。

**(1) \(T_sT_s\)**：\(x=s\)，\(y=s\)。\(s\cdot s=e<s\)，分叉：保留得 \(T_e\)，删除得 \(\xi T_s\)。所以 \(T_sT_s=T_e+\xi T_s\)。

**(2) \(T_{sts}T_s\)**：\(sts\cdot s=st<sts\)，分叉：\(T_{sts}T_s=T_{st}+\xi\,T_{sts}\)。

**(3) \(T_{st}T_{ts}\)**：\(x=st\)，\(y=ts\)，\(s_1=t\)，\(s_2=s\)。

- 第 1 步（字母 \(t\)）：\(st\cdot t=s<st\)，分叉为 \(\{s:1\}\)（保留）与 \(\{st:\xi\}\)（删除位置 1）。
- 第 2 步（字母 \(s\)）：
  - 从 \(s\)：\(s\cdot s=e<s\)，分叉为 \(\{e:1\}\)（保留）与 \(\{s:\xi\}\)（删除位置 2）；
  - 从 \(st\)：\(st\cdot s=sts>st\)，升长，只能保留，得 \(\{sts:\xi\}\)。

合起来

\[
T_{st}T_{ts}=T_e+\xi\,T_s+\xi\,T_{sts},
\]

三项分别对应 \(I=\varnothing\)、\(I=\{2\}\)、\(I=\{1\}\)。注意 \(I=\{1,2\}\) **不允许**：位置 2 单独可删，但删掉位置 1 后当前元素是 \(st\)，而 \(st\cdot s\) 升长。这就是降长条件的动态性。最大删除数为 1，而 \(\ell(y)=2\)。

```widget folds
group: A2
mode: chenhu
x: st
y: ts
path: F
all: true
caption: 图：Chen–Hu 的画法，状态 \(u\) 就是房间 \(uC\)，右乘一个字母就是跨过它的一面墙。初始是删去位置 1 之后：在当前元素 \(st\) 处，字母 \(s\) 的墙背向 \(C\)，只能保留，这正是 \(I=\{1,2\}\) 不允许的原因。下面列出全部三条路径与上式的三项。
```

**(4)** 同样的方法给出 \(T_{sts}T_{sts}\) 中 \(T_{sts}\) 的系数为 \(\xi^3+\xi\)：\(\xi^3\) 来自三步全删，\(\xi\) 来自“保留、删除、保留”（见 [[longest-element-square]]）。

## 在本问题中的作用

Tang 的最优界证明用它的左乘镜像：沿 \(a\) 的约化字左乘，“删除”变成“折叠”（[[fold-paths]]）。

这是 Chen–Hu 证明的出发点（§1.2）：由次数公式，只需证明所有允许删除序列的长度 \(p\) 有统一上界。Theorem 1.4 把每个满足 (1.3) 的删除序列送到一个大小为 \(p\) 的相交集（[[chen-hu-thm-1-4]]），Theorem 1.5 说相交集大小有界，合起来得 bound \(N'(W)L_m\)。几何上，第 \(n\) 次删除对应 gallery \(xC\to\cdots\to xyC\) 在第 \(i_n\) 步穿过的墙 \(H_n\)，条件 (1.3) 等价于 Lemma 2.15 的分隔关系（[[deletion-sequence]]、[[chamber-path]]）。附录 A 把 \(z_I\) 写成 \(xt_{i_1}\cdots t_{i_p}y\)，其中 \(t_i=s_1\cdots s_{i-1}s_is_{i-1}\cdots s_1\)，(1.3) 变成 Bruhat 序中的递增路径（[[appendix-a-bruhat-paths]]）；附录 B 对 \(\ell(y)\) 归纳，直接追踪每项 \(f_zT_z\)。

LeanProver 的强猜想研究也以它为准：Lusztig 猜想等价于“每个允许删除序列满足 \(\operatorname{wt}(I)\le N_L(W)\)”（`lusztig-strong-conjecture.md` §6），精确验证器与有限状态证书都只追踪删除分支（[[exact-verifier]]）。

## 常见误区

- “删除”是停在原地并乘 \(\xi_s\)，不是向下走一步；向下走的是“保留”支。
- 降长条件看当前元素（已删去之前的字母），不看原前缀。
- 同一个 \(z\) 可由多条路径到达，系数相加，永不相消；但不同路径的最高次数可能不同，次数取最大值。
- 允许的 \(I\) 依赖于所选的约化表达式，但最终的 \(f_{x,y,z}\) 不依赖。

## 出处

- Chen–Hu, arXiv:2503.06432v10, §1.2，式 (1.2)（展开）与式 (1.3)（降长条件）；附录 A（Bruhat 路径改写）；附录 B 开头（\(f_z\) 作为 \(\xi_s\) 的多项式）。
- Lusztig 2003, §3.2；Lemma 10.4 的证明使用同样的逐字母展开。
- 项目报告 `proof-strategy.md` §1；`lusztig-strong-conjecture.md` §6。
