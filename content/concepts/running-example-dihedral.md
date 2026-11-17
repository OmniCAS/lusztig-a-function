## 内容

本页把两个秩 2 的例子从头到尾走一遍：有限的 \(A_2\)（\(m_{st}=3\)）与无限的 \(\widetilde A_1\)（\(m_{st}=\infty\)），都是[[dihedral-coxeter-i2m|二面体型]]。记号同 Lusztig 2003：\(\mathcal A=\mathbb Z[v,v^{-1}]\)，\(\xi_s=v^{L(s)}-v^{-L(s)}\)。页中每个数都由本站脚本用精确整数运算算出并逐条断言（见出处）。

### 一、\(A_2=S_3\)

**群与长度.** [[coxeter-system]] \(\langle s,t\mid s^2=t^2=(st)^3=e\rangle\)，取 \(s=(12)\)，\(t=(23)\)。六个元素的[[length-reduced-word|长度]]与右[[descent-set|下降集]]：

| \(w\) | \(e\) | \(s\) | \(t\) | \(st\) | \(ts\) | \(sts=tst\) |
|---|---|---|---|---|---|---|
| \(\ell(w)\) | 0 | 1 | 1 | 2 | 2 | 3 |
| \(D_R(w)\) | \(\varnothing\) | \(\{s\}\) | \(\{t\}\) | \(\{t\}\) | \(\{s\}\) | \(\{s,t\}\) |

只有 \(w_0=sts\) 有两个约化字。\(m_{st}=3\) 为奇数，\(w_0sw_0=t\)，所以[[weight-function|权函数]]必须 \(L(s)=L(t)=c\)，即 \(L=c\,\ell\)。下面先取 \(c=1\)，\(\xi=v-v^{-1}\)。

**两种序.** 覆盖关系对比：

| 覆盖关系 | \(e\lessdot s,\ e\lessdot t\) | \(s\lessdot st,\ t\lessdot ts\) | \(s\lessdot ts,\ t\lessdot st\) | \(st\lessdot sts,\ ts\lessdot sts\) |
|---|---|---|---|---|
| [[bruhat-order]] | 有 | 有 | 有 | 有 |
| 右[[weak-order|弱序]] | 有 | 有 | 无 | 有 |

Bruhat 序 8 条覆盖（子词即可），右弱序 6 条（必须是前缀）：\(s\le ts\)，但 \(s\not\le_R ts\)。

**球形子集与 \(N_L(W)\).** [[spherical-subset|球形子集]] \(\varnothing,\{s\},\{t\},\{s,t\}\) 的最长元是 \(e,s,t,sts\)，权为 \(0,c,c,3c\)，所以 [[nlw-candidate]] \(N_L(W)=L(w_0)=3c\)，等参数时 \(N(W)=3\)。

**乘法规则.** 由 [[hecke-multiplication-rule]]：
\[
T_{st}T_s=T_{sts},\qquad T_{st}T_t=T_s+\xi T_{st},\qquad T_{st}T_{st}=T_{ts}+\xi T_{sts}.
\]

**删除展开 \(T_{sts}T_{sts}\).** 按 [[deletion-expansion]]，把 \(y=s\cdot t\cdot s\) 的字母（位置 1、2、3）逐个右乘到 \(x=sts\) 上；降长时可以删除，即停在原地并乘 \(\xi\)。8 个子集中 7 个允许：

| 删除位置 \(I\) | 当前元素的变化 | \(z_I\) | \(\xi_I\) |
|---|---|---|---|
| \(\varnothing\) | \(sts\to st\to s\to e\) | \(e\) | \(1\) |
| \(\{3\}\) | \(sts\to st\to s\to s\) | \(s\) | \(\xi\) |
| \(\{2\}\) | \(sts\to st\to st\to sts\) | \(sts\) | \(\xi\) |
| \(\{1\}\) | \(sts\to sts\to ts\to t\) | \(t\) | \(\xi\) |
| \(\{1,3\}\) | \(sts\to sts\to ts\to ts\) | \(ts\) | \(\xi^2\) |
| \(\{1,2\}\) | \(sts\to sts\to sts\to st\) | \(st\) | \(\xi^2\) |
| \(\{1,2,3\}\) | \(sts\to sts\to sts\to sts\) | \(sts\) | \(\xi^3\) |

\(I=\{2,3\}\) 不允许：删去位置 2 后当前元素是 \(st\)，而 \(st\cdot s\) 升长。合并得
\[
T_{sts}T_{sts}=T_e+\xi(T_s+T_t)+\xi^2(T_{st}+T_{ts})+(\xi^3+\xi)T_{sts}.
\]
\(\xi^3\) 来自全删路径，这正是 [[longest-element-square]] 的机制。

**次数表.** 遍历全部 36 对 \((x,y)\) 的 [[structure-constants-f|\(f_{x,y,z}\)]]，第二行是后面算出的 \(a\)-值：

| \(z\) | \(e\) | \(s\) | \(t\) | \(st\) | \(ts\) | \(sts\) |
|---|---|---|---|---|---|---|
| \(\max_{x,y}\deg f_{x,y,z}\) | 0 | 1 | 1 | 2 | 2 | 3 |
| \(a(z)\) | 0 | 1 | 1 | 1 | 1 | 3 |

第一行恰为 \(\ell(z)\)，且每个最大值都在 \(T_{w_0}T_{w_0}\) 中取到；总最大值 \(3=N(W)\)，与 [[nlw-lower-bound]] 及 [[finite-type-known]] 一致。[[naive-degree-bound]] 常常不紧：36 对中有 10 对的最高次数严格小于 \(\min\{\ell(x),\ell(y)\}\)，例如 \(T_{st}T_{st}\) 只有 1 次。

**KL 基.** [[bar-involution]] 给出 \(\overline{T_s}=T_s^{-1}=T_s-\xi\)，所以 \(c_s=T_s+v^{-1}\) 满足 \(\overline{c_s}=T_s-\xi+v=c_s\)。一般地 \(c_w=\sum_{y\le w}v^{\ell(y)-\ell(w)}T_y\)（Lusztig Prop. 7.3），例如
\[
c_{st}=T_{st}+v^{-1}(T_s+T_t)+v^{-2},\qquad c_{sts}=T_{sts}+v^{-1}(T_{st}+T_{ts})+v^{-2}(T_s+T_t)+v^{-3}.
\]
换成经典记号，所有 [[kl-polynomials]] \(P_{y,w}=1\)（\(y\le w\)）。脚本只用 bar 不变性与三角条件重新解出 [[kl-basis]]，结果相同。

**\(h_{x,y,z}\) 与 \(a\).** 几个 [[kl-structure-constants]]：
\[
c_sc_t=c_{st},\quad c_sc_s=(v+v^{-1})c_s,\quad c_{st}c_s=c_{sts}+c_s,\quad c_{sts}c_{sts}=(v^3+2v+2v^{-1}+v^{-3})c_{sts}.
\]
遍历 36 对得到上表第二行（[[a-function]]）：\(a(e)=0\)，\(a(s)=a(t)=a(st)=a(ts)=1\)，\(a(sts)=3\)；\(a(st)=1\) 由 \(c_sc_{st}=(v+v^{-1})c_{st}\) 取到。在 \(z=st,ts\) 处两行不同：[[a-function-vs-degree]] 的等价只对全局最大值（这里都是 3）成立。

**一般的 \(c\).** \(L=c\,\ell\) 的关系式是 \(c=1\) 时的关系式代入 \(v\mapsto v^c\)，KL 基由唯一性随之代换。所以所有次数与 \(a\)-值都乘以 \(c\)（脚本复核了 \(c=2\)）。

### 二、无限二面体群 \(\widetilde A_1\)

**群与序.** \(W=\langle s,t\mid s^2=t^2=e\rangle\)。每个元素恰有一个约化字，即交错字 \(e,s,t,st,ts,sts,\dots\)；\(\ell\) 是字长，\(w\ne e\) 时 \(D_R(w)\) 只含 \(w\) 的末字母。Bruhat 序：\(u<w\iff\ell(u)<\ell(w)\)。右弱序就是前缀序：从 \(e\) 出发的两条无限链 \(e<s<st<sts<\cdots\) 与 \(e<t<ts<tst<\cdots\)。没有奇数标号，\(L(s)\)、\(L(t)\) 可任取正整数。

**球形子集.** 只有 \(\varnothing,\{s\},\{t\}\)；\(W_{\{s,t\}}=W\) 无限。所以 \(N_L(W)=\max\{L(s),L(t)\}\)。

**删除展开.**
\[
T_{ts}T_{st}=T_e+\xi_tT_t+\xi_sT_{tst},\qquad T_{sts}T_{sts}=T_e+\xi_sT_s+\xi_tT_{sts}+\xi_sT_{ststs}.
\]
后者四项依次来自 \(I=\varnothing,\{3\},\{2\},\{1\}\)。以 \(I=\{1\}\) 为例：在 \(sts\) 处删去位置 1 的 \(s\)（停留），此后 \(sts\cdot t=stst\)、\(stst\cdot s=ststs\) 都升长。

**为什么至多删一次.** 设在位置 \(i\) 删除，此时当前元素 \(u\) 以 \(s_i\) 结尾。\(y\) 的约化字交错，\(s_{i+1}\ne s_i\)，所以 \(us_{i+1}\) 升长且以 \(s_{i+1}\) 结尾；归纳可知此后每步都升长，不能再删。于是每个允许的 \(I\) 至多含一个位置，\(\deg f_{x,y,z}\le\max\{L(s),L(t)\}=N_L(W)\)，等号由 \(T_sT_s\) 或 \(T_tT_t\) 取到。这与 Lusztig 2003 §13.4 的显式公式一致：每个 \(f_{x,y,z}\) 都是 \(0,1,\xi_s,\xi_t\) 之一（见 [[boundedness-property]]）。脚本核对结果：

| \((L(s),L(t))\) | \((1,1)\) | \((1,2)\) | \((2,1)\) | \((2,3)\) | \((3,5)\) |
|---|---|---|---|---|---|
| \(N_L(W)\) | 1 | 2 | 2 | 3 | 5 |
| \(\max\deg f\)，\(\ell(x),\ell(y)\le12\) | 1 | 2 | 2 | 3 | 5 |

每组权下 625 对 \((x,y)\) 的最大删除数都是 1，非平凡乘积都与 §13.4 公式逐项相同。

**Chen–Hu 的视角.** 两个不同反射之积是某个 \((st)^k\) 或 \((ts)^k\)（\(k\ge1\)），阶无限。由 [[dihedral-criterion]]，任意两面墙都不在 \(U^\circ\) 内相交，最大[[intersecting-set|相交集]]只有 1 面墙，\(N'(W)=1\)。所以 Chen–Hu 的界 \(N'(W)L_m=\max\{L(s),L(t)\}\) 在这里就是最优界。

**KL 基与 \(a\).** 等参数时同样有 \(c_w=\sum_{y\le w}v^{\ell(y)-\ell(w)}T_y\)（Prop. 7.3 包括 \(m=\infty\)）。\(a(e)=0\)，\(w\ne e\) 时 \(a(w)=1\)：下界来自 \(sw<w\Rightarrow c_sc_w=(v+v^{-1})c_w\)（Lusztig Theorem 6.6(b)），上界来自“1 是 bound”与 Lusztig Lemma 13.5。脚本对 \(\ell(x),\ell(y)\le10\) 的全部 \(h_{x,y,z}\) 复核：对 \(\ell(z)\le10\)，截断后的最大次数恰为这些值。不等参数时 KL 基不再是单项式，例如 \(L(s)=1\)、\(L(t)=2\) 时 \(p_{e,sts}=v^{-2}+v^{-4}\)；Lusztig §13.10 给出 \(L(s)\le L(t)\) 时 \(a(s)=L(s)\)，其余 \(w\ne e\) 有 \(a(w)=L(t)\)，与脚本对 \((1,2)\)、\((2,3)\) 的截断计算一致。

### 三、一般情形会怎样

\(A_2\) 由有限性兜底：每个 \(y\) 都有 \(L(y)\le L(w_0)\)，平凡界就够了。\(\widetilde A_1\) 无限，但删除是“一次性”的。一般的无限群两者兼有：内部可以有很大的有限抛物子群（如 [[example-5-3]] 中的 \(A_3\) 与 \(I_2(6)\)），删除也可能在几个有限块之间累积；而 \(\min\{L(x),L(y)\}\) 随长度无限增长，不是一致界。于是问题分成[[bound-hierarchy|三个层级]]：\(a\) 有界与存在某个 bound 等价，Chen–Hu 证明了后者，界为 \(N'_L(W)=N'(W)L_m\)（[[chen-hu-main-theorem]]）；\(N_L(W)\) 本身是 bound（[[lusztig-conjecture-13-4]]）在 Chen–Hu 时一般仍开放，后来由 Tang 的预印本证明，并由本站的 Lean 形式化验证。上面两例都有 \(N'_L(W)=N_L(W)\)（\(N'(A_2)=3\)，\(N'(\widetilde A_1)=1\)）；但 Example 5.3 中 \(N'(W)\ge7>6=N(W)\)，Chen–Hu 的界在那里不是最优的，这也不构成猜想的反例。

## 直观理解

两例的差别全在下降集。次数只来自“停留”，而在当前元素 \(u\) 处停留，要求下一个字母属于 \(D_R(u)\)。\(A_2\) 中 \(D_R(w_0)=\{s,t\}\)：停在 \(w_0\) 之后，每个字母仍是下降，可以一直停留，于是删满 \(\ell(w_0)\) 次。\(\widetilde A_1\) 中每个非单位元只有一个右下降，停留一次之后下一个字母必然升长。猜想要求的是：在任何群里，一条路径上全部停留的权和都不超过 \(N_L(W)\)，也就是某个有限块 \(w_I\) 一次删满所得的 \(L(w_I)\) 的最大值。

## 在本问题中的作用

- 把通往 [[lusztig-conjecture-13-4]] 的每个定义落到能手算的数上：下降集决定乘法是否分叉，分叉产生 \(\xi_s\)，删除字母的权和就是次数。
- \(A_2\) 展示下界机制：\(T_{w_0}^2\) 的全删路径强迫出现次数 \(N_L(W)\)；在有限群中它同时是上界。
- \(\widetilde A_1\) 展示猜想期望的现象：群无限，但降长条件的动态性阻止删除累积，次数停在 \(N_L(W)\)。
- \(A_2\) 给出 \(a\) 与 \(\max\deg f\) 逐点不同、全局一致的最小实例（\(\widetilde A_1\) 中两者逐点相等）。

## 常见误区

- \(\widetilde A_1\) 的 \(N_L(W)\) 不是 \(L(s)+L(t)\)：\(\{s,t\}\) 不是球形子集，没有 \(w_{\{s,t\}}\)。
- “至多删一次”依赖于 \(\widetilde A_1\) 中约化字唯一且交错；有限二面体群中可以连续删除（\(A_2\) 的 \(T_{w_0}^2\) 删 3 次）。
- \(A_2\) 中 \(\max_{x,y}\deg f_{x,y,st}=2\)，而 \(a(st)=1\)：不能逐点用 \(a\) 代替 \(\deg f\)。
- 删除是停在原地乘 \(\xi_s\)，不是走到 \(us\)：表中 \(I=\{1\}\) 一行的第二个元素仍是 \(sts\)。

## 出处

- Lusztig 2003：§3.1（权函数）、§3.2–3.3（乘法规则）、Theorem 6.6(b)、Proposition 7.3（等参数二面体群的 KL 基）、§7.4–7.6（不等参数）、Lemma 13.3、§13.4（\(\widetilde A_1\) 的乘法公式）、Lemma 13.5、Propositions 13.7–13.8、§13.10（\(\widetilde A_1\) 的 \(a\)-函数）。
- Chen–Hu v10 §1.2（式 (1.2)、(1.3)）、Theorem 1.3、Lemma 2.5、Example 5.3。
- 本站计算：概念图谱项目 `scripts/verify_running_example.py`（运行记录 `scripts/verify_running_example.log`）。\(A_2\) 穷尽全部 36 对；\(\widetilde A_1\) 的截断范围如正文所写，其中“至多删一次”与 \(a\)-值另有上面的论证或文献依据，不依赖截断。
