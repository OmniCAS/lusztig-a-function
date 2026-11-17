## 定义

设 \((W,S)\) 是 Coxeter 系统，\(L\) 是[[weight-function|正权函数]]（\(L(s)>0\)），\(\mathcal H\) 是相应的带权 Hecke 代数，\(\mathcal A=\mathbb Z[v,v^{-1}]\)。[[structure-constants-f|标准基结构常数]]由

\[
T_xT_y=\sum_{z\in W}f_{x,y,z}T_z,\qquad f_{x,y,z}\in\mathcal A
\]

定义。

- 整数 \(N\ge 0\) 称为 \((W,S,L)\) 的一个 **bound**，如果
\[
v^{-N}f_{x,y,z}\in\mathbb Z[v^{-1}]\qquad\text{对所有 }x,y,z\in W .
\]
等价地：每个非零 \(f_{x,y,z}\) 的最高 \(v\)-次数 \(\deg f_{x,y,z}\le N\)（约定 \(\deg 0=-\infty\)）。
- \((W,S,L)\) 称为 **有界**（bounded），如果它至少有一个 bound。

量词顺序是 \(\exists N\ \forall x,y,z\)：同一个 \(N\) 要管住全部三元组。bound 向上封闭，所以有界时存在最小 bound，即 \(\max_{x,y,z}\deg f_{x,y,z}\)（Shi–Yang 2016 记作 \(b(W)\)）。

## 直观理解

固定 \(x,y\) 时只有有限多个 \(z\) 使 \(f_{x,y,z}\ne 0\)，并且 \(\deg f_{x,y,z}\le\min\{L(x),L(y),L(z)\}\)（[[naive-degree-bound]]）。所以“单个乘积有界”是平凡的；问题在于 \(W\) 无限时，\(x,y\) 可以任意长，这个平凡界随之变大。

用[[deletion-expansion]]看：把 \(y\) 写成约化字逐个右乘，每次“降长”都可以选择停留，留下因子 \(\xi_s=v^{L(s)}-v^{-L(s)}\)，其最高次数为 \(L(s)\)。每条路径贡献的是若干 \(\xi_s\) 的乘积，首项系数都是 \(+1\)，不会相互抵消，因此 \(\deg f_{x,y,z}\) 就是到达 \(z\) 的路径上停留权重之和的最大值。有界性就是说：无论 \(x,y\) 多长，可实现的停留总权重有统一上限。

## 例子

**秩 1。** \(S=\{s\}\)，\(L(s)=a\)。非零结构常数只有 \(f_{e,e,e}=f_{e,s,s}=f_{s,e,s}=f_{s,s,e}=1\) 与 \(f_{s,s,s}=v^a-v^{-a}\)，因为 \(T_s^2=T_e+(v^a-v^{-a})T_s\)。最小 bound 为 \(a\)。

**有限群。** \(W\) 有限时 \(L(w_0)\) 是 bound（Lusztig 2003 Lemma 13.3），见[[finite-type-known]]。

**无限二面体群。** \(m_{s_1s_2}=\infty\)，\(L_i=L(s_i)\)。Lusztig 2003 §13.4 写出了交错字 \(a_k=s_as_{a'}s_a\cdots\)（\(k\) 个字母）之间的全部乘积：若 \(a_k\) 的末字母与 \(b_{k'}\) 的首字母不同，乘积长度可加，\(T_{a_k}T_{b_{k'}}=T_{a_{k+k'}}\)；若相同，则
\[
T_{a_k}T_{b_{k'}}=T_{a_kb_{k'}}+\sum_{u=1}^{\min(k,k')}\xi_{(u)}\,T_{a_{k+k'-2u+1}},
\]
其中每个 \(\xi_{(u)}\) 是 \(v^{L_1}-v^{-L_1}\) 或 \(v^{L_2}-v^{-L_2}\) 之一。每一项至多带一个 \(\xi\)，所以 \(\max(L_1,L_2)\) 是 bound；由 \(T_{s_i}^2\) 知它也是最小 bound。这是“\(W\) 无限但有界”的最简单例子。

## 在本问题中的作用

- Lusztig 2003 第 13–18 章的整套理论都以有界为前提：\(a\)-函数（§13.6）只在有界时定义，P1–P15（§14.1）与渐近环 \(J\)（§18.1）也都假设有界。见[[a-function]]、[[lusztig-p1-p15]]、[[asymptotic-ring-j]]。
- [[lusztig-problem-existence|Lusztig 2020 Problem (b)]] 问的正是“是否有界”；[[chen-hu-main-theorem|Chen–Hu Theorem 1.3]] 给出肯定回答：每个有限秩正权 Coxeter 群都有 bound \(N'_L(W)\)。
- 任何 bound 都不小于 \(N_L(W)\)（[[nlw-lower-bound]]）；[[lusztig-conjecture-13-4]] 断言 \(N_L(W)\) 本身就是 bound。三者关系见[[bound-hierarchy]]。

## 常见误区

- “对每个 \(x,y\) 都有界”不是有界性；那总是成立。有界性要求一个与 \(x,y,z\) 无关的 \(N\)。
- “有界”只说存在某个 bound，并不指定是哪个数；指定 \(N_L(W)\) 是 Conjecture 13.4 的内容。
- Lusztig 2003 §13.2 的定义对任意 \(S\) 都有意义；Chen–Hu 与 Conjecture 1.1 限定 \(|S|<\infty\)。Shi–Yang 2016、Li–Shi 2019 允许 \(S\) 无限，但假设候选界有限。

## 出处

- Lusztig 2003（arXiv math/0208154v2）§13.1–13.2，Lemma 13.3，§13.4（无限二面体的乘法公式）。
- Chen–Hu v10 §1.1（式 (1.1) 与 Conjecture 1.1 前的定义）。
- Shi–Yang 2016 §3.2（记号 \(b(W)\)）。
- 项目报告 `paper-overview.md` §2。
