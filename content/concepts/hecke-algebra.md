## 定义

设 \((W,S,L)\) 为带 [[weight-function]] 的 Coxeter 群，\(\mathcal{A}=\mathbb{Z}[v,v^{-1}]\)（[[laurent-polynomial]]），对 \(s\in S\) 记

\[
\xi_s=v^{L(s)}-v^{-L(s)} .
\]

**Iwahori–Hecke 代数** \(\mathcal{H}=\mathcal{H}(W,S,L)\) 是由生成元 \(T_s\)（\(s\in S\)）及以下关系定义的含幺 \(\mathcal{A}\)-代数（Lusztig §3.2）：

1. 二次关系 \((T_s-v^{L(s)})(T_s+v^{-L(s)})=0\)，即 \(T_s^2=\xi_sT_s+1\)；
2. 辫子关系 \(T_sT_tT_s\cdots=T_tT_sT_t\cdots\)（两边各 \(m_{st}\) 个因子），对 \(m_{st}<\infty\)。

对约化表达式 \(w=s_1\cdots s_q\) 令 \(T_w=T_{s_1}\cdots T_{s_q}\)；由辫子关系与 [[matsumoto-theorem]]，它与约化表达式无关，\(T_e=1\)。Lusztig Proposition 3.3：\(\{T_w : w\in W\}\) 是 \(\mathcal{H}\) 的 \(\mathcal{A}\)-基。

Chen–Hu §1.1 用等价的方式表述：\(\mathcal{H}\) 是以 \(\{T_w\}\) 为基的自由 \(\mathcal{A}\)-模，乘法由

\[
T_wT_{w'}=T_{ww'}\ \ (\ell(ww')=\ell(w)+\ell(w')),\qquad T_s^2=\xi_sT_s+T_e
\]

决定。

## 直观理解

\(\mathcal{H}\) 是群代数 \(\mathbb{Z}[W]\) 的“形变”：令 \(v=1\)，则 \(\xi_s=0\)、\(T_s^2=1\)，回到群代数。形变只改了一件事：\(T_s\) 不再是对合，\(T_s^2\) 多出一项 \(\xi_sT_s\)。长度相加时乘法和群里一样；只有在“降长”时才多出带 \(\xi_s\) 的项——这正是结构常数会有正次数的唯一来源（[[hecke-multiplication-rule]]）。

由二次关系，\(T_s\) 可逆：\(T_s^{-1}=T_s-\xi_s\)，从而每个 \(T_w\) 可逆。

**与经典记号的关系**（等参数时）：令 \(q=v^2\)、\(\tilde T_w=v^{\ell(w)}T_w\)，则 \((\tilde T_s-q)(\tilde T_s+1)=0\)，这是 Kazhdan–Lusztig 1979 的记号。此时“\(v\) 的次数”是“\(q\) 的次数”的两倍，读文献时要注意换算。

## 例子

**秩 1**：\(\mathcal{H}=\mathcal{A}\oplus\mathcal{A}T_s\)，\(T_s^2=1+\xi_sT_s\)。

**A₂**（等参数，\(\xi=v-v^{-1}\)）：基为 \(T_e,T_s,T_t,T_{st},T_{ts},T_{sts}\)，辫子关系 \(T_sT_tT_s=T_tT_sT_t\)。例如

\[
T_{st}T_s=T_{sts},\qquad T_{st}T_t=T_sT_t^2=T_s(\xi T_t+1)=\xi T_{st}+T_s .
\]

**Ã₁**：没有辫子关系，基由交替字 \(T_e,T_s,T_t,T_{st},T_{ts},\dots\) 组成，两个参数 \(\xi_s,\xi_t\) 可以不同。

## 在本问题中的作用

有界性问题研究的对象就是 \(\mathcal{H}\) 中标准基的乘法：\(T_xT_y=\sum_z f_{x,y,z}T_z\)（[[structure-constants-f]]）。乘法规则的一个关键特征是**正性**：每次右乘 \(T_s\) 要么只给出 \(T_{ws}\)，要么给出 \(T_{ws}+\xi_sT_w\)，从不出现减号。因此若把 \(\xi_s\) 视为形式变量，所有 \(f_{x,y,z}\) 都是 \(\xi_s\) 的非负整系数多项式，最高次项不会相消（[[deletion-expansion]]）。KL 基、\(a\)-函数也都在 \(\mathcal{H}\) 中定义（[[kl-basis]]）。

## 常见误区

- 归一化不统一：Lusztig 与 Chen–Hu 用 \(v\) 与 \(T_s^2=\xi_sT_s+1\)；其他文献可能用 \(q\) 与 \((T_s-q)(T_s+1)=0\)。次数界需要相应换算。
- \(T_w\) 只对**约化**表达式定义为乘积；非约化字的 \(T\)-乘积要用二次关系展开。

## 出处

- Lusztig 2003, §3.1–3.3（定义与基定理）、§3.5（\(T_s^{-1}\)）。
- Chen–Hu, arXiv:2503.06432v10, §1.1。
- Kazhdan–Lusztig, Invent. Math. 53 (1979)（\(q\)-记号）。
- 项目报告 `definitions-and-theorems.md` 定义 4。
