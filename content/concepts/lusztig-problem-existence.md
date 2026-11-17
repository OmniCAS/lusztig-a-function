## 陈述

**Lusztig 2020 Problem (b)**（arXiv:2006.08535 §2）。设 \(I\) 为有限集，\((m_{ij})\) 为 Coxeter 矩阵，\(W\) 为相应 Coxeter 群，\(L\) 为权函数，满足 \(L(w)>0\)（\(w\ne 1\)），且在长度可加时可加。问题是：

> 证明存在整数 \(N\ge 0\)，使得对所有 \(x,y,z\in W\)，\(v^{-N}f_{x,y,z}\in\mathbb Z[v^{-1}]\)。

Lusztig 注明：参见 [L03, 13.4]；\(W\) 有限时显然；\(W\) 为仿射 Weyl 群时已知。

**Chen–Hu v10 Remark 1.2**：Lusztig 在这篇短文中也猜想了 bound 的存在，但没有指定显式界 \(N_L(W)\)。

**回答**：[[chen-hu-main-theorem|Chen–Hu Theorem 1.3]] 证明每个有限秩正权 Coxeter 群都有 bound \(N'_L(W)=N'(W)\cdot L_m\)，从而肯定回答了 Problem (b)。

## 直观理解

Problem (b) 只问[[boundedness-property|有界性]]本身，不问界是多少。它比 [[lusztig-conjecture-13-4]] 弱得多，却已足够支撑许多理论：Lusztig 在同一段中紧接着说，假设 (b) 成立，就可对每个 \(z\) 定义 [[a-function|\(a(z)\)]] 与首项系数 \(\gamma_{x,y,z^{-1}}\)，进而写出 [[asymptotic-ring-j|\(J\)]] 的乘法，并提出 Problem (c)：证明它是结合的。

## 证据与范围

- 有限型与仿射型早已有界（Lusztig 2003 Lemma 13.3；Lusztig 1985 Theorem 7.2）。
- Chen–Hu 的证明对一般有限秩给出显式但极粗的估计：\(N'(W)<R(|S|+2;m)\)，其中 \(R\) 为多色 Ramsey 数，\(m\) 为可能出现的根内积 \(B(\alpha,\beta)\in(-1,1)\) 的个数（v10 §4 末尾），见 [[chen-hu-thm-1-5]]。
- 例：Example 5.3 等参数时 Chen–Hu 给出的界 \(N'(W)\ge 7\)；最优值 6 来自 LeanProver 证书（[[example-5-3-certificate]]），不是论文结果。

## 在本问题中的作用

- 这是 Chen–Hu 实际解决的问题。它的推论：\(a\)-函数有界；有界性前提下的理论（P1–P15 的前提、\(J\) 的定义、等参数时最低双边胞腔的存在）对所有有限秩系统都有了基础。见[[lusztig-p1-p15]]、[[lowest-two-sided-cell]]。
- 它与 Conjecture 13.4 的分离，正是[[bound-hierarchy]]中层级 B 与层级 C 的区别。

## 常见误区

- “Problem (b) 已解决”不等于“Conjecture 13.4 已解决”。前者是存在性，后者指定了具体的最优界。
- Problem (b) 的设定本身就要求 \(I\)（即 \(S\)）有限。
- Lusztig 用“Show that …”把它列为开放问题；Chen–Hu Remark 1.2 称之为猜想。两种说法指同一命题。

## 出处

- Lusztig 2020，*Open problems on Iwahori–Hecke algebras*，arXiv:2006.08535，§2 Problems (b)(c)。
- Chen–Hu v10 Remark 1.2，Theorem 1.3，§4 末尾（\(|\mathfrak Q|<R(\dim V+2;m)\)）。
- 项目报告 `paper-overview.md` §7。
