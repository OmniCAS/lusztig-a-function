## 陈述

Lusztig 2003 §14.1–14.2，**假设 \((W,S,L)\) 有界**（不要求 \(N_L(W)\) 是 bound）。记号：\(a\) 与 \(\gamma_{x,y,z}\) 见[[a-function]]；\(\le_L,\le_R,\le_{LR}\) 见[[cells]]；对 \(z\in W\)，由 \(p_{1,z}=n_zv^{-\Delta(z)}+(\text{更低次项})\)（\(n_z\in\mathbb Z\setminus\{0\}\)）定义 \(\Delta(z)\ge 0\)，并令 \(\mathcal D=\{z\in W:\ a(z)=\Delta(z)\}\)。猜想：

- **P1** 对所有 \(z\)，\(a(z)\le\Delta(z)\)。
- **P2** 若 \(d\in\mathcal D\) 且 \(\gamma_{x,y,d}\ne 0\)，则 \(x=y^{-1}\)。
- **P3** 对每个 \(y\)，存在唯一 \(d\in\mathcal D\) 使 \(\gamma_{y^{-1},y,d}\ne 0\)。
- **P4** 若 \(z'\le_{LR}z\)，则 \(a(z')\ge a(z)\)；因此 \(a\) 在双边胞腔上为常数。
- **P5** 若 \(d\in\mathcal D\) 且 \(\gamma_{y^{-1},y,d}\ne 0\)，则 \(\gamma_{y^{-1},y,d}=n_d=\pm 1\)。
- **P6** 若 \(d\in\mathcal D\)，则 \(d^2=1\)。
- **P7** \(\gamma_{x,y,z}=\gamma_{y,z,x}\)。
- **P8** 若 \(\gamma_{x,y,z}\ne 0\)，则 \(x\sim_L y^{-1}\)，\(y\sim_L z^{-1}\)，\(z\sim_L x^{-1}\)。
- **P9** 若 \(z'\le_L z\) 且 \(a(z')=a(z)\)，则 \(z'\sim_L z\)。
- **P10** 若 \(z'\le_R z\) 且 \(a(z')=a(z)\)，则 \(z'\sim_R z\)。
- **P11** 若 \(z'\le_{LR}z\) 且 \(a(z')=a(z)\)，则 \(z'\sim_{LR}z\)。
- **P12** 对 \(I\subseteq S\) 与 \(y\in W_I\)，在 \(W_I\) 中算的 \(a(y)\) 等于在 \(W\) 中算的。
- **P13** 每个左胞腔恰含一个 \(d\in\mathcal D\)，且对该胞腔中所有 \(x\) 有 \(\gamma_{x^{-1},x,d}\ne 0\)。
- **P14** 对所有 \(z\)，\(z\sim_{LR}z^{-1}\)。
- **P15** 设 \(v'\) 是另一个未定元，\(h'_{x,y,z}\) 是把 \(h_{x,y,z}\) 中的 \(v\) 换成 \(v'\) 所得。若 \(a(w)=a(y)\)，则 \(\sum_{y'}h'_{w,x',y'}h_{x,y',y}=\sum_{y'}h_{x,w,y'}h'_{y',x',y}\)。

§14.3–14.14 证明：若 P1–P3 与一条辅助命题 \(\tilde{\mathrm P}\) 成立，则 P4–P14 自动成立。

## 直观理解

P1–P15 把有限 Weyl 群上已知的胞腔结构推广到一般 \((W,S,L)\)：\(a\) 在胞腔上为常数且单调（P4、P9–P11），每个左胞腔有唯一的“特异对合” \(d\)（P2、P3、P5、P6、P13），首项系数 \(\gamma\) 有循环对称（P7、P8）。这些正是构造[[asymptotic-ring-j|渐近环 J]] 时需要的性质。

## 例子

秩 1，\(L(s)=a\)：\(p_{1,s}=v^{-a}\)，所以 \(\Delta(s)=a=a(s)\)，\(n_s=1\)；又 \(\Delta(1)=a(1)=0\)，故 \(\mathcal D=\{1,s\}\)。非零的首项系数只有 \(\gamma_{1,1,1}=\gamma_{s,s,s}=1\)，P1–P15 可逐条直接验证。例如 P13：两个左胞腔 \(\{1\},\{s\}\) 各含一个 \(d\)。

## 在本问题中的作用

**在 Lean 里（2026-11）。** P1–P15 已写成 Lean 命题，没有证明。经 comparator 认证的是：它们依赖的数据（Kazhdan–Lusztig 基、\(h_{x,y,z}\)、\(a\)）存在且唯一；书里归约要用到的 13 条基本事实；以及 Lusztig 2003 14.4–14.14 的全部推导，即由 \(\tilde P\)、P1、P2、P3 推出 P4–P14 的蕴含关系。前提 \(\tilde P\)、P1、P2、P3 本身没有证明。陈述在一批小群上做过数值检验；这一过程中发现 Lusztig 的辅助命题 \(\tilde P\) 在不等参数时可以不成立（本项目的计算，已手算复核；\(B_2\) 的反例已在 Lean 里认证；\(\tilde P\) 不是猜想的一部分）。15 条各自在说什么、它们之间的推导关系与两个完整的例子，见导读 [P1–P15 在说什么](#/p1-p15-guide)。

按 Chen–Hu v10 §1.1 的原文：

- P1–P15 以有界性为前提，且不要求 \(N_L(W)\) 是 bound。
- 等参数 \(L=\ell\) 时，**在有界假设下**它们已被验证（Lusztig 2003 §15 与 Lusztig 1987），证明用到 Elias–Williamson 证明的 KL 正性：\(h_{x,y,z}\in\mathbb N[v,v^{-1}]\)，\(p_{y,w}\in\mathbb N[v^{-1}]\)（§15.1）。§15.1 还注明 P1–P6 不需要有界假设。
- 更一般地，在 quasisplit 情形（§16），在有界假设下 P1–P15 也已验证。
- 在另一些已证明 Conjecture 13.4 意义下有界的情形中，P1–P15 也被证明，例如 Gao–Xie 2021（秩 3 双曲）、Geck 2011、Guilhot–Parkinson 2019（仿射 \(G_2\)，任意参数）、Shi–Yang 2015（加权 universal）、Xie 2021（完全图）。

与 [[chen-hu-main-theorem|Theorem 1.3]] 的关系：论文引言只列出上述条件性结果，没有把组合后的结论单列为定理。逻辑上直接可得的是：有限秩等参数时有界性已无条件成立，于是 §15 的假设满足，P1–P15 对所有有限秩等参数 Coxeter 群成立；quasisplit 情形同理（§16.2 假设 \(\tilde S\) 有限）。一般不等参数情形缺少正性，Theorem 1.3 只去掉了“有界”这一前提，P1–P15 本身仍是猜想。

## 常见误区

- P1–P15 的前提是“有界”，不是“\(N_L(W)\) 是 bound”；所以它们不依赖 Conjecture 13.4。
- “等参数已验证”有两个条件：有界（现由 Chen–Hu 提供）与 KL 正性（Elias–Williamson）。不等参数时正性一般不成立：Lusztig 2003 §13.11 中（\(I_2(m)\)，\(m\) 偶，\(L_2>L_1\)）\(h_{2_{m-1},2_{m-1},2_{m-1}}\) 的首项系数是 \((-1)^{(m-2)/2}\)，\(m=4\) 时为 \(-1\)。

## 出处

- Lusztig 2003（arXiv v2）§14.1–14.4，Conjectures 14.2，§15.1–15.7，§16（特别是 16.2、16.11）。
- Lusztig 1987 *Cells in affine Weyl groups II*（经 Chen–Hu 引用）。
- Elias–Williamson 2014（KL 正性）。
- Chen–Hu v10 §1.1，“boundedness property … instances” 第 (1)(2) 条。
- 项目报告 `conjectures-and-next-questions.md` §5。
