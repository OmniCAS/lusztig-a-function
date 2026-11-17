## 定义

对正根 \(\alpha,\beta\in\Phi^+\)，称 \(\alpha\) **支配**（dominates）\(\beta\)，记作 \(\alpha\operatorname{dom}\beta\)，如果

\[
\forall w\in W:\quad w\alpha\in\Phi^-\ \Longrightarrow\ w\beta\in\Phi^- .
\]

用 [[inversion-set]] 的语言：\(\alpha\operatorname{dom}\beta\) 当且仅当对所有 \(w\)，\(\alpha\in N(w)\Rightarrow\beta\in N(w)\)。这是 \(\Phi^+\) 上的偏序（[[poset]]），由 Brink–Howlett 引入。Chen–Hu 附录 B 用同样的式子在整个 \(\Phi\) 上定义它；Parkinson–Yau 把支配的一方记作 \(\beta\)：“\(\beta\) 支配 \(\alpha\)”指 \(w^{-1}\beta<0\Rightarrow w^{-1}\alpha<0\)；由于 \(w\) 取遍 \(W\)，互换字母后这与上面是同一个条件。

Chen–Hu Lemma B.2 汇总的性质（引自 Fu 2012 Lemma 3.2 与 Björner–Brenti Lemma 4.7.4）：

1. \(W\)-不变：\(\alpha\operatorname{dom}\beta\Rightarrow w\alpha\operatorname{dom}w\beta\)。
2. \(B(\alpha,\beta)\ge1\iff\alpha\operatorname{dom}\beta\) 或 \(\beta\operatorname{dom}\alpha\)。
3. 对 \(\beta\in\Phi^+\)、\(s\in S\)：\(\beta\operatorname{dom}\alpha_s\iff B(\beta,\alpha_s)\ge1\)。

（性质 2 中根的正负范围，约定见原文。）

## 直观理解

在 chamber 图像里，\(\alpha\in N(w)\) 意味着墙 \(H_\alpha\) 分隔 \(C\) 与 \(w^{-1}C\)。所以 \(\alpha\operatorname{dom}\beta\) 是说：**凡是被 \(H_\alpha\) 与 \(C\) 隔开的 chamber，也被 \(H_\beta\) 与 \(C\) 隔开**——\(H_\beta\) 挡在 \(C\) 与 \(H_\alpha\) 之间，\(H_\alpha\) 远侧的半空间整个落在 \(H_\beta\) 远侧的半空间里。“更远的墙支配更近的墙”。

这样两面墙在 \(U^\circ\) 内不相交，这与性质 2 和 [[dihedral-criterion]] 吻合：\(|B|<1\) 的两根互不支配。

两个直接推论：

- 单根只支配自己：若 \(\beta\ne\alpha_s\)，取 \(w=s\)，\(s\alpha_s<0\) 而 \(s\beta>0\)。
- 反演集向下封闭：\(\alpha\in N(w)\) 且 \(\alpha\operatorname{dom}\beta\) 时 \(\beta\in N(w)\)。

## 例子

**A₂**（以及任意有限型）：不同正根之间 \(|B|<1\)，由性质 2 互不支配，dominance 是平凡偏序。

**Ã₁**（\(\delta=\alpha_s+\alpha_t\)，\(W\) 固定 \(\delta\)）：

\[
\alpha_s+k\delta\ \operatorname{dom}\ \alpha_s+j\delta\iff k\ge j .
\]

例如 \(\alpha_s+\delta\operatorname{dom}\alpha_s\)：若 \(w(\alpha_s+\delta)=w\alpha_s+\delta\in\Phi^-\)，则 \(w\alpha_s=(w\alpha_s+\delta)-\delta\) 的系数全为负，故 \(w\alpha_s\in\Phi^-\)。反过来 \(\alpha_s\) 不支配 \(\alpha_s+\delta\)：\(s\alpha_s=-\alpha_s<0\)，但 \(s(\alpha_s+\delta)=\alpha_t>0\)。两族 \(\alpha_s+k\delta\) 与 \(\alpha_t+j\delta\) 之间 \(B=-1\)，互不可比。在仿射直线上看，同一侧的墙按离 \(C\) 的远近排成一条链。

## 在本问题中的作用

- 附录 B 的证明（Steps 2–3）反复用性质 1、2 把“\(|B|\ge1\)”翻译成“可比”，再用可比性推出某些根落在 \(N(ys)\) 中（[[appendix-b-theorem]]）。
- 结合 Lemma B.3，同一反演集中的 2-spherical 子集恰为 dominance 反链（[[inversion-set-inner-products]]）。
- dominance 极小的正根就是 [[elementary-roots]]，由此得到有限的 [[cone-types]] 与自动机。

## 常见误区

- 方向别弄反：“\(\alpha\) 支配 \(\beta\)” 的 \(\alpha\) 是离 \(C\) **更远**、更“深”的根。
- dominance 不是根的系数比较；Ã₁ 中 \(\alpha_s+\delta\) 与 \(\alpha_t\) 的系数逐项比较是 \(\ge\)，却互不支配。

## 出处

- Chen–Hu, arXiv:2503.06432v10, 附录 B（dominance 的定义、Lemma B.2）。
- Brink–Howlett, Math. Ann. 296 (1993)（dominance 的引入）。
- Fu 2012, Lemma 3.2(ii)(v)；Björner–Brenti 2005, Lemma 4.7.4（均按 Chen–Hu 的引用）。
- Parkinson–Yau 2022, arXiv:2107.09962, §1.3（半空间表述）。
