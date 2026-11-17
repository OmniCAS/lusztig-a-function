## 陈述

设 \(w\in W\)，\(s\in S\)。则

\[
\ell(ws)>\ell(w)\iff w\alpha_s\in\Phi^+,\qquad \ell(ws)<\ell(w)\iff w\alpha_s\in\Phi^- .
\]

左乘版本：\(\ell(sw)<\ell(w)\iff w^{-1}\alpha_s\in\Phi^-\)。更一般地，对反射 \(t=\sigma_\alpha\)（\(\alpha\in\Phi^+\)），\(\ell(wt)<\ell(w)\iff w\alpha\in\Phi^-\)。

Chen–Hu 把它与 chamber 语言合在一起（Lemma 2.2(3)）：对 \(x\in W\)、\(s\in S\)，下列三条等价：

1. \(xs<x\)；
2. \(x\alpha_s\in\Phi^-\)；
3. 超平面 \(xH_{\alpha_s}\) 分隔 \(C\) 与 \(xC\)。

这里 \(xs<x\) 是 Bruhat 序；对 \(s\in S\) 它等价于 \(\ell(xs)<\ell(x)\)。

## 直观理解

\(\ell(ws)<\ell(w)\) 说的是 \(s\) 属于右 [[descent-set]]。判据把这个组合条件变成一个“看符号”的线性代数条件：把单根 \(\alpha_s\) 用 \(w\) 搬过去，看它落在正半边还是负半边。证明思路（Humphreys §5.4）：先对 \(\ell(w)\) 归纳证明 \(\ell(ws)>\ell(w)\Rightarrow w\alpha_s>0\)，归纳中把 \(w\) 拆到秩 2 抛物子群里，用二面体群的直接计算完成；再把它用于 \(ws\)：若 \(\ell(ws)<\ell(w)\)，则 \((ws)\alpha_s>0\)，即 \(w\alpha_s=-(ws)\alpha_s<0\)；由 \(\Phi=\Phi^+\sqcup\Phi^-\) 得等价。

几何上（Lemma 2.2(3)）：\(xH_{\alpha_s}\) 是 \(xC\) 与 \(xsC\) 之间唯一的墙。\(xs<x\) 意味着从 \(C\) 出发，\(xsC\) 比 \(xC\) 更近，所以这面墙夹在 \(C\) 与 \(xC\) 之间。判据因此可以读成：“降长 \(\iff\) 下一步是朝 \(C\) 往回走”。

## 例子

**A₂**，\(w=st\)：\(w\alpha_s=\alpha_t\in\Phi^+\)，故 \(\ell(sts)=3>2\)；\(w\alpha_t=-(\alpha_s+\alpha_t)\in\Phi^-\)，故 \(\ell(stt)=\ell(s)=1<2\)。

**Ã₁**，\(w=(st)^n\)：\(w\alpha_s=\alpha_s+2n\delta\in\Phi^+\)，所以 \(\ell(ws)=2n+1\)；而 \(w\) 的约化字以 \(t\) 结尾，\(w\alpha_t\in\Phi^-\)。例如 \((st)\alpha_t=-(2\alpha_s+\alpha_t)\)。

## 在本问题中的作用

Hecke 乘法 \(T_wT_s\) 是否分叉，完全由 \(\ell(ws)<\ell(w)\) 决定（[[hecke-multiplication-rule]]）。这个判据把“分叉”翻译成根的符号，再经 Lemma 2.2(3) 翻译成“墙是否分隔两个 chamber”。Chen–Hu §2.3 正是用它把删除条件 (1.3) 改写为 Lemma 2.15“\(H_n\) 分隔 \(x_1C\) 与 \(e_{n-1}C\)”（[[chamber-path]]）。附录 A 的 Lemma A.1 与附录 B 中“\(zs<z\iff\alpha_s\in N(z)\)”也直接用它。

## 常见误区

左、右版本不要混用：右乘看 \(w\alpha_s\)，左乘看 \(w^{-1}\alpha_s\)。在 [[inversion-set]] 的约定 \(N(w)=\{\alpha>0: w\alpha<0\}\) 下，右下降 \(s\) 对应 \(\alpha_s\in N(w)\)。

## 出处

- Chen–Hu, arXiv:2503.06432v10, Lemma 2.2(3)；附录 A Lemma A.1 的证明（引用 Humphreys Proposition 5.7）。
- Humphreys 1990, §5.4 Theorem（单反射版本）、Proposition 5.7（一般反射版本）。
- Björner–Brenti 2005, Proposition 4.2.5。
