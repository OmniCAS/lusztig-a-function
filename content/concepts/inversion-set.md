## 定义

对 \(w\in W\)，按 Chen–Hu 附录 B 的约定，\(w\) 的**反演集**（inversion set）是

\[
N(w)=\{\alpha\in\Phi^+ : w\alpha\in\Phi^-\},
\]

即被 \(w\) 翻成负根的正根（[[root-system]]）。基本性质：

1. \(|N(w)|=\ell(w)\)。
2. 若 \(w=s_1s_2\cdots s_k\) 是约化表达式，则
\[
N(w)=\{\beta_1,\dots,\beta_k\},\qquad \beta_j=s_k s_{k-1}\cdots s_{j+1}\,\alpha_{s_j}.
\]
3. \(N(w)=\{\alpha\in\Phi^+ : \ell(w\sigma_\alpha)<\ell(w)\}\)，即 \(N(w)\) 对应 \(w\) 的“右反演反射”。
4. 若 \(\ell(ws)>\ell(w)\)，则 \(N(ws)=\{\alpha_s\}\sqcup sN(w)\)；更一般地，\(\ell(uv)=\ell(u)+\ell(v)\) 时 \(N(uv)=N(v)\sqcup v^{-1}N(u)\)。

## 直观理解

在对偶空间的 chamber 图像中（[[chambers-tits-cone]]），\(\beta\in N(w)\) 当且仅当根超平面 \(H_\beta\) 分隔 \(C\) 与 \(w^{-1}C\)。所以 \(N(w)\) 就是“从 \(C\) 走到 \(w^{-1}C\) 必须穿过的墙”，墙数等于长度。性质 2 是说：沿约化字走一步穿过一面新墙，且不重复。

性质 4 是递推公式：右乘一个使长度增加的 \(s\) 时，旧反演集整体被 \(s\) 搬动（\(s\) 只把 \(\alpha_s\) 变成负根，而 \(\alpha_s\notin N(w)\)，所以 \(sN(w)\subseteq\Phi^+\)），再添上一个新成员 \(\alpha_s\)。这个递推正是 Brink–Howlett 自动机的转移规则的来源，也是附录 B 归纳步骤 (I) 中取 \(\mathcal{Q}'=s\mathcal{Q}_z\) 的原因。另一个常用事实是反演集“对 dominance 向下封闭”：若 \(\alpha\in N(w)\) 且 \(\alpha\) 支配 \(\beta\)，则 \(\beta\in N(w)\)（[[dominance-order]]）。

## 例子

**A₂**，\(w=st\)：由性质 2，\(\beta_1=t\alpha_s=\alpha_s+\alpha_t\)，\(\beta_2=\alpha_t\)，所以

\[
N(st)=\{\alpha_t,\ \alpha_s+\alpha_t\}.
\]

验证：\(st(\alpha_t)=-(\alpha_s+\alpha_t)\in\Phi^-\)，\(st(\alpha_s+\alpha_t)=-\alpha_s\in\Phi^-\)，而 \(st(\alpha_s)=\alpha_t\in\Phi^+\)。又 \(N(sts)=\Phi^+\)。

```widget chambers
group: A2
w: st
view: winv
caption: 图：\(w=st\) 画成房间 \(w^{-1}C=tsC\)；分隔它与 \(C\) 的墙恰是 \(N(st)=\{\alpha_t,\alpha_s+\alpha_t\}\)，图上的编号是 \(\beta_j\) 的下标 \(j\)。切换到“画 \(wC\)”看 \(N(w^{-1})\)；别的 \(w\) 和 \(B_2\)、\(G_2\)、\(\widetilde A_2\) 都可以试。
```

**Ã₁**（\(\delta=\alpha_s+\alpha_t\)）：\(N(st)=\{\alpha_t,\ \alpha_t+\delta\}\)，一般地

\[
N\big((st)^n\big)=\{\alpha_t,\ \alpha_t+\delta,\ \dots,\ \alpha_t+(2n-1)\delta\}.
\]

## 在本问题中的作用

- 附录 B 的 Theorem B.1（[[appendix-b-theorem]]）在 \(N(y)\cap N(z)\) 中找 2-spherical 集；Lemma B.3 说同一 \(N(w)\) 中两根满足 \(B(\alpha,\beta)>-1\)（[[inversion-set-inner-products]]）。
- 长度可加性的判据：\(\ell(uv)=\ell(u)+\ell(v)\) 当且仅当 \(N(u)\cap N(v^{-1})=\varnothing\)。这正是 [[cone-types]] 与 sandwich 命题的语言。
- \(N(w)\) 中的 elementary roots 决定 cone type（[[elementary-roots]]）。

## 常见误区

不同文献的约定不同。Parkinson–Yau 记 \(\Phi(w)=\{\alpha\in\Phi^+ : w^{-1}\alpha<0\}\)，它等于这里的 \(N(w^{-1})\)（“左反演”）。引用别处的公式（如 cone type 公式、自动机转移）前必须先换算约定，否则 \(w\) 与 \(w^{-1}\) 会搞反。

## 出处

- Chen–Hu, arXiv:2503.06432v10, 附录 B（\(N(w)\) 的定义、Theorem B.1、Lemma B.3）。
- Humphreys 1990, §5.6（被翻转的正根个数等于长度）。
- Parkinson–Yau, Adv. Math. 398 (2022), arXiv:2107.09962, Proposition 1.2、1.14（采用 \(\Phi(w)=N(w^{-1})\) 的约定）。
- Björner–Brenti 2005, §4.4（约定未逐条核对）。
