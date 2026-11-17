## 陈述

**命题（LeanProver）。** 设 \(C\) 是一个[[cone-boundary|延拓锥]]，并且每个边界根 \(\eta\in\partial C\) 都形如 \(-w^{-1}\alpha_t\)，其中 \(C(w)=C\)、\(\alpha_t\) 是单根。则 \(\partial C\) 的每个元素都是单根。

假设正是[[boundary-fold-roots|边界根都是折叠根]]（Tang 2026 Lemma 4.4）的结论。这个命题代替 Tang 预印本里从 Lemma 4.5 到 Theorem 5.4 的一段，结论相同，证明更短，并且不用反射子群理论。它在 Lean 里证明（[Lean 条目](#/lean/item/sharp-simple)），是本站形式化时找到的论证。被代替的那一段里，Proposition 4.6 与 Proposition 5.1 的陈述由它推出，Theorem 5.4 的陈述用同样的归纳证明；这三条陈述都已通过 comparator 认证（[4.6](#/lean/item/sharp-prop-4-6)、[5.1](#/lean/item/sharp-prop-5-1)、[5.4](#/lean/item/sharp-thm-5-4)）。Lean 确认的是这些陈述，不是 Tang 对它们的证明。

## 直观理解

把 \(C\) 看成一片 chamber，单位元 \(e\) 在其中。贴着 \(e\) 的墙恰好是单根的墙，所以要证的是：\(C\) 的每面围墙都贴着 \(e\)。

边界根 \(\gamma=d\alpha_j\) 的意思是：\(C\) 里的 chamber \(d\) 贴着墙 \(\gamma\)。做法是让 \(d\) 朝 \(e\) 走。在 \(d\) 处取一面朝 \(e\) 的墙 \(t\)（\(d\) 的一个右下降），它和 \(d\) 处已经贴着 \(C\) 的围墙的那些面板 \(J\) 一起，张成一个有限的“房间”：抛物子群 \(W_I\) 的陪集，\(I=J\cup\{t\}\)。在这个房间里把 \(d\) 换成 \(c=d\,(w_Iw_J)^{-1}\)。它仍然贴着墙 \(\gamma\)：\(\gamma=c\,\alpha_{j'}\)，其中 \(\alpha_{j'}=w_Iw_J\alpha_j\) 是单根。

唯一要担心的是 \(c\) 会不会跑出 \(C\)。会让它跑出去的围墙，从 \(d\) 看过去必须是这个房间里的一面墙；而“每个边界根都是折叠根”恰好说明，这样的墙只能是 \(d\) 处的面板本身，也就是 \(J\) 里的墙，它们不构成障碍。\(c\) 留在 \(C\) 里之后，数一下长度就知道 \(d=c\cdot w_Iw_J\) 是约化的：\(c\) 是 \(d\) 的前缀，是陪集 \(dW_I\) 里离 \(e\) 最近的元素，所以确实向 \(e\) 走近了一步。下面的反面例子里失败的正是这一点：\(c\) 跑出了 \(C\)，也不比 \(d\) 短。

## 证明

每个边界根都可以写成 \(\gamma=d\alpha_j\)，\(d\in C\)。对 \(\ell(d)\) 归纳，证明：只要 \(d\in C\) 且 \(d\alpha_j\in\partial C\)，\(d\alpha_j\) 就是单根。\(d=e\) 时显然。设 \(d\ne e\)，取 \(d\) 的一个右下降 \(t\)，令

\[
J=\{\,i\in S\mid d\alpha_i\in\partial C\,\},\qquad I=J\cup\{t\}.
\]

（\(t\notin J\)，因为 \(d\alpha_t<0\) 不是正根。）

**第 1 步：\(W_I\) 有限，每个代表 \(w\) 满足 \(wd=q\,w_I\)。** 对任何 \(C(w)=C\) 的 \(w\)：\(d\in C(w)\)，所以 \(wd\) 是约化的乘积，\(t\) 仍是 \(wd\) 的右下降；对 \(i\in J\)，\(d\alpha_i\in\partial C\subseteq N(w)\)（[[cone-boundary|Lemma 3.1]]），所以 \(wd\,\alpha_i<0\)。于是 \(I\) 的元素全是 \(wd\) 的右下降，\(W_I\) 有限（[[spherical-subset]]），并且 \(wd=q\,w_I\)，\(q\) 是陪集 \(qW_I\) 的最短代表（[[coset-representatives]]）。

**第 2 步：令 \(u=w_Iw_J\)，则对每个 \(\eta\in\partial C\)，\(u\,d^{-1}\eta\) 是正根。** 记 \(\beta=d^{-1}\eta\)，它是正根，因为 \(d\in C\)。\(u\in W_I\) 只翻转 \(W_I\) 的正根，所以若 \(u\beta<0\)，则 \(\beta\) 是 \(W_I\) 的正根。由假设取 \(w\) 使 \(C(w)=C\)、\(w\eta=-\alpha_{t'}\)，按第 1 步写 \(wd=q\,w_I\)，则

\[
q\,(-w_I\beta)=-wd\,\beta=-w\eta=\alpha_{t'}.
\]

\(-w_I\beta\) 是 \(W_I\) 的正根，写成 \(\sum_{i\in I}c_i\alpha_i\)（\(c_i\ge0\)）。各 \(q\alpha_i\) 都是正根，它们的非负组合是单根 \(\alpha_{t'}\)，所以只有一个 \(c_i\) 非零，\(-w_I\beta=\alpha_i\) 是单根。\(w_I\) 把 \(I\) 的单根映到 \(I\) 的单根的相反数，所以 \(\beta=-w_I\alpha_i\) 是 \(I\) 的单根 \(\alpha_{i'}\)。于是 \(d\alpha_{i'}=\eta\in\partial C\)，即 \(i'\in J\)。但对 \(i'\in J\)，\(u\alpha_{i'}=w_I(w_J\alpha_{i'})\) 是正根：\(w_J\alpha_{i'}\) 是 \(W_J\) 的负根，再被 \(w_I\) 翻回正的。这与 \(u\beta<0\) 矛盾。

**第 3 步：\(c=d\,u^{-1}\in C\)，并且 \(\ell(c)<\ell(d)\)。** 由第 2 步，\(c^{-1}\eta=u\,d^{-1}\eta>0\) 对所有边界根成立，所以由 Lemma 3.1，\(c\in C\)。长度：对 \(C\) 的一个代表 \(w\)，\(wc\) 与 \(wd\) 都是约化乘积，且

\[
wc=(wd\,w_I)(w_Iw_Jw_I)=q\cdot(w_Iw_Jw_I),
\]

长度是 \(\ell(q)+\ell(w_J)\)；而 \(\ell(wd)=\ell(w)+\ell(d)=\ell(q)+\ell(w_I)\)。两式相减，

\[
\ell(c)=\ell(d)-\bigl(\ell(w_I)-\ell(w_J)\bigr)<\ell(d),
\]

因为 \(J\subsetneq I\)。这个等式也说明 \(d=c\cdot u\) 是约化分解：\(c\) 是 \(d\) 的前缀，正是陪集 \(dW_I\) 的最短元。

**第 4 步：收尾。** \(\gamma=d\alpha_j=c\,(u\alpha_j)\)，而 \(u\alpha_j=w_I(w_J\alpha_j)\)：\(w_J\) 把 \(\alpha_j\) 映到 \(J\) 的某个单根的相反数，\(w_I\) 再把它映到 \(I\) 的某个单根 \(\alpha_{j'}\)。所以 \(\gamma=c\,\alpha_{j'}\)，\(c\in C\) 更短，由归纳假设 \(\gamma\) 是单根。∎

**用到的东西只有**：Lemma 3.1（见证与半空间描述）、Lemma 4.4 的结论，以及有限抛物子群的标准事实：最长元翻转 \(W_I\) 的全部正根；\(\ell(w_Ik)=\ell(kw_I)=\ell(w_I)-\ell(k)\)；最短陪集代表的长度可加；最长元把单根映到单根的相反数；最短代表把 \(W_I\) 的一个正根映到单根时，那个根本身是单根。这些标准事实在 Lean 里单独证明（[sharp-parabolic-length](#/lean/item/sharp-parabolic-length)）。

## 例子

**一步走回 \(e\)。** 取 \(A_2\)，\(S=\{s,t\}\)，锥 \(C=C(s)=\{e,t,ts\}\)，边界 \(\partial C=\{\alpha_s\}\)。代表 \(w=s\) 满足 \(w\alpha_s=-\alpha_s\)，假设成立。

- 取 \(d=ts\in C\)、\(j=t\)：\(d\alpha_t=t(\alpha_s+\alpha_t)=\alpha_s\in\partial C\)。
- \(d\alpha_s=-(\alpha_s+\alpha_t)\)，所以 \(J=\{t\}\)；\(d\) 的右下降是 \(s\)（证明里的 \(t\)），\(I=\{s,t\}\)。
- \(w_I=sts\)，\(w_J=t\)，\(u=w_Iw_J=ts\)，\(c=d\,u^{-1}=e\)，长度从 2 降到 0。
- \(u\alpha_t=ts\,\alpha_t=\alpha_s\)，于是 \(\gamma=c\,\alpha_s=\alpha_s\)：读出 \(\gamma\) 是单根。

```widget cone
group: A2
w: s
d: ts
j: t
steps: all
fallback: figures/a2-short-argument.svg
alt: 短论证在 A₂ 中的一步
caption: 图：阴影是锥 \(C(s)\)，它的边界只有墙 \(\alpha_s\)（蓝）。\(d=ts\) 贴着这面墙；房间 \(dW_I\)（紫色虚线）就是整个 \(W\)，其中离 \(e\) 最近的 chamber 是 \(c=e\)，它也贴着同一面墙。“重来”后可以逐步重放；“A₂：C(st)”是下面的反面例子，Ã₂ 里有一个从长度 10 的房间出发、五步沿墙走回 \(e\) 的例子。
```

**假设不能丢。** 仍取 \(A_2\)，锥 \(C=C(st)=\{e,s\}\)，边界 \(\partial C=\{\alpha_t,\ \alpha_s+\alpha_t\}\)。这个锥只有一个代表 \(w=st\)，它唯一的左下降 \(s\) 给出 \(-w^{-1}\alpha_s=\alpha_s+\alpha_t\)；没有 \(w\) 使 \(w\alpha_t\) 是单根的相反数（\(st\,\alpha_t=-(\alpha_s+\alpha_t)\)）。假设不成立，边界里也确实有非单根 \(\alpha_s+\alpha_t\)。看看证明在哪里断开：取 \(d=s\)、\(j=t\)，\(\gamma=s\alpha_t=\alpha_s+\alpha_t\)。\(d\alpha_s=-\alpha_s\)，\(d\alpha_t=\gamma\in\partial C\)，所以 \(J=\{t\}\)，\(I=\{s,t\}\)，\(u=w_Iw_J=ts\)。对边界根 \(\eta=\alpha_t\)，\(\beta=d^{-1}\eta=\alpha_s+\alpha_t\)，而 \(u\beta=ts(\alpha_s+\alpha_t)=-\alpha_t<0\)：第 2 步的结论失败，\(c=du^{-1}=s\cdot st=t\) 跑出了 \(C\)。

![A₂ 的锥 C(s) 与 C(st) 及其边界](figures/a2-cone-boundaries.svg)

*图：\(A_2\) 的六个 chamber 与三面墙。左边是锥 \(C(s)=\{e,t,ts\}\)，边界只有单根的墙 \(\alpha_s\)（蓝）；右边是锥 \(C(st)=\{e,s\}\)，边界是墙 \(\alpha_t\)（单根，蓝）与墙 \(\alpha_s+\alpha_t\)（非单根，橙）。墙 \(\alpha_s+\alpha_t\) 只贴着 chamber \(s\)，不贴着 \(e\)。*

## 在本问题中的作用

这是最优界证明的中心一步。有了它，\(C(y)\) 的边界只是若干单根 \(\{\alpha_i\mid i\in J\}\)，\(J\) 是 \(y\) 的右下降集，于是 \(y=u\,w_J\)（[[tang-prop-5-5|Proposition 5.5]]），证明转入[[parabolic-compression|抛物压缩]]。

**与 Tang 原路线的对照。** Tang 先证明整个边界 \(\partial C\) 是一个有限反射子群的典范单根系（Lemma 4.5、Proposition 4.6，用到 Dyer 的反射子群理论和二面体反射子群的反演集）；再用“有限子群含于某个有限抛物子群的共轭”和一个正则泛函，把边界写成 \(d\,\Pi_J\)（Proposition 5.1）；然后用 Bruhat 序的子字性质（Lemma 5.2）和弱序中有界子集的并（Lemma 5.3），最后得到边界就是 \(\Pi_K\)（Theorem 5.4）。这些被引用的经典结果 Mathlib 里都没有。短论证不经过反射子群，只用一个有限抛物子群的陪集，在 Lean 里约 460 行（`Simple.lean` 231 行，`ParabolicLength.lean` 228 行）。两条路线的输入（Lemma 4.4）和输出（边界由单根组成）一样，所以证明的其余部分不受影响。这一段的陈述现在都已认证：Proposition 4.6、5.1 和 Theorem 5.4 由短论证证明，Lemma 4.5、5.2 和 Lemma 5.3 的存在性部分单独证明（[4.5](#/lean/item/sharp-lemma-4-5)、[5.2](#/lean/item/sharp-lemma-5-2)、[5.3](#/lean/item/sharp-lemma-5-3)）。Tang 的证明里，只有 Lemma 4.5 和 Lemma 5.3 存在性部分的证明被形式化；Lemma 5.2 改用反演集证明，Lemma 5.3 中“最大公共后缀”的部分没有形式化。

## 常见误区

- 命题的假设是 Lemma 4.4 的结论，不是任意锥都成立的事实；上面的 \(C(st)\) 是反例。
- 归纳的对象是“贴着墙 \(\gamma\) 的 chamber \(d\)”，不是锥的代表 \(w\)；锥和墙在整个归纳中不变。
- 第 3 步的 \(c\) 是 \(d\) 的前缀：\(\ell(d)=\ell(c)+\ell(u)\)，\(d=c\cdot u\) 是约化分解。它是陪集 \(dW_I\) 里离 \(e\) 最近的元素，不是房间里与 \(d\) 相对的那个 chamber。

## 出处

- 本站形式化时找到的论证，Lean：`LusztigBound/Sharp/Simple.lean`、`LusztigBound/Sharp/ParabolicLength.lean`。
- 它代替的论文段落：Tang 2026 Lemma 4.5、Proposition 4.6、Proposition 5.1、Lemma 5.2、Lemma 5.3、Theorem 5.4。这一段的陈述都已认证（Lemma 5.3 只有存在性部分），Lean：`Challenge/Boundary.lean`、`LusztigBound/Sharp/Boundary.lean`、`LusztigBound/Sharp/TangLemmas.lean`。
- 有限抛物子群的标准事实：Humphreys 1990 §1.10；Björner–Brenti 2005 §2.4。
