## 陈述

**Tang 2026 Proposition 5.5.** 设 \(D\) 是结构常数的最大次数，\(f_{a,y,y}\) 的次数为 \(D\)，并且 \(y\) 在所有这样的元素中最短。记 \(J\) 为 \(y\) 的右下降集。则 \(W_J\) 有限，并且

\[
y=u\,w_J,\qquad \ell(y)=\ell(u)+\ell(w_J),\qquad \ell(u\,w_J\,u^{-1})=2\ell(u)+\ell(w_J),
\]

其中 \(w_J\) 是 \(W_J\) 的最长元，\(u\) 是陪集 \(yW_J\) 的最短代表。

**证明。** 由[[boundary-fold-roots|边界根都是折叠根]]与[[boundary-simple-roots|边界根都是单根]]，\(C(y)\) 的每个边界根都是单根。哪些单根是边界根？\(\alpha_i=e\cdot\alpha_i\) 是边界根，当且仅当 \(s_i\notin C(y)\)，即 \(\ell(ys_i)<\ell(y)\)，即 \(i\in J\)。所以

\[
\partial C(y)=\{\alpha_i\mid i\in J\}.
\]

\(J\) 的元素都是 \(y\) 的右下降，所以 \(W_J\) 有限（[[spherical-subset]]），\(y=u\,w_J\) 且长度可加（[[coset-representatives]]）。\(u\) 没有 \(J\) 中的右下降，所以不翻转任何 \(\alpha_i\)（\(i\in J\)），即 \((u^{-1})^{-1}\alpha_i=u\alpha_i>0\)。由 [[cone-boundary|Lemma 3.1]] 的半空间描述，\(u^{-1}\in C(y)\)：

\[
\ell(u\,w_J\,u^{-1})=\ell(y\,u^{-1})=\ell(y)+\ell(u)=2\ell(u)+\ell(w_J).\qquad\blacksquare
\]

## 直观理解

\(y\) 的样子是“走到 \(u\)，在一个有限的房间 \(uW_J\) 里走到最远的角 \(u\,w_J\)”。Proposition 5.5 再说：从这个角出发沿 \(u^{-1}\) 原路返回，长度一直增加，\(u\,w_J\,u^{-1}\) 没有任何约化。也就是说，\(y\) 在 \(J\) 方向上被“卡死”，而在其他方向上完全自由。

## 例子

- **\(A_2\)，\(L=\ell\)**：最短的 \(y\) 是 \(w_0\)，\(J=S\)，\(u=e\)。
- **\(\widetilde A_1\)，\(L=\ell\)**：最短的 \(y\) 是 \(s\)，\(J=\{s\}\)，\(u=e\)。

在这些小例子里 \(u=e\)。结论的形状可以这样看：在 \(A_2\) 中取 \(u=t\)、\(J=\{s\}\)，则 \(u\,w_J\,u^{-1}=tst\)，长度 \(3=2\cdot1+1\)，确实约化；而取 \(u=s\)、\(J=\{s\}\) 就不行（\(u\) 有 \(J\) 中的右下降，\(sss=s\)）。

## 在本问题中的作用

\(u\,w_J\,u^{-1}\) 约化正是[[parabolic-compression|抛物压缩]]的上界需要的：它保证 \(T_uT_{(uw_J)^{-1}}=T_{uw_Ju^{-1}}\) 是单个基元素，于是“\(T_a^KT_u\) 中 \(T_{uw_J}\) 的系数”等于“\(T_a^K\) 中 \(T_{uw_Ju^{-1}}\) 的系数”，后者的次数至多 \((K-1)D\)。没有这一条，上界里会多出一个至多为 \(D\) 的次数，不等式就失去内容。Lean 条目：[sharp-prop-5-5](#/lean/item/sharp-prop-5-5)。

## 常见误区

- \(J\) 是 \(y\) 的**右**下降集，不是任意一个球形子集；\(W_J\) 有限是结论，不是假设。
- Proposition 5.5 不说 \(L(w_J)=N_L(W)\)；\(D\le L(w_J)\) 由压缩得到，\(L(w_J)\le N_L(W)\) 只是因为 \(W_J\) 有限。

## 出处

- Tang 2026 Proposition 5.5（论文从 Theorem 5.4 得到；本站从[[boundary-simple-roots|短论证]]得到）。
- Lean：`LusztigBound/Sharp/Simple.lean`、`LusztigBound/Sharp/Main.lean`；论文形式的陈述（另含 \(C(y)=C(w_J)\)）由 comparator 认证，`Challenge/Boundary.lean` 的 `tang_proposition_5_5`（[Lean 条目](#/lean/item/sharp-prop-5-5)）。
