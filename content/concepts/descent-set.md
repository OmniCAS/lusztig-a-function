## 定义

对 \(w\in W\)，右、左下降集（descent sets）为

\[
D_R(w)=\{s\in S:\ell(ws)<\ell(w)\},\qquad D_L(w)=\{s\in S:\ell(sw)<\ell(w)\}.
\]

显然 \(D_L(w)=D_R(w^{-1})\)。Chen–Hu 用 Bruhat 序记号写成 \(ws<w\)；对 \(s\in S\)，这与 \(\ell(ws)<\ell(w)\) 等价。

等价刻画（对 \(s\in S\)）：

\[
s\in D_R(w)\iff w\text{ 有以 }s\text{ 结尾的约化字}\iff w\alpha_s\in\Phi^-\iff wH_{\alpha_s}\text{ 分隔 }C\text{ 与 }wC .
\]

第一个等价来自 [[exchange-condition]]，后两个是 Chen–Hu Lemma 2.2(3)（[[descent-root-criterion]]）。

**下降集总是球形的**：令 \(J=D_R(w)\)，则 \(W_J\) 有限，且 \(w=u\,w_J\)，\(\ell(w)=\ell(u)+\ell(w_J)\)，其中 \(u\in W^J\)、\(w_J\) 是 \(W_J\) 的最长元。理由：按 [[coset-representatives]] 写 \(w=uv\)（\(u\in W^J\)，\(v\in W_J\)，长度可加）；每个 \(s\in J\) 也是 \(v\) 的右下降；而 \(W_J\) 中只要有一个元素以 \(J\) 的每个生成元为右下降，\(W_J\) 就有限且该元素是最长元（Lusztig 2003 Lemma 9.8 的证明）。

## 直观理解

下降集回答：从右边（左边）能剥掉哪些生成元。Hecke 乘法 \(T_wT_s\) 恰在 \(s\in D_R(w)\) 时出现分支。

## 例子

- \(A_2\)：\(D_R(e)=\varnothing\)，\(D_R(s)=\{s\}\)，\(D_R(st)=\{t\}\)，\(D_R(ts)=\{s\}\)，\(D_R(sts)=\{s,t\}\)；而 \(D_L(st)=\{s\}\ne D_R(st)\)。
- \(S_n\) 中 \(s_i\in D_R(w)\) 当且仅当 \(w(i)>w(i+1)\)，即单行记号中的“下降位置”，名字由此而来。
- 无限二面体群：\(w\ne e\) 时 \(D_R(w)\) 恰为约化字的最后一个字母；\(D_R(w)=\{s,t\}\) 不会出现，与 \(W\) 无限一致。

## 在本问题中的作用

- [[hecke-multiplication-rule]]：\(s\notin D_R(w)\) 时 \(T_wT_s=T_{ws}\)；\(s\in D_R(w)\) 时 \(T_wT_s=T_{ws}+\xi_sT_w\)。
- [[deletion-sequence]]：Chen–Hu v10 式 (1.3) 要求每个被删字母是当前元素的右下降。
- [[spherical-subset]]：\(D_L(w_I)=D_R(w_I)=I\)。[[sandwich-cone-type]] 的 gate 表述是“\(w_I\) 是右下降集恰为 \(I\) 的唯一最短 cone-type 代表”；项目报告 `maximal-spherical-sandwich.md` 用“右下降集总是球形”说明：当 \(\ell(w_I)=N(W)\) 时，\(D_R(xw_I)\) 不能严格包含 \(I\)。
- [[coset-representatives]]：\(W^I=\{w:D_R(w)\cap I=\varnothing\}\)。

## 常见误区

- Lusztig 2003 §8.5 把左、右下降集记为 \(L(w)\)、\(R(w)\)，与权函数 \(L\) 同一个字母，阅读时注意区分。本站统一用 \(D_L,D_R\)。
- \(D_L(w)\) 与 \(D_R(w)\) 一般不同（如 \(A_2\) 中的 \(st\)）；sandwich 命题中左侧用 \(D_R(x)\cap I=\varnothing\)，右侧用 \(D_L(y)\cap I=\varnothing\)，方向不能弄反。

## 出处

- Lusztig 2003 §8.5、Lemmas 9.7–9.8。
- Björner–Brenti 2005 第 1 章（\(D_L,D_R\) 记号）。
- Chen–Hu v10 Lemma 2.2(3)、式 (1.3)。
- 项目报告 `maximal-spherical-sandwich.md`。
