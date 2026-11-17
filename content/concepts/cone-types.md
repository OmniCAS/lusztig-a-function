## 定义

对 \(w\in W\)，\(w\) 的（右）**cone type** 是

\[
\mathcal{T}(w)=\{v\in W : \ell(wv)=\ell(w)+\ell(v)\},
\]

即所有能接在 \(w\) 后面而不发生约化的元素（记作 \(\mathcal{T}(w)\)，以免与 Hecke 基 \(T_w\) 混淆）。全体 cone type 记作 \(\mathbb{T}=\{\mathcal{T}(w): w\in W\}\)。

用 Chen–Hu 的 [[inversion-set]] 约定 \(N(w)=\{\alpha>0: w\alpha<0\}\)，有以下等价刻画（由 Parkinson–Yau Proposition 1.14、Theorem 1.16 换算约定得到；他们的 \(\Phi(x)\) 等于这里的 \(N(x^{-1})\)）：

\[
v\in\mathcal{T}(w)\iff N(w)\cap N(v^{-1})=\varnothing\iff v^{-1}\beta\in\Phi^+\ \ \forall\,\beta\in N(w).
\]

进一步只需检查 elementary roots：

\[
\mathcal{T}(w)=\{v : v^{-1}\beta\in\Phi^+\ \ \forall\,\beta\in N(w)\cap E\}.
\]

理由：若 \(\beta\in N(w)\) 不是 elementary，则它支配某个 \(\gamma\ne\beta\)，且 \(\gamma\in N(w)\)；而 \(v^{-1}\gamma>0\) 推出 \(v^{-1}\beta>0\)（dominance 的定义）。沿 dominance 下降到 \(N(w)\) 中的极小元即可。

## 直观理解

几何上，\(N(w)\) 是分隔 \(C\) 与 \(w^{-1}C\) 的墙。\(v\in\mathcal{T}(w)\) 当且仅当 \(vC\) 位于所有这些墙靠 \(C\) 的一侧，即 \(C\) 位于从 \(w^{-1}C\) 到 \(vC\) 的某条最短 gallery 上。所以 cone type 是若干半空间之交，而且只需用 elementary roots 的那些半空间。

后果：\(\mathcal{T}(w)\) 只由 \(E(w)=N(w)\cap E\) 决定；由 [[elementary-roots]] 的有限性，cone type 只有有限多种（Parkinson–Yau Corollary 1.26）。Parkinson–Yau 的 Theorem 1 进一步证明：每个 cone type \(\mathcal{T}\in\mathbb{T}\) 有唯一的最短代表 \(m_{\mathcal{T}}\)，且它是所有满足 \(\mathcal{T}(w)=\mathcal{T}\) 的 \(w\) 的后缀。

## 例子

**A₂**：直接验算

\[
\mathcal{T}(e)=W,\ \ \mathcal{T}(s)=\{e,t,ts\},\ \ \mathcal{T}(t)=\{e,s,st\},\ \ \mathcal{T}(st)=\{e,s\},\ \ \mathcal{T}(ts)=\{e,t\},\ \ \mathcal{T}(sts)=\{e\}.
\]

6 个互不相同（有限群中 \(\mathcal{T}(w)\) 的最长元是 \(w^{-1}w_0\)，故 cone type 决定 \(w\)）。

**Ã₁**：非单位元的约化字唯一且交替。以 \(s\) 结尾的 \(w\) 满足 \(E(w)=\{\alpha_s\}\)，\(\mathcal{T}(w)=\{e,t,ts,tst,\dots\}\)；以 \(t\) 结尾的对称。连同 \(\mathcal{T}(e)=W\)，共 3 个 cone type，最短代表为 \(e,s,t\)。

**Ã₂**：Parkinson–Yau Figure 13 给出 16 个 cone type（gate 数 \(|\Gamma|=16\)），而 \(|E|=6\)。

**球形最长元**：对球形 \(I\)，\(\mathcal{T}(w_I)={}^IW=\{v : \ell(sv)>\ell(v)\ \forall s\in I\}\)。

## 在本问题中的作用

最优界的证明也建立在 cone type 上：Tang 的延拓锥 \(C(w)\) 就是 \(\mathcal{T}(w)\)，证明的核心是研究最短的 \(y\) 的锥的边界（[[cone-boundary]]、[[boundary-simple-roots]]）。

LeanProver 的 sandwich 研究线完全建立在 cone type 上。对球形 \(I\)，sandwich 命题“\(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\) 对所有 \(x\in W^I,\ y\in{}^IW\)”等价于“\(\mathcal{T}(xw_I)=\mathcal{T}(w_I)\) 对所有 \(x\in W^I\)”；再假设 \(\ell(w_I)=N(W)\)，它又等价于 \(w_I\) 是右下降集恰为 \(I\) 的唯一最短 cone-type 代表（[[sandwich-cone-type]]）。有限多个 cone type 使这成为可由 [[cone-type-automaton]] 判定的有限问题。

## 常见误区

- 左右约定：这里是右 cone type（\(v\) 接在 \(w\) 右边）。Parkinson–Yau 的公式写成 \(\mathcal{T}(x^{-1})=\bigcap_{\beta\in\Phi(x)}H^+_\beta\)，代入时要换成 \(N\)。
- cone type 的个数不超过不同 \(E(w)\) 的个数，并且可以严格更小：不同的 \(E(w)\) 可给出同一 cone type（Example 5.3 中 174 对 100）。

## 出处

- Parkinson–Yau, Adv. Math. 398 (2022), arXiv:2107.09962, §1.7（定义）、Proposition 1.14、Theorem 1.16、Corollary 1.26、Theorem 1、Figure 13。
- Brink–Howlett, Math. Ann. 296 (1993)。
- 项目报告 `maximal-spherical-sandwich.md`“一个等价的 cone-type 表述”；文献笔记 `library/parkinson-yau-2022-cone-types.md`。
