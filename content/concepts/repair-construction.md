## 内容

设 \(n\ge2\)，且 \(\mathfrak{Q}_{n-1}\) 已满足 \(\mathbf{C},\mathbf{I},\mathbf{H},\mathbf{S},\mathbf{U}(n-1)\)（[[induction-invariants]]）。Chen–Hu v10 §3.1 把 \(\mathfrak{Q}_{n-1}\) 分成 \(\mathfrak{A}\sqcup\mathfrak{B}\)，并令（式 (3.1)）

\[
\mathfrak{Q}_n=\sigma_n(\mathfrak{A})\cup\mathfrak{B}\cup\{H_n\},
\]

其中 \(\sigma_n\) 是关于新墙 \(H_n\) 的反射。\(\mathfrak{A}\) 按层定义：

\[
\mathfrak{A}_0:=\{P\in\mathfrak{Q}_{n-1}:\ P\ \text{分隔}\ x_1C\ \text{与}\ e_nC\},
\]

\[
\mathfrak{A}_{i+1}:=\{P\in\mathfrak{Q}_{n-1}\setminus(\mathfrak{A}_0\sqcup\cdots\sqcup\mathfrak{A}_i):\ P\ \text{不与}\ \sigma_n\mathfrak{A}_i\ \text{两两相交}\}.
\]

由于空集与任何墙两两相交，一旦某个 \(\mathfrak{A}_l=\varnothing\)，此后各层全为空；\(\mathfrak{Q}_{n-1}\) 有限，这样的 \(l\) 存在。最后（式 (3.2)）

\[
\mathfrak{A}:=\mathfrak{A}_0\sqcup\cdots\sqcup\mathfrak{A}_{l-1},\qquad
\mathfrak{B}:=\mathfrak{Q}_{n-1}\setminus\mathfrak{A},\qquad
\mathfrak{Q}_n:=\sigma_n(\mathfrak{A})\cup\mathfrak{B}\cup\{H_n\}.
\]

\(n=1\) 时 \(\mathfrak{Q}_1=\{H_1\}\)。

**为什么不能直接取 \(\{H_1,\dots,H_p\}\).** 被删各步所穿的墙不一定两两相交（下面的例子 1）。论文因此逐步构造 \(\mathfrak{Q}_n\)，并指出连"只翻 \(\mathfrak{A}_0\)"也不够：\(\sigma_n(\mathfrak{A}_0)\cup(\mathfrak{Q}_{n-1}\setminus\mathfrak{A}_0)\cup\{H_n\}\) 可能不满足 \(\mathbf{I}(n)\)，因为 \(\sigma_n(\mathfrak{A}_0)\) 可能与留下的墙不相交（例子 2）。

**论文证明了什么.**

- \(\mathbf{C}(n)\)：Lemma 3.8 与 Lemma 3.3(1)。
- \(\mathbf{I}(n)\)：Lemma 3.9 与 Lemma 3.10。
- \(\mathbf{S}(n)\)、\(\mathbf{U}(n)\)：需要 [[prop-3-11]]，即 \(\mathfrak{B}_\sigma\subseteq\mathfrak{B}\)。

## 直观理解

**哪些墙必须翻.** \(\mathfrak{A}_0\) 中的墙分隔 \(x_1C\) 与 \(e_nC\)，留着会破坏 \(\mathbf{U}(n)\)。

**为什么用 \(\sigma_n\) 翻.** \(\sigma_n\) 交换 \(e_{n-1}C\) 与 \(e_nC\)。\(\mathbf{U}(n-1)\) 说 \(P\) 不分隔 \(x_1C\) 与 \(e_{n-1}C\)；借助 Lemma 2.13 可以证明 \(\sigma_n x_1C\) 与 \(x_1C\) 在 \(P\) 同侧，从而翻过来的 \(\sigma_nP\) 不分隔 \(x_1C\) 与 \(e_nC\)（Lemma 3.5(2)）。反射还保持相交关系并固定 \(H_n\)，所以 \(\sigma_n(\mathfrak{A})\) 内部仍两两相交，且与 \(H_n\) 相交（Lemma 3.10）。

**传播.** \(\sigma_n(\mathfrak{A}_0)\) 可能与某些留下的墙不相交。\(\mathbf{I}(n)\) 迫使这些墙也一起翻（\(\mathfrak{A}_1\)）；翻过来的 \(\sigma_n(\mathfrak{A}_1)\) 又可能与别的墙冲突（\(\mathfrak{A}_2\)），直到不再有冲突。论文指出每个 \(\mathfrak{A}_i\) 都是被 \(\mathbf{U}(n)\) 与 \(\mathbf{I}(n)\) 强制的。

**大小不变.** \(\sigma_n(\mathfrak{A}_i)\) 与 \(\mathfrak{Q}_{n-1}\) 不交（Lemma 3.8）：\(i=0\) 时由 Lemma 3.5(2) 与 \(\mathbf{U}(n-1)\)；\(i\ge1\) 时，若 \(\sigma_nP\in\mathfrak{Q}_{n-1}\)，它会与 \(\mathfrak{A}_{i-1}\) 中某面墙不相交，与 \(\mathbf{I}(n-1)\) 矛盾。

**几何图像.** 论文 Figure 5 画出 \(\mathfrak{Q}_{n-1}\) 的分划：一串 \(\mathfrak{A}_0,\mathfrak{A}_1,\dots,\mathfrak{A}_{l-1}\) 组成 \(\mathfrak{A}\)，其余是 \(\mathfrak{B}\)，而 \(\mathfrak{B}_\sigma\) 位于 \(\mathfrak{B}\) 内部。Figure 6（Lemma 3.5）可以这样描述：

- \(H_n\) 水平放置，\(P\in\mathfrak{A}_0\) 与 \(\sigma_nP\) 关于 \(H_n\) 对称地斜穿；
- \(x_1C\)、\(e_nC\) 在 \(H_n\) 上方，它们的镜像 \(\sigma_nx_1C\)、\(e_{n-1}C\) 在下方，\(x_nC\) 与 \(x_ns_{i_n}C\) 紧贴 \(H_n\) 的两侧；
- \(P\) 把 \(\{x_1C,\sigma_nx_1C,e_{n-1}C\}\) 与 \(\{x_nC,x_ns_{i_n}C,e_nC\}\) 分开；
- \(\sigma_nP\) 把 \(\{x_1C,\sigma_nx_1C,e_nC\}\) 与 \(\{x_nC,x_ns_{i_n}C,e_{n-1}C\}\) 分开。

可见翻过来的 \(\sigma_nP\) 满足 \(\mathbf{U}(n)\)，同时仍分隔 \(x_1C\) 与 \(x_ns_{i_n}C\)。

## 例子

以下两个例子由本页按定义在几何表示中直接计算，可逐步手算核对；它们不是论文内容。

设定：仿射 \(\widetilde A_2\)，生成元 \(r,s,t\) 两两 \(m=3\)，\(\delta=\alpha_r+\alpha_s+\alpha_t\)（\(B(\delta,\cdot)=0\)）。在切片 \(\langle f,\delta\rangle=1\) 上，墙 \(H_{\beta+k\delta}\) 是直线 \(\langle f,\beta\rangle=-k\)；两面墙相交当且仅当直线不平行（[[pairwise-intersection]]）。

**例子 1：\(\{H_1,H_2,H_3\}\) 不是相交集.** 取 \(x=rsrtr\)，约化式 \(y=trtst\)，\(I=(1,3,5)\)。三次降长依次是 \(\ell(rsrtr\cdot t)=4<5\)、\(\ell(rsrt\cdot t)=3<4\)、\(\ell(rsrts\cdot t)=4<5\)。算得

\[
H_1=H_{\alpha_s},\qquad H_2=H_{\delta+\alpha_r},\qquad H_3=H_{\delta-\alpha_s}.
\]

\(B(\alpha_s,\delta-\alpha_s)=-1\)，所以 \(H_1\) 与 \(H_3\) 不在 \(U^\circ\) 中相交：在切片上它们是平行直线 \(\langle f,\alpha_s\rangle=0\) 与 \(\langle f,\alpha_s\rangle=1\)。

构造的过程：\(n=2\) 时 \(\mathfrak{A}_0=\{H_1\}\)，\(H_1\) 被换成 \(\sigma_2H_1=H_{\delta+\alpha_r+\alpha_s}\)；\(n=3\) 时 \(\mathfrak{A}=\varnothing\)。结果

\[
\mathfrak{Q}_3=\{H_{\delta+\alpha_r+\alpha_s},\ H_{\delta+\alpha_r},\ H_{\delta-\alpha_s}\},
\]

三条直线的方向 \(\alpha_r+\alpha_s,\ \alpha_r,\ \alpha_s\) 两两不同，所以确实是相交集。新墙 \(H_{\delta+\alpha_r+\alpha_s}\) 恰好是 gallery 在第 2 步（未删除的 \(s_2=r\)）穿过的墙。

**例子 2：传播层 \(\mathfrak{A}_1\neq\varnothing\).** 取同一个 \(x=rsrtr\)，约化式 \(y=trsts\)，\(I=(1,4,5)\)。此时 \(H_1=H_{\alpha_s}\)，\(H_2=H_{\alpha_r+\alpha_s}\)，\(H_3=H_{\delta+\alpha_r}\)。

- \(n=2\)：没有墙被翻，\(\mathfrak{Q}_2=\{H_{\alpha_s},H_{\alpha_r+\alpha_s}\}\)。
- \(n=3\)：\(\mathfrak{A}_0=\{H_{\alpha_s}\}\)，\(\sigma_3H_{\alpha_s}=H_{\delta+\alpha_r+\alpha_s}\)。它与留下的 \(H_{\alpha_r+\alpha_s}\) 平行（内积为 1），所以 \(\mathfrak{A}_1=\{H_{\alpha_r+\alpha_s}\}\)，后者被翻成 \(\sigma_3H_{\alpha_r+\alpha_s}=H_{\delta-\alpha_s}\)。

最终 \(\mathfrak{Q}_3=\{H_{\delta+\alpha_r+\alpha_s},H_{\delta-\alpha_s},H_{\delta+\alpha_r}\}\)。

注意此例中 \(\{H_1,H_2,H_3\}\) 本身就是相交集（方向 \(\alpha_s,\alpha_r+\alpha_s,\alpha_r\)），但为了满足 \(\mathbf{U}(3)\)，构造仍然要翻墙。

## 在本问题中的作用

这个构造产生 [[chen-hu-thm-1-4]] 所需的相交集 \(\mathfrak{Q}_p\)。其中最微妙的一点由 [[prop-3-11]] 解决。

令 \(\mathfrak{B}_\sigma:=\{P\in\mathfrak{Q}_{n-1}:\sigma_nP\ \text{分隔}\ x_1C\ \text{与}\ e_nC\}\)。这些墙一旦被翻，就会破坏 \(\mathbf{U}(n)\)。传播层 \(\mathfrak{A}_i\)（\(i\ge1\)）只因相交性而被迫翻转，先验地可能把 \(\mathfrak{B}_\sigma\) 中的墙拖进来。Proposition 3.11 说这不会发生。

在 \(\mathbf{S}(n)\) 的证明中，对 \(P\in\sigma_n(\mathfrak{A})\)，Proposition 3.11 给出"\(P\) 不分隔 \(x_1C\) 与 \(e_nC\)"。由此再推出 \(x_1C\) 与 \(\sigma_nx_1C\) 在 \(P\) 同侧，最终得到 \(P\) 分隔 \(x_1C\) 与 \(x_ns_{i_n}C\)。在 \(\mathbf{U}(n)\) 的证明中，它直接就是所需结论。详细推导见 [[prop-3-11]]。

## 常见误区

- \(\mathfrak{A}\) 不只是 \(\mathfrak{A}_0\)；传播层是必要的（例子 2）。
- \(\mathfrak{Q}_n\) 不是"\(\mathfrak{Q}_{n-1}\) 加一面墙"：一部分旧墙被换成了镜像。
- 翻墙是由 \(\mathbf{U}(n)\) 驱动的，不只是为了相交性。
- 附录 B 的平行构造 \(\mathcal{Q}'=\mathcal{A}\cup s\mathcal{B}\cup\{\alpha_s\}\) 中，被反射的是 \(\mathcal{B}\)、保留的是 \(\mathcal{A}\)，字母角色与这里相反（[[appendix-b-theorem]]）。

## 出处

- Chen–Hu v10 §3.1：式 (3.1)–(3.2) 与"只翻 \(\mathfrak{A}_0\) 不够"的说明，Figure 5。
- Chen–Hu v10 §3.2–3.3：Lemmas 3.3–3.10，Figure 6（Lemma 3.5）。Remark 3.2 只是五个字母的记忆说明。
- 项目报告 proof-strategy.md §3–5。
