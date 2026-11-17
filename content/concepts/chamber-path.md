## 内容

固定 \(x,y\in W\)、约化表达式 \(y=s_1\cdots s_k\)，以及满足 (1.3) 的允许删除序列 \(1\le i_1<\cdots<i_p\le k\)（[[deletion-sequence]]）。Chen–Hu v10 §2.3 引入记号（\(1\le n\le p\)）：

\[
x_n:=xs_1s_2\cdots s_{i_n-1},\qquad
\sigma_n:=x_ns_{i_n}x_n^{-1},\qquad
e_n:=\sigma_n\cdots\sigma_1,\quad e_0:=e,
\]

\(H_n\in\mathfrak{P}\) 是反射 \(\sigma_n\) 的墙。\(x_n\) 中不删任何字母；\(\sigma_n\) 是把 \(x_nC\) 翻到 \(x_ns_{i_n}C\) 的反射，\(H_n=x_nH_{\alpha_{s_{i_n}}}\) 是这两个 chamber 之间的墙。

**Gallery.** 记 \(\widetilde{x}_j:=xs_1\cdots s_j\)（\(\widetilde{x}_0=x\)），得到 chamber 序列

\[
xC=\widetilde{x}_0C,\ \widetilde{x}_1C,\ \dots,\ \widetilde{x}_kC=xyC .
\]

由 [[chamber-distance]]（Lemma 2.2），相邻两个 chamber 只被一面墙 \(\widetilde{x}_{j-1}H_{\alpha_{s_j}}\) 分隔。因为 \(s_1\cdots s_k\) 约化，\(\widetilde{x}_{j'}C\) 与 \(\widetilde{x}_jC\)（\(j'<j\)）的距离恰为 \(j-j'\)，分隔它们的墙恰是 \(\widetilde{x}_{j'}H_{\alpha_{s_{j'+1}}},\dots,\widetilde{x}_{j-1}H_{\alpha_{s_j}}\)。所以每面墙只被穿过一次：\(\widetilde{x}_{j-1}H_{\alpha_{s_j}}\) 的一侧是 \(xC,\dots,\widetilde{x}_{j-1}C\)，另一侧是 \(\widetilde{x}_jC,\dots,xyC\)。

由此得到三条结论：

- **Lemma 2.14.** 对每个 \(n\)，\(x_1C\) 与 \(x_nC\) 在 \(H_n\) 同侧，\(x_ns_{i_n}C\) 在另一侧。
- **Lemma 2.15.** 对每个 \(n\)，\(H_n\) 分隔 \(x_1C\) 与 \(e_{n-1}C\)。
- **Corollary 2.16.** \(x_1C\) 与 \(e_nC\) 在 \(H_n\) 同侧。这是因为 \(\sigma_n\) 交换 \(e_{n-1}C\) 与 \(e_nC\)。

**Lemma 2.15 的证明要点.** 令 \(x'_n\) 为 (1.3) 的右边，即删去 \(s_{i_1},\dots,s_{i_{n-1}}\)、读到 \(s_{i_n}\) 之前的元素。(1.3) 即 \(x'_ns_{i_n}<x'_n\)，由 Lemma 2.2(3) 等价于"\(x'_nH_{\alpha_{s_{i_n}}}\) 分隔 \(C\) 与 \(x'_nC\)"。用 \(e_{n-1}\) 作用，并利用恒等式

\[
e_{n-1}x'_n=x_n
\]

（对 \(n\) 归纳即可，关键一步是 \(\sigma_{n-1}x_{n-1}=x_{n-1}s_{i_{n-1}}\)），得到"\(H_n\) 分隔 \(e_{n-1}C\) 与 \(x_nC\)"。再由 Lemma 2.14，\(x_1C\) 与 \(x_nC\) 在 \(H_n\) 同侧，于是 \(H_n\) 分隔 \(x_1C\) 与 \(e_{n-1}C\)。

## 直观理解

删除后的真实路径是"折叠"的：每删一次，路径在相应的墙处被反射回来。\(e_{n-1}\) 把前 \(n-1\) 次折叠展开，使真实路径与不删字母的 gallery 重合，基本 chamber \(C\) 随之被搬到 \(e_{n-1}C\)。

于是代数条件"第 \(n\) 次删除发生在下降处"变成了纯几何条件：

- **\(H_n\) 分隔 \(x_1C\) 与 \(e_{n-1}C\)**（Lemma 2.15）；
- 反射之后，**\(x_1C\) 与 \(e_nC\) 在 \(H_n\) 同侧**（Corollary 2.16）。

这两个方向相反的位置关系驱动了整个归纳（[[induction-invariants]]）。

## 例子

取 \(A_2\)，\(x=y=w_0=sts\)，\(I=\{1,2,3\}\)，即 [[deletion-sequence]] 例子中的 \(\xi^3\) 项。gallery 为 \(w_0C\to stC\to sC\to C\)。

- \(x_1=sts\)，\(x_2=st\)，\(x_3=s\)；
- \(H_1=H_{\alpha_t}\)，\(H_2=H_{\alpha_s+\alpha_t}\)，\(H_3=H_{\alpha_s}\)（例如 \(x_2\alpha_t=st\alpha_t=-(\alpha_s+\alpha_t)\)）；
- \(\sigma_1=t\)，\(\sigma_2=sts\)，\(\sigma_3=s\)；\(e_1=t\)，\(e_2=ts\)，\(e_3=sts\)。

chamber \(wC\) 位于 \(H_\alpha\) 的哪一侧，由 \(w^{-1}\alpha\) 的正负决定。据此验证 Lemma 2.15：

- \(n=2\)：\(H_{\alpha_s+\alpha_t}\) 分隔 \(w_0C\) 与 \(tC\)，因为 \(w_0^{-1}(\alpha_s+\alpha_t)=-(\alpha_s+\alpha_t)\) 为负，而 \(t(\alpha_s+\alpha_t)=\alpha_s\) 为正。
- \(n=3\)：\(H_{\alpha_s}\) 分隔 \(w_0C\) 与 \(tsC\)，因为 \(w_0^{-1}\alpha_s=-\alpha_t\) 为负，而 \((ts)^{-1}\alpha_s=st\alpha_s=\alpha_t\) 为正。

```widget folds
group: A2
mode: chenhu
x: sts
y: sts
path: FFF
unfold: true
caption: 图：展开视角。行走者沿不删字母的 gallery \(w_0C\to stC\to sC\to C\) 直走；每删除一次，“家”就关于这次的墙 \(H_n\) 反射一次，依次到 \(e_1C=tC\)、\(e_2C=tsC\)、\(e_3C=stsC\)（绿点）。右边逐条检查 Lemma 2.15；取消“展开视角”看删除后真实的路径。
```

## 在本问题中的作用

这一节把降长条件 (1.3) 变成墙与 chamber 的位置关系，提供了 [[induction-invariants]] 与 [[repair-construction]] 的全部几何输入：

- Lemma 2.15 推出 \(H_n\notin\mathfrak{Q}_{n-1}\)（Lemma 3.3(1)），并与 \(\mathbf{U}(n-1)\) 一起给出 Lemma 3.4 的四象限配置（[[separation-lemmas]]）；
- Corollary 2.16 是 \(\mathbf{U}(1)\) 以及 \(\mathbf{U}(n)\) 情形 1 的来源；
- Lemma 2.14 是 \(\mathbf{S}(1)\) 以及 \(\mathbf{S}(n)\) 情形 1 的来源。

## 常见误区

- \(x_n\) 是不删字母的 gallery 位置 \(xs_1\cdots s_{i_n-1}\)，不是删除后的当前元素 \(x'_n\)；两者相差 \(e_{n-1}\)。
- \(H_1,\dots,H_p\) 是被删各步所穿的墙，它们本身不一定两两相交，见 [[repair-construction]]。

## 出处

- Chen–Hu v10 §2.3：记号、Lemma 2.14、Lemma 2.15、Corollary 2.16、Figure 4。
- Chen–Hu v10 Lemma 2.2：chamber 距离与降长的根判据。
