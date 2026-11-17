## 定义

设 \(T\) 是 [[reflections]] 集。对 \(u,w\in W\)，记 \(u\to w\) 若存在 \(t\in T\) 使 \(w=ut\) 且 \(\ell(u)<\ell(w)\)（因为 \(ut=(utu^{-1})u\)，也可写成左乘反射）。Bruhat 序（Bruhat order）定义为：\(u\le w\) 当且仅当存在链

\[
u=u_0\to u_1\to\cdots\to u_n=w .
\]

Chen–Hu 记作 \(\le\)，并以 \(u<w\) 表示 \(u\le w\) 且 \(u\ne w\)。它是 [[poset]]。

等价刻画：

1. **链性质**：可以要求每步长度恰增加 1（Lusztig 2003 §2.1 就这样定义）。
2. **子词性质**：任取 \(w\) 的一个约化字 \(w=s_1\cdots s_q\)，则 \(u\le w\) 当且仅当 \(u=s_{i_1}\cdots s_{i_r}\) 对某个子序列 \(i_1<\cdots<i_r\) 成立，且可取 \(r=\ell(u)\)（Lusztig 2003 Proposition 2.4）。

基本性质：以 \(\ell\) 为秩分次；区间 \([u,w]\) 有限；\(u\le w\Rightarrow u^{-1}\le w^{-1}\)；对 \(t\in T\)，\(wt<w\iff\ell(wt)<\ell(w)\)，即相差一个反射的两个元素总可比较；提升性质：若 \(sz<z\)，则 \(y\le z\iff sy\le z\)（Lusztig 2003 Corollary 2.5）；在 \(W_I\) 上的限制就是 \(W_I\) 自己的 Bruhat 序（Lusztig 2003 §9.6）。\(W\) 有限时 \(e\) 最小、\(w_0\) 最大，\(w\mapsto w_0w\) 反序（Lusztig 2003 Lemma 11.3）。

## 直观理解

\(u\le w\) 就是“从 \(w\) 的约化字里删掉若干字母能得到 \(u\)”。删去的位置可以在任何地方，这比弱序（只能删前缀或后缀）宽松得多。

## 例子

- \(A_2\)：\(e<s,t<st,ts<sts\)，共 8 条覆盖关系。\(s\le ts\)（\(s\) 是 \(t\cdot s\) 的子词），尽管 \(ts\) 不以 \(s\) 开头。
- \(I_2(m)\) 与无限二面体群：\(u<w\iff\ell(u)<\ell(w)\)，短的元素都在长的下面。
- \(A_3\)：\(s_2\) 与 \(s_1s_3\) 不可比，因为 \(s_2\) 不是 \(s_1s_3\) 的子词，尽管 \(\ell(s_2)<\ell(s_1s_3)\)。

## 在本问题中的作用

- Chen–Hu 用 Bruhat 序记号写降长条件（v10 式 (1.3)）；Lemma 2.2(3)：\(xs<x\iff x\alpha_s\in\Phi^-\iff xH_{\alpha_s}\) 分隔 \(C\) 与 \(xC\)。
- [[bruhat-graph]] 与 [[appendix-a-bruhat-paths]]：式 (1.3) 等价于 Bruhat 序中的一条上升路径 \(xy<xt_{i_1}y<\cdots\)。
- [[kl-basis]]：\(c_w=\sum_{y\le w}p_{y,w}T_y\)，KL 多项式只在 \(y\le w\) 时非零；这种三角性是 [[a-function-vs-degree]] 的基础。

## 常见误区

- Bruhat 序与弱序不同。右弱序 \(u\le_Rw\) 指 \(\ell(w)=\ell(u)+\ell(u^{-1}w)\)（\(u\) 是 \(w\) 的前缀）。\(A_2\) 中 \(s\le ts\) 但 \(s\not\le_Rts\)。cone type 与 sandwich 命题用的是弱序式的长度可加性，不是 Bruhat 序。
- Bruhat 序一般不是格：\(A_2\) 中 \(s,t\) 有两个极小上界 \(st\) 与 \(ts\)。
- 长度相同的不同元素永远不可比。

## 出处

- Lusztig 2003 §2.1、Lemma 2.2、Proposition 2.4、Corollary 2.5、§9.6、Lemma 11.3。
- Björner–Brenti 2005 第 2 章（§2.1 定义，§2.2 子词性质）；Humphreys 1990 §5.9–5.10。
- Chen–Hu v10 §1.2、Lemma 2.2。
