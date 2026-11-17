## 定义

（Chen–Hu v10 附录 B）正根子集 \(\mathcal{Q}\subseteq\Phi^+\) 称为 **2-spherical**，如果对 \(\mathcal{Q}\) 中任意两个**不同**的根 \(\alpha,\beta\)，

\[
|B(\alpha,\beta)|<1 .
\]

约定：\(\varnothing\) 与单点集 \(\{\alpha\}\)（\(\alpha\in\Phi^+\)）是 2-spherical 的。

由 [[dihedral-criterion]]（Lemma 2.5），这等价于 \(\{H_\alpha:\alpha\in\mathcal{Q}\}\) 是[[intersecting-set|相交集]]。映射 \(\alpha\mapsto H_\alpha\) 给出 2-spherical 集与相交集之间保持大小的一一对应。这也等价于：任意两根对应的反射生成有限二面体群。

## 直观理解

名字里的"2"指"两两"：任意两根张成的秩 2 反射子群都是有限的（spherical）。把超平面语言换成根语言之后，就可以直接使用根系的工具，例如反演集与 dominance 序。

## 例子

- **有限抛物子群.** 有限 \(W_I\) 的全部正根 \(\Phi_I^+\) 是 2-spherical 的，大小为 \(\ell(w_I)\)。
- **\(A_2\).** \(\Phi^+=\{\alpha_s,\alpha_t,\alpha_s+\alpha_t\}\)，两两内积为 \(-\tfrac12,\tfrac12,\tfrac12\)。
- **无限二面体.** 只有 \(\varnothing\) 与单点集：不同正根的内积 \(\le-1\) 或 \(\ge1\)，例如 \(B(\alpha_t,\alpha_s+2\alpha_t)=1\)。
- **[[example-5-3]].** 7 个根 \(\{\alpha_1,\beta_1,\dots,\beta_6\}\)：\(B(\alpha_1,\beta_i)\in\{0,-\tfrac{\sqrt3}{2}\}\)，\(\beta_i\) 之间的内积属于 \(\{0,\pm\tfrac12\}\)。

## 在本问题中的作用

附录 B 的 [[appendix-b-theorem]] 用 2-spherical 集重述 Theorem 1.4，并把它定位在 \(N(y)\cap N(z)\) 中。在同一个反演集中，2-spherical 等价于 dominance 反链（[[inversion-set-inner-products]]），这是 LeanProver [[dominance-antichain-filter]] 的出发点。

## 常见误区

- 它与"2-spherical Coxeter 系统"（所有 \(m_{st}<\infty\)）不是一回事：这里说的是根集合的性质。
- 条件只针对不同的根；\(B(\alpha,\alpha)=1\) 不算违规。
- 在一般的正根集合中，违反条件可以有两种方式：\(B\ge1\) 或 \(B\le-1\)。在同一个反演集中只剩前一种（Lemma B.3）。

## 出处

- Chen–Hu v10 附录 B：定义与约定、Lemma 2.5、Lemma B.3。
