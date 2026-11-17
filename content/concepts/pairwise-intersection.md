## 定义

记号同 [[geometric-representation]] 与 [[root-hyperplanes]]：\(V\) 是几何表示空间，\(V^*\) 是其对偶，\(\mathfrak{P}=\{H_\alpha:\alpha\in\Phi^+\}\) 是全体正根超平面（"墙"），\(\alpha_P\in\Phi^+\) 是墙 \(P\) 对应的正根，\(U^\circ\) 是 Tits 锥 \(U\) 的内部（[[chambers-tits-cone]]）。

Chen–Hu v10 §2.2 对 \(V^*\) 的任意子集 \(A,B\) 定义

\[
A\mathbin{\overset{\circ}{\cap}}B:=A\cap B\cap U^\circ .
\]

（本站摘要中把这个记号写作 ⋒。）

**Definition 2.7.**

1. 设 \(\mathfrak{P}_1,\mathfrak{P}_2\subseteq\mathfrak{P}\)。若对任意 \(H_1\in\mathfrak{P}_1\)、\(H_2\in\mathfrak{P}_2\) 都有 \(H_1\mathbin{\overset{\circ}{\cap}}H_2\neq\varnothing\)，则称 \(\mathfrak{P}_1\) 与 \(\mathfrak{P}_2\) **两两相交**（intersect pairwise）。
2. 若 \(\mathfrak{P}_1=\{P\}\) 只含一面墙，也说 \(P\) 与 \(\mathfrak{P}_2\) 两两相交。

约定：\(\varnothing\) 与 \(\mathfrak{P}\) 的任何子集两两相交。

对两面**不同**的墙，[[dihedral-criterion]]（Lemma 2.5）把条件翻译成数值：

\[
P\neq Q:\qquad P\mathbin{\overset{\circ}{\cap}}Q\neq\varnothing
\iff |B(\alpha_P,\alpha_Q)|<1
\iff \langle\sigma_P,\sigma_Q\rangle\ \text{是有限二面体群}.
\]

对同一面墙，\(P\mathbin{\overset{\circ}{\cap}}P=P\cap U^\circ\) 总是非空（Corollary 2.4）。

## 直观理解

所有 \(H_\alpha\) 都是过原点的线性超平面，所以 \(P\cap Q\) 至少含有原点。不加限制地说"相交"没有任何信息，真正的信息在于交集能否进入 \(U^\circ\)。

\(U^\circ\) 中的点恰是稳定子有限的点（[[finite-stabilizer]]，Lemma 2.3）。因此 \(P\mathbin{\overset{\circ}{\cap}}Q\neq\varnothing\) 说的是：\(\sigma_P\) 与 \(\sigma_Q\) 有一个稳定子有限的公共不动点，也就是两反射生成有限二面体群。几何上可以理解为：在 Tits 锥内部"看得见"两面墙的交线。

两个极端：\(W\) 有限时 \(U=V^*\)，原点就在 \(U^\circ\) 中，任意两面墙都相交。\(W\) 为仿射型时，在切片 \(\langle f,\delta\rangle=1\) 上墙变成仿射超平面，两面墙相交当且仅当它们不平行（论文 §5.2）。

## 例子

**有限二面体 \(I_2(m)\)。** \(V^*\) 是平面，\(U^\circ=V^*\)。\(m\) 条墙都过原点，两两相交。

**无限二面体（\(m_{st}=\infty\)）。** \(B(\alpha_s,\alpha_t)=-1\)，正根为 \((n+1)\alpha_s+n\alpha_t\) 与 \(n\alpha_s+(n+1)\alpha_t\)（\(n\ge0\)）。取坐标 \((a,b)=(\langle f,\alpha_s\rangle,\langle f,\alpha_t\rangle)\)，按标准事实 \(U^\circ=\{a+b>0\}\)。每面墙是过原点的直线，两条不同直线只交于原点，而原点不在 \(U^\circ\) 中。所以任意两面不同的墙都不相交。这与内积判据一致，例如 \(B(\alpha_s,2\alpha_s+\alpha_t)=2-1=1\)。

**仿射 \(\widetilde A_2\)。** 记 \(\delta=\alpha_r+\alpha_s+\alpha_t\)，它在 \(B\) 的根基中（\(B(\delta,\cdot)=0\)）。每个正根形如 \(\beta+k\delta\)，其中 \(\beta\) 是有限 \(A_2\) 的根。在切片 \(\langle f,\delta\rangle=1\) 上，墙 \(H_{\beta+k\delta}\) 是直线 \(\langle f,\beta\rangle=-k\)。由于 \(B(\beta+k\delta,\beta'+k'\delta)=B(\beta,\beta')\)，两面墙相交当且仅当 \(\beta\neq\pm\beta'\)，也就是两条直线不平行。

## 在本问题中的作用

- [[intersecting-set]] 的定义就是"与自身两两相交"。
- [[repair-construction]] 中的传播层 \(\mathfrak{A}_{i+1}\) 由"\(P\) 不与 \(\sigma_n(\mathfrak{A}_i)\) 两两相交"定义。空集约定（加上 \(\mathfrak{Q}_{n-1}\) 有限）保证传播在有限步内停止。
- 证明不变量 \(\mathbf{I}(n)\) 的引理都用这种语言陈述：Lemma 3.4（\(H_n\) 与 \(\mathfrak{Q}_{n-1}\) 两两相交）、Lemma 3.9（\(\sigma_n(\mathfrak{A})\) 与 \(\mathfrak{B}\) 两两相交）、Lemma 3.10。
- 经 Lemma 2.5，两两相交变成内积条件 \(|B|<1\)，这是 [[ramsey-gram]] 中给边染色的出发点。

## 常见误区

- 这不是"在 \(V^*\) 中相交"：在 \(V^*\) 中任意两面墙都交于原点。
- "\(\mathfrak{P}_1\) 与 \(\mathfrak{P}_2\) 两两相交"只约束跨集合的墙对，不要求 \(\mathfrak{P}_1\) 内部的墙两两相交。
- 两两相交不意味着整组墙有公共交点，见 [[intersecting-set]]。

## 出处

- Chen–Hu v10 §2.2：记号 \(\overset{\circ}{\cap}\)、Definition 2.7、空集约定。
- Chen–Hu v10 Lemma 2.3、Corollary 2.4、Lemma 2.5；论文说明 Lemma 2.5 本质上是 Björner–Brenti 2005 Proposition 4.5.4。
- Chen–Hu v10 §5.2：仿射情形中"相交当且仅当方向不同"。
