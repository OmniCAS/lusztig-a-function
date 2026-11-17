## 内容

这是 Chen–Hu v10 §4 证明 Theorem 1.5 的论证。设 \(\mathfrak{Q}\) 是[[intersecting-set|相交集]]，\(r:=\dim V=|S|\)。

1. **颜色.** 令
   \[
   \mathcal{C}ol:=\{c\in\mathbb{R}:\ |c|<1,\ c=B(\alpha,\beta)\ \text{对某些}\ \alpha,\beta\in\Phi^+\}.
   \]
   由 Lemma 2.6（[[finite-cosine-set]]），有限秩时 \(\mathcal{C}ol\) 是有限集，记为 \(\{c_1,\dots,c_m\}\)。
2. **染色.** 把 \(\mathfrak{Q}\) 看作完全图的顶点集。对不同的 \(P,Q\in\mathfrak{Q}\)，Lemma 2.5 给出 \(|B(\alpha_P,\alpha_Q)|<1\)，所以 \(B(\alpha_P,\alpha_Q)\in\mathcal{C}ol\)。把边 \(PQ\) 染成这个颜色，得到一个 \(m\)-染色。
3. **Ramsey.** 若 \(|\mathfrak{Q}|\ge R(r+2;m)\)，由 Theorem 4.1（[[ramsey-theorem]]），存在 \(a\in\mathcal{C}ol\) 与 \(\mathfrak{Q}'\subseteq\mathfrak{Q}\)，\(|\mathfrak{Q}'|=r+2\)，使 \(\mathfrak{Q}'\) 中任意两面不同墙的根内积都等于 \(a\)。
4. **Gram 矩阵.** 记 \(q:=|\mathfrak{Q}'|=r+2\)，\(J\) 为 \(q\times q\) 全 1 矩阵。则
   \[
   G:=\bigl(B(\alpha_P,\alpha_Q)\bigr)_{P,Q\in\mathfrak{Q}'}=(1-a)I+aJ .
   \]
5. **秩矛盾.** \(\operatorname{rank}\{\alpha_P:P\in\mathfrak{Q}'\}\ge\operatorname{rank}G\ge q-1=r+1>r=\dim V\)，不可能。

结论：\(|\mathfrak{Q}|<R(r+2;m)\)，其中 \(r=|S|\) 与 \(m=|\mathcal{C}ol|\) 只依赖 \((W,S)\)。

### 特征值与秩

\(J\) 的特征值为 \(q\)（特征向量是全 1 向量 \(\mathbf{1}\)）和 \(0\)（重数 \(q-1\)，特征空间是 \(\mathbf{1}^\perp\)）。所以

\[
G=(1-a)I+aJ:\qquad
\lambda_1=1+(q-1)a\ \ (\text{重数 }1),\qquad
\lambda_2=1-a\ \ (\text{重数 }q-1).
\]

因为 \(|a|<1\)，\(1-a>0\)，所以 \(\operatorname{rank}G\ge q-1\)。而 \(\operatorname{rank}G=q-1\) 恰当 \(1+(q-1)a=0\)，即 \(a=-\tfrac{1}{q-1}\)；否则 \(\operatorname{rank}G=q\)。这正是论文给出的二分。

### 为什么 \(\operatorname{rank}\{\alpha_P\}\ge\operatorname{rank}G\)

在基 \(\Delta=\{\alpha_s\}\) 下，令 \(X\) 为 \(r\times q\) 矩阵（各列是 \(\alpha_P\) 的坐标），\(M=(B(\alpha_s,\alpha_t))_{s,t}\)。则 \(G=X^{\mathsf T}MX\)，所以 \(\operatorname{rank}G\le\operatorname{rank}X=\operatorname{rank}\{\alpha_P\}\)。\(B\) 可以退化（仿射型）甚至不定（双曲型），所以 \(\operatorname{rank}G\) 可能小于向量组的秩，但不等式的方向总是对的。

## 直观理解

三个步骤各做一件事：

- **颜色有限**把无穷多种可能的"夹角"压缩成有限多种；
- **Ramsey** 把一个大集合"纯化"成所有两两内积都相同的子集；
- **线性代数**说明两两内积都等于 \(a\neq1\) 的根，在 \(r\) 维空间中最多只能有 \(r+1\) 个，因为它们的 Gram 矩阵秩至少是个数减一。

**为什么颜色有限.** 论文直接引用 Björner–Brenti 2005 Proposition 4.5.5。直观上：\(|B(\alpha,\beta)|<1\) 时，两反射生成有限二面体群，\(\alpha,\beta\) 是一个 \(I_2(m')\) 根系中的两根，所以 \(B(\alpha,\beta)=\cos(j\pi/m')\)。有限子群共轭于有限标准抛物子群的子群（论文 §5.3 引用的 BB05 Theorem 4.5.3），所以 \(m'\) 只能取有限多个值。

**为什么取 \(r+2\) 而不是 \(r+1\).** 若 \(a=-1/(q-1)\)，Gram 矩阵降一维秩。取 \(q=r+2\) 时，即使降秩也还有 \(q-1=r+1>r\)。

## 例子

**退化情形：\(\widetilde A_2\) 的三个单根.** 两两内积都是 \(-1/2\)，\(q=3\)，\(a=-1/2=-1/(q-1)\)。\(G\) 的特征值为 \(0,\tfrac32,\tfrac32\)，\(\operatorname{rank}G=2\)；而 \(\alpha_r,\alpha_s,\alpha_t\) 线性无关，秩为 3。可见 \(\operatorname{rank}G\) 可以严格小于向量组的秩。这三面墙是基本 alcove 的三边，构成一个相交集。

**颜色数与界：\(\widetilde A_2\).** 正根都形如 \(\beta+k\delta\)（\(\beta\) 为有限 \(A_2\) 的根），且 \(B(\beta+k\delta,\beta'+k'\delta)=B(\beta,\beta')\in\{\pm1,\pm\tfrac12\}\)。所以 \(\mathcal{C}ol=\{-\tfrac12,\tfrac12\}\)，\(m=2\)，\(r=3\)。论文的界给出 \(|\mathfrak{Q}|<R(5;2)\)，这就是经典的两色 Ramsey 数 \(R(5,5)\)，其精确值至今未知。而 \(\widetilde A_2\) 的最大相交集只有 3 面墙（§5.2）。

## 在本问题中的作用

这就是 [[chen-hu-thm-1-5]] 的全部证明。它与 [[chen-hu-thm-1-4]] 合起来给出 \(N'(W)<\infty\) 和主定理。论证只用到"颜色有限"与"维数有限"两条，所以界极其粗糙。

## 常见误区

- **颜色有限依赖有限秩**（Lemma 2.6）。无限秩时颜色可以无限多，论证失效。
- **只用到"不同墙的内积在 \((-1,1)\) 中"这一条.** 论证没有用到 Theorem 1.4 构造中的额外结构（如 \(\mathbf{S}\)、\(\mathbf{U}\)），也不区分相交集能否由删除序列实现。
- **Ramsey 界只是存在性的显式写法.** \(R(r+2;m)\) 增长极快，不能当作实际可用的次数界。

## 出处

- Chen–Hu v10 §4：Theorem 4.1 及其后的证明；Lemma 2.5、Lemma 2.6。
- Graham–Rothschild–Spencer, *Ramsey Theory*, §1.1（论文所引）。
- Björner–Brenti 2005 Proposition 4.5.5（Lemma 2.6 的来源）、Theorem 4.5.3。
- 项目报告 definitions-and-theorems.md §9、proof-strategy.md §7。
