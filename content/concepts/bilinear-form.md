## 内容

设 \(V\) 是 \(n\) 维实向量空间。对称双线性型（symmetric bilinear form）\(\operatorname{B}:V\times V\to\mathbb R\) 对每个变量线性，且 \(\operatorname{B}(u,v)=\operatorname{B}(v,u)\)。

- 向量 \(v_1,\dots,v_k\) 的 **Gram 矩阵** 是 \(G=(\operatorname{B}(v_i,v_j))_{i,j}\)；取 \(V\) 的一组基时，它就是 \(\operatorname{B}\) 的矩阵。
- \(\operatorname{B}\) **正定**指 \(v\ne0\Rightarrow\operatorname{B}(v,v)>0\)；**半正定**指 \(\operatorname{B}(v,v)\ge0\)。**根基** \(\operatorname{rad}\operatorname{B}=\{v:\operatorname{B}(v,\cdot)=0\}\)；\(\operatorname{B}\) 非退化指根基为零。
- **Sylvester 惯性定理**：存在基使 \(\operatorname{B}\) 的矩阵为对角阵，对角元有 \(p\) 个 \(+1\)、\(q\) 个 \(-1\)、其余为 0；\((p,q)\) 称为符号（signature），与基的选取无关。
- **秩不等式**：\(\operatorname{rank}G\le\dim\operatorname{span}\{v_1,\dots,v_k\}\le n\)。理由：若 \(A\) 是 \(v_i\) 的坐标列组成的 \(n\times k\) 矩阵、\(G_0\) 是 \(\operatorname{B}\) 的矩阵，则 \(G=A^{\mathsf T}G_0A\)。

## 直观理解

\(\operatorname{B}\) 是可能带有负方向或零方向的“广义内积”。Coxeter 群的三大类大致对应三种几何：正定是欧氏几何（有限型），半正定退化是仿射几何（仿射型），符号 \((n-1,1)\) 是 Lorentz/双曲几何。

## 例子

- 秩 2 几何表示的 Gram 矩阵是 \(\begin{pmatrix}1&-\cos(\pi/m)\\-\cos(\pi/m)&1\end{pmatrix}\)，行列式 \(\sin^2(\pi/m)>0\)，故 \(m<\infty\) 时正定。\(m=\infty\) 时是 \(\begin{pmatrix}1&-1\\-1&1\end{pmatrix}\)，半正定、秩 1，根基由 \(\alpha_s+\alpha_t\) 张成。
- 对角元为 1、非对角元都为 \(a\) 的 \(k\times k\) 矩阵 \(G=(1-a)I+aJ\)，特征值是 \(1-a\)（重数 \(k-1\)）与 \(1+(k-1)a\)（重数 1）。所以只要 \(a\ne1\)，就有 \(\operatorname{rank}G\ge k-1\)。

## 在本问题中的作用

- [[geometric-representation]] 用 \(\operatorname{B}(\alpha_s,\alpha_t)=-\cos(\pi/m_{st})\)（\(m_{st}=\infty\) 时为 \(-1\)）定义，\(W\) 保持 \(\operatorname{B}\)。[[finite-coxeter-classification]]：\(W\) 有限当且仅当 \(\operatorname{B}\) 正定；[[coxeter-types]] 按符号分类。
- [[dihedral-criterion]] 与 [[finite-cosine-set]] 中的条件 \(|\operatorname{B}(\alpha,\beta)|<1\)。
- [[ramsey-gram]]：Ramsey 定理给出 \(r+2\) 个两两内积都等于 \(a\) 的根（\(r=|S|=\dim V\)），上面第二个例子说明其 Gram 矩阵秩至少 \(r+1\)，超过 \(\dim V\)，矛盾（Chen–Hu v10 §4）。

## 出处

- 标准线性代数教材（Sylvester 惯性定理、Gram 矩阵）。
- Chen–Hu v10 §2.1（\(\operatorname{B}\) 的定义）、§4（Gram 矩阵的秩）。
- Humphreys 1990 §5.3、§6.4。
