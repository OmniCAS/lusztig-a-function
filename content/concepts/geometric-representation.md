## 定义

设 \((W,S)\) 是 [[coxeter-system]]，\(m_{st}\) 为 \(st\) 的阶。令 \(V\) 是以 \(\Delta=\{\alpha_s : s\in S\}\) 为基的实向量空间，在 \(V\) 上定义对称双线性型（[[bilinear-form]]）

\[
B(\alpha_s,\alpha_t)=\begin{cases}-\cos\dfrac{\pi}{m_{st}}, & m_{st}<\infty,\\[4pt] -1, & m_{st}=\infty.\end{cases}
\]

特别地 \(B(\alpha_s,\alpha_s)=-\cos\pi=1\)。每个 \(s\in S\) 作用为关于 \(B\) 的 [[linear-reflection]]

\[
s(v)=v-2B(\alpha_s,v)\,\alpha_s,\qquad v\in V .
\]

经典事实：这些线性映射满足 Coxeter 关系，因此给出群同态 \(\sigma:W\to GL(V)\)，称为 \(W\) 的**几何表示**（geometric representation）。它保持 \(B\)，并且是**忠实**的。Chen–Hu 简写 \(\sigma(w)v\) 为 \(wv\)。

## 直观理解

几何表示把抽象的生成元关系 \((st)^{m_{st}}=e\) 实现为真正的“镜面反射”。在平面 \(\operatorname{span}\{\alpha_s,\alpha_t\}\) 上：

- 若 \(m_{st}<\infty\)，\(B\) 限制在这个平面上正定，\(\alpha_s,\alpha_t\) 的夹角是 \(\pi-\pi/m_{st}\)，于是 \(st\) 是转角 \(2\pi/m_{st}\) 的旋转，阶恰为 \(m_{st}\)；
- 若 \(m_{st}=\infty\)，\(B\) 限制后半正定且退化，\(\alpha_s+\alpha_t\) 落在根基里，\(st\) 像一个“平移”，阶无限。

注意 \(B\) 一般**不是**内积：仿射型时退化，双曲型时不定。正因如此，后面的 chamber 与 Tits 锥要放在对偶空间 \(V^*\) 中讨论（见 [[root-hyperplanes]]）。

## 例子

**A₂**（\(m_{st}=3\)）：\(B(\alpha_s,\alpha_t)=-\tfrac12\)，于是

\[
s(\alpha_t)=\alpha_t+\alpha_s,\qquad t(\alpha_s)=\alpha_s+\alpha_t,\qquad s(\alpha_s)=-\alpha_s .
\]

**无限二面体 Ã₁**（\(m_{st}=\infty\)）：\(B(\alpha_s,\alpha_t)=-1\)。令 \(\delta=\alpha_s+\alpha_t\)，则 \(B(\alpha_s,\delta)=B(\alpha_t,\delta)=0\)，所以 \(s,t\) 都固定 \(\delta\)。直接计算

\[
t(\alpha_s)=\alpha_s+2\alpha_t,\qquad (st)(\alpha_s)=3\alpha_s+2\alpha_t=\alpha_s+2\delta,
\]

归纳得 \((st)^n\alpha_s=\alpha_s+2n\delta\)，可见 \(st\) 的阶无限，与 \(m_{st}=\infty\) 一致。

**I₂(m)**：\(B(\alpha_s,\alpha_t)=-\cos(\pi/m)\)，\(B\) 正定，\(W\) 是平面上阶 \(2m\) 的二面体群（[[dihedral-coxeter-i2m]]）。

## 在本问题中的作用

Chen–Hu 的全部几何论证都发生在这个表示里：根、根超平面、Tits 锥都由它定义；两个超平面是否“在 \(U^\circ\) 内相交”由 \(B\) 的取值判定（[[dihedral-criterion]]）。Ramsey–Gram 论证（[[ramsey-gram]]）最后用到 \(\dim V=|S|=r\)：\(r+2\) 个两两内积相同的根，其 Gram 矩阵秩至少 \(r+1\)，超过 \(\dim V\)，矛盾。

## 常见误区

- 文献中 \(m_{st}=\infty\) 时也有人取 \(B(\alpha_s,\alpha_t)\le -1\) 的其他值；Chen–Hu 固定取 \(-1\)，本站一律按此约定。
- “反射”是相对 \(B\) 的反射，不是欧氏反射；\(B\) 不定时没有欧氏几何可用。

## 出处

- Chen–Hu, arXiv:2503.06432v10, §2.1，式 (2.1) 及其后一段（忠实性与保持 \(B\)）。
- Humphreys, *Reflection Groups and Coxeter Groups* (1990), §5.3（定义）、§5.4（忠实性）。
- 项目报告 `definitions-and-theorems.md` 定义 10。
