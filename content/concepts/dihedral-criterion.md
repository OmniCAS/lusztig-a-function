## 陈述

（Chen–Hu Lemma 2.5）设 \(P,Q\in\mathfrak{P}\)，\(P\ne Q\)。则

\[
P\cap Q\cap U^\circ\ne\varnothing\iff |B(\alpha_P,\alpha_Q)|<1 ,
\]

且二者都等价于：\(\sigma_P,\sigma_Q\) 生成的子群 \(W'\) 是有限 [[dihedral-group]]。

## 直观理解

证明分两步。

**代数一步**：\(W'\) 有限 \(\iff|B(\alpha_P,\alpha_Q)|<1\)（Björner–Brenti Proposition 4.5.4）。记 \(c=B(\alpha_P,\alpha_Q)\)。在平面 \(\operatorname{span}\{\alpha_P,\alpha_Q\}\) 上，\(B\) 的 Gram 矩阵是 \(\begin{pmatrix}1&c\\ c&1\end{pmatrix}\)，\(\sigma_P\sigma_Q\) 的迹为 \(4c^2-2\)。若 \(|c|\ge1\)，迹 \(\ge2\)，\(\sigma_P\sigma_Q\) 是非平凡的单幂（\(|c|=1\)）或有实特征值 \(\lambda>1\)（\(|c|>1\)），阶无限。若 \(|c|<1\)，\(B\) 在平面上正定，\(\sigma_P\sigma_Q\) 是旋转；它的角是 \(\pi\) 的有理倍数这一点需要根系的结构，是引用的那一半。

**几何一步**：\(W'\) 有限 \(\iff P\cap Q\cap U^\circ\ne\varnothing\)。若 \(f\in P\cap Q\cap U^\circ\)，则 \(W'\subseteq\operatorname{Stab}_W(f)\)，由 [[finite-stabilizer]] 有限。反之取 \(f\in C\)，令 \(\bar f=\frac1{|W'|}\sum_{w\in W'}wf\)：它被 \(\sigma_P,\sigma_Q\) 固定，所以落在 \(P\cap Q\)；各 \(wf\in U^\circ\)，由凸性 \(\bar f\in U^\circ\)。

## 例子

**I₂(m)**，\(|B|<1\) 的情形：取欧氏平面，\(\alpha_s\) 在角度 \(0\)，\(\alpha_t\) 在角度 \(\pi-\pi/m\)，则 \(B(\alpha_s,\alpha_t)=-\cos(\pi/m)\)。正根是角度为 \(k\pi/m\)（\(0\le k\le m-1\)）的单位向量，任意两个不同正根的内积为 \(\cos(d\pi/m)\)，\(1\le d\le m-1\)，绝对值都 \(<1\)。几何上 \(W\) 有限，\(U=V^*\)，所有根超平面都过原点而原点在 \(U^\circ\) 中——两两相交，与判据一致。

**Ã₁**，\(|B|\ge1\) 的情形：令 \(\delta=\alpha_s+\alpha_t\)，正根为 \(\alpha_s+k\delta,\ \alpha_t+k\delta\)。

\[
B(\alpha_s+k\delta,\ \alpha_s+j\delta)=1,\qquad B(\alpha_s+k\delta,\ \alpha_t+j\delta)=-1 .
\]

任何两个不同正根都有 \(|B|=1\)。几何上 \(V^*\) 是平面，两条不同的过原点直线只交于原点，而原点不在 \(U^\circ=\{a+b>0\}\) 中；在仿射直线 \(a+b=1\) 上看，墙是互不相同的整点，当然不相交。对应的两个反射总生成无限二面体群。

**Ã₂**（两种情形并存）：\(B(\alpha_1,\alpha_2)=-\tfrac12\)，两墙在 \(U^\circ\) 内相交；\(B(\alpha_1,\alpha_1+\delta)=1\)，在仿射平面上是两条平行线，不相交。

**\(|B|>1\)**：秩 3 且所有 \(m_{st}=\infty\) 时，\(s_1\alpha_2=\alpha_2+2\alpha_1\)，\(B(\alpha_3,\alpha_2+2\alpha_1)=-3\)。

## 在本问题中的作用

它把“两墙在 \(U^\circ\) 内相交”变成一个数值条件，使 [[intersecting-set]] 成为可计算的组合对象：Ramsey–Gram 论证按 \(B(\alpha_P,\alpha_Q)\in(-1,1)\) 给边染色（[[ramsey-gram]]）；附录 B 的 [[two-spherical-set]] 就是相交集的根版本；Example 5.3 的七墙相交集也是用这个判据逐对验证的。

## 常见误区

- 条件是 \(|B|<1\)，不是 \(B<1\)：\(B\le-1\) 同样意味着不相交（如 Ã₁ 的 \(\alpha_s,\alpha_t\)）。
- 判据只说**两个**超平面；两两相交不推出有公共交点（[[pairwise-intersection]]）。

## 出处

- Chen–Hu, arXiv:2503.06432v10, Lemma 2.5 及其证明；§5.2（仿射型中相交当且仅当方向不同）。
- Björner–Brenti 2005, Proposition 4.5.4（Chen–Hu 引用）。
- 项目报告 `definitions-and-theorems.md` “Lemma 2.5：二面体判据”。
