## 定义

设 \((W,S)\) 不可约（Coxeter 图连通），秩 \(n=|S|\)，\(\operatorname{B}\) 是 [[geometric-representation]] 的双线性型，Gram 矩阵为 \((-\cos(\pi/m_{st}))\)（\(m_{st}=\infty\) 处为 \(-1\)）。

- **有限型**（finite type）：\(\operatorname{B}\) 正定。等价于 \(W\) 有限（[[finite-coxeter-classification]]）。
- **仿射型**（affine type）：\(\operatorname{B}\) 半正定且退化（不可约时根基是一维的）。这样的群恰为不可约仿射 Weyl 群：\(\widetilde A_n\ (n\ge1)\)、\(\widetilde B_n\)、\(\widetilde C_n\)、\(\widetilde D_n\)、\(\widetilde E_6,\widetilde E_7,\widetilde E_8\)、\(\widetilde F_4\)、\(\widetilde G_2\)，其中 \(\widetilde A_1\) 是无限二面体群。
- **双曲型**（hyperbolic type）：Chen–Hu §5.3 在秩 3 中用的是“不可约、既非有限型也非仿射型”，此时 \(\operatorname{B}\) 的符号为 \((2,1)\)。一般秩时 Humphreys 1990 第 6 章采用更严格的定义：\(\operatorname{B}\) 非退化且不正定，并且去掉任一顶点后的子图都是有限型或仿射型。此时 \(\operatorname{B}\) 的符号必为 \((n-1,1)\)（去掉一个顶点后的 \(n-1\) 维子空间上半正定，所以至多一个负特征值），且这样的群只在秩 \(\le10\) 时存在。秩 3 时两种定义一致。
- 其余情形 \(\operatorname{B}\) 可以有其他符号，或符号为 \((n-1,1)\) 但不满足严格定义。

可约时按分支分别判断：\(\operatorname{B}\) 是各分支的正交和，\(W\) 有限当且仅当每个分支有限。

## 直观理解

有限型对应球面（chamber 是球面单形），仿射型对应欧氏空间（chamber 是 alcove），双曲型对应双曲空间。几何表示的 Tits 锥随之不同：有限型时 \(U=V^*\)；仿射型时 \(U^\circ\) 是开半空间 \(\{f:\langle f,\delta\rangle>0\}\)（\(\delta\) 是根基的正生成元，经典事实），在截面 \(\langle f,\delta\rangle=1\) 上根超平面变成仿射超平面；双曲型时，用 \(\operatorname{B}\) 把 \(V^*\) 等同于 \(V\) 后，\(U^\circ\subseteq\{v:\operatorname{B}(v,v)<0\}\)（Chen–Hu v10 §5.3 引 Bourbaki）。

## 例子

- 有限型：\(A_2\)、\(I_2(m)\)。
- 仿射型：\(\widetilde A_1\)（Gram 矩阵 \(\begin{pmatrix}1&-1\\-1&1\end{pmatrix}\)，根基由 \(\alpha_s+\alpha_t\) 张成）；\(\widetilde A_2\)（三个标号都是 3，特征值 \(0,\tfrac32,\tfrac32\)）；\(\widetilde C_2=\widetilde B_2\)（标号 4, 4, 2）；\(\widetilde G_2\)（标号 6, 3, 2）。
- 秩 3 双曲型：\((2,3,7)\) 三角群；三个标号都是 \(\infty\) 的万有 Coxeter 群。
- Chen–Hu Example 5.3：去掉一个顶点后的子图分别是 \(\widetilde G_2\)（两次，仿射）、\(A_3\)、\(A_1^3\)（有限），直接计算可得 \(\operatorname{B}\) 的符号为 \((3,1)\)，所以它在严格意义下是双曲型。
- 秩 4 万有 Coxeter 群：Gram 矩阵为 \(2I-J\)，特征值 \(2,2,2,-2\)，符号 \((3,1)\)，但去掉一个顶点得到的秩 3 万有群既非有限也非仿射，所以不满足严格定义。

## 在本问题中的作用

- 历史结果按类型推进：有限型（Lusztig 2003 Lemma 13.3）、仿射型（Lusztig 1985 等参数；Lusztig 2003 在 Conjecture 13.4 之后指出证明对带权仿射情形同样有效）、秩 3（Zhou 2013 等参数，Gao 加权）。见 [[finite-type-known]]、[[lusztig-1985-affine]]、[[zhou-2013-rank-three]]。
- [[chen-hu-special-cases]]（Chen–Hu v10 §5，\(L=\ell\)）：有限型 \(|\mathfrak P|=|\Phi^+|=N(W)\)；仿射型中两个根超平面在 \(U^\circ\) 内相交当且仅当对应的仿射超平面方向不同，故相交集大小 \(\le|\Phi_0^+|=N(W)\)；秩 3 双曲型把根超平面看成 \(\mathbb H^2\) 中的直线，用夹角间隔估计得到 \(N'(W)=N(W)\)。
- [[example-5-3]] 是秩 4 双曲型，在这里 \(N'(W)>N(W)\)，说明上述方法不能直接推广。
- LeanProver 的秩 4 扫描覆盖所有连通秩 4 矩阵，不区分类型（[[rank4-frontier]]）。

## 常见误区

- Chen–Hu §5.3 的“秩 3、非 \(A_3,B_3,H_3\)、非 \(\widetilde A_2,\widetilde B_2,\widetilde G_2\)，则为双曲型”默认 \(W\) 不可约。可约的 \(A_1\times\widetilde A_1\)（标号 2, 2, \(\infty\)）的 \(\operatorname{B}\) 半正定退化，符号 \((2,0)\)，不属于双曲型。
- 符号为 \((n-1,1)\) 不等于 Humphreys 意义下的双曲型（见秩 4 万有群）。
- 仿射型的 \(\widetilde B_2\) 与 \(\widetilde C_2\) 是同一个 Coxeter 图。

## 出处

- Humphreys 1990 §6.4（有限型）、§6.5 起（仿射型与双曲型；双曲型定义所在的具体小节未逐一核实）。
- Chen–Hu v10 §5（§5.1–5.3；§5.2 引 Humphreys §6.5，§5.3 引 Humphreys §6.7）。
- Lusztig 2003 §1.11（tame）、§1.12–1.15（仿射 Weyl 群）、Lemma 13.3、§13.4。
