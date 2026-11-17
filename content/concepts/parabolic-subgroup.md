## 定义

设 \((W,S)\) 是 Coxeter 系统，\(I\subseteq S\)。标准抛物子群（standard parabolic subgroup）是

\[
W_I=\langle I\rangle\le W,
\]

约定 \(W_\varnothing=\{e\}\)、\(W_S=W\)。它的共轭 \(wW_Iw^{-1}\) 叫抛物子群。\(W_I\) 有限时称 \(I\) 为球形子集（[[spherical-subset]]）。

**定理**（Lusztig 2003 §9.3–9.6；Björner–Brenti 2005 §2.4；Humphreys 1990 §5.5）。

1. \((W_I,I)\) 是 Coxeter 系统，其 Coxeter 矩阵是 \((m_{st})_{s,t\in I}\)——没有额外关系。
2. 长度一致：\(W_I\) 中元素按生成集 \(I\) 算的长度等于在 \(W\) 中的长度 \(\ell\)；\(w\in W_I\) 的每个约化字都只用 \(I\) 中的字母。
3. \(W_I=\{w\in W:\operatorname{supp}(w)\subseteq I\}\)，其中 \(\operatorname{supp}(w)\) 是约化字中出现的字母集合，由 [[matsumoto-theorem]] 保证良定义。
4. \(W_I\cap W_J=W_{I\cap J}\)；\(W_I=W_J\) 蕴含 \(I=J\)。
5. \(W_I\) 上的 Bruhat 序就是 \(W\) 的 Bruhat 序的限制。

## 直观理解

在 Coxeter 图里删掉 \(I\) 以外的顶点，剩下的诱导子图的 Coxeter 群就是 \(W_I\)，而且它在 \(W\) 中“不缩水”。几何上，\(W_I\) 是基本 chamber 的面 \(C_I\) 上点的稳定子。

## 例子

- \(A_3\)（\(s_1-s_2-s_3\)）：\(W_{\{s_1,s_2\}}\cong S_3\)（阶 6），\(W_{\{s_1,s_3\}}\cong A_1\times A_1\)（阶 4），\(W_{\{s_2\}}\cong A_1\)。
- \(\widetilde A_2\)（三个标号都是 3）：每个二元子集生成 \(S_3\)，有限；\(W_S\) 无限。
- Chen–Hu Example 5.3：\(W_{\{s_2,s_3,s_4\}}\cong A_3\)（阶 24），\(W_{\{s_1,s_2\}}\cong I_2(6)\)（阶 12），\(W_{\{s_1,s_2,s_3\}}\) 的图是 \(s_1\overset{6}{-}s_2-s_3\)，即仿射型 \(\widetilde G_2\)，无限。

## 在本问题中的作用

- 几何：对面 \(C_I\) 中的点 \(f\)，\(\operatorname{Stab}_W(f)=W_I\)；\(wC_I\) 中点的稳定子是 \(wW_Iw^{-1}\)（Chen–Hu v10 §2.1）。[[finite-stabilizer]]：\(U^\circ\) 恰由稳定子有限的点组成，即落在球形型面上的点。
- [[nlw-candidate]]：\(N_L(W)=\max\{L(w_I):I\subseteq S\text{ 球形}\}\)。
- \(W\) 的每个有限子群都共轭于某个有限标准抛物子群的子群（Chen–Hu v10 §5.3 事实 (4)，引用 Björner–Brenti Theorem 4.5.3）。因此两个反射生成的有限二面体子群，其阶受球形子集控制。
- [[parabolic-heredity]]（LeanProver）：sandwich 反例可以限制到 \(W_J\)，\(J=I\cup\operatorname{supp}x\cup\operatorname{supp}y\)，用的正是上面的性质 2 与 3。
- [[coset-representatives]] 在此基础上给出长度可加分解。

## 常见误区

- 由两个非简单反射生成的子群（如 [[dihedral-criterion]] 中的 \(\langle\sigma_P,\sigma_Q\rangle\)）是反射子群，本身也是 Coxeter 群，但一般不是标准抛物子群。例如在无限二面体群 \(\langle s,t\rangle\) 中，\(s\) 与 \(tst\) 生成一个指数为 2 的无限二面体子群。
- “标准”抛物子群指由 \(S\) 的子集生成；它的共轭一般不是标准的。

## 出处

- Lusztig 2003 §1.19、§9.2–9.6。
- Björner–Brenti 2005 §2.4；Humphreys 1990 §5.5。
- Chen–Hu v10 §2.1、§5.3。
