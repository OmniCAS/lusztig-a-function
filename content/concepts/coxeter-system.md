## 定义

给定有限集 \(S\) 上的 [[coxeter-matrix]] \((m_{st})\)，Coxeter 群是 [[group-presentation]]

\[
W=\big\langle S\ \big|\ (st)^{m_{st}}=e\quad(s,t\in S,\ m_{st}<\infty)\big\rangle .
\]

二元组 \((W,S)\) 叫 Coxeter 系统（Coxeter system），\(S\) 中的元素叫简单反射。\(|S|<\infty\) 时称 \((W,S)\) **有限秩**（finite rank）——Chen–Hu 与 Lusztig Conjecture 13.4 都在这个假设下讨论，但群 \(W\) 本身可以是无限群。

由 \(m_{ss}=1\) 得 \(s^2=e\)。在 \(s^2=t^2=e\) 下，关系 \((st)^m=e\)（\(m<\infty\)）等价于辫子关系

\[
\underbrace{sts\cdots}_{m}=\underbrace{tst\cdots}_{m}.
\]

基本事实（Lusztig 2003 §1.1–1.3）：

- 存在符号特征 \(\operatorname{sgn}:W\to\{\pm1\}\)，\(\operatorname{sgn}(s)=-1\)，所以 \(s\ne e\)；
- \(s\ne t\) 时 \(st\) 的阶恰为 \(m_{st}\)，所以 Coxeter 矩阵由 \((W,S)\) 唯一决定。

再给定正 [[weight-function]] \(L\)，就得到 Chen–Hu 所说的正权 Coxeter 群 \((W,S,L)\)。

## 直观理解

这是“由一组对合生成、只规定两两乘积阶数”的最自由的群。几何上，它可以实现为由反射生成的群（[[geometric-representation]]）：有限 Coxeter 群恰是有限实反射群。

## 例子

- \(A_1\)：\(W=\{e,s\}\)。
- \(A_2\)：\(\langle s,t\mid s^2,t^2,(st)^3\rangle\cong S_3\)。
- \(A_n\)：\(S_{n+1}\)，\(s_i=(i,i+1)\)，相邻生成元 \(m=3\)，其余 \(m=2\)。\(A_3\cong S_4\)，阶 24。
- \(I_2(m)\)（[[dihedral-coxeter-i2m]]）；\(m=\infty\) 时是无限二面体群 \(\widetilde A_1\)。
- \(\widetilde A_2\)（三个标号都是 3）：无限的仿射 Weyl 群。
- 万有 Coxeter 群：所有 \(m_{st}=\infty\)。

## 在本问题中的作用

这是基本对象。Lusztig [[lusztig-conjecture-13-4]] 与 [[chen-hu-main-theorem]] 都针对任意有限秩正权 Coxeter 群。有限秩在 Chen–Hu 证明中的用处：\(L_m=\max_sL(s)\) 存在、\(\dim V=|S|\) 有限、根内积颜色有限、Ramsey 着色颜色有限（项目报告 `proof-strategy.md` §9）。有限群的情形是平凡的（Lusztig 2003 Lemma 13.3），难点全在无限群。

## 常见误区

- 有限秩不等于有限群：\(\widetilde A_2\) 只有 3 个生成元，但群是无限的。
- 生成集 \(S\) 是数据的一部分。阶 12 的二面体群作为抽象群同构于 \(S_3\times\mathbb Z/2\)，它既是 \(I_2(6)\)（2 个生成元，最长元长度 6，6 个反射），也是 \(A_1\times A_2\)（3 个生成元，最长元长度 4，4 个反射）。长度、反射集、\(N(W)\) 都依赖 \(S\)。
- “\(m_{st}=\infty\) 的关系”意思是没有关系。

## 出处

- Chen–Hu v10 §1.1（有限秩、正权）、§2.1。
- Björner–Brenti 2005 §1.1；Humphreys 1990 §5.1。
- Lusztig 2003 §1.1、Lemma 1.2、Proposition 1.3、Lemma 13.3。
