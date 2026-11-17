## 定义

设 \((W,S)\) 是 Coxeter 系统，\(\ell\) 为长度函数（[[length-reduced-word]]）。函数 \(L:W\to\mathbb{Z}\) 称为**权函数**（weight function），如果

\[
\ell(ww')=\ell(w)+\ell(w')\ \Longrightarrow\ L(ww')=L(w)+L(w').
\]

若还有 \(L(s)>0\) 对所有 \(s\in S\)，称 \(L\) 为**正权函数**，\((W,S,L)\) 为正权 Coxeter 群。Chen–Hu 直接取 \(L:W\to\mathbb{N}\) 且 \(L(s)>0\)；Lusztig 一般允许 \(L(s)\le0\)，但从第 13 章起假设 \(L(s)>0\)。

基本事实（Lusztig §3.1）：

- \(L\) 由它在 \(S\) 上的值决定：若 \(w=s_1\cdots s_q\) 约化，则 \(L(w)=\sum_i L(s_i)\)；
- \(S\) 上的值只受一个约束：\(m_{ss'}\) 为奇数时 \(L(s)=L(s')\)；
- \(L(w^{-1})=L(w)\)。

**等参数**（split case）指 \(L=\ell\)。记 \(L_m=\max_{s\in S}L(s)\)，有限秩保证它存在。

## 直观理解

\(L\) 给每个生成元一个“重量”，元素的重量是任一约化字中字母重量之和；由 Matsumoto–Tits 定理（[[matsumoto-theorem]]）这与约化字的选取无关，前提是辫子关系两边重量相等。\(m_{st}\) 为奇数时辫子关系 \(sts\cdots=tst\cdots\) 两边 \(s\) 与 \(t\) 的个数不同，于是强迫 \(L(s)=L(t)\)；\(m_{st}\) 为偶数或 \(\infty\) 时没有约束。等价地说：\(L\) 在 \(S\) 中互相共轭的生成元上取同值。

在 Hecke 代数里，\(L(s)\) 决定 \(\xi_s=v^{L(s)}-v^{-L(s)}\) 的次数，因此一次“删除” \(s\) 贡献 \(L(s)\) 的次数（[[deletion-expansion]]）。

## 例子

- **A₂**：\(m_{st}=3\) 为奇数，必须 \(L(s)=L(t)\)，所以 \(L\) 是 \(\ell\) 的正整数倍。
- **I₂(4)**（B₂）：\(L(s)=a,\ L(t)=b\) 可任取；\(w_0=stst\)，\(L(w_0)=2a+2b\)。一般 \(m\) 为偶数时 \(L(w_0)=\tfrac m2(a+b)\)。
- **Ã₁**：\(L(s)=a,\ L(t)=b\) 任取。球形子集只有 \(\varnothing,\{s\},\{t\}\)，故 \(N_L(W)=\max\{a,b\}\)；Lusztig §13.4 用显式公式说明它确实是 bound。
- **Example 5.3**：\(s_2\) 与 \(s_3,s_4\) 之间标号 3，迫使 \(L(s_2)=L(s_3)=L(s_4)=b\)；\(s_1\) 与 \(s_2\) 之间标号 6，\(L(s_1)=a\) 自由。于是 \(N_L(W)=\max\{3a+3b,\ 6b\}\)（项目报告 `lusztig-strong-conjecture.md` §12）。

## 在本问题中的作用

- 定义带权 [[hecke-algebra]] 与候选界 \(N_L(W)=\max_I L(w_I)\)（[[nlw-candidate]]）。
- Chen–Hu 的 Theorems 1.4、1.5 完全不涉及 \(L\)；\(L\) 只在最后一步以粗估 \(\deg\xi_I\le pL_m\) 出现，得到 bound \(N'(W)L_m\)。
- 强猜想需要的是真实权和 \(\sum_n L(s_{i_n})\le N_L(W)\)，而不是 \(pL_m\)；这是不等参数情形比等参数更难的原因之一。

## 常见误区

- \(L\) 在 \(S\) 上不能任意取值（奇数标号的约束）。
- \(L(w)\) 不等于 \(\ell(w)L_m\)；用 \(L_m\) 估计会丢失信息。

## 出处

- Lusztig, *Hecke Algebras with Unequal Parameters* (2003), §3.1；§13.1（从此假设 \(L(s)>0\)）；§13.4（Ã₁ 的显式公式）。
- Chen–Hu, arXiv:2503.06432v10, §1.1（正权函数）、§1.2（\(L_m\) 与 \(N'_L(W)=N'(W)L_m\)）。
- 项目报告 `definitions-and-theorems.md` 定义 3；`lusztig-strong-conjecture.md` §3、§12。
