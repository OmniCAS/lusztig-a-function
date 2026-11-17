## 陈述

**Theorem 1.5**（Chen–Hu v10）。对固定的有限秩 Coxeter 系统 \((W,S)\)，存在常数 \(M\)，使任意[[intersecting-set|相交集]] \(\mathfrak{Q}\) 满足 \(|\mathfrak{Q}|\le M\)。

论文 §4 实际证明了

\[
|\mathfrak{Q}|<R(|S|+2;\,m),\qquad m=|\mathcal{C}ol|,
\]

其中 \(\mathcal{C}ol\) 是区间 \((-1,1)\) 中出现的正根内积之集（有限，Lemma 2.6），\(R(l;m)\) 是 Theorem 4.1 中的 Ramsey 数。\(\dim V=|S|\) 与 \(m\) 都只依赖 \((W,S)\)。

## 直观理解

相交集中两两的根内积只能取有限多种值。集合大到一定程度，必然含有 \(|S|+2\) 个两两内积相同的根，而这在 \(|S|\) 维空间中不可能。论证细节见 [[ramsey-gram]]。

## 例子

- **有限型.** \(\mathfrak{P}\) 本身有限，取 \(M=|\Phi^+|\) 即可（§5.1）。
- **无限二面体.** 任意两面不同的墙都不相交，最大相交集只有 1 面墙。
- **仿射 \(\widetilde A_2\).** 最大相交集有 3 面墙；而 Ramsey 界是 \(R(5;2)=R(5,5)\)（\(m=2\)），相差悬殊。
- **[[example-5-3]].** 存在大小为 7 的相交集。Theorem 1.5 保证有上界，但论文没有给出确切的最大值；项目报告 conjectures-and-next-questions.md 把"该例的 \(N'(W)\) 是 7 还是更大"列为开放问题。

## 在本问题中的作用

它保证 [[intersecting-invariant|N'(W)]] 有限，从而与 [[chen-hu-thm-1-4]] 组合得到 [[chen-hu-main-theorem]]。"有限秩"这个假设，除了保证 \(L_m=\max_sL(s)\) 存在之外，全部用在这里：维数 \(|S|\) 有限，颜色数有限。

## 常见误区

- \(M\) 只依赖 \((W,S)\)，与 \(x,y\) 和权函数 \(L\) 都无关。
- 它是对**所有**相交集的界，不只是对 Theorem 1.4 产生的那些，所以可能远大于真正需要的删除个数（Example 5.3）。
- 显式界 \(R(|S|+2;m)\) 数值上极大，只用来说明有限性。

## 出处

- Chen–Hu v10 Theorem 1.5、§4（Theorem 4.1 与证明）、Lemma 2.6。
- 项目报告 proof-strategy.md §7、definitions-and-theorems.md §7、conjectures-and-next-questions.md §6。
