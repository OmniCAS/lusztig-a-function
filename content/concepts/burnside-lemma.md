## 陈述

设有限群 \(G\) 作用在有限集 \(X\) 上，\(X^g=\{x\in X:gx=x\}\)。则轨道数

\[
|X/G|=\frac1{|G|}\sum_{g\in G}|X^g| .
\]

证明：对集合 \(\{(g,x):gx=x\}\) 两种方式计数，\(\sum_g|X^g|=\sum_x|\operatorname{Stab}_G(x)|=\sum_x|G|/|Gx|=|G|\cdot|X/G|\)（用到 [[group-action]] 的轨道–稳定子关系）。

**染色形式**：若 \(G\) 置换有限集 \(E\)，\(X\) 是 \(E\) 到 \(k\) 种颜色的全部映射，则 \(|X^g|=k^{c(g)}\)，其中 \(c(g)\) 是 \(g\) 在 \(E\) 上的轮换个数。

## 直观理解

“平均不动点个数等于轨道个数”。不必逐个列出轨道，只需按共轭类统计不动点。

## 例子

秩 4 Coxeter 矩阵就是给 \(K_4\) 的 6 条边各贴一个标号。重新编号生成元给出 \(S_4\) 在这 6 条边上的作用，同构类就是轨道。各共轭类在边上的轮换数：

- 恒等（1 个）：6；
- 对换（6 个）：4，例如 \((12)\) 固定边 \(\{1,2\},\{3,4\}\)，交换 \(\{1,3\}\leftrightarrow\{2,3\}\)、\(\{1,4\}\leftrightarrow\{2,4\}\)；
- 双对换（3 个）：4；
- 3-轮换（8 个）：2；
- 4-轮换（6 个）：2（一个 4-轮换加一个 2-轮换）。

于是 \(k\) 种标号下的同构类数为 \((k^6+9k^4+14k^2)/24\)。

- \(k=2\)（标号 \(\{2,3\}\)）：\((64+144+56)/24=11\)，即 4 个顶点的图的同构类数；其中 6 个连通。
- \(k=7\)（标号 \(\{2,3,4,5,6,7,\infty\}\)）：\(5831\)。若再要求 Coxeter 图连通（即 \(W\) 不可约），LeanProver 报告的数目是 5,726（`maximal-spherical-sandwich.md`）。连通矩阵的集合在 \(S_4\) 下稳定，Burnside 引理同样适用于它。

## 在本问题中的作用

[[rank4-class-counting]]：主项目脚本 `projects/08-30-lusztig-a-function-boundedness/scripts/analyze_tail_literature_coverage_all_outside_v2.py` 用 Burnside 引理对 \(S_4\) 计数，把标号按 2、3、最大标号、中间标号、\(\infty\) 分桶加权，逐层复核各扫描层的总数（主项目 `progress.md` 2026-10-15 条目）。这为 [[rank4-frontier]] 与 [[literature-coverage]] 的统计提供了独立核对。

## 出处

- 标准组合教材（Burnside 引理，亦称 Cauchy–Frobenius 引理）。
- 主项目 `scripts/analyze_tail_literature_coverage_all_outside_v2.py` 与 `progress.md` 2026-10-15 条目。
- 项目报告 `maximal-spherical-sandwich.md`（5,726 个连通秩 4 类）。
