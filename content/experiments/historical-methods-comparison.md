## 问题

Chen–Hu 之前，哪些情形已经证明了最优界 \(\deg f_{x,y,z}\le N_L(W)\)？这些证明的哪些步骤可以迁移？它们为什么覆盖不了 [[example-5-3]]？

## 方法

- 导入并逐篇分析五类历史结果：[[lusztig-1985-affine]]、[[zhou-2013-rank-three]]、[[xi-2012-complete-graph]]、[[shi-yang-2016-weighted-complete]]、[[li-shi-2019-no-three]]，连同 Chen–Hu 写成带五维标签（论文、适用情形、参数、结论、证明方法）的论文库条目。
- 跨论文比较共同骨架与各自的失效假设，并对 Example 5.3 计算精确的加权球形预算。

## 规模与参数

5 篇历史论文 + Chen–Hu 主论文（另含 Parkinson–Yau 共 7 个论文库条目）；新增 3 份 PDF（Lusztig 1985、Shi–Yang 2016、Li–Shi 2019）。

## 结果

| 已知情形 | 控制机制 | 为何不覆盖 Example 5.3 |
|---|---|---|
| 仿射 Weyl 群 | 有限根方向 | 目标非仿射 |
| 秩 3 | 三生成元下降集分类 | 目标秩为 4 |
| 完全图（等参数 / 正权） | 二面体 factor | 目标含标号 2 的交换边 |
| 所有 \(m_{st}\ne3\)（正权） | admissible triple 的链 / 环预算 | 目标有两条标号 3 的边 |

- 共同点：保留可实现的乘法路径，把每个正次数贡献归入某个有限 spherical factor，总贡献不超过其最长元的权。Chen–Hu 把路径放宽为两两相交墙，因而能处理全部有限秩，却丢失最优性。
- Example 5.3 同时有 \(I_2(6)\) 与含两条 3 边的 \(A_3\) core，\(N_L(W)=\max\{3a+3b,6b\}\)。最接近的是 Li–Shi 方法，缺口是把其 single / couple 局部目录扩到一个 \(A_3\) 分量并保持预算不超过 6。

## 结论与局限

- 手写证明路线（扩展 Li–Shi 目录到 \(A_3\) 分量）只被提出，没有执行；Example 5.3 随后由计算机证书解决（[[example-5-3-finite-state-certificate]]）。
- 历史结论按原文假设陈述，未逐行复核。2026-10-15 重读其中四篇（Xi、Zhou、Shi–Yang、Li–Shi）时进一步确认它们证明的都是 \(\deg f\le N(W)\) 形式，并提取了局部禁止前缀引理，见 [[tail-literature-coverage]]。
- 对应概念：[[chen-hu-special-cases]]。

## 复现

无可执行内容；论文库元数据在研究仓库 `library/catalog.json`。

## 出处

- 研究仓库 `reports/historical-optimal-bounds.md`（Q7）
- 研究仓库 `research/literature/boundedness-method-map.md` §1–§5
- 研究仓库 `library/*.md` 五篇历史论文条目与 `library/catalog.json`（提交 `8564d72`，2026-09-01）
- 主项目 `progress.md` 2026-09-01 前三条
