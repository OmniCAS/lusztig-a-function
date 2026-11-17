## 问题

Chen–Hu（arXiv:2503.06432，当时读取 v9）证明的到底是什么？它离 [[lusztig-conjecture-13-4]] 还有多远？项目的第一步是把定义、主定理与证明依赖整理清楚，并把“论文证明”“旧有结果”“LeanProver 推导”分开。

## 方法

- 逐节阅读 v9 PDF 与 arXiv 源码，写成四份问答报告：问题与主结果（Q1）、定义与定理（Q2）、证明主线（Q3）、开放问题（Q4）。
- 次日补充强猜想专题（Q5），展开 Conjecture 13.4 的量词、最优性下界与“删除序列”等价形式。
- 收录 Lusztig、Xi、Zhou、Gao、Belolipetsky、Hu 等 7 份初始参考 PDF，按“存在性结果 / 最优界结果”区分历史结论。

## 规模与参数

纯阅读与整理，无计算。产出 5 份报告；证明主线按 [[deletion-expansion]] → [[intersecting-set]] → [[ramsey-gram]] 组织。

## 结果

- 确认论文主结论是 [[chen-hu-main-theorem]]：任意有限秩正权 Coxeter 系统存在某个界 \(N'_L(W)\)（[[intersecting-invariant]]），证明结构为 [[chen-hu-thm-1-4]] + [[chen-hu-thm-1-5]]，其中 [[prop-3-11]] 是最长的几何论证。
- 明确 \(N'_L(W)\) 与 Conjecture 13.4 的 \(N_L(W)\) 不能混写；Example 5.3 给出 \(N'(W)\ge7>N(W)=6\)。
- 在 Q4 中列出后续方向（只研究可实现的相交集、加权相交不变量、替换 Ramsey 粗界、分类 \(N'(W)>N(W)\) 的最小现象、计算实验），见 [[open-directions]]。

## 结论与局限

- 这是精读与重建，不是独立复核。2026-08-30 的进展记录把“逐行复核 Theorem 1.4 / Proposition 3.11”列为下一阶段，此后没有完成该复核的记录；相关表述在报告中统一写作“论文证明”。
- Q5 中把层级 A（a-函数有界）与层级 B（结构常数有某个界）写成逐级增强，概念站审校指出二者等价且常数相同（见 [[bound-hierarchy]]），主项目报告尚未改正。
- 报告按 v9 编号；v10 的编号核对见 [[chen-hu-v10-comparison]]。

## 复现

无可执行内容。阅读材料在研究仓库 `reference/2503.06432v9.pdf` 与 `reference/source-v9/`。

## 出处

- 研究仓库 `reports/paper-overview.md`、`reports/definitions-and-theorems.md`、`reports/proof-strategy.md`、`reports/conjectures-and-next-questions.md`（提交 `ca8490d`，2026-08-30）
- 研究仓库 `reports/lusztig-strong-conjecture.md`（提交 `a932055`，2026-08-31）
- 主项目 `progress.md` 2026-08-30、2026-08-31 条目
- 概念站项目 `progress.md` 2026-10-15“待主项目跟进”一条（层级 A/B 表述问题）
