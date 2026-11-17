## 问题

非对角标号取自 \(\{2,3,4,5,6,7,\infty\}\) 的连通秩 4 Coxeter 群中，是否存在 [[sandwich-necessary]] 意义下的反例？

## 方法

研究仓库 `sagecode/maximal_spherical_gate_scan.py`，对每个矩阵：

1. 计算全部达到 \(N(W)\) 的真球形子集；
2. 构造 Brink–Howlett 自动机并最小化为 cone types（[[cone-type-automaton]]）；
3. 检查右下降集恰为 \(I\) 的最短 cone 代表是否唯一（[[sandwich-cone-type]]）；
4. 若不唯一，重建并验证精确反例见证。

每个判定覆盖全部词长。分两次运行：\(\{2,3,4,5,6,\infty\}\) 全层，以及 `--require-label 7` 只枚举新增含 7 边的矩阵。

## 规模与参数

| 层 | 连通矩阵同构类 | 判定 | 最大 elementary / cone 状态 |
|---|---:|---:|---:|
| 标号 \(\le6\) | 2,380 | 2,375（另 5 个有限群） | 687 / 578 |
| 新增含 7 边 | 3,346 | 3,346 | 344 / 304 |
| 合计 | 5,726 | 5,721 | — |

5 个有限情形为 \(A_4,B_4,D_4,F_4,H_4\)（[[finite-coxeter-classification]]），命题平凡。状态上限 root 10,000 / state 50,000，0 溢出。

## 结果

5,721 个非平凡无限情形全部满足 gate 唯一性，0 个 sandwich 反例。秩 4 连通反例若存在，必须含有限标号 \(\ge8\)。

## 结论与局限

- 有限参数盒上的计算机分类，盒内结论覆盖全部词长；不是任意标号的一般证明。
- 这是 [[rank4-frontier]] 的起点；之后逐层扩展见 [[rank4-frontier-labels-8-15]]。
- JSON 中逐案保存了矩阵、maximizer 与状态数，但没有记录运行时长。

## 复现

```bash
cd research
sage -python sagecode/maximal_spherical_gate_scan.py --labels 2,3,4,5,6,inf --keep-going
sage -python sagecode/maximal_spherical_gate_scan.py --labels 2,3,4,5,6,7,inf \
  --require-label 7 --keep-going --output reports/maximal-spherical-gate-scan-label-7.json
```

## 出处

- 研究仓库 `reports/maximal-spherical-gate-scan.json`（`generated_at` 2026-09-01T10:13Z）、`reports/maximal-spherical-gate-scan-label-7.json`（10:41Z）
- 研究仓库 `research/sandwich/two-sided-exploration.md` §6.4–§6.5
- 研究仓库 `reports/maximal-spherical-sandwich.md`“当前可靠状态”、`sagecode/README.md`
- 主项目 `progress.md` 2026-09-01
