## 问题

秩 4 单外点扩张都安全。增加第二个外部方向（秩 5），或让 Example 5.3 唯一的非平凡 interface 与任意第二 interface 相互作用，能否制造 sandwich 反例？

## 方法

两组全长度 cone-gate 判定（[[sandwich-cone-type]]），检查每个矩阵的全部 \(N(W)\)-maximizing 球形 core：

- **双单翼**：固定 \(A_3\) core \(\{3,4,5\}\)，每个外点只用一条非交换边连接 core（标号取自 5 种值），两外点之间任意 \(\{2,3,4,5,6,\infty\}\) 边。
- **分叉 interface**：一个外点固定为 Example 5.3 的 interface \((6,2,2)\)，另一外点对 core 的三条边及两外点之间的边任取 \(\{2,3,4,5,6,\infty\}\)。

两组都按任意生成元重标号去重，只保留 \(A_3\) core 仍达到 \(N(W)\) 的矩阵。

## 规模与参数

| 族 | 原始参数 | 矩阵类 | 合格 | 最大 elementary / cone 状态 |
|---|---:|---:|---:|---:|
| 双单翼 | 1,350 | 395 | 29 | 386 / 202 |
| 分叉 interface | 1,296 | 755（连通） | 367 | 534 / 294 |

两组合格集合重叠 12 个，合计 384 个不同的秩 5 矩阵类。

## 结果

384 个全部判定，0 反例，0 状态上限溢出。

## 结论与局限

- “只增加第二个外部方向”以及“让 Example 5.3 的 bridge interface 再与任意第二 interface 相互作用”都不足以制造反例。
- 报告建议的下一步是两个外点都具有非平凡多边 interface，或改用 \(B_3/H_3/I_2(m)\) 最大 core。此后项目转向秩 4 的大标号方向（[[rank4-frontier-labels-8-15]]），这些秩 5 方向没有继续，属于未完成的线索。

## 复现

```bash
cd research
sage -python sagecode/sandwich_rank5_two_wing_scan.py --keep-going
sage -python sagecode/sandwich_rank5_branched_scan.py --keep-going
```

## 出处

- 研究仓库 `reports/sandwich-rank5-two-wing-scan.json`、`reports/sandwich-rank5-branched-scan.json`（`summary` 字段，`generated_at` 2026-09-01T10:42Z / 10:45Z）
- 研究仓库 `research/sandwich/two-sided-exploration.md` §6.6
- 研究仓库 `reports/maximal-spherical-sandwich.md`“当前可靠状态”
- 主项目 `progress.md` 2026-09-01（“完成两组秩五定向全长度扫描”）
