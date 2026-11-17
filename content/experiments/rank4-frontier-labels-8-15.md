## 问题

秩 4 反例若存在，必须含有限标号 \(\ge8\)。逐层加入新的最大有限标号 \(k=8,9,\dots,15\)（允许 \(\infty\)），是否出现 sandwich 反例？

## 方法

- 主项目分片封装 `scripts/rank4_label8_shard_scan.py`：复用研究仓库 `maximal_spherical_gate_scan.inspect_matrix`，枚举标号 \(\{2,\dots,k,\infty\}\) 且含 \(k\) 的规范连通秩 4 矩阵，按全局位置取模分片。每片都要先枚举完整规范列表，所以规模大时变慢（标号 16 起改用原始边空间分片）。
- 合并脚本 `scripts/merge_rank4_label_layer.py` 断言：分片齐全、0 重复/缺失位置、0 溢出、0 反例。
- 判定方法同 [[rank4-gate-scan-through-label-7]]（全词长 cone-gate 判定，[[cone-type-automaton]]）。

## 规模与参数

| 新标号 | 连通规范矩阵 | 分片 | 最大 elementary / cone 状态 | 运行（CST） |
|---:|---:|---:|---:|---|
| 8 | 6,622 | 16 | 346 / 306 | 01:09–01:11 |
| 9 | 12,102 | 32 | 348 / 308 | 01:16–01:18 |
| 10 | 20,760 | 32 | 350 / 310 | 01:21–01:23 |
| 11 | 33,825 | 32 | 352 / 312 | 01:25–01:30 |
| 12 | 52,811 | 32 | 354 / 314 | 01:32–01:40 |
| 13 | 79,547 | 32 | 356 / 316 | 01:45–01:56 |
| 14 | 116,207 | 64 | 358 / 318 | 02:00–02:11 |
| 15 | 165,340 | 64 | 360 / 320 | 02:18–02:34 |

日期 2026-09-06，计算节点（374 CPU），SageMath 10.9，root 上限 10,000、state 上限 50,000。合计 487,214 类。

## 结果

- 全部判定，0 反例，0 溢出；最大状态数随标号每层 +2，没有爆炸。
- 标号 15 是临界层：\(I_2(15)\) 与 \(H_3\) 的最长长度都是 15。
- 阶段报告：through-11、through-12（label 8–12 共 126,120 类，累计 131,846）、through-15、through-16。

## 结论与局限

- 前沿推进到“秩 4 反例需有限标号 \(\ge16\)”（与 [[rank4-frontier-label-16-raw]] 合并后为 \(\ge17\)）。属于 [[rank4-frontier]]。
- 9 边层第一次运行因 runner 默认值错误只扫了子层，见 [[rank4-label9-require8-misscan]]。
- 逐案 JSON 曾复制进研究仓库 `reports/maximal-spherical-gate-scan-label-{8..16}.json`（单个最大 207 MB），提交前移入主项目 `.trash/core-large-json-20260906-051320/`；研究仓库只保留紧凑报告。

## 复现

```bash
cd project
# 例：标号 8 层第 i 片（共 16 片）
sage -python scripts/rank4_label8_shard_scan.py \
  --labels 2,3,4,5,6,7,8,inf --require-label 8 --shard-index i --shard-count 16 \
  --output playground/rank4-label8-full/shard-i.json
python3 scripts/merge_rank4_label_layer.py --help   # 合并与完整性断言
```

具体参数名以 `--help` 为准；以上按日志与脚本默认值整理。

## 出处

- 主项目 `progress.md` 2026-09-06（第 3–14 条）
- 主项目 `playground/rank4-label{8..15}-full/`（`run-status.txt` 记录起止时间；label 8 合并文件 `rank4-label8-full-combined.json` 的 `summary`）
- 主项目 `reports/rank4-finite-label-frontier-through-11.md`、`-12.md`、`-15.md`、`-16.md`
- 研究仓库 `reports/rank-four-finite-label-frontier-through-22.md`“Layer summary”
- 主项目 `.trash/core-large-json-20260906-051320/`
