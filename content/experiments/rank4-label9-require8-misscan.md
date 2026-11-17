## 问题

本意是扫描完整 9 边层：标号 \(\{2,\dots,9,\infty\}\) 且含 9 的全部连通秩 4 类。

## 方法

使用 `scripts/rank4_label8_shard_scan.py` 分片运行。该 runner 的 `--require-label` 默认值仍含 8，于是实际只枚举了“同时含 8 和 9”的子层。

## 规模与参数

16 片，5,480 个矩阵类；2026-09-06 01:13–01:14 CST。

## 结果

- 5,480/5,480 判定，0 反例，0 溢出——但这不代表完整 9 边层（应为 12,102 类）。
- 发现后把 runner 默认 `require-label` 改为空，以 32 片重跑完整 9 边层；误扫目录重命名保留为子层证据。

## 结论与局限

- 被 [[rank4-frontier-labels-8-15]] 中的完整 9 边层取代。
- 这次失误促成了通用合并/完整性校验脚本 `scripts/merge_rank4_label_layer.py`，此后每层都核对类总数；Burnside 计数在 2026-10-15 又逐层复核了全部层总数（见 [[tail-literature-coverage]]）。属于 [[rank4-frontier]] 的过程记录。

## 复现

不需要复现；保留的分片输出可直接读取。

## 出处

- 主项目 `progress.md` 2026-09-06（“首次 9 边分片暴露 runner 参数问题”）
- 主项目 `playground/rank4-label9-require-8-and-9-20260906-011522/`（16 个 shard JSON 合计 5,480 个 case；`run-status.txt`）
