## 问题

继续逐层扫描最大有限标号 17–23：是否出现 sandwich 反例？同时，这些层能为大标号尾部（[[large-label-tail]]）提供哪些结构统计？

## 方法

- summary-only 原始边空间 runner `scripts/rank4_label_raw_summary_shard_scan.py`：逐案 JSON 太大，只保存摘要、反例、溢出案例与少量结构样例（top-state、omits-required-edge、rank-3 maximizer 样例，每类至多 8 个）。
- 启动/续跑器 `scripts/run_rank4_raw_summary_label_layer.py`（已完成的分片会跳过）；只读监控 `scripts/monitor_merge_summary_layer.py`；合并器 `scripts/merge_rank4_raw_summary_label_layer.py` 校验 128 片齐全、区间无缺口、attempted = decided。
- runner 与合并器先用标号 4 的 2 片小样例做过冒烟测试。

## 规模与参数

| 标号 | 原始赋值 | 连通规范类 | 最大 elementary / cone | 不含 required 边的 maximizer 实例 | 运行（CST） |
|---:|---:|---:|---:|---:|---|
| 17 | \(17^6\) | 313,276 | 364 / 324 | 392 | 09-06 05:21–07:03 |
| 18 | \(18^6\) | 419,322 | 366 / 326 | 442 | 09-06 07:05–09:29 |
| 19 | \(19^6\) | 552,387 | 368 / 328 | 495 | 09-06 09:39–13:06 |
| 20 | \(20^6\) | 717,345 | 370 / 330 | 551 | 09-06 13:09–17:54 |
| 21 | \(21^6\) | 919,625 | 372 / 332 | 610 | 09-06 17:58 – 09-07 00:20 |
| 22 | \(22^6=113{,}379{,}904\) | 1,165,241 | 374 / 336 | 672 | 09-07 00:28–09:02 |
| 23 | \(23^6=148{,}035{,}889\) | 1,460,822 | 376 / 340 | 737 | 09-07 09:11–22:03 |

每层 128 片，root/state 上限 10,000 / 50,000，SageMath 10.9，独立计算节点。

## 结果

- 每层全部判定，0 反例，0 溢出，区间无缺口。
- 结构统计：每层 \(N(W)\in\{M,M+1\}\)（如 22 层 1,159,949 / 5,292），maximizer 秩只有 2 或 3；“不含 required 边”的实例持续存在，保留样例均为 \(A_1\times I_2(M-1)\) 并列型且 cone 代表唯一（见 [[tail-structural-example-classification]]），这否定了“maximizer 必含指定最大边”的归纳语句（[[tail-max-edge-containment-refuted]]）。
- 累计覆盖：标号 \(\le7\) 的 5,726 + 8–15 层 487,214 + 16 层 229,900 + 17–23 层 5,548,018 = 6,270,858 类。秩 4 反例若存在，最大有限标号至少 24。

## 结论与局限

- 这是 [[rank4-frontier]] 的当前边界；Burnside 计数（[[rank4-class-counting]]）在 2026-10-15 独立复现了每层总数。
- 研究仓库报告只写到标号 22（累计 4,810,036 类，“\(\ge23\)”）；标号 23 层只记在主项目 `progress.md` 2026-10-15 的补记里，尚未写入研究仓库。
- 扫描期间多次出现监控进程被杀、SSH 断开等情况，记录显示底层 shard 进程未受影响、未重跑覆盖。
- 有限层扫描不能推出 \(M\to\infty\) 的结论；尾部需要参数化证明（[[tail-maximizer-reduction]] 起）。

## 复现

```bash
cd project
sage -python scripts/run_rank4_raw_summary_label_layer.py \
  --label 23 --outdir playground/rank4-label23-summary-full --shard-count 128
python3 scripts/merge_rank4_raw_summary_label_layer.py \
  --outdir playground/rank4-label23-summary-full --expected-shards 128 --label 23
```

单片命令（取自 shard 日志）：`sage -python scripts/rank4_label_raw_summary_shard_scan.py --labels 2,...,23,inf --require-label 23 --shard-index i --shard-count 128 --root-limit 10000 --state-limit 50000 --example-limit 8 --output playground/rank4-label23-summary-full/shard-i.json`。

## 出处

- 研究仓库 `reports/rank-four-finite-label-frontier-through-22.md`（层表、label 22 摘要与结构计数器；提交 `c1d9dd4`）
- 研究仓库 `reports/rank-four-finite-label-frontier-through-21.md`（提交 `7de30b4`）
- 主项目 `playground/rank4-label{17..23}-summary-full/*-combined.json`（label 23：`conjectural_bound_counts`、`maximizer_contains_required_counts`）与各层 `run-status.txt`、`logs/`
- 主项目 `progress.md` 2026-09-06 后半与 2026-10-15 第一条（label 23 补记）
