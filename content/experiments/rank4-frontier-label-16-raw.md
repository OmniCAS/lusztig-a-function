## 问题

标号 16 层是临界层：小标号可约 core \(I_2(15)\times A_1\) 的最长长度为 16，与 \(I_2(16)\) 打平（见 [[tail-template-classification-m16]] 的 315 个例外模板）。该层是否有 sandwich 反例？

## 方法

- 原分片方法让每片都重复枚举完整规范列表，在标号 16 的规模下太慢。新 runner `scripts/rank4_label_raw_shard_scan.py` 按原始边赋值区间分片：每片解码自己区间内的六元组，只保留规范、连通、含 16 的矩阵，所有分片合计只遍历一次原始空间。
- 合并器 `scripts/merge_rank4_raw_label_layer.py` 检查区间无缺口、无重复原始位置。
- 判定同 [[rank4-gate-scan-through-label-7]]。

## 规模与参数

- 原始赋值 \(16^6=16{,}777{,}216\)，64 个区间；
- 229,900 个连通规范类；
- 2026-09-06 02:55–05:10 CST，root/state 上限 10,000 / 50,000。

## 结果

229,900/229,900 判定，0 反例，0 溢出；最大 elementary / cone 状态 362 / 322。秩 4 反例若存在，最大有限标号至少 17。

## 结论与局限

- 覆盖了 \(M=16\) 的全部并列情形，使大标号尾部分析可以从 \(M\ge17\) 开始（[[large-label-tail]]）。
- 合并结果只保存摘要（468 字节），逐案数据在各 shard JSON 中。属于 [[rank4-frontier]]。

## 复现

```bash
cd project
sage -python scripts/rank4_label_raw_shard_scan.py --help   # 64 片，每片一个原始区间
python3 scripts/merge_rank4_raw_label_layer.py --help
```

## 出处

- 主项目 `progress.md` 2026-09-06（“为覆盖 m=16 临界并列 case……”及下一条）
- 主项目 `playground/rank4-label16-raw-full/rank4-label16-raw-combined.json`、`run-status.txt`
- 主项目 `reports/rank4-finite-label-frontier-through-16.md`
- 研究仓库 `reports/rank-four-finite-label-frontier-through-22.md`
