## 问题

对最大有限标号 \(M\ge17\) 的秩 4 系统，能否用“每个 \(N(W)\)-maximizer 都包含某条指定的最大 \(M\) 边”作为尾部的归纳语句？这是 [[tail-template-classification-m16]] 在其余标号 \(\le15\) 时成立的结论的自然外推。

## 方法

在完整的标号 17、18 层摘要扫描（[[rank4-frontier-labels-17-23-summary]]）中，对每个 maximizing 抛物子群统计 `contains_required_edge` / `omits_required_edge`。

## 规模与参数

17 层 313,276 类，18 层 419,322 类；之后各层继续统计到 23 层。

## 结果

- 17 层有 392 个 maximizer 实例不含 required 17 边，18 层 442 个；19–23 层分别为 495、551、610、672、737。
- maximizer 秩分布中出现秩 3（如 17 层 \(\{2:363{,}018,\ 3:2{,}840\}\)），保留样例显示这些例外正是与 \(I_2(M)\) 打平的 \(A_1\times I_2(M-1)\)。

## 结论与局限

- 该归纳语句为假：在完整层里，其余边可以取 \(M-1\)，\(A_1\times I_2(M-1)\) 的最长长度 \(M\) 与 \(I_2(M)\) 打平而不含最大边。
- 修正后的正确陈述是 [[tail-maximizer-reduction]] 的三族分类；后续文档把“不要声称所有 \(M\ge17\) 情形的 maximizer 都含最大边”列为必须避免的错误表述。属于 [[large-label-tail]]。
- 这些 maximizer 本身仍满足 gate 唯一性，不是 sandwich 反例。

## 复现

读取合并摘要即可：

```bash
cd project
python3 -c "import json;d=json.load(open('playground/rank4-label17-summary-full/rank4-label17-raw-summary-combined.json'));print(d['maximizer_contains_required_counts'],d['maximizer_rank_counts'])"
```

## 出处

- 主项目 `progress.md` 2026-09-06（label 17、18 完成两条：“这说明‘含某个指定最大边’不是正确全局归纳语句”）
- 研究仓库 `reports/rank-four-finite-label-frontier-through-22.md`“Full max-label layer structural counters”
- 主项目 `reports/large-label-tail-lemma-decomposition.md`“False statements to avoid”
