## 问题

P1 的严格 gap 行中，外部竞争者都比目标短，但这还不能排除重复 cone 代表。至少在有限 \(M\) 上，这些模板是否都满足 gate 唯一性？

## 方法

1. 覆盖索引：把 6,186 个严格 gap 行折叠到模板 / 目标桶。
2. 有限 \(M\) cone 检验：对每个模板在 \(M=17,25,40\) 运行 cone checker（[[cone-type-automaton]]），结果追加到 JSONL，可分批续跑。
3. 连通性分析：部分模板在具体 \(M\) 下是不连通的直积，没有可检验的真 maximizer；单独校验这类“直积 / 空真”情形。

## 规模与参数

- 6,186 行 / 6,015 个模板（来源：原严格 gap 2,833 + 提升 3,353；gap = 1 的 6,115 行、gap = 2 的 71 行）。
- 18,045 个 case（6,015 × 3），最大 elementary / cone 状态 469。
- 不连通：17 个模板 / 19 行，另跑 51 个 case。
- 2026-09-07 04:28–07:56。

## 结果

- 18,045/18,045 完成：18,039 decided、6 个无真 maximizer（均属不连通直积），0 个非空真失败。
- 不连通 51 case：45 decided、6 个无真 maximizer，0 失败；`direct_product_reduction_closed = true`。
- 直积分离后，P1 连通硬核为 6,167 行 / 5,998 个模板。

## 结论与局限

- 有限 \(M\) 证据；`closed = false`。连通硬核的 cone 重复排除仍需对全部 \(M\) 的论证，后续结构分析见 [[tail-p1-structure-audits]] 与 [[tail-p1-transition-fingerprints]]。属于 [[tail-obligations]] 的 P1。

## 复现

```bash
cd project
python3 scripts/build_tail_p1_strict_gap_coverage_index_all_outside_v2.py
sage -python scripts/run_tail_p1_strict_gap_cone_smoke_resumable_all_outside_v2.py \
  --offset-templates 0 --limit-templates 40          # 分批推进 offset 直至 6,015
sage -python scripts/verify_tail_p1_disconnected_direct_product_vacuous_all_outside_v2.py
```

## 出处

- 主项目 `reports/large-label-tail-p1-strict-gap-coverage-index-all-outside-v2.md`
- 主项目 `reports/large-label-tail-p1-strict-gap-cone-smoke-resumable-all-outside-v2.md` 与对应 summary JSON
- 主项目 `reports/large-label-tail-p1-strict-gap-connectivity-all-outside-v2.md`、`-p1-disconnected-direct-product-vacuous-all-outside-v2.md`
- 主项目 `progress.md` 2026-09-06 节（P1 coverage index、P1 smoke、disconnected 三条）
