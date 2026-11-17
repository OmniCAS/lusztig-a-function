## 问题

[[tail-symbolic-certificate-v2]] 中有 3,857 行“外部竞争者长度上界 = \(M\) = 目标长度”，不能用长度差排除。这些行是否真有等长的外部球形竞争者，还是上界过于保守？

## 方法

- 对每行枚举同一秩 4 模板中的全部有限球形外部抛物子群竞争者，计算实际最长长度；
- 据此把 gap 层重新分成严格长度差与真实等长两类，并对严格类重验收紧后的长度子引理。

## 规模与参数

等界 3,857 行；gap 层共 6,690 行。2026-09-07 03:50–03:51。

## 结果

- 3,353 行只是保守上界，实际为严格长度差；504 行（252 个模板）有真实等长的 [[dihedral-coxeter-i2m|\(I_2(M)\)]] 竞争者；不存在真实的 \(A_1\times I_2(M-1)\) 等长竞争者。
- 严格 gap 层变为 6,186 行（原 2,833 + 提升 3,353），收紧后的长度子引理 6,186/6,186 成立；504 行（gap = 0）仍开放，成为 P0。
- 初版错误地要求 6,690 行全部严格，被 504 个 gap = 0 的失败拦下后修正。

## 结论与局限

- 把真正需要“同长度下用右下降集分离”的义务从 3,857 行缩到 504 行，后续见 [[tail-p0-residual-equal-i2m]]；严格 gap 的 6,186 行成为 P1，见 [[tail-p1-strict-gap-smoke]]。属于 [[tail-obligations]]。
- 长度子引理只说明外部竞争者更短；“更短的竞争者不能制造重复 cone 代表”仍需要 cone 语言的证明。

## 复现

```bash
cd project
python3 scripts/build_tail_equal_bound_non_tie_classifier_all_outside_v2.py
python3 scripts/build_tail_refined_gap_obligations_all_outside_v2.py
```

## 出处

- 主项目 `reports/large-label-tail-equal-bound-non-tie-classifier-all-outside-v2.md`
- 主项目 `reports/large-label-tail-refined-gap-obligations-all-outside-v2.md`
- 主项目 `progress.md` 2026-09-06 节（“关键纠正：D4 equal-bound non-tie 3,857 rows 中 …”与下一条）
