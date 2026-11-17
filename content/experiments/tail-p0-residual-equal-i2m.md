## 问题

P0 的 504 行中，目标 \(I_2(M)\) 与另一个等长 \(I_2(M)\) 竞争。能否证明两者各自的最短 cone 代表不会重合，即不会出现右下降集相同的重复代表？

## 方法

1. **配对见证**：对每行找出同一模板中配对的等长 \(I_2(M)\) 目标 incidence，检查唯一性与目标顶点不重叠。
2. **目标层右下降分离**：检查源目标与配对目标的右下降 schema（[[descent-set]]）不同。
3. **有限 \(M\) cone 检验**：对全部 252 个模板在 \(M=17,25,40\) 运行 cone checker，确认两个配对目标各有唯一 cone 代表。先做了 8 个模板 × 3 的一次性试跑（24 case，0 失败），发现该脚本每次覆盖同一输出，改写为追加 JSONL 的可续跑 runner。

## 规模与参数

504 行 / 252 个模板；有限检验 756 个 case。2026-09-07 03:53–04:21。

## 结果

- 504/504 行有唯一配对见证，目标顶点重叠全为 0；
- 504/504 行目标层右下降分离；
- 756/756 cone 检验 0 失败（`full_smoke_complete = true`、`closed = false`）。

## 结论与局限

- 剩下的是语义桥：若两个状态有相同 cone 语言，则它们的右下降集相同（“同 cone 保持右下降集”）。有了它，目标层右下降分离即推出 cone 语言分离（[[cone-types]]）。该桥的自然语言论证（单字母 cone 成员资格 \(\iff\) 非右下降）已写出，Lean 中证明了“桥 ⇒ 行分离”的蕴含，但桥本身尚未对具体 Brink–Howlett 机器形式化，见 [[tail-proof-drafts]] 与 [[lean-tail-certificate-skeleton]]。
- 有限 \(M\) 检验不是全 \(M\) 证明。属于 [[tail-obligations]] 的 P0。

## 复现

```bash
cd project
python3 scripts/build_tail_residual_equal_I2M_pair_witnesses_all_outside_v2.py
python3 scripts/verify_tail_residual_equal_I2M_target_descent_separation_all_outside_v2.py
sage -python scripts/run_tail_residual_equal_I2M_cone_smoke_resumable_all_outside_v2.py --resume   # 默认 252 模板 × M=17,25,40
```

## 出处

- 主项目 `reports/large-label-tail-residual-equal-I2M-pair-witnesses-all-outside-v2.md`
- 主项目 `reports/large-label-tail-residual-equal-I2M-target-descent-separation-all-outside-v2.md`
- 主项目 `reports/large-label-tail-residual-equal-I2M-cone-smoke-all-outside-v2.md`（一次性试跑）与 `-cone-smoke-resumable-all-outside-v2.md`
- 主项目 `reports/large-label-tail-same-cone-preserves-right-descents-proof-target.md`
- 主项目 `progress.md` 2026-09-06 节（pair witnesses、target descent separation、smoke 三条）
