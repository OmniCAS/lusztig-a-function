## 问题

P1 的 329 个连通接口类，在 cone 自动机中的局部转移形状有多少种？这些形状是否随 \(M\) 稳定？若有限种指纹对全部 \(M\) 稳定，就可以按指纹逐类写对 \(M\) 一致的论证。

## 方法

每个接口类取一个代表模板，在给定 \(M\) 下重建 Brink–Howlett 自动机与最小 cone 划分（[[cone-type-automaton]]），检查：

- 目标右下降集有唯一最短 cone 代表；
- 代表字符合目标最长字模式；
- 目标下降方向上无转移；
- 外部生成元的 ascent 转移离开目标 cone。

把这些局部数据（去掉随 \(M\) 变化的具体状态号后）记作转移指纹。先在 \(M=25\) 做单点审计，再在 \(M=17,25,40\) 比较稳定性。

## 规模与参数

329 个类（\(I_2(M)\) 286、\(A_1\times I_2(M)\) 43）；2026-09-07 12:29–14:09。

## 结果

- \(M=25\)：0 失败，27 种转移指纹，最大 elementary / cone 状态 289 / 289；导出完整 27 行指纹表（含代表边签名、类索引、目标形状）；各类 `outside_same_cone` 均为空，目标下降方向的已定义转移总数为 0。
- \(M=17,25,40\)：329/329 类稳定、0 个不稳定、0 失败；最大状态分别为 193、289、469。
- 27 行表及其类数总和 329 被编码进 Lean（`P1FiniteFingerprintEvidence.lean`、`P1FingerprintRepresentatives.lean`、`P1CaseMetadata.lean`、`P1TransitionStabilityEvidence.lean`），用 `rfl` 检查。

## 结论与局限

- 有限 \(M\) 证据（`closed = false`）。P1 的两个核心缺口仍是：27 种指纹对全部 \(M\) 的稳定性 / 正确性，以及“坏重复代表 ⇒ 存在长度 \(\ge\ell(w_I)\) 的外部竞争者”的语义桥，见 [[tail-proof-drafts]]。属于 [[tail-obligations]] 的 P1。
- 主项目 `progress.md` 把 \(M=25\) 单点审计的最大状态记为 469/469，与报告和 JSON 中的 289/289 不符；本页按报告与 JSON 取 289（469 是 \(M=40\) 的值）。

## 复现

```bash
cd project
sage -python scripts/audit_tail_p1_connected_transition_fingerprints_all_outside_v2.py --M 25
sage -python scripts/audit_tail_p1_transition_fingerprint_stability_all_outside_v2.py
```

## 出处

- 主项目 `reports/large-label-tail-p1-connected-transition-fingerprints-all-outside-v2.md`（27 行指纹表）与对应 JSON（`max_elementary_state_count = 289`）
- 主项目 `reports/large-label-tail-p1-transition-fingerprint-stability-all-outside-v2.md`
- 主项目 `reports/large-label-tail-p1-transition-fingerprint-case-proof.md`
- 主项目 `progress.md` 2026-09-06 节（transition fingerprints 与 stability 两条）
