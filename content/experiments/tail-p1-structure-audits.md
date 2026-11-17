## 问题

P1 连通硬核（6,167 行 / 5,998 个模板）的有限 \(M\) 检验数据里，有哪些规律可以提升为对 \(M\) 一致的证明输入？

## 方法

在 [[tail-p1-strict-gap-smoke]] 的结果上做四项只读分析，并构造一个用于规划证明的商：

1. **cone 代表字模式**：每个非空真目标的唯一 cone 代表是否为目标内部的规范最长字；
2. **接口一致性**：把每条检验记录映射回连通行与接口类，检查每个类在三个 \(M\) 值上都有合法代表字；
3. **状态数线性**：每个模板的 elementary / cone 状态数在 \(M=17,25,40\) 三点是否共线；
4. **目标最长字蓝图**：每个连通目标是否具备对全部 \(M\) 定义最长字蓝图所需的内部形状；
5. **粗接口商**：保留族、目标形状、目标内部标号、接口标号类别、gap、来源与外部上界，把行压成接口类。

## 规模与参数

6,167 行、5,998 个模板、18,546 个目标代表字、18,501 次目标检查（另有 45 条不连通记录被跳过）。2026-09-07 05:15–09:29。

## 结果

- 代表字：0 失败；17,763 个为 \(I_2(M)\) 交错最长字，783 个为 \(A_1\times I_2(M)\) 单点乘交错最长字。
- 接口一致性：329 个接口类在三个 \(M\) 上全部覆盖，0 失败。
- 线性：0 个模板违反三点线性；elementary 公式 311 种、cone 公式 297 种（最常见如 \(4M+40\)、\(6M+28\)）；但同一粗接口类内有 458 个公式不齐次组，说明粗接口类还不足以给出单一状态数公式。
- 蓝图：6,167 行 0 失败（\(I_2(M)\) 5,921、\(A_1\times I_2(M)\) 246）。
- 粗接口商：329 类，类大小 1–256（最大三类 256 / 192 / 120）。

## 结论与局限

- 这些都是有限 \(M\) 的证明输入（`closed = false`），不构成 cone 语言重复排除的证明。
- 329 类成为后续转移指纹审计的单位，见 [[tail-p1-transition-fingerprints]]；更细的保目标原始模式商几乎不压缩，见 [[tail-p1-pattern-quotient]]。属于 [[tail-obligations]] 的 P1。

## 复现

```bash
cd project
python3 scripts/analyze_tail_p1_cone_representative_patterns_all_outside_v2.py
python3 scripts/analyze_tail_p1_connected_interface_smoke_consistency_all_outside_v2.py
python3 scripts/analyze_tail_p1_cone_state_linear_growth_all_outside_v2.py
python3 scripts/analyze_tail_p1_blueprint_feasibility_all_outside_v2.py
python3 scripts/build_tail_p1_connected_interface_quotient_all_outside_v2.py
```

## 出处

- 主项目 `reports/large-label-tail-p1-cone-representative-patterns-all-outside-v2.md`
- 主项目 `reports/large-label-tail-p1-connected-interface-smoke-consistency-all-outside-v2.md`
- 主项目 `reports/large-label-tail-p1-cone-state-linear-growth-all-outside-v2.md`（公式分布）
- 主项目 `reports/large-label-tail-p1-blueprint-feasibility-all-outside-v2.md`、`-p1-connected-interface-quotient-all-outside-v2.md`
- 主项目 `progress.md` 2026-09-06 节（对应五条）
