## 问题

[[example-5-3]] 的 \(A_3\) core 外只有两层 bridge roots。若固定 \(A_3\) core \(\{2,3,4\}\) 而改变唯一外点的连接方式，能否找到 sandwich 反例？

## 方法

参数化秩 4 矩阵：外点 1 与 core 的三条边

\[
(m_{12},m_{13},m_{14})\in\{2,3,4,5,6,\infty\}^3,
\]

交换生成元 3、4 去重；只保留 \(A_3\) core 达到全局 \(N(W)=6\) 的 case，对每个 case 做全长度语言包含判定（[[sandwich-language-certificate]] 的方法），并记录 core-saturation image 数与 cone type 数。

## 规模与参数

- 126 个去重矩阵，40 个因 core 非最大被跳过，86 个合格。
- 最大自动机 174 状态，最大积状态 127；0 个状态上限溢出。

## 结果

- 86 个全部通过，0 反例。
- 只有 \((6,2,2)\)，即 Example 5.3，有多于一个 elementary core-saturation image（3 个）；其余 85 个都压到唯一状态。Example 5.3 的三个 image 在最小化后仍是同一 cone type（与 [[sandwich-cone-type]] 一致）。

## 结论与局限

- 对这 86 个无限 Coxeter 系统，指定 core 的 sandwich 命题对全部词长成立。
- 构造性结论：“出现 bridge roots”本身不足以制造反例，差异必须在 DFA 最小化后仍产生不同 cone type；下一候选需要更深或分叉的 interface。这引出了 [[rank5-directed-scans]] 与完整秩 4 扫描 [[rank4-gate-scan-through-label-7]]。

## 复现

```bash
cd research
sage -python sagecode/sandwich_family_scan.py --labels 2,3,4,5,6,inf --keep-going
```

## 出处

- 研究仓库 `reports/sandwich-family-scan.json`（`generated_at` 2026-09-01T09:56Z，`summary` 字段）
- 研究仓库 `research/sandwich/two-sided-exploration.md` §6.3
- 研究仓库 `sagecode/sandwich_family_scan.py`、`tests/test_sandwich_family_scan.py`
- 主项目 `progress.md` 2026-09-01（“新增理论定向矩阵族扫描”）
