## 问题

能否把尾部三族（[[tail-maximizer-reduction]]）的 cone-gate 唯一性，按“外点怎样挂接到目标抛物子群”拆成有限条证明义务，再逐条闭合成一份对 \(M\) 一致的符号证书？

## 方法

一条逐层加工的流水线（全部为纯 Python 枚举与校验，不跑 Sage）：

1. 在符号字母表 \(\{2,3,4,5,15,M-2,M-1,M,\infty\}\) 上枚举含 \(M\) 的秩 4 模板，按 \(S_4\) 取规范形，按 maximizer 形状分三族；
2. 按“目标内部标号 + 外点挂接标号”压成签名类；
3. 生成 transition guard 索引（外点全交换、有界有限非交换、含 \(\infty\) 边、含 \(M-1\) 边、含 \(M-2\) 边、含另一条 \(M\) 边）；
4. 证书骨架 → 6 类证明子句 schema（G0 交换吸收、G1 小有限支配、G2 无限挂接逃逸、G3 并列分离、G4 近尾 gap、G5 多 \(M\) 目标分解）→ 闭合清单 → 候选闭合条目；
5. 部分证书（只闭合 G0）→ 依赖图 D1–D5 → 各依赖的抽取器、G5 目标索引校验、统一 gap 层与严格长度证书。

## 规模与参数

- 代表值 \(M=25\)；12,155 个规范模板：\(A_1\times I_2(M)\) 主导 405、\(I_2(M)\) 主导 11,651、并列 99。
- 签名类 165 / 44 / 52；16 行 guard；16,428 个 maximizer-target incidence（并列或多目标模板贡献多个 incidence，故多于模板数）。
- 时间：2026-09-06 18:48 至 2026-09-07 03:09。

## 结果

- 部分证书只闭合 1 行（\(A_1\times I_2(M)\) 主导 / 外点全交换，2 个 incidence），15 行开放，压缩为五个依赖：D1 有界非交换挂接（3 行、6,718 incidence）、D2 无限挂接逃逸（3 行、2,351）、D3 并列分离（修正后 1 行、21 incidence）、D4 近尾严格 gap（5 行、4,386）、D5 多 \(M\) 目标（2,950 incidence，其中 2,873 为真 D5、77 改归 D3）。
- G5 目标索引规则闭合 2,795 个 incidence，剩 78 个 \(A_1\times I_2(M)\) 对外部 \(I_2(M)\) 的严格 gap 残余。
- 统一 gap 层 4,464 = 2,266 个严格长度差 + 2,198 个等界非并列；早先把 4,464 全称严格 gap 的说法已纠正。严格长度子引理只对 2,266 个成立。

## 结论与局限

- 被 [[tail-symbolic-certificate-v2]] 取代：[[tail-guard-index-all-outside-audit]] 发现第 2 步的挂接签名只看了一个外点，16,428 个 incidence 中 8,388 个归类有误，所有下游层不再权威。
- 流水线结构（guard → 子句 → 依赖 → 抽取器 → 校验器）被 v2 原样沿用；建立的 [[tail-obligations]] 概念框架也来自这里。
- 全程标记 `not_a_proof_yet`，没有闭合任何 cone 语言引理。

## 复现

各脚本可直接重跑（第一个脚本带 `--M 25`，见下；读写主项目 `playground/` 与 `reports/`），但结果已被 v2 取代，不建议作为依据：

```bash
cd project
python3 scripts/enumerate_tail_attachment_obligations.py --M 25
```

## 出处

- 主项目 `reports/large-label-tail-attachment-obligations.md`、`-attachment-signatures.md`、`-transition-guard-index.md`、`-symbolic-certificate-skeleton.md`、`-guard-clause-schema.md`、`-certificate-closure-checklist.md`、`-candidate-closure-entries.md`、`-partial-symbolic-certificate.md`、`-open-dependency-graph.md`、`-g5-target-indexed-decomposition.md`、`-unified-strict-gap-obligations.md`、`-symbolic-certificate-status.md`
- 主项目 `progress.md` 2026-09-06 节，从“写入并运行 lightweight `scripts/enumerate_tail_attachment_obligations.py --M 25`”一条起，至“写入并运行 `scripts/extract_tail_equal_bound_non_tie_obligations.py`”一条
