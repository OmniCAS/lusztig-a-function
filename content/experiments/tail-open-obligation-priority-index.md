## 问题

all-outside v2 重建与等界细化之后，大标号尾部证明还剩哪些开放义务？应按什么顺序攻克？

## 方法

汇总 v2 各层产物，扣除已重验的直接闭合部分（D0 交换吸收、D5 目标索引、P1 中的不连通直积行），按缺失的引理类型分为四个优先级。

## 规模与参数

初版 9,943 行；把 P1 中 17 个不连通模板 / 19 行分离为直积空真情形后为 9,924 行。2026-09-07 04:53–04:56。

## 结果

| 优先级 | 义务 | 行 | 模板 |
|---|---|---:|---:|
| P0 | 残余等长 \(I_2(M)\)：右下降分离 | 504 | 252 |
| P1 | 严格 gap：cone 重复代表排除（连通） | 6,167 | 5,998 |
| P2 | 挂接引理：D1 有界非交换 1,568 + D2 无限边 1,622 | 3,190 | — |
| P3 | 并列族 cone 唯一性（索引已分离） | 63 | 63 |
| 合计 | | 9,924 | |

已重验但不计入开放行：D0 2、D5 目标索引 6,483、D5 残余 101（计入严格 gap）、D3 索引 63、严格长度子引理 2,833（后扩到 6,186）、P1 直积 19。`complete_certificate = false`。

建议攻克顺序：P0 → P1 → P2（先 D2 后 D1）→ P3。

## 结论与局限

- 这是 [[tail-obligations]] 的权威清单，也是 [[lean-tail-certificate-skeleton]] 中 `CertificateClosure.lean` 记账数字的来源。
- 一行是一条待证义务，不是一个反例候选。关闭它们需要 cone 语言 / 右下降引理，而不是继续计数。
- 2026-10-15 的文献覆盖分析显示其中 7,984 行落在已有文献覆盖的图类中（见 [[tail-literature-coverage]]），但这一点尚未反映到优先级索引本身。

## 复现

```bash
cd project
python3 scripts/build_tail_open_obligation_priority_index_all_outside_v2.py
```

## 出处

- 主项目 `reports/large-label-tail-open-obligation-priority-index-all-outside-v2.md`
- 主项目 `playground/large-label-tail-open-obligation-priority-index-all-outside-v2.json`
- 主项目 `progress.md` 2026-09-06 节（“写入并运行 scripts/build_tail_open_obligation_priority_index_all_outside_v2.py”，以及直积分离后“总 open rows 从 9,943 降为 9,924”）
