## 问题

[[lean-tail-skeleton]] 把 P0/P3 的语义桥降到一张可导出的“cone 块 × 生成元”转移签名表。Sage 能否导出这种表并验证其语义？表的规模与结构是否对 \(M\) 仿射，从而有希望写成对 \(M\) 一致的符号族？

## 方法

- `export_rank4_signature_table_sample.py`：对单个矩阵导出最小 cone 分块与四列块转移表，检查每个 elementary-inversion 状态都有块号、每块的四生成元签名稳定、具体 ascent 转移落在记录的后继块；同时验证 elementary-inversion 语义：转移无定义 \(\iff\) 右下降 \(\iff\) 对应单根位在状态中（[[elementary-roots]]、[[cone-type-automaton]]）。
- 在尾部样例 \([15,15,15,15,M,M-1]\) 上取 \(M=17,25,40\)，比较计数，并按代表字支撑与右下降集分桶。

## 规模与参数

| 样例 | 状态 = 块 | 转移行 | 语义检查 |
|---|---:|---:|---:|
| \([3,3,3,3,6,6]\) | 47 | 136 | 188 |
| \(M=17\) | 185 | 550 | 740 |
| \(M=25\) | 217 | 646 | 868 |
| \(M=40\) | 277 | 826 | 1,108 |

## 结果

- 全部样例 0 失败，块签名稳定。
- 三个 \(M\) 值吻合仿射公式：状态 = 块 = \(4M+117\)，转移 \(12M+346\)，检查 \(16M+468\)，最大字长 \(M+1\)；支撑桶 15 个、右下降桶 11 个。
- 随 \(M\) 变化的支撑桶恰为两条交错字族：支撑 \((1,3)\) 计数 \(2M-3\)、最大长度 \(M\)；支撑 \((2,3)\) 计数 \(2M-5\)、最大长度 \(M-1\)；内部每个长度有两个交错字，顶端只有一个。
- 这些有限样本与仿射计数被编码进 Lean（`Rank4SignatureTableMultiMStabilityEvidence.lean` 等，`closed=false`），并定义了参数化交错字族 `Rank4AlternatingTailSymbolicFamily.lean`。

## 结论与局限

- 把 manifest 中的 `signatureTable` 与 `elementaryInversion` 字段从“完全缺失”推进到“单矩阵导出器与语义冒烟已验证”，但仍未对全部尾部证书行生成签名表，也未把 Sage 划分作为 Lean 见证导入。属于 [[large-label-tail]] 的证据层。
- 三个 \(M\) 值的仿射吻合不是对全部 \(M\) 的证明。

## 复现

```bash
cd project
sage -python scripts/export_rank4_signature_table_sample.py --help   # --edges 指定六条边标号
python3 scripts/build_rank4_signature_table_multiM_stability.py
python3 scripts/analyze_rank4_signature_table_symbolic_tail_patterns.py
python3 scripts/analyze_rank4_signature_table_alternating_tail_families.py
```

## 出处

- 主项目 `reports/large-label-tail-rank4-signature-table-sample.md`、`-sample-M17.md`、`-sample-M25.md`、`-sample-M40.md`
- 主项目 `reports/large-label-tail-rank4-signature-table-multiM-stability.md`
- 主项目 `reports/large-label-tail-rank4-signature-table-symbolic-tail-patterns.md`、`-alternating-tail-families.md`
- 主项目 `formalization/lean-tail-certificate/LeanTailCertificate/Rank4SignatureTable*.lean`、`Rank4AlternatingTailSymbolicFamily.lean`
- 主项目 `progress.md` 2026-09-06 节内“继续正向闭合”一条（文件时间为 2026-09-07 15:39–16:16）
