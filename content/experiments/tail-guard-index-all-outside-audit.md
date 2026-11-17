## 问题

[[tail-symbolic-certificate-v1]] 的挂接签名对每个目标只取一个外点的标号。对秩 3 目标这是精确的（只有一个外点），但秩 2 的 \(I_2(M)\) 目标有两个外点。这种简化是否丢失了 guard 信息？

## 方法

对每个 maximizer-target incidence，用目标到所有外点的全部边重新计算 guard 归类，与旧归类逐条比较，并输出不一致样例。

## 规模与参数

16,428 个 incidence，三族全覆盖。

## 结果

- 8,388 个 incidence 的 guard 归类不一致，`downstream_rebuild_required = true`。
- 典型错误：旧索引因只看到一个外点而判为“含 \(\infty\) 边”或“小有限非交换”，全外点视角下实际是“含 \(M-1\) / \(M-2\) / 另一条 \(M\) 边”。
- 全外点 guard 计数（例）：\(I_2(M)\) 主导族中“含另一条 \(M\) 边”6,315、“含 \(M-1\) 边”3,857、“含 \(M-2\) 边”2,562、“含 \(\infty\) 边”1,565、“小有限非交换”1,480。

## 结论与局限

- 第一版证书的 guard / 子句 / 细化层全部失效，必须基于全外点 incidence 重建，见 [[tail-symbolic-certificate-v2]]。
- 这是证书工程中最重要的一次自我纠错：在声称任何闭合之前发现了上游口径错误。后续文档统一注明“旧单外点 guard 输入已被取代”。属于 [[tail-obligations]] 的过程记录。

## 复现

```bash
cd project
python3 scripts/audit_tail_guard_index_all_outside_vertices.py
```

## 出处

- 主项目 `reports/large-label-tail-guard-index-all-outside-audit.md`（计数与前 20 个不一致样例）
- 主项目 `playground/large-label-tail-guard-index-all-outside-audit.json`
- 主项目 `progress.md` 2026-09-06 节（“发现 proof-side 上游关键口径问题”，文件时间 2026-09-07 03:17）
- 研究仓库 `reports/rank-four-finite-label-frontier-through-22.md`“Large-label tail status”
