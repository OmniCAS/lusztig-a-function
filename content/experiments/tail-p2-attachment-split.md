## 问题

P2 的 3,190 行挂接义务，能否按 guard 干净地拆成两个独立的语义引理，而不是一个笼统的“挂接不变性”？

## 方法

- 从 v2 incidence 层抽取 D1（有界有限非交换挂接）与 D2（含 \(\infty\) 边挂接）行，作为独立证明输入；
- 按依赖、guard 与目标形状交叉分类，检查依赖与 guard 一一对应。初版校验器因无限标号的两种写法 `inf` / `∞` 不一致而失败，修正为同时接受后通过。

## 规模与参数

3,190 行；2026-09-07 03:39（抽取）与 13:59–14:00（拆分索引）。

## 结果

- D1 恰为 `outside-small-finite-noncommuting`：1,568 行（\(I_2(M)\) 1,490、\(A_1\times I_2(M)\) 78）。
- D2 恰为 `outside-has-infinite-edge`：1,622 行（\(I_2(M)\) 1,570、\(A_1\times I_2(M)\) 52）。
- 拆分在 Lean manifest 中对应唯一闭合的字段 `p2Coverage`。

## 结论与局限

- 拆分（记账）已闭合；两个语义引理均未证明：D1 需要“同目标重复 cone 代表 ⇒ 有界球形竞争者”，D2 需要无限边的根链逃逸见证。属于 [[tail-obligations]] 的 P2。
- 2026-10-15 的文献覆盖中，D1 有 536 行、D2 有 347 行落在混合图类（见 [[tail-literature-coverage]]）。

## 复现

```bash
cd project
python3 scripts/build_tail_attachment_obligations_all_outside_v2.py
python3 scripts/build_tail_p2_attachment_proof_split_index_all_outside_v2.py
```

## 出处

- 主项目 `reports/large-label-tail-attachment-obligations-all-outside-v2.md`
- 主项目 `reports/large-label-tail-p2-attachment-proof-split-index-all-outside-v2.md`
- 主项目 `reports/large-label-tail-exportable-certificate-manifest-all-outside-v2.md`（`closed fields: p2Coverage`）
- 主项目 `progress.md` 2026-09-06 节（attachment obligations v2 与“继续正向闭合”两条）
