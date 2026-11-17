## 问题

大标号摘要扫描保留了少量“不含 required 边”与“秩 3 maximizer”的结构样例。它们是否全部属于 [[tail-maximizer-reduction]] 预言的形状？

## 方法

读取标号 19、20、21 层合并摘要中的 `omits_required_edge_examples` 与 `rank3_maximizer_examples`，按有限型长度把每个样例的 maximizer 子集重新分类。

## 规模与参数

每层 16 个样例，共 48 个。

## 结果

48 个全部是 \(A_1\times I_2(M-1)\) 并列型，0 失败；对应各层“不含 required 边”的实例总数分别为 495、551、610。首版因 checker 子集按 0 起编号而误判，改为 1 起编号后通过。

## 结论与局限

- 与 [[rank4-frontier-labels-17-23-summary]] 的结构统计一致：例外来自并列族，不是新形状。属于 [[large-label-tail]] 的证据。
- 只检查保留下来的样例（每层每类至多 8 个），不是全部例外实例。

## 复现

```bash
cd project
python3 scripts/classify_tail_structural_examples.py --labels 19,20,21
```

## 出处

- 主项目 `reports/large-label-tail-structural-example-classification.md`
- 主项目 `playground/large-label-tail-structural-example-classification.json`
- 主项目 `progress.md` 2026-09-06（“写入并运行 scripts/classify_tail_structural_examples.py”与“扩展 … --labels 19,20,21”）
