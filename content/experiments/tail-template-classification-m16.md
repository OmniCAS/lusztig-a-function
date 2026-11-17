## 问题

扫完标号 15 后，项目试图从逐层扫描转向参数化论证：当最大有限标号为 \(M\) 时，哪些 \(N(W)\)-maximizing 球形 core 不含最大边？若对 \(M\ge17\) 所有 maximizer 都含最大边，尾部就只需处理含 [[dihedral-coxeter-i2m|\(I_2(M)\)]] 边的 core。

## 方法

- 固定最大边 \(M=(0,1)\)，其余五条边取 \(\{2,\dots,15,\infty\}\)，模掉最大边端点交换与两个外点交换。
- 快速版 `classify_large_label_tail_fast.py` 不构造 Sage 反射群：秩 4 的真抛物子群秩 \(\le3\)，其有限性与最长长度由标号公式决定（[[finite-coxeter-classification]]）。
- 慢速版 `classify_large_label_tail.py` 用 Sage 反射群独立复算。

## 规模与参数

192,241 个连通接口模板；以 \(M=16\) 作代表做长度分类。快速版输出于 2026-09-06 02:46 CST，慢速版输出于 06:03 CST，两者分类计数一致（确切运行时长未记录）。

## 结果

- 分类计数：\((16,\text{全含 }M,1)\) 190,260；\((17,\text{全含 }M,1)\) 1,666；\((16,\text{有不含 }M,2)\) 314；\((16,\text{有不含 }M,3)\) 1。
- \(M=16\) 时 315 个模板存在不含 \(M\) 的 maximizer，全部 \(N=16\)，来自 \(I_2(16)\) 与 \(I_2(15)\times A_1\) 等小标号 core 打平；这一临界层由 [[rank4-frontier-label-16-raw]] 完整覆盖。
- 在“其余标号 \(\le15\)”的前提下，\(M\ge17\) 时不含 \(M\) 的真球形 core 长度 \(\le16<M\)，因此所有 maximizer 含最大边。

## 结论与局限

- 该前提覆盖不了完整的 17 层：其余边也可以取 16、17，从而产生新的并列。把结论外推为“\(M\ge17\) 时 maximizer 必含指定最大边”是错误的，见 [[tail-max-edge-containment-refuted]]。
- 被 [[tail-maximizer-reduction]] 取代：后者不限制其余标号，给出正确的三族形状。属于 [[large-label-tail]] 的前期工作。

## 复现

```bash
cd project
python3 scripts/classify_large_label_tail_fast.py            # 写 playground/large-label-tail-templates-fast.json
sage -python scripts/classify_large_label_tail.py   # 慢速 Sage 复算
```

## 出处

- 主项目 `reports/rank4-finite-label-frontier-through-16.md`“Large-label tail classification”
- 主项目 `playground/large-label-tail-templates-fast.json` 与 `large-label-tail-templates.json` 的 `summary`（`classification_counts`）及对应 `.log`
- 主项目 `progress.md` 2026-09-06（“实际进一步分类发现上述陈述需细化”与“复查并修正 tail 证明边界”两条）
