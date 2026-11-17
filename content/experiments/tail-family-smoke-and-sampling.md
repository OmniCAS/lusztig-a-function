## 问题

[[tail-maximizer-reduction]] 留下的三个尾部形状，在大 \(M\) 下是否保持 gate 唯一？自动机规模与 cone 代表字是否呈现可参数化的规律，从而支持对 \(M\) 一致的证明？

## 方法

- 对三族代表矩阵运行 cone-gate checker（[[cone-type-automaton]]）：\(I_2(M)\) 族边签名 \((M,3,4,3,4,5)\)；\(A_1\times I_2(M)\) 族 \((M,2,3,2,4,5)\)；并列族 \((M-1,2,M,2,3,4)\)。
- 让 checker 输出 maximizing 抛物子群的 cone 代表字，核对是否为预期的交错/乘积最长字。
- 在 \(M=20\) 按族抽样有界 attachment 模板，压力测试“挂接方式不影响唯一性”。

## 规模与参数

- \(M\in\{17,18,19,20,25,30,40,60\}\) × 3 族 = 24 个矩阵。
- \(M=20\)、每族至多 10 个：10 个真尾部 case 被检查，20 个有限或无真 maximizer 的 case 被跳过。

## 结果

- 24 个矩阵全部判定，cone 代表数均为 1，0 反例；最大 elementary / cone 状态 414 / 412。
- 状态数对 \(M\) 严格线性：\(I_2(M)\) 族 elementary = cone = \(2M+37\)；\(A_1\times I_2(M)\) 族 \(4M+138\) / \(4M+136\)；并列族 \(6M+54\) / \(6M+52\)。
- 唯一 cone 代表字：\(I_2(M)\) 为长度 \(M\) 的交错字；\(A_1\times I_2(M)\) 为交错字加交换生成元，长度 \(M+1\)；并列族两个 maximizer 各有自己的代表（长度都是 \(M\)）。
- 抽样 0 失败。首版抽样把“有限或无真 maximizer”误计为失败，修正为跳过后重跑。

## 结论与局限

- 支持 [[large-label-tail]] 存在对 \(M\) 一致的结构，并给出后续参数证明草案的具体不变量（交错最长字范式、线性状态增长）。
- 只是代表族与小样本，不覆盖全部 attachment 模式；“attachment 不变性”正是之后符号证书要处理的缺口。
- 代表族中的 \(M\) 是具体数值，结论不能外推到全部 \(M\)。

## 复现

```bash
cd project
sage -python scripts/smoke_large_label_cone_families.py
sage -python scripts/extract_large_label_cone_words.py
sage -python scripts/sample_large_label_attachment_templates.py --M 20 --per-family-limit 10
```

## 出处

- 主项目 `playground/large-label-tail-cone-family-smoke.json`（24 行、0 失败）
- 主项目 `reports/large-label-tail-cone-word-patterns.md` 与 `playground/large-label-tail-cone-word-patterns.json`
- 主项目 `playground/large-label-tail-attachment-sample-M20.json`
- 主项目 `reports/large-label-tail-parameter-proof-draft.md` §3–§4
- 主项目 `progress.md` 2026-09-06（smoke、cone words、attachment sampler 三条）
