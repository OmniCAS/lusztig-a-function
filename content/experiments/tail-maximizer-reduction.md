## 问题

对秩 4、最大有限标号 \(M\ge17\)（其余边可取任意标号或 \(\infty\)），达到 [[nlw-candidate|\(N(W)\)]] 的真球形子集可能有哪些形状？

## 方法

纯有限型长度比较（[[finite-coxeter-classification]]、[[spherical-subset]]），脚本逐项复核：

- 不可约秩 3 有限型的最长长度至多 15（\(H_3\)），对 \(M\ge17\) 严格小于 \(M\)；
- 可约秩 3 有限型 \(A_1\times I_2(m)\) 的最长长度为 \(m+1\)；
- 所以长度 \(\ge M\) 的秩 3 球形三元组只有 \((2,2,M-1)\)（\(A_1\times I_2(M-1)\)，长度 \(M\)）与 \((2,2,M)\)（\(A_1\times I_2(M)\)，长度 \(M+1\)）。

## 规模与参数

组合论证加枚举复核，不涉及 cone type。

## 结果

给定至少一条 \(M\) 边：

1. 若某条 \(M\) 边有外点与两端都交换，则存在 \(A_1\times I_2(M)\) 型真抛物子群，\(N(W)=M+1\)，maximizer 都形如 \(A_1\times I_2(M)\)；
2. 否则 \(N(W)=M\)，maximizer 是 [[dihedral-coxeter-i2m|\(I_2(M)\)]] 边；它可能与 \(A_1\times I_2(M-1)\) 打平，这时后者也是 maximizer。

于是尾部的剩余目标是三个以 \(M\) 为参数的 cone-gate 唯一性族：\(I_2(M)\)、\(A_1\times I_2(M)\)、\(I_2(M)\) 与 \(A_1\times I_2(M-1)\) 并列。

## 结论与局限

- 这是 [[large-label-tail]] 的基础约简，取代了 [[tail-template-classification-m16]]，并解释了 [[tail-max-edge-containment-refuted]] 中的例外。
- 约简只处理“哪些子集需要检查”，不处理 gate 唯一性本身；后者是全部后续证书工程（[[tail-symbolic-certificate-v2]] 等）的对象。

## 复现

```bash
cd project
python3 scripts/analyze_rank4_large_label_maximizers.py
```

## 出处

- 主项目 `reports/large-label-tail-maximizer-reduction.md`
- 主项目 `playground/large-label-tail-maximizer-reduction.json`
- 主项目 `reports/large-label-tail-parameter-proof-draft.md` §1
- 主项目 `progress.md` 2026-09-06（“写入并运行 scripts/analyze_rank4_large_label_maximizers.py”）
