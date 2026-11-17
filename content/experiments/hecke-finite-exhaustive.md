## 问题

在具体有限 Coxeter 群上，标准基结构常数 \(f_{x,y,z}\)（[[structure-constants-f]]）的最大次数是否恰为 [[nlw-candidate|\(N_L(W)\)]]？同时用作验证器本身的正确性检查。

## 方法

研究仓库的独立 SageMath 验证器（[[exact-verifier]]）：

- 把 \(y\) 写成约化字逐字右乘，按 [[deletion-expansion]] 的规则更新；快速层只保存每个状态的最大次数及一条实现路径（所有分支首项系数为正，汇合取最大值不会抵消）。
- 结束后对极值 \((x,y,z)\) 重算完整 Laurent 多项式，断言次数与动态规划一致。
- \(N_L(W)\) 由枚举全部有限抛物子群计算；拒绝在奇边上取不同权的输入。

## 规模与参数

| 输入 | 群阶 | 乘积数 | 非零结构常数 |
|---|---:|---:|---:|
| \(A_2,\ L=(1,1)\) | 6 | 36 | 69 |
| \(A_3,\ L=(1,1,1)\) | 24 | 576 | 2,045 |
| \(B_3,\ L=(1,1,2)\) | 48 | 2,304 | 13,574 |

SageMath 10.9；每例用时不到 0.2 秒。测试套件另对 \(A_2\) 全部 36 个乘积逐项比较快速次数与精确展开。

## 结果

观测最大次数分别为 3、6、12，均等于 \(N_L(W)\)。\(A_2\) 的极值见证为

\[
f_{w_0,w_0,w_0}=-v^{-3}+2v^{-1}-2v+v^3 .
\]

## 结论与局限

- 这是三个具体输入上的穷尽计算证明。有限型的最优界本身是经典结果（[[finite-type-known]]），所以本条目的主要价值是验证实现，并为 [[running-example-dihedral]] 提供数值。
- 验证器不构造 Kazhdan–Lusztig 基，只检验标准基结构常数的次数界。

## 复现

```bash
cd research
sage -python sagecode/run_examples.py        # 写 reports/verification-results.json
sage -python -m unittest tests.test_lusztig_bound_verifier -v
```

## 出处

- 研究仓库 `reports/computational-verification.md` §1–§5
- 研究仓库 `reports/verification-results.json`（`generated_at` 2026-09-01T04:37Z，含三例 `mode: exhaustive`）
- 研究仓库 `sagecode/lusztig_bound_verifier.py`、`sagecode/run_examples.py`、`sagecode/README.md`
- 主项目 `progress.md` 2026-08-31
