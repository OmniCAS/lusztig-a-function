## 问题

在一个无限 Coxeter 群的有限长度盒里，是否出现次数大于 \(N_L(W)\) 的结构常数？同时检验验证器的不等参数与截断模式。

## 方法

同一验证器（[[exact-verifier]]），输入 universal 秩 3 矩阵（三条 \(\infty\) 边）与 \(L=(1,2,3)\)。全部二生成元抛物子群无限，所以 \(N_L(W)=\max\{1,2,3\}=3\)。验证器同时记录该盒按 [[naive-degree-bound]] 能达到的最大次数，以判断搜索是否有能力越过猜想界。

## 规模与参数

- 截断 \(\ell(x)\le6,\ \ell(y)\le6\)，枚举全部乘积与结果项 \(z\)。
- 36,100 个乘积，58,177 个非零结构常数；用时约 79 秒（SageMath 10.9）。
- `input_degree_ceiling = 15`，`can_test_degree_above_bound = true`。

## 结果

观测最大次数 3，等于 \(N_L(W)\)，未发现反例。

## 结论与局限

- 这是有限盒内的非平凡反例搜索，只能说“该盒内无反例”，不是证明。
- universal Coxeter 群的猜想已有理论证明，本例主要用于测试不等参数与截断实现，不提供新的数学信息。

## 复现

```bash
cd research
sage -python sagecode/lusztig_bound_verifier.py \
  --matrix-json '[[1,"inf","inf"],["inf",1,"inf"],["inf","inf",1]]' \
  --weights 1,2,3 --x-max-length 6 --y-max-length 6
```

## 出处

- 研究仓库 `reports/computational-verification.md` §4、§6
- 研究仓库 `reports/verification-results.json`（案例 “Universal rank 3, unequal parameters, truncated”）
- 研究仓库 `sagecode/README.md`“One infinite group”
