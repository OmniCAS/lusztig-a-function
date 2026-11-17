## 问题

[[example-5-3]] 的 Coxeter 矩阵为

\[
\begin{pmatrix}1&6&2&2\\6&1&3&3\\2&3&1&2\\2&3&2&1\end{pmatrix},
\]

\(N(W)=6\)（最大 core 为 \(\{1,2\}\cong I_2(6)\) 与 \(\{2,3,4\}\cong A_3\)），而 Chen–Hu 构造了大小 7 的相交集，\(N'(W)\ge7\)。最初的问题是：等参数下是否存在 7 次结构常数？

## 方法

用 [[exact-verifier]] 枚举截断盒内全部乘积并追踪最高次数。

## 规模与参数

- \(\ell(x)\le6,\ \ell(y)\le8\)，\(L=(1,1,1,1)\)。
- 96,492 个乘积，243,822 个非零结构常数；用时约 159 秒。

## 结果

- 观测最大次数 6，两个最大 core 都被验证器独立找到。
- 2026-09-01 纠正证据口径：由 [[naive-degree-bound]]，\(\deg f_{x,y,z}\le\min\{L(x),L(y)\}\)，盒内始终 \(\ell(x)\le6\)，7 次项被先验排除。该运行只能作回归测试（检查矩阵、抛物枚举与乘法实现，并重新达到下界 6），不能作为“没有七次项”的证据。
- 验证器此后在结果中自动写入 `can_test_degree_above_bound`；本例为 `false`。

## 结论与局限

- 被 [[example-5-3-finite-state-certificate]] 取代：后者对任意词长、任意正权证明了最优界。
- 教训被写入项目验证口径：截断盒若由一般不等式已不能越过 \(N_L(W)\)，必须标为回归测试。真正搜索 7 次项至少需要两侧都出现长度 \(\ge7\) 的元素。

## 复现

```bash
cd research
sage -python sagecode/run_examples.py   # 案例 "Chen-Hu Example 5.3, truncated"
```

## 出处

- 研究仓库 `reports/computational-verification.md` §4、§7、§9
- 研究仓库 `reports/verification-results.json`（`counterexample_search_scope.can_test_degree_above_bound = false`）
- 主项目 `progress.md` 2026-08-31 与 2026-09-01（“纠正旧 Example 5.3 截断结果的证据口径”）
- 主项目 `PRD.md`“第三阶段·验证口径”
