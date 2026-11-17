## 内容

LeanProver 的第一件工具是一个 SageMath 程序（研究仓库 `sagecode/lusztig_bound_verifier.py`）。它对给定的 Coxeter 矩阵和权函数，直接展开 Hecke 代数中的标准基乘积 \(T_xT_y=\sum_z f_{x,y,z}T_z\)（见 [[structure-constants-f]]），把观测到的最大次数 \(\deg_v f_{x,y,z}\) 与候选界 [[nlw-candidate|\(N_L(W)\)]] 比较。

计算分两层。

1. **快速层（最高次数动态规划）**。固定 \(y\) 的约化表达式 \(y=s_1\cdots s_k\)，从 \(T_x\) 出发逐个右乘 \(T_{s_i}\)，按 [[hecke-multiplication-rule]] 分支：升长时只有“移动”分支 \(T_{ws_i}\)，次数不变；降长时还有“停留”分支 \((v^{L(s_i)}-v^{-L(s_i)})T_w\)，次数加 \(L(s_i)\)。程序对每个中间元素只保存能到达它的最大次数和一条实现路径。
2. **精确层**。对达到最大值的 \((x,y,z)\) 重新完整展开 \(f_{x,y,z}\in\mathbb Z[v,v^{-1}]\)，断言其次数等于快速层的值；测试套件还对 \(A_2\) 的全部 36 个乘积逐项比较两层结果。

只保存最大值之所以可靠，是因为每个分支因子的 \(v\)-首项系数都是 \(+1\)，汇合时最高次项不会相消，于是
\[
\deg_v f_{x,y,z}=\max\{\text{到达 }z\text{ 的删除路径的权重和}\}.
\]

\(N_L(W)\) 的算法是枚举 \(S\) 的全部子集 \(I\)，判定 \(W_I\) 是否有限，再对有限者求 \(L(w_I)\) 并取最大值。输入权重必须满足“\(m_{st}\) 为奇数 \(\Rightarrow L(s)=L(t)\)”，否则不能延拓成权函数，程序会拒绝。

项目对每次运行都要标明属于哪一种**验证口径**：

- **穷尽**：\(W\) 有限，枚举全部 \(x,y\)。这是该具体输入上的完整计算证明。
- **截断**：\(W\) 无限，只检查 \(\ell(x)\le d_x\)、\(\ell(y)\le d_y\) 的盒子。通过时只能说“该盒内未发现反例”。
- **回归盒**：由 [[naive-degree-bound]] \(\deg f_{x,y,z}\le\min\{L(x),L(y)\}\)，如果盒内处处 \(\min\{L(x),L(y)\}\le N_L(W)\)，这个盒子先验就不可能越过猜想界。这样的运行只检查实现是否正确，不算关于猜想的证据。输出 JSON 的字段 `counterexample_search_scope.can_test_degree_above_bound` 专门记录这一点。

## 直观理解

由 [[deletion-expansion]]，Conjecture 13.4 等价于一个组合命题：每条允许的删除路径权重都不超过 \(N_L(W)\)。所以验证时不需要构造 Kazhdan–Lusztig 基，只要在群元素上做 max-plus 动态规划。精确层的作用是防止“只追踪最大值”掩盖实现错误。

三种口径的区分是项目的写作纪律：无限群上任何有限盒都不能推出全长度结论，而且盒子还得大到有能力越界才算搜索。

## 证据与范围

2026-08-31 的基线运行（SageMath 10.9）：

| 输入 | 口径 | \(N_L(W)\) | 观测最大次数 | 检查乘积数 |
|---|---|---:|---:|---:|
| \(A_2\)，\(L=(1,1)\) | 穷尽 | 3 | 3 | 36 |
| \(A_3\)，\(L=(1,1,1)\) | 穷尽 | 6 | 6 | 576 |
| \(B_3\)，\(L=(1,1,2)\) | 穷尽 | 12 | 12 | 2,304 |
| 秩 3 universal，\(L=(1,2,3)\) | 截断 \(\ell(x),\ell(y)\le6\) | 3 | 3 | 36,100 |
| Chen–Hu Example 5.3 | 截断 \(\ell(x)\le6,\ \ell(y)\le8\) | 6 | 6 | 96,492 |

合计精确检查了 135,508 个标准基乘积、317,687 个非零结构常数。

一个能手算的例子：\(A_2\) 中取 \(x=y=z=w_0=s_1s_2s_1\)，程序得到
\[
f_{w_0,w_0,w_0}=-v^{-3}+2v^{-1}-2v+v^{3}=\xi^3+\xi,\qquad \xi=v-v^{-1},
\]
次数为 \(3=N(W)\)。其中 \(\xi^3\) 来自三步都停留的路径。

Example 5.3 那一行只能算回归盒：盒内 \(\ell(x)\le6\)，七次项已被平凡界先验排除。Example 5.3 的全长度结论来自后来的 [[example-5-3-certificate]]，与这个盒子无关。

## 在本问题中的作用

它是项目所有后续计算的基线：先在有限型上确认实现正确，再确立“穷尽 / 截断 / 回归”的措辞。它也暴露了暴力方法的极限：Example 5.3 中长度 \(\le 12\) 的元素已有 3,350 个，平方级配对很快不可行。这促使项目转向有限自动机证书，包括 [[example-5-3-certificate]]、[[sandwich-language-certificate]] 和 [[rank4-frontier]] 的扫描。

程序验证的是标准基次数界。按 [[a-function-vs-degree]]，它能推出 \(a\)-函数界，但程序本身没有计算 \(a\)-函数。

## 常见误区

- “五个案例通过，所以一般猜想成立”是错的。
- “Example 5.3 在长度 8 内通过，所以没有七次项”也是错的，因为那个盒子没有能力越界。
- 验证了标准基次数界，不等于独立计算了全部 \(a\)-函数。

## 出处

- 研究仓库报告 `reports/computational-verification.md`（§1–§9）
- 研究仓库 `sagecode/lusztig_bound_verifier.py`、`sagecode/run_examples.py`、`sagecode/README.md`、`reports/verification-results.json`
- 主项目 `memory.md`，“Evidence and wording”与“Computational baseline”两节
