## 问题

从正向证明出发的一个自然加强：

> 若最短 cone 代表 \(g\ne w_I\) 且 \(D_R(g)=I\)，其中 \(I\) 是按包含关系极大的球形子集，则 \(g\) 有一个球形支撑的 [[weak-order]] 前缀 \(z\)，满足 \(\ell(z)>\ell(w_I)\)。

若成立，\(z\in W_J\)（\(J\) 球形）推出 \(\ell(w_J)>\ell(w_I)\)，于是达到 \(N(W)\) 的 \(I\) 不可能有坏 gate，一般 sandwich 命题（经 [[sandwich-cone-type]]）随之得证。

## 方法

研究仓库 `sagecode/gate_obstruction_scan.py`：枚举标号 \(\{2,3,4,\infty\}\) 的连通秩 4 矩阵同构类，在最小 cone 自动机中找出所有“包含极大球形下降集上的非球型 gate”（[[cone-types]]），检查每个是否有更长的球形支撑前缀。

## 规模与参数

250 个矩阵类（246 个非平凡无限 + 4 个有限），94 个相关 gate。

## 结果

- 92 个 gate 具有更长球形前缀，**2 个没有**，加强引理为假。
- 两个失败都在仿射 \(\widetilde C_3\) 型矩阵 \(\begin{pmatrix}1&2&2&4\\2&1&4&2\\2&4&1&3\\4&2&3&1\end{pmatrix}\) 中：

\[
g_1=s_1s_2s_3s_2s_3s_4s_1s_4,\ D_R(g_1)=\{1,2,4\};\qquad g_2=s_1s_2s_4s_1s_4s_3s_2s_3,\ D_R(g_2)=\{1,2,3\}.
\]

- 两者的下降 core 都是 \(I_2(4)\times A_1\)，\(\ell(w_I)=5\)，最长球形前缀也只有 5；但该系统另有 \(B_3\) core，\(N(W)=9\)。94 个 gate 中没有一个下降 core 达到 \(N(W)\)，所以没有原命题的反例。

## 结论与局限

- 若要从“坏 gate”推出“存在更长球形 core”，不能要求更长 core 作为该 gate 的单个前缀出现；一般证明必须追踪跨多个 spherical 分支的 refinement 依赖，或同时使用 boundary roots 两侧的信息。
- 脚本退出码 2 记录的是“预期中的引理失败”，不是扫描本身出错。该失败已固化为回归测试 `test_affine_c3_refutes_spherical_prefix_shortcut_only`（研究仓库 `tests/test_sandwich_family_scan.py`）。

## 复现

```bash
cd research
sage -python sagecode/gate_obstruction_scan.py --labels 2,3,4,inf --keep-going   # 退出码 2 为预期
```

## 出处

- 研究仓库 `reports/gate-obstruction-scan.json`（`tested_implication`、`summary`）
- 研究仓库 `research/sandwich/two-sided-exploration.md` §3.1
- 研究仓库 `sagecode/README.md`“Proof-obstruction diagnostic”
- 研究仓库 `reports/example-5.3-finite-state-proof.md` 末节
- 主项目 `progress.md` 2026-09-01（“从正向证明路线提出并机器否定……过强引理”）
