## 内容

**现状（2026-11）。** 最大球形 sandwich 命题现已对一切有限秩 Coxeter 群成立：它由 Conjecture 13.4 推出，而后者由 Tang 的预印本证明、并由本站的 Lean 形式化验证（[[sandwich-open-question]]）。本页记录的是此前（截至 2026-10-15）为秩 4 寻找反例或组合证明的工作；其中的“开放”只指尚无独立的组合证明。

**结果（LeanProver 计算证据）。** 所有有限标号都不超过 23（允许 \(\infty\)）的连通秩 4 Coxeter 矩阵，模去顶点重编号共 6,270,858 类。每一类都被一个覆盖全部词长的 cone-gate 判定程序判定完毕：0 个最大球形 sandwich 反例，0 次超出状态上限。因此，如果秩 4 存在 sandwich 反例，它的 Coxeter 矩阵必有一个有限标号 \(\ge24\)。

**扫描判定的是什么。** 对每个矩阵，程序（研究仓库 `sagecode/maximal_spherical_gate_scan.py` 及其分片封装）依次：

1. 找出所有达到 \(N(W)\) 的真球形子集 \(I\)；
2. 构造 Brink–Howlett 自动机（elementary-inversion 状态）；
3. 最小化为 cone type（见 [[cone-type-automaton]]）；
4. 检查 \(w_I\) 是否是右下降集恰为 \(I\) 的唯一最短 cone 代表；
5. 若不唯一，重建一个显式的反例见证。

由 [[sandwich-cone-type]]，第 4 步对该矩阵的全部 \(x\in W^I\)、\(y\in{}^IW\)（任意长度）判定了 sandwich 命题。“decided”指在 `root_limit=10000`、`state_limit=50000` 的上限内跑完。

**“0 反例”的确切含义**：对每一类、每个达到 \(N(W)\) 的 \(I\)，唯一性都成立。也就是说，对这 6,270,858 个具体的 Coxeter 群，sandwich 命题在所有词长上成立。它**不**涉及：

- 含有限标号 \(\ge24\) 的秩 4 矩阵；
- 秩 \(\ge5\)（秩 5 只做了 384 类定向扫描）；
- 不连通的矩阵（它们可约化到各分量，见 [[parabolic-heredity]]）；
- Conjecture 13.4 本身（sandwich 只是必要条件）；
- 形式化意义上的证明（依赖 Sage 实现的正确性）。

## 直观理解

每个矩阵都是一个不同的无限群。cone-type 等价把每个群上的“对所有 \(x,y\)”变成有限自动机检查，所以单个矩阵可以完全判定；按最大标号一层层扫，就是系统地寻找反例。但层数无穷，每层的类数还在增长（标号 23 层已有 146 万类），所以扫描只能给出一个下界，最后要靠 [[large-label-tail]] 的一致性证明收尾。

## 证据与范围

| 范围 | 类数 | 状态 | 记录位置 |
|---|---:|---|---|
| 标号 \(\le7\) | 5,726 | 5,721 个非平凡无限情形通过；另 5 个是有限群 \(A_4,B_4,D_4,F_4,H_4\)，命题平凡 | 研究仓库 `maximal-spherical-sandwich.md` |
| 标号 8–22 | 4,804,310 | 全部 decided，0 反例 | 研究仓库 `rank-four-finite-label-frontier-through-22.md` |
| 标号 23 | 1,460,822 | 全部 decided，0 反例 | 仅主项目 `progress.md` 2026-10-15 与 playground JSON |
| 合计 | 6,270,858 | 0 反例，0 超限 | |

- **标号 23 层**于 2026-09-07 跑完（原始赋值 \(23^6=148{,}035{,}889\) 个，128 个分片），但**尚未写入研究仓库报告**。仓库报告停在 22，结论是“反例需有限标号 \(\ge23\)”；加上 23 层后才是“\(\ge24\)”。
- 自动机规模增长很慢：标号 8 层最大 elementary 状态数/最小 cone 状态数是 346/306，22 层是 374/336，23 层是 376/340。
- 标号 17 起只保存摘要（计数、反例、超限情形和少量结构样例），单个矩阵的判定结果不逐一存档。
- 已扫类中 5,975,551 个（95.3%）不含标号 2 或不含标号 3，其 sandwich 已由文献结果推出（见 [[literature-coverage]]）。对这部分，扫描相当于阳性对照；真正新的证据是 295,307 个混合类。
- 类数由 [[rank4-class-counting]] 的 Burnside 计数逐层独立核对。
- 结构统计已显示尾部形状。以标号 22 层为例：\(N(W)=22\) 的有 1,159,949 类，\(N(W)=23\)（即 \(A_1\times I_2(22)\)）的有 5,292 类；有 672 个达到最大的抛物子群不含标号 22 的边，它们都属于 \(A_1\times I_2(21)\) 并列族。

## 在本问题中的作用

- 这是项目主要的反例搜索，确立了“秩 4 反例需有限标号 \(\ge24\)”。
- 尾部归约对最大标号 \(M\ge17\) 成立，与已扫范围重叠。所以只要完成对 \(M\) 一致的尾部证明（[[tail-obligations]]），秩 4 的 sandwich 命题就完全解决；继续扫标号 24 只对找反例有用。
- 秩 4 一旦解决，由 [[parabolic-heredity]]，秩 5 反例必须满支撑。

## 常见误区

- 有限扫描不是定理：“\(\le23\) 无反例”推不出秩 4 sandwich 成立。
- “decided”不是检查某个词长盒子；每一次判定都覆盖该矩阵的所有词长。
- 扫描数字大，不等于新证据多：95% 的类在文献已覆盖的图类里。

## 出处

- 研究仓库报告 `reports/rank-four-finite-label-frontier-through-22.md`
- 研究仓库报告 `reports/maximal-spherical-sandwich.md`，“当前可靠状态”一节（标号 \(\le7\) 层与秩 5 的 384 类）
- 主项目 `progress.md` 2026-09-06 各条（标号 8–22 各层）与 2026-10-15 补记（标号 23）
- 主项目 `playground/rank4-label23-summary-full/rank4-label23-raw-summary-combined.json`
- 主项目报告 `reports/large-label-tail-literature-coverage-all-outside-v2.md`
- 研究仓库 `sagecode/maximal_spherical_gate_scan.py`、`sagecode/README.md`
