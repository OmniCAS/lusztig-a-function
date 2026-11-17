本节收录 2026-08-30 至 2026-10-15 期间，围绕 [[lusztig-conjecture-13-4|Lusztig 猜想]]与 [[sandwich-necessary|sandwich 必要条件]]所做的计算实验和证明尝试，共 47 项，分 10 类。计算主体用 SageMath 10.9（研究仓库 `sagecode/` 与主项目 `scripts/`）；Example 5.3 的证书与 checker 只用 Python 标准库。每一项都有单独页面，写明问题、方法、规模、结果、局限与复现命令。结论标记是相对该项自己的问题而言的。这些实验都早于 2026-11：此后 Lusztig 猜想（Conjecture 13.4）由 Tang 的预印本证明，并由本站的 Lean 形式化验证（[[lusztig-conjecture-13-4]]），一般的 sandwich 命题随之成立（[[sandwich-open-question]]）。下文的“仍开放”记录的是 2026-10-15 时的状态。2026-11 另加了两项：Lean 里写下的 P1–P15 在小群上的数值检验（[[p1-p15-small-groups]]），以及最优界之后提出的推广与猜想的数值实验（[[extensions-numerics]]，见[问题的延伸](#/extensions-guide)）。

## 验证了多少

| 实验线 | 规模 | 结果 |
|---|---|---|
| 结构常数直接展开 | 有限型 \(A_2\)、\(A_3\)、\(B_3\)（\(L=(1,1,2)\)）的全部乘积：36 / 576 / 2,304 个；universal 秩 3、\(L=(1,2,3)\) 截断盒 36,100 个乘积 | 有限型最大次数 3 / 6 / 12，恰为 \(N_L(W)\)；截断盒内无反例 |
| Example 5.3 | Hecke 删除积自动机 30,276 个状态、112,744 条边 | 对**全部正权**证明 \(\deg f_{x,y,z}\le N_L(W)=\max\{3a+3b,6b\}\)，且该界取到 |
| sandwich 族扫描（全词长） | \(A_3\) core 单外点族 86 个，\(I_2(m)\) 双翼族 7 个，秩 5 定向 384 类 | 全部通过，0 反例 |
| 秩 4 有限标号前沿（全词长） | 标号 \(\le7\) 共 5,726 类；标号 8 至 23 逐层扫描；累计 6,270,858 个连通矩阵类 | 0 反例，0 状态溢出；秩 4 反例若存在，必含 \(\ge24\) 的有限标号 |
| 大标号尾部 | 约化为 3 个参数族；12,155 个模板、16,428 个 incidence；有限 \(M\) 检验，例如 P1 的 18,045 个 case | 有限 \(M\) 样本 0 失败；对一般 \(M\) 仍有 9,924 个义务未证 |

## 怎么验证的

1. **直接展开结构常数**（[[hecke-finite-exhaustive]]）。独立实现带权 Hecke 代数，逐个计算 \(T_xT_y=\sum_z f_{x,y,z}T_z\)。有限群可以穷尽；无限群只能截断，而且要先确认截断盒有能力越过猜想界。Example 5.3 的截断盒就因 \(\deg f\le\min\{L(x),L(y)\}\) 不可能出现 7 次项，被改判为回归测试（[[example-5-3-truncated-hecke-box]]）。
2. **有限状态证书**（[[example-5-3-finite-state-certificate]]）。由 Brink–Howlett 定理，约化字由有限自动机识别：Example 5.3 有 23 个 elementary roots、174 个状态。把[[deletion-expansion|删除展开]]模拟成积自动机上的路径，再用 max-plus 势函数证明任一删除路径都满足 \(A+B\le6\)、\(A\le3\)，从而对一切正权得到最优界。checker 约 0.2 秒即可复核。
3. **sandwich 的全词长判定**（[[sandwich-cone-type-equivalence]]）。当 \(\ell(w_I)=N(W)\) 时，sandwich 命题等价于“\(w_I\) 是右下降集恰为 \(I\) 的唯一最短 [[cone-types|cone type]] 代表”。这可以在自动机上判定，一次覆盖全部词长，而不是截断搜索。族扫描和秩 4、秩 5 扫描都用这个判定。
4. **尾部约化与符号证书**（[[tail-maximizer-reduction]]、[[tail-symbolic-certificate-v2]]）。标号 \(M\) 可以任意大，无法逐个扫描。先用组合论证把 maximizer 的形状约化为三个参数族，再按 guard 规则把义务分成 D0–D5 逐类闭合，未闭合的部分排成 P0–P3；剩下的用 \(M\in\{17,25,40\}\) 等有限样本做证据（[[tail-open-obligation-priority-index]]）。

## 结果

**已证明**

- 最大球形 sandwich 必要条件（[[sandwich-necessity-proof]]）及其 cone-type 等价表述。
- Example 5.3 对全部正权满足最优界：证书配独立 checker，跨机器复核两次（[[reverification-and-migration]]）。
- 秩 4、有限标号 \(\le23\) 的范围内没有 sandwich 反例（[[rank4-frontier-labels-17-23-summary]]）；各族扫描均 0 反例。
- 尾部 maximizer 的形状约化。

**被否定**

- “\(\ell(w_I)=N(W)\)” 不能放宽为 “\(I\) 是按包含关系极大的球形子集”：\(\widetilde C_2\) 中有反例（[[affine-c2-negative-control]]）。
- “坏 gate 含更长球形前缀”的加强引理：\(\widetilde C_3\) 中 2 个反例（[[gate-prefix-lemma-refuted]]）。
- “maximizer 必含指定最大边”的归纳语句（[[tail-max-edge-containment-refuted]]）；若干删除捷径（[[hecke-deletion-shortcuts-refuted]]）。
- 第一版尾部证书：审计发现 16,428 个 incidence 中 8,388 个归类不一致，已整体重建（[[tail-guard-index-all-outside-audit]]）。

**当时仍开放**（截至 2026-10-15。猜想证明之后，这些义务不再决定 sandwich 命题的真假，只关系到能否给出一个独立的组合证明。）

- 尾部还有 9,924 个义务：P0 504、P1 6,167、P2 3,190、P3 63。它们卡在几条需要对所有 \(M\) 一致成立的语义引理上（[[tail-proof-drafts]]）。
- 其中 80.5% 落在已发表定理覆盖的图类；真正的缺口是 1,940 个混合行（[[tail-literature-coverage]]）。
- Lean 骨架的 8 个字段只闭合了 1 个（[[lean-tail-certificate-skeleton]]）。

## 这些实验说明什么

sandwich 是最优界的**必要**条件，不是充分条件。扫描不出反例，只说明这条必要条件在相应范围内成立，并不证明 Lusztig 猜想。真正对 \(\deg f\) 本身给出证明的，只有有限型的穷尽计算和 Example 5.3 的证书。截断搜索只算证据，而且只有在截断盒有能力越过猜想界时才有意义。
