本页按时间列出研究项目中的全部尝试。时间取自主项目 `progress.md`、研究仓库提交时间、产物文件时间与 shard 日志（CST，UTC+8）。结果一栏的标记：**证明**（confirmed，在所述范围内证明）、**否定**（refuted）、**证据**（evidence）、**部分**（partial）、**进行中**（ongoing）、**已取代**（superseded）、**放弃**（abandoned）。

## 2026-08-30 — 读论文

| 时间 | 尝试 | 结果 | 条目 |
|---|---|---|---|
| 08-30 | 精读 Chen–Hu v9，整理定义、主定理与证明主线（Q1–Q4），区分 \(N'_L(W)\) 与 \(N_L(W)\) | 部分：逐行复核未完成 | [[chen-hu-proof-reconstruction]] |

## 2026-08-31 — 直接计算结构常数

| 时间 | 尝试 | 结果 | 条目 |
|---|---|---|---|
| 08-31 | 独立 Sage 验证器；\(A_2,A_3,B_3\) 穷尽 | 证明：最大次数 3 / 6 / 12 = \(N_L(W)\) | [[hecke-finite-exhaustive]] |
| 08-31 | universal 秩 3、\(L=(1,2,3)\)，\(\ell(x),\ell(y)\le6\) | 证据：盒内无反例 | [[hecke-universal-rank3-truncated]] |
| 08-31 → 09-01 | Example 5.3 截断盒 \(\ell(x)\le6,\ell(y)\le8\) | 已取代：次日改判为不能越过 6 的回归测试 | [[example-5-3-truncated-hecke-box]] |

## 2026-09-01 — sandwich 必要条件、Example 5.3 证书与第一批全长度扫描

| 时间 | 尝试 | 结果 | 条目 |
|---|---|---|---|
| 09-01 | 比较五类历史最优界证明，定位 Example 5.3 的失效点（Q7） | 部分：手写路线只提出未执行 | [[historical-methods-comparison]] |
| 09-01 | 证明“\(N(W)\) 是 bound ⇒ 最大球形 sandwich 可加”（Q8） | 证明 | [[sandwich-necessity-proof]] |
| 09-01 | 仿射 \(\widetilde C_2\)：放宽为“包含极大”是否成立 | 否定 | [[affine-c2-negative-control]] |
| 09-01 | Example 5.3 两个 core 的 \(\ell\le8\) sandwich 盒搜索（21,941 对） | 已取代 | [[example-5-3-sandwich-box-search]] |
| 09-01 | 仓库外 Brink–Howlett 自动机原型（23 根 / 174 状态 / 100 cone 状态） | 已取代：当天迁入仓库 | [[example-5-3-automaton-prototype]] |
| ≤ 09-01 | 相交墙数、贪心路径、单一 packet、100 状态商等删除捷径 | 否定 | [[hecke-deletion-shortcuts-refuted]] |
| 09-01 | Hecke 删除积自动机 + max-plus 势函数证书 | 证明：全部正权下 \(\deg f\le\max\{3a+3b,6b\}\) | [[example-5-3-finite-state-certificate]] |
| 09-01 | sandwich 正则语言包含（126 / 127 积状态） | 证明：全词长可加 | [[example-5-3-sandwich-automaton]] |
| 09-01 | \(A_3\) core 单外点族 86 个 | 证明：0 反例 | [[a3-one-node-family-scan]] |
| 09-01 | \(I_2(m)\) 双翼族，\(6\le m\le12\) | 证明：0 反例 | [[i2-double-wing-family-scan]] |
| 09-01 | sandwich ⇔ cone-type 等式 ⇔ gate 唯一性 | 证明 | [[sandwich-cone-type-equivalence]] |
| 09-01 | 秩 4 cone-gate 穷尽：标号 \(\le6\) 与新增 7 边，共 5,726 类 | 证明：0 反例 | [[rank4-gate-scan-through-label-7]] |
| 09-01 | “坏 gate 含更长球形前缀”加强引理（250 类） | 否定：\(\widetilde C_3\) 中 2 个反例 | [[gate-prefix-lemma-refuted]] |
| 09-01 | 秩 5 双单翼 29 个 + 分叉 interface 367 个（去掉 12 个重叠后共 384 类） | 证明：0 反例 | [[rank5-directed-scans]] |

## 2026-09-04 至 09-05 — 复核与迁移

| 时间 | 尝试 | 结果 | 条目 |
|---|---|---|---|
| 09-04 → 09-05 | 原环境复核；新环境源码构建 Sage 10.9 并全量复核 | 证明：证书与 19 项测试复现 | [[reverification-and-migration]] |

## 日期未记录（早于 2026-09-06）

| 时间 | 尝试 | 结果 | 条目 |
|---|---|---|---|
| ≤ 09-06 | 历史计算节点上标号 \(\{2,3,4,8,\infty\}\) 小切片（605 类） | 已取代：本机无产物 | [[rank4-label8-slice]] |

## 2026-09-06 — 秩 4 前沿推进与尾部约简

| 时间 | 尝试 | 结果 | 条目 |
|---|---|---|---|
| 01:09–02:34 | 完整 8–15 层（487,214 类） | 证明：0 反例 | [[rank4-frontier-labels-8-15]] |
| 01:13–01:14 | 9 边层首跑误为“同时含 8 和 9”子层（5,480 类） | 已取代：修正后重跑 | [[rank4-label9-require8-misscan]] |
| 02:46 / 06:03 | 接口模板分类（192,241 个，临界 \(M=16\)；快速版 / Sage 慢速版输出时间） | 已取代 | [[tail-template-classification-m16]] |
| 02:55–05:10 | 标号 16 临界层原始边空间扫描（229,900 类） | 证明：0 反例 | [[rank4-frontier-label-16-raw]] |
| 05:21 → 09-07 22:03 | 标号 17–23 摘要式扫描（5,548,018 类） | 证明：0 反例，前沿 \(\ge24\) | [[rank4-frontier-labels-17-23-summary]] |
| 07:03 | 17 层显示 392 个不含 required 边的 maximizer | 否定：“必含最大边”归纳语句 | [[tail-max-edge-containment-refuted]] |
| 09:41 | \(M\ge17\) maximizer 形状约简为三族 | 证明 | [[tail-maximizer-reduction]] |
| 10:32–13:51 | 三族 24 个代表矩阵、cone 代表字、\(M=20\) 挂接抽样 | 证据：状态数对 \(M\) 线性 | [[tail-family-smoke-and-sampling]] |
| 18:06 → 09-07 00:31 | 19–21 层保留样例 48 个的分类 | 证据：全为 \(A_1\times I_2(M-1)\) 并列 | [[tail-structural-example-classification]] |
| 18:48 → 09-07 03:09 | 符号证书第一版（单外点 guard，12,155 模板 / 16,428 incidence） | 已取代 | [[tail-symbolic-certificate-v1]] |
| 18:48 → 09-07 13:17 | 自然语言证明草案与引理分解（含三路子代理超时） | 进行中 | [[tail-proof-drafts]] |

## 2026-09-07 — 证书重建、P0–P3 与形式化

当日还做了 [[agent-assistance-attempt|Agent 辅助尾部证明的接入尝试]]：6 次冒烟调用未成功，已放弃该尝试并返回原研究主线。

| 时间 | 尝试 | 结果 | 条目 |
|---|---|---|---|
| 03:17 | 全外点审计第一版 guard 索引 | 否定：8,388 / 16,428 归类错误 | [[tail-guard-index-all-outside-audit]] |
| 03:19–03:54 | all-outside v2 重建；D0、D3 / D5 索引与长度子引理重验 | 部分 | [[tail-symbolic-certificate-v2]] |
| 03:50–03:51 | 3,857 个等界行精细分类 → 3,353 严格 + 504 真等长 | 部分 | [[tail-equal-bound-refinement]] |
| 03:53–04:21 | P0：504 行配对见证、右下降分离、756 case 检验 | 部分：cone 语言分离未闭合 | [[tail-p0-residual-equal-i2m]] |
| 03:39 → 14:00 | P2：D1 1,568 / D2 1,622 拆分 | 部分：语义引理未证 | [[tail-p2-attachment-split]] |
| 04:28–07:56 | P1：覆盖索引与 18,045 case 有限 \(M\) 检验 | 证据 | [[tail-p1-strict-gap-smoke]] |
| 04:53–04:56 | 开放义务优先级索引：P0 504 / P1 6,167 / P2 3,190 / P3 63 | 进行中：9,924 行开放 | [[tail-open-obligation-priority-index]] |
| 05:15–09:29 | P1 代表字、线性增长、蓝图与 329 类接口商 | 证据 | [[tail-p1-structure-audits]] |
| 05:35–05:37 | P1 保目标原始模式商（6,103 个） | 放弃：几乎不压缩 | [[tail-p1-pattern-quotient]] |
| 11:38–16:16 | Lean 4 尾部证书骨架（35 模块） | 进行中：manifest 1 / 8 字段闭合 | [[lean-tail-certificate-skeleton]] |
| 12:29–14:09 | P1 转移指纹（27 种）与 \(M=17,25,40\) 稳定性 | 证据 | [[tail-p1-transition-fingerprints]] |
| 15:39–16:12 | 秩 4 cone 签名表导出与多 \(M\) 仿射规律 | 证据 | [[tail-signature-table-exports]] |
| 22:03 | 标号 23 层完成（见 2026-09-06 行） | — | [[rank4-frontier-labels-17-23-summary]] |

## 2026-10-15 — 文献重读与核对

| 时间 | 尝试 | 结果 | 条目 |
|---|---|---|---|
| 10-15 | 重读 Xi / Zhou / Shi–Yang / Li–Shi；文献对义务与扫描的覆盖统计 | 部分：80.5% 开放行被图类覆盖，剩 1,940 混合行 | [[tail-literature-coverage]] |
| 10-15 | 主文献 v9 → v10 对比、正式发表版核对 | 证明：编号不变 | [[chen-hu-v10-comparison]] |
| 10-15 | 公开数学形式化库关联检索 | 部分：无相关结果，Lean 库可复用 | [[public-math-library-scan]] |

## 2026-11-17 — P1–P15 的陈述检验

| 时间 | 尝试 | 结果 | 条目 |
|---|---|---|---|
| 11-17 | 在小群上直接计算，检验 Lean 里写下的 P1–P15 与辅助命题 \(\tilde P\) | 证据：P1–P15 都成立，写错的变体都不成立；\(\tilde P\) 在不等参数时有反例 | [[p1-p15-small-groups]] |
| 11-17 | 检验最优界之后提出的推广与猜想：局部最优界、极值三元组的形状、首项系数、\(\tilde P_=\) | 证据：局部最优界与极值三元组没有反例；\(\tilde A_2\) 的首项系数可以是 2；\(\tilde P_=\) 在 \(B_3\) 的一组权上有反例（未手算复核；11-19 由独立程序复现，随后其中一个在 Lean 里认证） | [[extensions-numerics]] |

## 当前状态

**已证明（含计算机辅助）**

- [[sandwich-necessary]]：Lusztig 最优界推出达到 \(N(W)\) 的最大球形 sandwich 长度可加；以及它的 cone-type / gate 唯一性等价表述 [[sandwich-cone-type]]。
- [[example-5-3-certificate]]：Chen–Hu Example 5.3 对全部正权满足 \(\deg f_{x,y,z}\le N_L(W)=\max\{3a+3b,6b\}\)，因此不是 Conjecture 13.4 的反例；其两个最大 core 的 sandwich 对全部词长成立。
- 秩 4 有限标号前沿（[[rank4-frontier]]）：有限标号 \(\le23\)（允许 \(\infty\)）的 6,270,858 个连通秩 4 类全部满足 gate 唯一性；秩 4 反例若存在，最大有限标号至少 24。研究仓库报告只写到 22。另有 93 个定向族（系统，core）判定（92 个不同系统）与 384 个秩 5 类全长度通过。
- 大标号尾部的形状约简：\(M\ge17\) 时 maximizer 只能是 \(I_2(M)\)、\(A_1\times I_2(M)\) 或 \(I_2(M)\) 与 \(A_1\times I_2(M-1)\) 并列。

**否定与放弃**

- “包含极大”不能替代“达到 \(N(W)\)”（\(\widetilde C_2\)）；“坏 gate 含更长球形前缀”为假（\(\widetilde C_3\)）；“maximizer 必含指定最大边”为假（并列族）；四条 Hecke 删除捷径不成立；第一版尾部证书因单外点 guard 错误整体作废；保目标模式商已放弃。

**截至 2026-10-15 仍开放**

- 一般 Lusztig Conjecture 13.4 与一般最大球形 sandwich 命题。2026-11 已解决：Tang 的预印本证明了猜想，本站的 Lean 形式化验证了它，sandwich 命题随之成立（[[sandwich-open-question]]）。
- 秩 4 大标号尾部（[[tail-obligations]]）：9,924 个开放行。关键语义桥是 P1 的“坏重复代表 ⇒ 长度 \(\ge\ell(w_I)\) 的外部竞争者”与 27 种转移指纹对全部 \(M\) 的稳定性，P0 / P3 的“同 cone 保持右下降集”，以及 P2 的 D1 / D2 挂接引理。其中 7,984 行落在已有文献覆盖的图类中，真正的缺口是 1,940 个混合行。
- Lean 骨架（[[lean-tail-skeleton]]）只有接口与有限记账，manifest 8 个字段闭合 1 个。
- 秩 5 中两个外点都具非平凡多边 interface、或以 \(B_3/H_3/I_2(m)\) 为最大 core 的方向，以及秩 \(\ge5\) 的系统扫描，都尚未开始。
