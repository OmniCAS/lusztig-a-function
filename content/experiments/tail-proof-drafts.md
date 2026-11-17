## 问题

有限层扫描与有限 \(M\) 检验之外，能否写出对全部 \(M\ge17\) 一致的自然语言证明，说明尾部三族（[[tail-maximizer-reduction]]）的每个 maximizer \(I\) 都有唯一的右下降集为 \(I\) 的最短 cone 代表（[[sandwich-cone-type]]）？

## 方法

一系列草案与规格文档，逐步收窄缺口：

1. **参数证明草稿**（09-06）：最长字范式、线性状态增长，提出“attachment 不变性引理”。
2. **义务清单与引理分解**（09-06）：五段——cone-gate 等价与坏 gate 范式、maximizer 分类、最长字代表形状、attachment 不变性、符号证书充分性；分解由一个只读子任务产出后写入。
3. **证书输入 / 校验器输入规格**（09-06、09-07）：规定符号证书与下一层校验器的数据契约。
4. **自然证明与 Lean 路线图**（09-07）：按 P0–P3 写出各引理的攻击路线与 Lean 接口。
5. **P0/P3 分离策略**与 **P1 严格 gap 策略**（09-07）。
6. **“同 cone 保持右下降集”证明目标**（09-07）。

另外曾并行派出三个子代理分别攻 P1、P0+P3、P2 的自然语言证明策略，全部在 600 秒超时且无输出，未作为证明输入。

## 规模与参数

十份文档；对应的开放义务规模见 [[tail-open-obligation-priority-index]]（9,924 行）。

## 结果

缺口被压缩为几座明确的语义桥：

- **P1**：“坏重复代表 ⇒ 存在外部球形竞争者 \(J\)，\(\ell(w_J)\ge\ell(w_I)\)”，与严格 gap 矛盾；外加 329 类 / 27 种转移指纹对全部 \(M\) 的稳定性与正确性。文档明确把前者标为 P1 的主要数学缺口。
- **P0 / P3**：“同 cone 语言 ⇒ 同右下降集”。给出的论证：生成元 \(g\in\mathcal T(w)\iff\ell(wg)=\ell(w)+1\iff g\notin D_R(w)\)，所以 cone 相同则单字母成员资格相同，右下降集相同；需要对具体 Brink–Howlett 机器形式化，并核实 Sage 的计算划分确为 cone 语言等价。
- **P2**：D1 的“同目标重复 ⇒ 有界球形竞争者”与 D2 的无限边根链逃逸。

## 结论与局限

- 没有完成的证明，所有文档都带“not a completed proof”声明。几条必须避免的错误表述被固定下来：不能声称 maximizer 必含最大边；有限层与有限 \(M\) 检验不能当作尾部定理；严格长度差本身不推出 cone 重复排除；并列的两个 maximizer 要分别陈述唯一性。
- 若“同 cone 保持右下降集”在 Sage 实现层面失败（计算划分比 cone 语言等价更粗），文档给出了反向搜索方案；有限检验至今未发现此类失败。
- 与形式化工作 [[lean-tail-certificate-skeleton]] 同步推进。属于 [[tail-obligations]] 与 [[large-label-tail]]。

## 复现

无可执行内容。

## 出处

- 主项目 `reports/large-label-tail-parameter-proof-draft.md`、`-proof-obligations.md`、`-lemma-decomposition.md`
- 主项目 `reports/large-label-tail-symbolic-certificate-input-spec.md`、`-next-verifier-input-spec.md`
- 主项目 `reports/large-label-tail-natural-proof-and-lean-roadmap.md`
- 主项目 `reports/large-label-tail-p0-p3-cone-separation-proof-strategy.md`、`-p1-connected-strict-gap-proof-strategy.md`（Lemma 6 与 “Bottom line”）
- 主项目 `reports/large-label-tail-p1-transition-fingerprint-case-proof.md`、`-same-cone-preserves-right-descents-proof-target.md`
- 主项目 `progress.md` 2026-09-06 节（子任务 `deleg_d5635a44` 完成；“子 agent 三路自然语言 proof strategy fan-out … 全部在 600s 超时”）
