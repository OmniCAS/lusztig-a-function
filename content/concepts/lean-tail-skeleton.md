## 内容

主项目目录 `formalization/lean-tail-certificate/` 是一个 Lean 4 工程（工具链 `leanprover/lean4:v4.29.0`，用 Lake 构建，不依赖 mathlib）。`LeanTailCertificate/` 下有 35 个文件，外加一个汇总导入文件。按项目记录，`lake build` 能通过；代码中没有 `sorry`、`admit`、`axiom`、`unsafe`、`native_decide`（本页撰写时用文本搜索复核过）。

**它只写出了尾部证书的接口与契约，没有证明尾部定理。** 内容分四类。

1. **接口**：抽象的 `ConeMachine`（状态、部分转移、右下降、同 cone 关系）、`LocalConeCertificate`；秩 4 生成元、六条边的标号记录、符号标号（\(M\)、\(M-k\)、\(\infty\)）；目标最长字蓝图（\(I_2(M)\) 交错字、\(A_1\times I_2(M)\) 乘积字）；以及 [[tail-obligations]] 四类开放义务对应的语义命题 `P0ResidualMinimalConeSeparation`、`P1ConnectedDuplicateExclusion`、`P2AttachmentConeLemma`、`P3TieConeUniqueness`。
2. **契约 / 桥接定理**：形如“若这些语义引理成立，则记账闭合”。例如：若“\(s\) 是右下降当且仅当单字母 \(s\) 不在 cone 中”，则同 cone 的状态有相同的右下降集；DFA 最小化的稳定划分推出转移互模拟，进而推出续接语言相同；目标层右下降分离推出 P0、P3 的行分离；一个“可导出证书”接口推出 P0–P3 的契约层全部闭合。
3. **有限证据**：把 Sage 输出的数字写进 Lean，用 `rfl`（内核归约）检查。例如 P1 的 27 种转移指纹覆盖 329 个接口类；开放行数 \(504+6167+3190+63=9924\)；\(M=17,25,40\) 时签名表的状态数符合 \(4M+117\) 等仿射公式。
4. **第一个符号化脚手架**：带参数的交错字族，证明了它们的计数与长度递推。

举例，P0/P3 的抽象桥接定理（摘自主项目报告 `large-label-tail-p0-p3-cone-separation-proof-strategy.md`）：

```lean
def SameConePreservesRightDescent (M : ConeMachine) : Prop :=
  ∀ {s t : M.State}, M.sameCone s t → ∀ g : Generator,
    (M.rightDescent s g ↔ M.rightDescent t g)

theorem target_descent_separated_pair_not_same_cone
    {M : ConeMachine}
    (hCone : SameConePreservesRightDescent M)
    (pair : TargetDescentSeparatedPair M) :
    ¬ M.sameCone pair.leftState pair.rightState
```

定理把 `SameConePreservesRightDescent` 当作**假设**。对具体的 cone 自动机证明这个假设，正是尚未完成的工作。

## 直观理解

这是“先写契约”的做法：先用类型精确规定每一块要证明什么，并证明各块拼起来确实推出最终结论。这样记账出错（漏行、重复计数、把索引分离当成 cone 分离）会被编译器拦住。代价是，真正的数学内容此时仍以假设或结构字段的形式出现。

## 证据与范围

- **已做到**：接口编译通过，没有信任漏洞；记账与有限数据在内核中检查过。
- **没做到**：没有把 Sage 生成的稳定划分作为 Lean 见证导入；P1、P2 的“对所有 \(M\)”语义引理没有证明；cone 语言的语义没有从 Coxeter 群理论推出（工程不用 mathlib，没有接上 mathlib 的 Coxeter 系统）。
- 可导出证书清单（manifest）共 8 个字段，只有 `p2Coverage`（纯记账）闭合；`signatureTable`、`elementaryInversion`、`p1ShapeCoverage`、`p1I2Concrete`、`p1A1xI2Concrete`、`p2D1Concrete`、`p2D2Concrete` 都缺失或只有有限样例。
- 状态：LeanProver 工程产物，**没有完整证明**。

## 在本问题中的作用

它是让尾部证书最终可被机器检查的基础设施，目标是缩小对 Python 和 Sage 检查器的信任。它也把 [[tail-obligations]] 中每一类义务的精确陈述固定下来，防止“有限 \(M\) 证据”被误报为定理。

## 常见误区

- “编译通过、没有 sorry”不等于“证明了尾部”：其中的定理要么以语义引理为前提，要么只是关于有限数据的。
- 用 `rfl` 检查的有限证据只说明“抄进 Lean 的数字自洽”，不说明 Sage 算得对。
- 不要把 Lean 骨架的状态写成“形式化证明进行中、只差少量细节”。核心语义引理一条都没有证明。

## 出处

- 主项目 `formalization/lean-tail-certificate/README.md` 与 `LeanTailCertificate/*.lean`
- 主项目报告 `reports/large-label-tail-natural-proof-and-lean-roadmap.md`
- 主项目报告 `reports/large-label-tail-exportable-certificate-manifest-all-outside-v2.md`
- 主项目报告 `reports/large-label-tail-p0-p3-cone-separation-proof-strategy.md`
- 主项目 `progress.md` 2026-09-06（Lean 相关各条）
