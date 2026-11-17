## 问题

能否把尾部证书的证明接口、已有的有限证据与“证书闭合”的条件写成 Lean 内核可检查的形式，从而清楚地标出还缺哪些数学引理？

## 方法

- 工具链 Lean 4.29.0 / Lake 5.0.0，项目本地，不依赖 mathlib（GitHub 安装器不可达，使用机器上已有的工具链）。
- **接口层**：`ConeMachine`、`LocalConeCertificate`，以及 `P1ConnectedDuplicateExclusion`、`P0ResidualMinimalConeSeparation`、`P2AttachmentConeLemma`、`P3TieConeUniqueness` 等语义命题；证明“语义引理 ⇒ 证书字段”的契约定理。
- **具体化**：秩 4 生成元与六边标号、符号标号 \(M, M-k, \infty\)、\(I_2(M)\) / \(A_1\times I_2(M)\) 目标字蓝图；把右下降、无 ascent、外部逃逸等占位命题展开为具体谓词。
- **语义桥的逐级下降**：同 cone 保持右下降集 ← 单字母 cone 成员资格 ← 转移字语言外延相等 ← Myhill–Nerode / DFA 最小化语义 ← 局部转移互模拟 ← 稳定划分 ← 可导出的“块 × 生成元”签名表（秩 4 四列）。
- **有限证据**：27 种 P1 指纹、329 类和、\(I_2(M)\) 286 / \(A_1\times I_2(M)\) 43、P0 的 504 行与 756 case、开放行 P0 504 / P1 6,167 / P2 3,190 / P3 63（合计 9,924）、签名表多 \(M\) 计数，都用 `rfl`（不用 `native_decide`）检查。
- **manifest**：Python 脚本把 Lean 中 `ExportableAllOutsideV2TailCertificate` 的每个字段映射到现有产物与缺口。

## 规模与参数

35 个模块、约 2,900 行 Lean；2026-09-07 11:38–16:16 写成。

## 结果

- 据项目记录，`lake build LeanTailCertificate` 通过；信任边界扫描无 `sorry` / `admit` / `axiom` / `unsafe` / `native_decide`（本次只读复查源文件，结论一致；未重新构建）。
- 最顶层的 `ExportableTailCertificate.lean` 证明：若导出签名表、elementary-inversion 语义与 P1/P2 具体覆盖都成立，则 P0–P3 契约层闭合。
- manifest：8 个字段中只有 `p2Coverage` 闭合；`signatureTable`、`elementaryInversion`、`p1ShapeCoverage`、`p1I2Concrete`、`p1A1xI2Concrete`、`p2D1Concrete`、`p2D2Concrete` 缺失或仅符号化。

## 结论与局限

- 这是 [[lean-tail-skeleton]]：证明接口与有限记账，不是尾部定理的形式化证明。Sage 生成的稳定划分尚未作为 Lean 见证导入，P1/P2 的全参数语义引理尚未构造。
- 有限证据定理只说明“表格数字自洽”，不说明数学引理成立。
- 2026-10-15 的检索发现一个公开数学形式化库已形式化 Coxeter 根系、最长元与单参数 Hecke 代数，可作为将来接入 mathlib 时的底座（见 [[public-math-library-scan]]）。属于 [[tail-obligations]] 的形式化层。

## 复现

```bash
cd project/formalization/lean-tail-certificate
lake build
grep -rnwE "sorry|admit|axiom|unsafe|native_decide" LeanTailCertificate LeanTailCertificate.lean   # 应无输出
cd ../.. && python3 scripts/build_tail_exportable_certificate_manifest_all_outside_v2.py
```

## 出处

- 主项目 `formalization/lean-tail-certificate/README.md`（模块清单与信任边界）、`lean-toolchain`
- 主项目 `reports/large-label-tail-natural-proof-and-lean-roadmap.md`“Lean formalization status”
- 主项目 `reports/large-label-tail-exportable-certificate-manifest-all-outside-v2.md`（字段闭合状态）
- 主项目 `progress.md` 2026-09-06 节（“开始‘正向自然语言证明 + Lean 形式化’攻坚”及其后两条；文件时间为 2026-09-07）
