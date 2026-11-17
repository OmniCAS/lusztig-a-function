## 问题

已提交的证书、语言包含判定与回归测试，能否在另一台机器、另一套环境中独立复现？大规模扫描所需的 Sage 环境能否在新服务器上建起来？

## 方法

- **2026-09-04，研究环境**：复查仓库状态（`main` 与 `origin/main` 同为 `f71e720`），运行证书哈希校验、独立 checker、语言包含重生成、19 项 Sage 测试与网站检查 / 构建。
- **2026-09-05，另一研究环境**（374 CPU、约 1.5 TiB 内存）：初始化工作区；传入 Sage 10.9 与 Python 3.12.11 源码包（外网直连超时），用幂等安装脚本源码构建；修复两处构建问题（setuptools 需 `SETUPTOOLS_USE_DISTUTILS=local`；`rpds_py-0.30.0` 外网下载缺口改为预置依赖包）；迁入项目后全量复核；对构建日志做敏感信息脱敏。

## 规模与参数

2 个证书、19 项测试（5 个测试文件）、网站内容检查（9 个 QA、7 篇论文、883 处公式）。

## 结果

- 两次复核都通过：证书 SHA-256 OK；checker 确认 23 roots、174 states、408 transitions、30,276 pair nodes、112,744 pair edges，第七次删除不可达；语言包含重生成无 diff（126 / 127 积状态，`proved_for_all_lengths`）；19 项测试通过。
- Sage 构建成功于 `core/sage-10.9`，稳定端点 `sage` 指向它；冒烟 `CoxeterGroup(['A',2])` 阶 6。此后全部大规模扫描都在这台机器上完成。
- 环境配置和初始化步骤已保存至内部归档。
- 2026-10-15 编写本清单时再次只读运行 checker 与哈希校验，结果一致。

## 结论与局限

- 证明 [[example-5-3-certificate]] 与 [[sandwich-language-certificate]] 的产物可以跨机器复现；[[exact-verifier]] 的测试在新环境中通过。
- 本条目是环境与复现记录，不产生新的数学结论。
- 远端 Gitea 在非交互环境缺少凭据，09-04 的同步状态以本地缓存的 `origin/main` 为准。

## 复现

```bash
cd research
(cd certificates && sha256sum -c SHA256SUMS)
python3 sagecode/check_finite_state_certificate.py
python3 sagecode/sandwich_automaton_certificate.py && git diff --stat certificates/
sage -python -m unittest discover -s tests -v
```

## 出处

- 主项目 `progress.md` 2026-09-04
- 环境项目的进展记录及迁移报告（内部归档，部署标识不公开）
- 环境项目 `playground/verification-20260905-120801.log`、`playground/setup-sage-lusztig-20260905-113046.log`、`scripts/setup_sage_lusztig_env.sh`
- 环境初始化指南（内部归档）
