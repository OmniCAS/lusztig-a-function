## 问题

按全外点语义重建尾部符号证书后，哪些义务可以由组合或索引规则直接闭合？哪些必须依赖 cone 语言引理？

## 方法

重跑 v1 的流水线结构，但以全外点 incidence 层为唯一输入：

- 重建 transition guard 索引、证书骨架、子句 schema、incidence 抽取与状态报告；
- 重新验证可组合闭合的子引理：D0 交换吸收（外点到目标全是 2 边）、D5 目标索引分解、D3 目标索引分离、gap 层的纯长度子引理；
- 总校验器 `verify_tail_symbolic_certificate_artifacts.py` 对全部产物做一致性检查。

## 规模与参数

12,155 个规范模板、16,428 个 incidence、16 行 guard（与 v1 相同的输入空间）；2026-09-07 03:19–03:54。

## 结果

修正后的依赖计数：D0 交换 2、D1 有界非交换 1,568、D2 无限挂接 1,622、D3 并列 63、D4 等界非并列 3,857、D4 近尾 gap 2,732、D5 多 \(M\) 6,584。

已闭合或重验：

- D0：2/2 闭合；
- D5：目标索引分解闭合 6,483/6,584，101 个残余全为 \(A_1\times I_2(M)\) 对外部 \(I_2(M)\) 的严格 gap，转入 gap 层；
- D3：63/63 目标索引行被分离（`complete_D3_cone_uniqueness_closed = false`）；
- gap 层 6,690 行：严格长度差 2,833（D4 近尾 2,732 + G5 残余 101），纯长度子引理 2,833/2,833 成立；D4 等界 3,857 仍开放。

## 结论与局限

- 状态报告明确：v1 的部分闭合不能直接沿用，必须在 v2 incidence 层上重验。完整证书 `complete_certificate = false`。
- 等界 3,857 行随后被精细分类，见 [[tail-equal-bound-refinement]]；开放义务最终汇总为 P0–P3，见 [[tail-open-obligation-priority-index]]。属于 [[tail-obligations]]。
- 所有闭合都是组合 / 记账层面的；没有任何一条 cone 语言的重复排除被证明。

## 复现

```bash
cd project
python3 scripts/verify_tail_symbolic_certificate_artifacts.py     # 总校验器（含 py_compile 与计数断言）
```

## 出处

- 主项目 `reports/large-label-tail-symbolic-certificate-status-all-outside-v2.md`（依赖计数与重验状态）
- 主项目 `reports/large-label-tail-transition-guard-index-all-outside-v2.md`、`-g5-target-indexed-decomposition-all-outside-v2.md`、`-d0-commuting-absorption-all-outside-v2.md`、`-d3-tie-separation-all-outside-v2.md`、`-gap-obligations-all-outside-v2.md`
- 主项目 `progress.md` 2026-09-06 节（“写入并运行 all-outside v2 proof-side 链路”及其后四条）
