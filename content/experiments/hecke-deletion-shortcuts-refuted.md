## 问题

在得到 [[example-5-3-finite-state-certificate]] 之前，曾试图用更简单的组合性质证明 Example 5.3 的最优界。这些捷径是否成立？

## 方法

在 Example 5.3 与有限型例子上分别检验四条候选性质。研究仓库只保留了总结性记录，没有对应的脚本或日志。

## 规模与参数

具体规模未保留。

## 结果

四条都不成立：

1. **任意反演集中两两相交墙至多六个。** Example 5.3 中可出现七、八个两两相交墙，但它们未必能按一条 Hecke 删除路径实现。这与 \(N'(W)\ge7\)（[[intersecting-invariant]]）并存而不构成反例：相交集不必对应 [[deletion-sequence]]。
2. **贪心下降路径达到最大 stay 数。** 有限型测试已给出贪心非最优的例子。
3. **六次 stay 必须形成单个 spherical terminal packet。** 已有四次 stay 的非球型局部形状；预算可以跨局部块重排。
4. **只保留 100 状态最小约化字 DFA。** 该商自动机产生伪七次 stay：DFA 语言等价不保留删除历史，Hecke 证书必须用 174 状态的 elementary-inversion 自动机（[[cone-type-automaton]]）。

## 结论与局限

- 反例不能只从“墙很多”或“词很长”出发，必须同时满足约化输入、分支下降与后缀可补全三种约束；这直接导向了积自动机加 max-plus 势函数的证书设计。
- 第 1 条也回答了 Q4 中“七面墙能否由删除序列实现”的问题：由证书，Example 5.3 中没有 7 次项，故不能（概念站审校意见，主项目报告未更新）。
- 第 1–3 条的具体例子没有保存在仓库里，属于只有结论、没有可复核产物的记录。

## 复现

无保存的脚本。第 4 条可从证书设计间接复核：研究仓库 `certificates/README.md` 末段说明了为何不能用 100 状态商自动机。

## 出处

- 研究仓库 `research/sandwich/two-sided-exploration.md` §6.1“已判伪的捷径”
- 研究仓库 `certificates/README.md`“Example 5.3 sandwich inclusion”末段
- 研究仓库 `reports/conjectures-and-next-questions.md` §6 方向 1、§7（七面墙问题的原始提法）
- 概念站项目 `progress.md` 2026-10-15“待主项目跟进”一条
