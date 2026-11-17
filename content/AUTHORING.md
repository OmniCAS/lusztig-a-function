# 概念正文写作规范

本站解释 Lusztig a-函数有界性问题（Chen–Hu arXiv:2503.06432v10 与 Lusztig Conjecture 13.4）所需的全部概念。读者是研究生入门水平：会群论与线性代数，但不熟悉 Coxeter 群、Hecke 代数与 KL 理论。

## 文件

- 每个概念一个文件：`content/concepts/<id>.md`，`<id>` 与 `content/registry.yaml` 中一致。
- 不写 front matter，不写 H1。标题、层级、类型、状态、依赖、出处摘要都在 `registry.yaml` 里，由网站自动展示。
- 不要修改 `registry.yaml`。如果发现摘要、依赖或出处有错，写进最终回复，由协调者统一修改。
- 概念页末尾的“Lean 里怎么表达”一节不写在正文里：它列在 `content/lean-concepts.yaml`（要展示的 Lean 声明与 Mathlib 定义，加一段说明），英文说明在 `content/en/lean-concepts.yaml`，由 `node scripts/check_formalization.mjs` 检查。

## 结构

按顺序使用这些 H2（`## `）小节：

1. 第一节必须是 `## 定义`（definition）、`## 陈述`（theorem / lemma / conjecture / result）或 `## 内容`（background / method / example / idea）之一。给出精确定义或精确陈述，量词和假设写全。
2. `## 直观理解`：用一两段话讲清楚为什么要这样定义、它在“看”什么。
3. `## 例子`：至少一个具体的小例子（秩 1、秩 2、A₂、I₂(m)、无限二面体等），能手算的就算出来。结果类、方法类概念可以改为 `## 证据与范围`。
4. `## 在本问题中的作用`（必需）：说明它在通往 Lusztig 有界性问题的链条中被谁使用、解决了什么障碍。
5. 可选 `## 常见误区`：容易混淆之处（例如 \(N'_L(W)\) 与 \(N_L(W)\)、两两相交与有公共交点、必要条件与充分条件）。
6. `## 出处`（必需）：列表，写出具体位置（书的章节号、论文的定理编号、项目报告文件名）。

## 公式

- 行内公式用 `\( ... \)`，独立公式用 `\[ ... \]`。不要用 `$`。
- 只用 KaTeX 支持的命令：`\mathfrak`、`\mathcal`、`\operatorname`、`\langle\rangle`、`\le`、`\sqcup` 等都可以。不要用自定义宏。
- 公式里的中文用 `\text{...}`。

## 概念互链

- 用 `[[id]]` 链接另一个概念，网站显示其中文标题；用 `[[id|显示文字]]` 自定义文字。
- 只能链接 `registry.yaml` 中存在的 id。
- 第一次提到另一个概念时链接一次即可，不要满篇链接。

## 篇幅与语气

- 一般概念 300–800 字（不含公式）；核心概念（Hecke 代数、删除展开、相交集、Theorem 1.4、sandwich 等）可到 1500 字。
- 中文为主，术语首次出现时附英文。写给要真正读懂论文的人：精确、具体、少形容词。

## 准确性

- 经典定义与定理按标准教材（Humphreys 1990、Björner–Brenti 2005、Lusztig 2003）写，记号与 Chen–Hu v10 保持一致；约定不同时要说明。
- Chen–Hu 的编号按 v10（见 `../../reference/chen-hu-v10-numbering.txt`），源码在 `research/reference/source-v10/VERYNEW_Boundness_of_a_function.tex`。
- 严格区分：经典结果、论文证明、其他文献证明、开放猜想、LeanProver 证书、LeanProver 计算证据、未验证想法。
- 不要编造数字、编号或文献位置。项目数据只能取自项目文件，并写明文件名。拿不准的地方宁可不写或写明“未核实”。

## 自检

在 `site/` 目录运行：

```bash
node scripts/check-content.mjs --only=<id1>,<id2>,...
```

它检查小节结构、公式能否被 KaTeX 渲染、`[[id]]` 链接是否存在。必须 0 error。
