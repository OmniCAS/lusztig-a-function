# Lusztig a-函数有界性 · 概念、证明与形式化

可选留言接入与部署配置见 [ChatComment 留言说明](docs/comments.md)。

一个中英双语的研究网站，围绕 Chen–Hu 定理：有限秩 Coxeter 群的 Lusztig a-函数有界（arXiv:2503.06432，Invent. Math. 2026）。它把三样东西放在一起：概念与结论（108 个概念、249 条依赖）、论文本身（页内阅读、逐页对照）、以及 Lean 4 形式化（`lean/`，五组 comparator 配置共认证 57 条命题）：Chen–Hu 的定理，以及沿用 Tang 的预印本对 Lusztig 最优界猜想（Conjecture 13.4）的证明。另有 9 个 Hecke 代数案例和 47 项计算实验与证明尝试。

纯静态站点：Vite 5 + 原生 JavaScript，KaTeX 排版公式，Cytoscape 画依赖图，pdf.js 读原文。构建结果可以放在任何静态文件服务上。

## 内容的来历

- 概念、导读、案例与实验整理自 LeanProver 对这个问题的研究。站内标为“LeanProver 证明/证书”“LeanProver 计算证据”的结论（sandwich 必要条件、Example 5.3 的有限状态证书、秩 4 扫描、大标号尾部等）是 LeanProver 的结果，不是文献结论；其余标注文献出处。
- `lean/` 是 Chen–Hu 论文的 Lean 4 形式化，以及 Lusztig 最优界猜想的 Lean 证明：沿用 Tang 的预印本（hexagon:2611.00210，未经同行评审），其中通向 Proposition 5.5 的一段论证换成了直接的归纳，由 comparator 认证；以及按 Lusztig 的书做的 bar 对合、Kazhdan–Lusztig 基与 Lemma 13.5，由此得到 a(z) ≤ N_L(W)。
- 10 份论文 PDF 在仓库里（`public/papers/`，共约 7.7 MB，见“论文 PDF”）。

## 运行

需要 Node 22 以上（推荐 24）。

```bash
npm ci
npm run dev                             # http://localhost:10365
npm run check                           # 内容检查（含英文版）+ 测试
npm run build                           # 先 check 与 check:formalization，再构建到 dist/
npm run dev:plain / build:plain         # 不带“形式化”一栏
```

Lean 部分（`lean/`，需要 [elan](https://github.com/leanprover/elan)）：

```bash
cd lean
lake exe cache get && lake build
python3 scripts/export_formalization.py      # 改了 docs/formalization.yaml 或 Lean 源码后，重新导出网站读取的 JSON
scripts/comparator/run-all.sh                # comparator 验收（见 lean/README.md）
```

## 页面

顶栏六个入口，“导读”“概念”“计算”带下拉菜单；右侧是搜索、中/EN 切换和明暗主题。所有路由都是 hash 路由。

| 入口 | 路由 | 内容 |
|---|---|---|
| 总览 | `#/` | 定理与 Lean 统计、阅读路线、核心结论、L0–L7 模块脉络与各层概念 |
| 导读 › 论文导读 | `#/paper-guide` | Chen–Hu 证明了什么、证明的六步结构 |
| 导读 › 问题导读 | `#/problem` | Lusztig 最优界猜想的完整陈述与逐个符号解释 |
| 概念 › 概念检索 | `#/list` | 按层级、类型、状态筛选，支持关键词（`#/list?q=…`）；匹配的 Lean 条目列在概念之后 |
| 概念 › 结论总表 | `#/results` | 定理、引理、猜想、例子与研究结论，按可信状态分组 |
| 概念 › 依赖图 | `#/graph` | 见下 |
| 计算 › 案例 | `#/cases`、`#/case/<id>` | 低秩与仿射 Hecke 代数的结构常数、KL 多项式、a-函数、胞腔等数据 |
| 计算 › 实验 | `#/experiments`、`#/exp/<id>` | 计算实验与证明尝试，按结果分类，含时间线 |
| 形式化 | `#/lean/...` | 见“Lean 形式化” |
| 文献 | `#/papers`、`#/paper/<id>` | 见下 |

概念详情在 `#/c/<id>`。

**依赖图**（`#/graph`）：搜索框标出匹配的概念，回车聚焦；“全图／前置依赖／前置与下游”切换范围；按层级和“◆ Lean”（有相关 Lean 条目的概念）筛选；“依赖路径”列出两个概念之间所有依赖路径上的概念（`?from=<id>&to=<id>`，信息栏里有“到主定理的路径”）；缩放按钮；悬停看直接依赖，点击看全部上下游（上游橙色、下游青色）；有相关 Lean 条目的概念底色稍暖。信息栏列出直接前置与直接下游（可点）、Lean 条目和论文出处页。大图打开时按可读的比例居中在主定理上，“适应窗口”看全部。参数：`focus`、`mode`、`dir=LR`、`layers=L1,L5`、`lean=1`、`from`、`to`。

**论文阅读**（`#/paper/<id>?p=<页>`）：本站存有 PDF 的论文在连续阅读器里打开（`src/paper-reader.js`，pdf.js 按需绘制每一页，可选中文字），页码随滚动写进地址；右栏“第 N 页上”列出引用这一页的概念和位于这一页的 Lean 条目。概念页旁的原文窗格用同一个阅读器。“浏览器阅读器”按钮用浏览器自带的 PDF 阅读器打开（全文搜索、缩略图）。Chen–Hu 的右栏另有“Lean 形式化”页签（`?side=lean`）。

## 中英文

首次访问默认英文；显式 `?lang=zh` 与浏览器中保存的主动语言选择优先于默认值。页脚 Repository 链接指向本项目仓库（当前需要访问权限）。官网为 <https://lusztig-a.lookeng.cn/>。

界面文字写成成对的 `tr("中文", "English")`（`src/i18n.js`）；语言记在浏览器里，地址加 `?lang=en` 或 `?lang=zh` 也可以指定。内容的中文是原文，英文版放在 `content/en/`，缺的部分显示中文并标明“尚未翻译”：

| 英文版 | 内容 |
|---|---|
| `content/en/registry.yaml` | 层级、类型、状态、核心结论的名称，108 个概念的摘要（概念的英文名就是 `content/registry.yaml` 的 `en` 字段） |
| `content/en/concepts/<id>.md` | 概念正文 |
| `content/en/overview/paper.md`、`problem.md` | 两篇导读 |
| `content/en/formalization.yaml` | Lean 条目清单的标题、摘要、证明说明与论文条目（格式见 `formalization/english.js`）；清单本身属于 `lean/`，是中文 |
| `content/en/papers.yaml` | 文献的出版说明 |

`node scripts/check_english.mjs`（`npm run check` 的一部分）核对英文版里的 id、链接和公式，并统计覆盖率。

## Lean 形式化

`lean/` 是一个 Lean 4 工程（Lake 包，Lean 与 Mathlib `v4.35.0`），形式化 Chen–Hu 论文：主定理 Theorem 1.3 与论文的大部分编号条目，主要命题按论文的写法由 comparator 检查。工程本身的说明、验收方法和覆盖情况见 `lean/README.md`、`lean/STATUS.md`。

- **数据：** `lean/docs/formalization.yaml` 是手写的条目清单（论文编号、Lean 声明、状态、证明要点、相关概念 id、论文全部编号条目的清单）。`cd lean && python3 scripts/export_formalization.py` 从 Lean 源码里取出陈述和行号，写成 `lean/docs/formalization.json`，网站直接读取它。JSON 里记着导出时的提交（`source.commit`），GitHub 链接指向那个提交，所以改完 Lean 文件先提交，再导出，再提交 JSON。
- **页面（顶栏“形式化”，`formalization/views.js`，第一次打开时才加载；英文版见“中英文”）：**
  - `#/lean` 总览：定理的陈述、证明路线（一棵条目树）、按节的覆盖情况、comparator 认证的命题、按论文章节分组的条目；
  - `#/lean/graph` 条目依赖图：可聚焦到一个条目（它依赖的条目／依赖与下游／全图），点节点高亮上下游并显示摘要；
  - `#/lean/items`、`#/lean/item/<id>`：条目列表（可搜索、按状态筛选）与详情（Lean 陈述、证明怎么展开、在论文里的位置、相关概念、依赖）；
  - `#/lean/files`、`#/lean/src/<文件>?L=<行>`：Lean 文件与站内源码查看（登记过的声明带 ◆ 标记）。
- **和站内其他部分的连接：**
  - 论文对照就是 Chen–Hu 阅读页右栏的“Lean 形式化”页签（`#/paper/chen-hu-v10?side=lean`）：论文的编号条目逐条列出状态，可按状态筛选，点编号在左边翻到那一页（页码取自 `content/paper-index.json`；小节取所在节的页，附录里的公式取附录的首页），点条目进入 `#/lean/item/<id>`。`&at=<序号>` 高亮一条，`&sec=<节>` 翻到一节；旧地址 `#/lean/paper` 转到这里；
  - 概念页侧栏的“Lean 形式化”面板、首页的入口卡片、论文导读侧栏的入口；
  - 顶栏搜索：概念检索页在概念之后列出匹配的 Lean 条目；
  - 条目里的 `[[概念 id]]` 链接到 `#/c/<id>`。
- **构建：** `vite.config.js` 在生成 `index.html` 时嵌入一份小索引（`formalization/model.js` 的 `siteIndex`：概念 → 条目、带页码的论文清单、供搜索的条目），供上面这些不在 `#/lean` 下的元素使用；完整数据和页面在单独的分块里。`dev:plain` / `build:plain`（`SITE_FORMALIZATION=`）不带“形式化”一栏、索引和这些分块。开发服务器不监视 `lean/.lake`、`lean/.tools`（Lean 的构建目录有几个 GB）。
- **检查：** `npm run check:formalization`（数据检查、每个声明的行号指向 `lean/` 里的该声明，加 12 项测试）。`npm run build` 会先跑它。

## 论文 PDF

文献页可以在页内阅读 10 份原文 PDF，它们放在 `public/papers/`，随仓库一起提交（共约 7.7 MB，单个文件不超过 3 MB，所以不用 Git LFS）。`content/papers.yaml` 记录每个文件的 SHA-256，`npm run check` 逐个核对；字节不符的 PDF 会让检查失败。换一个 PDF 的版本时，先改 `content/papers.yaml` 里的记录，再用脚本从本地目录复制并核对：

```bash
npm run papers -- <放论文 PDF 的目录>
```

文献页第一组“本站的论文”（`own: true`，id `site-paper`）是 `paper/main.pdf`：`npm run build` 与 `npm run dev` 开头由 `scripts/copy-book-papers.mjs` 复制为 `public/papers/site-paper.pdf`（不进 git）。它随论文更新，不记哈希，`check-public` 只核对源文件存在、署名、许可（CC BY 4.0）、许可链接与 url 齐全。

Tang 的预印本只有书目信息，本站没有它的 PDF。缺少的 PDF 只影响对应的阅读器（显示一句说明和外部链接），检查照常通过（每个缺少的文件一条警告）。

## 目录

```text
index.html            页面骨架与顶栏
src/                  前端（路由、各页面视图、依赖图、PDF 阅读器、Markdown/公式渲染、i18n.js）
content/              概念、案例、实验、导读、文献登记（写作规范见 content/AUTHORING.md）；content/en/ 是英文版
public/papers/        论文 PDF
scripts/              内容检查、测试、论文同步
formalization/        “形式化”一栏的页面、样式与数据模型
lean/                 Lean 4 工程（形式化本身，见 lean/README.md）
```
