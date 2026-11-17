// The formalization pages of the site (`#/lean`, `#/lean/graph`, `#/lean/items`, `#/lean/item/<id>`,
// `#/lean/files`, `#/lean/src/<file>`): what the theorem says and how the proof goes, the
// dependency graph of the formalized items, the items with their Lean statements, and the Lean
// sources of the project in lean/. The data is the registry that project exports
// (lean/docs/formalization.json). The paper, item by item, is the tab "Lean 形式化" beside the
// reader (`#/paper/chen-hu-v10?side=lean`, src/main.js). Loaded on demand by src/main.js.
import "./formalization.css";
import yaml from "js-yaml";

import registry from "../lean/docs/formalization.json";
import englishSource from "../content/en/formalization.yaml?raw";
import leanConceptsSource from "../content/lean-concepts.yaml?raw";
import leanConceptsEnglishSource from "../content/en/lean-concepts.yaml?raw";
import paperIndex from "../content/paper-index.json";
import { localizeRegistry } from "./english.js";
import { escapeHTML, renderMarkdown, renderMathText } from "../src/markdown.js";
import { tr, joinList } from "../src/i18n.js";
import {
  STATUS_LABEL, KIND_LABEL, PAPER_ID, PAPER_STATUS, certifiedTargets, challengeConfig, closure, statusLabel,
  coverage, matchesQuery, paperPage, sourceURL,
} from "./model.js";

/** The page element and what the site provides (set by renderFormalization). */
let app = null;
let ctx = { resolve: () => null, concepts: new Map(), isCurrent: () => true, redirect: () => {} };

const READER = `#/paper/${PAPER_ID}?side=lean`;

// The registry with its texts following the site's language (English: content/en/formalization.yaml).
const data = localizeRegistry(registry, yaml.load(englishSource) ?? {});

const items = data.items;
const itemById = new Map(items.map(item => [item.id, item]));
const groups = data.groups;
const groupById = new Map(groups.map(group => [group.id, group]));
const paperItems = data.paperItems ?? [];
const paperSections = data.paperSections ?? [];
const paperLabels = paperIndex[PAPER_ID]?.labels ?? {};

// Lean sources of the project in lean/, loaded on demand.
const sourceLoaders = {
  ...import.meta.glob("../lean/*.lean", { query: "?raw", import: "default" }),
  ...import.meta.glob("../lean/Challenge/*.lean", { query: "?raw", import: "default" }),
  ...import.meta.glob("../lean/Solution/*.lean", { query: "?raw", import: "default" }),
  ...import.meta.glob("../lean/LusztigBound/*.lean", { query: "?raw", import: "default" }),
  ...import.meta.glob("../lean/LusztigBound/*/*.lean", { query: "?raw", import: "default" }),
};
const sourceLoader = file => sourceLoaders[`../lean/${file}`];

const GROUP_COLORS = {
  statement: "#dc2626",
  reduction: "#ca8a04",
  roots: "#0891b2",
  "appendix-b": "#9333ea",
  tits: "#2563eb",
  "main-proof": "#059669",
  ramsey: "#db2777",
  periphery: "#64748b",
  bounds: "#ea580c",
  sharp: "#4f46e5",
  open: "#94a3b8",
};
const groupColor = id => GROUP_COLORS[id] ?? "#64748b";

const conceptHref = id => `#/c/${id}`;
const resolveConcept = id => ctx.resolve(id);
// The registry links its items as `#/lean/item/<id>`; on this site they are `#/lean/item/<id>`.
const leanLinks = html => html.replace(/href="#\/item\//g, 'href="#/lean/item/');

/**
 * Link to the paper in the reader, with its side panel on "Lean 形式化": at the page of a
 * labelled item when it is indexed, and with the item (its index in the inventory) highlighted.
 */
function paperHref(label, index = null) {
  const page = paperPage(paperLabels, label);
  return `${READER}${page ? `&p=${page}` : ""}${index !== null ? `&at=${index}` : ""}`;
}

function statusBadge(item) {
  return `<span class="badge status status-f-${item.status}">${statusLabel(item)}</span>`;
}

function certifiedBadge(item) {
  const targets = certifiedTargets(item);
  return targets.length
    ? `<span class="badge status status-f-certified" title="${tr("comparator 检查的目标：", "Targets checked by comparator: ")}${escapeHTML(joinList(targets.map(shortName)))}">${tr("comparator 认证", "comparator-certified")}</span>`
    : "";
}

function paperStatusBadge(status) {
  const entry = PAPER_STATUS[status];
  return `<span class="badge status status-p-${status}" title="${escapeHTML(entry?.hint ?? "")}">${escapeHTML(entry?.label ?? status)}</span>`;
}

function conceptChip(id) {
  const concept = ctx.concepts.get(id);
  return concept
    ? `<a class="chip" href="${conceptHref(id)}" title="${escapeHTML(concept.summary ?? "")}">${escapeHTML(concept.title)}</a>`
    : `<span class="chip">${escapeHTML(id)}</span>`;
}

function itemChip(id) {
  const item = itemById.get(id);
  return item ? `<a class="chip" href="#/lean/item/${id}">${escapeHTML(item.title)}</a>` : "";
}

function sourceRoute(entry) {
  return `#/lean/src/${encodeURIComponent(entry.file)}?L=${entry.line}`;
}

function sourceLink(entry) {
  const text = `${escapeHTML(entry.file)}:${entry.line}`;
  const local = sourceLoader(entry.file) ? `<a class="f-source" href="${sourceRoute(entry)}" title="${tr("在本站查看源码", "View the source on this site")}">${text}</a>` : `<span class="f-source">${text}</span>`;
  return `${local} <a class="f-source f-external" href="${sourceURL(data, entry)}" target="_blank" rel="noopener" title="${tr("在 GitHub 上打开（私有仓库，需要权限）", "Open on GitHub (private repository, access required)")}">GitHub ↗</a>`;
}

/** Summaries: formulas, `code` spans and site-internal links [text](#/…). */
function summaryHTML(text) {
  return leanLinks(renderMathText(text ?? "")
    .replace(/`([^`\n]+)`/g, "<code>$1</code>")
    .replace(/\[([^\]\n]+)\]\((#\/[A-Za-z0-9/_?=&;.-]+)\)/g, '<a href="$2">$1</a>'));
}

/** Lean docstrings: plain text with `code` spans and **bold** labels. */
function docHTML(doc) {
  return escapeHTML(doc)
    .replace(/`([^`\n]+)`/g, "<code>$1</code>")
    .replace(/\*\*([^*\n]+)\*\*/g, "<strong>$1</strong>");
}

function shortName(name) {
  return name.replace(/^LusztigBound\./, "");
}

function itemRow(item) {
  const main = item.lean?.[0];
  return `<tr data-id="${item.id}">
    <td><a href="#/lean/item/${item.id}">${escapeHTML(item.title)}</a></td>
    <td class="nowrap">${escapeHTML(item.paper ?? "")}</td>
    <td class="nowrap">${statusBadge(item)} ${certifiedBadge(item)}</td>
    <td>${main ? `<code>${escapeHTML(shortName(main.name))}</code>` : '<span class="muted-text">—</span>'}</td>
  </tr>`;
}

function itemTable(list) {
  return `<table class="f-table">
    <thead><tr><th>${tr("条目", "Item")}</th><th>${tr("论文", "Paper")}</th><th>${tr("状态", "Status")}</th><th>${tr("Lean 主声明", "Main Lean declaration")}</th></tr></thead>
    <tbody>${list.map(itemRow).join("")}</tbody>
  </table>`;
}

/* ---------- home ---------- */

/** What the theorem says, in Markdown (formulas in \\( \\), `[[id]]` links to the site's concepts). */
const THEOREM_TEXT = () => tr(String.raw`
设 \((W,S)\) 是 [[coxeter-system|Coxeter 群]]，\(L\colon W\to\mathbb N\) 是[[weight-function|正权函数]]。[[hecke-algebra|Hecke 代数]] \(\mathcal H\) 是 \(\mathbb Z[v,v^{-1}]\) 上以 \(\{T_w\}_{w\in W}\) 为基的代数，乘法由 \(T_wT_{w'}=T_{ww'}\)（长度相加时）和 \(T_s^2=(v^{L(s)}-v^{-L(s)})T_s+T_e\) 决定。把乘积写成 \(T_xT_y=\sum_zf_{x,y,z}T_z\)。

**Theorem 1.3.** 若 \(S\) 有限，则存在 \(N\)，使所有[[structure-constants-f|结构常数]] \(f_{x,y,z}\) 中 \(v\) 的次数都不超过 \(N\)。这样的 \(N\) 叫做 \((W,S,L)\) 的[[boundedness-property|界]]；有界是定义 Lusztig [[a-function|a-函数]]、胞腔和渐近代数的前提。

Lusztig 猜想最优的界是 \(N_L(W)=\max_IL(w_I)\)（[[lusztig-conjecture-13-4|Conjecture 1.1]]）。论文证明的是界存在，并指出它给出的界一般比 \(N_L(W)\) 大（[[example-5-3|Example 5.3]]）。本站的 Lean 形式化进一步**证明了这个猜想**，并由 comparator 认证：\(N_L(W)\) 是界，而且是最小的界（[条目](#/item/sharp-bound)）。证明沿用 Qiyue Tang 的预印本（hexagon:2611.00210，未经同行评审），其中通向 Proposition 5.5 的一段论证换成了直接的归纳（那一段里 Proposition 4.6、5.1 与 Theorem 5.4 的陈述也由它证明并认证，Tang 对它们的证明没有形式化）；它用到 Chen–Hu 的 Theorem 1.3。结论由形式化验证，而不是由已发表的文献确立。
`, String.raw`
Let \((W,S)\) be a [[coxeter-system|Coxeter group]] and \(L\colon W\to\mathbb N\) a [[weight-function|positive weight function]]. The [[hecke-algebra|Hecke algebra]] \(\mathcal H\) is the algebra over \(\mathbb Z[v,v^{-1}]\) with basis \(\{T_w\}_{w\in W}\) whose multiplication is determined by \(T_wT_{w'}=T_{ww'}\) (when the lengths add) and \(T_s^2=(v^{L(s)}-v^{-L(s)})T_s+T_e\). Write the products as \(T_xT_y=\sum_zf_{x,y,z}T_z\).

**Theorem 1.3.** If \(S\) is finite, there is an \(N\) such that the degree in \(v\) of every [[structure-constants-f|structure constant]] \(f_{x,y,z}\) is at most \(N\). Such an \(N\) is called a [[boundedness-property|bound]] of \((W,S,L)\); boundedness is the prerequisite for defining Lusztig's [[a-function|a-function]], the cells and the asymptotic algebra.

Lusztig conjectured that the optimal bound is \(N_L(W)=\max_IL(w_I)\) ([[lusztig-conjecture-13-4|Conjecture 1.1]]). The paper proves that a bound exists, and points out that the bound it gives is in general larger than \(N_L(W)\) ([[example-5-3|Example 5.3]]). The Lean formalization of this site goes further and **proves the conjecture**, certified by comparator: \(N_L(W)\) is a bound, and it is the least bound ([item](#/item/sharp-bound)). The proof follows Qiyue Tang's preprint (hexagon:2611.00210, not refereed), with the part leading to Proposition 5.5 replaced by a direct induction (the statements of Propositions 4.6, 5.1 and Theorem 5.4 in that part are also proved by it and certified; Tang's proofs of them are not formalized); it uses Chen–Hu's Theorem 1.3. The statement is verified by the formalization, not settled by published literature.
`);

/** The proof of Theorem 1.3 as a tree of items; ids that are not in the registry are skipped. */
const ROUTE = () => [
  { id: "thm-1-3", text: tr("对每个有限秩的正权 Coxeter 群，Hecke 代数结构常数的次数有一致上界。", "For every Coxeter group of finite rank with a positive weight function, the degrees of the structure constants of the Hecke algebra have a uniform upper bound."), children: [
    { id: "eq-1-2", text: tr("把 \\(T_xT_y\\) 按删除序列展开：每一项 \\(\\xi_IT_{z_I}\\) 的次数由 \\(|I|\\) 控制。于是只需给 \\(|I|\\) 一个与 \\(x,y\\) 无关的上界。", "Expand \\(T_xT_y\\) over deletion sequences: the degree of each term \\(\\xi_IT_{z_I}\\) is controlled by \\(|I|\\). So it suffices to bound \\(|I|\\) independently of \\(x,y\\)."), children: [
      { id: "degree-bound", text: tr("主定理实际用到的次数估计。", "The degree estimate the main theorem actually uses.") },
    ] },
    { id: "thm-1-4", text: tr("每个删除序列 \\(I\\) 给出一个 \\(|I|\\) 元相交集：一组根超平面，两两在 Tits 锥内部相交。这里有两个互相独立的证明。", "Every deletion sequence \\(I\\) gives an intersecting set of \\(|I|\\) elements: a set of root hyperplanes that meet pairwise in the interior of the Tits cone. There are two independent proofs."), children: [
      { id: "thm-b1", text: tr("路线一（附录 B）：用根系的语言。归纳构造 2-spherical 根集，靠支配序控制。", "Route one (Appendix B): in the language of root systems. An inductive construction of 2-spherical sets of roots, controlled by the dominance order.") },
      { id: "thm-3-1", text: tr("路线二（正文 §2.3–§3）：沿 chamber 路径归纳构造 \\(\\mathfrak Q_n\\)，保持性质 C、I、H、S、U。", "Route two (main text, §2.3–§3): an inductive construction of \\(\\mathfrak Q_n\\) along a path of chambers that keeps the properties C, I, H, S, U."), children: [
        { id: "lemma-2-15", text: tr("条件 (1.3) 的几何翻译：\\(H_n\\) 分离 \\(x_1C\\) 与 \\(e_{n-1}C\\)。", "Condition (1.3) in geometric terms: \\(H_n\\) separates \\(x_1C\\) from \\(e_{n-1}C\\).") },
        { id: "step-properties", text: tr("归纳步：\\(\\mathfrak Q_n=\\sigma_n(\\mathfrak A)\\cup\\mathfrak B\\cup\\{H_n\\}\\)。", "The induction step: \\(\\mathfrak Q_n=\\sigma_n(\\mathfrak A)\\cup\\mathfrak B\\cup\\{H_n\\}\\).") },
        { id: "prop-3-11", text: tr("归纳步里最难的一条：\\(\\mathfrak A\\cap\\mathfrak B_\\sigma=\\varnothing\\)。", "The hardest part of the induction step: \\(\\mathfrak A\\cap\\mathfrak B_\\sigma=\\varnothing\\).") },
      ] },
    ] },
    { id: "thm-1-5", text: tr("相交集的大小有只依赖于 \\((W,S)\\) 的上界。", "The size of an intersecting set has an upper bound that depends only on \\((W,S)\\)."), children: [
      { id: "lemma-2-5", text: tr("两个根超平面在 Tits 锥内部相交，当且仅当 \\(|B(\\alpha,\\beta)|<1\\)。", "Two root hyperplanes meet in the interior of the Tits cone if and only if \\(|B(\\alpha,\\beta)|<1\\).") },
      { id: "lemma-2-6", text: tr("这样的 \\(B\\) 值只有有限多个，可以当作“颜色”。", "There are only finitely many such values of \\(B\\), so they can serve as “colors”.") },
      { id: "thm-1-5-roots", text: tr("Ramsey 定理给出同色的大子集，Gram 矩阵的秩又不能超过 \\(|S|\\)，矛盾。", "Ramsey's theorem gives a large subset of one color, while the rank of the Gram matrix cannot exceed \\(|S|\\): a contradiction.") },
    ] },
  ] },
  { id: "sharp-bound", text: tr("Conjecture 1.1（Lusztig 的最优界）：\\(N_L(W)\\) 是界，而且是最小的界。证明沿用 Tang 的预印本，其中一段换成了直接的归纳。", "Conjecture 1.1 (Lusztig's sharp bound): \\(N_L(W)\\) is a bound, and the least one. The proof follows Tang's preprint, with one part replaced by a direct induction."), children: [
    { id: "lower-bound", text: tr("任何界都不小于 \\(N_L(W)\\)：\\(f_{w_I,w_I,w_I}\\) 的次数恰是 \\(L(w_I)\\)。", "Every bound is at least \\(N_L(W)\\): \\(f_{w_I,w_I,w_I}\\) has degree exactly \\(L(w_I)\\).") },
    { id: "sharp-reduction", text: tr("取最小的界 \\(D\\)（由 Chen–Hu 的 Theorem 1.3 存在）和使某个 \\(f_{a,y,y}\\) 的次数为 \\(D\\) 的最短 \\(y\\)；只需证明 \\(y\\) 有 Proposition 5.5 的结构。", "Take the least bound \\(D\\) (which exists by Chen–Hu's Theorem 1.3) and a shortest \\(y\\) such that some \\(f_{a,y,y}\\) has degree \\(D\\); it suffices to show that \\(y\\) has the structure of Proposition 5.5."), children: [
      { id: "sharp-prop-5-5", text: tr("Proposition 5.5：\\(y=u\\,w_J\\)。", "Proposition 5.5: \\(y=u\\,w_J\\).") , children: [
        { id: "sharp-fold-roots", text: tr("最大次数的路径与延拓锥：锥的每个边界根都出现在折叠处（Lemma 4.3、4.4）。", "Maximal paths and continuation cones: every boundary root of the cone occurs at a fold (Lemmas 4.3, 4.4).") },
        { id: "sharp-simple", text: tr("边界根都是单根：直接的归纳，代替 Tang 的 Lemma 4.5–Theorem 5.4。被代替的那段里 [Proposition 4.6](#/lean/item/sharp-prop-4-6)、[5.1](#/lean/item/sharp-prop-5-1) 与 [Theorem 5.4](#/lean/item/sharp-thm-5-4) 的陈述也由它证明并认证，Tang 的证明没有形式化。", "The boundary roots are simple: a direct induction, replacing Tang's Lemma 4.5 to Theorem 5.4. The statements of [Proposition 4.6](#/lean/item/sharp-prop-4-6), [5.1](#/lean/item/sharp-prop-5-1) and [Theorem 5.4](#/lean/item/sharp-thm-5-4) in the replaced part are also proved from it and certified; Tang's proofs are not formalized.") },
      ] },
      { id: "sharp-compression", text: tr("抛物压缩：\\(D\\le L(w_J)\\le N_L(W)\\)（Tang §6）。", "Parabolic compression: \\(D\\le L(w_J)\\le N_L(W)\\) (Tang, §6).") },
    ] },
  ] },
  { id: "a-function", text: tr("a-函数：\\(a(z)\\le N_L(W)\\)，最大值就是 \\(N_L(W)\\)。由最优界与 Lemma 13.5 得到。", "The a-function: \\(a(z)\\le N_L(W)\\), with maximum \\(N_L(W)\\). It follows from the sharp bound and Lemma 13.5."), children: [
    { id: "kl-lemma-13-5", text: tr("Lemma 13.5：\\(N\\) 是界当且仅当所有 \\(h_{x,y,z}\\) 的次数 \\(\\le N\\)。", "Lemma 13.5: \\(N\\) is a bound if and only if every \\(h_{x,y,z}\\) has degree \\(\\le N\\)."), children: [
      { id: "kl-basis-thm", text: tr("Kazhdan–Lusztig 基 \\(c_w\\) 的存在唯一性（Lusztig Theorem 5.2），用长度滤过。", "Existence and uniqueness of the Kazhdan–Lusztig basis \\(c_w\\) (Lusztig, Theorem 5.2), via the length filtration."), children: [
        { id: "kl-bar", text: tr("bar 对合：\\(T_s\\mapsto T_s^{-1}\\)、\\(v\\mapsto v^{-1}\\) 的半线性环同态，唯一且是对合。", "The bar involution: the semilinear ring homomorphism with \\(T_s\\mapsto T_s^{-1}\\), \\(v\\mapsto v^{-1}\\); unique, and an involution.") },
      ] },
    ] },
    { id: "sharp-bound", text: tr("最优界：\\(N_L(W)\\) 是最小的界（见上）。", "The sharp bound: \\(N_L(W)\\) is the least bound (above).") },
  ] }
];

function routeTree(nodes) {
  const rows = nodes.filter(node => itemById.has(node.id)).map(node => {
    const item = itemById.get(node.id);
    return `<li>
      <div class="route-node" style="--c:${groupColor(item.group)}">
        <a class="route-title" href="#/lean/item/${item.id}">${escapeHTML(item.title)}</a>
        ${certifiedBadge(item) || statusBadge(item)}
        <p>${summaryHTML(node.text)}</p>
      </div>
      ${node.children ? routeTree(node.children) : ""}
    </li>`;
  });
  return rows.length ? `<ul class="route">${rows.join("")}</ul>` : "";
}

function coverageBar(list) {
  const { counts } = coverage(list);
  const total = list.length || 1;
  const segment = status => counts[status]
    ? `<i class="seg seg-${status}" style="flex:${counts[status]}" title="${PAPER_STATUS[status].label} ${counts[status]}"></i>` : "";
  const parts = Object.entries(counts).filter(([, n]) => n).map(([status, n]) => `${PAPER_STATUS[status].label} ${n}`);
  return `<div class="cov-bar" role="img" aria-label="${tr(`${parts.join("，")}，共 ${total}`, `${parts.join(", ")}; ${total} in all`)}">
    ${["certified", "proved", "definition", "not-formalized", "informal"].map(segment).join("")}</div>`;
}

function coverageLegend() {
  return `<div class="cov-legend">${Object.entries(PAPER_STATUS).map(([status, entry]) =>
    `<span title="${escapeHTML(entry.hint)}"><i class="seg seg-${status}"></i>${escapeHTML(entry.label)}</span>`).join("")}</div>`;
}

function viewHome() {
  const proved = items.filter(item => item.status === "proved");
  const stated = items.filter(item => item.status === "stated");
  const statedTheorems = stated.filter(item => item.kind === "theorem").length;
  const targets = items.flatMap(item => certifiedTargets(item).map(target => ({ item, target })));
  const { formal, total } = coverage(paperItems);
  const main = itemById.get("thm-1-3")?.lean?.[0];
  app.innerHTML = `
    <div class="page">
      ${leanNav("home")}
      <section class="hero">
        <div>
          <h1>${tr("Lean 形式化：Chen–Hu《Lusztig a-函数有界性》", "Lean formalization of Chen–Hu: boundedness of Lusztig's a-function")}</h1>
          <div class="hero-math">
            <p>${escapeHTML(data.paper)}</p>
            <p>${tr(`这一部分把论文和它的 Lean 形式化放在一起看：定理说什么、证明怎么走、论文的每个编号条目对应哪些 Lean 声明、条目之间怎么依赖。Lean 工程就在本站仓库（<code>${escapeHTML(data.repository)}</code>）的 <code>lean/</code> 目录里。`, `This part puts the paper and its Lean formalization side by side: what the theorem says, how the proof goes, which Lean declarations correspond to each numbered item of the paper, and how the items depend on each other. The Lean project is in the <code>lean/</code> directory of this site's repository (<code>${escapeHTML(data.repository)}</code>).`)}</p>
            <p class="f-source">${tr(`${escapeHTML(data.toolchain)}；数据取自提交 <code>${escapeHTML(data.source.commit.slice(0, 7))}</code>（${escapeHTML(data.source.date)}）。`, `${escapeHTML(data.toolchain)}; data from commit <code>${escapeHTML(data.source.commit.slice(0, 7))}</code> (${escapeHTML(data.source.date)}).`)}</p>
          </div>
          <div class="actions">
            <a class="button primary" href="${READER}">${tr("边读原文边对照", "Read the paper side by side")}</a>
            <a class="button" href="#/lean/graph?focus=thm-1-3">${tr("主定理的依赖图", "Dependency graph of the main theorem")}</a>
            <a class="button" href="#/paper-guide">${tr("论文导读", "Guide to the paper")}</a>
          </div>
        </div>
        <dl class="stats f-stats">
          <div><dt>${formal}/${total}</dt><dd>${tr("论文条目已写成 Lean", "paper items written in Lean")}</dd></div>
          <div><dt>${targets.length}</dt><dd>${tr("comparator 认证的命题", "comparator-certified statements")}</dd></div>
          <div><dt>${proved.length}/${items.length}</dt><dd>${stated.length ? tr(`清单条目已证明（另有 ${stated.length} 条只有陈述${statedTheorems ? `，其中 ${statedTheorems} 条是书中已证、Lean 证明待做的定理` : ""}）`, `items proved (${stated.length} more stated only${statedTheorems ? `, ${statedTheorems} of them theorems of the book whose Lean proof is still to do` : ""})`) : tr("清单条目已证明", "items proved")}</dd></div>
          <div><dt>${data.source.leanLines}</dt><dd>${tr("行 Lean", "lines of Lean")}</dd></div>
        </dl>
      </section>

      <h2 class="section-title">${tr("定理说什么", "What the theorem says")}</h2>
      <div class="prose f-prose">
        ${leanLinks(renderMarkdown(THEOREM_TEXT(), resolveConcept).html)}
        ${main ? `<p>${tr(`Lean 里的陈述（<a href="#/lean/item/thm-1-3">条目</a>）：`, `The statement in Lean (<a href="#/lean/item/thm-1-3">item</a>):`)}</p><pre class="lean"><code>${escapeHTML(main.code)}</code></pre>` : ""}
      </div>

      <h2 class="section-title">${tr("证明怎么走", "How the proof goes")}</h2>
      <p class="muted-text">${tr(`每个方框是清单里的一个条目，点开可以看 Lean 陈述和证明要点。完整的依赖关系见<a href="#/lean/graph">条目依赖图</a>；证明的文字叙述见<a href="#/paper-guide">论文导读</a>。`, `Each box is an item of the registry; open it for its Lean statement and the outline of its proof. All the dependencies are in the <a href="#/lean/graph">dependency graph</a>; a prose account of the proof is in the <a href="#/paper-guide">guide to the paper</a>.`)}</p>
      <div class="f-route">${routeTree(ROUTE())}</div>

      <h2 class="section-title">${tr("论文覆盖情况", "Coverage of the paper")}</h2>
      <p class="muted-text">${tr(`论文的 ${paperItems.length} 个编号条目按节统计。逐条的对应在原文阅读器右栏的“Lean 形式化”页签里，<a href="${READER}">打开</a>；点节名直接翻到那一节。`, `The ${paperItems.length} numbered items of the paper, counted by section. The item-by-item correspondence is in the “Lean formalization” tab of the reader's side panel (<a href="${READER}">open it</a>); click a section name to go straight to that section.`)}</p>
      ${coverageLegend()}
      <table class="f-table cov-table">
        <tbody>${paperSections.map(section => {
          const list = paperItems.filter(entry => entry.section === section.id);
          const { formal: done, total: all } = coverage(list);
          return `<tr><td class="nowrap"><a href="${READER}&sec=${section.id}">${escapeHTML(section.title)}</a></td>
            <td class="cov-cell">${coverageBar(list)}</td><td class="nowrap">${done}/${all}</td></tr>`;
        }).join("")}</tbody>
      </table>

      <h2 class="section-title">${tr("comparator 认证的命题", "Statements certified by comparator")} <a class="how-to-read" href="#/lean-reading">${tr("怎么读？", "How to read this")}</a></h2>
      <p class="muted-text">${tr("这些命题按论文的写法放在 Challenge 文件里，由 comparator 检查：Solution 中的陈述与之相同，只用标准公理，并在 Lean 内核中重放通过。", "These statements are written in the Challenge files as the paper states them and checked by comparator: the statements in Solution are the same, only the standard axioms are used, and the proofs replay in the Lean kernel.")}</p>
      <table class="f-table">
        <thead><tr><th>${tr("命题", "Statement")}</th><th>${tr("目标名", "Target")}</th><th>${tr("配置", "Configuration")}</th></tr></thead>
        <tbody>${targets.map(({ item, target }) => `<tr>
          <td><a href="#/lean/item/${item.id}">${escapeHTML(item.title)}</a></td>
          <td><code>${escapeHTML(shortName(target))}</code></td>
          <td class="nowrap"><code>${escapeHTML(challengeConfig(item, target))}</code></td>
        </tr>`).join("")}</tbody>
      </table>

      ${groups.map(group => {
        const list = items.filter(item => item.group === group.id);
        return `<section class="f-group" id="group-${group.id}">
          <h2 class="section-title" style="--c:${groupColor(group.id)}"><i class="group-dot"></i>${escapeHTML(group.title)}</h2>
          <p>${summaryHTML(group.summary)}</p>
          ${itemTable(list)}
        </section>`;
      }).join("")}
    </div>`;
}

/* ---------- dependency graph ---------- */

async function viewGraph(params) {
  const focus = itemById.has(params.get("focus")) ? params.get("focus") : null;
  const mode = params.get("mode") ?? (focus ? "closure" : "full");
  const direction = params.get("dir") ?? "TB";
  let shown = items;
  if (focus && mode === "closure") shown = items.filter(item => item.id === focus || closure(itemById, focus, "uses").has(item.id));
  else if (focus && mode === "neighborhood") {
    const near = new Set([focus, ...closure(itemById, focus, "uses"), ...closure(itemById, focus, "usedBy")]);
    shown = items.filter(item => near.has(item.id));
  }
  const usedGroups = groups.filter(group => shown.some(item => item.group === group.id));
  const statedTheoremShown = shown.some(item => item.status === "stated" && item.kind === "theorem");
  const update = changes => {
    const next = new URLSearchParams(params);
    for (const [key, value] of Object.entries(changes)) {
      if (value) next.set(key, value); else next.delete(key);
    }
    location.hash = `#/lean/graph${next.size ? `?${next}` : ""}`;
  };
  app.innerHTML = `
    <div class="graph-page">
      ${leanNav("graph")}
      <div class="graph-toolbar">
        <label>${tr("聚焦", "Focus")}
          <input list="graph-options" id="graph-focus" value="${escapeHTML(focus ?? "")}" placeholder="${tr("条目名或 id", "Item name or id")}" />
        </label>
        <datalist id="graph-options">${items.map(item => `<option value="${item.id}">${escapeHTML(item.title)}</option>`).join("")}</datalist>
        <select id="graph-mode"${focus ? "" : " disabled"}>
          <option value="closure"${mode === "closure" ? " selected" : ""}>${tr("它依赖的条目", "What it depends on")}</option>
          <option value="neighborhood"${mode === "neighborhood" ? " selected" : ""}>${tr("依赖与下游", "Dependencies and dependents")}</option>
          <option value="full"${mode === "full" ? " selected" : ""}>${tr("全图", "Whole graph")}</option>
        </select>
        <select id="graph-dir">
          <option value="TB"${direction === "TB" ? " selected" : ""}>${tr("纵向", "Vertical")}</option>
          <option value="LR"${direction === "LR" ? " selected" : ""}>${tr("横向", "Horizontal")}</option>
        </select>
        <button class="button" id="graph-fit">${tr("适应窗口", "Fit to window")}</button>
        <a class="button" href="#/lean/graph">${tr("全图", "Whole graph")}</a>
        <a class="button" href="#/lean/graph?focus=thm-1-3">${tr("主定理", "Main theorem")}</a>
        <a class="button" href="#/lean/graph?focus=thm-3-1">Theorem 3.1</a>
        <span class="result-count">${tr(`${shown.length} 个条目`, `${shown.length} items`)}</span>
      </div>
      <div class="graph-legend">
        ${usedGroups.map(group => `<span class="legend-item"><i style="--c:${groupColor(group.id)}"></i>${escapeHTML(group.title)}</span>`).join("")}
        <span class="legend-item">${statedTheoremShown
          ? tr("带缺角：comparator 认证；点线框：只有陈述（猜想，或书中已证、Lean 证明待做的定理）；虚线框：未形式化；箭头由被依赖的条目指向使用它的条目；点击节点高亮上下游", "Cut corner: comparator-certified; dotted frame: stated only (a conjecture, or a theorem of the book whose Lean proof is still to do); dashed frame: not formalized; arrows point from an item to the items that use it; click a node to highlight its dependencies and dependents")
          : tr("带缺角：comparator 认证；点线框：只有陈述；虚线框：未形式化；箭头由被依赖的条目指向使用它的条目；点击节点高亮上下游", "Cut corner: comparator-certified; dotted frame: stated only; dashed frame: not formalized; arrows point from an item to the items that use it; click a node to highlight its dependencies and dependents")}</span>
      </div>
      <div class="graph-body">
        <div id="graph" class="graph-canvas"><div class="graph-loading">${tr("布局中…", "Laying out…")}</div></div>
        <aside class="graph-info" id="graph-info"></aside>
      </div>
    </div>`;
  const info = app.querySelector("#graph-info");
  const showInfo = id => {
    const item = id ? itemById.get(id) : null;
    if (!item) {
      info.innerHTML = `<p class="muted-text">${tr("点击节点查看摘要。", "Click a node to see its summary.")}</p>`;
      return;
    }
    info.innerHTML = `
      <h3>${escapeHTML(item.title)}</h3>
      <div class="card-en">${escapeHTML(item.paper ?? "")}</div>
      <div class="badges">${statusBadge(item)}${certifiedBadge(item)}<span class="badge kind">${KIND_LABEL[item.kind] ?? item.kind}</span></div>
      <p>${summaryHTML(item.summary)}</p>
      <p class="muted-text">${escapeHTML(groupById.get(item.group)?.title ?? "")} · ${tr(`依赖 ${closure(itemById, item.id, "uses").size} 条 · 下游 ${closure(itemById, item.id, "usedBy").size} 条`, `depends on ${closure(itemById, item.id, "uses").size} · used by ${closure(itemById, item.id, "usedBy").size}`)}</p>
      <div class="actions">
        <a class="button primary" href="#/lean/item/${item.id}">${tr("打开条目", "Open item")}</a>
        <a class="button" href="#/lean/graph?focus=${item.id}&dir=${direction}">${tr("以此聚焦", "Focus on this")}</a>
      </div>`;
  };
  showInfo(focus);
  const chooseFocus = event => {
    const value = event.target.value.trim();
    const match = itemById.get(value) ?? items.find(item => item.title === value);
    if (match) update({ focus: match.id, mode: params.get("mode") ?? "closure" });
  };
  app.querySelector("#graph-focus").addEventListener("change", chooseFocus);
  app.querySelector("#graph-mode").addEventListener("change", event => update({ mode: event.target.value }));
  app.querySelector("#graph-dir").addEventListener("change", event => update({ dir: event.target.value }));

  const { mountGraph } = await import("../src/graph-view.js");
  const container = app.querySelector("#graph");
  if (!container) return;
  container.innerHTML = "";
  // The site's graph component draws "concepts"; an item plays that role, with its group as the
  // layer. Its node classes mark certified items (cut corner) and open ones (dashed).
  const graph = mountGraph(container, {
    concepts: shown.map(item => ({
      id: item.id,
      title: item.title,
      layer: item.group,
      status: item.status === "stated" ? "stated" : certifiedTargets(item).length ? "project-proved" : item.status === "proved" ? "proved" : "idea",
      deps: item.uses ?? [],
    })),
    focusId: focus,
    highlight: focus && mode !== "closure" ? focus : null,
    direction,
    colorOf: groupColor,
    onSelect: showInfo,
  });
  app.querySelector("#graph-fit").addEventListener("click", () => graph.fit());
  return () => graph.destroy();
}

/* ---------- items ---------- */

function viewItems(params) {
  const query = params.get("q") ?? "";
  const status = params.get("status") ?? "";
  const list = items.filter(item => !status || item.status === status);
  const filter = (value, label) => {
    const next = new URLSearchParams(params);
    if (value) next.set("status", value); else next.delete("status");
    const suffix = next.toString() ? `?${next}` : "";
    return `<a class="chip${status === value ? " active" : ""}" href="#/lean/items${suffix}">${label}</a>`;
  };
  const used = Object.entries(STATUS_LABEL).filter(([value]) => items.some(item => item.status === value));
  app.innerHTML = `
    <div class="page">
      ${leanNav("items")}
      <div class="page-head"><h1>${tr("全部条目", "All items")}</h1>
        <p class="muted-text" id="lean-count"></p></div>
      <div class="f-filter lean-items-filter">
        <input type="search" id="lean-q" value="${escapeHTML(query)}" placeholder="${tr("搜索条目、论文编号、Lean 声明…", "Search items, paper numbers, Lean declarations…")}" autocomplete="off" />
        <div class="chips">${filter("", tr("全部", "All"))}${used.map(([value, label]) => filter(value, label)).join("")}</div>
      </div>
      ${list.length ? itemTable(list) : `<p class="muted-text">${tr("没有这个状态的条目。", "No items with this status.")}</p>`}
    </div>`;
  const input = app.querySelector("#lean-q");
  const count = app.querySelector("#lean-count");
  const apply = () => {
    const value = input.value.trim();
    let shown = 0;
    for (const row of app.querySelectorAll("tr[data-id]")) {
      row.hidden = !matchesQuery(itemById.get(row.dataset.id), value);
      if (!row.hidden) shown += 1;
    }
    count.textContent = tr(
      `共 ${items.length} 条${status ? `，${STATUS_LABEL[status]} ${list.length} 条` : ""}${value ? `，关键词“${value}”匹配 ${shown} 条` : ""}。`,
      `${items.length} items${status ? `; ${STATUS_LABEL[status].toLowerCase()}: ${list.length}` : ""}${value ? `; ${shown} match “${value}”` : ""}.`,
    );
    const next = new URLSearchParams(params);
    if (value) next.set("q", value); else next.delete("q");
    history.replaceState(null, "", `#/lean/items${next.size ? `?${next}` : ""}`);
  };
  input.addEventListener("input", apply);
  apply();
}

function viewItem(id) {
  const item = itemById.get(id);
  if (!item) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到条目", "Item not found")}</h1><p>${tr(`没有 id 为 <code>${escapeHTML(id)}</code> 的条目。`, `There is no item with id <code>${escapeHTML(id)}</code>.`)}<a href="#/lean/items">${tr("回到条目列表", " Back to the items")}</a></p></div>`;
    return;
  }
  const group = groupById.get(item.group);
  const notes = item.notes ? leanLinks(renderMarkdown(item.notes, resolveConcept).html) : "";
  const targets = certifiedTargets(item);
  const declarations = (item.lean ?? []).map(entry => `
    <div class="decl">
      <div class="decl-head"><code>${escapeHTML(entry.name)}</code>${targets.includes(entry.name) ? `<span class="badge status status-f-certified">${tr("comparator 目标", "comparator target")}</span>` : ""}${sourceLink(entry)}</div>
      ${entry.doc ? `<p class="decl-doc">${docHTML(entry.doc)}</p>` : ""}
      <pre class="lean"><code>${escapeHTML(entry.code)}</code></pre>
    </div>`).join("");
  const inPaper = paperItems.map((entry, index) => ({ entry, index })).filter(({ entry }) => (entry.items ?? []).includes(id));
  const chips = (ids, render) => ids?.length ? `<div class="chips">${ids.map(render).join("")}</div>` : `<p class="muted-text">${tr("无", "None")}</p>`;
  app.innerHTML = `
    <div class="page concept-layout">
      <article class="article">
        <div class="crumbs"><a href="#/lean">${tr("形式化", "Formalization")}</a> › <a href="#/lean/items">${escapeHTML(group?.title ?? "")}</a></div>
        <header class="concept-head" style="--c:${groupColor(item.group)}">
          <h1>${escapeHTML(item.title)}</h1>
          <div class="concept-en">${escapeHTML(item.paper ?? "")} <code>${escapeHTML(item.id)}</code></div>
          <div class="badges">${statusBadge(item)}${certifiedBadge(item)}<span class="badge kind">${KIND_LABEL[item.kind] ?? item.kind}</span><a class="badge link-badge" href="#/lean/graph?focus=${item.id}">${tr("依赖图 →", "Dependency graph →")}</a></div>
          <p class="lead">${summaryHTML(item.summary)}</p>
        </header>
        <div class="prose">
          ${notes ? `<h2>${item.status === "proved" ? tr("证明怎么展开", "How the proof unfolds") : tr("说明", "Notes")}</h2>${notes}` : ""}
          <h2>${tr("Lean 声明", "Lean declarations")} <a class="how-to-read" href="#/lean-reading">${tr("怎么读？", "How to read this")}</a></h2>
          ${declarations || `<p class="muted-text">${tr("还没有对应的 Lean 声明。", "No Lean declarations yet.")}</p>`}
        </div>
      </article>
      <aside class="aside">
        <section class="panel"><h4>${tr("在论文里", "In the paper")} <small>${inPaper.length}</small></h4>${inPaper.length
          ? `<ul class="exp-mini">${inPaper.map(({ entry, index }) => `<li><a href="${paperHref(entry.label, index)}" title="${tr("在原文阅读器里打开，旁边是逐条对照", "Open in the paper reader, with the item-by-item correspondence beside it")}">${escapeHTML(entry.label)}${paperPage(paperLabels, entry.label) ? ` <span class="page-tag">p.${paperPage(paperLabels, entry.label)}</span>` : ""}</a> ${paperStatusBadge(entry.status)}</li>`).join("")}</ul>`
          : `<p class="muted-text">${tr("论文里没有单独编号（经典结果或辅助构造）。", "Not numbered on its own in the paper (a classical result or an auxiliary construction).")}</p>`}</section>
        <section class="panel"><h4>${tr("相关概念", "Related concepts")} <small>${item.concepts?.length ?? 0}</small></h4>${chips(item.concepts, conceptChip)}</section>
        <section class="panel"><h4>${tr("直接依赖", "Direct dependencies")} <small>${item.uses?.length ?? 0}</small></h4>${chips(item.uses, itemChip)}</section>
        <section class="panel"><h4>${tr("被这些条目使用", "Used by")} <small>${item.usedBy?.length ?? 0}</small></h4>${chips(item.usedBy, itemChip)}</section>
        ${targets.length ? `<section class="panel"><h4>${tr("认证", "Certification")} <small>${targets.length}</small></h4><ul class="exp-mini">${targets.map(target =>
          `<li><code>${escapeHTML(shortName(target))}</code> <span class="f-source">${escapeHTML(challengeConfig(item, target))}</span></li>`).join("")}</ul></section>` : ""}
      </aside>
    </div>`;
}

/* ---------- Lean files ---------- */

function declarationsByFile() {
  const byFile = new Map();
  for (const item of items) for (const entry of item.lean ?? []) {
    if (!byFile.has(entry.file)) byFile.set(entry.file, []);
    byFile.get(entry.file).push({ entry, item });
  }
  for (const rows of byFile.values()) rows.sort((a, b) => a.entry.line - b.entry.line);
  return byFile;
}

function viewFiles() {
  const files = [...declarationsByFile().entries()].sort(([a], [b]) => a.localeCompare(b));
  app.innerHTML = `
    <div class="page">
      ${leanNav("files")}
      <div class="page-head"><h1>${tr("按 Lean 文件", "By Lean file")}</h1>
        <p class="muted-text">${tr("清单里登记的声明，按源文件和行号排列。点位置在本站查看源码（本仓库的 <code>lean/</code> 目录）；“GitHub ↗”在私有仓库里打开，需要权限。", "The declarations of the registry, by source file and line. Click a location to view the source on this site (the <code>lean/</code> directory of this repository); “GitHub ↗” opens it in the private repository, which requires access.")}</p></div>
      ${files.map(([file, rows]) => `<section class="f-group">
        <h2 class="section-title"><code>${escapeHTML(file)}</code>${sourceLoader(file) ? ` <a class="f-source" href="#/lean/src/${encodeURIComponent(file)}">${tr("查看源码", "View source")}</a>` : ""}</h2>
        <table class="f-table">
          <thead><tr><th>${tr("位置", "Location")}</th><th>${tr("声明", "Declaration")}</th><th>${tr("条目", "Item")}</th></tr></thead>
          <tbody>${rows.map(({ entry, item }) => `<tr>
            <td class="nowrap">${sourceLink(entry)}</td>
            <td><code>${escapeHTML(shortName(entry.name))}</code></td>
            <td><a href="#/lean/item/${item.id}">${escapeHTML(item.title)}</a></td>
          </tr>`).join("")}</tbody>
        </table>
      </section>`).join("")}
    </div>`;
}

const LEAN_KEYWORD = /\b(theorem|lemma|def|structure|inductive|instance|abbrev|namespace|section|end|open|variable|universe|import|noncomputable|private|protected|include|omit|where|by|sorry)\b/g;

function leanLineHTML(line, state) {
  // Block comments and docstrings span lines; `state.comment` carries that across lines.
  let html = "";
  let rest = line;
  while (rest.length) {
    if (state.comment) {
      const close = rest.indexOf("-/");
      const end = close < 0 ? rest.length : close + 2;
      html += `<span class="tok-comment">${escapeHTML(rest.slice(0, end))}</span>`;
      rest = rest.slice(end);
      if (close >= 0) state.comment = false;
      continue;
    }
    const block = rest.indexOf("/-");
    const lineComment = rest.indexOf("--");
    if (lineComment >= 0 && (block < 0 || lineComment < block)) {
      html += escapeHTML(rest.slice(0, lineComment)).replace(LEAN_KEYWORD, '<span class="tok-key">$1</span>');
      html += `<span class="tok-comment">${escapeHTML(rest.slice(lineComment))}</span>`;
      rest = "";
    } else if (block >= 0) {
      html += escapeHTML(rest.slice(0, block)).replace(LEAN_KEYWORD, '<span class="tok-key">$1</span>');
      rest = rest.slice(block);
      state.comment = true;
    } else {
      html += escapeHTML(rest).replace(LEAN_KEYWORD, '<span class="tok-key">$1</span>');
      rest = "";
    }
  }
  return html;
}

async function viewSource(file, params) {
  const loader = sourceLoader(file ?? "");
  if (!loader) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("没有这个文件的源码", "No source for this file")}</h1><p>${tr(`<code>${escapeHTML(file ?? "")}</code> 不在本仓库的 <code>lean/</code> 里。`, `<code>${escapeHTML(file ?? "")}</code> is not in the <code>lean/</code> directory of this repository.`)}<a href="#/lean/files">${tr("回到文件列表", " Back to the files")}</a></p></div>`;
    return false;
  }
  app.innerHTML = `<div class="page"><p class="muted-text">${tr("正在读取源码…", "Loading the source…")}</p></div>`;
  const text = await loader();
  if (!ctx.isCurrent()) return true;
  const target = Number(params.get("L")) || null;
  const marks = new Map();
  for (const { entry, item } of declarationsByFile().get(file) ?? []) {
    if (!marks.has(entry.line)) marks.set(entry.line, []);
    marks.get(entry.line).push(item);
  }
  const state = { comment: false };
  const lines = text.replace(/\n$/, "").split("\n");
  const rows = lines.map((line, index) => {
    const number = index + 1;
    const linked = marks.get(number);
    return `<tr id="L${number}" class="${[linked ? "f-decl-line" : "", number === target ? "f-hit" : ""].filter(Boolean).join(" ")}">
      <td class="ln"><a href="#/lean/src/${encodeURIComponent(file)}?L=${number}">${number}</a></td>
      <td class="mark">${linked ? linked.map(item => `<a href="#/lean/item/${item.id}" title="${escapeHTML(item.title)}">◆</a>`).join("") : ""}</td>
      <td class="code">${leanLineHTML(line, state) || " "}</td>
    </tr>`;
  });
  const declared = declarationsByFile().get(file) ?? [];
  app.innerHTML = `
    <div class="page">
      <div class="page-head"><div class="crumbs"><a href="#/lean">${tr("形式化", "Formalization")}</a> › <a href="#/lean/files">${tr("Lean 文件", "Lean files")}</a> › ${escapeHTML(file)}</div>
        <h1><code>${escapeHTML(file)}</code></h1>
        <p class="muted-text">${tr(`${lines.length} 行，取自本仓库的 <code>lean/${escapeHTML(file)}</code>（清单导出于提交 <code>${escapeHTML(data.source.commit.slice(0, 7))}</code>）。◆ 标出清单里登记的声明，点它打开对应的条目。`, `${lines.length} lines, from <code>lean/${escapeHTML(file)}</code> in this repository (registry exported at commit <code>${escapeHTML(data.source.commit.slice(0, 7))}</code>). ◆ marks a declaration of the registry; click it to open its item.`)}
          <a href="${escapeHTML(sourceURL(data, null, file))}" target="_blank" rel="noopener">GitHub ↗</a></p>
        ${declared.length ? `<div class="chips">${declared.map(({ entry, item }) => `<a class="chip" href="#/lean/src/${encodeURIComponent(file)}?L=${entry.line}" title="${escapeHTML(item.title)}">${escapeHTML(shortName(entry.name))}</a>`).join("")}</div>` : ""}
      </div>
      <div class="f-code"><table><tbody>${rows.join("")}</tbody></table></div>
    </div>`;
  const hit = target ? app.querySelector(`#L${target}`) : null;
  if (hit) hit.scrollIntoView({ block: "center" });
  return Boolean(hit);
}

/* ---------- concept pages: "Lean 里怎么表达" ---------- */

// Which declarations express a concept of the site (content/lean-concepts.yaml, English notes in
// content/en/lean-concepts.yaml). The section is rendered on the concept page by src/main.js.
const leanConcepts = yaml.load(leanConceptsSource)?.concepts ?? {};
const leanConceptsEnglish = yaml.load(leanConceptsEnglishSource)?.concepts ?? {};

// Registry declarations by full and by short name (without `LusztigBound.`).
const declByName = new Map();
for (const item of items) for (const entry of item.lean ?? []) {
  for (const name of [entry.name, shortName(entry.name)]) if (!declByName.has(name)) declByName.set(name, { entry, item });
}

const DECL_HEAD = /^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?(theorem|lemma|def|structure|inductive|abbrev|instance)\s+([^\s({[:]+)/;
const PROOF_KEYWORDS = new Set(["theorem", "lemma"]);
const MAX_BLOCK_LINES = 40;

/** The line index and keyword of the declaration `name` (trying its suffixes, as the exporter). */
function findDeclaration(lines, name) {
  const parts = name.split(".");
  for (let start = 0; start < parts.length; start++) {
    const candidate = parts.slice(start).join(".");
    for (let index = 0; index < lines.length; index++) {
      const match = DECL_HEAD.exec(lines[index]);
      if (match?.[2] === candidate) return { index, keyword: match[1] };
    }
  }
  return null;
}

/** A definition in full (its block, up to the next blank line); a theorem with its statement only. */
function declarationBlock(lines, index, keyword) {
  const block = [];
  for (let at = index; at < lines.length && lines[at].trim(); at++) {
    const line = lines[at];
    if (PROOF_KEYWORDS.has(keyword)) {
      if (at > index && line.trim().startsWith("|")) break;
      if (line.includes(":=")) {
        const head = line.split(":=")[0].trimEnd();
        if (head.trim()) block.push(head);
        break;
      }
    }
    if (block.length === MAX_BLOCK_LINES) { block.push("  …"); break; }
    block.push(line.trimEnd());
  }
  return block.join("\n");
}

function highlightLean(code) {
  const state = { comment: false };
  return code.split("\n").map(line => leanLineHTML(line, state)).join("\n");
}

async function conceptDeclaration(raw) {
  const spec = typeof raw === "string" ? { name: raw } : raw;
  const known = declByName.get(spec.name) ?? null;
  const file = known?.entry.file ?? spec.file;
  let found = null;
  let code = null;
  if (known && PROOF_KEYWORDS.has(known.entry.keyword)) {
    // The exported statement; a proof by pattern matching (`| …`) is left out.
    code = declarationBlock(known.entry.code.split("\n"), 0, known.entry.keyword);
    found = { index: known.entry.line - 1, keyword: known.entry.keyword };
  } else {
    const loader = sourceLoader(file ?? "");
    const lines = loader ? (await loader()).split("\n") : [];
    const atLine = known ? DECL_HEAD.exec(lines[known.entry.line - 1] ?? "") : null;
    found = atLine && spec.name.endsWith(atLine[2]) ? { index: known.entry.line - 1, keyword: atLine[1] } : findDeclaration(lines, spec.name);
    code = found ? declarationBlock(lines, found.index, found.keyword) : known?.entry.code ?? "";
  }
  return { name: spec.name, known, file, line: found ? found.index + 1 : known?.entry.line, code };
}

function conceptDeclarationHTML({ name, known, file, line, code }) {
  const item = known?.item;
  const target = item && certifiedTargets(item).includes(known.entry.name);
  const location = file ? sourceLink({ file, line }) : "";
  const itemLink = item ? `<a class="chip" href="#/lean/item/${item.id}" title="${tr("形式化条目", "Formalization item")}">${escapeHTML(item.title)}</a>` : "";
  return `<div class="decl">
    <div class="decl-head"><code>${escapeHTML(name)}</code>${target ? `<span class="badge status status-f-certified">${tr("comparator 认证", "comparator-certified")}</span>` : ""}${item && item.status !== "proved" ? statusBadge(item) : ""}${itemLink}${location}</div>
    <pre class="lean"><code>${highlightLean(code)}</code></pre>
  </div>`;
}

function mathlibDocsURL({ name, module }) {
  return `https://leanprover-community.github.io/mathlib4_docs/${module.replaceAll(".", "/")}.html#${encodeURIComponent(name)}`;
}

function mathlibDeclarationHTML(entry) {
  return `<div class="decl">
    <div class="decl-head"><code>${escapeHTML(entry.name)}</code><span class="badge kind">Mathlib</span><span class="f-source">${escapeHTML(entry.module)}</span> <a class="f-source f-external" href="${escapeHTML(mathlibDocsURL(entry))}" target="_blank" rel="noopener">${tr("Mathlib 文档 ↗", "Mathlib docs ↗")}</a></div>
    <pre class="lean"><code>${highlightLean(entry.code ?? "")}</code></pre>
  </div>`;
}

/** Whether the concept page `id` gets the section "Lean 里怎么表达". */
export function hasConceptLean(id) {
  return Object.hasOwn(leanConcepts, id);
}

/**
 * The section "Lean 里怎么表达" of the concept page `id`: the note, the Mathlib declarations used
 * as they are, and the declarations of lean/ (definitions in full, theorems with their
 * statement). "" when the concept has no entry. `resolve`: concept id → concept, for `[[id]]`.
 */
export async function conceptLeanHTML(id, { resolve = () => null } = {}) {
  const spec = leanConcepts[id];
  if (!spec) return "";
  const note = tr(spec.note ?? "", leanConceptsEnglish[id]?.note);
  const declarations = await Promise.all((spec.decls ?? []).map(conceptDeclaration));
  return `<section class="prose concept-lean" id="lean-section">
    <h2>${tr("Lean 里怎么表达", "In Lean")} <a class="how-to-read" href="#/lean-reading">${tr("怎么读？", "How to read this")}</a></h2>
    ${note ? leanLinks(renderMarkdown(note, resolve).html) : ""}
    ${(spec.mathlib ?? []).map(mathlibDeclarationHTML).join("")}
    ${declarations.map(conceptDeclarationHTML).join("")}
  </section>`;
}

/* ---------- navigation and routing ---------- */

const LEAN_NAV = () => [
  ["home", "#/lean", tr("形式化总览", "Overview")],
  ["paper", READER, tr("论文对照", "Paper side by side")],
  ["graph", "#/lean/graph", tr("条目依赖图", "Dependency graph")],
  ["items", "#/lean/items", tr("全部条目", "All items")],
  ["files", "#/lean/files", tr("Lean 文件", "Lean files")],
];

function leanNav(active) {
  return `<nav class="lean-nav" aria-label="${tr("形式化", "Formalization")}">${LEAN_NAV().map(([id, href, label]) =>
    `<a href="${href}"${id === active ? ' class="active" aria-current="page"' : ""}>${label}</a>`).join("")}</nav>`;
}

/**
 * Renders the formalization page of `route` (`#/lean/<page>/<arg>`) into `target`. `context`:
 * `resolve` (concept id → concept, for `[[id]]` links), `concepts` (id → concept), `isCurrent`
 * (false once the site has moved on to another route), `redirect` (replace the route).
 * Returns a cleanup function or null.
 */
export async function renderFormalization(target, route, context) {
  app = target;
  ctx = context;
  const [page, arg] = route.rest ?? [];
  const params = route.params;
  if (page === "paper") {
    // The former page "论文对照" is the reader's tab now.
    const next = new URLSearchParams(params);
    if (next.has("section")) { next.set("sec", next.get("section")); next.delete("section"); }
    ctx.redirect(`${READER}${next.size ? `&${next}` : ""}`);
    return null;
  }
  app.classList.toggle("app-fill", page === "graph");
  let cleanup = null;
  if (page === "graph") cleanup = await viewGraph(params);
  else if (page === "items") viewItems(params);
  else if (page === "item") viewItem(arg);
  else if (page === "files") viewFiles();
  else if (page === "src") await viewSource(arg, params);
  else viewHome();
  return () => {
    cleanup?.();
    target.classList.remove("app-fill");
  };
}
