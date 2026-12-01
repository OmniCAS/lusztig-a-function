import "katex/dist/katex.min.css";
import "./styles.css";
import { setupComments } from "./comments.js";

const renderComments = setupComments({
  host: document.querySelector('#site-comments'),
  api: import.meta.env.VITE_CHATCOMMENT_API,
  site: import.meta.env.VITE_CHATCOMMENT_SITE,
});

import {
  ancestors,
  byId,
  concepts,
  descendants,
  edgeCount,
  groupByLayer,
  kinds,
  layerById,
  layerLabel,
  layerColor,
  layers,
  search,
  sortIds,
  statuses,
  targets,
} from "./data.js";
import { caseById, casesByConcept, viewCase, viewCases } from "./cases.js";
import {
  OUTCOME_ORDER,
  OUTCOME_SHORT,
  archiveLabel,
  categories as expCategories,
  experimentById,
  experiments,
  experimentsByConcept,
  locatePath,
  outcomes,
  overviewSource,
  periodText,
  timelineSource,
} from "./experiments.js";
import { escapeHTML, renderMarkdown, renderMathText } from "./markdown.js";
import { loadWidgets } from "./widgets/load.js";
import { bookFrame, chapterSectionsHTML, chapters as bookChapters, crumbsHTML, introPage, pageHeading, pageLink, pageOfChapter, pageOfConcept, pageOfGuide, pagerHTML } from "./book.js";
import introSource from "../content/book/intro.md?raw";
import introEnglish from "../content/en/book/intro.md?raw";
import { parseHash } from "./route.js";
import { citations, paperById, paperFileUrl, paperDownloadUrl, papers, sourceRefs, sourceDisplayRefs, isPdf, paperFormat } from "./papers.js";
import { matchesQuery } from "../formalization/model.js";
import { lang, tr, setLang, applyLang } from "./i18n.js";

const overviewModules = import.meta.glob("../content/overview/*.md", {
  eager: true,
  query: "?raw",
  import: "default",
});
const overviewPages = new Map(
  Object.entries(overviewModules).map(([path, source]) => [path.split("/").at(-1).replace(/\.md$/, ""), source]),
);
// English versions of the guides (content/en/overview/<name>.md).
const englishOverviewPages = new Map(
  Object.entries(import.meta.glob("../content/en/overview/*.md", { eager: true, query: "?raw", import: "default" }))
    .map(([path, source]) => [path.split("/").at(-1).replace(/\.md$/, ""), source]),
);
const searchInput = document.querySelector("#search");
const themeButton = document.querySelector("#theme");
// The formalization pages (formalization/views.js, `#/lean/...`), when the build includes them
// (see vite.config.js); they are loaded the first time one of them is opened.
const loadFormalization = __FORMALIZATION__ ? () => import("../formalization/views.js") : null;
const NAV_CARET = '<svg class="nav-caret" viewBox="0 0 10 10" aria-hidden="true"><path d="M2 3.5 5 6.5 8 3.5" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"/></svg>';

applyLang();
document.querySelector("#tabs").innerHTML = navHTML(siteNav());
localizeChrome();
/**
 * The site's navigation: top-level entries, some with a menu. An entry's `route` (or its items'
 * routes) is the route name that marks it as the current one (see setActiveTab).
 */
function siteNav() {
  return [
    { id: "home", href: "#/", label: tr("总览", "Home"), route: "home" },
    { id: "book", href: "#/book", label: tr("正文", "Text"), route: "book" },
    { id: "concepts", label: tr("概念", "Concepts"), items: [
      { route: "list", href: "#/list", label: tr("概念检索", "Browse concepts"), hint: tr("按层级、类型、状态筛选全部概念", "All concepts, filtered by layer, kind and status") },
      { route: "results", href: "#/results", label: tr("结论总表", "Results"), hint: tr("定理、引理、猜想与例子，按可信状态分组", "Theorems, lemmas, conjectures and examples by status") },
      { route: "graph", href: "#/graph", label: tr("依赖图", "Dependency graph"), hint: tr("概念之间的完整依赖", "How the concepts depend on each other") },
    ] },
    { id: "compute", label: tr("计算", "Computation"), items: [
      { route: "cases", href: "#/cases", label: tr("案例", "Cases"), hint: tr("低秩与仿射 Hecke 代数的完整数据", "Complete data for small and affine Hecke algebras") },
      { route: "experiments", href: "#/experiments", label: tr("实验", "Experiments"), hint: tr("计算实验与证明尝试", "Computations and proof attempts") },
    ] },
    ...(loadFormalization ? [{ id: "lean", href: "#/lean", label: tr("形式化", "Lean"), route: "lean" }] : []),
    { id: "papers", href: "#/papers", label: tr("文献", "Papers"), route: "papers" },
  ];
}

/** The text of the page frame outside #app (brand, search box, buttons) in the current language. */
function localizeChrome() {
  document.querySelector(".brand-text strong").textContent = tr("Lusztig a-函数有界性", "Lusztig's a-function");
  document.querySelector(".brand-text small").textContent = tr("概念 · 证明 · Lean 形式化", "Boundedness · proof · Lean");
  searchInput.placeholder = tr("搜索概念、条目、正文…", "Search concepts, items, text…");
  document.querySelector("#tabs").setAttribute("aria-label", tr("主导航", "Main navigation"));
  const repositoryLink = document.querySelector("#project-repository");
  repositoryLink.textContent = tr("仓库", "Repository");
  repositoryLink.title = tr("GitHub 仓库（需要访问权限）", "GitHub repository (access required)");
  themeButton.title = tr("切换明暗主题", "Light / dark theme");
  const langButton = document.querySelector("#lang");
  langButton.textContent = lang === "en" ? "中" : "EN";
  langButton.title = lang === "en" ? "中文" : "English";
  langButton.lang = lang === "en" ? "zh-CN" : "en";
}

function navHTML(entries) {
  return entries.map(entry => entry.items
    ? `<div class="nav-item" data-nav="${entry.id}">
        <button type="button" class="nav-top" aria-haspopup="true" aria-expanded="false">${escapeHTML(entry.label)}${NAV_CARET}</button>
        <div class="nav-menu">${entry.items.map(item => `<a href="${item.href}" data-route="${item.route}"><strong>${escapeHTML(item.label)}</strong>${item.hint ? `<small>${escapeHTML(item.hint)}</small>` : ""}</a>`).join("")}</div>
      </div>`
    : `<div class="nav-item" data-nav="${entry.id}"><a class="nav-top" href="${entry.href}" data-route="${entry.route}">${escapeHTML(entry.label)}</a></div>`).join("");
}

function closeNavMenus(except = null) {
  for (const item of document.querySelectorAll("#tabs .nav-item.open")) {
    if (item === except) continue;
    item.classList.remove("open");
    item.querySelector(".nav-top")?.setAttribute("aria-expanded", "false");
  }
}

document.addEventListener("click", event => {
  const top = event.target.closest("#tabs button.nav-top");
  if (top) {
    const item = top.parentElement;
    closeNavMenus(item);
    const open = !item.classList.contains("open");
    item.classList.toggle("open", open);
    top.setAttribute("aria-expanded", String(open));
    return;
  }
  if (!event.target.closest("#tabs .nav-menu")) closeNavMenus();
});
document.addEventListener("keydown", event => { if (event.key === "Escape") closeNavMenus(); });

const OVERVIEW_DOCS = {
  "paper-guide": {
    file: "paper",
    get crumb() { return tr("论文导读", "The paper"); },
    get title() { return tr("论文导读：Chen–Hu 证明了什么", "The paper: what Chen–Hu proved"); },
    get subtitle() { return tr("有限秩 Coxeter 群的 a-函数有界：证明了什么、为什么重要、证明怎样展开", "The a-function of a Coxeter group of finite rank is bounded: what was proved, why it matters, and how the proof goes"); },
    get other() { return [["problem", tr("问题导读：Lusztig 最优界猜想", "The problem: Lusztig's optimal bound conjecture")], ["sharp-guide", tr("最优界的证明", "The proof of the sharp bound")]]; },
    concepts: ["chen-hu-main-theorem", "chen-hu-thm-1-4", "chen-hu-thm-1-5", "prop-3-11", "ramsey-gram", "example-5-3", "appendix-b-theorem"],
  },
  problem: {
    file: "problem",
    get crumb() { return tr("问题导读", "The problem"); },
    get title() { return tr("问题导读：Lusztig 最优界猜想", "The problem: Lusztig's optimal bound conjecture"); },
    get subtitle() { return tr("先给出完整命题，再逐个解释其中的符号", "The full statement first, then each of its symbols explained"); },
    get other() { return [["paper-guide", tr("论文导读：Chen–Hu 证明了什么", "The paper: what Chen–Hu proved")], ["sharp-guide", tr("最优界的证明", "The proof of the sharp bound")]]; },
    concepts: ["lusztig-conjecture-13-4", "nlw-candidate", "structure-constants-f", "a-function", "bound-hierarchy", "sandwich-necessary", "sandwich-open-question"],
  },
  "sharp-guide": {
    file: "sharp",
    get crumb() { return tr("最优界的证明", "The sharp bound"); },
    get title() { return tr("最优界的证明：Conjecture 13.4 是怎样证明的", "The sharp bound: how Conjecture 13.4 is proved"); },
    get subtitle() { return tr("从一个达到最大次数的闭系数出发，经过路径、锥与边界根，压缩到一个有限抛物子群", "From a closed coefficient of maximal degree, through paths, cones and boundary roots, down to a finite parabolic subgroup"); },
    get other() { return [["problem", tr("问题导读：Lusztig 最优界猜想", "The problem: Lusztig's optimal bound conjecture")], ["paper-guide", tr("论文导读：Chen–Hu 证明了什么", "The paper: what Chen–Hu proved")], ["extensions-guide", tr("问题的延伸：推广、推论与相关猜想", "Where the problem goes next: generalizations, consequences, related conjectures")]]; },
    concepts: ["sharp-bound-theorem", "closed-coefficient", "fold-paths", "cone-boundary", "boundary-fold-roots", "boundary-simple-roots", "tang-prop-5-5", "parabolic-compression"],
  },
  "p1-p15-guide": {
    file: "p1-p15",
    get crumb() { return tr("P1–P15 在说什么", "What P1–P15 say"); },
    get title() { return tr("P1–P15 在说什么：Lusztig 的 15 条猜想", "What P1–P15 say: Lusztig's fifteen conjectures"); },
    get subtitle() { return tr("a-函数、胞腔与首项系数 γ 之间的 15 条性质：陈述已写成 Lean，没有证明", "Fifteen properties relating the a-function, cells and the leading coefficients γ: stated in Lean, not proved"); },
    get other() { return [["problem", tr("问题导读：Lusztig 最优界猜想", "The problem: Lusztig's optimal bound conjecture")], ["lean-reading", tr("怎么读 Lean 陈述", "How to read the Lean statements")], ["extensions-guide", tr("问题的延伸：推广、推论与相关猜想", "Where the problem goes next: generalizations, consequences, related conjectures")]]; },
    concepts: ["lusztig-p1-p15", "cells", "a-function", "kl-basis", "kl-structure-constants", "asymptotic-ring-j", "lowest-two-sided-cell", "bar-involution"],
  },
  "lean-reading": {
    file: "lean-reading",
    get crumb() { return tr("怎么读 Lean 陈述", "Reading the Lean statements"); },
    get title() { return tr("怎么读 Lean 陈述", "How to read the Lean statements"); },
    get subtitle() { return tr("写给不读 Lean 的数学家：一条陈述怎样读成数学，哪些部分需要人来读和信任", "For mathematicians who do not read Lean: how a statement reads as mathematics, and which parts a human has to read and trust"); },
    get other() { return [["sharp-guide", tr("最优界的证明", "The proof of the sharp bound")], ["paper-guide", tr("论文导读：Chen–Hu 证明了什么", "The paper: what Chen–Hu proved")]]; },
    concepts: ["lusztig-conjecture-13-4", "hecke-algebra", "structure-constants-f", "weight-function", "coxeter-system", "nlw-candidate", "boundedness-property"],
  },
  "own-results": {
    file: "own-results",
    get crumb() { return tr("本项目自己的结果", "Our own results"); },
    get title() { return tr("本项目自己的结果：哪些是新的，可靠到什么程度", "Our own results: what is new, and how reliable it is"); },
    get subtitle() { return tr("形式化之外 LeanProver 得到的东西：一个更短的证明、两个反例、一处前提的补全、几条推广；每一条的可靠程度与文献核查", "What LeanProver obtained beyond the formalization: a shorter proof, two counterexamples, a missing premise, a few generalizations; the reliability of each and the literature check"); },
    get other() { return [["sharp-guide", tr("最优界的证明", "The proof of the sharp bound")], ["p1-p15-guide", tr("P1–P15 在说什么：Lusztig 的 15 条猜想", "What P1–P15 say: Lusztig's fifteen conjectures")], ["extensions-guide", tr("问题的延伸：推广、推论与相关猜想", "Where the problem goes next: generalizations, consequences, related conjectures")]]; },
    concepts: ["boundary-simple-roots", "tang-prop-5-5", "lusztig-p1-p15", "sandwich-necessary", "sandwich-open-question", "lowest-two-sided-cell", "cone-types"],
  },
  "extensions-guide": {
    file: "extensions",
    get crumb() { return tr("问题的延伸", "Where the problem goes next"); },
    get title() { return tr("问题的延伸：推广、推论与相关猜想", "Where the problem goes next: generalizations, consequences, related conjectures"); },
    get subtitle() { return tr("最优界之后：能证明的推广（未形式化）、变成无条件的结论、相关的已有猜想，以及我们提出的猜想", "After the sharp bound: generalizations that can be proved (not formalized), results that are now unconditional, related conjectures, and conjectures of our own"); },
    get other() { return [["sharp-guide", tr("最优界的证明", "The proof of the sharp bound")], ["p1-p15-guide", tr("P1–P15 在说什么：Lusztig 的 15 条猜想", "What P1–P15 say: Lusztig's fifteen conjectures")]]; },
    concepts: ["sharp-bound-theorem", "lowest-two-sided-cell", "lusztig-p1-p15", "asymptotic-ring-j", "cone-types", "sandwich-necessary", "intersecting-invariant", "open-directions"],
  },
};

const app = document.querySelector("#app");
const siteName = () => tr("Lusztig a-函数有界性", "Boundedness of Lusztig's a-function");

const resolve = (id) => {
  if (byId.has(id)) return byId.get(id);
  if (caseById.has(id)) return { ...caseById.get(id), href: `#/case/${id}` };
  const entry = experimentById.get(id);
  if (entry) return { title: entry.title, summary: tr(`实验 · ${OUTCOME_SHORT[entry.outcome]}`, `Experiment · ${OUTCOME_SHORT[entry.outcome]}`), href: `#/exp/${id}` };
};
const renderCache = new Map();
function rendered(concept) {
  const key = `${lang}:${concept.id}`;
  if (!renderCache.has(key)) {
    renderCache.set(key, renderMarkdown(concept.body, resolve));
  }
  return renderCache.get(key);
}

const statusOf = (concept) => concept.status ?? "classical";
const summaryHTML = concept => escapeHTML(concept.summary);

const STATEMENT_KINDS = new Set(["theorem", "lemma", "conjecture", "problem", "result", "example", "idea"]);
const STATUS_ORDER = [
  "conjecture",
  "paper",
  "literature",
  "preprint-verified",
  "project-proved",
  "project-evidence",
  "idea",
  "classical",
].filter(status => statuses[status]);

function parseRoute() {
  return parseHash(location.hash);
}

function navigate(hash, replace = false) {
  if (replace) {
    history.replaceState(null, "", hash);
    render();
  } else {
    location.hash = hash;
  }
}

function layerBadge(layerId) {
  const layer = layerById.get(layerId);
  return `<span class="badge layer" style="--c:${layerColor(layerId)}">${layerLabel(layerId)} · ${escapeHTML(layer.title)}</span>`;
}
function kindBadge(kind) {
  return `<span class="badge kind">${escapeHTML(kinds[kind] ?? ({ problem: tr("问题", "Problem"), explanation: tr("解释", "Explanation") })[kind] ?? kind)}</span>`;
}
function statusBadge(concept) {
  const status = statusOf(concept);
  return `<span class="badge status status-${status}">${escapeHTML(statuses[status] ?? status)}</span>`;
}
function conceptLink(concept) {
  return `<a class="concept-link" href="#/c/${concept.id}" title="${escapeHTML(concept.summary)}" style="--c:${layerColor(concept.layer)}">${escapeHTML(concept.title)}</a>`;
}
function conceptCard(concept) {
  return `
    <a class="card concept-card" href="#/c/${concept.id}" style="--c:${layerColor(concept.layer)}">
      <div class="card-head"><strong>${escapeHTML(concept.title)}</strong></div>
      <div class="card-en">${escapeHTML(concept.alt)}</div>
      <p>${summaryHTML(concept)}</p>
      <div class="badges">${kindBadge(concept.kind)}${statusBadge(concept)}<span class="badge muted">${tr(`依赖 ${concept.deps.length} · 被引用 ${concept.dependents.length}`, `Uses ${concept.deps.length} · used by ${concept.dependents.length}`)}</span></div>
    </a>`;
}

function sourceItems(concept) {
  return sourceDisplayRefs(concept).map((ref) => {
    const text = escapeHTML(ref.text);
    if (ref.paper?.file) {
      const page = sourceLocation(ref);
      return `<a class="source-link" href="#/c/${concept.id}?paper=${ref.paper.id}${ref.page ? `&p=${ref.page}` : ""}${ref.sourceId ? `&source=${encodeURIComponent(ref.sourceId)}` : ""}" title="${tr(`在右侧打开原文：${escapeHTML(ref.paper.title)}`, `Open the source on the right: ${escapeHTML(ref.paper.title)}`)}">${text}${page}</a>`;
    }
    if (ref.paper) return `<a class="source-link plain" href="#/paper/${ref.paper.id}" title="${escapeHTML(ref.paper.title)}">${text}</a>`;
    return text;
  });
}

function paperCite(paper) {
  // The site's own paper has a Chinese and an English label (cite: [zh, en]).
  return escapeHTML((paper.own ? tr(paper.cite[0], paper.cite[1] ?? paper.cite[0]) : paper.cite[0]) ?? paper.id);
}

/** A citation label ("附录 B", "式 (1.2)") in the current language. */
const refLabel = label => (lang === "en"
  ? String(label ?? "").replace(/附录\s*/g, "Appendix ").replace(/式\s*\(/g, "Eq. (")
  : String(label ?? "").replace(/^Appendix\s+/, "附录 ").replace(/^[Ee]q\.\s*\(/, "式 ("));

function refChip(paper, ref, label = ref.label ?? ref.text, active = false) {
  const page = sourceLocation(ref);
  return `<button class="ref-chip${active ? " active" : ""}" type="button" data-pdf-jump data-paper="${paper.id}" data-page="${ref.page ?? ""}" data-source="${escapeHTML(ref.sourceId ?? "")}">${escapeHTML(refLabel(label))}${page}</button>`;
}

function sourceLocation(ref) {
  if (ref.page) return `<span class="page-tag">p.${ref.page}</span>`;
  return ref.anchor ? `<span class="page-tag">L${ref.anchor.startLine}–${ref.anchor.endLine}</span>` : "";
}

function showPdf(paperId, page, sourceId) {
  const paper = paperById.get(paperId);
  const frame = app.querySelector(".pdf-frame");
  if (!paper?.file || !frame) return false;
  const holder = document.createElement("div");
  holder.innerHTML = readerContent(paper, page, sourceId);
  const next = holder.firstElementChild;
  frame.replaceWith(next);
  loadPaperReaders();
  loadPdfFrames();
  updatePdfLocation(paperId, page, sourceId);
  return true;
}

function updatePdfLocation(paperId, page, sourceId) {
  const paper = paperById.get(paperId);
  for (const chip of app.querySelectorAll("[data-pdf-jump]")) {
    chip.classList.toggle("active", chip.dataset.paper === paperId && (Number(chip.dataset.page) || null) === page && (chip.dataset.source || "") === (sourceId || ""));
  }
  const title = app.querySelector("[data-pane-title]");
  if (title) title.innerHTML = `<strong>${paperCite(paper)}</strong> <span>${escapeHTML(paper.title)}</span>`;
  const external = app.querySelector("[data-pane-open]");
  if (external) external.href = paperFileUrl(paper, page);
  const download = app.querySelector("[data-paper-download]");
  if (download) { download.href = paperDownloadUrl(paper); download.textContent = tr(`下载 ${paperFormat(paper)}`, `Download ${paperFormat(paper)}`); }
  const full = app.querySelector("[data-pane-full]");
  if (full) full.href = paperRoute(paper, page, sourceId);
  const route = parseRoute();
  const params = new URLSearchParams(route.params);
  if (route.name === "c") params.set("paper", paperId);
  if (sourceId) params.set("source", sourceId);
  else params.delete("source");
  if (page) params.set("p", page);
  else params.delete("p");
  history.replaceState(null, "", `#/${route.name}/${route.arg}?${params}`);
}

function paperRoute(paper, page, sourceId) {
  const params = new URLSearchParams();
  if (page) params.set("p", page);
  if (sourceId) params.set("source", sourceId);
  return `#/paper/${paper.id}${params.size ? `?${params}` : ""}`;
}

function readerContent(paper, page) {
  return `<section class="pdf-frame" data-paper-reader="${paper.id}" data-page="${page || ""}" aria-label="${escapeHTML(paper.title)}"><p class="paper-status" role="status">${tr("正在读取原文…", "Loading the source…")}</p></section>`;
}

// A copy of the site can lack a paper's PDF (see README); a missing one would be answered with the
// site's own page and show the site inside the reader. The frame gets its address only after the
// file has been found to be a PDF.
const pdfChecks = new Map();
function pdfAvailable(paper) {
  if (!pdfChecks.has(paper.id)) {
    pdfChecks.set(paper.id, fetch(paperFileUrl(paper).split("#")[0], { method: "HEAD", cache: "no-store" })
      .then(response => response.ok && /^application\/pdf\b/.test(response.headers.get("content-type") || ""))
      .catch(() => false));
  }
  return pdfChecks.get(paper.id);
}

function missingPdf(paper) {
  const holder = document.createElement("div");
  const external = paper.url
    ? tr(`可以在 <a href="${escapeHTML(paper.url)}" target="_blank" rel="noopener">${paper.url.includes("arxiv.org") ? "arXiv" : "出版方"} ↗</a> 阅读。`,
      ` It can be read at <a href="${escapeHTML(paper.url)}" target="_blank" rel="noopener">${paper.url.includes("arxiv.org") ? "arXiv" : "the publisher"} ↗</a>.`)
    : "";
  holder.innerHTML = `<section class="pdf-frame pdf-missing" aria-label="${escapeHTML(paper.title)}"><p>${tr("这份站点副本没有原文的 PDF 文件（论文 PDF 不放进 Git，用 <code>npm run papers</code> 复制进来，见 README）。", "This copy of the site does not have the PDF of the source (the papers' PDFs are not kept in Git; copy them in with <code>npm run papers</code>, see the README).")}${external}</p></section>`;
  return holder.firstElementChild;
}

// The continuous reader of the paper on screen (src/paper-reader.js), if any.
let paperReader = null;

function closePaperReader() {
  paperReader?.instance.destroy();
  paperReader = null;
}

/** Mounts the continuous reader on `[data-paper-reader]`, once the PDF is known to exist. */
function loadPaperReaders() {
  const host = app.querySelector("[data-paper-reader]");
  if (!host || paperReader?.host === host) return;
  closePaperReader();
  const paper = paperById.get(host.dataset.paperReader);
  if (!paper) return;
  const entry = { host, paper, instance: { destroy() {}, goTo() {} } };
  paperReader = entry;
  pdfAvailable(paper).then(async available => {
    if (paperReader !== entry || !host.isConnected) return;
    if (!available) { host.replaceWith(missingPdf(paper)); paperReader = null; return; }
    const { mountPaperReader } = await import("./paper-reader.js");
    if (paperReader !== entry || !host.isConnected) return;
    host.replaceChildren();
    entry.instance = mountPaperReader(host, {
      url: paperFileUrl(paper).split("#")[0],
      initialPage: Number(host.dataset.page) || 1,
      onPage: page => {
        updatePdfLocation(paper.id, page, null);
        showOnPage(paper, page);
      },
      onOriginal: page => window.open(paperFileUrl(paper, page), "_blank", "noopener"),
    });
    showOnPage(paper, Number(host.dataset.page) || 1);
  });
}

/** The box "on this page" beside the reader: concepts citing the page and Lean items on it. */
function showOnPage(paper, page) {
  const box = app.querySelector("[data-on-page]");
  if (!box) return;
  const concepts = (citations.get(paper.id) ?? []).filter(({ refs }) => refs.some(ref => ref.page === page));
  const lean = formalizationPaper?.id === paper.id ? formalizationPaper.items.filter(entry => entry.page === page) : [];
  box.innerHTML = `
    <h4>${tr(`第 ${page} 页上`, `On page ${page}`)}</h4>
    ${concepts.length || lean.length ? `<ul>
      ${concepts.map(({ concept }) => `<li><a href="#/c/${concept.id}" class="concept-link" style="--c:${layerColor(concept.layer)}">${escapeHTML(concept.title)}</a></li>`).join("")}
      ${lean.map(entry => `<li><span class="badge status status-p-${entry.status}">${escapeHTML(PAPER_STATUS[entry.status]?.[0] ?? entry.status)}</span> ${escapeHTML(entry.label)}${entry.items.length ? ` · ${entry.items.map(item => `<a href="#/lean/item/${item.id}">${escapeHTML(item.title)}</a>`).join(" · ")}` : ""}</li>`).join("")}
    </ul>` : `<p class="muted-text">${tr("这一页没有登记的概念或条目。", "Nothing registered on this page.")}</p>`}`;
}

function loadPdfFrames() {
  for (const frame of app.querySelectorAll("iframe.pdf-frame[data-src]")) {
    const paper = paperById.get(frame.dataset.paper);
    if (!paper) continue;
    pdfAvailable(paper).then(available => {
      if (!frame.isConnected || !frame.dataset.src) return;
      if (available) {
        frame.src = frame.dataset.src;
        frame.removeAttribute("data-src");
      } else frame.replaceWith(missingPdf(paper));
    });
  }
}


let teardown = null;
let renderToken = 0;

function setActiveTab(name) {
  closeNavMenus();
  // A hover menu stays open under the pointer after a click on one of its entries; hide it until
  // the pointer leaves.
  for (const item of document.querySelectorAll("#tabs .nav-item:hover")) {
    item.classList.add("nav-rest");
    item.addEventListener("mouseleave", () => item.classList.remove("nav-rest"), { once: true });
  }
  for (const link of document.querySelectorAll("#tabs [data-route]")) link.classList.toggle("active", link.dataset.route === name);
  for (const item of document.querySelectorAll("#tabs .nav-item")) item.classList.toggle("active", Boolean(item.querySelector(`[data-route="${name}"]`)));
}

function viewHome() {
  const statusCounts = new Map();
  for (const concept of concepts) {
    const status = statusOf(concept);
    statusCounts.set(status, (statusCounts.get(status) ?? 0) + 1);
  }
  const statementCount = concepts.filter((concept) => STATEMENT_KINDS.has(concept.kind)).length;
  const openCount = concepts.filter((concept) => statusOf(concept) === "conjecture").length;

  const certifiedTotal = formalization.source?.certifiedTargets ?? formalizationItems.reduce((total, item) => total + item.certified.length, 0);
  const hero = renderMarkdown(
    [
      tr("对有限秩 Coxeter 系统 \\((W,S)\\) 与正权函数 \\(L\\)，带权 Hecke 代数中 \\(T_xT_y=\\sum_z f_{x,y,z}T_z\\)。",
        "For a Coxeter system \\((W,S)\\) of finite rank and a positive weight function \\(L\\), the weighted Hecke algebra has \\(T_xT_y=\\sum_z f_{x,y,z}T_z\\)."),
      tr("Lusztig 猜想（Conjecture 13.4）：所有 \\(f_{x,y,z}\\) 的 \\(v\\)-次数都不超过 \\(N_L(W)=\\max_{I\\ \\text{球形}}L(w_I)\\)，从而 a-函数以 \\(N_L(W)\\) 为界。",
        "Lusztig's conjecture (Conjecture 13.4): every \\(f_{x,y,z}\\) has \\(v\\)-degree at most \\(N_L(W)=\\max_{I\\ \\text{spherical}}L(w_I)\\), so the a-function is bounded by \\(N_L(W)\\)."),
      tr("Chen–Hu 证明了存在某个一致界 \\(N'_L(W)\\)（因此 a-函数有界），但 \\(N'_L(W)\\) 可能严格大于 \\(N_L(W)\\)（Example 5.3）。",
        "Chen–Hu proved that some uniform bound \\(N'_L(W)\\) exists (so the a-function is bounded), but \\(N'_L(W)\\) can be strictly larger than \\(N_L(W)\\) (Example 5.3)."),
      ...(formalizationItems.length ? [tr(`本站的 Lean 形式化证明了三组结论，由 comparator 核验（共 ${certifiedTotal} 条陈述，包括论文的主要中间结论）：(1) Chen–Hu 的 Theorem 1.3；(2) Lusztig 的 Conjecture 13.4：\\(N_L(W)\\) 是界，而且是最小的界，证明沿用 Qiyue Tang 的预印本（尚未经同行评审），其中 Lemma 4.5 到 Theorem 5.4 一段换成了形式化中找到的更短的直接归纳（这一段里 Proposition 4.6、5.1 与 Theorem 5.4 的陈述也由它证明并认证，Tang 对它们的证明没有形式化）；(3) Kazhdan–Lusztig 基的存在唯一性、Lusztig 的 Lemma 13.5，以及 \\(a(z)\\le N_L(W)\\)，等号对某个 \\(z\\) 取到。(2) 和依赖它的 \\(a(z)\\le N_L(W)\\) 目前由这份机器验证的证明确认，还不是文献中的定论。此外，Lusztig 的猜想 P1–P15 已写成 Lean 陈述，没有证明；经 comparator 认证的是它们依赖的数据（Kazhdan–Lusztig 基、\\(h_{x,y,z}\\)、\\(a\\)）存在且唯一、书里的 13 条基本事实，以及 Lusztig 由 \\(\\tilde P\\)、P1、P2、P3 推出 P4–P14 的推导（蕴含关系，前提本身没有证明）。[怎么读 Lean 陈述](#/lean-reading)`,
        `The Lean formalization of this site proves three groups of results, checked by comparator (${certifiedTotal} statements in all, including the main intermediate results of the paper): (1) Chen–Hu's Theorem 1.3; (2) Lusztig's Conjecture 13.4: \\(N_L(W)\\) is a bound and the least one, by a proof that follows Qiyue Tang's preprint (not yet refereed), with its Lemma 4.5 to Theorem 5.4 replaced by a shorter direct induction found during the formalization (the statements of Propositions 4.6, 5.1 and Theorem 5.4 in that part are also proved by it and certified; Tang's proofs of them are not formalized); (3) existence and uniqueness of the Kazhdan–Lusztig basis, Lusztig's Lemma 13.5, and \\(a(z)\\le N_L(W)\\), with equality for some \\(z\\). (2), and \\(a(z)\\le N_L(W)\\) which depends on it, are confirmed by this machine-checked proof; they are not yet settled in the literature. In addition, Lusztig's conjectures P1–P15 are written as Lean statements, without proofs; comparator certifies that the data they depend on (the Kazhdan–Lusztig basis, \\(h_{x,y,z}\\), \\(a\\)) exists and is unique, the 13 basic facts of the book, and Lusztig's deductions of P4–P14 from \\(\\tilde P\\), P1, P2, P3 (implications; the premises themselves are not proved). [How to read the Lean statements](#/lean-reading)`)] : []),
    ].join("\n\n"),
    resolve,
  ).html;

  const grouped = groupByLayer(concepts);
  const countOf = new Map(grouped.map(({ layer, items }) => [layer.id, items.length]));
  const upstream = new Map(layers.map((layer) => [layer.id, new Map()]));
  for (const concept of concepts) {
    for (const dep of concept.deps) {
      const from = byId.get(dep).layer;
      if (from === concept.layer) continue;
      const counts = upstream.get(concept.layer);
      counts.set(from, (counts.get(from) ?? 0) + 1);
    }
  }

  const flowBox = (layerId) => {
    const layer = layerById.get(layerId);
    const ups = [...upstream.get(layerId).entries()]
      .sort((a, b) => a[0].localeCompare(b[0]))
      .map(([from, n]) => `${layerLabel(from)}×${n}`)
      .join(" ");
    return `
      <button class="flow-box" data-scroll="m-${layerId}" style="--c:${layerColor(layerId)}">
        <span class="flow-id">${layerLabel(layerId)}</span>
        <strong>${escapeHTML(layer.title)}</strong>
        <span class="flow-count">${tr(`${countOf.get(layerId) ?? 0} 个概念`, `${countOf.get(layerId) ?? 0} concepts`)}</span>
        ${ups ? `<span class="flow-up">${tr(`引用 ${ups}`, `Uses ${ups}`)}</span>` : `<span class="flow-up">${tr("基础", "Foundation")}</span>`}
      </button>`;
  };
  const flowColumns = [["L0"], ["L1"], ["L2", "L3"], ["L4"], ["L5", "L6"], ["L7"]];
  const flow = flowColumns
    .map((column) => `<div class="flow-col">${column.map(flowBox).join("")}</div>`)
    .join('<div class="flow-arrow">→</div>');

  const keyRows = targets
    .map((target) => {
      const concept = byId.get(target.id);
      return `
        <a class="key-row" href="#/c/${target.id}" style="--c:${layerColor(concept.layer)}">
          <span class="key-title">${escapeHTML(target.title)}</span>
          <span class="key-badges">${statusBadge(concept)}</span>
          <span class="key-sum">${summaryHTML(concept)}</span>
          <span class="key-meta">${layerLabel(concept.layer)} · ${tr(`前置 ${ancestors(target.id).size}`, `${ancestors(target.id).size} prerequisites`)}</span>
        </a>`;
    })
    .join("");

  const modules = grouped
    .map(
      ({ layer, items }) => `
      <section class="module" id="m-${layer.id}" style="--c:${layerColor(layer.id)}">
        <header class="module-head">
          <span class="layer-id">${layerLabel(layer.id)}</span>
          <div>
            <h2>${escapeHTML(layer.title)} <small>${tr(`${items.length} 个概念`, `${items.length} concepts`)}</small></h2>
            <p>${escapeHTML(layer.summary)}</p>
          </div>
          <a class="module-link" href="#/list?layer=${layer.id}">${tr("卡片视图", "Card view")}</a>
        </header>
        <div class="module-rows">
          ${items
            .map(
              (item) => `
            <a class="row" href="#/c/${item.id}">
              <span class="row-title">${escapeHTML(item.title)}</span>
              <span class="row-tags"><span class="tag">${escapeHTML(kinds[item.kind] ?? item.kind)}</span><span class="dot status-${statusOf(item)}" title="${escapeHTML(statuses[statusOf(item)])}"></span></span>
              <span class="row-sum">${summaryHTML(item)}</span>
            </a>`,
            )
            .join("")}
        </div>
      </section>`,
    )
    .join("");

  const legend = Object.entries(statuses)
    .map(
      ([key, label]) =>
        `<a class="legend-entry" href="#/results?status=${key}"><span class="dot status-${key}"></span>${escapeHTML(label)} <small>${statusCounts.get(key) ?? 0}</small></a>`,
    )
    .join("");

  const entry = (href, label, title, text) => `
    <a class="doc-entry" href="${href}">
      <span class="doc-entry-label">${label}</span>
      <strong>${escapeHTML(title)}</strong>
      <div class="doc-entry-text">${inlineMath(text)}</div>
    </a>`;
  const entriesClass = Object.keys(formalizationConcepts).length ? "doc-entries six" : "doc-entries five";
  const certifiedCount = formalization.source?.certifiedTargets ?? formalizationItems.reduce((total, item) => total + item.certified.length, 0);
  const formalPaper = (formalizationPaper?.items ?? []).filter(entry => ["certified", "proved", "definition"].includes(entry.status)).length;
  const formalizable = (formalizationPaper?.items ?? []).filter(entry => entry.status !== "informal").length;
  const leanStats = formalizationItems.length ? `
            <div class="stat-lean"><dt>${certifiedCount}</dt><dd>${tr("Lean 认证命题", "Lean-certified statements")}</dd></div>
            <div class="stat-lean"><dt>${formalPaper}/${formalizable}</dt><dd>${tr("论文条目已形式化", "Paper items formalized")}</dd></div>` : "";
  const entries = `
    <section class="${entriesClass}">
      ${entry(
        "#/paper-guide",
        tr("论文导读", "The paper"),
        tr("Chen–Hu 证明了什么", "What Chen–Hu proved"),
        tr("Inventiones 2026：每个有限秩正权 Coxeter 群都有一致界 \\(N'_L(W)\\)，因而 a-函数有界。证明分六步：删除展开 → chamber 与墙 → 相交集 → 归纳修复（Theorem 1.4）→ Ramsey–Gram（Theorem 1.5）→ Theorem 1.3。",
          "Inventiones 2026: every Coxeter group of finite rank with a positive weight function has a uniform bound \\(N'_L(W)\\), so the a-function is bounded. The proof has six steps: deletion expansion → chambers and walls → intersecting sets → inductive repair (Theorem 1.4) → Ramsey–Gram (Theorem 1.5) → Theorem 1.3."),
      )}
      ${entry(
        "#/problem",
        tr("问题导读", "The problem"),
        tr("Lusztig 猜想说的是什么", "What Lusztig's conjecture says"),
        tr("Conjecture 13.4：对所有 \\(x,y,z\\)，\\(\\deg f_{x,y,z}\\le N_L(W)=\\max_I L(w_I)\\)。先给出完整命题，再逐个解释 Hecke 代数、结构常数、球形子集、\\(w_I\\) 与 a-函数。",
          "Conjecture 13.4: for all \\(x,y,z\\), \\(\\deg f_{x,y,z}\\le N_L(W)=\\max_I L(w_I)\\). The full statement first, then the Hecke algebra, the structure constants, spherical subsets, \\(w_I\\) and the a-function, one at a time."),
      )}
      ${entry(
        "#/sharp-guide",
        tr("最优界的证明", "The sharp bound"),
        tr("Conjecture 13.4 是怎样证明的", "How Conjecture 13.4 is proved"),
        tr("闭系数与最短的 \\(y\\) → 折叠路径与锥 → 边界根都是折叠根 → 边界根都是单根（本站的短论证）→ \\(y=u\\,w_J\\) → 抛物压缩，得到 \\(D\\le N_L(W)\\)。沿用 Tang 的预印本，每一步都由 Lean 验证。",
          "Closed coefficients and the shortest \\(y\\) → fold paths and cones → boundary roots are fold roots → boundary roots are simple (the short argument of this site) → \\(y=u\\,w_J\\) → parabolic compression, giving \\(D\\le N_L(W)\\). It follows Tang's preprint; every step is verified in Lean."),
      )}
      ${entry(
        "#/own-results",
        tr("本项目的结果", "Our own results"),
        tr("形式化之外，哪些是新的", "What is new beyond the formalization"),
        tr("Tang 的 Proposition 5.5 的一个更短的证明（Lean 认证）；Lusztig 的辅助命题 \\(\\tilde P\\) 在不等参数时的反例；书中 §14.13 少列的前提 P7；局部最优界、任意秩等推广。每一条注明可靠程度与文献核查的结果。",
          "A shorter proof of Tang's Proposition 5.5 (certified in Lean); counterexamples to Lusztig's auxiliary statement \\(\\tilde P\\) for unequal parameters; the premise P7 missing from §14.13 of the book; generalizations such as the local sharp bound and arbitrary rank. Each item with its reliability and the result of a literature check."),
      )}
      ${entry(
        "#/cases",
        tr("案例", "Cases"),
        tr("低秩 Hecke 代数实算", "Hecke algebras of small rank, computed"),
        tr("\\(A_2,B_2,G_2,A_3\\) 与仿射 \\(\\tilde A_1,\\tilde A_2,\\tilde C_2\\)：结构常数 \\(f_{x,y,z}\\)、KL 多项式、\\(h_{x,y,z}\\)、a-函数、胞腔与 sandwich 条件的完整数据，含不等参数例子。",
          "\\(A_2,B_2,G_2,A_3\\) and the affine \\(\\tilde A_1,\\tilde A_2,\\tilde C_2\\): complete data for the structure constants \\(f_{x,y,z}\\), KL polynomials, \\(h_{x,y,z}\\), the a-function, cells and the sandwich condition, including examples with unequal parameters."),
      )}
      ${entry(
        "#/experiments",
        tr("实验", "Experiments"),
        tr("我们算了什么", "What we computed"),
        tr(`${experiments.length} 项计算实验与证明尝试：Example 5.3 全权函数最优界证书；秩 4、有限标号 \\(\\le23\\) 共 6,270,858 类无 sandwich 反例；大标号尾部仍有 9,924 个义务未证。`,
          `${experiments.length} computations and proof attempts: a certificate of the optimal bound for every weight function in Example 5.3; no sandwich counterexample among 6,270,858 classes of rank 4 with finite labels \\(\\le23\\); 9,924 obligations in the tail of large labels are still unproved.`),
      )}
      ${formalizationEntry(entry)}
    </section>`;

  app.innerHTML = `
    <div class="page home-grid">
      <aside class="module-nav">
        <nav>
          <button data-scroll="top">${tr("问题与核心结论", "Problem and main results")}</button>
          <button data-scroll="flow">${tr("模块脉络", "How the modules connect")}</button>
          ${grouped
            .map(
              ({ layer, items }) =>
                `<button data-scroll="m-${layer.id}" style="--c:${layerColor(layer.id)}"><i></i>${layerLabel(layer.id)} ${escapeHTML(layer.title)} <small>${items.length}</small></button>`,
            )
            .join("")}
        </nav>
        <div class="legend-box">${legend}</div>
      </aside>
      <div class="home-main">
        <section class="hero" id="top">
          <div class="hero-text">
            <p class="hero-kicker">Chen–Hu, Invent. Math. 2026 · arXiv:2503.06432</p>
            <h1>${escapeHTML(siteName())}</h1>
            <div class="hero-math">${hero}</div>
            <div class="actions">
              <a class="button primary" href="#/paper-guide">${tr("读论文导读", "Read the paper guide")}</a>
              ${loadFormalization ? `<a class="button" href="#/lean">${tr("看 Lean 形式化", "See the Lean formalization")}</a><a class="button" href="#/lean-reading">${tr("怎么读 Lean 陈述", "How to read the Lean statements")}</a>` : ""}
              <a class="button" href="#/graph">${tr("概念依赖图", "Concept dependency graph")}</a>
            </div>
          </div>
          <dl class="stats${leanStats ? " six" : ""}">
            <div><dt>${concepts.length}</dt><dd>${tr("概念", "Concepts")}</dd></div>
            <div><dt>${edgeCount}</dt><dd>${tr("依赖关系", "Dependencies")}</dd></div>
            <div><dt>${statementCount}</dt><dd>${tr("定理与结论", "Theorems and results")}</dd></div>
            <div><dt>${openCount}</dt><dd>${tr("开放猜想", "Open conjectures")}</dd></div>
            ${leanStats}
          </dl>
        </section>

        <h2 class="section-title">${tr("从这里读起", "Start here")}</h2>
        ${entries}

        <section class="key-list">${keyRows}</section>

        <section id="flow">
          <h2 class="section-title">${tr("模块脉络", "How the modules connect")}</h2>
          <p class="section-note">${tr("箭头方向即依赖方向；“引用 L1×12”表示本模块有 12 条依赖指向 L1。", "Arrows point along dependencies; “Uses L1×12” means that 12 dependencies of the module point to L1. ")}${tr("点击模块跳转到下方清单。", "Click a module to jump to its list below.")}</p>
          <div class="flow">${flow}</div>
        </section>

        ${modules}
      </div>
    </div>`;
}

function viewOverviewDoc(route) {
  const doc = OVERVIEW_DOCS[route];
  const english = lang === "en" ? englishOverviewPages.get(doc.file) : null;
  const source = english ?? overviewPages.get(doc.file) ?? "";
  const untranslated = lang === "en" && !english && source;
  const rendered = renderMarkdown(source, resolve);
  const { headings } = rendered;
  const { html, figures } = numberFigures(rendered.html);
  const main = paperById.get("chen-hu-v10");
  // A guide is the opening page of its chapter in the book.
  const page = pageOfGuide(route);
  const text = `
      <article class="article">
        ${page ? crumbsHTML(page) : `<div class="crumbs"><a href="#/">${tr("总览", "Home")}</a> › ${doc.crumb}</div>`}
        <h1>${page ? pageHeading(page) : escapeHTML(doc.title)}</h1>
        <p class="lead doc-subtitle">${escapeHTML(doc.subtitle)}</p>
        ${untranslated ? '<p class="untranslated">This page has not been translated into English yet; the text below is the Chinese original.</p>' : ""}
        <div class="prose">${html || `<p class="muted-text">${tr("正文撰写中。", "This page is being written.")}</p>`}</div>
        ${page ? chapterSectionsHTML(page.chapter) : ""}
        ${page ? pagerHTML(page) : ""}
      </article>`;
  const aside = `
      <aside class="aside book-right">
        <section class="panel">
          <h4>${tr("本页提纲", "On this page")}</h4>
          <ol class="toc">${headings.map((h) => `<li><button data-scroll="${h.id}">${escapeHTML(h.text)}</button></li>`).join("")}</ol>
        </section>
        ${figuresPanel(figures)}
        <section class="panel">
          <h4>${tr("相关页面", "Related pages")}</h4>
          <ul class="exp-mini">
            ${doc.other.map(([route, label]) => pageOfGuide(route) ? `<li>${pageLink(pageOfGuide(route))}</li>` : `<li><a href="#/${route}">${escapeHTML(label)}</a></li>`).join("")}
            ${main?.file ? `<li><a href="#/paper/${main.id}">${tr(`${escapeHTML(main.cite[0])} 原文`, `${escapeHTML(main.cite[0])}, the original`)}</a></li>` : ""}
            <li><a href="#/experiments">${tr("计算实验与证明尝试", "Computations and proof attempts")}</a></li>
          </ul>
        </section>
        <section class="panel">
          <h4>${tr("核心概念", "Key concepts")}</h4>
          <div class="chips">${doc.concepts.filter((id) => byId.has(id)).map((id) => conceptLink(byId.get(id))).join("")}</div>
        </section>
        ${route === "p1-p15-guide" && loadFormalization ? `
        <section class="panel">
          <h4>${tr("Lean 形式化", "Lean formalization")} <a class="how-to-read" href="#/lean-reading">${tr("怎么读？", "How to read this")}</a></h4>
          <ul class="exp-mini">
            <li><a href="#/lean/item/conj-p-statement">${tr("Conjectures 14.2 的陈述（未证）", "The statement of Conjectures 14.2 (not proved)")}</a></li>
            <li><a href="#/lean/item/cells-kl-data">${tr("Kazhdan–Lusztig 数据：存在且唯一（认证）", "The Kazhdan–Lusztig datum: exists and is unique (certified)")}</a></li>
            <li><a href="#/lean/item/conj-p-reduction">${tr("归约 14.4–14.14：全部推导已证明（认证，蕴含关系）", "The reduction 14.4–14.14: all deductions proved (certified; implications)")}</a></li>
            <li><a href="#/lean/item/conj-p-tilde">${tr("辅助命题 P̃（一般不成立）", "The auxiliary statement P̃ (does not hold in general)")}</a></li>
          </ul>
        </section>` : ""}
        ${route === "sharp-guide" && loadFormalization ? `
        <section class="panel">
          <h4>${tr("Lean 形式化", "Lean formalization")}</h4>
          <ul class="exp-mini">
            <li><a href="#/lean/item/sharp-bound">${tr("Conjecture 1.1 的认证命题与证明要点", "The certified statements of Conjecture 1.1 and the proof outline")}</a></li>
            <li><a href="#/lean/item/sharp-simple">${tr("短论证的 Lean 条目", "The Lean item of the short argument")}</a></li>
            <li><a href="#/lean/graph?focus=sharp-bound">${tr("最优界的条目依赖图", "Item dependency graph of the sharp bound")}</a></li>
            <li><a href="#/lean-reading">${tr("怎么读 Lean 陈述", "How to read the Lean statements")}</a></li>
          </ul>
        </section>` : ""}
        ${route === "paper-guide" && formalizationPaper ? `
        <section class="panel">
          <h4>${tr("Lean 形式化", "Lean formalization")}</h4>
          <ul class="exp-mini">
            <li><a href="#/lean">${tr("形式化总览：定理、证明路线、覆盖情况", "Formalization overview: theorems, proof route, coverage")}</a></li>
            <li><a href="#/paper/${formalizationPaper.id}?side=lean">${tr(`边读原文边对照（${formalizationPaper.items.length} 个编号条目）`, `Read the paper side by side (${formalizationPaper.items.length} numbered items)`)}</a></li>
            <li><a href="#/lean/graph?focus=thm-1-3">${tr("主定理的条目依赖图", "Item dependency graph of the main theorem")}</a></li>
            <li><a href="#/lean-reading">${tr("怎么读 Lean 陈述", "How to read the Lean statements")}</a></li>
          </ul>
        </section>` : ""}
      </aside>`;
  app.innerHTML = page ? bookFrame(page, text, aside) : `<div class="page concept-layout">${text}${aside}</div>`;
  labelFigures(app);
  revealBookToc();
}

/** The introduction of the book (#/book): the results, who proved them, how far they are verified. */
function viewBookIntro() {
  const certified = formalization.source?.certifiedTargets ?? formalizationItems.reduce((total, item) => total + item.certified.length, 0);
  let source = lang === "en" ? introEnglish : introSource;
  source = certified ? source.replaceAll("{{certified}}", String(certified)) : source.replace(/（共 \{\{certified\}\}[^）]*）|\s*\(\{\{certified\}\}[^)]*\)/g, "");
  const { html, headings } = renderMarkdown(source, resolve);
  const main = `
      <article class="article">
        ${crumbsHTML(introPage)}
        <h1>${pageHeading(introPage)}</h1>
        <div class="prose">${html}</div>
        ${pagerHTML(introPage)}
      </article>`;
  const aside = `
      <aside class="aside book-right">
        <section class="panel">
          <h4>${tr("本页提纲", "On this page")}</h4>
          <ol class="toc">${headings.map((h) => `<li><button data-scroll="${h.id}">${escapeHTML(h.text)}</button></li>`).join("")}</ol>
        </section>
      </aside>`;
  app.innerHTML = bookFrame(introPage, main, aside);
}

/** The opening page of a chapter without a guide (#/book/<id>): a short introduction and its sections. */
function viewBookChapter(id) {
  const page = pageOfChapter(id);
  if (!page) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到这一章", "Chapter not found")}</h1><p><a href="#/book">${tr("回到正文", "Back to the text")}</a></p></div>`;
    return;
  }
  if (page.chapter.guide) {
    navigate(page.chapter.href, true);
    return;
  }
  const chapter = page.chapter;
  const main = `
      <article class="article">
        ${crumbsHTML(page)}
        <h1>${pageHeading(page)}</h1>
        <div class="prose book-chapter-intro">${renderMarkdown(chapter.intro, resolve).html}</div>
        ${chapterSectionsHTML(chapter)}
        ${pagerHTML(page)}
      </article>`;
  const siblings = bookChapters.filter((other) => other.part === chapter.part);
  const aside = `
      <aside class="aside book-right">
        <section class="panel">
          <h4>${escapeHTML([chapter.part.label, chapter.part.title].filter(Boolean).join(" "))}</h4>
          <ul class="book-links">${siblings.map((other) => `<li${other === chapter ? ' class="current"' : ""}>${pageLink(pageOfChapter(other.id))}</li>`).join("")}</ul>
        </section>
      </aside>`;
  app.innerHTML = bookFrame(page, main, aside);
  revealBookToc();
}

function viewResults(params) {
  const status = params.get("status") ?? "";
  const items = concepts.filter(
    (concept) => STATEMENT_KINDS.has(concept.kind) && (!status || statusOf(concept) === status),
  );
  const groups = STATUS_ORDER.map((key) => ({
    key,
    items: items.filter((concept) => statusOf(concept) === key).sort((a, b) =>
      layers.findIndex((l) => l.id === a.layer) - layers.findIndex((l) => l.id === b.layer) || a.order - b.order,
    ),
  })).filter((group) => group.items.length);

  const chip = (key, label) =>
    `<a class="chip${status === key ? " active" : ""}" href="#/results${key ? `?status=${key}` : ""}">${escapeHTML(label)}</a>`;

  app.innerHTML = `
    <div class="page">
      <div class="page-head">
        <h1>${tr("结论总表", "Results")}</h1>
        <p class="section-note">${tr("全部定理、引理、猜想、例子与研究结论，按可信状态分组。经典结果放在最后。", "All theorems, lemmas, conjectures, examples and research results, grouped by status. Classical results come last.")}</p>
        <div class="chip-row">${chip("", tr("全部", "All"))}${STATUS_ORDER.map((key) => chip(key, statuses[key])).join("")}</div>
      </div>
      ${groups
        .map(
          (group) => `
        <section class="result-group">
          <h2 class="group-title"><span class="badge status status-${group.key}">${escapeHTML(statuses[group.key])}</span> <small>${group.items.length}</small></h2>
          <table class="result-table">
            <thead><tr><th>${tr("结论", "Result")}</th><th>${tr("层级", "Layer")}</th><th>${tr("类型", "Kind")}</th><th>${tr("内容", "Statement")}</th><th>${tr("出处", "Source")}</th></tr></thead>
            <tbody>
              ${group.items
                .map(
                  (concept) => `
                <tr>
                  <td class="col-title"><a href="#/c/${concept.id}">${escapeHTML(concept.title)}</a><div class="card-en">${escapeHTML(concept.alt)}</div></td>
                  <td><span class="layer-dot" style="--c:${layerColor(concept.layer)}">${layerLabel(concept.layer)}</span></td>
                  <td>${escapeHTML(kinds[concept.kind] ?? concept.kind)}</td>
                  <td>${summaryHTML(concept)}</td>
                  <td class="col-source">${sourceItems(concept).join("<br>")}</td>
                </tr>`,
                )
                .join("")}
            </tbody>
          </table>
        </section>`,
        )
        .join("")}
    </div>`;
}

function viewList(params) {
  const query = params.get("q") ?? "";
  const layer = params.get("layer") ?? "";
  const kind = params.get("kind") ?? "";
  const status = params.get("status") ?? "";
  const catalog = { concepts, layers };
  const availableKinds = kinds;

  const results = search(query, catalog.concepts).filter(
    (concept) =>
      (!layer || concept.layer === layer) &&
      (!kind || concept.kind === kind) &&
      (!status || statusOf(concept) === status),
  );

  const option = (value, label, current) =>
    `<option value="${value}"${value === current ? " selected" : ""}>${escapeHTML(label)}</option>`;
  // Lean items match in either language.
  const bilingual = item => ({ ...item, title: `${item.title_zh ?? ""} ${item.title_en ?? item.title}`, summary: `${item.summary_zh ?? ""} ${item.summary_en ?? item.summary ?? ""}` });
  const leanResults = query ? formalizationItems.filter(item => matchesQuery(bilingual(item), query)) : [];

  app.innerHTML = `
    <div class="page">
      <div class="filters">
        <div class="chip-row">
          <button class="chip${layer ? "" : " active"}" data-filter="layer" data-value="">${tr("全部层级", "All layers")}</button>
          ${catalog.layers
            .map(
              (item) =>
                `<button class="chip${layer === item.id ? " active" : ""}" style="--c:${layerColor(item.id)}" data-filter="layer" data-value="${item.id}">${layerLabel(item.id)} ${escapeHTML(item.title)}</button>`,
            )
            .join("")}
        </div>
        <div class="filter-row">
          <select data-filter="kind">${option("", tr("全部类型", "All kinds"), kind)}${Object.entries(availableKinds)
            .map(([key, label]) => option(key, label, kind))
            .join("")}</select>
          <select data-filter="status">${option("", tr("全部状态", "All statuses"), status)}${Object.entries(statuses)
            .map(([key, label]) => option(key, label, status))
            .join("")}</select>
          <span class="result-count">${tr(`${results.length} / ${catalog.concepts.length} 个概念`, `${results.length} / ${catalog.concepts.length} concepts`)}${leanResults.length ? tr(`，${leanResults.length} 个 Lean 条目`, `, ${leanResults.length} Lean items`) : ""}${query ? tr(`，关键词“${escapeHTML(query)}”`, `, search “${escapeHTML(query)}”`) : ""}</span>
        </div>
      </div>
      ${
        results.length
          ? groupByLayer(results)
              .map(
                ({ layer: group, items }) => `
            <section class="list-group">
              <h2 class="group-title" style="--c:${layerColor(group.id)}">${layerLabel(group.id)} · ${escapeHTML(group.title)} <small>${items.length}</small></h2>
              <div class="grid cards">${items.map(conceptCard).join("")}</div>
            </section>`,
              )
              .join("")
          : `<p class="empty">${tr("没有匹配的概念。", "No matching concepts.")}</p>`
      }
      ${leanResults.length ? `
        <section class="list-group">
          <h2 class="group-title" style="--c:#2563eb">${tr("Lean 形式化条目", "Lean formalization items")} <small>${leanResults.length}</small></h2>
          <div class="grid cards">${leanResults.map(leanCard).join("")}</div>
        </section>` : ""}
    </div>`;

  const update = (key, value) => {
    const next = new URLSearchParams(params);
    if (value) next.set(key, value);
    else next.delete(key);
    navigate(`#/list${next.toString() ? `?${next}` : ""}`, true);
  };
  app.querySelectorAll("[data-filter]").forEach((element) => {
    const key = element.dataset.filter;
    if (element.tagName === "BUTTON") {
      element.addEventListener("click", () => update(key, element.dataset.value));
    } else {
      element.addEventListener("change", () => update(key, element.value));
    }
  });
}

function paperPane(concept, paper, page, sourceId) {
  const refs = sourceRefs(concept).filter((ref) => ref.paper?.file);
  return `
      <section class="paper-pane">
        <div class="paper-pane-head">
          <div class="paper-pane-title" data-pane-title><strong>${paperCite(paper)}</strong> <span>${escapeHTML(paper.title)}</span></div>
          <div class="paper-pane-actions">
            <a data-pane-full href="${paperRoute(paper, page, sourceId)}">${tr("全屏阅读", "Full screen")}</a>
            <a data-pane-open href="${paperFileUrl(paper, page)}" target="_blank" rel="noopener">${tr("新窗口", "New window")}</a>
            <a data-paper-download href="${paperDownloadUrl(paper)}" download>${tr(`下载 ${paperFormat(paper)}`, `Download ${paperFormat(paper)}`)}</a>
            <a href="#/c/${concept.id}">${tr("关闭原文", "Close the source")}</a>
          </div>
        </div>
        <div class="paper-pane-refs">${refs
          .map((ref) => refChip(ref.paper, ref, ref.text, ref.paper.id === paper.id && ref.page === page && (ref.sourceId || "") === (sourceId || "")))
          .join("")}</div>
        ${readerContent(paper, page, sourceId)}
      </section>`;
}

/**
 * The figures of a rendered page (interactive figures and pictures): gives each an id "fig-k" and
 * returns the list for the right column ("本页的图").
 */
function numberFigures(html) {
  const figures = [];
  // One pass in document order; the static picture inside an interactive figure is not counted.
  const out = html.replace(/<figure class="widget-block"[^>]*>[\s\S]*?<\/figure>|<img src="([^"]*)" alt="([^"]*)"/g, (match, src, alt) => {
    const id = `fig-${figures.length + 1}`;
    if (match.startsWith("<figure")) {
      figures.push({ id, label: "" }); // filled from the rendered caption (labelFigures)
      return match.replace('<figure class="widget-block"', `<figure id="${id}" class="widget-block"`);
    }
    figures.push({ id, label: alt || src.split("/").at(-1) });
    return `<img id="${id}" src="${src}" alt="${alt}"`;
  });
  return { html: out, figures };
}

const figuresPanel = (figures) => figures.length ? `
        <section class="panel">
          <h4>${tr("本页的图", "Figures on this page")}</h4>
          <ol class="toc">${figures.map((f) => `<li><button data-scroll="${f.id}" data-figure="${f.id}">${escapeHTML(f.label)}</button></li>`).join("")}</ol>
        </section>` : "";

/** The labels of "本页的图": the text of each caption, without KaTeX's hidden MathML copy. */
function labelFigures(root) {
  for (const button of root.querySelectorAll("button[data-figure]")) {
    if (button.textContent.trim()) continue;
    const caption = root.querySelector(`#${button.dataset.figure} figcaption`);
    if (!caption) continue;
    const copy = caption.cloneNode(true);
    copy.querySelectorAll(".katex-mathml").forEach((node) => node.remove());
    const text = copy.textContent.replace(/^(图：|Figure: )/, "").trim();
    button.textContent = text.length > 40 ? `${text.slice(0, 40)}…` : text;
  }
}

/** Concepts as links to their sections in the book, in the order of the book. */
function sectionLinks(ids) {
  const inBook = ids.map((id) => pageOfConcept(id)).filter(Boolean).sort((a, b) => a.index - b.index);
  return `<ul class="book-links">${inBook.map((page) => `<li>${pageLink(page)}</li>`).join("")}</ul>`;
}

/** Keeps the current entry of the table of contents in view inside the left column. */
function revealBookToc() {
  const left = app.querySelector(".book-left");
  const current = left?.querySelector(".current");
  if (left && current) left.scrollTop = Math.max(0, current.offsetTop - left.clientHeight / 3);
}

function viewConcept(id, params = new URLSearchParams()) {
  const concept = byId.get(id);
  if (!concept) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到概念", "Concept not found")}</h1><p>${tr(`没有 id 为 <code>${escapeHTML(id)}</code> 的概念。`, `There is no concept with id <code>${escapeHTML(id)}</code>. `)}<a href="#/list">${tr("回到目录", "Back to the concepts")}</a></p></div>`;
    return;
  }
  const { headings } = rendered(concept);
  const { html, figures } = numberFigures(rendered(concept).html);
  const page = pageOfConcept(id);
  const closure = sortIds(ancestors(id));
  const downstream = descendants(id);

  const closureHTML = closure.length
    ? groupByLayer(closure)
        .map(
          ({ layer, items }) => `
          <div class="closure-group">
            <div class="closure-layer" style="--c:${layerColor(layer.id)}">${layerLabel(layer.id)} ${escapeHTML(layer.title)}</div>
            <div class="chips">${items.map((item) => conceptLink(item)).join("")}</div>
          </div>`,
        )
        .join("")
    : `<p class="muted-text">${tr("无前置依赖。", "No prerequisites.")}</p>`;

  const requested = paperById.get(params.get("paper") ?? "");
  const openPaper = requested?.file ? requested : null;
  const openPage = Number(params.get("p")) || null;

  const main = `
      <article class="article">
        ${page ? crumbsHTML(page) : `<div class="crumbs"><a href="#/">${tr("总览", "Home")}</a></div>`}
        <header class="concept-head" style="--c:${layerColor(concept.layer)}">
          <h1>${page ? pageHeading(page) : escapeHTML(concept.title)}</h1>
          <div class="concept-en">${escapeHTML(concept.alt)} <code>${concept.id}</code></div>
          <div class="badges">${layerBadge(concept.layer)}${kindBadge(concept.kind)}${statusBadge(concept)}<a class="badge link-badge" href="#/graph?focus=${id}">${tr("依赖图 →", "Dependency graph →")}</a></div>
          <p class="lead">${summaryHTML(concept)}</p>
          ${concept.translated ? "" : '<p class="untranslated">This page has not been translated into English yet; the text below is the Chinese original.</p>'}
        </header>
        <div class="prose">${html || `<p class="muted-text">${tr("正文撰写中。", "This page is being written.")}</p>`}</div>
        ${conceptLeanSlot(id)}
        ${page ? pagerHTML(page) : ""}
      </article>`;
  const aside = openPaper ? paperPane(concept, openPaper, openPage, params.get("source")) : `<aside class="aside book-right">
        ${
          headings.length
            ? `<section class="panel">
          <h4>${tr("本页提纲", "On this page")}</h4>
          <ol class="toc">${headings.map((h) => `<li><button data-scroll="${h.id}">${escapeHTML(h.text)}</button></li>`).join("")}</ol>
        </section>`
            : ""
        }
        ${figuresPanel(figures)}
        ${formalizationPanel(id)}
        <section class="panel">
          <h4>${tr("用到的节", "Uses")} <small>${concept.deps.length}</small></h4>
          ${concept.deps.length ? sectionLinks(concept.deps) : `<p class="muted-text">${tr("无", "None")}</p>`}
        </section>
        <section class="panel">
          <h4>${tr("被用到的节", "Used by")} <small>${concept.dependents.length}</small></h4>
          ${concept.dependents.length ? sectionLinks(concept.dependents) : `<p class="muted-text">${tr("无", "None")}</p>`}
          ${downstream.size > concept.dependents.length ? `<p class="muted-text">${tr(`间接影响 ${downstream.size} 个概念。`, `Indirectly affects ${downstream.size} concepts.`)}</p>` : ""}
        </section>
        ${relatedCasesPanel(id)}
        ${relatedExperimentsPanel(id)}
        <section class="panel">
          <h4>${tr("出处", "Sources")} <small>${tr("点击在右侧打开原文", "Click to open the source on the right")}</small></h4>
          <ul class="sources">${sourceItems(concept).map((item) => `<li>${item}</li>`).join("")}</ul>
        </section>
        <section class="panel">
          <details>
            <summary><h4>${tr("完整前置依赖", "All prerequisites")} <small>${closure.length}</small></h4></summary>
            <p class="muted-text">${tr("传递闭包，按层级与拓扑序排列。", "The transitive closure, ordered by layer and topologically.")}</p>
            ${closureHTML}
          </details>
        </section>
      </aside>`;
  app.innerHTML = bookFrame(page, main, aside, { withPaper: Boolean(openPaper) });
  fillConceptLean(id, app, app.querySelector(".aside .toc"));
  labelFigures(app);
  revealBookToc();
}

function outcomeBadge(outcome) {
  return `<span class="badge outcome outcome-${outcome}" title="${escapeHTML(outcomes[outcome])}">${OUTCOME_SHORT[outcome]}</span>`;
}

function inlineMath(text) {
  return renderMarkdown(text ?? "", resolve).html.replace(/^<p>|<\/p>\n?$/g, "");
}

// What the main page shows about the formalization module, embedded by the build when the module
// is part of the site (see vite.config.js): the index "concept id → formalization items" and the
// inventory of the formalized paper's numbered items.
const formalization = (() => {
  try { return JSON.parse(document.querySelector("#site-formalization")?.textContent ?? "{}"); }
  catch { return {}; }
})();
/** Turns every `<key>` with a sibling `<key>_en` into a getter that follows the language. */
function localizeEmbedded(value) {
  if (Array.isArray(value)) { value.forEach(localizeEmbedded); return value; }
  if (!value || typeof value !== "object") return value;
  for (const key of Object.keys(value)) {
    if (key.endsWith("_en")) continue;
    const english = value[`${key}_en`];
    if (typeof value[key] === "string" && english) {
      const chinese = value[key];
      Object.defineProperty(value, `${key}_zh`, { value: chinese, enumerable: false });
      Object.defineProperty(value, key, { get: () => (lang === "en" ? english : chinese), enumerable: true, configurable: true });
    } else localizeEmbedded(value[key]);
  }
  return value;
}
localizeEmbedded(formalization);
const formalizationConcepts = formalization.concepts ?? {};
const formalizationPaper = formalization.paper ?? null;
const formalizationItems = formalization.items ?? [];
// Concepts whose page has the section "Lean 里怎么表达" (content/lean-concepts.yaml).
const formalizationConceptLean = new Set(formalization.conceptLean ?? []);

/** Placeholder for the section "Lean 里怎么表达" of a concept, filled by fillConceptLean. */
function conceptLeanSlot(id) {
  return loadFormalization && formalizationConceptLean.has(id) ? '<div data-concept-lean></div>' : "";
}

/** Fills the placeholder in `root` with the section, from the formalization module (loaded on demand). */
function fillConceptLean(id, root, toc = null) {
  const slot = root?.querySelector("[data-concept-lean]");
  if (!slot) return;
  loadFormalization()
    .then(module => module.conceptLeanHTML(id, { resolve }))
    .then(html => {
      if (!slot.isConnected) return;
      if (!html) { slot.remove(); return; }
      slot.outerHTML = html;
      toc?.insertAdjacentHTML("beforeend", `<li><button data-scroll="lean-section">${tr("Lean 里怎么表达", "In Lean")}</button></li>`);
    })
    .catch(() => slot.remove());
}

/** Home page entry of the formalization module (empty when the module is not part of the site). */
function formalizationEntry(entry) {
  if (!Object.keys(formalizationConcepts).length) return "";
  return entry(
    "#/lean",
    tr("形式化", "Lean"),
    tr("Chen–Hu 论文的 Lean 形式化", "The Lean formalization of the Chen–Hu paper"),
    tr("Chen–Hu 的 Theorem 1.3、Lusztig 的最优界猜想与 \\(a(z)\\le N_L(W)\\) 都已写成 Lean 4，主要命题按论文的写法由 comparator 检查。按论文逐条对照，附条目的依赖图和 Lean 源码。",
      "Chen–Hu's Theorem 1.3, Lusztig's sharp bound conjecture and \\(a(z)\\le N_L(W)\\) are written in Lean 4, and the main statements, as the paper states them, are checked by comparator. Item by item against the paper, with the items' dependency graph and the Lean source."),
  );
}

/** How the site states the status of a formalization item outside the formalization pages. */
function leanState(item) {
  if (item.id === "conjecture-1-1") return tr("陈述与定义", "statement and definitions");
  if (item.status === "stated" && item.kind === "theorem") return tr("书中已证，Lean 证明待做", "proved in the book; Lean proof to do");
  if (item.status === "stated") return tr("陈述已写成 Lean，未证明", "stated in Lean, not proved");
  return item.certified?.length || item.certified === true ? tr("comparator 认证", "comparator-certified") : item.status === "proved" ? tr("已证明", "proved") : tr("未形式化", "not formalized");
}

function formalizationPanel(conceptId) {
  const items = formalizationConcepts[conceptId] ?? [];
  if (!items.length) return "";
  const sharp = items.some(item => item.group === "sharp" || item.id === "conjecture-1-1");
  return `
        <section class="panel">
          <h4>${tr("Lean 形式化", "Lean formalization")} <small>${items.length}</small> <a class="how-to-read" href="#/lean-reading">${tr("怎么读？", "How to read this")}</a></h4>
          <ul class="exp-mini">${items.map((item) => `<li><a href="#/lean/item/${item.id}">${escapeHTML(item.title)}</a> <span class="muted-text">${leanState(item)}</span></li>`).join("")}</ul>
          ${sharp ? `<p class="muted-text lean-caveat">${tr("Conjecture 1.1 已在 Lean 里证明并通过 comparator 认证（<a href=\"#/lean/item/sharp-bound\">条目</a>）。证明沿用 Qiyue Tang 的预印本（hexagon:2611.00210，未经同行评审），其中通向 Proposition 5.5 的一段论证换成了直接的归纳（那一段里 Proposition 4.6、5.1 与 Theorem 5.4 的陈述也由它证明并认证）；它用到 Chen–Hu 的 Theorem 1.3。", "Conjecture 1.1 is proved in Lean and certified by comparator (<a href=\"#/lean/item/sharp-bound\">item</a>). The proof follows Qiyue Tang's preprint (hexagon:2611.00210, not refereed), with the part leading to Proposition 5.5 replaced by a direct induction (the statements of Propositions 4.6, 5.1 and Theorem 5.4 in that part are also proved by it and certified); it uses Chen–Hu's Theorem 1.3.")}</p>` : ""}
        </section>`;
}

const PAPER_STATUS = {
  get certified() { return [tr("已认证", "Certified"), tr("原文形式的陈述由 comparator 检查", "The statement, as the paper writes it, is checked by comparator")]; },
  get proved() { return [tr("已证明", "Proved"), tr("在 Lean 里证明了，没有单独列为 comparator 目标", "Proved in Lean, not listed as a separate comparator target")]; },
  get definition() { return [tr("定义/陈述", "Definition / statement"), tr("定义或陈述已写成 Lean", "The definition or statement is written in Lean")]; },
  get "not-formalized"() { return [tr("未形式化", "Not formalized"), tr("还没有写成 Lean", "Not yet written in Lean")]; },
  get informal() { return [tr("说明文字", "Commentary"), tr("说明性的段落，不需要形式化", "An expository passage that needs no formalization")]; },
};

/**
 * The paper's numbered items next to the reader: status, page, formalization items. Entries are
 * `#lean-entry-<index>` (index in the inventory), sections `#lean-sec-<id>`; the reader's
 * parameters `at` and `sec` scroll to them.
 */
function formalizationReaderPanel(paper) {
  const inventory = formalizationPaper;
  if (inventory?.id !== paper.id) return "";
  const counts = {};
  for (const entry of inventory.items) counts[entry.status] = (counts[entry.status] ?? 0) + 1;
  const badge = status => `<span class="badge status status-p-${status}" title="${escapeHTML(PAPER_STATUS[status]?.[1] ?? "")}">${escapeHTML(PAPER_STATUS[status]?.[0] ?? status)}</span>`;
  const row = (entry, index) => `
          <li id="lean-entry-${index}" data-status="${entry.status}">
            <div class="lean-row-head">
              ${entry.page && paper.file ? refChip(paper, { page: entry.page }, entry.label) : `<span class="ref-chip static">${escapeHTML(entry.label)}</span>`}
              ${badge(entry.status)}
            </div>
            <div class="lean-row-title">${renderMathText(entry.title)}</div>
            ${entry.note ? `<div class="lean-row-note">${renderMathText(entry.note).replace(/`([^`\n]+)`/g, "<code>$1</code>").replace(/\[([^\]\n]+)\]\(#\/item\/([a-z0-9-]+)\)/g, '<a href="#/lean/item/$2">$1</a>')}</div>` : ""}
            ${entry.items.length ? `<div class="lean-row-items">${entry.items.map(item => `<a href="#/lean/item/${item.id}">${escapeHTML(item.title)}</a>`).join("")}</div>` : ""}
          </li>`;
  const filter = (status, label) => `<button type="button" class="chip${status ? "" : " active"}" data-lean-filter="${status}">${escapeHTML(label)}</button>`;
  return `
      <p class="muted-text lean-summary">${tr(`论文的 ${inventory.items.length} 个编号条目逐条对应 Lean：点编号在左边翻到那一页，点条目看 Lean 陈述和证明要点。`, `The paper's ${inventory.items.length} numbered items, each matched with Lean: click a number to turn to its page on the left, click an item to see the Lean statement and the outline of the proof. `)}<a href="#/lean">${tr("形式化总览 →", "Formalization overview →")}</a> <a class="how-to-read" href="#/lean-reading">${tr("怎么读？", "How to read this")}</a></p>
      <div class="chips lean-filter" role="group" aria-label="${tr("按状态筛选", "Filter by status")}">${filter("", tr(`全部 ${inventory.items.length}`, `All ${inventory.items.length}`))}${Object.keys(PAPER_STATUS).filter(status => counts[status]).map(status => filter(status, `${PAPER_STATUS[status][0]} ${counts[status]}`)).join("")}</div>
      ${inventory.sections.map(section => {
        const list = inventory.items.map((entry, index) => ({ entry, index })).filter(({ entry }) => entry.section === section.id);
        return list.length ? `<section class="lean-sec" id="lean-sec-${section.id}"><h5 class="lean-section">${escapeHTML(section.title)}</h5><ul class="cite-list lean-list">${list.map(({ entry, index }) => row(entry, index)).join("")}</ul></section>` : "";
      }).join("")}`;
}

/** A formalization item as a search result. */
function leanCard(item) {
  const state = leanState(item);
  const summary = renderMathText((item.summary ?? "").replace(/\[([^\]]+)\]\(#\/item\/[a-z0-9-]+\)/g, "$1")).replace(/`([^`\n]+)`/g, "<code>$1</code>");
  return `
    <a class="card concept-card" href="#/lean/item/${item.id}" style="--c:#2563eb">
      <div class="card-head"><strong>${escapeHTML(item.title)}</strong></div>
      <div class="card-en">${escapeHTML(item.paper ?? "")}</div>
      <p>${summary}</p>
      <div class="badges"><span class="badge kind">Lean</span><span class="badge muted">${state}</span></div>
    </a>`;
}

function relatedCasesPanel(conceptId) {
  const items = casesByConcept.get(conceptId) ?? [];
  if (!items.length) return "";
  return `
        <section class="panel">
          <h4>${tr("相关案例", "Related cases")} <small>${items.length}</small></h4>
          <ul class="exp-mini">${items.map((item) => `<li><a href="#/case/${item.id}">${escapeHTML(item.title)}</a></li>`).join("")}</ul>
        </section>`;
}

function relatedExperimentsPanel(conceptId) {
  const items = experimentsByConcept.get(conceptId) ?? [];
  if (!items.length) return "";
  return `
        <section class="panel">
          <h4>${tr("相关实验", "Related experiments")} <small>${items.length}</small></h4>
          <ul class="exp-mini">${items
            .map((entry) => `<li><a href="#/exp/${entry.id}">${escapeHTML(entry.title)}</a>${outcomeBadge(entry.outcome)}</li>`)
            .join("")}</ul>
        </section>`;
}

const ROOT_LABELS = {
  get repo() { return tr("研究仓库", "Research repository"); },
  get project() { return tr("主项目", "Main project"); },
  get env() { return tr("环境项目", "Environment project"); },
  get site() { return tr("本站仓库", "This repository"); },
};

function viewExperiments(params) {
  const view = params.get("view") ?? "overview";
  const outcome = params.get("outcome") ?? "";
  const counts = new Map(OUTCOME_ORDER.map((key) => [key, experiments.filter((entry) => entry.outcome === key).length]));
  const subtab = (key, label) =>
    `<a class="subtab${view === key ? " active" : ""}" href="#/experiments${key === "overview" ? "" : `?view=${key}`}">${label}</a>`;
  const subtabs = `<nav class="subtabs">${subtab("overview", tr("总览", "Overview"))}${subtab("list", tr(`全部记录 <small>${experiments.length}</small>`, `All records <small>${experiments.length}</small>`))}${subtab("timeline", tr("时间线", "Timeline"))}</nav>`;
  const outcomeStrip = `<div class="outcome-strip">${OUTCOME_ORDER.map(
    (key) => `<a class="outcome-cell" href="#/experiments?view=list&outcome=${key}" title="${escapeHTML(outcomes[key])}"><strong>${counts.get(key)}</strong>${outcomeBadge(key)}</a>`,
  ).join("")}</div>`;
  const head = `
        <div class="crumbs"><a href="#/">${tr("总览", "Home")}</a> › ${tr("实验", "Experiments")}</div>
        <h1>${tr("计算实验与证明尝试", "Computations and proof attempts")}</h1>
        ${subtabs}`;

  if (view === "list") {
    const shown = experiments.filter((entry) => !outcome || entry.outcome === outcome);
    const chip = (key, label) =>
      `<a class="chip${outcome === key ? " active" : ""}" href="#/experiments?view=list${key ? `&outcome=${key}` : ""}">${label}</a>`;
    const groups = expCategories
      .map((category) => ({ category, items: shown.filter((entry) => entry.category === category.id) }))
      .filter((group) => group.items.length);
    app.innerHTML = `
    <div class="page">
      <div class="page-head">${head}
        <div class="chip-row">${chip("", tr(`全部 ${experiments.length}`, `All ${experiments.length}`))}${OUTCOME_ORDER.map((key) => chip(key, `${OUTCOME_SHORT[key]} ${counts.get(key)}`)).join("")}</div>
      </div>
      ${groups
        .map(
          ({ category, items }) => `
        <section class="result-group" id="cat-${category.id}">
          <h2 class="group-title">${escapeHTML(category.title)} <small>${items.length}</small></h2>
          <table class="result-table exp-table">
            <thead><tr><th>${tr("实验", "Experiment")}</th><th>${tr("时间", "Date")}</th><th>${tr("规模", "Scale")}</th><th>${tr("结果", "Result")}</th><th>${tr("结论", "Outcome")}</th></tr></thead>
            <tbody>${items
              .map(
                (entry) => `
              <tr>
                <td class="col-title"><a href="#/exp/${entry.id}">${inlineMath(entry.title)}</a>${
                  outcome ? `<div class="card-en">${escapeHTML(category.title)}</div>` : ""
                }</td>
                <td class="col-date">${escapeHTML(periodText(entry))}</td>
                <td class="col-scale">${inlineMath(entry.scale)}</td>
                <td class="col-result">${inlineMath(entry.result)}</td>
                <td>${outcomeBadge(entry.outcome)}</td>
              </tr>`,
              )
              .join("")}</tbody>
          </table>
        </section>`,
        )
        .join("")}
    </div>`;
    const cat = params.get("cat");
    if (cat) requestAnimationFrame(() => document.getElementById(`cat-${cat}`)?.scrollIntoView({ block: "start" }));
    return;
  }

  const source = view === "timeline" ? timelineSource() : overviewSource();
  const { html, headings } = renderMarkdown(source, resolve);
  app.innerHTML = `
    <div class="page concept-layout">
      <article class="article">
        ${head}
        ${view === "overview" ? outcomeStrip : ""}
        <div class="prose">${html}</div>
      </article>
      <aside class="aside">
        ${
          headings.length
            ? `<section class="panel"><h4>${tr("本页目录", "On this page")}</h4><ol class="toc">${headings
                .map((h) => `<li><button data-scroll="${h.id}">${escapeHTML(h.text)}</button></li>`)
                .join("")}</ol></section>`
            : ""
        }
        <section class="panel">
          <h4>${tr("按类别", "By category")} <small>${expCategories.length}</small></h4>
          <ul class="exp-mini">${expCategories
            .map((category) => {
              const n = experiments.filter((entry) => entry.category === category.id).length;
              return `<li><a href="#/experiments?view=list&cat=${category.id}">${escapeHTML(category.title)}</a><small>${n}</small></li>`;
            })
            .join("")}</ul>
        </section>
        <section class="panel">
          <h4>${tr("结论标记", "Outcome labels")}</h4>
          <dl class="outcome-legend">${OUTCOME_ORDER.map((key) => `<dt>${outcomeBadge(key)}</dt><dd>${escapeHTML(outcomes[key])}</dd>`).join("")}</dl>
        </section>
      </aside>
    </div>`;
}

function viewExperiment(id) {
  const entry = experimentById.get(id);
  if (!entry) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到实验", "Experiment not found")}</h1><p>${tr(`没有 id 为 <code>${escapeHTML(id)}</code> 的实验。`, `There is no experiment with id <code>${escapeHTML(id)}</code>. `)}<a href="#/experiments?view=list">${tr("回到实验列表", "Back to the experiments")}</a></p></div>`;
    return;
  }
  const category = expCategories.find((item) => item.id === entry.category);
  const siblings = experiments.filter((item) => item.category === entry.category);
  const index = siblings.indexOf(entry);
  const prev = siblings[index - 1];
  const next = siblings[index + 1];
  const { html, headings } = renderMarkdown(entry.body, resolve);
  const pathList = (refs) =>
    refs.length
      ? `<ul class="path-list">${refs
          .map((ref) => {
            if (ref.startsWith("archive:")) return `<li title="${tr("内部归档；不提供公开文件路径或下载", "Internal archive; no public file path or download")}"><span class="root-tag">${tr("内部归档", "Internal archive")}</span><span>${escapeHTML(archiveLabel(ref.slice("archive:".length)))}</span></li>`;
            const loc = locatePath(ref);
            return `<li title="${escapeHTML(loc.absolute)}"><span class="root-tag">${ROOT_LABELS[loc.root] ?? loc.root}</span><code>${escapeHTML(loc.path)}</code></li>`;
          })
          .join("")}</ul>`
      : `<p class="muted-text">${tr("无", "None")}</p>`;
  const replacement = entry.superseded_by ? experimentById.get(entry.superseded_by) : null;
  const concepts = sortIds(entry.concepts.filter((cid) => byId.has(cid)));

  app.innerHTML = `
    <div class="page concept-layout">
      <article class="article">
        <div class="crumbs"><a href="#/">${tr("总览", "Home")}</a> › <a href="#/experiments">${tr("实验", "Experiments")}</a> › <a href="#/experiments?view=list">${escapeHTML(category?.title ?? entry.category)}</a></div>
        <header class="concept-head exp-head">
          <h1>${inlineMath(entry.title)}</h1>
          ${entry.translated ? "" : '<p class="untranslated">This page has not been translated into English yet; the text below is the Chinese original.</p>'}
          <div class="badges">${outcomeBadge(entry.outcome)}<span class="badge kind">${escapeHTML(category?.title ?? entry.category)}</span><span class="badge muted">${escapeHTML(periodText(entry))}</span></div>
          <div class="exp-summary">
            <div><span>${tr("问题", "Question")}</span><div>${inlineMath(entry.question)}</div></div>
            <div><span>${tr("结果", "Result")}</span><div>${inlineMath(entry.result)}</div></div>
          </div>
          ${replacement ? `<p class="exp-superseded">${tr(`已被 <a href="#/exp/${replacement.id}">${inlineMath(replacement.title)}</a> 取代。`, `Superseded by <a href="#/exp/${replacement.id}">${inlineMath(replacement.title)}</a>.`)}</p>` : ""}
        </header>
        <div class="prose">${html || `<p class="muted-text">${tr("正文撰写中。", "This page is being written.")}</p>`}</div>
        <nav class="pager">
          ${prev ? `<a href="#/exp/${prev.id}">← ${inlineMath(prev.title)}</a>` : "<span></span>"}
          ${next ? `<a href="#/exp/${next.id}">${inlineMath(next.title)} →</a>` : "<span></span>"}
        </nav>
      </article>
      <aside class="aside">
        ${
          headings.length
            ? `<section class="panel"><h4>${tr("本页目录", "On this page")}</h4><ol class="toc">${headings
                .map((h) => `<li><button data-scroll="${h.id}">${escapeHTML(h.text)}</button></li>`)
                .join("")}</ol></section>`
            : ""
        }
        <section class="panel">
          <h4>${tr("结论", "Outcome")}</h4>
          <p>${outcomeBadge(entry.outcome)} <span class="muted-text">${escapeHTML(outcomes[entry.outcome])}</span></p>
        </section>
        <section class="panel">
          <h4>${tr("相关概念", "Related concepts")} <small>${concepts.length}</small></h4>
          ${concepts.length ? `<div class="chips">${concepts.map((item) => conceptLink(item)).join("")}</div>` : `<p class="muted-text">${tr("无", "None")}</p>`}
        </section>
        <section class="panel">
          <h4>${tr("代码", "Code")} <small>${entry.code.length}</small></h4>
          ${pathList(entry.code)}
        </section>
        <section class="panel">
          <h4>${tr("产物", "Outputs")} <small>${entry.artifacts.length}</small></h4>
          ${pathList(entry.artifacts)}
        </section>
        <section class="panel">
          <h4>${tr("报告", "Reports")} <small>${entry.reports.length}</small></h4>
          ${pathList(entry.reports)}
        </section>
        ${entry.reproduce ? `<section class="panel"><h4>${tr("复现命令", "Command to reproduce")}</h4><pre class="reproduce"><code>${escapeHTML(entry.reproduce)}</code></pre></section>` : ""}
      </aside>
    </div>`;
}

// The site's own paper (`own: true`): licence label and the name of its external link (the folder in the repository).
const licenseLabel = (paper) => (paper.license === "all-rights-reserved" ? tr("保留所有权利", "All rights reserved") : paper.license ?? "");
const externalLabel = (paper) => (paper.own ? tr("源文件", "Source") : paper.url.includes("arxiv.org") ? "arXiv" : "DOI");

function viewPapers(params) {
  const catalog = papers;
  const own = catalog.filter((paper) => paper.own);
  const withFile = catalog.filter((paper) => paper.file && !paper.own);
  const withoutFile = catalog.filter((paper) => !paper.file);
  const row = (paper) => {
    const cited = citations.get(paper.id).length;
    const external = paper.url ? `<a href="${escapeHTML(paper.url)}" target="_blank" rel="noopener">${externalLabel(paper)} ↗</a>` : "";
    return `
      <tr>
        <td class="col-title"><a href="#/paper/${paper.id}">${paperCite(paper)}</a>${paper.role === "main" ? ` <span class="badge kind">${tr("主论文", "Main paper")}</span>` : ""}${paper.own ? ` <span class="badge kind">${escapeHTML(licenseLabel(paper))}</span>` : ""}${formalizationPaper?.id === paper.id ? ` <a class="badge status status-p-certified" href="#/paper/${paper.id}?side=lean" title="${escapeHTML(tr("这篇论文的 Lean 形式化：阅读时在右栏逐条对照", "The Lean formalization of this paper, item by item beside the reader"))}">◆ Lean</a>` : ""}</td>
        <td><div class="paper-title">${escapeHTML(paper.title)}</div><div class="card-en">${escapeHTML(paper.authorsText)} · ${escapeHTML(paper.venueText ?? paper.venue)}</div></td>
        <td class="col-num">${paper.pages ? tr(`${paper.pages} 页`, `${paper.pages} pp.`) : "—"}</td>
        <td class="col-num">${cited ? `<a href="#/paper/${paper.id}">${tr(`${cited} 个概念`, `${cited} concepts`)}</a>` : "—"}</td>
        <td class="col-actions">${paper.file ? `<a href="#/paper/${paper.id}">${tr("阅读", "Read")}</a><a href="${paperFileUrl(paper)}" target="_blank" rel="noopener">${paperFormat(paper)}</a>` : ""}${external}</td>
      </tr>`;
  };
  const table = (items) => `
    <table class="result-table paper-table">
      <thead><tr><th>${tr("文献", "Reference")}</th><th>${tr("题目", "Title")}</th><th>${tr("页数", "Pages")}</th><th>${tr("被引用", "Cited by")}</th><th></th></tr></thead>
      <tbody>${items.map(row).join("")}</tbody>
    </table>`;
  app.innerHTML = `
    <div class="page">
      <div class="page-head">
        <h1>${tr("文献", "Papers")}</h1>
        <p class="section-note">${tr("本站引用的论文与专著。", "The papers and books cited on this site. ")}${tr("有原文的可在页内阅读；已登记页码的出处可在概念旁打开原文对照。未登记位置的引用不会推测页码。", "Those with a file can be read on the site; a source with a recorded page can be opened next to the concept. Pages are not guessed for citations without a recorded location.")}</p>
      </div>
      ${own.length ? `<section class="result-group">
        <h2 class="group-title">${tr("本站的论文", "This site's paper")} <small>${own.length}</small></h2>
        ${table(own)}
      </section>` : ""}
      <section class="result-group">
        <h2 class="group-title">${tr("原文可读", "Readable on the site")} <small>${withFile.length}</small></h2>
        ${table(withFile)}
      </section>
      <section class="result-group">
        <h2 class="group-title">${tr("仅书目信息", "Bibliographic entry only")} <small>${withoutFile.length}</small></h2>
        ${table(withoutFile)}
      </section>
    </div>`;
}

function viewPaper(id, params) {
  const paper = paperById.get(id);
  if (!paper) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到文献", "Paper not found")}</h1><p>${tr(`没有 id 为 <code>${escapeHTML(id)}</code> 的文献。`, `There is no paper with id <code>${escapeHTML(id)}</code>. `)}<a href="#/papers">${tr("回到文献列表", "Back to the papers")}</a></p></div>`;
    return;
  }
  const page = Number(params.get("p")) || null;
  const cited = citations.get(paper.id);
  const external = paper.url ? `<a class="button-link" href="${escapeHTML(paper.url)}" target="_blank" rel="noopener">${externalLabel(paper)} ↗</a>` : "";
  const lean = formalizationReaderPanel(paper);
  const side = params.get("side") ?? (params.has("at") || params.has("sec") ? "lean" : null);
  const aside = `
    <aside class="reader-side" data-paper="${paper.id}">
      <div class="crumbs"><a href="#/papers">${tr("文献", "Papers")}</a> › ${paperCite(paper)}</div>
      <h1 class="reader-title">${escapeHTML(paper.title)}</h1>
      <p class="muted-text">${escapeHTML(paper.authorsText)} · ${escapeHTML(paper.venueText ?? paper.venue)}</p>
      ${paper.own ? `<p class="muted-text">${tr("许可：", "Licence: ")}${escapeHTML(licenseLabel(paper))}</p>` : ""}
      <div class="reader-actions">
        ${paper.file ? `<a class="button-link" data-pane-open href="${paperFileUrl(paper, page)}" target="_blank" rel="noopener">${tr(`新窗口打开 ${paperFormat(paper)}`, `Open ${paperFormat(paper)} in a new window`)}</a>` : ""}
        ${paper.file ? `<a class="button-link" href="${paperDownloadUrl(paper)}" download>${tr(`下载 ${paperFormat(paper)}`, `Download ${paperFormat(paper)}`)}</a>` : ""}
        ${external}
      </div>
      ${paper.file && isPdf(paper) ? '<section class="on-page" data-on-page aria-live="polite"></section>' : ""}
      ${lean ? `<div class="reader-tabs" role="tablist">
        <button type="button" role="tab" data-reader-tab="concepts" aria-selected="${side !== "lean"}">${tr("引用本文的概念", "Concepts citing this paper")} <small>${cited.length}</small></button>
        <button type="button" role="tab" data-reader-tab="lean" aria-selected="${side === "lean"}">${tr("Lean 形式化", "Lean formalization")} <small>${formalizationPaper.items.length}</small></button>
      </div>
      <div data-reader-panel="lean"${side === "lean" ? "" : " hidden"}>${lean}</div>
      <div data-reader-panel="concepts"${side === "lean" ? " hidden" : ""}>` : ""}
      ${lean ? "" : `<h4>${tr("引用本文的概念", "Concepts citing this paper")} <small>${cited.length}</small></h4>`}
      ${
        cited.length
          ? `<ul class="cite-list">${cited
              .map(
                ({ concept, refs }) => `
            <li>
              <a href="#/c/${concept.id}${paper.file ? `?paper=${paper.id}${refs[0].page ? `&p=${refs[0].page}` : ""}${refs[0].sourceId ? `&source=${encodeURIComponent(refs[0].sourceId)}` : ""}` : ""}" style="--c:${layerColor(concept.layer)}" class="cite-concept">${escapeHTML(concept.title)}</a>
              <div class="cite-refs">${refs.map((ref) => (paper.file ? refChip(paper, ref) : `<span class="ref-chip static">${escapeHTML(refLabel(ref.label ?? ref.text))}</span>`)).join("")}</div>
            </li>`,
              )
              .join("")}</ul>`
          : `<p class="muted-text">${tr("暂无概念引用。", "No concept cites it yet.")}</p>`
      }
      ${lean ? "</div>" : ""}
      <div class="reader-concept" data-reader-concept hidden></div>
    </aside>`;
  app.innerHTML = paper.file
    ? `<div class="reader"><section class="reader-main">${readerContent(paper, page, params.get("source"))}</section>${aside}</div>`
    : `<div class="reader no-file"><section class="reader-main reader-empty"><p>${tr("本站没有这份文献的原文文件。", "This site does not have a file of this paper.")}${external ? tr("可通过右侧链接查看出版信息。", " The link on the right leads to its publication details.") : ""}</p></section>${aside}</div>`;
  for (const chip of app.querySelectorAll("[data-pdf-jump]")) chip.classList.toggle("active", params.get("source")
    ? chip.dataset.source === params.get("source") && (!page || Number(chip.dataset.page) === page)
    : !!page && Number(chip.dataset.page) === page);
  readerTrail = [];
  if (byId.has(params.get("c") ?? "")) openReaderConcept(params.get("c"));
  if (lean && side === "lean") {
    const at = params.get("at");
    const hit = at !== null ? app.querySelector(`#lean-entry-${CSS.escape(at)}`)
      : params.get("sec") ? app.querySelector(`#lean-sec-${CSS.escape(params.get("sec"))}`) : null;
    if (hit) {
      if (at !== null) hit.classList.add("lean-hit");
      requestAnimationFrame(() => hit.scrollIntoView({ block: at !== null ? "center" : "start" }));
    }
  }
}

// Concepts opened from the reader's side panel stay in that panel, next to the PDF: the concept's
// summary and text, and its citations of this paper as page chips that turn the PDF on the left.
// The trail of concepts opened one from another gives the "back" button; `c` in the URL keeps the
// last one across reloads.
let readerTrail = [];

function readerConceptHTML(concept, paper, previous) {
  const { html } = rendered(concept);
  const refs = (citations.get(paper.id) ?? []).find(entry => entry.concept.id === concept.id)?.refs ?? [];
  const first = refs[0];
  const full = `#/c/${concept.id}?paper=${paper.id}${first?.page ? `&p=${first.page}` : ""}${first?.sourceId ? `&source=${encodeURIComponent(first.sourceId)}` : ""}`;
  return `
    <div class="reader-concept-bar">
      <button type="button" class="button-link" data-reader-back>${previous ? `← ${escapeHTML(previous.title)}` : tr("← 返回列表", "← Back to the list")}</button>
      <a class="button-link" data-reader-full href="${full}" title="${tr("打开概念的完整页面（原文在右侧）", "Open the concept's full page (with the paper on the right)")}">${tr("完整页面 →", "Full page →")}</a>
    </div>
    <header class="concept-head" style="--c:${layerColor(concept.layer)}">
      <h2 class="reader-concept-title">${escapeHTML(concept.title)}</h2>
      <div class="concept-en">${escapeHTML(concept.alt)} <code>${concept.id}</code></div>
      <div class="badges">${layerBadge(concept.layer)}${kindBadge(concept.kind)}${statusBadge(concept)}</div>
      <p class="lead">${summaryHTML(concept)}</p>
      ${concept.translated ? "" : '<p class="untranslated">This page has not been translated into English yet; the text below is the Chinese original.</p>'}
    </header>
    ${refs.length ? `<section class="reader-concept-refs"><h4>${tr("在本文中", "In this paper")} <small>${tr("点击翻到原文页", "click to turn the PDF to the page")}</small></h4><div class="cite-refs">${refs.map(ref => refChip(paper, ref)).join("")}</div></section>` : ""}
    <div class="prose">${html || `<p class="muted-text">${tr("正文撰写中。", "This page is being written.")}</p>`}</div>
    ${conceptLeanSlot(concept.id)}`;
}

function setReaderConceptParam(id) {
  const route = parseRoute();
  if (route.name !== "paper") return;
  const params = new URLSearchParams(route.params);
  if (id) params.set("c", id);
  else params.delete("c");
  history.replaceState(null, "", `#/${route.name}/${route.arg}${params.size ? `?${params}` : ""}`);
}

function openReaderConcept(id, push = true) {
  const side = app.querySelector(".reader-side");
  const box = side?.querySelector("[data-reader-concept]");
  const concept = byId.get(id);
  const paper = paperById.get(side?.dataset.paper ?? "");
  if (!box || !concept || !paper) return false;
  if (push && readerTrail.at(-1) !== id) readerTrail.push(id);
  box.innerHTML = readerConceptHTML(concept, paper, readerTrail.length > 1 ? byId.get(readerTrail.at(-2)) : null);
  fillConceptLean(id, box);
  loadWidgets(box);
  box.hidden = false;
  side.classList.add("showing-concept");
  side.closest(".reader")?.classList.add("wide-side");
  side.scrollTop = 0;
  setReaderConceptParam(id);
  return true;
}

function closeReaderConcept() {
  const side = app.querySelector(".reader-side");
  const box = side?.querySelector("[data-reader-concept]");
  readerTrail = [];
  if (!box) return;
  box.hidden = true;
  box.replaceChildren();
  side.classList.remove("showing-concept");
  side.closest(".reader")?.classList.remove("wide-side");
  setReaderConceptParam(null);
}

function readerBack() {
  readerTrail.pop();
  if (readerTrail.length) openReaderConcept(readerTrail.at(-1), false);
  else closeReaderConcept();
}

async function viewGraph(params) {
  const focus = byId.has(params.get("focus")) ? params.get("focus") : null;
  const from = byId.has(params.get("from")) ? params.get("from") : null;
  const to = byId.has(params.get("to")) ? params.get("to") : null;
  const pathMode = Boolean(from && to);
  const mode = pathMode ? "path" : focus ? (params.get("mode") ?? "closure") : "full";
  const direction = params.get("dir") ?? "TB";
  const onlyLean = params.get("lean") === "1";
  const catalog = { concepts, layers };
  const chosenLayers = new Set((params.get("layers") ?? "").split(",").filter(id => catalog.layers.some(layer => layer.id === id)));
  const hasLean = id => (formalizationConcepts[id] ?? []).length > 0;

  // Which concepts the graph shows.
  let shown;
  let pathNote = "";
  if (pathMode) {
    const onPath = (a, b) => [...new Set([a, ...descendants(a)])].filter(id => id === b || ancestors(b).has(id));
    let ids = onPath(from, to);
    if (ids.length < 2) ids = onPath(to, from);
    shown = ids.length >= 2 ? sortIds(new Set(ids)) : [];
    pathNote = shown.length
      ? tr(`${shown.length} 个概念在 ${byId.get(from).title} 与 ${byId.get(to).title} 之间的依赖路径上。`, `${shown.length} concepts lie on dependency paths between ${byId.get(from).title} and ${byId.get(to).title}.`)
      : tr("这两个概念之间没有依赖路径。", "There is no dependency path between these two concepts.");
  } else if (focus && mode === "closure") {
    shown = [...sortIds(ancestors(focus)), byId.get(focus)];
  } else if (focus && mode === "neighborhood") {
    shown = sortIds(new Set([...ancestors(focus), ...descendants(focus), focus]));
  } else {
    shown = catalog.concepts;
  }
  if (chosenLayers.size) shown = shown.filter(concept => chosenLayers.has(concept.layer) || concept.id === focus || concept.id === from || concept.id === to);
  if (onlyLean) shown = shown.filter(concept => hasLean(concept.id) || concept.id === focus || concept.id === from || concept.id === to);

  const updateParams = (changes) => {
    const next = new URLSearchParams(params);
    for (const [key, value] of Object.entries(changes)) {
      if (value) next.set(key, value);
      else next.delete(key);
    }
    navigate(`#/graph${next.size ? `?${next}` : ""}`, true);
  };
  const conceptOptions = catalog.concepts.map(item => `<option value="${escapeHTML(item.title)}">${escapeHTML(item.alt ?? "")}</option>`).join("");
  const findConcept = value => {
    const text = value.trim().toLowerCase();
    if (!text) return null;
    return byId.get(value.trim()) ?? catalog.concepts.find(item => item.title.toLowerCase() === text || (item.alt ?? "").toLowerCase() === text) ?? null;
  };
  const modeButton = (value, label, enabled = true) => `<button type="button" class="seg${mode === value ? " active" : ""}" data-graph-mode="${value}"${enabled ? "" : " disabled"}>${label}</button>`;
  const layerChip = layer => `<button type="button" class="chip${chosenLayers.has(layer.id) ? " active" : ""}" style="--c:${layerColor(layer.id)}" data-graph-layer="${layer.id}" title="${escapeHTML(layer.summary ?? "")}">${layerLabel(layer.id)} ${escapeHTML(layer.title)}</button>`;

  app.innerHTML = `
    <div class="graph-page">
      <div class="graph-toolbar">
        <input type="search" id="graph-search" list="graph-options" value="${escapeHTML(focus ? byId.get(focus).title : "")}" placeholder="${tr("找概念：输入名称，回车聚焦", "Find a concept: type a name, Enter to focus")}" autocomplete="off" />
        <datalist id="graph-options">${conceptOptions}</datalist>
        <div class="segmented" role="group" aria-label="${tr("显示范围", "What to show")}">
          ${modeButton("full", tr("全图", "Whole graph"))}
          ${modeButton("closure", tr("前置依赖", "Prerequisites"), Boolean(focus))}
          ${modeButton("neighborhood", tr("前置与下游", "Both directions"), Boolean(focus))}
        </div>
        <button type="button" class="button" id="graph-dir" title="${tr("切换布局方向", "Switch the layout direction")}">${direction === "TB" ? tr("纵向 ↕", "Vertical ↕") : tr("横向 ↔", "Horizontal ↔")}</button>
        <div class="zoom-buttons" role="group" aria-label="${tr("缩放", "Zoom")}">
          <button type="button" class="button" data-zoom="out" aria-label="${tr("缩小", "Zoom out")}">−</button>
          <button type="button" class="button" data-zoom="fit">${tr("适应窗口", "Fit")}</button>
          <button type="button" class="button" data-zoom="in" aria-label="${tr("放大", "Zoom in")}">+</button>
        </div>
        <span class="result-count">${tr(`${shown.length} 个概念`, `${shown.length} concepts`)}</span>
      </div>
      <div class="graph-toolbar graph-toolbar-2">
        <div class="chips graph-layers">${catalog.layers.map(layerChip).join("")}</div>
        ${loadFormalization ? `<button type="button" class="chip lean-chip${onlyLean ? " active" : ""}" data-graph-lean title="${tr("只看有相关 Lean 条目的概念", "Only concepts with related Lean items")}">◆ Lean</button>` : ""}
        <details class="graph-path"${pathMode ? " open" : ""}>
          <summary>${tr("依赖路径", "Dependency path")}</summary>
          <label>${tr("从", "From")} <input list="graph-options" id="graph-from" value="${escapeHTML(from ? byId.get(from).title : "")}" placeholder="${tr("前置概念", "Prerequisite")}" /></label>
          <label>${tr("到", "to")} <input list="graph-options" id="graph-to" value="${escapeHTML(to ? byId.get(to).title : "")}" placeholder="${tr("结论", "Result")}" /></label>
          <button type="button" class="button" id="graph-path-go">${tr("显示路径", "Show paths")}</button>
          ${pathMode ? `<button type="button" class="button" id="graph-path-clear">${tr("清除", "Clear")}</button>` : ""}
        </details>
      </div>
      ${pathNote ? `<p class="graph-note">${escapeHTML(pathNote)}</p>` : ""}
      <div class="graph-legend">
        <span class="legend-item">${tr("箭头由前置指向引用方。悬停看直接依赖，点击看全部上下游。", "Arrows point from a prerequisite to what uses it. Hover for direct links, click for everything upstream and downstream.")}</span>
        ${loadFormalization ? `<span class="legend-item"><i class="legend-lean"></i>${tr("有相关的 Lean 条目", "Has related Lean items")}</span>` : ""}
      </div>
      <div class="graph-body">
        <div id="graph" class="graph-canvas"><div class="graph-loading">${shown.length ? tr("布局中…", "Laying out…") : tr("没有可显示的概念。", "Nothing to show.")}</div></div>
        <aside class="graph-info" id="graph-info"></aside>
      </div>
    </div>`;

  let graph = null;
  const info = app.querySelector("#graph-info");
  const conceptChip = id => {
    const concept = byId.get(id);
    return concept ? `<button type="button" class="chip" style="--c:${layerColor(concept.layer)}" data-graph-select="${id}" title="${escapeHTML(concept.alt ?? "")}">${escapeHTML(concept.title)}</button>` : "";
  };
  const showInfo = (id) => {
    const concept = id ? byId.get(id) : null;
    if (!concept) {
      info.innerHTML = `<div class="graph-help">
        <h3>${tr("怎么用", "How to use")}</h3>
        <ul>
          <li>${tr("点击节点：看摘要，高亮全部前置（橙色）与下游。", "Click a node: summary, and everything upstream (orange) and downstream highlighted.")}</li>
          <li>${tr("在搜索框里输入：匹配的节点被标出；回车聚焦到它的前置依赖。", "Type in the search box: matching nodes are marked; Enter focuses on the prerequisites of the match.")}</li>
          <li>${tr("层级与 ◆ Lean 按钮筛选节点；“依赖路径”列出两个概念之间的全部依赖路径。", "Layer chips and ◆ Lean filter the nodes; “Dependency path” shows every path between two concepts.")}</li>
        </ul>
        <p><button type="button" class="chip" data-graph-select="chen-hu-main-theorem">${escapeHTML(byId.get("chen-hu-main-theorem")?.title ?? "")}</button></p>
      </div>`;
      return;
    }
    const lean = formalizationConcepts[concept.id] ?? [];
    const refs = sourceDisplayRefs(concept).filter(ref => ref.paper?.file && ref.page);
    const main = "chen-hu-main-theorem";
    info.innerHTML = `
      <h3>${escapeHTML(concept.title)}</h3>
      <div class="card-en">${escapeHTML(concept.alt ?? "")}</div>
      <div class="badges">${layerBadge(concept.layer)}${kindBadge(concept.kind)}${statusBadge(concept)}</div>
      <p>${summaryHTML(concept)}</p>
      <div class="actions">
        <a class="button primary" href="#/c/${concept.id}">${tr("概念页", "Concept page")}</a>
        <button type="button" class="button" data-graph-focus="${concept.id}">${tr("以此聚焦", "Focus on this")}</button>
        ${concept.id !== main && ancestors(main).has(concept.id) ? `<button type="button" class="button" data-graph-path="${concept.id}">${tr("到主定理的路径", "Path to the main theorem")}</button>` : ""}
      </div>
      <h4>${tr("直接前置", "Uses directly")} <small>${concept.deps.length}</small></h4>
      <div class="chips">${concept.deps.map(conceptChip).join("") || `<span class="muted-text">${tr("无", "None")}</span>`}</div>
      <h4>${tr("直接被使用", "Used directly by")} <small>${concept.dependents.length}</small></h4>
      <div class="chips">${concept.dependents.map(conceptChip).join("") || `<span class="muted-text">${tr("无", "None")}</span>`}</div>
      <p class="muted-text">${tr(`全部前置 ${ancestors(concept.id).size} 个 · 全部下游 ${descendants(concept.id).size} 个`, `${ancestors(concept.id).size} prerequisites in all · ${descendants(concept.id).size} dependents in all`)}</p>
      ${lean.length ? `<h4>${tr("Lean 形式化", "Lean formalization")} <small>${lean.length}</small> <a class="how-to-read" href="#/lean-reading">${tr("怎么读？", "How to read this")}</a></h4>
        <ul class="exp-mini">${lean.map(item => `<li><a href="#/lean/item/${item.id}">${escapeHTML(item.title)}</a> <span class="muted-text">${leanState(item)}</span></li>`).join("")}</ul>` : ""}
      ${refs.length ? `<h4>${tr("出处", "Sources")}</h4>
        <div class="chips">${refs.slice(0, 8).map(ref => `<a class="chip" href="#/paper/${ref.paper.id}?p=${ref.page}">${escapeHTML(paperCite(ref.paper))} p.${ref.page}</a>`).join("")}</div>` : ""}`;
  };
  showInfo(focus ?? (pathMode ? to : null));

  // Toolbar.
  const search = app.querySelector("#graph-search");
  search.addEventListener("input", () => {
    const text = search.value.trim().toLowerCase();
    graph?.mark(text ? shown.filter(concept => concept.searchText.includes(text) || concept.title.toLowerCase().includes(text)).map(concept => concept.id) : []);
  });
  search.addEventListener("keydown", event => {
    if (event.key !== "Enter") return;
    const match = findConcept(search.value) ?? shown.find(concept => concept.title.toLowerCase().includes(search.value.trim().toLowerCase()));
    if (match) updateParams({ focus: match.id, mode: mode === "full" || mode === "path" ? "closure" : mode, from: null, to: null });
  });
  search.addEventListener("change", () => {
    const match = findConcept(search.value);
    if (match && match.id !== focus) updateParams({ focus: match.id, mode: mode === "full" || mode === "path" ? "closure" : mode, from: null, to: null });
  });
  app.querySelector("#graph-dir").addEventListener("click", () => updateParams({ dir: direction === "TB" ? "LR" : null }));
  for (const button of app.querySelectorAll("[data-graph-mode]")) button.addEventListener("click", () => {
    const value = button.dataset.graphMode;
    updateParams(value === "full" ? { mode: null, focus: null, from: null, to: null } : { mode: value });
  });
  for (const chip of app.querySelectorAll("[data-graph-layer]")) chip.addEventListener("click", () => {
    const next = new Set(chosenLayers);
    if (next.has(chip.dataset.graphLayer)) next.delete(chip.dataset.graphLayer); else next.add(chip.dataset.graphLayer);
    updateParams({ layers: [...next].join(",") });
  });
  app.querySelector("[data-graph-lean]")?.addEventListener("click", () => updateParams({ lean: onlyLean ? null : "1" }));
  app.querySelector("#graph-path-go").addEventListener("click", () => {
    const a = findConcept(app.querySelector("#graph-from").value), b = findConcept(app.querySelector("#graph-to").value);
    if (a && b) updateParams({ from: a.id, to: b.id, focus: null, mode: null });
  });
  app.querySelector("#graph-path-clear")?.addEventListener("click", () => updateParams({ from: null, to: null }));
  for (const button of app.querySelectorAll("[data-zoom]")) button.addEventListener("click", () => {
    if (button.dataset.zoom === "fit") graph?.fit();
    else graph?.zoom(button.dataset.zoom === "in" ? 1.25 : 0.8);
  });
  info.addEventListener("click", event => {
    const select = event.target.closest("[data-graph-select]");
    if (select) {
      const id = select.dataset.graphSelect;
      if (shown.some(concept => concept.id === id) && graph) graph.select(id);
      else updateParams({ focus: id, mode: "neighborhood", from: null, to: null });
      return;
    }
    const focusButton = event.target.closest("[data-graph-focus]");
    if (focusButton) { updateParams({ focus: focusButton.dataset.graphFocus, mode: "closure", from: null, to: null }); return; }
    const path = event.target.closest("[data-graph-path]");
    if (path) updateParams({ from: path.dataset.graphPath, to: "chen-hu-main-theorem", focus: null, mode: null });
  });

  if (!shown.length) return;
  const { mountGraph } = await import("./graph-view.js");
  const container = app.querySelector("#graph");
  if (!container) return;
  container.innerHTML = "";
  graph = mountGraph(container, {
    concepts: shown.map(concept => ({ ...concept, formalized: hasLean(concept.id) })),
    focusId: focus ?? (pathMode ? to : null),
    highlight: focus && mode !== "closure" ? focus : null,
    initialCenter: focus ?? (pathMode ? to : "chen-hu-main-theorem"),
    direction,
    colorOf: layerColor,
    onSelect: showInfo,
  });
  teardown = () => graph.destroy();
}

function render() {
  closePaperReader();
  if (teardown) {
    teardown();
    teardown = null;
  }
  const route = parseRoute();
  if (route.name === "guide") {
    navigate("#/problem", true);
    return;
  }
  const routes = {
    home: () => viewHome(),
    "paper-guide": () => viewOverviewDoc("paper-guide"),
    problem: () => viewOverviewDoc("problem"),
    "sharp-guide": () => viewOverviewDoc("sharp-guide"),
    "lean-reading": () => viewOverviewDoc("lean-reading"),
    "p1-p15-guide": () => viewOverviewDoc("p1-p15-guide"),
    "extensions-guide": () => viewOverviewDoc("extensions-guide"),
    "own-results": () => viewOverviewDoc("own-results"),
    results: () => viewResults(route.params),
    list: () => viewList(route.params),
    c: () => viewConcept(route.arg, route.params),
    book: () => (route.arg ? viewBookChapter(route.arg) : viewBookIntro()),
    graph: () => viewGraph(route.params),
    papers: () => viewPapers(route.params),
    paper: () => viewPaper(route.arg, route.params),
    experiments: () => viewExperiments(route.params),
    exp: () => viewExperiment(route.arg),
    cases: () => viewCases(app, resolve),
    case: async () => { const cleanup = await viewCase(app, route.arg, () => token === renderToken, resolve); if (token === renderToken && cleanup) teardown = cleanup; else cleanup?.(); },
    ...(loadFormalization ? {
      lean: async () => {
        const { renderFormalization } = await loadFormalization();
        if (token !== renderToken) return;
        const cleanup = await renderFormalization(app, route, {
          resolve,
          concepts: byId,
          isCurrent: () => token === renderToken,
          redirect: hash => navigate(hash, true),
        });
        if (token === renderToken && cleanup) teardown = cleanup; else cleanup?.();
      },
    } : {}),
  };
  const token = ++renderToken;
  const name = routes[route.name] ? route.name : "home";
  // The concept pages and the guides are pages of the book ("正文").
  setActiveTab({ c: "book", ...Object.fromEntries(Object.keys(OVERVIEW_DOCS).map(key => [key, "book"])), paper: "papers", exp: "experiments", case: "cases" }[name] ?? name);
  if (name === "list") {
    const query = route.params.get("q") ?? "";
    if (searchInput.value !== query) searchInput.value = query;
  }
  document.body.dataset.route = name;
  routes[name]();
  loadPaperReaders();
  loadPdfFrames();
  loadWidgets(app);
  const title =
    name === "lean"
      ? tr("Lean 形式化", "Lean formalization")
      : name === "c" && byId.get(route.arg)
      ? byId.get(route.arg).title
      : name === "paper" && paperById.get(route.arg)
        ? paperById.get(route.arg).cite[0]
        : name === "exp" && experimentById.get(route.arg)
          ? experimentById.get(route.arg).title
          : name === "experiments"
            ? tr("实验", "Experiments")
            : name === "case" && caseById.get(route.arg)
              ? caseById.get(route.arg).title
              : name === "cases"
                ? tr("案例", "Cases")
            : OVERVIEW_DOCS[name]
              ? pageOfGuide(name)?.title ?? OVERVIEW_DOCS[name].crumb
              : name === "book"
                ? (route.arg ? pageOfChapter(route.arg)?.title : introPage.title) ?? tr("正文", "Text")
                : null;
  document.title = title ? `${title} · ${siteName()}` : tr(`${siteName()} · 概念、证明与形式化`, `${siteName()} · concepts, proof and formalization`);
  void renderComments(location.hash, lang);
  document.querySelector('#comments-jump').textContent = tr('留言', 'Comments');
  window.scrollTo(0, 0);
}

app.addEventListener("click", (event) => {
  const tocButton = event.target.closest("[data-book-toc]");
  const layout = event.target.closest(".book-layout");
  if (tocButton && layout) {
    const open = !layout.classList.contains("toc-open");
    layout.classList.toggle("toc-open", open);
    tocButton.setAttribute("aria-expanded", String(open));
    return;
  }
  if (layout?.classList.contains("toc-open") && !event.target.closest(".book-left")) {
    layout.classList.remove("toc-open");
    layout.querySelector("[data-book-toc]")?.setAttribute("aria-expanded", "false");
  }
  if (event.target.closest(".reader-side")) {
    if (event.target.closest("[data-reader-back]")) {
      readerBack();
      return;
    }
    const link = event.target.closest('a[href^="#/c/"]');
    if (link && !link.hasAttribute("data-reader-full") && event.button === 0 && !event.metaKey && !event.ctrlKey && !event.shiftKey && !event.altKey) {
      const id = decodeURIComponent(link.getAttribute("href").slice(4).split("?")[0]);
      if (openReaderConcept(id)) {
        event.preventDefault();
        return;
      }
    }
  }
  const leanFilter = event.target.closest("[data-lean-filter]");
  if (leanFilter) {
    const status = leanFilter.dataset.leanFilter;
    for (const chip of app.querySelectorAll("[data-lean-filter]")) chip.classList.toggle("active", chip === leanFilter);
    for (const entry of app.querySelectorAll(".lean-list > li")) entry.hidden = Boolean(status) && entry.dataset.status !== status;
    for (const section of app.querySelectorAll(".lean-sec")) section.hidden = !section.querySelector(".lean-list > li:not([hidden])");
    return;
  }
  const tab = event.target.closest("[data-reader-tab]");
  if (tab) {
    const side = tab.dataset.readerTab;
    for (const button of app.querySelectorAll("[data-reader-tab]")) button.setAttribute("aria-selected", String(button === tab));
    for (const panel of app.querySelectorAll("[data-reader-panel]")) panel.hidden = panel.dataset.readerPanel !== side;
    const route = parseRoute();
    const params = new URLSearchParams(route.params);
    if (side === "lean") params.set("side", "lean");
    else params.delete("side");
    history.replaceState(null, "", `#/${route.name}/${route.arg}${params.size ? `?${params}` : ""}`);
    return;
  }
  const jump = event.target.closest("[data-pdf-jump]");
  if (jump && paperReader?.paper.id === jump.dataset.paper && !jump.dataset.source && Number(jump.dataset.page)) {
    paperReader.instance.goTo(Number(jump.dataset.page));
    return;
  }
  if (jump && showPdf(jump.dataset.paper, Number(jump.dataset.page) || null, jump.dataset.source)) return;
  if (jump) {
    const route = parseRoute();
    if (route.name === "c") navigate(`#/c/${route.arg}?paper=${jump.dataset.paper}${jump.dataset.page ? `&p=${jump.dataset.page}` : ""}${jump.dataset.source ? `&source=${encodeURIComponent(jump.dataset.source)}` : ""}`);
    return;
  }
  const button = event.target.closest("[data-scroll]");
  if (button) {
    event.preventDefault();
    document.getElementById(button.dataset.scroll)?.scrollIntoView({ behavior: "smooth", block: "start" });
  }
});

let searchTimer = null;
searchInput.addEventListener("input", () => {
  clearTimeout(searchTimer);
  searchTimer = setTimeout(() => {
    const route = parseRoute();
    const params = route.name === "list" ? new URLSearchParams(route.params) : new URLSearchParams();
    const value = searchInput.value.trim();
    if (value) params.set("q", value);
    else params.delete("q");
    navigate(`#/list${params.toString() ? `?${params}` : ""}`, route.name === "list");
  }, 180);
});
document.addEventListener("keydown", (event) => {
  const active = document.activeElement;
  const editing = active?.matches("input, textarea, select") || active?.isContentEditable;
  if (event.key === "/" && !editing && !event.defaultPrevented && !event.isComposing && !event.ctrlKey && !event.metaKey && !event.altKey) {
    event.preventDefault();
    searchInput.focus();
  }
});

themeButton.addEventListener("click", () => {
  const root = document.documentElement;
  const dark =
    root.dataset.theme === "dark" ||
    (!root.dataset.theme && matchMedia("(prefers-color-scheme: dark)").matches);
  root.dataset.theme = dark ? "light" : "dark";
  localStorage.setItem("site-theme", root.dataset.theme);
  document.dispatchEvent(new Event("site-theme-change"));
  const current = parseRoute();
  if (current.name === "graph" || (current.name === "lean" && current.rest[0] === "graph")) render();
});

document.querySelector("#lang").addEventListener("click", () => setLang(lang === "en" ? "zh" : "en"));
document.addEventListener("site-lang-change", () => {
  document.querySelector("#tabs").innerHTML = navHTML(siteNav());
  localizeChrome();
  render();
});

window.addEventListener("hashchange", render);
render();
