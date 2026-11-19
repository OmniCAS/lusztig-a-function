#!/usr/bin/env node
// Validator for content/overview/{paper,problem}.md (论文导读 / 问题导读).
// Usage (from lusztig/): node scripts/check_overview.mjs
// Renders each page with the site's own renderer and checks formulas, links,
// wording, citation spelling and Chen–Hu v10 numbering. Exit code 1 on any error.
import fs from "node:fs";
import path from "node:path";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";
import { renderMarkdown } from "../src/markdown.js";

const siteDir = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const here = path.join(siteDir, "content", "overview");
const require = createRequire(path.join(siteDir, "package.json"));
const yaml = require("js-yaml");
const katex = require("katex");

const registry = yaml.load(fs.readFileSync(path.join(siteDir, "content", "registry.yaml"), "utf8"));
const byId = new Map(registry.concepts.map((c) => [c.id, c]));

const PAGES = {
  "paper.md": ["为什么重要", "证明路线", "主要结论", "局限与留下的问题"],
  "problem.md": ["猜想的完整陈述", "逐项解释陈述中的符号", "具体例子", "研究现状", "术语表"],
  "sharp.md": ["结论与现状", "证明路线", "短论证", "与 Chen–Hu 证明的关系", "论文与形式化"],
  "lean-reading.md": ["主命题", "逐项对照", "通用的读法", "需要人来读和信任的部分"],
  "p1-p15.md": ["现状", "三个对象", "十五条性质", "两个例子", "Lusztig 的归约", "在 Lean 里怎么写"],
  "extensions.md": ["起点", "能证明的推广", "变成无条件的结论", "相关的已有猜想", "我们提出的猜想与问题", "下一步"],
  "own-results.md": ["一览", "一个短证明", "不等参数时不成立", "前提少了 P7", "三条推广", "sandwich 命题", "不是我们的", "文献核查的范围"],
};
// The paper a bare label refers to on each page (default: Chen–Hu v10). On the guide to the sharp
// bound bare labels are Tang's, and Chen–Hu labels carry "Chen–Hu".
const DEFAULT_CITE = { "sharp.md": "Tang 2026", "p1-p15.md": "Lusztig 2003" };

const FORBIDDEN = [
  /学习路径/, /学习路线/, /已掌握/, /掌握程度/, /进度/, /建议下一步/, /下一步建议/,
  /第\s*\d+\s*站/, /第[一二三四五六七八九十]+站/, /选路线/, /闯关/, /关卡/, /解锁/, /打卡/, /新手/,
];
const PLACEHOLDERS = [/TODO/i, /TBD/, /FIXME/, /XXX/, /待补/, /待定/, /占位/, /\?\?/, /SITE(MATH|CODE)\d+TOKEN/];
const BAD_CITES = [
  [/Chen-Hu|Chen—Hu|Chen − Hu/, "use “Chen–Hu” (en dash)"],
  [/Chen–Hu v(?!10\b)\d+/, "cite Chen–Hu by v10 only"],
  [/Shi-Yang|Li-Shi|Parkinson-Yau|Björner-Brenti|Kazhdan-Lusztig|Elias-Williamson/, "use an en dash in author pairs"],
];

// Chen–Hu arXiv:2503.06432v10 numbering, computed from the TeX source (shared counter per section).
const V10_LABELS = new Set([
  "conjecture 1.1", "remark 1.2", "theorem 1.3", "theorem 1.4", "theorem 1.5",
  "remark 2.1", "lemma 2.2", "lemma 2.3", "corollary 2.4", "lemma 2.5", "lemma 2.6", "definition 2.7",
  "definition 2.8", "remark 2.9", "lemma 2.10", "lemma 2.11", "lemma 2.12", "lemma 2.13", "lemma 2.14",
  "lemma 2.15", "corollary 2.16",
  "theorem 3.1", "remark 3.2", "lemma 3.3", "lemma 3.4", "lemma 3.5", "lemma 3.6", "lemma 3.7", "lemma 3.8",
  "lemma 3.9", "lemma 3.10", "proposition 3.11", "lemma 3.12", "lemma 3.13", "lemma 3.14",
  "theorem 4.1", "remark 5.1", "remark 5.2", "example 5.3", "remark 5.4",
  "lemma a.1", "theorem b.1", "lemma b.2", "lemma b.3",
]);
const V10_SECTIONS = new Set(["1", "1.1", "1.2", "1.3", "2", "2.1", "2.2", "2.3", "3", "3.1", "3.2", "3.3",
  "3.3.1", "3.3.2", "3.3.3", "3.4", "4", "5", "5.1", "5.2", "5.3", "5.4"]);
const V10_EQUATIONS = new Set(["1.1", "1.2", "1.3", "2.1", "3.1", "3.2", "3.3", "3.4", "3.5", "3.6", "3.7", "3.8",
  "5.1", "A.1", "B.1", "B.2", "B.3", "B.4", "B.5"]);

// Labels in other papers that the pages are allowed to cite (each checked against the PDF text).
const EXTERNAL = {
  "Lusztig 2003": { labels: ["lemma 13.3", "lemma 13.5", "conjecture 13.4", "theorem 5.2", "proposition 13.8", "conjecture 14.2",
    "lemma 8.2", "theorem 18.9", "proposition 5.4", "theorem 6.6"],
    sections: ["3.1", "13.2", "13.4", "13.6", "13.11", "13.12", "14", "14.1", "14.3", "14.4", "14.9", "14.13", "14.14", "15", "15.1", "16", "18.1"] },
  "Lusztig 1985": { labels: ["theorem 7.2", "corollary 7.3"], sections: ["2.1", "7"] },
  "Lusztig 2020": { labels: [], sections: ["2"] },
  "Xi 2012": { labels: ["theorem 1.5", "corollary 1.6"], sections: ["1", "1.4", "1.8", "4.2"] },
  "Xi 1994": { labels: ["question 1.13"], sections: [] },
  "Xie 2017": { labels: ["theorem 2.1"], sections: [] },
  "Zhou 2013": { labels: [], sections: ["1.2"] },
  "Li–Shi 2019": { labels: ["lemma 2.1"], sections: [] },
  "Hu arXiv:2309.00593": { labels: ["corollary 2.14", "proposition 2.13"], sections: ["1"] },
  "Björner–Brenti 2005": { labels: ["proposition 4.5.5"], sections: [] },
  "Parkinson–Yau 2022": { labels: ["conjecture 1", "conjecture 2", "theorem 2.6", "corollary 2.7", "theorem 2.8", "proposition 6.4"], sections: ["2.2", "6", "7"] },
  "Tang 2026": { labels: ["theorem 1.1", "lemma 2.1", "lemma 2.2", "lemma 3.1", "lemma 4.1", "lemma 4.2", "lemma 4.3",
    "lemma 4.4", "lemma 4.5", "proposition 4.6", "proposition 5.1", "lemma 5.2", "lemma 5.3", "theorem 5.4", "proposition 5.5",
    "lemma 6.1", "lemma 6.2", "proposition 6.3", "lemma 6.4", "lemma 6.5", "proposition 6.6", "lemma 6.7"],
    sections: ["1.4", "2", "3", "4", "5", "6"] },
};
const CITE_PREFIXES = ["Chen–Hu v10", "Chen–Hu", ...Object.keys(EXTERNAL), "Shi–Yang 2016", "Shi–Yang 2015",
  "Belolipetsky 2004", "Gao 2022", "Parkinson–Yau 2022", "Guilhot 2008", "Geck 2011", "Yau 2024"];

const mathPattern = /\\\[([\s\S]*?)\\\]|\\\(([\s\S]*?)\\\)/g;
const wikiPattern = /\[\[([^\]|]+)(?:\|([^\]]+))?\]\]/g;
const KIND_RE = /\b(Theorems?|Lemmas?|Propositions?|Corollar(?:y|ies)|Remarks?|Examples?|Definitions?|Conjectures?|Question)\s+((?:[AB]\.)?\d+(?:\.\d+)*(?:\s*[–、,]\s*(?:[AB]\.)?\d+(?:\.\d+)*)*)/g;
const singular = (k) => k.toLowerCase().replace(/ies$/, "y").replace(/s$/, "");

// Nearest citation prefix in the same sentence, within a short window before position i.
function citeContext(text, i) {
  let win = text.slice(Math.max(0, i - 70), i);
  const cut = Math.max(win.lastIndexOf("。"), win.lastIndexOf("；"), win.lastIndexOf("\n"));
  if (cut >= 0) win = win.slice(cut + 1);
  let best = null;
  let bestPos = -1;
  for (const p of CITE_PREFIXES) {
    const pos = win.lastIndexOf(p);
    if (pos > bestPos || (pos === bestPos && pos >= 0 && p.length > best.length)) {
      best = p;
      bestPos = pos;
    }
  }
  return bestPos >= 0 ? best : null;
}
const isChenHu = (c) => c === null || c.startsWith("Chen–Hu");

let totalErrors = 0;
for (const [file, requiredHeadings] of Object.entries(PAGES)) {
  const full = path.join(here, file);
  const errors = [];
  const warnings = [];
  if (!fs.existsSync(full)) {
    console.log(`${file}: missing`);
    totalErrors += 1;
    continue;
  }
  const src = fs.readFileSync(full, "utf8");

  // Structure.
  if (/^---\s*$/.test(src.split("\n")[0])) errors.push("front matter");
  if (/^# /m.test(src)) errors.push("H1 heading present");
  if (/^#/.test(src)) errors.push("must start with an intro paragraph, not a heading");
  const h2 = [...src.matchAll(/^## (.+)$/gm)].map((m) => m[1].trim());
  for (const h of requiredHeadings) if (!h2.some((x) => x.includes(h))) errors.push(`missing H2 containing “${h}”`);
  for (const h of h2) if (/\\\(|\\\[|\$/.test(h)) errors.push(`math in H2 “${h}” renders badly in the page TOC`);

  // Math delimiters and KaTeX.
  const count = (re) => (src.match(re) || []).length;
  if (count(/\\\(/g) !== count(/\\\)/g)) errors.push("unbalanced \\( \\)");
  if (count(/\\\[/g) !== count(/\\\]/g)) errors.push("unbalanced \\[ \\]");
  const prose = src.replace(mathPattern, "M");
  if (prose.includes("$")) errors.push("contains $ outside formulas");
  if (/\\\(|\\\)|\\\[|\\\]/.test(prose)) errors.push("stray math delimiter outside formulas");
  let formulas = 0;
  for (const m of src.matchAll(mathPattern)) {
    formulas += 1;
    const tex = (m[1] ?? m[2]).trim();
    try {
      katex.renderToString(tex, { displayMode: m[1] !== undefined, throwOnError: true, strict: "ignore" });
    } catch (e) {
      errors.push(`KaTeX error in “${tex.slice(0, 70)}”: ${e.message.split("\n")[0]}`);
    }
  }

  // A display formula inside a list item ends the list in this renderer.
  let blockIsList = false;
  for (const line of src.split("\n")) {
    if (!line.trim()) { blockIsList = false; continue; }
    if (/^\s*(?:[-*]|\d+\.)\s/.test(line)) blockIsList = true;
    if (/^\s*\\\[/.test(line) && blockIsList) errors.push(`display formula inside a list item: “${line.trim().slice(0, 40)}”`);
  }

  // Links.
  const links = [...src.matchAll(wikiPattern)].map((m) => m[1].trim());
  const unknown = [...new Set(links.filter((id) => !byId.has(id)))];
  if (unknown.length) errors.push(`unknown concept ids: ${unknown.join(", ")}`);
  // A bare [[id]] shows the plain-text registry title, so titles like “N_L(W)” appear as raw ASCII instead of typeset math.
  for (const m of src.matchAll(wikiPattern)) {
    const title = byId.get(m[1].trim())?.title ?? "";
    if (!m[2] && /[_^{}]/.test(title)) errors.push(`[[${m[1]}]] would show the raw title “${title}”; give display text with typeset math`);
  }

  // Render with the site renderer.
  const { html, headings } = renderMarkdown(src, (id) => byId.get(id));
  if (html.includes("katex-error")) errors.push("rendered HTML contains katex-error");
  if (/SITE(MATH|CODE)\d+TOKEN/.test(html)) errors.push("unreplaced placeholder token in HTML");
  if (/class="wiki missing"/.test(html)) errors.push("rendered HTML contains a missing wiki link");
  if (/\[\[|\]\]/.test(html.replace(/<[^>]+>/g, ""))) errors.push("leftover [[ ]] in rendered text");

  // Wording, placeholders, citation spelling (prose only, formulas removed).
  for (const re of FORBIDDEN) if (re.test(prose)) errors.push(`forbidden wording ${re}`);
  for (const re of PLACEHOLDERS) if (re.test(prose)) errors.push(`placeholder token ${re}`);
  for (const [re, why] of BAD_CITES) if (re.test(prose)) errors.push(`citation spelling ${re}: ${why}`);

  // Theorem-like labels, section signs and equation numbers.
  const seen = { v10: new Set(), external: new Set() };
  for (const m of prose.matchAll(KIND_RE)) {
    const kind = singular(m[1]);
    const nums = m[2].split(/\s*[–、,]\s*/);
    const ctx = citeContext(prose, m.index) ?? DEFAULT_CITE[file] ?? null;
    for (const n of nums) {
      const key = `${kind} ${n.toLowerCase()}`;
      if (isChenHu(ctx)) {
        seen.v10.add(key);
        if (!V10_LABELS.has(key)) errors.push(`not a Chen–Hu v10 label: “${m[1]} ${n}”${ctx ? "" : " (no citation context)"}`);
      } else if (EXTERNAL[ctx]) {
        seen.external.add(`${ctx} ${key}`);
        if (!EXTERNAL[ctx].labels.includes(key)) errors.push(`unchecked label “${ctx} ${m[1]} ${n}” (add to EXTERNAL after verifying)`);
      } else {
        warnings.push(`label “${m[1]} ${n}” cited from ${ctx} (no local PDF to verify)`);
      }
    }
  }
  for (const m of prose.matchAll(/§\s*(\d+(?:\.\d+)*)(?:\s*[–-]\s*(\d+(?:\.\d+)*))?/g)) {
    const ctx = citeContext(prose, m.index) ?? DEFAULT_CITE[file] ?? null;
    for (const n of [m[1], m[2]].filter(Boolean)) {
      if (isChenHu(ctx)) {
        seen.v10.add(`§${n}`);
        if (!V10_SECTIONS.has(n)) errors.push(`not a Chen–Hu v10 section: §${n}`);
      } else if (EXTERNAL[ctx]) {
        seen.external.add(`${ctx} §${n}`);
        if (!EXTERNAL[ctx].sections.includes(n)) errors.push(`unchecked section “${ctx} §${n}”`);
      }
    }
  }
  for (const m of DEFAULT_CITE[file] ? [] : prose.matchAll(/\(((?:[AB]|\d+)\.\d+)\)/g)) {
    seen.v10.add(`(${m[1]})`);
    if (!V10_EQUATIONS.has(m[1])) errors.push(`equation (${m[1]}) is not a Chen–Hu v10 equation number`);
  }

  // Size: Han characters, and the guide-style count (math = 1 char, whitespace removed).
  const han = (prose.match(/\p{Script=Han}/gu) || []).length;
  const chars = src.replace(mathPattern, "M").replace(/\s+/g, "").length;
  if (han < 4000 || han > 8000) warnings.push(`${han} Han characters (target roughly 4,000–8,000)`);

  console.log(`== ${file}`);
  console.log(`sections: ${headings.map((h) => h.text).join(" | ")}`);
  console.log(`${formulas} formulas, ${links.length} links (${new Set(links).size} distinct ids), ${han} Han chars, ${chars} chars (math=1, no whitespace)`);
  console.log(`v10 refs: ${[...seen.v10].sort().join(", ")}`);
  console.log(`external refs: ${[...seen.external].sort().join(", ")}`);
  for (const w of warnings) console.log(`warning: ${w}`);
  for (const e of errors) console.log(`error: ${e}`);
  console.log(`${file}: ${errors.length} errors, ${warnings.length} warnings`);
  totalErrors += errors.length;
}
console.log(totalErrors ? `FAIL (${totalErrors} errors)` : "OK (0 errors)");
process.exit(totalErrors ? 1 : 0);
