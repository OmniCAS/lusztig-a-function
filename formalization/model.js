// Pure helpers of the formalization module (no DOM), shared with the checks and tests.
import { tr } from "../src/i18n.js";
import { englishPaperRef } from "./english.js";

/** `{ key: [zh, en] }` as an object whose values are getters following the language. */
function labelMap(pairs) {
  const result = {};
  for (const [key, [zh, en]] of Object.entries(pairs)) {
    Object.defineProperty(result, key, { get: () => tr(zh, en), enumerable: true });
  }
  return result;
}

export const STATUS_LABEL = labelMap({
  proved: ["已证明", "Proved"],
  // Written in Lean as a statement, with no proof (Lusztig's conjectures P1–P15); never certified.
  stated: ["只有陈述（未证）", "Stated, not proved"],
  planned: ["未形式化", "Not formalized"],
  "not-planned": ["不按此路线", "Not on this route"],
});

/**
 * The status label of an item. A `stated` item of kind theorem is a theorem of Lusztig's book (a fact
 * or one of the deductions 14.4–14.14) whose statement is in Lean and whose Lean proof is still to do;
 * it must not read like the `stated` conjectures P1–P15.
 */
export function statusLabel(item) {
  if (item.status === "stated" && item.kind === "theorem") return tr("书中已证，Lean 证明待做", "Proved in the book; Lean proof to do");
  return STATUS_LABEL[item.status] ?? item.status;
}

export const KIND_LABEL = labelMap({
  theorem: ["定理", "Theorem"],
  lemma: ["引理", "Lemma"],
  definition: ["定义", "Definition"],
  construction: ["构造", "Construction"],
  conjecture: ["猜想", "Conjecture"],
});

/** Status of a numbered item of the paper (the `paperItems` inventory). */
export const PAPER_STATUS = Object.fromEntries(Object.entries({
  certified: {
    label: ["已认证", "Certified"],
    hint: ["原文形式的陈述写在 Challenge 文件里，由 comparator 检查", "The statement, as the paper writes it, is in a Challenge file and checked by comparator"],
  },
  proved: {
    label: ["已证明", "Proved"],
    hint: ["在 Lean 里证明了，没有单独列为 comparator 目标", "Proved in Lean, not listed as a comparator target of its own"],
  },
  definition: {
    label: ["定义/陈述", "Definition/statement"],
    hint: ["定义或陈述已写成 Lean", "The definition or statement is written in Lean"],
  },
  "not-formalized": {
    label: ["未形式化", "Not formalized"],
    hint: ["还没有写成 Lean", "Not yet written in Lean"],
  },
  informal: {
    label: ["说明文字", "Explanatory text"],
    hint: ["说明性的段落，不需要形式化", "An explanatory passage that needs no formalization"],
  },
}).map(([status, entry]) => [status, labelMap(entry)]));

/** The comparator targets of an item (the registry stores a list; older exports a string). */
export function certifiedTargets(item) {
  if (!item.certified) return [];
  return Array.isArray(item.certified) ? item.certified : [item.certified];
}

/** The comparator configuration that checks a certified target of an item. */
export function challengeConfig(item, target = certifiedTargets(item)[0]) {
  // Challenge/<Name>.lean → comparator/<name>.json (Challenge/Main.lean → comparator/main.json).
  const file = item.lean?.find(entry => entry.name === target)?.file ?? "";
  const name = /^Challenge\/(\w+)\.lean$/.exec(file)?.[1] ?? "Main";
  return `comparator/${name.toLowerCase()}.json`;
}

/** Link to the declaration at the commit the registry was exported from (`path`: the Lean
 * project's directory in the repository). */
export function sourceURL(data, entry, file = entry.file) {
  const prefix = data.path ? `${data.path}/` : "";
  return `https://github.com/${data.repository}/blob/${data.source.commit}/${prefix}${file}${entry?.line ? `#L${entry.line}` : ""}`;
}

/** Case-insensitive match of a search string against the visible fields of an item. */
export function matchesQuery(item, query) {
  const needle = query.trim().toLowerCase();
  if (!needle) return true;
  const haystack = [item.id, item.title, item.paper, item.summary, ...certifiedTargets(item),
    ...(item.lean ?? []).map(entry => entry.name)].filter(Boolean).join("\n").toLowerCase();
  return needle.split(/\s+/).every(word => haystack.includes(word));
}

/** Id of the formalized paper on the site (`content/papers.yaml`, `content/paper-index.json`). */
export const PAPER_ID = "chen-hu-v10";

/**
 * Keys of a paper item in the site's paper index (`content/paper-index.json`, e.g.
 * "lemma 2.14", "eq 1.2", "section 2.3", "chapter 3", "appendix a"), from the label used in the
 * inventory, the most specific first. A subsection falls back to its section, and an equation of
 * an appendix to the appendix (the index lists no equations of the appendices; (A.1) is on the
 * first page of Appendix A). Other items get no page unless the index lists them.
 */
export function paperRefKeys(label) {
  const text = String(label ?? "");
  const named = /^(Lemma|Theorem|Proposition|Corollary|Remark|Definition|Conjecture|Example)\s+([A-Z]?\.?[0-9.]+)/.exec(text);
  if (named) return [`${named[1].toLowerCase()} ${named[2].toLowerCase()}`];
  const equation = /^\(([A-Z]?\.?[0-9]+(?:\.[0-9]+)?)\)/.exec(text);
  if (equation) {
    const number = equation[1].toLowerCase();
    const appendix = /^[a-z]/.exec(number)?.[0];
    return appendix ? [`eq ${number}`, `appendix ${appendix}`] : [`eq ${number}`];
  }
  const section = /^§\s*([0-9]+)(?:\.([0-9]+))?/.exec(text);
  if (section) return section[2] ? [`section ${section[1]}.${section[2]}`, `chapter ${section[1]}`] : [`chapter ${section[1]}`];
  return [];
}

/** The most specific key of `paperRefKeys`, or null. */
export function paperRefKey(label) {
  return paperRefKeys(label)[0] ?? null;
}

/** Page of a paper item, from the labels of the paper index (`{ key: page }`), or null. */
export function paperPage(labels, label) {
  for (const key of paperRefKeys(label)) if (labels?.[key]) return labels[key];
  return null;
}

/** Items reachable from `id` along `key` ("uses": what it depends on; "usedBy": what uses it). */
export function closure(itemById, id, key) {
  const seen = new Set();
  const stack = [...(itemById.get(id)?.[key] ?? [])];
  while (stack.length) {
    const next = stack.pop();
    if (seen.has(next) || !itemById.has(next)) continue;
    seen.add(next);
    stack.push(...(itemById.get(next)[key] ?? []));
  }
  return seen;
}

/** Counts of the paper inventory by status, and the share of formalized items among those that
 * can be formalized (everything except explanatory remarks). */
export function coverage(paperItems) {
  const counts = Object.fromEntries(Object.keys(PAPER_STATUS).map(status => [status, 0]));
  for (const entry of paperItems ?? []) counts[entry.status] = (counts[entry.status] ?? 0) + 1;
  const formal = counts.certified + counts.proved + counts.definition;
  const total = formal + counts["not-formalized"];
  return { counts, formal, total };
}

/** Maps every concept of the site to the formalization items that refer to it. */
export function conceptIndex(data, english = {}) {
  const index = {};
  for (const item of data.items ?? []) for (const concept of item.concepts ?? []) {
    (index[concept] ??= []).push({
      id: item.id,
      title: item.title,
      ...withEnglish("title", english.items?.[item.id]?.title),
      group: item.group,
      kind: item.kind,
      status: item.status,
      certified: certifiedTargets(item).length > 0,
    });
  }
  return index;
}

/** `{ <key>_en: text }` when there is an English text (content/en/formalization.yaml), else `{}`. */
function withEnglish(key, text) {
  return text ? { [`${key}_en`]: text } : {};
}

/**
 * The inventory of the paper's numbered items as the site's reader shows it next to the paper:
 * each entry with its page (from the labels of the paper index) and the titles of its items.
 */
export function paperInventory(data, labels = {}, english = {}) {
  const titles = new Map((data.items ?? []).map(item => [item.id, item.title]));
  return {
    id: PAPER_ID,
    sections: (data.paperSections ?? []).map(section => ({
      id: section.id, title: section.title, ...withEnglish("title", english.sections?.[section.id]?.title),
    })),
    items: (data.paperItems ?? []).map(entry => {
      const texts = english.paperItems?.[entry.label] ?? {};
      return {
        label: entry.label,
        ...withEnglish("label", texts.label),
        section: entry.section,
        title: entry.title,
        ...withEnglish("title", texts.title),
        status: entry.status,
        ...(entry.note ? { note: entry.note, ...withEnglish("note", texts.note) } : {}),
        page: paperPage(labels, entry.label),
        items: (entry.items ?? []).map(id => ({ id, title: titles.get(id) ?? id, ...withEnglish("title", english.items?.[id]?.title) })),
      };
    }),
  };
}

/** The items as the site's search sees them (the fields `matchesQuery` looks at). */
export function searchIndex(data, english = {}) {
  return (data.items ?? []).map(item => ({
    id: item.id,
    title: item.title,
    ...withEnglish("title", english.items?.[item.id]?.title),
    paper: item.paper,
    ...withEnglish("paper", english.items?.[item.id]?.paper ?? englishPaperRef(item.paper)),
    group: item.group,
    status: item.status,
    summary: item.summary,
    ...withEnglish("summary", english.items?.[item.id]?.summary),
    certified: certifiedTargets(item),
    lean: (item.lean ?? []).map(entry => ({ name: entry.name })),
  }));
}

/**
 * What the main page of the site embeds about the formalization (see vite.config.js). Texts
 * with an English version carry it as `<key>_en`; src/main.js picks by language.
 */
export function siteIndex(data, labels = {}, english = {}) {
  return {
    concepts: conceptIndex(data, english),
    paper: paperInventory(data, labels, english),
    items: searchIndex(data, english),
    source: { certifiedTargets: data.source?.certifiedTargets ?? null },
  };
}
