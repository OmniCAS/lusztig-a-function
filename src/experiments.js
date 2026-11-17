import yaml from "js-yaml";
import { tr } from "./i18n.js";

import registrySource from "../content/experiments/experiments.yaml?raw";
import englishSource from "../content/en/experiments.yaml?raw";
import { lang } from "./i18n.js";

const pageModules = import.meta.glob("../content/experiments/*.md", {
  eager: true,
  query: "?raw",
  import: "default",
});

const pages = new Map(
  Object.entries(pageModules).map(([path, source]) => [path.split("/").at(-1).replace(/\.md$/, ""), source]),
);

const registry = yaml.load(registrySource);

// English versions (src/i18n.js): content/en/experiments.yaml and content/en/experiments/<id>.md.
const english = yaml.load(englishSource) ?? {};
const englishPages = new Map(
  Object.entries(import.meta.glob("../content/en/experiments/*.md", { eager: true, query: "?raw", import: "default" }))
    .map(([path, source]) => [path.split("/").at(-1).replace(/\.md$/, ""), source]),
);
/** A getter `key` on `target` that gives the English text in English when there is one. */
function localized(target, key, en) {
  if (en == null || en === "") return;
  const zh = target[key];
  Object.defineProperty(target, key, { get: () => (lang === "en" ? en : zh), enumerable: true, configurable: true });
}
const page = id => (lang === "en" && englishPages.get(id)) || pages.get(id) || "";

export const roots = registry.roots;
export const categories = registry.categories.map(category => {
  const result = { ...category };
  localized(result, "title", english.categories?.[category.id]);
  return result;
});
export const outcomes = { ...registry.outcomes };
for (const key of Object.keys(outcomes)) localized(outcomes, key, english.outcomes?.[key]);
export const OUTCOME_ORDER = ["confirmed", "refuted", "evidence", "partial", "ongoing", "superseded", "abandoned"];
/** `{ key: [zh, en] }` as an object whose values are getters following the language. */
function labelMap(pairs) {
  const result = {};
  for (const [key, [zh, en]] of Object.entries(pairs)) {
    Object.defineProperty(result, key, { get: () => tr(zh, en), enumerable: true });
  }
  return result;
}

export const OUTCOME_SHORT = labelMap({
  confirmed: ["证明", "Proved"],
  refuted: ["否定", "Refuted"],
  evidence: ["证据", "Evidence"],
  partial: ["部分", "Partial"],
  ongoing: ["进行中", "Ongoing"],
  superseded: ["已取代", "Superseded"],
  abandoned: ["放弃", "Abandoned"],
});

const isoDate = (value) => (value instanceof Date ? value.toISOString().slice(0, 10) : value ?? null);

export const experiments = registry.experiments.map((entry, order) => {
  const result = {
    ...entry,
    order,
    start: isoDate(entry.period?.start),
    end: isoDate(entry.period?.end),
  };
  for (const key of ["title", "question", "method", "scale", "result", "reproduce"]) localized(result, key, english.experiments?.[entry.id]?.[key]);
  Object.defineProperty(result, "body", { get: () => entry.body ?? page(entry.id), enumerable: true });
  Object.defineProperty(result, "translated", { get: () => lang !== "en" || englishPages.has(entry.id), enumerable: true });
  return result;
});

/** The label of an `archive:` entry in the current language. */
export const archiveLabel = label => (lang === "en" && english.archives?.[label]) || label;

export const experimentById = new Map(experiments.map((entry) => [entry.id, entry]));
/** The overview and timeline pages in the current language. */
export const overviewSource = () => page("overview");
export const timelineSource = () => page("timeline");

export const experimentsByConcept = new Map();
for (const entry of experiments) {
  for (const id of entry.concepts) {
    if (!experimentsByConcept.has(id)) experimentsByConcept.set(id, []);
    experimentsByConcept.get(id).push(entry);
  }
}

export function periodText(entry) {
  if (entry.updatedAt) return tr(`记录更新 ${entry.updatedAt.slice(0,10)}`, `Record updated ${entry.updatedAt.slice(0,10)}`);
  const short = (date) => date?.slice(5) ?? "?";
  if (!entry.start && !entry.end) return tr("日期未记录", "Date not recorded");
  if (entry.start === entry.end) return entry.start;
  if (!entry.start) return `≤ ${entry.end}`;
  return `${entry.start} → ${short(entry.end)}`;
}

export function locatePath(ref) {
  const [root, ...rest] = ref.split(":");
  return { root, path: rest.join(":"), absolute: roots[root] ? `${roots[root]}/${rest.join(":")}` : ref };
}
