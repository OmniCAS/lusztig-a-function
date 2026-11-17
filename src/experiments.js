import yaml from "js-yaml";
import { tr } from "./i18n.js";

import registrySource from "../content/experiments/experiments.yaml?raw";

const pageModules = import.meta.glob("../content/experiments/*.md", {
  eager: true,
  query: "?raw",
  import: "default",
});

const pages = new Map(
  Object.entries(pageModules).map(([path, source]) => [path.split("/").at(-1).replace(/\.md$/, ""), source]),
);

const registry = yaml.load(registrySource);

export const roots = registry.roots;
export const categories = registry.categories;
export const outcomes = registry.outcomes;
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

export const experiments = registry.experiments.map((entry, order) => ({
  ...entry,
  order,
  start: isoDate(entry.period?.start),
  end: isoDate(entry.period?.end),
  body: entry.body ?? pages.get(entry.id) ?? "",
}));

export const experimentById = new Map(experiments.map((entry) => [entry.id, entry]));
export const overviewSource = pages.get("overview") ?? "";
export const timelineSource = pages.get("timeline") ?? "";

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
