// Checks the English versions in content/en/ against the Chinese sources: every layer, kind,
// status, key result and concept named in content/en/registry.yaml exists in
// content/registry.yaml; every content/en/concepts/<id>.md is a concept; formulas render.
// Missing English texts are fine (the site falls back to Chinese); they are only counted.
import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import katex from "katex";
import yaml from "js-yaml";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const registry = yaml.load(readFileSync(path.join(root, "content/registry.yaml"), "utf8"));
const english = yaml.load(readFileSync(path.join(root, "content/en/registry.yaml"), "utf8")) ?? {};
const errors = [];
const fail = message => errors.push(message);

const formulas = text => [...String(text ?? "").matchAll(/\\\(([\s\S]*?)\\\)|\\\[([\s\S]*?)\\\]/g)].map(m => m[1] ?? m[2]);
// Wiki links resolve to concepts; the experiment pages may also link to other experiments
// (`linkIds`, as content/experiments/*.md do, see check_experiments.mjs).
const checkText = (where, text, linkIds = null) => {
  for (const tex of formulas(text)) {
    try { katex.renderToString(tex, { throwOnError: true, strict: "ignore" }); }
    catch (error) { fail(`${where}: formula does not render: ${tex.trim().slice(0, 60)}`); }
  }
  for (const [, id] of String(text ?? "").matchAll(/\[\[([^\]|]+)(?:\|[^\]]+)?\]\]/g))
    if (!conceptIds.has(id.trim()) && !linkIds?.has(id.trim())) fail(`${where}: [[${id}]] is not a concept${linkIds ? " or an experiment" : ""}`);
};

const conceptIds = new Set(registry.concepts.map(concept => concept.id));
const layerIds = new Set(registry.layers.map(layer => layer.id));
for (const id of Object.keys(english.layers ?? {})) if (!layerIds.has(id)) fail(`layers.${id}: no such layer`);
for (const id of Object.keys(english.kinds ?? {})) if (!(id in registry.kinds)) fail(`kinds.${id}: no such kind`);
for (const id of Object.keys(english.statuses ?? {})) if (!(id in registry.statuses)) fail(`statuses.${id}: no such status`);
const targetIds = new Set((registry.targets ?? []).map(target => target.id));
for (const id of Object.keys(english.targets ?? {})) if (!targetIds.has(id)) fail(`targets.${id}: no such key result`);
for (const [id, entry] of Object.entries(english.concepts ?? {})) {
  if (!conceptIds.has(id)) fail(`concepts.${id}: no such concept`);
  checkText(`concepts.${id}.summary`, entry?.summary);
}
// English versions of source entries (`sources: { <Chinese entry>: <English> }`): keys must be
// entries of some concept; entries containing Chinese are counted.
const allSources = new Set(registry.concepts.flatMap(concept => (concept.sources ?? []).map(String)));
for (const key of Object.keys(english.sources ?? {})) if (!allSources.has(key)) fail(`sources["${key}"]: no concept has this source`);
const chineseSources = [...allSources].filter(source => /[\u4e00-\u9fff]/.test(source));
const englishSources = chineseSources.filter(source => english.sources?.[source]).length;
const bodyDir = path.join(root, "content/en/concepts");
const bodies = existsSync(bodyDir) ? readdirSync(bodyDir).filter(name => name.endsWith(".md")) : [];
for (const name of bodies) {
  const id = name.replace(/\.md$/, "");
  if (!conceptIds.has(id)) fail(`content/en/concepts/${name}: no such concept`);
  checkText(`content/en/concepts/${name}`, readFileSync(path.join(bodyDir, name), "utf8"));
}
// The formalization registry's English texts (content/en/formalization.yaml, see
// formalization/english.js) against lean/docs/formalization.json.
const registryJson = path.join(root, "lean/docs/formalization.json");
const leanEnglishFile = path.join(root, "content/en/formalization.yaml");
let leanItems = 0, leanPaper = 0, leanTotal = 0, leanPaperTotal = 0;
if (existsSync(registryJson) && existsSync(leanEnglishFile)) {
  const data = JSON.parse(readFileSync(registryJson, "utf8"));
  const lean = yaml.load(readFileSync(leanEnglishFile, "utf8")) ?? {};
  const groups = new Set((data.groups ?? []).map(group => group.id));
  const sections = new Set((data.paperSections ?? []).map(section => section.id));
  const items = new Set((data.items ?? []).map(item => item.id));
  const labels = new Set((data.paperItems ?? []).map(entry => entry.label));
  leanTotal = items.size; leanPaperTotal = labels.size;
  for (const [id, entry] of Object.entries(lean.groups ?? {})) {
    if (!groups.has(id)) fail(`formalization groups.${id}: no such group`);
    checkText(`formalization groups.${id}`, entry?.summary);
  }
  for (const id of Object.keys(lean.sections ?? {})) if (!sections.has(id)) fail(`formalization sections.${id}: no such section`);
  for (const [id, entry] of Object.entries(lean.items ?? {})) {
    if (!items.has(id)) fail(`formalization items.${id}: no such item`);
    for (const key of ["title", "summary", "notes"]) checkText(`formalization items.${id}.${key}`, entry?.[key]);
    for (const [, link] of String(entry?.notes ?? "").concat(entry?.summary ?? "").matchAll(/\(#\/item\/([a-z0-9-]+)\)/g))
      if (!items.has(link)) fail(`formalization items.${id}: link to unknown item ${link}`);
    if (entry?.title) leanItems += 1;
  }
  for (const [label, entry] of Object.entries(lean.paperItems ?? {})) {
    if (!labels.has(label)) fail(`formalization paperItems["${label}"]: no such paper item`);
    for (const key of ["title", "note"]) checkText(`formalization paperItems["${label}"].${key}`, entry?.[key]);
    if (entry?.title) leanPaper += 1;
  }
}

// Experiments and cases (content/en/experiments.yaml, experiments/*.md, cases.yaml, cases/*.md).
const experimentsRegistry = yaml.load(readFileSync(path.join(root, "content/experiments/experiments.yaml"), "utf8"));
const experimentIds = new Set(experimentsRegistry.experiments.map(entry => entry.id));
const englishExperiments = yaml.load(readFileSync(path.join(root, "content/en/experiments.yaml"), "utf8")) ?? {};
for (const id of Object.keys(englishExperiments.categories ?? {}))
  if (!experimentsRegistry.categories.some(category => category.id === id)) fail(`experiments categories.${id}: no such category`);
for (const id of Object.keys(englishExperiments.outcomes ?? {}))
  if (!(id in experimentsRegistry.outcomes)) fail(`experiments outcomes.${id}: no such outcome`);
for (const [id, entry] of Object.entries(englishExperiments.experiments ?? {})) {
  if (!experimentIds.has(id)) fail(`experiments.${id}: no such experiment`);
  for (const key of ["title", "question", "method", "scale", "result", "reproduce"]) checkText(`experiments.${id}.${key}`, entry?.[key], experimentIds);
}
const archiveLabels = new Set(experimentsRegistry.experiments.flatMap(entry => ["code", "artifacts", "reports"]
  .flatMap(key => entry[key] ?? []).map(String).filter(ref => ref.startsWith("archive:")).map(ref => ref.slice("archive:".length))));
for (const label of Object.keys(englishExperiments.archives ?? {}))
  if (!archiveLabels.has(label)) fail(`experiments archives["${label}"]: no such archive entry`);
const experimentDir = path.join(root, "content/en/experiments");
const experimentPages = existsSync(experimentDir) ? readdirSync(experimentDir).filter(name => name.endsWith(".md")) : [];
for (const name of experimentPages) {
  const id = name.replace(/\.md$/, "");
  if (!experimentIds.has(id) && !["overview", "timeline"].includes(id)) fail(`content/en/experiments/${name}: no such experiment`);
  checkText(`content/en/experiments/${name}`, readFileSync(path.join(experimentDir, name), "utf8"), experimentIds);
}
const caseIds = new Set(JSON.parse(readFileSync(path.join(root, "content/cases/index.json"), "utf8")).map(item => item.id));
const englishCases = yaml.load(readFileSync(path.join(root, "content/en/cases.yaml"), "utf8")) ?? {};
for (const id of Object.keys(englishCases.titles ?? {})) if (!caseIds.has(id)) fail(`cases titles.${id}: no such case`);
const caseDir = path.join(root, "content/en/cases");
const casePages = existsSync(caseDir) ? readdirSync(caseDir).filter(name => name.endsWith(".md")) : [];
for (const name of casePages) {
  if (!caseIds.has(name.replace(/\.md$/, ""))) fail(`content/en/cases/${name}: no such case`);
  checkText(`content/en/cases/${name}`, readFileSync(path.join(caseDir, name), "utf8"));
}

for (const error of errors) console.error(`error: ${error}`);
const summaries = Object.values(english.concepts ?? {}).filter(entry => entry?.summary).length;
console.log(`English: ${summaries}/${conceptIds.size} concept summaries, ${bodies.length}/${conceptIds.size} concept bodies, ` +
  `${leanItems}/${leanTotal} formalization items, ${leanPaper}/${leanPaperTotal} paper items, ` +
  `${Object.keys(englishExperiments.experiments ?? {}).length}/${experimentIds.size} experiments (${experimentPages.length} pages), ` +
  `${Object.keys(englishCases.titles ?? {}).length}/${caseIds.size} cases (${casePages.length} pages), ` +
  `${englishSources}/${chineseSources.length} sources, ${errors.length} errors.`);
process.exit(errors.length ? 1 : 0);
