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
const checkText = (where, text) => {
  for (const tex of formulas(text)) {
    try { katex.renderToString(tex, { throwOnError: true, strict: "ignore" }); }
    catch (error) { fail(`${where}: formula does not render: ${tex.trim().slice(0, 60)}`); }
  }
  for (const [, id] of String(text ?? "").matchAll(/\[\[([^\]|]+)(?:\|[^\]]+)?\]\]/g))
    if (!conceptIds.has(id.trim())) fail(`${where}: [[${id}]] is not a concept`);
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

for (const error of errors) console.error(`error: ${error}`);
const summaries = Object.values(english.concepts ?? {}).filter(entry => entry?.summary).length;
console.log(`English: ${summaries}/${conceptIds.size} concept summaries, ${bodies.length}/${conceptIds.size} concept bodies, ` +
  `${leanItems}/${leanTotal} formalization items, ${leanPaper}/${leanPaperTotal} paper items, ${errors.length} errors.`);
process.exit(errors.length ? 1 : 0);
