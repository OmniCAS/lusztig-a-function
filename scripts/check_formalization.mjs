// Checks lean/docs/formalization.json (the registry exported from the Lean project in lean/ by
// `python3 scripts/export_formalization.py`): shape, cross references, links to the site's concepts,
// formulas, and that its line numbers point at the declarations in the Lean sources.
// Usage: node scripts/check_formalization.mjs [file]
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import katex from "katex";
import yaml from "js-yaml";

import { STATUS_LABEL, KIND_LABEL, PAPER_STATUS, certifiedTargets } from "../formalization/model.js";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
export const leanCheckout = path.join(root, "lean");
// Mathlib as the Lean project builds it (absent unless lean/ has been built).
const mathlibCheckout = path.join(leanCheckout, ".lake/packages/mathlib");
const file = process.argv[2] ?? path.join(leanCheckout, "docs/formalization.json");

export function checkFormalization(data, conceptIds) {
  const errors = [];
  const fail = message => errors.push(message);
  if (data.schemaVersion !== 2) fail(`unsupported schemaVersion ${data.schemaVersion}`);
  for (const key of ["paper", "repository", "toolchain"]) if (!data[key]) fail(`missing ${key}`);
  // A commit hash, or "main" in a registry exported before the commit that contains it existed.
  if (!/^(?:[0-9a-f]{40}|main)$/.test(data.source?.commit ?? "")) fail("source.commit is neither a commit hash nor main");
  const groups = new Set((data.groups ?? []).map(group => group.id));
  const ids = new Set();
  for (const item of data.items ?? []) {
    if (ids.has(item.id)) fail(`duplicate item ${item.id}`);
    ids.add(item.id);
  }
  const formulas = text => [...String(text ?? "").matchAll(/\\\(([\s\S]*?)\\\)|\\\[([\s\S]*?)\\\]/g)].map(match => match[1] ?? match[2]);
  const checkText = (where, text) => {
    for (const tex of formulas(text)) {
      try { katex.renderToString(tex, { throwOnError: true, strict: "ignore" }); }
      catch (error) { fail(`${where}: formula does not render: ${tex.trim().slice(0, 60)} (${error.message})`); }
    }
    // Code spans and blocks are not links.
    const prose = String(text ?? "").replace(/```[\s\S]*?```/g, "").replace(/`[^`\n]*`/g, "");
    for (const [, id] of prose.matchAll(/\[\[([^\]|]+)(?:\|[^\]]+)?\]\]/g))
      if (!conceptIds.has(id.trim())) fail(`${where}: [[${id}]] is not a concept of the site`);
    for (const [, id] of prose.matchAll(/\(#\/item\/([a-z0-9-]+)\)/g))
      if (!ids.has(id)) fail(`${where}: link to unknown item ${id}`);
  };
  for (const group of data.groups ?? []) checkText(`group ${group.id}`, group.summary);
  for (const item of data.items ?? []) {
    const where = `item ${item.id}`;
    if (!/^[a-z0-9-]+$/.test(item.id)) fail(`${where}: id must be lowercase letters, digits and dashes`);
    if (!item.title) fail(`${where}: missing title`);
    if (!groups.has(item.group)) fail(`${where}: unknown group ${item.group}`);
    if (!(item.status in STATUS_LABEL)) fail(`${where}: unknown status ${item.status}`);
    if (!(item.kind in KIND_LABEL)) fail(`${where}: unknown kind ${item.kind}`);
    for (const id of item.concepts ?? []) if (!conceptIds.has(id)) fail(`${where}: unknown concept ${id}`);
    for (const id of item.uses ?? []) if (!ids.has(id)) fail(`${where}: uses unknown item ${id}`);
    for (const id of item.usedBy ?? []) if (!ids.has(id)) fail(`${where}: usedBy unknown item ${id}`);
    if (item.status === "proved" && !(item.lean ?? []).length) fail(`${where}: proved without a Lean declaration`);
    for (const entry of item.lean ?? []) {
      if (!entry.name || !entry.file || !Number.isInteger(entry.line) || !entry.code)
        fail(`${where}: incomplete Lean declaration ${entry.name ?? "?"}`);
    }
    if (item.certified !== undefined && !Array.isArray(item.certified)) fail(`${where}: certified must be a list`);
    for (const target of certifiedTargets(item))
      if (!(item.lean ?? []).some(entry => entry.name === target))
        fail(`${where}: certified target ${target} is not among its declarations`);
    checkText(where, item.summary);
    checkText(where, item.notes);
  }
  // No cycles among the dependencies: the dependency graph is drawn as a layered graph.
  const state = new Map();
  const byId = new Map((data.items ?? []).map(item => [item.id, item]));
  const visit = id => {
    if (state.get(id) === "done") return;
    if (state.get(id) === "open") { fail(`dependency cycle through ${id}`); return; }
    state.set(id, "open");
    for (const used of byId.get(id)?.uses ?? []) if (byId.has(used)) visit(used);
    state.set(id, "done");
  };
  for (const id of ids) visit(id);
  // The inventory of the paper's numbered items.
  const sections = new Set((data.paperSections ?? []).map(section => section.id));
  if (!(data.paperItems ?? []).length) fail("missing paperItems");
  for (const entry of data.paperItems ?? []) {
    const where = `paper item ${entry.label}`;
    if (!entry.label || !entry.title) fail(`${where}: missing label or title`);
    if (!sections.has(entry.section)) fail(`${where}: unknown section ${entry.section}`);
    if (!(entry.status in PAPER_STATUS)) fail(`${where}: unknown status ${entry.status}`);
    for (const id of entry.items ?? []) if (!ids.has(id)) fail(`${where}: refers to unknown item ${id}`);
    checkText(where, entry.title);
    checkText(where, entry.note);
  }
  return errors;
}

/** Checks the line numbers of the registry against the Lean sources (the project in lean/). */
export function checkAgainstCheckout(data, checkout) {
  const errors = [];
  const sources = new Map();
  for (const item of data.items ?? []) for (const entry of item.lean ?? []) {
    if (!sources.has(entry.file)) {
      const source = path.join(checkout, entry.file);
      sources.set(entry.file, existsSync(source) ? readFileSync(source, "utf8").split("\n") : null);
    }
    const lines = sources.get(entry.file);
    if (!lines) { errors.push(`item ${item.id}: ${entry.file} is not in lean/`); continue; }
    const short = entry.name.split(".").pop();
    if (!(lines[entry.line - 1] ?? "").includes(short))
      errors.push(`item ${item.id}: ${entry.name} is not at lean/${entry.file}:${entry.line}`);
  }
  return errors;
}

const DECLARATION_HEAD = /^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:theorem|lemma|def|structure|inductive|abbrev|instance)\s+([^\s({[:]+)/;

/**
 * Checks content/lean-concepts.yaml (`spec`, the section "Lean 里怎么表达" of concept pages) and its
 * English notes `english`: every key is a concept of the site; every declaration is in the
 * registry `data` or, with `file`, declared in that file of `checkout`; every Mathlib entry has a
 * name, a module and code, and, when `mathlib` (the Mathlib checkout) is given, the module exists
 * and every code line occurs in it; every entry has a note and an English note.
 */
export function checkLeanConcepts(data, conceptIds, spec, english, checkout = leanCheckout, mathlib = null) {
  const errors = [];
  const registered = new Set();
  for (const item of data.items ?? []) for (const entry of item.lean ?? []) {
    registered.add(entry.name);
    registered.add(entry.name.replace(/^LusztigBound\./, ""));
  }
  const declaredIn = new Map();
  const declared = file => {
    if (!declaredIn.has(file)) {
      const source = path.join(checkout, file);
      declaredIn.set(file, existsSync(source)
        ? new Set(readFileSync(source, "utf8").split("\n").map(line => DECLARATION_HEAD.exec(line)?.[1]).filter(Boolean))
        : null);
    }
    return declaredIn.get(file);
  };
  const concepts = spec?.concepts ?? {};
  for (const [id, entry] of Object.entries(concepts)) {
    const where = `lean-concepts ${id}`;
    if (!conceptIds.has(id)) errors.push(`${where}: no such concept`);
    if (!entry?.note?.trim()) errors.push(`${where}: no note`);
    if (!english?.concepts?.[id]?.note?.trim()) errors.push(`${where}: no English note`);
    if (!entry?.decls?.length && !entry?.mathlib?.length) errors.push(`${where}: neither decls nor mathlib`);
    for (const raw of entry?.decls ?? []) {
      const decl = typeof raw === "string" ? { name: raw } : raw ?? {};
      if (!decl.name) { errors.push(`${where}: a declaration without a name`); continue; }
      if (decl.file) {
        const names = declared(decl.file);
        const parts = decl.name.split(".");
        if (!names) errors.push(`${where}: ${decl.file} is not in lean/`);
        else if (!parts.some((_, start) => names.has(parts.slice(start).join("."))))
          errors.push(`${where}: ${decl.name} is not declared in lean/${decl.file}`);
      } else if (!registered.has(decl.name)) errors.push(`${where}: ${decl.name} is not in the registry (give its file)`);
    }
    for (const decl of entry?.mathlib ?? []) {
      if (!decl?.name || !decl?.module || !decl?.code) { errors.push(`${where}: a Mathlib entry needs name, module and code`); continue; }
      if (!mathlib) continue;
      const source = path.join(mathlib, `${decl.module.replaceAll(".", "/")}.lean`);
      if (!existsSync(source)) { errors.push(`${where}: Mathlib module ${decl.module} not found`); continue; }
      // A line may leave out a leading attribute such as `@[no_expose]`.
      const lines = new Set(readFileSync(source, "utf8").split("\n")
        .flatMap(line => [line.trim(), line.trim().replace(/^@\[[^\]]*\]\s*/, "")]));
      for (const line of decl.code.split("\n").map(text => text.trim()).filter(Boolean))
        if (!lines.has(line)) errors.push(`${where}: ${decl.name}: line not in ${decl.module}: ${line}`);
    }
  }
  for (const id of Object.keys(english?.concepts ?? {}))
    if (!Object.hasOwn(concepts, id)) errors.push(`lean-concepts (English) ${id}: no such entry`);
  return errors;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const data = JSON.parse(readFileSync(file, "utf8"));
  const registry = yaml.load(readFileSync(path.join(root, "content/registry.yaml"), "utf8"));
  const errors = [
    ...checkFormalization(data, new Set(registry.concepts.map(concept => concept.id))),
    ...checkAgainstCheckout(data, leanCheckout),
    ...checkLeanConcepts(
      data,
      new Set(registry.concepts.map(concept => concept.id)),
      yaml.load(readFileSync(path.join(root, "content/lean-concepts.yaml"), "utf8")),
      yaml.load(readFileSync(path.join(root, "content/en/lean-concepts.yaml"), "utf8")),
      leanCheckout,
      existsSync(mathlibCheckout) ? mathlibCheckout : null,
    ),
  ];
  for (const error of errors) console.error(`error: ${error}`);
  const proved = data.items.filter(item => item.status === "proved").length;
  console.log(`Formalization: ${data.items.length} items (${proved} proved), ${data.paperItems?.length ?? 0} paper items, ` +
    `line numbers checked against lean/, concept sections checked${existsSync(mathlibCheckout) ? " (Mathlib code against lean/.lake)" : ""}, ${errors.length} errors.`);
  process.exit(errors.length ? 1 : 0);
}
