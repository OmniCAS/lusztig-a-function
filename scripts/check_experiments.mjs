#!/usr/bin/env node
// Validate content/experiments: registry fields, page sections, links, formulas.
// Usage (from lusztig/): node scripts/check_experiments.mjs

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import katex from "katex";
import yaml from "js-yaml";

const siteRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const here = path.join(siteRoot, "content", "experiments");

const errors = [];
const warnings = [];
const err = (m) => errors.push(m);
const warn = (m) => warnings.push(m);

const OUTCOMES = ["confirmed", "refuted", "evidence", "partial", "abandoned", "ongoing", "superseded"];
const SECTIONS = ["## 问题", "## 方法", "## 规模与参数", "## 结果", "## 结论与局限", "## 复现", "## 出处"];
const REQUIRED_FIELDS = ["id", "title", "category", "period", "question", "method", "scale", "result", "outcome", "code", "artifacts", "reports", "concepts", "reproduce"];
const FORBIDDEN = [/学习路径/, /已掌握/, /下一步建议/, /建议下一步/, /第\s*\d+\s*站/, /选路线/];
const PATH_PREFIX = /^(repo|project|env|site|archive):\S+$/;
const EXTRA_PAGES = ["timeline.md", "overview.md"];

function isoDate(v) {
  if (v instanceof Date) return v.toISOString().slice(0, 10);
  if (typeof v === "string" && /^\d{4}-\d{2}-\d{2}$/.test(v)) return v;
  return null;
}

const registry = yaml.load(fs.readFileSync(path.join(siteRoot, "content", "registry.yaml"), "utf8"));
const conceptIds = new Set((registry.concepts || []).map((c) => c.id));

const doc = yaml.load(fs.readFileSync(path.join(here, "experiments.yaml"), "utf8"));
const entries = doc.experiments;
const categoryIds = new Set((doc.categories || []).map((c) => c.id));
for (const o of OUTCOMES) if (!doc.outcomes?.[o]) err(`outcomes: missing label for ${o}`);

const ids = new Set();
for (const e of entries) {
  const where = `entry ${e?.id ?? "?"}`;
  for (const f of REQUIRED_FIELDS) if (!(f in e)) err(`${where}: missing field ${f}`);
  if (typeof e.id !== "string" || !/^[a-z0-9]+(-[a-z0-9]+)*$/.test(e.id)) err(`${where}: id not kebab-case`);
  if (ids.has(e.id)) err(`${where}: duplicate id`);
  if (conceptIds.has(e.id)) err(`${where}: id collides with a registry concept id`);
  ids.add(e.id);
  if (!categoryIds.has(e.category)) err(`${where}: unknown category ${e.category}`);
  if (!OUTCOMES.includes(e.outcome)) err(`${where}: invalid outcome ${e.outcome}`);
  if (e.outcome === "superseded" && !e.superseded_by) err(`${where}: superseded without superseded_by`);

  const p = e.period || {};
  const start = p.start == null ? null : isoDate(p.start);
  const end = p.end == null ? null : isoDate(p.end);
  if (p.start != null && !start) err(`${where}: bad period.start`);
  if (p.end != null && !end) err(`${where}: bad period.end`);
  if ((p.start == null || p.end == null) && !e.period_note) err(`${where}: open period needs period_note`);
  if (start && end && start > end) err(`${where}: period.start after period.end`);

  for (const f of ["code", "artifacts", "reports", "concepts"]) {
    if (!Array.isArray(e[f])) err(`${where}: ${f} must be a list`);
  }
  for (const f of ["code", "artifacts", "reports"]) {
    for (const s of e[f] || []) if (!PATH_PREFIX.test(s)) err(`${where}: ${f} reference without repo:/project:/env:/site:/archive: prefix: ${s}`);
  }
  for (const c of e.concepts || []) if (!conceptIds.has(c)) err(`${where}: unknown concept ${c}`);
}

for (const e of entries) {
  if (e.superseded_by && !ids.has(e.superseded_by)) err(`entry ${e.id}: superseded_by ${e.superseded_by} does not exist`);
  if (e.superseded_by === e.id) err(`entry ${e.id}: superseded_by itself`);
}

function stripCode(text) {
  return text.replace(/```[\s\S]*?```/g, "").replace(/`[^`\n]*`/g, "");
}

function checkLinks(file, text) {
  for (const m of stripCode(text).matchAll(/\[\[([^\]|]+)(?:\|[^\]]*)?\]\]/g)) {
    const id = m[1].trim();
    if (!conceptIds.has(id) && !ids.has(id)) err(`${file}: unresolved link [[${id}]]`);
  }
}

let formulas = 0;
function checkMath(file, text) {
  const prose = stripCode(text);
  for (const m of prose.matchAll(/\\\[([\s\S]*?)\\\]|\\\(([\s\S]*?)\\\)/g)) {
    formulas += 1;
    const tex = (m[1] ?? m[2]).trim();
    try {
      katex.renderToString(tex, { throwOnError: true, strict: "ignore", displayMode: m[1] != null });
    } catch (e) {
      err(`${file}: KaTeX error in ${tex.slice(0, 60)}: ${e.message.split("\n")[0]}`);
    }
  }
}

function checkStyle(file, text) {
  const prose = stripCode(text);
  if (/\$/.test(prose)) err(`${file}: '$' math delimiter outside code`);
  for (const re of FORBIDDEN) if (re.test(prose)) err(`${file}: forbidden wording ${re}`);
}

for (const e of entries) {
  for (const f of ["title", "question", "method", "scale", "result"]) if (typeof e[f] === "string") checkMath(`${e.id}.${f}`, e[f]);
  const file = `${e.id}.md`;
  const full = path.join(here, file);
  if (!fs.existsSync(full)) {
    err(`missing ${file}`);
    continue;
  }
  const text = fs.readFileSync(full, "utf8");
  const outsideFences = text.replace(/```[\s\S]*?```/g, "");
  const heads = outsideFences.split("\n").filter((l) => l.startsWith("## ")).map((l) => l.trim());
  if (JSON.stringify(heads) !== JSON.stringify(SECTIONS)) err(`${file}: sections must be exactly ${SECTIONS.join(" / ")}; got ${heads.join(" / ")}`);
  if (/^# /m.test(outsideFences)) err(`${file}: H1 not allowed`);
  checkLinks(file, text);
  checkStyle(file, text);
  checkMath(file, text);
}

const known = new Set([...[...ids].map((i) => `${i}.md`), ...EXTRA_PAGES]);
for (const f of fs.readdirSync(here)) {
  if (f.endsWith(".md") && !known.has(f)) warn(`stray markdown file ${f}`);
}

for (const f of EXTRA_PAGES) {
  const full = path.join(here, f);
  if (!fs.existsSync(full)) {
    err(`missing ${f}`);
    continue;
  }
  const text = fs.readFileSync(full, "utf8");
  checkLinks(f, text);
  checkStyle(f, text);
  checkMath(f, text);
  if (f === "timeline.md") {
    for (const id of ids) if (!text.includes(id)) err(`timeline.md: experiment ${id} not referenced`);
  }
}

const byOutcome = {};
for (const e of entries) byOutcome[e.outcome] = (byOutcome[e.outcome] || 0) + 1;

for (const w of warnings) console.log(`warning: ${w}`);
for (const m of errors) console.log(`error: ${m}`);
console.log(`experiments: ${entries.length}; formulas: ${formulas}; by outcome: ${JSON.stringify(byOutcome)}`);
console.log(errors.length ? `FAIL (${errors.length} errors)` : "OK");
process.exit(errors.length ? 1 : 0);
