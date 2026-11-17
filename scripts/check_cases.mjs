#!/usr/bin/env node
// Validate content/cases: index vs data files, internal consistency of the data, intro pages.
// Usage (from lusztig/): node scripts/check_cases.mjs

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import katex from "katex";
import yaml from "js-yaml";

const siteRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const here = path.join(siteRoot, "content", "cases");

const errors = [];
const err = (m) => errors.push(m);
const FORBIDDEN = [/学习路径/, /已掌握/, /进度/, /下一步建议/, /建议下一步/, /第\s*\d+\s*站/, /选路线/];

const registry = yaml.load(fs.readFileSync(path.join(siteRoot, "content", "registry.yaml"), "utf8"));
const conceptIds = new Set((registry.concepts || []).map((c) => c.id));
const index = JSON.parse(fs.readFileSync(path.join(here, "index.json"), "utf8"));
const caseIds = new Set(index.map((item) => item.id));

let formulas = 0;
function checkIntro(file, text) {
  const prose = text.replace(/```[\s\S]*?```/g, "").replace(/`[^`\n]*`/g, "");
  if (/\$/.test(prose)) err(`${file}: '$' math delimiter outside code`);
  if (/^#{1,2} /m.test(prose)) err(`${file}: headings not allowed in case intros`);
  for (const re of FORBIDDEN) if (re.test(prose)) err(`${file}: forbidden wording ${re}`);
  for (const m of prose.matchAll(/\[\[([^\]|]+)(?:\|[^\]]*)?\]\]/g)) {
    if (!conceptIds.has(m[1].trim())) err(`${file}: unresolved link [[${m[1]}]]`);
  }
  for (const m of prose.matchAll(/\]\(#\/(c|case)\/([a-z0-9-]+)\)/g)) {
    const ok = m[1] === "c" ? conceptIds.has(m[2]) : caseIds.has(m[2]);
    if (!ok) err(`${file}: unresolved link #/${m[1]}/${m[2]}`);
  }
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

const xiDegree = (data, term) => term.slice(0, -1).reduce((sum, e, j) => sum + e * data.xi[j].weight, 0);

function checkData(item, data) {
  const where = `${item.id}.json`;
  for (const key of ["NL", "finite", "order"]) {
    if (JSON.stringify(item[key]) !== JSON.stringify(data[key])) err(`${where}: index.${key} differs from data`);
  }
  for (const c of item.concepts) if (!conceptIds.has(c)) err(`index ${item.id}: unknown concept ${c}`);
  const NL = Math.max(...data.spherical.map((row) => row.L));
  if (NL !== data.NL) err(`${where}: NL ${data.NL} != max L(w_I) ${NL}`);

  let maxF = 0;
  for (let x = 0; x < data.nf; x += 1) {
    for (let y = 0; y < data.nf; y += 1) {
      const terms = data.f[`${x},${y}`];
      if (!terms?.length) {
        err(`${where}: missing f for (${x},${y})`);
        continue;
      }
      let rowMax = 0;
      for (const [z, poly, deg] of terms) {
        if (poly.some((term) => term.at(-1) <= 0)) err(`${where}: f_{${x},${y},${z}} has a non-positive coefficient`);
        const d = Math.max(...poly.map((term) => xiDegree(data, term)));
        if (d !== deg) err(`${where}: deg f_{${x},${y},${z}} recorded ${deg}, computed ${d}`);
        rowMax = Math.max(rowMax, d);
      }
      if (data.fdeg[x][y] !== rowMax) err(`${where}: fdeg[${x}][${y}] != max deg`);
      maxF = Math.max(maxF, rowMax);
    }
  }
  if (maxF !== data.maxDegF.value) err(`${where}: maxDegF ${data.maxDegF.value} != ${maxF}`);
  if (maxF > data.NL) err(`${where}: deg f exceeds N_L(W)`);

  const aValues = data.elements.slice(0, data.nh).map((el) => el.a);
  const maxA = Math.max(...aValues);
  if (maxA !== data.maxA.value) err(`${where}: maxA ${data.maxA.value} != ${maxA}`);
  if (maxA > data.NL) err(`${where}: a exceeds N_L(W)`);
  if (data.finite && (maxF !== data.NL || maxA !== data.NL)) err(`${where}: finite W must attain N_L(W)`);
  if (data.cells && data.cells.twoSided.flat().length !== data.order) err(`${where}: two-sided cells do not partition W`);
}

for (const item of index) {
  const json = path.join(here, `${item.id}.json`);
  const md = path.join(here, `${item.id}.md`);
  if (!fs.existsSync(json)) err(`missing ${item.id}.json`);
  else checkData(item, JSON.parse(fs.readFileSync(json, "utf8")));
  if (!fs.existsSync(md)) err(`missing ${item.id}.md`);
  else checkIntro(`${item.id}.md`, fs.readFileSync(md, "utf8"));
}
for (const f of fs.readdirSync(here)) {
  const id = f.replace(/\.(json|md)$/, "");
  if (f !== "index.json" && !caseIds.has(id)) err(`stray file ${f}`);
}

for (const m of errors) console.log(`error: ${m}`);
console.log(`cases: ${index.length}; intro formulas: ${formulas}`);
console.log(errors.length ? `FAIL (${errors.length} errors)` : "OK");
process.exit(errors.length ? 1 : 0);
