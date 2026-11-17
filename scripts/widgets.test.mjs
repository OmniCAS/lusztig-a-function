// Tests of the interactive figures (src/widgets/): the exact engine, the agreement of the pictures
// with the algebra, the structure constants f_{x,y,z} against the case data (content/cases/*.json,
// computed independently by scripts/compute_cases.py), and the ```widget blocks of the pages: every
// block is valid, the Chinese and English pages have the same blocks, and the initial state of
// each block is the example that the text around it works out.
//   node --test scripts/widgets.test.mjs
import assert from "node:assert/strict";
import { existsSync, readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { allPaths, expansion, weightVars, coneData, walk, rootLabel } from "../src/widgets/coxeter.js";
import { buildGroup } from "../src/widgets/groups.js";
import { parseWidgetBlock } from "../src/markdown.js";
import * as cone from "../src/widgets/cone.js";
import * as folds from "../src/widgets/folds.js";
import * as chambers from "../src/widgets/chambers.js";
import { pictureChecks, siteChecks, affineConeChecks, foldChecks, walkChecks } from "./widget-checks.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const tr = (zh) => zh;
const expectOk = (checks) => { for (const c of checks) assert.ok(c.ok, `${c.label}${c.detail ? ` — ${c.detail}` : ""}`); };

test("pictures agree with the exact computation", () => {
  for (const id of ["A2", "B2", "G2", "A1t", "A2t"]) expectOk(pictureChecks(buildGroup(id), tr));
});

test("facts quoted on the site and in the report", () => {
  expectOk(siteChecks(tr));
  expectOk(affineConeChecks(buildGroup("A2t", { R: 13 }), tr));
  expectOk(foldChecks(tr));
  expectOk(walkChecks(tr));
});

test("f_{x,y,z} from fold paths equals the case data", () => {
  const cases = path.join(root, "content/cases");
  for (const [file, id, R] of [["a2", "A2"], ["b2", "B2"], ["g2", "G2"], ["b2-unequal", "B2"], ["affine-a1", "A1t", 13], ["affine-a1-unequal", "A1t", 13], ["affine-a2", "A2t", 9]]) {
    const data = JSON.parse(readFileSync(path.join(cases, `${file}.json`), "utf8"));
    const { G } = buildGroup(id, R ? { R } : {});
    const cls = weightVars(data.L);
    // Our ξ variables are the distinct weights; the case data lists its ξ's with their weights.
    const order = data.xi.map((x) => cls[data.L.indexOf(x.weight)]);
    const elem = data.elements.map((e) => G.fromWord(e.word));
    let pairs = 0;
    for (const [key, terms] of Object.entries(data.f)) {
      const [x, y] = key.split(",").map(Number);
      const ours = expansion(allPaths(G, "left", [...G.words[elem[x]]].reverse(), elem[y]), cls, data.L);
      const theirs = new Map(terms.map(([z, poly]) => [elem[z], new Map(poly.map((t) => {
        const exps = new Array(Math.max(...cls) + 1).fill(0);
        order.forEach((c, i) => { exps[c] = t[i]; });
        return [exps.join(","), t.at(-1)];
      }))]));
      const same = ours.size === theirs.size && [...ours].every(([z, p]) => theirs.has(z) && p.size === theirs.get(z).size && [...p].every(([k, c]) => theirs.get(z).get(k) === c));
      assert.ok(same, `${file}: f_{${data.elements[x].name},${data.elements[y].name},·} differs`);
      pairs++;
    }
    assert.ok(pairs > 0, `${file}: no pairs`);
  }
});

// ---------------------------------------------------------------- the ```widget blocks of the pages

function markdownFiles(dir) {
  return readdirSync(dir, { withFileTypes: true }).flatMap((entry) => {
    const file = path.join(dir, entry.name);
    return entry.isDirectory() ? markdownFiles(file) : entry.name.endsWith(".md") ? [file] : [];
  });
}
const blocks = (file) => [...readFileSync(file, "utf8").matchAll(/^```widget (\w+)\n([\s\S]*?)\n```$/gm)].map((m) => ({ type: m[1], ...parseWidgetBlock(m[2]) }));
const pages = new Map(markdownFiles(path.join(root, "content")).map((file) => [path.relative(path.join(root, "content"), file), blocks(file)]).filter(([, b]) => b.length));
const MODULES = { cone, folds, chambers };

const A2 = buildGroup("A2");
const name = (G, w) => G.name(w);
const label = (real, v) => rootLabel(real.G, v, real.spec.alpha);

// What the text around each block works out; the block's initial state must show exactly this.
const EXPECTED = {
  "overview/sharp.md": [shortArgumentStep],
  "concepts/boundary-simple-roots.md": [shortArgumentStep],
  "concepts/cone-boundary.md": [(b) => {
    const { G } = A2;
    const C = coneData(G, cone.initialState(b).w);
    assert.deepEqual(C.members.map((c) => name(G, c)).sort(), ["e", "s"]); // C(st) = {e, s}
    assert.deepEqual(C.boundary.map((v) => label(A2, v)).sort(), ["αₛ+αₜ", "αₜ"]);
  }],
  "concepts/fold-paths.md": [(b) => {
    const st = folds.initialState(b);
    assert.equal(Object.fromEntries(folds.expansionText(st)).sts, "ξ³ + ξ"); // f_{w0,w0,w0}
    assert.deepEqual(st.choices, [true, true, true]); // the path "fold, fold, fold"
  }],
  "concepts/deletion-expansion.md": [(b) => {
    // T_{st}T_{ts} = T_e + ξT_s + ξT_{sts}; after deleting position 1 the letter s cannot be deleted.
    assert.deepEqual(folds.expansionText(folds.initialState(b)), [["e", "1"], ["s", "ξ"], ["sts", "ξ"]]);
  }],
  "concepts/chamber-path.md": [(b) => {
    assert.deepEqual(folds.unfoldedText(folds.initialState(b)), { walls: ["αₜ", "αₛ+αₜ", "αₛ"], homes: ["t", "ts", "sts"], separated: true });
  }],
  "concepts/longest-element-square.md": [(b) => {
    // T_{sts}^2 = T_e + ξ(T_s + T_t) + ξ²(T_st + T_ts) + (ξ³ + ξ)T_sts.
    assert.deepEqual(folds.expansionText(folds.initialState(b)), [["e", "1"], ["s", "ξ"], ["t", "ξ"], ["st", "ξ²"], ["ts", "ξ²"], ["sts", "ξ³ + ξ"]]);
  }],
  "concepts/chamber-distance.md": [(b) => {
    assert.deepEqual(chambers.crossedWalls(chambers.initialState(b)), ["αₛ", "αₛ+αₜ", "αₜ"]); // C → sC → stC → stsC
  }],
  "concepts/inversion-set.md": [(b) => {
    const st = chambers.initialState(b);
    assert.equal(st.mode, "winv");
    assert.deepEqual(A2.G.inversionSet(st.w).map((v) => label(A2, v)), ["αₛ+αₜ", "αₜ"]); // β₁ = tα_s, β₂ = α_t
  }],
  "concepts/chambers-tits-cone.md": [(b) => {
    assert.equal(buildGroup(chambers.initialState(b).gid).G.size, 6); // 6 chambers ↔ 6 elements
  }],
};

/** The short argument in A₂, C = C(s), d = ts, j = t: one step with J = {t}, I = {s,t}, u = ts, c = e. */
function shortArgumentStep(b) {
  const { G } = A2;
  const st = cone.initialState(b);
  const C = coneData(G, st.w);
  assert.deepEqual(C.members.map((c) => name(G, c)).sort(), ["e", "t", "ts"]);
  assert.deepEqual(C.boundary.map((v) => label(A2, v)), ["αₛ"]);
  const steps = walk(G, C, st.d, st.j);
  assert.equal(steps.length, 2);
  const [one, done] = steps;
  const [s, t] = ["s", "t"].map((x) => G.names.indexOf(x));
  assert.deepEqual([one.J, one.I, name(G, one.u), name(G, one.c), one.ok], [[t], [s, t], "ts", "e", true]);
  assert.ok(done.done && done.ok);
  assert.equal(st.steps, Infinity); // the figure shows the whole walk, like the static figure it replaces
}

test("every ```widget block is valid and its fallback exists", () => {
  assert.ok(pages.size > 0);
  for (const [file, list] of pages) for (const b of list) {
    assert.ok(MODULES[b.type], `${file}: unknown widget type ${b.type}`);
    assert.doesNotThrow(() => MODULES[b.type].initialState(b), `${file}: ${b.type}`);
    assert.ok(b.caption, `${file}: a ${b.type} block without a caption`);
    if (b.fallback) assert.ok(existsSync(path.join(root, "public", b.fallback)), `${file}: missing ${b.fallback}`);
  }
});

test("the English pages have the same blocks as the Chinese ones", () => {
  const params = ({ caption, alt, ...rest }) => rest;
  for (const [file, list] of pages) {
    if (file.startsWith("en/")) continue;
    const english = pages.get(`en/${file}`);
    if (!existsSync(path.join(root, "content/en", file))) continue;
    assert.deepEqual(english?.map(params), list.map(params), `en/${file}: the blocks differ from ${file}`);
  }
  for (const file of pages.keys()) if (file.startsWith("en/")) assert.ok(pages.has(file.slice(3)), `${file}: no such block in the Chinese page`);
});

test("each block starts at the example of its page", () => {
  for (const [file, list] of pages) {
    const key = file.replace(/^en\//, "");
    const expected = EXPECTED[key];
    assert.ok(expected, `${file}: add the example of this page to EXPECTED`);
    assert.equal(list.length, expected.length, `${file}: ${list.length} blocks, ${expected.length} expected`);
    list.forEach((b, i) => expected[i](b));
  }
});
