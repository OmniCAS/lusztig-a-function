import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";

import yaml from "js-yaml";

import {
  PAPER_ID, PAPER_STATUS, siteIndex, certifiedTargets, challengeConfig, closure, conceptIndex, coverage,
  matchesQuery, paperPage, paperRefKey, sourceURL, statusLabel,
} from "../formalization/model.js";
import { checkAgainstCheckout, checkFormalization, checkLeanConcepts, leanCheckout } from "./check_formalization.mjs";

const data = JSON.parse(readFileSync(new URL("../lean/docs/formalization.json", import.meta.url), "utf8"));
const registry = yaml.load(readFileSync(new URL("../content/registry.yaml", import.meta.url), "utf8"));
const paperIndex = JSON.parse(readFileSync(new URL("../content/paper-index.json", import.meta.url), "utf8"));
const conceptIds = new Set(registry.concepts.map(concept => concept.id));
const byId = new Map(data.items.map(item => [item.id, item]));
const leanConcepts = yaml.load(readFileSync(new URL("../content/lean-concepts.yaml", import.meta.url), "utf8"));
const leanConceptsEnglish = yaml.load(readFileSync(new URL("../content/en/lean-concepts.yaml", import.meta.url), "utf8"));

test("the committed registry passes the checks", () => {
  assert.deepEqual(checkFormalization(data, conceptIds), []);
});

test("the checks report broken references", () => {
  const broken = structuredClone(data);
  broken.items[0].concepts = ["no-such-concept"];
  broken.items[1].uses = ["no-such-item"];
  broken.items[2].summary = "see [[missing-concept]] and \\(\\frac{1\\)";
  broken.paperItems[0].items = ["no-such-item"];
  broken.paperItems[1].status = "done";
  const errors = checkFormalization(broken, conceptIds).join("\n");
  assert.match(errors, /unknown concept no-such-concept/);
  assert.match(errors, /uses unknown item no-such-item/);
  assert.match(errors, /\[\[missing-concept\]\] is not a concept of the site/);
  assert.match(errors, /formula does not render/);
  assert.match(errors, /refers to unknown item no-such-item/);
  assert.match(errors, /unknown status done/);
});

test("the checks report a dependency cycle", () => {
  const broken = structuredClone(data);
  const first = broken.items.find(item => (item.uses ?? []).length);
  broken.items.find(item => item.id === first.uses[0]).uses = [first.id];
  assert.match(checkFormalization(broken, conceptIds).join("\n"), /dependency cycle/);
});

test("the line numbers of the registry point at the declarations in lean/", () => {
  assert.deepEqual(checkAgainstCheckout(data, leanCheckout), []);
  const moved = structuredClone(data);
  moved.items.find(item => item.lean?.length).lean[0].line += 1;
  assert.match(checkAgainstCheckout(moved, leanCheckout).join("\n"), /is not at lean\//);
});

test("certified items name the comparator configuration that checks each target", () => {
  assert.deepEqual(certifiedTargets(byId.get("thm-1-3")), ["LusztigBound.theorem_1_3"]);
  assert.equal(challengeConfig(byId.get("thm-1-3")), "comparator/main.json");
  assert.equal(challengeConfig(byId.get("thm-1-4")), "comparator/geometry.json");
  assert.equal(challengeConfig({ certified: ["A.b"], lean: [{ name: "A.b", file: "Challenge/Bounds.lean" }] }), "comparator/bounds.json");
  const lemma = byId.get("lemma-2-2");
  assert.equal(certifiedTargets(lemma).length, 3);
  for (const target of certifiedTargets(lemma)) assert.equal(challengeConfig(lemma, target), "comparator/geometry.json");
  assert.deepEqual(certifiedTargets({}), []);
  assert.deepEqual(certifiedTargets({ certified: "A.b" }), ["A.b"]);
});

test("source links point at the exported commit", () => {
  const entry = data.items[0].lean[0];
  assert.equal(sourceURL(data, entry),
    `https://github.com/${data.repository}/blob/${data.source.commit}/${data.path ? `${data.path}/` : ""}${entry.file}#L${entry.line}`);
  assert.equal(sourceURL({ repository: "o/r", path: "lean", source: { commit: "c" } }, { file: "A.lean", line: 3 }),
    "https://github.com/o/r/blob/c/lean/A.lean#L3");
});

test("search matches titles, paper numbers and Lean names", () => {
  const item = byId.get("thm-b1");
  assert.ok(matchesQuery(item, ""));
  assert.ok(matchesQuery(item, "theorem b.1"));
  assert.ok(matchesQuery(item, "exists_twoSpherical_of_path"));
  assert.ok(matchesQuery(item, "theorem_B_1"));
  assert.ok(!matchesQuery(item, "ramsey"));
});

test("paper labels map to keys of the paper index", () => {
  assert.equal(paperRefKey("Lemma 2.14"), "lemma 2.14");
  assert.equal(paperRefKey("Theorem B.1"), "theorem b.1");
  assert.equal(paperRefKey("(1.2)，(1.3)"), "eq 1.2");
  assert.equal(paperRefKey("(A.1)"), "eq a.1");
  assert.equal(paperRefKey("§5.2–5.3"), "section 5.2");
  assert.equal(paperRefKey("§4 的论证"), "chapter 4");
  assert.equal(paperRefKey("a-函数的推论"), null);
  const labels = paperIndex[PAPER_ID].labels;
  // A subsection falls back to its section, an equation of an appendix to the appendix.
  assert.equal(paperPage({ "chapter 5": 20 }, "§5.2–5.3"), 20);
  assert.equal(paperPage(labels, "(A.1)"), labels["appendix a"]);
  assert.equal(paperPage(labels, "Lemma 2.14"), labels["lemma 2.14"]);
  assert.equal(paperPage(labels, "a-函数的推论"), null);
  const located = data.paperItems.filter(entry => paperPage(labels, entry.label));
  assert.ok(located.length >= data.paperItems.length * 0.9, `only ${located.length} of ${data.paperItems.length} items have a page`);
});

test("the main page gets the concept index and the paper inventory with pages", () => {
  const index = siteIndex(data, paperIndex[PAPER_ID].labels);
  assert.deepEqual(index.concepts, conceptIndex(data));
  assert.equal(index.paper.id, PAPER_ID);
  assert.equal(index.paper.items.length, data.paperItems.length);
  const sections = new Set(index.paper.sections.map(section => section.id));
  for (const entry of index.paper.items) {
    assert.ok(sections.has(entry.section), entry.label);
    for (const item of entry.items) assert.ok(byId.has(item.id) && item.title === byId.get(item.id).title, item.id);
  }
  const theorem = index.paper.items.find(entry => entry.label === "Theorem 1.3");
  assert.equal(theorem.page, paperIndex[PAPER_ID].labels["theorem 1.3"]);
  assert.deepEqual(theorem.items.map(item => item.id), ["thm-1-3"]);
});

test("the dependency closure of the main theorem contains both steps of the proof", () => {
  const uses = closure(byId, "thm-1-3", "uses");
  for (const id of ["thm-b1", "thm-1-5-roots", "degree-bound", "ramsey", "positivity"]) assert.ok(uses.has(id), id);
  assert.ok(!uses.has("thm-1-3"));
  assert.ok(closure(byId, "positivity", "usedBy").has("thm-1-3"));
  assert.equal(closure(byId, "no-such-item", "uses").size, 0);
});

test("coverage counts the paper inventory", () => {
  const { counts, formal, total } = coverage(data.paperItems);
  assert.equal(Object.values(counts).reduce((sum, n) => sum + n, 0), data.paperItems.length);
  assert.equal(formal, counts.certified + counts.proved + counts.definition);
  assert.equal(total, data.paperItems.length - counts.informal);
  for (const status of Object.keys(counts)) assert.ok(status in PAPER_STATUS);
});

test("the concept index lists the items that refer to a concept", () => {
  const index = conceptIndex(data);
  assert.ok(index["chen-hu-main-theorem"].some(entry => entry.id === "thm-1-3" && entry.certified));
  for (const [concept, entries] of Object.entries(index)) {
    assert.ok(conceptIds.has(concept), concept);
    for (const entry of entries) assert.ok(byId.has(entry.id));
  }
});

test("the concept sections \"Lean 里怎么表达\" refer to existing concepts and declarations", () => {
  assert.deepEqual(checkLeanConcepts(data, conceptIds, leanConcepts, leanConceptsEnglish), []);
  assert.ok(Object.keys(leanConcepts.concepts).length >= 50);
});

test("the concept-section checks report unknown names and missing notes", () => {
  const broken = structuredClone(leanConcepts);
  broken.concepts["no-such-concept"] = { note: "x", decls: ["IsRoot"] };
  broken.concepts["root-system"].decls.push("no_such_theorem", { name: "noSuchDef", file: "LusztigBound/Defs/GeomRep.lean" });
  broken.concepts["coxeter-system"].mathlib.push({ name: "CoxeterSystem.length" });
  const errors = checkLeanConcepts(data, conceptIds, broken, leanConceptsEnglish).join("\n");
  assert.match(errors, /no-such-concept: no such concept/);
  assert.match(errors, /no-such-concept: no English note/);
  assert.match(errors, /no_such_theorem is not in the registry/);
  assert.match(errors, /noSuchDef is not declared in lean\/LusztigBound\/Defs\/GeomRep.lean/);
  assert.match(errors, /Mathlib entry needs name, module and code/);
});

test("a stated theorem of the book is not labelled like a stated conjecture", () => {
  // Constructed items: the registry need not contain a stated theorem at any given time.
  const fact = { id: "fact-example", kind: "theorem", status: "stated" };
  const conjecture = { id: "conj-example", kind: "conjecture", status: "stated" };
  assert.notEqual(statusLabel(fact), statusLabel(conjecture));
  assert.match(statusLabel(fact), /Proved in the book/);
  assert.equal(statusLabel(conjecture), statusLabel({ ...conjecture, kind: "problem" }));
  assert.equal(statusLabel({ ...fact, status: "proved" }), "Proved");
  assert.equal(statusLabel(byId.get("thm-1-3")), "Proved");
});
