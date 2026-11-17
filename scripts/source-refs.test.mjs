import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import vm from 'node:vm';
import yaml from 'js-yaml';

test('compound citations expose every explicit and inherited target with its own physical page', () => {
  const source=fs.readFileSync(new URL('../src/papers.js',import.meta.url),'utf8').replace(/^import .*;$/gm,'').replace(/export /g,'');
  const context={byId:new Map(),tr:(zh)=>zh,yaml,papersSource:fs.readFileSync(new URL('../content/papers.yaml',import.meta.url),'utf8'),paperIndex:JSON.parse(fs.readFileSync(new URL('../content/paper-index.json',import.meta.url),'utf8'))};
  vm.createContext(context);vm.runInContext(source+'\nthis.refs = sourceRefs;',context);
  const refs=sources=>JSON.parse(JSON.stringify(context.refs({sources}))).map(r=>[r.label,r.page]);
  assert.deepEqual(refs(['Lusztig 2003 §3.1、§5.1、§13.2']),[['§3.1',22],['§5.1',27],['§13.2',55]]);
  assert.deepEqual(refs(['Chen–Hu v10 Lemmas 3.3–3.10']).map(r=>r[1]),[12,12,12,13,13,14,14,14]);
  assert.deepEqual(refs(['Chen–Hu v10 Lemmas B.2–B.3']).map(r=>r[1]),[25,25]);
  assert.deepEqual(refs(['Parkinson–Yau 2022 Theorem 1.23、1.25、Corollary 1.26']).map(r=>r[1]),[11,12,12]);
  assert.deepEqual(refs(['Lusztig 2003 Ch. 14–16']).map(r=>r[1]),[58,62,65]);
  assert.deepEqual(refs(['Chen–Hu v10 §1.2 式 (1.2)–(1.3)']).map(r=>r[1]),[3,3,4]);
  assert.deepEqual(refs(['Chen–Hu v10 §5.1–5.3']).map(r=>r[1]),[21,21,21]);
  assert.deepEqual(refs(['Lusztig 2003 §9.3–9.6']).map(r=>r[1]),[39,39,39,40]);
  assert.deepEqual(refs(['Lusztig 2003 Conjecture 13.4']),[['Conjecture 13.4',55]]);
  assert.deepEqual(refs(['Lusztig 2020 Problem (b)']),[['Problem (b)',2]]);
  assert.deepEqual(refs(['Chen–Hu v10 Definition 2.8','Remark 2.9']).map(r=>r[1]),[7,7]);
  assert.deepEqual(refs(['Lusztig 2003 Lemma 999.1']),[['Lemma 999.1',null]]);
});

test('source lists preserve original compound wording and rows without losing reader targets', () => {
  const source=fs.readFileSync(new URL('../src/papers.js',import.meta.url),'utf8').replace(/^import .*;$/gm,'').replace(/export /g,'');
  const context={byId:new Map(),tr:(zh)=>zh,yaml,papersSource:fs.readFileSync(new URL('../content/papers.yaml',import.meta.url),'utf8'),paperIndex:JSON.parse(fs.readFileSync(new URL('../content/paper-index.json',import.meta.url),'utf8'))};
  vm.createContext(context);vm.runInContext(source+'\nthis.rows = sourceDisplayRefs; this.refs = sourceRefs;',context);
  const sources=['Lusztig 2003 Ch. 14–16','Chen–Hu v10 Lemmas 3.3–3.10','Lusztig 2003 Ch. 14–16'];
  const rows=JSON.parse(JSON.stringify(context.rows({sources})));
  assert.deepEqual(rows.map(r=>r.text),sources,'separate declared rows must not be deduplicated');
  assert.deepEqual(rows.map(r=>r.page),[58,12,58]);
  assert.equal(context.refs({sources}).length,14,'all chapter and lemma targets remain available');
});
