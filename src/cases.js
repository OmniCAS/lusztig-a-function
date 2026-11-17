import katex from "katex";

import yaml from "js-yaml";

import caseIndex from "../content/cases/index.json";
import englishCasesSource from "../content/en/cases.yaml?raw";
import { escapeHTML, renderMarkdown } from "./markdown.js";
import { lang, tr } from "./i18n.js";

const dataModules = import.meta.glob(["../content/cases/*.json", "!../content/cases/index.json"]);
const introModules = import.meta.glob("../content/cases/*.md", { eager: true, query: "?raw", import: "default" });
const intros = new Map(
  Object.entries(introModules).map(([path, source]) => [path.split("/").at(-1).replace(/\.md$/, ""), source]),
);

// English titles and introductions (content/en/cases.yaml, content/en/cases/<id>.md).
const englishCases = yaml.load(englishCasesSource) ?? {};
const englishIntros = new Map(
  Object.entries(import.meta.glob("../content/en/cases/*.md", { eager: true, query: "?raw", import: "default" }))
    .map(([path, source]) => [path.split("/").at(-1).replace(/\.md$/, ""), source]),
);
const intro = id => (lang === "en" && englishIntros.get(id)) || intros.get(id) || "";
/** The title of a case in the current language (index entries and loaded case data alike). */
const caseTitle = item => (lang === "en" && englishCases.titles?.[item.id]) || item.title;

export const cases = caseIndex.map(item => {
  const result = { ...item };
  const zh = item.title, en = englishCases.titles?.[item.id];
  if (en) Object.defineProperty(result, "title", { get: () => (lang === "en" ? en : zh), enumerable: true, configurable: true });
  return result;
});
export const caseById = new Map(cases.map((item) => [item.id, item]));

export const casesByConcept = new Map();
for (const item of cases) {
  for (const id of item.concepts) {
    if (!casesByConcept.has(id)) casesByConcept.set(id, []);
    casesByConcept.get(id).push(item);
  }
}

const loaded = new Map();
async function loadCase(id) {
  if (!loaded.has(id)) {
    const loader = dataModules[`../content/cases/${id}.json`];
    loaded.set(id, loader ? loader().then((module) => module.default) : Promise.resolve(null));
  }
  return loaded.get(id);
}

// ---------------------------------------------------------------- formatting

const tex = (source, display = false) =>
  katex.renderToString(source, { throwOnError: false, strict: "ignore", displayMode: display, output: "html" });

const SUBSCRIPTS = "₀₁₂₃₄₅₆₇₈₉";

function namer(data) {
  const texNames = data.names;
  const plainNames = texNames.map((name) => name.replace(/_(\d)/g, (_, d) => SUBSCRIPTS[d]));
  const compactNames = texNames.length > 2 ? texNames.map((_, i) => String(i + 1)) : plainNames;
  const word = (w) => data.elements[w].word;
  return {
    tex: (w) => word(w).map((i) => texNames[i]).join("") || "e",
    plain: (w) => word(w).map((i) => plainNames[i]).join("") || "e",
    short: (w) => word(w).map((i) => compactNames[i]).join("") || "e",
    gen: (i) => texNames[i],
    set: (I) => (I.length ? `\\{${I.map((i) => texNames[i]).join(",")}\\}` : "\\varnothing"),
  };
}

function laurentTeX(terms, variable = "v") {
  if (!terms.length) return "0";
  return terms
    .map(([k, c], index) => {
      const sign = c < 0 ? "-" : index ? "+" : "";
      const a = Math.abs(c);
      const monomial = k === 0 ? "" : k === 1 ? variable : `${variable}^{${k}}`;
      return `${sign}${a === 1 && monomial ? "" : a}${monomial}`;
    })
    .join("");
}

function xiVars(data, names) {
  if (data.xi.length === 1) return ["\\xi"];
  return data.xi.map((cls) => `\\xi_{${names.gen(cls.gens[0])}}`);
}

function xiDegree(data, term) {
  return term.slice(0, -1).reduce((sum, e, j) => sum + e * data.xi[j].weight, 0);
}

function xiTeX(data, vars, terms) {
  const sorted = [...terms].sort((a, b) => xiDegree(data, b) - xiDegree(data, a));
  return sorted
    .map((term, index) => {
      const c = term.at(-1);
      const monomial = term
        .slice(0, -1)
        .map((e, j) => (e === 0 ? "" : e === 1 ? vars[j] : `${vars[j]}^{${e}}`))
        .join("");
      return `${index ? "+" : ""}${c === 1 && monomial ? "" : c}${monomial}`;
    })
    .join("");
}

function laurentMul(a, b) {
  const out = new Map();
  for (const [i, c] of a) for (const [j, d] of b) out.set(i + j, (out.get(i + j) ?? 0) + c * d);
  return new Map([...out].filter(([, c]) => c));
}

function xiToLaurent(data, terms) {
  const total = new Map();
  for (const term of terms) {
    let product = new Map([[0, term.at(-1)]]);
    term.slice(0, -1).forEach((e, j) => {
      const w = data.xi[j].weight;
      for (let n = 0; n < e; n += 1) product = laurentMul(product, new Map([[w, 1], [-w, -1]]));
    });
    for (const [k, c] of product) total.set(k, (total.get(k) ?? 0) + c);
  }
  return [...total].filter(([, c]) => c).sort((a, b) => b[0] - a[0]);
}

const laurentDeg = (terms) => (terms.length ? terms[0][0] : null);

function linearCombination(items) {
  return items
    .map(([coef, count, basis], index) => {
      const body = coef === "1" ? basis : coef === "-1" ? `-${basis}` : count > 1 ? `(${coef})${basis}` : `${coef} ${basis}`;
      return index && !body.startsWith("-") ? `+${body}` : body;
    })
    .join("");
}

function matrixTeX(matrix) {
  const rows = matrix.map((row) => row.map((m) => (m === 0 ? "\\infty" : m)).join(" & ")).join(" \\\\ ");
  return `\\begin{pmatrix} ${rows} \\end{pmatrix}`;
}

// ------------------------------------------------------------------ deletion paths

function deletionPaths(data, x, y) {
  const word = data.elements[y].word;
  const len = (w) => data.elements[w].l;
  let states = [{ u: x, trail: [x], deleted: [], exps: data.xi.map(() => 0) }];
  word.forEach((gen, position) => {
    const next = [];
    for (const state of states) {
      const us = data.right[state.u][gen];
      next.push({ ...state, u: us, trail: [...state.trail, us] });
      if (len(us) < len(state.u)) {
        const exps = [...state.exps];
        exps[data.xi.findIndex((cls) => cls.gens.includes(gen))] += 1;
        next.push({ u: state.u, trail: [...state.trail, state.u], deleted: [...state.deleted, position + 1], exps });
      }
    }
    states = next;
  });
  return states;
}

// -------------------------------------------------------------------- page pieces

function rangeNote(data) {
  if (data.finite) return "";
  const r = data.range;
  const f = tex(`\\ell(x),\\ell(y)\\le ${r.f}`);
  const h = tex(`\\ell(x),\\ell(y),\\ell(z)\\le ${r.h}`);
  const sandwich = tex(`\\ell(x),\\ell(y)\\le ${r.sandwich}`);
  return `<p class="case-range">${tr(
    `${tex("W")} 无限，这里只计算有限部分：${tex("T_xT_y")} 取 ${f}；KL 结构常数与 a 值取 ${h}；sandwich 取 ${sandwich}。表中每个多项式都是精确值；“最大值”只是所列范围内的最大值。`,
    `${tex("W")} is infinite, so only a finite part is computed: ${tex("T_xT_y")} for ${f}; the KL structure constants and the values of a for ${h}; sandwich for ${sandwich}. Every polynomial in the tables is exact; “maximum” means the maximum over the range listed.`,
  )}</p>`;
}

function statCards(data, names) {
  const fw = data.maxDegF.witness;
  const aw = data.maxA;
  const fWitness =
    fw[0] === fw[1] && fw[1] === fw[2]
      ? `x=y=z=${names.tex(fw[0])}`
      : `(x,y,z)=(${fw.map((w) => names.tex(w)).join(",")})`;
  const top = data.sandwich.filter((row) => row.attainsN);
  const sandwichCell = top.length
    ? `<div><dt>${top.reduce((s, r) => s + r.pairs, 0) - top.reduce((s, r) => s + r.fails, 0)} / ${top.reduce((s, r) => s + r.pairs, 0)}</dt><dd>${tr(`sandwich 成立（${tex("\\ell(w_I)=N(W)")}）`, `sandwich holds (${tex("\\ell(w_I)=N(W)")})`)}</dd></div>`
    : "";
  return `
    <dl class="case-stats">
      <div><dt>${data.finite ? data.order : "∞"}</dt><dd>${data.finite ? tex("|W|") : tr(`${tex("|W|")}，计算到长度 ${data.range.elements}`, `${tex("|W|")}, computed up to length ${data.range.elements}`)}</dd></div>
      <div class="hl"><dt>${data.NL}</dt><dd>${tex("N_L(W)=\\max_I L(w_I)")}</dd></div>
      <div class="${data.maxDegF.value === data.NL ? "ok" : ""}"><dt>${data.maxDegF.value}</dt><dd>${tex("\\max\\deg f_{x,y,z}")}<small>${tex(fWitness)}</small></dd></div>
      <div class="${aw.value === data.NL ? "ok" : ""}"><dt>${aw.value}</dt><dd>${tex("\\max a(z)")}<small>${tex(`z=${names.tex(aw.z)}`)}</small></dd></div>
      ${sandwichCell}
    </dl>`;
}

function verdict(data) {
  const f = data.maxDegF.value;
  const a = data.maxA.value;
  const N = data.NL;
  const scope = data.finite ? tr("在整个 \\(W\\) 上", "On all of \\(W\\)") : tr("在所列范围内", "In the range listed");
  const fLine = f === N
    ? tr(`${scope}，标准基结构常数的最高次数恰为 \\(N_L(W)=${N}\\)：猜想的界取到，而且没有被超过。`, `${scope}, the highest degree of the structure constants in the standard basis is exactly \\(N_L(W)=${N}\\): the conjectured bound is attained and not exceeded.`)
    : tr(`${scope}，标准基结构常数的最高次数为 \\(${f}<N_L(W)=${N}\\)。`, `${scope}, the highest degree of the structure constants in the standard basis is \\(${f}<N_L(W)=${N}\\).`);
  const aLine =
    a === N
      ? tr(`a-函数的最大值也是 \\(${N}\\)，与 \\(\\max_z a(z)=N_L(W)\\) 的等价形式一致。`, `The maximum of the a-function is also \\(${N}\\), in line with the equivalent form \\(\\max_z a(z)=N_L(W)\\).`)
      : tr(`所列范围内 a-函数最大值为 \\(${a}\\)，小于 \\(N_L(W)\\)：取到 \\(N_L(W)\\) 的元素（含 \\(w_I\\) 的元素）超出了 a 值的计算范围。`, `In the range listed the maximum of the a-function is \\(${a}\\), less than \\(N_L(W)\\): the elements that attain \\(N_L(W)\\) (those containing \\(w_I\\)) lie beyond the range in which a is computed.`);
  const finiteLine = data.finite ? tr("有限群时 \\(N_L(W)=L(w_0)\\)，这是平凡的情形，用来看清定义。", "For a finite group \\(N_L(W)=L(w_0)\\); this is the trivial case, useful for seeing the definitions at work.") : "";
  return renderMarkdown([fLine, aLine, finiteLine].filter(Boolean).join(tr("", " "))).html;
}

function sphericalTable(data, names) {
  return `
    <table class="case-table">
      <thead><tr><th>${tex("I")}</th><th>${tex("w_I")}</th><th>${tex("\\ell(w_I)")}</th><th>${tex("L(w_I)")}</th></tr></thead>
      <tbody>${data.spherical
        .map(
          (row) =>
            `<tr class="${row.L === data.NL ? "max-row" : ""}"><td>${tex(names.set(row.I))}</td><td>${tex(names.tex(row.wI))}</td><td>${row.l}</td><td>${row.L}${row.L === data.NL ? ` <span class="badge outcome-confirmed">${tr("最大", "max")}</span>` : ""}</td></tr>`,
        )
        .join("")}</tbody>
    </table>`;
}

function cellIndex(data) {
  const index = new Map();
  data.cells?.twoSided.forEach((cls, i) => cls.forEach((w) => index.set(w, i)));
  return index;
}

function elementTable(data, names) {
  const cells = cellIndex(data);
  const set = (list) => (list.length ? tex(`\\{${list.map((i) => names.gen(i)).join(",")}\\}`) : tex("\\varnothing"));
  const rows = data.elements
    .slice(0, Math.max(data.nf, data.nh))
    .map((el, w) => {
      const aw = el.aWitness ? tex(`c_{${names.tex(el.aWitness[0])}}c_{${names.tex(el.aWitness[1])}}`) : "";
      return `<tr>
        <td>${tex(names.tex(w))}</td><td>${el.l}</td><td>${el.L}</td><td>${set(el.dl)}</td><td>${set(el.dr)}</td>
        <td class="num">${el.fmax ?? "—"}</td><td class="num">${el.a ?? "—"}</td><td class="muted-cell">${aw}</td>
        ${data.cells ? `<td class="num">${cells.has(w) ? `#${cells.get(w) + 1}` : ""}</td>` : ""}
      </tr>`;
    })
    .join("");
  return `
    <div class="table-scroll"><table class="case-table">
      <thead><tr><th>${tex("w")}</th><th>${tex("\\ell")}</th><th>${tex("L")}</th><th>${tex("D_L(w)")}</th><th>${tex("D_R(w)")}</th>
      <th title="${tr("所列范围内 max deg f_{x,y,w}", "max deg f_{x,y,w} over the range listed")}">${tex("\\max_{x,y}\\deg f_{x,y,w}")}</th><th>${tex("a(w)")}</th><th>${tr("取到 a 的乘积", "Product attaining a")}</th>${data.cells ? `<th>${tr("双边胞腔", "Two-sided cell")}</th>` : ""}</tr></thead>
      <tbody>${rows}</tbody>
    </table></div>`;
}

function select(id, data, names, count, value) {
  return `<select id="${id}">${Array.from({ length: count }, (_, w) => `<option value="${w}"${w === value ? " selected" : ""}>${escapeHTML(names.plain(w))}</option>`).join("")}</select>`;
}

function heatmap(id, data, names, count, degree, N) {
  const colon = tr("：", ": ");
  const header = Array.from({ length: count }, (_, y) => `<th title="${escapeHTML(names.plain(y))}">${escapeHTML(names.short(y))}</th>`).join("");
  const body = Array.from({ length: count }, (_, x) => {
    const cells = Array.from({ length: count }, (_, y) => {
      const d = degree(x, y);
      const level = N ? Math.max(0, d) / N : 0;
      return `<td data-x="${x}" data-y="${y}" class="${d === N ? "at-bound" : ""}" style="--lv:${level.toFixed(3)}" title="${escapeHTML(`${names.plain(x)} · ${names.plain(y)}${colon}${d}`)}">${d}</td>`;
    }).join("");
    return `<tr><th title="${escapeHTML(names.plain(x))}">${escapeHTML(names.short(x))}</th>${cells}</tr>`;
  }).join("");
  return `<div class="table-scroll"><table class="heatmap" id="${id}"><thead><tr><th></th>${header}</tr></thead><tbody>${body}</tbody></table></div>`;
}

function fOutput(data, names, vars, x, y) {
  const terms = data.f[`${x},${y}`];
  const N = data.NL;
  const lhs = `T_{${names.tex(x)}}T_{${names.tex(y)}}`;
  const rhs = linearCombination(terms.map(([z, poly]) => [xiTeX(data, vars, poly), poly.length, `T_{${names.tex(z)}}`]));
  const rows = terms
    .map(([z, poly, deg]) => {
      const laurent = xiToLaurent(data, poly);
      return `<tr class="${deg === N ? "max-row" : ""}"><td>${tex(names.tex(z))}</td><td>${tex(xiTeX(data, vars, poly))}</td><td>${tex(laurentTeX(laurent))}</td><td class="num">${deg}</td></tr>`;
    })
    .join("");
  const paths = deletionPaths(data, x, y);
  const pathRows = paths
    .map((p) => {
      const mono = p.exps.map((e, j) => (e === 0 ? "" : e === 1 ? vars[j] : `${vars[j]}^{${e}}`)).join("") || "1";
      return `<tr><td>${p.deleted.length ? `{${p.deleted.join(",")}}` : "∅"}</td><td class="trail">${p.trail.map((w) => tex(names.tex(w))).join(" → ")}</td><td>${tex(names.tex(p.u))}</td><td>${tex(mono)}</td></tr>`;
    })
    .join("");
  return `
    <div class="case-formula">${tex(`${lhs}=${rhs}`, true)}</div>
    <table class="case-table">
      <thead><tr><th>${tex("z")}</th><th>${tr(`${tex("f_{x,y,z}")}（${tex("\\xi")} 形式）`, `${tex("f_{x,y,z}")} (in terms of ${tex("\\xi")})`)}</th><th>${tr(`展开为 ${tex("v")} 的 Laurent 多项式`, `As a Laurent polynomial in ${tex("v")}`)}</th><th>${tex("\\deg_v")}</th></tr></thead>
      <tbody>${rows}</tbody>
    </table>
    <details class="case-details"${paths.length <= 16 ? " open" : ""}>
      <summary>${tr(
        `删除路径：把 ${tex(`y=${names.tex(y)}`)} 的字母依次右乘到 ${tex(`x=${names.tex(x)}`)} 上，降长时可以“删除”（停在原地并乘 ${tex("\\xi_s")}）。共 ${paths.length} 条路径。`,
        `Deletion paths: multiply ${tex(`x=${names.tex(x)}`)} on the right by the letters of ${tex(`y=${names.tex(y)}`)} one at a time; where the length goes down, a letter can be “deleted” (stay in place and multiply by ${tex("\\xi_s")}). ${paths.length} paths.`,
      )}</summary>
      <table class="case-table">
        <thead><tr><th>${tr("删除位置", "Deleted positions")}</th><th>${tr("当前元素的变化", "Current element")}</th><th>${tex("z")}</th><th>${tr("单项", "Monomial")}</th></tr></thead>
        <tbody>${pathRows}</tbody>
      </table>
    </details>`;
}

function klOutput(data, names, w) {
  const entries = data.kl[String(w)];
  const rhs = linearCombination(entries.map(([y, poly]) => [laurentTeX(poly), poly.length, `T_{${names.tex(y)}}`]));
  return `<div class="case-formula">${tex(`c_{${names.tex(w)}}=${rhs}`, true)}</div>`;
}

function nontrivialKL(data, names) {
  const out = [];
  for (const [key, entries] of Object.entries(data.kl)) {
    const w = Number(key);
    for (const [y, poly] of entries) {
      const expected = data.elements[y].L - data.elements[w].L;
      if (!(poly.length === 1 && poly[0][0] === expected && poly[0][1] === 1)) out.push([y, w, poly]);
    }
  }
  return out;
}

function hOutput(data, names, x, y) {
  const terms = data.h[`${x},${y}`];
  const lhs = `c_{${names.tex(x)}}c_{${names.tex(y)}}`;
  const rhs = linearCombination(terms.map(([z, poly]) => [laurentTeX(poly), poly.length, `c_{${names.tex(z)}}`]));
  return `<div class="case-formula">${tex(`${lhs}=${rhs}`, true)}</div>
    <p class="muted-text">${tr("各项次数：", "Degrees of the terms: ")}${terms.map(([z, poly]) => tex(`\\deg h_{x,y,${names.tex(z)}}=${laurentDeg(poly)}`)).join(tr("，", ", "))}${tr("。", ".")}</p>`;
}

function cellsBlock(data, names) {
  if (!data.cells) {
    const values = [...new Set(data.elements.slice(0, data.nh).map((el) => el.a))].sort((a, b) => a - b);
    const list = values.map((v) => tex(String(v)));
    return `<p>${tr(
      `${tex("W")} 无限，这里不计算胞腔。所列范围内出现的 a 值：${list.join("，")}。每个元素的 a 值及取到它的乘积见上方元素表。`,
      `${tex("W")} is infinite, so the cells are not computed. The values of a in the range listed: ${list.join(", ")}. The value of a at each element, and a product attaining it, are in the table of elements above.`,
    )}</p>`;
  }
  const rows = data.cells.twoSided
    .map(
      (cls, i) =>
        `<tr><td>#${i + 1}</td><td class="num">${data.elements[cls[0]].a}</td><td class="num">${cls.length}</td><td>${cls.map((w) => tex(names.tex(w))).join(tr("，", ", "))}</td></tr>`,
    )
    .join("");
  return `
    <p>${tr(
      `按 ${tex("h_{x,y,z}\\ne0")} 生成左、右预序（Lusztig 2003 §8），求等价类：共 ${data.cells.twoSided.length} 个双边胞腔、${data.cells.left.length} 个左胞腔。a 在每个双边胞腔上${data.cells.aConstantOnTwoSided ? "为常数" : "<strong>不是</strong>常数"}。`,
      `The left and right preorders are generated by ${tex("h_{x,y,z}\\ne0")} (Lusztig 2003 §8) and their equivalence classes computed: ${data.cells.twoSided.length} two-sided cells and ${data.cells.left.length} left cells. a is ${data.cells.aConstantOnTwoSided ? "constant" : "<strong>not</strong> constant"} on each two-sided cell.`,
    )}</p>
    <table class="case-table">
      <thead><tr><th>${tr("胞腔", "Cell")}</th><th>${tex("a")}</th><th>${tr("元素数", "Size")}</th><th>${tr("元素", "Elements")}</th></tr></thead>
      <tbody>${rows}</tbody>
    </table>`;
}

function sandwichBlock(data, names) {
  if (!data.sandwich.length) return "";
  const rows = data.sandwich
    .map((row) => {
      const wit = row.witness;
      const witness = wit
        ? `${tex(`x=${names.tex(wit.x)},\\ y=${names.tex(wit.y)}`)}${tr("：", ": ")}${tex(`\\ell(xw_Iy)=${wit.length}<${wit.expected}`)}`
        : "—";
      return `<tr class="${row.attainsN ? "max-row" : ""}">
        <td>${tex(names.set(row.I))}</td><td class="num">${row.l}${row.attainsN ? ' <span class="badge outcome-confirmed">= N(W)</span>' : ""}</td>
        <td class="num">${row.nx} × ${row.ny}</td><td class="num">${row.fails ? `<span class="fail">${row.fails}</span>` : "0"}</td><td>${witness}</td></tr>`;
    })
    .join("");
  const range = data.finite ? "" : tex(`\\ell(x),\\ell(y)\\le ${data.range.sandwich}`);
  return `
    <p>${tr(
      `对每个非空球形子集 ${tex("I")}，检验 ${data.finite ? "全部" : `${range} 的`} ${tex("x\\in W^I")}、${tex("y\\in{}^IW")} 是否满足 ${tex("\\ell(xw_Iy)=\\ell(x)+\\ell(w_I)+\\ell(y)")}。<a href="#/c/sandwich-necessary">必要条件</a>只对 ${tex("\\ell(w_I)=N(W)")} 的行（高亮）提出要求；其余的行用来对照，说明这个前提不能去掉。`,
      `For each nonempty spherical subset ${tex("I")}, check whether ${tex("\\ell(xw_Iy)=\\ell(x)+\\ell(w_I)+\\ell(y)")} for all ${tex("x\\in W^I")} and ${tex("y\\in{}^IW")}${data.finite ? "" : ` with ${range}`}. The <a href="#/c/sandwich-necessary">necessary condition</a> concerns only the rows with ${tex("\\ell(w_I)=N(W)")} (highlighted); the other rows are there for comparison, to show that this hypothesis cannot be dropped.`,
    )}</p>
    <table class="case-table">
      <thead><tr><th>${tex("I")}</th><th>${tex("\\ell(w_I)")}</th><th>${tex("|W^I|\\times|{}^IW|")}</th><th>${tr("不可加", "Not additive")}</th><th>${tr("最短的不可加例子", "Shortest non-additive example")}</th></tr></thead>
      <tbody>${rows}</tbody>
    </table>
    ${data.finite ? `<p class="muted-text">${tr(
      `有限群中只有 ${tex("I=S")} 取到 ${tex("N(W)=\\ell(w_0)")}，此时 ${tex("W^S={}^SW=\\{e\\}")}，条件自动成立。`,
      `In a finite group only ${tex("I=S")} attains ${tex("N(W)=\\ell(w_0)")}; then ${tex("W^S={}^SW=\\{e\\}")} and the condition holds trivially.`,
    )}</p>` : ""}`;
}

// -------------------------------------------------------------------------- views

export function viewCases(app, resolve) {
  const card = (item) => {
    const introText = intro(item.id);
    const firstParagraph = (introText.split(/\n\s*\n/)[0] ?? "")
      .replace(/\[\[([^\]|]+)\|([^\]]+)\]\]/g, "$2")
      .replace(/\[([^\]]+)\]\([^)]*\)/g, "$1");
    return `
      <a class="card case-card" href="#/case/${item.id}">
        <div class="card-head"><strong>${escapeHTML(item.title)}</strong></div>
        <div class="case-card-math">${tex(matrixTeX(item.matrix))}<span>${tex(`L=(${item.L.join(",")})`)}</span></div>
        <div class="prose case-card-text">${renderMarkdown(firstParagraph).html}</div>
        <div class="badges">
          <span class="badge kind">${item.finite ? tr(`有限，${item.order} 个元素`, `Finite, ${item.order} elements`) : tr(`无限，计算到长度 ${item.range.elements}`, `Infinite, computed up to length ${item.range.elements}`)}</span>
          <span class="badge muted">${tex(`N_L(W)=${item.NL}`)}</span>
          <span class="badge muted">${tex(`\\max\\deg f=${item.maxDegF.value}`)}</span>
          <span class="badge muted">${tex(`\\max a=${item.maxA.value}`)}</span>
        </div>
      </a>`;
  };
  app.innerHTML = `
    <div class="page">
      <div class="page-head">
        <div class="crumbs"><a href="#/">${tr("总览", "Overview")}</a> › ${tr("案例", "Cases")}</div>
        <h1>${tr("Hecke 代数案例", "Hecke algebra cases")}</h1>
        <p class="section-note">${tr(
          `低秩 Coxeter 群上的完整计算：标准基结构常数 ${tex("f_{x,y,z}")}、KL 基与 KL 多项式、KL 结构常数 ${tex("h_{x,y,z}")}、a-函数与胞腔，以及 Lusztig 猜想与 sandwich 条件在每个例子里的表现。数据由 <code>scripts/build_cases.py</code> 精确计算，Sage 的 Iwahori–Hecke 代数独立复核了等参数情形。`,
          `Complete computations for Coxeter groups of low rank: the structure constants ${tex("f_{x,y,z}")} in the standard basis, the KL basis and KL polynomials, the KL structure constants ${tex("h_{x,y,z}")}, the a-function and the cells, and how Lusztig's conjecture and the sandwich condition fare in each example. The data are computed exactly by <code>scripts/build_cases.py</code>; Sage's Iwahori–Hecke algebras check the equal-parameter cases independently.`,
        )}</p>
      </div>
      <div class="grid cards">${cases.map(card).join("")}</div>
    </div>`;
}

export async function viewCase(app, id, isCurrent, resolve) {
  const item = caseById.get(id);
  if (!item) {
    app.innerHTML = `<div class="page narrow"><h1>${tr("未找到案例", "Case not found")}</h1><p>${tr(`没有 id 为 <code>${escapeHTML(id)}</code> 的案例。`, `There is no case with id <code>${escapeHTML(id)}</code>. `)}<a href="#/cases">${tr("回到案例列表", "Back to the cases")}</a></p></div>`;
    return;
  }
  app.innerHTML = `<div class="page narrow"><p class="muted-text">${tr(`载入 ${escapeHTML(item.title)}…`, `Loading ${escapeHTML(item.title)}…`)}</p></div>`;
  const data = await loadCase(id);
  if (!isCurrent()) return;
  const names = namer(data);
  const vars = xiVars(data, names);
  const introHTML = renderMarkdown(intro(id), resolve).html;
  const fDefault = Math.min(data.nf - 1, data.maxDegF.witness[0]);
  const fDefaultY = Math.min(data.nf - 1, data.maxDegF.witness[1]);
  const hDefault = Math.min(data.nh - 1, data.maxA.witness[0]);
  const hDefaultY = Math.min(data.nh - 1, data.maxA.witness[1]);
  const klKeys = Object.keys(data.kl).map(Number);
  const klDefault = klKeys.at(-1);
  const nontrivial = nontrivialKL(data, names);
  const hdeg = (x, y) => Math.max(...data.h[`${x},${y}`].map(([, poly]) => laurentDeg(poly)));
  const weightsLine = data.names.map((n, i) => `L(${n})=${data.L[i]}`).join(",\\ ");
  const xiLine = data.xi.length === 1 ? `\\xi=v^{${data.xi[0].weight}}-v^{-${data.xi[0].weight}}` : data.xi.map((cls, j) => `${vars[j]}=v^{${cls.weight}}-v^{-${cls.weight}}`).join(",\\ ");
  const sections = [
    ["sec-group", tr("群与权", "Group and weights")],
    ["sec-bound", tr("候选界与结论", "Candidate bound and conclusion")],
    ["sec-elements", tr("元素", "Elements")],
    ["sec-f", tr("标准基乘法", "Multiplication in the standard basis")],
    ["sec-kl", tr("KL 基", "KL basis")],
    ["sec-h", tr("KL 结构常数", "KL structure constants")],
    ["sec-cells", tr("a-函数与胞腔", "a-function and cells")],
    ...(data.sandwich.length ? [["sec-sandwich", tr("Sandwich 条件", "Sandwich condition")]] : []),
  ];

  app.innerHTML = `
    <div class="page concept-layout case-layout">
      <article class="article">
        <div class="crumbs"><a href="#/">${tr("总览", "Overview")}</a> › <a href="#/cases">${tr("案例", "Cases")}</a></div>
        <header class="concept-head">
          <h1>${escapeHTML(caseTitle(data))}</h1>
          <div class="badges"><span class="badge kind">${data.finite ? tr("有限 Coxeter 群", "Finite Coxeter group") : tr("无限 Coxeter 群（截断计算）", "Infinite Coxeter group (truncated computation)")}</span>${data.crosscheck ? `<span class="badge muted">${tr(`Sage 独立复核 ${data.crosscheck} 对乘积`, `${data.crosscheck} products checked independently by Sage`)}</span>` : ""}</div>
        </header>
        <div class="prose case-body">
        ${introHTML}
        ${statCards(data, names)}
        ${rangeNote(data)}

        <h2 id="sec-group">${tr("群与权", "Group and weights")}</h2>
        <div class="prose">
          <p>${tr(
            `Coxeter 矩阵 ${tex(`M=${matrixTeX(data.matrix)}`)}，生成元 ${tex(data.names.join(",\\ "))}，权 ${tex(weightsLine)}。`,
            `Coxeter matrix ${tex(`M=${matrixTeX(data.matrix)}`)}, generators ${tex(data.names.join(",\\ "))}, weights ${tex(weightsLine)}.`,
          )}</p>
          <p>${tr(
            `Hecke 代数 ${tex("\\mathcal H")} 以 ${tex("\\{T_w\\}")} 为基，二次关系 ${tex("(T_s-v^{L(s)})(T_s+v^{-L(s)})=0")}，即 ${tex("T_s^2=1+\\xi_sT_s")}，其中 ${tex(xiLine)}。乘法规则：${tex("\\ell(ws)>\\ell(w)")} 时 ${tex("T_wT_s=T_{ws}")}，否则 ${tex("T_wT_s=T_{ws}+\\xi_sT_w")}（<a href="#/c/hecke-multiplication-rule">乘法规则</a>）。`,
            `The Hecke algebra ${tex("\\mathcal H")} has basis ${tex("\\{T_w\\}")} and quadratic relations ${tex("(T_s-v^{L(s)})(T_s+v^{-L(s)})=0")}, that is ${tex("T_s^2=1+\\xi_sT_s")}, where ${tex(xiLine)}. Multiplication rule: ${tex("T_wT_s=T_{ws}")} if ${tex("\\ell(ws)>\\ell(w)")}, and ${tex("T_wT_s=T_{ws}+\\xi_sT_w")} otherwise (<a href="#/c/hecke-multiplication-rule">multiplication rule</a>).`,
          )}</p>
        </div>

        <h2 id="sec-bound">${tr("候选界与结论", "Candidate bound and conclusion")}</h2>
        <div class="prose"><p>${tr(
          `${tex("N_L(W)")} 取遍有限的标准抛物子群 ${tex("W_I")}（<a href="#/c/nlw-candidate">候选最优界</a>）：`,
          `${tex("N_L(W)")} is a maximum over the finite standard parabolic subgroups ${tex("W_I")} (<a href="#/c/nlw-candidate">candidate optimal bound</a>):`,
        )}</p></div>
        ${sphericalTable(data, names)}
        <div class="prose case-verdict">${verdict(data)}</div>

        <h2 id="sec-elements">${tr("元素", "Elements")}</h2>
        <div class="prose"><p>${tr(
          `按长度与字典序排列，${tex("w")} 写成字典序最小的约化字。${tex("\\max\\deg f")} 列是 ${tex("z=w")} 时所列 ${tex("x,y")} 上 ${tex("\\deg f_{x,y,w}")} 的最大值；${tex("a(w)=\\max_{x,y}\\deg h_{x,y,w}")}（<a href="#/c/a-function">a-函数</a>）。两列只在全局最大值处必须一致（<a href="#/c/a-function-vs-degree">两者的关系</a>）。`,
          `Ordered by length, then lexicographically; ${tex("w")} is written as its lexicographically smallest reduced word. The column ${tex("\\max\\deg f")} is the maximum of ${tex("\\deg f_{x,y,w}")} over the listed ${tex("x,y")}, for ${tex("z=w")}; ${tex("a(w)=\\max_{x,y}\\deg h_{x,y,w}")} (<a href="#/c/a-function">a-function</a>). The two columns need agree only at the global maximum (<a href="#/c/a-function-vs-degree">how the two are related</a>).`,
        )}</p></div>
        ${elementTable(data, names)}

        <h2 id="sec-f">${tr("标准基乘法", "Multiplication in the standard basis")} ${tex("T_xT_y")}</h2>
        <div class="prose"><p>${tr(
          `任选 ${tex("x,y")}，查看 ${tex("T_xT_y=\\sum_z f_{x,y,z}T_z")} 的全部项（<a href="#/c/structure-constants-f">结构常数</a>）。${tex("f_{x,y,z}")} 是 ${tex("\\xi_s")} 的非负整系数多项式，所以 ${tex("\\deg_v f")} 就是各单项中 ${tex("\\sum L(s)")} 的最大值，不会相消。默认显示取到最大次数的乘积。`,
          `Choose ${tex("x,y")} to see all the terms of ${tex("T_xT_y=\\sum_z f_{x,y,z}T_z")} (<a href="#/c/structure-constants-f">structure constants</a>). ${tex("f_{x,y,z}")} is a polynomial in the ${tex("\\xi_s")} with nonnegative integer coefficients, so ${tex("\\deg_v f")} is the largest ${tex("\\sum L(s)")} among its monomials: nothing cancels. The product shown first is one of highest degree.`,
        )}</p></div>
        <div class="case-controls">${tex("x=")} ${select("f-x", data, names, data.nf, fDefault)} ${tex("y=")} ${select("f-y", data, names, data.nf, fDefaultY)}</div>
        <div id="f-out">${fOutput(data, names, vars, fDefault, fDefaultY)}</div>
        <h3>${tr("次数表", "Degree table")} ${tex("\\max_z\\deg f_{x,y,z}")}</h3>
        <p class="muted-text">${tr(
          `行为 ${tex("x")}，列为 ${tex("y")}${data.names.length > 2 ? `（${data.names.map((n, i) => `${i + 1} = ${tex(n)}`).join("，")}）` : ""}；深色格达到 ${tex(`N_L(W)=${data.NL}`)}。点击格子载入上面的计算。`,
          `Rows ${tex("x")}, columns ${tex("y")}${data.names.length > 2 ? ` (${data.names.map((n, i) => `${i + 1} = ${tex(n)}`).join(", ")})` : ""}; dark cells reach ${tex(`N_L(W)=${data.NL}`)}. Click a cell to load its computation above.`,
        )}</p>
        ${heatmap("f-heat", data, names, data.nf, (x, y) => data.fdeg[x][y], data.NL)}

        <h2 id="sec-kl">${tr("KL 基", "KL basis")}</h2>
        <div class="prose"><p>${tr(
          `${tex("c_w=\\sum_{y\\le w}p_{y,w}T_y")}，${tex("\\overline{c_w}=c_w")}，${tex("p_{w,w}=1")}，${tex("y<w")} 时 ${tex("p_{y,w}\\in v^{-1}\\mathbb Z[v^{-1}]")}（<a href="#/c/kl-basis">KL 基</a>）。脚本按 Lusztig 2003 §5.2 构造，并逐个验证 bar 不变与三角条件。`,
          `${tex("c_w=\\sum_{y\\le w}p_{y,w}T_y")}, ${tex("\\overline{c_w}=c_w")}, ${tex("p_{w,w}=1")}, and ${tex("p_{y,w}\\in v^{-1}\\mathbb Z[v^{-1}]")} for ${tex("y<w")} (<a href="#/c/kl-basis">KL basis</a>). The script constructs it as in Lusztig 2003 §5.2 and checks bar invariance and the triangularity conditions one by one.`,
        )}</p></div>
        <div class="case-controls">${tex("w=")} <select id="kl-w">${klKeys.map((w) => `<option value="${w}"${w === klDefault ? " selected" : ""}>${escapeHTML(names.plain(w))}</option>`).join("")}</select></div>
        <div id="kl-out">${klOutput(data, names, klDefault)}</div>
        <p>${
          nontrivial.length
            ? tr(
              `与“单项式” ${tex("p_{y,w}=v^{L(y)-L(w)}")} 不同的 ${tex("p_{y,w}")} 共 ${nontrivial.length} 个：`,
              `${nontrivial.length} of the ${tex("p_{y,w}")} differ from the “monomial” ${tex("p_{y,w}=v^{L(y)-L(w)}")}:`,
            )
            : tr(
              `所列范围内所有 ${tex("p_{y,w}")}（${tex("y\\le w")}）都等于 ${tex("v^{L(y)-L(w)}")}${data.L.every((x) => x === 1) ? `，即经典 KL 多项式 ${tex("P_{y,w}=1")}` : ""}。`,
              `In the range listed every ${tex("p_{y,w}")} (${tex("y\\le w")}) equals ${tex("v^{L(y)-L(w)}")}${data.L.every((x) => x === 1) ? `, that is, the classical KL polynomials are ${tex("P_{y,w}=1")}` : ""}.`,
            )
        }</p>
        ${
          nontrivial.length
            ? `<div class="table-scroll"><table class="case-table"><thead><tr><th>${tex("y")}</th><th>${tex("w")}</th><th>${tex("p_{y,w}")}</th>${data.L.every((x) => x === 1) ? `<th>${tex("P_{y,w}(q)")}</th>` : ""}</tr></thead><tbody>${nontrivial
                .slice(0, 60)
                .map(([y, w, poly]) => {
                  const d = data.elements[w].l - data.elements[y].l;
                  const classical = data.L.every((x) => x === 1)
                    ? `<td>${tex(laurentTeX(poly.map(([k, c]) => [(k + d) / 2, c]).sort((a, b) => b[0] - a[0]), "q"))}</td>`
                    : "";
                  return `<tr><td>${tex(names.tex(y))}</td><td>${tex(names.tex(w))}</td><td>${tex(laurentTeX(poly))}</td>${classical}</tr>`;
                })
                .join("")}</tbody></table></div>${nontrivial.length > 60 ? `<p class="muted-text">${tr("只列前 60 个。", "Only the first 60 are listed.")}</p>` : ""}`
            : ""
        }

        <h2 id="sec-h">${tr("KL 结构常数", "KL structure constants")} ${tex("c_xc_y")}</h2>
        <div class="prose"><p>${tr(
          `${tex("c_xc_y=\\sum_z h_{x,y,z}c_z")}，${tex("h_{x,y,z}")} bar 不变（<a href="#/c/kl-structure-constants">KL 结构常数</a>）。默认显示取到最大 a 值的乘积。`,
          `${tex("c_xc_y=\\sum_z h_{x,y,z}c_z")}, with ${tex("h_{x,y,z}")} bar-invariant (<a href="#/c/kl-structure-constants">KL structure constants</a>). The product shown first is one that attains the largest value of a.`,
        )}</p></div>
        <div class="case-controls">${tex("x=")} ${select("h-x", data, names, data.nh, hDefault)} ${tex("y=")} ${select("h-y", data, names, data.nh, hDefaultY)}</div>
        <div id="h-out">${hOutput(data, names, hDefault, hDefaultY)}</div>
        <h3>${tr("次数表", "Degree table")} ${tex("\\max_z\\deg h_{x,y,z}")}</h3>
        ${heatmap("h-heat", data, names, data.nh, hdeg, data.NL)}

        <h2 id="sec-cells">${tr("a-函数与胞腔", "a-function and cells")}</h2>
        <div class="prose">${cellsBlock(data, names)}</div>

        ${data.sandwich.length ? `<h2 id="sec-sandwich">${tr("Sandwich 条件", "Sandwich condition")}</h2><div class="prose">${sandwichBlock(data, names)}</div>` : ""}
        </div>
      </article>
      <aside class="aside">
        <section class="panel">
          <h4>${tr("本页目录", "On this page")}</h4>
          <ol class="toc">${sections.map(([sid, label]) => `<li><button data-scroll="${sid}">${label}</button></li>`).join("")}</ol>
        </section>
        <section class="panel">
          <h4>${tr("其他案例", "Other cases")}</h4>
          <ul class="exp-mini">${cases
            .map((other) => `<li>${other.id === id ? `<strong>${escapeHTML(other.title)}</strong>` : `<a href="#/case/${other.id}">${escapeHTML(other.title)}</a>`}</li>`)
            .join("")}</ul>
        </section>
      </aside>
    </div>`;

  const bindPair = (prefix, render) => {
    const xs = app.querySelector(`#${prefix}-x`);
    const ys = app.querySelector(`#${prefix}-y`);
    const out = app.querySelector(`#${prefix}-out`);
    const update = () => {
      out.innerHTML = render(Number(xs.value), Number(ys.value));
    };
    xs.addEventListener("change", update);
    ys.addEventListener("change", update);
    app.querySelector(`#${prefix}-heat`).addEventListener("click", (event) => {
      const cell = event.target.closest("td[data-x]");
      if (!cell) return;
      xs.value = cell.dataset.x;
      ys.value = cell.dataset.y;
      update();
      out.scrollIntoView({ behavior: "smooth", block: "center" });
    });
  };
  bindPair("f", (x, y) => fOutput(data, names, vars, x, y));
  bindPair("h", (x, y) => hOutput(data, names, x, y));
  const klSelect = app.querySelector("#kl-w");
  klSelect.addEventListener("change", () => {
    app.querySelector("#kl-out").innerHTML = klOutput(data, names, Number(klSelect.value));
  });
}
