// Interactive figure "folds": fold paths (Tang: multiply T_y on the left by the letters of a) and the
// deletion expansion (Chen–Hu: multiply T_x on the right by the letters of y).  At each letter one
// may cross the wall of that type; when the wall faces C one may instead fold (stay, ×ξ_s).  The
// coefficient of T_z is the sum over the paths ending at z; its degree is the largest fold weight.
//
// Block parameters (```widget folds): group (A2 | B2 | A1t | A2t), mode (tang | chenhu), a and y
// (tang) or x and y (chenhu), L ("1,2": weights of the generators), path (the choices made so far,
// "F" fold and "C" cross, e.g. "FFF"), unfold (Chen–Hu's unfolded view), all (list all paths), cone.

import { rootKey, rootLabel, coneData, allPaths, expansion, stepInfo, nlw, conjugacyClasses, weightVars, unfoldData } from "./coxeter.js";
import { buildGroup } from "./groups.js";
import { createBoard } from "./board.js";
import { h, m, segmented, button, byName } from "./dom.js";
import { tr } from "../i18n.js";

export const GROUPS = ["A2", "B2", "A1t", "A2t"];
const RADIUS = { A1t: 9, A2t: 10 };
const MAXLEN = { A1t: 4, A2t: 4 }; // lengths offered for a, y (so that every path stays in the window)
const built = new Map();
const group = (id) => { if (!built.has(id)) built.set(id, buildGroup(id, RADIUS[id] ? { R: RADIUS[id] } : {})); return built.get(id); };
const SUP = "⁰¹²³⁴⁵⁶⁷⁸⁹";
const sup = (n) => String(n).replace(/\d/g, (d) => SUP[d]);
const SUBS = { s: "ₛ", t: "ₜ" };
const SUBDIGITS = "₀₁₂₃₄₅₆₇₈₉";

const PRESETS = [
  { id: "a2", gid: "A2", mode: "tang", a: "sts", y: "sts", label: () => tr("A₂：a = y = w₀", "A₂: a = y = w₀") },
  { id: "a1t", gid: "A1t", mode: "tang", a: "sts", y: "s", label: () => tr("Ã₁：a = sts，y = s（只能折一次）", "Ã₁: a = sts, y = s (only one fold)") },
  { id: "a2t", gid: "A2t", mode: "tang", a: "s₁s₂s₁", y: "s₁s₂s₁", label: () => tr("Ã₂：a = y = s₁s₂s₁", "Ã₂: a = y = s₁s₂s₁") },
  { id: "b2", gid: "B2", mode: "tang", a: "stst", y: "stst", L: [1, 2], label: () => tr("B₂，L(s)=1，L(t)=2：a = y = w₀", "B₂, L(s)=1, L(t)=2: a = y = w₀") },
  { id: "ch3", gid: "A2", mode: "chenhu", a: "st", y: "ts", label: () => tr("A₂：x = st，y = ts", "A₂: x = st, y = ts") },
  { id: "chw0", gid: "A2", mode: "chenhu", a: "sts", y: "sts", choices: [true, true, true], unfold: true, label: () => tr("A₂：x = y = w₀，三次删除，展开视角", "A₂: x = y = w₀, three deletions, unfolded") },
];

/** Letters in the order they are applied, the start state, and the side of multiplication. */
function setup(G, state) {
  if (state.mode === "tang") return { letters: [...G.words[state.a]].reverse(), start: state.y, side: "left" };
  return { letters: G.words[state.y], start: state.a, side: "right" };
}

/** Weights equal on conjugate generators (the first of each class decides). */
function fixWeights(G, L) {
  const cls = conjugacyClasses(G);
  return G.names.map((_, i) => L[cls.indexOf(cls[i])] ?? 1);
}

/** The initial state of a block, or throws. */
export function initialState(config) {
  const gid = config.group ?? "A2";
  if (!GROUPS.includes(gid)) throw new Error(`folds: unknown group ${gid}`);
  const { G } = group(gid);
  const mode = config.mode ?? "tang";
  if (!["tang", "chenhu"].includes(mode)) throw new Error(`folds: unknown mode ${mode}`);
  const find = (name) => { const x = byName(G, name); if (x < 0) throw new Error(`folds: no element ${name} in ${gid}`); return x; };
  const first = mode === "tang" ? config.a : config.x;
  const state = { gid, mode, a: find(first ?? "e"), y: find(config.y ?? "e"), L: fixWeights(G, config.L ? String(config.L).split(",").map(Number) : []),
    choices: [], showCone: config.cone === "true", unfold: config.unfold === "true", showAll: config.all === "true", preset: null };
  const { letters, start, side } = setup(G, state);
  let w = start;
  for (const [k, c] of [...String(config.path ?? "")].entries()) {
    if (k >= letters.length || !"FC".includes(c)) throw new Error(`folds: bad path ${config.path}`);
    const { cross, canFold } = stepInfo(G, side, w, letters[k]);
    if (c === "F" && !canFold) throw new Error(`folds: letter ${k + 1} of the path cannot fold`);
    if (c === "C") w = cross;
    state.choices.push(c === "F");
  }
  return state;
}

function polyText(G, poly, L) {
  const cls = weightVars(L); // one ξ per distinct weight
  const nCls = Math.max(...cls) + 1;
  const varName = (k) => (nCls === 1 ? "ξ" : `ξ${SUBS[G.names[cls.indexOf(k)]] ?? G.names[cls.indexOf(k)]}`);
  const deg = (key) => key.split(",").map(Number).reduce((s, e, k) => s + e * L[cls.indexOf(k)], 0);
  const terms = [...poly.entries()].sort((a, b) => deg(b[0]) - deg(a[0])).map(([key, c]) => {
    const mono = key.split(",").map(Number).map((e, k) => (e === 0 ? "" : e === 1 ? varName(k) : `${varName(k)}${sup(e)}`)).join("");
    return mono ? `${c === 1 ? "" : c}${mono}` : String(c);
  });
  return { text: terms.join(" + "), degree: Math.max(...[...poly.keys()].map(deg)) };
}

/** The expansion of the block's product: [[z name, "ξ³ + ξ"], …] (used by the tests). */
export function expansionText(state) {
  const { G } = group(state.gid);
  const { letters, start, side } = setup(G, state);
  const ex = expansion(allPaths(G, side, letters, start), weightVars(state.L), state.L);
  return [...ex.entries()].sort((a, b) => G.length[a[0]] - G.length[b[0]] || G.name(a[0]).localeCompare(G.name(b[0]))).map(([z, poly]) => [G.name(z), polyText(G, poly, state.L).text]);
}

/** Chen–Hu's unfolded view of the block's path: walls H_n and homes e_n (used by the tests). */
export function unfoldedText(state) {
  const real = group(state.gid);
  const { G } = real;
  const { letters, start } = setup(G, state);
  const U = unfoldData(G, letters, start, state.choices);
  return { walls: U.walls.map((r) => rootLabel(G, r, real.spec.alpha)), homes: U.homes.slice(1).map((e) => G.name(e)), separated: U.checks.every((c) => c.sep) };
}

export function mount(el, config = {}) {
  const state = initialState(config);

  function applyPreset(p) {
    const { G } = group(p.gid);
    Object.assign(state, { gid: p.gid, mode: p.mode, a: byName(G, p.a), y: byName(G, p.y), L: fixWeights(G, p.L ?? []), choices: p.choices ?? [], unfold: !!p.unfold, showAll: false, preset: p.id });
  }

  function render() {
    const real = group(state.gid);
    const { G } = real;
    const cls = conjugacyClasses(G);
    const { letters, start, side } = setup(G, state);
    // The current path.
    const states = [start], folds = [];
    for (const [k, fold] of state.choices.entries()) {
      const { cross, canFold } = stepInfo(G, side, states[k], letters[k]);
      if (fold && canFold) { states.push(states[k]); folds.push(letters[k]); } else states.push(cross);
    }
    const k = state.choices.length;
    const cur = states[k];
    const next = k === letters.length ? null : stepInfo(G, side, cur, letters[k]);
    const ch = (w) => (side === "left" ? G.inv[w] : w); // Tang: the state w is drawn as w⁻¹C

    const fig = h("div", { class: "widget-fig" });
    const panel = h("div", { class: "widget-panel" });
    const strip = real.spec.kind === "line";
    const board = createBoard(real, { chamberLabels: real.spec.kind === "dihedral", stripHeight: 70 + 22 * (letters.length + 1) });
    board.el.setAttribute("aria-label", tr(`${real.spec.label} 的房间图：一条${state.mode === "tang" ? "折叠路径" : "删除序列"}`, `Chambers of ${real.spec.label}: a ${state.mode === "tang" ? "fold path" : "deletion sequence"}`));
    fig.append(board.el);

    // ---- picture
    board.mark(0, "home");
    if (state.showCone && side === "left") for (const c of coneData(G, cur).members) if (board.isVisible(c)) board.mark(c, "cone");
    if (board.isVisible(ch(cur))) board.mark(ch(cur), "sel");
    if (real.spec.kind !== "dihedral") board.text(strip ? [board.center(0)[0], 62] : board.center(0), "C", "lbl strong");
    const P = (j) => (strip ? [board.center(ch(states[j]))[0], 70 + 22 * j] : board.center(ch(states[j])));
    const unfolded = state.unfold && side === "right" ? unfoldData(G, letters, start, state.choices) : null;
    if (unfolded?.ok) drawUnfolded(board, unfolded, k);
    else {
      if (strip) for (let j = 0; j <= k; j++) board.segment([P(j)[0], 52], [P(j)[0], P(j)[1]], "gallery ghost");
      const pts = [P(0)];
      for (let j = 0; j < k; j++) {
        if (state.choices[j] && states[j] === states[j + 1]) {
          // A fold: go to the wall and come back.
          const [p, q] = board.edge(ch(states[j]), letters[j]);
          const mid = [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2];
          const a = P(j), b = P(j + 1);
          const touch = strip ? [mid[0] * 0.8 + a[0] * 0.2, (a[1] + b[1]) / 2] : [mid[0] * 0.78 + a[0] * 0.22, mid[1] * 0.78 + a[1] * 0.22];
          board.polyline([a, touch, b], "bounce");
          board.dot(touch, 3.5, "badmark");
          pts.push(b);
        } else pts.push(P(j + 1));
      }
      if (pts.length > 1) board.polyline(pts, "gallery", true);
      board.dot(P(k), 6, "walker");
    }
    if (next) {
      const [p, q] = board.edge(ch(cur), letters[k]);
      board.segment(p, q, next.canFold ? "facet-other" : `desc-edge t${letters[k]}`);
      const c = board.center(ch(cur));
      const lab = [((p[0] + q[0]) / 2) * 0.6 + c[0] * 0.4, ((p[1] + q[1]) / 2) * 0.6 + c[1] * 0.4];
      if (!strip) board.text(lab, G.names[letters[k]], "lbl strong");
    }

    // ---- panel
    const out = [];
    const name = (w) => G.name(w);
    const aName = state.mode === "tang" ? "a" : "x";
    const reset = () => { state.choices = []; state.preset = null; render(); };
    out.push(h("div", { class: "wx-row" },
      h("label", { class: "wx-label" }, m(`${aName} =`), " ", select(G, state.a, (v) => { state.a = v; reset(); })),
      h("label", { class: "wx-label" }, m("y ="), " ", select(G, state.y, (v) => { state.y = v; reset(); })),
      cls.some((c) => c > 0) ? G.names.filter((_, i) => cls.indexOf(cls[i]) === i).map((nm) => {
        const i = G.names.indexOf(nm);
        return h("label", { class: "wx-label" }, m(`L(${nm}) =`), " ", h("select", { onchange: (e) => { state.L = state.L.map((x, j) => (cls[j] === cls[i] ? Number(e.target.value) : x)); render(); } },
          [1, 2, 3].map((v) => h("option", { value: v, selected: state.L[i] === v ? true : null }, v))));
      }) : null));
    // The word with a cursor.
    out.push(h("p", { class: "wx-word" },
      state.mode === "tang"
        ? [m("T_aT_y"), tr("：从 ", ": start at "), m(`y = ${name(state.y)}`), tr("，依次左乘 a 的字母（从右往左）：", ", multiply on the left by the letters of a, right to left: ")]
        : [m("T_xT_y"), tr("：从 ", ": start at "), m(`x = ${name(state.a)}`), tr("，依次右乘 y 的字母（从左往右）：", ", multiply on the right by the letters of y, left to right: ")],
      ...letters.map((s, j) => h("span", { class: `wx-m wx-letter${j === k ? " now" : j < k ? " past" : ""}` }, `${G.names[s]}${j < letters.length - 1 ? " · " : ""}`))));
    const vars = weightVars(state.L);
    const exps = new Array(Math.max(...vars) + 1).fill(0);
    for (const s of folds) exps[vars[s]]++;
    const weight = folds.reduce((a, s) => a + state.L[s], 0);
    const mono = polyText(G, new Map([[exps.join(","), 1]]), state.L);
    const verb = state.mode === "tang" ? tr("折叠", "folds") : tr("删除", "deletions");
    out.push(h("p", {}, tr("当前状态 ", "Current state "), m(name(cur)), state.mode === "tang" ? tr("（画成房间 w⁻¹C）", " (drawn as the chamber w⁻¹C)") : "",
      tr(`；已${verb} `, `; ${verb} so far `), String(folds.length), tr(" 次，权 ", ", weight "), String(weight), tr("，", ", "), m(mono.text)));
    if (next) {
      const s = G.names[letters[k]];
      const faces = state.mode === "tang" ? `${s}·w < w` : `w·${s} < w`;
      out.push(h("p", {}, tr("下一个字母 ", "Next letter "), m(s), tr("：", ": "),
        next.canFold
          ? [tr(`这面 ${s} 型墙朝向 C（`, `this wall of type ${s} faces C (`), m(faces), tr(state.mode === "tang" ? "），可以穿越，也可以折叠。" : "），这个字母可以保留（穿越这面墙），也可以删除。", state.mode === "tang" ? "): cross or fold." : "): keep the letter (cross the wall) or delete it.")]
          : state.mode === "tang" ? tr("这面墙背向 C，只能穿越。", "this wall faces away from C: crossing is the only option.")
            : tr("这面墙背向 C，只能保留这个字母（穿越）。", "this wall faces away from C: the letter must be kept (crossing).")));
      const xi = new Set(state.L).size > 1 ? `ξ${SUBS[s] ?? ""}` : "ξ";
      out.push(h("div", { class: "wx-row" },
        button(state.mode === "tang" ? tr("穿越", "Cross") : tr("保留", "Keep"), () => { state.choices = [...state.choices, false]; render(); }, { class: "wx-btn primary" }),
        button([state.mode === "tang" ? tr("折叠 ", "Fold ") : tr("删除 ", "Delete "), m(`×${xi}`)], () => { state.choices = [...state.choices, true]; render(); }, { class: "wx-btn fold", disabled: next.canFold ? null : true }),
        button(tr("撤销", "Undo"), () => { state.choices = state.choices.slice(0, -1); render(); }, { disabled: k ? null : true }),
        button(tr("重来", "Restart"), () => { state.choices = []; render(); }, { disabled: k ? null : true })));
    } else {
      out.push(h("div", { class: "wx-log ok" }, tr("走完了：终点 ", "Done: the path ends at "), m(`z = ${name(cur)}`), tr("，这条路径贡献 ", ", contributing "), m(`${mono.text} T_{${name(cur)}}`), tr(`，次数 ${weight}。`, `, of degree ${weight}.`)));
      out.push(h("div", { class: "wx-row" }, button(tr("撤销", "Undo"), () => { state.choices = state.choices.slice(0, -1); render(); }), button(tr("重来", "Restart"), () => { state.choices = []; render(); })));
    }
    // Toggles.
    out.push(h("div", { class: "wx-row" },
      side === "left"
        ? h("label", { class: "wx-label" }, h("input", { type: "checkbox", checked: state.showCone ? true : null, onchange: (e) => { state.showCone = e.target.checked; render(); } }), " ", tr("显示当前状态的锥 C(w)（最大路径上它不变，Tang Lemma 4.2）", "show the cone C(w) of the current state (constant along a maximal path, Tang Lemma 4.2)"))
        : h("label", { class: "wx-label" }, h("input", { type: "checkbox", checked: state.unfold ? true : null, onchange: (e) => { state.unfold = e.target.checked; render(); } }), " ", tr("展开视角（Chen–Hu §2.3，Lemma 2.15）", "unfolded view (Chen–Hu §2.3, Lemma 2.15)"))));
    if (state.showCone && side === "left") {
      const same = coneData(G, cur).typeKey === coneData(G, start).typeKey;
      out.push(h("p", { class: "wx-note" }, tr("阴影是当前状态的锥 C(w)。与起点的锥", "Shaded: the cone C(w) of the current state. Compared with the cone of the start: "), h("b", { class: same ? "wx-good" : "wx-bad" }, same ? tr("相同", "the same") : tr("不同", "different")), tr("。", ".")));
    }
    if (unfolded) out.push(unfoldedPanel(real, unfolded));

    // All paths.
    const paths = allPaths(G, side, letters, start);
    const ex = expansion(paths, weightVars(state.L), state.L);
    const best = Math.max(...paths.map((p) => p.weight));
    const N = nlw(G, state.L).value;
    out.push(h("div", { class: "wx-row" }, button(state.showAll ? tr("收起全部路径", "Hide all paths") : tr(`全部路径（${paths.length} 条）`, `All paths (${paths.length})`), () => { state.showAll = !state.showAll; render(); }),
      h("span", { class: "wx-note" }, tr(`最大权 ${best}；`, `largest weight ${best}; `), m(`N_L(W) = ${N}`))));
    if (state.showAll) {
      const terms = [...ex.entries()].sort((a, b) => G.length[b[0]] - G.length[a[0]]).map(([z, poly]) => {
        const p = polyText(G, poly, state.L);
        return h("li", {}, m(`f_{${aName},y,${name(z)}} = ${p.text}`), h("span", { class: "wx-note" }, `　deg ${p.degree}`));
      });
      out.push(h("p", {}, m(state.mode === "tang" ? "T_aT_y" : "T_xT_y"), tr(" 的展开（按终点合并路径）：", " expanded (paths grouped by their end):")), h("ul", {}, terms));
      out.push(h("ol", { class: "wx-note wx-paths" }, paths.map((p) => h("li", {},
        h("button", { type: "button", class: "wx-link", onclick: () => { state.choices = p.choices; render(); } },
          p.choices.map((f) => (state.mode === "tang" ? (f ? tr("折", "F") : tr("穿", "C")) : f ? tr("删", "D") : tr("保", "K"))).join(" "), " → ", m(name(p.end)), tr(`（权 ${p.weight}）`, ` (weight ${p.weight})`))))));
    }
    panel.replaceChildren(...out);

    const legend = h("p", { class: "widget-legend" }, side === "left"
      ? tr("Tang 的画法：状态 w 画成房间 w⁻¹C，这样左乘一个字母就是跨过当前房间的一面墙。橙色的墙朝向 C，可以折叠；红点是折叠处。",
        "Tang's picture: the state w is drawn as w⁻¹C, so that multiplying on the left by a letter crosses a wall of the current chamber. An orange wall faces C: one may fold; red dots mark the folds.")
      : tr("Chen–Hu 的画法：状态 u 就是房间 uC，右乘一个字母就是跨过它的一面墙。橙色的墙朝向 C，这个字母可以删除；红点是删除处。",
        "Chen–Hu's picture: the state u is the chamber uC, and multiplying on the right crosses one of its walls. An orange wall faces C: the letter may be deleted; red dots mark the deletions."));
    const top = h("div", { class: "widget-top" },
      segmented(GROUPS.map((id) => [id, group(id).spec.label]), state.gid, (id) => {
        if (id === state.gid) return;
        const mode = state.mode;
        applyPreset(PRESETS.find((p) => p.gid === id && p.mode === mode) ?? { ...PRESETS.find((p) => p.gid === id), id: null, mode, choices: [], unfold: false });
        render();
      }),
      segmented([["tang", ["Tang ", m("T_aT_y")]], ["chenhu", ["Chen–Hu ", m("T_xT_y")]]], state.mode, (md) => { if (md !== state.mode) { state.mode = md; state.choices = []; state.unfold = false; state.preset = null; render(); } }),
      h("div", { class: "wx-row wx-presets" }, h("span", { class: "wx-label" }, tr("例子：", "Examples:")),
        PRESETS.filter((p) => p.gid === state.gid).map((p) => button(p.label(), () => { applyPreset(p); render(); }, { class: `wx-btn small${state.preset === p.id ? " on" : ""}` }))));
    el.replaceChildren(top, h("div", { class: "widget-body" }, h("div", {}, fig, legend), panel),
      h("p", { class: "widget-note" }, tr("每一步能否折叠、全部路径、展开式和 ", "Whether a letter may fold, all paths, the expansion and "), m("N_L(W)"),
        tr(" 都由代码精确计算。为了让每条路径留在窗口里，Ã₁、Ã₂ 只提供长度 ≤ 4 的元素。", " are computed exactly. So that every path stays in the window, Ã₁ and Ã₂ offer elements of length ≤ 4 only.")));
  }

  function select(G, value, onPick) {
    const max = MAXLEN[state.gid] ?? 99;
    const opts = [...Array(G.size).keys()].filter((w) => G.length[w] <= max);
    return h("select", { onchange: (e) => onPick(Number(e.target.value)) }, opts.map((w) => h("option", { value: w, selected: w === value ? true : null }, G.name(w))));
  }

  render();
  return { destroy() {} };
}

// ---------------------------------------------------------------- Chen–Hu's unfolded view

function drawUnfolded(board, U, k) {
  const pts = U.straight.slice(0, k + 1).map((w) => board.center(w));
  if (pts.length > 1) board.polyline(pts, "gallery", true);
  board.dot(pts.at(-1), 6, "walker");
  U.walls.forEach((r) => board.markWall(rootKey(r), "mirror"));
  for (const [n, hm] of U.homes.entries()) {
    const c = board.center(hm);
    if (n > 0) board.polyline([board.center(U.homes[n - 1]), c], "move", true);
    board.dot(c, n === U.homes.length - 1 ? 7 : 4.5, "homemark");
    if (n === U.homes.length - 1 && n > 0) board.text([c[0], c[1] + 16], `e${SUBDIGITS[n]}C`, "lbl strong");
  }
}

function unfoldedPanel(real, U) {
  const { G } = real;
  if (!U.ok) return h("p", { class: "wx-note" }, tr("（这个例子的展开视角超出了窗口。）", "(The unfolded view of this example leaves the window.)"));
  return h("div", { class: "wx-log ok" },
    tr("展开视角：行走者沿不删字母的 gallery ", "Unfolded: the walker follows the gallery "), m("xC → ⋯ → xyC"), tr(" 直走；每删除一次，“家”就关于这次的墙 ", " without deletions; at each deletion the “home” is reflected in that wall "), m("H_n"),
    tr(" 反射一次（绿色圆点 ", " (green dots "), m("e_nC"), tr("）。", ")."),
    U.checks.length
      ? h("ul", {}, U.checks.map(({ n, root, sep }) => h("li", {}, m(`H_${n} = H_{${rootLabel(G, root, real.spec.alpha)}}`), tr(" 分隔 ", " separates "), m("x_1C"), tr(" 与 ", " and "), m(`e_${n - 1}C`), tr("：", ": "), h("b", { class: sep ? "wx-good" : "wx-bad" }, sep ? "✓" : "✗"), tr("（Lemma 2.15）", " (Lemma 2.15)"))))
      : tr(" 还没有删除。", " No deletion yet."));
}

