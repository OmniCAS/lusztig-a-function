// Interactive figure "cone": the continuation cone C(w), its boundary walls, the hypothesis of the
// short argument (every boundary root is a fold root of some representative), and the short
// argument as a walk: a chamber touching a boundary wall moves inside a finite room dW_I back to e,
// staying on the wall.  The state w is drawn as the chamber w⁻¹C.
//
// Block parameters (```widget cone): group (A2 | A2t), w, and optionally d, j (the start: γ = dα_j
// must be a boundary root) and steps (how many steps of the walk are shown, or "all").

import { rootKey, positive, isSimpleRoot, neg, rootLabel, coneData, walk, hypothesis } from "./coxeter.js";
import { buildGroup } from "./groups.js";
import { createBoard } from "./board.js";
import { h, m, segmented, button, byName, printed, reducedMotion, timer } from "./dom.js";
import { tr } from "../i18n.js";

const built = new Map();
const group = (id) => { if (!built.has(id)) built.set(id, buildGroup(id, id === "A2t" ? { R: 13 } : {})); return built.get(id); };
export const GROUPS = ["A2", "A2t"];

// Cone types of all elements of a group (computed once): typeKey → [elements].
const typeCache = new Map();
function typesOf(real) {
  if (!typeCache.has(real.id)) {
    const { G } = real;
    const byType = new Map();
    for (let w = 0; w < G.size; w++) {
      if (G.length[w] > G.maxLength - 1) continue;
      const key = coneData(G, w).typeKey;
      if (!byType.has(key)) byType.set(key, []);
      byType.get(key).push(w);
    }
    typeCache.set(real.id, byType);
  }
  return typeCache.get(real.id);
}

const PRESETS = [
  { id: "a2-s", gid: "A2", w: "s", wall: "αₛ", label: () => tr("A₂：C(s)，一步回到 e", "A₂: C(s), one step back to e") },
  { id: "a2-st", gid: "A2", w: "st", wall: "αₛ+αₜ", label: () => tr("A₂：C(st)，假设不成立", "A₂: C(st), the hypothesis fails") },
  { id: "a2t-s1", gid: "A2t", w: "s₁", wall: "α₁", far: true, label: () => tr("Ã₂：C(s₁)，沿墙走回 e", "Ã₂: C(s₁), along the wall back to e") },
  { id: "a2t-s1s2", gid: "A2t", w: "s₁s₂", wall: "α₁+α₂", label: () => tr("Ã₂：C(s₁s₂)，第一步就跑出锥", "Ã₂: C(s₁s₂), the first step leaves the cone") },
];

const alpha = (real, j) => real.spec.alpha[j];

/** The initial state of a block: { gid, w, d, j, wall, steps } (elements as indices), or throws. */
export function initialState(config) {
  const gid = config.group ?? "A2";
  if (!GROUPS.includes(gid)) throw new Error(`cone: unknown group ${gid}`);
  const real = group(gid);
  const { G } = real;
  const find = (name) => { const x = byName(G, name); if (x < 0) throw new Error(`cone: no element ${name} in ${gid}`); return x; };
  const w = find(config.w ?? "e");
  let d = null, j = null, wall = null;
  if (config.d !== undefined) {
    d = find(config.d);
    j = G.names.indexOf(printed(config.j));
    if (j < 0) throw new Error(`cone: no generator ${config.j}`);
    const C = coneData(G, w);
    if (!C.facets.some((f) => f.d === d && f.s === j)) throw new Error(`cone: d${G.names[j]} is not a boundary facet of C(${config.w})`);
    wall = rootKey(G.act(d, G.simple(j)));
  }
  const steps = d === null ? 0 : config.steps === "all" ? Infinity : Number(config.steps ?? 0);
  return { gid, w, d, j, wall, steps };
}

export function mount(el, config = {}) {
  const init = initialState(config);
  const state = { gid: init.gid, w: init.w, wall: init.wall, d: null, j: null, steps: [], shown: 0, preset: null };
  const play = timer();
  setStart(init.d, init.j);
  state.shown = Math.min(init.steps, state.steps.length);

  function applyPreset(p) {
    play.stop();
    const real = group(p.gid);
    const { G } = real;
    state.gid = p.gid;
    state.preset = p.id;
    state.w = byName(G, p.w);
    const C = coneData(G, state.w);
    const gamma = C.boundary.find((v) => rootLabel(G, v, real.spec.alpha) === p.wall);
    state.wall = gamma ? rootKey(gamma) : null;
    // Start: a chamber well inside the window that touches the wall: the farthest from e, or the
    // nearest one other than e.
    const inside = (x) => Math.hypot(real.centerOf(x)[0] - real.view.c[0], real.centerOf(x)[1] - real.view.c[1]) < 0.94 * real.view.r;
    const cands = C.facets.filter((f) => f.key === state.wall && real.visibleSet.has(f.d) && inside(f.d));
    cands.sort((a, b) => G.length[b.d] - G.length[a.d]);
    const start = p.far ? cands[0] : cands.filter((f) => f.d !== 0).at(-1) ?? cands[0];
    setStart(start ? start.d : null, start ? start.s : null);
  }

  function setStart(d, j) {
    state.d = d; state.j = j; state.shown = 0;
    const real = group(state.gid);
    state.steps = d === null ? [] : walk(real.G, coneData(real.G, state.w), d, j);
  }

  function startPlay() {
    play.stop();
    if (reducedMotion()) { state.shown = state.steps.length; render(); return; }
    const tick = () => { if (state.shown < state.steps.length) { state.shown++; render(); play.later(el, 1100, tick); } };
    tick();
  }

  function render() {
    const real = group(state.gid);
    const { G } = real;
    const C = coneData(G, state.w);
    const label = (v) => rootLabel(G, positive(v), real.spec.alpha);
    const byType = typesOf(real);
    const allReps = byType.get(C.typeKey) ?? [state.w];
    const reps = allReps.filter((x) => real.visibleSet.has(G.inv[x]) || x === state.w);
    const hyp = hypothesis(G, C, allReps);

    const fig = h("div", { class: "widget-fig" });
    const panel = h("div", { class: "widget-panel" });
    const status = h("p", { class: "widget-status", "aria-live": "polite" });
    const hint = () => (state.wall
      ? tr("点一个带圆点的房间换起点 d；点别的房间换 w。", "Click a chamber with a dot to change the start d; any other chamber changes w.")
      : tr("点一个房间：它就是 w⁻¹C。再选一面边界墙。", "Click a chamber: it becomes w⁻¹C. Then choose a boundary wall."));
    const board = createBoard(real, {
      chamberLabels: real.spec.kind === "dihedral",
      onChamber: (x) => {
        play.stop();
        const f = state.wall && C.facets.find((f) => f.key === state.wall && f.d === x);
        if (f) { setStart(f.d, f.s); render(); return; }
        state.w = G.inv[x]; state.wall = null; state.preset = null; setStart(null, null); render();
      },
      onHover: (x) => { status.textContent = x === null ? hint() : `${tr("指向", "Pointing at")} ${x === 0 ? "C" : `${G.name(x)}C`}（w = ${G.name(G.inv[x])}）`; },
    });
    board.el.setAttribute("aria-label", tr(`${real.spec.label} 的房间图：锥 C(${G.name(state.w)}) 与它的边界`, `Chambers of ${real.spec.label}: the cone C(${G.name(state.w)}) and its boundary`));
    fig.append(board.el);
    status.textContent = hint();

    // ---- picture
    for (const c of C.members) if (board.isVisible(c)) board.mark(c, "cone");
    for (const key of G.inversionKeys(state.w)) board.markWall(key, "n");
    // Representatives w′ of the same cone: their chambers w′⁻¹C, hatched.
    for (const r of reps) {
      const x = G.inv[r];
      if (r !== state.w && board.isVisible(x)) board.polygon(board.poly(x), "rep-fill").setAttribute("fill", board.hatchUrl);
    }
    // Where a representative's chamber touches a boundary wall (the wall is its fold root).
    for (const r of reps) {
      const x = G.inv[r];
      if (!board.isVisible(x)) continue;
      for (const t of G.leftDescents(r)) {
        const eta = neg(G.act(x, G.simple(t))); // −w′⁻¹α_t
        if (C.boundaryKeys.includes(rootKey(eta))) { const [p, q] = board.edge(x, t); board.segment(p, q, "touch"); }
      }
    }
    // Boundary walls: the dashed full wall, and the facets thick.
    for (const [i, key] of C.boundaryKeys.entries()) {
      const simple = isSimpleRoot(C.boundary[i]);
      board.markWall(key, simple ? "bd-simple" : "bd-other");
      board.labelWall(key, label(C.boundary[i]), `wall-lbl ${simple ? "simple" : "other"}`);
    }
    for (const f of C.facets) {
      if (!board.isVisible(f.d)) continue;
      const [p, q] = board.edge(f.d, f.s);
      const seg = board.segment(p, q, isSimpleRoot(f.key.split(",").map(Number)) ? "facet-simple" : "facet-other");
      seg.style.cursor = "pointer";
      seg.addEventListener("click", (e) => { e.stopPropagation(); play.stop(); state.wall = f.key; state.preset = null; setStart(f.d, f.s); render(); });
    }
    board.polygon(board.poly(0), "outline-home");
    const x = G.inv[state.w];
    if (board.isVisible(x) && x !== 0) board.polygon(board.poly(x), "outline");
    if (real.spec.kind !== "dihedral") {
      board.text(board.center(0), "C", "lbl strong");
      if (board.isVisible(x) && x !== 0) board.text(board.center(x), "w⁻¹C", "lbl strong");
    }
    // Candidate starts on the chosen wall.
    if (state.wall) for (const f of C.facets) if (f.key === state.wall && board.isVisible(f.d) && f.d !== state.d) board.dot(board.center(f.d), 4, "walker");

    // The walk so far.
    const over = board.el.querySelector(".layer-over");
    const shown = state.steps.slice(0, state.shown);
    shown.forEach((st, k) => {
      if (st.done) return;
      // The room of the step being shown is filled; once the walk has reached e, only its outline stays.
      const current = k === shown.length - 1;
      for (const r of st.room) if (board.isVisible(r)) {
        if (current) board.polygon(board.poly(r), "room-fill", over);
        board.polygon(board.poly(r), "room", over).style.opacity = current ? 1 : 0.4;
      }
      if (st.c !== undefined && board.isVisible(st.c) && board.isVisible(st.d)) board.polyline([board.center(st.d), board.center(st.c)], "move", true);
      if (!st.ok && st.c !== undefined && board.isVisible(st.c)) board.dot(board.center(st.c), 7, "badmark");
    });
    if (state.d !== null) {
      const at = shown.at(-1);
      const cur = at ? (at.ok && !at.done ? at.c : at.d) : state.d;
      if (board.isVisible(cur)) board.dot(board.center(cur), 7, "walker");
      if (board.isVisible(state.d)) board.text([board.center(state.d)[0], board.center(state.d)[1] - 14], "d", "lbl strong");
      if (at?.done) { const [p, q] = board.edge(0, at.j); board.segment(p, q, "facet-simple"); }
    }

    // ---- panel
    const out = [];
    out.push(h("h4", {}, m(`w = ${G.name(state.w)}`), "　", m(`ℓ(w) = ${G.length[state.w]}`)));
    if (real.spec.kind === "dihedral") out.push(h("p", {}, m(`C(w) = {${C.members.map((c) => G.name(c)).join(", ")}}`)));
    else {
      const inWindow = C.members.filter((c) => board.isVisible(c)).length;
      out.push(h("p", {}, tr(`C(w) 是无限的，窗口里有它的 ${inWindow} 个房间；这个锥在窗口里有 ${reps.length} 个代表 w′（C(w′) = C(w)），含 w 自己。`,
        `C(w) is infinite; ${inWindow} of its chambers are in the window, and so are ${reps.length} representatives w′ (C(w′) = C(w)) of the cone, w included.`)));
    }
    out.push(h("p", {}, tr("边界 ∂C(w)：", "The boundary ∂C(w):")));
    out.push(h("ul", {}, hyp.map(({ eta, ok, w: wr, t }) => {
      const key = rootKey(eta), simple = isSimpleRoot(eta);
      const pick = () => {
        play.stop(); state.wall = key; state.preset = null;
        const f = C.facets.filter((f) => f.key === key && board.isVisible(f.d)).sort((a, b) => G.length[b.d] - G.length[a.d])[0];
        setStart(f ? f.d : null, f ? f.s : null); render();
      };
      return h("li", {},
        button(m(label(eta)), pick, { class: `wx-btn${state.wall === key ? " primary" : ""}`, title: tr("选这面墙，从贴着它的最远房间出发", "Choose this wall, starting from the farthest chamber touching it") }),
        " ", h("span", { class: simple ? "" : "wx-bad" }, simple ? tr("单根", "simple") : tr("非单根", "not simple")), tr("；", "; "),
        ok ? h("span", { class: "wx-good" }, tr("折叠根：", "fold root: "), m(`w′ = ${G.name(wr)}`), tr("，", ", "), m(`w′η = −${alpha(real, t)}`))
          : h("span", { class: "wx-bad" }, tr("没有代表以它为折叠根", "no representative has it as a fold root")));
    })));
    const allOk = hyp.every((x) => x.ok), allSimple = C.boundary.every(isSimpleRoot);
    out.push(h("p", {}, tr("假设（每个边界根都是折叠根）：", "Hypothesis (every boundary root is a fold root): "), h("b", { class: allOk ? "wx-good" : "wx-bad" }, allOk ? tr("成立", "holds") : tr("不成立", "fails")),
      tr("；", "; "), tr("结论（边界根全是单根）：", "conclusion (all boundary roots simple): "), h("b", { class: allSimple ? "wx-good" : "wx-bad" }, allSimple ? tr("是", "yes") : tr("否", "no"))));

    out.push(h("h4", {}, tr("短论证：沿墙走回 e", "The short argument: back to e along the wall")));
    if (state.d === null) out.push(h("p", { class: "wx-note" }, tr("选一面边界墙（上面的按钮或图上的粗线），起点 d 是贴着它的一个房间。", "Choose a boundary wall (a button above or a thick edge in the picture); the start d is a chamber touching it.")));
    else {
      const g0 = G.act(state.d, G.simple(state.j));
      out.push(h("p", {}, tr("起点 ", "Start "), m(`d = ${G.name(state.d)}`), tr("，", ", "), m(`γ = d·${alpha(real, state.j)} = ${label(g0)}`), tr("。", ".")));
      out.push(h("div", { class: "wx-row" },
        button(tr("下一步", "Next step"), () => { play.stop(); if (state.shown < state.steps.length) { state.shown++; render(); } }, { class: "wx-btn primary", disabled: state.shown >= state.steps.length || null }),
        button(tr("▶ 播放", "▶ Play"), startPlay, { disabled: state.shown >= state.steps.length || null }),
        button(tr("重来", "Restart"), () => { play.stop(); state.shown = 0; render(); }, { disabled: state.shown === 0 || null })));
      // Earlier steps in one line each; the latest step in full.
      const detailed = shown.length - (shown.at(-1)?.done ? 2 : 1);
      for (const [k, st] of shown.entries()) out.push(k < detailed ? stepLine(real, st, k) : stepText(real, st, k));
    }
    panel.replaceChildren(...out);

    const legend = h("p", { class: "widget-legend" }, tr("阴影：锥 C(w)。虚线：N(w) 的墙（分隔 w⁻¹C 与 C）。粗线：边界 ∂C(w)，蓝色是单根，橙色不是。斜线：同一个锥的其他代表 w′ 的房间 w′⁻¹C；点线：代表的房间从另一侧贴着边界墙的地方。",
      "Shaded: the cone C(w). Dashed: the walls of N(w) (separating w⁻¹C from C). Thick: the boundary ∂C(w), blue if simple, orange if not. Hatched: the chambers w′⁻¹C of the other representatives w′ of the cone; dotted: where a representative's chamber touches a boundary wall from the other side."));
    const top = h("div", { class: "widget-top" },
      segmented(GROUPS.map((id) => [id, group(id).spec.label]), state.gid, (id) => { if (id !== state.gid) { applyPreset(PRESETS.find((p) => p.gid === id)); render(); } }),
      h("div", { class: "wx-row wx-presets" }, h("span", { class: "wx-label" }, tr("例子：", "Examples:")),
        PRESETS.filter((p) => p.gid === state.gid).map((p) => button(p.label(), () => { applyPreset(p); render(); }, { class: `wx-btn small${state.preset === p.id ? " on" : ""}` }))));
    el.replaceChildren(top, h("div", { class: "widget-body" }, h("div", {}, fig, legend), panel), status,
      h("p", { class: "widget-note" }, tr("锥、边界、代表、折叠根和每一步的 J、I、u、c 都由代码精确计算；每一步检查 c ∈ C、ℓ(c) < ℓ(d)、u·αⱼ 是单根，任何一项不成立就停下。Ã₂ 只画长度 ≤ 13 的房间。",
        "The cone, its boundary, the representatives, the fold roots and J, I, u, c at every step are computed exactly; each step checks c ∈ C, ℓ(c) < ℓ(d) and that u·αⱼ is simple, and stops if one of them fails. For Ã₂ only chambers of length ≤ 13 are drawn.")));
  }

  render();
  return { destroy: () => play.stop() };
}

function stepLine(real, st, k) {
  const { G } = real;
  return h("div", { class: "wx-log ok brief" }, h("b", {}, tr(`第 ${k + 1} 步`, `Step ${k + 1}`)), tr("：", ": "),
    m(`d = ${G.name(st.d)}`), " → ", m(`c = ${G.name(st.c)}`), tr("，", ", "), m(`I = {${st.I.map((i) => G.names[i]).join(", ")}}`),
    tr("，", ", "), m(`ℓ ${G.length[st.d]} → ${G.length[st.c]}`), " ✓");
}

function stepText(real, st, k) {
  const { G } = real;
  const label = (v) => rootLabel(G, positive(v), real.spec.alpha);
  const set = (I) => `{${I.map((i) => G.names[i]).join(", ")}}`;
  if (st.done) return h("div", { class: "wx-log ok" }, tr("走到 e：", "Reached e: "), m(`γ = ${alpha(real, st.j)}`), tr(" 是单根。∎", " is simple. ∎"));
  const head = h("b", {}, tr(`第 ${k + 1} 步`, `Step ${k + 1}`), tr("：", ": "));
  if (st.reason === "infinite") return h("div", { class: "wx-log bad" }, head, m(`d = ${G.name(st.d)}`), tr("，", ", "), m(`J = ${set(st.J)}`), tr("，", ", "), m(`I = ${set(st.I)}`), [tr("：", ": "), m("W_I"), tr(" 是无限群，这一步做不下去。", " is infinite; the step cannot be made.")]);
  const parts = [head, m(`d = ${G.name(st.d)}`), tr("，", ", "), m(`J = ${set(st.J)}`), tr("，取右下降 ", ", right descent "), m(G.names[st.t]), tr("，", ", "), m(`I = ${set(st.I)}`),
    tr("（房间组 ", " (the room "), m("dW_I"), tr(`：${st.room.length} 个房间）`, `: ${st.room.length} chambers)`), tr("，", ", "), m(`u = w_Iw_J = ${G.name(st.u)}`), tr("，", ", "), m(`c = d·u⁻¹ = ${G.name(st.c)}`), tr("。", ".")];
  const checks = [
    [st.checks.inC, m("c ∈ C")],
    [st.checks.shorter, m(`ℓ(c) = ${G.length[st.c]} ${st.checks.shorter ? "<" : "≥"} ℓ(d) = ${G.length[st.d]}`)],
    [st.checks.simple, st.checks.simple ? m(`u·${alpha(real, st.j)} = ${alpha(real, st.jNext)}`) : [m("u·α_j"), tr(" 不是单根", " is not simple")]],
  ];
  parts.push(h("br"), ...checks.flatMap(([ok, t]) => [h("span", { class: ok ? "wx-good" : "wx-bad" }, ok ? "✓ " : "✗ "), t, "　"]));
  if (st.ok) parts.push(h("br"), tr("仍贴着同一面墙：", "Still on the same wall: "), m(`γ = c·${alpha(real, st.jNext)} = ${label(G.act(st.c, G.simple(st.jNext)))}`));
  else parts.push(h("br"), h("b", { class: "wx-bad" }, st.reason === "leaves" ? tr("c 跑出了 C：假设不成立时，这一步就会失败。", "c leaves C: without the hypothesis this is where the step fails.") : tr("这一步失败。", "The step fails.")));
  return h("div", { class: `wx-log ${st.ok ? "ok" : "bad"}` }, ...parts);
}
