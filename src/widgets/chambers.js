// Interactive figure "chambers": walls and chambers — reduced words, length = walls crossed, N(w),
// descents, and the difference between multiplying on the right (a step) and on the left (a mirror).
//
// Block parameters (```widget chambers): group (A2 | B2 | G2 | A2t), w, view (w: draw wC and the
// walls N(w⁻¹); winv: draw w⁻¹C and the walls N(w)).

import { rootKey, positive, rootLabel } from "./coxeter.js";
import { buildGroup } from "./groups.js";
import { createBoard } from "./board.js";
import { h, m, segmented, button, byName, reducedMotion, timer } from "./dom.js";
import { tr } from "../i18n.js";

export const GROUPS = ["A2", "B2", "G2", "A2t"];
const DEFAULT_W = { A2: "st", B2: "st", G2: "sts", A2t: "s₁s₂s₃s₁" };
const built = new Map();
const group = (id) => { if (!built.has(id)) built.set(id, buildGroup(id, id === "A2t" ? { R: 8 } : {})); return built.get(id); };
const SUBDIGITS = "₀₁₂₃₄₅₆₇₈₉";
const sub = (n) => String(n).replace(/\d/g, (d) => SUBDIGITS[d]);
const rlabel = (real, v) => rootLabel(real.G, positive(v), real.spec.alpha);

/** The initial state of a block, or throws. */
export function initialState(config) {
  const gid = config.group ?? "A2";
  if (!GROUPS.includes(gid)) throw new Error(`chambers: unknown group ${gid}`);
  const { G } = group(gid);
  const w = byName(G, config.w ?? DEFAULT_W[gid]);
  if (w < 0) throw new Error(`chambers: no element ${config.w} in ${gid}`);
  const mode = config.view ?? "w";
  if (!["w", "winv"].includes(mode)) throw new Error(`chambers: unknown view ${mode}`);
  return { gid, w, mode, last: null };
}

/** The walls crossed, in order, by the gallery the figure draws (used by the tests). */
export function crossedWalls(state) {
  const real = group(state.gid);
  const { G } = real;
  const word = state.mode === "w" ? G.words[state.w] : [...G.words[state.w]].reverse();
  const out = [];
  let d = 0;
  for (const s of word) { out.push(rlabel(real, G.act(d, G.simple(s)))); d = G.right[d][s]; }
  return out;
}

export function mount(el, config = {}) {
  const state = initialState(config);
  const play = timer();

  function render() {
    const real = group(state.gid);
    const { G } = real;
    const fig = h("div", { class: "widget-fig" });
    const panel = h("div", { class: "widget-panel" });
    const status = h("p", { class: "widget-status", "aria-live": "polite" });
    const hint = () => tr("点房间选 w；按钮做乘法；“播放”逐格走一遍。", "Click a chamber to choose w; the buttons multiply; “Play” walks the gallery step by step.");
    const board = createBoard(real, {
      chamberLabels: real.spec.kind === "dihedral",
      wallLabel: real.spec.kind === "dihedral" ? (key) => rlabel(real, key.split(",").map(Number)) : null,
      onChamber: (x) => { play.stop(); state.last = null; state.w = state.mode === "w" ? x : G.inv[x]; draw(); },
      onHover: (x) => { status.textContent = x === null ? hint() : `${tr("指向", "Pointing at")} ${x === 0 ? "C" : `${G.name(x)}C`} · ℓ = ${G.length[x]}`; },
    });
    board.el.setAttribute("aria-label", tr(`${real.spec.label} 的房间图`, `Chambers of ${real.spec.label}`));
    fig.append(board.el);
    status.textContent = hint();

    /** The chamber that the current view shows: wC, or w⁻¹C. */
    const target = () => (state.mode === "w" ? state.w : G.inv[state.w]);

    function draw(upto = Infinity) {
      board.clear();
      const T = target();
      // Gallery e → T: along the reduced word of w (drawing wC), or along its reverse (drawing
      // w⁻¹C), so that in the second case the j-th wall crossed is β_{k+1−j} of N(w).
      const word = state.mode === "w" ? G.words[state.w] : [...G.words[state.w]].reverse();
      const chain = [0];
      for (const s of word) chain.push(G.right[chain.at(-1)][s]);
      const shown = Math.min(upto, word.length);
      board.mark(0, "home");
      if (board.isVisible(T)) board.mark(T, "sel");
      // Walls crossed, numbered in the order of crossing.
      const crossed = [];
      for (let j = 0; j < shown; j++) {
        const root = positive(G.act(chain[j], G.simple(word[j])));
        crossed.push(root);
        board.markWall(rootKey(root), "hi");
      }
      // Descents of the chamber T: its walls that face C (types coloured).
      if (shown === word.length) {
        for (let s = 0; s < G.n; s++) {
          const [p, q] = board.edge(T, s);
          if (G.rightDescents(T).includes(s)) board.segment(p, q, `desc-edge t${s}`);
          const c = board.center(T);
          const mid = [((p[0] + q[0]) / 2) * 0.72 + c[0] * 0.28, ((p[1] + q[1]) / 2) * 0.72 + c[1] * 0.28];
          if (real.spec.kind !== "dihedral") board.text(mid, G.names[s], `tlbl t${s}`, "middle");
        }
      }
      const pts = chain.slice(0, shown + 1).map((w) => board.center(w));
      if (pts.length > 1) board.polyline(pts, "gallery", true);
      for (let j = 0; j < shown; j++) {
        const [p, q] = board.edge(chain[j], word[j]);
        const at = [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2];
        const mid = [(at[0] * 2 + pts[j][0] + pts[j + 1][0]) / 4, (at[1] * 2 + pts[j][1] + pts[j + 1][1]) / 4];
        board.dot(mid, 8, "num-bg");
        board.text(mid, String(state.mode === "w" ? j + 1 : word.length - j), "num", "middle");
      }
      if (real.spec.kind !== "dihedral") {
        board.text(board.center(0), "C", "lbl strong");
        if (T !== 0 && board.isVisible(T)) board.text(board.center(T), state.mode === "w" ? "wC" : "w⁻¹C", "lbl strong");
        crossed.forEach((r) => board.labelWall(rootKey(r), rlabel(real, r), "wall-lbl hi"));
      }
      // The last multiplication: a step across a wall, or a mirror in a wall of C.
      if (state.last) {
        const { from, to, kind, s } = state.last;
        if (kind === "mirror") board.markWall(rootKey(G.simple(s)), "mirror");
        board.polyline([board.center(from), board.center(to)], "move", true);
      }
      panel.replaceChildren(...info(crossed));
    }

    function info(crossed) {
      const w = state.w, T = target();
      const out = [];
      out.push(h("h4", {}, m(`w = ${G.name(w)}`), "　", m(`ℓ(w) = ${G.length[w]}`)));
      if (state.mode === "w") {
        out.push(h("p", {}, tr("从 C 到 wC 依次穿过的墙（编号与图上一致）：", "The walls crossed from C to wC, in order (numbered as in the picture):")));
        out.push(h("ol", {}, crossed.map((r) => item(r))));
        out.push(h("p", {}, tr("它们的正根合起来是 ", "Their positive roots form "), m("N(w⁻¹)"), tr("，个数就是长度。", "; their number is the length.")));
      } else {
        out.push(h("p", {}, tr("图上画的是房间 ", "The picture shows the chamber "), m(`w⁻¹C = ${G.name(T)}C`), tr("。分隔 C 与它的墙恰是 ", ". The walls separating it from C are exactly "), m("N(w) = {β > 0 : wβ < 0}"), tr("：", ":")));
        out.push(h("ul", {}, G.inversionSet(w).map((r, j) => item(r, `β${sub(j + 1)} = `))));
        out.push(h("p", { class: "wx-note" }, tr("编号按 ", "Numbered by "), m("β_j = s_k⋯s_{j+1}α_{sⱼ}"), tr("（", " ("), m(`w = ${G.name(w)} = s_1⋯s_k`),
          tr("）。沿 ", "). Walking from C to w⁻¹C along the reduced word "), m("w⁻¹ = s_k⋯s_1"), tr(" 从 C 走到 w⁻¹C，先穿过 ", " of w⁻¹, one crosses "), m("β_k"),
          tr("，最后穿过 ", " first and "), m("β_1"), tr("；图上的编号就是 j。", " last; the numbers in the picture are j.")));
      }
      const dr = G.rightDescents(w).map((s) => G.names[s]), dl = G.leftDescents(w).map((s) => G.names[s]);
      out.push(h("p", {}, m(`D_R(w) = {${dr.join(", ")}}`), tr("，", ", "), m(`D_L(w) = {${dl.join(", ")}}`), tr("。", ". "),
        state.mode === "w"
          ? tr("加粗的是 wC 的墙中朝向 C 的那几面：它们的类型正是右下降。", "The thick edges are the walls of wC facing C: their types are the right descents.")
          : tr("加粗的是 w⁻¹C 的墙中朝向 C 的那几面：它们的类型是 w⁻¹ 的右下降，也就是 w 的左下降。", "The thick edges are the walls of w⁻¹C facing C: their types are the right descents of w⁻¹, i.e. the left descents of w.")));
      if (state.last) {
        const { kind, s } = state.last;
        const moved = kind === "step"
          ? tr(`上一步在图上是跨过一面 ${G.names[s]} 型墙，走到相邻的房间。`, `The last move crossed a wall of type ${G.names[s]} into the neighbouring chamber.`)
          : tr(`上一步在图上是整个房间关于 C 的 ${G.names[s]} 型墙照镜子。`, `The last move reflected the chamber in the wall of C of type ${G.names[s]}.`);
        out.push(h("p", { class: "wx-note" }, moved, " ", state.mode === "w"
          ? tr("在 wC 的画法里，右乘是走一步，左乘是照镜子。", "Drawing wC, multiplying on the right is a step and on the left a mirror.")
          : tr("在 w⁻¹C 的画法里正好反过来：左乘是走一步，右乘是照镜子。所以折叠路径（沿 a 左乘）把状态 w 画成 w⁻¹C。", "Drawing w⁻¹C it is the other way round: on the left a step, on the right a mirror. That is why fold paths (multiplying on the left) draw a state w as w⁻¹C.")));
      }
      return out;
    }

    function item(r, prefix = "") {
      const key = rootKey(positive(r));
      const li = h("li", { class: "wx-hl", tabindex: "0" }, m(`${prefix}${rlabel(real, r)}`));
      const on = () => board.markWall(key, "mirror"), off = () => board.wall(key)?.classList.remove("mirror");
      li.addEventListener("pointerenter", on); li.addEventListener("pointerleave", off);
      li.addEventListener("focus", on); li.addEventListener("blur", off);
      return li;
    }

    function multiply(side, s) {
      play.stop();
      const w = state.w;
      const x = side === "right" ? G.right[w][s] : G.left[w][s];
      if (x === undefined) return;
      const before = target();
      state.w = x;
      const after = target();
      if (!board.isVisible(after)) { state.w = w; return; }
      // In the wC picture right = step, left = mirror; in the w⁻¹C picture the other way round.
      state.last = { from: before, to: after, kind: (side === "right") === (state.mode === "w") ? "step" : "mirror", s };
      draw();
    }

    function startPlay() {
      play.stop();
      state.last = null;
      const n = G.length[target()];
      if (reducedMotion()) { draw(); return; }
      let k = 0;
      const tick = () => { draw(k); k++; if (k <= n) play.later(el, 550, tick); };
      tick();
    }

    const gens = [...Array(G.n).keys()];
    const controls = h("div", { class: "wx-row" },
      h("span", { class: "wx-label" }, tr("右乘", "Right ×")), gens.map((s) => button(m(G.names[s]), () => multiply("right", s), { title: `w ↦ w·${G.names[s]}` })),
      h("span", { class: "wx-label" }, tr("　左乘", "　Left ×")), gens.map((s) => button(m(G.names[s]), () => multiply("left", s), { title: `w ↦ ${G.names[s]}·w` })),
      h("span", {}, "　"), button(tr("▶ 播放", "▶ Play"), startPlay), button(tr("回到 e", "Reset to e"), () => { play.stop(); state.w = 0; state.last = null; draw(); }));

    const top = h("div", { class: "widget-top" },
      segmented(GROUPS.map((id) => [id, group(id).spec.label]), state.gid, (id) => { if (id !== state.gid) { play.stop(); state.gid = id; state.w = byName(group(id).G, DEFAULT_W[id]); state.last = null; render(); } }),
      segmented([["w", [tr("画 wC：", "draw wC: "), m("N(w⁻¹)")]], ["winv", [tr("画 w⁻¹C：", "draw w⁻¹C: "), m("N(w)")]]], state.mode, (k) => { if (k !== state.mode) { play.stop(); state.mode = k; state.last = null; render(); } }));
    el.replaceChildren(top, h("div", { class: "widget-body" }, fig, panel), h("div", { class: "widget-controls" }, controls), status,
      h("p", { class: "widget-note" }, tr("群元素、约化字（取字典序最小的）、长度、根、反演集和下降集都由代码精确计算；图是同一批元素的欧氏实现。Ã₂ 只画长度 ≤ 8 的房间。",
        "Elements, reduced words (the lexicographically smallest), lengths, roots, inversion sets and descents are computed exactly; the picture is a Euclidean realization of the same elements. For Ã₂ only chambers of length ≤ 8 are drawn.")));
    draw();
  }

  render();
  return { destroy: () => play.stop() };
}
