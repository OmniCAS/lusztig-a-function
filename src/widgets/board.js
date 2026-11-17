// An SVG board for a group picture: chambers, walls, and an overlay layer for paths and marks.
// Colours come from CSS classes (and so from the page's CSS variables); nothing is hard-coded.

const NS = "http://www.w3.org/2000/svg";
let uid = 0;

export function svg(tag, attrs = {}, parent = null) {
  const el = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) if (v !== undefined && v !== null) el.setAttribute(k, v);
  if (parent) parent.appendChild(el);
  return el;
}
const fmt = (p) => `${p[0].toFixed(2)},${p[1].toFixed(2)}`;

/**
 * real: the result of buildGroup.  Options: onChamber(w), onHover(w | null), chamberLabels (bool),
 * wallLabel(key) → text for the labels of all walls (finite groups only).
 */
export function createBoard(real, opts = {}) {
  const id = ++uid;
  const { view, G } = real;
  const strip = view.kind === "strip";
  // Disk boards leave room left and right for the wall labels outside the rim.
  const W = strip ? 640 : 620, H = strip ? opts.stripHeight ?? 150 : 520;
  const pad = strip ? 20 : 50;
  // world → screen
  let k, cx, cy;
  if (strip) { k = (W - 2 * pad) / (view.x1 - view.x0); cx = (view.x0 + view.x1) / 2; cy = 0; }
  else { k = (H / 2 - pad) / view.r; [cx, cy] = view.c; }
  // The strip (Ã₁) is drawn near the top, leaving room below for a time axis.
  const S = strip ? (p) => [W / 2 + (p[0] - cx) * k, 40 - p[1] * k] : (p) => [W / 2 + (p[0] - cx) * k, H / 2 - (p[1] - cy) * k];

  const root = svg("svg", { viewBox: `0 0 ${W} ${H}`, class: `cx-board ${strip ? "strip" : "disk"}`, role: "img" });
  const defs = svg("defs", {}, root);
  const clip = svg("clipPath", { id: `clip-${id}` }, defs);
  if (strip) svg("rect", { x: 0, y: 0, width: W, height: H }, clip);
  else svg("circle", { cx: W / 2, cy: H / 2, r: view.r * k }, clip);
  const hatch = svg("pattern", { id: `hatch-${id}`, width: 7, height: 7, patternUnits: "userSpaceOnUse", patternTransform: "rotate(45)" }, defs);
  svg("line", { x1: 0, y1: 0, x2: 0, y2: 7, class: "hatch-line" }, hatch);
  const marker = svg("marker", { id: `arrow-${id}`, viewBox: "0 0 10 10", refX: 8, refY: 5, markerWidth: 6, markerHeight: 6, orient: "auto-start-reverse" }, defs);
  svg("path", { d: "M0,0 L10,5 L0,10 z", class: "arrow-head" }, marker);

  const world = svg("g", { "clip-path": `url(#clip-${id})` }, root);
  const gCh = svg("g", { class: "layer-chambers" }, world);
  const gUnder = svg("g", { class: "layer-under" }, world);
  const gWalls = svg("g", { class: "layer-walls" }, world);
  const gOver = svg("g", { class: "layer-over" }, world);
  if (!strip) svg("circle", { cx: W / 2, cy: H / 2, r: view.r * k, class: "rim" }, root);
  const gLabels = svg("g", { class: "layer-labels" }, root);
  const gTop = svg("g", { class: "layer-top" }, root);

  const chamberEls = new Map();
  for (const w of real.visible) {
    const P = real.poly(w).map(S);
    const el = svg("path", { d: `M${P.map(fmt).join("L")}Z`, class: "ch", "data-w": w }, gCh);
    chamberEls.set(w, el);
  }
  const wallEls = new Map();
  for (const [key, { root: b }] of real.walls) {
    const seg = real.wallSegment(b);
    if (!seg) continue;
    const [p, q] = seg.map(S);
    wallEls.set(key, svg("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: "wall", "data-key": key }, gWalls));
  }

  // Interaction: chambers are the click targets.
  root.addEventListener("click", (e) => {
    const t = e.target.closest?.(".ch");
    if (t && opts.onChamber) opts.onChamber(Number(t.dataset.w));
  });
  root.addEventListener("pointerover", (e) => {
    const t = e.target.closest?.(".ch");
    if (opts.onHover) opts.onHover(t ? Number(t.dataset.w) : null);
  });
  root.addEventListener("pointerleave", () => opts.onHover?.(null));

  const board = {
    el: root, real, G, S, k, W, H, id,
    hatchUrl: `url(#hatch-${id})`,
    arrowUrl: `url(#arrow-${id})`,
    chamber: (w) => chamberEls.get(w),
    wall: (key) => wallEls.get(key),
    isVisible: (w) => chamberEls.has(w),
    center: (w) => S(real.centerOf(w)),
    poly: (w) => real.poly(w).map(S),
    edge: (w, s) => real.edge(w, s).map(S),
    clear() {
      for (const g of [gUnder, gOver, gLabels, gTop]) g.replaceChildren();
      for (const el of chamberEls.values()) el.setAttribute("class", "ch");
      for (const el of wallEls.values()) el.setAttribute("class", "wall");
      if (opts.chamberLabels) board.labelChambers();
      if (opts.wallLabel) board.labelAllWalls(opts.wallLabel);
    },
    mark(w, cls) { chamberEls.get(w)?.classList.add(...cls.split(" ")); },
    markWall(key, cls) { wallEls.get(key)?.classList.add(...cls.split(" ")); },
    under: (tag, attrs) => svg(tag, attrs, gUnder),
    over: (tag, attrs) => svg(tag, attrs, gOver),
    top: (tag, attrs) => svg(tag, attrs, gTop),
    polygon(points, cls, layer = gUnder) { return svg("path", { d: `M${points.map(fmt).join("L")}Z`, class: cls }, layer); },
    polyline(points, cls, arrow = false, layer = gOver) {
      return svg("path", { d: `M${points.map(fmt).join("L")}`, class: cls, "marker-end": arrow ? `url(#arrow-${id})` : null }, layer);
    },
    segment(p, q, cls, layer = gOver) { return svg("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, layer); },
    dot(p, r, cls, layer = gOver) { return svg("circle", { cx: p[0], cy: p[1], r, class: cls }, layer); },
    text(p, str, cls = "lbl", anchor = "middle", layer = gLabels) {
      const t = svg("text", { x: p[0], y: p[1], "text-anchor": anchor, "dominant-baseline": "central", class: cls }, layer);
      t.textContent = str;
      return t;
    },
    /** A label at the upper end of a wall, just outside the window (or above it for the strip). */
    labelWall(key, str, cls = "wall-lbl") {
      const el = wallEls.get(key);
      if (!el) return null;
      const p = [Number(el.getAttribute("x1")), Number(el.getAttribute("y1"))];
      const q = [Number(el.getAttribute("x2")), Number(el.getAttribute("y2"))];
      let end = p[1] < q[1] - 0.5 ? p : q[1] < p[1] - 0.5 ? q : p[0] > q[0] ? p : q;
      if (strip) return board.text([end[0], 12], str, cls, "middle");
      const v = [end[0] - W / 2, end[1] - H / 2];
      const len = Math.hypot(...v) || 1;
      const at = [W / 2 + (v[0] / len) * (len + 18), H / 2 + (v[1] / len) * (len + 18)];
      const anchor = v[0] / len > 0.3 ? "start" : v[0] / len < -0.3 ? "end" : "middle";
      return board.text(at, str, cls, anchor);
    },
    labelAllWalls(textOf) { for (const key of wallEls.keys()) board.labelWall(key, textOf(key), "wall-lbl muted"); },
    labelChambers() { for (const w of chamberEls.keys()) board.text(board.center(w), G.name(w), "ch-lbl"); },
  };
  board.clear();
  return board;
}
