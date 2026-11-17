// The groups of the prototypes and their pictures.
//
// Chambers live in V*; a root β is the linear function f ↦ ⟨f, β⟩ on V*.  We draw a 2-dimensional
// picture in which every simple root α_j is an affine function f_j(x) = g_j·x + c_j and every
// generator s_j acts as the Euclidean reflection in {f_j = 0}:
//   - finite rank 2 (A₂, B₂, G₂): V* itself, with the cosine form; C is a sector of angle π/m;
//   - Ã₂: the slice ⟨f, δ⟩ = 1 of the Tits cone, i.e. the alcove picture;
//   - Ã₁: the slice ⟨f, δ⟩ = 1, a line divided into unit intervals.
// A root β = Σ b_j α_j is the function f_β = Σ b_j λ_j f_j (λ_j rescales the integer Cartan roots to
// the site's normalization; λ_j = 1 for A₂, Ã₁, Ã₂).  Equivariance f_{wβ}(w x) = f_β(x) is checked
// in the tests, so the picture and the exact computation describe the same chambers and walls.

import { makeGroup, rootKey, positive, cosineCoefficients } from "./coxeter.js";

export const CATALOG = {
  A2: { id: "A2", label: "A₂", cartan: [[2, -1], [-1, 2]], names: ["s", "t"], alpha: ["αₛ", "αₜ"], kind: "dihedral", m: 3 },
  B2: { id: "B2", label: "B₂", cartan: [[2, -2], [-1, 2]], names: ["s", "t"], alpha: ["αₛ", "αₜ"], kind: "dihedral", m: 4 },
  G2: { id: "G2", label: "G₂", cartan: [[2, -3], [-1, 2]], names: ["s", "t"], alpha: ["αₛ", "αₜ"], kind: "dihedral", m: 6 },
  A1t: { id: "A1t", label: "Ã₁", cartan: [[2, -2], [-2, 2]], names: ["s", "t"], alpha: ["αₛ", "αₜ"], kind: "line", R: 7 },
  A2t: { id: "A2t", label: "Ã₂", cartan: [[2, -1, -1], [-1, 2, -1], [-1, -1, 2]], names: ["s₁", "s₂", "s₃"], alpha: ["α₁", "α₂", "α₃"], kind: "alcove", R: 12 },
};

const deg = (a) => (a * Math.PI) / 180;
const dir = (a) => [Math.cos(deg(a)), Math.sin(deg(a))];

/** Affine maps of the plane as [a, b, c, d, e, f]: (x, y) ↦ (a x + b y + e, c x + d y + f). */
const ID = [1, 0, 0, 1, 0, 0];
const compose = (P, Q) => [ // P ∘ Q
  P[0] * Q[0] + P[1] * Q[2], P[0] * Q[1] + P[1] * Q[3],
  P[2] * Q[0] + P[3] * Q[2], P[2] * Q[1] + P[3] * Q[3],
  P[0] * Q[4] + P[1] * Q[5] + P[4], P[2] * Q[4] + P[3] * Q[5] + P[5],
];
const apply = (M, [x, y]) => [M[0] * x + M[1] * y + M[4], M[2] * x + M[3] * y + M[5]];
/** Reflection in {g·x + c = 0}. */
function reflection([gx, gy], c) {
  const n2 = gx * gx + gy * gy;
  return [1 - (2 * gx * gx) / n2, (-2 * gx * gy) / n2, (-2 * gx * gy) / n2, 1 - (2 * gy * gy) / n2, (-2 * c * gx) / n2, (-2 * c * gy) / n2];
}

function segDist(p, a, b) {
  const [dx, dy] = [b[0] - a[0], b[1] - a[1]];
  const t = Math.max(0, Math.min(1, ((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / (dx * dx + dy * dy || 1)));
  return Math.hypot(a[0] + t * dx - p[0], a[1] + t * dy - p[1]);
}

/** Build the group (exact) and its picture (floating point) for a catalog entry. */
export function buildGroup(id, { R: radius } = {}) {
  const spec = CATALOG[id];
  const R = radius ?? spec.R ?? 99;
  const G = makeGroup({ cartan: spec.cartan, names: spec.names, maxLength: spec.kind === "dihedral" ? 20 : R + 1 });
  cosineCoefficients(G, G.simple(0)); // sets G.lambda
  const n = G.n;

  // Simple roots as affine functions f_j(x) = g_j·x + c_j, the base chamber and its typed edges.
  let g, c, base, edges, center, view;
  if (spec.kind === "dihedral") {
    const m = spec.m;
    g = [dir(90 / m), dir(180 - 90 / m)];
    c = [0, 0];
    const a0 = 90 - 90 / m, a1 = 90 + 90 / m;
    const arc = [];
    for (let k = 0; k <= 12; k++) arc.push(dir(a0 + ((a1 - a0) * k) / 12));
    base = [[0, 0], ...arc];
    edges = [[[0, 0], dir(a1)], [[0, 0], dir(a0)]]; // type s: the ray on H_{α_s}; type t: on H_{α_t}
    center = (pts) => { const p = pts[7]; return [p[0] * 0.62, p[1] * 0.62]; }; // 0.62 along the bisector
    view = { kind: "disk", c: [0, 0], r: 1 };
  } else if (spec.kind === "alcove") {
    const s2 = Math.SQRT2, s6 = Math.sqrt(6);
    const a1 = [s6 / 2, -s2 / 2], a2 = [-s6 / 2, -s2 / 2]; // θ = a1 + a2 = (0, −√2)
    g = [[0, s2], a1, a2]; // f_1 = 1 − ⟨x, θ⟩ (the affine wall), f_2 = ⟨x, α⟩, f_3 = ⟨x, α'⟩
    c = [1, 0, 0];
    const P0 = [0, 0], P1 = [1 / s6, -1 / s2], P2 = [-1 / s6, -1 / s2];
    base = [P0, P1, P2];
    edges = [[P1, P2], [P0, P2], [P0, P1]]; // edge of type j is the side on {f_j = 0}
    center = (pts) => [(pts[0][0] + pts[1][0] + pts[2][0]) / 3, (pts[0][1] + pts[1][1] + pts[2][1]) / 3];
    view = { kind: "disk", c: center(base), r: 0 };
  } else {
    g = [[1, 0], [-1, 0]];
    c = [0, 1];
    const hgt = 0.32;
    base = [[0, -hgt], [1, -hgt], [1, hgt], [0, hgt]];
    edges = [[[0, -hgt], [0, hgt]], [[1, -hgt], [1, hgt]]];
    center = (pts) => [(pts[0][0] + pts[1][0]) / 2, 0];
    view = { kind: "strip", c: [0.5, 0], r: 0, h: hgt };
  }
  const gens = g.map((gj, j) => reflection(gj, c[j]));

  // The affine map of every element, along its reduced word (w = parent·s).
  const maps = new Array(G.size);
  maps[0] = ID;
  for (let w = 1; w < G.size; w++) {
    const word = G.words[w];
    const s = word[word.length - 1];
    maps[w] = compose(maps[G.right[w][s]], gens[s]);
  }
  const poly = (w) => base.map((p) => apply(maps[w], p));
  const edge = (w, s) => edges[s].map((p) => apply(maps[w], p));
  const centerOf = (w) => center(poly(w));
  /** f_β = G·x + C for a root vector b. */
  const rootFn = (b) => {
    let gx = 0, gy = 0, cc = 0;
    b.forEach((x, j) => { const k = x * G.lambda[j]; gx += k * g[j][0]; gy += k * g[j][1]; cc += k * c[j]; });
    return { g: [gx, gy], c: cc };
  };
  const evalRoot = (b, p) => { const f = rootFn(b); return f.g[0] * p[0] + f.g[1] * p[1] + f.c; };

  // Which chambers are drawn, and the window.
  let visible;
  if (spec.kind === "dihedral") visible = [...Array(G.size).keys()];
  else if (spec.kind === "alcove") {
    // The disk around the base alcove that is covered by alcoves of length ≤ R: its radius is the
    // distance to the nearest alcove of length R + 1.
    let rho = Infinity;
    for (let w = 0; w < G.size; w++) {
      if (G.length[w] !== R + 1) continue;
      const P = poly(w);
      for (let k = 0; k < 3; k++) rho = Math.min(rho, segDist(view.c, P[k], P[(k + 1) % 3]));
    }
    view.r = rho * 0.995;
    visible = [...Array(G.size).keys()].filter((w) => G.length[w] <= R && poly(w).some((p, k, P) => segDist(view.c, p, P[(k + 1) % 3]) < view.r));
  } else {
    visible = [...Array(G.size).keys()].filter((w) => G.length[w] <= R);
    const xs = visible.flatMap((w) => poly(w).map((p) => p[0]));
    view.x0 = Math.min(...xs); view.x1 = Math.max(...xs);
  }
  const visibleSet = new Set(visible);

  // Walls between visible chambers, keyed by their positive root.
  const walls = new Map();
  for (const w of visible)
    for (let s = 0; s < n; s++) {
      const b = positive(G.act(w, G.simple(s)));
      const key = rootKey(b);
      if (!walls.has(key)) walls.set(key, { key, root: b });
    }

  /** The part of the wall H_β inside the window. */
  function wallSegment(b) {
    const { g: [gx, gy], c: cc } = rootFn(b);
    if (view.kind === "strip") { const x = -cc / gx; return [[x, -view.h * 1.5], [x, view.h * 1.5]]; }
    const n2 = gx * gx + gy * gy;
    const p0 = [(-cc * gx) / n2, (-cc * gy) / n2];
    const d = [-gy / Math.sqrt(n2), gx / Math.sqrt(n2)];
    const q = [p0[0] - view.c[0], p0[1] - view.c[1]];
    const B = q[0] * d[0] + q[1] * d[1];
    const disc = B * B - (q[0] * q[0] + q[1] * q[1]) + view.r * view.r;
    if (disc <= 0) return null;
    const t1 = -B - Math.sqrt(disc), t2 = -B + Math.sqrt(disc);
    return [[p0[0] + t1 * d[0], p0[1] + t1 * d[1]], [p0[0] + t2 * d[0], p0[1] + t2 * d[1]]];
  }

  return { id, spec, G, maps, poly, edge, centerOf, rootFn, evalRoot, visible, visibleSet, walls, wallSegment, view, gens, g, c };
}
