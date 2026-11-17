// A small exact engine for Coxeter groups of small rank, given by an integer (generalized)
// Cartan matrix A: s_i(α_j) = α_j − A[i][j]·α_i.  m_ij is read off from A[i][j]·A[j][i]
// (0, 1, 2, 3, ≥4 ↦ 2, 3, 4, 6, ∞).  Roots are integer vectors in the basis of simple roots, so
// lengths, descents, inversion sets, cones and paths are computed exactly.
//
// Elements are enumerated by breadth-first search up to a length bound; each element carries the
// lexicographically smallest reduced word.  Conventions follow the site:
//   N(w) = {β > 0 : wβ < 0},   C(w) = {c : ℓ(wc) = ℓ(w) + ℓ(c)} = {c : N(w) ∩ N(c⁻¹) = ∅},
//   ∂C = {dα_s : d ∈ C, ds ∉ C},  fold paths multiply on the left, the deletion expansion on the right.

const isZero = (v) => v.every((x) => x === 0);
export const isPositive = (v) => !isZero(v) && v.every((x) => x >= 0);
export const isNegative = (v) => !isZero(v) && v.every((x) => x <= 0);
export const neg = (v) => v.map((x) => -x);
export const positive = (v) => (isNegative(v) ? neg(v) : v);
export const rootKey = (v) => v.join(",");
export const isSimpleRoot = (v) => isPositive(v) && v.reduce((a, b) => a + b, 0) === 1;

function matMul(A, B) {
  const n = A.length;
  const C = Array.from({ length: n }, () => new Array(n).fill(0));
  for (let i = 0; i < n; i++)
    for (let k = 0; k < n; k++) {
      const a = A[i][k];
      if (a) for (let j = 0; j < n; j++) C[i][j] += a * B[k][j];
    }
  return C;
}
const matVec = (M, v) => M.map((row) => row.reduce((s, x, j) => s + x * v[j], 0));
const keyOf = (M) => M.map((row) => row.join(",")).join(";");

export function coxeterM(cartan) {
  const prod = (i, j) => cartan[i][j] * cartan[j][i];
  return cartan.map((row, i) => row.map((_, j) => (i === j ? 1 : [2, 3, 4, 6][prod(i, j)] ?? Infinity)));
}

/** Enumerate the ball {w : ℓ(w) ≤ maxLength} (or the whole group if it is smaller). */
export function makeGroup({ cartan, names, maxLength = 12 }) {
  const n = cartan.length;
  const gens = Array.from({ length: n }, (_, i) =>
    Array.from({ length: n }, (_, r) => Array.from({ length: n }, (_, c) => (r === c ? 1 : 0) - (r === i ? cartan[i][c] : 0))),
  );
  const mats = [Array.from({ length: n }, (_, r) => Array.from({ length: n }, (_, c) => (r === c ? 1 : 0)))];
  const words = [[]];
  const index = new Map([[keyOf(mats[0]), 0]]);
  const right = [new Array(n).fill(undefined)];
  let frontier = [0];
  for (let len = 0; len < maxLength && frontier.length; len++) {
    const next = [];
    for (const w of frontier)
      for (let i = 0; i < n; i++) {
        if (!isPositive(mats[w].map((row) => row[i]))) continue; // w(α_i) < 0: ws_i < w
        const M = matMul(mats[w], gens[i]);
        const k = keyOf(M);
        let x = index.get(k);
        if (x === undefined) {
          x = mats.length;
          index.set(k, x);
          mats.push(M);
          words.push([...words[w], i]);
          right.push(new Array(n).fill(undefined));
          next.push(x);
        }
        right[w][i] = x;
        right[x][i] = w;
      }
    frontier = next;
  }
  const size = mats.length;
  const length = words.map((w) => w.length);
  const find = (M) => index.get(keyOf(M));
  const fromWord = (word) => {
    let M = mats[0];
    for (const i of word) M = matMul(M, gens[i]);
    return find(M);
  };
  const inv = words.map((w) => fromWord([...w].reverse()));
  const left = words.map((_, w) => Array.from({ length: n }, (_, i) => {
    const r = right[inv[w]][i];
    return r === undefined ? undefined : inv[r];
  }));
  const act = (w, v) => matVec(mats[w], v);
  const simple = (i) => Array.from({ length: n }, (_, j) => (j === i ? 1 : 0));
  const rightDescents = (w) => [...Array(n).keys()].filter((i) => isNegative(act(w, simple(i))));
  const leftDescents = (w) => rightDescents(inv[w]);
  /** N(w) = {β_1, …, β_k}, β_j = s_k⋯s_{j+1} α_{s_j} for the reduced word s_1⋯s_k of w. */
  const inversionSet = (w) => words[w].map((sj, j) => {
    let r = simple(sj);
    for (let k = j + 1; k < words[w].length; k++) r = matVec(gens[words[w][k]], r);
    return r;
  });
  const invKeys = new Map();
  const inversionKeys = (w) => {
    if (!invKeys.has(w)) invKeys.set(w, new Set(inversionSet(w).map(rootKey)));
    return invKeys.get(w);
  };
  const name = (w) => words[w].map((i) => names[i]).join("") || "e";
  const mul = (x, y) => fromWord([...words[x], ...words[y]]);
  /** +1 if the chamber zC lies on the same side of H_β as C, −1 otherwise (β a root). */
  const side = (z, beta) => (isPositive(act(inv[z], positive(beta))) ? 1 : -1);
  return {
    n, names, cartan, size, mats, words, length, right, left, inv, index, gens, maxLength,
    m: coxeterM(cartan),
    act, simple, find, fromWord, mul, rightDescents, leftDescents, inversionSet, inversionKeys, name, side,
  };
}

/** Membership in a cone given by a set of positive roots R: c ∈ C iff c⁻¹β > 0 for all β ∈ R. */
export const inCone = (G, roots, c) => roots.every((b) => isPositive(G.act(G.inv[c], b)));

/** The cone C(w) inside the ball: members, facets (d, s) with d ∈ C, ds ∉ C, and ∂C. */
export function coneData(G, w, maxLen = G.maxLength - 1) {
  const N = G.inversionSet(w);
  const Nkeys = [...G.inversionKeys(w)];
  const set = new Set();
  for (let c = 0; c < G.size; c++) {
    const inv = G.inversionKeys(G.inv[c]); // N(c⁻¹)
    if (!Nkeys.some((k) => inv.has(k))) set.add(c);
  }
  const facets = [];
  const boundary = new Map();
  for (const d of set) {
    if (G.length[d] > maxLen) continue; // its neighbours may lie outside the ball
    for (let s = 0; s < G.n; s++) {
      const ds = G.right[d][s];
      if (ds === undefined || set.has(ds)) continue;
      const gamma = G.act(d, G.simple(s)); // positive, since C is closed under prefixes
      const key = rootKey(gamma);
      facets.push({ d, s, key });
      boundary.set(key, gamma);
    }
  }
  const boundaryKeys = [...boundary.keys()].sort();
  return { w, N, set, members: [...set], facets, boundary: boundaryKeys.map((k) => boundary.get(k)), boundaryKeys, typeKey: boundaryKeys.join("|") };
}
export const cone = coneData; // the name used by the first experiments

/** Elements of the parabolic subgroup W_I, or null if it does not fit in the ball. */
export function parabolic(G, I) {
  const seen = new Set([0]);
  const queue = [0];
  while (queue.length) {
    const w = queue.shift();
    for (const i of I) {
      const x = G.right[w][i];
      if (x === undefined) return null;
      if (!seen.has(x)) { seen.add(x); queue.push(x); }
    }
  }
  return [...seen];
}

/** Longest element of W_I, if W_I is finite and inside the ball; else undefined. */
export function longest(G, I) {
  let w = 0;
  for (;;) {
    const up = I.find((i) => isPositive(G.act(w, G.simple(i)))); // a right ascent in I
    if (up === undefined) return w; // every i ∈ I is a right descent: w = w_I
    if (G.right[w][up] === undefined) return undefined; // W_I infinite, or larger than the ball
    w = G.right[w][up];
  }
}

export const weightOf = (word, L) => word.reduce((s, i) => s + L[i], 0);

/** N_L(W) = max{L(w_I) : W_I finite}. */
export function nlw(G, L) {
  let best = 0, at = [];
  for (let mask = 1; mask < 1 << G.n; mask++) {
    const I = [...Array(G.n).keys()].filter((i) => mask & (1 << i));
    const wI = longest(G, I);
    if (wI === undefined) continue;
    const x = weightOf(G.words[wI], L);
    if (x > best) { best = x; at = I; }
  }
  return { value: best, I: at };
}

/** Generators conjugate in W (joined by a path of odd labels) must carry equal weights. */
export function conjugacyClasses(G) {
  const cls = [...Array(G.n).keys()];
  const findc = (i) => (cls[i] === i ? i : (cls[i] = findc(cls[i])));
  for (let i = 0; i < G.n; i++)
    for (let j = 0; j < G.n; j++) if (i !== j && G.m[i][j] % 2 === 1) cls[findc(i)] = findc(j);
  const ids = [...new Set([...Array(G.n).keys()].map(findc))];
  return [...Array(G.n).keys()].map((i) => ids.indexOf(findc(i)));
}

// ---------------------------------------------------------------- the short argument

/**
 * One step of the short argument (sharp-bound guide, "短论证"): d ∈ C with γ = dα_j ∈ ∂C.
 * J = {i : dα_i ∈ ∂C}, t a right descent of d, I = J ∪ {t}, u = w_I w_J, c = d·u⁻¹.
 * Under the hypothesis, W_I is finite, c ∈ C, ℓ(c) < ℓ(d) and uα_j = α_{j'} is simple.
 */
export function walkStep(G, cone, d, j) {
  const gamma = G.act(d, G.simple(j));
  if (G.length[d] === 0) return { done: true, ok: true, d, j, gamma };
  const bd = new Set(cone.boundaryKeys);
  const J = [...Array(G.n).keys()].filter((i) => bd.has(rootKey(G.act(d, G.simple(i)))));
  const t = G.rightDescents(d)[0];
  const I = [...new Set([...J, t])].sort((a, b) => a - b);
  const base = { done: false, d, j, gamma, J, t, I };
  const wI = longest(G, I);
  if (wI === undefined) return { ...base, ok: false, reason: "infinite" };
  const wJ = longest(G, J);
  const u = G.fromWord([...G.words[wI], ...G.words[wJ]]);
  const c = G.fromWord([...G.words[d], ...[...G.words[u]].reverse()]);
  const roomElems = parabolic(G, I) ?? [];
  const room = roomElems.map((v) => G.fromWord([...G.words[d], ...G.words[v]])).filter((x) => x !== undefined);
  const ua = G.act(u, G.simple(j));
  const jNext = isSimpleRoot(ua) ? ua.indexOf(1) : -1;
  const inC = c !== undefined && cone.set.has(c);
  const shorter = c !== undefined && G.length[c] < G.length[d];
  const step = { ...base, wI, wJ, u, c, room, jNext, checks: { inC, shorter, simple: jNext >= 0 } };
  if (!inC) return { ...step, ok: false, reason: "leaves" };
  if (!shorter) return { ...step, ok: false, reason: "longer" };
  if (jNext < 0) return { ...step, ok: false, reason: "notsimple" };
  return { ...step, ok: true };
}

export function walk(G, cone, d, j, limit = 64) {
  const steps = [];
  for (let k = 0; k < limit; k++) {
    const st = walkStep(G, cone, d, j);
    steps.push(st);
    if (st.done || !st.ok) return steps;
    d = st.c; j = st.jNext;
  }
  return steps;
}

/** Does every boundary root η of the cone have a representative w' (C(w') = C) with w'η = −α_t? */
export function hypothesis(G, cone, reps) {
  return cone.boundary.map((eta) => {
    for (const w of reps) {
      const x = G.act(w, eta);
      if (isNegative(x) && isSimpleRoot(neg(x))) {
        const t = neg(x).indexOf(1);
        return { eta, ok: true, w, t };
      }
    }
    return { eta, ok: false };
  });
}

// ---------------------------------------------------------------- fold paths and deletions

/** A step from state w with letter s: left (fold paths, Tang) or right (deletion expansion, Chen–Hu). */
export function stepInfo(G, sideName, w, s) {
  const cross = sideName === "left" ? G.left[w][s] : G.right[w][s];
  const canFold = sideName === "left" ? G.leftDescents(w).includes(s) : G.rightDescents(w).includes(s);
  return { cross, canFold };
}

/** All paths: letters are applied in the given order; folding keeps the state and multiplies by ξ_s. */
export function allPaths(G, sideName, letters, start) {
  const out = [];
  const rec = (k, w, choices, states, folds) => {
    if (k === letters.length) { out.push({ choices, states, end: w, folds }); return; }
    const s = letters[k];
    const { cross, canFold } = stepInfo(G, sideName, w, s);
    if (cross !== undefined) rec(k + 1, cross, [...choices, false], [...states, cross], folds);
    if (canFold) rec(k + 1, w, [...choices, true], [...states, w], [...folds, s]);
  };
  rec(0, start, [], [start], []);
  return out;
}

/** One ξ per distinct weight: ξ_s = v^{L(s)} − v^{−L(s)} depends only on L(s). Variable index per generator. */
export function weightVars(L) {
  const values = [...new Set(L)];
  return L.map((x) => values.indexOf(x));
}

/** Group paths by end state: f = Σ ξ-monomials; `classes[s]` is the ξ variable of the generator s. */
export function expansion(paths, classes, L) {
  const byEnd = new Map();
  for (const p of paths) {
    const exps = new Array(Math.max(...classes) + 1).fill(0);
    for (const s of p.folds) exps[classes[s]]++;
    const key = exps.join(",");
    if (!byEnd.has(p.end)) byEnd.set(p.end, new Map());
    const poly = byEnd.get(p.end);
    poly.set(key, (poly.get(key) ?? 0) + 1);
    p.weight = weightOf(p.folds, L);
  }
  return byEnd;
}

/** A reduced word for w that is lexicographically largest (to check independence of the word). */
export function maxWord(G, w) {
  const word = [];
  let x = w;
  while (G.length[x] > 0) {
    const s = Math.max(...G.leftDescents(x));
    word.push(s);
    x = G.left[x][s];
  }
  return word;
}

// ---------------------------------------------------------------- labels

/** Coefficients of a root in the site's normalization B(α_s, α_t) = −cos(π/m) (simple roots of length 1). */
export function cosineCoefficients(G, v) {
  const n = G.n;
  const B = G.m.map((row) => row.map((m) => (m === 1 ? 1 : m === Infinity ? -1 : -Math.cos(Math.PI / m))));
  if (!G.lambda) {
    const lambda = new Array(n).fill(0);
    lambda[0] = 1;
    const queue = [0];
    while (queue.length) {
      const i = queue.shift();
      for (let j = 0; j < n; j++)
        if (j !== i && G.cartan[i][j] !== 0 && lambda[j] === 0) {
          lambda[j] = (G.cartan[i][j] * lambda[i]) / (2 * B[i][j]);
          queue.push(j);
        }
    }
    G.lambda = lambda.map((x) => x || 1);
  }
  const u = v.map((x, j) => x * G.lambda[j]);
  let norm2 = 0;
  for (let j = 0; j < n; j++) for (let k = 0; k < n; k++) norm2 += u[j] * u[k] * B[j][k];
  return u.map((x) => x / Math.sqrt(norm2));
}

function fmtCoef(c) {
  for (const [d, s] of [[1, ""], [2, "√2"], [3, "√3"]]) {
    const k = c / Math.sqrt(d);
    if (Math.abs(k - Math.round(k)) < 1e-9 && Math.round(k) !== 0) return Math.round(k) === 1 ? s : `${Math.round(k)}${s}`;
  }
  return c.toFixed(3);
}

/** "α₁+α₂", "αₛ+√2αₜ", … for a positive root (negative roots get a leading minus). */
export function rootLabel(G, v, alpha) {
  const sign = isNegative(v) ? "−" : "";
  const c = cosineCoefficients(G, positive(v));
  const terms = c.map((x, j) => (Math.abs(x) < 1e-9 ? "" : `${fmtCoef(x)}${alpha[j]}`)).filter(Boolean);
  return sign + (terms.length > 1 && sign ? `(${terms.join("+")})` : terms.join("+"));
}

// ---------------------------------------------------------------- Chen–Hu's unfolded view

/** x_n, σ_n, e_n, H_n for the deletions chosen so far (Chen–Hu v10 §2.3). */
export function unfoldData(G, letters, x, choices) {
  const straight = [x];
  for (const s of letters) straight.push(G.right[straight.at(-1)][s]);
  if (straight.some((w) => w === undefined)) return { ok: false };
  const dels = choices.map((f, j) => (f ? j : -1)).filter((j) => j >= 0);
  const homes = [0], walls = [], checksN = [];
  let e = 0;
  for (const [n, j] of dels.entries()) {
    const xn = straight[j]; // x s_1 ⋯ s_{i_n − 1}
    const sigma = G.fromWord([...G.words[xn], letters[j], ...[...G.words[xn]].reverse()]);
    const root = positive(G.act(xn, G.simple(letters[j])));
    if (sigma === undefined) return { ok: false };
    const x1 = straight[dels[0]];
    checksN.push({ n: n + 1, root, sep: G.side(x1, root) !== G.side(e, root) });
    e = G.mul(sigma, e);
    if (e === undefined) return { ok: false };
    homes.push(e);
    walls.push(root);
  }
  return { ok: true, straight, dels, homes, walls, checks: checksN };
}
