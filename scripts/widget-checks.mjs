// Checks of the interactive figures (src/widgets/), run by scripts/widgets.test.mjs; they come from
// the prototypes, where each page ran them when it loaded.  Each returns [{ label, ok, detail }];
// `tr(zh, en)` chooses the language of the label.

import { coneData, walk, allPaths, expansion, conjugacyClasses, weightVars, maxWord, rootLabel, unfoldData, isSimpleRoot } from "../src/widgets/coxeter.js";
import { buildGroup } from "../src/widgets/groups.js";

const eqSets = (a, b) => a.size === b.size && [...a].every((x) => b.has(x));

/** The picture and the exact computation agree: walls, lengths, inversion sets, descents. */
export function pictureChecks(real, tr) {
  const { G } = real;
  const out = [];
  // Equivariance f_{wβ}(w x) = f_β(x) for every generator, the simple roots and a few points.
  let worst = 0;
  const pts = [[0.13, 0.41], [-0.37, 0.2], [0.05, -0.6]];
  for (let s = 0; s < G.n; s++)
    for (let j = 0; j < G.n; j++)
      for (const p of pts) {
        const b = G.simple(j);
        const sb = G.act(G.right[0][s], b);
        const M = real.maps[G.right[0][s]];
        const q = [M[0] * p[0] + M[1] * p[1] + M[4], M[2] * p[0] + M[3] * p[1] + M[5]];
        worst = Math.max(worst, Math.abs(real.evalRoot(sb, q) - real.evalRoot(b, p)));
      }
  out.push({ label: tr("画面与代数一致：f_{sβ}(s·x) = f_β(x)，对所有生成元", "picture matches algebra: f_{sβ}(s·x) = f_β(x) for every generator"), ok: worst < 1e-9, detail: `max |Δ| = ${worst.toExponential(1)}` });
  // For every drawn chamber: the walls separating C and wC are exactly N(w⁻¹), and there are ℓ(w) of them.
  const c0 = real.centerOf(0);
  let bad = 0, count = 0;
  for (const w of real.visible) {
    const cw = real.centerOf(w);
    const sep = new Set();
    for (const [key, { root }] of real.walls) if (Math.sign(real.evalRoot(root, c0)) !== Math.sign(real.evalRoot(root, cw))) sep.add(key);
    const exact = G.inversionKeys(G.inv[w]);
    if (!eqSets(sep, exact) || sep.size !== G.length[w]) bad++;
    count++;
  }
  out.push({ label: tr(`每个房间 wC：分隔 C 与 wC 的墙恰是 N(w⁻¹)，共 ℓ(w) 面（${count} 个房间）`, `every chamber wC: the walls separating C and wC are exactly N(w⁻¹), ℓ(w) of them (${count} chambers)`), ok: bad === 0, detail: bad ? `${bad} mismatches` : "" });
  // Right descents: s ∈ D_R(w) iff the s-wall of wC separates it from C.
  bad = 0;
  for (const w of real.visible)
    for (let s = 0; s < G.n; s++) {
      const b = G.act(w, G.simple(s));
      const faces = Math.sign(real.evalRoot(b, c0)) !== Math.sign(real.evalRoot(b, real.centerOf(w)));
      if (faces !== G.rightDescents(w).includes(s)) bad++;
    }
  out.push({ label: tr("下降集：s ∈ D_R(w) 当且仅当 wC 的 s 型墙朝向 C", "descents: s ∈ D_R(w) iff the s-wall of wC faces C"), ok: bad === 0, detail: bad ? `${bad} mismatches` : "" });
  return out;
}

/** Facts quoted on the site pages and in the report. */
export function siteChecks(tr) {
  const out = [];
  const A2 = buildGroup("A2"), B2 = buildGroup("B2"), G2 = buildGroup("G2");
  out.push({ label: tr("|W| 与 ℓ(w₀)：A₂ 6 与 3，B₂ 8 与 4，G₂ 12 与 6", "|W| and ℓ(w₀): A₂ 6 and 3, B₂ 8 and 4, G₂ 12 and 6"),
    ok: [A2, B2, G2].every((r, i) => r.G.size === [6, 8, 12][i] && Math.max(...r.G.length) === [3, 4, 6][i]) });
  const G = A2.G;
  const byName = (s) => G.words.findIndex((_, w) => G.name(w) === s);
  const st = byName("st");
  const N = G.inversionSet(st).map((v) => rootLabel(G, v, A2.spec.alpha));
  out.push({ label: tr("站上 inversion-set 页的例子：N(st) = {αₜ, αₛ+αₜ}", "example on the inversion-set page: N(st) = {αₜ, αₛ+αₜ}"), ok: N.slice().sort().join() === ["αₜ", "αₛ+αₜ"].sort().join(), detail: N.join(", ") });
  // The cone table of the cone-boundary page.
  const table = [["e", "e,s,st,sts,t,ts", ""], ["s", "e,t,ts", "αₛ"], ["st", "e,s", "αₛ+αₜ|αₜ"], ["sts", "e", "αₛ|αₜ"]];
  const okCones = table.every(([w, mem, bd]) => {
    const C = coneData(G, byName(w));
    return C.members.map((c) => G.name(c)).sort().join(",") === mem && C.boundary.map((v) => rootLabel(G, v, A2.spec.alpha)).sort().join("|") === bd;
  });
  out.push({ label: tr("站上 cone-boundary 页的 A₂ 锥表（C(w) 与 ∂C(w)）", "the A₂ cone table of the cone-boundary page (C(w) and ∂C(w))"), ok: okCones });
  // f_{w0,w0,w0} = ξ³ + ξ in A₂ (fold-paths page).
  const w0 = byName("sts");
  const paths = allPaths(G, "left", [...G.words[w0]].reverse(), w0);
  const ex = expansion(paths, weightVars([1, 1]), [1, 1]).get(w0);
  out.push({ label: tr("站上 fold-paths 页的例子：f_{w₀,w₀,w₀} = ξ³ + ξ（两条闭路径）", "example on the fold-paths page: f_{w₀,w₀,w₀} = ξ³ + ξ (two closed paths)"),
    ok: ex && ex.size === 2 && ex.get("3") === 1 && ex.get("1") === 1 });
  return out;
}

/** Ã₂: 16 cone types; the hypothesis of the short argument holds exactly for the 7 with simple boundary. */
export function affineConeChecks(real, tr) {
  const { G } = real;
  const types = new Map();
  for (let w = 0; w < G.size; w++) {
    if (G.length[w] > 7) continue;
    const C = coneData(G, w);
    if (!types.has(C.typeKey)) types.set(C.typeKey, C);
  }
  const out = [{ label: tr("Ã₂ 恰有 16 种锥（cone type），与 Parkinson–Yau 和站上 cone-types 页一致", "Ã₂ has exactly 16 cone types, as in Parkinson–Yau and the cone-types page"), ok: types.size === 16, detail: String(types.size) }];
  const elementary = new Set(["1,0,0", "0,1,0", "0,0,1", "1,1,0", "1,0,1", "0,1,1"]);
  out.push({ label: tr("所有边界根都在 6 个 elementary root（αᵢ 与 αᵢ+αⱼ）之中", "every boundary root is one of the 6 elementary roots (αᵢ and αᵢ+αⱼ)"), ok: [...types.values()].every((C) => C.boundaryKeys.every((k) => elementary.has(k))) });
  return out;
}


/** Fold paths: independence of the reduced word, the largest fold weights, the chamber-path example. */
export function foldChecks(tr) {
  const cache = new Map();
  const group = (id) => { if (!cache.has(id)) cache.set(id, buildGroup(id, id === "A1t" ? { R: 9 } : id === "A2t" ? { R: 10 } : {})); return cache.get(id); };
  const byName = (G, s) => G.words.findIndex((_, w) => G.name(w) === s);
  const out = [];
  // f does not depend on the reduced word of a (finite groups, all pairs, unequal weights where allowed).
  let bad = 0, pairs = 0;
  for (const [id, L] of [["A2", [1, 1]], ["B2", [1, 2]], ["B2", [2, 1]]]) {
    const { G } = group(id);
    const cls = weightVars(L);
    for (let a = 0; a < G.size; a++)
      for (let y = 0; y < G.size; y++) {
        const one = expansion(allPaths(G, "left", [...G.words[a]].reverse(), y), cls, L);
        const two = expansion(allPaths(G, "left", [...maxWord(G, a)].reverse(), y), cls, L);
        const key = (ex) => [...ex.entries()].map(([z, p]) => `${z}:${[...p.entries()].sort().join(";")}`).sort().join("|");
        if (key(one) !== key(two)) bad++;
        pairs++;
      }
  }
  out.push({ label: tr(`f 与 a 的约化字选取无关（A₂、B₂ 两种不等权，全部 ${pairs} 对 (a, y)）`, `f does not depend on the reduced word of a (A₂, B₂ with two unequal weights, all ${pairs} pairs (a, y))`), ok: bad === 0 });
  // Largest fold weight = N(W): A₂ 3, B₂ 4, Ã₂ 3 (ℓ(a), ℓ(y) ≤ 4), Ã₁ 1.
  const maxFold = (id, maxLen) => {
    const { G } = group(id);
    let top = 0;
    for (let a = 0; a < G.size; a++) if (G.length[a] <= maxLen)
      for (let y = 0; y < G.size; y++) if (G.length[y] <= maxLen)
        for (const p of allPaths(G, "left", [...G.words[a]].reverse(), y)) top = Math.max(top, p.folds.length);
    return top;
  };
  const got = [maxFold("A2", 9), maxFold("B2", 9), maxFold("A1t", 4), maxFold("A2t", 4)];
  out.push({ label: tr("等参数时最大折叠权等于 N(W)：A₂ 3，B₂ 4，Ã₁ 1，Ã₂ 3（仿射群取 ℓ(a), ℓ(y) ≤ 4）", "equal parameters: the largest fold weight equals N(W): A₂ 3, B₂ 4, Ã₁ 1, Ã₂ 3 (ℓ(a), ℓ(y) ≤ 4 for the affine groups)"), ok: got.join() === "3,4,1,3", detail: got.join(", ") });
  // The chamber-path example: x = y = w₀ in A₂, all three deleted: H = α_t, α_s+α_t, α_s; e = t, ts, sts.
  const { G } = group("A2");
  const w0 = byName(G, "sts");
  const U = unfoldData(G, G.words[w0], w0, [true, true, true]);
  const lab = U.walls.map((r) => rootLabel(G, r, ["αₛ", "αₜ"])).join(",");
  out.push({ label: tr("站上 chamber-path 页的例子：H₁, H₂, H₃ = αₜ, αₛ+αₜ, αₛ；e₁, e₂, e₃ = t, ts, sts；Lemma 2.15 三次都成立", "the example on the chamber-path page: H₁, H₂, H₃ = αₜ, αₛ+αₜ, αₛ; e₁, e₂, e₃ = t, ts, sts; Lemma 2.15 holds three times"),
    ok: lab === "αₜ,αₛ+αₜ,αₛ" && U.homes.slice(1).map((e) => G.name(e)).join(",") === "t,ts,sts" && U.checks.every((c) => c.sep), detail: lab });
  return out;
}

/** In Ã₂ (ℓ(d) ≤ 10): walks from simple walls reach e; from non-simple walls they leave the cone. */
export function walkChecks(tr) {
  const { G } = buildGroup("A2t", { R: 13 });
  const byType = new Map();
  for (let w = 0; w < G.size; w++) if (G.length[w] <= 7) { const key = coneData(G, w).typeKey; if (!byType.has(key)) byType.set(key, [w]); }
  let toE = 0, fail = 0, bad = 0;
  for (const [, ws] of byType) {
    const C = coneData(G, ws[0]);
    for (const f of C.facets) {
      if (G.length[f.d] > 10) continue;
      const steps = walk(G, C, f.d, f.s);
      const end = steps.at(-1);
      const simple = isSimpleRoot(f.key.split(",").map(Number));
      if (simple && end.done) toE++;
      else if (!simple && !end.ok && end.reason === "leaves") fail++;
      else bad++;
    }
  }
  return [{ label: tr(`Ã₂ 全部 16 种锥、ℓ(d) ≤ 10：贴着单根墙的 ${toE} 个起点都走回 e，贴着非单根墙的 ${fail} 个起点都在某一步跑出锥`, `Ã₂, all 16 cones, ℓ(d) ≤ 10: the ${toE} starts on simple walls all reach e, the ${fail} starts on non-simple walls all leave the cone at some step`), ok: bad === 0 && toE === 108 && fail === 60, detail: bad ? `${bad} exceptions` : "" }];
}

export { eqSets };
