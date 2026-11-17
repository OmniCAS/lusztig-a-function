"""Experiments for the extensions report: test candidate statements on small finite groups.

Uses the Hecke algebra code of lean/scripts/check_p1_p15_small_groups.py.
  1. P~_= : Lusztig's P~ restricted to a(z') = a(z) (the only case used in 14.9 and 14.13).
  2. local bound: deg f_{x,y,z} <= N_L(W_{supp x  ∩  supp y}) (and the cyclic variants).
  3. leading coefficient: the coefficient of v^{N_L(W)} in f_{x,y,z} lies in {0, 1}?
  4. a(z) <= N_L(W_{supp z}).
"""
import itertools
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'lean' / 'scripts'))
import check_p1_p15_small_groups as C


def supp(G, w):
    return frozenset(G.word[w])


def parabolic_elems(G, K):
    """Elements of W_K: closure of the generators in K."""
    elems = {G.e}
    frontier = [G.e]
    while frontier:
        nxt = []
        for w in frontier:
            for i in K:
                u = G.mul(w, G.gens[i])
                if u not in elems:
                    elems.add(u)
                    nxt.append(u)
        frontier = nxt
    return elems


def nL_local(G, K, cache):
    """N_L(W_K) = max L(w_I), I ⊆ K (all W_I are finite here)."""
    if K in cache:
        return cache[K]
    best = 0
    for r in range(len(K) + 1):
        for I in itertools.combinations(sorted(K), r):
            P = parabolic_elems(G, I)
            wI = max(P, key=lambda w: G.length[w])
            best = max(best, sum(G.weights[i] for i in G.word[wI]))
    cache[K] = best
    return best


def tmul_f(G, x, y):
    """T_x T_y in the standard basis."""
    return G.tw_mul(x, {y: C.ONE}) if False else G.hmul({x: C.ONE}, {y: C.ONE})


def run(name, gens, weights):
    G = C.Group(name, gens, weights)
    W, a = G.elems, G.a
    cache = {}
    N = nL_local(G, frozenset(range(len(gens))), cache)
    # 1. P~ and P~_=
    bad_all, bad_eq = [], []
    for x in W:
        for y in W:
            for z in W:
                if G.gamma(x, y, G.inv[z]) == 0:
                    continue
                for z2 in W:
                    if not G.arrow_l(z2, z):
                        continue
                    ok = any(G.hc(x2, y, z2).get(a[z], 0) != 0 for x2 in W)
                    if not ok:
                        bad_all.append((x, y, z, z2))
                        if a[z2] == a[z]:
                            bad_eq.append((x, y, z, z2))
    # 2, 3: structure constants f
    local_bad, coeffs = 0, set()
    for x in W:
        for y in W:
            prod = G.hmul({x: C.ONE}, {y: C.ONE})
            for z, f in prod.items():
                d = max(f)
                bounds = [nL_local(G, supp(G, x) & supp(G, y), cache),
                          nL_local(G, supp(G, y) & supp(G, z), cache),
                          nL_local(G, supp(G, z) & supp(G, x), cache)]
                if d > min(bounds):
                    local_bad += 1
                if d == N:
                    coeffs.add(f[N])
    # 4. a(z) <= N_L(W_{supp z})
    a_local_bad = [z for z in W if a[z] > nL_local(G, supp(G, z), cache)]
    # attainment: z with a(z) = N
    top = [z for z in W if a[z] == N]
    nm = {w: "".join("stu"[i] for i in G.word[w]) or "1" for w in W}
    print(f"{name}: |W|={len(W)}, N_L(W)={N}")
    print(f"  P~ fails: {len(bad_all)} quadruples; P~_= fails: {len(bad_eq)}")
    print(f"  local bound deg f <= min N_L(W_(supp∩supp)) violated: {local_bad}")
    print(f"  coefficients of v^N in f (when deg = N): {sorted(coeffs)}")
    print(f"  a(z) <= N_L(W_supp z) violated by: {[nm[z] for z in a_local_bad]}")
    print(f"  {{z : a(z) = N}} = {[nm[z] for z in top]}")
    return len(bad_eq) == 0 and local_bad == 0 and not a_local_bad


if __name__ == "__main__":
    b3 = [(3, 1, 2, 0, 4, 5), (1, 0, 2, 4, 3, 5), (0, 2, 1, 3, 5, 4)]
    cases = [
        ("A1xA1 L=(1,2)", [(1, 0, 2, 3), (0, 1, 3, 2)], [1, 2]),
        ("A2 L=(1,1)", C.symmetric(3), [1, 1]),
        ("A3 L=(1,1,1)", C.symmetric(4), [1, 1, 1]),
        ("B2 L=(1,2)", C.dihedral(4), [1, 2]),
        ("B2 L=(2,1)", C.dihedral(4), [2, 1]),
        ("B2 L=(1,3)", C.dihedral(4), [1, 3]),
        ("B2 L=(2,3)", C.dihedral(4), [2, 3]),
        ("G2 L=(1,2)", C.dihedral(6), [1, 2]),
        ("G2 L=(3,1)", C.dihedral(6), [3, 1]),
        ("G2 L=(2,3)", C.dihedral(6), [2, 3]),
        ("I2(8) L=(1,2)", C.dihedral(8), [1, 2]),
        ("B3 L=(2,1,1)", b3, [2, 1, 1]),
        ("B3 L=(1,2,2)", b3, [1, 2, 2]),
        ("B3 L=(3,1,1)", b3, [3, 1, 1]),
        ("B3 L=(3,2,2)", b3, [3, 2, 2]),
        ("B3 L=(5,2,2)", b3, [5, 2, 2]),
    ]
    allok = all([run(*c) for c in cases])
    print("ALL CANDIDATES HOLD" if allok else "SOME CANDIDATE FAILS")
