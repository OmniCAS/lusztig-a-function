import random, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from infinite_f import KM
from collections import defaultdict
inf = 0
rng = random.Random(1)  # fixed state, so that a rerun draws the same pairs
def sample(name, m, L, R, npairs, minlen):
    G = KM(m, L)
    sph = G.spherical()
    N = max(l for _, _, l in sph)
    tops = [I for I, _, l in sph if l == N]
    W = [X for X in G.ball(R) if G.length[X] >= minlen]
    t0 = time.time()
    top = bad1 = bad3 = 0
    coeffs = defaultdict(int)
    for _ in range(npairs):
        x, y = rng.choice(W), rng.choice(W)
        for z, f in G.TxTy(x, y).items():
            d = max(f)
            bad1 += d > N
            if d == N:
                top += 1
                coeffs[f[N]] += 1
                if not any(all(G.desc(u, i) for i in I) for u in G.prefixes(z) for I in tops):
                    bad3 += 1
    print(f"{name}: N={N}, tops={tops}, pool={len(W)} (lengths {minlen}..{R}), pairs={npairs}, {time.time()-t0:.0f}s")
    print(f"  T1 violations {bad1}; triples with deg N {top}; coefficients {dict(coeffs)}; T3 violations {bad3}")
ex53 = [[1, 6, 2, 2], [6, 1, 3, 3], [2, 3, 1, 2], [2, 3, 2, 1]]
cyc = [[1, 4, 2, 3], [4, 1, 3, 2], [2, 3, 1, 3], [3, 2, 3, 1]]
sample("Example 5.3, L=l", ex53, [1, 1, 1, 1], 10, 6000, 7)
sample("Example 5.3, L=(2,1,1,1)", ex53, [2, 1, 1, 1], 10, 6000, 7)
sample("4-cycle 4,3,3,3, L=l", cyc, [1, 1, 1, 1], 10, 4000, 8)

def sample_lambda(name, m, L, R, npairs, minlen):
    G = KM(m, L)
    sph = G.spherical()
    N = max(l for _, _, l in sph)
    tops = [I for I, _, l in sph if l == N]
    inL = lambda z: any(all(G.desc(u, i) for i in I) for u in G.prefixes(z) for I in tops)
    W = [X for X in G.ball(R) if G.length[X] >= minlen and inL(X)]
    top = bad1 = bad3 = 0
    coeffs = defaultdict(int)
    for _ in range(npairs):
        x, y = rng.choice(W), rng.choice(W)
        for z, f in G.TxTy(x, y).items():
            d = max(f)
            bad1 += d > N
            if d == N:
                top += 1
                coeffs[f[N]] += 1
                bad3 += not inL(z)
    print(f"{name} (x, y in Lambda): N={N}, pool={len(W)}, pairs={npairs}: T1 viol {bad1}; deg-N triples {top}; coeffs {dict(coeffs)}; T3 viol {bad3}")
sample_lambda("Example 5.3, L=l", ex53, [1, 1, 1, 1], 10, 20000, 6)
sample_lambda("Example 5.3, L=(2,1,1,1)", ex53, [2, 1, 1, 1], 10, 20000, 6)
sample_lambda("Example 5.3, L=(1,3,3,3)", ex53, [1, 3, 3, 3], 10, 20000, 6)
sample_lambda("4-cycle 4,3,3,3, L=l", cyc, [1, 1, 1, 1], 11, 20000, 9)
