import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from infinite_f import KM
G = KM([[1, 3, 3], [3, 1, 3], [3, 3, 1]], [1, 1, 1])
W = G.ball(8)
def word(X):
    w = []
    while X != G.e:
        i = next(i for i in range(G.n) if G.desc(X, i))
        w.append(i)
        X = G.mul(X, G.S[i])
    return "".join("012"[i] for i in reversed(w)) or "e"
ex = []
for x in W:
    for y in W:
        for z, f in G.TxTy(x, y).items():
            if f.get(3, 0) >= 2:
                ex.append((G.length[x] + G.length[y], word(x), word(y), word(z), dict(sorted(f.items(), reverse=True))))
ex.sort()
for e in ex[:8]:
    print(e)
