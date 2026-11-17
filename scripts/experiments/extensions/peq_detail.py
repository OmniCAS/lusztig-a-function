import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'lean' / 'scripts'))
import check_p1_p15_small_groups as C
b3 = [(3, 1, 2, 0, 4, 5), (1, 0, 2, 4, 3, 5), (0, 2, 1, 3, 5, 4)]
G = C.Group("B3", b3, [2, 1, 1])
W, a = G.elems, G.a
nm = {w: "".join("tsu"[i] for i in G.word[w]) or "1" for w in W}
def show(q):
    return " + ".join(f"{c}v^{e}" for e, c in sorted(q.items(), reverse=True)) or "0"
bad = []
for x in W:
    for y in W:
        for z in W:
            if G.gamma(x, y, G.inv[z]) == 0: continue
            for z2 in W:
                if G.arrow_l(z2, z) and a[z2] == a[z] and not any(G.hc(x2, y, z2).get(a[z], 0) for x2 in W):
                    bad.append((x, y, z, z2))
for (x, y, z, z2) in bad:
    exist_other = any(G.gamma(xx, y, G.inv[z]) != 0 and any(G.hc(x2, y, z2).get(a[z], 0) for x2 in W) for xx in W)
    exist_y = any(any(G.gamma(xx, yy, G.inv[z]) for xx in W) and any(G.hc(x2, yy, z2).get(a[z], 0) for x2 in W) for yy in W)
    print(f"x={nm[x]} y={nm[y]} z={nm[z]} z'={nm[z2]} a={a[z]}  gamma={G.gamma(x,y,G.inv[z])}  same-cell(z,z')={G.eqv_l(z,z2)}  h_(x,y,z)={show(G.hc(x,y,z))}  other y works={exist_y}")
    print("    h_(x',y,z') nonzero:", {nm[x2]: show(G.hc(x2, y, z2)) for x2 in W if G.hc(x2, y, z2)})
