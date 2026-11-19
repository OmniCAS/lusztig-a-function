#!/usr/bin/env python3
"""Generate the tables of a finite Coxeter group of type B_n (n = 2, 3) with given weights, in
the format of LusztigBound/Compute/Tables.lean. The output is a certificate only: every table is
checked by the Lean kernel, so this script is not trusted.

Usage: gen_tables.py B3 1,1,2   (type, weights of s_0, s_1, ...)
Prints Lean definitions on stdout.
"""
import sys
from collections import defaultdict

def signed_perm_gens(n):
    # Mathlib's CoxeterMatrix.B n: m(s_{i}, s_{i+1}) = 3, m(s_{n-2}, s_{n-1}) = 4.
    # s_i (i < n-1) swaps coordinates i, i+1 (0-based from the far end), s_{n-1} changes a sign.
    gens = []
    for i in range(n - 1):
        # acts on coordinates (n-2-i, n-1-i) so that s_{n-2} swaps 0,1 and s_{n-1} negates 0
        a, b = n - 2 - i, n - 1 - i
        perm = list(range(n)); perm[a], perm[b] = perm[b], perm[a]
        gens.append((tuple(perm), (1,) * n))
    signs = [1] * n; signs[0] = -1
    gens.append((tuple(range(n)), tuple(signs)))
    return gens

def mul(g, h):  # (g h)(x) = g(h(x)); element = (perm, signs): x_j -> signs[j] * x_{perm[j]}
    gp, gs = g; hp, hs = h
    n = len(gp)
    return (tuple(hp[gp[j]] for j in range(n)), tuple(gs[j] * hs[gp[j]] for j in range(n)))

def main():
    typ, wts = sys.argv[1], [int(x) for x in sys.argv[2].split(',')]
    n = int(typ[1:])
    S = signed_perm_gens(n)
    r = len(S)
    # Coxeter relations check
    def order(g):
        e = (tuple(range(n)), (1,) * n); k = 1; x = g
        while x != e: x = mul(x, g); k += 1
        return k
    for i in range(r):
        for j in range(r):
            m = 1 if i == j else (4 if {i, j} == {r - 2, r - 1} else (3 if abs(i - j) == 1 else 2))
            assert order(mul(S[i], S[j])) == m, (i, j)
    e = (tuple(range(n)), (1,) * n)
    elems = [e]; word = {e: []}; length = {e: 0}
    frontier = [e]
    while frontier:
        nxt = []
        for w in frontier:
            for i in range(r):
                u = mul(S[i], w)
                if u not in length:
                    length[u] = length[w] + 1; word[u] = [i] + word[w]; elems.append(u); nxt.append(u)
        frontier = nxt
    idx = {w: k for k, w in enumerate(elems)}
    N = len(elems)
    sm = [[idx[mul(S[i], w)] for w in elems] for i in range(r)]
    lens = [length[w] for w in elems]
    # Hecke algebra in the T basis: dict elem -> {k: c}
    def padd(p, q, c=1):
        res = defaultdict(int, p)
        for k, v in q.items(): res[k] += c * v
        return {k: v for k, v in res.items() if v}
    def pmul(p, q):
        res = defaultdict(int)
        for a, x in p.items():
            for b, y in q.items(): res[a + b] += x * y
        return {k: v for k, v in res.items() if v}
    def bar(p): return {-k: v for k, v in p.items()}
    def hadd(X, Y, c=None):
        R = dict(X)
        for w, p in Y.items():
            q = pmul(c, p) if c is not None else p
            R[w] = padd(R.get(w, {}), q)
            if not R[w]: del R[w]
        return R
    def Ts(i, X):
        R = {}
        for w, p in X.items():
            sw = sm[i][w]
            R = hadd(R, {sw: p})
            if lens[sw] < lens[w]:
                R = hadd(R, {w: pmul({wts[i]: 1, -wts[i]: -1}, p)})
        return R
    def Cs(i, X): return hadd(Ts(i, X), X, {-wts[i]: 1})
    c = {0: {0: {0: 1}}}
    for w in range(1, N):
        i = word[elems[w]][0]; w1 = sm[i][w]
        X = Cs(i, c[w1])
        for z in sorted(X, key=lambda z: -lens[z]):
            if z == w: continue
            q = X.get(z, {})
            m = {k: v for k, v in q.items() if k >= 0}
            m = padd(m, bar({k: v for k, v in q.items() if k > 0}))
            if m: X = hadd(X, c[z], {k: -v for k, v in m.items()})
        assert X[w] == {0: 1} and all(k < 0 for z, p in X.items() if z != w for k in p)
        c[w] = X
    def to_c(X):
        R = {}; X = dict(X)
        while X:
            z = max(X, key=lambda z: (lens[z], z)); p = X[z]
            R[z] = p; X = hadd(X, c[z], {k: -v for k, v in p.items()})
        return R
    mu = [[None] * N for _ in range(r)]
    for i in range(r):
        for w in range(N):
            if lens[sm[i][w]] > lens[w]:
                M = to_c(Cs(i, c[w]))
                sw = sm[i][w]
                assert M[sw] == {0: 1}
                rest = {z: p for z, p in M.items() if z != sw}
                assert all(z < sw for z in rest) and all(bar(p) == p for p in rest.values())
                mu[i][w] = [(0, sw, 1)] + [(k, z, v) for z in sorted(rest) for k, v in sorted(rest[z].items())]
            else:
                mu[i][w] = []
    for w in range(1, N):
        i = word[elems[w]][0]; w1 = sm[i][w]
        assert w1 < w and mu[i][w1][0] == (0, w, 1)
    def vec(X):
        return '[' + ', '.join(f'({k}, {z}, {v})' for z in sorted(X) for k, v in sorted(X[z].items())) + ']'
    def lst(l): return '[' + ', '.join(f'({k}, {z}, {v})' for k, z, v in l) + ']'
    def vecnot(items, per_line=1):
        return '![' + ',\n    '.join(items) + ']'
    out = []
    out.append(f'-- generated by scripts/compute/gen_tables.py {typ} {sys.argv[2]}; {N} elements')
    out.append('def words : Fin %d → List (Fin %d) :=\n  ' % (N, r) + vecnot(['[' + ', '.join(map(str, word[w])) + ']' for w in elems]))
    out.append('def smTable : Fin %d → Fin %d → Fin %d :=\n  ![' % (r, N, N) + ',\n    '.join('![' + ', '.join(map(str, row)) + ']' for row in sm) + ']')
    out.append('def lenTable : Fin %d → ℕ :=\n  ![' % N + ', '.join(map(str, lens)) + ']')
    out.append('def K : Fin %d → Vec %d :=\n  ' % (N, N) + vecnot([vec(c[w]) for w in range(N)]))
    out.append('def μ : Fin %d → Fin %d → Vec %d :=\n  ![' % (r, N, N) + ',\n    '.join('![' + ',\n      '.join(lst(mu[i][w]) for w in range(N)) + ']' for i in range(r)) + ']')
    # a-function, weights of elements
    h = {}
    for x in range(N):
        for y in range(N):
            R = {}
            for u, p in c[x].items():
                Y = c[y]
                for ch in reversed(word[elems[u]]):
                    Y = Ts(ch, Y)
                R = hadd(R, Y, p)
            h[(x, y)] = to_c(R)
    a = [max((max(p) for (x, y), R in h.items() for zz, p in R.items() if zz == z), default=0) for z in range(N)]
    wit = []
    for z in range(N):
        wit.append(next((x, y) for x in range(N) for y in range(N) if h[(x, y)].get(z, {}).get(a[z], 0) != 0))
    wl = [sum(wts[i] for i in word[w]) for w in elems]
    out.append('def aVal : Fin %d → ℕ :=\n  ![' % N + ', '.join(map(str, a)) + ']')
    out.append('def aWit : Fin %d → Fin %d × Fin %d :=\n  ![' % (N, N, N) + ', '.join(f'({x}, {y})' for x, y in wit) + ']')
    out.append('def wtVal : Fin %d → ℕ :=\n  ![' % N + ', '.join(map(str, wl)) + ']')
    out.append('def P : Fin %d → Fin %d → Vec %d :=\n  ![' % (N, N, N) + ',\n    '.join('![' + ',\n      '.join(vec(h[(x, y)]) for y in range(N)) + ']' for x in range(N)) + ']')
    # arrows a <-_L b: c_a occurs in c_s c_b
    def mus(i, b):
        if lens[sm[i][b]] < lens[b]:
            return {b: {wts[i]: 1, -wts[i]: 1}}
        M = {}
        for k, z, v in mu[i][b]:
            M.setdefault(z, {})[k] = v
        return M
    arrows = {(a, b) for b in range(N) for i in range(r) for a in mus(i, b)}
    def path(a, b):  # a <- w1 <- ... <- b
        from collections import deque
        prev = {a: None}; q = deque([a])
        # search forward: from a, step to b' with arrow (cur, b')
        while q:
            cur = q.popleft()
            if cur == b: break
            for (x, y) in arrows:
                if x == cur and y not in prev:
                    prev[y] = cur; q.append(y)
        res = []; cur = b
        while cur != a:
            res.append(cur); cur = prev[cur]
        return list(reversed(res))
    if n == 3:
        def ix0(wd):
            g = e
            for ch in reversed(wd):
                g = mul(S['ust'.index(ch)], g)
            return idx[g]
        zz, zp = ix0('stu'), ix0('tstu')
        out.append('def pathZ : List (Fin %d) := [' % N + ', '.join(map(str, path(zz, zp))) + ']')
        out.append('def pathZ\' : List (Fin %d) := [' % N + ', '.join(map(str, path(zp, zz))) + ']')
    if n == 3:
        # the geometric representation in the basis b_0 = a_0, b_1 = a_1, b_2 = sqrt(2) a_2:
        # A[i][k][j] = coefficient of b_k in s_i(b_j)
        A = [[[-1, 1, 0], [0, 1, 0], [0, 0, 1]],
             [[1, 0, 0], [1, -1, 2], [0, 0, 1]],
             [[1, 0, 0], [0, 1, 0], [0, 1, -1]]]
        def mm(X, Y): return [[sum(X[a][k] * Y[k][b] for k in range(3)) for b in range(3)] for a in range(3)]
        I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        def mpow(X, m):
            R = I
            for _ in range(m): R = mm(R, X)
            return R
        for i in range(3):
            for j in range(3):
                m = 1 if i == j else (4 if {i, j} == {1, 2} else (3 if abs(i - j) == 1 else 2))
                assert mpow(mm(A[i], A[j]), m) == I
        def mat_of(wd):
            R = I
            for ch in wd: R = mm(R, A[ch])
            return R
        Mt = [mat_of(word[w]) for w in elems]
        assert len({str(x) for x in Mt}) == N
        def m3(X): return '⟨' + ', '.join(str(X[a][b]) for a in range(3) for b in range(3)) + '⟩'
        out.append('def Mt : Fin %d → Mat3 :=\n  ![' % N + ',\n    '.join(m3(X) for X in Mt) + ']')
    print('\n\n'.join(out))
    # statistics on stderr
    sys.stderr.write(f'N={N} K terms={sum(sum(len(p) for p in c[w].values()) for w in range(N))} '
                     f'mu terms={sum(len(mu[i][w]) for i in range(r) for w in range(N))} '
                     f'max h-vector terms={max(sum(len(p) for p in R.values()) for R in h.values())} '
                     f'avg={sum(sum(len(p) for p in R.values()) for R in h.values())/len(h):.1f}\n')
    sys.stderr.write('a values: ' + str(sorted(set(a))) + '\n')
    def ix(wd): # word in letters u,s,t -> index
        g = e
        for ch in reversed(wd):
            g = mul(S['ust'.index(ch)], g)
        return idx[g]
    if n == 3:
        x, y, z, z2 = ix('stsus'), ix('sust'), ix('stu'), ix('tstu')
        sys.stderr.write(f'x={x} y={y} z={z} zp={z2} a(z)={a[z]} a(zp)={a[z2]} h(x,y,z)={h[(x,y)].get(z)} '
                         f'h(.,y,zp) nonzero: {[xx for xx in range(N) if z2 in h[(xx,y)]]}\n')
        sys.stderr.write(f'words: x {word[elems[x]]} y {word[elems[y]]} z {word[elems[z]]} zp {word[elems[z2]]}\n')

main()
