"""Structure constants f_{x,y,z} (T_x T_y = sum_z f_{x,y,z} T_z) in infinite Coxeter groups with
m_st in {2,3,4,6,inf}, realised as Weyl groups of generalised Cartan matrices (integer matrices).

Elements are integer matrices acting on the root lattice (basis alpha_1..alpha_n); w alpha_s is
the s-th column. A simple reflection s is a right descent of w iff w(alpha_s) is a negative root.

Tests, for all x, y up to a length bound:
  T1  deg f_{x,y,z} <= N_L(W)                     (the theorem; a check of the code)
  T2  the coefficient of v^N in f_{x,y,z} is 0 or 1
  T3  if deg f_{x,y,z} = N then z = a.w_I.b (lengths add) for some I with L(w_I) = N
  T4  local bound deg f_{x,y,z} <= N_L(W_{supp x ∩ supp y})
"""
import itertools
import sys
from collections import defaultdict

CARTAN = {2: (0, 0), 3: (-1, -1), 4: (-1, -2), 6: (-1, -3), 0: (-2, -2)}  # 0 means m = inf


def padd(a, b):
    out = dict(a)
    for e, c in b.items():
        n = out.get(e, 0) + c
        if n:
            out[e] = n
        else:
            out.pop(e, None)
    return out


def pmul(a, b):
    out = defaultdict(int)
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            out[e1 + e2] += c1 * c2
    return {e: c for e, c in out.items() if c}


class KM:
    def __init__(self, m, weights):
        n = len(m)
        self.n = n
        A = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                a, b = CARTAN[m[i][j]]
                A[i][j], A[j][i] = a, b
        self.A = A
        # s_i(alpha_j) = alpha_j - A[i][j] alpha_i ; matrix columns are images of alpha_j
        self.S = []
        for i in range(n):
            M = [[1 if r == c else 0 for c in range(n)] for r in range(n)]
            for j in range(n):
                M[i][j] -= A[i][j]
            self.S.append(tuple(tuple(r) for r in M))
        self.e = tuple(tuple(1 if r == c else 0 for c in range(n)) for r in range(n))
        self.w = weights
        self.m = m
        self.xi = [{L: 1, -L: -1} for L in weights]

    def mul(self, X, Y):
        n = self.n
        return tuple(tuple(sum(X[r][k] * Y[k][c] for k in range(n)) for c in range(n)) for r in range(n))

    def desc(self, X, i):  # is s_i a right descent of X ?
        col = [X[r][i] for r in range(self.n)]
        return all(v <= 0 for v in col)

    def ball(self, R):
        self.length = {self.e: 0}
        self.word = {self.e: ()}
        frontier = [self.e]
        for k in range(R):
            nxt = []
            for X in frontier:
                for i in range(self.n):
                    if self.desc(X, i):
                        continue
                    Y = self.mul(X, self.S[i])
                    if Y not in self.length:
                        self.length[Y] = k + 1
                        self.word[Y] = self.word[X] + (i,)
                        nxt.append(Y)
            frontier = nxt
        return list(self.length)

    def TxTy(self, x, y):
        cur = {x: {0: 1}}
        for i in self.word[y]:
            nxt = {}
            for X, a in cur.items():
                Y = self.mul(X, self.S[i])
                nxt[Y] = padd(nxt.get(Y, {}), a)
                if self.desc(X, i):
                    nxt[X] = padd(nxt.get(X, {}), pmul(self.xi[i], a))
            cur = {k: v for k, v in nxt.items() if v}
        return cur

    # finite parabolics: all subsets I with W_I finite (rank <= 3 tested by brute force)
    def spherical(self):
        out = []
        for r in range(1, self.n + 1):
            for I in itertools.combinations(range(self.n), r):
                el = self.parabolic(I, cap=2000)
                if el is not None:
                    wI = max(el, key=lambda X: el[X])
                    out.append((I, wI, sum(self.w[i] for i in self.word_of(wI, el, I))))
        return out

    def parabolic(self, I, cap):
        el = {self.e: 0}
        words = {self.e: ()}
        frontier = [self.e]
        while frontier:
            nxt = []
            for X in frontier:
                for i in I:
                    if self.desc(X, i):
                        continue
                    Y = self.mul(X, self.S[i])
                    if Y not in el:
                        el[Y] = el[X] + 1
                        words[Y] = words[X] + (i,)
                        nxt.append(Y)
                        if len(el) > cap:
                            return None
            frontier = nxt
        self._pw = getattr(self, "_pw", {})
        self._pw[I] = words
        return el

    def word_of(self, X, el, I):
        return self._pw[I][X]

    def prefixes(self, z):
        """All u with z = u . b (lengths add): go down by right descents."""
        seen = {z}
        stack = [z]
        while stack:
            X = stack.pop()
            for i in range(self.n):
                if self.desc(X, i):
                    Y = self.mul(X, self.S[i])
                    if Y not in seen:
                        seen.add(Y)
                        stack.append(Y)
        return seen


def run(name, m, weights, R):
    G = KM(m, weights)
    sph = G.spherical()
    N = max(L for _, _, L in sph)
    tops = [I for I, _, L in sph if L == N]
    W = G.ball(R)
    supp = {X: frozenset(G.word[X]) for X in W}

    def nloc(K):
        return max([0] + [L for I, _, L in sph if set(I) <= K])

    t1 = t2 = t3 = t4 = 0
    coeffs = defaultdict(int)
    count_top = 0
    for x in W:
        for y in W:
            for z, f in G.TxTy(x, y).items():
                d = max(f)
                if d > N:
                    t1 += 1
                if d > nloc(supp[x] & supp[y]):
                    t4 += 1
                if d == N:
                    count_top += 1
                    coeffs[f[N]] += 1
                    if f[N] != 1:
                        t2 += 1
                    if not any(all(G.desc(u, i) for i in I) for u in G.prefixes(z) for I in tops):
                        t3 += 1
    print(f"{name}: L={weights}, N_L(W)={N}, top I={tops}, |ball(R={R})|={len(W)}")
    print(f"  T1 violations {t1}; T4 violations {t4}; triples with deg = N: {count_top}")
    print(f"  T2 coefficients of v^N: {dict(coeffs)}; T3 violations {t3}")


if __name__ == "__main__":
    inf = 0
    cases = [
        ("affine A2", [[1, 3, 3], [3, 1, 3], [3, 3, 1]], [1, 1, 1], 8),
        ("affine C2 = B2~ (1,1,1)", [[1, 4, 2], [4, 1, 4], [2, 4, 1]], [1, 1, 1], 8),
        ("affine C2 (2,1,2)", [[1, 4, 2], [4, 1, 4], [2, 4, 1]], [2, 1, 2], 8),
        ("affine C2 (1,2,3)", [[1, 4, 2], [4, 1, 4], [2, 4, 1]], [1, 2, 3], 8),
        ("affine G2 (1,1,1)", [[1, 6, 2], [6, 1, 3], [2, 3, 1]], [1, 1, 1], 8),
        ("affine G2 (2,1,1)", [[1, 6, 2], [6, 1, 3], [2, 3, 1]], [2, 1, 1], 8),
        ("hyperbolic (3,3,4)", [[1, 3, 3], [3, 1, 4], [3, 4, 1]], [1, 1, 1], 7),
        ("hyperbolic (4,4,4)", [[1, 4, 4], [4, 1, 4], [4, 4, 1]], [1, 1, 1], 7),
        ("(2,4,inf) (1,2,1)", [[1, 2, 4], [2, 1, inf], [4, inf, 1]], [1, 2, 1], 7),
        ("universal 3 (1,2,3)", [[1, inf, inf], [inf, 1, inf], [inf, inf, 1]], [1, 2, 3], 6),
        ("(3,inf,inf) (1,1,2)", [[1, 3, inf], [3, 1, inf], [inf, inf, 1]], [1, 1, 2], 7),
    ]
    for c in cases:
        run(*c)
