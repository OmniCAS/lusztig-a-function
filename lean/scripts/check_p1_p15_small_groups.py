#!/usr/bin/env python3
"""Check the statements P1-P15 and P~, as they are written in `LusztigBound/Defs/Cells.lean`, on
small finite weighted Coxeter groups, by direct computation in the Hecke algebra.

This is a test of the *statements*, not a proof. Every definition below mirrors the Lean
definition of the same name (`gamma`, `p`, `IsLeading`, `distinguished`, `arrowL`, `arrowR`,
`leL`, `leR`, `leLR`, `P1` ... `P15`, `Ptilde`).

What to expect.

* The facts of Lusztig's book stated in part A of `Challenge/Deductions.lean` (symmetry under
  inversion, `a(1) = 0`, the trace congruence 14.5(a), ...) are evaluated too; they should hold.
* P1-P15: in the groups listed at the end the conjectures are known to hold (symmetric groups
  with equal parameters: Lusztig; dihedral groups with arbitrary weights: Geck), so every check
  should succeed. The exit status is 0 exactly when P1-P15 hold in all cases.
* The controls are deliberately wrong variants of P4, P7, P8 and P15. They should fail in
  every non-commutative group of the list.
* P~ (Lusztig 14.3) is an auxiliary statement, not one of the conjectures. Lusztig proves it in
  the split case. The computation shows that it holds in the equal parameter cases of the list
  and in the commutative case A1 x A1, and FAILS for B2, G2 and B3 with unequal weights; the
  script prints one counterexample. So the route "P1, P2, P3, P~ imply P4-P14" is not available in general.

Usage: python3 scripts/check_p1_p15_small_groups.py [--quick]
       (--quick leaves out A3 and B3; the full run takes a few minutes because of B3)
"""
import itertools
import sys
from collections import defaultdict

# ---------------------------------------------------------------- Laurent polynomials in v
# A Laurent polynomial is a dict {exponent: nonzero integer}.


def padd(a, b, sign=1):
    out = dict(a)
    for e, c in b.items():
        new = out.get(e, 0) + sign * c
        if new:
            out[e] = new
        else:
            out.pop(e, None)
    return out


def pmul(a, b):
    out = defaultdict(int)
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            out[e1 + e2] += c1 * c2
    return {e: c for e, c in out.items() if c}


def pbar(a):
    return {-e: c for e, c in a.items()}


ONE = {0: 1}

# ---------------------------------------------------------------- Hecke algebra elements
# An element of H is a dict {w: Laurent polynomial}, the coordinates in the basis T_w.


def hadd(x, y, sign=1):
    out = dict(x)
    for w, a in y.items():
        new = padd(out.get(w, {}), a, sign)
        if new:
            out[w] = new
        else:
            out.pop(w, None)
    return out


def hscal(a, x):
    out = {}
    for w, b in x.items():
        c = pmul(a, b)
        if c:
            out[w] = c
    return out


class Group:
    """A finite Coxeter group given by permutations `gens`, with weights `weights` of the
    generators."""

    def __init__(self, name, gens, weights):
        self.name = name
        self.gens = [tuple(g) for g in gens]
        self.weights = list(weights)
        n = len(self.gens[0])
        self.e = tuple(range(n))
        # breadth-first search: length function and one reduced word for each element
        self.length = {self.e: 0}
        self.word = {self.e: ()}
        frontier = [self.e]
        while frontier:
            nxt = []
            for w in frontier:
                for i, s in enumerate(self.gens):
                    ws = self.mul(w, s)
                    if ws not in self.length:
                        self.length[ws] = self.length[w] + 1
                        self.word[ws] = self.word[w] + (i,)
                        nxt.append(ws)
            frontier = nxt
        self.elems = sorted(self.length, key=lambda w: (self.length[w], w))
        self.inv = {w: self.inverse(w) for w in self.elems}
        self.xi = [{L: 1, -L: -1} for L in self.weights]  # v^L - v^-L
        self._build()

    @staticmethod
    def mul(p, q):
        return tuple(p[i] for i in q)

    @staticmethod
    def inverse(p):
        out = [0] * len(p)
        for i, j in enumerate(p):
            out[j] = i
        return tuple(out)

    # -- multiplication in the Hecke algebra
    def ts_mul(self, i, x):
        """T_{s_i} * x."""
        s = self.gens[i]
        out = {}
        for w, a in x.items():
            sw = self.mul(s, w)
            out[sw] = padd(out.get(sw, {}), a)
            if self.length[sw] < self.length[w]:
                out[w] = padd(out.get(w, {}), pmul(self.xi[i], a))
        return {w: a for w, a in out.items() if a}

    def tw_mul(self, w, x):
        """T_w * x."""
        for i in reversed(self.word[w]):
            x = self.ts_mul(i, x)
        return x

    def hmul(self, x, y):
        out = {}
        for w, a in x.items():
            out = hadd(out, hscal(a, self.tw_mul(w, y)))
        return out

    def bar(self, x):
        out = {}
        for w, a in x.items():
            out = hadd(out, hscal(pbar(a), self.bar_T[w]))
        return out

    def top(self, x):
        """An element of greatest length in the support of x."""
        return max(x, key=lambda w: self.length[w])

    def to_c(self, x):
        """Coordinates of x in the Kazhdan-Lusztig basis (c_z = T_z + shorter terms)."""
        out = {}
        while x:
            z = self.top(x)
            out[z] = x[z]
            x = hadd(x, hscal(x[z], self.c[z]), -1)
        return out

    def _build(self):
        # bar(T_w) = prod_i (T_{s_i} - xi_i) along a reduced word
        self.bar_T = {}
        for w in self.elems:
            x = {self.e: ONE}
            for i in reversed(self.word[w]):
                x = hadd(self.ts_mul(i, x), hscal(self.xi[i], x), -1)
            self.bar_T[w] = x
        # c_w = T_w + y with bar(T_w) - T_w = y - bar(y), y in H_{<0}
        self.c = {}
        for w in self.elems:
            x = hadd(self.bar_T[w], {w: ONE}, -1)
            y = {}
            while x:
                z = self.top(x)
                a = x[z]
                assert pbar(a) == {e: -k for e, k in a.items()}, "leading coefficient not anti-invariant"
                b = {e: k for e, k in a.items() if e < 0}
                y = hadd(y, {z: b})
                x = hadd(x, {z: b}, -1)
                x = hadd(x, self.bar(self_elem(z, b)))
            cw = hadd({w: ONE}, y)
            assert self.bar(cw) == cw
            assert all(e < 0 for z, a in y.items() for e in a)
            self.c[w] = cw
        # structure constants h[x][y] = {z: h_{x,y,z}}
        self.h = {x: {y: self.to_c(self.hmul(self.c[x], self.c[y])) for y in self.elems}
                  for x in self.elems}
        # the a-function: greatest exponent occurring in some h_{x,y,z}
        self.a = {z: 0 for z in self.elems}
        for x in self.elems:
            for y in self.elems:
                for z, q in self.h[x][y].items():
                    self.a[z] = max(self.a[z], max(q))
        # gamma, the leading term of p_{1,z}, the set D
        self.lead = {}
        for z in self.elems:
            p1z = self.c[z].get(self.e, {})
            if p1z:
                d = -max(p1z)
                assert d >= 0
                self.lead[z] = (d, p1z[-d])
        self.D = [z for z in self.elems if z in self.lead and self.lead[z][0] == self.a[z]]
        # arrows and preorders
        n = len(self.elems)
        idx = {w: k for k, w in enumerate(self.elems)}
        S = [self.mul(self.e, s) for s in self.gens]
        arrow_l = [[False] * n for _ in range(n)]
        arrow_r = [[False] * n for _ in range(n)]
        for w2 in self.elems:
            for s in S:
                for w in self.h[s][w2]:          # c_w occurs in c_s c_{w2}:  w <-_L w2
                    arrow_l[idx[w]][idx[w2]] = True
                for w in self.h[w2][s]:          # c_w occurs in c_{w2} c_s:  w <-_R w2
                    arrow_r[idx[w]][idx[w2]] = True
        self.arrow_l = lambda w, w2: arrow_l[idx[w]][idx[w2]]
        self.arrow_r = lambda w, w2: arrow_r[idx[w]][idx[w2]]

        def closure(step):
            m = [[i == j or step[i][j] for j in range(n)] for i in range(n)]
            for k in range(n):
                for i in range(n):
                    if m[i][k]:
                        row_i, row_k = m[i], m[k]
                        for j in range(n):
                            if row_k[j]:
                                row_i[j] = True
            return m

        le_l = closure(arrow_l)
        le_r = closure(arrow_r)
        le_lr = closure([[arrow_l[i][j] or arrow_r[i][j] for j in range(n)] for i in range(n)])
        self.le_l = lambda w, w2: le_l[idx[w]][idx[w2]]
        self.le_r = lambda w, w2: le_r[idx[w]][idx[w2]]
        self.le_lr = lambda w, w2: le_lr[idx[w]][idx[w2]]
        self.eqv_l = lambda w, w2: self.le_l(w, w2) and self.le_l(w2, w)
        self.eqv_r = lambda w, w2: self.le_r(w, w2) and self.le_r(w2, w)
        self.eqv_lr = lambda w, w2: self.le_lr(w, w2) and self.le_lr(w2, w)

    def hc(self, x, y, z):
        return self.h[x][y].get(z, {})

    def gamma(self, x, y, z):
        zi = self.inv[z]
        return self.hc(x, y, zi).get(self.a[zi], 0)


def self_elem(z, b):
    return {z: b} if b else {}


# ---------------------------------------------------------------- the statements


def statements(G, with_p15=True):
    W, a, inv, D = G.elems, G.a, G.inv, G.D
    g = G.gamma
    res = {}
    res["HasLeadingTerms"] = all(z in G.lead for z in W)
    res["P1"] = all(a[z] <= G.lead[z][0] for z in W if z in G.lead)
    res["P2"] = all(x == inv[y] for d in D for x in W for y in W if g(x, y, d) != 0)
    res["P3"] = all(sum(1 for d in D if g(inv[y], y, d) != 0) == 1 for y in W)
    res["P4"] = all(a[z] <= a[z2] for z in W for z2 in W if G.le_lr(z2, z))
    res["P5"] = all(g(inv[y], y, d) == G.lead[d][1] and G.lead[d][1] in (1, -1)
                    for d in D for y in W if g(inv[y], y, d) != 0)
    res["P6"] = all(G.mul(d, d) == G.e for d in D)
    res["P7"] = all(g(x, y, z) == g(y, z, x) for x in W for y in W for z in W)
    res["P8"] = all(G.eqv_l(x, inv[y]) and G.eqv_l(y, inv[z]) and G.eqv_l(z, inv[x])
                    for x in W for y in W for z in W if g(x, y, z) != 0)
    res["P9"] = all(G.eqv_l(z2, z) for z in W for z2 in W if G.le_l(z2, z) and a[z2] == a[z])
    res["P10"] = all(G.eqv_r(z2, z) for z in W for z2 in W if G.le_r(z2, z) and a[z2] == a[z])
    res["P11"] = all(G.eqv_lr(z2, z) for z in W for z2 in W if G.le_lr(z2, z) and a[z2] == a[z])
    res["P13"] = (all(sum(1 for d in D if G.eqv_l(d, x)) == 1 for x in W)
                  and all(g(inv[x], x, d) != 0 for x in W for d in D if G.eqv_l(d, x)))
    res["P14"] = all(G.eqv_lr(z, inv[z]) for z in W)
    bad_ptilde = [(x, y, z, z2)
                  for x in W for y in W for z in W if g(x, y, inv[z]) != 0
                  for z2 in W if G.arrow_l(z2, z)
                  and not any(G.hc(x2, y, z2).get(a[z], 0) != 0 for x2 in W)]
    res["Ptilde"] = bad_ptilde
    def p15(require_equal_a):
        """The identity of P15, as the equality of the coefficients of v'^m for every m."""
        ok, count = True, 0
        for x, x2, y, w in itertools.product(W, repeat=4):
            if require_equal_a and a[w] != a[y]:
                continue
            left_terms = [(G.h[w][x2][y1], G.hc(x, y1, y)) for y1 in G.h[w][x2]]
            right_terms = [(G.hc(y1, x2, y), G.h[x][w][y1]) for y1 in G.h[x][w]]
            exps = {m for q, _ in left_terms for m in q} | {m for q, _ in right_terms for m in q}
            for m in exps:
                lhs, rhs = {}, {}
                for q, r in left_terms:
                    if m in q:
                        lhs = padd(lhs, {e: q[m] * k for e, k in r.items()})
                for q, r in right_terms:
                    if m in q:
                        rhs = padd(rhs, {e: q[m] * k for e, k in r.items()})
                count += 1
                if lhs != rhs:
                    ok = False
        return ok, count

    if with_p15:
        res["P15"], res["_p15_count"] = p15(True)
        res["control: P15 without a(w) = a(y)"] = p15(False)[0]
    # controls: wrong variants, expected to fail on groups with more than one generator
    res["control: P4 reversed"] = all(a[z2] <= a[z] for z in W for z2 in W if G.le_lr(z2, z))
    res["control: gamma(x,y,z) = gamma(y,x,z)"] = all(
        g(x, y, z) == g(y, x, z) for x in W for y in W for z in W)
    res["control: P8 without inverses"] = all(
        G.eqv_l(x, y) and G.eqv_l(y, z) and G.eqv_l(z, x)
        for x in W for y in W for z in W if g(x, y, z) != 0)
    return res


def facts(G):
    """The statements of Part A of `Challenge/Deductions.lean` (facts of Lusztig's book), with
    the names they have there."""
    W, a, inv = G.elems, G.a, G.inv
    S = list(G.gens)
    weight = {w: sum(G.weights[i] for i in G.word[w]) for w in W}   # L(w)
    res = {}
    res["klData_h_inv"] = all(G.hc(x, y, z) == G.hc(inv[y], inv[x], inv[z])
                              for x in W for y in W for z in W)
    res["klData_le_of_h_ne_zero"] = all(G.le_r(z, x) and G.le_l(z, y)
                                        for x in W for y in W for z in G.h[x][y])
    res["klData_leL_inv"] = all(G.le_l(w, w2) == G.le_r(inv[w], inv[w2]) for w in W for w2 in W)
    res["klData_leLR_inv"] = all(G.le_lr(w, w2) == G.le_lr(inv[w], inv[w2])
                                 for w in W for w2 in W)
    res["klData_a_one"] = a[G.e] == 0
    res["klData_a_pos"] = all(any(L <= a[z] for L in G.weights) for z in W if z != G.e)
    w0 = W[-1]
    res["klData_a_longest"] = a[w0] == weight[w0] and all(a[w] < weight[w0] for w in W if w != w0)
    res["klData_a_inv"] = all(a[inv[z]] == a[z] for z in W)
    res["klData_gamma_inv"] = all(G.gamma(x, y, z) == G.gamma(inv[y], inv[x], inv[z])
                                  for x in W for y in W for z in W)
    res["klData_hasLeadingTerms"] = all(z in G.lead for z in W)
    res["klData_leading_inv"] = all(G.lead[inv[z]] == G.lead[z] for z in W)
    res["klData_leading_le"] = all(0 < G.lead[z][0] <= weight[z] for z in W if z != G.e)
    ok = True
    for x in W:
        for y in W:
            total = {}
            for z, q in G.h[x][y].items():
                total = padd(total, pmul(q, G.c[z].get(G.e, {})))
            if G.mul(x, y) == G.e:
                total = padd(total, ONE, -1)
            ok = ok and all(e < 0 for e in total)
    res["klData_trace"] = ok
    return res


def check_p12(G, make):
    """P12: the a-function of every standard parabolic subgroup is the restriction of a."""
    ok = True
    r = len(G.gens)
    for k in range(1, r):
        for I in itertools.combinations(range(r), k):
            P = make([G.gens[i] for i in I], [G.weights[i] for i in I])
            # the elements of P are the same permutations, so the embedding is the identity
            ok = ok and all(P.a[y] == G.a[y] for y in P.elems)
    return ok


# ---------------------------------------------------------------- the groups


def transposition(n, i):
    p = list(range(n))
    p[i], p[i + 1] = p[i + 1], p[i]
    return tuple(p)


def symmetric(n):
    return [transposition(n, i) for i in range(n - 1)]


def dihedral(m):
    """I_2(m), m >= 3, acting on the m vertices of a regular m-gon."""
    return [tuple((-i) % m for i in range(m)), tuple((1 - i) % m for i in range(m))]


def main():
    quick = "--quick" in sys.argv
    cases = [
        ("A1, L = 1", symmetric(2), [1]),
        ("A1, L = 3", symmetric(2), [3]),
        ("A1 x A1, L = (1, 2)", [(1, 0, 2, 3), (0, 1, 3, 2)], [1, 2]),
        ("A2, L = (1, 1)", symmetric(3), [1, 1]),
        ("B2, L = (1, 1)", dihedral(4), [1, 1]),
        ("B2, L = (1, 2)", dihedral(4), [1, 2]),
        ("B2, L = (2, 1)", dihedral(4), [2, 1]),
        ("B2, L = (1, 3)", dihedral(4), [1, 3]),
        ("B2, L = (2, 3)", dihedral(4), [2, 3]),
        ("I2(5), L = (1, 1)", dihedral(5), [1, 1]),
        ("G2, L = (1, 1)", dihedral(6), [1, 1]),
        ("G2, L = (1, 2)", dihedral(6), [1, 2]),
        ("G2, L = (3, 1)", dihedral(6), [3, 1]),
        ("G2, L = (2, 3)", dihedral(6), [2, 3]),
    ]
    if not quick:
        cases.append(("A3, L = (1, 1, 1)", symmetric(4), [1, 1, 1]))
        # B3 as signed permutations of {1, 2, 3, -1, -2, -3}: t changes the sign of 1
        b3 = [(3, 1, 2, 0, 4, 5), (1, 0, 2, 4, 3, 5), (0, 2, 1, 3, 5, 4)]
        for weights in ([1, 1, 1], [2, 1, 1], [1, 2, 2], [3, 1, 1], [3, 2, 2], [5, 2, 2]):
            cases.append((f"B3, L = {tuple(weights)}", b3, weights))
    all_ok = True
    for name, gens, weights in cases:
        G = Group(name, gens, weights)
        res = statements(G, with_p15=True)
        bad_ptilde = res.pop("Ptilde")
        p15_count = res.pop("_p15_count", 0)
        if len(gens) > 1:
            res["P12"] = check_p12(G, lambda gs, ws: Group("parabolic", gs, ws))
        good = [k for k, v in res.items() if not k.startswith("control") and v]
        bad = [k for k, v in res.items() if not k.startswith("control") and not v]
        controls = {k: v for k, v in res.items() if k.startswith("control")}
        all_ok = all_ok and not bad
        a_values = sorted(set(G.a.values()))
        letters = "stu" if not name.startswith("B3") else "tsu"
        nm = {w: "".join(letters[i] for i in G.word[w]) or "1" for w in G.elems}
        print(f"{name}: |W| = {len(G.elems)}, a takes the values {a_values}, |D| = {len(G.D)}")
        print(f"  hold: {', '.join(good)}  ({p15_count} coefficient identities in P15)")
        if bad:
            print(f"  FAIL: {', '.join(bad)}")
        if bad_ptilde:
            x, y, z, z2 = bad_ptilde[0]
            print(f"  P~ fails ({len(bad_ptilde)} quadruples), e.g. (x, y, z, z') = "
                  f"({nm[x]}, {nm[y]}, {nm[z]}, {nm[z2]}) with a(z) = {G.a[z]}, a(z') = {G.a[z2]}")
        else:
            print("  P~ holds")
        print("  " + "; ".join(f"{k}: {'holds' if v else 'fails'}" for k, v in controls.items()))
        fact_res = facts(G)
        bad_facts = [k for k, v in fact_res.items() if not v]
        all_ok = all_ok and not bad_facts
        print("  facts of the book (Challenge/Deductions.lean, part A): "
              + ("all hold" if not bad_facts else "FAIL: " + ", ".join(bad_facts)))
    print("P1-P15 AND THE FACTS HOLD IN ALL CASES" if all_ok else "SOMETHING FAILS")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
