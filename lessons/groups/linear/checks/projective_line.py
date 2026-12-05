"""Checks of the concrete claims in 06-projective-line.md.

Run from the cluster directory: python3 checks/projective_line.py
Needs sympy. Fields are built with exact arithmetic as in the cluster's conventions:
F_p as integers mod p, F_4 = F_2[w]/(w^2 + w + 1), F_8 = F_2[t]/(t^3 + t + 1),
F_9 = F_3[i]/(i^2 + 1). An element of F_{p^k} is stored as the integer whose base-p
digits (lowest first) are its coefficients, so in F_4 the element w is 2 and w^2 = w + 1
is 3, and in F_9 the element i is 3. A point of P^1(F_q) is an element z of F_q (meaning
<(z, 1)>) or the number q (meaning infinity = <(1, 0)>). A 2 x 2 matrix with rows (a, b),
(c, d) is the tuple (a, b, c, d). An element of PGL_2(F_q) is stored as the permutation of
P^1(F_q) it induces, a tuple listing the images of 0, 1, ..., q - 1, infinity.
"""
from itertools import product, permutations
from math import gcd

from sympy import symbols, simplify, cancel, together, Matrix, eye, solve


# --- finite fields ------------------------------------------------------------------
class Field:
    def __init__(self, p, k=1, modulus=None):
        """modulus: the coefficients m_0, ..., m_{k-1} of the monic polynomial x^k + ... + m_0."""
        self.p, self.k, self.q = p, k, p ** k
        q = self.q

        def digits(a):
            return [(a // p ** i) % p for i in range(k)]

        def number(ds):
            return sum(d * p ** i for i, d in enumerate(ds))

        def pmul(a, b):
            c = [0] * (2 * k - 1)
            for i, x in enumerate(digits(a)):
                for j, y in enumerate(digits(b)):
                    c[i + j] += x * y
            for d in range(2 * k - 2, k - 1, -1):
                t, c[d] = c[d], 0
                for i, m in enumerate(modulus or [0]):
                    c[d - k + i] -= t * m
            return number([x % p for x in c[:k]])

        self.add = [[number([(x + y) % p for x, y in zip(digits(a), digits(b))]) for b in range(q)] for a in range(q)]
        self.mul = [[pmul(a, b) for b in range(q)] for a in range(q)]
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0) for a in range(q)]
        self.inv = [None] + [next(b for b in range(q) if self.mul[a][b] == 1) for a in range(1, q)]
        for a, b, c in product(range(q), repeat=3):
            assert self.mul[a][self.add[b][c]] == self.add[self.mul[a][b]][self.mul[a][c]]
            assert self.mul[a][self.mul[b][c]] == self.mul[self.mul[a][b]][c]

    def sub(self, a, b):
        return self.add[a][self.neg[b]]

    def div(self, a, b):
        return self.mul[a][self.inv[b]]

    def squares(self):
        return {self.mul[a][a] for a in range(1, self.q)}


F = {2: Field(2), 3: Field(3), 5: Field(5), 7: Field(7), 13: Field(13),
     4: Field(2, 2, [1, 1]), 8: Field(2, 3, [1, 1, 0]), 9: Field(3, 2, [1, 0]),
     49: Field(7, 2, [1, 0])}  # F_49 = F_7[x]/(x^2 + 1), used only for Exercises 16 and 17
W, W2 = 2, 3  # w and w^2 in F_4
assert F[4].mul[W][W] == W2 and F[4].add[W][1] == W2 and F[4].mul[W2][W2] == W
assert F[9].mul[3][3] == F[9].neg[1]  # i^2 = -1 in F_9


def done(unit):
    print("ok", unit)


# --- matrices, the projective line, PGL_2 -------------------------------------------
def det(f, m):
    a, b, c, d = m
    return f.sub(f.mul[a][d], f.mul[b][c])


def mmul(f, m, n):
    a, b, c, d = m
    e, g, h, k = n
    A, M = f.add, f.mul
    return (A[M[a][e]][M[b][h]], A[M[a][g]][M[b][k]], A[M[c][e]][M[d][h]], A[M[c][g]][M[d][k]])


def mob(f, m):
    """The permutation of P^1(F) induced by m, by the formula of the definition."""
    a, b, c, d = m
    q = f.q
    out = []
    for z in range(q + 1):
        if z == q:
            out.append(q if c == 0 else f.div(a, c))
        else:
            num, den = f.add[f.mul[a][z]][b], f.add[f.mul[c][z]][d]
            out.append(q if den == 0 else f.div(num, den))
    return tuple(out)


def line_of(f, v):
    """The coordinate of the line spanned by the non-zero vector v."""
    x, y = v
    return f.q if y == 0 else f.div(x, y)


def act_on_line(f, m, z):
    a, b, c, d = m
    v = (1, 0) if z == f.q else (z, 1)
    w = (f.add[f.mul[a][v[0]]][f.mul[b][v[1]]], f.add[f.mul[c][v[0]]][f.mul[d][v[1]]])
    assert w != (0, 0)
    return line_of(f, w)


def compose(s, t):
    """s after t."""
    return tuple(s[x] for x in t)


def inverse(s):
    out = [None] * len(s)
    for i, x in enumerate(s):
        out[x] = i
    return tuple(out)


def cycles(s):
    seen, out = set(), []
    for x in range(len(s)):
        if x not in seen:
            c, y = [], x
            while y not in seen:
                seen.add(y)
                c.append(y)
                y = s[y]
            out.append(tuple(c))
    return out


def cycle_type(s):
    return tuple(sorted((len(c) for c in cycles(s)), reverse=True))


def order(s):
    n, t = 1, s
    while t != tuple(range(len(s))):
        t, n = compose(s, t), n + 1
    return n


def fixed(s):
    return [x for x in range(len(s)) if s[x] == x]


def sign(s):
    return (-1) ** sum(len(c) - 1 for c in cycles(s))


GLs, PGL, SLimg = {}, {}, {}
for q in (2, 3, 4, 5, 7, 8, 9):
    f = F[q]
    GLs[q] = [m for m in product(range(q), repeat=4) if det(f, m)]
    reps = {}
    for m in GLs[q]:
        reps.setdefault(mob(f, m), []).append(m)
    PGL[q] = reps
    SLimg[q] = {mob(f, m) for m in GLs[q] if det(f, m) == 1}


def rep(q, g):
    return PGL[q][g][0]


def delta_is_square(q, g):
    f = F[q]
    return det(f, rep(q, g)) in f.squares()


def by_name(q, m):
    return mob(F[q], m)


# --- grp.linear.projective-line-action (instances) ----------------------------------
for q in (2, 3, 4, 5, 7):
    f = F[q]
    for m in GLs[q]:
        assert mob(f, m) == tuple(act_on_line(f, m, z) for z in range(q + 1))
    kernel = [m for m in GLs[q] if mob(f, m) == tuple(range(q + 1))]
    assert sorted(kernel) == sorted((a, 0, 0, a) for a in range(1, q))
    sample = GLs[q] if q <= 3 else GLs[q][::7]
    for m in sample:
        for n in GLs[q][::11]:
            assert mob(f, mmul(f, m, n)) == compose(mob(f, m), mob(f, n))
    assert all(len(v) == q - 1 for v in PGL[q].values())
done("grp.linear.projective-line-action (instances: formula = action on lines, kernel, products; q = 2, 3, 4, 5, 7)")

# --- grp.linear.pgl2-sharply-three-transitive (instances) ---------------------------
def triples(q):
    return [t for t in product(range(q + 1), repeat=3) if len(set(t)) == 3]


for q in PGL:
    INF = q
    images = [(g[INF], g[0], g[1]) for g in PGL[q]]
    assert len(set(images)) == len(images) == len(triples(q)) == (q + 1) * q * (q - 1)
    assert len(PGL[q]) == (q + 1) * q * (q - 1) == len(GLs[q]) // (q - 1)


def cr(f, z1, z2, z3, z4):
    """The cross-ratio formula, with the two factors containing infinity deleted."""
    q = f.q
    num = [(z4, z2), (z3, z1)]
    den = [(z4, z1), (z3, z2)]
    num = [f.sub(x, y) for x, y in num if q not in (x, y)]
    den = [f.sub(x, y) for x, y in den if q not in (x, y)]
    n, d = 1, 1
    for x in num:
        n = f.mul[n][x]
    for x in den:
        d = f.mul[d][x]
    assert (n, d) != (0, 0)
    return q if d == 0 else f.div(n, d)


for q in (3, 4, 5, 7):
    f = F[q]
    for z1, z2, z3 in triples(q):
        # the formula, read as a Moebius map; at z1, z2, z3 themselves it gives infinity, 0, 1
        g = tuple({z1: q, z2: 0, z3: 1}.get(z, None) if z in (z1, z2, z3) else cr(f, z1, z2, z3, z)
                  for z in range(q + 1))
        assert g in PGL[q]
x, y1, y2, y3 = symbols("z z1 z2 z3")
M = Matrix([[y3 - y1, -y2 * (y3 - y1)], [y3 - y2, -y1 * (y3 - y2)]])
assert simplify(M.det() - (y3 - y1) * (y3 - y2) * (y2 - y1)) == 0
expr = (x - y2) * (y3 - y1) / ((x - y1) * (y3 - y2))
assert simplify(expr - (M[0, 0] * x + M[0, 1]) / (M[1, 0] * x + M[1, 1])) == 0
assert expr.subs(x, y2) == 0 and simplify(expr.subs(x, y3)) == 1
done("grp.linear.pgl2-sharply-three-transitive (instances q = 2, 3, 4, 5, 7, 8, 9; formula symbolically and with infinity in each place for q <= 7)")

# --- grp.linear.stabilisers-on-the-line (instances) ---------------------------------
for q in PGL:
    f, INF = F[q], q
    stab = {g for g in PGL[q] if g[INF] == INF}
    affine = {mob(f, (a, b, 0, 1)) for a in range(1, q) for b in range(q)}
    assert stab == affine and len(stab) == q * (q - 1)
    stab2 = {g for g in stab if g[0] == 0}
    assert stab2 == {mob(f, (a, 0, 0, 1)) for a in range(1, q)} and len(stab2) == q - 1
    assert [g for g in stab2 if g[1] == 1] == [tuple(range(q + 1))]
done("grp.linear.stabilisers-on-the-line (instances q = 2, 3, 4, 5, 7, 8, 9)")

# --- grp.linear.psl2-two-transitive (instances) -------------------------------------
for q in PGL:
    INF = q
    H = SLimg[q]
    assert len(H) == q * (q * q - 1) // gcd(2, q - 1)
    assert {(h[INF], h[0]) for h in H} == {(a, b) for a in range(q + 1) for b in range(q + 1) if a != b}
    std = (INF, 0, 1)
    orbit_of = {}
    for t in triples(q):
        g = next(g for g in PGL[q] if (g[INF], g[0], g[1]) == t)
        orbit_of[t] = delta_is_square(q, g)
        assert (g in H) == delta_is_square(q, g)
    n_orbits = len(set(orbit_of.values()))
    assert n_orbits == (1 if q % 2 == 0 else 2)
    assert all(list(orbit_of.values()).count(v) == len(triples(q)) // n_orbits for v in set(orbit_of.values()))
    # the H-orbit of the standard triple is exactly the triples with square delta
    orb = {(h[INF], h[0], h[1]) for h in H}
    assert orb == {t for t, v in orbit_of.items() if v}
done("grp.linear.psl2-two-transitive (instances q = 2, 3, 4, 5, 7, 8, 9)")

# --- grp.linear.cross-ratio (instances) ---------------------------------------------
for q in (3, 4, 5, 7):
    f, INF = F[q], q
    quads = [t for t in product(range(q + 1), repeat=4) if len(set(t)) == 4]
    for t in quads:
        n = tuple(cr(f, t[0], t[1], t[2], z) for z in range(q + 1))
        assert n[t[3]] == cr(f, *t) and cr(f, *t) not in (0, 1, INF)
    remaining, orbits = set(quads), []
    while remaining:
        t = remaining.pop()
        o = {tuple(g[z] for z in t) for g in PGL[q]}
        assert len(o) == len(PGL[q])  # trivial stabiliser
        remaining -= o
        orbits.append(o)
        assert len({cr(f, *s) for s in o}) == 1
    assert len(orbits) == q - 2 and len({cr(f, *next(iter(o))) for o in orbits}) == q - 2
    assert all(cr(f, INF, 0, 1, lam) == lam for lam in range(2, q))
done("grp.linear.cross-ratio (instances q = 3, 4, 5, 7, all placements of infinity)")

# --- grp.linear.fixed-points-of-mobius-maps (instances) -----------------------------
for q in PGL:
    f, INF = F[q], q
    for g, ms in PGL[q].items():
        m = ms[0]
        a, b, c, d = m
        nfix = len(fixed(g))
        eig = [z for z in range(q + 1) if act_on_line(f, m, z) == z]
        assert eig == fixed(g)
        t, dl = f.add[a][d], det(f, m)
        roots = [x for x in range(q) if f.add[f.sub(f.mul[x][x], f.mul[t][x])][dl] == 0]
        poly = [z for z in range(q) if f.sub(f.add[f.mul[c][f.mul[z][z]]][f.mul[f.sub(d, a)][z]], b) == 0]
        assert poly + ([INF] if c == 0 else []) == fixed(g)
        if g == tuple(range(q + 1)):
            continue
        assert nfix <= 2
        if len(roots) == 2:
            assert nfix == 2
        elif len(roots) == 1:
            assert nfix == 1
            if q <= 4:  # no matrix representing g is diagonalisable over F
                for P in GLs[q]:
                    Pinv = next(n for n in GLs[q] if mmul(f, P, n) == (1, 0, 0, 1))
                    conj = mmul(f, mmul(f, P, m), Pinv)
                    assert not (conj[1] == 0 and conj[2] == 0)
        else:
            assert nfix == 0
        if q % 2:
            D = f.sub(f.mul[t][t], f.mul[4 % f.p][dl])
            expect = 1 if D == 0 else (2 if D in f.squares() else 0)
            assert nfix == expect
done("grp.linear.fixed-points-of-mobius-maps (instances q = 2, 3, 4, 5, 7, 8, 9)")

# --- grp.linear.pair-four-points-and-five-points -------------------------------------
assert len(PGL[3]) == 24 and set(PGL[3]) == set(permutations(range(4)))
f = F[3]
assert by_name(3, (1, 1, 0, 1)) == (1, 2, 0, 3)          # z -> z + 1: (0 1 2)
assert by_name(3, (2, 0, 0, 1)) == (0, 2, 1, 3)          # z -> 2z: (1 2)
assert by_name(3, (2, 1, 0, 1)) == (1, 0, 2, 3)          # z -> 1 - z = 2z + 1: (0 1)
assert len(PGL[4]) == 60
assert not any(len(fixed(g)) == 3 for g in PGL[4])       # no transposition of five points
cands = [g for g in PGL[4] if (g[0], g[1], g[4]) == (1, 0, 4)]
assert cands == [by_name(4, (1, 1, 0, 1))] and cands[0][W] == W2
assert len(triples(3)) == 24 and len(triples(4)) == 60
done("grp.linear.pair-four-points-and-five-points")

# --- grp.linear.eg-lines-over-f2-and-f3 ----------------------------------------------
INF = 2
assert set(PGL[2]) == set(permutations(range(3)))
assert by_name(2, (1, 1, 0, 1)) == (1, 0, INF)           # z -> z + 1 fixes infinity
assert by_name(2, (0, 1, 1, 0)) == (INF, 1, 0)           # z -> 1/z fixes 1
assert by_name(2, (1, 0, 1, 1)) == (0, INF, 1)           # z -> z/(z + 1) fixes 0
assert by_name(2, (0, 1, 1, 1)) == (1, INF, 0)           # z -> 1/(z + 1): inf -> 0 -> 1 -> inf
assert by_name(2, (1, 1, 1, 0)) == (INF, 0, 1)           # z -> (z + 1)/z: the inverse 3-cycle
table = {}
for g in PGL[3]:
    key = (len(fixed(g)), cycle_type(g))
    table[key] = table.get(key, 0) + 1
assert table == {(4, (1, 1, 1, 1)): 1, (2, (2, 1, 1)): 6, (1, (3, 1)): 8, (0, (2, 2)): 3, (0, (4,)): 6}
two = [frozenset(fixed(g)) for g in PGL[3] if len(fixed(g)) == 2]
assert len(set(two)) == 6                                  # one for each of the six pairs of points
one = [fixed(g)[0] for g in PGL[3] if len(fixed(g)) == 1]
assert sorted(one) == sorted([0, 1, 2, 3] * 2)             # two for each point
assert {g for g in PGL[3] if fixed(g) == [3]} == {by_name(3, (1, 1, 0, 1)), by_name(3, (1, 2, 0, 1))}  # z -> z +- 1
INF = 3
assert by_name(3, (0, 2, 1, 0)) == (INF, 2, 1, 0)        # z -> 2/z = (0 inf)(1 2)
g = by_name(3, (1, 1, 2, 1))                             # z -> (z + 1)/(2z + 1)
assert g == (1, INF, 0, 2) and cycles(g) == [(0, 1, 3, 2)]  # (0 1 inf 2)
done("grp.linear.eg-lines-over-f2-and-f3")

# --- grp.linear.eg-cycle-types-on-p1-f5 ---------------------------------------------
f, INF = F[5], 5
rows = [((1, 1, 0, 1), 0, [(0, 1, 2, 3, 4)], [INF], 5),
        ((2, 0, 0, 1), 1, [(1, 2, 4, 3)], [0, INF], 4),
        ((0, 4, 1, 0), 1, [(0, INF), (1, 4)], [2, 3], 2),
        ((0, 1, 1, 1), 0, [(INF, 0, 1, 3, 4)], [2], 5)]
for m, D, cyc, fx, o in rows:
    g = mob(f, m)
    t = f.add[m[0]][m[3]]
    assert f.sub(f.mul[t][t], f.mul[4][det(f, m)]) == D
    assert fixed(g) == sorted(fx) and order(g) == o
    nontriv = [c for c in cycles(g) if len(c) > 1]
    assert {frozenset(c) for c in nontriv} == {frozenset(c) for c in cyc}
    for c in cyc:  # the cyclic order as written
        for i in range(len(c)):
            assert g[c[i]] == c[(i + 1) % len(c)]
    assert all(len(c) == o for c in nontriv)
assert f.squares() == {1, 4}
assert all((z * z + z - 1 - (z - 2) ** 2) % 5 == 0 for z in range(5)) and (1 + 4) % 5 == 0
assert [z for z in range(5) if (z * z + 1) % 5 == 0] == [2, 3]
done("grp.linear.eg-cycle-types-on-p1-f5")

# --- grp.linear.eg-six-values-of-the-cross-ratio ------------------------------------
z = symbols("z1:5")
lam = symbols("lam")


def crs(a, b, c, d):
    return (d - b) * (c - a) / ((d - a) * (c - b))


L = crs(*z)
funcs = {"lam": lam, "1/lam": 1 / lam, "1-lam": 1 - lam, "1/(1-lam)": 1 / (1 - lam),
         "(lam-1)/lam": (lam - 1) / lam, "lam/(lam-1)": lam / (lam - 1)}


def pcomp(s, t):  # permutations of {0, 1, 2, 3} as tuples; s after t
    return tuple(s[t[i]] for i in range(4))


f_of = {}
for s in permutations(range(4)):
    sinv = inverse(s)
    new = crs(*[z[sinv[i]] for i in range(4)])
    hits = [k for k, e in funcs.items() if cancel(new - e.subs(lam, L)) == 0]
    assert len(hits) == 1
    f_of[s] = hits[0]


def P(*cyc):  # a permutation of {1, 2, 3, 4} given by disjoint cycles, as a tuple on {0, 1, 2, 3}
    t = list(range(4))
    for c in cyc:
        for i in range(len(c)):
            t[c[i] - 1] = c[(i + 1) % len(c)] - 1
    return tuple(t)


V4 = {P(), P((1, 2), (3, 4)), P((1, 3), (2, 4)), P((1, 4), (2, 3))}
assert {s for s, k in f_of.items() if k == "lam"} == V4
for s0, k in [(P((1, 2)), "1/lam"), (P((2, 3)), "1-lam"), (P((1, 3)), "lam/(lam-1)"),
              (P((1, 2, 3)), "1/(1-lam)"), (P((1, 3, 2)), "(lam-1)/lam")]:
    assert {f_of[pcomp(s0, v)] for v in V4} == {k}
for s in f_of:
    for t in f_of:
        lhs = funcs[f_of[pcomp(s, t)]]
        rhs = funcs[f_of[s]].subs(lam, funcs[f_of[t]])
        assert cancel(together(lhs - rhs)) == 0
swap23 = (z[3] - z[2]) * (z[1] - z[0]) / ((z[3] - z[0]) * (z[1] - z[2]))
assert cancel(swap23 - (1 - L)) == 0
assert cancel((z[3] - z[0]) * (z[2] - z[1]) - (z[3] - z[1]) * (z[2] - z[0]) - (z[3] - z[2]) * (z[0] - z[1])) == 0
perms_of_three = set()
for k, e in funcs.items():
    num, den = cancel(e).as_numer_denom()
    def val(v):
        if v == "inf":
            dn, dd = num.as_poly(lam).degree(), den.as_poly(lam).degree()
            if dn > dd:
                return "inf"
            if dn < dd:
                return 0
            return num.as_poly(lam).LC() / den.as_poly(lam).LC()
        nv, dv = num.subs(lam, v), den.subs(lam, v)
        return "inf" if dv == 0 else nv / dv
    perms_of_three.add(tuple(val(v) for v in (0, 1, "inf")))
assert len(perms_of_three) == 6 and all(set(p) == {0, 1, "inf"} for p in perms_of_three)
done("grp.linear.eg-six-values-of-the-cross-ratio")

# --- grp.linear.eg-real-mobius-maps (identity only; the unit is marked none) ---------
a, b, c, d, zz = symbols("a b c d z")
lhs = (a * zz + b) / (c * zz + d)
step = zz + d / c
step = -1 / step
step = (a * d - b * c) / c ** 2 * step
step = step + a / c
assert cancel(lhs - step) == 0
assert solve(zz ** 2 + 1, zz) and all(not s.is_real for s in solve(zz ** 2 + 1, zz))
gens = [mob(F[7], (1, 1, 0, 1)), mob(F[7], (3, 0, 0, 1)), mob(F[7], (0, 6, 1, 0))]
grp, frontier = {tuple(range(8))}, [tuple(range(8))]
while frontier:
    new = []
    for h in frontier:
        for g in gens:
            k = compose(g, h)
            if k not in grp:
                grp.add(k)
                new.append(k)
    frontier = new
assert len(grp) == 336
print("ok grp.linear.eg-real-mobius-maps (instance: the identity symbolically, generation of PGL_2(F_7))")

# --- grp.linear.eg-squaring-is-not-mobius --------------------------------------------
f = F[5]
assert f.mul[1][1] == f.mul[4][4] == 1
f, INF = F[4], 4
sq = tuple(f.mul[x][x] for x in range(4)) + (INF,)
assert sorted(sq) == list(range(5)) and fixed(sq) == [0, 1, INF] and sq[W] == W2 and sq[W2] == W
assert sq not in PGL[4]
assert tuple(F[2].mul[x][x] for x in range(2)) + (2,) == (0, 1, 2) == tuple(range(3)) and (0, 1, 2) in PGL[2]
transpositions = [t for t in permutations(range(5)) if len(fixed(t)) == 3]
assert len(transpositions) == 10 and not any(t in PGL[4] for t in transpositions)
assert set(solve(zz ** 3 - zz, zz)) == {-1, 0, 1}
done("grp.linear.eg-squaring-is-not-mobius")

# --- false statements ----------------------------------------------------------------
INF = 3
H3 = SLimg[3]
assert len(H3) == 12 and len(triples(3)) == 24
cands = [g for g in PGL[3] if (g[0], g[1], g[INF]) == (0, 2, INF)]
assert cands == [by_name(3, (2, 0, 0, 1))] and det(F[3], (2, 0, 0, 1)) == 2 and 2 not in F[3].squares()
assert cands[0] not in H3
for q in (3, 5, 7, 9):
    assert 2 * len(SLimg[q]) == len(triples(q))
for q in (2, 4, 8):  # for even q the statement holds: PSL_2 = PGL_2, sharply 3-transitive
    INF = q
    assert SLimg[q] == set(PGL[q]) and {(h[INF], h[0], h[1]) for h in SLimg[q]} == set(triples(q))
    assert len(SLimg[q]) == len(triples(q))
done("grp.linear.false-psl2-three-transitive")

assert len(PGL[4]) == 60 and len([t for t in product(range(5), repeat=4) if len(set(t)) == 4]) == 120
assert cr(F[4], 4, 0, 1, W) == W and cr(F[4], 4, 0, 1, W2) == W2
assert len({tuple(g[x] for x in (0, 1, 2, 3)) for g in PGL[3]}) == 24
done("grp.linear.false-pgl2-four-transitive")

g = by_name(2, (0, 1, 1, 1))
assert fixed(g) == [] and cycles(g) == [(0, 1, 2)]
assert all((x * x + x + 1) % 2 for x in range(2))
assert all(not s.is_real for s in solve(zz ** 2 + 1, zz))
done("grp.linear.false-every-mobius-map-has-a-fixed-point")

f = F[5]
for nu in range(1, 5):
    m = (nu, nu, 0, nu)
    assert fixed(mob(f, m)) == [5]
    # x^2 - 2 nu x + nu^2 = (x - nu)^2
    assert f.add[nu][nu] == f.add[m[0]][m[3]] and det(f, m) == f.mul[nu][nu]
    for Pm in GLs[5]:
        conj = mmul(f, mmul(f, Pm, m), next(n for n in GLs[5] if mmul(f, Pm, n) == (1, 0, 0, 1)))
        assert not (conj[1] == 0 and conj[2] == 0)
done("grp.linear.false-fixing-a-point-means-diagonalisable")

f = F[3]
assert mob(f, (2, 0, 0, 2)) == (0, 1, 2, 3)
for q in (3, 5):
    fq = F[q]
    fixing = [m for m in GLs[q] if (lambda g: (g[q], g[0], g[1]) == (q, 0, 1))(mob(fq, m))]
    assert sorted(fixing) == sorted((a, 0, 0, a) for a in range(1, q))
done("grp.linear.false-three-fixed-lines-means-identity-matrix")

# --- exercises -----------------------------------------------------------------------
f, INF = F[5], 5
g = mob(f, (1, 2, 1, 0))
assert g == (INF, 3, 2, 0, 4, 1) and fixed(g) == [2, 4] and order(g) == 4
assert cycle_type(g) == (4, 1, 1) and [g[INF], g[1], g[3], g[0]] == [1, 3, 0, INF]
assert [z for z in range(5) if (z * z - z - 2) % 5 == 0] == [2, 4] and (1 + 8) % 5 == 4 and 4 in f.squares()
assert [f.inv[x] for x in range(1, 5)] == [1, 3, 2, 4]
f, INF = F[7], 7
g = mob(f, (0, 1, 6, 1))
assert g == (1, INF, 6, 3, 2, 5, 4, 0) and fixed(g) == [3, 5] and order(g) == 3
assert cycle_type(g) == (3, 3, 1, 1)
assert [g[0], g[1], g[INF]] == [1, INF, 0] and [g[2], g[6], g[4]] == [6, 4, 2]
assert [z for z in range(7) if (z * z - z + 1) % 7 == 0] == [3, 5]
done("x.grp.linear.projective-line.01")

f, INF = F[7], 7
g = mob(f, (0, 5, 1, 5))
assert (g[0], g[1], g[2]) == (1, 2, INF)
assert [h for h in PGL[7] if (h[0], h[1], h[2]) == (1, 2, INF)] == [g]
assert mob(f, (0, 1, 3, 1)) == g and all(mob(f, tuple(f.mul[k][x] for x in (0, 5, 1, 5))) == g for k in range(1, 7))
assert mob(f, (2, 5, 1, 0)) == tuple(cr(f, 0, 1, 2, z) for z in range(8))   # n_1 = 2(z - 1)/z
assert mob(f, (1, 5, 1, 6)) == tuple(cr(f, 1, 2, INF, z) for z in range(8))  # n_2 = (z - 2)/(z - 1)
assert compose(inverse(mob(f, (1, 5, 1, 6))), mob(f, (2, 5, 1, 0))) == g
rm = (1 + zz) / (1 - zz)
assert rm.subs(zz, -1) == 0 and rm.subs(zz, 0) == 1 and (1 - zz).subs(zz, 1) == 0 and rm.subs(zz, 3) == -2
done("x.grp.linear.projective-line.02")

f5, f7 = F[5], F[7]
assert 2 not in f5.squares() and f7.mul[3][3] == 2
assert det(f7, (3, 0, 0, 5)) == 1 and mob(f7, (3, 0, 0, 5)) == mob(f7, (2, 0, 0, 1))
assert sorted(m for m in PGL[7][mob(f7, (2, 0, 0, 1))] if det(f7, m) == 1) == [(3, 0, 0, 5), (4, 0, 0, 2)]
assert [nu for nu in range(1, 7) if f7.mul[nu][nu] == 4] == [2, 5]
assert not any((h[0], h[1], h[5]) == (0, 2, 5) for h in SLimg[5])
for q, expect in [(4, [60]), (5, [60, 60]), (7, [168, 168])]:
    INF = q
    rem, sizes = set(triples(q)), []
    while rem:
        t = rem.pop()
        o = {tuple(h[x] for x in t) for h in SLimg[q]}
        rem -= o
        sizes.append(len(o))
    assert sorted(sizes) == expect
done("x.grp.linear.projective-line.05")

f, INF = F[7], 7
G = PGL[7]
st = [g for g in G if g[INF] == INF]
st2 = [g for g in st if g[0] == 0]
assert len(st) == 42 and len(st2) == 6
r = mob(f, (3, 0, 0, 1))
assert order(r) == 6 and [pow(3, i, 7) for i in range(1, 7)] == [3, 2, 6, 4, 5, 1]
setstab = [g for g in G if {g[0], g[INF]} == {0, INF}]
assert len(setstab) == 12
s = mob(f, (0, 1, 1, 0))
assert order(s) == 2 and compose(s, compose(r, s)) == inverse(r)
powers = [tuple(range(8))]
for _ in range(5):
    powers.append(compose(r, powers[-1]))
assert {compose(p, t) for p in powers for t in (tuple(range(8)), s)} == set(setstab)
assert setstab and {g for g in setstab if g[0] == INF} == {mob(f, (0, a, 1, 0)) for a in range(1, 7)}
pairs = {frozenset({g[0], g[INF]}) for g in G}
assert len(pairs) == 28 and 336 // 28 == 12
assert order(mob(f, (5, 0, 0, 1))) == 6 and [a for a in range(1, 7) if order(mob(f, (a, 0, 0, 1))) == 6] == [3, 5]
for q in PGL:  # Where else: the normaliser of the group in (b) is the stabiliser of {0, inf} for q >= 3
    INF = q
    D = {g for g in PGL[q] if g[0] == 0 and g[INF] == INF}
    N = {g for g in PGL[q] if {compose(compose(g, d), inverse(g)) for d in D} == D}
    if q >= 3:
        assert N == {g for g in PGL[q] if {g[0], g[INF]} == {0, INF}} and len(N) == 2 * (q - 1)
    else:
        assert len(D) == 1 and len(N) == 6
done("x.grp.linear.projective-line.06")

f7, INF = F[7], 7
g = mob(f7, (0, 6, 1, 0))
assert fixed(g) == [] and f7.squares() == {1, 2, 4}
A = Matrix([[0, 1], [-1, 1]])
assert A ** 3 == -eye(2)
f5 = F[5]
g = mob(f5, (0, 1, 4, 1))
assert order(g) == 3 and fixed(g) == [] and g[0] == 1
assert {frozenset(c) for c in cycles(g)} == {frozenset({5, 0, 1}), frozenset({2, 4, 3})}
assert g[2] == 4 and g[4] == 3 and g[3] == 2 and g[5] == 0 and g[1] == 5
assert not any(order(h) == 3 and fixed(h) for h in PGL[5])
assert 3 not in f5.squares() and (-3) % 5 == 2 and 2 not in f5.squares()
assert fixed(mob(f7, (0, 3, 1, 0))) == [] and 3 not in f7.squares()       # z -> 3/z in (a)
B = Matrix([[0, -1], [1, 1]])                                               # z -> -1/(z + 1) in (b)
assert B ** 3 == -eye(2) and B != -eye(2) and B.trace() ** 2 - 4 * B.det() == -3
assert all(not s.is_real for s in solve(zz ** 2 + zz + 1, zz))
done("x.grp.linear.projective-line.07")

f, INF = F[7], 7
tab = {}
for g in PGL[7]:
    key = (order(g), cycle_type(g))
    tab[key] = tab.get(key, 0) + 1
assert tab == {(1, (1,) * 8): 1, (2, (2, 2, 2, 1, 1)): 28, (2, (2, 2, 2, 2)): 21, (3, (3, 3, 1, 1)): 56,
               (4, (4, 4)): 42, (6, (6, 1, 1)): 56, (7, (7, 1)): 48, (8, (8,)): 84}
assert sum(tab.values()) == 336 and 336 - 1 - 140 - 48 == 147 and 147 // 7 == 21
# the fixed-point-free elements, through the stabilisers in PGL_2(F_7) of points of F_49 \ F_7
f49 = F[49]
assert all((x * x + 1) % 7 for x in range(7))  # x^2 + 1 is irreducible over F_7, so F_49 is a field
assert f49.mul[7][7] == f49.neg[1]
lift = {}  # permutation of P^1(F_7) -> permutation of P^1(F_49)
for g, ms in PGL[7].items():
    lift[g] = mob(f49, ms[0])
    assert all(mob(f49, m) == lift[g] for m in ms)


def frob7(x):
    y = 1
    for _ in range(7):
        y = f49.mul[y][x]
    return y


assert [x for x in range(49) if frob7(x) == x] == list(range(7))
free = {g for g in PGL[7] if not fixed(g)}
assert len(free) == 147
groups = {}
for zpt in range(7, 49):
    S = frozenset(g for g in PGL[7] if lift[g][zpt] == zpt)
    assert len(S) == 8 and sorted(order(g) for g in S) == [1, 2, 4, 4, 8, 8, 8, 8]
    assert all(lift[g][frob7(zpt)] == frob7(zpt) for g in S) and frob7(zpt) != zpt
    assert S == frozenset(g for g in PGL[7] if lift[g][frob7(zpt)] == frob7(zpt))
    assert all(not fixed(g) for g in S if g != tuple(range(8)))
    groups[S] = zpt
assert len(groups) == 21
gl = list(groups)
assert all(len(gl[i] & gl[j]) == 1 for i in range(21) for j in range(i))
assert set().union(*gl) - {tuple(range(8))} == free
for q in PGL:  # part (c), instances: cycles other than fixed points have length the order
    for g in PGL[q]:
        assert all(len(c) in (1, order(g)) for c in cycles(g))
done("x.grp.linear.projective-line.16 (table and the 21 cyclic groups of order 8 for q = 7; part (c) as instances for q <= 9)")

f, INF = F[5], 5
H = set(PGL[5])
assert len(H) == 120 and 720 // 120 == 6
assert {g[0] for g in H} == set(range(6))
g = mob(f, (2, 0, 0, 1))
assert sign(g) == -1 and cycle_type(g) == (4, 1, 1)
even = {h for h in H if sign(h) == 1}
assert len(even) == 60 and even == SLimg[5]
done("x.grp.linear.projective-line.18")

# --- instances of general claims (these units are marked none) -----------------------
for q in PGL:
    cnt = {0: 0, 1: 0, 2: 0}
    s1 = s2 = 0
    for g in PGL[q]:
        n = len(fixed(g))
        s1, s2 = s1 + n, s2 + n * n
        if g != tuple(range(q + 1)):
            cnt[n] += 1
    assert cnt == {2: (q + 1) * q * (q - 2) // 2, 1: q * q - 1, 0: q * q * (q - 1) // 2}
    assert s1 == len(PGL[q]) and s2 == 2 * len(PGL[q])
print("ok x.grp.linear.projective-line.09 (instances q = 2, 3, 4, 5, 7, 8, 9)")

for q in (3, 5, 7, 9):
    f = F[q]
    inv = [g for g in PGL[q] if order(g) == 2]
    assert len(inv) == q * q
    assert all(f.add[rep(q, g)[0]][rep(q, g)[3]] == 0 for g in inv)
    assert len([g for g in inv if len(fixed(g)) == 2]) == q * (q + 1) // 2
    assert len([g for g in inv if len(fixed(g)) == 0]) == q * (q - 1) // 2
    tr0 = [m for m in GLs[q] if f.add[m[0]][m[3]] == 0]
    assert len(tr0) == q ** 3 - q ** 2
print("ok x.grp.linear.projective-line.10 (instances q = 3, 5, 7, 9)")

for q, special in [(4, {2: [W, W2]}), (5, {3: [2, 3, 4]}), (7, {3: [2, 4, 6], 2: [3, 5]}),
                   (9, {1: [2]}), (13, {3: [12, 2, 7], 2: [4, 10]})]:
    f = F[q]

    def six(l):
        one = 1
        om = f.sub(one, l)
        vals = {l, f.inv[l], om, f.inv[om], f.div(f.sub(l, one), l), f.div(l, f.sub(l, one))}
        return frozenset(vals)

    orbs = {six(l) for l in range(2, q)}
    small = {len(o): sorted(o) for o in orbs if len(o) < 6}
    assert {k: sorted(v) for k, v in special.items()} == small, (q, small)
f = F[7]
assert cr(f, 0, 1, 2, 3) == 6 and six(6) == frozenset({6, 2, 4})  # cr(0, 1, 2, 3) = -1 in F_7
for q in (4, 5, 7, 8, 9):  # part (c): the set-stabiliser of {inf, 0, 1, lam} has order 24 / (number of values)
    f, INF = F[q], q

    def six(l):
        om = f.sub(1, l)
        return frozenset({l, f.inv[l], om, f.inv[om], f.div(f.sub(l, 1), l), f.div(l, f.sub(l, 1))})

    for lam_ in range(2, q):
        pts = {INF, 0, 1, lam_}
        st = [g for g in PGL[q] if {g[x] for x in pts} == pts]
        assert len(st) * len(six(lam_)) == 24
        if f.p not in (2, 3) and lam_ in (f.neg[1], 2, f.inv[2]):
            assert len(st) == 8
f = F[7]
assert cr(f, 0, 1, 2, 3) == 6
print("ok x.grp.linear.projective-line.11 (instances: F_4, F_5, F_7, F_9, F_13; part (a) for F_7; part (c) for q = 4, 5, 7, 8, 9)")

for q in PGL:
    odd_pgl = any(sign(g) == -1 for g in PGL[q])
    odd_psl = any(sign(g) == -1 for g in SLimg[q])
    if q % 2:
        assert odd_pgl and not odd_psl
    else:
        assert odd_pgl == (q == 2) and set(PGL[q]) == SLimg[q]
print("ok x.grp.linear.projective-line.15 (instances q = 2, 3, 4, 5, 7, 8, 9)")

for q, Q in [(2, 4), (3, 9), (7, 49)]:
    fQ = F[Q]
    mats = [m for m in product(range(q), repeat=4) if det(F[q], m) != 0]
    perms = {mob(fQ, m) for m in mats}
    assert len(perms) == q * (q * q - 1)
    for zpt in range(q, Q):
        S = [g for g in perms if g[zpt] == zpt]
        assert len(S) == q + 1 and any(order(g) == q + 1 for g in S)
        assert all(all(g[x] != x for x in list(range(q)) + [Q]) for g in S if g != tuple(range(Q + 1)))
        assert {g[zpt] for g in perms} == set(range(q, Q))
    for g in PGL[q]:
        if not fixed(g):
            assert (q + 1) % order(g) == 0
print("ok x.grp.linear.projective-line.17 (instances q = 2, 3, 7)")
