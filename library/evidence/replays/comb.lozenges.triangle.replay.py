"""Finite and symbolic checks for the lozenge tilings of a hexagon.

Run from the root of the repository:
    python3 library/evidence/replays/comb.lozenges.triangle.replay.py

Everything is exact (integers, fractions, sympy polynomials) except the last
family, which is a floating-point illustration and proves nothing.
"""
import sys
from fractions import Fraction as Fr
from itertools import combinations, product
from math import factorial, prod

import numpy
import sympy as sp

FAMILIES = 0


def report(text):
    global FAMILIES
    FAMILIES += 1
    print(f"({FAMILIES}) {text}")


def det(rows):
    """Determinant over the rational numbers."""
    m = [[Fr(v) for v in r] for r in rows]
    n, d = len(m), Fr(1)
    for i in range(n):
        p = next((r for r in range(i, n) if m[r][i] != 0), None)
        if p is None:
            return Fr(0)
        if p != i:
            m[i], m[p], d = m[p], m[i], -d
        d *= m[i][i]
        for r in range(i + 1, n):
            q = m[r][i] / m[i][i]
            for k in range(i, n):
                m[r][k] -= q * m[i][k]
    return d


def solve(rows, rhs):
    n = len(rows)
    m = [[Fr(v) for v in r] + [Fr(b)] for r, b in zip(rows, rhs)]
    for i in range(n):
        p = next(r for r in range(i, n) if m[r][i] != 0)
        m[i], m[p] = m[p], m[i]
        m[i] = [v / m[i][i] for v in m[i]]
        for r in range(n):
            if r != i:
                q = m[r][i]
                m[r] = [v - q * w for v, w in zip(m[r], m[i])]
    return [r[-1] for r in m]


# ---------------------------------------------------------------- geometry
def inside(a, b, c, p):
    t, x = p
    return 0 <= t <= a + b and 0 <= x <= a + c and -b <= x - t <= c


def direction(p, q):
    d = (q[0] - p[0], q[1] - p[1])
    for i, e in ((1, (0, 1)), (2, (1, 0)), (3, (1, 1))):
        if d == e or d == (-e[0], -e[1]):
            return i
    raise AssertionError("not a unit segment")


def triangles(a, b, c):
    """All grid triangles of the hexagon, found from the three directions only."""
    pts = [p for p in product(range(a + b + 1), range(a + c + 1)) if inside(a, b, c, p)]
    out = set()
    for t, x in pts:
        for tri in (((t, x), (t, x + 1), (t + 1, x + 1)), ((t, x), (t + 1, x), (t + 1, x + 1))):
            if all(inside(a, b, c, p) for p in tri):
                out.add(frozenset(tri))
    return out


def tilings(a, b, c):
    """Exact covers of the triangles by pairs with a common side; a tiling is the
    set of its short diagonals. Knows nothing of walks."""
    tris = triangles(a, b, c)
    nb = {T: [(U, T & U) for U in tris if len(T & U) == 2] for T in tris}
    order = sorted(tris, key=lambda T: sorted(T))
    res = []

    def go(free, diag):
        T = next((T for T in order if T in free), None)
        if T is None:
            res.append(frozenset(diag))
            return
        for U, side in nb[T]:
            if U in free:
                go(free - {T, U}, diag + [side])

    go(frozenset(tris), [])
    return res


def line(a, b, c, t):
    return range(max(0, t - b), c + min(a, t))


def step_sets(S):
    """All sets reached from S when each walker stays or goes up by one, none meeting."""
    S = tuple(S)
    for ups in product((0, 1), repeat=len(S)):
        T = tuple(x + u for x, u in zip(S, ups))
        if all(T[i] < T[i + 1] for i in range(len(T) - 1)):
            yield T


def families(a, b, c):
    end = tuple(range(a, a + c))
    out = []

    def go(path):
        if len(path) == a + b + 1:
            if path[-1] == end:
                out.append(tuple(path))
            return
        for T in step_sets(path[-1]):
            go(path + [T])

    go([tuple(range(c))])
    return out


def macmahon(a, b, c):
    r = prod((Fr(i + j + k - 1, i + j + k - 2) for i in range(1, a + 1)
              for j in range(1, b + 1) for k in range(1, c + 1)), start=Fr(1))
    assert r.denominator == 1
    return int(r)


def R(p):
    return (-p[1], p[0] - p[1])


# (i) walks, MacMahon, tilings
FAM = {}
for abc in product(range(1, 4), repeat=3):
    FAM[abc] = families(*abc)
    assert len(FAM[abc]) == macmahon(*abc)
report(f"walks: for all 27 triples 1<=a,b,c<=3 the families of walks are as many as MacMahon's product "
       f"({sum(map(len, FAM.values()))} families; 20 for 2,2,2 and {len(FAM[3, 3, 3])} for 3,3,3)")

TIL = {}
segments = 0
for abc in product(range(1, 4), repeat=3):
    a, b, c = abc
    TIL[abc] = tilings(a, b, c)
    assert len(TIL[abc]) == len(set(TIL[abc])) == macmahon(a, b, c)
    assert len(triangles(a, b, c)) == 2 * (a * b + b * c + c * a)
    seen = set()
    for diag in TIL[abc]:
        walk = []
        for t in range(a + b + 1):
            xs = [x for x in range(-1, a + c + 1) if inside(a, b, c, (t, x)) and inside(a, b, c, (t, x + 1))]
            assert xs == list(line(a, b, c, t))            # part (b) of the walks
            free = tuple(x for x in xs if frozenset({(t, x), (t, x + 1)}) not in diag)
            segments += len(xs)
            walk.append(free)
        seen.add(tuple(walk))
        # a step up is a lozenge of the kind 2, a step that stays one of the kind 3
        slanted = set()
        for t in range(a + b):
            for x, y in zip(walk[t], walk[t + 1]):
                slanted.add(frozenset({(t, x + 1), (t + 1, x + 1)}) if y == x + 1
                            else frozenset({(t, x), (t + 1, x + 1)}))
        assert slanted == {s for s in diag if direction(*s) != 1}
        count = {i: sum(direction(*s) == i for s in diag) for i in (1, 2, 3)}
        assert count == {1: a * b, 2: a * c, 3: b * c}
    assert seen == set(FAM[abc])
report(f"tilings: for the same 27 triples the tilings, enumerated as exact covers of the grid triangles, "
       f"correspond one to one to the families of walks; on {segments} vertical segments the segment is a "
       f"diagonal exactly if no walk is there; a step up is kind 2 and a step that stays is kind 3")

for abc in product(range(1, 3), repeat=3):
    a, b, c = abc
    turned = set()
    for diag in TIL[abc]:
        img = frozenset(frozenset((R(p)[0] + a + c, R(p)[1] + c) for p in s) for s in diag)
        turned.add(img)
        for s in diag:
            assert direction(*[R(p) for p in s]) == {1: 3, 2: 1, 3: 2}[direction(*s)]
    assert turned == set(TIL[c, a, b])
report("turn: for 1<=a,b,c<=2 the map R followed by the shift (a+c,c) sends the tilings of H(a,b,c) onto "
       "those of H(c,a,b), and the kinds 2,3,1 to 1,2,3")


# (ii) packed start
def from_start(c, t):
    layer = {tuple(range(c)): 1}
    for _ in range(t):
        new = {}
        for S, m in layer.items():
            for T in step_sets(S):
                new[T] = new.get(T, 0) + m
        layer = new
    return layer


checked = 0
for c in range(1, 5):
    for t in range(0, 6):
        ways = from_start(c, t)
        for S in combinations(range(-1, t + c + 1), c):
            if S[0] < 0 or S[-1] > t + c - 1:
                assert S not in ways
                continue
            f = prod(S[j] - S[i] for i in range(c) for j in range(i + 1, c)) * prod(
                (Fr(factorial(t + i), factorial(S[i]) * factorial(t + c - 1 - S[i])) for i in range(c)), start=Fr(1))
            assert ways.get(S, 0) == f
            checked += 1
report(f"packed start: for c<=4 and t<=5 the product formula equals the enumeration on all {checked} sets of "
       f"ends in the range, and no set with a place outside is reached")


# (iii) law on one line
def weight(a, b, c, t, x):
    return Fr(1, factorial(x) * factorial(t + c - 1 - x) * factorial(a + c - 1 - x) * factorial(b - t + x))


def law_counts(a, b, c, t):
    """Number of families of walks through each set on the line t, from enumeration."""
    cnt = {}
    for fam in FAM[a, b, c]:
        cnt[fam[t]] = cnt.get(fam[t], 0) + 1
    return cnt


LINES = [(a, b, c, t) for a, b, c in FAM for t in range(a + b + 1)]
LAW, sets = {}, 0
for a, b, c, t in LINES:
    cnt = LAW[a, b, c, t] = law_counts(a, b, c, t)
    I = line(a, b, c, t)
    assert all(set(S) <= set(I) for S in cnt)
    form = {S: prod((x - y) ** 2 for x, y in combinations(S, 2)) * prod((weight(a, b, c, t, x) for x in S), start=Fr(1))
            for S in combinations(I, c)}
    Z = sum(form.values())
    total = len(FAM[a, b, c])
    for S, f in form.items():
        assert Fr(cnt.get(S, 0), total) == f / Z
        sets += 1
report(f"one line: the law of X_t holds on all {len(LINES)} lines 0<=t<=a+b of the 27 hexagons ({sets} sets)")


# (iv) the matrix J
def BE(a, b, c, t):
    return (lambda x: (t + c - 1 - x) * (a + c - 1 - x)), (lambda x: x * (b - t + x))


def lam(a, b, c, k):
    return k * (a + b + 2 * c - 1 - k)


def apply_D(a, b, c, t, f):
    B, E = BE(a, b, c, t)
    return {x: B(x) * (f[x] - f.get(x + 1, 0)) + E(x) * (f[x] - f.get(x - 1, 0)) for x in f}


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, u in enumerate(p):
        for j, v in enumerate(q):
            r[i + j] += u * v
    return r


def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


big = [(a, b, c, t) for a, b, c in product(range(1, 6), repeat=3) for t in range(a + b + 1)]
for a, b, c, t in big:
    I = line(a, b, c, t)
    B, E = BE(a, b, c, t)
    assert B(I[-1]) == 0 == E(I[0]) and all(B(x) >= 0 and E(x) >= 0 for x in I)
    # characteristic polynomial of J: only the squares of the entries beside the diagonal occur
    prev, cur = [0], [1]
    for x in I:
        off = B(x - 1) * E(x) if x > I[0] else 0
        prev, cur = cur, padd(pmul([-(B(x) + E(x)), 1], cur), [-off * v for v in prev])
    want = [1]
    for k in range(len(I)):
        want = pmul(want, [-lam(a, b, c, k), 1])
    assert cur == want
    ls = [lam(a, b, c, k) for k in range(len(I))]
    assert all(u < v for u, v in zip(ls, ls[1:]))
report(f"eigenvalues: the characteristic polynomial of J has exactly the roots k(a+b+2c-1-k), k<|I|, and they "
       f"increase strictly, on all {len(big)} lines with 1<=a,b,c<=5")


def gram(a, b, c, t, places):
    return [[sum((weight(a, b, c, t, x) * x ** (i + j) for x in places), Fr(0)) for j in range(c)] for i in range(c)]


for a, b, c, t in LINES:
    I = line(a, b, c, t)
    B, E = BE(a, b, c, t)
    for x in I[:-1]:      # w and the factors fit, so J(sqrt(w) f) = sqrt(w) Df
        assert weight(a, b, c, t, x) * B(x) == weight(a, b, c, t, x + 1) * E(x + 1)
    for j in range(c):    # polynomials of degree < c are spanned by eigenvectors for k < c
        f = {x: Fr(x) ** j for x in I}
        for k in range(j + 1):
            g = apply_D(a, b, c, t, f)
            f = {x: g[x] - lam(a, b, c, k) * f[x] for x in I}
        assert not any(f.values())
    G = gram(a, b, c, t, I)
    total = len(FAM[a, b, c])
    for x in I:
        v = [x ** i for i in range(c)]
        share = weight(a, b, c, t, x) * sum(p * q for p, q in zip(v, solve(G, v)))
        assert share == Fr(sum(m for S, m in LAW[a, b, c, t].items() if x in S), total)
report(f"low eigenvectors: on all {len(LINES)} lines with a,b,c<=3 the functions sqrt(w)*(polynomial of degree "
       f"<c) lie in the span of the eigenvectors for k<c, and the squared length of the projection of each place "
       f"is the enumerated chance that a walk passes there")

x, t, a, b, c = sp.symbols("x t a b c")
for k in range(0, 9):
    f = x ** k
    Df = sp.expand((t + c - 1 - x) * (a + c - 1 - x) * (f - f.subs(x, x + 1)) + x * (b - t + x) * (f - f.subs(x, x - 1)))
    P = sp.Poly(Df, x)
    assert P.degree() <= k and sp.expand(P.coeff_monomial(x ** k) - k * (a + b + 2 * c - 1 - k)) == 0
report("degrees: for k<=8 and symbolic a,b,c,t, D(x^k) = k(a+b+2c-1-k)x^k + terms of lower degree")

# (v) generating polynomials
polys = 0
for a_, b_, c_, t_ in LINES:
    I = line(a_, b_, c_, t_)
    if len(I) > 5:
        continue
    G = gram(a_, b_, c_, t_, I)
    dG, total = det(G), len(FAM[a_, b_, c_])
    for n in range(len(I) + 1):
        for A in combinations(I, n):
            GA = gram(a_, b_, c_, t_, A)
            for s in range(-1, c_):          # c+1 values determine a polynomial of degree c
                lhs = sum(m * Fr(1 + s) ** len(set(S) & set(A)) for S, m in LAW[a_, b_, c_, t_].items()) / total
                assert lhs == det([[u + s * v for u, v in zip(r, q)] for r, q in zip(G, GA)]) / dG
            sizes = [(len(set(S) & set(A)), m) for S, m in LAW[a_, b_, c_, t_].items()]
            mean = Fr(sum(k * m for k, m in sizes), total)
            assert Fr(sum(k * k * m for k, m in sizes), total) - mean ** 2 <= mean
            polys += 1
report(f"counts: sum P(X_t=S)(1+s)^|S&A| = det(I+sM_A), and variance <= mean, for every subset A of every line "
       f"with at most 5 places in the hexagons with a,b,c<=3 ({polys} sets A)")

basis_cases = [[[1, 0, 2, -1, 3], [0, 1, 1, 4, -2]], [[1, 1, 1, 1, 1]], [[1, 2, 0, 0, 1], [0, 1, -1, 3, 0], [2, 0, 1, 1, 1]],
               [[1, 0, 0, 0, 0], [0, 1, 1, 0, 0]], [[int(i == j) for j in range(4)] for i in range(4)]]
for rows in basis_cases:
    m, N = len(rows), len(rows[0])
    gr = lambda A: [[sum(r[x] * q[x] for x in A) for q in rows] for r in rows]
    G = gr(range(N))
    dG = det(G)
    q = {S: det([[r[x] for x in S] for r in rows]) ** 2 / dG for S in combinations(range(N), m)}
    assert sum(q.values()) == 1
    for n in range(N + 1):
        for A in combinations(range(N), n):
            GA = gr(A)
            for s in range(-1, m):
                assert sum(v * Fr(1 + s) ** len(set(S) & set(A)) for S, v in q.items()) == det(
                    [[u + s * w for u, w in zip(r1, r2)] for r1, r2 in zip(G, GA)]) / dG
report(f"subspaces: the same identity for {len(basis_cases)} integer subspaces that have nothing to do with "
       f"tilings, all subsets A; dimension 1 and the full space included")

# (vi) identities
al, be, ga, ta, xi = sp.symbols("alpha beta gamma tau xi", positive=True)


def us(al, be, ga, ta, xi):
    return ta * (al + be - ta), xi * (al + ga - xi), (be + xi - ta) * (ga + ta - xi)


zero = lambda e: sp.expand(e) == 0
u1, u2, u3 = us(al, be, ga, ta, xi)
B, E, La = (ta + ga - xi) * (al + ga - xi), xi * (be - ta + xi), ga * (al + be + ga)
assert zero(u2 * u3 - B * E) and zero(u2 + u3 - u1 - (La - B - E))
assert zero(B + E + u2 + u3 - (ta + ga) * (al + be + ga - ta))
report("triangle, step 3: u2*u3 = BE and u2+u3-u1 = Lambda-B-E as polynomials")

F = lambda p, q, r: 2 * (p * q + q * r + r * p) - p ** 2 - q ** 2 - r ** 2
s1, s2, s3 = sp.symbols("s1 s2 s3")
assert zero(F(s1 ** 2, s2 ** 2, s3 ** 2) - (s1 + s2 + s3) * (-s1 + s2 + s3) * (s1 - s2 + s3) * (s1 + s2 - s3))
Fx = sp.expand(F(u1, u2, u3))
assert zero(Fx - (2 * La * (B + E) - (B - E) ** 2 - La ** 2))
PF = sp.Poly(Fx, ta, xi)
assert PF.total_degree() == 2
m1, m2, m = al + be, al + ga, al ** 2 + al * be + al * ga - be * ga
top = sum(co * ta ** i * xi ** j for (i, j), co in PF.terms() if i + j == 2)
assert zero(top + m1 ** 2 * xi ** 2 - 2 * m * xi * ta + m2 ** 2 * ta ** 2)
assert zero(m1 ** 2 * m2 ** 2 - m ** 2 - 4 * al * be * ga * (al + be + ga))
report("ellipse, steps 1 and 2: the four factors; F has the degree 2, the stated part of the degree 2 and the "
       "stated discriminant")

assert zero(Fx.subs(ta, 0) + ((al + be) * xi - be * ga) ** 2)
image = (al + ga - xi, ga + ta - xi)       # R followed by the shift (alpha+gamma, gamma)
assert all(zero(p - q) for p, q in zip(us(ga, al, be, *image), (u2, u3, u1)))
half = (al + be - ta, al + ga - xi)
assert all(zero(p - q) for p, q in zip(us(al, be, ga, *half), (u1, u2, u3)))
# minus a square on the other five lines, each with its zero strictly inside the side
s = sp.symbols("s", positive=True)
for start, end in (((0, 0), (0, ga)), ((0, ga), (al, al + ga)),
                           ((al, al + ga), (al + be, al + ga)), ((al + be, al + ga), (al + be, al)),
                           ((al + be, al), (be, 0)), ((be, 0), (0, 0))):
    # the point (1-s)*start + s*end of the side
    pt = [(1 - s) * p + s * q for p, q in zip(start, end)]
    val = sp.Poly(sp.expand(Fx.subs({ta: pt[0], xi: pt[1]}, simultaneous=True)), s)
    assert val.degree() == 2 and sp.expand(val.discriminant()) == 0
    root = sp.factor(-val.coeff_monomial(s) / (2 * val.LC()))
    num, den = sp.fraction(root)
    # 0 < root < 1: numerator and denominator-numerator have only positive coefficients
    for e in (num, sp.expand(den - num)):
        assert all(co > 0 for co in sp.Poly(sp.expand(e), al, be, ga).coeffs())
    const, facs = sp.factor_list(-val.LC())      # minus the leading coefficient is a square
    assert const > 0 and sp.sqrt(const).is_rational and all(e % 2 == 0 for _, e in facs)
    assert sp.simplify(val.as_expr() - val.LC() * (s - root) ** 2) == 0
    if start == (0, 0):
        assert sp.simplify(root * ga - be * ga / (al + be)) == 0
report("ellipse, step 3: on the line of each of the six sides F is a negative multiple of a square whose zero lies "
       "strictly inside the side; (0, beta*gamma/(alpha+beta)) on the first; the turn sends (u2,u3,u1) to "
       "(u1,u2,u3) and the half turn fixes all three")

X, Y = sp.sqrt(3) / 2 * ta, xi - ta / 2
sq = Fx.subs({al: 1, be: 1, ga: 1})
assert zero(sq - 4 * (sp.Rational(3, 4) - (X - sp.sqrt(3) / 2) ** 2 - (Y - sp.Rational(1, 2)) ** 2))
report("equal sides: for alpha=beta=gamma=1, F is 4 times (3/4 minus the squared distance in the picture from the "
       "centre), so F=0 is the inscribed circle")


def too_long(p, q, r):
    """sqrt(p) >= sqrt(q) + sqrt(r), decided without roots."""
    d = p - q - r
    return d >= 0 and d * d >= 4 * q * r


def corner_of(al, be, ga, ta, xi):
    """Corner whose triangle with the two neighbouring points of contact contains the point."""
    cs = [(0, 0), (0, ga), (al, al + ga), (al + be, al + ga), (al + be, al), (be, 0)]
    third = [3, 2, 1, 3, 2, 1]
    pts = [(Fr(0), Fr(be * ga, al + be))]
    pts += [(Fr(al * ga, be + ga), ga + Fr(al * ga, be + ga)), (al + Fr(al * be, al + ga), Fr(al + ga))]
    pts += [(al + be - p, al + ga - q) for p, q in pts]
    hits = []
    for i in range(6):
        C, S, T = cs[i], pts[(i - 1) % 6], pts[i]
        cr = lambda o, p, q: (p[0] - o[0]) * (q[1] - o[1]) - (p[1] - o[1]) * (q[0] - o[0])
        sg = [cr(S, C, (ta, xi)), cr(C, T, (ta, xi)), cr(T, S, (ta, xi))]
        if all(v >= 0 for v in sg) or all(v <= 0 for v in sg):
            hits.append(third[i])
    return hits


inner = outer = 0
for A_, B_, C_ in ((1, 1, 1), (1, 2, 3), (3, 1, 1), (1, 1, 4), (2, 5, 1)):
    N = 12
    for i, j in product(range(1, N * (A_ + B_)), range(1, N * (A_ + C_))):
        p, q = Fr(i, N), Fr(j, N)
        if not (-B_ < q - p < C_):
            continue
        u = us(A_, B_, C_, p, q)
        long = [k + 1 for k in range(3) if too_long(u[k], *(u[l] for l in range(3) if l != k))]
        if F(*u) > 0:
            assert long == []
            inner += 1
        else:
            assert len(long) == 1
            if F(*u) < 0:
                assert corner_of(A_, B_, C_, p, q) == long
                outer += 1
report(f"pieces: at {inner} rational points with F>0 a triangle exists; at {outer} points with F<0, in five "
       f"hexagons, the point lies in the triangle of one corner and the root for the third direction is too long")

# (vii) numbers
law = LAW[2, 2, 2, 2]
assert law == {(0, 1): 1, (0, 2): 4, (0, 3): 1, (1, 2): 9, (1, 3): 4, (2, 3): 1}
ws = [weight(2, 2, 2, 2, x_) * 36 for x_ in range(4)]
assert ws == [1, 9, 9, 1]
assert {S: (S[0] - S[1]) ** 2 * ws[S[0]] * ws[S[1]] for S in law} == {S: 9 * m for S, m in law.items()}
J = sp.Matrix([[9, -3, 0, 0], [-3, 5, -4, 0], [0, -4, 5, -3], [0, 0, -3, 9]])
B, E = BE(2, 2, 2, 2)
assert all(J[i, i] == B(i) + E(i) for i in range(4)) and all(J[i, i + 1] ** 2 == B(i) * E(i + 1) for i in range(3))
assert J.eigenvals() == {0: 1, 6: 1, 10: 1, 12: 1}
f0, f1 = sp.Matrix([1, 3, 3, 1]) / sp.sqrt(20), sp.Matrix([1, 1, -1, -1]) / 2
assert J * f0 == sp.zeros(4, 1) and sp.simplify(J * f1 - 6 * f1) == sp.zeros(4, 1) and f0.dot(f0) == 1 == f1.dot(f1)
chance = [f0[i] ** 2 + f1[i] ** 2 for i in range(4)]
assert chance == [sp.Rational(3, 10), sp.Rational(7, 10), sp.Rational(7, 10), sp.Rational(3, 10)]
assert [Fr(sum(m_ for S, m_ in law.items() if i in S), 20) for i in range(4)] == [Fr(3, 10), Fr(7, 10), Fr(7, 10), Fr(3, 10)]
report("side 2: the table 1,4,1,9,4,1, the matrix, its eigenvalues 0,6,10,12, both eigenvectors, and the chances "
       "3/10, 7/10, 7/10, 3/10 from both ways")

r = sp.symbols("r", positive=True)
cosine = lambda i, u: (sum(u) - 2 * u[i]) / (2 * sp.sqrt(sp.prod([u[j] for j in range(3) if j != i])))
centre = us(1, 1, 1, sp.Integer(1), sp.Integer(1))
assert centre == (1, 1, 1) and cosine(0, centre) == sp.Rational(1, 2)
side = [sp.expand(v) for v in us(1, 1, 1, 1 + r, 1 + r / 2)]       # horizontally, r inradii
assert zero(side[0] - (1 - r ** 2)) and zero(side[1] - (1 - r ** 2 / 4)) and zero(side[2] - side[1])
val = 1 - side[0] / (2 * side[1])
assert sp.simplify(val - (2 + r ** 2) / (4 - r ** 2)) == 0
assert val.subs(r, 0) == sp.Rational(1, 2) and sp.limit(val, r, 1) == 1
assert sp.factor(sp.diff((2 + r ** 2) / (4 - r ** 2), r)) == 12 * r / ((r - 2) ** 2 * (r + 2) ** 2)
corner = [sp.expand(v) for v in us(1, 1, 1, 1, 1 + sp.sqrt(3) / 2 * r)]
assert corner[0] == 1 and zero(corner[1] - (1 - 3 * r ** 2 / 4)) and zero(corner[2] - corner[1])
val = 1 - 1 / (2 * corner[1])
assert sp.simplify(val - (1 - 2 / (4 - 3 * r ** 2))) == 0
assert sp.solve(val, r) == [sp.sqrt(6) / 3] and sp.solve(val + 1, r) == [1]
assert corner[1].subs(r, 2 / sp.sqrt(3)) == 0
assert abs(float(sp.sqrt(6) / 3) - 0.816) < 1e-3 and abs(float(2 / sp.sqrt(3)) - 1.155) < 1e-3
report("two ways out: a third each in the centre; cosine (2+r^2)/(4-r^2), increasing from 1/2 to 1; on the way to "
       "the corner 1-2/(4-3r^2), zero at r=sqrt(2/3), -1 at r=1, corner at r=2/sqrt(3)")

for n in range(2, 31):
    places = [set(range(min(t_, n), min(t_, n) + n)) for t_ in range(2 * n + 1)]
    kinds = {}                                        # end of each short diagonal -> kind
    for t_ in range(1, 2 * n):
        for x_ in line(n, n, n, t_):
            assert (x_ not in places[t_]) == (x_ < min(t_, n))
            if x_ not in places[t_]:
                kinds[t_, x_, 1] = 1
    for t_ in range(2 * n):
        for x_ in places[t_]:
            up = x_ + 1 in places[t_ + 1] and t_ < n
            kinds[(t_, x_ + 1, 2) if up else (t_, x_, 3)] = 1
    assert all(sum(k[2] == i for k in kinds) == n * n for i in (1, 2, 3))
    wrong, right = {}, {}
    cs = {(0, 0): 3, (0, n): 2, (n, 2 * n): 1, (2 * n, 2 * n): 3, (2 * n, n): 2, (n, 0): 1}
    for t_, x_, i in kinds:
        u = us(n, n, n, t_, x_)
        if min(u) > 0 and F(*u) < 0:
            C = min(cs, key=lambda q: (q[0] - t_) ** 2 - (q[0] - t_) * (q[1] - x_) + (q[1] - x_) ** 2)
            d = right if cs[C] == i else wrong
            d[C] = d.get(C, 0) + 1
    assert set(wrong) <= {(0, 0), (n, 2 * n), (2 * n, n)} and set(right) <= {(0, n), (2 * n, 2 * n), (n, 0)}
    if n == 30:
        assert len(wrong) == 3 == len(right)
        shown = wrong[0, 0]
report(f"empty room: for 2<=n<=30 each kind occurs n^2 times; the pieces at (0,0), (n,2n), (2n,n) contain only "
       f"wrong kinds and the other three only right ones (n=30: {shown} wrong diagonals begin in the piece at (0,0))")


# (viii) illustration in floating point
def finite_chance(a, b, c, t, x):
    I = line(a, b, c, t)
    B, E = BE(a, b, c, t)
    M = numpy.diag([float(B(y) + E(y)) for y in I])
    for i, y in enumerate(I[:-1]):
        M[i, i + 1] = M[i + 1, i] = -(float(B(y)) * float(E(y + 1))) ** 0.5
    _, V = numpy.linalg.eigh(M)
    return 1 - float((V[x - I[0], :c] ** 2).sum())


def limit(u):
    v = (u[1] + u[2] - u[0]) / (2 * (float(u[1]) * float(u[2])) ** 0.5)
    return float(numpy.arccos(max(-1.0, min(1.0, float(v)))) / numpy.pi)


print("illustration only, floating point: chance of a vertical diagonal at n*(tau,xi) in H(n*alpha,n*beta,n*gamma)")
for (A_, B_, C_), (p, q) in (((1, 1, 1), (1, 1)), ((1, 1, 1), (Fr(1, 2), Fr(3, 4))), ((1, 1, 1), (1, Fr(19, 10))),
                             ((1, 2, 3), (1, 2)), ((1, 1, 1), (Fr(1, 10), Fr(1, 10)))):
    vals = [finite_chance(A_ * n, B_ * n, C_ * n, int(p * n), int(q * n)) for n in (20, 80, 320)]
    lim = limit(us(A_, B_, C_, p, q))
    print(f"    sides {A_},{B_},{C_} point {p},{q}: n=20,80,320 -> " + ", ".join(f"{v:.4f}" for v in vals)
          + f"; limit {lim:.4f}")
    assert abs(vals[-1] - lim) < 0.02
print(f"all {FAMILIES} exact families passed, 0 failures")
print(f"Python {sys.version.split()[0]}, sympy {sp.__version__}, numpy {numpy.__version__}")
