"""Checks of the concrete claims in 02-order-of-gl.md.

Run from the cluster directory: python3 checks/order_of_gl.py
Needs sympy. Fields are built with exact arithmetic as in the cluster's conventions:
F_p as integers mod p, F_4 = F_2[w]/(w^2 + w + 1), F_8 = F_2[t]/(t^3 + t + 1),
F_9 = F_3[i]/(i^2 + 1). An element of F_{p^k} is stored as the integer whose base-p
digits (lowest first) are its coefficients. Matrices are tuples of rows.
"""
from fractions import Fraction
from itertools import permutations, product
from math import gcd, prod

from sympy import cancel, factorint, symbols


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
            for d in range(2 * k - 2, k - 1, -1):  # x^d = x^(d-k) * x^k = -x^(d-k) * (m_0 + ... )
                t, c[d] = c[d], 0
                for i, m in enumerate(modulus or [0]):
                    c[d - k + i] -= t * m
            return number([x % p for x in c[:k]])

        self.add = [[number([(x + y) % p for x, y in zip(digits(a), digits(b))]) for b in range(q)] for a in range(q)]
        self.mul = [[pmul(a, b) for b in range(q)] for a in range(q)]
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0) for a in range(q)]
        self.inv = [None] + [next(b for b in range(q) if self.mul[a][b] == 1) for a in range(1, q)]
        assert all(self.mul[a][self.inv[a]] == 1 for a in range(1, q))
        # field axioms that the tables could break: distributivity and associativity
        for a, b, c in product(range(q), repeat=3):
            assert self.mul[a][self.add[b][c]] == self.add[self.mul[a][b]][self.mul[a][c]]
            assert self.mul[a][self.mul[b][c]] == self.mul[self.mul[a][b]][c]

    def sub(self, a, b):
        return self.add[a][self.neg[b]]

    def power(self, a, n):
        r = 1
        for _ in range(n):
            r = self.mul[r][a]
        return r


F = {2: Field(2), 3: Field(3), 5: Field(5), 7: Field(7),
     4: Field(2, 2, [1, 1]), 8: Field(2, 3, [1, 1, 0]), 9: Field(3, 2, [1, 0])}
W = 2  # the element w of F_4 (digits 0, 1)


# --- matrices -----------------------------------------------------------------------
def mmul(a, b, f):
    n, m, r = len(a), len(b), len(b[0])
    out = []
    for i in range(n):
        row = []
        for j in range(r):
            s = 0
            for t in range(m):
                s = f.add[s][f.mul[a[i][t]][b[t][j]]]
            row.append(s)
        out.append(tuple(row))
    return tuple(out)


def mvec(a, v, f):
    return tuple(c[0] for c in mmul(a, tuple((x,) for x in v), f))


def ident(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def scalar(c, n):
    return tuple(tuple(c if i == j else 0 for j in range(n)) for i in range(n))


def det(a, f):
    """Determinant by elimination."""
    m = [list(r) for r in a]
    n, d = len(m), 1
    for c in range(n):
        piv = next((i for i in range(c, n) if m[i][c]), None)
        if piv is None:
            return 0
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            d = f.neg[d]
        d = f.mul[d][m[c][c]]
        ic = f.inv[m[c][c]]
        for i in range(c + 1, n):
            if m[i][c]:
                t = f.mul[m[i][c]][ic]
                m[i] = [f.sub(x, f.mul[t][y]) for x, y in zip(m[i], m[c])]
    return d


def rank(a, f):
    m = [list(r) for r in a]
    rows, cols, r = len(m), len(m[0]), 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if m[i][c]), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        ic = f.inv[m[r][c]]
        for i in range(rows):
            if i != r and m[i][c]:
                t = f.mul[m[i][c]][ic]
                m[i] = [f.sub(x, f.mul[t][y]) for x, y in zip(m[i], m[r])]
        r += 1
    return r


def all_matrices(n, q, m=None):
    m = m or n
    for e in product(range(q), repeat=n * m):
        yield tuple(tuple(e[i * m:(i + 1) * m]) for i in range(n))


def gl(n, q):
    f = F[q]
    return [a for a in all_matrices(n, q) if det(a, f)]


def columns(a):
    return tuple(tuple(r[j] for r in a) for j in range(len(a[0])))


def from_columns(cols):
    return tuple(tuple(c[i] for c in cols) for i in range(len(cols[0])))


def order(a, f):
    e, x, k = ident(len(a)), a, 1
    while x != e:
        x, k = mmul(x, a, f), k + 1
    return k


def inverse(a, f, group=None):
    for b in group:
        if mmul(a, b, f) == ident(len(a)):
            return b
    raise AssertionError


# --- vectors and subspaces ----------------------------------------------------------
def vectors(n, q):
    return list(product(range(q), repeat=n))


def vadd(u, v, f):
    return tuple(f.add[a][b] for a, b in zip(u, v))


def vscale(c, v, f):
    return tuple(f.mul[c][a] for a in v)


def span(vs, n, f):
    s = {tuple([0] * n)}
    for v in vs:
        s = {vadd(x, vscale(c, v, f), f) for x in s for c in range(f.q)}
    return frozenset(s)


def subspaces(n, q):
    """All subspaces of F_q^n, by closing under adding one vector at a time."""
    f = F[q]
    zero = frozenset([tuple([0] * n)])
    seen, frontier = {zero}, [zero]
    while frontier:
        new = []
        for s in frontier:
            for v in vectors(n, q):
                if v not in s:
                    t = frozenset(vadd(x, vscale(c, v, f), f) for x in s for c in range(q))
                    if t not in seen:
                        seen.add(t)
                        new.append(t)
        frontier = new
    return seen


def dim(s, q):
    d = 0
    while q ** d < len(s):
        d += 1
    assert q ** d == len(s)
    return d


def additive_subgroups(n, q):
    """Subgroups of (F_q^n, +), found by closing under addition only."""
    f = F[q]
    zero = frozenset([tuple([0] * n)])

    def close(s, g):
        """The subgroup generated by the subgroup s and g, using addition only: the union of s + m g."""
        out, cur = set(s), g
        while cur not in s:
            out |= {vadd(x, cur, f) for x in s}
            cur = vadd(cur, g, f)
        return frozenset(out)

    seen, frontier = {zero}, [zero]
    while frontier:
        new = []
        for s in frontier:
            for v in vectors(n, q):
                if v not in s:
                    t = close(s, v)
                    if t not in seen:
                        seen.add(t)
                        new.append(t)
        frontier = new
    return seen


# --- formulas -----------------------------------------------------------------------
def gl_order(n, q):
    return prod(q ** n - q ** i for i in range(n))


def gl_order_second(n, q):
    return q ** (n * (n - 1) // 2) * prod(q ** i - 1 for i in range(1, n + 1))


def n_indep(n, k, q):
    return prod(q ** n - q ** i for i in range(k))


def gauss(n, k, q):
    num = prod(q ** (n - i) - 1 for i in range(k))
    den = prod(q ** (i + 1) - 1 for i in range(k))
    assert num % den == 0
    return num // den


def done(unit, note=""):
    print("ok", unit, note)


# =====================================================================================
# The pair
f2, f3 = F[2], F[3]
I2 = ident(2)
named = {"I": ((1, 0), (0, 1)), "u": ((1, 1), (0, 1)), "l": ((1, 0), (1, 1)),
         "s": ((0, 1), (1, 0)), "r": ((0, 1), (1, 1)), "r'": ((1, 1), (1, 0))}
G22 = gl(2, 2)
assert sorted(G22) == sorted(named.values())
v = {1: (1, 0), 2: (0, 1), 3: (1, 1)}
index = {w: i for i, w in v.items()}


def perm_of(a):
    return {i: index[mvec(a, v[i], f2)] for i in (1, 2, 3)}


def cyc(*cycles):
    m = {1: 1, 2: 2, 3: 3}
    for c in cycles:
        for x, y in zip(c, c[1:] + c[:1]):
            m[x] = y
    return m


def compose(s, t):  # right to left: first t, then s
    return {i: s[t[i]] for i in t}


table = {"I": cyc(), "u": cyc((2, 3)), "l": cyc((1, 3)), "s": cyc((1, 2)), "r": cyc((1, 2, 3)), "r'": cyc((1, 3, 2))}
images = {"I": (1, 2, 3), "u": (1, 3, 2), "l": (3, 2, 1), "s": (2, 1, 3), "r": (2, 3, 1), "r'": (3, 1, 2)}
for name, a in named.items():
    assert perm_of(a) == table[name], name
    assert tuple(perm_of(a)[i] for i in (1, 2, 3)) == images[name]
assert mvec(named["u"], v[2], f2) == v[3] and mvec(named["u"], v[3], f2) == v[2]
assert len({tuple(sorted(perm_of(a).items())) for a in G22}) == 6
nz3 = [w for w in vectors(2, 3) if any(w)]
assert len(nz3) == 8
for c in nz3:
    good = [d for d in vectors(2, 3) if det(from_columns((c, d)), f3)]
    bad = {d for d in vectors(2, 3) if d not in good}
    assert len(good) == 6 and bad == {vscale(t, c, f3) for t in range(3)}
assert len(gl(2, 3)) == 48
done("grp.linear.pair-gl2-f2-and-gl2-f3", "six permutations; 8 x 6 = 48")

# =====================================================================================
# Theorems, as instances
G23, G32 = gl(2, 3), gl(3, 2)
for G, n, q in ((G23, 2, 3), (G32, 3, 2)):
    f = F[q]
    bases = {columns(a) for a in G}
    assert len(bases) == len(G) == gl_order(n, q)
    for B in list(bases)[:40]:
        imgs = {tuple(mvec(g, b, f) for b in B) for g in G}
        assert imgs == bases  # g -> g.B is a bijection G -> bases: simply transitive
    subs = subspaces(n, q)
    for k in range(n + 1):
        Vk = span([tuple(int(i == j) for i in range(n)) for j in range(k)], n, f)
        orbit = {frozenset(mvec(g, x, f) for x in Vk) for g in G}
        assert orbit == {s for s in subs if dim(s, q) == k}
done("grp.linear.regular-action-on-bases", "instances: GL_2(F_3), GL_3(F_2)")

for n, q in ((1, 2), (2, 2), (3, 2), (4, 2), (1, 3), (2, 3), (3, 3), (2, 4), (2, 5)):
    f = F[q]
    vs = vectors(n, q)
    for k in range(0, min(n, 3) + 1):
        if q ** (n * k) > 200000:
            continue
        cnt = sum(1 for t in product(vs, repeat=k) if rank(from_columns(t), f) == k) if k else 1
        assert cnt == n_indep(n, k, q), (n, k, q)
done("grp.linear.count-independent-tuples", "instances: n <= 4, q in {2, 3, 4, 5}")

qs = symbols("q")
for n in range(1, 8):
    a = prod(qs ** n - qs ** i for i in range(n))
    b = qs ** (n * (n - 1) // 2) * prod(qs ** i - 1 for i in range(1, n + 1))
    assert cancel(a - b) == 0
    s = cancel(b / (qs - 1))
    assert cancel(s - qs ** (n * (n - 1) // 2) * prod(qs ** i - 1 for i in range(2, n + 1))) == 0
gl_counts = {}
for n, q in ((1, 2), (2, 2), (3, 2), (4, 2), (1, 3), (2, 3), (3, 3), (2, 4), (2, 5), (2, 7)):
    f = F[q]
    dets = [det(a, f) for a in all_matrices(n, q)]
    g = sum(1 for d in dets if d)
    sl = sum(1 for d in dets if d == 1)
    gl_counts[(n, q)] = (g, sl)
    assert g == gl_order(n, q) == gl_order_second(n, q)
    assert sl * (q - 1) == g
    p = factorint(q)
    (pp, _), = p.items()
    assert factorint(g).get(pp, 0) == factorint(q ** (n * (n - 1) // 2)).get(pp, 0)
done("grp.linear.order-of-gl", "symbolic for n <= 7; enumerated for 10 cases")
done("grp.linear.order-of-sl", "symbolic for n <= 7; enumerated for 10 cases")

sub_by = {}
for n, q in ((1, 2), (2, 2), (3, 2), (4, 2), (1, 3), (2, 3), (3, 3), (4, 3), (2, 4), (2, 5)):
    subs = subspaces(n, q)
    sub_by[(n, q)] = subs
    for k in range(n + 1):
        c = sum(1 for s in subs if dim(s, q) == k)
        assert c == gauss(n, k, q) == n_indep(n, k, q) // n_indep(k, k, q)
        assert c * gl_order(k, q) * gl_order(n - k, q) * q ** (k * (n - k)) == gl_order(n, q)
for n in range(1, 8):
    for k in range(1, n + 1):
        a = prod(qs ** (n - i) - 1 for i in range(k)) / prod(qs ** (i + 1) - 1 for i in range(k))
        b = prod(qs ** n - qs ** i for i in range(k)) / prod(qs ** k - qs ** i for i in range(k))
        assert cancel(a - b) == 0
done("grp.linear.counting-subspaces", "enumerated for n <= 4, q in {2, 3}, and n = 2, q in {4, 5}; symbolic n <= 7")


# =====================================================================================
# Automorphisms of elementary abelian groups, by brute force over permutations fixing 0
def automorphisms_by_permutations(n, p):
    f = F[p]
    vs = vectors(n, p)
    zero, nz = vs[0], vs[1:]
    count = 0
    for img in permutations(nz):
        phi = dict(zip(nz, img))
        phi[zero] = zero
        if all(phi[vadd(x, y, f)] == vadd(phi[x], phi[y], f) for x in vs for y in vs):
            # it is x -> A x with A the matrix of images of e_j
            A = from_columns(tuple(phi[tuple(int(i == j) for i in range(n))] for j in range(n)))
            assert all(mvec(A, x, f) == phi[x] for x in vs) and det(A, f)
            count += 1
    return count


aut22, aut32, aut23 = automorphisms_by_permutations(2, 2), automorphisms_by_permutations(2, 3), \
    automorphisms_by_permutations(3, 2)
assert (aut22, aut32, aut23) == (6, 48, 168) == (gl_order(2, 2), gl_order(2, 3), gl_order(3, 2))
done("grp.linear.aut-of-elementary-abelian", "instances: C_2^2, C_3^2, C_2^3")
f5 = F[5]
gens = sum(1 for a in vectors(2, 5) for b in vectors(2, 5) if len(span([a, b], 2, f5)) == 25)
assert gens == 480 == gl_order(2, 5) == gl_counts[(2, 5)][0]
assert 8 * 6 == 48 and len(list(permutations(range(8)))) == 40320
done("grp.linear.eg-aut-of-small-elementary-abelian", "6, 48, 168, 480")

# =====================================================================================
# Examples
rho = {a: perm_of(a) for a in G22}
for a in G22:
    for b in G22:
        assert rho[mmul(a, b, f2)] == compose(rho[a], rho[b])
assert len({tuple(sorted(p.items())) for p in rho.values()}) == 6
assert mmul(named["u"], named["l"], f2) == named["r"]
assert compose(cyc((2, 3)), cyc((1, 3))) == cyc((1, 2, 3))
assert {order(a, f2) for a in (named["u"], named["l"], named["s"])} == {2}
assert {order(a, f2) for a in (named["r"], named["r'"])} == {3}
done("grp.linear.eg-gl2-f2-is-s3", "homomorphism, bijective, images as listed")

rows = {(2, 2): (6, {2: 1, 3: 1}, 2, 6), (2, 3): (48, {2: 4, 3: 1}, 3, 24),
        (2, 4): (180, {2: 2, 3: 2, 5: 1}, 4, 60), (2, 5): (480, {2: 5, 3: 1, 5: 1}, 5, 120),
        (3, 2): (168, {2: 3, 3: 1, 7: 1}, 8, 168), (3, 3): (11232, {2: 5, 3: 3, 13: 1}, 27, 5616),
        (4, 2): (20160, {2: 6, 3: 2, 5: 1, 7: 1}, 64, 20160)}
for (n, q), (o, fac, pp, sl) in rows.items():
    assert gl_counts[(n, q)] == (o, sl)
    assert factorint(o) == fac and pp == q ** (n * (n - 1) // 2)
    pr = min(factorint(q))
    assert o % pp == 0 and (o // pp) % pr != 0
assert [3 * 2, 8 * 6, 15 * 12, 24 * 20, 7 * 6 * 4, 26 * 24 * 18, 15 * 14 * 12 * 8] == [6, 48, 180, 480, 168, 11232, 20160]
assert 20160 * 2 == prod(range(1, 9))
# GL_2(F_3) against S_4 x C_2: 13 against 19 elements of order 2
assert sum(1 for a in G23 if order(a, f3) == 2) == 13
s4_sq = sum(1 for p in permutations(range(4)) if all(p[p[i]] == i for i in range(4)))
assert s4_sq == 10 and s4_sq * 2 - 1 == 19
done("grp.linear.eg-small-orders", "seven rows enumerated; 13 against 19 involutions")

for (n, q), want in (((3, 2), {1: 7, 2: 7}), ((3, 3), {1: 13, 2: 13}), ((4, 2), {1: 15, 2: 35, 3: 15})):
    subs = sub_by[(n, q)]
    for k, c in want.items():
        assert sum(1 for s in subs if dim(s, q) == k) == c
done("grp.linear.eg-subspace-counts", "7, 7; 13, 13; 15, 35, 15")

# =====================================================================================
# False statements
SL23 = [a for a in G23 if det(a, f3) == 1]
Z23 = [scalar(c, 2) for c in (1, 2)]
assert scalar(2, 2) in SL23 and len(SL23) == 24
assert len({mmul(s, z, f3) for s in SL23 for z in Z23}) == 24
assert ((2, 0), (0, 1)) not in {mmul(s, z, f3) for s in SL23 for z in Z23}
for n, q in ((2, 3), (2, 4), (2, 5), (3, 2), (3, 3)):
    f = F[q]
    G = gl(n, q)
    SL = {a for a in G if det(a, f) == 1}
    Z = {scalar(c, n) for c in range(1, q)}
    d = gcd(n, q - 1)
    assert len(SL & Z) == d
    prodset = {mmul(s, z, f) for s in SL for z in Z}
    assert len(prodset) == len(G) // d
    assert (len(SL & Z) == 1 and len(prodset) == len(G)) == (d == 1)
f4 = F[4]
assert f4.power(W, 3) == 1 and W != 1 and det(scalar(W, 3), f4) == 1
assert sum(1 for c in range(1, 7) if F[7].power(c, 3) == 1) == 3
# the complement diag(d, 1, ..., 1): normal for n = 1 and over F_2, not normal for n >= 2, |F| > 2
for n, q in ((1, 3), (1, 5), (2, 2), (3, 2), (2, 3), (2, 4)):
    f = F[q]
    G = gl(n, q)
    comp = {tuple(tuple((d if i == j == 0 else int(i == j)) for j in range(n)) for i in range(n)) for d in range(1, q)}
    # g c g^-1 lies in comp for all c exactly when g comp = comp g
    normal = all({mmul(g, c, f) for c in comp} == {mmul(c, g, f) for c in comp} for g in G)
    assert normal == (n == 1 or q == 2), (n, q)
    if n >= 2 and q > 2:
        sw = tuple(tuple(int(j == (1 if i == 0 else 0 if i == 1 else i)) for j in range(n)) for i in range(n))
        d2 = tuple(tuple((2 if i == j == 0 else int(i == j)) for j in range(n)) for i in range(n))
        img = mmul(mmul(sw, d2, f), inverse(sw, f, G), f)
        assert img not in comp and img[1][1] == 2 and img[0][0] == 1
done("grp.linear.false-gl-is-sl-times-scalars", "witness GL_2(F_3); criterion for 5 cases enumerated, 2 by scalars; normality of the complement")


def centre(G, f):
    return [z for z in G if all(mmul(z, g, f) == mmul(g, z, f) for g in G)]


assert sorted(centre(G23, f3)) == sorted(Z23)
assert sorted(centre(SL23, f3)) == sorted(Z23)
E12, E21 = ((1, 1), (0, 1)), ((1, 0), (1, 1))
for a in all_matrices(2, 3):
    (x, y), (z, t) = a
    assert (mmul(a, E12, f3) == mmul(E12, a, f3)) == (z == 0 and x == t)
    assert (mmul(a, E21, f3) == mmul(E21, a, f3)) == (y == 0 and x == t)
dg = ((2, 0), (0, 1))
dgi = inverse(dg, f3, G23)
assert any(mmul(mmul(dg, s, f3), dgi, f3) != s for s in SL23)
done("grp.linear.false-gl-isomorphic-to-sl-times-units", "centres of order 2 and at least 4")

pairs3 = [(a, b) for a in nz3 for b in nz3 if a != b]
orbits, left = [], set(pairs3)
while left:
    a, b = next(iter(left))
    orb = {(mvec(g, a, f3), mvec(g, b, f3)) for g in G23}
    orbits.append(orb)
    left -= orb
assert sorted(len(o) for o in orbits) == [8, 48]
assert not any((mvec(g, (1, 0), f3), mvec(g, (2, 0), f3)) == ((1, 0), (0, 1)) for g in G23)
for G, n in ((G22, 2), (G32, 3)):
    nz = [w for w in vectors(n, 2) if any(w)]
    prs = [(a, b) for a in nz for b in nz if a != b]
    a, b = prs[0]
    assert {(mvec(g, a, f2), mvec(g, b, f2)) for g in G} == set(prs)
# triples of distinct non-zero vectors: transitive for n = 2, not for n = 3
nz22 = [w for w in vectors(2, 2) if any(w)]
tr2 = [t for t in permutations(nz22, 3)]
assert len(tr2) == 6 and {tuple(mvec(g, x, f2) for x in tr2[0]) for g in G22} == set(tr2)
nz32 = [w for w in vectors(3, 2) if any(w)]
t0 = ((1, 0, 0), (0, 1, 0), (1, 1, 0))
assert len({tuple(mvec(g, x, f2) for x in t0) for g in G32}) < len(list(permutations(nz32, 3)))
assert rank(from_columns(((1, 0, 0), (0, 1, 0), (1, 1, 0))), f2) == 2
assert rank(from_columns(((1, 0, 0), (0, 1, 0), (0, 0, 1))), f2) == 3
done("grp.linear.false-transitive-on-pairs-of-vectors", "orbits of sizes 8 and 48; true over F_2 for n = 2, 3")

assert sum(1 for s in sub_by[(2, 2)] if dim(s, 2) == 1) == 3
done("grp.linear.false-subspaces-counted-by-binomials", "three lines in F_2^2")

assert (4 - 1) * (2 - 1) == 3 != gl_counts[(2, 2)][0] == 6
for n in range(1, 6):
    for q in (2, 3, 4, 5):
        assert gl_order(n, q) // q ** (n * (n - 1) // 2) == prod(q ** i - 1 for i in range(1, n + 1))
done("grp.linear.false-order-of-gl-without-the-power-of-q", "3 against 6")


def zm_gl(n, m):
    """Matrices over Z/m with an inverse over Z/m. For each matrix a, solve a x = e_j column by
    column by search; the inverse found is then checked to be a two-sided inverse."""
    vecs = list(product(range(m), repeat=n))

    def mv(a, x):
        return tuple(sum(a[i * n + t] * x[t] for t in range(n)) % m for i in range(n))

    def mm(a, b):
        return tuple(sum(a[i * n + t] * b[t * n + j] for t in range(n)) % m for i in range(n) for j in range(n))

    e = tuple(int(i == j) for i in range(n) for j in range(n))
    unit_cols = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    out = []
    for a in product(range(m), repeat=n * n):
        image = {}
        for x in vecs:
            image.setdefault(mv(a, x), x)
        if all(c in image for c in unit_cols):
            cols = [image[c] for c in unit_cols]
            b = tuple(cols[j][i] for i in range(n) for j in range(n))
            assert mm(a, b) == e and mm(b, a) == e
            out.append(a)
    return out


assert [a for (a,) in zm_gl(1, 4)] == [1, 3] and 4 - 1 == 3
G2z4 = zm_gl(2, 4)
assert not any((a[0], a[2]) == (2, 0) for a in G2z4)  # 2e_1 is never the first column
assert not any((a[1], a[3]) == (2, 0) for a in G2z4)
done("grp.linear.false-order-formula-over-z-mod-m", "2 units of Z/4 against 3; 2e_1 is not a column")

# =====================================================================================
# Exercises
# 1
f7 = F[7]
assert gl_counts[(2, 7)] == (2016, 336)


def count_bases(n, q):
    f = F[q]
    vs = vectors(n, q)

    def go(chosen):
        if len(chosen) == n:
            return 1
        s = span(chosen, n, f)
        return sum(go(chosen + [w]) for w in vs if w not in s) if len(chosen) < n - 1 \
            else sum(1 for w in vs if w not in s)
    return go([])


assert count_bases(3, 4) == 181440 == gl_order(3, 4)
for (n, q), (o, fo, sl, fsl, pp) in {
        (2, 7): (2016, {2: 5, 3: 2, 7: 1}, 336, {2: 4, 3: 1, 7: 1}, 7),
        (3, 4): (181440, {2: 6, 3: 4, 5: 1, 7: 1}, 60480, {2: 6, 3: 3, 5: 1, 7: 1}, 2 ** 6),
        (4, 3): (24261120, {2: 9, 3: 6, 5: 1, 13: 1}, 12130560, {2: 8, 3: 6, 5: 1, 13: 1}, 3 ** 6)}.items():
    assert gl_order(n, q) == o and o // (q - 1) == sl and factorint(o) == fo and factorint(sl) == fsl
    assert pp == q ** (n * (n - 1) // 2)
assert (factorint(48), factorint(42)) == ({2: 4, 3: 1}, {2: 1, 3: 1, 7: 1})
assert [factorint(x) for x in (63, 60, 48)] == [{3: 2, 7: 1}, {2: 2, 3: 1, 5: 1}, {2: 4, 3: 1}]
assert [factorint(x) for x in (80, 78, 72, 54)] == [{2: 4, 5: 1}, {2: 1, 3: 1, 13: 1}, {2: 3, 3: 2}, {2: 1, 3: 3}]
done("x.grp.linear.order-of-gl.01", "GL_2(F_7) enumerated, GL_3(F_4) by bases, GL_4(F_3) by the formula")

# 2
G33 = gl(3, 3)
assert len(G33) == 11232
st_v = [g for g in G33 if mvec(g, (1, 0, 0), f3) == (1, 0, 0)]
L = span([(1, 0, 0)], 3, f3)
P = span([(1, 0, 0), (0, 1, 0)], 3, f3)
st_l = [g for g in G33 if frozenset(mvec(g, x, f3) for x in L) == L]
st_p = [g for g in G33 if frozenset(mvec(g, x, f3) for x in P) == P]
assert (len(st_v), len(st_l), len(st_p)) == (432, 864, 864)
assert all(g[0][0] == 1 and g[1][0] == g[2][0] == 0 for g in st_v)
assert all(g[1][0] == g[2][0] == 0 for g in st_l) and all(g[2][0] == g[2][1] == 0 for g in st_p)
assert 9 * 48 == 432 and 2 * 9 * 48 == 864 == 48 * 9 * 2
assert 11232 // 432 == 26 and 11232 // 864 == 13
done("x.grp.linear.order-of-gl.02", "432, 864, 864")

# 3
for n in range(1, 5):
    assert gl_counts.get((n, 2), (0, 0))[0] == gl_counts.get((n, 2), (0, 0))[1]
assert [q for q in (2, 3, 4, 5, 7, 8, 9) if q - 1 == 2] == [3]
G24 = gl(2, 4)
SL24 = {a for a in G24 if det(a, f4) == 1}
Z24 = {scalar(c, 2) for c in (1, 2, 3)}
assert len(G24) == 180 and len(SL24) == 60 and SL24 & Z24 == {I2}
assert {mmul(s, z, f4) for s in SL24 for z in Z24} == set(G24)
assert f4.mul[W][W] == f4.add[W][1]  # w^2 = w + 1
done("x.grp.linear.order-of-gl.03", "T, T, T, F")

# 4 (instances)
for q in (2, 3, 4, 5):
    f = F[q]
    for a, c in vectors(2, q):
        if (a, c) == (0, 0):
            continue
        sols = [(b, d) for b, d in vectors(2, q) if f.sub(f.mul[a][d], f.mul[b][c]) == 1]
        assert len(sols) == q
    assert sum(1 for m in all_matrices(2, q) if det(m, f) == 1) == q * (q * q - 1)
done("x.grp.linear.order-of-gl.04", "instances q = 2, 3, 4, 5")

# 5
assert det(((1, 1), (1, 1)), f2) == 0
assert (4 - 1) ** 2 == 9 != 6
for q in (2, 3, 4, 5):
    f = F[q]
    sing = [m for m in all_matrices(2, q) if det(m, f) == 0]
    zero_row = [m for m in all_matrices(2, q) if not any(m[0]) or not any(m[1])]
    assert len(sing) == q ** 3 + q * q - q and len(zero_row) == 2 * q * q - 1
    assert len(sing) - len(zero_row) == (q * q - 1) * (q - 1)
assert (2 ** 3 + 4 - 2, 2 * 4 - 1) == (10, 7)
done("x.grp.linear.order-of-gl.05", "step (2); singular counts for q <= 5")

# 6 (instances)
for q in (2, 3, 4):
    f = F[q]
    cnt = {}
    for m in all_matrices(2, q):
        cnt[rank(m, f)] = cnt.get(rank(m, f), 0) + 1
    assert cnt == {0: 1, 1: (q + 1) * (q * q - 1), 2: (q * q - 1) * (q * q - q)}
cnt = {}
for m in all_matrices(3, 2):
    cnt[rank(m, f2)] = cnt.get(rank(m, f2), 0) + 1
assert cnt == {0: 1, 1: 49, 2: 294, 3: 168} and 512 - 168 == 344
for r in range(4):
    assert cnt[r] == gauss(3, r, 2) * n_indep(3, r, 2)
done("x.grp.linear.order-of-gl.06", "instances q = 2, 3, 4; 3 x 3 over F_2: 1, 49, 294, 168")


# 7 (instances)
def flags(n, q):
    subs = sub_by[(n, q)]
    by = {k: [s for s in subs if dim(s, q) == k] for k in range(n + 1)}
    chains = [[s] for s in by[1]]
    for k in range(2, n):
        chains = [c + [s] for c in chains for s in by[k] if c[-1] <= s]
    return len(chains)


for q in (2, 3):
    assert gauss(4, 2, q) == (q * q + 1) * (q * q + q + 1)
    assert flags(3, q) == (q * q + q + 1) * (q + 1)
assert gauss(4, 2, 2) == 35 and gauss(4, 2, 3) == 130 and flags(3, 2) == 21
for n, q in ((3, 2), (4, 2), (3, 3), (2, 5)):
    nf = flags(n, q) if n > 1 else 1
    b = (q - 1) ** n * q ** (n * (n - 1) // 2)
    assert nf == prod((q ** i - 1) // (q - 1) for i in range(1, n + 1)) == gl_order(n, q) // b
done("x.grp.linear.order-of-gl.07", "instances q = 2, 3; flags of F_2^3, F_2^4, F_3^3, F_5^2")

# 8 (instances)
for n in range(0, 7):
    for k in range(n + 1):
        for q in (2, 3, 4, 5):
            assert gauss(n, k, q) == gauss(n, n - k, q)


def perp(s, n, f):
    return frozenset(x for x in vectors(n, f.q) if all(
        sum_f(f, [f.mul[a][b] for a, b in zip(x, w)]) == 0 for w in s))


def sum_f(f, xs):
    t = 0
    for x in xs:
        t = f.add[t][x]
    return t


for n, q in ((2, 2), (3, 2), (4, 2), (2, 3), (3, 3)):
    f = F[q]
    subs = sub_by[(n, q)]
    for s in subs:
        t = perp(s, n, f)
        assert t in subs and dim(t, q) == n - dim(s, q) and perp(t, n, f) == s
line = span([(1, 1)], 2, f2)
assert perp(line, 2, f2) == line
from math import comb  # noqa: E402

for n in range(0, 8):
    for k in range(n + 1):
        val = Fraction(1)
        for i in range(k):
            val *= Fraction(n - i, i + 1)  # [m]_1 = m
        assert val == comb(n, k)
        expr = prod(sum(qs ** j for j in range(n - i)) for i in range(k)) / prod(
            sum(qs ** j for j in range(i + 1)) for i in range(k)) if k else 1
        if k:
            assert cancel(expr - prod(qs ** (n - i) - 1 for i in range(k)) / prod(qs ** (i + 1) - 1 for i in range(k))) == 0
done("x.grp.linear.order-of-gl.08", "symmetry n <= 6; W -> W^perp enumerated; q = 1 gives binomials")

# 9
sg = {(3, 2): additive_subgroups(3, 2), (4, 3): None, (4, 2): additive_subgroups(4, 2)}
assert sum(1 for s in sg[(3, 2)] if len(s) == 4) == 7
assert len(sg[(4, 2)]) == 67 and sg[(4, 2)] == sub_by[(4, 2)]
add43 = additive_subgroups(4, 3)
assert sum(1 for s in add43 if len(s) == 9) == 130 and add43 == sub_by[(4, 3)]
assert 80 * 26 // 16 == 130 == 10 * 13 and 1 + 15 + 35 + 15 + 1 == 67
done("x.grp.linear.order-of-gl.09", "7, 130, 67 by closing under addition")

# 10
A = ((1, 0), (0, 2))
assert order(A, f3) == 2 and sorted(x for x in vectors(2, 3) if mvec(A, x, f3) == x) == [(0, 0), (1, 0), (2, 0)]
for g in G23:
    if order(g, f3) == 3:
        assert sum(1 for x in vectors(2, 3) if mvec(g, x, f3) == x) >= 3
assert any(order(g, f3) == 3 for g in G23)
A4 = ((0, 2), (1, 0))
assert mmul(A4, A4, f3) == scalar(2, 2) and order(A4, f3) == 4
assert det(((2, 2), (1, 2)), f3) == 2  # det(A - I) = -1
assert [x for x in vectors(2, 3) if mvec(A4, x, f3) == x] == [(0, 0)]
inv2 = [g for g in G23 if order(g, f3) == 2 and g != scalar(2, 2)]
assert len(inv2) == 12
assert all(sum(1 for x in vectors(2, 3) if mvec(g, x, f3) == x) == 3 for g in inv2)
assert sum(1 for g in G23 if order(g, f3) == 2 and sum(1 for x in vectors(2, 3) if mvec(g, x, f3) == x) == 3) == 12
done("x.grp.linear.order-of-gl.10", "(a) diag(1, 2), one of 12; (b) none; (c) order 4, no fixed vector")

# 11 (the counts that the solution quotes)
assert (2 * 2 - 1) * (2 * 2 - 2) == 6 == gl_order(2, 2)
assert (9 - 1) * (9 - 2) == 56 != 48
# the orders in which every line uses only what earlier lines introduce, as the
# names are read off the text of the lines (a model of the text, not a proof)
INTRO = {"C": {"bases"}, "E": {"i", "v1..vi"}, "H": {"span"}, "A": {"q^i"},
         "D": {"choices"}, "G": set(), "B": {"choices"}, "F": set()}
USES = {"C": set(), "E": {"bases"}, "H": {"i", "v1..vi"}, "A": {"span", "i"},
        "D": {"q^i", "i", "v1..vi"}, "G": {"choices"}, "B": {"i", "v1..vi"}, "F": set()}


def names_ok(order):
    known = set()
    for line in order:
        if not USES[line] <= known:
            return False
        known |= INTRO[line]
    return True


assert [o for o in permutations("CEHADG") if names_ok(o)] == [tuple("CEHADG")]
six_of_eight = [o for o in permutations("ABCDEFGH", 6) if names_ok(o)]
assert len(six_of_eight) == 53
assert all("B" in o or "F" in o for o in six_of_eight if o != tuple("CEHADG"))
done("x.grp.linear.order-of-gl.11", "line B gives 6 for q = 2 and 56 for q = 3; one admissible order of the six lines")

# 12 (instances)
for n, q in ((2, 2), (3, 2), (4, 2), (2, 3), (3, 3)):
    subs = sub_by[(n, q)]
    full = len(vectors(n, q))
    zero = frozenset([tuple([0] * n)])
    for s in subs:
        k = dim(s, q)
        comps = [u for u in subs if dim(u, q) == n - k and u & s == zero]
        assert len(comps) == q ** (k * (n - k))
plane = sub_by[(4, 3)]
P4 = span([(1, 0, 0, 0), (0, 1, 0, 0)], 4, f3)
zero4 = frozenset([(0, 0, 0, 0)])
assert sum(1 for u in plane if dim(u, 3) == 2 and u & P4 == zero4) == 81
done("x.grp.linear.order-of-gl.12", "every subspace of F_2^n (n <= 4), F_3^2, F_3^3; 81 in F_3^4")

# 13
o4, o6, o9 = len(G2z4), len(zm_gl(2, 6)), len(zm_gl(2, 9))
assert (o4, o6, o9) == (96, 288, 3888) == (6 * 16, 6 * 48, 48 * 81)
assert [(q * q - 1) * (q * q - q) for q in (4, 6, 9)] == [180, 1050, 5760]
units = {m: {x for x in range(m) if gcd(x, m) == 1} for m in (4, 6, 9)}
for m, red in ((4, 2), (9, 3)):
    for a in product(range(m), repeat=4):
        d = (a[0] * a[3] - a[1] * a[2]) % m
        assert (d in units[m]) == ((d % red) != 0)
red6 = {(tuple(x % 2 for x in a), tuple(x % 3 for x in a)) for a in zm_gl(2, 6)}
assert len(red6) == 288
assert {x for x, _ in red6} == {sum(r, ()) for r in G22} and {y for _, y in red6} == {sum(r, ()) for r in G23}
done("x.grp.linear.order-of-gl.13", "96, 288, 3888")

# 14
C = ((0, 0, 1), (1, 0, 1), (0, 1, 0))
D = ((0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1))
assert order(C, f2) == 7 and order(D, f2) == 5
assert mvec(C, (1, 0, 0), f2) == (0, 1, 0) and mvec(C, (0, 0, 1), f2) == (1, 1, 0)
assert mvec(D, (0, 0, 0, 1), f2) == (1, 1, 1, 1)
C3 = mmul(C, mmul(C, C, f2), f2)
assert C3 == tuple(tuple((C[i][j] + (i == j)) % 2 for j in range(3)) for i in range(3))
assert {order(g, f2) for g in G32} == {1, 2, 3, 4, 7}
assert {order(g, f2) for g in G22} == {1, 2, 3}
assert factorint(168) == {2: 3, 3: 1, 7: 1} and factorint(20160)[5] == 1
# C is multiplication by t on F_8 in the basis 1, t, t^2
f8, t = F[8], 2
basis = [1, 2, 4]
for j, b in enumerate(basis):
    img = f8.mul[t][b]
    assert tuple((img // 2 ** i) % 2 for i in range(3)) == tuple(C[i][j] for i in range(3))
assert f8.power(t, 7) == 1
done("x.grp.linear.order-of-gl.14", "n = 3 (order 7) and n = 4 (order 5)")


# 15 (instances)
def classes(G, f):
    left, out = set(G), []
    inv = {g: inverse(g, f, G) for g in G}
    while left:
        x = next(iter(left))
        cl = {mmul(mmul(g, x, f), inv[g], f) for g in G}
        out.append(cl)
        left -= cl
    return out


for q in (2, 3, 5):
    f = F[q]
    G = G22 if q == 2 else G23 if q == 3 else gl(2, 5)
    k = len(classes(G, f))
    assert k == q * q - 1
    pairs = sum(1 for x in G for y in G if mmul(x, y, f) == mmul(y, x, f))
    assert pairs == k * len(G) == q * (q - 1) ** 3 * (q + 1) ** 2
    assert Fraction(pairs, len(G) ** 2) == Fraction(1, q * (q - 1))
assert 6 + 3 * 2 + 2 * 3 == 18 and 8 * 48 == 384
done("x.grp.linear.order-of-gl.15", "instances q = 2, 3, 5 (3, 8, 24 classes)")

# 16 (instances)
for q in (2, 3, 4, 5):
    f = F[q]
    G = gl(2, q)
    U = frozenset(((1, x), (0, 1)) for x in range(q))
    inv = {g: inverse(g, f, G) for g in G}
    conj = {frozenset(mmul(mmul(g, u, f), inv[g], f) for u in U) for g in G}
    assert len(conj) == q + 1
    fixed_lines = set()
    for P_ in conj:
        fx = frozenset(x for x in vectors(2, q) if all(mvec(u, x, f) == x for u in P_))
        assert dim(fx, q) == 1
        fixed_lines.add(fx)
    assert len(fixed_lines) == q + 1
    lines = [s for s in sub_by.get((2, q), subspaces(2, q)) if dim(s, q) == 1]
    for P_ in conj:
        stab = [L_ for L_ in lines if all(frozenset(mvec(u, x, f) for x in L_) == L_ for u in P_)]
        assert len(stab) == 1
    N = [g for g in G if frozenset(mmul(mmul(g, u, f), inv[g], f) for u in U) == U]
    assert sorted(N) == sorted(g for g in G if g[1][0] == 0)
    assert len(U) == q and len(G) % q == 0 and (len(G) // q) % min(factorint(q)) != 0
done("x.grp.linear.order-of-gl.16", "instances q = 2, 3, 4, 5: q + 1 Sylow subgroups, one per line")

# 17
table17 = {2: 3, 3: 13, 4: 15, 5: 31, 7: 57, 8: 63, 9: 91}
for q, want in table17.items():
    f = F[q]
    cnt = 0
    for m in all_matrices(2, q):
        if m != I2 and mmul(m, m, f) == I2:
            cnt += 1
    assert cnt == want == (q * q + q + 1 if q % 2 else q * q - 1)
done("x.grp.linear.order-of-gl.17", "table for q = 2, 3, 4, 5, 7, 8, 9")

# 18
vals = [Fraction(gl_order(n, 2), 2 ** (n * n)) for n in range(1, 8)]
assert vals[:3] == [Fraction(1, 2), Fraction(3, 8), Fraction(21, 64)]
assert vals[3] == Fraction(20160, 65536) and abs(float(vals[4]) - 0.298) < 0.001
assert abs(float(vals[6]) - 0.291) < 0.001
for q in (2, 3, 4, 5):
    x = Fraction(1, q)
    lower = 1 - x - x * x + x ** 5
    pn, prev = Fraction(1), None
    for n in range(1, 61):
        pn *= 1 - x ** n
        assert pn == Fraction(gl_order(n, q), q ** (n * n)) if n <= 6 else True
        assert prev is None or pn < prev
        assert pn >= lower
        prev = pn
    assert x ** 3 / (1 - x) <= Fraction(1, 4)
    if q == 2:
        assert lower == Fraction(9, 32) and pn <= Fraction(21, 64) and abs(float(pn) - 0.2888) < 0.0001
done("x.grp.linear.order-of-gl.18", "values, monotone, bounds for n <= 60")


# 19
def rref_forms(n, k, q):
    out = []
    for J in __import__("itertools").combinations(range(n), k):
        free = [(i, j) for i in range(k) for j in range(n) if j > J[i] and j not in J]
        lam = [sum(1 for (ii, _) in free if ii == i) for i in range(k)]
        assert lam == [(n - 1 - J[i]) - (k - 1 - i) for i in range(k)]
        assert all(n - k >= lam[0] >= x >= 0 for x in lam) and lam == sorted(lam, reverse=True)
        for vals_ in product(range(q), repeat=len(free)):
            R = [[0] * n for _ in range(k)]
            for i in range(k):
                R[i][J[i]] = 1
            for (i, j), val in zip(free, vals_):
                R[i][j] = val
            out.append((J, tuple(tuple(r) for r in R)))
    return out


for n, q in ((4, 2), (3, 3), (4, 3)):
    f = F[q]
    for k in range(1, n):
        forms = rref_forms(n, k, q)
        spaces = {span(list(R), n, f) for _, R in forms}
        assert len(spaces) == len(forms) == sum(1 for s in sub_by[(n, q)] if dim(s, q) == k)


def partitions_in_box(k, m):
    if k == 0:
        yield ()
        return
    for first in range(m, -1, -1):
        for rest in partitions_in_box(k - 1, first):
            yield (first,) + rest


for n in range(0, 9):
    for k in range(n + 1):
        poly = sum(qs ** sum(lam) for lam in partitions_in_box(k, n - k))
        g = prod(qs ** (n - i) - 1 for i in range(k)) / prod(qs ** (i + 1) - 1 for i in range(k)) if k else 1
        assert cancel(poly - g) == 0
        assert poly.subs(qs, 1) == comb(n, k) if k else True
assert cancel(sum(qs ** sum(l) for l in partitions_in_box(2, 2)) - (1 + qs + 2 * qs ** 2 + qs ** 3 + qs ** 4)) == 0
# the pieces (subspaces with one pivot set) are the orbits of the lower triangular group, not of B_n
for n, k, q in ((2, 1, 2), (3, 1, 2), (3, 2, 2), (4, 2, 2), (3, 1, 3)):
    f = F[q]
    pieces = {}
    for J, R in rref_forms(n, k, q):
        pieces.setdefault(J, set()).add(span(list(R), n, f))
    pieces = {frozenset(v) for v in pieces.values()}
    G = gl(n, q)
    lower = [g for g in G if all(g[i][j] == 0 for i in range(n) for j in range(n) if j > i)]
    upper = [g for g in G if all(g[i][j] == 0 for i in range(n) for j in range(n) if j < i)]

    def orbits_of(H):
        left, out = {s for s in sub_by.get((n, q), subspaces(n, q)) if dim(s, q) == k}, set()
        while left:
            s0 = next(iter(left))
            o = frozenset(frozenset(mvec(g, x, f) for x in s0) for g in H)
            out.add(o)
            left -= o
        return out
    assert orbits_of(lower) == pieces
    assert orbits_of(upper) != pieces
    assert sorted(map(len, orbits_of(upper))) == sorted(map(len, pieces))
    if (n, k, q) == (2, 1, 2):
        e1, e2, e12 = (span([(1, 0)], 2, f2), span([(0, 1)], 2, f2), span([(1, 1)], 2, f2))
        assert pieces == {frozenset({e1, e12}), frozenset({e2})}
        assert orbits_of(upper) == {frozenset({e1}), frozenset({e2, e12})}
done("x.grp.linear.order-of-gl.19", "identity for n <= 8; RREF enumerated for F_2^4, F_3^3, F_3^4; pieces are lower triangular orbits")

print("all checks passed")
