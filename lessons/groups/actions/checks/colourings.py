"""Checks of the concrete claims in 12-colourings.md.

Run from the cluster directory: python3 checks/colourings.py
Needs sympy (pip install sympy). Points are numbered from 0 here; in the lesson beads are numbered from 0 too.

Every count is found twice where that is feasible: by brute force (listing all colourings and sorting them
into orbits under an explicitly generated group of permutations) and by the formula the lesson proves.
"""
from fractions import Fraction
from itertools import permutations, product
from math import comb, gcd

import sympy
from sympy import Rational, expand, symbols


# ---------------------------------------------------------------------------
# Generic helpers


def compose(p, q):
    """(p q)(i) = p(q(i)); permutations are tuples."""
    return tuple(p[q[i]] for i in range(len(q)))


def closure(gens):
    n = len(gens[0])
    e = tuple(range(n))
    group, frontier = {e}, [e]
    while frontier:
        new = []
        for a in frontier:
            for g in gens:
                b = compose(g, a)
                if b not in group:
                    group.add(b)
                    new.append(b)
        frontier = new
    return sorted(group)


def cycles(p):
    seen, out = set(), []
    for i in range(len(p)):
        if i not in seen:
            c, j = [], i
            while j not in seen:
                seen.add(j)
                c.append(j)
                j = p[j]
            out.append(c)
    return out


def c(p):
    return len(cycles(p))


def cycle_type(p):
    """Tuple (c_1, c_2, ..., c_n): the number of cycles of each length."""
    n = len(p)
    t = [0] * n
    for cy in cycles(p):
        t[len(cy) - 1] += 1
    return tuple(t)


def act(g, f):
    """(g.f)(x) = f(g^{-1} x): the colour f had at x is carried to g(x)."""
    out = [None] * len(f)
    for x in range(len(f)):
        out[g[x]] = f[x]
    return tuple(out)


def orbits_brute(group, n, k, keep=None):
    """The orbits of the group on colourings X -> {0..k-1}, optionally restricted to a stable subset."""
    seen, orbits = set(), []
    for f in product(range(k), repeat=n):
        if keep is not None and not keep(f):
            continue
        if f in seen:
            continue
        orb = {act(g, f) for g in group}
        seen |= orb
        orbits.append(orb)
    return orbits


def count_brute(group, n, k, keep=None):
    return len(orbits_brute(group, n, k, keep))


def count_formula(group, k):
    s = sum(Fraction(k) ** c(g) for g in group)
    r = s / len(group)
    assert r.denominator == 1
    return int(r)


def fixed_brute(g, n, k):
    return sum(1 for f in product(range(k), repeat=n) if act(g, f) == f)


a = symbols("a1:13")


def cycle_index(group):
    total = 0
    for g in group:
        term = 1
        for i, ci in enumerate(cycle_type(g)):
            term *= a[i] ** ci
        total += term
    return expand(Rational(1, len(group)) * total)


def inventory(group, colours):
    """Polya: substitute a_i = sum of i-th powers of the colour variables."""
    Z = cycle_index(group)
    subs = {a[i]: sum(v ** (i + 1) for v in colours) for i in range(len(a))}
    return expand(Z.subs(subs, simultaneous=True))


def inventory_brute(group, n, colours):
    k = len(colours)
    total = 0
    for orb in orbits_brute(group, n, k):
        f = next(iter(orb))
        m = 1
        for x in f:
            m *= colours[x]
        total += m
    return expand(total)


def ok(unit, note=""):
    print(f"{unit}: ok{(' (' + note + ')') if note else ''}")


# ---------------------------------------------------------------------------
# Cyclic and dihedral groups on the beads 0..n-1


def rot(n, j=1):
    return tuple((i + j) % n for i in range(n))


def refl(n, a_=0):
    return tuple((a_ - i) % n for i in range(n))


def cyclic(n):
    return [rot(n, j) for j in range(n)]


def dihedral(n):
    return cyclic(n) + [refl(n, j) for j in range(n)]


def phi(m):
    return sum(1 for j in range(1, m + 1) if gcd(j, m) == 1)


def divisors(m):
    return [d for d in range(1, m + 1) if m % d == 0]


def necklace_formula(n, k):
    s = sum(phi(d) * k ** (n // d) for d in divisors(n))
    assert s % n == 0
    return s // n


def bracelet_formula(n, k):
    N = Fraction(necklace_formula(n, k))
    if n % 2:
        r = N / 2 + Fraction(k ** ((n + 1) // 2), 2)
    else:
        r = N / 2 + Fraction(k ** (n // 2) + k ** (n // 2 + 1), 4)
    assert r.denominator == 1
    return int(r)


# ---------------------------------------------------------------------------
# Pair


def check_pair():
    u = "grp.actions.pair-necklaces-and-bracelets"
    # n = 4: rotations fix 16, 2, 4, 2; reflections through corners fix 8, through sides fix 4.
    C4, D4 = cyclic(4), dihedral(4)
    assert [fixed_brute(g, 4, 2) for g in C4] == [16, 2, 4, 2]
    refl4 = [g for g in D4 if g not in C4]
    assert sorted(fixed_brute(g, 4, 2) for g in refl4) == [4, 4, 8, 8]
    assert sorted(sum(1 for i in range(4) if g[i] == i) for g in refl4) == [0, 0, 2, 2]
    assert count_brute(C4, 4, 2) == 6 and count_brute(D4, 4, 2) == 6
    assert (16 + 2 + 4 + 2) // 4 == 6 and (24 + 8 + 8 + 4 + 4) // 8 == 6
    # n = 6: rotations fix 64, 2, 4, 8, 4, 2 (gcd cycles); reflections fix 16 (x3) and 8 (x3).
    C6, D6 = cyclic(6), dihedral(6)
    assert [fixed_brute(g, 6, 2) for g in C6] == [64, 2, 4, 8, 4, 2]
    assert [c(g) for g in C6] == [gcd(6, j) for j in range(6)]
    refl6 = [g for g in D6 if g not in C6]
    assert sorted(fixed_brute(g, 6, 2) for g in refl6) == [8, 8, 8, 16, 16, 16]
    assert sum(fixed_brute(g, 6, 2) for g in C6) == 84
    assert count_brute(C6, 6, 2) == 14 and count_brute(D6, 6, 2) == 13
    assert (84 + 48 + 24) == 156 and 156 // 12 == 13
    # The chiral necklace: black at beads 0, 1, 3; its mirror (black at 0, 2, 3) is not a rotation of it.
    f = tuple(1 if i in (0, 1, 3) else 0 for i in range(6))
    mirror = act(refl(6, 0), f)
    orbit_C = {act(g, f) for g in C6}
    assert mirror not in orbit_C
    assert tuple(1 if i in (0, 2, 3) else 0 for i in range(6)) in {act(g, mirror) for g in C6}
    # It is the only necklace of 6 beads in 2 colours not equal to its mirror image (14 - 13 = 1 pair).
    chiral = [o for o in orbits_brute(C6, 6, 2) if act(refl(6, 0), next(iter(o))) not in o]
    assert len(chiral) == 2
    assert all(sum(next(iter(o))) == 3 for o in chiral)
    # With three black beads: 4 necklaces, 3 bracelets.
    keep3 = lambda f: sum(f) == 3
    assert count_brute(C6, 6, 2, keep3) == 4 and count_brute(D6, 6, 2, keep3) == 3
    # s_a = r^a s_0, so the bracelet of f is the necklace of f together with the necklace of s_0 . f
    for n in (4, 6):
        assert all(refl(n, a_) == compose(rot(n, a_), refl(n, 0)) for a_ in range(n))
        for f in product(range(2), repeat=n):
            assert {act(g, f) for g in dihedral(n)} == {act(g, f) for g in cyclic(n)} | {
                act(g, act(refl(n, 0), f)) for g in cyclic(n)}
    ok(u)


# ---------------------------------------------------------------------------
# Statements and proofs


def check_colouring_count():
    u = "grp.actions.colouring-count"
    # g fixes exactly k^c(g) colourings, for every element of several groups, k = 1, 2, 3.
    groups = [dihedral(5), dihedral(6), closure([(1, 0, 2, 3), (1, 2, 3, 0)])]
    for G in groups:
        n = len(G[0])
        for k in (1, 2, 3):
            for g in G:
                assert fixed_brute(g, n, k) == k ** c(g)
            assert count_brute(G, n, k) == count_formula(G, k)
    # (g.f)(x) = f(g^{-1}x) is an action on colourings.
    G = dihedral(5)
    for g in G:
        for h in G:
            for f in product(range(2), repeat=5):
                assert act(compose(g, h), f) == act(g, act(h, f))
    ok(u, "k^c(g) fixed and the average, brute force for D5, D6, S4")


def check_necklace_count():
    u = "grp.actions.necklace-count"
    for n in range(1, 9):
        for k in (1, 2, 3, 4):
            if k ** n > 70000:
                continue
            assert count_brute(cyclic(n), n, k) == necklace_formula(n, k), (n, k)
    ok(u, "brute force against the formula for n <= 8, k <= 4")


def check_necklace_proofs():
    u = "grp.actions.necklace-count.proof-cycles-of-a-rotation"
    for n in range(1, 13):
        for j in range(n):
            g = rot(n, j)
            d = n // gcd(n, j)
            assert c(g) == gcd(n, j)
            assert all(len(cy) == d for cy in cycles(g))
        for d in divisors(n):
            assert sum(1 for j in range(n) if n // gcd(n, j) == d) == phi(d)
        assert sum(phi(d) for d in divisors(n)) == n
    ok(u)
    u = "grp.actions.necklace-count.proof-count-colourings-by-period"
    for n in range(1, 9):
        for k in (2, 3):
            if k ** n > 7000:
                continue
            A = {}
            for f in product(range(k), repeat=n):
                p = min(p for p in range(1, n + 1) if all(f[(i + p) % n] == f[i] for i in range(n)))
                assert n % p == 0
                A[p] = A.get(p, 0) + 1
                # the orbit of f has exactly p colourings, all of period p
                orb = {act(g, f) for g in cyclic(n)}
                assert len(orb) == p
                assert all(all(h[(i + p) % n] == h[i] for i in range(n)) and
                           not any(all(h[(i + q) % n] == h[i] for i in range(n)) for q in range(1, p))
                           for h in orb)
            for m in divisors(n):
                assert k ** m == sum(A.get(p, 0) for p in divisors(m))
            assert sum(Fraction(A.get(p, 0), p) for p in divisors(n)) == necklace_formula(n, k)
    ok(u)


def check_bracelet_count():
    u = "grp.actions.bracelet-count"
    for n in range(3, 9):
        for k in (1, 2, 3):
            if k ** n > 7000:
                continue
            assert count_brute(dihedral(n), n, k) == bracelet_formula(n, k), (n, k)
    # the remark: for n = 1, 2 every s_a is a rotation, and the formula still gives N(n, k)
    for n in (1, 2):
        assert all(refl(n, a_) in cyclic(n) for a_ in range(n))
        for k in range(1, 8):
            N = necklace_formula(n, k)
            Bf = (Fraction(N, 2) + Fraction(k ** ((n + 1) // 2), 2) if n % 2
                  else Fraction(N, 2) + Fraction(k ** (n // 2) + k ** (n // 2 + 1), 4))
            assert Bf == N == count_brute(cyclic(n), n, k)
    assert necklace_formula(2, 5) == (25 + 5) // 2
    u2 = "grp.actions.bracelet-count.proof-add-the-reflections-by-parity"
    for n in range(3, 13):
        refls = [refl(n, j) for j in range(n)]
        for s in refls:
            f = sum(1 for i in range(n) if s[i] == i)
            assert c(s) == (n + f) // 2
        fs = sorted(sum(1 for i in range(n) if s[i] == i) for s in refls)
        if n % 2:
            assert fs == [1] * n
        else:
            assert fs == [0] * (n // 2) + [2] * (n // 2)
    ok(u, "brute force for n = 3..8")
    ok(u2)


def cube_group():
    """Rotations of the cube with vertices (+-1, +-1, +-1), as 3x3 integer matrices, and their actions."""
    def mat_mul(A, B):
        return tuple(tuple(sum(A[i][t] * B[t][j] for t in range(3)) for j in range(3)) for i in range(3))

    def apply(A, v):
        return tuple(sum(A[i][t] * v[t] for t in range(3)) for i in range(3))

    qz = ((0, -1, 0), (1, 0, 0), (0, 0, 1))  # (a, b, c) -> (-b, a, c)
    qx = ((1, 0, 0), (0, 0, -1), (0, 1, 0))  # (a, b, c) -> (a, -c, b)
    I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    G, frontier = {I}, [I]
    while frontier:
        new = []
        for A in frontier:
            for B in (qz, qx):
                C = mat_mul(B, A)
                if C not in G:
                    G.add(C)
                    new.append(C)
        frontier = new
    G = sorted(G)
    faces = [v for v in product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == 1]
    verts = list(product((-1, 1), repeat=3))
    edges = [v for v in product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == 2]
    assert (len(G), len(faces), len(verts), len(edges)) == (24, 6, 8, 12)

    def perm_on(A, pts):
        return tuple(pts.index(apply(A, p)) for p in pts)

    return G, {name: [perm_on(A, pts) for A in G] for name, pts in
               (("faces", faces), ("vertices", verts), ("edges", edges))}, faces, verts, edges


def cube_kind(A):
    """Sort a rotation of the cube by its axis and angle."""
    tr = A[0][0] + A[1][1] + A[2][2]
    if tr == 3:
        return "identity"
    if tr == 1:
        return "face quarter"
    if tr == 0:
        return "vertex third"
    # tr == -1: a half turn; its axis is the fixed line, spanned by a column of A + I
    M = [[A[i][j] + (1 if i == j else 0) for j in range(3)] for i in range(3)]
    col = next(tuple(M[i][j] for i in range(3)) for j in range(3) if any(M[i][j] for i in range(3)))
    nz = sum(1 for x in col if x)
    return "face half" if nz == 1 else "edge half"


def check_cube():
    u = "grp.actions.cube-colourings"
    G, acts, faces, verts, edges = cube_group()
    kinds = [cube_kind(A) for A in G]
    counts = {kd: kinds.count(kd) for kd in set(kinds)}
    assert counts == {"identity": 1, "face quarter": 6, "face half": 3, "vertex third": 8, "edge half": 6}
    expected = {  # cycle types on faces, vertices, edges (lengths sorted)
        "identity": ([1] * 6, [1] * 8, [1] * 12),
        "face quarter": ([1, 1, 4], [4, 4], [4, 4, 4]),
        "face half": ([1, 1, 2, 2], [2, 2, 2, 2], [2] * 6),
        "vertex third": ([3, 3], [1, 1, 3, 3], [3, 3, 3, 3]),
        "edge half": ([2, 2, 2], [2, 2, 2, 2], [1, 1] + [2] * 5),
    }
    for i, A in enumerate(G):
        kd = kinds[i]
        got = tuple(sorted(len(cy) for cy in cycles(acts[name][i])) for name in ("faces", "vertices", "edges"))
        assert got == tuple(expected[kd]), (kd, got)
    K = symbols("k")
    pf = Rational(1, 24) * (K**6 + 3 * K**4 + 12 * K**3 + 8 * K**2)
    pv = Rational(1, 24) * (K**8 + 17 * K**4 + 6 * K**2)
    pe = Rational(1, 24) * (K**12 + 6 * K**7 + 3 * K**6 + 8 * K**4 + 6 * K**3)
    for name, poly in (("faces", pf), ("vertices", pv), ("edges", pe)):
        assert expand(Rational(1, 24) * sum(K ** c(g) for g in acts[name]) - poly) == 0
        for k in range(1, 5):
            assert poly.subs(K, k) == count_formula(acts[name], k)
    ok(u)
    u = "grp.actions.cube-colourings.proof-sort-the-rotations-by-axis"
    # the 48 signed permutation matrices; those of determinant 1 are exactly the 24 rotations
    def det3(A):
        return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
                + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))
    def mm(A, B):
        return tuple(tuple(sum(A[i][t] * B[t][j] for t in range(3)) for j in range(3)) for i in range(3))
    def tr(A):
        return tuple(tuple(A[j][i] for j in range(3)) for i in range(3))
    signed = []
    for pm in permutations(range(3)):
        for sg in product((1, -1), repeat=3):
            signed.append(tuple(tuple(sg[i] if j == pm[i] else 0 for j in range(3)) for i in range(3)))
    assert len(set(signed)) == 48
    flip = ((-1, 0, 0), (0, 1, 0), (0, 0, 1))
    pos = [A for A in signed if det3(A) == 1]
    assert len(pos) == 24 and sorted(pos) == sorted(G)
    assert sorted(mm(flip, A) for A in pos) == sorted(A for A in signed if det3(A) == -1)
    # sorted by the permutation of the coordinates and the signs: the five kinds
    def shape(A):
        pm = tuple(next(j for j in range(3) if A[i][j]) for i in range(3))
        fixed = [i for i in range(3) if pm[i] == i]
        if len(fixed) == 3:
            return "identity" if all(A[i][i] == 1 for i in range(3)) else "face half"
        if len(fixed) == 1:
            return "face quarter" if A[fixed[0]][fixed[0]] == 1 else "edge half"
        return "vertex third"
    assert all(shape(A) == cube_kind(A) for A in G)
    # the examples of the list
    ex = {"face quarter": [((0, -1, 0), (1, 0, 0), (0, 0, 1)), ((0, 1, 0), (-1, 0, 0), (0, 0, 1))],
          "face half": [((-1, 0, 0), (0, -1, 0), (0, 0, 1))],
          "vertex third": [((0, 0, 1), (1, 0, 0), (0, 1, 0))],
          "edge half": [((0, 1, 0), (1, 0, 0), (0, 0, -1)), ((0, -1, 0), (-1, 0, 0), (0, 0, -1))]}
    for kd, L in ex.items():
        assert all(A in G and cube_kind(A) == kd for A in L)
    # each third turn (e1 c, e2 a, e3 b) fixes the vertex (1, e2, e2 e3) and has order 3
    for e1, e2, e3 in product((1, -1), repeat=3):
        if e1 * e2 * e3 != 1:
            continue
        A = ((0, 0, e1), (e2, 0, 0), (0, e3, 0))
        v = (1, e2, e2 * e3)
        assert tuple(sum(A[i][t] * v[t] for t in range(3)) for i in range(3)) == v
        assert mm(A, mm(A, A)) == ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    # each kind is the set of conjugates P M P^-1 of its example by the signed permutation matrices
    for kd in counts:
        M0 = next(A for A in G if cube_kind(A) == kd)
        assert {mm(mm(P, M0), tr(P)) for P in signed} == {A for A in G if cube_kind(A) == kd}
    # round 2: the list as parametrised in the text, and the cycles of every member of each kind found directly
    def lin(rows):  # rows[i] = (coordinate index, sign): y_i = sign * x_index
        return tuple(tuple(sg if j == t else 0 for j in range(3)) for (t, sg) in rows)
    def app(A, v):
        return tuple(sum(A[i][t] * v[t] for t in range(3)) for i in range(3))
    I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    lattice = [v for v in product((-1, 0, 1), repeat=3) if any(v)]
    pts = faces + verts + edges
    for A in signed:  # a signed permutation matrix permutes face centres, vertices, edge midpoints
        for P in (faces, verts, edges):
            assert sorted(app(A, v) for v in P) == sorted(P)
    fam = {"identity": [I3], "face quarter": [], "face half": [], "vertex third": [], "edge half": []}
    for i, j in ((0, 1), (0, 2), (1, 2)):
        l = 3 - i - j
        for e in (1, -1):
            r = [None] * 3
            r[i], r[j], r[l] = (j, -e), (i, e), (l, 1)
            Q = lin(r)  # kind 2: y_i = -e x_j, y_j = e x_i, y_l = x_l
            r = [None] * 3
            r[i], r[j], r[l] = (j, e), (i, e), (l, -1)
            Hh = lin(r)  # kind 5: y_i = e x_j, y_j = e x_i, y_l = -x_l
            fam["face quarter"].append(Q)
            fam["edge half"].append(Hh)
            # kind 2: the square is the half turn about the x_l-axis; it fixes exactly the points with x_i = x_j = 0
            half = lin([(t, 1 if t == l else -1) for t in range(3)])
            assert mm(Q, Q) == half and mm(half, half) == I3 and half != I3
            assert [v for v in pts if app(half, v) == v] == [v for v in pts if v[i] == v[j] == 0]
            assert [v for v in faces if app(Q, v) == v] == [v for v in faces if v[i] == v[j] == 0]
            # kind 5: order 2; fixed points x_l = 0, x_i = e x_j; the fixed edge midpoints are the two named
            assert mm(Hh, Hh) == I3 and Hh != I3
            assert [v for v in lattice if app(Hh, v) == v] == [v for v in lattice if v[l] == 0 and v[i] == e * v[j]]
            m1 = [0] * 3
            m1[i], m1[j] = 1, e
            m1 = tuple(m1)
            assert sorted(v for v in edges if app(Hh, v) == v) == sorted([m1, tuple(-x for x in m1)])
            assert not any(app(Hh, v) == v for v in faces + verts)
        fam["face half"].append(lin([(t, 1 if t == 3 - i - j else -1) for t in range(3)]))
    first, second = [], []
    for e1, e2, e3 in product((1, -1), repeat=3):
        if e1 * e2 * e3 != 1:
            continue
        A1 = lin([(2, e1), (0, e2), (1, e3)])  # (e1 c, e2 a, e3 b)
        A2 = lin([(1, e1), (2, e2), (0, e3)])  # (e1 b, e2 c, e3 a)
        for A, v in ((A1, (1, e2, e2 * e3)), (A2, (1, e2 * e3, e3))):
            assert mm(A, mm(A, A)) == I3 and A != I3
            assert [w for w in lattice if app(A, w) == w] == sorted([v, tuple(-x for x in v)])
        # the inverse of a map of the first form is its square, of the second form, about the same diagonal
        inv = lin([(1, e1 * e3), (2, e1 * e2), (0, e2 * e3)])
        assert mm(A1, A1) == inv and mm(inv, A1) == I3 and inv != A1
        first.append((A1, (1, e2, e2 * e3)))
        second.append(inv)
        fam["vertex third"] += [A1, A2]
    assert len({v for _, v in first}) == 4  # four different fixed vertices with first coordinate 1
    assert sorted(second) == sorted(lin([(1, a1), (2, a2), (0, a3)]) for a1, a2, a3 in product((1, -1), repeat=3)
                                    if a1 * a2 * a3 == 1)
    for kd, L in fam.items():
        assert len(set(L)) == len(L) and set(L) == {A for A in G if cube_kind(A) == kd}, kd
    ok(u, "24 rotations = signed permutation matrices of determinant 1, sorted 1 + 6 + 3 + 8 + 6 as parametrised, "
          "fixed points and orders of every member, inverses of third turns, cycle types on faces, vertices, edges; "
          "also each kind one class under conjugation by the 48")
    return acts


def check_cube_numbers(acts):
    u = "grp.actions.eg-cube-numbers"
    F, V, E = acts["faces"], acts["vertices"], acts["edges"]
    assert count_brute(F, 6, 2) == 10 == count_formula(F, 2)
    assert count_brute(F, 6, 3) == 57 == count_formula(F, 3)
    assert count_brute(V, 8, 2) == 23 == count_formula(V, 2)
    assert count_brute(E, 12, 2) == 218 == count_formula(E, 2)
    distinct = lambda f: len(set(f)) == 6
    assert count_brute(F, 6, 6, distinct) == 30
    # by number of black faces: 1, 1, 2, 2, 2, 1, 1
    by = [count_brute(F, 6, 2, lambda f, m=m: sum(f) == m) for m in range(7)]
    assert by == [1, 1, 2, 2, 2, 1, 1]
    ok(u)


def check_distinct():
    u = "grp.actions.distinct-colourings"
    for G in (dihedral(5), cyclic(6), dihedral(4), closure([(1, 0, 2, 3), (1, 2, 3, 0)])):
        n = len(G[0])
        bij = [tuple(p) for p in permutations(range(n))]
        for f in bij:
            assert sum(1 for g in G if act(g, f) == f) == 1  # free
        assert count_brute(G, n, n, lambda f: len(set(f)) == n) == len(bij) // len(G)
    ok(u)
    ok("grp.actions.distinct-colourings.proof-the-action-on-bijections-is-free")
    ok("grp.actions.distinct-colourings.proof-only-the-identity-fixes-one")


def check_cycle_index():
    u = "grp.actions.eg-cycle-indices"
    a1, a2, a3, a4 = a[0], a[1], a[2], a[3]
    assert cycle_index(cyclic(4)) == expand(Rational(1, 4) * (a1**4 + a2**2 + 2 * a4))
    assert cycle_index(dihedral(4)) == expand(Rational(1, 8) * (a1**4 + 2 * a4 + 3 * a2**2 + 2 * a1**2 * a2))
    G, acts, *_ = cube_group()
    assert cycle_index(acts["faces"]) == expand(Rational(1, 24) * (
        a1**6 + 6 * a1**2 * a4 + 3 * a1**2 * a2**2 + 8 * a3**2 + 6 * a2**3))
    ok(u)


def check_polya():
    u = "grp.actions.polya-enumeration"
    b, w, r = symbols("b w r")
    for G in (cyclic(6), dihedral(6), dihedral(5), cyclic(4)):
        n = len(G[0])
        assert inventory(G, [b, w]) == inventory_brute(G, n, [b, w])
        if n <= 5:
            assert inventory(G, [b, w, r]) == inventory_brute(G, n, [b, w, r])
    G, acts, *_ = cube_group()
    assert inventory(acts["faces"], [b, w]) == inventory_brute(acts["faces"], 6, [b, w])
    ok(u, "inventories by the cycle index equal brute force")
    ok("grp.actions.polya-enumeration.proof-weighted-count-with-monomial-weights")
    u = "grp.actions.eg-six-bead-inventory"
    inv = sympy.Poly(inventory(cyclic(6), [b, w]), b, w)
    coeffs = [inv.coeff_monomial(b**m * w**(6 - m)) for m in range(7)]
    assert coeffs == [1, 1, 3, 4, 3, 1, 1]
    # the terms of the cycle index of C6 on 6 points
    a1, a2, a3, a6 = a[0], a[1], a[2], a[5]
    assert cycle_index(cyclic(6)) == expand(Rational(1, 6) * (a1**6 + a2**3 + 2 * a3**2 + 2 * a6))
    # the coefficient formula for m = 2, 3
    assert (comb(6, 2) + comb(3, 1)) // 6 == 3 and (comb(6, 3) + 2 * comb(2, 1)) // 6 == 4
    # the three necklaces with two black beads: black beads at distance 1, 2, 3 round the circle
    two = orbits_brute(cyclic(6), 6, 2, lambda f: sum(f) == 2)
    dist = sorted({min((j - i) % 6, (i - j) % 6) for (i, j) in [tuple(t for t in range(6) if f[t])
                                                                 for f in o]}.pop() for o in two)
    assert dist == [1, 2, 3]
    ok(u)


def check_tables():
    u = "grp.actions.eg-necklace-table"
    assert [necklace_formula(n, 2) for n in range(3, 8)] == [4, 6, 8, 14, 20]
    assert [necklace_formula(n, 3) for n in range(3, 8)] == [11, 24, 51, 130, 315]
    assert [bracelet_formula(n, 2) for n in range(3, 8)] == [4, 6, 8, 13, 18]
    assert [bracelet_formula(n, 3) for n in range(3, 8)] == [10, 21, 39, 92, 198]
    for n in range(3, 8):
        assert count_brute(cyclic(n), n, 2) == necklace_formula(n, 2)
        assert count_brute(dihedral(n), n, 2) == bracelet_formula(n, 2)
        if n <= 6:
            assert count_brute(cyclic(n), n, 3) == necklace_formula(n, 3)
            assert count_brute(dihedral(n), n, 3) == bracelet_formula(n, 3)
    ok(u)


def tetra():
    # A4 and S4 on the 4 faces of a tetrahedron (faces <-> opposite vertices).
    S4 = [tuple(p) for p in permutations(range(4))]
    A4 = [p for p in S4 if sympy.combinatorics.Permutation(list(p)).is_even]
    return A4, S4


def check_tetrahedron():
    u = "grp.actions.eg-tetrahedron"
    A4, S4 = tetra()
    K = symbols("k")
    p = Rational(1, 12) * (K**4 + 11 * K**2)
    assert expand(Rational(1, 12) * sum(K ** c(g) for g in A4) - p) == 0
    assert expand(Rational(1, 24) * sum(K ** c(g) for g in S4)
                  - Rational(1, 24) * (K**4 + 6 * K**3 + 11 * K**2 + 6 * K)) == 0
    assert [count_brute(A4, 4, k) for k in (2, 3, 4)] == [5, 15, 36]
    assert [count_brute(S4, 4, k) for k in (2, 3, 4)] == [5, 15, 35]
    # 4 different colours: 24/12 = 2 up to rotation, 24/24 = 1 up to all symmetries
    d = lambda f: len(set(f)) == 4
    assert count_brute(A4, 4, 4, d) == 2 and count_brute(S4, 4, 4, d) == 1
    # A4: identity c = 4; eight 3-cycles c = 2; three double transpositions c = 2
    assert sorted(c(g) for g in A4) == [2] * 11 + [4]
    # the stabiliser of a face has 3 elements, the orbit is all 4 faces: 4 x 3 = 12
    for x in range(4):
        assert sum(1 for g in A4 if g[x] == x) == 3 and {g[x] for g in A4} == set(range(4))
    # round 2: coordinates. The vertices of the cube with coordinate product 1, all at distance 2 sqrt 2
    T = [v for v in product((-1, 1), repeat=3) if v[0] * v[1] * v[2] == 1]
    assert sorted(T) == sorted([(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)])
    assert all(sum((a - b) ** 2 for a, b in zip(v, w)) == 8 for v in T for w in T if v != w)
    def app(A, v):
        return tuple(sum(A[i][t] * v[t] for t in range(3)) for i in range(3))
    def mm(A, B):
        return tuple(tuple(sum(A[i][t] * B[t][j] for t in range(3)) for j in range(3)) for i in range(3))
    signed = []
    for pm in permutations(range(3)):
        for sg in product((1, -1), repeat=3):
            signed.append((tuple(tuple(sg[i] if j == pm[i] else 0 for j in range(3)) for i in range(3)), sg))
    G, *_ = cube_group()
    keep = [A for A, sg in signed if sg[0] * sg[1] * sg[2] == 1]
    assert all(sorted(app(A, v) for v in T) == sorted(T) for A in keep)
    assert not any(sorted(app(A, v) for v in T) == sorted(T) for A, sg in signed if sg[0] * sg[1] * sg[2] == -1)
    rot12 = [A for A in keep if A in G]
    assert len(rot12) == 12
    assert sorted(cube_kind(A) for A in rot12) == sorted(["identity"] + ["face half"] * 3 + ["vertex third"] * 8)
    perm = lambda A: tuple(T.index(app(A, v)) for v in T)
    assert sorted(perm(A) for A in rot12) == sorted(A4)  # as permutations of the four vertices: A4
    assert sorted(perm(A) for A in keep) == sorted(S4)  # the 24 isometries give all of S4
    M = ((0, 0, 1), (1, 0, 0), (0, 1, 0))  # (a, b, c) -> (c, a, b)
    assert sorted(A for A in rot12 if app(A, (1, 1, 1)) == (1, 1, 1)) == sorted([((1, 0, 0), (0, 1, 0), (0, 0, 1)), M, mm(M, M)])
    assert [app(M, v) for v in [(1, -1, -1), (-1, 1, -1), (-1, -1, 1)]] == [(-1, 1, -1), (-1, -1, 1), (1, -1, -1)]
    hz = ((-1, 0, 0), (0, -1, 0), (0, 0, 1))
    assert app(hz, (1, 1, 1)) == (-1, -1, 1) and app(hz, (-1, -1, 1)) == (1, 1, 1)
    assert tuple((a + b) // 2 for a, b in zip((1, 1, 1), (-1, -1, 1))) == (0, 0, 1)
    for A in rot12:  # third turns fix exactly one vertex; half turns none
        fixed = sum(1 for v in T if app(A, v) == v)
        assert fixed == {"identity": 4, "face half": 0, "vertex third": 1}[cube_kind(A)]
    ok(u)


def dodecahedron_faces():
    """The rotation group of the icosahedron, acting on its 12 vertices (the faces of the dodecahedron)."""
    import math
    t = (1 + 5 ** 0.5) / 2
    V = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            V += [(0, s1, s2 * t), (s1, s2 * t, 0), (s2 * t, 0, s1)]

    def rot_matrix(axis, ang):
        x, y, z = axis
        nrm = math.sqrt(x * x + y * y + z * z)
        x, y, z = x / nrm, y / nrm, z / nrm
        cs, sn = math.cos(ang), math.sin(ang)
        return [[cs + x * x * (1 - cs), x * y * (1 - cs) - z * sn, x * z * (1 - cs) + y * sn],
                [y * x * (1 - cs) + z * sn, cs + y * y * (1 - cs), y * z * (1 - cs) - x * sn],
                [z * x * (1 - cs) - y * sn, z * y * (1 - cs) + x * sn, cs + z * z * (1 - cs)]]

    def as_perm(M):
        out = []
        for v in V:
            w = tuple(sum(M[i][j] * v[j] for j in range(3)) for i in range(3))
            idx = [i for i, u in enumerate(V) if max(abs(w[q] - u[q]) for q in range(3)) < 1e-9]
            assert len(idx) == 1
            out.append(idx[0])
        return tuple(out)

    g5 = as_perm(rot_matrix(V[0], 2 * math.pi / 5))
    g2 = as_perm(rot_matrix((0, 0, 1), math.pi))
    G = closure([g5, g2])
    return G


def check_dodecahedron():
    u = "grp.actions.eg-dodecahedron"
    G = dodecahedron_faces()
    assert len(G) == 60
    types = sorted(tuple(sorted(len(cy) for cy in cycles(g))) for g in G)
    from collections import Counter
    ct = Counter(types)
    assert ct == Counter({(1,) * 12: 1, (1, 1, 5, 5): 24, (3, 3, 3, 3): 20, (2,) * 6: 15})
    K = symbols("k")
    p = Rational(1, 60) * (K**12 + 15 * K**6 + 44 * K**4)
    assert expand(Rational(1, 60) * sum(K ** c(g) for g in G) - p) == 0
    assert count_brute(G, 12, 2) == 96
    # a whole number for every k (k modulo 60 is enough)
    assert all((k ** 12 + 15 * k ** 6 + 44 * k ** 4) % 60 == 0 for k in range(60))
    ok(u)


def check_neighbours():
    u = "grp.actions.eg-neighbouring-beads-differ"
    C4 = cyclic(4)
    proper = lambda f: all(f[i] != f[(i + 1) % 4] for i in range(4))
    fixed = [sum(1 for f in product(range(3), repeat=4) if proper(f) and act(g, f) == f) for g in C4]
    assert fixed == [18, 0, 6, 0]
    assert count_brute(C4, 4, 3, proper) == 6
    assert [3 ** c(g) for g in C4] == [81, 3, 9, 3] and (81 + 3 + 9 + 3) // 4 == 24
    ok(u)


# ---------------------------------------------------------------------------
# False statements


def check_false():
    u = "grp.actions.false-divide-by-the-order-of-the-group"
    swap = [(0, 1), (1, 0)]
    assert count_brute(swap, 2, 2) == 3 and Fraction(4, 2) == 2
    ok(u)
    u = "grp.actions.false-reflections-halve-the-count"
    assert count_brute(cyclic(3), 3, 2) == 4 == count_brute(dihedral(3), 3, 2)
    # B = (N + S)/2, S the number of necklaces equal to their mirror images:
    # S = k^((n+1)/2) for odd n, (k^(n/2) + k^(n/2+1))/2 for even n; never 0
    for n in range(3, 11):
        for k in (2, 3):
            if k ** n > 60000:
                continue
            orbs = orbits_brute(cyclic(n), n, k)
            S = sum(1 for o in orbs if act(refl(n, 0), next(iter(o))) in o)
            N, B = len(orbs), bracelet_formula(n, k)
            assert 2 * B == N + S and S >= k
            assert S == (k ** ((n + 1) // 2) if n % 2 else (k ** (n // 2) + k ** (n // 2 + 1)) // 2)
    assert 2 * bracelet_formula(3, 2) - necklace_formula(3, 2) == 4
    ok(u)
    u = "grp.actions.false-two-colour-necklaces-are-symmetric"
    for n in range(1, 6):
        assert necklace_formula(n, 2) == bracelet_formula(n, 2) if n >= 3 else True
        assert count_brute(cyclic(n), n, 2) == count_brute(dihedral(n) if n >= 3 else cyclic(n), n, 2)
    assert (necklace_formula(6, 2), bracelet_formula(6, 2)) == (14, 13)
    ok(u)
    u = "grp.actions.false-count-depends-only-on-the-group"
    regular = [(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)]
    other = [(0, 1, 2, 3), (1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2)]
    assert closure(regular[1:]) == sorted(regular) and closure(other[1:]) == sorted(other)
    assert count_brute(regular, 4, 2) == 7 and count_brute(other, 4, 2) == 9
    # both faithful, same group (every non-identity element of order 2, abelian of order 4)
    for G in (regular, other):
        assert all(compose(g, g) == (0, 1, 2, 3) for g in G)
        assert all(compose(g, h) == compose(h, g) for g in G for h in G)
    # the remark: S4 on the 6 edges of a tetrahedron (= on 2-subsets of 4 points) gives 11 in 2 colours
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    S4 = [tuple(p) for p in permutations(range(4))]
    on_edges = [tuple(pairs.index(tuple(sorted((s[i], s[j])))) for (i, j) in pairs) for s in S4]
    assert count_brute(on_edges, 6, 2) == 11
    a1, a2, a3, a4 = a[0], a[1], a[2], a[3]
    zS4 = expand(Rational(1, 24) * (a1**6 + 9 * a1**2 * a2**2 + 8 * a3**2 + 6 * a2 * a4))
    assert cycle_index(on_edges) == zS4 and 64 + 144 + 32 + 24 == 264 == 11 * 24
    _, cacts, *_ = cube_group()
    assert cycle_index(cacts["faces"]) != zS4
    ok(u)
    u = "grp.actions.false-distinct-colourings-without-faithful"
    # D4 acting on the 2 diagonals of a square: kernel of order 4
    # beads 0..3 are the corners; the diagonals are {0, 2} (number 0) and {1, 3} (number 1)
    D4 = dihedral(4)
    diag = lambda g: (0, 1) if g[0] in (0, 2) else (1, 0)
    for g in D4:
        assert all((g[i] % 2 == i % 2) == (diag(g) == (0, 1)) for i in range(4))
    D4_on_diagonals = [diag(g) for g in D4]
    assert sorted(D4_on_diagonals).count((0, 1)) == 4 and sorted(D4_on_diagonals).count((1, 0)) == 4
    assert count_brute(D4_on_diagonals, 2, 2, lambda f: f[0] != f[1]) == 1
    assert Fraction(2, 8) == Fraction(1, 4)
    ok(u)


# ---------------------------------------------------------------------------
# Exercises


def check_exercises(acts):
    X = "x.grp.actions.colourings."
    # 01: necklaces with a prime number of beads
    for (p, k, val) in ((7, 2, 20), (7, 3, 315), (5, 3, 51), (5, 2, 8)):
        assert necklace_formula(p, k) == val == (k ** p - k) // p + k
    assert count_brute(cyclic(7), 7, 2) == 20 and count_brute(cyclic(5), 5, 3) == 51
    ok(X + "01")
    # 02: benzene rings: hexagon under D6
    D6 = dihedral(6)
    assert count_brute(D6, 6, 2) == 13 and count_brute(D6, 6, 3) == 92
    assert count_brute(D6, 6, 2, lambda f: sum(f) == 2) == 3
    two = lambda f: sum(f) == 2
    fx = sorted(sum(1 for f in product(range(2), repeat=6) if two(f) and act(g, f) == f) for g in D6)
    assert fx == [0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 15] and sum(fx) == 36
    assert count_brute(D6, 6, 3, lambda f: sorted(f) == [0, 0, 0, 0, 1, 2]) == 3
    # the three: chlorines adjacent, with one corner between them, opposite
    dist = sorted(min((j - i) % 6, (i - j) % 6) for (i, j) in
                  [tuple(t for t in range(6) if next(iter(o))[t]) for o in orbits_brute(D6, 6, 2, two)])
    assert dist == [1, 2, 3]
    ok(X + "02")
    # 05: the flawed count with edge half turns fixing 2 faces gives 12 instead of 10
    wrong = (64 + 6 * 8 + 3 * 16 + 8 * 4 + 6 * 16)
    assert wrong == 288 and wrong // 24 == 12
    right = (64 + 6 * 8 + 3 * 16 + 8 * 4 + 6 * 8)
    assert right == 240 and right // 24 == 10
    ok(X + "05")
    # 06: true-false
    for n in range(1, 6):
        G = dihedral(n) if n >= 3 else cyclic(n)
        assert count_brute(cyclic(n), n, 2) == count_brute(G, n, 2)
    for G in (dihedral(5), cyclic(6), acts["faces"]):
        n = len(G[0])
        for k in (2, 3):
            assert count_formula(G, k) >= Fraction(k ** n, len(G))
    # (c): D4 on 2 diagonals gives (k^2 + k)/2
    D4diag = [(0, 1)] * 4 + [(1, 0)] * 4
    for k in range(1, 6):
        assert count_formula(D4diag, k) == (k * k + k) // 2
    # (d): a colouring and its images use each colour equally often (instances)
    for G in (dihedral(5), acts["faces"]):
        n = len(G[0])
        for f in product(range(3), repeat=n):
            assert all(sorted(act(g, f)) == sorted(f) for g in G)
    # (e): C_p acting without fixed points
    for p, m in ((3, 2), (5, 2), (2, 3)):
        n = p * m
        gen = tuple((i // p) * p + ((i % p) + 1) % p for i in range(n))
        G = closure([gen])
        assert len(G) == p
        for k in (2, 3):
            if k ** n > 70000:
                continue
            assert count_brute(G, n, k) == (k ** n - k ** m) // p + k ** m
    ok(X + "06")
    # 07: cube faces with given numbers of each colour; die numberings
    F = acts["faces"]
    assert count_brute(F, 6, 2, lambda f: sum(f) == 3) == 2
    assert count_brute(F, 6, 3, lambda f: sorted(f) == [0, 0, 1, 1, 2, 2]) == 6
    assert count_brute(F, 6, 6, lambda f: len(set(f)) == 6) == 30
    _, _, faces, _, _ = cube_group()
    opp = [faces.index(tuple(-x for x in v)) for v in faces]
    die = lambda f: len(set(f)) == 6 and all(f[i] + f[opp[i]] == 5 for i in range(6))  # labels 0..5: 0+5 etc.
    assert sum(1 for f in product(range(6), repeat=6) if die(f)) == 48
    assert count_brute(F, 6, 6, die) == 2
    # Polya arithmetic of the solution
    assert (90 + 3 * 6 + 6 * 6) == 144 and (20 + 3 * 4 + 8 * 2) == 48
    ok(X + "07")
    # 08: D5 cycle index, inventory 1,1,2,2,1,1, value 39 at k = 3
    a1, a2, a5 = a[0], a[1], a[4]
    D5 = dihedral(5)
    assert cycle_index(D5) == expand(Rational(1, 10) * (a1**5 + 4 * a5 + 5 * a1 * a2**2))
    b, w = symbols("b w")
    inv = sympy.Poly(inventory(D5, [b, w]), b, w)
    assert [inv.coeff_monomial(b**m * w**(5 - m)) for m in range(6)] == [1, 1, 2, 2, 1, 1]
    assert count_formula(D5, 3) == 39 == count_brute(D5, 5, 3)
    ok(X + "08")
    # 09: boards
    def board(m):
        cells = [(i, j) for i in range(m) for j in range(m)]
        r = tuple(cells.index((j, m - 1 - i)) for (i, j) in cells)
        s = tuple(cells.index((i, m - 1 - j)) for (i, j) in cells)
        return closure([r, s])
    B2, B3 = board(2), board(3)
    assert len(B2) == 8 and len(B3) == 8
    assert count_brute(B2, 4, 2) == 6 == count_formula(B2, 2)
    assert count_brute(B3, 9, 2) == 102 == count_formula(B3, 2)
    assert sorted(c(g) for g in B3) == [3, 3, 5, 6, 6, 6, 6, 9]
    ok(X + "09")
    # 10: smallest n with a necklace different from its mirror image
    def has_chiral(n, k):
        G = cyclic(n)
        return any(act(refl(n, 0), next(iter(o))) not in o for o in orbits_brute(G, n, k))
    assert [has_chiral(n, 2) for n in range(1, 7)] == [False] * 5 + [True]
    assert [has_chiral(n, 3) for n in range(1, 4)] == [False, False, True]
    f = (0, 1, 2)
    assert act(refl(3, 0), f) not in {act(g, f) for g in cyclic(3)}
    # the reduction: s_a = r^a s_0, s_0 r^j = r^-j s_0, and N - B is the number of mirror pairs
    for n in range(3, 9):
        assert all(refl(n, a_) == compose(rot(n, a_), refl(n, 0)) for a_ in range(n))
        assert all(compose(refl(n, 0), rot(n, j)) == compose(rot(n, -j % n), refl(n, 0)) for j in range(n))
        orbs = orbits_brute(cyclic(n), n, 2)
        chir = sum(1 for o in orbs if act(refl(n, 0), next(iter(o))) not in o)
        assert chir % 2 == 0 and necklace_formula(n, 2) - bracelet_formula(n, 2) == chir // 2
    ok(X + "10")
    # 11: graphs on 5 vertices
    pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    S5 = [tuple(p) for p in permutations(range(5))]
    on_edges = [tuple(pairs.index(tuple(sorted((s[i], s[j])))) for (i, j) in pairs) for s in S5]
    assert count_brute(on_edges, 10, 2) == 34 == count_formula(on_edges, 2)
    by = [count_brute(on_edges, 10, 2, lambda f, m=m: sum(f) == m) for m in range(11)]
    assert by == [1, 1, 2, 4, 6, 6, 6, 4, 2, 1, 1]
    # cycles on edges by class: e 10, (12) 7, (12)(34) 6, (123) 4, (123)(45) 3, (1234) 3, (12345) 2
    from sympy.combinatorics import Permutation
    table = {}
    for s, g in zip(S5, on_edges):
        ct = tuple(sorted(len(cy) for cy in cycles(s)))
        table.setdefault(ct, set()).add(c(g))
    assert table == {(1, 1, 1, 1, 1): {10}, (1, 1, 1, 2): {7}, (1, 2, 2): {6}, (1, 1, 3): {4},
                     (2, 3): {3}, (1, 4): {3}, (5,): {2}}
    sizes = {ct: sum(1 for s in S5 if tuple(sorted(len(cy) for cy in cycles(s))) == ct) for ct in table}
    assert sizes == {(1, 1, 1, 1, 1): 1, (1, 1, 1, 2): 10, (1, 2, 2): 15, (1, 1, 3): 20, (2, 3): 20,
                     (1, 4): 30, (5,): 24}
    assert 1024 + 10 * 128 + 15 * 64 + 20 * 16 + 20 * 8 + 30 * 8 + 24 * 4 == 4080 == 34 * 120
    ok(X + "11")
    # 12: necklaces with exactly m black beads
    for n in range(1, 10):
        for m in range(n + 1):
            s = sum(phi(d) * comb(n // d, m // d) for d in divisors(gcd(n, m)))
            assert s % n == 0
            assert count_brute(cyclic(n), n, 2, lambda f, m=m: sum(f) == m) == s // n
    ok(X + "12")
    # 13: n divides the sum; primitive necklaces
    for n in range(1, 31):
        for k in range(1, 8):
            assert sum(phi(d) * k ** (n // d) for d in divisors(n)) % n == 0
    for n in range(1, 9):
        for k in (2, 3):
            if k ** n > 7000:
                continue
            L = {}
            for d in divisors(n):
                prim = [o for o in orbits_brute(cyclic(d), d, k) if len(o) == d]
                L[d] = len(prim)
            assert k ** n == sum(d * L[d] for d in divisors(n))
            assert necklace_formula(n, k) == sum(L.values())
    assert [len([o for o in orbits_brute(cyclic(d), d, 2) if len(o) == d]) for d in (1, 2, 3, 6)] == [2, 1, 2, 9]
    fix2 = {f for f in product(range(2), repeat=6) if act(rot(6, 2), f) == f}
    fix3 = {f for f in product(range(2), repeat=6) if act(rot(6, 3), f) == f}
    nonprim = {f for f in product(range(2), repeat=6) if any(act(rot(6, j), f) == f for j in range(1, 6))}
    assert (len(fix2), len(fix3), len(fix2 & fix3)) == (4, 8, 2) and nonprim == fix2 | fix3
    assert len(nonprim) == 10 and 64 - 10 == 54 == 6 * 9
    assert 1 * 2 + 2 * 1 + 3 * 2 + 6 * 9 == 64 and 2 + 1 + 2 + 9 == 14 == necklace_formula(6, 2)
    # the repetition of a primitive colouring of p beads has period p (n <= 8, k = 2)
    for n in range(1, 9):
        for p_ in divisors(n):
            for h in product(range(2), repeat=p_):
                if any(all(h[(t + q) % p_] == h[t] for t in range(p_)) for q in range(1, p_)):
                    continue
                f = tuple(h[i % p_] for i in range(n))
                assert min(q for q in range(1, n + 1) if all(f[(i + q) % n] == f[i] for i in range(n))) == p_
    ok(X + "13")
    # 14: cube faces in 2 colours up to rotation and exchange of colours: 6
    swapG = [(g, s) for g in F for s in (0, 1)]
    seen, orbs = set(), 0
    for f in product(range(2), repeat=6):
        if f in seen:
            continue
        orbs += 1
        for g, s in swapG:
            h = act(g, f)
            seen.add(tuple(x ^ s for x in h))
    assert orbs == 6
    fixed = []
    for g in F:
        lens = [len(cy) for cy in cycles(g)]
        fx = sum(1 for f in product(range(2), repeat=6) if tuple(1 - x for x in act(g, f)) == f)
        assert fx == (2 ** len(lens) if all(L % 2 == 0 for L in lens) else 0)
        fixed.append(fx)
    assert sorted(fixed) == [0] * 18 + [8] * 6
    assert (240 + 48) // 48 == 6
    ok(X + "14")
    # 15: chiral pairs for n = 6, 7, 8 in 2 colours; three black beads chiral iff gaps distinct
    for n, pairs_ in ((6, 1), (7, 2), (8, 6)):
        assert necklace_formula(n, 2) - bracelet_formula(n, 2) == pairs_
        chir = [o for o in orbits_brute(cyclic(n), n, 2) if act(refl(n, 0), next(iter(o))) not in o]
        assert len(chir) == 2 * pairs_
    assert (necklace_formula(8, 2), bracelet_formula(8, 2)) == (36, 30)
    for n in range(3, 11):
        for o in orbits_brute(cyclic(n), n, 2, lambda f: sum(f) == 3):
            f = next(iter(o))
            blacks = [i for i in range(n) if f[i]]
            gaps = [(blacks[(t + 1) % 3] - blacks[t] - 1) % n for t in range(3)]
            chiral = act(refl(n, 0), f) not in o
            assert chiral == (len(set(gaps)) == 3)
    # for n = 8 the chiral pairs by number of black beads: 3 -> 2 pairs, 4 -> 2, 5 -> 2
    chir8 = [o for o in orbits_brute(cyclic(8), 8, 2) if act(refl(8, 0), next(iter(o))) not in o]
    from collections import Counter
    assert Counter(sum(next(iter(o))) for o in chir8) == Counter({3: 4, 4: 4, 5: 4})
    # the ten necklaces of 8 beads with 4 black, by their gap sequences; the two chiral pairs
    def gaps(f):
        n_ = len(f)
        bl = [i for i in range(n_) if f[i]]
        return tuple((bl[(t + 1) % len(bl)] - bl[t] - 1) % n_ for t in range(len(bl)))
    def canon(seq):
        return max(seq[t:] + seq[:t] for t in range(len(seq)))
    four = orbits_brute(cyclic(8), 8, 2, lambda f: sum(f) == 4)
    listed = [(4, 0, 0, 0), (3, 1, 0, 0), (3, 0, 1, 0), (3, 0, 0, 1), (2, 2, 0, 0), (2, 0, 2, 0),
              (2, 1, 1, 0), (2, 1, 0, 1), (2, 0, 1, 1), (1, 1, 1, 1)]
    assert len(four) == 10 and sorted(canon(gaps(next(iter(o)))) for o in four) == sorted(canon(q) for q in listed)
    chiral_seqs = sorted(canon(q) for q in listed if canon(q[::-1]) != canon(q))
    assert chiral_seqs == sorted(canon(q) for q in [(3, 1, 0, 0), (3, 0, 0, 1), (2, 1, 1, 0), (2, 0, 1, 1)])
    assert canon((0, 0, 1, 3)) == canon((3, 0, 0, 1)) and canon((0, 1, 1, 2)) == canon((2, 0, 1, 1))
    # n = 6 and n = 7 lists of part (b)
    assert canon((0, 2, 1)) == canon((2, 1, 0)) and canon((0, 1, 2)) != canon((0, 2, 1))
    chir7 = [o for o in orbits_brute(cyclic(7), 7, 2) if act(refl(7, 0), next(iter(o))) not in o]
    assert sorted(sum(next(iter(o))) for o in chir7) == [3, 3, 4, 4]
    assert sorted(canon(gaps(next(iter(o)))) for o in chir7 if sum(next(iter(o))) == 3) == sorted(
        [canon((0, 1, 3)), canon((0, 3, 1))])
    f4 = tuple(1 if i in (0, 2, 3, 4) else 0 for i in range(7))
    assert gaps(f4) == (1, 0, 0, 2) and canon((2, 0, 0, 1)) != canon((1, 0, 0, 2))
    assert sorted(canon(gaps(next(iter(o)))) for o in chir7 if sum(next(iter(o))) == 4) == sorted(
        [canon((1, 0, 0, 2)), canon((2, 0, 0, 1))])
    assert gaps(tuple(1 - x for x in f4)) == (3, 0, 1) and canon((3, 0, 1)) == canon((0, 1, 3))
    # the number of necklaces equal to their mirror images, and the bound S/N <= n 2^(1 - n/2)
    for n in range(3, 13):
        S = 2 * bracelet_formula(n, 2) - necklace_formula(n, 2)
        assert S == (2 ** ((n + 1) // 2) if n % 2 else 3 * 2 ** (n // 2 - 1))
        assert S <= 2 ** (n / 2 + 1) and necklace_formula(n, 2) >= 2 ** n / n
        if n % 2:
            assert necklace_formula(n, 2) - bracelet_formula(n, 2) == Fraction(necklace_formula(n, 2) - S, 2)
    ok(X + "15")
    # 16: neighbouring beads different, up to rotation
    def proper_cycle(d, k):
        return (k - 1) ** d + (-1) ** d * (k - 1)
    for n in range(2, 8):
        for k in (2, 3, 4):
            if k ** n > 20000:
                continue
            prop = lambda f, n=n: all(f[i] != f[(i + 1) % n] for i in range(n))
            brute = count_brute(cyclic(n), n, k, prop)
            s = sum(phi(n // d) * proper_cycle(d, k) for d in divisors(n))
            assert s % n == 0 and s // n == brute, (n, k)
            for j in range(n):
                g = rot(n, j)
                fx = sum(1 for f in product(range(k), repeat=n) if prop(f) and act(g, f) == f)
                assert fx == proper_cycle(gcd(n, j), k)
    s6 = sum(phi(6 // d) * proper_cycle(d, 3) for d in divisors(6))
    assert s6 == 84 and s6 // 6 == 14
    assert sum(phi(5 // d) * proper_cycle(d, 3) for d in divisors(5)) == 30
    for d in range(3, 9):
        for k in (2, 3):
            if k ** d > 7000:
                continue
            assert sum(1 for f in product(range(k), repeat=d)
                       if all(f[i] != f[(i + 1) % d] for i in range(d))) == proper_cycle(d, k)
    ok(X + "16")


def main():
    check_pair()
    check_colouring_count()
    check_necklace_count()
    check_necklace_proofs()
    check_bracelet_count()
    acts = check_cube()
    check_cube_numbers(acts)
    check_distinct()
    check_cycle_index()
    check_polya()
    check_tables()
    check_tetrahedron()
    check_dodecahedron()
    check_neighbours()
    check_false()
    check_exercises(acts)


if __name__ == "__main__":
    main()
