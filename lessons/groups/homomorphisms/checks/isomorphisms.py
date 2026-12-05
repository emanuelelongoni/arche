"""Checks of the concrete claims in 02-isomorphisms.md.

Run from anywhere: python3 checks/isomorphisms.py
Plain Python, no dependencies. Permutations of 1..n are tuples p with p[i - 1] = p(i), and they
compose right to left, as in the lesson: compose(p, q)(i) = p(q(i)).
"""
import math
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def done(unit):
    print("ok", unit)


# --- permutations -----------------------------------------------------------------------------

def perm(n, *cycles):
    img = list(range(1, n + 1))
    for c in cycles:
        for a, b in zip(c, c[1:] + c[:1]):
            img[a - 1] = b
    return tuple(img)


def compose(p, q):
    """p after q: first q, then p."""
    return tuple(p[q[i] - 1] for i in range(len(q)))


def inverse_perm(p):
    inv = [0] * len(p)
    for i, x in enumerate(p):
        inv[x - 1] = i + 1
    return tuple(inv)


def prod_perm(*ps):
    out = ps[-1]
    for p in reversed(ps[:-1]):
        out = compose(p, out)
    return out


def ident(n):
    return tuple(range(1, n + 1))


def generate(gens, mul, e):
    elts, frontier = {e}, [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in elts:
                    elts.add(y)
                    new.append(y)
        frontier = new
    return elts


# --- finite groups given by elements, product and identity ------------------------------------

class Group:
    def __init__(self, elements, mul, e, name=""):
        self.el = list(elements)
        self.mul = mul
        self.e = e
        self.name = name

    def order_of(self, g):
        k, x = 1, g
        while x != self.e:
            x = self.mul(x, g)
            k += 1
        return k

    def profile(self):
        return dict(sorted(Counter(self.order_of(g) for g in self.el).items()))

    def abelian(self):
        return all(self.mul(a, b) == self.mul(b, a) for a in self.el for b in self.el)

    def centre(self):
        return [z for z in self.el if all(self.mul(z, g) == self.mul(g, z) for g in self.el)]

    def squares(self):
        return {self.mul(g, g) for g in self.el}

    def inv(self, g):
        return next(h for h in self.el if self.mul(g, h) == self.e)

    def is_group(self):
        S = set(self.el)
        assert self.e in S
        for a in self.el:
            assert self.mul(self.e, a) == a == self.mul(a, self.e)
            assert any(self.mul(a, b) == self.e for b in self.el)
            for b in self.el:
                assert self.mul(a, b) in S
                for c in self.el:
                    assert self.mul(self.mul(a, b), c) == self.mul(a, self.mul(b, c))
        return True

    def subgroups(self):
        """All subgroups, by testing every subset containing e (for small groups only)."""
        others = [g for g in self.el if g != self.e]
        out = []
        for r in range(len(others) + 1):
            for c in combinations(others, r):
                S = set(c) | {self.e}
                if all(self.mul(a, b) in S for a in S for b in S):
                    out.append(frozenset(S))
        return out


def cyclic(n):
    return Group(range(n), lambda a, b: (a + b) % n, 0, f"C{n}")


def direct(*gs):
    def mul(x, y):
        return tuple(g.mul(a, b) for g, a, b in zip(gs, x, y))
    return Group(list(product(*[g.el for g in gs])), mul, tuple(g.e for g in gs))


def dihedral(n):
    """D_n of order 2n: (i, k) stands for s^i r^k; s r s^-1 = r^-1."""
    def mul(x, y):
        i, k = x
        j, l = y
        return ((i + j) % 2, ((-1) ** j * k + l) % n)
    return Group([(i, k) for i in range(2) for k in range(n)], mul, (0, 0), f"D{n}")


def dicyclic(m):
    """Order 4m: (i, j) stands for a^i b^j with a^(2m) = e, b^2 = a^m, b a b^-1 = a^-1."""
    def mul(x, y):
        i, j = x
        k, l = y
        return ((i + (-1) ** j * k + m * j * l) % (2 * m), (j + l) % 2)
    return Group([(i, j) for i in range(2 * m) for j in range(2)], mul, (0, 0), f"Dic{m}")


def perm_group(gens):
    n = len(gens[0])
    return Group(generate(gens, compose, ident(n)), compose, ident(n))


# Q_8 as signed quaternion units: (sign, unit) with unit in 1, i, j, k
QT = {('1', u): (1, u) for u in '1ijk'}
QT.update({(u, '1'): (1, u) for u in '1ijk'})
QT.update({('i', 'i'): (-1, '1'), ('j', 'j'): (-1, '1'), ('k', 'k'): (-1, '1'),
           ('i', 'j'): (1, 'k'), ('j', 'k'): (1, 'i'), ('k', 'i'): (1, 'j'),
           ('j', 'i'): (-1, 'k'), ('k', 'j'): (-1, 'i'), ('i', 'k'): (-1, 'j')})


def qmul(x, y):
    s, u = QT[(x[1], y[1])]
    return (x[0] * y[0] * s, u)


Q8 = Group([(s, u) for s in (1, -1) for u in '1ijk'], qmul, (1, '1'), "Q8")
ONE, MINUS = (1, '1'), (-1, '1')
qi, qj, qk = (1, 'i'), (1, 'j'), (1, 'k')


def is_hom(G, H, f):
    return all(f[G.mul(a, b)] == H.mul(f[a], f[b]) for a in G.el for b in G.el)


# --- geometric models of the triangle and the square ------------------------------------------

def symmetries_as_permutations(n):
    """Corners k = 1..n at angle 90 + 360(k-1)/n degrees; rotations by 360/n and reflections
    in lines through the centre at angle 90 + 180 m/n degrees. Returns (name, permutation)."""
    corners = [(math.cos(math.radians(90 + 360 * k / n)), math.sin(math.radians(90 + 360 * k / n)))
               for k in range(n)]

    def to_perm(M):
        img = []
        for (x, y) in corners:
            u, v = M[0][0] * x + M[0][1] * y, M[1][0] * x + M[1][1] * y
            img.append(1 + min(range(n), key=lambda c: (corners[c][0] - u) ** 2 + (corners[c][1] - v) ** 2))
            assert (corners[img[-1] - 1][0] - u) ** 2 + (corners[img[-1] - 1][1] - v) ** 2 < 1e-9
        return tuple(img)

    def rot(t):
        return ((math.cos(t), -math.sin(t)), (math.sin(t), math.cos(t)))

    def refl(t):  # reflection in the line at angle t
        return ((math.cos(2 * t), math.sin(2 * t)), (math.sin(2 * t), -math.cos(2 * t)))

    out = {}
    for k in range(n):
        out[("rot", k)] = to_perm(rot(2 * math.pi * k / n))
        out[("refl", k)] = to_perm(refl(math.pi / 2 + math.pi * k / n))
    return out, rot, refl, to_perm


def matmul(A, B):
    return tuple(tuple(sum(A[i][t] * B[t][j] for t in range(2)) for j in range(2)) for i in range(2))


# ===============================================================================================
# grp.homs.pair-triangle-and-powers-of-two
syms3, rot, refl, to_perm = symmetries_as_permutations(3)
R = rot(2 * math.pi / 3)
S = refl(math.pi / 2)            # the line through corner 1 and the centre
E2 = ((1.0, 0.0), (0.0, 1.0))
assert to_perm(R) == perm(3, (1, 2, 3)) and to_perm(S) == perm(3, (2, 3))
table = {"e": E2, "r": R, "r2": matmul(R, R), "s": S, "sr": matmul(S, R), "sr2": matmul(S, matmul(R, R))}
expected = {"e": ident(3), "r": perm(3, (1, 2, 3)), "r2": perm(3, (1, 3, 2)), "s": perm(3, (2, 3)),
            "sr": perm(3, (1, 3)), "sr2": perm(3, (1, 2))}
for name, M in table.items():
    assert to_perm(M) == expected[name], name
assert sorted(expected.values()) == sorted(permutations((1, 2, 3)))   # all six, each once
assert to_perm(matmul(R, S)) == to_perm(table["sr2"]) == perm(3, (1, 2))   # rs = s r^2
assert compose(perm(3, (1, 2, 3)), perm(3, (2, 3))) == perm(3, (1, 2))
# composing symmetries composes the permutations (the corner map is a homomorphism)
for A in table.values():
    for B in table.values():
        assert to_perm(matmul(A, B)) == compose(to_perm(A), to_perm(B))
# the multiplication table of the six symmetries shown in Case 1: row x, column y, entry xy
names = ["e", "r", "r2", "s", "sr", "sr2"]
shown = [["e", "r", "r2", "s", "sr", "sr2"],
         ["r", "r2", "e", "sr2", "s", "sr"],
         ["r2", "e", "r", "sr", "sr2", "s"],
         ["s", "sr", "sr2", "e", "r", "r2"],
         ["sr", "sr2", "s", "r2", "e", "r"],
         ["sr2", "s", "sr", "r", "r2", "e"]]
for x, row in zip(names, shown):
    for y, entry in zip(names, row):
        assert to_perm(matmul(table[x], table[y])) == expected[entry], (x, y)
# relabelling the table by the corner map gives the multiplication table of S_3
assert all(compose(expected[x], expected[y]) == expected[entry]
           for x, row in zip(names, shown) for y, entry in zip(names, row))
# Case 2
pw = {k: pow(2, k, 5) for k in range(4)}
assert [pw[k] for k in range(4)] == [1, 2, 4, 3]
assert sorted(pw.values()) == [1, 2, 3, 4]
assert all(pw[(k + l) % 4] == pw[k] * pw[l] % 5 for k in range(4) for l in range(4))
add_table = [[(a + b) % 4 for b in range(4)] for a in range(4)]
assert add_table == [[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 1, 2]]
order = [1, 2, 4, 3]
mul_table = [[a * b % 5 for b in order] for a in order]
assert mul_table == [[1, 2, 4, 3], [2, 4, 3, 1], [4, 3, 1, 2], [3, 1, 2, 4]]
assert [[pw[x] for x in row] for row in add_table] == mul_table
done("grp.homs.pair-triangle-and-powers-of-two")

# ===============================================================================================
# grp.homs.d3-is-s3.proof-normal-form-and-relation
sigma, rho = perm(3, (2, 3)), perm(3, (1, 2, 3))
e3 = ident(3)
assert compose(sigma, sigma) == e3 and prod_perm(rho, rho, rho) == e3
assert prod_perm(sigma, rho, inverse_perm(sigma)) == perm(3, (1, 3, 2)) == inverse_perm(rho)


def ppow(p, k):
    out = ident(len(p))
    for _ in range(k):
        out = compose(out, p)
    return out


def psi(i, k):
    return compose(ppow(sigma, i), ppow(rho, k))


D3 = dihedral(3)
for (i, k) in D3.el:
    for (j, l) in D3.el:
        lhs = compose(psi(i, k), psi(j, l))
        rhs = psi((i + j) % 2, ((-1) ** j * k + l) % 3)
        assert lhs == rhs
values = [psi(0, 0), psi(0, 1), psi(0, 2), psi(1, 0), psi(1, 1), psi(1, 2)]
assert values == [e3, perm(3, (1, 2, 3)), perm(3, (1, 3, 2)), perm(3, (2, 3)), perm(3, (1, 3)), perm(3, (1, 2))]
assert len(set(values)) == 6
# the D_3 side, in the geometric model of Case 1 (matrices, compared through their corner permutations,
# which are six different permutations): the normal form, s r^k s^-1 = r^-k, the formula (*),
# and that psi is the corner map phi on all six elements


def M(i, k):
    out = E2
    for _ in range(k):
        out = matmul(out, R)
    return matmul(S, out) if i else out


assert len({to_perm(M(i, k)) for i in range(2) for k in range(3)}) == 6
assert to_perm(matmul(R, matmul(R, R))) == e3 and to_perm(matmul(S, S)) == e3
for k in range(3):
    assert to_perm(matmul(matmul(S, M(0, k)), S)) == to_perm(M(0, (-k) % 3))      # s^-1 = s
for (i, k) in D3.el:
    assert to_perm(M(i, k)) == psi(i, k)                                         # phi = psi
    for (j, l) in D3.el:
        assert to_perm(matmul(M(i, k), M(j, l))) == to_perm(M((i + j) % 2, ((-1) ** j * k + l) % 3))
done("grp.homs.d3-is-s3.proof-normal-form-and-relation")

# ===============================================================================================
# grp.homs.eg-telling-groups-apart
C4, V4 = cyclic(4), direct(cyclic(2), cyclic(2))
assert C4.profile().get(2) == 1 and V4.profile().get(2) == 3
C6 = cyclic(6)
S3 = perm_group([perm(3, (1, 2)), perm(3, (1, 2, 3))])
assert len(S3.el) == 6 and C6.abelian() and not S3.abelian()
D4 = dihedral(4)
assert len(D4.el) == len(Q8.el) == 8
assert D4.profile().get(2) == 5 and Q8.profile().get(2) == 1
assert not D4.abelian() and not Q8.abelian()
assert sorted(D4.centre()) == [(0, 0), (0, 2)] and sorted(Q8.centre()) == sorted([ONE, MINUS])
for u in (qi, qj, qk):
    assert qmul(u, u) == MINUS and qmul((-1, u[1]), (-1, u[1])) == MINUS
done("grp.homs.eg-telling-groups-apart")

# ===============================================================================================
# grp.homs.eg-quaternion-by-conditions
assert Q8.is_group()
a, b = qi, qj


def qpow(x, n):
    out = ONE
    for _ in range(n):
        out = qmul(out, x)
    return out


assert qpow(a, 4) == ONE and qpow(b, 2) == qpow(a, 2) == MINUS
assert qmul(qmul(b, a), Q8.inv(b)) == Q8.inv(a) == (-1, 'i')
assert qmul(b, qmul(a, (-1, 'j'))) == (-1, 'i')       # j i (-j) = -i
assert qmul(qi, qj) == qk
assert len(generate([a, b], qmul, ONE)) == 8


def word(i, j):
    return qmul(qpow(a, i), qpow(b, j))


assert len({word(i, j) for i in range(4) for j in range(2)}) == 8
for i, j, k, l in product(range(4), range(2), range(4), range(2)):
    actual = qmul(word(i, j), word(k, l))
    if j + l <= 1:
        formula = word((i + (-1) ** j * k) % 4, j + l)
    else:
        formula = word((i - k + 2) % 4, 0)
    assert actual == formula
    # closure under right multiplication by a and b, as in the text
assert all(qmul(word(i, j), a) == word((i + (-1) ** j) % 4, j) for i in range(4) for j in range(2))
assert all(qmul(word(i, 1), b) == word((i + 2) % 4, 0) for i in range(4))
# the C_2 witness: a = b = c satisfies all three equations
C2 = cyclic(2)
c = 1   # C2 written additively: a = b = c; the equations read 4a = 0, 2b = 2a, b + a - b = -a
a2 = b2 = c
assert (4 * a2) % 2 == 0 and (2 * b2) % 2 == (2 * a2) % 2 and (b2 + a2 - b2) % 2 == (-a2) % 2
assert len(C2.el) == 2
done("grp.homs.eg-quaternion-by-conditions")

# ===============================================================================================
# grp.homs.eg-embedding-onto-image
assert all(2 * (m + n) == 2 * m + 2 * n for m in range(-5, 6) for n in range(-5, 6))
assert len({2 * n for n in range(-50, 51)}) == 101          # injective on a range
f_c2 = {0: e3, 1: perm(3, (1, 2))}
assert is_hom(C2, S3, f_c2) and len(set(f_c2.values())) == 2
S4 = perm_group([perm(4, (1, 2)), perm(4, (1, 2, 3, 4))])
assert len(S4.el) == 24
ext = {p: p + (4,) for p in S3.el}
assert is_hom(S3, S4, ext) and len(set(ext.values())) == 6
assert set(ext.values()) == {p for p in S4.el if p[3] == 4}
done("grp.homs.eg-embedding-onto-image")

# ===============================================================================================
# grp.homs.eg-r-mod-z-as-interval
pts = sorted({Fraction(k, d) for d in range(1, 13) for k in range(d)})


def oplus(x, y):
    return x + y if x + y < 1 else x + y - 1


for x in pts:
    assert oplus(x, 0) == x
    if x != 0:
        assert oplus(x, 1 - x) == 0
    for y in pts:
        z = oplus(x, y)
        assert 0 <= z < 1 and (x + y - z).denominator == 1
for x, y, z in product(pts[::3], repeat=3):
    assert oplus(oplus(x, y), z) == oplus(x, oplus(y, z))
assert oplus(Fraction(7, 10), Fraction(6, 10)) == Fraction(3, 10)
assert [x for x in pts if x != 0 and oplus(x, x) == 0] == [Fraction(1, 2)]
for t in [Fraction(-7, 3), Fraction(5, 2), Fraction(13, 4)]:
    rep = t - math.floor(t)
    assert 0 <= rep < 1 and (t - rep).denominator == 1
done("grp.homs.eg-r-mod-z-as-interval")

# ===============================================================================================
# grp.homs.false-same-order-isomorphic
assert C4.profile() == {1: 1, 2: 1, 4: 2} and V4.profile() == {1: 1, 2: 3}
assert all(all(n % d for d in range(2, n)) for n in (2, 3, 5, 7))      # the primes named
assert all(n == 1 or all(n % d for d in range(2, n)) for n in range(1, 4))  # orders below 4
done("grp.homs.false-same-order-isomorphic")

# ===============================================================================================
# grp.homs.false-same-order-profile-isomorphic
C333 = direct(cyclic(3), cyclic(3), cyclic(3))


def hmul(u, v):
    x, y, z = u
    x2, y2, z2 = v
    return ((x + x2) % 3, (y + y2) % 3, (z + z2 + x * y2) % 3)


Heis = Group(list(product(range(3), repeat=3)), hmul, (0, 0, 0), "Heis3")
assert Heis.is_group()


def mat(u):
    x, y, z = u
    return ((1, x, z), (0, 1, y), (0, 0, 1))


def mat3mul(A, B):
    return tuple(tuple(sum(A[i][t] * B[t][j] for t in range(3)) % 3 for j in range(3)) for i in range(3))


for u in Heis.el:
    for v in Heis.el:
        assert mat(hmul(u, v)) == mat3mul(mat(u), mat(v))
    p = (0, 0, 0)
    for n in range(1, 31):         # both sides depend only on n modulo 3, so this covers every n >= 1
        p = hmul(p, u)
        x, y, z = u
        assert p == ((n * x) % 3, (n * y) % 3, (n * z + n * (n - 1) // 2 * x * y) % 3)
assert len(C333.el) == len(Heis.el) == 27
assert C333.profile() == Heis.profile() == {1: 1, 3: 26}
assert C333.abelian() and not Heis.abelian()
assert hmul((1, 0, 0), (0, 1, 0)) == (1, 1, 1) and hmul((0, 1, 0), (1, 0, 0)) == (1, 1, 0)
done("grp.homs.false-same-order-profile-isomorphic")

# ===============================================================================================
# grp.homs.false-bijection-is-isomorphism   (C4 = Z/4, c = 1, c^2 = 2, c^3 = 3)
beta = {0: 0, 1: 2, 2: 1, 3: 3}
assert beta[C4.mul(1, 1)] == 1 and C4.mul(beta[1], beta[1]) == 0
autos = []
for img in permutations([1, 2, 3]):
    f = {0: 0, 1: img[0], 2: img[1], 3: img[2]}
    if is_hom(C4, C4, f):
        autos.append(f)
assert len(autos) == 2
assert {tuple(sorted(f.items())) for f in autos} == {((0, 0), (1, 1), (2, 2), (3, 3)), ((0, 0), (1, 3), (2, 2), (3, 1))}
done("grp.homs.false-bijection-is-isomorphism")

# ===============================================================================================
# grp.homs.false-dn-is-sn
syms4, rot4, refl4, to_perm4 = symmetries_as_permutations(4)
image4 = set(syms4.values())
assert len(image4) == 8 and len(S4.el) == 24
assert perm(4, (1, 2)) not in image4
assert all(compose(p, q) in image4 for p in image4 for q in image4)
assert [p for p in image4 if p == ident(4)] == [ident(4)] and list(syms4.values()).count(ident(4)) == 1


def adjacent(i, j, n=4):
    return (i - j) % n in (1, n - 1)


assert all(adjacent(p[i - 1], p[j - 1]) for p in image4 for i in range(1, 5) for j in range(1, 5) if adjacent(i, j))
assert adjacent(2, 3) and not adjacent(1, 3)
for n in range(4, 13):
    assert 2 * n < math.factorial(n) and math.factorial(n) >= n * (n - 1) * (n - 2) >= 6 * n
    syms, *_ = symmetries_as_permutations(n)
    assert len(set(syms.values())) == 2 * n                     # injective
assert 2 * 3 == math.factorial(3) and len(set(syms3.values())) == 6
done("grp.homs.false-dn-is-sn")

# ===============================================================================================
# grp.homs.false-hom-carries-centre
L = [e3, perm(3, (1, 2))]
assert all(compose(x, y) in L for x in L for y in L)
assert S3.centre() == [e3]
assert compose(perm(3, (1, 2)), perm(3, (1, 3))) == perm(3, (1, 3, 2))
assert compose(perm(3, (1, 3)), perm(3, (1, 2))) == perm(3, (1, 2, 3))
done("grp.homs.false-hom-carries-centre")

# ===============================================================================================
# x.grp.homs.isomorphisms.01
C8, C42, C222 = cyclic(8), direct(cyclic(4), cyclic(2)), direct(cyclic(2), cyclic(2), cyclic(2))
profiles = {"C8": C8.profile(), "C4xC2": C42.profile(), "C2^3": C222.profile(),
            "D4": D4.profile(), "Q8": Q8.profile()}
assert profiles == {"C8": {1: 1, 2: 1, 4: 2, 8: 4}, "C4xC2": {1: 1, 2: 3, 4: 4}, "C2^3": {1: 1, 2: 7},
                    "D4": {1: 1, 2: 5, 4: 2}, "Q8": {1: 1, 2: 1, 4: 6}}
assert len({tuple(p.items()) for p in profiles.values()}) == 5
assert [k for k in range(8) if C8.order_of(k) == 8] == [1, 3, 5, 7]
assert [k for k in range(8) if C8.order_of(k) == 4] == [2, 6]
done("x.grp.homs.isomorphisms.01")

# ===============================================================================================
# x.grp.homs.isomorphisms.04
for n, kind in ((8, "V4"), (10, "C4"), (12, "V4")):
    U = Group([u for u in range(1, n) if math.gcd(u, n) == 1], lambda x, y, n=n: x * y % n, 1)
    assert len(U.el) == 4
    assert (U.profile() == {1: 1, 2: 3}) == (kind == "V4")
    assert (4 in U.profile()) == (kind == "C4")
assert [u for u in range(1, 8) if math.gcd(u, 8) == 1] == [1, 3, 5, 7]
assert all(x * x % 8 == 1 for x in (3, 5, 7)) and 3 * 5 % 8 == 7 and 3 * 7 % 8 == 5 and 5 * 7 % 8 == 3
assert [pow(3, k, 10) for k in range(1, 5)] == [3, 9, 7, 1]
assert all(pow(3, (k + l) % 4, 10) == pow(3, k, 10) * pow(3, l, 10) % 10 for k in range(4) for l in range(4))
assert all(x * x % 12 == 1 for x in (5, 7, 11)) and 5 * 7 % 12 == 11
# the stated maps to V4 = {e, a, b, ab} (as pairs) are isomorphisms
for n, (p, q, rr) in ((8, (3, 5, 7)), (12, (5, 7, 11))):
    U = Group([1, p, q, rr], lambda x, y, n=n: x * y % n, 1)
    f = {1: (0, 0), p: (1, 0), q: (0, 1), rr: (1, 1)}
    assert is_hom(U, V4, f) and len(set(f.values())) == 4
done("x.grp.homs.isomorphisms.04")

# ===============================================================================================
# x.grp.homs.isomorphisms.05
C5 = cyclic(5)
assert all(C5.order_of(g) == 5 for g in C5.el if g != 0)
assert C6.abelian() and not S3.abelian()
assert not D4.abelian() and not Q8.abelian() and D4.profile() != Q8.profile()
assert C4.abelian() and V4.abelian() and 4 in C4.profile() and 4 not in V4.profile()
done("x.grp.homs.isomorphisms.05")

# ===============================================================================================
# x.grp.homs.isomorphisms.06
assert prod_perm(perm(3, (2, 3)), perm(3, (1, 3, 2))) == perm(3, (1, 2))         # step 3
assert prod_perm(perm(3, (1, 2, 3)), perm(3, (2, 3))) == perm(3, (1, 2))         # step 4, right to left
assert prod_perm(perm(3, (2, 3)), perm(3, (1, 2, 3))) == perm(3, (1, 3)) == psi(1, 1)   # what step 4 computed
assert ppow(perm(3, (1, 2, 3)), 2) == perm(3, (1, 3, 2))
assert D3.mul((0, 1), (1, 0)) == (1, 2)                                          # r s = s r^2
done("x.grp.homs.isomorphisms.06")

# ===============================================================================================
# x.grp.homs.isomorphisms.07
S3_list = sorted(S3.el)
isos = []
for img in permutations(S3_list):
    f = dict(zip(sorted(D3.el), img))
    if is_hom(D3, S3, f):
        isos.append(f)
assert len(isos) == 6
gens = {(f[(0, 1)], f[(1, 0)]) for f in isos}                                    # (image of r, image of s)
threes = {perm(3, (1, 2, 3)), perm(3, (1, 3, 2))}
twos = {perm(3, (1, 2)), perm(3, (1, 3)), perm(3, (2, 3))}
assert gens == set(product(threes, twos))
for t in twos:
    for r3 in threes:
        assert prod_perm(t, r3, inverse_perm(t)) == inverse_perm(r3)
done("x.grp.homs.isomorphisms.07")

# ===============================================================================================
# x.grp.homs.isomorphisms.08


def sign(p):
    return 1 if sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2 == 0 else -1


PM = Group([1, -1], lambda x, y: x * y, 1)
sgn = {p: sign(p) for p in S3.el}
assert is_hom(S3, PM, sgn) and set(sgn.values()) == {1, -1}
assert {sgn[z] for z in S3.centre()} == {1} and sorted(PM.centre()) == [-1, 1]
C2S3 = direct(C2, S3)
assert sorted(C2S3.centre()) == sorted([(0, e3), (1, e3)])
f8 = {0: (0, e3), 1: (0, perm(3, (1, 2)))}
assert is_hom(C2, C2S3, f8) and len(set(f8.values())) == 2
assert (0, perm(3, (1, 2))) not in C2S3.centre()
assert (1, e3) not in f8.values()
# the transposition example of the centre of S3 in the solution of (a)
for t in twos:
    for r3 in threes:
        assert compose(t, r3) != compose(r3, t)
done("x.grp.homs.isomorphisms.08")

# ===============================================================================================
# x.grp.homs.isomorphisms.10
V = [ident(4), perm(4, (1, 2), (3, 4)), perm(4, (1, 3), (2, 4)), perm(4, (1, 4), (2, 3))]
W = [ident(4), perm(4, (1, 2)), perm(4, (3, 4)), perm(4, (1, 2), (3, 4))]
for H in (V, W):
    Hg = Group(H, compose, ident(4))
    assert Hg.is_group() and Hg.abelian() and Hg.profile() == {1: 1, 2: 3}
assert compose(V[1], V[2]) == V[3]
assert all(compose(compose(g, h), inverse_perm(g)) in V for g in S4.el for h in V)
assert prod_perm(perm(4, (2, 3)), perm(4, (1, 2)), perm(4, (2, 3))) == perm(4, (1, 3))
assert perm(4, (1, 3)) not in W
# every answer: all subgroups of S_4, found by joining one element at a time to subgroups already found
e4 = ident(4)
subs_S4 = {frozenset([e4])}
frontier = list(subs_S4)
while frontier:
    new_subs = []
    for H in frontier:
        for g in S4.el:
            K = frozenset(generate(list(H) + [g], compose, e4))
            if K not in subs_S4:
                subs_S4.add(K)
                new_subs.append(K)
    frontier = new_subs
assert len(subs_S4) == 30


def normal_in_S4(H):
    return all(compose(compose(g, h), inverse_perm(g)) in H for g in S4.el for h in H)


def isomorphic_small(A, B):
    """Brute force over all bijections; for groups of at most 4 elements, or of different sizes."""
    A, B = sorted(A), sorted(B)
    if len(A) != len(B):
        return False
    assert len(A) <= 4
    return any(all(f[compose(x, y)] == compose(f[x], f[y]) for x in A for y in A)
               for f in (dict(zip(A, img)) for img in permutations(B)))


normals = {H for H in subs_S4 if normal_in_S4(H)}
assert normals == {frozenset([e4]), frozenset(V), frozenset(S4.el),
                   frozenset(generate([perm(4, (1, 2, 3)), perm(4, (1, 2), (3, 4))], compose, e4))}
assert sorted(len(H) for H in normals) == [1, 4, 12, 24]
for size in (1, 12, 24):
    assert sum(1 for H in subs_S4 if len(H) == size) == 1
Ws = {frozenset([e4, perm(4, (i, j)), perm(4, (k, l)), perm(4, (i, j), (k, l))])
      for (i, j, k, l) in ((1, 2, 3, 4), (1, 3, 2, 4), (1, 4, 2, 3))}
answers = {(N, K) for N in normals for K in subs_S4 if not normal_in_S4(K) and isomorphic_small(N, K)}
assert answers == {(frozenset(V), K) for K in Ws} and frozenset(W) in Ws
for K in Ws:   # each contains two transpositions, and the conjugates of one transposition are all six
    assert sum(1 for x in K if sum(1 for i in range(4) if x[i] != i + 1) == 2) == 2
assert len({compose(compose(g, perm(4, (1, 2))), inverse_perm(g)) for g in S4.el}) == 6
done("x.grp.homs.isomorphisms.10")

# ===============================================================================================
# x.grp.homs.isomorphisms.11
subs_D4, subs_Q8 = D4.subgroups(), Q8.subgroups()
assert len(subs_D4) == 10 and len(subs_Q8) == 6
assert Counter(len(H) for H in subs_D4) == {1: 1, 2: 5, 4: 3, 8: 1}
assert Counter(len(H) for H in subs_Q8) == {1: 1, 2: 1, 4: 3, 8: 1}
# D4 with (i, k) = s^i r^k: r = (0, 1), s = (1, 0); r^a s = (1, -a)
r_, s_ = (0, 1), (1, 0)


def dpow(x, n):
    out = (0, 0)
    for _ in range(n):
        out = D4.mul(out, x)
    return out


def r_s(a):
    return D4.mul(dpow(r_, a), s_)


order4_D4 = {H for H in subs_D4 if len(H) == 4}
assert order4_D4 == {frozenset(dpow(r_, k) for k in range(4)),
                     frozenset([(0, 0), (0, 2), s_, r_s(2)]),
                     frozenset([(0, 0), (0, 2), r_s(1), r_s(3)])}
assert {H for H in subs_D4 if len(H) == 2} == {frozenset([(0, 0), x]) for x in [(0, 2), s_, r_s(1), r_s(2), r_s(3)]}
order4_Q8 = {H for H in subs_Q8 if len(H) == 4}
assert order4_Q8 == {frozenset([ONE, MINUS, (1, u), (-1, u)]) for u in 'ijk'}
assert len(D4.centre()) == len(Q8.centre()) == 2
# every subgroup of Q8 is normal; D4 has a non-normal subgroup of order 2


def normal(G, H):
    return all(G.mul(G.mul(g, h), G.inv(g)) in H for g in G.el for h in H)


assert all(normal(Q8, H) for H in subs_Q8)
assert not normal(D4, frozenset([(0, 0), s_]))
done("x.grp.homs.isomorphisms.11")

# ===============================================================================================
# x.grp.homs.isomorphisms.12
half = Fraction(1, 2)
assert (2 * half).denominator == 1 and half.denominator != 1                 # (a) 1/2 is in the kernel
assert (Fraction(1) - 0).denominator == 1                                     # 0 + Z = 1 + Z
assert (Fraction(1, 2) - 0).denominator != 1                                   # (b) values differ
t1, t2 = Fraction(1, 3), Fraction(4, 3)
assert (t2 - t1).denominator == 1                                               # same coset
assert t2 ** 2 - t1 ** 2 == Fraction(15, 9) == Fraction(5, 3)
assert (t2 ** 2 - t1 ** 2).denominator != 1                                      # (d) values differ
done("x.grp.homs.isomorphisms.12")

# ===============================================================================================
# x.grp.homs.isomorphisms.16
G1 = direct(cyclic(4), cyclic(4))
G2 = direct(Q8, C2)


def m3(x, y):
    i, j = x
    k, l = y
    return ((i + (-1) ** j * k) % 4, (j + l) % 4)


G3 = Group([(i, j) for i in range(4) for j in range(4)], m3, (0, 0), "C4:C4")
assert G3.is_group()
for G in (G1, G2, G3):
    assert len(G.el) == 16 and G.profile() == {1: 1, 2: 3, 4: 12}
assert G1.abelian() and not G2.abelian() and not G3.abelian()
assert m3((1, 0), (0, 1)) == (1, 1) and m3((0, 1), (1, 0)) == (3, 1)
assert len(G2.squares()) == 2 and G3.squares() == {(0, 0), (2, 0), (0, 2)}
assert {x for x in G3.el if m3(x, x) == (0, 0)} == {(0, 0), (2, 0), (0, 2), (2, 2)}
assert len(G1.centre()) == 16 and len(G2.centre()) == 4 and len(G3.centre()) == 4
# no witness below 16: models of the groups of each order up to 15 with more than one group
models = {
    4: [cyclic(4), V4],
    6: [cyclic(6), dihedral(3)],
    8: [C8, C42, C222, D4, dicyclic(2)],
    9: [cyclic(9), direct(cyclic(3), cyclic(3))],
    10: [cyclic(10), dihedral(5)],
    12: [cyclic(12), direct(cyclic(6), cyclic(2)),
         perm_group([perm(4, (1, 2, 3)), perm(4, (1, 2), (3, 4))]), dihedral(6), dicyclic(3)],
    14: [cyclic(14), dihedral(7)],
}
for n, gs in models.items():
    for G in gs:
        assert len(G.el) == n and G.is_group()
    profs = [tuple(G.profile().items()) for G in gs]
    assert len(set(profs)) == len(profs), n
assert dicyclic(2).profile() == Q8.profile()
twelve = [G.profile().get(2, 0) for G in models[12]]
assert twelve == [1, 3, 3, 7, 1]
assert 12 in models[12][0].profile() and 12 not in models[12][4].profile()
assert 6 in models[12][1].profile() and 6 not in models[12][2].profile()
done("x.grp.homs.isomorphisms.16")
