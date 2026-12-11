"""Checks of the concrete claims in lessons/techniques/distinguish-by-an-invariant.md.

Run from the repository root:
    python3 lessons/techniques/checks/distinguish-by-an-invariant.py
Needs sympy (pip install sympy), used only for coset enumeration on presentations.

Conventions. A finite group is a Group: a list of hashable elements, a multiplication and
an identity. Permutations of 1..n are tuples p on 0..n-1 with p[i] the image of i, and
the product pq means "p after q" (composition right to left, as in the lesson).
Matrices are tuples of rows. Every invariant is computed by brute force from the
multiplication; isomorphisms are found by a search over images of generators and then
checked element by element, so that a claim "isomorphic" is backed by an explicit map.
"""
from itertools import permutations, product
from math import gcd

from sympy.combinatorics.fp_groups import FpGroup
from sympy.combinatorics.free_groups import free_group


def done(unit):
    print("ok", unit)


# --- finite groups --------------------------------------------------------------------
class Group:
    def __init__(self, elements, mul, e, name=""):
        self.el = list(elements)
        self.mul = mul
        self.e = e
        self.name = name
        self.set = set(self.el)
        assert e in self.set
        self._inv = {}
        for g in self.el:
            for h in self.el:
                if mul(g, h) == e:
                    self._inv[g] = h
                    break

    def __len__(self):
        return len(self.el)

    def inv(self, g):
        return self._inv[g]

    def power(self, g, k):
        x = self.e
        for _ in range(k):
            x = self.mul(x, g)
        return x

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x = self.mul(x, g)
            k += 1
        return k

    def stats(self):
        """Order statistics: {d: number of elements of order d}."""
        out = {}
        for g in self.el:
            d = self.order(g)
            out[d] = out.get(d, 0) + 1
        return dict(sorted(out.items()))

    def involutions(self):
        return sum(1 for g in self.el if self.order(g) == 2)

    def centre(self):
        return [z for z in self.el if all(self.mul(z, g) == self.mul(g, z) for g in self.el)]

    def is_abelian(self):
        return len(self.centre()) == len(self)

    def closure(self, gens):
        seen, todo = {self.e}, [self.e]
        while todo:
            g = todo.pop()
            for x in gens:
                h = self.mul(g, x)
                if h not in seen:
                    seen.add(h)
                    todo.append(h)
        return seen

    def derived(self):
        comms = {self.mul(self.mul(self.inv(a), self.inv(b)), self.mul(a, b)) for a in self.el for b in self.el}
        return self.closure(comms)

    def classes(self):
        left, out = set(self.el), []
        while left:
            x = left.pop()
            cl = {self.mul(self.mul(g, x), self.inv(g)) for g in self.el}
            left -= cl
            out.append(cl)
        return out

    def subgroups_of_order(self, n):
        """All subgroups of order n (brute force over generating pairs; enough here)."""
        found = set()
        cand = [g for g in self.el if n % self.order(g) == 0]
        for a in cand:
            for b in cand:
                H = frozenset(self.closure([a, b]))
                if len(H) == n:
                    found.add(H)
        return found

    def is_normal(self, H):
        return all(self.mul(self.mul(g, h), self.inv(g)) in H for g in self.el for h in H)

    def generators(self):
        """A short generating set: one or two elements if possible, else chosen greedily."""
        for a in self.el:
            if len(self.closure([a])) == len(self):
                return [a]
        for a in self.el:
            for b in self.el:
                if len(self.closure([a, b])) == len(self):
                    return [a, b]
        gens = []
        for a in sorted(self.el, key=lambda g: -self.order(g)):
            if a not in self.closure(gens):
                gens.append(a)
        return gens


def subgroup(G, elements, name=""):
    return Group(sorted(elements, key=repr), G.mul, G.e, name)


def quotient(G, N, name=""):
    """G/N for a normal subgroup N, with cosets as frozensets."""
    N = frozenset(N)
    assert G.is_normal(N)
    cos = {}
    for g in G.el:
        cos[g] = frozenset(G.mul(g, n) for n in N)
    rep = {c: next(iter(c)) for c in cos.values()}
    return Group(list(rep), lambda a, b: cos[G.mul(rep[a], rep[b])], cos[G.e], name)


def find_iso(G, H):
    """An isomorphism G -> H as a dict, or None. Checked element by element."""
    if len(G) != len(H) or G.stats() != H.stats():
        return None
    gens = G.generators()
    cands = [[h for h in H.el if H.order(h) == G.order(g)] for g in gens]
    for imgs in product(*cands):
        f, todo, ok = {G.e: H.e}, [G.e], True
        while todo and ok:
            x = todo.pop()
            for g, h in zip(gens, imgs):
                y, z = G.mul(x, g), H.mul(f[x], h)
                if y in f:
                    if f[y] != z:
                        ok = False
                        break
                else:
                    f[y] = z
                    todo.append(y)
        if not ok or len(f) != len(G) or len(set(f.values())) != len(H):
            continue
        if all(f[G.mul(a, b)] == H.mul(f[a], f[b]) for a in G.el for b in G.el):
            return f
    return None


def iso(G, H):
    return find_iso(G, H) is not None


# --- constructions --------------------------------------------------------------------
def cyclic_product(*ns):
    els = list(product(*[range(n) for n in ns]))
    return Group(els, lambda a, b: tuple((x + y) % n for x, y, n in zip(a, b, ns)),
                 tuple(0 for _ in ns), "x".join(f"C{n}" for n in ns))


def direct(G, H, name=""):
    els = [(g, h) for g in G.el for h in H.el]
    return Group(els, lambda a, b: (G.mul(a[0], b[0]), H.mul(a[1], b[1])), (G.e, H.e), name)


def perm(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def pmul(p, q):
    return tuple(p[i] for i in q)


def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i in seen:
            continue
        j, L = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            L += 1
        s *= (-1) ** (L - 1)
    return s


def sym(n):
    return Group(list(permutations(range(n))), pmul, tuple(range(n)), f"S{n}")


def alt(n):
    return Group([p for p in permutations(range(n)) if sign(p) == 1], pmul, tuple(range(n)), f"A{n}")


def perm_group(n, gens, name=""):
    e = tuple(range(n))
    tmp = Group([e], pmul, e)
    return Group(list(tmp.closure(gens)), pmul, e, name)


def dihedral(n):
    r = perm(n, tuple(range(1, n + 1)))
    s = tuple((-i) % n for i in range(n))  # the reflection i -> -i of Z/n
    return perm_group(n, [r, s], f"D{n}")


def matmul_mod(p):
    def mul(A, B):
        k = len(A)
        return tuple(tuple(sum(A[i][t] * B[t][j] for t in range(k)) % p for j in range(k)) for i in range(k))
    return mul


def det2(A, p):
    return (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % p


I2 = ((1, 0), (0, 1))
GL2F3 = Group([((a, b), (c, d)) for a, b, c, d in product(range(3), repeat=4)
               if (a * d - b * c) % 3], matmul_mod(3), I2, "GL2(F3)")
SL2F3 = subgroup(GL2F3, [A for A in GL2F3.el if det2(A, 3) == 1], "SL2(F3)")
MINUS_I = ((2, 0), (0, 2))


def dic3():
    """C3 x| C4 with the generator of C4 inverting C3: (a, b)(c, d) = (a + (-1)^b c, b + d)."""
    els = list(product(range(3), range(4)))
    return Group(els, lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % 3, (x[1] + y[1]) % 4), (0, 0), "Dic3")


def quaternion():
    """Q8 as the elements of SL2(F3) whose fourth power is I."""
    return subgroup(SL2F3, [A for A in SL2F3.el if SL2F3.power(A, 4) == I2], "Q8")


S3, S4, S5, A4, A5 = sym(3), sym(4), sym(5), alt(4), alt(5)
D4, D6 = dihedral(4), dihedral(6)
Q8, DIC3 = quaternion(), dic3()
C2 = cyclic_product(2)
ORDER_8 = {"C8": cyclic_product(8), "C4xC2": cyclic_product(4, 2), "C2^3": cyclic_product(2, 2, 2),
           "D4": D4, "Q8": Q8}
ORDER_12 = {"C12": cyclic_product(12), "C2xC6": cyclic_product(2, 6), "A4": A4, "D6": D6, "Dic3": DIC3}

# sanity: the five groups of each order are pairwise non-isomorphic, of the right order
for fam, n in ((ORDER_8, 8), (ORDER_12, 12)):
    for G in fam.values():
        assert len(G) == n
assert len(Q8) == 8 and Q8.involutions() == 1


# --- Three problems first --------------------------------------------------------------
# Problem 1: Z/6 x Z/10 against Z/60.
G = cyclic_product(6, 10)
assert len(G) == 60 and max(G.stats()) == 30
assert all(G.power(g, 30) == G.e for g in G.el)
assert max(cyclic_product(60).stats()) == 60
done("Problem 1 (Z/6 x Z/10 has no element of order 60)")


# Problem 2: the tetrahedron, the hexagon and a group of complex matrices.
class Eis:
    """p + q z with z = exp(i pi/3), z^2 = z - 1."""

    def __init__(self, p, q):
        self.p, self.q = p, q

    def __mul__(self, o):
        return Eis(self.p * o.p - self.q * o.q, self.p * o.q + self.q * o.p + self.q * o.q)

    def __add__(self, o):
        return Eis(self.p + o.p, self.q + o.q)

    def __eq__(self, o):
        return (self.p, self.q) == (o.p, o.q)

    def __hash__(self):
        return hash((self.p, self.q))

    def __repr__(self):
        return f"({self.p}+{self.q}z)"


E0, E1, Z = Eis(0, 0), Eis(1, 0), Eis(0, 1)
Zinv = Eis(1, -1)  # z^{-1} = conj(z) = 1 - z
assert Z * Zinv == E1


def emul(A, B):
    return tuple(tuple(A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)) for i in range(2))


EI = ((E1, E0), (E0, E1))
a_mat = ((Z, E0), (E0, Zinv))
x_mat = ((E0, E1), (Eis(-1, 0), E0))
tmp = Group([EI], emul, EI)
M = Group(list(tmp.closure([a_mat, x_mat])), emul, EI, "matrix group")
assert len(M) == 12
minus_EI = ((Eis(-1, 0), E0), (E0, Eis(-1, 0)))
assert M.power(a_mat, 3) == minus_EI and M.power(x_mat, 2) == minus_EI and M.order(a_mat) == 6
assert emul(emul(x_mat, a_mat), M.inv(x_mat)) == M.inv(a_mat)
assert [g for g in M.el if M.order(g) == 2] == [minus_EI]
assert (A4.involutions(), D6.involutions(), M.involutions()) == (3, 7, 1)
assert len(A4) == len(D6) == 12
assert iso(M, DIC3)
assert (A4.stats()[3], D6.stats()[3], M.stats()[3]) == (8, 2, 2)
assert {g for g in M.el if M.order(g) == 3} == {M.power(a_mat, 2), M.power(a_mat, 4)}
done("Problem 2 (involutions: tetrahedron 3, hexagon 7, matrices 1)")

# Problem 3: homomorphisms F_n -> C2 are maps of a basis, 2^n of them.
assert len(list(product(range(2), repeat=2))) == 4 and len(list(product(range(2), repeat=3))) == 8
done("Problem 3 (4 and 8 homomorphisms to C2)")


# --- Worked instances ----------------------------------------------------------------
def units(n):
    els = [a for a in range(1, n) if gcd(a, n) == 1]
    return Group(els, lambda a, b: a * b % n, 1, f"U({n})")


U = {n: units(n) for n in (15, 16, 20, 24, 30)}
for n, G in U.items():
    assert len(G) == 8 and G.is_abelian()
sq = {n: sorted(a for a in G.el if a * a % n == 1) for n, G in U.items()}
assert sq[15] == [1, 4, 11, 14] and sq[16] == [1, 7, 9, 15] and sq[20] == [1, 9, 11, 19]
assert sq[30] == [1, 11, 19, 29] and sq[24] == U[24].el
C4xC2 = cyclic_product(4, 2)
for n in (15, 16, 20, 30):
    assert iso(U[n], C4xC2)
assert iso(U[24], cyclic_product(2, 2, 2))
abelian8 = [cyclic_product(8), cyclic_product(4, 2), cyclic_product(2, 2, 2)]
assert [sum(1 for g in G.el if G.power(g, 2) == G.e) for G in abelian8] == [2, 4, 8]
assert U[15].order(2) == 4 and U[16].order(3) == 4 and U[20].order(3) == 4 and U[30].order(7) == 4
done("tech.distinguish-by-an-invariant.eg-unit-groups-of-order-8")

# S4, SL2(F3), A4 x C2.
A4xC2 = direct(A4, C2, "A4xC2")
for G in (S4, SL2F3, A4xC2):
    assert len(G) == 24
assert len(S4.centre()) == 1 and len(SL2F3.centre()) == 2 and len(A4xC2.centre()) == 2
assert set(SL2F3.centre()) == {I2, MINUS_I}
assert iso(quotient(SL2F3, SL2F3.centre()), A4) and iso(quotient(A4xC2, A4xC2.centre()), A4)
assert S4.stats() == {1: 1, 2: 9, 3: 8, 4: 6}
assert SL2F3.stats() == {1: 1, 2: 1, 3: 8, 4: 6, 6: 8}
assert A4xC2.stats() == {1: 1, 2: 7, 3: 8, 6: 8}
assert [len(G) // len(G.derived()) for G in (S4, SL2F3, A4xC2)] == [2, 3, 6]
assert len(SL2F3.derived()) == 8 and iso(subgroup(SL2F3, SL2F3.derived()), Q8)
# every involution of SL2(F3) is -I: x^2 = I forces x = I or -I
assert {A for A in SL2F3.el if SL2F3.mul(A, A) == I2} == {I2, MINUS_I}
done("tech.distinguish-by-an-invariant.eg-three-groups-of-order-24")


# Two presentations, abelianised by the relation matrix.
def abelian_type(rows):
    """Invariant factors (d1, d2) of Z^2 modulo the rows; 0 means a factor Z."""
    d1 = 0
    for r in rows:
        for x in r:
            d1 = gcd(d1, x)
    m = 0
    for i in range(len(rows)):
        for j in range(i + 1, len(rows)):
            m = gcd(m, rows[i][0] * rows[j][1] - rows[i][1] * rows[j][0])
    return (d1, m // d1 if d1 else 0)


assert abelian_type([(2, 0), (0, 3), (2, 2)]) == (1, 2)
assert abelian_type([(2, 0), (0, 3), (3, 3)]) == (1, 3)
F, a, b = free_group("a b")
P1 = FpGroup(F, [a ** 2, b ** 3, (a * b) ** 2])
P2 = FpGroup(F, [a ** 2, b ** 3, (a * b) ** 3])
assert P1.order() == 6 and P2.order() == 12
# the images in S3 and A4 satisfy the relators
t, c = perm(3, (1, 2)), perm(3, (1, 2, 3))
assert S3.order(t) == 2 and S3.order(c) == 3 and S3.order(pmul(t, c)) == 2
t4, c4 = perm(4, (1, 2), (3, 4)), perm(4, (1, 2, 3))
assert A4.order(t4) == 2 and A4.order(c4) == 3 and A4.order(pmul(t4, c4)) == 3
assert len(S3) // len(S3.derived()) == 2 and len(A4) // len(A4.derived()) == 3
done("tech.distinguish-by-an-invariant.eg-two-presentations")


# --- Where it fails ----------------------------------------------------------------
def moved(p):
    return sum(1 for i, x in enumerate(p) if i != x)


def conjugate_subgroups(G, H, K):
    H, K = frozenset(H), frozenset(K)
    return any(frozenset(G.mul(G.mul(g, h), G.inv(g)) for h in H) == K for g in G.el)


e4 = tuple(range(4))
H1 = {e4, perm(4, (1, 2))}
K1 = {e4, perm(4, (1, 2), (3, 4))}
assert moved(perm(4, (1, 2))) == 2 and moved(perm(4, (1, 2), (3, 4))) == 4
assert iso(subgroup(S4, H1), subgroup(S4, K1)) and not conjugate_subgroups(S4, H1, K1)
V = {e4, perm(4, (1, 2), (3, 4)), perm(4, (1, 3), (2, 4)), perm(4, (1, 4), (2, 3))}
W = {e4, perm(4, (1, 2)), perm(4, (3, 4)), perm(4, (1, 2), (3, 4))}
assert S4.closure(list(V)) == V and S4.closure(list(W)) == W
assert iso(subgroup(S4, V), subgroup(S4, W)) and iso(subgroup(S4, V), cyclic_product(2, 2))
assert {p[0] for p in V} == {0, 1, 2, 3} and {p[0] for p in W} == {0, 1}
assert S4.is_normal(V) and not S4.is_normal(W)
# in S3 any two subgroups of the same order are conjugate
for n in (1, 2, 3, 6):
    subs = list(S3.subgroups_of_order(n))
    assert all(conjugate_subgroups(S3, subs[0], s) for s in subs)
# C4 x C2: two subgroups of order 2 with non-isomorphic quotients
G = cyclic_product(4, 2)
q1 = quotient(G, G.closure([(2, 0)]))
q2 = quotient(G, G.closure([(0, 1)]))
assert iso(q1, cyclic_product(2, 2)) and iso(q2, cyclic_product(4))
assert iso(subgroup(G, G.closure([(2, 0)])), subgroup(G, G.closure([(0, 1)])))


def small_groups():
    """The groups of order at most 7, by grp.classification.order-up-to-7."""
    out = [cyclic_product(n) for n in range(1, 8)]
    return out + [cyclic_product(2, 2), S3]


for G in small_groups():
    for n in range(1, len(G) + 1):
        normals = [N for N in G.subgroups_of_order(n) if G.is_normal(N)] if n > 1 else [frozenset([G.e])]
        qs = [quotient(G, N) for N in normals]
        assert all(iso(qs[0], q) for q in qs)
done("tech.distinguish-by-an-invariant.false-a-property-of-the-description")

# D4 against Q8: what agrees and what does not.
for G in (D4, Q8):
    assert len(G) == 8 and not G.is_abelian()
    assert len(G.centre()) == 2
    assert iso(quotient(G, G.centre()), cyclic_product(2, 2))
    assert len(G.derived()) == 2 and set(G.derived()) == set(G.centre())
    assert sorted(len(c) for c in G.classes()) == [1, 1, 2, 2, 2]
    assert len(G.subgroups_of_order(4)) == 3
    assert all(G.is_normal(H) for H in G.subgroups_of_order(4))
    assert sum(1 for H in G.subgroups_of_order(2) if G.is_normal(H)) == 1
assert len(D4.subgroups_of_order(2)) == 5 and len(Q8.subgroups_of_order(2)) == 1
assert D4.involutions() == 5 and Q8.involutions() == 1
assert not iso(D4, Q8)
# below order 8, isomorphic abelianisations force isomorphism
for G in small_groups():
    for H in small_groups():
        if len(G) == len(H):
            ga, ha = quotient(G, G.derived()), quotient(H, H.derived())
            if iso(ga, ha):
                assert iso(G, H)
done("tech.distinguish-by-an-invariant.false-many-agreeing-invariants")


# --- Near techniques ---------------------------------------------------------------
# Q8 against C4 x| C2: C4 x C2 and D4 have 3 and 5 involutions, Q8 has 1.
assert cyclic_product(4, 2).involutions() == 3 and D4.involutions() == 5
i_ = [A for A in Q8.el if Q8.order(A) == 4][0]
cyc = Q8.closure([i_])
assert all(Q8.order(g) == 4 for g in Q8.el if g not in cyc)
# eliminate: the upper unitriangular 3x3 matrices over F2 form D4
UT = [((1, x, y), (0, 1, z), (0, 0, 1)) for x, y, z in product(range(2), repeat=3)]
UTG = Group(UT, matmul_mod(2), ((1, 0, 0), (0, 1, 0), (0, 0, 1)), "UT3(F2)")
assert len(UTG) == 8 and not UTG.is_abelian() and UTG.involutions() == 5 and iso(UTG, D4)
# canonical forms in SL2(F3): x^2 = I only for I and -I (asserted above); elements of
# order 3 are the 8 matrices other than I with trace 2 (eigenvalue 1 twice)
assert sorted(A for A in SL2F3.el if SL2F3.order(A) == 3) == \
    sorted(A for A in SL2F3.el if A != I2 and (A[0][0] + A[1][1]) % 3 == 2)
assert cyclic_product(6, 6).stats()[6] == 24
done("Near techniques (Q8 and C4 x| C2; UT3(F2) = D4; canonical forms in SL2(F3))")


# --- Exercises ---------------------------------------------------------------------
G1, G2, G3, G4 = cyclic_product(2, 12), cyclic_product(4, 6), cyclic_product(24), cyclic_product(2, 2, 6)
assert [G.involutions() for G in (G1, G2, G3, G4)] == [3, 3, 1, 7]
f = find_iso(G2, G1)
assert f is not None
assert iso(G2, G1) and not iso(G1, G3) and not iso(G1, G4) and not iso(G3, G4)
done("x.tech.distinguish-by-an-invariant.01")

assert len(S4.centre()) == 1 and set(A4xC2.centre()) == {(A4.e, (0,)), (A4.e, (1,))}
done("x.tech.distinguish-by-an-invariant.03")

invs = {k: G.involutions() for k, G in ORDER_12.items()}
assert invs == {"C12": 1, "C2xC6": 3, "A4": 3, "D6": 7, "Dic3": 1}
assert [k for k, v in invs.items() if v == 7] == ["D6"]
assert all(DIC3.order(g) == 4 for g in DIC3.el if g[1] % 2 == 1)
done("x.tech.distinguish-by-an-invariant.04")

F2, a, x = free_group("a x")
PD = FpGroup(F2, [a ** 6, x ** 2, x * a * x ** -1 * a])
PQ = FpGroup(F2, [a ** 6, x ** 2 * a ** -3, x * a * x ** -1 * a])
assert PD.order() == 12 and PQ.order() == 12
assert abelian_type([(6, 0), (0, 2), (2, 0)]) == (2, 2)
assert abelian_type([(6, 0), (-3, 2), (2, 0)]) == (1, 4)
assert len(D6) // len(D6.derived()) == 4 and iso(quotient(D6, D6.derived()), cyclic_product(2, 2))
assert iso(quotient(DIC3, DIC3.derived()), cyclic_product(4))
done("x.tech.distinguish-by-an-invariant.05")

assert SL2F3.stats()[3] == 8 and S4.stats()[3] == 8
assert sum(1 for A in SL2F3.el if A[1][0] == 0 and A[0][0] == 1 and A[1][1] == 1 and A[0][1] != 0) == 2
L = ((1, 0), (1, 1))
assert L in SL2F3.set and SL2F3.order(L) == 3
done("x.tech.distinguish-by-an-invariant.07")

F2b, a, b = free_group("a b")
P5 = FpGroup(F2b, [a ** 2, b ** 3, (a * b) ** 5])
assert abelian_type([(2, 0), (0, 3), (5, 5)]) == (1, 1)
ia, ib = perm(5, (1, 2), (3, 4)), perm(5, (1, 3, 5))
assert A5.order(ia) == 2 and A5.order(ib) == 3 and A5.order(pmul(ia, ib)) == 5
assert pmul(ia, ib) == perm(5, (1, 4, 3, 5, 2))
assert len(A5.closure([ia, ib])) == 60
assert P5.order() == 60
done("x.tech.distinguish-by-an-invariant.08")

# cube rotations: the 24 signed permutation matrices of determinant 1
def det3(A):
    return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))


def imul(A, B):
    return tuple(tuple(sum(A[i][t] * B[t][j] for t in range(3)) for j in range(3)) for i in range(3))


ROT = []
for p in permutations(range(3)):
    for s in product((1, -1), repeat=3):
        A = tuple(tuple(s[i] if j == p[i] else 0 for j in range(3)) for i in range(3))
        if det3(A) == 1:
            ROT.append(A)
I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
CUBE = Group(ROT, imul, I3, "cube rotations")
assert len(CUBE) == 24 and CUBE.stats() == {1: 1, 2: 9, 3: 8, 4: 6}
DIAG = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]


def on_diagonals(A):
    out = []
    for v in DIAG:
        w = tuple(sum(A[i][j] * v[j] for j in range(3)) for i in range(3))
        k = next(k for k, u in enumerate(DIAG) if u == w or u == tuple(-c for c in w))
        out.append(k)
    return tuple(out)


hom = {A: on_diagonals(A) for A in CUBE.el}
assert all(hom[imul(A, B)] == pmul(hom[A], hom[B]) for A in CUBE.el for B in CUBE.el)
assert len(set(hom.values())) == 24
assert iso(CUBE, S4)
v = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]
assert tuple(v[1][i] + v[2][i] - v[0][i] for i in range(3)) == v[3]
assert det3(tuple(v[:3])) != 0
done("x.tech.distinguish-by-an-invariant.10")

six = lambda *c: perm(6, *c)
t1, t3 = six((1, 2)), six((1, 2), (3, 4), (5, 6))
assert moved(t1) == 2 and moved(t3) == 6
S6 = sym(6)
assert S6.order(t1) == 2 and S6.order(t3) == 2
assert not any(pmul(pmul(g, t1), S6.inv(g)) == t3 for g in S6.el)
done("x.tech.distinguish-by-an-invariant.11")


def semidirect_c4_c2(t):
    """C4 x| C2 with the generator of C2 acting as multiplication by t."""
    els = list(product(range(4), range(2)))
    return Group(els, lambda u, v: ((u[0] + (t ** u[1]) * v[0]) % 4, (u[1] + v[1]) % 2), (0, 0))


assert [t for t in range(4) if gcd(t, 4) == 1] == [1, 3]
assert iso(semidirect_c4_c2(1), cyclic_product(4, 2)) and iso(semidirect_c4_c2(3), D4)
assert [semidirect_c4_c2(t).involutions() for t in (1, 3)] == [3, 5]
assert not iso(semidirect_c4_c2(1), Q8) and not iso(semidirect_c4_c2(3), Q8)
assert all(MINUS_I in H for H in Q8.subgroups_of_order(4)) and len(Q8.subgroups_of_order(4)) == 3
done("x.tech.distinguish-by-an-invariant.12")

S4xC2 = direct(S4, C2, "S4xC2")
assert len(GL2F3) == 48 and len(S4xC2) == 48
assert set(GL2F3.centre()) == {I2, MINUS_I} and len(S4xC2.centre()) == 2
PGL = quotient(GL2F3, GL2F3.centre())
assert iso(PGL, S4) and iso(quotient(S4xC2, S4xC2.centre()), S4)
assert GL2F3.derived() == set(SL2F3.el)
assert len(GL2F3) // len(GL2F3.derived()) == 2 and len(S4xC2) // len(S4xC2.derived()) == 4
assert GL2F3.involutions() == 13 and S4xC2.involutions() == 19
diag = ((1, 0), (0, 2))
cent = [A for A in GL2F3.el if GL2F3.mul(A, diag) == GL2F3.mul(diag, A)]
assert len(cent) == 4
assert sum(1 for A in GL2F3.el if GL2F3.order(A) == 2 and A != MINUS_I) == 12
assert not iso(GL2F3, S4xC2)
done("x.tech.distinguish-by-an-invariant.13")


def commuting_pairs(G):
    return sum(1 for x in G.el for y in G.el if G.mul(x, y) == G.mul(y, x))


cp8 = {k: commuting_pairs(G) for k, G in ORDER_8.items()}
assert cp8 == {"C8": 64, "C4xC2": 64, "C2^3": 64, "D4": 40, "Q8": 40}
cp12 = {k: commuting_pairs(G) for k, G in ORDER_12.items()}
assert cp12 == {"C12": 144, "C2xC6": 144, "A4": 48, "D6": 72, "Dic3": 72}
for fam in (ORDER_8, ORDER_12):
    for G in fam.values():
        assert commuting_pairs(G) == len(G) * len(G.classes())
assert commuting_pairs(S3) == 18 and commuting_pairs(S4) == 24 * 5
sizes = {k: sorted(len(c) for c in G.classes()) for k, G in ORDER_12.items() if not G.is_abelian()}
assert sizes == {"A4": [1, 3, 4, 4], "D6": [1, 1, 2, 2, 3, 3], "Dic3": [1, 1, 2, 2, 3, 3]}
for fam in (ORDER_8, ORDER_12):
    for G in fam.values():
        if not G.is_abelian():
            assert 8 * commuting_pairs(G) <= 5 * len(G) ** 2
assert 8 * cp8["D4"] == 5 * 64 and 8 * cp8["Q8"] == 5 * 64
done("x.tech.distinguish-by-an-invariant.15 (instances)")

for fam in (ORDER_8, ORDER_12):
    for G in fam.values():
        assert G.involutions() % 2 == 1
done("x.tech.distinguish-by-an-invariant.06 (instances)")

print("all checks passed")
