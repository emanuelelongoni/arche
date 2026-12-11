"""Checks of the concrete claims in 11-holomorph.md.

Run from the cluster directory: python3 checks/holomorph.py
Plain Python, standard library only. Each block names the unit whose claims it asserts.
Where a unit's claim is general (all groups G, all n) the block checks instances only,
and the lesson's Check record says so.

A group is a multiplication table on 0..n-1 with identity 0. A permutation of the
elements is a tuple p with p[x] the image of x; pmul(s, t) is s after t, as in the lesson.
The holomorph is built as a set of permutations of the elements: x -> g * a(x).
"""
from itertools import combinations, permutations, product
from math import factorial, gcd


def done(unit, note=""):
    print("ok", unit, note)


# --- permutations ---------------------------------------------------------------------

def pmul(s, t):
    return tuple(s[i] for i in t)


def pinv(s):
    out = [0] * len(s)
    for i, a in enumerate(s):
        out[a] = i
    return tuple(out)


def ident(n):
    return tuple(range(n))


def porder(p):
    e, x, k = ident(len(p)), p, 1
    while x != e:
        x, k = pmul(x, p), k + 1
    return k


def closure(gens, n):
    e = ident(n)
    found, frontier = {e}, [e]
    gens = list(gens)
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = pmul(x, g)
                if y not in found:
                    found.add(y)
                    new.append(y)
        frontier = new
    return frozenset(found)


def small_gens(H, n):
    """A short generating list of the permutation group H."""
    gens, cur = [], frozenset([ident(n)])
    for h in sorted(H):
        if h not in cur:
            gens.append(h)
            cur = closure(gens, n)
            if len(cur) == len(H):
                break
    return gens


def is_group(H):
    return all(pmul(x, y) in H for x in H for y in H)


def order_stats(H):
    out = {}
    for h in H:
        k = porder(h)
        out[k] = out.get(k, 0) + 1
    return dict(sorted(out.items()))


def centre(H):
    gens = small_gens(H, len(next(iter(H))))
    return frozenset(z for z in H if all(pmul(z, g) == pmul(g, z) for g in gens))


def class_sizes(H):
    gens = small_gens(H, len(next(iter(H))))
    seen, sizes = set(), []
    for x in H:
        if x in seen:
            continue
        cls, frontier = {x}, [x]
        while frontier:
            new = []
            for y in frontier:
                for g in gens:
                    z = pmul(pmul(g, y), pinv(g))
                    if z not in cls:
                        cls.add(z)
                        new.append(z)
            frontier = new
        seen |= cls
        sizes.append(len(cls))
    return sorted(sizes)


def normalises(s, gens, H):
    si = pinv(s)
    return all(pmul(pmul(s, g), si) in H for g in gens)


def is_normal_in(N, H, n):
    gn = small_gens(N, n)
    return all(normalises(h, gn, N) for h in small_gens(H, n))


def normaliser_in_sym(H, n):
    gens = small_gens(H, n)
    return frozenset(s for s in permutations(range(n)) if normalises(s, gens, H))


def centraliser_in_sym(H, n):
    gens = small_gens(H, n)
    return frozenset(s for s in permutations(range(n)) if all(pmul(s, g) == pmul(g, s) for g in gens))


def cycles(p, names=None):
    """Cycle notation; points are shown as i + 1 unless names are given."""
    seen, out = set(), []
    for i in range(len(p)):
        if i in seen or p[i] == i:
            continue
        c, j = [], i
        while j not in seen:
            seen.add(j)
            c.append(j)
            j = p[j]
        out.append("(" + " ".join(str(names[k]) if names else str(k + 1) for k in c) + ")")
    return "".join(out) or "e"


# --- abstract groups as tables ---------------------------------------------------------

class Group:
    def __init__(self, elts, mul, e):
        elts = [e] + [x for x in elts if x != e]
        self.names = elts
        idx = {x: i for i, x in enumerate(elts)}
        self.idx = idx
        self.n = len(elts)
        self.t = [[idx[mul(x, y)] for y in elts] for x in elts]
        self.inv = [row.index(0) for row in self.t]

    def order(self, g):
        k, x = 1, g
        while x != 0:
            x, k = self.t[x][g], k + 1
        return k

    def gen(self, gens):
        found, frontier = {0}, [0]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.t[x][g]
                    if y not in found:
                        found.add(y)
                        new.append(y)
            frontier = new
        return frozenset(found)

    def generators(self):
        gens, cur = [], frozenset([0])
        while len(cur) < self.n:
            g = max((x for x in range(self.n) if x not in cur), key=lambda x: len(self.gen(gens + [x])))
            gens.append(g)
            cur = self.gen(gens)
        return gens

    def centre(self):
        return frozenset(z for z in range(self.n) if all(self.t[z][g] == self.t[g][z] for g in range(self.n)))

    def is_abelian(self):
        return len(self.centre()) == self.n

    def lam(self, g):
        return tuple(self.t[g][x] for x in range(self.n))

    def rho(self, g):
        return tuple(self.t[x][self.inv[g]] for x in range(self.n))

    def inn(self, g):
        return tuple(self.t[self.t[g][x]][self.inv[g]] for x in range(self.n))

    def aut(self):
        """All automorphisms, as permutations of 0..n-1, from the images of generators."""
        gens = self.generators()
        orders = [self.order(x) for x in range(self.n)]
        cands = [[y for y in range(self.n) if orders[y] == orders[g]] for g in gens]
        out = []
        for imgs in product(*cands):
            m = {0: 0}
            frontier, ok = [0], True
            while frontier and ok:
                new = []
                for x in frontier:
                    for g, im in zip(gens, imgs):
                        y, z = self.t[x][g], self.t[m[x]][im]
                        if y in m:
                            if m[y] != z:
                                ok = False
                                break
                        else:
                            m[y] = z
                            new.append(y)
                    if not ok:
                        break
                frontier = new
            if not ok or len(set(m.values())) != self.n:
                continue
            a = tuple(m[x] for x in range(self.n))
            if all(a[self.t[x][y]] == self.t[a[x]][a[y]] for x in range(self.n) for y in range(self.n)):
                out.append(a)
        return out

    def subgroups(self):
        cyc = {self.gen([g]) for g in range(self.n)}
        subs, frontier = set(cyc), set(cyc)
        while frontier:
            new = set()
            for A in frontier:
                for C in cyc:
                    if not C <= A:
                        B = self.gen(list(A | C))
                        if B not in subs:
                            new.add(B)
            subs |= new
            frontier = new
        return subs


def cyclic(n):
    return Group(list(range(n)), lambda x, y: (x + y) % n, 0)


def direct(*ns):
    elts = list(product(*[range(n) for n in ns]))
    return Group(elts, lambda x, y: tuple((a + b) % n for a, b, n in zip(x, y, ns)), tuple(0 for _ in ns))


def dihedral(n):
    """Pairs (i, j) standing for r^i s^j, with s r s^-1 = r^-1; order 2n."""
    elts = [(i, j) for j in range(2) for i in range(n)]
    return Group(elts, lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % n, (x[1] + y[1]) % 2), (0, 0))


def dicyclic(m):
    """Pairs (i, j) standing for a^i b^j, a of order 2m, b^2 = a^m, b a b^-1 = a^-1; order 4m."""
    def mul(x, y):
        i = x[0] + (-1) ** x[1] * y[0]
        j = x[1] + y[1]
        if j == 2:
            i, j = i + m, 0
        return (i % (2 * m), j)
    return Group([(i, j) for j in range(2) for i in range(2 * m)], mul, (0, 0))


def from_perms(gens, n):
    H = sorted(closure(gens, n))
    return Group(H, pmul, ident(n))


def P(n, *cycs):
    img = list(range(n))
    for c in cycs:
        for i, a in enumerate(c):
            img[a - 1] = c[(i + 1) % len(c)] - 1
    return tuple(img)


def holomorph(G, auts=None):
    auts = G.aut() if auts is None else auts
    return frozenset(tuple(G.t[g][a[x]] for x in range(G.n)) for g in range(G.n) for a in auts)


def left(G):
    return frozenset(G.lam(g) for g in range(G.n))


def right(G):
    return frozenset(G.rho(g) for g in range(G.n))


S3 = from_perms([P(3, (1, 2, 3)), P(3, (1, 2))], 3)
A4 = from_perms([P(4, (1, 2, 3)), P(4, (1, 2), (3, 4))], 4)
Q8 = dicyclic(2)
V4 = direct(2, 2)

SMALL = {
    "1": cyclic(1), "C2": cyclic(2), "C3": cyclic(3), "C4": cyclic(4), "V4": V4, "C5": cyclic(5),
    "C6": cyclic(6), "S3": S3, "C7": cyclic(7), "C8": cyclic(8), "C4xC2": direct(4, 2),
    "C2^3": direct(2, 2, 2), "D4": dihedral(4), "Q8": Q8, "C9": cyclic(9), "C3xC3": direct(3, 3),
    "C10": cyclic(10), "D5": dihedral(5), "C11": cyclic(11),
}
AUT = {k: G.aut() for k, G in SMALL.items()}
HOL = {k: holomorph(G, AUT[k]) for k, G in SMALL.items()}

# sanity: the automorphism groups have the orders known from other lessons
assert {k: len(a) for k, a in AUT.items()} == {
    "1": 1, "C2": 1, "C3": 2, "C4": 2, "V4": 6, "C5": 4, "C6": 2, "S3": 6, "C7": 6, "C8": 4,
    "C4xC2": 8, "C2^3": 168, "D4": 8, "Q8": 24, "C9": 6, "C3xC3": 48, "C10": 4, "D5": 20, "C11": 10}


# --- the pair --------------------------------------------------------------------------
# Case 1: the 20 maps x -> ax + b of Z/5 form a group, contain the translations, and
# conjugating a translation by x -> ax gives the translation by a*b.
maps5 = {(a, b): tuple((a * x + b) % 5 for x in range(5)) for a in range(1, 5) for b in range(5)}
H5 = frozenset(maps5.values())
assert len(H5) == 20 and is_group(H5)
for (a, b), f in maps5.items():
    for (c, d), g in maps5.items():
        assert pmul(f, g) == maps5[(a * c % 5, (a * d + b) % 5)]
for a in range(1, 5):
    for b in range(5):
        assert pmul(pmul(maps5[(a, 0)], maps5[(1, b)]), pinv(maps5[(a, 0)])) == maps5[(1, a * b % 5)]
# the maps fixing 0 are the four automorphisms of Z/5
assert sorted(f for f in H5 if f[0] == 0) == sorted(AUT["C5"])
# Case 2: the maps v -> Mv + w of F_2^2 are all 24 permutations; those fixing 0 are the 6 automorphisms
assert len(HOL["V4"]) == 24 == factorial(4)
assert len([f for f in HOL["V4"] if f[0] == 0]) == 6
assert sorted(f for f in HOL["V4"] if f[0] == 0) == sorted(AUT["V4"])
# the example in the pair: M = [[0,1],[1,1]], w = (1,0), and its square and cube
def affine_f2(M, w):
    return lambda v: ((M[0][0] * v[0] + M[0][1] * v[1] + w[0]) % 2, (M[1][0] * v[0] + M[1][1] * v[1] + w[1]) % 2)
f = affine_f2(((0, 1), (1, 1)), (1, 0))
pts = [(0, 0), (1, 0), (0, 1), (1, 1)]
assert [f(v) for v in pts] == [(1, 0), (1, 1), (0, 1), (0, 0)]          # a 3-cycle fixing (0,1)
assert all(f(f(f(v))) == v for v in pts)
# in both cases: translations normal, the maps fixing 0 meet them only in the identity
for k in ("C5", "V4"):
    L = left(SMALL[k])
    assert is_normal_in(L, HOL[k], SMALL[k].n) and len(L & frozenset(AUT[k])) == 1
done("grp.products.pair-affine-maps-of-z5-and-of-the-four-group")


# --- the definition and the normaliser theorem, on instances -----------------------------
for k, G in SMALL.items():
    H, A, L = HOL[k], frozenset(AUT[k]), left(G)
    assert len(H) == G.n * len(A) and is_group(H)                      # |Hol(G)| = |G||Aut(G)|
    assert L & A == {ident(G.n)}
    assert is_normal_in(L, H, G.n)
    assert frozenset(h for h in H if h[0] == 0) == A                   # stabiliser of e is Aut(G)
    # the multiplication (g, a)(h, b) = (g a(h), ab) matches composition of x -> g a(x)
    if G.n <= 6:
        for g in range(G.n):
            for a in A:
                for h in range(G.n):
                    for b in A:
                        lhs = pmul(tuple(G.t[g][a[x]] for x in range(G.n)), tuple(G.t[h][b[x]] for x in range(G.n)))
                        rhs = tuple(G.t[G.t[g][a[h]]][pmul(a, b)[x]] for x in range(G.n))
                        assert lhs == rhs
    # a lam(g) a^-1 = lam(a(g))
    for a in list(A)[:12]:
        for g in range(G.n):
            assert pmul(pmul(a, G.lam(g)), pinv(a)) == G.lam(a[g])
    # rho(g) = lam(g^-1) inn(g), and inn(g) = lam(g) rho(g)
    for g in range(G.n):
        assert G.rho(g) == pmul(G.lam(G.inv[g]), G.inn(g)) and G.inn(g) == pmul(G.lam(g), G.rho(g))
    assert right(G) <= H
done("grp.products.holomorph", "(instances: the 19 groups of order at most 11)")

for k, G in SMALL.items():
    if G.n <= 8:
        assert normaliser_in_sym(left(G), G.n) == HOL[k]
        assert normaliser_in_sym(right(G), G.n) == HOL[k]
done("grp.products.holomorph-as-normaliser", "(instances: the 14 groups of order at most 8, by brute force in Sym(G))")

for k, G in SMALL.items():
    if G.n <= 8:
        C = centraliser_in_sym(left(G), G.n)
        assert C == right(G)
        assert left(G) & right(G) == frozenset(G.lam(z) for z in G.centre())
        # an element of the centraliser fixing a point is the identity
        assert all(c == ident(G.n) or all(c[x] != x for x in range(G.n)) for c in C)
done("grp.products.centraliser-of-regular-representation", "(instances: order at most 8)")

for k, G in SMALL.items():
    LR = frozenset(pmul(l, r) for l in left(G) for r in right(G))
    assert len(LR) * len(G.centre()) == G.n ** 2
    inn = frozenset(G.inn(g) for g in range(G.n))
    assert LR == frozenset(pmul(l, c) for l in left(G) for c in inn)
    assert is_normal_in(LR, HOL[k], G.n) if G.n <= 8 else True
done("grp.products.left-and-right-translations", "(instances)")


# --- the holomorph of a cyclic group ------------------------------------------------------
def affine_maps(n):
    return {(a, b): tuple((a * x + b) % n for x in range(n)) for a in range(1, n + 1) if gcd(a, n) == 1 for b in range(n)}


def phi(n):
    return sum(1 for a in range(1, n + 1) if gcd(a, n) == 1)


for n in range(1, 13):
    G = cyclic(n)
    H = holomorph(G)
    assert H == frozenset(affine_maps(n).values()) and len(H) == n * phi(n)
done("grp.products.holomorph-of-cyclic", "(instances: n = 1..12)")

# the table of Hol(C_n), n = 2..8
TABLE = {
    2: {1: 1, 2: 1},
    3: {1: 1, 2: 3, 3: 2},
    4: {1: 1, 2: 5, 4: 2},
    5: {1: 1, 2: 5, 4: 10, 5: 4},
    6: {1: 1, 2: 7, 3: 2, 6: 2},
    7: {1: 1, 2: 7, 3: 14, 6: 14, 7: 6},
    8: {1: 1, 2: 15, 4: 8, 8: 8},
}
for n, stats in TABLE.items():
    H = holomorph(cyclic(n))
    assert order_stats(H) == stats, (n, order_stats(H))
# Hol(C_3) is all of S_3; Hol(C_4), Hol(C_6) are dihedral: x -> x + 1 of order n is inverted by x -> -x,
# and the two generate a group of order 2n = n phi(n)
assert len(holomorph(cyclic(3))) == 6
for n in (3, 4, 6):
    m = affine_maps(n)
    assert phi(n) == 2 and pmul(pmul(m[(n - 1, 0)], m[(1, 1)]), m[(n - 1, 0)]) == m[(1, n - 1)]
# Hol(C_6) = Hol(C_2) x Hol(C_3) = C_2 x S_3: centre of order 2 and a normal subgroup S_3 of order 6 meeting it in e
H6 = holomorph(cyclic(6))
Z6 = centre(H6)
m6 = affine_maps(6)
assert Z6 == {ident(6), m6[(1, 3)]}
K6 = closure([m6[(1, 2)], m6[(5, 0)]], 6)
assert len(K6) == 6 and not (K6 & Z6) - {ident(6)} and is_normal_in(K6, H6, 6)
# centres of Hol(C_4) and Hol(C_8)
assert centre(holomorph(cyclic(4))) == {ident(4), affine_maps(4)[(1, 2)]}
assert centre(holomorph(cyclic(8))) == {ident(8), affine_maps(8)[(1, 4)]}
# Hol(C_8): orders of the maps by multiplier
m8 = affine_maps(8)
assert {a: sorted(porder(m8[(a, b)]) for b in range(8)) for a in (1, 3, 5, 7)} == {
    1: [1, 2, 4, 4, 8, 8, 8, 8], 3: [2, 2, 2, 2, 4, 4, 4, 4], 5: [2, 2, 4, 4, 8, 8, 8, 8], 7: [2] * 8}
done("grp.products.eg-holomorphs-of-small-cyclic-groups")

# Hol(G) = Sym(G) exactly for 1, C2, C3, V4 among the groups of order at most 11
assert sorted(k for k, G in SMALL.items() if len(HOL[k]) == factorial(G.n)) == ["1", "C2", "C3", "V4"]
assert len(HOL["C4"]) == 8 < 24
done("grp.products.eg-holomorph-is-everything")

# orders of the holomorphs of the non-abelian groups of order at most 8 and of C_2^3
assert len(HOL["S3"]) == 36 and len(HOL["D4"]) == 64 and len(HOL["Q8"]) == 192 and len(HOL["C2^3"]) == 1344
assert len(AUT["C2^3"]) == (8 - 1) * (8 - 2) * (8 - 4)
done("grp.products.eg-holomorphs-of-small-nonabelian-groups")

# the normaliser of <(1 2 ... n)> in S_n is the group of maps x -> ax + b, of order n phi(n)
for n in range(2, 9):
    c = tuple((x + 1) % n for x in range(n))
    N = normaliser_in_sym(closure([c], n), n)
    assert N == frozenset(affine_maps(n).values()) and len(N) == n * phi(n)
# n = 5: d = (1 2 4 3) is x -> 2x on labels, d c d^-1 = c^2, and <c, d> is the normaliser, of order 20
c5, d5 = P(5, (1, 2, 3, 4, 5)), P(5, (1, 2, 4, 3))
assert pmul(pmul(d5, c5), pinv(d5)) == pmul(c5, c5) == P(5, (2, 4, 1, 3, 5))
assert closure([c5, d5], 5) == normaliser_in_sym(closure([c5], 5), 5) and len(closure([c5, d5], 5)) == 20
done("grp.products.eg-normaliser-of-a-five-cycle", "(and the normaliser of an n-cycle for n = 2..8)")


# --- automorphisms become inner; characteristic subgroups -------------------------------
def characteristic_subgroups(G, auts):
    return [K for K in G.subgroups() if all(frozenset(a[x] for x in K) == K for a in auts)]


for k, G in SMALL.items():
    if G.n > 9 or k == "C2^3":
        continue
    A, H = AUT[k], HOL[k]
    char = set(characteristic_subgroups(G, A))
    for K in G.subgroups():
        lamK = frozenset(G.lam(x) for x in K)
        assert (K in char) == is_normal_in(lamK, H, G.n)
done("grp.products.automorphisms-become-inner", "(instances: order at most 9)")


def show(G, K):
    return sorted(str(G.names[x]) for x in K)


# Exercise 8: characteristic subgroups of V4, C4 x C2, D4
assert len(characteristic_subgroups(V4, AUT["V4"])) == 2
G = SMALL["C4xC2"]
ch = characteristic_subgroups(G, AUT["C4xC2"])
want = [frozenset([G.idx[(0, 0)]]), frozenset(G.idx[x] for x in [(0, 0), (2, 0)]),
        frozenset(G.idx[x] for x in [(0, 0), (2, 0), (0, 1), (2, 1)]), frozenset(range(8))]
assert sorted(map(sorted, ch)) == sorted(map(sorted, want))
assert len(G.subgroups()) == 8
G = SMALL["D4"]
ch = characteristic_subgroups(G, AUT["D4"])
want = [frozenset([0]), frozenset(G.idx[x] for x in [(0, 0), (2, 0)]),
        frozenset(G.idx[(i, 0)] for i in range(4)), frozenset(range(8))]
assert sorted(map(sorted, ch)) == sorted(map(sorted, want))
assert len(G.subgroups()) == 10
done("x.grp.products.holomorph.08")


# --- the centre of the holomorph --------------------------------------------------------
for k, G in SMALL.items():
    if k == "C2^3":
        continue
    fixed = frozenset(G.lam(g) for g in range(G.n) if all(a[g] == g for a in AUT[k]))
    assert centre(HOL[k]) == fixed
for n in range(1, 41):
    m = affine_maps(n)
    Z = [(a, b) for (a, b) in m if all((a * c) % n == (c * a) % n and (a * d + b) % n == (c * b + d) % n for (c, d) in m)]
    assert Z == ([(1, 0)] if n % 2 else [(1, 0), (1, n // 2)]), n
done("grp.products.centre-of-holomorph", "(instances; Hol(C_n) for n = 1..40)")
assert len(centre(HOL["C2"])) == 2 and len(centre(HOL["C4"])) == 2
assert len(centre(HOL["Q8"])) == 2 and len(centre(holomorph(dicyclic(3)))) == 2
done("grp.products.false-holomorph-centreless")


# --- complete groups --------------------------------------------------------------------
G = S3
H = HOL["S3"]
L, R = left(G), right(G)
assert len(G.centre()) == 1 and len(AUT["S3"]) == 6 == len({G.inn(g) for g in range(6)})
assert H == frozenset(pmul(l, r) for l in L for r in R) and len(H) == 36
assert L & R == {ident(6)} and all(pmul(l, r) == pmul(r, l) for l in L for r in R)
# the explicit map (g, h) -> lam(g h^-1) inn(h) = lam(g) rho(h) is a bijection onto Hol(S_3)
assert len({pmul(G.lam(G.t[g][G.inv[h]]), G.inn(h)) for g in range(6) for h in range(6)}) == 36
assert all(pmul(G.lam(G.t[g][G.inv[h]]), G.inn(h)) == pmul(G.lam(g), G.rho(h)) for g in range(6) for h in range(6))
assert order_stats(H) == {1: 1, 2: 15, 3: 8, 6: 12}
done("grp.products.holomorph-of-complete-group", "(instance: S_3, all 36 permutations)")

# the hypotheses of the theorem on complete groups, dropped one at a time:
# C_2 (only inner automorphisms, centre not trivial), A_4 (trivial centre, outer automorphisms),
# D_4 (|Aut(D_4)| = |D_4| = 8, but the centres of Hol(D_4) and D_4 x D_4 have orders 2 and 4)
assert len(HOL["C2"]) == 2 != 4
autA4 = A4.aut()
HA4 = holomorph(A4, autA4)
assert len(A4.centre()) == 1 and len(autA4) == 24 and len({A4.inn(g) for g in range(12)}) == 12
assert len(HA4) == 288 != 144
assert len(AUT["D4"]) == 8 and len(centre(HOL["D4"])) == 2 and len(SMALL["D4"].centre()) ** 2 == 4
done("grp.products.false-holomorph-is-g-times-g")

# S_3 is the smallest: the left translations are not their own centraliser
assert centraliser_in_sym(left(S3), 6) == right(S3) and left(S3) & right(S3) == {ident(6)}
for k, G in SMALL.items():
    assert (left(G) == right(G)) == G.is_abelian()
done("grp.products.false-regular-self-centralising")

# products: Hol(V_4) has order 24, Hol(C_2) x Hol(C_2) has order 4
assert len(HOL["V4"]) == 24 and len(HOL["C2"]) ** 2 == 4
# coprime orders: |Hol(C_m x C_n)| = |Hol(C_m)||Hol(C_n)| for coprime m, n; and S_3 x C_2
for m_, n_ in [(2, 3), (3, 4), (2, 5), (4, 5), (3, 5)]:
    assert len(holomorph(cyclic(m_ * n_))) == len(holomorph(cyclic(m_))) * len(holomorph(cyclic(n_)))
S3C2 = Group(list(product(range(6), range(2))), lambda x, y: (S3.t[x[0]][y[0]], (x[1] + y[1]) % 2), (0, 0))
# a second witness, with orders 6 and 2 not coprime: |Aut(S_3 x C_2)| = 12, not 6
assert len(S3C2.aut()) == 12 and len(holomorph(S3C2)) == 144 != 36 * 2
done("grp.products.false-holomorph-of-product")


# --- elementary abelian groups ----------------------------------------------------------
assert len(HOL["V4"]) == 4 * 6 and len(HOL["C2^3"]) == 8 * 168 == 1344 and len(HOL["C3xC3"]) == 9 * 48 == 432
assert 25 * 24 * 20 == 12000 and factorial(8) // 1344 == 30          # Exercise 3
# every element of Hol(C_3 x C_3) is v -> Mv + w with M invertible over F_3
G = SMALL["C3xC3"]
aff = set()
for M in product(range(3), repeat=4):
    if (M[0] * M[3] - M[1] * M[2]) % 3:
        for w in product(range(3), repeat=2):
            aff.add(tuple(G.idx[((M[0] * v[0] + M[1] * v[1] + w[0]) % 3, (M[2] * v[0] + M[3] * v[1] + w[1]) % 3)]
                          for v in G.names))
assert aff == HOL["C3xC3"]
done("grp.products.holomorph-of-elementary-abelian", "(instances: C_2^2, C_2^3, C_3^2)")


# --- isomorphic holomorphs: D_6 and Dic_3 --------------------------------------------------
D6, Dic3 = dihedral(6), dicyclic(3)
autD6, autDic3 = D6.aut(), Dic3.aut()
assert len(autD6) == 12 and len(autDic3) == 12
HD6, HDic3 = holomorph(D6, autD6), holomorph(Dic3, autDic3)
assert len(HD6) == 144 == len(HDic3)
r, s = D6.idx[(1, 0)], D6.idx[(0, 1)]
# alpha: r -> r, s -> r^3 s is an automorphism of order 2 commuting with every automorphism
alpha = tuple(D6.idx[(i, j)] if j == 0 else D6.idx[((i + 3) % 6, 1)] for (i, j) in D6.names)
assert alpha in autD6 and porder(alpha) == 2 and all(pmul(alpha, b) == pmul(b, alpha) for b in autD6)
tau = pmul(D6.lam(s), alpha)
lr = D6.lam(r)
assert pmul(tau, tau) == D6.lam(D6.idx[(3, 0)]) and pmul(pmul(tau, lr), pinv(tau)) == pinv(lr)
R = closure([lr, tau], 12)
assert len(R) == 12 and {x[0] for x in R} == set(range(12))             # regular
assert order_stats(R) == {1: 1, 2: 1, 3: 2, 4: 6, 6: 2}                 # the order statistics of Dic_3
assert is_normal_in(R, HD6, 12)
assert R != left(D6) and R != right(D6)
# transport Hol(Dic_3) to D_6 along a -> lam(r), b -> tau and the bijection x -> x(e)
a_, b_ = Dic3.idx[(1, 0)], Dic3.idx[(0, 1)]
image = {}
for (i, j) in Dic3.names:
    x = ident(12)
    for _ in range(i):
        x = pmul(x, lr)
    for _ in range(j):
        x = pmul(x, tau)
    image[Dic3.idx[(i, j)]] = x
assert all(pmul(image[x], image[y]) == image[Dic3.t[x][y]] for x in range(12) for y in range(12))
beta = [image[x][0] for x in range(12)]                                 # Dic_3 -> D_6, a bijection
assert sorted(beta) == list(range(12))
binv = [beta.index(y) for y in range(12)]
transported = frozenset(tuple(beta[h[binv[y]]] for y in range(12)) for h in HDic3)
assert transported == HD6
# the two groups are not isomorphic: D_6 has 7 elements of order 2, Dic_3 has 1
assert sum(1 for g in range(12) if D6.order(g) == 2) == 7 and sum(1 for g in range(12) if Dic3.order(g) == 2) == 1
# no pair of order at most 11: the orders of the holomorphs coincide only for C4 x C2 and D4,
# and those two holomorphs differ in their numbers of elements of each order
sizes = {k: len(H) for k, H in HOL.items()}
assert sizes == {"1": 1, "C2": 2, "C3": 6, "C4": 8, "V4": 24, "C5": 20, "C6": 12, "S3": 36, "C7": 42, "C8": 32,
                 "C4xC2": 64, "C2^3": 1344, "D4": 64, "Q8": 192, "C9": 54, "C3xC3": 432, "C10": 40, "D5": 200,
                 "C11": 110}
clash = [(k, l) for k, l in combinations(sizes, 2) if sizes[k] == sizes[l]]
assert clash == [("C4xC2", "D4")]
STATS_C4C2, STATS_D4 = order_stats(HOL["C4xC2"]), order_stats(HOL["D4"])
assert STATS_C4C2 != STATS_D4, (STATS_C4C2, STATS_D4)
done("grp.products.false-isomorphic-holomorphs")


# --- regular subgroups ------------------------------------------------------------------
# normaliser-of-regular-subgroup, instances: every regular subgroup of S_4 and of S_6 generated by
# at most two elements has a normaliser of order |R||Aut(R)|
def regular_subgroups(n):
    perms = list(permutations(range(n)))
    ffree = [p for p in perms if all(p[i] != i for i in range(n))]
    out = set()
    for x in ffree:
        Cx = closure([x], n)
        if len(Cx) == n:
            out.add(Cx)
            continue
        for y in ffree:
            H = closure([x, y], n)
            if len(H) == n and {h[0] for h in H} == set(range(n)):
                out.add(H)
    return out


reg4 = regular_subgroups(4)
cyc4 = [H for H in reg4 if max(order_stats(H)) == 4]
kle4 = [H for H in reg4 if max(order_stats(H)) == 2]
assert len(cyc4) == 3 and len(kle4) == 1 and len(reg4) == 4
assert all(len(normaliser_in_sym(H, 4)) == 8 for H in cyc4) and len(normaliser_in_sym(kle4[0], 4)) == 24
done("x.grp.products.holomorph.12")
reg6 = regular_subgroups(6)
cyc6 = [H for H in reg6 if max(order_stats(H)) == 6]
sym6 = [H for H in reg6 if max(order_stats(H)) == 3]
assert len(reg6) == len(cyc6) + len(sym6)
assert len(cyc6) == factorial(6) // 12 == 60 and len(sym6) == factorial(6) // 36 == 20
assert len(normaliser_in_sym(cyc6[0], 6)) == 12 and len(normaliser_in_sym(sym6[0], 6)) == 36
done("grp.products.normaliser-of-regular-subgroup", "(instances: degrees 4 and 6)")


# --- exercises --------------------------------------------------------------------------
# Exercise 1: computing in Hol(C_7) as maps (a, b): x -> ax + b
m7 = affine_maps(7)
assert pmul(m7[(3, 2)], m7[(5, 1)]) == m7[(1, 5)]
assert pmul(m7[(5, 1)], m7[(3, 2)]) == m7[(1, 4)]
assert pinv(m7[(3, 2)]) == m7[(5, 4)] and m7[(3, 2)][6] == 6
assert pmul(pmul(m7[(3, 2)], m7[(1, 1)]), pinv(m7[(3, 2)])) == m7[(1, 3)]
# in the pair notation (g, a) of the definition: (2, mult by 3)(1, mult by 5) = (2 + 3*1, mult by 15) = (5, 1)
assert (2 + 3 * 1) % 7 == 5 and (3 * 5) % 7 == 1
# (4, mult by 6)^2 = (4 + 6*4, 36) = (0, 1); (1, mult by 2)^3 = (1 + 2 + 4, 8) = (0, 1)
assert porder(m7[(6, 4)]) == 2 and porder(m7[(2, 1)]) == 3 and porder(m7[(3, 2)]) == 6
done("x.grp.products.holomorph.01")

# Exercise 2: the table (asserted above) and the dihedral and symmetric identifications
done("x.grp.products.holomorph.02", "(order tables asserted under eg-holomorphs-of-small-cyclic-groups)")

# Exercise 3: Hol(V_4) = S_4 and |Hol(C_2^3)| = 1344
done("x.grp.products.holomorph.03", "(asserted above)")

# Exercise 4: normalisers of <(1 2 ... n)> for n = 4, 5, 6, as lists
def aff_list(n):
    # the point labelled i (1..n) is the residue i mod n
    names = [n if x == 0 else x for x in range(n)]
    return {(a, b): cycles(f, names) for (a, b), f in affine_maps(n).items()}


l4 = aff_list(4)
assert l4[(1, 1)] == "(4 1 2 3)" and l4[(3, 0)] == "(1 3)" and l4[(3, 1)] == "(4 1)(2 3)"
assert l4[(3, 2)] == "(4 2)" and l4[(3, 3)] == "(4 3)(1 2)" and l4[(1, 2)] == "(4 2)(1 3)"
l5 = aff_list(5)
assert l5[(2, 0)] == "(1 2 4 3)" and l5[(4, 0)] == "(1 4)(2 3)" and l5[(3, 0)] == "(1 3 4 2)"
l6 = aff_list(6)
assert l6[(5, 0)] == "(1 5)(2 4)" and l6[(1, 3)] == "(6 3)(1 4)(2 5)" and l6[(5, 1)] == "(6 1)(2 5)(3 4)"
assert order_stats(frozenset(affine_maps(6).values())) == {1: 1, 2: 7, 3: 2, 6: 2}
assert [factorial(n) // (n * phi(n)) for n in (4, 5, 6)] == [3, 6, 60] == [factorial(n - 1) // phi(n) for n in (4, 5, 6)]
done("x.grp.products.holomorph.04")

# Exercise 5: the centraliser in S_6 of the left regular representation of S_3.
# numbering: 1 = e, 2 = (1 2 3), 3 = (1 3 2), 4 = (1 2), 5 = (1 3), 6 = (2 3)
order5 = [ident(3), P(3, (1, 2, 3)), P(3, (1, 3, 2)), P(3, (1, 2)), P(3, (1, 3)), P(3, (2, 3))]
G5 = Group(order5, pmul, ident(3))
assert G5.names == order5
lam_c, lam_t = G5.lam(1), G5.lam(3)
assert cycles(lam_c) == "(1 2 3)(4 5 6)" and cycles(lam_t) == "(1 4)(2 6)(3 5)"
C5 = centraliser_in_sym(closure([lam_c, lam_t], 6), 6)
assert C5 == right(G5) and len(C5) == 6
assert sorted(cycles(c) for c in C5) == sorted(
    ["e", "(1 2 3)(4 6 5)", "(1 3 2)(4 5 6)", "(1 4)(2 5)(3 6)", "(1 5)(2 6)(3 4)", "(1 6)(2 4)(3 5)"])
assert cycles(G5.rho(1)) == "(1 3 2)(4 5 6)" and cycles(G5.rho(3)) == "(1 4)(2 5)(3 6)"
done("x.grp.products.holomorph.05")

# Exercise 7 (true/false): Hol(S_3) = S_3 x S_3 has trivial centre and an automorphism that is not inner
H = HOL["S3"]
assert len(centre(H)) == 1
iota = tuple(S3.inv[x] for x in range(6))
assert iota not in H and normalises(iota, small_gens(H, 6), H)
# conjugation by iota swaps the left and the right translations, which no inner automorphism does
assert frozenset(pmul(pmul(iota, l), iota) for l in left(S3)) == right(S3)
assert is_normal_in(left(S3), H, 6)
done("x.grp.products.holomorph.07")

# Exercise 9: Aut(G) transitive on the non-identity elements, for groups of order at most 11
def aut_transitive(k):
    G = SMALL[k]
    return G.n > 1 and {a[1] for a in AUT[k]} == set(range(1, G.n))


assert sorted(k for k in SMALL if aut_transitive(k)) == sorted(["C2", "C3", "V4", "C5", "C7", "C2^3", "C3xC3", "C11"])
# 2-transitivity of Hol(G) on G is the same condition
for k, G in SMALL.items():
    if 2 <= G.n <= 8:
        two = len({(h[0], h[1]) for h in HOL[k]}) == G.n * (G.n - 1)
        assert two == aut_transitive(k)
done("x.grp.products.holomorph.09", "(instances)")

# Exercise 10: Z(Hol(C_n)) asserted under centre-of-holomorph
done("x.grp.products.holomorph.10", "(asserted above for n = 1..40)")

def derived(H, n):
    gens = small_gens(H, n)
    comms = [pmul(pmul(x, y), pmul(pinv(x), pinv(y))) for x in gens for y in gens]
    # normal closure of the commutators of generators
    N = closure(comms, n)
    while True:
        extra = [pmul(pmul(g, x), pinv(g)) for g in gens for x in small_gens(N, n)]
        M = closure(list(small_gens(N, n)) + extra, n)
        if M == N:
            return N
        N = M


def solvable(H, n):
    while len(H) > 1:
        D = derived(H, n)
        if D == H:
            return False
        H = D
    return True


# Exercise 13: for odd n, Hol(C_n) has trivial centre and only inner automorphisms (n = 3, 5, 7, 9, 15)
for n in (3, 5, 7, 9, 15):
    Hn = sorted(affine_maps(n).values())
    Gn = Group(Hn, pmul, ident(n))
    A = Gn.aut()
    assert len(Gn.centre()) == 1 and len(A) == n * phi(n) == len({Gn.inn(g) for g in range(Gn.n)})
    # the translations are the derived subgroup
    assert derived(frozenset(Hn), n) == frozenset(f for (a, b), f in affine_maps(n).items() if a == 1)
for n in (4, 6, 8):
    assert len(derived(frozenset(affine_maps(n).values()), n)) == n // 2
done("x.grp.products.holomorph.13", "(instances: n = 3, 5, 7, 9, 15)")

# Exercise 14: smallest G with Hol(G) not solvable
for k, G in SMALL.items():
    if G.n <= 8:
        assert solvable(HOL[k], G.n) == (k != "C2^3"), k
assert not solvable(frozenset(AUT["C2^3"]), 8)
done("x.grp.products.holomorph.14")

# Exercise 6: the order of LR and its index in the holomorph
def LR_data(G, H):
    LR = frozenset(pmul(l, r) for l in left(G) for r in right(G))
    return len(LR), len(H) // len(LR)


assert LR_data(S3, HOL["S3"]) == (36, 1) and LR_data(SMALL["D4"], HOL["D4"]) == (32, 2)
assert LR_data(Q8, HOL["Q8"]) == (32, 6) and LR_data(A4, HA4) == (144, 2)
assert LR_data(cyclic(8), HOL["C8"]) == (8, 4)
LR_D4 = frozenset(pmul(l, r_) for l in left(SMALL["D4"]) for r_ in right(SMALL["D4"]))
LR_Q8 = frozenset(pmul(l, r_) for l in left(Q8) for r_ in right(Q8))
assert order_stats(LR_D4) == order_stats(LR_Q8) == {1: 1, 2: 19, 4: 12}
done("x.grp.products.holomorph.06")

# Exercise 11 (find-flaw): in S_3 a right translation commutes with the left translations and is no left translation
assert all(S3.rho(h) not in left(S3) for h in range(1, 6))
assert all(S3.rho(h)[g] == S3.t[g][S3.rho(h)[0]] for h in range(6) for g in range(6))    # s(g) = g s(e)
done("x.grp.products.holomorph.11")

# Exercise 17: the subgroups of index 2 of Hol(C_8)
H8 = holomorph(cyclic(8))
L8 = left(cyclic(8))
squares = closure([pmul(x, x) for x in H8], 8)
reps, seen = [], set()
for x in sorted(H8):
    if x not in seen:
        reps.append(x)
        seen |= {pmul(x, q) for q in squares}
index2 = set()
for k_ in range(0, 4):
    for S in combinations(reps, k_):
        K = closure(list(small_gens(squares, 8)) + list(S), 8)
        if len(K) == 16:
            index2.add(K)
assert len(squares) == 4 and len(reps) == 8 and len(index2) == 7
over_L = [K for K in index2 if L8 <= K]
assert len(over_L) == 3
by_mult = {}
for K in over_L:
    mult = sorted({a for (a, b), f in m8.items() if f in K})
    by_mult[tuple(mult)] = order_stats(K)
assert by_mult == {(1, 7): {1: 1, 2: 9, 4: 2, 8: 4},      # dihedral D_8
                   (1, 3): {1: 1, 2: 5, 4: 6, 8: 4},      # semidihedral
                   (1, 5): {1: 1, 2: 3, 4: 4, 8: 8}}      # modular
assert all(len(centre(K)) != 16 for K in over_L)
# a subgroup of order 16 that does not contain the translations and is still a copy of D_8
K = closure([m8[(5, 1)], m8[(3, 0)]], 8)
assert len(K) == 16 and not L8 <= K and porder(m8[(5, 1)]) == 8 and porder(m8[(3, 0)]) == 2
assert pmul(pmul(m8[(3, 0)], m8[(5, 1)]), m8[(3, 0)]) == pinv(m8[(5, 1)])
assert order_stats(K) == {1: 1, 2: 9, 4: 2, 8: 4}
# number of subgroups of order 16 that are C_8 x| C_2 (a cyclic normal subgroup of order 8 with a complement of order 2)
def is_c8_by_c2(K):
    for c in K:
        if porder(c) == 8:
            C = closure([c], 8)
            if any(porder(t) == 2 and t not in C for t in K):
                return True
    return False


INDEX2_STATS = sorted((tuple(order_stats(K).items()), is_c8_by_c2(K), L8 <= K) for K in index2)
done("x.grp.products.holomorph.17")

# Exercise 18 (explore): the normaliser of Hol(G) in Sym(G)
MULT = {}
for k in ("C4", "V4", "S3", "C6", "C8", "C4xC2", "D4", "Q8"):
    G = SMALL[k]
    N = normaliser_in_sym(HOL[k], G.n)
    MULT[k] = (len(HOL[k]), len(N))
    # the regular subgroups R of Hol(G) with N(R) = Hol(G): their number is the index
    conj = {frozenset(pmul(pmul(s, l), pinv(s)) for l in left(G)) for s in N}
    assert len(conj) * len(HOL[k]) == len(N)
    iota = tuple(G.inv[x] for x in range(G.n))
    assert iota in N and (iota in HOL[k]) == G.is_abelian()
assert MULT["C8"] == (32, 64) and MULT["C4xC2"] == (64, 128) and MULT["D4"] == (64, 128) and MULT["Q8"] == (192, 384)
# for C_8 the second regular cyclic subgroup with normaliser Hol(C_8) is generated by x -> 5x + 1
N8 = normaliser_in_sym(H8, 8)
assert {frozenset(pmul(pmul(s_, l), pinv(s_)) for l in L8) for s_ in N8} == {L8, closure([m8[(5, 1)]], 8)}
assert len({m8[(5, 1)][x] for x in [0]}) == 1 and porder(m8[(5, 1)]) == 8
assert MULT["C4"] == (8, 8) and MULT["V4"] == (24, 24) and MULT["S3"] == (36, 72) and MULT["C6"] == (12, 12)
done("x.grp.products.holomorph.18", str(MULT))

# Exercise 19: for m = 3, 4, 5 the holomorph of D_2m holds a regular normal dicyclic subgroup and the
# holomorph of Dic_m a regular normal dihedral subgroup; both automorphism groups have 2m phi(2m) elements
for m in (3, 4, 5):
    for G, kind in ((dihedral(2 * m), "dihedral"), (dicyclic(m), "dicyclic")):
        A = G.aut()
        assert len(A) == 2 * m * phi(2 * m)
        H = holomorph(G, A)
        c, t, z = G.idx[(1, 0)], G.idx[(0, 1)], G.idx[(m, 0)]
        C = G.gen([c])
        assert len(C) == 2 * m and all(frozenset(a[x] for x in C) == C for a in A)       # C is characteristic
        alpha = tuple(x if x in C else G.t[x][z] for x in range(G.n))
        assert alpha in A and all(pmul(alpha, b) == pmul(b, alpha) for b in A)
        tau, lc = pmul(G.lam(t), alpha), G.lam(c)
        assert pmul(pmul(tau, lc), pinv(tau)) == pinv(lc)
        R = closure([lc, tau], G.n)
        assert len(R) == G.n and {x[0] for x in R} == set(range(G.n)) and is_normal_in(R, H, G.n)
        if kind == "dihedral":
            assert pmul(tau, tau) == G.lam(z)            # so R is dicyclic
        else:
            assert pmul(tau, tau) == ident(G.n)          # so R is dihedral
# m = 2: the argument breaks, and the orders differ
assert len(HOL["D4"]) == 64 and len(HOL["Q8"]) == 192
done("x.grp.products.holomorph.19", "(instances: m = 3, 4, 5)")

# Exercise 20: the normaliser of Aut(G) in Hol(G) is (elements fixed by all automorphisms) x Aut(G)
for k, G in SMALL.items():
    if k == "C2^3":
        continue
    A = frozenset(AUT[k])
    gensA = small_gens(A, G.n)
    N = frozenset(h for h in HOL[k] if normalises(h, gensA, A))
    fixed = [g for g in range(G.n) if all(a[g] == g for a in A)]
    assert N == frozenset(pmul(G.lam(g), a) for g in fixed for a in A)
    # the stabilisers of two points coincide exactly when the points differ by a fixed element
    stab = {x: frozenset(h for h in HOL[k] if h[x] == x) for x in range(G.n)}
    assert len(set(stab.values())) * len(fixed) == G.n
done("x.grp.products.holomorph.20", "(instances)")

# a copy of V_4 in S_4 that is not regular has a normaliser of order 8, not 24
Vbad = closure([P(4, (1, 2)), P(4, (3, 4))], 4)
assert len(Vbad) == 4 and len(normaliser_in_sym(Vbad, 4)) == 8
done("grp.products.false-normaliser-of-any-copy-is-the-holomorph")

if __name__ == "__main__":
    import sys
    if "-v" in sys.argv:
        print("Hol(C4xC2) order statistics", STATS_C4C2)
        print("Hol(D4) order statistics", STATS_D4)
        print("index-2 subgroups of Hol(C8):", INDEX2_STATS)
        print("multiple holomorphs:", MULT)
print("all checks passed")
