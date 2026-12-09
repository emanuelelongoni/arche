"""Checks of the concrete claims in 12-fitting-lemma.md.

Run from the cluster directory: python3 checks/fitting_lemma.py
Plain Python, standard library only. A finite group is held as the full set of its elements,
each a permutation written as a tuple p with p[i] the image of i. Abstract groups are turned
into permutation groups by letting them act on themselves by left multiplication.

An endomorphism is held as a dict from elements to elements. All endomorphisms of a group are
found by brute force: every assignment of images to a fixed generating set is tried and kept
if it extends to a homomorphism. Nothing here checks a statement about an infinite group, and
a general theorem is only ever tested on the finite groups listed in BATCH.
"""
from fractions import Fraction
from itertools import product
from math import gcd


# --- permutation arithmetic ----------------------------------------------------------

def mul(p, q):
    """The product pq: apply q first, then p (the lesson's convention)."""
    return tuple(p[i] for i in q)


def inv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


def ident(n):
    return tuple(range(n))


def generate(gens, n):
    e = ident(n)
    seen = {e}
    frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return frozenset(seen)


def power(p, k):
    out = ident(len(p))
    for _ in range(k):
        out = mul(p, out)
    return out


def order(p):
    k, q, e = 1, p, ident(len(p))
    while q != e:
        q, k = mul(p, q), k + 1
    return k


class Group:
    def __init__(self, gens):
        self.gens = list(gens)
        self.n = len(self.gens[0])
        self.e = ident(self.n)
        self.elems = generate(self.gens, self.n)

    def __len__(self):
        return len(self.elems)

    def centre(self):
        return frozenset(z for z in self.elems if all(mul(z, g) == mul(g, z) for g in self.gens))

    def is_normal(self, H):
        return all(mul(mul(g, h), inv(g)) in H for g in self.gens for h in H)

    def derived(self):
        comms = [mul(mul(x, y), mul(inv(x), inv(y))) for x in self.elems for y in self.elems]
        return generate(comms, self.n)

    def normal_subgroups(self):
        found = {frozenset([self.e]), self.elems}
        classes = {frozenset(mul(mul(g, x), inv(g)) for g in self.elems) for x in self.elems}
        closures = {generate(list(c), self.n) for c in classes}
        found |= closures
        changed = True
        while changed:
            changed = False
            for A in list(found):
                for B in list(closures):
                    J = generate(list(A | B), self.n)
                    if J not in found:
                        found.add(J)
                        changed = True
        return found

    def indecomposable(self):
        if len(self) == 1:
            return False
        ns = [N for N in self.normal_subgroups() if 1 < len(N) < len(self)]
        return not any(len(H & K) == 1 and len(H) * len(K) == len(self) for H in ns for K in ns)

    def endomorphisms(self):
        """Every homomorphism from the group to itself, as a dict."""
        out = []
        elems = sorted(self.elems)
        for images in product(elems, repeat=len(self.gens)):
            f = {self.e: self.e}
            frontier = [self.e]
            ok = True
            while frontier and ok:
                new = []
                for x in frontier:
                    for g, fg in zip(self.gens, images):
                        y, fy = mul(g, x), mul(fg, f[x])
                        if y in f:
                            if f[y] != fy:
                                ok = False
                                break
                        else:
                            f[y] = fy
                            new.append(y)
                    if not ok:
                        break
                frontier = new
            # the search above only compared along a spanning tree; test every pair (g, x)
            if ok and all(f[mul(g, x)] == mul(fg, f[x]) for g, fg in zip(self.gens, images) for x in elems):
                out.append(f)
        return out


def is_hom(G, f):
    return all(f[mul(x, y)] == mul(f[x], f[y]) for x in G.elems for y in G.elems)


def is_normal_endo(G, f):
    return all(f[mul(mul(g, x), inv(g))] == mul(mul(g, f[x]), inv(g)) for g in G.gens for x in G.elems)


def compose(f, g):
    """f after g."""
    return {x: f[g[x]] for x in g}


def iterate(G, f, k):
    out = {x: x for x in G.elems}
    for _ in range(k):
        out = compose(f, out)
    return out


def image(f):
    return frozenset(f.values())


def kernel(G, f):
    return frozenset(x for x in G.elems if f[x] == G.e)


def is_zero(G, f):
    return all(v == G.e for v in f.values())


def is_bijective(f):
    return len(image(f)) == len(f)


def is_nilpotent(G, f):
    return is_zero(G, iterate(G, f, len(G)))


def stable_index(G, f):
    """Least n >= 0 with im f^n = im f^(n+1) and ker f^n = ker f^(n+1)."""
    n = 0
    while True:
        a, b = iterate(G, f, n), iterate(G, f, n + 1)
        if image(a) == image(b) and kernel(G, a) == kernel(G, b):
            return n
        n += 1


def images_commute(f, g):
    return all(mul(a, b) == mul(b, a) for a in image(f) for b in image(g))


def pointwise(f, g):
    return {x: mul(f[x], g[x]) for x in f}


def product_set(H, K):
    return frozenset(mul(h, k) for h in H for k in K)


# --- the groups ----------------------------------------------------------------------

def cyclic(n):
    return Group([tuple((i + 1) % n for i in range(n))])


def dihedral(n):
    r = tuple((i + 1) % n for i in range(n))
    s = tuple((-i) % n for i in range(n))
    return Group([r, s]), r, s


def regular(elements, op):
    """The left regular representation of a group given by a list and a multiplication."""
    idx = {x: i for i, x in enumerate(elements)}
    return {x: tuple(idx[op(x, y)] for y in elements) for x in elements}


def direct(A, B):
    """A x B acting on the disjoint union of the two sets of points."""
    n, m = A.n, B.n
    gens = [g + tuple(range(n, n + m)) for g in A.gens] + [tuple(range(n)) + tuple(n + i for i in h) for h in B.gens]
    return Group(gens)


def quaternion():
    # elements (sign, unit) with unit in 1, i, j, k
    table = {("1", u): (1, u) for u in "1ijk"}
    table.update({(u, "1"): (1, u) for u in "1ijk"})
    table.update({("i", "i"): (-1, "1"), ("j", "j"): (-1, "1"), ("k", "k"): (-1, "1"),
                  ("i", "j"): (1, "k"), ("j", "k"): (1, "i"), ("k", "i"): (1, "j"),
                  ("j", "i"): (-1, "k"), ("k", "j"): (-1, "i"), ("i", "k"): (-1, "j")})
    els = [(s, u) for s in (1, -1) for u in "1ijk"]

    def op(x, y):
        s, u = table[(x[1], y[1])]
        return (x[0] * y[0] * s, u)
    rep = regular(els, op)
    return Group([rep[(1, "i")], rep[(1, "j")]])


def semidirect_cyclic(n, m, k):
    """C_n by C_m with the generator b of C_m acting on a as a -> a^k (needs k^m = 1 mod n)."""
    assert pow(k, m, n) == 1
    els = [(i, j) for i in range(n) for j in range(m)]

    def op(x, y):
        return ((x[0] + pow(k, x[1], n) * y[0]) % n, (x[1] + y[1]) % m)
    rep = regular(els, op)
    return Group([rep[(1, 0)], rep[(0, 1)]])


C = {n: cyclic(n) for n in range(1, 13)}
V4 = direct(C[2], C[2])
S3 = Group([(1, 2, 0), (1, 0, 2)])
D4, r4, s4 = dihedral(4)
D5 = dihedral(5)[0]
D6 = dihedral(6)[0]
D8 = dihedral(8)[0]
Q8 = quaternion()
A4 = Group([(1, 2, 0, 3), (1, 0, 3, 2)])
S4 = Group([(1, 2, 3, 0), (1, 0, 2, 3)])
C4C2 = direct(C[4], C[2])
C2C2C2 = direct(V4, C[2])
C3C3 = direct(C[3], C[3])
S3C2 = direct(S3, C[2])
S3C4 = direct(S3, C[4])
DIC3 = semidirect_cyclic(3, 4, 2)
SD16 = semidirect_cyclic(8, 2, 3)
M16 = semidirect_cyclic(8, 2, 5)
C4C4 = semidirect_cyclic(4, 4, 3)

BATCH = {"C1": C[1], "C2": C[2], "C3": C[3], "C4": C[4], "C5": C[5], "C6": C[6], "C7": C[7], "C8": C[8],
         "C9": C[9], "C12": C[12], "V4": V4, "S3": S3, "D4": D4, "Q8": Q8, "C4xC2": C4C2,
         "C2^3": C2C2C2, "C3xC3": C3C3, "D5": D5, "D6": D6, "A4": A4, "S3xC2": S3C2, "Dic3": DIC3,
         "D8": D8, "SD16": SD16, "M16": M16, "C4:C4": C4C4, "S4": S4, "S3xC4": S3C4}
ENDS = {name: G.endomorphisms() for name, G in BATCH.items()}
NORMAL = {name: [f for f in ENDS[name] if is_normal_endo(BATCH[name], f)] for name in BATCH}
INDEC = {name for name, G in BATCH.items() if G.indecomposable()}
for name, G in BATCH.items():
    assert all(is_hom(G, f) for f in ENDS[name]) if len(G) <= 12 else True


def done(unit, note=""):
    print("ok " + unit + (" (" + note + ")" if note else ""))


# --- grp.series.pair-a-matrix-and-squaring-on-c12 -------------------------------------

def rank(rows):
    m = [[Fraction(x) for x in row] for row in rows]
    rk, col = 0, 0
    while rk < len(m) and col < len(m[0]):
        piv = next((i for i in range(rk, len(m)) if m[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(len(m)):
            if i != rk and m[i][col] != 0:
                c = m[i][col] / m[rk][col]
                m[i] = [a - c * b for a, b in zip(m[i], m[rk])]
        rk, col = rk + 1, col + 1
    return rk


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def apply(A, v):
    return [sum(A[i][k] * v[k] for k in range(len(v))) for i in range(len(A))]


def columns(A):
    return [list(c) for c in zip(*A)]


def in_span(v, vectors):
    return rank(vectors + [v]) == rank(vectors)


T = [[2, 0, 0], [0, 0, 1], [0, 0, 0]]
T2 = matmul(T, T)
T3 = matmul(T2, T)
e1, e2, e3 = [1, 0, 0], [0, 1, 0], [0, 0, 1]
assert apply(T, e1) == [2, 0, 0] and apply(T, e2) == [0, 0, 0] and apply(T, e3) == e2
assert rank(T) == 2 and in_span(e1, columns(T)) and in_span(e2, columns(T)) and apply(T, e2) == [0, 0, 0]
assert T2 == [[4, 0, 0], [0, 0, 0], [0, 0, 0]] and rank(T2) == 1 and rank(T3) == 1
assert apply(T2, e2) == [0, 0, 0] and apply(T2, e3) == [0, 0, 0]
assert apply(T3, e2) == [0, 0, 0] and apply(T3, e3) == [0, 0, 0] and apply(T3, e1) == [8, 0, 0]
G = C[12]
g = G.gens[0]
sq = {x: mul(x, x) for x in G.elems}
assert is_hom(G, sq)
assert image(sq) == generate([power(g, 2)], 12) and len(image(sq)) == 6
assert kernel(G, sq) == frozenset([G.e, power(g, 6)]) and power(g, 6) in image(sq)
f4 = iterate(G, sq, 2)
assert all(f4[x] == power(x, 4) for x in G.elems)
H, K = image(f4), kernel(G, f4)
assert H == frozenset([G.e, power(g, 4), power(g, 8)]) and K == generate([power(g, 3)], 12) and len(K) == 4
assert len(H & K) == 1 and product_set(H, K) == G.elems
assert sq[power(g, 4)] == power(g, 8) and sq[power(g, 8)] == power(g, 4)
assert sq[power(g, 3)] == power(g, 6) and sq[power(g, 6)] == G.e
assert stable_index(G, sq) == 2
done("grp.series.pair-a-matrix-and-squaring-on-c12")

# --- grp.series.eg-power-maps-on-cyclic-groups, x.grp.series.fitting-lemma.01 --------


def cyclic_fitting(n, k):
    """(least n0, order of stable image, order of stable kernel) for x -> x^k on C_n, by brute force."""
    G = cyclic(n)
    f = {x: power(x, k) for x in G.elems}
    assert is_hom(G, f) and is_normal_endo(G, f)
    m = stable_index(G, f)
    fm = iterate(G, f, m)
    H, K = image(fm), kernel(G, fm)
    assert len(H & K) == 1 and product_set(H, K) == G.elems
    return m, len(H), len(K)


def predicted(n, k):
    n2 = n
    while gcd(n2, k) > 1:
        n2 //= gcd(n2, k)
    n1 = n // n2
    m = 0
    while gcd(k ** m, n) != n1:
        m += 1
    return m, n2, n1


table = {(12, 2): (2, 3, 4), (12, 3): (1, 4, 3), (12, 6): (2, 1, 12), (12, 5): (0, 12, 1), (8, 2): (3, 1, 8),
         (18, 3): (2, 2, 9), (20, 4): (1, 5, 4), (24, 6): (3, 1, 24)}
for (n, k), ans in table.items():
    assert cyclic_fitting(n, k) == ans == predicted(n, k), (n, k, cyclic_fitting(n, k))
for n in range(1, 41):
    for k in range(0, n + 1):
        assert cyclic_fitting(n, k) == predicted(n, k)
done("grp.series.eg-power-maps-on-cyclic-groups", "table, and the general rule for n <= 40")
ex1 = {(12, 3): (1, 4, 3), (60, 6): (2, 5, 12), (72, 2): (3, 9, 8), (36, 6): (2, 1, 36), (35, 6): (0, 35, 1)}
for (n, k), ans in ex1.items():
    assert cyclic_fitting(n, k) == ans, (n, k, cyclic_fitting(n, k))
done("x.grp.series.fitting-lemma.01")

# --- grp.series.eg-normal-endomorphisms-of-small-groups, x.grp.series.fitting-lemma.05
counts = {name: (len(ENDS[name]), len(NORMAL[name])) for name in BATCH}
assert counts["S3"] == (10, 2) and counts["V4"] == (16, 16)
assert counts["D4"] == (36, 8) and counts["Q8"] == (28, 8)
assert counts["A4"][1] == 2 and counts["S4"][1] == 2 and counts["D5"][1] == 2
for name in ("S3", "A4", "S4", "D5"):
    G = BATCH[name]
    assert all(is_zero(G, f) or all(f[x] == x for x in G.elems) for f in NORMAL[name])


def central_homs(name):
    G = BATCH[name]
    Z = G.centre()
    return [f for f in ENDS[name] if image(f) <= Z]


for name in ("D4", "Q8"):
    G = BATCH[name]
    zs = central_homs(name)
    assert len(zs) == 4
    family = zs + [pointwise({x: x for x in G.elems}, z) for z in zs]
    assert len({tuple(sorted(f.items())) for f in family}) == 8
    assert {tuple(sorted(f.items())) for f in family} == {tuple(sorted(f.items())) for f in NORMAL[name]}
    assert sum(1 for f in NORMAL[name] if is_bijective(f)) == 4
    assert sum(1 for f in NORMAL[name] if is_nilpotent(G, f)) == 4
    assert len(G.centre()) == 2
done("grp.series.eg-normal-endomorphisms-of-small-groups")
done("x.grp.series.fitting-lemma.05")

# --- grp.series.normal-endomorphism-properties (instances) ---------------------------
for name, G in BATCH.items():
    for f in NORMAL[name]:
        assert G.is_normal(image(f)) and G.is_normal(kernel(G, f))
        cent = frozenset(c for c in G.elems if all(mul(c, y) == mul(y, c) for y in image(f)))
        assert all(mul(inv(x), f[x]) in cent for x in G.elems)
        Z = G.centre()
        assert all(f[z] in Z for z in Z)
        if is_bijective(f):
            finv = {v: k for k, v in f.items()}
            assert is_normal_endo(G, finv)
            assert all(mul(inv(x), f[x]) in Z for x in G.elems)
    if len(NORMAL[name]) <= 40:
        for f in NORMAL[name]:
            for h in NORMAL[name]:
                assert is_normal_endo(G, compose(f, h))
    # the converse: an endomorphism with g^-1 f(g) centralising im f is normal
    for f in ENDS[name]:
        cent = frozenset(c for c in G.elems if all(mul(c, y) == mul(y, c) for y in image(f)))
        assert is_normal_endo(G, f) == all(mul(inv(x), f[x]) in cent for x in G.elems)
    # normal automorphisms are exactly the automorphisms inducing the identity on G/Z(G)
    Z = G.centre()
    for f in ENDS[name]:
        if is_bijective(f):
            assert is_normal_endo(G, f) == all(mul(inv(x), f[x]) in Z for x in G.elems)
print("tested on instances: grp.series.normal-endomorphism-properties, x.grp.series.fitting-lemma.04 (%d groups)" % len(BATCH))

# --- grp.series.endomorphism-chains-stabilise, grp.series.fitting-lemma (instances) ---
for name, G in BATCH.items():
    for f in ENDS[name]:
        n = stable_index(G, f)
        fn = iterate(G, f, n)
        H, K = image(fn), kernel(G, fn)
        # any endomorphism of a finite group: a semidirect decomposition
        assert len(H & K) == 1 and product_set(K, H) == G.elems and G.is_normal(K)
        assert len(H) * len(K) == len(G)
        assert frozenset(f[h] for h in H) == H and all(f[k] in K for k in K)
        assert all(iterate(G, f, n)[k] == G.e for k in K)
        for m in (n + 1, n + 2):
            fm = iterate(G, f, m)
            assert image(fm) == H and kernel(G, fm) == K
        if is_normal_endo(G, f):
            assert G.is_normal(H)
            for j in range(n + 2):
                fj = iterate(G, f, j)
                assert G.is_normal(image(fj)) and G.is_normal(kernel(G, fj))
        if name in INDEC and is_normal_endo(G, f):
            assert is_nilpotent(G, f) or is_bijective(f)
            assert not (is_nilpotent(G, f) and is_bijective(f))
print("tested on instances: grp.series.endomorphism-chains-stabilise, grp.series.fitting-lemma, "
      "grp.series.indecomposable-normal-endomorphisms, x.grp.series.fitting-lemma.08 (all endomorphisms of %d groups)" % len(BATCH))
assert INDEC == {"C2", "C3", "C4", "C5", "C7", "C8", "C9", "S3", "D4", "Q8", "D5", "A4", "Dic3", "D8", "SD16",
                 "M16", "C4:C4", "S4"}, sorted(INDEC)
# the converse of the dichotomy: a decomposable group has a normal endomorphism that is neither
for name, G in BATCH.items():
    if len(G) > 1 and name not in INDEC:
        assert any(not is_nilpotent(G, f) and not is_bijective(f) for f in NORMAL[name])

# --- grp.series.sum-of-endomorphisms (instances) -------------------------------------
for name in ("C4", "C6", "V4", "S3", "D4", "Q8", "C4xC2", "A4", "S3xC2"):
    G = BATCH[name]
    for f in ENDS[name]:
        for h in ENDS[name]:
            assert is_hom(G, pointwise(f, h)) == images_commute(f, h)
            if images_commute(f, h) and is_normal_endo(G, f) and is_normal_endo(G, h):
                assert is_normal_endo(G, pointwise(f, h))
print("tested on instances: grp.series.sum-of-endomorphisms (all pairs of endomorphisms of 9 groups)")

# --- grp.series.sum-of-nilpotent-normal-endomorphisms (instances) --------------------
pairs = 0
for name in sorted(INDEC):
    G = BATCH[name]
    nil = [f for f in NORMAL[name] if is_nilpotent(G, f)]
    aut = [f for f in NORMAL[name] if is_bijective(f)]
    for f in nil:
        for h in nil:
            if images_commute(f, h):
                pairs += 1
                assert is_nilpotent(G, pointwise(f, h))
        # x.grp.series.fitting-lemma.13: nilpotent + automorphism is an automorphism
        for a in aut:
            if images_commute(f, a):
                assert is_bijective(pointwise(f, a))
print("tested on instances: grp.series.sum-of-nilpotent-normal-endomorphisms, x.grp.series.fitting-lemma.13 "
      "(%d pairs in %d indecomposable groups)" % (pairs, len(INDEC)))
# search: nilpotent endomorphisms, not both normal, with commuting images and a sum that is not nilpotent
witnesses = []
for name in sorted(INDEC):
    G = BATCH[name]
    nil = [f for f in ENDS[name] if is_nilpotent(G, f)]
    for f in nil:
        for h in nil:
            if images_commute(f, h) and not is_nilpotent(G, pointwise(f, h)):
                witnesses.append(name)
print("search for a sum of nilpotent endomorphisms (not both normal) of an indecomposable group that is not "
      "nilpotent: found in", sorted(set(witnesses)))

# --- false statements ----------------------------------------------------------------
# grp.series.false-fitting-for-arbitrary-endomorphisms and grp.series.eg-retraction-of-s3
t = (1, 0, 2)
A3 = generate([(1, 2, 0)], 3)
ret = {x: (S3.e if x in A3 else t) for x in S3.elems}
assert is_hom(S3, ret) and compose(ret, ret) == ret
assert kernel(S3, ret) == A3 and image(ret) == frozenset([S3.e, t])
assert not S3.is_normal(image(ret)) and not is_normal_endo(S3, ret)
assert not is_nilpotent(S3, ret) and not is_bijective(ret) and S3.indecomposable()
c = (1, 2, 0)
assert ret[mul(mul(c, t), inv(c))] == t and mul(mul(c, t), inv(c)) != t
done("grp.series.false-fitting-for-arbitrary-endomorphisms")
done("grp.series.eg-retraction-of-s3")
# grp.series.false-sum-of-endomorphisms-is-an-endomorphism
sq3 = {x: mul(x, x) for x in S3.elems}
assert not is_hom(S3, sq3)
a_, b_ = (1, 0, 2), (0, 2, 1)
assert sq3[mul(a_, b_)] != mul(sq3[a_], sq3[b_]) and sq3[a_] == S3.e and sq3[b_] == S3.e and order(mul(a_, b_)) == 3
done("grp.series.false-sum-of-endomorphisms-is-an-endomorphism")
# grp.series.false-nilpotent-normal-endomorphism-is-trivial, false-image-...-direct-factor
G = C[4]
g = G.gens[0]
sq = {x: mul(x, x) for x in G.elems}
assert is_hom(G, sq) and not is_zero(G, sq) and is_zero(G, compose(sq, sq)) and G.indecomposable()
assert image(sq) == kernel(G, sq) == frozenset([G.e, power(g, 2)])
assert len(G.normal_subgroups()) == 3
done("grp.series.false-nilpotent-normal-endomorphism-is-trivial")
done("grp.series.false-image-of-a-normal-endomorphism-is-a-direct-factor")
# grp.series.false-sum-of-nilpotent-endomorphisms-is-nilpotent: V_4 = <a> x <b>
a, b = V4.gens
f = {V4.e: V4.e, a: V4.e, b: a, mul(a, b): a}
h = {V4.e: V4.e, a: b, b: V4.e, mul(a, b): b}
assert is_hom(V4, f) and is_hom(V4, h) and is_zero(V4, compose(f, f)) and is_zero(V4, compose(h, h))
s = pointwise(f, h)
assert s[a] == b and s[b] == a and is_bijective(s) and is_hom(V4, s) and not V4.indecomposable()
assert compose(f, h)[a] == a and compose(h, f)[a] == V4.e
assert not any(len(BATCH[nm]) < 4 and any(is_nilpotent(BATCH[nm], u) and not is_zero(BATCH[nm], u) for u in ENDS[nm])
               for nm in ("C1", "C2", "C3"))
done("grp.series.false-sum-of-nilpotent-endomorphisms-is-nilpotent")

# --- grp.series.eg-projections-and-their-sum -----------------------------------------
G = S3C2
left = frozenset(x for x in G.elems if x[3:] == (3, 4))
right = frozenset(x for x in G.elems if x[:3] == (0, 1, 2))
assert len(left) == 6 and len(right) == 2
p = {x: x[:3] + (3, 4) for x in G.elems}
q = {x: (0, 1, 2) + x[3:] for x in G.elems}
for u in (p, q):
    assert is_hom(G, u) and is_normal_endo(G, u) and compose(u, u) == u
    assert not is_nilpotent(G, u) and not is_bijective(u)
assert is_zero(G, compose(p, q)) and is_zero(G, compose(q, p)) and images_commute(p, q)
assert pointwise(p, q) == {x: x for x in G.elems}
done("grp.series.eg-projections-and-their-sum")

# --- grp.series.eg-central-homomorphism-added-to-the-identity ------------------------
for name in ("D4", "Q8", "C4xC2", "S3xC2", "D6", "Dic3", "D8", "S3xC4"):
    G = BATCH[name]
    for z in central_homs(name):
        one_plus_z = pointwise({x: x for x in G.elems}, z)
        assert is_hom(G, one_plus_z) and is_normal_endo(G, one_plus_z) and is_normal_endo(G, z)
        assert kernel(G, one_plus_z) <= G.centre()
G = C[2]
assert is_zero(G, pointwise({x: x for x in G.elems}, {x: x for x in G.elems}))
rr2 = mul(r4, r4)
zr = next(z for z in central_homs("D4") if z[r4] == D4.e and z[s4] == rr2)
assert kernel(D4, zr) == generate([r4], 4)
az = pointwise({x: x for x in D4.elems}, zr)
assert az[r4] == r4 and az[s4] == mul(s4, rr2) and is_bijective(az) and is_normal_endo(D4, az)
done("grp.series.eg-central-homomorphism-added-to-the-identity")

# --- grp.series.eg-fitting-factor-that-is-a-twisted-copy-of-s3 -----------------------
G = S3C4
cgen = (0, 1, 2, 4, 5, 6, 3)
assert cgen in G.elems and order(cgen) == 4


def sign3(x):
    return 0 if x[:3] in A3 else 1


def cpart(x):
    j = 0
    while power(cgen, j)[3:] != x[3:]:
        j += 1
    return j


phi = {x: mul(x[:3] + (3, 4, 5, 6), power(cgen, (2 * cpart(x) + 2 * sign3(x)) % 4)) for x in G.elems}
assert is_hom(G, phi) and is_normal_endo(G, phi)
assert len(image(phi)) == 12 and kernel(G, phi) == frozenset([G.e, power(cgen, 2)])
assert kernel(G, phi) <= image(phi)
phi2 = iterate(G, phi, 2)
assert stable_index(G, phi) == 2
H, K = image(phi2), kernel(G, phi2)
assert K == generate([cgen], 7) and len(H) == 6
assert H == frozenset(mul(x[:3] + (3, 4, 5, 6), power(cgen, 2 * sign3(x))) for x in G.elems)
assert H != frozenset(x for x in G.elems if x[3:] == (3, 4, 5, 6))
assert len(H & K) == 1 and product_set(H, K) == G.elems and G.is_normal(H)
assert sorted(order(x) for x in H) == [1, 2, 2, 2, 3, 3]
assert all(phi[x] == x for x in H)
done("grp.series.eg-fitting-factor-that-is-a-twisted-copy-of-s3")

# --- grp.series.eg-fitting-decomposition-of-two-matrices, x.grp.series.fitting-lemma.12
A = [[1, 1, 0], [0, 1, 0], [0, 0, 0]]
assert rank(A) == 2 and rank(matmul(A, A)) == 2 and apply(A, e3) == [0, 0, 0]
assert in_span(e1, columns(A)) and in_span(e2, columns(A)) and not in_span(e3, columns(A))
N3 = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]
N3_2 = matmul(N3, N3)
assert (rank(N3), rank(N3_2), rank(matmul(N3_2, N3))) == (2, 1, 0)
B = [[-1, -2, -1], [2, 2, 2], [1, 2, 1]]
B2 = matmul(B, B)
B3 = matmul(B2, B)
assert B2 == [[-4, -4, -4], [4, 4, 4], [4, 4, 4]]
assert (rank(B), rank(B2), rank(B3)) == (2, 1, 1)
assert apply(B, [1, 0, -1]) == [0, 0, 0] and in_span([1, 0, -1], columns(B))
v = [-1, 1, 1]
assert in_span(v, columns(B2)) and apply(B, v) == [-2, 2, 2]
assert apply(B2, [1, -1, 0]) == [0, 0, 0] and apply(B2, [1, 0, -1]) == [0, 0, 0]
assert apply(B, [1, -1, 0]) == [1, 0, -1]
assert rank([v, [1, -1, 0], [1, 0, -1]]) == 3
assert B3 == [[2 * x for x in row] for row in B2]
# trace 2 and the characteristic polynomial x^2 (x - 2): B^3 = 2 B^2
assert B[0][0] + B[1][1] + B[2][2] == 2
done("grp.series.eg-fitting-decomposition-of-two-matrices")
done("x.grp.series.fitting-lemma.12")

# --- x.grp.series.fitting-lemma.03 (true or false) -----------------------------------
conj_t = {x: mul(mul(t, x), inv(t)) for x in S3.elems}
assert is_hom(S3, conj_t) and S3.is_normal(image(conj_t)) and not is_normal_endo(S3, conj_t)
swap = {V4.e: V4.e, a: b, b: a, mul(a, b): mul(a, b)}
assert is_hom(V4, swap) and is_normal_endo(V4, swap) and swap[a] not in frozenset([V4.e, a])
for name in ("D4", "Q8", "C4xC2", "S3xC2", "D6", "A4"):
    G = BATCH[name]
    for f in NORMAL[name]:
        for N in G.normal_subgroups():
            if all(f[x] in N for x in N):
                assert all(f[mul(mul(g_, x), inv(g_))] == mul(mul(g_, f[x]), inv(g_)) for g_ in N for x in N)
            assert G.is_normal(frozenset(f[x] for x in N))
S3S3 = direct(S3, S3)
assert len(S3S3.centre()) == 1
proj = {x: x[:3] + (3, 4, 5) for x in S3S3.elems}
assert is_hom(S3S3, proj) and is_normal_endo(S3S3, proj) and not is_zero(S3S3, proj) and not is_bijective(proj)
done("x.grp.series.fitting-lemma.03")

# --- x.grp.series.fitting-lemma.07: n = 1 serves for the retraction of S_3 -----------
assert stable_index(S3, ret) == 1
done("x.grp.series.fitting-lemma.07")

# --- x.grp.series.fitting-lemma.13 (b): nilpotent plus automorphism in V_4 -----------
ff = {V4.e: V4.e, a: V4.e, b: a, mul(a, b): a}
tot = pointwise(ff, swap)
assert is_zero(V4, compose(ff, ff)) and is_bijective(swap) and tot[a] == b and tot[b] == V4.e and not is_bijective(tot)
back = compose(ff, swap)
assert back[a] == a and back[b] == V4.e
done("x.grp.series.fitting-lemma.13", "the witness of (b); (a) is tested above on instances")

# --- x.grp.series.fitting-lemma.08: a nilpotent endomorphism of D_4 that is not normal
r, s_ = r4, s4
r2 = mul(r, r)
u = None
for f in ENDS["D4"]:
    if f[r] == s_ and f[s_] == r2:
        u = f
assert u is not None and not is_normal_endo(D4, u)
assert image(u) == generate([s_, r2], 4) and kernel(D4, u) == frozenset([D4.e, r2])
u2 = compose(u, u)
assert image(u2) == frozenset([D4.e, r2]) and kernel(D4, u2) == generate([r2, s_], 4)
assert is_zero(D4, compose(u2, u)) and not image(u) <= D4.centre()
assert not D4.is_normal(frozenset([D4.e, s_]))
done("x.grp.series.fitting-lemma.08")

# --- x.grp.series.fitting-lemma.09: least order with three strict steps is 8 ---------
for name in ("C1", "C2", "C3", "C4", "C5", "C6", "C7", "V4", "S3"):
    assert all(stable_index(BATCH[name], f) <= 2 for f in ENDS[name])
G = C[8]
sq = {x: mul(x, x) for x in G.elems}
assert stable_index(G, sq) == 3
assert [len(kernel(G, iterate(G, sq, j))) for j in range(5)] == [1, 2, 4, 8, 8]
done("x.grp.series.fitting-lemma.09")

# --- x.grp.series.fitting-lemma.10: endomorphisms of C_(p^k) -------------------------
for n, p in ((4, 2), (8, 2), (9, 3), (5, 5), (7, 7)):
    G = C[n]
    assert len(ENDS["C%d" % n]) == n
    for f in ENDS["C%d" % n]:
        m = next(m for m in range(n) if all(f[x] == power(x, m) for x in G.elems))
        assert is_nilpotent(G, f) == (m % p == 0) and is_bijective(f) == (m % p != 0)
G = C[6]
g = G.gens[0]
mu3 = {x: power(x, 3) for x in G.elems}
assert is_hom(G, mu3) and image(mu3) == frozenset([G.e, power(g, 3)]) and compose(mu3, mu3) == mu3
assert not is_nilpotent(G, mu3) and not is_bijective(mu3) and not G.indecomposable()
done("x.grp.series.fitting-lemma.10")

# --- x.grp.series.fitting-lemma.14: multiplication by a prime on a finite abelian group
for name, G in (("C12", C[12]), ("C4xC2", C4C2), ("C6", C[6]), ("C3xC3", C3C3), ("C4xC6", direct(C[4], C[6])),
                ("C2xC18", direct(C[2], direct(C[2], C[9])))):
    for p in (2, 3, 5):
        f = {x: power(x, p) for x in G.elems}
        n = stable_index(G, f)
        fn = iterate(G, f, n)
        ppart = frozenset(x for x in G.elems if order(x) in (p ** j for j in range(8)))
        rest = frozenset(x for x in G.elems if order(x) % p != 0)
        assert kernel(G, fn) == ppart and image(fn) == rest
        expo = max(order(x) for x in ppart)
        assert p ** n == expo
done("x.grp.series.fitting-lemma.14", "six abelian groups, p = 2, 3, 5")

# --- x.grp.series.fitting-lemma.15: commutators and normal endomorphisms (instances) --
for name, G in BATCH.items():
    D = G.derived()
    Z = G.centre()
    for f in NORMAL[name]:
        for x in G.elems:
            for y in G.elems:
                cxy = mul(mul(x, y), mul(inv(x), inv(y)))
                c1 = mul(mul(x, f[y]), mul(inv(x), inv(f[y])))
                c2 = mul(mul(f[x], y), mul(inv(f[x]), inv(y)))
                assert f[cxy] == c1 == c2
        assert all(f[f[d]] == f[d] for d in D)
        if is_nilpotent(G, f):
            assert image(f) <= Z and D <= kernel(G, f)
for n_, G in ((3, S3), (4, S4)):
    assert len(G.centre()) == 1
assert len(NORMAL["S3"]) == 2 and len(NORMAL["S4"]) == 2
print("tested on instances: x.grp.series.fitting-lemma.15 (%d groups)" % len(BATCH))

# --- x.grp.series.fitting-lemma.16: End(V_4) -----------------------------------------
E = ENDS["V4"]
assert len(E) == 16
assert sum(1 for f in E if is_bijective(f)) == 6
assert sum(1 for f in E if is_nilpotent(V4, f)) == 4
assert sum(1 for f in E if compose(f, f) == f) == 8
assert sum(1 for f in E if not is_bijective(f) and not is_nilpotent(V4, f)) == 6
nilV = [f for f in E if is_nilpotent(V4, f) and not is_zero(V4, f)]
assert len(nilV) == 3
bad = sum(1 for f in nilV for h in nilV if f != h and is_bijective(pointwise(f, h)))
assert bad == 6
assert all(is_zero(V4, compose(f, f)) for f in nilV)
done("x.grp.series.fitting-lemma.16")
print("all checks passed")
