"""Checks of the concrete claims in 11-subgroup-lattice.md.

Run from the cluster directory: python3 checks/subgroup_lattice.py
Plain Python; no third-party packages. Finite groups are built as permutation groups
on 0, 1, ..., n-1: a permutation is a tuple p with p[i] the image of i, and products
are taken right to left, as in the lesson: (a b)(i) = a(b(i)). Points are numbered
from 0 here and from 1 in the lesson. Abstract groups (Q_8, groups of order 16 and 27)
are turned into permutation groups by their action on themselves by left multiplication.
"""
from itertools import combinations, permutations, product
from math import gcd


def done(unit):
    print("ok", unit)


# --- permutation groups ----------------------------------------------------------------

def mul(a, b):
    return tuple(a[b[i]] for i in range(len(a)))


def identity(n):
    return tuple(range(n))


def inv(g):
    out = [0] * len(g)
    for i, x in enumerate(g):
        out[x] = i
    return tuple(out)


def cyc(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x] = c[(i + 1) % len(c)]
    return tuple(p)


def pw(g, k):
    out = identity(len(g))
    for _ in range(k):
        out = mul(g, out)
    return out


def closure(gens, n):
    group = {identity(n)}
    frontier = [identity(n)]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                k = mul(h, g)
                if k not in group:
                    group.add(k)
                    new.append(k)
        frontier = new
    return frozenset(group)


def degree(G):
    return len(next(iter(G)))


def subgroups(G):
    """Every subgroup of the finite group G: close the cyclic subgroups under joins.

    Every subgroup of a finite group is the join of the cyclic subgroups it contains,
    so joining one cyclic subgroup at a time reaches all of them.
    """
    n = degree(G)
    cyclic = {closure([g], n) for g in G}
    subs = set(cyclic)
    frontier = list(subs)
    while frontier:
        new = []
        for H in frontier:
            for C in cyclic:
                if not C <= H:
                    J = closure(list(H | C), n)
                    if J not in subs:
                        subs.add(J)
                        new.append(J)
        frontier = new
    return sorted(subs, key=lambda H: (len(H), sorted(H)))


def join(H, K):
    return closure(list(H | K), degree(H))


def prod_set(H, K):
    return frozenset(mul(h, k) for h in H for k in K)


def conj(g, H):
    return frozenset(mul(mul(g, h), inv(g)) for h in H)


def is_normal(H, G):
    return all(conj(g, H) == H for g in G)


def normalises(H, K):
    return all(conj(h, K) == K for h in H)


def is_abelian(H):
    return all(mul(a, b) == mul(b, a) for a in H for b in H)


def is_cyclic(H):
    return any(closure([g], degree(H)) == H for g in H)


def conj_classes(subs, G):
    seen, out = set(), []
    for H in subs:
        if H not in seen:
            c = {conj(g, H) for g in G}
            seen |= c
            out.append(c)
    return out


def covers(subs):
    """Pairs (H, K) with K covering H in Sub(G)."""
    return {(H, K) for H in subs for K in subs
            if H < K and not any(H < L < K for L in subs)}


def cyclic_group(n):
    return closure([cyc(n, tuple(range(n)))], n)


def dihedral(n):
    """D_n, of order 2n, on the vertices 0, ..., n-1 of a regular n-gon (n >= 3)."""
    r = tuple((i + 1) % n for i in range(n))
    s = tuple((-i) % n for i in range(n))
    return closure([r, s], n), r, s


def direct(G, H):
    """G x H acting on the disjoint union of their point sets."""
    m, k = degree(G), degree(H)
    return frozenset(tuple(list(g) + [m + x for x in h]) for g in G for h in H)


def coords(L, m):
    """For a subgroup of a direct product on m + k points: its set of pairs (g, h)."""
    return {(g[:m], tuple(x - m for x in g[m:])) for g in L}


def cayley(elts, op):
    idx = {x: i for i, x in enumerate(elts)}
    return frozenset(tuple(idx[op(g, x)] for x in elts) for g in elts), idx


def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i not in seen:
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j = p[j]
                length += 1
            s *= (-1) ** (length - 1)
    return s


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


# --- the groups of the lesson ------------------------------------------------------------

E3 = closure([], 3)
S3 = closure([cyc(3, (0, 1)), cyc(3, (0, 1, 2))], 3)
T12, T13, T23 = (closure([cyc(3, c)], 3) for c in [(0, 1), (0, 2), (1, 2)])
A3 = closure([cyc(3, (0, 1, 2))], 3)

va, vb = cyc(4, (0, 1), (2, 3)), cyc(4, (0, 2), (1, 3))
vab = mul(va, vb)
V4 = closure([va, vb], 4)
E4 = closure([], 4)
Va, Vb, Vab = closure([va], 4), closure([vb], 4), closure([vab], 4)

r, s = cyc(4, (0, 1, 2, 3)), cyc(4, (1, 3))       # r = (1 2 3 4), s = (2 4), s r s = r^-1
D4 = closure([r, s], 4)
r2 = pw(r, 2)
Z_D4 = closure([r2], 4)
R4 = closure([r], 4)
K1 = closure([s, r2], 4)
K2 = closure([mul(r, s), r2], 4)

S4 = closure([cyc(4, (0, 1)), cyc(4, (0, 1, 2, 3))], 4)
A4 = frozenset(g for g in S4 if sign(g) == 1)
V4n = V4                                          # the normal four-group of S_4 and A_4

QUNITS = "1ijk"
QTAB = {("1", x): (1, x) for x in QUNITS}
QTAB.update({(x, "1"): (1, x) for x in QUNITS})
QTAB.update({("i", "i"): (-1, "1"), ("j", "j"): (-1, "1"), ("k", "k"): (-1, "1"),
             ("i", "j"): (1, "k"), ("j", "k"): (1, "i"), ("k", "i"): (1, "j"),
             ("j", "i"): (-1, "k"), ("k", "j"): (-1, "i"), ("i", "k"): (-1, "j")})


def qmul(a, b):
    sg, u = QTAB[(a[1], b[1])]
    return (a[0] * b[0] * sg, u)


Q8, QIDX = cayley([(e, u) for e in (1, -1) for u in QUNITS], qmul)


def qsub(*names):
    gens = [next(g for g in Q8 if g[QIDX[(1, "1")]] == QIDX[x]) for x in names]
    return closure(gens, 8)


def q(e, u):
    return next(g for g in Q8 if g[QIDX[(1, "1")]] == QIDX[(e, u)])


Z_Q8 = closure([q(-1, "1")], 8)

ALL = {
    "C12": cyclic_group(12), "V4": V4, "S3": S3, "C4xC2": direct(cyclic_group(4), cyclic_group(2)),
    "D4": D4, "Q8": Q8, "A4": A4, "S4": S4,
}
SUB = {name: subgroups(G) for name, G in ALL.items()}
NOR = {name: [H for H in SUB[name] if is_normal(H, ALL[name])] for name in ALL}


# --- grp.order.pair-joins-in-v4-and-s3 ---------------------------------------------------
assert set(SUB["V4"]) == {E4, Va, Vb, Vab, V4}
for H, K in combinations([Va, Vb, Vab], 2):
    assert H & K == E4 and join(H, K) == V4 and prod_set(H, K) == V4 == prod_set(K, H)
assert len(prod_set(Va, Vb)) == 4
assert set(SUB["S3"]) == {E3, T12, T13, T23, A3, S3}
assert join(T12, T13) == S3 and len(prod_set(T12, T13)) == 4
t12, t13, t23 = cyc(3, (0, 1)), cyc(3, (0, 2)), cyc(3, (1, 2))
c123, c132 = cyc(3, (0, 1, 2)), cyc(3, (0, 2, 1))
assert mul(t12, t13) == c132 and mul(t13, t12) == c123
assert prod_set(T12, T13) == {identity(3), t12, t13, c132}
assert prod_set(T13, T12) == {identity(3), t12, t13, c123}
assert S3 - prod_set(T12, T13) == {c123, t23}
assert mul(mul(t12, t13), t12) == t23            # (1 2)(1 3)(1 2) = (2 3), a word of length three
assert mul(c132, c132) == c123                   # (1 3 2)^2 = (1 2 3): HK is not closed
assert 6 % 4 != 0                                # 4 does not divide 6
done("grp.order.pair-joins-in-v4-and-s3")


# --- grp.order.join-of-subgroups: words in two subgroups ------------------------------------
# In S_3 the alternating words h1 k1 ... hn kn reach the join only at length n = 2.
def alternating_words(H, K, n):
    out = {identity(degree(H))}
    for _ in range(n):
        out = {mul(mul(w, h), k) for w in out for h in H for k in K}
    return frozenset(out)


assert alternating_words(T12, T13, 1) == prod_set(T12, T13) != S3
assert alternating_words(T12, T13, 2) == S3
for name, G in ALL.items():
    for H, K in combinations(SUB[name], 2):
        J = join(H, K)
        assert (prod_set(H, K) == J) == (prod_set(H, K) == prod_set(K, H))
        if normalises(H, K) or normalises(K, H):
            assert prod_set(H, K) == J
done("grp.order.join-of-subgroups (instances in the eight groups of the examples)")


# --- grp.order.normal-subgroup-lattice: instances ---------------------------------------------
for name, G in ALL.items():
    N = NOR[name]
    for M, L in combinations(N, 2):
        assert M & L in N and join(M, L) in N and join(M, L) == prod_set(M, L)
done("grp.order.normal-subgroup-lattice (instances in the eight groups of the examples)")


# --- grp.order.eg-subgroup-lattices-of-small-groups ---------------------------------------------
table = {"C12": (6, 6), "V4": (5, 5), "S3": (6, 3), "C4xC2": (8, 8), "D4": (10, 6), "Q8": (6, 6),
         "A4": (10, 3)}
for name, (ns, nn) in table.items():
    assert (len(SUB[name]), len(NOR[name])) == (ns, nn), name
# orders of the subgroups
assert sorted(len(H) for H in SUB["C4xC2"]) == [1, 2, 2, 2, 4, 4, 4, 8]
assert sorted(len(H) for H in SUB["A4"]) == [1, 2, 2, 2, 3, 3, 3, 3, 4, 12]
assert sorted(len(H) for H in SUB["D4"]) == [1, 2, 2, 2, 2, 2, 4, 4, 4, 8]
# the covering table of Sub(D_4)
SUBD4 = SUB["D4"]
named = {"1": E4, "Z": Z_D4, "<s>": closure([s], 4), "<r2s>": closure([mul(r2, s)], 4),
         "<rs>": closure([mul(r, s)], 4), "<r3s>": closure([mul(pw(r, 3), s)], 4),
         "<r>": R4, "K1": K1, "K2": K2, "D4": D4}
assert set(named.values()) == set(SUBD4)
lower_covers = {"D4": {"<r>", "K1", "K2"}, "<r>": {"Z"}, "K1": {"Z", "<s>", "<r2s>"},
                "K2": {"Z", "<rs>", "<r3s>"}, "Z": {"1"}, "<s>": {"1"}, "<r2s>": {"1"},
                "<rs>": {"1"}, "<r3s>": {"1"}, "1": set()}
cov = covers(SUBD4)
for top, below in lower_covers.items():
    assert {x for x in named if (named[x], named[top]) in cov} == below, top
assert {x for x in named if is_normal(named[x], D4)} == {"1", "Z", "<r>", "K1", "K2", "D4"}
# the covering table of Sub(A_4)
c = lambda *cs: cyc(4, *cs)
A4named = {"1": E4, "<(12)(34)>": closure([c((0, 1), (2, 3))], 4), "<(13)(24)>": closure([c((0, 2), (1, 3))], 4),
           "<(14)(23)>": closure([c((0, 3), (1, 2))], 4), "<(123)>": closure([c((0, 1, 2))], 4),
           "<(124)>": closure([c((0, 1, 3))], 4), "<(134)>": closure([c((0, 2, 3))], 4),
           "<(234)>": closure([c((1, 2, 3))], 4), "V4": V4n, "A4": A4}
assert set(A4named.values()) == set(SUB["A4"])
covA4 = covers(SUB["A4"])
assert {x for x in A4named if (A4named[x], A4) in covA4} == {"V4", "<(123)>", "<(124)>", "<(134)>", "<(234)>"}
assert {x for x in A4named if (A4named[x], V4n) in covA4} == {"<(12)(34)>", "<(13)(24)>", "<(14)(23)>"}
assert {x for x in A4named if is_normal(A4named[x], A4)} == {"1", "V4", "A4"}
# C_12: the subgroups form D(12); C_4 x C_2, Q_8: every subgroup normal
assert len(SUB["C12"]) == len(divisors(12))
assert len(NOR["C4xC2"]) == len(SUB["C4xC2"]) and len(NOR["Q8"]) == len(SUB["Q8"])
done("grp.order.eg-subgroup-lattices-of-small-groups")


# --- grp.order.eg-normal-subgroup-lattices -------------------------------------------------------
ND4 = NOR["D4"]
assert set(ND4) == {E4, Z_D4, R4, K1, K2, D4}
# above Z the normal subgroups of D_4 are the five subgroups of [Z, D_4]
assert {H for H in SUBD4 if Z_D4 <= H} == {Z_D4, R4, K1, K2, D4} <= set(ND4)
assert set(NOR["A4"]) == {E4, V4n, A4}
NS4 = [H for H in subgroups(S4) if is_normal(H, S4)]
assert set(NS4) == {E4, V4n, A4, S4}
for N in (NOR["A4"], NS4):
    assert all(H <= K or K <= H for H in N for K in N)
QS = SUB["Q8"]
assert set(QS) == {closure([], 8), Z_Q8, qsub((1, "i")), qsub((1, "j")), qsub((1, "k")), Q8}
assert set(NOR["Q8"]) == set(QS) and not is_abelian(Q8)
done("grp.order.eg-normal-subgroup-lattices")


# --- grp.order.eg-correspondence-s4-over-v4 ------------------------------------------------------
SUBS4 = subgroups(S4)
above = [H for H in SUBS4 if V4n <= H]
assert sorted(len(H) for H in above) == [4, 8, 8, 8, 12, 24]
assert len(above) == len(SUB["S3"]) == 6
assert [len(S4) // len(H) for H in above] == [6, 3, 3, 3, 2, 1]
assert [is_normal(H, S4) for H in above] == [True, False, False, False, True, True]
assert [len(S3) // len(H) for H in SUB["S3"]] == [6, 3, 3, 3, 2, 1]
assert [is_normal(H, S3) for H in SUB["S3"]] == [True, False, False, False, True, True]
# H -> H/V4 matches inclusions: the poset of cosets-of-V4 subgroups is isomorphic to Sub(S_3)
cosets = lambda H: frozenset(frozenset(mul(h, v) for v in V4n) for h in H)
quot = [cosets(H) for H in above]
assert all((above[i] <= above[j]) == (quot[i] <= quot[j]) for i in range(6) for j in range(6))
# the three subgroups of order 8 are the dihedral groups of the three ways of pairing up 1, 2, 3, 4
assert all(not is_abelian(H) for H in above if len(H) == 8)
done("grp.order.eg-correspondence-s4-over-v4")


# --- grp.order.eg-subgroups-of-z (finite instances of nZ cap mZ = lcm and nZ + mZ = gcd) ---------
for m in range(1, 40):
    for n in range(1, 40):
        l = m * n // gcd(m, n)
        window = range(-200, 201)
        assert {x for x in window if x % m == 0 and x % n == 0} == {x for x in window if x % l == 0}
        assert {(a * m + b * n) for a in range(-40, 41) for b in range(-40, 41)} >= set(range(-gcd(m, n) * 5, 1, gcd(m, n)))
        assert all((a * m + b * n) % gcd(m, n) == 0 for a in range(-3, 4) for b in range(-3, 4))
print("ok (instances only) grp.order.eg-subgroups-of-z")


# --- grp.order.eg-c6-as-a-product ---------------------------------------------------------------
C6 = cyclic_group(6)
assert len(subgroups(C6)) == 4 == len(subgroups(cyclic_group(2))) * len(subgroups(cyclic_group(3)))
C2xC3 = direct(cyclic_group(2), cyclic_group(3))
assert is_cyclic(C2xC3) and len(C2xC3) == 6
subs = subgroups(C2xC3)
A_ = subgroups(cyclic_group(2))
B_ = subgroups(cyclic_group(3))
prods = {direct(A, B) for A in A_ for B in B_}
assert set(subs) == prods and len(prods) == 4
done("grp.order.eg-c6-as-a-product")


# --- grp.order.eg-dihedral-subgroup-counts (n = 4, 5, 6) ----------------------------------------
sigma = lambda n: sum(divisors(n))
for n, ns, nn in ((4, 10, 6), (5, 8, 3), (6, 16, 7)):
    G = dihedral(n)[0]
    subsG = subgroups(G)
    assert len(subsG) == ns == len(divisors(n)) + sigma(n)
    assert len([H for H in subsG if is_normal(H, G)]) == nn
done("grp.order.eg-dihedral-subgroup-counts")


# --- grp.order.false-product-of-subgroup-lattices ------------------------------------------------
C2 = cyclic_group(2)
C2xC2 = direct(C2, C2)
subs = subgroups(C2xC2)
assert len(subs) == 5 and len(subgroups(C2)) ** 2 == 4
products = {direct(A, B) for A in subgroups(C2) for B in subgroups(C2)}
missing = [L for L in subs if L not in products]
assert len(missing) == 1 and len(missing[0]) == 2
(Lm,) = missing
pairs = coords(Lm, 2)
assert pairs == {((0, 1), (0, 1)), ((1, 0), (1, 0))}       # {(e, e), (a, a)}: the diagonal
S3xC2 = direct(S3, C2)
subs = subgroups(S3xC2)
prods = {direct(A, B) for A in SUB["S3"] for B in subgroups(C2)}
assert len(subs) == 16 and len(prods) == 12 and prods <= set(subs)
done("grp.order.false-product-of-subgroup-lattices")


# --- grp.order.false-join-of-normal-abelian ---------------------------------------------------
assert is_normal(R4, D4) and is_normal(K1, D4) and is_abelian(R4) and is_abelian(K1)
assert join(R4, K1) == D4 and not is_abelian(D4)
assert mul(r, s) != mul(s, r)
# no group of order less than 8 is a witness: C_1, ..., C_7, V_4 (abelian) and S_3
small = [cyclic_group(n) for n in range(1, 8)] + [V4, S3]
for G in small:
    ab_norm = [H for H in subgroups(G) if is_normal(H, G) and is_abelian(H)]
    assert all(is_abelian(join(H, K)) for H in ab_norm for K in ab_norm)
done("grp.order.false-join-of-normal-abelian")


# --- grp.order.false-multiplying-by-n-is-homomorphism -------------------------------------------
N = Vab
assert Va & Vb == E4 and prod_set(E4, N) == N
assert prod_set(Va, N) == V4 == prod_set(Vb, N)
assert prod_set(Va, N) & prod_set(Vb, N) != prod_set(Va & Vb, N)
# joins are preserved: (H v K)N = HN v KN, for every pair in the eight groups and every normal N
for name, G in ALL.items():
    for Nn in NOR[name]:
        for H, K in combinations(SUB[name], 2):
            assert prod_set(join(H, K), Nn) == join(prod_set(H, Nn), prod_set(K, Nn))
done("grp.order.false-multiplying-by-n-is-homomorphism")


# --- grp.order.false-every-lattice-is-a-subgroup-lattice ----------------------------------------
def natural_posets(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    out = []
    for bits in product((0, 1), repeat=len(pairs)):
        rel = {p for p, b in zip(pairs, bits) if b}
        if all((i, k) in rel for (i, j) in rel for (jj, k) in rel if j == jj):
            out.append(rel)
    return out


def leq_of(rel):
    return lambda x, y: x == y or (x, y) in rel


def is_lattice(elts, leq):
    def bound(S, up):
        bs = [u for u in elts if all((leq(x, u) if up else leq(u, x)) for x in S)]
        best = [b for b in bs if all((leq(b, c) if up else leq(c, b)) for c in bs)]
        return best
    return all(bound([x, y], True) and bound([x, y], False) for x in elts for y in elts)


def iso(e1, l1, e2, l2):
    e1, e2 = list(e1), list(e2)
    if len(e1) != len(e2):
        return False
    return any(all(l1(a, b) == l2(f[i], f[j]) for i, a in enumerate(e1) for j, b in enumerate(e1))
               for f in permutations(e2))


def lattice_types(n):
    types = []
    for rel in natural_posets(n):
        L = leq_of(rel)
        if is_lattice(range(n), L) and not any(iso(range(n), L, range(n), T) for T in types):
            types.append(L)
    return types


sub_leq = lambda H, K: H <= K
for n, count in ((1, 1), (2, 1), (3, 1), (4, 2), (5, 5)):
    assert len(lattice_types(n)) == count
# every lattice with 1 to 4 elements is Sub(C_m) for some m in 1, 2, 4, 8, 6
for n in range(1, 5):
    groups = [cyclic_group(m) for m in (1, 2, 4, 8, 6)]
    for T in lattice_types(n):
        assert any(iso(range(n), T, subgroups(G), sub_leq) for G in groups if len(subgroups(G)) == n)
# of the five lattices with five elements, exactly two are Sub(C_16) and Sub(V_4)
L5 = lattice_types(5)
C16 = cyclic_group(16)
assert len(subgroups(C16)) == 5 and len(SUB["V4"]) == 5
hits = [T for T in L5 if iso(range(5), T, subgroups(C16), sub_leq) or iso(range(5), T, SUB["V4"], sub_leq)]
assert len(hits) == 2
# the pentagon 0 < a < c < 1, 0 < b < 1 is one of the five and is neither
pent = leq_of({(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 4), (3, 4)})
assert is_lattice(range(5), pent) and not any(iso(range(5), pent, range(5), T) for T in hits)
done("grp.order.false-every-lattice-is-a-subgroup-lattice")


# --- grp.order.false-normal-chain-means-cyclic -----------------------------------------------------
def normal_chain(G):
    N = [H for H in subgroups(G) if is_normal(H, G)]
    return all(H <= K or K <= H for H in N for K in N)


assert normal_chain(S3) and [len(H) for H in NOR["S3"]] == [1, 3, 6]
for n in range(1, 7):
    assert normal_chain(cyclic_group(n)) == (n in (1, 2, 3, 4, 5))
assert not normal_chain(V4)
done("grp.order.false-normal-chain-means-cyclic")


# --- grp.order.false-lattice-from-kernel-and-quotient ----------------------------------------------
C4 = cyclic_group(4)
N4 = closure([pw(cyc(4, (0, 1, 2, 3)), 2)], 4)
assert len(N4) == 2 and is_normal(N4, C4) and len(subgroups(C4)) == 3
assert len(Vab) == 2 and is_normal(Vab, V4) and len(SUB["V4"]) == 5
assert len(C4) // len(N4) == 2 == len(V4) // len(Vab)
# the subgroups of V_4 neither above nor below N = <ab>
assert {H for H in SUB["V4"] if not (H <= Vab or Vab <= H)} == {Va, Vb}
done("grp.order.false-lattice-from-kernel-and-quotient")


# --- grp.order.false-permuting-subgroups-normalise ---------------------------------------------------
H8 = closure([cyc(4, (0, 1, 2, 3)), cyc(4, (0, 2))], 4)   # <(1 2 3 4), (1 3)>
K3 = closure([cyc(4, (0, 1, 2))], 4)                     # <(1 2 3)>
assert len(H8) == 8 and len(K3) == 3 and H8 & K3 == E4
assert prod_set(H8, K3) == S4 == prod_set(K3, H8)
sig = cyc(4, (0, 1, 2))
assert mul(mul(sig, cyc(4, (0, 1, 2, 3))), inv(sig)) == cyc(4, (1, 2, 0, 3)) == cyc(4, (0, 3, 1, 2))
assert cyc(4, (0, 3, 1, 2)) not in H8
four = cyc(4, (0, 1, 2, 3))
assert mul(mul(four, cyc(4, (0, 1, 2))), inv(four)) == cyc(4, (1, 2, 3)) and cyc(4, (1, 2, 3)) not in K3
assert not normalises(H8, K3) and not normalises(K3, H8)
assert sorted(g for g in H8 if len([i for i in range(4) if g[i] != i]) == 4 and pw(g, 2) != identity(4)) == \
    sorted([cyc(4, (0, 1, 2, 3)), cyc(4, (0, 3, 2, 1))])
done("grp.order.false-permuting-subgroups-normalise")


# --- x.grp.order.subgroup-lattice.01: joins and products in A_4 ---------------------------------
x = closure([c((0, 1), (2, 3))], 4)
y = closure([c((0, 2), (1, 3))], 4)
t = closure([c((0, 1, 2))], 4)
u = closure([c((0, 1, 3))], 4)
cases = [(V4n, t, A4, 12, True), (x, t, A4, 6, False), (t, u, A4, 9, False), (x, y, V4n, 4, True)]
for H, K, J, size, is_join in cases:
    assert join(H, K) == J and len(prod_set(H, K)) == size
    assert len(H) * len(K) // len(H & K) == size
    assert (prod_set(H, K) == J) == is_join
assert not any(len(L) == 6 for L in SUB["A4"])
done("x.grp.order.subgroup-lattice.01")


# --- x.grp.order.subgroup-lattice.02: which families are sublattices (finite witnesses) -----------
# (e): subgroups of 2-power order in S_3 are not closed under joins
assert join(T12, T13) == S3 and len(S3) == 6
# (f): abelian subgroups of S_3
assert is_abelian(T12) and is_abelian(T13) and not is_abelian(join(T12, T13))
# (g): cyclic subgroups of V_4
assert is_cyclic(Va) and is_cyclic(Vb) and not is_cyclic(join(Va, Vb))
done("x.grp.order.subgroup-lattice.02")


# --- x.grp.order.subgroup-lattice.04: subgroups of C_2 x C_4 and of S_3 x C_2 ----------------------
C2xC4 = direct(cyclic_group(2), cyclic_group(4))
subs = subgroups(C2xC4)
assert len(subs) == 8 and is_abelian(C2xC4)
prods = {direct(A, B) for A in subgroups(cyclic_group(2)) for B in subgroups(cyclic_group(4))}
assert len(prods) == 6 and prods <= set(subs)
nonprod = [L for L in subs if L not in prods]
assert sorted(len(L) for L in nonprod) == [2, 4]
# in coordinates: a = generator of C_2 (point swap 0 1), b = generator of C_4 on points 2..5
a2 = (1, 0)
b4 = (1, 2, 3, 0)
e2, e4 = (0, 1), (0, 1, 2, 3)
b4sq = (2, 3, 0, 1)
P = {frozenset(coords(L, 2)) for L in nonprod}
assert frozenset({(e2, e4), (a2, b4sq)}) in P                       # <(a, b^2)>
assert frozenset({(e2, e4), (a2, b4), (e2, b4sq), (a2, (3, 0, 1, 2))}) in P   # <(a, b)>
# orders of subgroups of C_2 x C_4, and the covers of the Hasse diagram
assert sorted(len(L) for L in subs) == [1, 2, 2, 2, 4, 4, 4, 8]
def sub_of(*pairs):
    return closure([tuple(list(g) + [2 + x for x in h]) for g, h in pairs], 6)
nm = {"1": sub_of(), "<a>": sub_of((a2, e4)), "<b2>": sub_of((e2, b4sq)), "<ab2>": sub_of((a2, b4sq)),
      "<b>": sub_of((e2, b4)), "<ab>": sub_of((a2, b4)), "V": sub_of((a2, e4), (e2, b4sq)), "G": C2xC4}
assert set(nm.values()) == set(subs)
cv = covers(subs)
below = {"G": {"<b>", "<ab>", "V"}, "<b>": {"<b2>"}, "<ab>": {"<b2>"}, "V": {"<a>", "<b2>", "<ab2>"},
         "<a>": {"1"}, "<b2>": {"1"}, "<ab2>": {"1"}, "1": set()}
for top, low in below.items():
    assert {k for k in nm if (nm[k], nm[top]) in cv} == low, top
# S_3 x C_2
subs = subgroups(S3xC2)
prods = {direct(A, B) for A in SUB["S3"] for B in subgroups(C2)}
nonprod = [L for L in subs if L not in prods]
assert len(subs) == 16 and len(prods) == 12 and sorted(len(L) for L in nonprod) == [2, 2, 2, 6]
# each non-product is the graph of a surjection from a subgroup of S_3 onto C_2: T_ij or S_3
for L in nonprod:
    first = {g for g, _ in coords(L, 3)}
    assert len(first) == len(L)       # the projection to S_3 is injective
done("x.grp.order.subgroup-lattice.04")


# --- x.grp.order.subgroup-lattice.06: coatoms, atoms, minimal normal subgroups --------------------
def report(G):
    subsG = subgroups(G)
    triv, top = subsG[0], G
    maximal = [H for H in subsG if H != top and not any(H < K < top for K in subsG)]
    atoms = [H for H in subsG if H != triv and not any(triv < K < H for K in subsG)]
    nor = [H for H in subsG if is_normal(H, G)]
    minnor = [H for H in nor if H != triv and not any(triv < K < H for K in nor)]
    meet_max = frozenset.intersection(*maximal) if maximal else top
    j_atoms = triv
    for H in atoms:
        j_atoms = join(j_atoms, H)
    soc = triv
    for H in minnor:
        soc = join(soc, H)
    return len(maximal), len(meet_max), len(atoms), len(j_atoms), len(minnor), len(soc)


expected = {"S3": (4, 1, 4, 6, 1, 3), "D4": (3, 2, 5, 8, 1, 2), "Q8": (3, 2, 1, 2, 1, 2),
            "A4": (5, 1, 7, 12, 1, 4), "S4": (8, 1, 13, 24, 1, 4), "C12": (2, 2, 2, 6, 2, 6)}
for name, exp in expected.items():
    assert report(ALL[name]) == exp, (name, report(ALL[name]))
done("x.grp.order.subgroup-lattice.06")


# --- x.grp.order.subgroup-lattice.09: subgroups above a normal subgroup -----------------------------
QS_above = [H for H in QS if Z_Q8 <= H]
assert len(QS_above) == 5 and len(SUB["V4"]) == 5
# Q_8 / Z: every element squares into Z, so the quotient has exponent 2
assert all(mul(g, g) in Z_Q8 for g in Q8)
A4_above = [H for H in SUB["A4"] if V4n <= H]
assert len(A4_above) == 2
D6, r6, s6 = dihedral(6)
Z6 = closure([pw(r6, 3)], 6)
assert all(mul(g, z) == mul(z, g) for g in D6 for z in Z6) and is_normal(Z6, D6)
D6_above = [H for H in subgroups(D6) if Z6 <= H]
assert sorted(len(H) for H in D6_above) == [2, 4, 4, 4, 6, 12]
# D_6 / Z is non-abelian of order 6, hence S_3: r Z and s Z do not commute
assert mul(r6, s6) not in {mul(mul(s6, r6), z) for z in Z6}
assert len(divisors(12)) == 6
done("x.grp.order.subgroup-lattice.09")


# --- x.grp.order.subgroup-lattice.10: example hunt --------------------------------------------------
assert all(is_normal(H, Q8) for H in QS) and not is_abelian(Q8)
# (a): no non-abelian group of order less than 8 has every subgroup normal: S_3 is the only one
assert not all(is_normal(H, S3) for H in SUB["S3"])
# (b): S_4 has four normal subgroups in a chain and is not cyclic
assert len(NS4) == 4 and not is_cyclic(S4)
# (c): V_4, N = <ab>, H = <a>, K = <b>
assert Va & Vab == E4 == Vb & Vab and prod_set(Va, Vab) == prod_set(Vb, Vab) == V4 and Va != Vb
done("x.grp.order.subgroup-lattice.10")


# --- x.grp.order.subgroup-lattice.12: subgroups and normal subgroups of p-groups modulo p -----------
def heis(p):
    elts = [(a, b, cc) for a in range(p) for b in range(p) for cc in range(p)]
    return cayley(elts, lambda x_, y_: ((x_[0] + y_[0]) % p, (x_[1] + y_[1]) % p,
                                         (x_[2] + y_[2] + x_[0] * y_[1]) % p))[0]


def metacyclic(m, k, t):
    """<a, b | a^m = b^k = e, b a b^-1 = a^t>, elements a^i b^j."""
    elts = [(i, j) for i in range(m) for j in range(k)]
    return cayley(elts, lambda x_, y_: ((x_[0] + pow(t, x_[1], m) * y_[0]) % m, (x_[1] + y_[1]) % k))[0]


def quaternion16():
    """<a, b | a^8 = e, b^2 = a^4, b a b^-1 = a^-1>, elements a^i b^j with j in {0, 1}."""
    elts = [(i, j) for i in range(8) for j in range(2)]

    def op(x_, y_):
        i, j = x_
        k, l = y_
        k2 = (-k) % 8 if j else k
        i2 = (i + k2) % 8
        if j and l:
            return ((i2 + 4) % 8, 0)
        return (i2, (j + l) % 2)
    return cayley(elts, op)[0]


pgroups = {"D4": (D4, 2), "Q8": (Q8, 2), "C2^3": (direct(direct(C2, C2), C2), 2),
           "D8": (dihedral(8)[0], 2), "C8xC2": (direct(cyclic_group(8), C2), 2),
           "M16": (metacyclic(8, 2, 5), 2), "Q16": (quaternion16(), 2), "Heis3": (heis(3), 3),
           "C9:C3": (metacyclic(9, 3, 4), 3), "C5xC5": (direct(cyclic_group(5), cyclic_group(5)), 5)}
counts = {}
for name, (G, p) in pgroups.items():
    subsG = subgroups(G)
    nor = [H for H in subsG if is_normal(H, G)]
    counts[name] = (len(G), len(subsG), len(nor))
    assert (len(subsG) - len(nor)) % p == 0, name
    for cl in conj_classes(subsG, G):
        assert len(cl) == 1 or len(cl) % p == 0
assert counts["D4"] == (8, 10, 6) and counts["Q8"] == (8, 6, 6) and counts["Heis3"] == (27, 19, 7)
assert not is_abelian(pgroups["Q16"][0]) and len(pgroups["Q16"][0]) == 16
assert not is_abelian(pgroups["M16"][0]) and not is_abelian(pgroups["C9:C3"][0])
done("x.grp.order.subgroup-lattice.12")


# --- x.grp.order.subgroup-lattice.15: groups with at most five subgroups ---------------------------
tau = lambda n: len(divisors(n))
assert [n for n in range(1, 200) if tau(n) == 1] == [1]
assert all(tau(n) != 2 or all(n % d for d in range(2, n)) for n in range(2, 200))
for n in range(1, 200):
    f = {}
    m, pp = n, 2
    while m > 1:
        while m % pp == 0:
            f[pp] = f.get(pp, 0) + 1
            m //= pp
        pp += 1
    ex = sorted(f.values())
    assert (tau(n) == 3) == (ex == [2])
    assert (tau(n) == 4) == (ex in ([3], [1, 1]))
    assert (tau(n) == 5) == (ex == [4])
# every non-cyclic group met in this script has at least five subgroups, and only V_4 has exactly five
others = [V4, S3, D4, Q8, A4, S4, direct(C2, C2), direct(cyclic_group(3), cyclic_group(3)), S3xC2,
          direct(direct(C2, C2), C2), C2xC4]
for G in others:
    assert not is_cyclic(G) and len(subgroups(G)) >= 5
    assert (len(subgroups(G)) == 5) == (len(G) == 4)
# the arithmetic of the solution: p + q + r - 2 = n with p <= q <= r primes dividing n forces 2, 2, 2
primes = [pp for pp in range(2, 60) if all(pp % d for d in range(2, pp))]
sols = [(a, b, cc) for a in primes for b in primes for cc in primes if a <= b <= cc
        and all((a + b + cc - 2) % z == 0 for z in (a, b, cc))]
assert all(sol == (2, 2, 2) or (sol[0] == 2 and sol[1] == sol[2]) for sol in sols)
done("x.grp.order.subgroup-lattice.15")


# --- x.grp.order.subgroup-lattice.16: small instances of the coprime criterion --------------------
def all_products(G, H):
    m = degree(G)
    subsGH = subgroups(direct(G, H))
    prods = {direct(A, B) for A in subgroups(G) for B in subgroups(H)}
    return set(subsGH) == prods


for G, H, coprime in ((S3, cyclic_group(5), True), (V4, cyclic_group(3), True), (S3, C2, False),
                      (C2, C2, False), (A4, cyclic_group(5), True), (cyclic_group(4), cyclic_group(6), False)):
    assert gcd(len(G), len(H)) == 1 if coprime else gcd(len(G), len(H)) > 1
    assert all_products(G, H) == coprime
assert len(subgroups(direct(S3, cyclic_group(5)))) == 12
done("x.grp.order.subgroup-lattice.16")


# --- x.grp.order.subgroup-lattice.17: the subgroups of S_4 -------------------------------------------
assert len(SUBS4) == 30
cls = conj_classes(SUBS4, S4)
assert len(cls) == 11
shape = sorted((len(next(iter(cl))), len(cl), is_cyclic(next(iter(cl)))) for cl in cls)
assert shape == [(1, 1, True), (2, 3, True), (2, 6, True), (3, 4, True), (4, 1, False), (4, 3, False),
                 (4, 3, True), (6, 4, False), (8, 3, False), (12, 1, False), (24, 1, False)]
order_of = lambda g: next(k for k in range(1, 25) if pw(g, k) == identity(4))
from collections import Counter
assert Counter(order_of(g) for g in S4) == {1: 1, 2: 9, 3: 8, 4: 6}
# the normal four-group is the class of size 1 among the subgroups of order 4
assert [next(iter(cl)) for cl in cls if len(next(iter(cl))) == 4 and len(cl) == 1] == [V4n]
assert sorted(len(H) for H in NS4) == [1, 4, 12, 24]
# the non-normal four-groups contain a transposition, e.g. <(1 2), (3 4)>
assert closure([cyc(4, (0, 1)), cyc(4, (2, 3))], 4) in SUBS4
done("x.grp.order.subgroup-lattice.17")


# --- x.grp.order.subgroup-lattice.18: the dihedral groups ---------------------------------------------
for n in range(3, 17):
    G, rn, sn = dihedral(n)
    subsG = subgroups(G)
    nor = [H for H in subsG if is_normal(H, G)]
    cl = conj_classes(subsG, G)
    d = len(divisors(n))
    d_even = len([k for k in divisors(n) if k % 2 == 0])
    assert len(subsG) == d + sigma(n), n
    assert len(nor) == d + (3 if n % 2 == 0 else 1), n
    assert len(cl) == 2 * d + d_even, n
    # the subgroups <r^k, r^i s>, k | n, 0 <= i < k, are distinct and are the non-rotation subgroups
    rot = closure([rn], n)
    dih = {closure([pw(rn, k), mul(pw(rn, i), sn)], n) for k in divisors(n) for i in range(k)}
    assert len(dih) == sigma(n) and dih == {H for H in subsG if not H <= rot}
    assert {H for H in subsG if H <= rot} == {closure([pw(rn, k)], n) for k in divisors(n)}
assert len(subgroups(dihedral(8)[0])) == 19 and len(subgroups(dihedral(12)[0])) == 34
# the table of the solution
table18 = {3: (6, 3, 4), 4: (10, 6, 8), 5: (8, 3, 4), 6: (16, 7, 10), 7: (10, 3, 4), 8: (19, 7, 11),
           9: (16, 4, 6), 10: (22, 7, 10), 12: (34, 9, 16)}
for n, row in table18.items():
    G = dihedral(n)[0]
    subsG = subgroups(G)
    assert (len(subsG), len([H for H in subsG if is_normal(H, G)]), len(conj_classes(subsG, G))) == row, n
done("x.grp.order.subgroup-lattice.18")


# --- x.grp.order.subgroup-lattice.05 and x.grp.order.subgroup-lattice.11: the two witnesses -----------
# 05: in V_4 with N = <ab>, <a>N = <b>N although <a> != <b>; the map H -> HN on Sub(V_4) takes 5 subgroups to 2
assert prod_set(Va, Vab) == prod_set(Vb, Vab) and Va != Vb
assert len({prod_set(H, Vab) for H in SUB["V4"]}) == 2
# 11: in S_3, T12 T13 != T13 T12, and T12 T13 is not a subgroup
assert prod_set(T12, T13) != prod_set(T13, T12) and prod_set(T12, T13) not in SUB["S3"]
done("x.grp.order.subgroup-lattice.05")
done("x.grp.order.subgroup-lattice.11")


# --- round 1 of the attack (2026-12-05): claims added or changed in answer to objections ----------

# grp.order.correspondence-lattice-isomorphism.proof-check-preimages-directly, comparison:
# for the inclusion f: A_3 -> S_3 (not onto), f^-1 does not preserve the join of T12 and T13
pre = lambda B: A3 & B                            # f^-1(B) for the inclusion of A_3
assert join(T12, T13) == S3 and pre(S3) == A3
assert pre(T12) == E3 == pre(T13) and join(pre(T12), pre(T13)) == E3 != pre(join(T12, T13))
print("ok (witness only) grp.order.correspondence-lattice-isomorphism.proof-check-preimages-directly")

# x.grp.order.subgroup-lattice.05: G = N = C_2, H = {e}, K = C_2 is a smaller witness; V_4 is the
# smallest witness with H, K incomparable: the subgroups of C_1, C_2, C_3, C_4 form chains
E2 = closure([], 2)
assert prod_set(E2, C2) == C2 == prod_set(C2, C2) and E2 != C2
for n in (1, 2, 3, 4):
    subsC = subgroups(cyclic_group(n))
    assert all(H <= K or K <= H for H in subsC for K in subsC), n
assert not (Va <= Vb or Vb <= Va)
done("x.grp.order.subgroup-lattice.05 (round 1)")

# x.grp.order.subgroup-lattice.07 (g): in S_{p+1}, <(1 2 ... p)> and <(2 3 ... p+1)> are distinct of
# order p and their join does not have order a power of p; p^2 does not divide (p+1)!
from math import factorial
for p in (2, 3, 5, 7):
    n = p + 1
    H = closure([cyc(n, tuple(range(p)))], n)
    K = closure([cyc(n, tuple(range(1, p + 1)))], n)
    assert len(H) == p == len(K) and H != K
    assert all(h[p] == p for h in H) and any(k[p] != p for k in K)
    J = join(H, K)
    order = len(J)
    assert order % p == 0 and order > p and factorial(n) % order == 0
    m = order
    while m % p == 0:
        m //= p
    assert m != 1, p
    assert factorial(n) % p == 0 and factorial(n) % (p * p) != 0
print("ok (part (g) only) x.grp.order.subgroup-lattice.07")

# x.grp.order.subgroup-lattice.08: the valid orders of lines A, B, C, D, E, H are the linear extensions
# of the dependencies A < B, A < D, C < D, D < E, B < H, E < H; these are the seven of the answer and
# exactly the orders with A before B and D, C before D, D before E, and H last
deps = [("A", "B"), ("A", "D"), ("C", "D"), ("D", "E"), ("B", "H"), ("E", "H")]
valid = {"".join(o) for o in permutations("ABCDEH") if all(o.index(x) < o.index(y) for x, y in deps)}
rule = {"".join(o) for o in permutations("ABCDEH")
        if o.index("A") < o.index("B") and o.index("A") < o.index("D") and o.index("C") < o.index("D")
        and o.index("D") < o.index("E") and o[-1] == "H"}
assert valid == rule == {"ABCDEH", "ACBDEH", "ACDBEH", "ACDEBH", "CABDEH", "CADBEH", "CADEBH"}
# line G is false: in V_4 the union of the normal subgroups <a> and <b> is not a subgroup
assert is_normal(Va, V4) and is_normal(Vb, V4) and (Va | Vb) not in SUB["V4"]
done("x.grp.order.subgroup-lattice.08")

# x.grp.order.subgroup-lattice.10 (b): D_9 is not cyclic and its normal subgroups are the chain
# {e} < <r^3> < <r> < D_9
D9, r9, s9 = dihedral(9)
nor9 = sorted((H for H in subgroups(D9) if is_normal(H, D9)), key=len)
assert nor9 == [closure([], 9), closure([pw(r9, 3)], 9), closure([r9], 9), D9]
assert len(D9) == 18 and not is_abelian(D9) and not is_cyclic(D9)
assert len(nor9) == len(divisors(9)) + 1
done("x.grp.order.subgroup-lattice.10 (round 1)")

# x.grp.order.subgroup-lattice.17, Where else: six subgroups of S_4 contain V, in four conjugacy classes
above_V = [H for H in SUBS4 if V4n <= H]
assert len(above_V) == 6 and len(conj_classes(above_V, S4)) == 4
done("x.grp.order.subgroup-lattice.17 (round 1)")
