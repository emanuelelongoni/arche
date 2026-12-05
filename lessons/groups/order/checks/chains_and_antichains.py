"""Checks of the concrete claims in 06-chains-and-antichains.md.

Run from anywhere: python3 lessons/groups/order/checks/chains_and_antichains.py
Plain Python; no third-party packages. Groups are permutation groups on 0, ..., n-1;
a permutation is a tuple p with p[i] the image of i, and products are taken right to
left: (a b)(i) = a(b(i)). Subgroups are found by closing the set of cyclic subgroups
under joins until nothing new appears, which finds every subgroup of a finite group
(a subgroup H is the join of the cyclic subgroups <h>, h in H, reached by finitely
many joins of two subgroups at a time).
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial


def done(unit):
    print("ok", unit)


# --- posets -------------------------------------------------------------------------

def lt(leq, x, y):
    return leq(x, y) and x != y


def is_partial_order(elts, leq):
    return (all(leq(x, x) for x in elts)
            and all(not (leq(x, y) and leq(y, x)) or x == y for x in elts for y in elts)
            and all(not (leq(x, y) and leq(y, z)) or leq(x, z)
                    for x in elts for y in elts for z in elts))


def comparable(leq, x, y):
    return leq(x, y) or leq(y, x)


def is_chain(S, leq):
    return len(S) > 0 and all(comparable(leq, x, y) for x in S for y in S)


def is_antichain(S, leq):
    return len(S) > 0 and all(x == y or not comparable(leq, x, y) for x in S for y in S)


def covers(elts, leq):
    return {(x, y) for x in elts for y in elts
            if lt(leq, x, y) and not any(lt(leq, x, z) and lt(leq, z, y) for z in elts)}


def maximal(elts, leq):
    return [m for m in elts if not any(lt(leq, m, x) for x in elts)]


def minimal(elts, leq):
    return [m for m in elts if not any(lt(leq, x, m) for x in elts)]


def maximal_chains(elts, leq):
    """All maximal chains of a finite poset, as tuples listed from the bottom."""
    elts = list(elts)
    cov = covers(elts, leq)
    out = []

    def extend(path):
        top = path[-1]
        ups = [y for (x, y) in cov if x == top]
        if not ups:
            out.append(tuple(path))
        for y in ups:
            extend(path + [y])

    for m in minimal(elts, leq):
        extend([m])
    return out


def height_of(elts, leq):
    """For each x, the greatest length of a chain whose greatest element is x."""
    elts = list(elts)
    h = {}
    for x in sorted(elts, key=lambda x: sum(1 for y in elts if lt(leq, y, x))):
        below = [h[y] for y in elts if lt(leq, y, x)]
        h[x] = 1 + max(below) if below else 0
    return h


def height(elts, leq):
    return max(height_of(elts, leq).values())


def width(elts, leq):
    """Size of a largest antichain, by brute force (small posets only)."""
    elts = list(elts)
    best = 0
    # grow antichains greedily over all subsets in increasing size, stopping early
    for k in range(1, len(elts) + 1):
        if any(is_antichain(S, leq) for S in combinations(elts, k)):
            best = k
        else:
            break
    return best


def divides(a, b):
    return b % a == 0


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def big_omega(n):
    k, p = 0, 2
    while n > 1:
        while n % p == 0:
            n //= p
            k += 1
        p += 1
    return k


# --- groups -------------------------------------------------------------------------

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


def subgroups(G):
    G = list(G)
    n = len(G[0])
    gens = {}
    for g in G:
        H = closure([g], n)
        gens.setdefault(H, [g])
    subs = dict(gens)
    changed = True
    while changed:
        changed = False
        items = list(subs.items())
        for (A, ga), (B, gb) in combinations(items, 2):
            if A <= B or B <= A:
                continue
            J = closure(ga + gb, n)
            if J not in subs:
                subs[J] = ga + gb
                changed = True
    return sorted(subs, key=lambda H: (len(H), sorted(H)))


def inclusion(A, B):
    return A <= B


def direct_product(G, n, H, m):
    """G on 0..n-1 and H on n..n+m-1."""
    out = set()
    for g in G:
        for h in H:
            out.add(tuple(list(g) + [n + x for x in h]))
    return frozenset(out)


def cyclic_group(n):
    return closure([cyc(n, list(range(n)))], n) if n > 1 else frozenset([identity(1)])


def dihedral(n):
    """D_n of order 2n acting on the vertices 0..n-1 of an n-gon."""
    rot = cyc(n, list(range(n)))
    ref = tuple((-i) % n for i in range(n))
    return closure([rot, ref], n)


def conj(g, H):
    gi = inv(g)
    return frozenset(mul(mul(g, h), gi) for h in H)


def quaternion_group():
    names = ["1", "i", "j", "k"]
    table = {("1", x): (1, x) for x in names}
    table.update({(x, "1"): (1, x) for x in names})
    table.update({("i", "i"): (-1, "1"), ("j", "j"): (-1, "1"), ("k", "k"): (-1, "1"),
                  ("i", "j"): (1, "k"), ("j", "k"): (1, "i"), ("k", "i"): (1, "j"),
                  ("j", "i"): (-1, "k"), ("k", "j"): (-1, "i"), ("i", "k"): (-1, "j")})
    elts = [(sg, x) for sg in (1, -1) for x in names]
    index = {e: t for t, e in enumerate(elts)}

    def qmul(a, b):
        sg, x = table[(a[1], b[1])]
        return (a[0] * b[0] * sg, x)

    return closure([tuple(index[qmul(e, f)] for f in elts) for e in elts], 8)


C = {n: cyclic_group(n) for n in range(1, 13)}
V4 = direct_product(C[2], 2, C[2], 2)
S3 = closure([cyc(3, [0, 1]), cyc(3, [0, 1, 2])], 3)
D4 = dihedral(4)
D5 = dihedral(5)
Q8 = quaternion_group()
C4xC2 = direct_product(C[4], 4, C[2], 2)
C2cubed = direct_product(V4, 4, C[2], 2)
C3xC3 = direct_product(C[3], 3, C[3], 3)
A4 = closure([cyc(4, [0, 1, 2]), cyc(4, [0, 1], [2, 3])], 4)
S4 = closure([cyc(4, [0, 1]), cyc(4, [0, 1, 2, 3])], 4)
A5 = closure([cyc(5, [0, 1, 2]), cyc(5, [0, 1, 2, 3, 4])], 5)

for G, size in [(V4, 4), (S3, 6), (D4, 8), (D5, 10), (Q8, 8), (C4xC2, 8), (C2cubed, 8),
                (C3xC3, 9), (A4, 12), (S4, 24), (A5, 60)]:
    assert len(G) == size
SUB = {name: subgroups(G) for name, G in [("S3", S3), ("D4", D4), ("Q8", Q8), ("A4", A4),
                                         ("C2^3", C2cubed), ("V4", V4), ("S4", S4), ("A5", A5),
                                         ("C4xC2", C4xC2), ("C3xC3", C3xC3), ("D5", D5)]}
for n in range(1, 13):
    SUB["C%d" % n] = subgroups(C[n])
# anchor the enumerator on known counts
assert [len(SUB[k]) for k in ("S3", "D4", "Q8", "A4", "C2^3", "S4", "A5")] == [6, 10, 6, 10, 16, 30, 59]
assert all(len(SUB["C%d" % n]) == len(divisors(n)) for n in range(1, 13))


def chain_lengths_of_group(name):
    subs = SUB[name]
    return {len(c) - 1 for c in maximal_chains(subs, inclusion)}


# --- grp.order.pair-z-and-prufer (instances only; the unit is about infinite groups) --
# Above nZ (n > 0) lie the dZ with d | n: finitely many. Model P_N = <1/2^N + Z> as Z/2^N.
for n in range(1, 60):
    assert len(divisors(n)) < n + 1
for N in range(1, 7):
    subs = subgroups(C[2 ** N]) if 2 ** N <= 12 else None
    if subs:
        assert is_chain(subs, inclusion) and len(subs) == N + 1
# 1/2^n + Z has order 2^n in Z[1/2]/Z, and a/2^m (a odd) has order exactly 2^m
for m in range(0, 8):
    for a in range(1, 2 ** m + 1, 2 if m else 1):
        x = Fraction(a, 2 ** m)
        k = next(k for k in range(1, 2 ** 9) if (k * x).denominator == 1)
        assert k == 2 ** m
print("sanity grp.order.pair-z-and-prufer (instances only)")

# --- grp.order.chains-and-antichains (the definition's small example) -----------------
D12 = divisors(12)
assert is_chain([1, 2, 4, 12], divides) and len([1, 2, 4, 12]) - 1 == 3
assert is_antichain([4, 6], divides)
done("grp.order.chains-and-antichains")

# --- grp.order.eg-divisibility-chains (finite instances) -----------------------------
pw = [2 ** k for k in range(12)]
assert is_chain(pw, divides)
primes = [p for p in range(2, 200) if all(p % q for q in range(2, p))]
assert is_antichain(primes, divides)
le = lambda x, y: x <= y
assert all(not is_antichain(S, le) for k in range(2, 4) for S in combinations(range(8), k))
print("sanity grp.order.eg-divisibility-chains (finite instances)")

# --- grp.order.eg-small-subgroup-posets -----------------------------------------------
assert is_chain(SUB["C8"], inclusion) and [len(H) for H in SUB["C8"]] == [1, 2, 4, 8]
v4_order2 = [H for H in SUB["V4"] if len(H) == 2]
assert len(v4_order2) == 3 and is_antichain(v4_order2, inclusion)
syl3 = [H for H in SUB["A4"] if len(H) == 3]
assert len(syl3) == 4 and is_antichain(syl3, inclusion)
assert set(syl3) == {closure([cyc(4, list(c))], 4) for c in combinations(range(4), 3)}
assert all(conj(g, syl3[0]) in syl3 for g in A4) and {conj(g, syl3[0]) for g in A4} == set(syl3)
done("grp.order.eg-small-subgroup-posets")

# --- grp.order.eg-height-and-width ----------------------------------------------------
for name, h, w in [("S3", 2, 4), ("D4", 3, 5), ("C2^3", 3, 7)]:
    assert height(SUB[name], inclusion) == h, name
    assert width(SUB[name], inclusion) == w, name
assert len([H for H in SUB["D4"] if len(H) == 2]) == 5
assert len([H for H in SUB["C2^3"] if len(H) == 2]) == 7 and len([H for H in SUB["C2^3"] if len(H) == 4]) == 7
assert [len(H) for H in SUB["S3"]].count(2) == 3 and [len(H) for H in SUB["S3"]].count(3) == 1
done("grp.order.eg-height-and-width")

# --- grp.order.eg-longest-chain-in-s4 -------------------------------------------------
V4n = frozenset([identity(4), cyc(4, [0, 1], [2, 3]), cyc(4, [0, 2], [1, 3]), cyc(4, [0, 3], [1, 2])])
C2a = frozenset([identity(4), cyc(4, [0, 1], [2, 3])])
D4in = closure([cyc(4, [0, 2, 1, 3]), cyc(4, [0, 1])], 4)
assert len(D4in) == 8 and C2a < V4n < D4in < S4 and frozenset([identity(4)]) < C2a
assert V4n in SUB["S4"] and D4in in SUB["S4"]
assert height(SUB["S4"], inclusion) == 4 == big_omega(24)
done("grp.order.eg-longest-chain-in-s4")

# --- grp.order.eg-levels-of-a-p-group -------------------------------------------------
for name in ["C2", "C4", "C8", "C3", "C9", "V4", "D4", "Q8", "C4xC2", "C2^3", "C3xC3"]:
    if name == "C9":
        SUB["C9"] = subgroups(C[9])
    hts = height_of(SUB[name], inclusion)
    assert all(hts[H] == big_omega(len(H)) for H in SUB[name]), name
for name, sizes in [("D4", [1, 5, 3, 1]), ("Q8", [1, 1, 3, 1]), ("C2^3", [1, 7, 7, 1])]:
    hts = height_of(SUB[name], inclusion)
    assert [sum(1 for H in SUB[name] if hts[H] == k) for k in range(4)] == sizes, name
htsA4 = height_of(SUB["A4"], inclusion)
assert all(htsA4[H] == 1 for H in SUB["A4"] if len(H) in (2, 3))
done("grp.order.eg-levels-of-a-p-group")

# --- grp.order.false-all-maximal-chains-same-length -----------------------------------
assert chain_lengths_of_group("A4") == {2, 3}
C3 = frozenset([identity(4), cyc(4, [0, 1, 2]), cyc(4, [0, 2, 1])])
assert C3 in SUB["A4"] and not any(C3 < H < A4 for H in SUB["A4"])
assert not any(len(H) == 6 for H in SUB["A4"])
# every group of order < 12: orders 1..11 give the list C_1..C_11, V4, S3, C4xC2, C2^3, D4,
# Q8, C3xC3, D5 (the classification); all maximal chains have length Omega(n)
below12 = ["C%d" % n for n in range(1, 12)] + ["V4", "S3", "C4xC2", "C2^3", "D4", "Q8", "C3xC3", "D5"]
for name in below12:
    G = max(SUB[name], key=len)
    assert chain_lengths_of_group(name) == {big_omega(len(G))}, name
# the classification-free route: in these orders every cover has prime index
for name in below12:
    for H, K in covers(SUB[name], inclusion):
        q = len(K) // len(H)
        assert big_omega(q) == 1, name
done("grp.order.false-all-maximal-chains-same-length")

# --- grp.order.false-maximal-antichain-meets-chains -----------------------------------
P4 = ["a", "b", "c", "d"]
rel4 = {("a", "c"), ("b", "c"), ("b", "d")}
leq4 = lambda x, y: x == y or (x, y) in rel4
assert is_partial_order(P4, leq4)
A = ["a", "d"]
assert is_antichain(A, leq4) and all(not is_antichain(A + [z], leq4) for z in P4 if z not in A)
Ch = ["b", "c"]
assert is_chain(Ch, leq4) and all(not is_chain(Ch + [z], leq4) for z in P4 if z not in Ch)
assert not set(A) & set(Ch)
done("grp.order.false-maximal-antichain-meets-chains")

# --- grp.order.false-conjugate-inside-is-equal (finite sanity check) -------------------
# an affine map x -> 2^k x + b is stored as (k, b); compose(f, g) = f after g


def aff(f, x):
    return Fraction(2) ** f[0] * x + f[1]


def compose(f, g):
    return (f[0] + g[0], Fraction(2) ** f[0] * g[1] + f[1])


def ainv(f):
    return (-f[0], -Fraction(2) ** (-f[0]) * f[1])


g = (1, Fraction(0))
for m in range(-20, 21):
    t = (0, Fraction(m))
    assert compose(compose(g, t), ainv(g)) == (0, Fraction(2 * m))       # g t_m g^-1 = t_2m
    assert compose(compose(ainv(g), t), g) == (0, Fraction(m, 2))         # g^-1 t_m g = t_{m/2}
    for x in [Fraction(3, 7), Fraction(-5, 2), Fraction(0)]:
        assert aff(compose(g, ainv(g)), x) == x
# t_1 = g t_{1/2} g^-1, and 1/2 is not an integer, so t_1 is not in gHg^-1
assert compose(compose(g, (0, Fraction(1, 2))), ainv(g)) == (0, Fraction(1))
# closure of the set {(k, b): b in Z[1/2]}: products and inverses keep 2-power denominators
samples = [(k, Fraction(a, 2 ** e)) for k in (-2, 0, 3) for a in (-3, 1, 5) for e in (0, 2)]
pow2 = lambda q: q.denominator & (q.denominator - 1) == 0
for f in samples:
    assert pow2(ainv(f)[1])
    for h in samples:
        assert pow2(compose(f, h)[1])
print("sanity grp.order.false-conjugate-inside-is-equal (finite instances)")

# --- grp.order.false-union-of-chain-of-proper (finite sanity check) --------------------
assert factorial(0) == factorial(1)  # why the chain (1/n!)Z starts at n = 1: at n = 0 the step is not strict
for n in range(1, 12):
    assert (Fraction(1, factorial(n)) / Fraction(1, factorial(n + 1))).denominator == 1  # (1/n!)Z in (1/(n+1)!)Z
    assert (Fraction(1, factorial(n + 1)) / Fraction(1, factorial(n))).denominator != 1  # strictly
for b in range(1, 60):
    assert (Fraction(1, b) / Fraction(1, factorial(b))).denominator == 1
print("sanity grp.order.false-union-of-chain-of-proper (finite instances)")

# --- grp.order.conjugates-form-antichain (finite sanity check in S4 and A5) ------------
for name, G in [("S4", S4), ("A4", A4)]:
    for H in SUB[name]:
        for x in G:
            assert not (conj(x, H) < H)
        cl = {conj(x, H) for x in G}
        if len(cl) > 1:
            assert is_antichain(list(cl), inclusion)
print("sanity grp.order.conjugates-form-antichain (S4, A4)")

# --- grp.order.disjoint-and-ordinal-sum -----------------------------------------------


def disjoint_sum(P, lp, Q, lq):
    E = [("P", p) for p in P] + [("Q", q) for q in Q]

    def leq(x, y):
        if x[0] != y[0]:
            return False
        return lp(x[1], y[1]) if x[0] == "P" else lq(x[1], y[1])
    return E, leq


def ordinal_sum(P, lp, Q, lq):
    E = [("P", p) for p in P] + [("Q", q) for q in Q]

    def leq(x, y):
        if x[0] == "P" and y[0] == "Q":
            return True
        if x[0] == "Q" and y[0] == "P":
            return False
        return lp(x[1], y[1]) if x[0] == "P" else lq(x[1], y[1])
    return E, leq


# --- posets on at most 5 points, up to labelling, built by adding one point at a time -
def all_posets(n):
    """All partial orders on {0..n-1} as sets of pairs (x, y) with x < y in the order."""
    if n == 0:
        return [frozenset()]
    out = []
    for R in all_posets(n - 1):
        pts = range(n - 1)
        leq = lambda x, y: x == y or (x, y) in R
        for D in range(2 ** (n - 1)):
            down = [x for x in pts if D >> x & 1]
            if any(leq(y, x) and y not in down for x in down for y in pts):
                continue
            for U in range(2 ** (n - 1)):
                up = [x for x in pts if U >> x & 1]
                if D & U:
                    continue
                if any(leq(x, y) and y not in up for x in up for y in pts):
                    continue
                if not all(leq(d, u) for d in down for u in up):
                    continue
                new = set(R) | {(d, n - 1) for d in down} | {(n - 1, u) for u in up}
                out.append(frozenset(new))
    return out


POSETS = {n: all_posets(n) for n in range(6)}
assert [len(POSETS[n]) for n in range(6)] == [1, 1, 3, 19, 219, 4231]


def as_leq(R):
    return lambda x, y: x == y or (x, y) in R


for R in POSETS[4]:
    assert is_partial_order(range(4), as_leq(R))

# --- exercises --------------------------------------------------------------------------

# x.grp.order.chains-and-antichains.01: divisors of 12 and of 30
for n, nchains, h, w in [(12, 3, 3, 2), (30, 6, 3, 3)]:
    Dn = divisors(n)
    mc = maximal_chains(Dn, divides)
    assert len(mc) == nchains and all(c[0] == 1 and c[-1] == n for c in mc)
    assert height(Dn, divides) == h and width(Dn, divides) == w
assert sorted(maximal_chains(divisors(12), divides)) == sorted([(1, 2, 4, 12), (1, 2, 6, 12), (1, 3, 6, 12)])
assert {frozenset(S) for S in combinations(divisors(12), 2) if is_antichain(S, divides)} == {
    frozenset(s) for s in [(2, 3), (4, 3), (4, 6)]}
ac30 = {frozenset(S) for S in combinations(divisors(30), 3) if is_antichain(S, divides)}
assert ac30 == {frozenset([2, 3, 5]), frozenset([6, 10, 15])}
done("x.grp.order.chains-and-antichains.01")

# x.grp.order.chains-and-antichains.04: the witness for the strong reading
P = [0, 1, 2, 3]
le = lambda x, y: x <= y
assert is_chain([1, 2, 3], le) and is_chain(P, le) and set([1, 2, 3]) < set(P)
done("x.grp.order.chains-and-antichains.04")

# x.grp.order.chains-and-antichains.05: 5 points force a 3-chain or a 3-antichain; 4 do not
def has_chain(R, n, k):
    return any(is_chain(S, as_leq(R)) for S in combinations(range(n), k))


def has_antichain(R, n, k):
    return any(is_antichain(S, as_leq(R)) for S in combinations(range(n), k))


for R in POSETS[5]:
    assert has_chain(R, 5, 3) or has_antichain(R, 5, 3)
two_chains = frozenset([(0, 1), (2, 3)])
assert two_chains in POSETS[4]
assert not has_chain(two_chains, 4, 3) and not has_antichain(two_chains, 4, 3)
bad4 = [R for R in POSETS[4] if not has_chain(R, 4, 3) and not has_antichain(R, 4, 3)]
assert len(bad4) > 0
# every 5-element poset has a linear extension: it embeds in 0 < 1 < ... < 4 after relabelling
for R in POSETS[5][:500]:
    assert any(all(p.index(x) < p.index(y) for (x, y) in R) for p in permutations(range(5)))
done("x.grp.order.chains-and-antichains.05")

# x.grp.order.chains-and-antichains.06: counting maximal chains
for n in range(0, 6):
    pts = list(range(n))
    subsets = [frozenset(c) for k in range(n + 1) for c in combinations(pts, k)]
    assert len(maximal_chains(subsets, inclusion)) == factorial(n)
for p, q in [(2, 3), (2, 5), (3, 5)]:
    for a in range(0, 4):
        for b in range(0, 3):
            Dn = divisors(p ** a * q ** b)
            assert len(maximal_chains(Dn, divides)) == comb(a + b, a)
for p in (2, 3, 5):
    G = direct_product(C[p], p, C[p], p)
    subs = subgroups(G)
    mc = maximal_chains(subs, inclusion)
    assert len(mc) == p + 1 and all(len(c) == 3 for c in mc)
    assert len([H for H in subs if len(H) == p]) == p + 1
done("x.grp.order.chains-and-antichains.06")

# x.grp.order.chains-and-antichains.09: Z^n has ACC -- nothing finite to check; 2Z in Z sanity
# x.grp.order.chains-and-antichains.11: S4 has maximal subgroups of orders 6, 8 and 12
maxS4 = maximal([H for H in SUB["S4"] if len(H) < 24], inclusion)
assert sorted({len(H) for H in maxS4}) == [6, 8, 12]
assert sorted(len(H) for H in maxS4) == [6, 6, 6, 6, 8, 8, 8, 12]
# and no group of order < 24 in our lists has maximal subgroups of three different orders
for name in below12 + ["A4"]:
    G = max(SUB[name], key=len)
    mx = maximal([H for H in SUB[name] if H != G], inclusion)
    assert len({len(H) for H in mx}) <= 2, name
done("x.grp.order.chains-and-antichains.11")

# x.grp.order.chains-and-antichains.12: greatest length of a chain of subgroups
for n in range(1, 13):
    assert height(SUB["C%d" % n], inclusion) == big_omega(n)
for n in range(1, 200):
    assert height(divisors(n), divides) == big_omega(n)
for name, h in [("S3", 2), ("D4", 3), ("A4", 3), ("S4", 4), ("A5", 4)]:
    assert height(SUB[name], inclusion) == h, name
assert big_omega(60) == 4 and big_omega(24) == 4 and big_omega(12) == 3
A4in5 = closure([cyc(5, [0, 1, 2]), cyc(5, [0, 1], [2, 3])], 5)
V4in5 = closure([cyc(5, [0, 1], [2, 3]), cyc(5, [0, 2], [1, 3])], 5)
C2in5 = closure([cyc(5, [0, 1], [2, 3])], 5)
assert len(A4in5) == 12 and len(V4in5) == 4 and len(C2in5) == 2
assert C2in5 < V4in5 < A4in5 < A5
assert chain_lengths_of_group("A5") >= {4}
done("x.grp.order.chains-and-antichains.12")

# x.grp.order.chains-and-antichains.13: r chains of s... sharpness: s disjoint chains of r elements
for r in range(1, 4):
    for s in range(1, 4):
        E = [(i, j) for i in range(s) for j in range(r)]
        leq = lambda x, y: x[0] == y[0] and x[1] <= y[1]
        assert len(E) == r * s
        assert height(E, leq) + 1 == r and width(E, leq) == s


# extra assertions for grp.order.eg-height-and-width: the chain covers used for the widths
# D4 = <r, s> on the square's vertices; r = rotation, s = a reflection
r4 = cyc(4, [0, 1, 2, 3]); s4 = tuple((-i) % 4 for i in range(4))
assert mul(mul(s4, r4), s4) == inv(r4)
e4 = identity(4)
pw_ = lambda g, k: e4 if k == 0 else mul(g, pw_(g, k - 1))
gen = lambda *xs: closure(list(xs), 4)
d4_chains = [[gen(pw_(r4, 2)), gen(r4)],
             [gen(s4), gen(s4, pw_(r4, 2))],
             [gen(mul(r4, s4)), gen(mul(r4, s4), pw_(r4, 2))],
             [gen(mul(pw_(r4, 2), s4))],
             [gen(mul(pw_(r4, 3), s4))]]
middle = [H for H in SUB["D4"] if 1 < len(H) < 8]
assert sorted(map(sorted, middle)) == sorted(sorted(H) for c in d4_chains for H in c)
assert all(is_chain(c, inclusion) for c in d4_chains)
assert len(gen(s4, pw_(r4, 2))) == 4 and len(gen(mul(r4, s4), pw_(r4, 2))) == 4
# C2^3 as F_2^3: vectors 1..7 (binary), planes {a, b, a^b}; the matching v -> plane
planes = [frozenset([1, 2, 3]), frozenset([2, 4, 6]), frozenset([3, 4, 7]), frozenset([1, 4, 5]),
          frozenset([1, 6, 7]), frozenset([2, 5, 7]), frozenset([3, 5, 6])]
allplanes = {frozenset([a, b, a ^ b]) for a in range(1, 8) for b in range(1, 8) if a != b}
assert set(planes) == allplanes and len(allplanes) == 7
match = {1: frozenset([1, 2, 3]), 2: frozenset([2, 4, 6]), 3: frozenset([3, 4, 7]), 4: frozenset([1, 4, 5]),
         5: frozenset([2, 5, 7]), 6: frozenset([3, 5, 6]), 7: frozenset([1, 6, 7])}
assert all(v in match[v] for v in match) and len(set(match.values())) == 7
done("grp.order.eg-height-and-width (chain covers)")

# x.grp.order.chains-and-antichains.13 (a), (d)
h36 = height_of(divisors(36), divides)
levels = {}
for d, k in h36.items():
    levels.setdefault(k, set()).add(d)
assert levels == {0: {1}, 1: {2, 3}, 2: {4, 6, 9}, 3: {12, 18}, 4: {36}}
assert all(h36[d] == big_omega(d) for d in divisors(36))
for c in [[1, 2, 6, 30], [3, 15], [5, 10]]:
    assert is_chain(c, divides)
assert sorted([1, 2, 6, 30, 3, 15, 5, 10]) == divisors(30)
assert sorted([1, 2, 4, 12, 3, 6]) == divisors(12) and is_chain([3, 6], divides)
assert width(SUB["V4"], inclusion) == 3
for p_, q_ in [(2, 3), (2, 5)]:
    for a in range(0, 4):
        for b in range(0, 4):
            assert width(divisors(p_ ** a * q_ ** b), divides) == min(a, b) + 1
xyz = (["x", "y", "z"], lambda u, v: u == v or (u, v) == ("x", "y"))
assert sorted(maximal_chains(*xyz)) == [("x", "y"), ("z",)]
done("x.grp.order.chains-and-antichains.13")

# x.grp.order.chains-and-antichains.14: finite groups whose subgroups form a chain
chainy = [name for name in below12 + ["A4"] if is_chain(SUB[name], inclusion)]
assert sorted(chainy) == sorted(["C1", "C2", "C3", "C4", "C5", "C7", "C8", "C9", "C11"])
for n in range(1, 200):
    pp = len({p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))}) <= 1
    assert is_chain(divisors(n), divides) == pp
done("x.grp.order.chains-and-antichains.14")

# x.grp.order.chains-and-antichains.17: true or false
assert sorted(len(c) for c in maximal_chains(*xyz)) == [1, 2]
assert chain_lengths_of_group("A4") == {2, 3}
done("x.grp.order.chains-and-antichains.17")

# x.grp.order.chains-and-antichains.18: disjoint and ordinal sums
chain3 = ([0, 1, 2], lambda x, y: x <= y)
anti2 = (["u", "v"], lambda x, y: x == y)
v_shape = (["b", "l", "r"], lambda x, y: x == y or (x == "b"))
for (P, lp), (Q, lq) in [(chain3, anti2), (anti2, v_shape), (v_shape, chain3), (chain3, chain3)]:
    E, leq = disjoint_sum(P, lp, Q, lq)
    assert is_partial_order(E, leq)
    assert height(E, leq) == max(height(P, lp), height(Q, lq))
    assert width(E, leq) == width(P, lp) + width(Q, lq)
    E, leq = ordinal_sum(P, lp, Q, lq)
    assert is_partial_order(E, leq)
    assert height(E, leq) == height(P, lp) + height(Q, lq) + 1
    assert width(E, leq) == max(width(P, lp), width(Q, lq))
E, leq = ordinal_sum(*chain3, *anti2)
assert height(E, leq) == 3 and width(E, leq) == 2
E, leq = disjoint_sum(*chain3, *anti2)
assert height(E, leq) == 2 and width(E, leq) == 3
done("x.grp.order.chains-and-antichains.18")
