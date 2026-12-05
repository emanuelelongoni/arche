"""Checks of the concrete claims in 05-order-isomorphism.md.

Run from the cluster directory: python3 checks/order_isomorphism.py
Plain Python; no third-party packages. A finite group is built from its multiplication
table on a list of named elements; subgroups are frozensets of element indices.
Permutations act on 0, 1, ..., n-1 (points are numbered from 1 in the lesson) and
compose right to left: (a b)(i) = a(b(i)).
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, gcd


def done(unit):
    print("ok", unit)


# --- posets ------------------------------------------------------------------------

def is_partial_order(elts, leq):
    return (all(leq(x, x) for x in elts)
            and all(x == y for x in elts for y in elts if leq(x, y) and leq(y, x))
            and all(leq(x, z) for x in elts for y in elts for z in elts if leq(x, y) and leq(y, z)))


def lt(leq, x, y):
    return leq(x, y) and x != y


def covers(elts, leq):
    return {(x, y) for x in elts for y in elts
            if lt(leq, x, y) and not any(lt(leq, x, z) and lt(leq, z, y) for z in elts)}


def atoms(elts, leq):
    bottom = [b for b in elts if all(leq(b, x) for x in elts)][0]
    return {y for (x, y) in covers(elts, leq) if x == bottom}


def coatoms(elts, leq):
    top = [t for t in elts if all(leq(x, t) for x in elts)][0]
    return {x for (x, y) in covers(elts, leq) if y == top}


def preserving(elts, leq1, leq2, f):
    return all(leq2(f(x), f(y)) for x in elts for y in elts if leq1(x, y))


def reversing(elts, leq1, leq2, f):
    return all(leq2(f(y), f(x)) for x in elts for y in elts if leq1(x, y))


def embedding(elts, leq1, leq2, f):
    return all(leq1(x, y) == leq2(f(x), f(y)) for x in elts for y in elts)


def isos(A, leqA, B, leqB, count=False):
    """All (or the number of) order isomorphisms A -> B, by backtracking."""
    A, B = list(A), list(B)
    if len(A) != len(B):
        return 0 if count else []

    def sig(X, leq, x):
        return (sum(leq(y, x) for y in X), sum(leq(x, y) for y in X))
    sa = {a: sig(A, leqA, a) for a in A}
    sb = {b: sig(B, leqB, b) for b in B}
    if sorted(sa.values()) != sorted(sb.values()):
        return 0 if count else []
    A.sort(key=lambda a: sa[a])
    found, f, used = [], {}, set()
    n = [0]

    def bt(i):
        if i == len(A):
            n[0] += 1
            if not count:
                found.append(dict(f))
            return
        a = A[i]
        for b in B:
            if b in used or sb[b] != sa[a]:
                continue
            if all(leqA(a, x) == leqB(b, f[x]) and leqA(x, a) == leqB(f[x], b) for x in f):
                f[a] = b
                used.add(b)
                bt(i + 1)
                del f[a]
                used.discard(b)
    bt(0)
    return n[0] if count else found


def isomorphic(A, leqA, B, leqB):
    return isos(A, leqA, B, leqB, count=True) > 0


def divides(a, b):
    return b == 0 if a == 0 else b % a == 0


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


sub = lambda A, B: A <= B
sup_ = lambda A, B: A >= B


# --- groups ------------------------------------------------------------------------

def table_group(elts, mul):
    idx = {e: i for i, e in enumerate(elts)}
    T = [[idx[mul(a, b)] for b in elts] for a in elts]
    n = len(elts)
    e = next(i for i in range(n) if all(T[i][j] == j for j in range(n)))
    inv = [next(j for j in range(n) if T[i][j] == e) for i in range(n)]
    return {"n": n, "T": T, "e": e, "inv": inv, "elts": elts, "idx": idx}


def cyclic(n):
    return table_group(list(range(n)), lambda a, b: (a + b) % n)


def dprod(G, H):
    elts = [(a, b) for a in G["elts"] for b in H["elts"]]

    def mul(x, y):
        return (G["elts"][G["T"][G["idx"][x[0]]][G["idx"][y[0]]]],
                H["elts"][H["T"][H["idx"][x[1]]][H["idx"][y[1]]]])
    return table_group(elts, mul)


def dihedral(n):
    """(k, s) is r^k s^s; s r s^-1 = r^-1."""
    return table_group([(k, s) for k in range(n) for s in range(2)],
                       lambda x, y: ((x[0] + (y[0] if x[1] == 0 else -y[0])) % n, (x[1] + y[1]) % 2))


def dicyclic(n):
    """(k, s) is a^k x^s with a of order 2n, x^2 = a^n, x a x^-1 = a^-1; n = 2 gives Q_8."""
    m = 2 * n

    def mul(x, y):
        (k, s), (l, t) = x, y
        if s == 0:
            return ((k + l) % m, t)
        if t == 0:
            return ((k - l) % m, 1)
        return ((k - l + n) % m, 0)
    return table_group([(k, s) for k in range(m) for s in range(2)], mul)


def metacyclic(m, r):
    """(k, s) is a^k b^s with a^m = b^2 = e and b a b^-1 = a^r (r^2 = 1 mod m)."""
    return table_group([(k, s) for k in range(m) for s in range(2)],
                       lambda x, y: ((x[0] + (r ** x[1]) * y[0]) % m, (x[1] + y[1]) % 2))


def perm_group(gens):
    n = len(gens[0])
    idp = tuple(range(n))
    G, frontier = {idp}, [idp]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                k = tuple(h[g[i]] for i in range(n))
                if k not in G:
                    G.add(k)
                    new.append(k)
        frontier = new
    return table_group(sorted(G), lambda a, b: tuple(a[b[i]] for i in range(n)))


def c7_by_c3():
    """(k, s) is a^k b^s with a^7 = b^3 = e and b a b^-1 = a^2."""
    return table_group([(k, s) for k in range(7) for s in range(3)],
                       lambda x, y: ((x[0] + (2 ** x[1]) * y[0]) % 7, (x[1] + y[1]) % 3))


def mul(G, a, b):
    return G["T"][a][b]


def closure(G, S):
    H = {G["e"]} | set(S)
    frontier = list(H)
    while frontier:
        new = []
        for a in frontier:
            for b in list(H):
                for c in (G["T"][a][b], G["T"][b][a]):
                    if c not in H:
                        H.add(c)
                        new.append(c)
        frontier = new
    return frozenset(H)


_SUBS = {}


def subgroups(G):
    key = id(G)
    if key in _SUBS and _SUBS[key][0] is G:
        return _SUBS[key][1]
    subs = {closure(G, [g]) for g in range(G["n"])}
    changed = True
    while changed:
        changed = False
        for H in list(subs):
            for g in range(G["n"]):
                if g not in H:
                    K = closure(G, list(H) + [g])
                    if K not in subs:
                        subs.add(K)
                        changed = True
    _SUBS[key] = (G, sorted(subs, key=lambda H: (len(H), sorted(H))))   # keeps G alive, so ids are not reused
    return _SUBS[key][1]


def gen(G, *names):
    return closure(G, [G["idx"][x] for x in names])


def order(G, g):
    k, x = 1, g
    while x != G["e"]:
        x = G["T"][x][g]
        k += 1
    return k


def order_profile(G):
    return tuple(sorted(Counter(order(G, g) for g in range(G["n"])).items()))


def conj(G, g, H):
    return frozenset(G["T"][G["T"][g][h]][G["inv"][g]] for h in H)


def is_normal(G, H):
    return all(conj(G, g, H) == H for g in range(G["n"]))


def abelian(G):
    return all(G["T"][a][b] == G["T"][b][a] for a in range(G["n"]) for b in range(G["n"]))


def centraliser(G, H):
    return frozenset(g for g in range(G["n"]) if all(G["T"][g][h] == G["T"][h][g] for h in H))


def normaliser(G, H):
    return frozenset(g for g in range(G["n"]) if conj(G, g, H) == H)


def core(G, H):
    out = set(range(G["n"]))
    for g in range(G["n"]):
        out &= conj(G, g, H)
    return frozenset(out)


def normal_closure(G, H):
    S = set()
    for g in range(G["n"]):
        S |= conj(G, g, H)
    return closure(G, S)


def setprod(G, A, B):
    return frozenset(G["T"][a][b] for a in A for b in B)


def join(G, A, B):
    return closure(G, A | B)


def quotient(G, N):
    """The quotient group, its elements the cosets; also the projection as a list."""
    cosets = sorted({frozenset(G["T"][g][n] for n in N) for g in range(G["n"])}, key=sorted)
    rep = {c: min(c) for c in cosets}
    of = {g: c for c in cosets for g in c}
    Q = table_group(cosets, lambda x, y: of[G["T"][rep[x]][rep[y]]])
    proj = [Q["idx"][of[g]] for g in range(G["n"])]
    return Q, proj


def automorphisms(G):
    """All automorphisms, as lists, by brute force over images of a generating pair or triple."""
    n = G["n"]
    gens = []
    for g in range(n):
        if closure(G, gens) == frozenset(range(n)):
            break
        if g not in closure(G, gens):
            gens.append(g)
    out = []
    for imgs in permutations(range(n), len(gens)):
        f = {G["e"]: G["e"]}
        for g, h in zip(gens, imgs):
            f[g] = h
        frontier = list(f)
        ok = True
        while frontier and ok:
            new = []
            for a in frontier:
                for g in gens:
                    b, fb = G["T"][a][g], G["T"][f[a]][f[g]]
                    if b in f:
                        if f[b] != fb:
                            ok = False
                            break
                    else:
                        f[b] = fb
                        new.append(b)
                if not ok:
                    break
            frontier = new
        if ok and len(f) == n and len(set(f.values())) == n and all(
                f[G["T"][a][b]] == G["T"][f[a]][f[b]] for a in range(n) for b in range(n)):
            out.append(tuple(f[g] for g in range(n)))
    return sorted(set(out))


def sub_poset(G):
    return subgroups(G), sub


def sub_isomorphic(G, H):
    return isomorphic(subgroups(G), sub, subgroups(H), sub)


def middle_antichain(G):
    """n if Sub(G) is a least element, a different greatest element and n pairwise incomparable
    elements between; None otherwise."""
    S = subgroups(G)
    if len(S) < 2:
        return None
    mid = [H for H in S if 1 < len(H) < G["n"]]
    if any(A < B for A in mid for B in mid):
        return None
    return len(mid)


C = cyclic
S3 = perm_group([(1, 0, 2), (1, 2, 0)])
A4 = perm_group([(1, 2, 0, 3), (1, 0, 3, 2)])
S4 = perm_group([(1, 0, 2, 3), (1, 2, 3, 0)])
V4 = dprod(C(2), C(2))
D4 = dihedral(4)
Q8 = dicyclic(2)
C3C3 = dprod(C(3), C(3))
C4C2 = dprod(C(4), C(2))
C222 = dprod(dprod(C(2), C(2)), C(2))
C8C2 = metacyclic(8, 1)
M16 = metacyclic(8, 5)


def s3el(*cycles):
    p = list(range(3))
    for c in cycles:
        c = [x - 1 for x in c]
        for i, x in enumerate(c):
            p[x] = c[(i + 1) % len(c)]
    return S3["idx"][tuple(p)]


t12, t13, t23, c123 = s3el((1, 2)), s3el((1, 3)), s3el((2, 3)), s3el((1, 2, 3))
E3 = frozenset([S3["e"]])
H12, H13, H23 = closure(S3, [t12]), closure(S3, [t13]), closure(S3, [t23])
A3 = closure(S3, [c123])
ALL3 = frozenset(range(6))
assert len(subgroups(S3)) == 6 and len(A3) == 3


# --- grp.order.pair-c12-and-two-subsets ----------------------------------------------
C12 = C(12)
S12 = subgroups(C12)
assert sorted(len(H) for H in S12) == [1, 2, 3, 4, 6, 12]
for d in divisors(12):
    assert [H for H in S12 if len(H) == d] == [closure(C12, [(12 // d) % 12])]   # <a^(12/d)>
cov_sub = {(len(A), len(B)) for (A, B) in covers(S12, sub)}
D12 = divisors(12)
cov_div = covers(D12, divides)
assert cov_div == {(1, 2), (1, 3), (2, 4), (2, 6), (3, 6), (4, 12), (6, 12)}
assert cov_sub == cov_div
assert embedding(S12, sub, divides, len)
P2 = [frozenset(s) for s in ([], ["a"], ["b"], ["a", "b"])]
match = {P2[0]: 1, P2[1]: 3, P2[2]: 5, P2[3]: 15}
assert all((A <= B) == divides(match[A], match[B]) for A in P2 for B in P2)
assert isos(P2, sub, P2, sub, count=True) == 2
assert isos(D12, divides, D12, divides, count=True) == 1
assert isos(S12, sub, D12, divides, count=True) == 1
assert [x for x in D12 if sum(1 for (a, b) in cov_div if a == x) == 2] == [1, 2]
one_way = {P2[0]: 1, P2[1]: 2, P2[2]: 4, P2[3]: 8}
assert preserving(P2, sub, divides, one_way.get) and not embedding(P2, sub, divides, one_way.get)
assert divides(2, 4) and not P2[1] <= P2[2]
done("grp.order.pair-c12-and-two-subsets")


# --- grp.order.eg-subsets-as-squarefree-divisors -------------------------------------
for n in (15, 30, 210):
    primes = sorted(factor(n))
    assert all(e == 1 for e in factor(n).values())
    toset = {d: frozenset(p for p in primes if d % p == 0) for d in divisors(n)}
    assert len(set(toset.values())) == 2 ** len(primes) == len(divisors(n))
    assert embedding(divisors(n), divides, sub, toset.get)
assert {d: frozenset(p for p in (3, 5) if d % p == 0) for d in (1, 3, 5, 15)} == {
    1: frozenset(), 3: frozenset([3]), 5: frozenset([5]), 15: frozenset([3, 5])}
assert len(divisors(12)) == 6 and 6 not in {2 ** k for k in range(10)}
# not squarefree: compare atoms and sizes (round-1 objection 1)
for n in range(1, 201):
    fn, Dn = factor(n), divisors(n)
    k = len(fn)
    assert atoms(Dn, divides) == set(fn)                       # the atoms of D(n) are its primes
    prod_ = 1
    for a in fn.values():
        prod_ *= a + 1
    assert len(Dn) == prod_
    assert (len(Dn) == 2 ** k) == all(a == 1 for a in fn.values())
for n in (8, 24, 27, 40, 54, 56):
    Dn = divisors(n)
    m = len(Dn).bit_length() - 1
    assert len(Dn) == 2 ** m and any(a > 1 for a in factor(n).values())
    Pm = [frozenset(c) for j in range(m + 1) for c in combinations(range(m), j)]
    assert len(atoms(Dn, divides)) < m == len(atoms(Pm, sub))
    assert not isomorphic(Dn, divides, Pm, sub)
done("grp.order.eg-subsets-as-squarefree-divisors")


# --- grp.order.eg-divisors-as-exponent-vectors ---------------------------------------
def expvec(n, d):
    return tuple(factor(d).get(p, 0) for p in sorted(factor(n)))


assert [expvec(12, d) for d in (1, 2, 4, 3, 6, 12)] == [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)]
for n in range(1, 201):
    ex = [factor(n)[p] for p in sorted(factor(n))]
    box = list(product(*[range(a + 1) for a in ex]))
    vecs = {d: expvec(n, d) for d in divisors(n)}
    assert sorted(vecs.values()) == sorted(box)
    assert embedding(divisors(n), divides, lambda u, v: all(x <= y for x, y in zip(u, v)), vecs.get)
done("grp.order.eg-divisors-as-exponent-vectors")


# --- grp.order.eg-subgroups-of-c12-c18-c30 -------------------------------------------
swap = {2 ** i * 3 ** j: 3 ** i * 2 ** j for i in range(3) for j in range(2)}
assert [swap[d] for d in (1, 2, 4, 3, 6, 12)] == [1, 3, 9, 2, 6, 18]
assert embedding(D12, divides, divides, swap.get) and sorted(swap.values()) == divisors(18)
assert sub_isomorphic(C(12), C(18))
assert len(subgroups(C(30))) == 8 and len(subgroups(C(12))) == 6
assert not sub_isomorphic(C(12), C(30))
done("grp.order.eg-subgroups-of-c12-c18-c30")


# --- grp.order.eg-order-reversing-bijections -----------------------------------------
for n in (12, 36, 30):
    D = divisors(n)
    f = lambda d, n=n: n // d
    assert embedding(D, divides, lambda a, b: divides(b, a), f) and all(f(f(d)) == d for d in D)
assert {12 // d for d in coatoms(D12, divides)} == atoms(D12, divides) == {2, 3}
assert coatoms(D12, divides) == {4, 6} and 12 // 4 == 3 and 12 // 6 == 2
X3 = frozenset([1, 2, 3])
P3 = [frozenset(s) for k in range(4) for s in combinations(sorted(X3), k)]
comp = lambda A: X3 - A
assert embedding(P3, sub, sup_, comp)
assert all(comp(A | B) == comp(A) & comp(B) and comp(A & B) == comp(A) | comp(B) for A in P3 for B in P3)
done("grp.order.eg-order-reversing-bijections")


# --- grp.order.eg-s3-and-c3xc3 -------------------------------------------------------
assert subgroups(S3) == sorted([E3, H12, H13, H23, A3, ALL3], key=lambda H: (len(H), sorted(H)))
SC = subgroups(C3C3)
assert sorted(len(H) for H in SC) == [1, 3, 3, 3, 3, 9]
assert {H for H in SC if len(H) == 3} == {gen(C3C3, v) for v in [(1, 0), (0, 1), (1, 1), (1, 2)]}
assert middle_antichain(S3) == 4 and middle_antichain(C3C3) == 4
assert isos(subgroups(S3), sub, SC, sub, count=True) == 24
assert abelian(C3C3) and not abelian(S3)
done("grp.order.eg-s3-and-c3xc3")


# --- grp.order.eg-conjugation-in-s3 --------------------------------------------------
assert conj(S3, c123, H12) == H23 and conj(S3, c123, H23) == H13 and conj(S3, c123, H13) == H12
assert all(conj(S3, c123, H) == H for H in (E3, A3, ALL3))
assert conj(S3, t12, H12) == H12 and conj(S3, t12, H13) == H23 and conj(S3, t12, H23) == H13
perms_induced = {tuple(conj(S3, g, H) for H in (H12, H13, H23)) for g in range(6)}
assert len(perms_induced) == 6
assert all(conj(S3, g, A3) == A3 for g in range(6))
for g in range(6):
    assert embedding(subgroups(S3), sub, sub, lambda H, g=g: conj(S3, g, H))
done("grp.order.eg-conjugation-in-s3")


# --- grp.order.eg-correspondence-in-d4 -----------------------------------------------
r, s, e4 = D4["idx"][(1, 0)], D4["idx"][(0, 1)], D4["e"]
Z = frozenset(g for g in range(8) if all(D4["T"][g][h] == D4["T"][h][g] for h in range(8)))
assert Z == frozenset([e4, D4["idx"][(2, 0)]])
above = [H for H in subgroups(D4) if Z <= H]
listed = [Z, gen(D4, (1, 0)), gen(D4, (2, 0), (0, 1)), gen(D4, (2, 0), (1, 1)), frozenset(range(8))]
assert sorted(above, key=sorted) == sorted(listed, key=sorted) and len(above) == 5
assert listed[2] == frozenset(D4["idx"][x] for x in [(0, 0), (2, 0), (0, 1), (2, 1)])
assert listed[3] == frozenset(D4["idx"][x] for x in [(0, 0), (2, 0), (1, 1), (3, 1)])
QD, pD = quotient(D4, Z)
assert QD["n"] == 4 and all(order(QD, g) <= 2 for g in range(4))
img = lambda H: frozenset(pD[h] for h in H)
assert embedding(above, sub, sub, img) and sorted(map(img, above), key=sorted) == sorted(subgroups(QD), key=sorted)
assert middle_antichain(QD) == 3
done("grp.order.eg-correspondence-in-d4")


# --- grp.order.eg-doubling-is-an-embedding -------------------------------------------
W = range(0, 60)
assert all((m <= n) == (2 * m <= 2 * n) and divides(m, n) == divides(2 * m, 2 * n) for m in W for n in W)
assert 1 not in {2 * n for n in range(1000)}
print("ok grp.order.eg-doubling-is-an-embedding (window only)")


# --- grp.order.eg-centraliser-reverses-order -----------------------------------------
cS = {H: centraliser(S3, H) for H in subgroups(S3)}
assert cS[E3] == ALL3 and cS[ALL3] == E3 and cS[A3] == A3 and all(cS[H] == H for H in (H12, H13, H23))
assert embedding(subgroups(S3), sub, sup_, cS.get) and len(set(cS.values())) == 6
for G in (S3, D4, Q8, A4, V4):
    assert reversing(subgroups(G), sub, sub, lambda H, G=G: centraliser(G, H))
assert all(centraliser(V4, H) == frozenset(range(4)) for H in subgroups(V4))
done("grp.order.eg-centraliser-reverses-order")


# --- grp.order.eg-translations-of-z --------------------------------------------------
WZ = range(-15, 16)
for c in range(-4, 5):
    assert all((m <= n) == (m + c <= n + c) for m in WZ for n in WZ)
assert covers(list(WZ), lambda x, y: x <= y) == {(m, m + 1) for m in range(-15, 15)}   # m + 1 is the only cover of m
print("ok grp.order.eg-translations-of-z (window only)")


# --- grp.order.false-monotone-bijection-is-isomorphism -------------------------------
pts = ["p", "q"]
anti = lambda x, y: x == y
chain = lambda x, y: x == y or (x, y) == ("p", "q")
assert is_partial_order(pts, anti) and is_partial_order(pts, chain)
assert preserving(pts, anti, chain, lambda x: x) and not preserving(pts, chain, anti, lambda x: x)


def all_posets(n):
    """Every partial order on range(n), as a set of strict pairs."""
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    out = []
    for k in range(len(pairs) + 1):
        for rel in combinations(pairs, k):
            R = set(rel)
            leq = lambda x, y, R=R: x == y or (x, y) in R
            if is_partial_order(range(n), leq):
                out.append(leq)
    return out


# an order-preserving injection out of a chain is an embedding (instances: chains of 3 into posets on 3 and 4 points)
for m in (3, 4):
    for leqQ in all_posets(m):
        for f in permutations(range(m), 3):
            if preserving(range(3), lambda x, y: x <= y, leqQ, lambda x: f[x]):
                assert embedding(range(3), lambda x, y: x <= y, leqQ, lambda x: f[x])
done("grp.order.false-monotone-bijection-is-isomorphism")


# --- grp.order.isomorphism-invariants, the anti-isomorphism forms (instances only) ---
# For every poset P on at most 4 points and an anti-isomorphism f: P -> Q (Q the dual of
# P relabelled by a permutation), each of statements 1'-6' (the anti-isomorphism list).
def check_anti(n, leqP, perm):
    P = range(n)
    f = lambda x: perm[x]
    finv = {perm[x]: x for x in P}
    leqQ = lambda w, v: leqP(finv[v], finv[w])
    assert is_partial_order(P, leqQ) and reversing(P, leqP, leqQ, f)
    assert all(leqP(x, y) == leqQ(f(y), f(x)) for x in P for y in P)
    ltP, ltQ = (lambda x, y: lt(leqP, x, y)), (lambda x, y: lt(leqQ, x, y))
    for x in P:  # statement 2'
        maxP, minP = not any(ltP(x, z) for z in P), not any(ltP(z, x) for z in P)
        maxQ, minQ = not any(ltQ(f(x), w) for w in P), not any(ltQ(w, f(x)) for w in P)
        grP, lsP = all(leqP(z, x) for z in P), all(leqP(x, z) for z in P)
        grQ, lsQ = all(leqQ(w, f(x)) for w in P), all(leqQ(f(x), w) for w in P)
        assert (maxP, minP, grP, lsP) == (minQ, maxQ, lsQ, grQ)
        # statement 5': down-set to up-set and back
        assert {f(z) for z in P if leqP(z, x)} == {w for w in P if leqQ(f(x), w)}
        assert {f(z) for z in P if leqP(x, z)} == {w for w in P if leqQ(w, f(x))}
    cP, cQ = covers(P, leqP), covers(P, leqQ)
    for x in P:
        for y in P:
            assert ((x, y) in cP) == ((f(y), f(x)) in cQ)  # statement 3'
            I = [z for z in P if leqP(x, z) and leqP(z, y)]
            assert {f(z) for z in I} == {w for w in P if leqQ(f(y), w) and leqQ(w, f(x))}
            assert reversing(I, leqP, leqQ, f) and all(leqP(a, b) == leqQ(f(b), f(a)) for a in I for b in I)
    for k in range(n + 1):  # statements 1' and 4'
        for S in combinations(P, k):
            fS = [f(s) for s in S]
            for u in P:
                assert all(leqP(s, u) for s in S) == all(leqQ(f(u), w) for w in fS)
                assert all(leqP(u, s) for s in S) == all(leqQ(w, f(u)) for w in fS)
            ubP = [u for u in P if all(leqP(s, u) for s in S)]
            supP = [u for u in ubP if all(leqP(u, v) for v in ubP)]
            lbQ = [w for w in P if all(leqQ(w, v) for v in fS)]
            infQ = [w for w in lbQ if all(leqQ(v, w) for v in lbQ)]
            assert [f(u) for u in supP] == infQ
            chainP = all(leqP(a, b) or leqP(b, a) for a in S for b in S)
            antiP = all(a == b or not (leqP(a, b) or leqP(b, a)) for a in S for b in S)
            assert chainP == all(leqQ(a, b) or leqQ(b, a) for a in fS for b in fS)
            assert antiP == all(a == b or not (leqQ(a, b) or leqQ(b, a)) for a in fS for b in fS)
    # statement 6': counts
    count = lambda pred: sum(1 for x in P if pred(x))
    assert sum(ltP(x, y) for x in P for y in P) == sum(ltQ(w, v) for w in P for v in P)
    assert len(cP) == len(cQ)
    assert count(lambda x: not any(ltP(x, z) for z in P)) == count(lambda w: not any(ltQ(z, w) for z in P))
    assert count(lambda x: not any(ltP(z, x) for z in P)) == count(lambda w: not any(ltQ(w, z) for z in P))
    assert any(all(leqP(z, x) for z in P) for x in P) == any(all(leqQ(w, z) for z in P) for w in P)


for n in range(1, 5):
    for leqP in all_posets(n):
        for perm in ([*range(n)], [*range(n)][::-1]):
            check_anti(n, leqP, perm)
# the witness of round-2 objection 9: on {0 < 1}, the swap restricted to the down-set of 1
# (all of P) is an anti-isomorphism, not an order isomorphism
two = lambda x, y: x <= y
assert not embedding(range(2), two, two, lambda x: 1 - x) and reversing(range(2), two, two, lambda x: 1 - x)
print("ok grp.order.isomorphism-invariants (anti-isomorphism forms; instances only, posets on at most 4 points)")


# --- grp.order.false-monotone-self-bijection-infinite --------------------------------
Wz = range(-12, 13)
prec = lambda m, n: m == n or 0 <= m <= n
assert is_partial_order(Wz, prec)
assert all(prec(m + 1, n + 1) for m in Wz for n in Wz if prec(m, n))
assert prec(0, 1) and not prec(-1, 0)
R = {(x, y) for x in range(-12, 12) for y in range(-12, 12) if prec(x, y)}
assert (0, 1) in R and not any((x + 1, y + 1) == (0, 1) for (x, y) in R)
f_iter = 0
for k in range(1, 50):                     # f^k(0) = k, never 0
    f_iter += 1
    assert f_iter == k and f_iter != 0
print("ok grp.order.false-monotone-self-bijection-infinite (window only)")


# --- grp.order.false-subgroup-poset-determines-group ---------------------------------
assert sub_isomorphic(C(2), C(3)) and sub_isomorphic(S3, C3C3)
assert sub_isomorphic(C8C2, M16) and abelian(C8C2) and not abelian(M16)
assert M16["n"] == C8C2["n"] == 16
done("grp.order.false-subgroup-poset-determines-group")


# --- grp.order.false-lattice-isomorphism-keeps-normality -----------------------------
for f in isos(subgroups(S3), sub, SC, sub):
    for H in (H12, H13, H23):
        assert len(f[H]) == 3 and is_normal(C3C3, f[H]) and not is_normal(S3, H)
same_word = {}
words = {"e": [], "a4": [(4, 0)], "b": [(0, 1)], "a4b": [(4, 1)], "a2": [(2, 0)], "a2b": [(2, 1)],
         "V": [(4, 0), (0, 1)], "a": [(1, 0)], "ab": [(1, 1)], "W": [(2, 0), (0, 1)], "G": [(1, 0), (0, 1)]}
for w, g in words.items():
    same_word[gen(C8C2, *g)] = gen(M16, *g)
assert set(same_word) == set(subgroups(C8C2)) and set(same_word.values()) == set(subgroups(M16)) and len(same_word) == 11
assert embedding(subgroups(C8C2), sub, sub, same_word.get)
assert all(len(same_word[H]) == len(H) for H in same_word)
Bc, Bm = gen(C8C2, (0, 1)), gen(M16, (0, 1))
assert is_normal(C8C2, Bc) and not is_normal(M16, Bm)
a_, b_ = M16["idx"][(1, 0)], M16["idx"][(0, 1)]
assert M16["elts"][M16["T"][M16["T"][a_][b_]][M16["inv"][a_]]] == (4, 1)   # a b a^-1 = a^4 b
done("grp.order.false-lattice-isomorphism-keeps-normality")


# --- grp.order.false-image-preserves-intersections -----------------------------------
ea, eb, eab = V4["idx"][(1, 0)], V4["idx"][(0, 1)], V4["idx"][(1, 1)]
Ga, Gb, Gab = closure(V4, [ea]), closure(V4, [eb]), closure(V4, [eab])
QV, pV = quotient(V4, Gab)
im = lambda H: frozenset(pV[h] for h in H)
assert Ga & Gb == frozenset([V4["e"]]) and len(im(Ga & Gb)) == 1
assert pV[ea] == pV[eb] and im(Ga) == im(Gb) == frozenset(range(2)) and len(im(Ga) & im(Gb)) == 2
pre = lambda B: Gab & B                     # preimage under the inclusion of <ab>
assert pre(Ga) == pre(Gb) == frozenset([V4["e"]])
assert join(V4, Ga, Gb) == frozenset(range(4)) and pre(join(V4, Ga, Gb)) == Gab
done("grp.order.false-image-preserves-intersections")


# --- grp.order.false-normaliser-is-monotone ------------------------------------------
assert normaliser(S3, E3) == ALL3 and normaliser(S3, H12) == H12 and normaliser(S3, ALL3) == ALL3
assert E3 <= H12 and not normaliser(S3, E3) <= normaliser(S3, H12)
assert H12 <= ALL3 and not normaliser(S3, ALL3) <= normaliser(S3, H12)
done("grp.order.false-normaliser-is-monotone")


# --- x.grp.order.order-isomorphism.01 ------------------------------------------------
N_ = range(0, 80)
le = lambda a, b: a <= b
for f, L in [(lambda n: n + 1, le), (lambda n: 2 * n, le), (lambda n: 2 * n, divides), (lambda n: n * n, divides)]:
    assert embedding(N_, L, L, f)
assert 0 not in {n + 1 for n in N_} and 1 not in {2 * n for n in range(200)} and 2 not in {n * n for n in range(200)}
assert divides(1, 2) and not divides(2, 3) and not divides(3, 2)          # (b) neither
assert not (2 <= 1) and not divides(4, 2) and not divides(4, 1)           # not reversing: (a), (c)/(d), (g)
assert reversing(D12, divides, divides, lambda d: 12 // d) and not preserving(D12, divides, divides, lambda d: 12 // d)
assert embedding(P3, sub, sup_, comp) and not preserving(P3, sub, sub, comp)
done("x.grp.order.order-isomorphism.01")


# --- x.grp.order.order-isomorphism.02 ------------------------------------------------
S3s = subgroups(S3)
maps = {
    "conj": lambda H: conj(S3, c123, H), "cap": lambda H: H & A3, "times": lambda H: setprod(S3, H, A3),
    "cent": lambda H: centraliser(S3, H), "norm": lambda H: normaliser(S3, H),
    "core": lambda H: core(S3, H), "ncl": lambda H: normal_closure(S3, H)}
verdict = {k: (preserving(S3s, sub, sub, f), reversing(S3s, sub, sub, f), embedding(S3s, sub, sub, f))
           for k, f in maps.items()}
assert verdict == {"conj": (True, False, True), "cap": (True, False, False), "times": (True, False, False),
                   "cent": (False, True, False), "norm": (False, False, False),
                   "core": (True, False, False), "ncl": (True, False, False)}
assert all(maps["cap"](H) == E3 and maps["times"](H) == ALL3 and maps["core"](H) == E3
           and maps["ncl"](H) == ALL3 and maps["cent"](H) == H for H in (H12, H13, H23))
assert len({maps["cent"](H) for H in S3s}) == 6
assert all(maps["norm"](H) == ALL3 for H in (E3, A3, ALL3))                  # (e): three subgroups share a value
assert all(maps["norm"](H) == H for H in (H12, H13, H23))
# "Where else": H -> H & <ab> in V_4 is the preimage map of the inclusion of <ab>
assert Ga & Gab == Gb & Gab == frozenset([V4["e"]]) and join(V4, Ga, Gb) & Gab == Gab
for k in ("conj", "cap", "times", "core", "ncl"):
    f = maps[k]
    assert f(E3) < f(ALL3)
# the general verdicts, tested on more groups
for G in (S3, D4, Q8, A4, V4, C4C2):
    Ss = subgroups(G)
    normals = [N for N in Ss if is_normal(G, N)]
    for g in range(G["n"]):
        assert embedding(Ss, sub, sub, lambda H, g=g: conj(G, g, H))
    for K in Ss:
        assert preserving(Ss, sub, sub, lambda H, K=K: H & K)
    for N in normals:
        assert preserving(Ss, sub, sub, lambda H, N=N: setprod(G, H, N))
    assert preserving(Ss, sub, sub, lambda H: core(G, H))
    assert preserving(Ss, sub, sub, lambda H: normal_closure(G, H))
    assert reversing(Ss, sub, sub, lambda H: centraliser(G, H))
done("x.grp.order.order-isomorphism.02")


# --- Exercise 3 (instances only; the unit is not marked script) ----------------------
for n in range(0, 7):
    X = range(n)
    subsets = [frozenset(c) for k in range(n + 1) for c in combinations(X, k)]
    chi = lambda E, n=n: tuple(1 if i in E else 0 for i in range(n))
    if n <= 4:
        assert embedding(subsets, sub, lambda u, v: all(x <= y for x, y in zip(u, v)), chi)
        assert len({chi(E) for E in subsets}) == 2 ** n
    assert sum(1 for E in subsets for F in subsets if E <= F) == 3 ** n
print("ok x.grp.order.order-isomorphism.03 (instances only)")


# --- x.grp.order.order-isomorphism.04 ------------------------------------------------
def count_monotone(k, m, leqP):
    tot = emb = 0
    for f in product(range(m), repeat=k):
        if preserving(range(k), leqP, le, lambda x: f[x]):
            tot += 1
            emb += embedding(range(k), leqP, le, lambda x: f[x])
    return tot, emb


assert count_monotone(3, 4, le) == (20, 4)
assert count_monotone(3, 4, lambda x, y: x == y)[0] == 64
for k in range(1, 5):
    for m in range(1, 6):
        assert count_monotone(k, m, le) == (comb(m + k - 1, k), comb(m, k))
done("x.grp.order.order-isomorphism.04")


# --- x.grp.order.order-isomorphism.05 ------------------------------------------------
assert 0 not in {n + 1 for n in range(1000)}            # n -> n + 1 is injective on N and misses 0
assert (0, 1) in R and all((x + 1, y + 1) != (0, 1) for (x, y) in R)
print("ok x.grp.order.order-isomorphism.05 (window only)")


# --- x.grp.order.order-isomorphism.06 ------------------------------------------------
P6 = lambda x, y: x == y or (x, y) == (0, 2)
assert is_partial_order(range(3), P6) and preserving(range(3), P6, le, lambda x: x)
assert (0, 2) in covers(range(3), P6) and (0, 2) not in covers(range(3), le)
done("x.grp.order.order-isomorphism.06")


# --- x.grp.order.order-isomorphism.08 ------------------------------------------------
R8 = range(-45, 46)        # Bezout coefficients for a, b <= 40 can be taken of size at most 40
for a in range(0, 41):
    for b in range(0, 41):
        d = gcd(a, b)
        span = {a * x + b * y for x in R8 for y in R8}
        assert d in span and all(divides(d, t) for t in span)   # so aZ + bZ = dZ
        lower = [c for c in range(0, 41) if divides(c, a) and divides(c, b)]
        if a or b:
            assert [c for c in lower if all(divides(x, c) for x in lower)] == [d] and d == max(lower)
        if a and b:
            m = a * b // d
            upper = [c for c in range(0, 1601) if divides(a, c) and divides(b, c)]
            assert m in upper and all(divides(m, c) for c in upper)
            assert m == min(c for c in upper if c > 0)
assert gcd(12, 18) == 6 and 12 * 18 // gcd(12, 18) == 36
done("x.grp.order.order-isomorphism.08")


# --- x.grp.order.order-isomorphism.09 ------------------------------------------------
def interval_above(G, N):
    return [H for H in subgroups(G) if N <= H]


assert len(interval_above(D4, Z)) == 5
assert len(subgroups(C(12))) == 6 and sorted(m for m in range(1, 13) if 12 % m == 0) == [1, 2, 3, 4, 6, 12]
VS4 = frozenset(S4["idx"][p] for p in [(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)])
assert is_normal(S4, VS4)
IV = interval_above(S4, VS4)
assert len(subgroups(S4)) == 30 and len(IV) == 6 and sorted(len(H) for H in IV) == [4, 8, 8, 8, 12, 24]
QS, _ = quotient(S4, VS4)
assert not abelian(QS) and QS["n"] == 6 and sub_isomorphic(QS, S3)
# (c) as an instance of the second isomorphism theorem: H the stabiliser of 4 (point 3 here)
HS4 = frozenset(i for p, i in S4["idx"].items() if p[3] == 3)
assert len(HS4) == 6 and HS4 & VS4 == frozenset([S4["e"]])
assert len({mul(S4, h, v) for h in HS4 for v in VS4}) == 24
assert isomorphic(IV, sub, subgroups(S3), sub) and middle_antichain(S3) == 4
minus1 = Q8["idx"][(2, 0)]
Zq = frozenset([Q8["e"], minus1])
IQ = interval_above(Q8, Zq)
assert len(IQ) == 5 and all(minus1 in H for H in subgroups(Q8) if len(H) > 1)
assert isomorphic(IQ, sub, subgroups(V4), sub)
done("x.grp.order.order-isomorphism.09")


# --- x.grp.order.order-isomorphism.10 ------------------------------------------------
eight = {"C8": C(8), "C4xC2": C4C2, "C2^3": C222, "D4": D4, "Q8": Q8}
table = {k: (len(subgroups(G)), len(atoms(*sub_poset(G))), len(coatoms(*sub_poset(G)))) for k, G in eight.items()}
assert table == {"C8": (4, 1, 1), "C4xC2": (8, 3, 3), "C2^3": (16, 7, 7), "D4": (10, 5, 3), "Q8": (6, 1, 3)}
for G in eight.values():
    assert all(len(H) == 2 for H in atoms(*sub_poset(G))) and all(len(H) == 4 for H in coatoms(*sub_poset(G)))
assert len(set(table.values())) == 5


def self_dual(G):
    return isomorphic(subgroups(G), sub, subgroups(G), sup_)


# self-duality: every group of order below 8 (C_1, ..., C_7, V_4, S_3) and C_8, C_4 x C_2, C_2^3; not D_4, Q_8
assert all(self_dual(G) for G in [C(k) for k in range(1, 9)] + [V4, S3, C4C2, C222])
assert not self_dual(D4) and not self_dual(Q8)
done("x.grp.order.order-isomorphism.10")


# --- x.grp.order.order-isomorphism.11 ------------------------------------------------
small = {
    4: [("C4", C(4)), ("V4", V4)],
    6: [("C6", C(6)), ("S3", S3)],
    8: list(eight.items()),
    9: [("C9", C(9)), ("C3xC3", C3C3)],
    10: [("C10", C(10)), ("D5", dihedral(5))],
    12: [("C12", C(12)), ("C6xC2", dprod(C(6), C(2))), ("D6", dihedral(6)), ("A4", A4), ("Dic3", dicyclic(3))],
    14: [("C14", C(14)), ("D7", dihedral(7))],
}
counts = {name: len(subgroups(G)) for L in small.values() for name, G in L}
assert counts == {"C4": 3, "V4": 5, "C6": 4, "S3": 6, "C8": 4, "C4xC2": 8, "C2^3": 16, "D4": 10, "Q8": 6,
                  "C9": 3, "C3xC3": 6, "C10": 4, "D5": 8, "C12": 6, "C6xC2": 10, "D6": 16, "A4": 10,
                  "Dic3": 8, "C14": 4, "D7": 10}
by_order = lambda G: sorted(Counter(len(H) for H in subgroups(G)).items())
assert by_order(small[12][1][1]) == [(1, 1), (2, 3), (3, 1), (4, 1), (6, 3), (12, 1)]
assert by_order(small[12][2][1]) == [(1, 1), (2, 7), (3, 1), (4, 3), (6, 3), (12, 1)]
assert by_order(A4) == [(1, 1), (2, 3), (3, 4), (4, 1), (12, 1)]
assert by_order(small[12][4][1]) == [(1, 1), (2, 1), (3, 1), (4, 3), (6, 1), (12, 1)]
assert len(atoms(*sub_poset(small[12][1][1]))) == 4 and len(atoms(*sub_poset(A4))) == 7
for n, L in small.items():
    profiles = [(order_profile(G), abelian(G)) for _, G in L]
    assert len(set(profiles)) == len(L)                       # pairwise non-isomorphic groups
    for (n1, G1), (n2, G2) in combinations(L, 2):
        assert not sub_isomorphic(G1, G2), (n1, n2)
for G in (C8C2, M16):
    def nm(x, G=G):
        return G["idx"][x]
    for k in range(8):
        o = order(G, nm((k, 1)))
        assert o == (2 if k % 4 == 0 else 4 if k % 4 == 2 else 8)
    sq = [G["elts"][G["T"][nm((k, 1))][nm((k, 1))]] for k in range(8)]
    assert sq == ([(2 * k % 8, 0) for k in range(8)] if G is C8C2 else [(6 * k % 8, 0) for k in range(8)])
    assert sorted(G["elts"][g] for g in range(16) if order(G, g) == 2) == [(0, 1), (4, 0), (4, 1)]
    assert sorted(G["elts"][g] for g in range(16) if order(G, g) == 4) == [(2, 0), (2, 1), (6, 0), (6, 1)]
    Wg = gen(G, (2, 0), (0, 1))
    assert Wg == frozenset(g for g in range(16) if order(G, g) <= 4) and len(Wg) == 8
    assert gen(G, (1, 1)) == frozenset(nm((k, 0)) for k in (0, 2, 4, 6)) | frozenset(nm((k, 1)) for k in (1, 3, 5, 7))
    assert gen(G, (2, 1)) == frozenset(nm(x) for x in [(0, 0), (2, 1), (4, 0), (6, 1)])
    assert len(subgroups(G)) == 11
    named = {w: gen(G, *g) for w, g in words.items()}
    cv = {(x, y) for x in named for y in named if (named[x], named[y]) in covers(subgroups(G), sub)}
    assert cv == {("e", "a4"), ("e", "b"), ("e", "a4b"), ("a4", "a2"), ("a4", "a2b"), ("a4", "V"),
                  ("b", "V"), ("a4b", "V"), ("a2", "a"), ("a2", "ab"), ("a2", "W"), ("a2b", "W"),
                  ("V", "W"), ("a", "G"), ("ab", "G"), ("W", "G")}
assert (5 * 5) % 8 == 1
done("x.grp.order.order-isomorphism.11")


# --- x.grp.order.order-isomorphism.12 ------------------------------------------------
def E(n):
    return sorted(factor(n).values())


assert E(12) == E(18) == E(20) == [1, 2] and E(30) == [1, 1, 1] and E(36) == [2, 2] and E(8) == [3]
six = [12, 18, 20, 30, 36, 8]
for m in six:
    for n in six:
        assert isomorphic(divisors(m), divides, divisors(n), divides) == (E(m) == E(n))
assert set(factor(60).values()) == {2, 1} and E(60) == [1, 1, 2] and len(divisors(60)) == 12
for m in range(1, 121):
    for n in range(m, 121):
        if len(divisors(m)) == len(divisors(n)):
            assert isomorphic(divisors(m), divides, divisors(n), divides) == (E(m) == E(n))
        else:
            assert E(m) != E(n)
for n in (12, 30, 36, 60):
    for q in factor(n):
        T = [x for x in divisors(n) if x != 1 and {p for p in atoms(divisors(n), divides) if divides(p, x)} == {q}]
        assert T == [q ** j for j in range(1, factor(n)[q] + 1)]
done("x.grp.order.order-isomorphism.12")


# --- x.grp.order.order-isomorphism.13 ------------------------------------------------
for k in range(1, 7):
    assert isos(range(k), le, range(k), le, count=True) == 1
for n, fact in [(0, 1), (1, 1), (2, 2), (3, 6), (4, 24)]:
    Pn = [frozenset(c) for k in range(n + 1) for c in combinations(range(n), k)]
    auts = isos(Pn, sub, Pn, sub)
    assert len(auts) == fact
    induced = {tuple(sorted((tuple(sorted(A)), tuple(sorted(frozenset(s[x] for x in A)))) for A in Pn))
               for s in permutations(range(n))}
    assert induced == {tuple(sorted((tuple(sorted(A)), tuple(sorted(f[A]))) for A in Pn)) for f in auts}
assert isos(divisors(30), divides, divisors(30), divides, count=True) == 6
assert isos(D12, divides, D12, divides, count=True) == 1
done("x.grp.order.order-isomorphism.13")


# --- x.grp.order.order-isomorphism.14 ------------------------------------------------
def induced_hom(G):
    Ss = subgroups(G)
    auts = automorphisms(G)
    images = [tuple(frozenset(a[h] for h in H) for H in Ss) for a in auts]
    ident = tuple(Ss)
    kernel = sum(1 for im_ in images if im_ == ident)
    return len(auts), kernel, len(set(images)), isos(Ss, sub, Ss, sub, count=True)


assert induced_hom(C(6)) == (2, 2, 1, 2)
assert induced_hom(V4) == (6, 1, 6, 6)
assert induced_hom(S3) == (6, 1, 6, 24)
swap6 = {H: H for H in subgroups(C(6))}
two, three = [H for H in subgroups(C(6)) if len(H) == 2][0], [H for H in subgroups(C(6)) if len(H) == 3][0]
swap6[two], swap6[three] = three, two
assert embedding(subgroups(C(6)), sub, sub, swap6.get) and len(swap6[two]) != len(two)
for a in automorphisms(S3):
    assert frozenset(a[h] for h in A3) == A3
done("x.grp.order.order-isomorphism.14")


# --- x.grp.order.order-isomorphism.15 ------------------------------------------------
def check_hom(G, H, f, surjective):
    SG, SH = subgroups(G), subgroups(H)
    img_ = lambda A: frozenset(f[a] for a in A)
    pre_ = lambda Bq: frozenset(g for g in range(G["n"]) if f[g] in Bq)
    res = {"a": True, "b": True, "c": True, "d": True}
    for A1 in SG:
        for A2 in SG:
            res["a"] &= img_(join(G, A1, A2)) == join(H, img_(A1), img_(A2))
            res["c"] &= img_(A1 & A2) == img_(A1) & img_(A2)
    for B1 in SH:
        for B2 in SH:
            res["b"] &= pre_(B1 & B2) == pre_(B1) & pre_(B2)
            res["d"] &= pre_(join(H, B1, B2)) == join(G, pre_(B1), pre_(B2))
    return res


seen = {"c": False, "d": False}
for G in (V4, S3, D4, Q8, C4C2):
    for N in subgroups(G):
        if is_normal(G, N):
            Qg, p = quotient(G, N)
            res = check_hom(G, Qg, p, True)
            assert res["a"] and res["b"] and res["d"]          # (e): projections are surjective
            seen["c"] |= not res["c"]
    for K in subgroups(G):
        Kl = sorted(K)
        KG = table_group(Kl, lambda x, y, G=G: G["T"][x][y])
        incl = [KG["elts"][i] for i in range(KG["n"])]
        res = check_hom(KG, G, incl, False)
        assert res["a"] and res["b"] and res["c"]
        seen["d"] |= not res["d"]
assert seen == {"c": True, "d": True}
done("x.grp.order.order-isomorphism.15")


# --- x.grp.order.order-isomorphism.16 ------------------------------------------------
Z4 = ["a", "b", "c", "d"]
strict = {("a", "c"), ("b", "c"), ("b", "d")}
zz = lambda x, y: x == y or (x, y) in strict
assert is_partial_order(Z4, zz)
down = {x: frozenset(y for y in Z4 if zz(y, x)) for x in Z4}
assert down == {"a": frozenset("a"), "b": frozenset("b"), "c": frozenset("abc"), "d": frozenset("bd")}
assert embedding(Z4, zz, sub, down.get)
Sd = {d: frozenset(q for q in (2, 3, 4) if d % q == 0) for d in D12}
assert [Sd[d] for d in (1, 2, 4, 3, 6, 12)] == [frozenset(), frozenset([2]), frozenset([2, 4]), frozenset([3]),
                                                frozenset([2, 3]), frozenset([2, 3, 4])]
assert embedding(D12, divides, sub, Sd.get) and len(set(Sd.values())) == 6 and 2 ** 2 < 6
assert embedding(D12, divides, lambda u, v: u[0] <= v[0] and u[1] <= v[1], lambda d: expvec(12, d))
done("x.grp.order.order-isomorphism.16")


# --- x.grp.order.order-isomorphism.17 ------------------------------------------------
found = {}
for L in small.values():
    for name, G in L:
        found[name] = middle_antichain(G)
for p in (2, 3, 5, 7, 11, 13):
    found["C%d" % p] = middle_antichain(C(p))
found.update({"C15": middle_antichain(C(15)), "C1": None})
assert found["C2"] == found["C3"] == found["C5"] == found["C7"] == 0
assert found["C4"] == found["C9"] == 1
assert found["C6"] == found["C10"] == found["C14"] == found["C15"] == 2
assert found["V4"] == 3 and found["S3"] == found["C3xC3"] == 4
assert found["D5"] == 6 and found["D7"] == 8
for name in ("C8", "C4xC2", "C2^3", "D4", "Q8", "C12", "C6xC2", "D6", "A4", "Dic3"):
    assert found[name] is None
assert {v for v in found.values() if v is not None} == {0, 1, 2, 3, 4, 6, 8}
assert middle_antichain(dprod(C(5), C(5))) == 6 and middle_antichain(c7_by_c3()) == 8
assert not abelian(c7_by_c3()) and c7_by_c3()["n"] == 21
assert middle_antichain(dprod(C(2), C(2))) == 2 + 1 and middle_antichain(C(1)) is None
done("x.grp.order.order-isomorphism.17")
