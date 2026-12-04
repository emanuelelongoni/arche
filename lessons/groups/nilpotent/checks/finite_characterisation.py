"""Checks of the concrete claims in 06-finite-characterisation.md.

Run from the cluster directory: python3 checks/finite_characterisation.py
Plain Python. Groups are permutation groups; a permutation of {0, ..., n-1} is a tuple p with p[i] the image of i.
Products compose right to left, as in the lesson: (p q)(i) = p(q(i)). Points are numbered from 0 here.
Commutators follow the cluster's convention [x, y] = x^-1 y^-1 x y.
"""
from itertools import product
from math import gcd

# --------------------------------------------------------------------------------------------------
# A small toolkit for finite permutation groups


def mul(p, q):
    return tuple(p[i] for i in q)


def inv(p):
    out = [0] * len(p)
    for i, j in enumerate(p):
        out[j] = i
    return tuple(out)


def ident(n):
    return tuple(range(n))


def cyc(n, *cycles):
    """The permutation of {0..n-1} with the given cycles."""
    p = list(range(n))
    for c in cycles:
        for k, a in enumerate(c):
            p[a] = c[(k + 1) % len(c)]
    return tuple(p)


def comm(x, y):
    return mul(mul(inv(x), inv(y)), mul(x, y))


def closure(gens, n):
    e = ident(n)
    elems = {e}
    frontier = [e]
    gens = list(gens)
    while frontier:
        new = []
        for a in frontier:
            for g in gens:
                b = mul(a, g)
                if b not in elems:
                    elems.add(b)
                    new.append(b)
        frontier = new
    return frozenset(elems)


def order(x):
    e = ident(len(x))
    k, y = 1, x
    while y != e:
        y = mul(y, x)
        k += 1
    return k


def degree(G):
    return len(next(iter(G)))


def gen(G, S):
    return closure(S, degree(G)) if S else frozenset({ident(degree(G))})


def cyclic_subgroups(G):
    return {gen(G, [x]) for x in G}


def all_subgroups(G):
    cyc_subs = cyclic_subgroups(G)
    subs = set(cyc_subs)
    frontier = set(cyc_subs)
    while frontier:
        new = set()
        for H in frontier:
            for C in cyc_subs:
                if not C <= H:
                    J = gen(G, list(H | C))
                    if J not in subs:
                        new.add(J)
        subs |= new
        frontier = new
    return subs


def is_normal(H, G):
    return all(mul(mul(g, h), inv(g)) in H for g in G for h in H)


def normaliser(H, G):
    return frozenset(g for g in G if all(mul(mul(g, h), inv(g)) in H for h in H))


def centre(G):
    return frozenset(z for z in G if all(mul(z, g) == mul(g, z) for g in G))


def commutator_subgroup(A, B, G):
    return gen(G, list({comm(a, b) for a in A for b in B}))


def lower_central_series(G):
    series = [G]
    while True:
        nxt = commutator_subgroup(series[-1], G, G)
        if nxt == series[-1]:
            return series
        series.append(nxt)


def upper_central_series(G):
    e = ident(degree(G))
    series = [frozenset({e})]
    while True:
        Z = series[-1]
        nxt = frozenset(x for x in G if all(comm(x, g) in Z for g in G))
        if nxt == Z:
            return series
        series.append(nxt)


def is_nilpotent(G):
    return len(lower_central_series(G)[-1]) == 1


def nilpotency_class(G):
    lcs = lower_central_series(G)
    assert len(lcs[-1]) == 1
    return len(lcs) - 1


def derived_length(G):
    k, H = 0, G
    while len(H) > 1:
        H2 = commutator_subgroup(H, H, G)
        assert H2 != H
        H, k = H2, k + 1
    return k


def primes_of(n):
    ps, p = [], 2
    while n > 1:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1
    return ps


def p_part(n, p):
    q = 1
    while n % p == 0:
        n //= p
        q *= p
    return q


def sylows(G, p, subs=None):
    subs = subs if subs is not None else all_subgroups(G)
    return [H for H in subs if len(H) == p_part(len(G), p)]


def maximal_subgroups(G, subs=None):
    subs = subs if subs is not None else all_subgroups(G)
    proper = [H for H in subs if H != G]
    return [H for H in proper if not any(H < K for K in proper)]


def normal_closure(H, K, G):
    """The normal closure of H in K."""
    return gen(G, list({mul(mul(k, h), inv(k)) for k in K for h in H}))


def is_subnormal(H, G):
    K = G
    while True:
        L = normal_closure(H, K, G)
        if L == K:
            return K == H
        K = L


def elements_of_prime_power_order(G, p):
    return [x for x in G if p_part(order(x), p) == order(x)]


def direct_product(*groups):
    """Direct product of permutation groups, acting on disjoint sets of points."""
    degs = [degree(G) for G in groups]
    n = sum(degs)
    elems = []
    for combo in product(*groups):
        out, shift = [], 0
        for p, d in zip(combo, degs):
            out.extend(i + shift for i in p)
            shift += d
        elems.append(tuple(out))
    return frozenset(elems)


def factor_embedding(groups, k):
    """The image of the k-th factor inside direct_product(*groups)."""
    degs = [degree(G) for G in groups]
    shift = sum(degs[:k])
    n = sum(degs)
    out = []
    for p in groups[k]:
        full = list(range(n))
        for i, j in enumerate(p):
            full[i + shift] = j + shift
        out.append(tuple(full))
    return frozenset(out)


def order_counts(G):
    counts = {}
    for x in G:
        counts[order(x)] = counts.get(order(x), 0) + 1
    return counts


def automorphism_count(G, gens):
    """Number of automorphisms of G = <gens>, by trying every assignment of images to the generators."""
    n = degree(G)
    e = ident(n)
    count = 0
    for images in product(*[[y for y in G if order(y) == order(g)] for g in gens]):
        phi = {e: e}
        frontier = [e]
        ok = True
        while frontier and ok:
            new = []
            for a in frontier:
                for g, im in zip(gens, images):
                    b, c = mul(a, g), mul(phi[a], im)
                    if b in phi:
                        if phi[b] != c:
                            ok = False
                            break
                    else:
                        phi[b] = c
                        new.append(b)
                if not ok:
                    break
            frontier = new
        if ok and len(set(phi.values())) == len(G):
            count += 1
    return count


def done(unit):
    print("ok", unit)


# --------------------------------------------------------------------------------------------------
# The groups

def cyclic(n):
    return closure([cyc(n, list(range(n)))], n) if n > 1 else frozenset({(0,)})


def dihedral(n):
    """D_n, of order 2n, acting on the vertices 0..n-1 of an n-gon."""
    r = cyc(n, list(range(n)))
    s = tuple((-i) % n for i in range(n))
    return closure([r, s], n)


S3 = closure([cyc(3, [0, 1]), cyc(3, [0, 1, 2])], 3)
S4 = closure([cyc(4, [0, 1]), cyc(4, [0, 1, 2, 3])], 4)
A4 = closure([cyc(4, [0, 1, 2]), cyc(4, [0, 1], [2, 3])], 4)
D4 = dihedral(4)
D5 = dihedral(5)
D6 = dihedral(6)
D8 = dihedral(8)

# Q_8 by its regular representation: units +-1, +-i, +-j, +-k numbered 0..7 as 1, i, j, k, -1, -i, -j, -k
_qtab = {('1', x): x for x in '1ijk'}
_qtab.update({(x, '1'): x for x in '1ijk'})
_qtab.update({('i', 'i'): '-1', ('j', 'j'): '-1', ('k', 'k'): '-1', ('i', 'j'): 'k', ('j', 'k'): 'i',
              ('k', 'i'): 'j', ('j', 'i'): '-k', ('k', 'j'): '-i', ('i', 'k'): '-j'})
_qnames = ['1', 'i', 'j', 'k', '-1', '-i', '-j', '-k']


def _qmul(a, b):
    sa, ua = (a[0] == '-'), a.lstrip('-')
    sb, ub = (b[0] == '-'), b.lstrip('-')
    c = _qtab[(ua, ub)]
    neg = sa ^ sb ^ (c[0] == '-')
    return ('-' if neg else '') + c.lstrip('-')


def _qperm(a):
    return tuple(_qnames.index(_qmul(a, b)) for b in _qnames)


Q8 = closure([_qperm('i'), _qperm('j')], 8)

# Dic3 = C_3 x| C_4, the generator of C_4 inverting C_3
Dic3 = closure([cyc(7, [0, 1, 2]), cyc(7, [1, 2], [3, 4, 5, 6])], 7)
# Dic5 = C_5 x| C_4
Dic5 = closure([cyc(9, [0, 1, 2, 3, 4]), cyc(9, [1, 4], [2, 3], [5, 6, 7, 8])], 9)
# C_3 x| C_8, the generator of C_8 inverting C_3
C3C8 = closure([cyc(11, [0, 1, 2]), cyc(11, [1, 2], [3, 4, 5, 6, 7, 8, 9, 10])], 11)
# C_7 x| C_3: x -> x + 1 and x -> 2x on Z/7
C7C3 = closure([cyc(7, [0, 1, 2, 3, 4, 5, 6]), cyc(7, [1, 2, 4], [3, 6, 5])], 7)
# F_20: x -> x + 1 and x -> 2x on Z/5
F20 = closure([cyc(5, [0, 1, 2, 3, 4]), cyc(5, [1, 2, 4, 3])], 5)

# SL_2(F_3) acting on the 8 non-zero vectors of F_3^2
_vecs = [(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]


def _mat_perm(m):
    (a, b), (c, d) = m
    return tuple(_vecs.index(((a * x + b * y) % 3, (c * x + d * y) % 3)) for x, y in _vecs)


SL23 = closure([_mat_perm(((1, 1), (0, 1))), _mat_perm(((1, 0), (1, 1)))], 8)

# The Heisenberg group of order 27 on the points (x, y) of F_3^2, numbered 3x + y: maps (x, y) -> (x + a, y + bx + c)
_pts = [(x, y) for x in range(3) for y in range(3)]
H27 = closure([tuple(_pts.index(((x + 1) % 3, y)) for x, y in _pts),
               tuple(_pts.index((x, (y + x) % 3)) for x, y in _pts)], 9)

C3, C5, C9, C2 = cyclic(3), cyclic(5), cyclic(9), cyclic(2)

assert len(S3) == 6 and len(S4) == 24 and len(A4) == 12 and len(D4) == 8 and len(D5) == 10 and len(D6) == 12
assert len(D8) == 16 and len(Q8) == 8 and len(Dic3) == 12 and len(Dic5) == 20 and len(C3C8) == 24
assert len(C7C3) == 21 and len(F20) == 20 and len(SL23) == 24 and len(H27) == 27
assert len(centre(Q8)) == 2 and len([x for x in Q8 if order(x) == 4]) == 6
assert len(centre(SL23)) == 2

# --------------------------------------------------------------------------------------------------
# grp.nilpotent.pair-c3-x-d4-and-s4

G = direct_product(C3, D4)
assert len(G) == 24
subsG = all_subgroups(G)
P2, P3 = sylows(G, 2, subsG), sylows(G, 3, subsG)
assert len(P2) == 1 and len(P3) == 1
assert P2[0] == factor_embedding([C3, D4], 1) and P3[0] == factor_embedding([C3, D4], 0)
# the 2-elements are exactly the elements of D_4, the 3-elements those of C_3
assert set(elements_of_prime_power_order(G, 2)) == set(P2[0])
assert set(elements_of_prime_power_order(G, 3)) == set(P3[0])
assert all(mul(a, b) == mul(b, a) for a in P2[0] for b in P3[0])
assert order_counts(G) == {1: 1, 2: 5, 3: 2, 4: 2, 6: 10, 12: 4}
assert is_nilpotent(G) and nilpotency_class(G) == 2
assert len(centre(G)) == 6
subsS4 = all_subgroups(S4)
assert len(sylows(S4, 2, subsS4)) == 3 and len(sylows(S4, 3, subsS4)) == 4
assert order_counts(S4) == {1: 1, 2: 9, 3: 8, 4: 6}
assert len(centre(S4)) == 1 and not is_nilpotent(S4)
t, c = cyc(4, [0, 1], [2, 3]), cyc(4, [0, 1, 2])
assert mul(t, c) != mul(c, t)
# in S_4, the elements of 2-power order do not form a subgroup: there are 1 + 9 + 6 = 16 of them
assert len(elements_of_prime_power_order(S4, 2)) == 16
done("grp.nilpotent.pair-c3-x-d4-and-s4")

# --------------------------------------------------------------------------------------------------
# grp.nilpotent.eg-four-nilpotent-groups-split

cases = {
    "C3 x D4": (direct_product(C3, D4), (C3, D4), 20, 12),
    "C5 x Q8": (direct_product(C5, Q8), (C5, Q8), 12, 12),
    "C15": (direct_product(C3, C5), (C3, C5), 4, 4),
    "C4 x C9": (direct_product(cyclic(4), C9), (cyclic(4), C9), 9, 9),
}
assert len(all_subgroups(D4)) == 10 and sum(is_normal(H, D4) for H in all_subgroups(D4)) == 6
assert len(all_subgroups(Q8)) == 6 and all(is_normal(H, Q8) for H in all_subgroups(Q8))
for name, (G, factors, nsub, nnormal) in cases.items():
    subs = all_subgroups(G)
    assert len(subs) == nsub, name
    assert sum(is_normal(H, G) for H in subs) == nnormal, name
    A, B = factor_embedding(list(factors), 0), factor_embedding(list(factors), 1)
    for H in subs:   # every subgroup is (H cap A)(H cap B)
        assert len(H) == len(H & A) * len(H & B), name
    assert is_nilpotent(G)
# C_15 and C_4 x C_9 are cyclic
assert any(order(x) == 15 for x in cases["C15"][0]) and any(order(x) == 36 for x in cases["C4 x C9"][0])
done("grp.nilpotent.eg-four-nilpotent-groups-split")

# --------------------------------------------------------------------------------------------------
# grp.nilpotent.eg-four-groups-against-seven-conditions


def seven_conditions(G):
    subs = all_subgroups(G)
    proper = [H for H in subs if H != G]
    c2 = all(len(normaliser(H, G)) > len(H) for H in proper)
    c3 = all(is_subnormal(H, G) for H in subs)
    c4 = all(is_normal(M, G) for M in maximal_subgroups(G, subs))
    c5 = all(len(sylows(G, p, subs)) == 1 for p in primes_of(len(G)))
    c7 = all(mul(x, y) == mul(y, x) for x in G for y in G if gcd(order(x), order(y)) == 1)
    return c2, c3, c4, c5, c7


for G in (S3, A4, D6, S4):
    assert not is_nilpotent(G)
    assert seven_conditions(G) == (False,) * 5
# the particular witnesses named in the table
h = frozenset({ident(3), cyc(3, [0, 1])})
assert normaliser(h, S3) == h and not is_subnormal(h, S3) and h in maximal_subgroups(S3) and not is_normal(h, S3)
c3sub = gen(A4, [cyc(4, [0, 1, 2])])
assert normaliser(c3sub, A4) == c3sub and not is_subnormal(c3sub, A4) and c3sub in maximal_subgroups(A4)
assert len(sylows(A4, 3)) == 4 and len(sylows(A4, 2)) == 1
r6, s6 = cyc(6, [0, 1, 2, 3, 4, 5]), tuple((-i) % 6 for i in range(6))
r6_3 = mul(r6, mul(r6, r6))
V = gen(D6, [r6_3, s6])
assert len(V) == 4 and normaliser(V, D6) == V and V in maximal_subgroups(D6) and not is_subnormal(V, D6)
assert len(sylows(D6, 2)) == 3 and len(sylows(D6, 3)) == 1
r6_2 = mul(r6, r6)
assert order(r6_2) == 3 and order(s6) == 2 and mul(r6_2, s6) != mul(s6, r6_2)
stab = frozenset(g for g in S4 if g[3] == 3)
assert len(stab) == 6 and normaliser(stab, S4) == stab and stab in maximal_subgroups(S4)
d8 = [P for P in sylows(S4, 2)][0]
assert normaliser(d8, S4) == d8 and d8 in maximal_subgroups(S4)
done("grp.nilpotent.eg-four-groups-against-seven-conditions")

# --------------------------------------------------------------------------------------------------
# grp.nilpotent.eg-normal-subgroups-of-order-72

G = direct_product(C9, D4)
assert len(G) == 72 and is_nilpotent(G)
subs = all_subgroups(G)
orders_with_normal = {len(H) for H in subs if is_normal(H, G)}
assert orders_with_normal == {1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72}
# the subgroups named in the text: products A x B with A <= C_9 and B normal in D_4
r, s = cyc(4, [0, 1, 2, 3]), cyc(4, [1, 3])
Z = frozenset({ident(4), mul(r, r)})
R = gen(D4, [r])
for B in (frozenset({ident(4)}), Z, R, D4):
    assert is_normal(B, D4)
for A in (frozenset({ident(9)}), gen(C9, [cyc(9, [0, 3, 6], [1, 4, 7], [2, 5, 8])]), C9):
    for B in (frozenset({ident(4)}), Z, R, D4):
        assert is_normal(direct_product(A, B), G)
done("grp.nilpotent.eg-normal-subgroups-of-order-72")

# --------------------------------------------------------------------------------------------------
# grp.nilpotent.eg-a4-has-no-subgroup-of-order-6

subsA4 = all_subgroups(A4)
assert sorted({len(H) for H in subsA4}) == [1, 2, 3, 4, 12]
assert len([x for x in A4 if order(x) == 3]) == 8
done("grp.nilpotent.eg-a4-has-no-subgroup-of-order-6")

# --------------------------------------------------------------------------------------------------
# grp.nilpotent.false-one-normal-sylow

assert len(sylows(S3, 3)) == 1 and len(sylows(S3, 2)) == 3 and not is_nilpotent(S3)
done("grp.nilpotent.false-one-normal-sylow")

# grp.nilpotent.false-converse-of-lagrange-implies-nilpotent
subsS3 = all_subgroups(S3)
assert sorted({len(H) for H in subsS3}) == [1, 2, 3, 6]
assert [is_normal(H, S3) for H in subsS3 if len(H) == 2] == [False] * 3
done("grp.nilpotent.false-converse-of-lagrange-implies-nilpotent")

# grp.nilpotent.false-prime-index-maximal-subgroups
maxS3 = maximal_subgroups(S3)
assert sorted(6 // len(M) for M in maxS3) == [2, 3, 3, 3]
assert sum(is_normal(M, S3) for M in maxS3) == 1
done("grp.nilpotent.false-prime-index-maximal-subgroups")

# grp.nilpotent.false-subgroup-of-product-is-product
V4 = direct_product(C2, C2)
A, B = factor_embedding([C2, C2], 0), factor_embedding([C2, C2], 1)
diag = [H for H in all_subgroups(V4) if len(H) == 2 and H != A and H != B]
assert len(diag) == 1 and len(diag[0] & A) == 1 and len(diag[0] & B) == 1
assert len(all_subgroups(V4)) == 5 and len(all_subgroups(C2)) ** 2 == 4
done("grp.nilpotent.false-subgroup-of-product-is-product")

# grp.nilpotent.false-cyclic-sylows-nilpotent
assert all(any(order(x) == len(P) for x in P) for p in (2, 3) for P in sylows(S3, p))
done("grp.nilpotent.false-cyclic-sylows-nilpotent")

# grp.nilpotent.false-commuting-for-one-pair-of-primes
G = direct_product(S3, C5)
assert len(G) == 30 and not is_nilpotent(G)
of = lambda k: [x for x in G if order(x) == k]
assert all(mul(x, y) == mul(y, x) for x in of(2) + of(3) for y in of(5))
assert any(mul(x, y) != mul(y, x) for x in of(2) for y in of(3))
assert any(mul(x, y) != mul(y, x) for x in of(10) for y in of(3))
done("grp.nilpotent.false-commuting-for-one-pair-of-primes")

# --------------------------------------------------------------------------------------------------
# Exercise 1: the five groups of order 12

C12 = cyclic(12)
C2C6 = direct_product(C2, direct_product(C2, C3))
expected = {"C12": (C12, 1, 1, True), "C2 x C6": (C2C6, 1, 1, True), "A4": (A4, 1, 4, False),
            "D6": (D6, 3, 1, False), "Dic3": (Dic3, 3, 1, False)}
for name, (G, n2, n3, nil) in expected.items():
    subs = all_subgroups(G)
    assert len(sylows(G, 2, subs)) == n2 and len(sylows(G, 3, subs)) == n3, name
    assert is_nilpotent(G) == nil, name
# the Sylow 2-subgroups: C_4 in C_12, V_4 in C_2 x C_6
assert any(order(x) == 4 for x in sylows(C12, 2)[0])
assert all(order(x) <= 2 for x in sylows(C2C6, 2)[0])
# Dic3: its Sylow 2-subgroups are cyclic of order 4
assert all(any(order(x) == 4 for x in P) for P in sylows(Dic3, 2))
done("x.grp.nilpotent.finite-characterisation.01")

# Exercise 2: numbers of subgroups
assert len(all_subgroups(direct_product(C3, D4))) == 20
assert len(all_subgroups(direct_product(C5, Q8))) == 12
assert len(all_subgroups(C2C6)) == 10 and len(all_subgroups(direct_product(C2, C2))) == 5
assert len(all_subgroups(S3)) == 6
assert len(all_subgroups(direct_product(S3, C5))) == 12
C2S3 = direct_product(C2, S3)
assert len(all_subgroups(C2S3)) == 16
# C_2 x S_3 is D_6: same order counts, both non-abelian of order 12 with centre of order 2
assert order_counts(C2S3) == order_counts(D6)
done("x.grp.nilpotent.finite-characterisation.02")

# Exercise 3: elements of each order
assert order_counts(D4) == {1: 1, 2: 5, 4: 2}
assert order_counts(Q8) == {1: 1, 2: 1, 4: 6}
assert order_counts(direct_product(C3, D4)) == {1: 1, 2: 5, 3: 2, 4: 2, 6: 10, 12: 4}
assert order_counts(direct_product(C5, Q8)) == {1: 1, 2: 1, 4: 6, 5: 4, 10: 4, 20: 24}
assert order_counts(direct_product(C9, D4)) == {1: 1, 2: 5, 4: 2, 3: 2, 6: 10, 12: 4, 9: 6, 18: 30, 36: 12}
done("x.grp.nilpotent.finite-characterisation.03")

# Exercise 4 is not checked: it rests on the classifications of the groups of order p^2 and p^3.

# Exercise 5
assert len(sylows(S3, 3)) == 1 and not is_nilpotent(S3)                       # (a)
P2s, P3s = sylows(S3, 2), sylows(S3, 3)
assert all(gen(S3, list(P | Q)) == S3 and len(P) * len(Q) == 6 for P in P2s for Q in P3s)   # (d)
assert all(frozenset(mul(a, b) for a in P for b in Q) == S3 for P in P2s for Q in P3s)
done("x.grp.nilpotent.finite-characterisation.05")

# Exercise 6: Dic3


def prime_order_elements_commute(G):
    pr = [x for x in G if len(primes_of(order(x))) == 1 and order(x) in primes_of(len(G))]
    return all(mul(x, y) == mul(y, x) for x in pr for y in pr if order(x) != order(y))


assert prime_order_elements_commute(Dic3) and not is_nilpotent(Dic3)
assert len([x for x in Dic3 if order(x) == 2]) == 1
z = [x for x in Dic3 if order(x) == 2][0]
assert z in centre(Dic3)
for G in (S3, D5, A4, D6):
    assert not prime_order_elements_commute(G)
# Dic3 is not D_6, A_4: it has elements of order 4
assert any(order(x) == 4 for x in Dic3)
done("x.grp.nilpotent.finite-characterisation.06")

# Exercise 7: the witness in S_3
x, y = cyc(3, [0, 1]), cyc(3, [0, 1, 2])
assert order(x) == 2 and order(y) == 3 and order(mul(x, y)) == 2
done("x.grp.nilpotent.finite-characterisation.07 (the witness in S_3 only)")

# Exercise 8: automorphism groups
r, s = cyc(4, [0, 1, 2, 3]), cyc(4, [1, 3])
assert automorphism_count(D4, [r, s]) == 8
assert automorphism_count(C3, [cyc(3, [0, 1, 2])]) == 2
G = direct_product(C3, D4)
xg = [g for g in G if order(g) == 12][0]
yg = tuple(list(range(3)) + [i + 3 for i in s])
assert gen(G, [xg, yg]) == G
assert automorphism_count(G, [xg, yg]) == 16
V4 = direct_product(C2, C2)
assert automorphism_count(V4, list(factor_embedding([C2, C2], 0) | factor_embedding([C2, C2], 1)
                                   - {ident(4)})) == 6
assert automorphism_count(C2, [cyc(2, [0, 1])]) == 1
# centre and derived subgroup of C_3 x D_4
assert len(centre(G)) == 6 and len(commutator_subgroup(G, G, G)) == 2
# the maximal subgroups of C_3 x D_4: D_4 (index 3) and C_3 x M for the three maximal M of D_4 (index 2)
mx = maximal_subgroups(G)
assert sorted(len(M) for M in mx) == [8, 12, 12, 12]
phi = frozenset.intersection(*mx)
assert len(phi) == 2 and phi == commutator_subgroup(G, G, G)
done("x.grp.nilpotent.finite-characterisation.08")

# Exercise 12: the witness in S_3
P = frozenset({ident(3), cyc(3, [0, 1])})
Q = gen(S3, [cyc(3, [0, 1, 2])])
assert is_normal(Q, S3) and not is_normal(P, S3) and len(P & Q) == 1
assert any(mul(a, b) != mul(b, a) for a in P for b in Q)
done("x.grp.nilpotent.finite-characterisation.12")

# Exercise 15: class and derived length
G = direct_product(C3, D4)
assert nilpotency_class(G) == 2 and derived_length(G) == 2
assert nilpotency_class(D8) == 3 and derived_length(D8) == 2
assert nilpotency_class(H27) == 2 and derived_length(H27) == 2
assert nilpotency_class(Q8) == 2 and derived_length(Q8) == 2
G = direct_product(D8, H27)
assert len(G) == 432
lcs = lower_central_series(G)
assert [len(H) for H in lcs] == [432, 12, 2, 1]
assert nilpotency_class(G) == 3 and derived_length(G) == 2
done("x.grp.nilpotent.finite-characterisation.15")

# Exercise 16, instances only: the ten minimal non-nilpotent groups found, and some groups that are not minimal


def minimal_non_nilpotent(G):
    subs = all_subgroups(G)
    return not is_nilpotent(G) and all(is_nilpotent(H) for H in subs if H != G)


found = {"S3": S3, "D5": D5, "A4": A4, "Dic3": Dic3, "D7": dihedral(7), "C7 x| C3": C7C3, "Dic5": Dic5,
         "D11": dihedral(11), "SL2(F3)": SL23, "C3 x| C8": C3C8}
for name, G in found.items():
    assert minimal_non_nilpotent(G), name
    ps = primes_of(len(G))
    assert len(ps) == 2, name
    subs = all_subgroups(G)
    normal = [p for p in ps if len(sylows(G, p, subs)) == 1]
    assert len(normal) == 1, name
    q = [p for p in ps if p not in normal][0]
    assert all(any(order(x) == len(P) for x in P) for P in sylows(G, q, subs)), name
for G in (D6, F20, dihedral(9), direct_product(C3, S3), S4, direct_product(C2, A4)):
    assert not is_nilpotent(G) and not minimal_non_nilpotent(G)
done("x.grp.nilpotent.finite-characterisation.16 (instances only)")
