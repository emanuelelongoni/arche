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
# Helpers for the lesson's statements about particular elements (points 1..4 in the text are 0..3 here)

D10 = dihedral(10)
assert len(D10) == 20


def two_elements(G, p):
    return frozenset(x for x in G if p_part(order(x), p) == order(x))


def p_prime_elements(G, p):
    return frozenset(x for x in G if order(x) % p != 0)


def is_subgroup(S, G):
    return len(S) > 0 and all(mul(a, inv(b)) in S for a in S for b in S)


def is_abelian(G):
    return all(mul(a, b) == mul(b, a) for a in G for b in G)


def is_cyclic(G):
    return any(order(x) == len(G) for x in G)


def power(x, k):
    y = ident(len(x))
    for _ in range(k):
        y = mul(y, x)
    return y


def two_elements_early(G, p):
    return frozenset(x for x in G if p_part(order(x), p) == order(x))


def is_subgroup_early(S):
    return len(S) > 0 and all(mul(a, inv(b)) in S for a in S for b in S)


def is_abelian_early(G):
    return all(mul(a, b) == mul(b, a) for a in G for b in G)


# --------------------------------------------------------------------------------------------------
# grp.nilpotent.pair-c3-x-d4-and-s4

G = direct_product(C3, D4)
assert len(G) == 24
subsG = all_subgroups(G)
P2, P3 = sylows(G, 2, subsG), sylows(G, 3, subsG)
assert len(P2) == 1 and len(P3) == 1
assert P2[0] == factor_embedding([C3, D4], 1) and P3[0] == factor_embedding([C3, D4], 0)
assert set(elements_of_prime_power_order(G, 2)) == set(P2[0]) and len(P2[0]) == 8
assert set(elements_of_prime_power_order(G, 3)) == set(P3[0]) and len(P3[0]) == 3
assert all(mul(a, b) == mul(b, a) for a in P2[0] for b in P3[0])
assert order_counts(D4) == {1: 1, 2: 5, 4: 2} and order_counts(C3) == {1: 1, 3: 2}
assert order_counts(G) == {1: 1, 2: 5, 3: 2, 4: 2, 6: 10, 12: 4}
assert is_nilpotent(G)
subsS4 = all_subgroups(S4)
assert len(sylows(S4, 2, subsS4)) == 3 and len(sylows(S4, 3, subsS4)) == 4
assert all(not is_abelian(P) and len(P) == 8 for P in sylows(S4, 2, subsS4))   # dihedral of order 8
assert gen(S4, [cyc(4, [0, 1, 2, 3]), cyc(4, [0, 2])]) in sylows(S4, 2, subsS4)
# the Sylow subgroups are the same up to isomorphism: <(1 2 3 4), (1 3)> is the D_4 = <r, s> of Case 1,
# since (1 3) = r^2 s, and the other Sylow 2-subgroups of S_4 are conjugate to it; Sylow 3-subgroups are C_3 in both
r4, s4 = cyc(4, [0, 1, 2, 3]), cyc(4, [1, 3])
assert D4 == gen(S4, [r4, s4]) and mul(power(r4, 2), s4) == cyc(4, [0, 2])
assert gen(S4, [r4, cyc(4, [0, 2])]) == D4
assert all(any(frozenset(mul(mul(g, x), inv(g)) for x in D4) == P for g in S4) for P in sylows(S4, 2, subsS4))
assert all(len(P) == 3 and is_cyclic(P) for P in sylows(S4, 3, subsS4))
assert order_counts(S4) == {1: 1, 2: 9, 3: 8, 4: 6}
assert len(elements_of_prime_power_order(S4, 2)) == 16 and 24 % 16 != 0
assert len(centre(S4)) == 1 and not is_nilpotent(S4)
t, u = cyc(4, [0, 1], [2, 3]), cyc(4, [0, 1, 2])
assert mul(t, u) == cyc(4, [1, 3, 2]) and mul(u, t) == cyc(4, [0, 2, 3])
# one prime is not enough: in SL_2(F_3), of order 24, the 2-elements form a subgroup of order 8 like Q_8
SL2_two = two_elements_early(SL23, 2)
assert len(SL2_two) == 8 and is_subgroup_early(SL2_two) and order_counts(SL2_two) == order_counts(Q8)
assert not is_abelian_early(SL2_two) and not is_nilpotent(SL23)
done("grp.nilpotent.pair-c3-x-d4-and-s4")

# --------------------------------------------------------------------------------------------------
# grp.nilpotent.eg-four-nilpotent-groups-split

cases = {
    "C3 x D4": (direct_product(C3, D4), (C3, D4), 20, 12),
    "C5 x Q8": (direct_product(C5, Q8), (C5, Q8), 12, 12),
    "C15": (direct_product(C3, C5), (C3, C5), 4, 4),
    "C4 x C9": (direct_product(cyclic(4), C9), (cyclic(4), C9), 9, 9),
}
subsD4 = all_subgroups(D4)
assert len(subsD4) == 10 and sum(is_normal(H, D4) for H in subsD4) == 6
assert sorted(len(H) for H in subsD4) == [1, 2, 2, 2, 2, 2, 4, 4, 4, 8]
# the non-normal subgroups of D_4 are exactly the four generated by a reflection
refl = [x for x in D4 if order(x) == 2 and x not in centre(D4)]
assert len(refl) == 4 and {H for H in subsD4 if not is_normal(H, D4)} == {gen(D4, [x]) for x in refl}
assert len(all_subgroups(Q8)) == 6 and all(is_normal(H, Q8) for H in all_subgroups(Q8))
for n, a in ((3, 1), (5, 1), (4, 2), (9, 2)):
    assert len(all_subgroups(cyclic(n))) == a + 1
for name, (G, factors, nsub, nnormal) in cases.items():
    subs = all_subgroups(G)
    assert len(subs) == nsub, name
    assert sum(is_normal(H, G) for H in subs) == nnormal, name
    A, B = factor_embedding(list(factors), 0), factor_embedding(list(factors), 1)
    for H in subs:   # every subgroup is (H cap A)(H cap B)
        assert len(H) == len(H & A) * len(H & B), name
    assert is_nilpotent(G)
assert is_cyclic(cases["C15"][0]) and is_cyclic(cases["C4 x C9"][0])
assert len(all_subgroups(direct_product(C2, C2))) == 5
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


def condition_f(G):
    """Is there a choice of one Sylow subgroup per prime, all normal, whose product has order |G|?"""
    subs = all_subgroups(G)
    for choice in product(*[sylows(G, p, subs) for p in primes_of(len(G))]):
        if all(is_normal(P, G) for P in choice):
            Q = frozenset({ident(degree(G))})
            for P in choice:
                Q = frozenset(mul(a, b) for a in Q for b in P)
            if len(Q) == len(G):
                return True
    return False


for G, bad in ((S3, [2]), (A4, [3]), (D6, [2]), (S4, [2, 3])):
    assert not is_nilpotent(G)
    assert seven_conditions(G) == (False,) * 5
    assert not condition_f(G)
    # the primes with no normal Sylow subgroup, as in the row for (f)
    assert [p for p in primes_of(len(G)) if not any(is_normal(P, G) for P in sylows(G, p))] == bad
# S_3
h = frozenset({ident(3), cyc(3, [0, 1])})
assert normaliser(h, S3) == h and not is_subnormal(h, S3) and h in maximal_subgroups(S3) and not is_normal(h, S3)
assert len(sylows(S3, 2)) == 3
x, y = cyc(3, [0, 1]), cyc(3, [0, 1, 2])
assert mul(x, y) == cyc(3, [1, 2]) and mul(y, x) == cyc(3, [0, 2])
# A_4
c3sub = gen(A4, [cyc(4, [0, 1, 2])])
assert normaliser(c3sub, A4) == c3sub and not is_subnormal(c3sub, A4) and c3sub in maximal_subgroups(A4)
assert len(A4) // len(c3sub) == 4
assert len(sylows(A4, 3)) == 4 and len(sylows(A4, 2)) == 1
assert mul(t, u) != mul(u, t) and t in A4 and u in A4
# D_6
r6, s6 = cyc(6, [0, 1, 2, 3, 4, 5]), tuple((-i) % 6 for i in range(6))
V = gen(D6, [power(r6, 3), s6])
assert len(V) == 4 and normaliser(V, D6) == V and V in maximal_subgroups(D6) and not is_subnormal(V, D6)
assert len(sylows(D6, 2)) == 3 and len(sylows(D6, 3)) == 1 and sylows(D6, 3)[0] == gen(D6, [power(r6, 2)])
r6_2 = power(r6, 2)
assert order(r6_2) == 3 and order(s6) == 2 and mul(mul(s6, r6_2), inv(s6)) == inv(r6_2) != r6_2
assert is_normal(sylows(A4, 2)[0], A4)
# S_4
T = frozenset(g for g in S4 if g[3] == 3)
assert len(T) == 6 and normaliser(T, S4) == T and T in maximal_subgroups(S4) and not is_subnormal(T, S4)
assert len({frozenset(mul(mul(g, h), inv(g)) for h in T) for g in S4}) == 4
assert all(normaliser(P, S4) == P and P in maximal_subgroups(S4) and not is_subnormal(P, S4)
           for P in sylows(S4, 2, subsS4))
order12 = [H for H in subsS4 if len(H) == 12]
assert order12 == [A4] and not any(len(g) == 4 and sum(g[i] != i for i in range(4)) == 2 for g in A4)
done("grp.nilpotent.eg-four-groups-against-seven-conditions")

# --------------------------------------------------------------------------------------------------
# grp.nilpotent.eg-p-elements-in-a4-and-s4

V4 = sylows(A4, 2)[0]
assert two_elements(A4, 2) == V4 and p_prime_elements(A4, 3) == V4 and is_subgroup(V4, A4)
assert len(two_elements(A4, 3)) == 9 and two_elements(A4, 3) == p_prime_elements(A4, 2)
assert not is_subgroup(two_elements(A4, 3), A4)
assert len(two_elements(S4, 2)) == 16 and two_elements(S4, 2) == p_prime_elements(S4, 3)
assert len(two_elements(S4, 3)) == 9 and two_elements(S4, 3) == p_prime_elements(S4, 2)
assert not is_subgroup(two_elements(S4, 2), S4) and not is_subgroup(two_elements(S4, 3), S4)
G = direct_product(C3, D4)
assert two_elements(G, 2) == p_prime_elements(G, 3) == factor_embedding([C3, D4], 1)
assert two_elements(G, 3) == p_prime_elements(G, 2) == factor_embedding([C3, D4], 0)
done("grp.nilpotent.eg-p-elements-in-a4-and-s4")

# --------------------------------------------------------------------------------------------------
# grp.nilpotent.eg-normal-subgroups-of-order-72

G = direct_product(C9, D4)
assert len(G) == 72 and is_nilpotent(G)
subs = all_subgroups(G)
orders_with_normal = {len(H) for H in subs if is_normal(H, G)}
assert orders_with_normal == {1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72}
r, s = cyc(4, [0, 1, 2, 3]), cyc(4, [1, 3])
Zd = frozenset({ident(4), mul(r, r)})
R = gen(D4, [r])
c9 = cyc(9, list(range(9)))
As = (frozenset({ident(9)}), gen(C9, [power(c9, 3)]), C9)
Bs = (frozenset({ident(4)}), Zd, R, D4)
assert all(is_normal(B, D4) for B in Bs)
prods = sorted(len(A) * len(B) for A in As for B in Bs)
assert prods == [1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72]
for A in As:
    for B in Bs:
        assert is_normal(direct_product(A, B), G)
assert is_cyclic(direct_product(As[1], R)) and len(direct_product(As[1], R)) == 12
done("grp.nilpotent.eg-normal-subgroups-of-order-72")

# --------------------------------------------------------------------------------------------------
# grp.nilpotent.eg-a4-has-no-subgroup-of-order-6

subsA4 = all_subgroups(A4)
assert sorted({len(H) for H in subsA4}) == [1, 2, 3, 4, 12]
assert len([x for x in A4 if order(x) == 3]) == 8
done("grp.nilpotent.eg-a4-has-no-subgroup-of-order-6")

# --------------------------------------------------------------------------------------------------
# The false statements

assert len(sylows(S3, 3)) == 1 and is_normal(sylows(S3, 3)[0], S3) and len(sylows(S3, 2)) == 3
assert not is_nilpotent(S3) and len(centre(S3)) == 1
assert p_prime_elements(S3, 2) == gen(S3, [cyc(3, [0, 1, 2])])
assert comm(cyc(3, [0, 1]), cyc(3, [0, 1, 2])) == cyc(3, [0, 2, 1])
done("grp.nilpotent.false-one-normal-sylow")

subsS3 = all_subgroups(S3)
assert sorted({len(H) for H in subsS3}) == [1, 2, 3, 6]
assert [is_normal(H, S3) for H in subsS3 if len(H) == 2] == [False] * 3
assert sorted({len(H) for H in subsS4}) == [1, 2, 3, 4, 6, 8, 12, 24]
assert V4 in subsS4 and T in subsS4
done("grp.nilpotent.false-converse-of-lagrange-implies-nilpotent")

maxS3 = maximal_subgroups(S3)
assert sorted(6 // len(M) for M in maxS3) == [2, 3, 3, 3]
assert [len(M) for M in maxS3 if is_normal(M, S3)] == [3]
done("grp.nilpotent.false-prime-index-maximal-subgroups")

V4ext = direct_product(C2, C2)
A, B = factor_embedding([C2, C2], 0), factor_embedding([C2, C2], 1)
diag = [H for H in all_subgroups(V4ext) if len(H) == 2 and H != A and H != B]
assert len(diag) == 1 and len(diag[0] & A) == 1 and len(diag[0] & B) == 1
assert len(all_subgroups(V4ext)) == 5 and len(all_subgroups(C2)) ** 2 == 4
d = [x for x in diag[0] if x != ident(4)][0]
assert {power(d, k) for k in range(2)} == set(diag[0]) and not (diag[0] & A) - {ident(4)}
done("grp.nilpotent.false-subgroup-of-product-is-product")

assert all(is_cyclic(P) for p in (2, 3) for P in sylows(S3, p))
assert all(is_abelian(P) for p in (2, 3) for P in sylows(A4, p, subsA4)) and not is_nilpotent(A4)
done("grp.nilpotent.false-cyclic-sylows-nilpotent")

G = direct_product(S3, C5)
assert len(G) == 30 and not is_nilpotent(G)
of = lambda k: [x for x in G if order(x) == k]
assert len(of(5)) == 4 and all(x in centre(G) for x in of(5))
assert all(mul(x, y) == mul(y, x) for x in of(2) + of(3) for y in of(5))
x2 = tuple(list(cyc(3, [0, 1])) + list(range(3, 8)))
x3 = tuple(list(cyc(3, [0, 1, 2])) + list(range(3, 8)))
assert x2 in G and x3 in G and order(x2) == 2 and order(x3) == 3 and mul(x2, x3) != mul(x3, x2)
done("grp.nilpotent.false-commuting-for-one-pair-of-primes")

# --------------------------------------------------------------------------------------------------
# Exercise 1: the groups of orders 12 and 20

C12, C20 = cyclic(12), cyclic(20)
C2C6 = direct_product(C2, direct_product(C2, C3))
C2C10 = direct_product(C2, direct_product(C2, C5))
expected = {"C12": (C12, True), "C2 x C6": (C2C6, True), "A4": (A4, False), "D6": (D6, False),
            "Dic3": (Dic3, False), "C20": (C20, True), "C2 x C10": (C2C10, True), "D10": (D10, False),
            "Dic5": (Dic5, False), "F20": (F20, False)}
for name, (G, nil) in expected.items():
    assert is_nilpotent(G) == nil, name
    assert seven_conditions(G)[4] == nil, name
assert is_cyclic(sylows(C12, 2)[0]) and all(order(x) <= 2 for x in sylows(C2C6, 2)[0])
assert is_cyclic(sylows(C20, 2)[0]) and all(order(x) <= 2 for x in sylows(C2C10, 2)[0])


def is_c2_x_c2(P):
    """P has order 4 and is the internal direct product of two subgroups of order 2."""
    invs = [x for x in P if order(x) == 2]
    return len(P) == 4 and len(invs) == 3 and all(mul(a, b) == mul(b, a) and mul(a, b) in P for a in invs for b in invs)


# the decompositions in the answer: each nilpotent group is the internal direct product of its unique
# Sylow 2-subgroup (C_4, or C_2 x C_2) and its unique Sylow q-subgroup (C_3 or C_5)
for G, q, two_cyclic in ((C12, 3, True), (C2C6, 3, False), (C20, 5, True), (C2C10, 5, False)):
    S2, Sq = sylows(G, 2), sylows(G, q)
    assert len(S2) == 1 and len(Sq) == 1
    PP, QQ = S2[0], Sq[0]
    assert is_normal(PP, G) and is_normal(QQ, G) and PP & QQ == frozenset({ident(degree(G))})
    assert {mul(x, y) for x in PP for y in QQ} == set(G) and all(mul(x, y) == mul(y, x) for x in PP for y in QQ)
    assert len(QQ) == q and is_cyclic(QQ)
    assert (is_cyclic(PP) and len(PP) == 4) if two_cyclic else is_c2_x_c2(PP)
# the named non-commuting pairs in A_4 and D_6 (D_10 below), with s r^2 s^-1 = r^-2
assert cyc(4, [0, 1], [2, 3]) in A4 and cyc(4, [0, 1, 2]) in A4
assert mul(cyc(4, [0, 1], [2, 3]), cyc(4, [0, 1, 2])) != mul(cyc(4, [0, 1, 2]), cyc(4, [0, 1], [2, 3]))
r6, s6 = cyc(6, list(range(6))), tuple((-i) % 6 for i in range(6))
assert r6 in D6 and s6 in D6 and order(s6) == 2 and order(power(r6, 2)) == 3
assert mul(mul(s6, power(r6, 2)), inv(s6)) == power(r6, 4) != power(r6, 2)
# the named non-commuting pairs: Dic3 and Dic5 as constructed (a = the 3- or 5-cycle, b = the 4-cycle part)
a3, b3 = cyc(7, [0, 1, 2]), cyc(7, [1, 2], [3, 4, 5, 6])
assert order(a3) == 3 and order(b3) == 4 and mul(mul(b3, a3), inv(b3)) == inv(a3)
a5, b5 = cyc(9, [0, 1, 2, 3, 4]), cyc(9, [1, 4], [2, 3], [5, 6, 7, 8])
assert order(a5) == 5 and order(b5) == 4 and mul(mul(b5, a5), inv(b5)) == inv(a5)
r10, s10 = cyc(10, list(range(10))), tuple((-i) % 10 for i in range(10))
assert order(power(r10, 2)) == 5 and mul(s10, power(r10, 2)) != mul(power(r10, 2), s10)
assert r10 in D10 and s10 in D10 and order(s10) == 2
assert mul(mul(s10, power(r10, 2)), inv(s10)) == power(r10, 8) != power(r10, 2)
alpha, beta = tuple((2 * x) % 5 for x in range(5)), tuple((x + 1) % 5 for x in range(5))
assert order(alpha) == 4 and order(beta) == 5
assert mul(alpha, beta) == tuple((2 * x + 2) % 5 for x in range(5))
assert mul(beta, alpha) == tuple((2 * x + 1) % 5 for x in range(5))
assert alpha in F20 and beta in F20
done("x.grp.nilpotent.finite-characterisation.01")

# Exercise 2: elements of each order
assert order_counts(Q8) == {1: 1, 2: 1, 4: 6}
assert order_counts(C9) == {1: 1, 3: 2, 9: 6} and order_counts(C5) == {1: 1, 5: 4}
assert order_counts(direct_product(C3, D4)) == {1: 1, 2: 5, 3: 2, 4: 2, 6: 10, 12: 4}
assert order_counts(direct_product(C5, Q8)) == {1: 1, 2: 1, 4: 6, 5: 4, 10: 4, 20: 24}
assert order_counts(direct_product(C9, D4)) == {1: 1, 2: 5, 4: 2, 3: 2, 6: 10, 12: 4, 9: 6, 18: 30, 36: 12}
done("x.grp.nilpotent.finite-characterisation.02")

# Exercise 3: the witnesses to (a)
assert len(sylows(S3, 3)) == 1 and len(sylows(S3, 2)) == 3 and not is_nilpotent(S3)
assert len(sylows(A4, 2)) == 1 and len(sylows(A4, 3)) == 4 and not is_nilpotent(A4)
done("x.grp.nilpotent.finite-characterisation.03")

# Exercise 4: the witness to (b)
x, y = cyc(3, [0, 1]), cyc(3, [0, 1, 2])
assert order(x) == 2 and order(y) == 3 and mul(x, y) == cyc(3, [1, 2]) and order(mul(x, y)) == 2
done("x.grp.nilpotent.finite-characterisation.04")

# Exercise 5, instances only


def prime_order_elements_commute(G):
    pr = [x for x in G if len(primes_of(order(x))) == 1 and order(x) in primes_of(len(G))]
    return all(mul(x, y) == mul(y, x) for x in pr for y in pr if order(x) != order(y))


assert prime_order_elements_commute(Dic3) and not is_nilpotent(Dic3)
assert order_counts(Dic3) == {1: 1, 2: 1, 3: 2, 4: 6, 6: 2}
z = [x for x in Dic3 if order(x) == 2][0]
assert z in centre(Dic3) and z == power(b3, 2)
for G in (S3, D5, A4, D6):
    assert not prime_order_elements_commute(G) and not is_nilpotent(G)
done("x.grp.nilpotent.finite-characterisation.05 (instances only)")

# Exercise 8: C_3 x D_4
r, s = cyc(4, [0, 1, 2, 3]), cyc(4, [1, 3])
assert comm(r, s) == inv(mul(r, r))
assert automorphism_count(D4, [r, s]) == 8
assert automorphism_count(C3, [cyc(3, [0, 1, 2])]) == 2
G = direct_product(C3, D4)
xg = [g for g in G if order(g) == 12][0]
yg = tuple(list(range(3)) + [i + 3 for i in s])
assert gen(G, [xg, yg]) == G
assert automorphism_count(G, [xg, yg]) == 16
emb = lambda d: tuple(list(range(3)) + [i + 3 for i in d])
r2_in_G = frozenset({ident(7), emb(mul(r, r))})
assert centre(G) == direct_product(C3, Zd) and len(centre(G)) == 6
assert commutator_subgroup(G, G, G) == r2_in_G
mx = maximal_subgroups(G)
assert sorted(len(M) for M in mx) == [8, 12, 12, 12] and all(is_normal(M, G) for M in mx)
assert factor_embedding([C3, D4], 1) in mx
fourD4 = [H for H in subsD4 if len(H) == 4]
assert {M for M in mx if len(M) == 12} == {direct_product(C3, H) for H in fourD4}
assert set(fourD4) == {R, gen(D4, [mul(r, r), s]), gen(D4, [mul(r, r), mul(r, s)])}
assert frozenset.intersection(*fourD4) == Zd
assert frozenset.intersection(*mx) == r2_in_G
done("x.grp.nilpotent.finite-characterisation.08")

# Exercise 9: the witness in Q_8
qi, qj, qm1 = _qperm('i'), _qperm('j'), _qperm('-1')
Hq, Kq = gen(Q8, [qi]), gen(Q8, [qj])
assert is_normal(Hq, Q8) and is_normal(Kq, Q8) and Hq & Kq == frozenset({ident(8), qm1})
assert comm(qi, qj) == qm1 and mul(qi, qj) == _qperm('k') and mul(qj, qi) == _qperm('-k')
# the other accepted answer named in the solution: S_3 with H = K = S_3, h = (1 2), k = (1 2 3)
assert is_normal(S3, S3) and mul(cyc(3, [0, 1]), cyc(3, [0, 1, 2])) != mul(cyc(3, [0, 1, 2]), cyc(3, [0, 1]))
done("x.grp.nilpotent.finite-characterisation.09")

# Exercise 11: the exponent 9
G = direct_product(C3, D4)
D4f = factor_embedding([C3, D4], 1)
C3f = factor_embedding([C3, D4], 0)
for x in (g for g in G if order(g) == 12):
    zc = tuple(list(range(3)) + list(x[3:]))          # the D_4-component of x
    yc = tuple(list(x[:3]) + list(range(3, 7)))       # the C_3-component of x
    assert zc in D4f and yc in C3f and mul(yc, zc) == x == mul(zc, yc)
    assert order(yc) == 3 and order(zc) == 4
    good = [k for k in range(12) if power(yc, k) == ident(7) and power(zc, k) == zc]
    assert good == [9] and power(x, 9) == zc
done("x.grp.nilpotent.finite-characterisation.11")

# Exercise 14: the witness to (c)
assert all(is_cyclic(P) for p in (2, 3) for P in sylows(S3, p)) and not is_abelian(S3)
done("x.grp.nilpotent.finite-characterisation.14")

# Exercise 15: class and derived length
assert nilpotency_class(D8) == 3 and derived_length(D8) == 2
assert [len(H) for H in lower_central_series(D8)] == [16, 4, 2, 1]
assert nilpotency_class(H27) == 2 and derived_length(H27) == 2
assert [len(H) for H in lower_central_series(H27)] == [27, 3, 1]
G = direct_product(D8, H27)
assert len(G) == 432
assert [len(H) for H in lower_central_series(G)] == [432, 12, 2, 1]
assert nilpotency_class(G) == 3 and derived_length(G) == 2
done("x.grp.nilpotent.finite-characterisation.15")

# Exercise 16, instances only


def minimal_non_nilpotent(G, subs=None):
    subs = subs if subs is not None else all_subgroups(G)
    return not is_nilpotent(G) and all(is_nilpotent(H) for H in subs if H != G)


found = {"S3": (S3, 3), "D5": (D5, 5), "A4": (A4, 4), "Dic3": (Dic3, 3), "D7": (dihedral(7), 7),
         "Dic5": (Dic5, 5), "C7 x| C3": (C7C3, 7), "D11": (dihedral(11), 11), "SL2(F3)": (SL23, 4),
         "C3 x| C8": (C3C8, 3)}
for name, (G, nq) in found.items():
    subs = all_subgroups(G)
    assert minimal_non_nilpotent(G, subs), name
    ps = primes_of(len(G))
    assert len(ps) == 2, name
    normal = [p for p in ps if len(sylows(G, p, subs)) == 1]
    assert len(normal) == 1, name
    q = [p for p in ps if p not in normal][0]
    Qs = sylows(G, q, subs)
    assert len(Qs) == nq, name
    assert all(is_cyclic(P) for P in Qs), name
    # the subgroup of index q of a non-normal Sylow subgroup is central
    for P in Qs:
        yq = [x for x in P if order(x) == len(P)][0]
        assert gen(G, [power(yq, q)]) <= centre(G) if len(P) > q else True, name
assert [len(sylows(found["Dic3"][0], 3))] == [1]
assert len([H for H in all_subgroups(Dic3) if H != Dic3]) == 7
assert sorted(len(H) for H in all_subgroups(Dic3)) == [1, 2, 3, 4, 4, 4, 6, 12]
for G in (D6, dihedral(9), direct_product(C3, S3), D10, F20, S4, direct_product(C2, A4)):
    assert not is_nilpotent(G) and not minimal_non_nilpotent(G)
done("x.grp.nilpotent.finite-characterisation.16 (instances only)")

# Exercise 19: SL_2(F_3)
assert len(SL23) == 24
# |GL_2(F_3)| = (9 - 1)(9 - 3) = 48; det maps it onto F_3^x = {1, 2}, with kernel SL_2(F_3) (of order 24),
# and the matrices of determinant 1 act on the non-zero vectors as exactly the permutations in SL23
_mats = [((a, b), (c, d)) for a in range(3) for b in range(3) for c in range(3) for d in range(3)]
_det = lambda m: (m[0][0] * m[1][1] - m[0][1] * m[1][0]) % 3
_mmul = lambda m, n: tuple(tuple(sum(m[i][k] * n[k][j] for k in range(2)) % 3 for j in range(2)) for i in range(2))
GL23 = [m for m in _mats if _det(m) != 0]
assert len(GL23) == (9 - 1) * (9 - 3) == 48
assert all(_det(_mmul(m, n)) == (_det(m) * _det(n)) % 3 for m in GL23 for n in GL23)
assert {_det(m) for m in GL23} == {1, 2}
_kernel = [m for m in GL23 if _det(m) == 1]
assert len(_kernel) == 24 and len({_mat_perm(m) for m in _kernel}) == 24
assert {_mat_perm(m) for m in _kernel} == set(SL23)
assert order_counts(SL23) == {1: 1, 2: 1, 3: 8, 4: 6, 6: 8}
mI = _mat_perm(((2, 0), (0, 2)))
w = _mat_perm(((0, 2), (1, 0)))
uu, vv = _mat_perm(((1, 1), (0, 1))), _mat_perm(((1, 0), (1, 1)))
assert mI in SL23 and w in SL23 and mul(w, w) == mI
assert order(uu) == 3 and order(vv) == 3 and gen(SL23, [uu]) != gen(SL23, [vv])
assert len(sylows(SL23, 3)) == 4
for xx in (g for g in SL23 if order(g) == 3):
    assert order(mul(mI, xx)) == 6
subsSL = all_subgroups(SL23)
assert 12 not in {len(H) for H in subsSL}
# the remark: the 2-elements (+-I and the six of order 4) form a subgroup like Q_8, and SL_2(F_3) is not nilpotent
two_SL = two_elements(SL23, 2)
assert mI in two_SL and len([g for g in two_SL if order(g) == 4]) == 6
assert two_SL in subsSL and order_counts(two_SL) == order_counts(Q8) and not is_abelian(two_SL)
assert not is_nilpotent(SL23)
done("x.grp.nilpotent.finite-characterisation.19")
