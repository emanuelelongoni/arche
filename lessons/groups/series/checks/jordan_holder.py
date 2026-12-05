"""Checks of the concrete claims in 05-jordan-holder.md.

Run from the cluster directory: python3 checks/jordan_holder.py
Plain Python; no sympy needed. Groups are permutation groups; a permutation of the
points 0, ..., m-1 is a tuple p with p[i] the image of i. Points are numbered from 0
here. Products compose right to left, as in the lesson: mul(p, q) applies q first.

Composition series are found by brute force: the second term of a composition series
of G is a maximal normal subgroup of G, and normal subgroups are found as joins of
normal closures of single elements. A factor of prime order p is labelled "C<p>"; a
factor of order 60 that occurs in a composition series is simple and non-abelian (the
script checks both) and is labelled "A5".
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, prod


# --- permutations and groups ------------------------------------------------------

def mul(p, q):
    return tuple(p[i] for i in q)


def inv(p):
    out = [0] * len(p)
    for i, j in enumerate(p):
        out[j] = i
    return tuple(out)


def ident(m):
    return tuple(range(m))


def cyc(m, *cycles):
    p = list(range(m))
    for c in cycles:
        for a, b in zip(c, c[1:] + c[:1]):
            p[a] = b
    return tuple(p)


def closure(gens, m):
    e = ident(m)
    out, frontier = {e}, [e]
    gens = list(gens)
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in out:
                    out.add(y)
                    nxt.append(y)
        frontier = nxt
    return frozenset(out)


def degree(G):
    return len(next(iter(G)))


def triv(G):
    return frozenset([ident(degree(G))])


def is_normal(N, G):
    return all(mul(mul(g, n), inv(g)) in N for g in G for n in N)


def normal_closure(S, G):
    return closure({mul(mul(g, s), inv(g)) for g in G for s in S}, degree(G))


def join(A, B):
    return closure(set(A) | set(B), degree(A))


def setprod(A, B):
    return frozenset(mul(a, b) for a in A for b in B)


@lru_cache(maxsize=None)
def normal_subgroups(G):
    atoms = {normal_closure([x], G) for x in G}
    found = {triv(G)} | atoms
    changed = True
    while changed:
        changed = False
        for A in list(found):
            for B in list(atoms):
                C = join(A, B)
                if C not in found:
                    found.add(C)
                    changed = True
    return frozenset(found)


def maximal_normal(G):
    props = [N for N in normal_subgroups(G) if N != G]
    return [N for N in props if not any(N < K for K in props)]


def is_prime(k):
    return k > 1 and all(k % d for d in range(2, int(k ** 0.5) + 1))


def is_abelian(G):
    els = list(G)
    return all(mul(a, b) == mul(b, a) for a in els for b in els)


def factor_is_abelian(A, B):
    """Is A/B abelian (B normal in A)? Test all commutators."""
    return all(mul(mul(a, b), mul(inv(a), inv(b))) in B for a in A for b in A)


@lru_cache(maxsize=None)
def comp_series(G):
    if len(G) == 1:
        return ((G,),)
    out = []
    for M in maximal_normal(G):
        for s in comp_series(M):
            out.append((G,) + s)
    return tuple(out)


def label(A, B):
    k = len(A) // len(B)
    if is_prime(k):
        return f"C{k}"
    assert k == 60 and not factor_is_abelian(A, B), (k,)
    return "A5"


def factors(series):
    return [label(a, b) for a, b in zip(series, series[1:])]


def comp_factors(G):
    """The multiset of composition factors, after checking that every composition series gives it."""
    ss = comp_series(G)
    first = Counter(factors(ss[0]))
    for s in ss:
        assert Counter(factors(s)) == first  # Jordan-Holder, checked by exhaustion
    return first


def elem_order(g):
    e, k, x = ident(len(g)), 1, g
    while x != e:
        x, k = mul(g, x), k + 1
    return k


def coset_order(g, B):
    k, x = 1, g
    while x not in B:
        x, k = mul(g, x), k + 1
    return k


def quotient_type(A, B):
    """An invariant of A/B: order, whether cyclic, whether abelian, and the orders of its elements."""
    k = len(A) // len(B)
    reps, seen = [], set()
    for a in A:
        if a not in seen:
            reps.append(a)
            seen |= {mul(a, b) for b in B}
    orders = sorted(coset_order(a, B) for a in reps)
    return (k, max(orders) == k, factor_is_abelian(A, B), tuple(orders))


def centre(G):
    return frozenset(z for z in G if all(mul(z, g) == mul(g, z) for g in G))


def signature(G):
    return (len(G), is_abelian(G), tuple(sorted(Counter(elem_order(g) for g in G).items())), len(centre(G)))


def done(unit):
    print("ok", unit)


# --- standard groups -----------------------------------------------------------------

def cyclic(n):
    return closure([cyc(n, list(range(n)))], n) if n > 1 else frozenset([ident(1)])


def dihedral(n):
    """D_n of order 2n on n points: r: i -> i+1, s: i -> -i."""
    r = tuple((i + 1) % n for i in range(n))
    s = tuple((-i) % n for i in range(n))
    return closure([r, s], n), r, s


def symmetric(n):
    return frozenset(permutations(range(n)))


def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i not in seen:
            j, ln = i, 0
            while j not in seen:
                seen.add(j)
                j, ln = p[j], ln + 1
            s *= (-1) ** (ln - 1)
    return s


def alternating(n):
    return frozenset(p for p in permutations(range(n)) if sign(p) == 1)


def direct(G, H):
    """G x H on the disjoint union of the two point sets."""
    a, b = degree(G), degree(H)
    return frozenset(g + tuple(a + x for x in h) for g in G for h in H)


def left(G, H):
    a, b = degree(G), degree(H)
    return frozenset(g + tuple(a + x for x in range(b)) for g in G)


def right(G, H):
    a = degree(G)
    return frozenset(tuple(range(a)) + tuple(a + x for x in h) for h in H)


def regular(elements, mult):
    """The left regular representation of a finite group given by a list and a product."""
    idx = {x: i for i, x in enumerate(elements)}
    return frozenset(tuple(idx[mult(g, x)] for x in elements) for g in elements)


def quaternion():
    # elements (s, u) meaning s*u with s in {1, -1} and u in {1, i, j, k}
    table = {("1", "1"): (1, "1"), ("1", "i"): (1, "i"), ("1", "j"): (1, "j"), ("1", "k"): (1, "k"),
             ("i", "1"): (1, "i"), ("i", "i"): (-1, "1"), ("i", "j"): (1, "k"), ("i", "k"): (-1, "j"),
             ("j", "1"): (1, "j"), ("j", "i"): (-1, "k"), ("j", "j"): (-1, "1"), ("j", "k"): (1, "i"),
             ("k", "1"): (1, "k"), ("k", "i"): (1, "j"), ("k", "j"): (-1, "i"), ("k", "k"): (-1, "1")}
    els = [(s, u) for s in (1, -1) for u in "1ijk"]

    def m(x, y):
        s, u = table[(x[1], y[1])]
        return (x[0] * y[0] * s, u)
    return regular(els, m)


def matrix_group(p, det_one):
    """GL_2(F_p) or SL_2(F_p), acting on the non-zero vectors of F_p^2."""
    vecs = [(x, y) for x in range(p) for y in range(p) if (x, y) != (0, 0)]
    idx = {v: i for i, v in enumerate(vecs)}
    out, mats = set(), {}
    for a, b, c, d in product(range(p), repeat=4):
        det = (a * d - b * c) % p
        if det == 0 or (det_one and det != 1):
            continue
        perm = tuple(idx[((a * x + b * y) % p, (c * x + d * y) % p)] for x, y in vecs)
        out.add(perm)
        mats[(a, b, c, d)] = perm
    return frozenset(out), mats


C = {n: cyclic(n) for n in range(1, 13)}
V4 = closure([cyc(4, [0, 1], [2, 3]), cyc(4, [0, 2], [1, 3])], 4)
S3, A3 = symmetric(3), alternating(3)
S4, A4 = symmetric(4), alternating(4)
S5, A5 = symmetric(5), alternating(5)
D4, r4, s4 = dihedral(4)
Q8 = quaternion()

# --- grp.series.pair-c12-and-d4 -----------------------------------------------------------
ss = comp_series(C[12])
assert len(ss) == 3
assert sorted(tuple(factors(s)) for s in ss) == sorted([("C2", "C2", "C3"), ("C2", "C3", "C2"), ("C3", "C2", "C2")])
assert sorted(tuple(len(t) for t in s) for s in ss) == sorted([(12, 6, 3, 1), (12, 6, 2, 1), (12, 4, 2, 1)])
ss = comp_series(D4)
assert len(ss) == 7 and all(factors(s) == ["C2", "C2", "C2"] for s in ss)
e4 = ident(4)
r2 = mul(r4, r4)
sub = lambda *g: closure(list(g), 4)
second_terms = Counter(s[1] for s in ss)
assert second_terms == Counter({sub(r4): 1, sub(r2, s4): 3, sub(r2, mul(r4, s4)): 3})
third_terms = {s[2] for s in ss}
assert len(third_terms) == 5  # <r^2>, <s>, <r^2 s>, <rs>, <r^3 s>
assert not is_normal(sub(s4), D4) and sub(s4) in third_terms
done("grp.series.pair-c12-and-d4")

# --- grp.series.two-maximal-normal-subgroups: checked on every pair in a list of groups --
def check_diamond(G):
    Ms = maximal_normal(G)
    for M, N in combinations(Ms, 2):
        assert setprod(M, N) == G
        D = M & N
        assert quotient_type(G, M) == quotient_type(N, D) and quotient_type(G, N) == quotient_type(M, D)
        assert D in maximal_normal(M) and D in maximal_normal(N)
    return len(Ms)


for G in [C[6], C[12], V4, D4, Q8, S4, A4, direct(S3, S3), direct(A4, C[2])]:
    check_diamond(G)
done("grp.series.two-maximal-normal-subgroups (every pair of maximal normal subgroups in nine groups)")

# --- grp.series.eg-diamonds ------------------------------------------------------------
M, N = sub(r4), sub(r2, s4)
assert M in maximal_normal(D4) and N in maximal_normal(D4)
assert setprod(M, N) == D4 and M & N == sub(r2)
assert len(D4) // len(M) == 2 and len(N) // len(M & N) == 2 and len(M) // len(M & N) == 2
c6 = C[6]
g6 = cyc(6, list(range(6)))
M6, N6 = closure([mul(g6, g6)], 6), closure([mul(g6, mul(g6, g6))], 6)
assert len(M6) == 3 and len(N6) == 2 and setprod(M6, N6) == c6 and len(M6 & N6) == 1
done("grp.series.eg-diamonds-in-d4-and-c6")

# --- grp.series.eg-composition-factors-of-standard-groups ------------------------------
def omega(n):
    k, d = 0, 2
    while n > 1:
        while n % d == 0:
            n, k = n // d, k + 1
        d += 1
    return k


def prime_multiset(n):
    out, d = Counter(), 2
    while n > 1:
        while n % d == 0:
            out[f"C{d}"] += 1
            n //= d
        d += 1
    return out


for n in range(1, 13):
    assert comp_factors(C[n]) == prime_multiset(n)
for n in range(3, 13):
    Dn = dihedral(n)[0]
    expected = prime_multiset(n) + Counter({"C2": 1})
    assert comp_factors(Dn) == expected and sum(expected.values()) == omega(n) + 1
assert comp_factors(Q8) == Counter({"C2": 3})
assert comp_factors(S3) == Counter({"C2": 1, "C3": 1}) and len(comp_series(S3)) == 1
assert comp_factors(A4) == Counter({"C3": 1, "C2": 2})
assert comp_factors(S4) == Counter({"C2": 3, "C3": 1})
assert comp_factors(S5) == Counter({"C2": 1, "A5": 1}) and len(comp_series(S5)) == 1
C2A5 = direct(A5, C[2])
ss = comp_series(C2A5)
assert len(ss) == 2 and sorted(tuple(factors(s)) for s in ss) == [("A5", "C2"), ("C2", "A5")]
assert len(normal_subgroups(C2A5)) == 4
assert signature(S5) != signature(C2A5) and len(centre(S5)) == 1 and len(centre(C2A5)) == 2
done("grp.series.eg-composition-factors-of-standard-groups")

# --- grp.series.eg-c60-and-a5 -------------------------------------------------------------
C60 = cyclic(60)
ss = comp_series(C60)
assert len(ss) == 12  # 4!/2!
assert all(Counter(factors(s)) == Counter({"C2": 2, "C3": 1, "C5": 1}) for s in ss)
assert comp_series(A5) == ((A5, triv(A5)),) and factors(comp_series(A5)[0]) == ["A5"]
done("grp.series.eg-c60-and-a5")

# --- grp.series.eg-groups-of-order-8 ------------------------------------------------------
C8 = cyclic(8)
C4C2 = direct(C[4], C[2])
C2C2C2 = direct(direct(C[2], C[2]), C[2])
order8 = [C8, C4C2, C2C2C2, D4, Q8]
assert all(len(G) == 8 for G in order8)
assert len({signature(G) for G in order8}) == 5
assert all(comp_factors(G) == Counter({"C2": 3}) for G in order8)
largest = lambda G: max(elem_order(g) for g in G)
assert largest(C8) == 8 and largest(C4C2) == 4 and largest(C2C2C2) == 2
assert is_abelian(C4C2) and is_abelian(C2C2C2)
involutions = lambda G: sum(1 for g in G if elem_order(g) == 2)
assert involutions(D4) == 5 and involutions(Q8) == 1
done("grp.series.eg-groups-of-order-8")

# --- grp.series.eg-integers: Z > 2Z > 6Z > 0 and Z > 3Z > 6Z > 0 ------------------------
# factors Z/2Z, 2Z/6Z = C_3, 6Z; and Z/3Z, 3Z/6Z = C_2, 6Z: the finite ones have orders 2, 3 and 3, 2
assert (6 // 2, 2) == (3, 2) and (6 // 3, 3) == (2, 3)
done("grp.series.eg-integers-no-composition-series (index arithmetic only)")

# --- small groups: the list used for minimality -------------------------------------------
small = {"C1": C[1], "C2": C[2], "C3": C[3], "C4": C[4], "V4": V4, "C5": C[5], "C6": C[6],
         "S3": S3, "C7": C[7]}
assert len({signature(G) for G in small.values()}) == 9


def subnormal_series_without_repetition(G):
    """All chains G = G_0 > G_1 > ... > G_n = 1 with each term normal in the one before."""
    if len(G) == 1:
        return [(G,)]
    out = []
    for N in normal_subgroups(G):
        if N != G:
            for s in subnormal_series_without_repetition(N):
                out.append((G,) + s)
    return out


def factor_types(series):
    return Counter(quotient_type(a, b)[:3] for a, b in zip(series, series[1:]))


# --- grp.series.false-same-composition-factors-implies-isomorphic --------------------------
by_factors = {}
for name, G in small.items():
    by_factors.setdefault(tuple(sorted(comp_factors(G).items())), []).append(name)
clashes = sorted(sorted(v) for v in by_factors.values() if len(v) > 1)
assert clashes == [["C4", "V4"], ["C6", "S3"]]
assert signature(C[4]) != signature(V4)
done("grp.series.false-same-composition-factors-implies-isomorphic (order 4 least, among the groups of order at most 7)")

# --- grp.series.false-every-order-of-factors-occurs ---------------------------------------
def every_order_occurs(G):
    fs = comp_factors(G)
    wanted = set(permutations(list(fs.elements())))
    got = {tuple(factors(s)) for s in comp_series(G)}
    return wanted <= got


assert all(every_order_occurs(G) for name, G in small.items() if len(G) < 6)
assert not every_order_occurs(S3) and every_order_occurs(C[6])
assert [factors(s) for s in comp_series(S3)] == [["C2", "C3"]]
assert [N for N in normal_subgroups(S3) if len(N) == 2] == []
done("grp.series.false-every-order-of-factors-occurs")

def affine(p, q):
    """The non-abelian group of maps x -> a x + b of Z/q, with a of order dividing p (p divides q - 1)."""
    a = next(x for x in range(2, q) if pow(x, p, q) == 1)
    return closure([tuple((x + 1) % q for x in range(q)), tuple((a * x) % q for x in range(q))], q)



# --- minimality of A_5 (false-subgroup-factors-among-group-factors, false-composition-length-monotone)
# Not exhaustive: every group of order less than 60 in the following list has all its composition
# factors of prime order, which with Lagrange's theorem gives both claims for that group.
def one_series(G):
    out = [G]
    while len(out[-1]) > 1:
        out.append(maximal_normal(out[-1])[0])
    return out


def affine_full(q):
    gens = [tuple((x + 1) % q for x in range(q))]
    g = next(a for a in range(2, q) if all(pow(a, k, q) != 1 for k in range(1, q - 1)))
    gens.append(tuple((g * x) % q for x in range(q)))
    return closure(gens, q)


SL23, _ = matrix_group(3, True)
base = [cyclic(n) for n in range(2, 30)] + [V4, S3, D4, Q8, A4, dihedral(5)[0], dihedral(6)[0], dihedral(7)[0]]
below60 = [cyclic(n) for n in range(1, 60)] + [dihedral(n)[0] for n in range(3, 30)]
below60 += [S4, SL23, Q8, V4, A4, affine_full(5), affine_full(7)]
below60 += [affine(3, 7), affine(3, 13), affine(5, 11), affine(3, 19)]
for X, Y in combinations(range(len(base)), 2):
    if len(base[X]) * len(base[Y]) < 60:
        below60.append(direct(base[X], base[Y]))
for X in range(len(base)):
    if len(base[X]) ** 2 < 60:
        below60.append(direct(base[X], base[X]))
below60 += [direct(direct(C[2], C[2]), C[2]), direct(direct(C[2], C[2]), S3), direct(direct(C[2], C[2]), direct(C[2], C[2]))]
assert all(len(G) < 60 for G in below60)
for G in below60:
    sr = one_series(G)
    assert all(is_prime(len(a) // len(b)) for a, b in zip(sr, sr[1:]))
N60 = len(below60)

# --- grp.series.false-subgroup-factors-among-group-factors ---------------------------------
t = cyc(5, [0, 1], [2, 3])
H2 = closure([t], 5)
assert t in A5 and len(H2) == 2 and comp_factors(H2) == Counter({"C2": 1})
assert comp_factors(A5) == Counter({"A5": 1})
# the subnormal case holds: in S4, the subnormal subgroup <(1 2)(3 4)>, and A4, V4
for H in [closure([cyc(4, [0, 1], [2, 3])], 4), A4, V4]:
    assert not comp_factors(H) - comp_factors(S4)
done(f"grp.series.false-subgroup-factors-among-group-factors (minimality: {N60} groups of order < 60, not exhaustive)")

# --- grp.series.false-composition-length-monotone ------------------------------------------
A4in5 = frozenset(p + (4,) for p in A4)
assert A4in5 <= A5
assert sum(comp_factors(A4in5).values()) == 3 and sum(comp_factors(A5).values()) == 1
done(f"grp.series.false-composition-length-monotone (minimality: the same {N60} groups)")

# --- grp.series.false-all-factors-c2-implies-abelian ---------------------------------------
assert not is_abelian(D4) and not is_abelian(Q8)
assert all(is_abelian(G) for G in [C[1], C[2], C[4], V4])
done("grp.series.false-all-factors-c2-implies-abelian")

# --- grp.series.false-same-length-series-are-equivalent ------------------------------------
def same_length_inequivalent(G):
    by_len = {}
    for s in subnormal_series_without_repetition(G):
        by_len.setdefault(len(s), set()).add(tuple(sorted(factor_types(s).items())))
    return any(len(v) > 1 for v in by_len.values())


assert not any(same_length_inequivalent(G) for G in small.values())
for G in [C4C2, D4, Q8]:
    assert same_length_inequivalent(G)
assert not same_length_inequivalent(C8) and not same_length_inequivalent(C2C2C2)
# the witness in C_4 x C_2 (C_4 on points 0..3, C_2 on points 4, 5): C_4 x 1 against <(2, 0)>
c4gen = cyc(6, [0, 1, 2, 3])
C4x1 = closure([c4gen], 6)
twozero = closure([mul(c4gen, c4gen)], 6)
assert is_normal(C4x1, C4C2) and is_normal(twozero, C4C2)
assert quotient_type(C4C2, C4x1)[:2] == (2, True) and quotient_type(C4x1, triv(C4C2))[:2] == (4, True)
assert quotient_type(C4C2, twozero)[:2] == (4, False) and quotient_type(twozero, triv(C4C2))[:2] == (2, True)
# the witness in D_4: D4 > <r> > 1 (factors C_2, C_4) and D4 > <r^2> > 1 (factors V_4, C_2)
Z = sub(r2)
assert quotient_type(D4, sub(r4))[:2] == (2, True) and quotient_type(sub(r4), triv(D4))[:2] == (4, True)
assert quotient_type(D4, Z)[:2] == (4, False) and quotient_type(Z, triv(D4))[:2] == (2, True)
done("grp.series.false-same-length-series-are-equivalent (order 8 least, among the groups of order at most 7)")

# --- grp.series.false-unrefinable-series-are-equivalent ------------------------------------
assert len(C[2]) == 2 and normal_subgroups(C[2]) == {triv(C[2]), C[2]}  # the only subgroups of C_2
done("grp.series.false-unrefinable-series-are-equivalent")

# --- x.grp.series.jordan-holder.01 ----------------------------------------------------------
S3S3 = direct(S3, S3)
A4C2 = direct(A4, C[2])
D15 = dihedral(15)[0]
assert comp_factors(Q8) == Counter({"C2": 3})
assert comp_factors(A4C2) == Counter({"C2": 3, "C3": 1})
assert comp_factors(S3S3) == Counter({"C2": 2, "C3": 2})
assert comp_factors(D15) == Counter({"C2": 1, "C3": 1, "C5": 1})
done("x.grp.series.jordan-holder.01")

# --- x.grp.series.jordan-holder.04: GL_2(F_3) ----------------------------------------------
GL, mats = matrix_group(3, False)
SL, _ = matrix_group(3, True)
assert len(GL) == 48 and len(SL) == 24
I8 = ident(8)
minusI = mats[(2, 0, 0, 2)]
Zs = frozenset([I8, minusI])
Q = frozenset(g for g in SL if elem_order(g) in (1, 2, 4))
assert len(Q) == 8 and closure(Q, 8) == Q and signature(Q) == signature(Q8)
J = mats[(0, 2, 1, 0)]  # the matrix with rows (0, -1), (1, 0)
K = mats[(1, 1, 1, 2)]  # the matrix with rows (1, 1), (1, -1)
C4 = closure([J], 8)


def mmul(x, y):  # product of 2 x 2 matrices over F_3, written (a, b, c, d) by rows
    a, b, c, d = x
    e, f, g, h = y
    return ((a * e + b * g) % 3, (a * f + b * h) % 3, (c * e + d * g) % 3, (c * f + d * h) % 3)


I2, mI2 = (1, 0, 0, 1), (2, 0, 0, 2)
neg = lambda x: tuple((-t) % 3 for t in x)
Jm, Km = (0, 2, 1, 0), (1, 1, 1, 2)
JKm = mmul(Jm, Km)
assert JKm == (2, 1, 1, 1)  # rows (-1, 1), (1, 1)
SLm = [m for m in mats if (m[0] * m[3] - m[1] * m[2]) % 3 == 1]
assert len(SLm) == 24 and Jm in SLm and Km in SLm
# the Cayley-Hamilton identity g^2 = (a + d) g - (ad - bc) I, for every 2 x 2 matrix over F_3
for m in product(range(3), repeat=4):
    t, dt = (m[0] + m[3]) % 3, (m[0] * m[3] - m[1] * m[2]) % 3
    assert mmul(m, m) == tuple((t * x - dt * y) % 3 for x, y in zip(m, I2))
assert mmul(Jm, Jm) == mI2 and mmul(Km, Km) == mI2 and mmul(Km, Jm) == neg(JKm)
# g^2 = -I exactly for the six matrices of trace 0; g^2 = I only for g = I, -I
trace0 = {m for m in SLm if (m[0] + m[3]) % 3 == 0}
assert {m for m in SLm if mmul(m, m) == mI2} == trace0 and len(trace0) == 6
assert {m for m in SLm if mmul(m, m) == I2} == {I2, mI2}
Qm = {I2, mI2, Jm, neg(Jm), Km, neg(Km), JKm, neg(JKm)}
assert len(Qm) == 8 and Qm == trace0 | {I2, mI2}
assert all(mmul(x, y) in Qm for x in Qm for y in Qm)
assert frozenset(mats[m] for m in Qm) == Q == closure([J, K], 8)
assert mul(J, K) == mats[JKm]  # mul composes as matrices do
chain = [GL, SL, Q, C4, Zs, frozenset([I8])]
assert [len(x) for x in chain] == [48, 24, 8, 4, 2, 1]
assert all(is_normal(b, a) for a, b in zip(chain, chain[1:]))
assert factors(chain) == ["C2", "C3", "C2", "C2", "C2"]
assert comp_factors(GL) == Counter({"C2": 4, "C3": 1})
done("x.grp.series.jordan-holder.04")

# --- x.grp.series.jordan-holder.03 ----------------------------------------------------------
C30 = cyclic(30)


def U(d):  # the subgroup of order d of C_30, generated by the (30/d)-th power of the generator i -> i + 1
    return closure([tuple((i + 30 // d) % 30 for i in range(30))], 30)


S_a = [C30, U(15), U(5), U(1)]   # sequence (2, 3, 5)
S_b = [C30, U(10), U(2), U(1)]   # sequence (3, 5, 2)
assert [len(x) for x in S_a] == [30, 15, 5, 1] and [len(x) for x in S_b] == [30, 10, 2, 1]
assert factors(S_a) == ["C2", "C3", "C5"] and factors(S_b) == ["C3", "C5", "C2"]
D6, r6, s6 = dihedral(6)
sub6 = lambda *g: closure(list(g), 6)
rr = mul(r6, r6)
Mx, Nx = sub6(rr, s6), sub6(r6)
S_ = [D6, Mx, sub6(rr), triv(D6)]
T_ = [D6, Nx, sub6(mul(rr, r6)), triv(D6)]
assert all(is_normal(b, a) for a, b in zip(S_, S_[1:])) and all(is_normal(b, a) for a, b in zip(T_, T_[1:]))
assert factors(S_) == ["C2", "C2", "C3"] and factors(T_) == ["C2", "C3", "C2"]
assert Mx & Nx == sub6(rr) and setprod(Mx, Nx) == D6
assert not is_abelian(Mx)
done("x.grp.series.jordan-holder.03")

# --- x.grp.series.jordan-holder.02: the true and the false part ------------------------------
# (b) false: G = C_2 x C_4 (C_2 on points 0, 1 and C_4 on points 2..5), M = 1 x C_4, N = C_2 x 1
G24 = direct(C[2], C[4])
M24, N24 = right(C[2], C[4]), left(C[2], C[4])
assert M24 in maximal_normal(G24) and is_normal(N24, G24) and not N24 <= M24
assert N24 not in maximal_normal(G24)
D24 = M24 & N24
assert len(D24) == 1 and D24 not in maximal_normal(M24)   # M / 1 = C_4 is not simple
assert setprod(M24, N24) == G24 and len(N24) // len(D24) == len(G24) // len(M24) == 2  # part (a) here
done("x.grp.series.jordan-holder.02 (the witness to the false part)")

# --- x.grp.series.jordan-holder.10: Omega(|G|) against l(G) ---------------------------------
for G in [S5, A5, C2A5, S4, Q8, GL]:
    lg = sum(comp_factors(G).values())
    assert omega(len(G)) >= lg
    assert (omega(len(G)) == lg) == all(is_prime(len(a) // len(b)) for a, b in zip(comp_series(G)[0], comp_series(G)[0][1:]))
assert (omega(60), omega(120)) == (4, 5)
done("x.grp.series.jordan-holder.10 (the values for A_5 and S_5; the inequality on six groups, as instances)")

# --- x.grp.series.jordan-holder.11 ----------------------------------------------------------
assert len(comp_series(C[4])) == 1 and len(comp_series(V4)) == 3
assert len(comp_series(C[6])) == 2 and comp_factors(C[6]) == Counter({"C2": 1, "C3": 1})
done("x.grp.series.jordan-holder.11")

# --- x.grp.series.jordan-holder.05 ----------------------------------------------------------
assert comp_factors(C[6]) == comp_factors(S3) and signature(C[6]) != signature(S3)
assert comp_factors(C[4]) == comp_factors(V4) and signature(C[4]) != signature(V4)
SL25, mats5 = matrix_group(5, True)
assert len(SL25) == 120
assert comp_factors(SL25) == Counter({"C2": 1, "A5": 1})
assert len(centre(SL25)) == 2 and Counter(elem_order(g) for g in SL25)[2] == 1
assert Counter(elem_order(g) for g in C2A5)[2] == 31 and Counter(elem_order(g) for g in A5)[2] == 15
assert centre(SL25) == frozenset([mats5[(1, 0, 0, 1)], mats5[(4, 0, 0, 4)]])  # {I, -I}
assert len(centre(S5)) == 1 and len(centre(C2A5)) == 2
# in SL_2(F_5), g^2 = I only for g = I, -I
assert {m for m, g in mats5.items() if mul(g, g) == ident(24)} == {(1, 0, 0, 1), (4, 0, 0, 4)}
assert len({signature(G) for G in [S5, C2A5, SL25]}) == 3
done("x.grp.series.jordan-holder.05")

# --- x.grp.series.jordan-holder.15: instances of the coprime case ----------------------------
def subgroups_of_order(G, k):
    m = degree(G)
    found = set()
    els = list(G)
    for a in els:
        for b in els:
            H = closure([a, b], m)
            if len(H) == k:
                found.add(H)
    return found


for G, N in [(S3, A3), (A4, V4), (D15, closure([dihedral(15)[1]], 15))]:
    assert is_normal(N, G) and gcd(len(N), len(G) // len(N)) == 1
    assert subgroups_of_order(G, len(N)) == {N}
done("x.grp.series.jordan-holder.15 (instances only)")

# --- x.grp.series.jordan-holder.16: instances -------------------------------------------------
def natural_map_onto(G, Ms):
    D = frozenset.intersection(*Ms)
    return len(G) // len(D) == prod(len(G) // len(M) for M in Ms)


for G in [V4, direct(S3, S3), C[6], C[12], D4]:
    Ms = maximal_normal(G)
    Dall = frozenset.intersection(*Ms)
    best = max((J for k in range(1, len(Ms) + 1) for J in combinations(Ms, k) if natural_map_onto(G, J)), key=len)
    assert frozenset.intersection(*best) == Dall
ms33 = maximal_normal(direct(S3, S3))
assert len(ms33) == 3 and all(len(M) == 18 for M in ms33)
assert len(frozenset.intersection(*ms33)) == 9
done("x.grp.series.jordan-holder.16 (instances only)")

# --- x.grp.series.jordan-holder.17 ------------------------------------------------------------
def phi(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


def primes_of(n):
    return [p for p in range(2, n + 1) if n % p == 0 and is_prime(p)]


def squarefree(n):
    return all(n % (p * p) for p in primes_of(n))


cyclic_numbers = [n for n in range(1, 60) if gcd(n, phi(n)) == 1]
assert cyclic_numbers == [1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23, 29, 31, 33, 35, 37, 41, 43, 47, 51, 53, 59]
for n in range(1, 200):
    cond = squarefree(n) and all((q - 1) % p for p in primes_of(n) for q in primes_of(n))
    assert cond == (gcd(n, phi(n)) == 1)


for n in [6, 10, 14, 21, 30, 39, 42]:
    ps = primes_of(n)
    p, q = next((p, q) for p in ps for q in ps if (q - 1) % p == 0)
    G = affine(p, q)
    rest = n // (p * q)
    if rest > 1:
        G = direct(G, cyclic(rest))
    assert len(G) == n and not is_abelian(G)
    assert comp_factors(G) == prime_multiset(n) == comp_factors(cyclic(n))
# repeated prime p: C_n and C_p x C_(n/p) have the same factors, and the second has no element of order n
for n in [4, 8, 9, 12, 16, 18, 20, 24, 27, 28, 36]:
    for p in primes_of(n):
        if n % (p * p):
            continue
        A, B = cyclic(n), direct(cyclic(p), cyclic(n // p))
        assert comp_factors(A) == comp_factors(B) == prime_multiset(n)
        assert max(elem_order(g) for g in A) == n
        assert all((n // p) % elem_order(g) == 0 for g in B)
done("x.grp.series.jordan-holder.17 (instances only)")
