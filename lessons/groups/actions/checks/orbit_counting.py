"""Checks of the concrete claims in 10-orbit-counting.md.

Run from the cluster directory: python3 checks/orbit_counting.py
Plain Python, no packages needed. Points are numbered from 0 here, from 1 in the lesson.
A permutation of n points is a tuple p with p[i] the image of i. Products follow the
lesson: (ab)(i) = a(b(i)), so b is applied first.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial


def done(unit):
    print("ok", unit)


# --- permutations -------------------------------------------------------------------

def cyc(cycles, n):
    """The permutation of n points with the given cycles, written 1-based as in the lesson."""
    p = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            p[a - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def mul(a, b):
    return tuple(a[b[i]] for i in range(len(b)))


def inv(a):
    r = [0] * len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def ident(n):
    return tuple(range(n))


def closure(gens, n):
    group = {ident(n)}
    frontier = [ident(n)]
    while frontier:
        new = []
        for g in frontier:
            for s in gens:
                h = mul(s, g)
                if h not in group:
                    group.add(h)
                    new.append(h)
        frontier = new
    return frozenset(group)


def sym(n):
    return frozenset(permutations(range(n)))


def sign(p):
    seen, s = set(), 1
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            length += 1
        s *= (-1) ** (length - 1)
    return s


def alt(n):
    return frozenset(p for p in sym(n) if sign(p) == 1)


def cycle_type(p):
    seen, t = set(), []
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            length += 1
        t.append(length)
    return tuple(sorted(t, reverse=True))


def classes(G):
    out, seen = [], set()
    for x in G:
        if x in seen:
            continue
        c = frozenset(mul(mul(g, x), inv(g)) for g in G)
        seen |= c
        out.append(c)
    return out


def all_subgroups(n):
    """Every subgroup of S_n, as the joins of cyclic subgroups, closed under joins."""
    S = sym(n)
    subs = {closure([g], n) for g in S}
    while True:
        new = {closure(list(A | B), n) for A in subs for B in subs} - subs
        if not new:
            return subs
        subs |= new


# --- actions --------------------------------------------------------------------------

def on_points(g, x):
    return g[x]


def on_sets(g, s):
    return frozenset(g[i] for i in s)


def on_tuples(g, t):
    return tuple(g[i] for i in t)


def fix(G, X, act):
    return {g: sum(1 for x in X if act(g, x) == x) for g in G}


def orbits(G, X, act):
    out, seen = [], set()
    for x in X:
        if x in seen:
            continue
        o = frozenset(act(g, x) for g in G)
        seen |= o
        out.append(o)
    return out


def average_fix(G, X, act, power=1):
    f = fix(G, X, act)
    return Fraction(sum(v ** power for v in f.values()), len(G))


def pairs_action(act):
    return lambda g, xy: (act(g, xy[0]), act(g, xy[1]))


# --- grp.actions.pair-square-colourings-and-three-points -------------------------------
r = cyc([[1, 2, 3, 4]], 4)
C4 = [ident(4), r, mul(r, r), mul(r, mul(r, r))]
colourings = list(product((0, 1), repeat=4))


def recolour(g, c):
    out = [None] * 4
    for i in range(4):
        out[g[i]] = c[i]
    return tuple(out)


fc = fix(C4, colourings, recolour)
assert [fc[g] for g in C4] == [16, 2, 4, 2]
orb = orbits(C4, colourings, recolour)
assert len(orb) == 6 and sum(fc.values()) == 24
assert sorted(len(o) for o in orb) == [1, 1, 2, 4, 4, 4]
stab_total = sum(sum(1 for g in C4 if recolour(g, c) == c) for c in colourings)
assert stab_total == 24
for o in orb:  # each orbit contributes 4, the order of the group
    assert sum(sum(1 for g in C4 if recolour(g, c) == c) for c in o) == 4
# the opposite-corner orbit is fixed by e and r^2
opp = [o for o in orb if len(o) == 2][0]
assert opp == frozenset({(1, 0, 1, 0), (0, 1, 0, 1)})
S3 = sym(3)
f3 = fix(S3, range(3), on_points)
assert sorted(f3.values()) == [0, 0, 1, 1, 1, 3] and len(orbits(S3, range(3), on_points)) == 1
done("grp.actions.pair-square-colourings-and-three-points")

# --- the lemma and the theorem, instances only --------------------------------------
S4 = sym(4)
subs4 = all_subgroups(4)
assert len(subs4) == 30
two_sets4 = [frozenset(s) for s in combinations(range(4), 2)]
for H in subs4:
    for X, act in ((list(range(4)), on_points), (two_sets4, on_sets)):
        by_g = sum(fix(H, X, act).values())
        by_x = sum(sum(1 for g in H if act(g, x) == x) for x in X)
        orbit_of = {x: o for o in orbits(H, X, act) for x in o}
        third = len(H) * sum(Fraction(1, len(orbit_of[x])) for x in X)
        N = len(orbits(H, X, act))
        assert by_g == by_x == third == len(H) * N
done("grp.actions.fixing-pairs-count and grp.actions.orbit-counting "
     "(instances: all 30 subgroups of S_4 on points and on two-element subsets, only)")

# --- grp.actions.eg-s4-and-a4-class-by-class ------------------------------------------
A4 = alt(4)
table = {(1, 1, 1, 1): (1, 1, 4), (2, 1, 1): (6, 0, 2), (2, 2): (3, 3, 0), (3, 1): (8, 8, 1), (4,): (6, 0, 0)}
for t, (in_s4, in_a4, fixed) in table.items():
    els = [g for g in S4 if cycle_type(g) == t]
    assert len(els) == in_s4 and len([g for g in els if g in A4]) == in_a4
    assert all(sum(1 for i in range(4) if g[i] == i) == fixed for g in els)
assert {frozenset(c) for c in classes(S4)} == {frozenset(g for g in S4 if cycle_type(g) == t) for t in table}
f4 = fix(S4, range(4), on_points)
assert sum(f4.values()) == 24 and sum(v * v for v in f4.values()) == 48
assert len(orbits(S4, list(product(range(4), repeat=2)), on_tuples)) == 2
assert sum(1 for v in f4.values() if v == 0) == 9
fa = fix(A4, range(4), on_points)
assert sum(fa.values()) == 12 and sum(v * v for v in fa.values()) == 24
assert sum(1 for v in fa.values() if v == 0) == 3
# for A_4 the rows are cycle types: the 3-cycles split into two classes of four, each fixing one point
a4_classes = classes(A4)
assert sorted(len(c) for c in a4_classes) == [1, 3, 4, 4]
for c in a4_classes:
    if len(c) == 4:
        assert all(cycle_type(g) == (3, 1) and fa[g] == 1 for g in c)
done("grp.actions.eg-s4-and-a4-class-by-class")

# --- grp.actions.eg-symmetric-group-moments (instances only) ---------------------------
for n in range(2, 7):
    G = sym(n)
    assert average_fix(G, range(n), on_points) == 1
    assert average_fix(G, range(n), on_points, 2) == 2
done("grp.actions.eg-symmetric-group-moments (instances n = 2, ..., 6, only)")

# --- grp.actions.eg-conjugation-in-s3 ---------------------------------------------------
conj = lambda g, x: mul(mul(g, x), inv(g))
cent = {x: sum(1 for g in S3 if mul(g, x) == mul(x, g)) for x in S3}
by_type = {}
for x, c in cent.items():
    by_type.setdefault(cycle_type(x), set()).add(c)
assert by_type == {(1, 1, 1): {6}, (2, 1): {2}, (3,): {3}}
assert sum(cent.values()) == 18 and len(orbits(S3, list(S3), conj)) == 3
assert {x for x in S3 if mul(cyc([[1, 2, 3]], 3), x) == mul(x, cyc([[1, 2, 3]], 3))} == set(alt(3))
t12, t13, c3 = cyc([[1, 2]], 3), cyc([[1, 3]], 3), cyc([[1, 2, 3]], 3)
assert mul(t12, t13) == cyc([[1, 3, 2]], 3) and mul(t13, t12) == cyc([[1, 2, 3]], 3)
assert mul(c3, t12) == cyc([[1, 3]], 3) and mul(t12, c3) == cyc([[2, 3]], 3)
for t in (g for g in S3 if cycle_type(g) == (2, 1)):  # g commutes with (a b) iff g fixes the third point
    third = next(i for i in range(3) if t[i] == i)
    assert {g for g in S3 if mul(g, t) == mul(t, g)} == {g for g in S3 if g[third] == third} == {ident(3), t}
done("grp.actions.eg-conjugation-in-s3")

# --- grp.actions.eg-graphs-on-four-vertices ---------------------------------------------
edges = two_sets4
graphs = [frozenset(E) for k in range(7) for E in combinations(edges, k)]
assert len(graphs) == 64
on_graphs = lambda g, E: frozenset(on_sets(g, e) for e in E)


def edge_cycles(g):
    return len(orbits(closure([g], 4), edges, on_sets))


expected = {(1, 1, 1, 1): (6, 64), (2, 1, 1): (4, 16), (2, 2): (4, 16), (3, 1): (2, 4), (4,): (2, 4)}
for g in S4:
    c, fixed = expected[cycle_type(g)]
    assert edge_cycles(g) == c
    assert sum(1 for E in graphs if on_graphs(g, E) == E) == fixed == 2 ** c
# the cycles listed in the table, for the example elements (1-based edge names)
E = lambda a, b: frozenset({a - 1, b - 1})
ex_cycles = {
    cyc([[1, 2]], 4): [{E(1, 2)}, {E(3, 4)}, {E(1, 3), E(2, 3)}, {E(1, 4), E(2, 4)}],
    cyc([[1, 2], [3, 4]], 4): [{E(1, 2)}, {E(3, 4)}, {E(1, 3), E(2, 4)}, {E(1, 4), E(2, 3)}],
    cyc([[1, 2, 3]], 4): [{E(1, 2), E(2, 3), E(1, 3)}, {E(1, 4), E(2, 4), E(3, 4)}],
    cyc([[1, 2, 3, 4]], 4): [{E(1, 2), E(2, 3), E(3, 4), E(1, 4)}, {E(1, 3), E(2, 4)}],
}
for g, cs in ex_cycles.items():
    assert {frozenset(c) for c in cs} == set(orbits(closure([g], 4), edges, on_sets))
total = 64 + 6 * 16 + 3 * 16 + 8 * 4 + 6 * 4
assert total == 264 == sum(fix(S4, graphs, on_graphs).values()) and total // 24 == 11
gorb = orbits(S4, graphs, on_graphs)
assert len(gorb) == 11
by_edges = [sum(1 for o in gorb if len(next(iter(o))) == k) for k in range(7)]
assert by_edges == [1, 1, 2, 3, 2, 1, 1]
done("grp.actions.eg-graphs-on-four-vertices")

# --- grp.actions.false-orbits-number-size-over-order -------------------------------------
C2on3 = [ident(3), cyc([[1, 2]], 3)]
assert len(orbits(C2on3, range(3), on_points)) == 2 and sum(fix(C2on3, range(3), on_points).values()) == 4
done("grp.actions.false-orbits-number-size-over-order")

# --- grp.actions.false-average-over-class-representatives --------------------------------
reps = [next(iter(c)) for c in classes(S3)]
assert sorted(f3[g] for g in reps) == [0, 1, 3]
assert Fraction(sum(f3[g] for g in reps), len(reps)) == Fraction(4, 3)
assert sum(len(c) * f3[next(iter(c))] for c in classes(S3)) == 6
done("grp.actions.false-average-over-class-representatives")

# --- grp.actions.false-no-common-fixed-point-gives-a-derangement ------------------------
# S_3 on {0,1,2} and on the two cosets of A_3, a coset being named by the sign of its elements
X5 = [("pt", i) for i in range(3)] + [("coset", 1), ("coset", -1)]


def act5(g, x):
    return ("pt", g[x[1]]) if x[0] == "pt" else ("coset", sign(g) * x[1])


f5 = fix(S3, X5, act5)
assert all(v >= 1 for v in f5.values())
assert not [x for x in X5 if all(act5(g, x) == x for g in S3)]
assert sorted(f5.values()) == [1, 1, 1, 2, 2, 5] and len(orbits(S3, X5, act5)) == 2
# V_4 as pairs mod 2 acting on the cosets of its three subgroups of order 2
V4 = [(0, 0), (1, 0), (0, 1), (1, 1)]
X6 = [(s, c) for s in ((1, 0), (0, 1), (1, 1)) for c in range(2)]


def act6(v, x):
    s, c = x  # the coset of <s> named c: c = 0 for <s> itself; v moves it when v is not in <s>
    return (s, c ^ (0 if v in ((0, 0), s) else 1))


f6 = fix(V4, X6, act6)
assert sorted(f6.values()) == [2, 2, 2, 6]
assert not [x for x in X6 if all(act6(v, x) == x for v in V4)] and len(orbits(V4, X6, act6)) == 3
done("grp.actions.false-no-common-fixed-point-gives-a-derangement")

# --- grp.actions.false-orbits-on-pairs-is-a-square ---------------------------------------
S2 = sym(2)
assert len(orbits(S2, range(2), on_points)) == 1
assert len(orbits(S2, list(product(range(2), repeat=2)), on_tuples)) == 2
done("grp.actions.false-orbits-on-pairs-is-a-square")

# --- x.grp.actions.orbit-counting.01 ------------------------------------------------------
g = cyc([[1, 2, 3], [4, 5]], 6)
powers = [ident(6)]
for _ in range(5):
    powers.append(mul(g, powers[-1]))
assert mul(g, powers[-1]) == ident(6) and len(set(powers)) == 6
assert [sum(1 for i in range(6) if p[i] == i) for p in powers] == [6, 1, 3, 4, 3, 1]
assert set(orbits(powers, range(6), on_points)) == {frozenset({0, 1, 2}), frozenset({3, 4}), frozenset({5})}
s = cyc([[2, 4]], 4)
r2, r3 = mul(r, r), mul(r, mul(r, r))
D4 = closure([r, s], 4)
assert len(D4) == 8
named = {"e": ident(4), "r": r, "r2": r2, "r3": r3, "s": s, "r2s": mul(r2, s), "rs": mul(r, s), "r3s": mul(r3, s)}
assert named["r2"] == cyc([[1, 3], [2, 4]], 4) and named["r2s"] == cyc([[1, 3]], 4)
assert named["rs"] == cyc([[1, 2], [3, 4]], 4) and named["r3s"] == cyc([[1, 4], [2, 3]], 4)
assert set(named.values()) == set(D4)
fd = fix(D4, two_sets4, on_sets)
want = {"e": 6, "r": 0, "r3": 0, "r2": 2, "s": 2, "r2s": 2, "rs": 2, "r3s": 2}
assert all(fd[named[k]] == v for k, v in want.items()) and sum(fd.values()) == 16
diag = {E(1, 3), E(2, 4)}
assert {x for x in two_sets4 if on_sets(named["rs"], x) == x} == {E(1, 2), E(3, 4)}
assert {x for x in two_sets4 if on_sets(named["r3s"], x) == x} == {E(1, 4), E(2, 3)}
for k in ("r2", "s", "r2s"):
    assert {x for x in two_sets4 if on_sets(named[k], x) == x} == diag
assert set(orbits(D4, two_sets4, on_sets)) == {frozenset(diag), frozenset(set(two_sets4) - diag)}
done("x.grp.actions.orbit-counting.01")

# --- x.grp.actions.orbit-counting.02 ------------------------------------------------------
assert [m for m in range(0, 10) if 2 * 12 == 10 + 3 * 2 + 8 * m] == [1]
divisors = [d for d in range(1, 13) if 12 % d == 0]
assert [(a, b) for a in divisors for b in divisors if a <= b and a + b == 10] == [(4, 6)]
X10 = [("pt", i) for i in range(4)] + [("set", x) for x in two_sets4]
act10 = lambda g, x: ("pt", g[x[1]]) if x[0] == "pt" else ("set", on_sets(g, x[1]))
f10 = fix(A4, X10, act10)
for a in A4:
    t = cycle_type(a)
    assert f10[a] == {(1, 1, 1, 1): 10, (2, 2): 2, (3, 1): 1}[t]
assert sorted(len(o) for o in orbits(A4, X10, act10)) == [4, 6]
c123, c132 = cyc([[1, 2, 3]], 4), cyc([[1, 3, 2]], 4)
assert c132 == inv(c123) and not any(conj(h, c123) == c132 for h in A4)
assert len(classes(A4)) == 4
done("x.grp.actions.orbit-counting.02")

# --- x.grp.actions.orbit-counting.06 ------------------------------------------------------
assert sorted(fix(C4, range(4), on_points).values()) == [0, 0, 0, 4]
assert len(orbits(C4, range(4), on_points)) == 1
swap = [ident(2), cyc([[1, 2]], 2)]
assert len(orbits(swap, range(2), on_points)) == 1 and (1 - 2) % 2 != 0
for G, n in ((S3, 3), (D4, 4), (S4, 4)):
    index_two = [H for H in all_subgroups(n) if H <= G and 2 * len(H) == len(G)]
    assert index_two and len(orbits(G, range(n), on_points)) == 1
    for H in index_two:
        assert len(orbits(H, range(n), on_points)) <= 2
done("x.grp.actions.orbit-counting.06")

# --- x.grp.actions.orbit-counting.07 ------------------------------------------------------
P = list(product(range(4), repeat=2))
assert average_fix(D4, range(4), on_points, 2) == 3 == len(orbits(D4, P, on_tuples))
stab0 = [h for h in D4 if h[0] == 0]
assert set(stab0) == {ident(4), s}
assert set(orbits(stab0, range(4), on_points)) == {frozenset({0}), frozenset({2}), frozenset({1, 3})}
assert average_fix(A4, range(4), on_points, 2) == 2 == len(orbits(A4, P, on_tuples))
stab3 = [h for h in A4 if h[3] == 3]
assert set(stab3) == {ident(4), cyc([[1, 2, 3]], 4), cyc([[1, 3, 2]], 4)}
assert set(orbits(stab3, range(4), on_points)) == {frozenset({3}), frozenset({0, 1, 2})}
AGL = [tuple((a * x + b) % 5 for x in range(5)) for a in range(1, 5) for b in range(5)]
assert len(set(AGL)) == 20 and all(mul(u, v) in AGL for u in AGL for v in AGL)
fa5 = fix(AGL, range(5), on_points)
assert sorted(fa5.values()) == [0] * 4 + [1] * 15 + [5]
assert sum(fa5.values()) == 20 and sum(v * v for v in fa5.values()) == 40
assert len(orbits(AGL, list(product(range(5), repeat=2)), on_tuples)) == 2
stabA = [h for h in AGL if h[0] == 0]
assert set(orbits(stabA, range(5), on_points)) == {frozenset({0}), frozenset({1, 2, 3, 4})}
done("x.grp.actions.orbit-counting.07")

# --- x.grp.actions.orbit-counting.08 ------------------------------------------------------


def qmul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2, a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2, a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


Q8 = [tuple(sgn * (1 if k == i else 0) for k in range(4)) for i in range(4) for sgn in (1, -1)]
one, qi, qj = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)
qinv = lambda x: next(y for y in Q8 if qmul(x, y) == one)
assert qmul(qmul(qj, qi), qinv(qj)) == (0, -1, 0, 0)
minus = lambda x: tuple(-a for a in x)
assert {x for x in Q8 if qmul(x, qi) == qmul(qi, x)} == {one, minus(one), qi, minus(qi)}


def commuting(G, m):
    return sum(1 for x in G for y in G if m(x, y) == m(y, x))


def nclasses(G, m, iv):
    seen, k = set(), 0
    for x in G:
        if x not in seen:
            k += 1
            seen |= {m(m(g, x), iv(g)) for g in G}
    return k


for G, m, iv, k, pairs, prob in ((S3, mul, inv, 3, 18, Fraction(1, 2)), (D4, mul, inv, 5, 40, Fraction(5, 8)),
                                 (A4, mul, inv, 4, 48, Fraction(1, 3)), (Q8, qmul, qinv, 5, 40, Fraction(5, 8))):
    assert nclasses(G, m, iv) == k and commuting(G, m) == pairs == k * len(G)
    assert Fraction(pairs, len(G) ** 2) == prob
d4classes = {frozenset(c) for c in classes(D4)}
assert d4classes == {frozenset({named["e"]}), frozenset({named["r2"]}), frozenset({named["r"], named["r3"]}),
                     frozenset({named["s"], named["r2s"]}), frozenset({named["rs"], named["r3s"]})}
centraliser = lambda x: {g for g in D4 if mul(g, x) == mul(x, g)}
assert centraliser(named["s"]) == {named[k] for k in ("e", "r2", "s", "r2s")}
assert centraliser(named["rs"]) == {named[k] for k in ("e", "r2", "rs", "r3s")}
assert conj(r, named["s"]) == named["r2s"] and conj(r, named["rs"]) == named["r3s"]
done("x.grp.actions.orbit-counting.08")

# --- x.grp.actions.orbit-counting.09 ------------------------------------------------------


def double_cosets(G, H, K):
    out, seen = [], set()
    for g in G:
        if g not in seen:
            d = frozenset(mul(mul(h, g), k) for h in H for k in K)
            seen |= d
            out.append(d)
    return out


def left_cosets(G, K):
    return {frozenset(mul(a, k) for k in K) for a in G}


K3 = [ident(3), cyc([[1, 2]], 3)]
assert sorted(len(d) for d in double_cosets(S3, K3, K3)) == [2, 4]
cos3 = left_cosets(S3, K3)
on_cosets = lambda h, C: frozenset(mul(h, a) for a in C)
assert sorted(fix(K3, cos3, on_cosets).values()) == [1, 3]
D = [ident(4)] + [cyc(c, 4) for c in ([[1, 2]], [[3, 4]], [[1, 2], [3, 4]], [[1, 3], [2, 4]], [[1, 4], [2, 3]],
                                     [[1, 3, 2, 4]], [[1, 4, 2, 3]])]
split = frozenset({E(1, 2), E(3, 4)})
assert set(D) == {g for g in S4 if frozenset(on_sets(g, e) for e in split) == split} and closure(D, 4) == set(D)
cosD = left_cosets(S4, D)
assert len(cosD) == 3
fD = fix(D, cosD, on_cosets)
assert sum(fD.values()) == 16 and len(orbits(D, cosD, on_cosets)) == 2
for h in D:
    assert fD[h] == {(1, 1, 1, 1): 3, (2, 2): 3, (2, 1, 1): 1, (4,): 1}[cycle_type(h)]
assert sorted(len(d) for d in double_cosets(S4, D, D)) == [8, 16]
t23 = cyc([[2, 3]], 4)
Dc = {conj(t23, x) for x in D}
V = {g for g in S4 if cycle_type(g) in ((1, 1, 1, 1), (2, 2))}
assert Dc & set(D) == V and len(D) * len(D) // len(V) == 16
done("x.grp.actions.orbit-counting.09")

# --- x.grp.actions.orbit-counting.10 ------------------------------------------------------
S5 = sym(5)
two_sets5 = [frozenset(x) for x in combinations(range(5), 2)]
rows = {(1, 1, 1, 1, 1): (1, 10), (2, 1, 1, 1): (10, 4), (2, 2, 1): (15, 2), (3, 1, 1): (20, 1),
        (3, 2): (20, 1), (4, 1): (30, 0), (5,): (24, 0)}
f5s = fix(S5, two_sets5, on_sets)
for t, (count, fixed) in rows.items():
    els = [g for g in S5 if cycle_type(g) == t]
    assert len(els) == count and all(f5s[g] == fixed for g in els)
    for g in els:  # f = C(p, 2) + t, with p fixed points and t two-cycles
        p_ = sum(1 for i in range(5) if g[i] == i)
        assert f5s[g] == p_ * (p_ - 1) // 2 + t.count(2)
assert sum(c for c, _ in rows.values()) == 120
assert sum(f5s.values()) == 120 and sum(v * v for v in f5s.values()) == 360
assert len(orbits(S5, two_sets5, on_sets)) == 1
pair_orbits = orbits(S5, [(a, b) for a in two_sets5 for b in two_sets5], pairs_action(on_sets))
assert len(pair_orbits) == 3
assert {frozenset(len(a & b) for a, b in o) for o in pair_orbits} == {frozenset({2}), frozenset({1}), frozenset({0})}
st12 = [g for g in S5 if on_sets(g, frozenset({0, 1})) == frozenset({0, 1})]
assert sorted(len(o) for o in orbits(st12, two_sets5, on_sets)) == [1, 3, 6]
done("x.grp.actions.orbit-counting.10")

# --- x.grp.actions.orbit-counting.11 (instances only) -------------------------------------


def product_action(a1, a2):
    return lambda g, xy: (a1(g, xy[0]), a2(g, xy[1]))


def check_ex11(G, X, a1, Y, a2):
    lhs = len(orbits(G, [(x, y) for x in X for y in Y], product_action(a1, a2)))
    rhs = 0
    for o in orbits(G, X, a1):
        for x in o:  # every choice of point gives the same count
            Gx = [g for g in G if a1(g, x) == x]
            assert len(orbits(Gx, Y, a2)) == len(orbits([g for g in G if a1(g, next(iter(o))) == next(iter(o))], Y, a2))
        x0 = next(iter(o))
        rhs += len(orbits([g for g in G if a1(g, x0) == x0], Y, a2))
    assert lhs == rhs


A3 = alt(3)
sets3 = [frozenset(x) for x in combinations(range(3), 2)]
acts_S3 = [(list(range(3)), on_points), (list(S3), conj), (sets3, on_sets), (X5, act5)]
acts_D4 = [(list(range(4)), on_points), (two_sets4, on_sets), (colourings, recolour)]
for G, acts in ((S3, acts_S3), (D4, acts_D4)):
    for X, a1 in acts:
        for Y, a2 in acts:
            check_ex11(G, X, a1, Y, a2)
done("x.grp.actions.orbit-counting.11 (instances for actions of S_3 and D_4, only)")

# --- x.grp.actions.orbit-counting.12 ------------------------------------------------------
f_s4 = list(f4.values())
assert [Fraction(sum(v ** k for v in f_s4), 24) for k in (1, 2, 3)] == [1, 2, 5]
assert sum(v ** 3 for v in f_s4) == 120
f_s5 = list(fix(S5, range(5), on_points).values())
assert [sum(v ** k for v in f_s5) for k in (1, 2, 3, 4)] == [120, 240, 600, 1800]
type_fixed = {(1, 1, 1, 1, 1): 5, (2, 1, 1, 1): 3, (2, 2, 1): 1, (3, 1, 1): 2, (3, 2): 0, (4, 1): 1, (5,): 0}
assert all(sum(1 for i in range(5) if g[i] == i) == type_fixed[cycle_type(g)] for g in S5)


def set_partitions(k, most):
    """Number of ways to split k labelled positions into at most `most` non-empty blocks."""
    S = [[0] * (k + 1) for _ in range(k + 1)]  # Stirling numbers of the second kind
    S[0][0] = 1
    for i in range(1, k + 1):
        for j in range(1, i + 1):
            S[i][j] = j * S[i - 1][j] + S[i - 1][j - 1]
    return sum(S[k][j] for j in range(0, min(k, most) + 1))


assert [set_partitions(k, k) for k in range(1, 6)] == [1, 2, 5, 15, 52]
for n in range(1, 7):
    fv = list(fix(sym(n), range(n), on_points).values())
    for k in range(1, 6):
        assert Fraction(sum(v ** k for v in fv), factorial(n)) == set_partitions(k, n)
assert set_partitions(2, 1) == 1 and set_partitions(3, 2) == 4
done("x.grp.actions.orbit-counting.12")

# --- x.grp.actions.orbit-counting.13 (instances only) -------------------------------------


def gl2(p):
    return [m for m in product(range(p), repeat=4) if (m[0] * m[3] - m[1] * m[2]) % p]


def apply(m, v, p):
    return ((m[0] * v[0] + m[1] * v[1]) % p, (m[2] * v[0] + m[3] * v[1]) % p)


for p in (2, 3, 5):
    G = gl2(p)
    order = (p * p - 1) * (p * p - p)
    assert len(G) == order == p * (p - 1) ** 2 * (p + 1)
    vecs = list(product(range(p), repeat=2))
    lines = {frozenset(((c * v[0]) % p, (c * v[1]) % p) for c in range(1, p)) for v in vecs if v != (0, 0)}
    assert len(lines) == p + 1
    on_line = lambda m, L: frozenset(apply(m, v, p) for v in L)
    assert len(orbits(G, vecs, lambda m, v: apply(m, v, p))) == 2
    assert len(orbits(G, list(lines), on_line)) == 1
    assert len(orbits(G, [(a, b) for a in lines for b in lines], pairs_action(on_line))) == 2
    assert sum(sum(1 for v in vecs if apply(m, v, p) == v) for m in G) == 2 * order
    ell = {m: sum(1 for L in lines if on_line(m, L) == L) for m in G}
    assert sum(ell.values()) == order and sum(v * v for v in ell.values()) == 2 * order
    scalar = [m for m in G if m[1] == m[2] == 0 and m[0] == m[3]]
    assert len(scalar) == p - 1 and all(ell[m] == p + 1 for m in scalar)
    others = [m for m in G if m not in scalar]
    assert all(ell[m] <= 2 for m in others)
    n0, n1, n2 = (sum(1 for m in others if ell[m] == i) for i in range(3))
    assert n0 == p * p * (p - 1) ** 2 // 2
    assert n1 == (p * p - 1) * (p - 1)
    assert 2 * n2 == p * (p * p - 1) * (p - 2)
    irreducible = sum(1 for b in range(p) for c in range(p) if all((x * x + b * x + c) % p for x in range(p)))
    assert irreducible == (p * p - p) // 2 and n0 == irreducible * (p * p - p)
assert len([m for m in gl2(3)]) == 48
# each irreducible monic quadratic is the characteristic polynomial of exactly p^2 - p elements (p = 2, 3, 5, 7)
for p in (2, 3, 5, 7):
    per_poly = {}
    for m in gl2(p):
        b, c = (-(m[0] + m[3])) % p, (m[0] * m[3] - m[1] * m[2]) % p  # x^2 + b x + c
        if all((x * x + b * x + c) % p for x in range(p)):
            per_poly[(b, c)] = per_poly.get((b, c), 0) + 1
    assert len(per_poly) == (p * p - p) // 2 and set(per_poly.values()) == {p * p - p}
done("x.grp.actions.orbit-counting.13 (instances p = 2, 3, 5, and p = 7 for the count per polynomial, only)")

# --- grp.actions.orbit-counting.proof-trace-of-the-averaging-operator (the remark on characteristic p) ---
def rank_mod(rows, p):
    """Rank over the field F_p of a matrix given as a list of rows."""
    m = [[x % p for x in row] for row in rows]
    rk, col, ncols = 0, 0, len(m[0]) if m else 0
    while rk < len(m) and col < ncols:
        piv = next((i for i in range(rk, len(m)) if m[i][col]), None)
        if piv is None:
            col += 1
            continue
        m[rk], m[piv] = m[piv], m[rk]
        a = pow(m[rk][col], p - 2, p)
        m[rk] = [x * a % p for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][col]:
                c = m[i][col]
                m[i] = [(x - c * y) % p for x, y in zip(m[i], m[rk])]
        rk += 1
        col += 1
    return rk


def averaging_map_mod(G, X, act, p):
    """The matrix of P = (1/|G|) sum_g rho(g) over F_p, with rho(g) e_x = e_{g.x}; needs p not dividing |G|."""
    idx = {x: i for i, x in enumerate(X)}
    P = [[0] * len(X) for _ in X]
    for g in G:
        for x in X:
            P[idx[act(g, x)]][idx[x]] += 1
    a = pow(len(G) % p, p - 2, p)
    return [[v * a % p for v in row] for row in P]


def matmul_mod(A, B, p):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) % p for j in range(len(B[0]))] for i in range(len(A))]


PRIMES = [q for q in range(2, 110) if all(q % d for d in range(2, q))]
# Proof C over F_p, for every subgroup H of S_m on its m points (m = 1, ..., 4) and every prime p < 110 not dividing |H|:
# P^2 = P; its rank is N exactly; its trace is N mod p; |H| N = sum f mod p; for p > |X| the residue fixes N among 0..|X|;
# for p > |H||X| the congruence forces |H| N = sum f.
for m in range(1, 5):
    X = list(range(m))
    for H in all_subgroups(m):
        N, total = len(orbits(H, X, on_points)), sum(fix(H, X, on_points).values())
        for p in PRIMES:
            if len(H) % p == 0:
                continue
            P = averaging_map_mod(H, X, on_points, p)
            assert matmul_mod(P, P, p) == P and rank_mod(P, p) == N
            tr = sum(P[i][i] for i in range(m)) % p
            assert tr == N % p and (len(H) * N - total) % p == 0
            if p > m:
                assert [n for n in range(m + 1) if n % p == tr] == [N]
            if p > len(H) * m:
                assert [n for n in range(m + 1) if (len(H) * n - total) % p == 0] == [N] and len(H) * N == total
# the example: C_2 swapping two points, over F_5 (|G||X| = 4 < 5): 2N = 2 + 0 mod 5 forces N = 1
C2 = [ident(2), cyc([[1, 2]], 2)]
f_c2 = fix(C2, [0, 1], on_points)
assert sorted(f_c2.values()) == [0, 2] and len(orbits(C2, [0, 1], on_points)) == 1
assert [n for n in range(3) if (2 * n - sum(f_c2.values())) % 5 == 0] == [1]
assert sum(averaging_map_mod(C2, [0, 1], on_points, 5)[i][i] for i in range(2)) % 5 == 1
# the witness: the trivial group on p points, N = p, yet the trace and both sides of |G| N = sum f are 0 mod p,
# so among 0..p the residue allows both N = 0 and N = p
for p in (2, 3, 5, 7):
    X, triv = list(range(p)), [ident(p)]
    N, total = len(orbits(triv, X, on_points)), sum(fix(triv, X, on_points).values())
    P = averaging_map_mod(triv, X, on_points, p)
    assert N == total == p and rank_mod(P, p) == p and sum(P[i][i] for i in range(p)) % p == 0
    assert [n for n in range(p + 1) if (1 * n - total) % p == 0] == [0, p]
done("grp.actions.orbit-counting.proof-trace-of-the-averaging-operator (the remark on characteristic p: instances, the example and the witness, only)")

# --- x.grp.actions.orbit-counting.14 ------------------------------------------------------
# The example: S_3 on five points (checked above). Minimality: an action of any group on a set X
# has the same fixed-point sets as the action of its image in Sym(X), so it is enough to check
# every subgroup of S_n for n <= 4.
for n in range(1, 5):
    for H in all_subgroups(n):
        no_common = not [x for x in range(n) if all(h[x] == x for h in H)]
        every_fixes = all(any(h[x] == x for x in range(n)) for h in H)
        assert not (no_common and every_fixes)
assert all(v >= 1 for v in f5.values()) and len(X5) == 5
done("x.grp.actions.orbit-counting.14")

# --- x.grp.actions.orbit-counting.15 ------------------------------------------------------
for G, n, fv in ((A4, 4, fa), (AGL, 5, fa5)):
    assert all(v <= 1 for g, v in fv.items() if g != ident(n))
    assert sum(1 for v in fv.values() if v == 0) == n - 1
assert {g for g in AGL if fa5[g] == 0} == {tuple((x + b) % 5 for x in range(5)) for b in range(1, 5)}
done("x.grp.actions.orbit-counting.15")

# --- x.grp.actions.orbit-counting.16 ------------------------------------------------------
assert sum(1 for v in fa.values() if v == 0) == 3 == len(A4) // 4
assert sum(1 for v in fa5.values() if v == 0) == 4 == len(AGL) // 5
assert sum(1 for v in f4.values() if v == 0) == 9 and len(S4) // 4 == 6
# the bound, and the identity S = (r - 1)|G|, for every transitive subgroup of S_4 and S_5 (instances)
for n in (4, 5):
    for H in all_subgroups(n):
        if len(orbits(H, range(n), on_points)) != 1:
            continue
        fv = fix(H, range(n), on_points)
        rr = len(orbits(H, list(product(range(n), repeat=2)), on_tuples))
        assert sum((v - 1) * (v - n) for v in fv.values()) == (rr - 1) * len(H)
        assert n * sum(1 for v in fv.values() if v == 0) >= len(H)
done("x.grp.actions.orbit-counting.16 (the examples; the bound for transitive subgroups of S_4 and S_5 as instances)")
