"""Checks of the concrete claims in 11-a5-and-s5.md.

Run from the cluster directory: python3 checks/a5_s5.py
Plain Python; no sympy. A permutation of {1, ..., n} is a tuple p with p[i - 1] = image of i.
Products follow the lesson: mul(s, t) is s after t, (st)(i) = s(t(i)), right to left.
The icosahedron is computed exactly, with numbers a + b sqrt(5) for rational a, b.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial, lcm


# ---------------------------------------------------------------------------
# Permutations


def P(text, n=5):
    """Permutation from 1-based cycle notation such as '(1 2)(3 4)'; '' or 'e' is the identity."""
    img = list(range(1, n + 1))
    for chunk in text.replace("e", "").split(")"):
        chunk = chunk.strip().lstrip("(")
        if not chunk:
            continue
        pts = [int(x) for x in chunk.split()]
        for a, b in zip(pts, pts[1:] + pts[:1]):
            img[a - 1] = b
    return tuple(img)


def mul(*ps):
    """p1 p2 ... pk: apply pk first and p1 last."""
    out = ps[-1]
    for p in reversed(ps[:-1]):
        out = tuple(p[out[i] - 1] for i in range(len(out)))
    return out


def inv(p):
    q = [0] * len(p)
    for i, x in enumerate(p):
        q[x - 1] = i + 1
    return tuple(q)


def ident(n):
    return tuple(range(1, n + 1))


def power(p, k):
    out = ident(len(p))
    for _ in range(k):
        out = mul(p, out)
    return out


def order(p):
    k, q = 1, p
    while q != ident(len(p)):
        q, k = mul(p, q), k + 1
    return k


def conj(g, x):
    return mul(g, x, inv(g))


def comm(a, b):
    return mul(a, b, inv(a), inv(b))


def cycle_type(p):
    seen, lens = set(), []
    for i in range(1, len(p) + 1):
        if i not in seen:
            j, L = i, 0
            while j not in seen:
                seen.add(j)
                j, L = p[j - 1], L + 1
            lens.append(L)
    return tuple(sorted(lens, reverse=True))


def sign(p):
    return (-1) ** sum(L - 1 for L in cycle_type(p))


def fixed(p):
    return {i for i in range(1, len(p) + 1) if p[i - 1] == i}


def closure(gens, n=5):
    elts = {ident(n)}
    frontier = [ident(n)]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mul(g, x)
            if y not in elts:
                elts.add(y)
                frontier.append(y)
    return frozenset(elts)


def all_subgroups(G, n=5):
    """Every subgroup of the finite permutation group G, by joining one element at a time."""
    subs = {}
    for g in G:
        subs.setdefault(closure([g], n), [g])
    frontier = list(subs.items())
    while frontier:
        new = []
        for H, gens in frontier:
            for g in G:
                if g not in H:
                    K = closure(gens + [g], n)
                    if K not in subs:
                        subs[K] = gens + [g]
                        new.append((K, gens + [g]))
        frontier = new
    return list(subs)


def conj_set(g, H):
    return frozenset(conj(g, h) for h in H)


def is_normal(H, G):
    return all(conj_set(g, H) == H for g in G)


def centraliser(x, G):
    return frozenset(g for g in G if mul(g, x) == mul(x, g))


def normaliser(H, G):
    return frozenset(g for g in G if conj_set(g, H) == H)


def classes(G):
    out, seen = [], set()
    for x in sorted(G):
        if x not in seen:
            c = frozenset(conj(g, x) for g in G)
            seen |= c
            out.append(c)
    return out


def derived(G, n=5):
    return closure(list({comm(a, b) for a in G for b in G}), n)


def solvable(G, n):
    H = frozenset(G)
    while len(H) > 1:
        D = derived(H, n)
        if D == H:
            return False
        H = D
    return True


def order_stats(H):
    stats = {}
    for h in H:
        stats[order(h)] = stats.get(order(h), 0) + 1
    return dict(sorted(stats.items()))


def extend_hom(gens, images, n_src):
    """The homomorphism sending gens[i] to images[i], or None if there is none.

    Build the map along the Cayley graph from the identity and check every edge; a map that is
    consistent on every edge g x -> img(g) f(x) is a homomorphism.
    """
    e = ident(n_src)
    f = {e: ident(len(images[0]))}
    frontier = [e]
    while frontier:
        x = frontier.pop()
        for g, im in zip(gens, images):
            y, v = mul(g, x), mul(im, f[x])
            if y in f:
                if f[y] != v:
                    return None
            else:
                f[y] = v
                frontier.append(y)
    return f


def done(unit):
    print("ok", unit)


S5 = [tuple(p) for p in permutations(range(1, 6))]
A5 = [p for p in S5 if sign(p) == 1]
S5set, A5set = frozenset(S5), frozenset(A5)
E = ident(5)
x5 = P("(1 2 3 4 5)")
DIVISORS_60 = {d for d in range(1, 61) if 60 % d == 0}
DIVISORS_120 = {d for d in range(1, 121) if 120 % d == 0}
SUBS_A5 = all_subgroups(A5)
SUBS_S5 = all_subgroups(S5)


def type_name(p):
    return {(1, 1, 1, 1, 1): "e", (2, 1, 1, 1): "2", (2, 2, 1): "22", (3, 1, 1): "3",
            (3, 2): "32", (4, 1): "4", (5,): "5"}[cycle_type(p)]


def by_order(subs):
    out = {}
    for H in subs:
        out[len(H)] = out.get(len(H), 0) + 1
    return dict(sorted(out.items()))


def subgroup_classes(subs, G):
    return {frozenset(conj_set(g, H) for g in G) for H in subs}


def maximal(subs, G):
    return [H for H in subs if len(H) < len(G) and not any(H < K and len(K) < len(G) for K in subs)]


def stab(i, G):
    return frozenset(g for g in G if g[i - 1] == i)


# ---------------------------------------------------------------------------
# The pair


def class_sums(sizes):
    """All sums 1 + (a sub-multiset of the sizes)."""
    return {1 + sum(c) for k in range(len(sizes) + 1) for c in combinations(sizes, k)}


S4 = [tuple(p) for p in permutations(range(1, 5))]
A4 = [p for p in S4 if sign(p) == 1]
cls_A4 = classes(A4)
assert sorted(len(c) for c in cls_A4) == [1, 3, 4, 4]
assert class_sums([3, 4, 4]) == {1, 4, 5, 8, 9, 12}
assert class_sums([3, 4, 4]) & {1, 2, 3, 4, 6, 12} == {1, 4, 12}
V4in4 = frozenset([ident(4)]) | next(c for c in cls_A4 if len(c) == 3)
assert V4in4 == closure(list(V4in4), 4) and is_normal(V4in4, A4)
cls_A5 = classes(A5)
assert sorted(len(c) for c in cls_A5) == [1, 12, 12, 15, 20]
sums5 = class_sums([15, 20, 12, 12])
assert sums5 == {1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60}
assert sums5 & DIVISORS_60 == {1, 60}
assert DIVISORS_60 == {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60}
done("grp.zoo.pair-class-sums-in-a4-and-a5")

# ---------------------------------------------------------------------------
# Data sheets

assert len(A5) == 60 and len(S5) == 120
assert closure([P("(1 2 3)"), x5]) == A5set
assert closure([P("(1 2)"), x5]) == S5set
assert order_stats(A5) == {1: 1, 2: 15, 3: 20, 5: 24}
assert lcm(*{order(p) for p in A5}) == 30
assert len(SUBS_A5) == 59 and len(subgroup_classes(SUBS_A5, A5)) == 9
assert sorted(len(H) for H in SUBS_A5 if is_normal(H, A5)) == [1, 60]
assert derived(A5) == A5set
assert sorted(by_order(maximal(SUBS_A5, A5)).items()) == [(6, 10), (10, 6), (12, 5)]
assert by_order([H for H in SUBS_A5 if len(H) in (4, 3, 5)]) == {3: 10, 4: 5, 5: 6}
assert all(order_stats(H) == {1: 1, 2: 3} for H in SUBS_A5 if len(H) == 4)  # Sylow 2: Klein four-groups
assert all(centraliser(g, A5) != A5set for g in A5 if g != E)
done("grp.zoo.a5")

assert order_stats(S5) == {1: 1, 2: 25, 3: 20, 4: 30, 5: 24, 6: 20}
assert max(order(p) for p in S5) == 6 and lcm(*{order(p) for p in S5}) == 60
assert len(SUBS_S5) == 156 and len(subgroup_classes(SUBS_S5, S5)) == 19
assert by_order(SUBS_S5) == {1: 1, 2: 25, 3: 10, 4: 35, 5: 6, 6: 30, 8: 15, 10: 6, 12: 15, 20: 6, 24: 5,
                             60: 1, 120: 1}
assert sorted(len(H) for H in SUBS_S5 if is_normal(H, S5)) == [1, 60, 120]
assert derived(S5) == A5set
assert by_order(maximal(SUBS_S5, S5)) == {12: 10, 20: 6, 24: 5, 60: 1}
mx = maximal(SUBS_S5, S5)
assert {H for H in mx if len(H) == 24} == {stab(i, S5) for i in range(1, 6)}
# the ten maximal subgroups of order 12 are the stabilisers of a 2-set (S_3 x S_2)
two_sets = [frozenset(c) for c in combinations(range(1, 6), 2)]
setstab = {T: frozenset(g for g in S5 if {g[i - 1] for i in T} == set(T)) for T in two_sets}
assert {H for H in mx if len(H) == 12} == set(setstab.values())
assert all(order_stats(H) == {1: 1, 2: 7, 3: 2, 6: 2} for H in setstab.values())
assert by_order([H for H in SUBS_S5 if len(H) in (8, 3, 5)]) == {3: 10, 5: 6, 8: 15}
assert all(centraliser(g, S5) != S5set for g in S5 if g != E)
done("grp.zoo.s5")

# ---------------------------------------------------------------------------
# Classes of S_5

types = {}
for p in S5:
    types.setdefault(type_name(p), []).append(p)
expected = {"e": (1, 1, 1), "2": (10, 2, -1), "22": (15, 2, 1), "3": (20, 3, 1), "32": (20, 6, -1),
            "4": (30, 4, -1), "5": (24, 5, 1)}
for t, (count, o, sg) in expected.items():
    assert len(types[t]) == count, t
    assert {order(p) for p in types[t]} == {o} and {sign(p) for p in types[t]} == {sg}
cls_S5 = classes(S5)
assert len(cls_S5) == 7 and {frozenset(v) for v in types.values()} == set(cls_S5)
assert sum(len(c) for c in cls_S5) == 120 == 1 + 10 + 15 + 20 + 20 + 30 + 24
assert [p for p in S5 if centraliser(p, S5) == S5set] == [E]
# the counts by successive choices
assert len(types["2"]) == factorial(5) // (factorial(2) * factorial(3))
assert len(types["22"]) == 5 * 3 and len(types["3"]) == 10 * 2 and len(types["32"]) == 10 * 2
assert len(types["4"]) == 5 * 6 and len(types["5"]) == 24
done("grp.zoo.s5-classes")
done("grp.zoo.s5-classes.proof-count-by-cycle-type")

reps = {"e": E, "2": P("(1 2)"), "22": P("(1 2)(3 4)"), "3": P("(1 2 3)"), "32": P("(1 2 3)(4 5)"),
        "4": P("(1 2 3 4)"), "5": x5}
cent_orders = {"e": 120, "2": 12, "22": 8, "3": 6, "32": 6, "4": 4, "5": 5}
for t, r in reps.items():
    C = centraliser(r, S5)
    assert len(C) == cent_orders[t], t
    assert len(C) * len(types[t]) == 120
# the centralisers as the lesson describes them
assert centraliser(P("(1 2)"), S5) == frozenset(mul(a, b) for a in (E, P("(1 2)"))
                                                for b in closure([P("(3 4)"), P("(3 4 5)")]))
assert centraliser(P("(1 2)(3 4)"), S5) == closure([P("(1 2)"), P("(3 4)"), P("(1 3)(2 4)")])
assert centraliser(P("(1 2 3)"), S5) == closure([P("(1 2 3)"), P("(4 5)")])
assert centraliser(P("(1 2 3)(4 5)"), S5) == closure([P("(1 2 3)(4 5)")])
assert centraliser(P("(1 2 3 4)"), S5) == closure([P("(1 2 3 4)")])
assert centraliser(x5, S5) == closure([x5])
done("grp.zoo.s5-classes.proof-classes-from-centralisers")

# ---------------------------------------------------------------------------
# Classes of A_5

assert {frozenset(c) for c in cls_A5} == {frozenset([E]), frozenset(types["22"]), frozenset(types["3"]),
                                          frozenset(conj(g, x5) for g in A5),
                                          frozenset(conj(g, mul(x5, x5)) for g in A5)}
cx = frozenset(conj(g, x5) for g in A5)
x2, x3, x4 = power(x5, 2), power(x5, 3), power(x5, 4)
assert x2 == P("(1 3 5 2 4)") and x4 == P("(1 5 4 3 2)") and x3 == P("(1 4 2 5 3)")
assert x4 in cx and x2 not in cx and x3 not in cx and len(cx) == 12
assert sum(len(c) for c in cls_A5) == 60 == 1 + 15 + 20 + 12 + 12
for t, r in (("22", P("(1 2)(3 4)")), ("3", P("(1 2 3)")), ("5", x5)):
    assert len(centraliser(r, A5)) == {"22": 4, "3": 3, "5": 5}[t]
assert centraliser(P("(1 2)(3 4)"), A5) == frozenset([E, P("(1 2)(3 4)"), P("(1 3)(2 4)"), P("(1 4)(2 3)")])
assert centraliser(P("(1 2 3)"), A5) == closure([P("(1 2 3)")])
assert centraliser(x5, A5) == closure([x5])
# conjugators: (2 3 5 4) carries x to x^2, (2 5)(3 4) carries x to x^-1
assert conj(P("(2 3 5 4)"), x5) == x2 and sign(P("(2 3 5 4)")) == -1
assert conj(P("(2 5)(3 4)"), x5) == x4 and sign(P("(2 5)(3 4)")) == 1
assert all(sign(s) == -1 for s in S5 if conj(s, x5) == x2)
assert all(p in cx or p in frozenset(conj(g, x2) for g in A5) for p in types["5"])
assert len(centraliser(P("(1 2)(3 4)"), A5)) == 4 and len(centraliser(P("(1 2)(3 4)"), S5)) == 8
done("grp.zoo.a5-classes")
done("grp.zoo.a5-classes.proof-centraliser-orders")
# proof B: an odd permutation commutes with x exactly for the two unsplit classes
assert sign(P("(1 2)")) == -1 and mul(P("(1 2)"), P("(1 2)(3 4)")) == mul(P("(1 2)(3 4)"), P("(1 2)"))
assert sign(P("(4 5)")) == -1 and mul(P("(4 5)"), P("(1 2 3)")) == mul(P("(1 2 3)"), P("(4 5)"))
assert all(sign(g) == 1 for g in centraliser(x5, S5))
# the comparison: |S_5-class| / |A_5-class| = 2 / [C_S5(c) : C_A5(c)], and the class splits
# exactly when no odd permutation commutes with c (round 1, objection 1)
for c in A5:
    clS = frozenset(conj(g, c) for g in S5)
    clA = frozenset(conj(g, c) for g in A5)
    idx = len(centraliser(c, S5)) // len(centraliser(c, A5))
    assert idx in (1, 2) and len(clS) * idx == 2 * len(clA)
    assert (len(clS) == 2 * len(clA)) == all(sign(g) == 1 for g in centraliser(c, S5))
c123 = P("(1 2 3)")
assert len(centraliser(c123, S5)) // len(centraliser(c123, A5)) == 2
assert len(frozenset(conj(g, c123) for g in S5)) == len(frozenset(conj(g, c123) for g in A5)) == 20
# round 2 (objection 5): the class of c in S_5 splits in A_5 exactly when the parts of its cycle type,
# fixed points included, are odd and pairwise distinct
for c in A5:
    ct = cycle_type(c)
    splits = len(frozenset(conj(g, c) for g in S5)) == 2 * len(frozenset(conj(g, c) for g in A5))
    assert splits == (all(L % 2 == 1 for L in ct) and len(set(ct)) == len(ct))
    assert splits == (ct == (5,))
done("grp.zoo.a5-classes.proof-split-the-classes-of-s5")

# ---------------------------------------------------------------------------
# Normal subgroups of A_5

assert sorted(len(H) for H in SUBS_A5 if is_normal(H, A5)) == [1, 60]
# every union of classes containing e: only {e} and A_5 are subgroups at all
nontriv = [c for c in cls_A5 if len(c) > 1]
for k in range(len(nontriv) + 1):
    for cs in combinations(nontriv, k):
        U = frozenset([E]).union(*cs)
        assert (len(U) in DIVISORS_60) == (len(U) in (1, 60))
done("grp.zoo.a5-normal-subgroups")
assert class_sums([15, 20, 12, 12]) & DIVISORS_60 == {1, 60}
assert class_sums([15, 20, 24]) & DIVISORS_60 == {1, 60}  # even without the splitting of the 5-cycles
assert mul(P("(1 2 3)"), P("(3 4 5)")) == x5 and mul(P("(3 4 5)"), P("(1 2 3)")) == P("(1 2 4 5 3)")
done("grp.zoo.a5-normal-subgroups.proof-class-sizes-and-lagrange")

# proof B: for every double transposition x = (a b)(c d) with fixed point e, and g = (a b e),
# x (g x g^-1) = (a b e); for every 5-cycle x = (a b c d e) and g = (a b c), (g x g^-1) x^-1 = (a b d)
assert conj(P("(1 2 5)"), P("(1 2)(3 4)")) == P("(2 5)(3 4)")
assert mul(P("(1 2)(3 4)"), P("(2 5)(3 4)")) == P("(1 2 5)")
for a, b, c, d in permutations(range(1, 6), 4):
    e = ({1, 2, 3, 4, 5} - {a, b, c, d}).pop()
    x = P(f"({a} {b})({c} {d})")
    g = P(f"({a} {b} {e})")
    assert g in A5set and mul(x, conj(g, x)) == P(f"({a} {b} {e})")
for a, b, c, d, e in permutations(range(1, 6)):
    x = P(f"({a} {b} {c} {d} {e})")
    g = P(f"({a} {b} {c})")
    assert conj(g, x) == P(f"({b} {c} {a} {d} {e})")
    assert mul(conj(g, x), inv(x)) == P(f"({a} {b} {d})")
assert conj(P("(1 2 3)"), x5) == P("(1 4 5 2 3)") and mul(P("(1 4 5 2 3)"), inv(x5)) == P("(1 2 4)")
assert frozenset(types["3"]) in {frozenset(c) for c in cls_A5}
assert closure(types["3"]) == A5set
done("grp.zoo.a5-normal-subgroups.proof-reach-a-three-cycle")

# ---------------------------------------------------------------------------
# Missing orders, and all subgroups of A_5

assert not any(len(H) in (15, 20, 30) for H in SUBS_A5)
assert all(factorial(k) < 60 for k in (4, 3, 2))
done("grp.zoo.a5-missing-subgroup-orders")
done("grp.zoo.a5-missing-subgroup-orders.proof-act-on-the-cosets")
odd = [g for g in A5 if order(g) % 2 == 1]
assert len(odd) == 45 > 30
assert all(mul(power(g, (order(g) + 1) // 2), power(g, (order(g) + 1) // 2)) == g for g in odd)
assert not any(order(g) == 15 for g in A5)
P5 = closure([x5])
assert len([H for H in SUBS_A5 if len(H) == 5]) == 6
assert len(normaliser(P5, A5)) == 10 and 60 // 10 == 6
assert [k for k in range(1, 5) if 4 % k == 0 and k % 5 == 1] == [1]
other5 = frozenset(conj(g, x2) for g in A5)
assert all(mul(y, y) in cx for y in other5)
done("grp.zoo.a5-missing-subgroup-orders.proof-element-orders-and-normalisers")

assert by_order(SUBS_A5) == {1: 1, 2: 15, 3: 10, 4: 5, 5: 6, 6: 10, 10: 6, 12: 5, 60: 1}
assert sum(by_order(SUBS_A5).values()) == 59
for n_, k in ((2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (10, 1), (12, 1), (60, 1), (1, 1)):
    assert len(subgroup_classes([H for H in SUBS_A5 if len(H) == n_], A5)) == k
# order 4: the Klein four-group on the four points other than i
for H in (H for H in SUBS_A5 if len(H) == 4):
    pts = set(range(1, 6)) - set().union(*[set(range(1, 6)) - fixed(h) for h in H])
    assert len(pts) == 1
assert len([H for H in SUBS_A5 if len(H) == 4]) == 5
# order 6: the normaliser of <(a b c)>, generated by (a b c) and (a b)(d e); exactly three involutions invert c
c3 = P("(1 2 3)")
inverters = [t for t in A5 if order(t) == 2 and conj(t, c3) == inv(c3)]
assert set(inverters) == {P("(2 3)(4 5)"), P("(1 3)(4 5)"), P("(1 2)(4 5)")}
assert normaliser(closure([c3]), A5) == closure([c3, P("(1 2)(4 5)")])
six = [H for H in SUBS_A5 if len(H) == 6]
assert len(six) == 10 and all(order_stats(H) == {1: 1, 2: 3, 3: 2} for H in six)
assert all(H == normaliser(frozenset(h for h in H if order(h) in (1, 3)), A5) for H in six)
assert all(not all(h[i - 1] == i for h in H) for H in six for i in range(1, 6))  # no point is fixed by all
# order 10: the normalisers of the six subgroups of order 5, dihedral
ten = [H for H in SUBS_A5 if len(H) == 10]
assert len(ten) == 6 and all(order_stats(H) == {1: 1, 2: 5, 5: 4} for H in ten)
assert {normaliser(H, A5) for H in SUBS_A5 if len(H) == 5} == set(ten)
assert all(sum(1 for h in H if h in cx) == 2 for H in SUBS_A5 if len(H) == 5)
assert conj(P("(2 5)(3 4)"), x5) == inv(x5) and normaliser(P5, A5) == closure([x5, P("(2 5)(3 4)")])
# order 12: the point stabilisers
twelve = [H for H in SUBS_A5 if len(H) == 12]
assert set(twelve) == {stab(i, A5) for i in range(1, 6)}
assert all(order_stats(H) == {1: 1, 2: 3, 3: 8} for H in twelve)
assert len(frozenset(g for g in A5 if {g[0], g[1]} == {1, 2})) == 6  # (S_2 x S_3) cap A_5
# maximality
assert all(not any(H < K for K in twelve) for H in six)
# each subgroup of order 6 (10) has exactly one subgroup of order 3 (5), and K -> N(K) is injective
# (round 1, objection 4)
threes = [H for H in SUBS_A5 if len(H) == 3]
fives_A5 = [H for H in SUBS_A5 if len(H) == 5]
assert all(sum(1 for K in threes if K <= H) == 1 for H in six)
assert all(sum(1 for K in fives_A5 if K <= H) == 1 for H in ten)
assert len({normaliser(K, A5) for K in threes}) == 10 and len({normaliser(K, A5) for K in fives_A5}) == 6
t45 = P("(1 2)(4 5)")
assert closure([c3, t45]) == frozenset([power(c3, k) for k in range(3)] + [mul(power(c3, k), t45) for k in range(3)])
assert all(mul(mul(power(c3, k), t45), mul(power(c3, k), t45)) == E for k in range(3))
s2534 = P("(2 5)(3 4)")
assert all(order(mul(power(x5, k), s2534)) == 2 for k in range(5))
# maximality of order 12: the multiples of 12 dividing 60 (round 1, objection 5)
assert [d for d in sorted(DIVISORS_60) if d % 12 == 0] == [12, 60]
# the non-maximal ones (round 2, objection 7): order 2 in a four-group, 3 in its normaliser of order 6,
# 4 in a point stabiliser, 5 in its normaliser of order 10, and {e} in any of them
four = [H for H in SUBS_A5 if len(H) == 4]
assert all(any(H < V for V in four) for H in SUBS_A5 if len(H) == 2)
assert all(H < normaliser(H, A5) and len(normaliser(H, A5)) == 6 for H in SUBS_A5 if len(H) == 3)
assert all(any(H < K for K in twelve) for H in four)
assert all(H < normaliser(H, A5) and len(normaliser(H, A5)) == 10 for H in SUBS_A5 if len(H) == 5)
assert all(frozenset([E]) < H for H in SUBS_A5 if len(H) > 1)
assert set(maximal(SUBS_A5, A5)) == set(twelve) | set(ten) | set(six)
# the row for order 6, for every set {a, b, p} with q, r the other two points (round 1, objection 6)
for trip in combinations(range(1, 6), 3):
    a_, b_, p_ = trip
    q_, r_ = sorted(set(range(1, 6)) - set(trip))
    cc = P(f"({a_} {b_} {p_})")
    assert closure([cc]) == closure([P(f"({a_} {p_} {b_})")])
    assert closure([cc, P(f"({a_} {b_})({q_} {r_})")]) == normaliser(closure([cc]), A5)
assert len({closure([P(f"({a_} {b_} {p_})")]) for a_, b_, p_ in combinations(range(1, 6), 3)}) == 10
done("grp.zoo.a5-subgroups")
done("grp.zoo.a5-subgroups.proof-sort-by-order")

# ---------------------------------------------------------------------------
# The icosahedron, exactly, in Q(sqrt 5)


class Q5:
    """a + b sqrt(5) with rational a, b."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    def __add__(self, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return Q5(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Q5(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Q5) else Q5(o)))

    def __mul__(self, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = o if isinstance(o, Q5) else Q5(o)
        n = o.a * o.a - 5 * o.b * o.b
        return self * Q5(o.a / n, -o.b / n)

    def __eq__(self, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def __repr__(self):
        return f"({self.a}+{self.b}r5)"


PHI = Q5(Fraction(1, 2), Fraction(1, 2))
assert PHI * PHI == PHI + 1 and Q5(1) / PHI == PHI - 1


def vec(*xs):
    return tuple(x if isinstance(x, Q5) else Q5(x) for x in xs)


def apply(M, v):
    return tuple(sum((M[i][j] * v[j] for j in range(3)), Q5(0)) for i in range(3))


def matmul(A, B):
    return tuple(tuple(sum((A[i][k] * B[k][j] for k in range(3)), Q5(0)) for j in range(3)) for i in range(3))


def transpose(A):
    return tuple(tuple(A[j][i] for j in range(3)) for i in range(3))


def det(A):
    return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))


def dot(u, v):
    return sum((u[i] * v[i] for i in range(3)), Q5(0))


def neg(v):
    return tuple(-t for t in v)


def add(u, v):
    return tuple(u[i] + v[i] for i in range(3))


def scale(c, v):
    return tuple(c * t for t in v)


ID3 = tuple(tuple(Q5(int(i == j)) for j in range(3)) for i in range(3))
Z = Q5(0)
VERTS = []
for a, b in product((1, -1), repeat=2):
    VERTS += [vec(0, a, PHI * b), vec(a, PHI * b, 0), vec(PHI * b, 0, a)]
VSET = set(VERTS)
assert len(VSET) == 12


def dist2(u, v):
    d = add(u, neg(v))
    return dot(d, d)


nbrs = {v: [w for w in VERTS if dist2(v, w) == Q5(4)] for v in VERTS}
assert all(len(ws) == 5 for ws in nbrs.values())
assert all(dist2(v, w) != Q5(4) or w in nbrs[v] for v in VERTS for w in VERTS)
EDGES = [frozenset(e) for e in combinations(VERTS, 2) if dist2(*e) == Q5(4)]
FACES = [frozenset(f) for f in combinations(VERTS, 3) if all(dist2(a, b) == Q5(4) for a, b in combinations(f, 2))]
assert len(EDGES) == 30 and len(FACES) == 20 and 12 * 5 // 2 == 30 and 12 * 5 // 3 == 20
v0 = vec(0, 1, PHI)
assert set(nbrs[v0]) == {vec(1, PHI, 0), vec(-1, PHI, 0), vec(PHI, 0, 1), vec(-PHI, 0, 1), vec(0, -1, PHI)}
assert all(neg(v) in VSET for v in VERTS)

half = Fraction(1, 2)
R = ((PHI - 1) * half, -PHI * half, Q5(half)), (PHI * half, Q5(half), (PHI - 1) * half), \
    (Q5(-half), (PHI - 1) * half, PHI * half)
Cm = ((Z, Z, Q5(1)), (Q5(1), Z, Z), (Z, Q5(1), Z))          # (x, y, z) -> (z, x, y)
D1 = ((Q5(1), Z, Z), (Z, Q5(-1), Z), (Z, Z, Q5(-1)))
D2 = ((Q5(-1), Z, Z), (Z, Q5(1), Z), (Z, Z, Q5(-1)))
D3 = ((Q5(-1), Z, Z), (Z, Q5(-1), Z), (Z, Z, Q5(1)))
for M in (R, Cm, D1, D2, D3):
    assert matmul(M, transpose(M)) == ID3 and det(M) == Q5(1)
    assert {apply(M, v) for v in VERTS} == VSET
assert apply(R, v0) == v0
assert apply(R, vec(1, PHI, 0)) == vec(-1, PHI, 0)
cycle_R = [vec(1, PHI, 0), vec(-1, PHI, 0), vec(-PHI, 0, 1), vec(0, -1, PHI), vec(PHI, 0, 1)]
for k in range(5):
    assert apply(R, cycle_R[k]) == cycle_R[(k + 1) % 5]
    assert apply(R, neg(cycle_R[k])) == neg(cycle_R[(k + 1) % 5])
assert apply(R, neg(v0)) == neg(v0)
assert apply(R, vec(0, 0, 1)) == vec(half, (PHI - 1) * half, PHI * half)


def mclosure(gens):
    elts = {ID3}
    frontier = [ID3]
    while frontier:
        X = frontier.pop()
        for g in gens:
            Y = matmul(g, X)
            if Y not in elts:
                elts.add(Y)
                frontier.append(Y)
    return elts


Tgrp = mclosure([Cm, D1])
assert len(Tgrp) == 12 and D2 in Tgrp and D3 in Tgrp
assert {apply(M, v0) for M in Tgrp} == VSET            # T is already transitive on the vertices
G = mclosure([Cm, D1, R])
assert len(G) == 60


def morder(M):
    k, X = 1, M
    while X != ID3:
        X, k = matmul(M, X), k + 1
    return k


# every rotation carrying the vertex set to itself lies in G: solve for the matrix sending a face to a face
f0 = [v0, vec(1, PHI, 0), vec(PHI, 0, 1)]
F0mat = transpose(tuple(f0))  # columns are the three vertices


def inverse(A):
    d = det(A)
    cof = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            m = [[A[r][c] for c in range(3) if c != j] for r in range(3) if r != i]
            cof[i][j] = (m[0][0] * m[1][1] - m[0][1] * m[1][0]) * ((-1) ** (i + j))
    return tuple(tuple(cof[j][i] / d for j in range(3)) for i in range(3))


F0inv = inverse(F0mat)
rotations = set()
for face in FACES:
    for img in permutations(face):
        M = matmul(transpose(tuple(img)), F0inv)
        if matmul(M, transpose(M)) == ID3 and det(M) == Q5(1) and {apply(M, v) for v in VERTS} == VSET:
            rotations.add(M)
assert rotations == G
# stabilisers and orbits
assert len([M for M in G if apply(M, v0) == v0]) == 5
face0 = frozenset(f0)
assert len([M for M in G if frozenset(apply(M, v) for v in face0) == face0]) == 3
edge0 = frozenset([v0, vec(0, -1, PHI)])
assert len([M for M in G if frozenset(apply(M, v) for v in edge0) == edge0]) == 2
assert {frozenset(apply(M, v) for v in face0) for M in G} == set(FACES)
assert {frozenset(apply(M, v) for v in edge0) for M in G} == set(EDGES)
# the census by kinds of axis
orders_G = [morder(M) for M in G]
assert sorted((k, orders_G.count(k)) for k in set(orders_G)) == [(1, 1), (2, 15), (3, 20), (5, 24)]


def fixes(M, v):
    return apply(M, v) == v


mids = [scale(Q5(half), add(*tuple(e))) for e in EDGES]
cents = [scale(Q5(Fraction(1, 3)), add(add(*tuple(f)[:2]), tuple(f)[2])) for f in FACES]
for M in G:
    k = morder(M)
    if k == 5:
        assert sum(fixes(M, v) for v in VERTS) == 2
    if k == 3:
        assert sum(fixes(M, c) for c in cents) == 2
    if k == 2:
        assert sum(fixes(M, m) for m in mids) == 2
assert all(neg(m) in mids for m in mids) and all(neg(c) in cents for c in cents)
assert len(mids) == 30 and len(cents) == 20
assert len({dot(c, c) for c in cents}) == 1 and len({dot(m, m) for m in mids}) == 1 and {dot(v, v) for v in VERTS} == {1 + PHI * PHI}


def line(v):
    """A canonical spanning vector of the line through 0 and v: first non-zero coordinate made positive."""
    for t in v:
        if t != Z:
            s = Q5(1) / t
            return tuple(s * u for u in v)


AXES = sorted({line(m) for m in mids}, key=repr)
assert len({line(v) for v in VERTS}) == 6 and len({line(c) for c in cents}) == 10 and len({line(m) for m in mids}) == 15
assert len(AXES) == 15
ez, ex, ey = line(vec(0, 0, 1)), line(vec(1, 0, 0)), line(vec(0, 1, 0))
assert ez in AXES and ex in AXES and ey in AXES
assert [ax for ax in AXES if dot(ax, ez) == Z] in ([ex, ey], [ey, ex])
assert all(m[0] != Z and m[1] != Z and m[2] != Z for m in mids if line(m) not in (ex, ey, ez))
perp = {ax: [b for b in AXES if dot(ax, b) == Z] for ax in AXES}
assert all(len(v) == 2 and dot(v[0], v[1]) == Z for v in perp.values())
FRAMES = {frozenset([ax] + perp[ax]) for ax in AXES}
assert len(FRAMES) == 5
F0 = frozenset([ex, ey, ez])
assert F0 in FRAMES
FR = sorted(FRAMES, key=lambda F: (F != F0, repr(sorted(F, key=repr))))
assert FR[0] == F0


def act_frame(M, F):
    return frozenset(line(apply(M, ax)) for ax in F)


def rho(M):
    return tuple(FR.index(act_frame(M, FR[i])) + 1 for i in range(5))


assert all(act_frame(M, F) in FRAMES for M in G for F in FRAMES)
rho_img = {rho(M) for M in G}
assert len(rho_img) == 60 and rho_img == A5set
for M in G:
    for N in G:
        assert rho(matmul(M, N)) == mul(rho(M), rho(N))
stabF0 = {M for M in G if act_frame(M, F0) == F0}
assert stabF0 == Tgrp and sorted(morder(M) for M in stabF0) == [1] + [2] * 3 + [3] * 8
assert act_frame(R, F0) != F0
diag_dirs = [vec(a_, b_, c_) for a_, b_, c_ in product((1, -1), repeat=3)]
for M in Tgrp:
    if morder(M) == 3:
        assert sum(fixes(M, d) for d in diag_dirs) == 2
assert all(scale(PHI * PHI / 3, d) in cents for d in diag_dirs)
assert scale(Q5(Fraction(1, 3)), add(add(v0, vec(1, PHI, 0)), vec(PHI, 0, 1))) == scale((1 + PHI) / 3, vec(1, 1, 1))
assert dist2(v0, vec(0, 1, -PHI)) == 4 * PHI * PHI and dist2(v0, neg(v0)) == 4 + 4 * PHI * PHI
assert dist2(v0, vec(1, -PHI, 0)) == 4 * PHI + 4 and dist2(v0, vec(PHI, 0, -1)) == 4 * PHI + 4
assert dist2(vec(1, PHI, 0), vec(-PHI, 0, 1)) == 4 * PHI + 4
# Step 2, round 2 (objection 6): 4 phi^2 = 4 phi + 4, so the six non-neighbours of v0 are at squared
# distance 4 phi + 4 (five of them) or 4 + 4 phi^2 (only -v0), neither of which is 4
assert 4 * PHI * PHI == 4 * PHI + 4 and 4 * PHI + 4 != Q5(4) and 4 + 4 * PHI * PHI != Q5(4)
far = [w for w in VERTS if w != v0 and w not in nbrs[v0]]
assert len(far) == 6
assert {w for w in far if dist2(v0, w) == 4 * PHI + 4} == {vec(0, 1, -PHI), vec(1, -PHI, 0), vec(-1, -PHI, 0),
                                                           vec(PHI, 0, -1), vec(-PHI, 0, -1)}
assert [w for w in far if dist2(v0, w) == 4 + 4 * PHI * PHI] == [neg(v0)] and neg(v0) == vec(0, -1, -PHI)
for w in (vec(1, -PHI, 0), vec(-1, -PHI, 0)):
    assert dist2(v0, w) == 1 + (1 + PHI) * (1 + PHI) + PHI * PHI == 2 * PHI * PHI + 2 * PHI + 2
for w in (vec(PHI, 0, -1), vec(-PHI, 0, -1)):
    assert dist2(v0, w) == PHI * PHI + 1 + (1 + PHI) * (1 + PHI) == 2 * PHI * PHI + 2 * PHI + 2
assert len({act_frame(M, F0) for M in mclosure([R])}) == 5
# the kinds of rotation and the permutations they make of the five cubes
for M in G:
    k = morder(M)
    t = type_name(rho(M))
    assert {1: "e", 2: "22", 3: "3", 5: "5"}[k] == t
    assert len(fixed(rho(M))) == {1: 5, 2: 1, 3: 2, 5: 0}[k]
# the five inscribed cubes: for each triple, eight face centres whose directions make equal angles with its three axes
centre_dirs = [line(c) for c in cents]
cubes = []
for F in FR:
    ax = list(F)
    corners = [c for c in cents if all(dot(c, a) != Z for a in ax)
               and dot(c, ax[0]) * dot(c, ax[0]) / dot(ax[0], ax[0]) == dot(c, ax[1]) * dot(c, ax[1]) / dot(ax[1], ax[1])
               == dot(c, ax[2]) * dot(c, ax[2]) / dot(ax[2], ax[2])]
    assert len(corners) == 8
    cubes.append(frozenset(corners))
assert len(set().union(*cubes)) == 20
assert {line(c) for c in cubes[0]} == {line(vec(a, b, c)) for a, b, c in product((1, -1), repeat=3)}
# conjugacy classes of G: rotations by a fifth of a turn form one class with R and R^-1; R^2 lies in the other
def mconj(A, X):
    return matmul(matmul(A, X), transpose(A))


R2, R4 = matmul(R, R), matmul(matmul(R, R), matmul(R, R))
clR = {mconj(A, R) for A in G}
assert len(clR) == 12 and R4 in clR and R2 not in clR
cls_G = {frozenset(mconj(A, X) for A in G) for X in G}
assert sorted(len(c) for c in cls_G) == [1, 12, 12, 15, 20]
# every triple is g(T_1) for any g carrying the z-axis into it (round 1, objection 8)
for F in FRAMES:
    gs_F = [M for M in G if line(apply(M, ez)) in F]
    assert gs_F and all(act_frame(M, F0) == F for M in gs_F)
done("grp.zoo.a5-icosahedron")
done("grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes")
done("grp.zoo.eg-icosahedron-classes-by-angle")

# ---------------------------------------------------------------------------
# Automorphisms of A_5

a, b = P("(1 2 3)"), x5
assert closure([a, b]) == A5set
autos = []
for u in A5:
    if order(u) != 3:
        continue
    for v in A5:
        if order(v) != 5:
            continue
        f = extend_hom([a, b], [u, v], 5)
        if f is not None and len(set(f.values())) == 60:
            autos.append(f)
assert len(autos) == 120
for f in autos:
    assert sum(1 for s in S5 if all(f[g] == conj(s, g) for g in A5)) == 1
assert len({tuple(sorted((g, conj(s, g)) for g in A5)) for s in S5}) == 120
for s in S5:
    for i in range(1, 6):
        assert conj_set(s, stab(i, A5)) == stab(s[i - 1], A5)
# conjugation by an odd permutation is not inner
t12 = P("(1 2)")
assert not any(all(conj(t12, g) == conj(h, g) for g in A5) for h in A5)
done("grp.zoo.a5-automorphisms")
done("grp.zoo.a5-automorphisms.proof-act-on-the-point-stabilisers")

# ---------------------------------------------------------------------------
# Normal subgroups and subgroups of order 20 of S_5

assert sorted(len(H) for H in SUBS_S5 if is_normal(H, S5)) == [1, 60, 120]
assert derived(S5) == A5set and [H for H in SUBS_S5 if len(H) == 60] == [A5set]
twenty = [H for H in SUBS_S5 if len(H) == 20]
fives = [H for H in SUBS_S5 if len(H) == 5]
assert len(twenty) == 6 and len(fives) == 6
assert {normaliser(Q, S5) for Q in fives} == set(twenty)
assert len({conj_set(g, P5) for g in S5}) == 6 and 120 // 6 == 20
assert all({h[0] for h in H} == {1, 2, 3, 4, 5} for H in twenty)
assert normaliser(P5, S5) == closure([x5, P("(1 2 4 3)")])
assert conj(P("(1 2 4 3)"), x5) == x2
assert all(order_stats(H) == {1: 1, 2: 5, 4: 10, 5: 4} for H in twenty)
# i -> 2i modulo 5, points labelled by residues with 5 for 0
assert P("(1 2 4 3)") == tuple(((2 * i - 1) % 5) + 1 for i in range(1, 6))
affine = {tuple(((a_ * i + b_ - 1) % 5) + 1 for i in range(1, 6)) for a_ in range(1, 5) for b_ in range(5)}
assert x5 == tuple((i % 5) + 1 for i in range(1, 6))
assert len(affine) == 20 and affine == normaliser(P5, S5)
done("grp.zoo.s5-normal-subgroups-and-subgroups")
done("grp.zoo.s5-normal-subgroups-and-subgroups.proof-intersect-with-a5")

# ---------------------------------------------------------------------------
# Examples

assert mul(P("(1 2 3)"), P("(3 4 5)")) == x5
assert closure([P("(1 2 3)"), P("(3 4 5)")]) == A5set
for u in types["3"]:
    for v in types["5"]:
        assert closure([u, v]) == A5set
assert len(closure([x5, P("(2 5)(3 4)")])) == 10
assert closure([P("(1 2 3)"), P("(2 3 4)")]) == stab(5, A5)
done("grp.zoo.eg-a5-generated-by-orders-three-and-five")

assert sorted(len(H) for H in SUBS_A5 if is_normal(H, A5)) == [1, 60]
assert derived(S5) == A5set and derived(A5) == A5set
assert not solvable(S5, 5) and not solvable(A5, 5)
done("grp.zoo.eg-s5-series")

# ---------------------------------------------------------------------------
# False statements

assert 60 not in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59) and 60 == 4 * 15
assert sorted({len(H) for H in SUBS_A5} - {1, 60}) == [2, 3, 4, 5, 6, 10, 12]
assert not any(is_normal(H, A5) for H in SUBS_A5 if len(H) not in (1, 60))
done("grp.zoo.false-simple-groups-have-prime-order")
ca, cb = P("(2 3)(4 5)"), P("(1 2)(4 5)")
assert mul(cb, ca) == P("(1 3 2)") or mul(ca, cb) == P("(1 3 2)")
assert mul(ca, cb) == P("(1 3 2)") and comm(ca, cb) == P("(1 2 3)")
assert derived(A5) == A5set
S3 = [tuple(p) for p in permutations(range(1, 4))]
assert derived(S3, 3) == frozenset(p for p in S3 if sign(p) == 1)
assert derived(A4, 4) == V4in4 and derived(S4, 4) == frozenset(A4)
done("grp.zoo.false-derived-subgroup-is-always-proper")
assert x2 not in cx and len(cx) == 12 and order(x2) == 5
done("grp.zoo.false-five-cycles-form-one-class-in-a5")
for H in maximal(SUBS_A5, A5):
    assert solvable(H, 5)
assert all(solvable(H, 5) for H in SUBS_A5 if len(H) < 60) and not solvable(A5, 5)
done("grp.zoo.false-all-proper-subgroups-solvable-means-solvable")
assert conj(t12, x5) == P("(1 3 4 5 2)") and P("(1 3 4 5 2)") not in cx
assert conj_set(t12, cx) == frozenset(conj(g, x2) for g in A5)
c123 = P("(1 2 3)", 4)
cl123 = frozenset(conj(g, c123) for g in A4)
assert len(cl123) == 4 and conj(P("(1 2)", 4), c123) == P("(1 3 2)", 4) and P("(1 3 2)", 4) not in cl123
done("grp.zoo.false-automorphisms-fix-each-class")

# ---------------------------------------------------------------------------
# Exercises

assert centraliser(P("(1 2)(3 4)"), A5) == frozenset(map(P, ["", "(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)"]))
assert centraliser(P("(1 2)(3 4)"), S5) == frozenset(map(P, ["", "(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)",
                                                             "(1 2)", "(3 4)", "(1 3 2 4)", "(1 4 2 3)"]))
done("x.grp.zoo.a5-and-s5.01")

assert len(centraliser(P("(1 2 3)(4 5)"), S5)) == 6 and len(types["32"]) == 20
assert len(centraliser(P("(1 2 3 4)"), S5)) == 4 and len(types["4"]) == 30
assert centraliser(P("(1 2 3)(4 5)"), S5) == frozenset(power(P("(1 2 3)(4 5)"), k) for k in range(6))
sols = {k: sum(1 for g in S5 if power(g, k) == E) for k in (2, 3, 4, 6)}
assert sols == {2: 26, 3: 21, 4: 56, 6: 66}
assert all(sols[k] % __import__("math").gcd(k, 120) == 0 for k in sols)
done("x.grp.zoo.a5-and-s5.02")

assert 6 not in order_stats(A5) and 6 in order_stats(S5) and 4 not in order_stats(A5)
assert all(len(fixed(g)) == 1 for g in A5 if order(g) == 2)
done("x.grp.zoo.a5-and-s5.03")

for y, ans, sigma in (("(1 3 2 5 4)", True, "(2 3)(4 5)"), ("(1 2 3 5 4)", False, "(4 5)"),
                      ("(2 4 1 5 3)", True, "(1 2 4 5 3)"), ("(1 2 4 3 5)", False, "(3 4)")):
    yy = P(y)
    assert conj(P(sigma), x5) == yy and (sign(P(sigma)) == 1) == ans and (yy in cx) == ans
done("x.grp.zoo.a5-and-s5.04")

squares_A5 = {mul(g, g) for g in A5}
assert P("(1 2)(3 4)") not in squares_A5 and squares_A5 == A5set - frozenset(types["22"])
assert {mul(g, g) for g in S5} >= A5set and mul(P("(1 3 2 4)"), P("(1 3 2 4)")) == P("(1 2)(3 4)")
done("x.grp.zoo.a5-and-s5.05")

Htw = closure([P("(1 2 3)"), P("(1 2)(4 5)")])
Hst = closure([P("(1 2 3)"), P("(1 2)")])
assert len(Htw) == 6 and order_stats(Htw) == {1: 1, 2: 3, 3: 2} and order_stats(Hst) == order_stats(Htw)
assert all(not all(h[i - 1] == i for h in Htw) for i in range(1, 6))
assert all(conj_set(g, Hst) != Htw for g in S5)
assert any(type_name(h) == "2" for h in Hst) and not any(type_name(h) == "2" for h in Htw)
done("x.grp.zoo.a5-and-s5.06")

U = frozenset([E]) | frozenset(types["22"]) | frozenset(types["5"])
assert len(U) == 40 and 120 % 40 == 0
assert mul(P("(1 2)(3 4)"), P("(1 2)(3 5)")) == P("(3 5 4)") and P("(3 5 4)") not in U
assert class_sums([10, 15, 20, 20, 30, 24]) & DIVISORS_120 >= {1, 40}
done("x.grp.zoo.a5-and-s5.07")

assert mul(P("(1 2 3)"), P("(3 4 5)")) != mul(P("(3 4 5)"), P("(1 2 3)"))
done("x.grp.zoo.a5-and-s5.08")

assert len(frozenset(g for g in A5 if {g[0], g[1]} == {1, 2})) == 6
assert len(frozenset(g for g in S5 if {g[0], g[1]} == {1, 2})) == 12
done("x.grp.zoo.a5-and-s5.09")

assert closure(types["22"]) == A5set
for a_, b_, c_, d_, e_ in permutations(range(1, 6)):
    assert mul(P(f"({a_} {b_})({c_} {d_})"), P(f"({a_} {b_})({c_} {e_})")) == P(f"({c_} {e_} {d_})")
done("x.grp.zoo.a5-and-s5.10")

assert all(factorial(k) < 60 for k in range(1, 5))
assert not any(len(H) in (60 // 2, 60 // 3, 60 // 4) for H in SUBS_A5)
done("x.grp.zoo.a5-and-s5.11")

orders_S5_subs = {len(H) for H in SUBS_S5}
assert orders_S5_subs == {1, 2, 3, 4, 5, 6, 8, 10, 12, 20, 24, 60, 120}
assert DIVISORS_120 - orders_S5_subs == {15, 30, 40}
done("x.grp.zoo.a5-and-s5.12")

homs_A5_S5 = [f for u in S5 if 3 % order(u) == 0 for v in S5 if 5 % order(v) == 0
              if (f := extend_hom([a, b], [u, v], 5)) is not None]
assert len(homs_A5_S5) == 121
assert sum(1 for f in homs_A5_S5 if len(set(f.values())) == 1) == 1
gs = [P("(1 2)"), x5]
homs_S5_A5 = [f for u in A5 if 2 % order(u) == 0 for v in A5 if 5 % order(v) == 0
              if (f := extend_hom(gs, [u, v], 5)) is not None]
assert len(homs_S5_A5) == 16 and len([u for u in A5 if order(u) == 2]) == 15
done("x.grp.zoo.a5-and-s5.13")

t24 = [H for H in SUBS_S5 if len(H) == 24]
assert set(t24) == {stab(i, S5) for i in range(1, 6)}
for i in range(1, 6):
    assert normaliser(stab(i, A5), S5) == stab(i, S5)
    assert stab(i, S5) & A5set == stab(i, A5)
done("x.grp.zoo.a5-and-s5.14")

for M in G:
    k = morder(M)
    assert type_name(rho(M)) == {1: "e", 2: "22", 3: "3", 5: "5"}[k]
done("x.grp.zoo.a5-and-s5.15")

sylow5 = sorted(fives, key=lambda H: sorted(H))
act = {s: tuple(sylow5.index(conj_set(s, Q)) + 1 for Q in sylow5) for s in S5}
assert all(act[mul(s, t)] == mul(act[s], act[t]) for s in S5 for t in S5)
img = set(act.values())
assert len(img) == 120  # faithful
assert {act[s][0] for s in S5} == set(range(1, 7))  # transitive
assert all(len([i for i in range(6) if p[i] == i + 1]) < 6 for p in img if p != ident(6))
assert not any(all(p[j - 1] == j for p in img) for j in range(1, 7))  # no point of six fixed by all
assert len([s for s in S5 if act[s][0] == 1]) == 20
assert cycle_type(act[P("(1 2)")]) == (2, 2, 2) and sign(act[P("(1 2)")]) == -1
assert {act[s] for s in A5} <= {p for p in permutations(range(1, 7)) if sign(tuple(p)) == 1}
assert cycle_type(act[x5]) == (5, 1)
assert {act[s][0] for s in A5} == set(range(1, 7))
NP = normaliser(P5, S5)
assert all(type_name(h) == "22" for h in NP if order(h) == 2) and sum(1 for h in NP if order(h) == 2) == 5
assert all(type_name(h) != "2" for Q in fives for h in normaliser(Q, S5))
# images of the 3-cycles: two disjoint 3-cycles, even (round 1, objection 14)
assert all(cycle_type(act[s]) == (3, 3) and sign(act[s]) == 1 for s in types["3"])
assert closure(types["3"]) == A5set
# the six subgroups of order 5 of A_5 are those of S_5, and conjugation by s is c_s on them (objection 13)
assert set(fives) == {H for H in SUBS_A5 if len(H) == 5}
assert all(frozenset(conj(s, g) for g in Q) == conj_set(s, Q) for s in S5 for Q in fives)
done("x.grp.zoo.a5-and-s5.16")
