"""Checks of the concrete claims in 01-sets-families-multisets.md.

Run from the cluster directory: python3 checks/sets_families_multisets.py
Needs sympy (pip install sympy). Points are numbered from 0 here where the lesson numbers from 1,
and the lesson's product of permutations is right to left (see `after`).
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, gcd, lcm, prod

import sympy
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.named_groups import DihedralGroup, SymmetricGroup
from sympy.utilities.iterables import partitions


def done(unit):
    print("ok", unit)


def perm(cycles, n):
    return Permutation(cycles, size=n)


def cycle_type(g, n):
    """The multiset of cycle lengths of g in S_n, fixed points counted, as a sorted tuple."""
    return tuple(sorted((len(c) for c in g.full_cyclic_form), reverse=True)) if n else ()


def maps(X, Y):
    """All maps X -> Y, as dicts."""
    X = list(X)
    return [dict(zip(X, vals)) for vals in product(list(Y), repeat=len(X))]


def image(f, A):
    return {f[a] for a in A}


def preimage(f, B):
    return {x for x in f if f[x] in B}


def subsets(X):
    X = list(X)
    return [set(c) for r in range(len(X) + 1) for c in combinations(X, r)]


def compose(g, f):
    """g o f for maps given as dicts: apply f first."""
    return {x: g[f[x]] for x in f}


# --- grp.order.pair-cycle-type-and-composition-factors ------------------------------
t = perm([[0, 1], [2, 3]], 5)
assert cycle_type(t, 5) == (2, 2, 1)
assert cycle_type(perm([[2, 3], [0, 1]], 5), 5) == (2, 2, 1)       # listed in another order
assert cycle_type(perm([[0, 1]], 5), 5) == (2, 1, 1, 1)
assert set(cycle_type(t, 5)) == set(cycle_type(perm([[0, 1]], 5), 5)) == {1, 2}
assert t.order() == 2 and perm([[0, 1]], 5).order() == 2
# C_12 = Z/12: subgroups are <d> for d | 12, of order 12/d; maximal chains with prime index at each step
subgroup_orders = [m for m in range(1, 13) if 12 % m == 0]


def chains(top):
    if top == 1:
        return [[1]]
    return [[top] + c for p in (2, 3, 5, 7, 11) if top % p == 0 for c in chains(top // p)]


all_chains = chains(12)
assert sorted(all_chains) == sorted([[12, 6, 3, 1], [12, 6, 2, 1], [12, 4, 2, 1]])
factor_lists = [[c[i] // c[i + 1] for i in range(len(c) - 1)] for c in all_chains]
assert sorted(map(tuple, factor_lists)) == sorted([(2, 2, 3), (2, 3, 2), (3, 2, 2)])
assert all(Counter(fl) == Counter({2: 2, 3: 1}) for fl in factor_lists)
# C_6 has the same set {2, 3} of factor orders and a different multiset
assert sorted(map(tuple, [[c[i] // c[i + 1] for i in range(len(c) - 1)] for c in chains(6)])) == [(2, 3), (3, 2)]
done("grp.order.pair-cycle-type-and-composition-factors")

# --- grp.order.cartesian-product and grp.order.product-empty-cases (instances) ------
assert list(product()) == [()]                                   # empty index set: one element
assert list(product([1, 2], [], [3])) == []                      # an empty factor
assert len(list(product(range(2), range(3), range(4)))) == 24    # finite case: product of sizes
print("instances checked: grp.order.product-empty-cases")

# families as sets of pairs: the product of a family with every factor X is the set X^I of families
# of elements of X, the empty index set included (both are {empty set})


def families(I, X):
    """All families of elements of X indexed by I, as frozensets of pairs (i, x_i)."""
    I = list(I)
    return {frozenset(zip(I, vals)) for vals in product(list(X), repeat=len(I))}


def product_of_family(Xs):
    """The product of the family {i: X_i}: families indexed by its index set with x_i in X_i."""
    I = list(Xs)
    union = set().union(*Xs.values())
    return {x for x in families(I, union) if all(v in Xs[i] for i, v in x)}


for I in ([], [1], [1, 2], [1, 2, 3]):
    for X in (set(), {0}, {0, 1}):
        assert product_of_family({i: X for i in I}) == families(I, X)
assert families([], {0, 1}) == {frozenset()} == product_of_family({})
print("instances checked: grp.order.cartesian-product")

# --- grp.order.multiset-as-orbit (instances): orbits of S_n on X^n --------------------
for n in range(0, 5):
    for k in range(1, 5):
        tuples = list(product(range(k), repeat=n))
        orbits = {}
        for a in tuples:
            key = frozenset(tuple(a[s[i]] for i in range(n)) for s in permutations(range(n)))
            orbits.setdefault(key, set()).add(a)
        for orb in orbits:
            assert len({tuple(sorted(Counter(a).items())) for a in orb}) == 1      # one multiplicity function
            assert len([a for a in orb if list(a) == sorted(a)]) == 1              # exactly one sorted tuple
        assert len({tuple(sorted(Counter(a).items())) for a in tuples}) == len(orbits)
        assert len(orbits) == comb(n + k - 1, n)
print("instances checked: grp.order.multiset-as-orbit")

# --- grp.order.eg-family-against-set ------------------------------------------------
S3 = list(SymmetricGroup(3).generate())
g = perm([[0, 1]], 3)
fam = (g, g)
assert len(fam) == 2 and len(set(fam)) == 1
assert len(PermutationGroup([g, g]).elements) == len(PermutationGroup([g]).elements) == 2
done("grp.order.eg-family-against-set")

# --- grp.order.eg-cycle-types-of-s4 --------------------------------------------------
S4 = list(SymmetricGroup(4).generate())
types4 = Counter(cycle_type(x, 4) for x in S4)
assert types4 == {(1, 1, 1, 1): 1, (2, 1, 1): 6, (2, 2): 3, (3, 1): 8, (4,): 6}
assert len(types4) == sum(1 for _ in partitions(4)) == 5
# entries add up to n; the size of the multiset is the number of cycles, not n
assert all(sum(ct) == 4 for ct in types4)
assert {ct: len(ct) for ct in types4} == {(1, 1, 1, 1): 4, (2, 1, 1): 3, (2, 2): 2, (3, 1): 2, (4,): 1}
assert all(len(x.full_cyclic_form) == len(cycle_type(x, 4)) for x in S4)
# written in decreasing order: sorted for the reversed order on whole numbers
assert all(list(ct) == sorted(ct, reverse=True) for ct in types4)
done("grp.order.eg-cycle-types-of-s4")

# --- grp.order.eg-element-orders-c4-v4 -----------------------------------------------
orders_c4 = Counter(4 // gcd(x, 4) for x in range(4))
orders_v4 = Counter(1 if (a, b) == (0, 0) else 2 for a in range(2) for b in range(2))
assert orders_c4 == {1: 1, 2: 1, 4: 2}
assert orders_v4 == {1: 1, 2: 3}
assert sum(orders_c4.values()) == sum(orders_v4.values()) == 4
done("grp.order.eg-element-orders-c4-v4")

# --- grp.order.eg-images-under-squaring-and-sign -------------------------------------
sq = {x: x * x % 12 for x in range(12)}
assert [sq[x] for x in range(12)] == [0, 1, 4, 9, 4, 1, 0, 1, 4, 9, 4, 1]
assert image(sq, range(12)) == {0, 1, 4, 9}
assert preimage(sq, {0}) == {0, 6} and preimage(sq, {1}) == {1, 5, 7, 11}
assert preimage(sq, {4}) == {2, 4, 8, 10} and preimage(sq, {9}) == {3, 9}
assert preimage(sq, {1}) == {x for x in range(12) if gcd(x, 12) == 1}
A, B = {1, 2}, {4, 5}
assert image(sq, A & B) == set() and image(sq, A) == image(sq, B) == {1, 4}
sign = {x: x.signature() for x in S3}
assert preimage(sign, {1}) == set(PermutationGroup([perm([[0, 1, 2]], 3)]).generate())
assert len(preimage(sign, {-1})) == 3 and all(x.order() == 2 for x in preimage(sign, {-1}))
assert image(sign, {perm([[0, 1]], 3), perm([[0, 1, 2]], 3)}) == {1, -1}
done("grp.order.eg-images-under-squaring-and-sign")

# --- grp.order.eg-preimage-of-image-for-sign -----------------------------------------
A3 = set(PermutationGroup([perm([[0, 1, 2]], 3)]).generate())
H = {perm([], 3), perm([[0, 1]], 3)}
assert preimage(sign, image(sign, H)) == set(S3)
assert {h * k for h in H for k in A3} == set(S3)                 # H ker(sign) is all of S_3
assert preimage(sign, image(sign, A3)) == A3
done("grp.order.eg-preimage-of-image-for-sign")

# --- grp.order.eg-left-translation ---------------------------------------------------
for a in S3:
    left = {x: a * x for x in S3}
    back = {x: (~a) * x for x in S3}
    assert set(left.values()) == set(S3)
    assert compose(back, left) == {x: x for x in S3} and compose(left, back) == {x: x for x in S3}
    is_hom = all(left[x * y] == left[x] * left[y] for x in S3 for y in S3)
    assert is_hom == (a == perm([], 3))
done("grp.order.eg-left-translation")

# --- grp.order.eg-conjugacy-on-s3-not-a-map ------------------------------------------
t12 = perm([[0, 1]], 3)
related = {x * t12 * ~x for x in S3}
assert related == {perm([[0, 1]], 3), perm([[0, 2]], 3), perm([[1, 2]], 3)}
assert all(x * x * ~x == x for x in S3)                          # every element is related to itself: total
done("grp.order.eg-conjugacy-on-s3-not-a-map")


# --- grp.order.eg-relation-monoid ---------------------------------------------------
def rel_compose(S, R):
    """S o R: first R, then S."""
    return frozenset((x, z) for (x, y) in R for (y2, z) in S if y == y2)


def all_relations(n):
    pairs = [(x, y) for x in range(n) for y in range(n)]
    return [frozenset(p for i, p in enumerate(pairs) if mask >> i & 1) for mask in range(2 ** len(pairs))]


for n in (2, 3):
    rels = all_relations(n)
    assert len(rels) == 2 ** (n * n)
    diag = frozenset((x, x) for x in range(n))
    assert all(rel_compose(R, diag) == R == rel_compose(diag, R) for R in rels)
    units = [R for R in rels if any(rel_compose(S, R) == diag == rel_compose(R, S) for S in rels)]
    graphs = {frozenset(enumerate(p)) for p in permutations(range(n))}
    assert set(units) == graphs and len(units) == {2: 2, 3: 6}[n]
rels2 = all_relations(2)
assert all(rel_compose(T, rel_compose(S, R)) == rel_compose(rel_compose(T, S), R)
           for R in rels2 for S in rels2 for T in rels2)
done("grp.order.eg-relation-monoid")

# --- grp.order.false-image-of-intersection -------------------------------------------
const = {1: 0, 2: 0}
assert image(const, {1} & {2}) == set() and image(const, {1}) & image(const, {2}) == {0}


def law_holds(f, X):
    return all(image(f, A & B) == image(f, A) & image(f, B) for A in subsets(X) for B in subsets(X))


# minimality, on instances: domains of at most one point (any codomain up to 4 points) satisfy the law,
# and a domain of two points has no map to an empty codomain
for nx in (0, 1):
    for ny in range(0, 5):
        assert all(law_holds(f, range(nx)) for f in maps(range(nx), range(ny)))
assert maps(range(2), range(0)) == []
# the law holds exactly for injective maps (statement 3), on all maps between sets of at most 3 points
for nx in range(4):
    for ny in range(4):
        assert all(law_holds(f, range(nx)) == (len(set(f.values())) == nx) for f in maps(range(nx), range(ny)))
done("grp.order.false-image-of-intersection")

# --- grp.order.false-injective-self-map-is-onto --------------------------------------
# n -> 2n on Z (tested on a window): injective, and odd numbers are not hit
window = range(-50, 51)
assert len({2 * x for x in window}) == len(window) and all((2 * x) % 2 == 0 for x in window)
# the Prufer p-group, modelled as fractions a / p^k in [0, 1) under addition mod 1
for p in (2, 3, 5):
    for k in range(1, 4):
        level = {Fraction(a, p ** k) for a in range(p ** k)}
        lower = {Fraction(a, p ** (k - 1)) for a in range(p ** (k - 1))}
        times_p = {x: (p * x) % 1 for x in level}
        assert set(times_p.values()) == lower                        # onto the level below
        assert {x for x in level if times_p[x] == 0} == {Fraction(a, p) for a in range(p)}
        assert all((p * x) % 1 in level for x in {Fraction(a, p ** (k + 1)) for a in range(p ** (k + 1))})
# finite shadows only: surjectivity onto the whole Prufer group and "1 is not a value on all of Z" are not checked
print("instances checked: grp.order.false-injective-self-map-is-onto")


# --- grp.order.false-left-inverse-unique ---------------------------------------------
def left_inverses(f, Y):
    return [g for g in maps(Y, list(f)) if all(g[f[x]] == x for x in f)]


def right_inverses(f, Y):
    return [h for h in maps(Y, list(f)) if all(f[h[y]] == y for y in Y)]


incl = {1: 1, 2: 2}
li = left_inverses(incl, [1, 2, 3])
assert len(li) == 2 and sorted(g[3] for g in li) == [1, 2]
assert len(left_inverses({1: 1}, [1, 2, 3])) == 1                 # one-point domain
assert len(left_inverses({1: 1, 2: 2}, [1, 2])) == 1              # bijection
# minimality, on instances: an injective map with domain of at most 1 point, or codomain of at most
# 2 points, has at most one left inverse (domains up to 3 points, codomains up to 4)
for m in range(4):
    for n in range(5):
        for f in maps(range(m), range(n)):
            if len(set(f.values())) == m and (m <= 1 or n <= 2):
                assert len(left_inverses(f, range(n))) <= 1
done("grp.order.false-left-inverse-unique")

# --- grp.order.false-set-of-cycle-lengths --------------------------------------------
a, b = perm([[0, 1]], 5), perm([[0, 1], [2, 3]], 5)
assert set(cycle_type(a, 5)) == set(cycle_type(b, 5)) == {1, 2}
assert cycle_type(a, 5) != cycle_type(b, 5)
S5 = list(SymmetricGroup(5).generate())
assert all(x * a * ~x != b for x in S5)                            # not conjugate
assert a.signature() == -1 and b.signature() == 1                  # odd against even
for n in range(1, 5):
    supports = [frozenset(pt) for pt in (tuple(k for k, v in q.items()) for q in partitions(n))]
    assert len(supports) == len(set(supports))
supports5 = [frozenset(q.keys()) for q in partitions(5)]
assert len(supports5) != len(set(supports5))
done("grp.order.false-set-of-cycle-lengths")

# --- grp.order.false-union-of-products -----------------------------------------------
lhs = set(product({1}, {1})) | set(product({2}, {2}))
rhs = set(product({1, 2}, {1, 2}))
assert len(lhs) == 2 and len(rhs) == 4
Hc = [0, 1]
union = {(h, 0) for h in Hc} | {(0, k) for k in Hc}
assert len(union) == 3 and len(set(product(Hc, Hc))) == 4
assert (1, 1) not in union                                       # (1,0)(0,1) = (1,1) is missing: not closed
done("grp.order.false-union-of-products")

# --- grp.order.false-composite-bijective ---------------------------------------------
f_in = {1: 1}
g_const = {1: 1, 2: 1}
assert compose(g_const, f_in) == {1: 1}
assert set(f_in.values()) != {1, 2} and len(set(g_const.values())) < len(g_const)
done("grp.order.false-composite-bijective")

# --- x.grp.order.sets-families-multisets.01 ------------------------------------------
tr = {x: 3 * x % 12 for x in range(12)}
assert image(tr, range(12)) == {0, 3, 6, 9}
assert preimage(tr, {0}) == {0, 4, 8}
assert preimage(tr, {3}) == {1, 5, 9}
assert preimage(tr, {1}) == set()
assert image(tr, {0, 2, 4, 6, 8, 10}) == {0, 6}
assert preimage(tr, {0, 6}) == {0, 2, 4, 6, 8, 10}
assert image(sign, A3) == {1}
assert preimage(sign, {-1}) == {perm([[0, 1]], 3), perm([[0, 2]], 3), perm([[1, 2]], 3)}
assert image(sign, H) == {1, -1}
done("x.grp.order.sets-families-multisets.01")

# --- x.grp.order.sets-families-multisets.02 ------------------------------------------
assert preimage(sq, image(sq, {2})) == {2, 4, 8, 10}
Bq = {0, 1, 2, 3}
assert preimage(sq, Bq) == {0, 1, 5, 6, 7, 11}
assert image(sq, preimage(sq, Bq)) == {0, 1} == Bq & image(sq, range(12))
assert image(sq, {1, 2, 3}) == {1, 4, 9}
assert preimage(sq, image(sq, {1, 2, 3})) == set(range(12)) - {0, 6}
done("x.grp.order.sets-families-multisets.02")

# --- x.grp.order.sets-families-multisets.06 ------------------------------------------
X3, Y4 = range(3), range(4)
all_maps = maps(X3, Y4)
assert len(all_maps) == 64
assert len([f for f in all_maps if len(set(f.values())) == 3]) == 24
assert len([f for f in maps(Y4, X3) if set(f.values()) == set(X3)]) == 36
assert len(maps(Y4, X3)) == 81
for n in range(1, 5):
    rels = all_relations(n) if n <= 3 else None
    if rels is None:
        continue
    refl = [R for R in rels if all((x, x) in R for x in range(n))]
    symm = [R for R in rels if all((y, x) in R for (x, y) in R)]
    both = [R for R in refl if R in set(symm)]
    anti = [R for R in rels if all(not ((y, x) in R and x != y) for (x, y) in R)]
    assert len(rels) == 2 ** (n * n)
    assert len(refl) == 2 ** (n * n - n)
    assert len(symm) == 2 ** (n * (n + 1) // 2)
    assert len(both) == 2 ** (n * (n - 1) // 2)
    assert len(anti) == 2 ** n * 3 ** (n * (n - 1) // 2)
assert (2 ** 9, 2 ** 6, 2 ** 6, 2 ** 3, 2 ** 3 * 3 ** 3) == (512, 64, 64, 8, 216)
done("x.grp.order.sets-families-multisets.06")

# --- x.grp.order.sets-families-multisets.07 ------------------------------------------
ms3 = sorted({tuple(sorted(c)) for c in product("ab", repeat=3)})
assert ms3 == [("a", "a", "a"), ("a", "a", "b"), ("a", "b", "b"), ("b", "b", "b")]
assert len({tuple(sorted(c)) for c in product(range(3), repeat=4)}) == 15 == comb(6, 4)
types5 = Counter(cycle_type(x, 5) for x in S5)
assert types5 == {(1, 1, 1, 1, 1): 1, (2, 1, 1, 1): 10, (2, 2, 1): 15, (3, 1, 1): 20, (3, 2): 20,
                  (4, 1): 30, (5,): 24}
assert sum(types5.values()) == 120
done("x.grp.order.sets-families-multisets.07")

# --- x.grp.order.sets-families-multisets.08 ------------------------------------------
f8 = {1: "a", 2: "b"}
assert len(left_inverses(f8, "abc")) == 2 and len(right_inverses(f8, "abc")) == 0
g8 = {1: "a", 2: "a", 3: "a", 4: "b"}
assert len(right_inverses(g8, "ab")) == 3 and len(left_inverses(g8, "ab")) == 0
for m in range(1, 4):
    for n in range(m, 5):
        f = {i: i for i in range(m)}
        assert len(left_inverses(f, range(n))) == m ** (n - m)
for f in maps(range(4), range(2)):
    if set(f.values()) == {0, 1}:
        assert len(right_inverses(f, range(2))) == prod(len(preimage(f, {y})) for y in range(2))
done("x.grp.order.sets-families-multisets.08")

# --- x.grp.order.sets-families-multisets.10 (the witnesses; instances) ---------------
assert compose(g_const, f_in) == {1: 1}
# for finite sets, a witness to (b) needs |Y| > |X| and one to (d) needs |Y| > |Z| (all sets of at most 3 points)
for nx in range(4):
    for ny in range(4):
        for nz in range(4):
            for f in maps(range(nx), range(ny)):
                for gg in maps(range(ny), range(nz)):
                    gf = compose(gg, f)
                    if len(set(gf.values())) == nx and len(set(gg.values())) < ny:
                        assert ny > nx
                    if set(gf.values()) == set(range(nz)) and set(f.values()) != set(range(ny)):
                        assert ny > nz
# the shift on N, on a window: g(f(n)) = n, 0 is not a value of f, g(0) = g(1)
shift = lambda n: n + 1
back = lambda n: 0 if n == 0 else n - 1
assert all(back(shift(n)) == n for n in range(1000)) and 0 not in {shift(n) for n in range(1000)}
assert back(0) == back(1) == 0
print("instances checked: x.grp.order.sets-families-multisets.10")

# --- x.grp.order.sets-families-multisets.12 ------------------------------------------
first = None
for n in range(1, 8):
    sups = [frozenset(q.keys()) for q in partitions(n)]
    if len(sups) != len(set(sups)):
        first = n
        break
assert first == 5
assert all(x * a * ~x != b for x in S5)
# in S_5 the only two cycle types with the same set of parts are 2+1+1+1 and 2+2+1
shared = Counter(frozenset(q.keys()) for q in partitions(5))
assert [s for s, c in shared.items() if c > 1] == [frozenset({1, 2})]
assert sorted(tuple(sorted(q.items())) for q in partitions(5) if set(q) == {1, 2}) == [((1, 1), (2, 2)), ((1, 3), (2, 1))]
# every element of type 2+1+1+1 is conjugate to (1 2), and none of type 2+2+1 is
cls_a = {x * a * ~x for x in S5}
assert cls_a == {x for x in S5 if cycle_type(x, 5) == (2, 1, 1, 1)}
assert all(cycle_type(x, 5) != (2, 2, 1) for x in cls_a)
done("x.grp.order.sets-families-multisets.12")

# --- x.grp.order.sets-families-multisets.14 (instances) ------------------------------
# for every map f between sets of at most 3 points with a left inverse g and a right inverse h:
# f o g = id_Y (the conclusion of line D) and f has exactly one left inverse (the conclusion of line G)
for nx in range(4):
    for ny in range(4):
        for f in maps(range(nx), range(ny)):
            lis, ris = left_inverses(f, range(ny)), right_inverses(f, range(ny))
            if lis and ris:
                assert len(lis) == 1 and all(compose(f, gg) == {y: y for y in range(ny)} for gg in lis)
                assert all(gg == h for gg in lis for h in ris)
            # uniqueness in line G needs only surjectivity: a surjective map has at most one left inverse
            if set(f.values()) == set(range(ny)):
                assert len(lis) <= 1
print("instances checked: x.grp.order.sets-families-multisets.14")

# --- x.grp.order.sets-families-multisets.15 ------------------------------------------
rels3 = all_relations(3)
props = {
    "reflexive": lambda R: all((x, x) in R for x in range(3)),
    "symmetric": lambda R: all((y, x) in R for (x, y) in R),
    "antisymmetric": lambda R: all(x == y or (y, x) not in R for (x, y) in R),
    "transitive": lambda R: all((x, z) in R for (x, y) in R for (y2, z) in R if y == y2),
}
conv = lambda R: frozenset((y, x) for (x, y) in R)
for name, P in props.items():
    good = [R for R in rels3 if P(R)]
    assert all(P(conv(R)) for R in good)
    goodset = good
    # intersections: pass for all four (checked on all pairs of such relations on a 3-set)
    assert all(P(R & S) for R in goodset for S in goodset)
# unions: reflexive and symmetric pass
for name in ("reflexive", "symmetric"):
    good = [R for R in rels3 if props[name](R)]
    assert all(props[name](R | S) for R in good for S in good)
# composites: reflexive passes
good = [R for R in rels3 if props["reflexive"](R)]
assert all(props["reflexive"](rel_compose(S, R)) for R in good for S in good)
# the witnesses for the failures, on {1, ..., 5} written 0-based where needed
R, S = frozenset({(1, 2)}), frozenset({(2, 1)})
assert props["antisymmetric"](R) and props["antisymmetric"](S) and not props["antisymmetric"](R | S)
R, S = frozenset({(1, 2)}), frozenset({(2, 3)})
assert props["transitive"](R) and props["transitive"](S)
assert not all((x, z) in (R | S) for (x, y) in (R | S) for (y2, z) in (R | S) if y == y2)
R, S = frozenset({(1, 2), (2, 1)}), frozenset({(2, 3), (3, 2)})
assert R == conv(R) and S == conv(S) and rel_compose(S, R) == frozenset({(1, 3)})
R, S = frozenset({(1, 3), (2, 4)}), frozenset({(3, 2), (4, 1)})
assert all(not (x != y and (y, x) in T) for T in (R, S) for (x, y) in T)
assert rel_compose(S, R) == frozenset({(1, 2), (2, 1)})
R, S = frozenset({(1, 2), (3, 4)}), frozenset({(2, 3), (4, 5)})
RS = rel_compose(S, R)
assert RS == frozenset({(1, 3), (3, 5)}) and (1, 5) not in RS
trans = lambda T: all((x, z) in T for (x, y) in T for (y2, z) in T if y == y2)
assert trans(R) and trans(S) and not trans(RS)
# Where else: the composite of 'x^-1 y in H' and 'x^-1 y in K' is 'x^-1 y in HK' (S_3, H = <(1 2)>, K = <(1 3)>)
Hx = {perm([], 3), perm([[0, 1]], 3)}
Kx = {perm([], 3), perm([[0, 2]], 3)}
EH = frozenset((x, y) for x in S3 for y in S3 if (~x) * y in Hx)
EK = frozenset((x, y) for x in S3 for y in S3 if (~x) * y in Kx)
HKx = {h * k for h in Hx for k in Kx}
assert rel_compose(EK, EH) == frozenset((x, y) for x in S3 for y in S3 if (~x) * y in HKx)
assert not trans(rel_compose(EK, EH))                              # HK has 4 elements: not a subgroup
# (a): the second equation fails for R = {(1,2)}, Q = {(2,3)}
R, S = frozenset({(1, 2)}), frozenset({(2, 3)})
assert rel_compose(S, R) == frozenset({(1, 3)}) and conv(rel_compose(S, R)) == frozenset({(3, 1)})
assert conv(R) == frozenset({(2, 1)}) and conv(S) == frozenset({(3, 2)})
assert rel_compose(conv(S), conv(R)) == frozenset()               # Q^-1 o R^-1: R^-1 first, then Q^-1
# (S o R)^-1 = R^-1 o S^-1 on all pairs of relations on a 2-set
assert all(conv(rel_compose(S, R)) == rel_compose(conv(R), conv(S)) for R in rels2 for S in rels2)
done("x.grp.order.sets-families-multisets.15")

# --- x.grp.order.sets-families-multisets.16 (instances) ------------------------------
for X in (range(2),):
    for Y in (range(2), range(3)):
        pairs = [(x, y) for x in X for y in Y]
        for mask in range(2 ** len(pairs)):
            Rr = frozenset(p for i, p in enumerate(pairs) if mask >> i & 1)
            is_map = all(len([y for (x2, y) in Rr if x2 == x]) == 1 for x in X)
            dX = frozenset((x, x) for x in X)
            dY = frozenset((y, y) for y in Y)
            crit = dX <= rel_compose(conv(Rr), Rr) and rel_compose(Rr, conv(Rr)) <= dY
            assert is_map == crit
print("instances checked: x.grp.order.sets-families-multisets.16")

# --- x.grp.order.sets-families-multisets.17 (instances) ------------------------------
for n in range(0, 5):
    P = [frozenset(s) for s in subsets(range(n))]
    assert len(P) == 2 ** n
    assert all(A ^ A == frozenset() and A ^ frozenset() == A for A in P)
    assert all((A ^ B) ^ C == A ^ (B ^ C) for A in P for B in P for C in P) if n <= 3 else True
print("instances checked: x.grp.order.sets-families-multisets.17")

# --- x.grp.order.sets-families-multisets.18 ------------------------------------------
Hs = {perm([], 3), perm([[0, 1]], 3)}
Ks = {perm([], 3), perm([[0, 2]], 3)}
assert len(Hs | Ks) == 3 and len({h * k for h in Hs for k in Ks}) == 4
# (a): both sides of each formula as linear forms in the sizes of the Venn regions, which can be any
# whole numbers; equality of the forms proves the formula for all finite sets
r = sympy.symbols("r1:8")                                          # regions: A only, B only, C only, AB, AC, BC, ABC
size = lambda regs: sum(r[i] for i in regs)
sA, sB, sC = size([0, 3, 4, 6]), size([1, 3, 5, 6]), size([2, 4, 5, 6])
sAB, sAC, sBC, sABC = size([3, 6]), size([4, 6]), size([5, 6]), size([6])
assert sympy.expand(size(range(7)) - (sA + sB + sC - sAB - sAC - sBC + sABC)) == 0
q = sympy.symbols("q1:4")                                          # two sets: A only, B only, both
assert sympy.expand((q[0] + q[1] + q[2]) - ((q[0] + q[2]) + (q[1] + q[2]) - q[2])) == 0
V4 = [(0, 0), (1, 0), (0, 1), (1, 1)]
subs = [{(0, 0), (1, 0)}, {(0, 0), (0, 1)}, {(0, 0), (1, 1)}]
assert len(subs[0] | subs[1] | subs[2]) == 4 == 2 + 2 + 2 - 1 - 1 - 1 + 1
H4 = {x for x in S4 if x(3) == 3}
K4 = set(PermutationGroup([perm([[0, 1, 2, 3]], 4)]).generate())
assert len(H4) == 6 and len(K4) == 4 and H4 & K4 == {perm([], 4)}
assert len(H4 | K4) == 9 and len({h * k for h in H4 for k in K4}) == 24
done("x.grp.order.sets-families-multisets.18")

# --- x.grp.order.sets-families-multisets.19 ------------------------------------------
def factorise(n):
    out, p = Counter(), 2
    while n > 1:
        while n % p == 0:
            out[p] += 1
            n //= p
        p += 1
    return out


f360, f84 = factorise(360), factorise(84)
assert f360 == {2: 3, 3: 2, 5: 1} and f84 == {2: 2, 3: 1, 7: 1}
mn = Counter({p: min(f360[p], f84[p]) for p in set(f360) | set(f84)})
mx = Counter({p: max(f360[p], f84[p]) for p in set(f360) | set(f84)})
assert prod(p ** e for p, e in mn.items()) == gcd(360, 84) == 12
assert prod(p ** e for p, e in mx.items()) == lcm(360, 84) == 2520
assert f360 + f84 == factorise(360 * 84) and 360 * 84 == 12 * 2520 == 30240
assert sorted(factorise(360).elements()) == [2, 2, 2, 3, 3, 5]
done("x.grp.order.sets-families-multisets.19")


# --- x.grp.order.sets-families-multisets.20 ------------------------------------------
def order_multiset(elts, mul, e):
    out = Counter()
    for x in elts:
        k, y = 1, x
        while y != e:
            y, k = mul(y, x), k + 1
        out[k] += 1
    return out


def cyclic_product(*ns):
    elts = list(product(*(range(n) for n in ns)))
    mul = lambda x, y: tuple((a + b) % n for a, b, n in zip(x, y, ns))
    return elts, mul, tuple(0 for _ in ns)


# quaternions as (sign, unit) with unit in 1, i, j, k
QT = {("1", u): (1, u) for u in "1ijk"}
QT.update({(u, "1"): (1, u) for u in "ijk"})
QT.update({("i", "i"): (-1, "1"), ("j", "j"): (-1, "1"), ("k", "k"): (-1, "1"),
           ("i", "j"): (1, "k"), ("j", "k"): (1, "i"), ("k", "i"): (1, "j"),
           ("j", "i"): (-1, "k"), ("k", "j"): (-1, "i"), ("i", "k"): (-1, "j")})
Q8 = [(s, u) for s in (1, -1) for u in "1ijk"]


def qmul(x, y):
    s, u = QT[(x[1], y[1])]
    return (x[0] * y[0] * s, u)


D4g = list(DihedralGroup(4).generate())
orders8 = {
    "C8": order_multiset(*cyclic_product(8)),
    "C4xC2": order_multiset(*cyclic_product(4, 2)),
    "C2^3": order_multiset(*cyclic_product(2, 2, 2)),
    "D4": Counter(x.order() for x in D4g),
    "Q8": order_multiset(Q8, qmul, (1, "1")),
}
assert orders8 == {"C8": {1: 1, 2: 1, 4: 2, 8: 4}, "C4xC2": {1: 1, 2: 3, 4: 4}, "C2^3": {1: 1, 2: 7},
                   "D4": {1: 1, 2: 5, 4: 2}, "Q8": {1: 1, 2: 1, 4: 6}}
assert len({tuple(sorted(c.items())) for c in orders8.values()}) == 5
c4c4 = order_multiset(*cyclic_product(4, 4))
C2Q8 = [(a, q) for a in range(2) for q in Q8]
c2q8 = order_multiset(C2Q8, lambda x, y: ((x[0] + y[0]) % 2, qmul(x[1], y[1])), (0, (1, "1")))
assert c4c4 == c2q8 == {1: 1, 2: 3, 4: 12}
# d(d): C8 x C2 and the modular group <a, b : a^8 = b^2 = e, b a b^-1 = a^5> share omega
c8c2 = order_multiset(*cyclic_product(8, 2))
M16 = [(i, j) for i in range(8) for j in range(2)]                # a^i b^j, with b a^i b^-1 = a^(5i)
m16mul = lambda x, y: ((x[0] + (5 ** x[1]) * y[0]) % 8, (x[1] + y[1]) % 2)
assert all(m16mul(m16mul(x, y), z) == m16mul(x, m16mul(y, z)) for x in M16 for y in M16 for z in M16)
m16 = order_multiset(M16, m16mul, (0, 0))
assert c8c2 == m16 == {1: 1, 2: 3, 4: 4, 8: 8}
assert m16mul((1, 0), (0, 1)) != m16mul((0, 1), (1, 0))           # the modular group is not abelian
# the centre of C2 x Q8 has order 4
cq_mul = lambda x, y: ((x[0] + y[0]) % 2, qmul(x[1], y[1]))
assert len([z for z in C2Q8 if all(cq_mul(z, w) == cq_mul(w, z) for w in C2Q8)]) == 4
# C2 x Q8 is not abelian, C4 x C4 is
assert qmul((1, "i"), (1, "j")) != qmul((1, "j"), (1, "i"))
done("x.grp.order.sets-families-multisets.20")
