"""Checks of the concrete claims in 02-equivalence-and-partition.md.

Run from the cluster directory: python3 checks/equivalence_and_partition.py
Plain Python, no packages needed. Permutations of {1, ..., n} are tuples p with p[i - 1] the
image of i, and they compose right to left as in the lesson: (s t)(i) = s(t(i)).
"""
from itertools import combinations, permutations, product
from math import factorial, gcd


def done(unit):
    print("ok", unit)


# --- small groups -------------------------------------------------------------------

class Group:
    def __init__(self, elements, mul, e):
        self.elements = list(elements)
        self.mul = mul
        self.e = e
        self.inv = {x: next(y for y in self.elements if mul(x, y) == e) for x in self.elements}

    def order_of(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(y, x), k + 1
        return k

    def cyclic(self, x):
        out, y = {self.e}, x
        while y != self.e:
            out.add(y)
            y = self.mul(y, x)
        return frozenset(out)

    def subgroups(self):
        """All subgroups, as frozensets: closures of all subsets of size at most 2 (enough for these groups),
        then closed under joins."""
        subs = {frozenset([self.e])}
        for x in self.elements:
            subs.add(self.generated([x]))
        changed = True
        while changed:
            changed = False
            for a in list(subs):
                for b in list(subs):
                    j = self.generated(a | b)
                    if j not in subs:
                        subs.add(j)
                        changed = True
        return subs

    def generated(self, gens):
        out = {self.e} | set(gens)
        while True:
            new = {self.mul(a, b) for a in out for b in out} - out
            if not new:
                return frozenset(out)
            out |= new

    def is_subgroup(self, h):
        return self.e in h and all(self.mul(a, b) in h for a in h for b in h) and all(self.inv[a] in h for a in h)


def compose(s, t):
    return tuple(s[t[i] - 1] for i in range(len(t)))


def cyc(n, *cycles):
    """The permutation of {1, ..., n} with the given cycles."""
    p = list(range(1, n + 1))
    for c in cycles:
        for a, b in zip(c, c[1:] + c[:1]):
            p[a - 1] = b
    return tuple(p)


def sym(n):
    return Group(permutations(range(1, n + 1)), compose, tuple(range(1, n + 1)))


def cyclic_group(n):
    return Group(range(n), lambda a, b: (a + b) % n, 0)


def product_group(m, n):
    return Group(product(range(m), range(n)), lambda a, b: ((a[0] + b[0]) % m, (a[1] + b[1]) % n), (0, 0))


def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3, a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1, a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)


ONE, I, J, K = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
neg = lambda q: tuple(-c for c in q)
Q8 = Group([ONE, neg(ONE), I, neg(I), J, neg(J), K, neg(K)], qmul, ONE)

S3 = sym(3)
e3 = S3.e
t12, t13, t23 = cyc(3, [1, 2]), cyc(3, [1, 3]), cyc(3, [2, 3])
c123, c132 = cyc(3, [1, 2, 3]), cyc(3, [1, 3, 2])
r, s = cyc(4, [1, 2, 3, 4]), cyc(4, [2, 4])
D4 = Group(sym(4).generated([r, s]), compose, tuple(range(1, 5)))
assert len(D4.elements) == 8 and len(Q8.elements) == 8
assert all(qmul(x, y) in Q8.elements for x in Q8.elements for y in Q8.elements)


def classes_of(xs, rel):
    """Classes of an equivalence relation given as a predicate, after asserting the three axioms."""
    xs = list(xs)
    assert all(rel(x, x) for x in xs)
    assert all(rel(y, x) for x in xs for y in xs if rel(x, y))
    assert all(rel(x, z) for x in xs for y in xs for z in xs if rel(x, y) and rel(y, z))
    return {frozenset(y for y in xs if rel(x, y)) for x in xs}


def conj_classes(G):
    return classes_of(G.elements, lambda x, y: any(G.mul(G.mul(g, x), G.inv[g]) == y for g in G.elements))


def is_reflexive(X, R):
    return all((x, x) in R for x in X)


def is_symmetric(X, R):
    return all((y, x) in R for (x, y) in R)


def is_transitive(X, R):
    return all((x, w) in R for (x, y) in R for (z, w) in R if y == z)


def props(X, R):
    return (is_reflexive(X, R), is_symmetric(X, R), is_transitive(X, R))


def from_blocks(blocks):
    return {(x, y) for b in blocks for x in b for y in b}


def set_partitions(xs):
    xs = list(xs)
    if not xs:
        yield []
        return
    first, rest = xs[0], xs[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]


def left_coset(G, x, H):
    return frozenset(G.mul(x, h) for h in H)


def right_coset(G, x, H):
    return frozenset(G.mul(h, x) for h in H)


# --- grp.order.pair-residues-and-conjugacy -----------------------------------------
window = range(-30, 31)
mod3 = classes_of(window, lambda x, y: (x - y) % 3 == 0)
assert len(mod3) == 3
assert all(len({x % 3 for x in c}) == 1 for c in mod3)          # each class is one fibre of n -> n mod 3
assert {0, 3, -3} <= next(c for c in mod3 if 0 in c)
S3_classes = conj_classes(S3)
assert S3_classes == {frozenset([e3]), frozenset([t12, t13, t23]), frozenset([c123, c132])}
conj3 = lambda g, x: compose(compose(g, x), S3.inv[g])
assert all(conj3(g, e3) == e3 for g in S3.elements)
# the conjugates of (1 2) and of (1 2 3), g by g, as listed in the pair
assert {g for g in S3.elements if conj3(g, t12) == t12} == {e3, t12}
assert {g for g in S3.elements if conj3(g, t12) == t23} == {t13, c123}
assert {g for g in S3.elements if conj3(g, t12) == t13} == {t23, c132}
assert {g for g in S3.elements if conj3(g, c123) == c123} == {e3, c123, c132}
assert {g for g in S3.elements if conj3(g, c123) == c132} == {t12, t13, t23}
assert conj3(t12, c123) == c132
# the same two sets for (1 3), (2 3) and (1 3 2)
assert {conj3(g, t13) for g in S3.elements} == {conj3(g, t23) for g in S3.elements} == {t12, t13, t23}
assert {conj3(g, c132) for g in S3.elements} == {c123, c132}
# the relabelling rule, observed: g x g^-1 is x with g applied to the entries of its cycle
for g in S3.elements:
    for c in ([1, 2], [1, 3], [2, 3], [1, 2, 3], [1, 3, 2]):
        assert conj3(g, cyc(3, c)) == cyc(3, [g[i - 1] for i in c])


def cycle_type(p):
    seen, out = set(), []
    for i in range(1, len(p) + 1):
        if i not in seen:
            k, j = 0, i
            while j not in seen:
                seen.add(j)
                j, k = p[j - 1], k + 1
            out.append(k)
    return tuple(sorted(out, reverse=True))


assert all(len({cycle_type(x) for x in c}) == 1 for c in S3_classes)
assert len({cycle_type(x) for x in S3.elements}) == 3
assert sorted(len(c) for c in S3_classes) == [1, 2, 3]
# conjugacy on S_3 is not 'x^-1 y in H' for any subset H: those classes all have |H| elements
for size in range(1, 7):
    for H in combinations(S3.elements, size):
        rel = lambda x, y: S3.mul(S3.inv[x], y) in H
        assert {frozenset(y for y in S3.elements if rel(x, y)) for x in S3.elements} != S3_classes
done("grp.order.pair-residues-and-conjugacy")

# --- grp.order.eg-left-and-right-cosets-in-s3 --------------------------------------
H = frozenset([e3, t12])
assert compose(t13, t12) == c123 and compose(t23, t12) == c132
assert compose(t12, t13) == c132 and compose(t12, t23) == c123
left = {left_coset(S3, x, H) for x in S3.elements}
right = {right_coset(S3, x, H) for x in S3.elements}
assert left == {H, frozenset([t13, c123]), frozenset([t23, c132])}
assert right == {H, frozenset([t13, c132]), frozenset([t23, c123])}
assert left != right
assert classes_of(S3.elements, lambda x, y: S3.mul(S3.inv[x], y) in H) == left
assert classes_of(S3.elements, lambda x, y: S3.mul(x, S3.inv[y]) in H) == right
A3 = frozenset([e3, c123, c132])
assert {left_coset(S3, x, A3) for x in S3.elements} == {right_coset(S3, x, A3) for x in S3.elements}
done("grp.order.eg-left-and-right-cosets-in-s3")

# --- grp.order.eg-rotations-of-the-square ------------------------------------------
rot = [cyc(4), r, compose(r, r), compose(r, compose(r, r))]
same_orbit = lambda act: (lambda a, b: any(act(g, a) == b for g in rot))
on_vertex = lambda g, v: g[v - 1]
on_set = lambda g, S: frozenset(g[v - 1] for v in S)
assert classes_of(range(1, 5), same_orbit(on_vertex)) == {frozenset(range(1, 5))}
diagonals = [frozenset([1, 3]), frozenset([2, 4])]
assert classes_of(diagonals, same_orbit(on_set)) == {frozenset(diagonals)}
assert on_set(r, diagonals[0]) == diagonals[1] and on_set(rot[2], diagonals[0]) == diagonals[0]
pairs = [frozenset(p) for p in combinations(range(1, 5), 2)]
pair_classes = classes_of(pairs, same_orbit(on_set))
sides = frozenset(frozenset(p) for p in ([1, 2], [2, 3], [3, 4], [1, 4]))
assert pair_classes == {sides, frozenset(diagonals)}
done("grp.order.eg-rotations-of-the-square")


# --- grp.order.eg-same-cyclic-subgroup-in-c12 --------------------------------------
def phi(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


C12 = cyclic_group(12)
gen_classes = classes_of(C12.elements, lambda x, y: C12.cyclic(x) == C12.cyclic(y))
assert gen_classes == {frozenset(c) for c in ([0], [6], [4, 8], [3, 9], [2, 10], [1, 5, 7, 11])}
for c in gen_classes:
    d = C12.order_of(next(iter(c)))
    assert len(c) == phi(d) and all(C12.order_of(x) == d for x in c)
assert sum(len(c) for c in gen_classes) == 12 == sum(phi(d) for d in (1, 2, 3, 4, 6, 12))
done("grp.order.eg-same-cyclic-subgroup-in-c12")

# --- grp.order.eg-element-and-inverse ----------------------------------------------
for G in (cyclic_group(7), S3, Q8, D4):
    cl = classes_of(G.elements, lambda x, y: y in (x, G.inv[x]))
    assert all(len(c) in (1, 2) for c in cl)
    assert all((len(c) == 1) == (G.mul(x, x) == G.e) for c in cl for x in c)
assert classes_of(range(7), lambda x, y: y in (x, (-x) % 7)) == {frozenset(c) for c in ([0], [1, 6], [2, 5], [3, 4])}
assert classes_of(S3.elements, lambda x, y: y in (x, S3.inv[x])) == \
    {frozenset([e3]), frozenset([t12]), frozenset([t13]), frozenset([t23]), frozenset([c123, c132])}
done("grp.order.eg-element-and-inverse")


# --- grp.order.eg-cycles-as-classes ------------------------------------------------
def generated_relation(X, R):
    """Smallest equivalence relation containing R: reflexive, symmetric, transitive closure."""
    T = set(R) | {(x, x) for x in X} | {(y, x) for (x, y) in R}
    while True:
        new = {(x, w) for (x, y) in T for (z, w) in T if y == z} - T
        if not new:
            return T
        T |= new


def zigzag_relation(X, R):
    """x ~ y iff a finite zigzag of R-steps joins them (breadth-first search)."""
    out = set()
    for x in X:
        reach, frontier = {x}, {x}
        while frontier:
            frontier = {b for a in frontier for b in X if (a, b) in R or (b, a) in R} - reach
            reach |= frontier
        out |= {(x, y) for y in reach}
    return out


def intersection_of_all_containing(X, R):
    """Intersection of every equivalence relation on X containing R (X small)."""
    out = {(x, y) for x in X for y in X}
    for p in set_partitions(X):
        E = from_blocks(p)
        if R <= E:
            out &= E
    return out


def blocks_of(X, E):
    return {frozenset(y for y in X if (x, y) in E) for x in X}


s7 = cyc(7, [1, 4, 2], [3, 6])
X7 = range(1, 8)
R7 = {(i, s7[i - 1]) for i in X7}
E7 = generated_relation(X7, R7)
assert E7 == zigzag_relation(X7, R7) == intersection_of_all_containing(X7, R7)
assert blocks_of(X7, E7) == {frozenset([1, 2, 4]), frozenset([3, 6]), frozenset([5]), frozenset([7])}
done("grp.order.eg-cycles-as-classes")

# --- grp.order.eg-relations-that-fail ----------------------------------------------
P = range(1, 25)
DIV = {(a, b) for a in P for b in P if b % a == 0}
assert props(P, DIV) == (True, False, True) and (1, 2) in DIV and (2, 1) not in DIV
C6 = cyclic_group(6)
nonid = [x for x in C6.elements if x != 0]
CF = {(x, y) for x in nonid for y in nonid if gcd(C6.order_of(x), C6.order_of(y)) > 1}
assert props(nonid, CF) == (True, True, False)
assert (C6.order_of(3), C6.order_of(1), C6.order_of(2)) == (2, 6, 3)
assert (3, 1) in CF and (1, 2) in CF and (3, 2) not in CF
done("grp.order.eg-relations-that-fail")

# --- grp.order.eg-partitions-of-a-three-set ----------------------------------------
X3 = [1, 2, 3]
parts3 = [frozenset(frozenset(b) for b in p) for p in set_partitions(X3)]
assert len(parts3) == 5
refines = lambda p, q: all(any(b <= c for c in q) for b in p)
finest = frozenset(frozenset([x]) for x in X3)
coarsest = frozenset([frozenset(X3)])
middle = [p for p in parts3 if p not in (finest, coarsest)]
assert len(middle) == 3 and all(refines(finest, p) and refines(p, coarsest) for p in parts3)
assert all(not refines(p, q) for p in middle for q in middle if p != q)
# inclusion of relations matches refinement
for p in parts3:
    for q in parts3:
        assert refines(p, q) == (from_blocks(p) <= from_blocks(q))
# orbit partitions of the six subgroups of S_3 acting on {1, 2, 3}
orbit_partitions = set()
for Hs in S3.subgroups():
    orbit_partitions.add(frozenset(frozenset(g[x - 1] for g in Hs) for x in X3))
assert len(S3.subgroups()) == 6 and orbit_partitions == set(parts3)
assert frozenset(frozenset(g[x - 1] for g in A3) for x in X3) == coarsest
done("grp.order.eg-partitions-of-a-three-set")

# --- grp.order.false-symmetric-transitive-reflexive --------------------------------
assert props([1], set()) == (False, True, True)
assert all(is_reflexive([], R) for R in [set()])          # on the empty set every relation is reflexive
ZW = range(-10, 11)
assert props(ZW, {(x, y) for x in ZW for y in ZW if x * y > 0}) == (False, True, True)
done("grp.order.false-symmetric-transitive-reflexive")

# --- grp.order.false-union-of-equivalences -----------------------------------------
R1, R2 = from_blocks([[1, 2], [3]]), from_blocks([[1], [2, 3]])
U = R1 | R2
assert props(X3, U) == (True, True, False) and (1, 2) in U and (2, 3) in U and (1, 3) not in U
for X in ([1], [1, 2]):
    eqs = [from_blocks(p) for p in set_partitions(X)]
    assert all(props(X, A | B) == (True, True, True) for A in eqs for B in eqs)
# for subsets H, K of a group, the union of the relations of H and K is the relation of H u K
for Hs in S3.subgroups():
    for Ks in S3.subgroups():
        rel = lambda Sset: {(x, y) for x in S3.elements for y in S3.elements if S3.mul(S3.inv[x], y) in Sset}
        assert rel(Hs) | rel(Ks) == rel(Hs | Ks)
        assert all(props(S3.elements, rel(Hs | Ks))) == S3.is_subgroup(Hs | Ks) == (Hs <= Ks or Ks <= Hs)
done("grp.order.false-union-of-equivalences")

# --- grp.order.false-commuting-is-transitive ---------------------------------------
assert compose(t12, e3) == compose(e3, t12) and compose(t13, e3) == compose(e3, t13)
assert compose(t12, t13) != compose(t13, t12)
for G in (S3, D4, Q8, cyclic_group(6), product_group(2, 4)):
    C = {(x, y) for x in G.elements for y in G.elements if G.mul(x, y) == G.mul(y, x)}
    abelian = len(C) == len(G.elements) ** 2
    assert props(G.elements, C) == (True, True, abelian)
for G in [cyclic_group(n) for n in range(1, 6)] + [product_group(2, 2)]:   # the groups of order below 6
    assert all(G.mul(x, y) == G.mul(y, x) for x in G.elements for y in G.elements)
done("grp.order.false-commuting-is-transitive")

# --- grp.order.false-class-of-identity-is-subgroup ---------------------------------
C3 = cyclic_group(3)
E = from_blocks([[0, 1], [2]])
assert all(props(C3.elements, E)) and not C3.is_subgroup(frozenset([0, 1]))
for G in (cyclic_group(1), cyclic_group(2)):
    for p in set_partitions(G.elements):
        assert G.is_subgroup(frozenset(next(b for b in p if G.e in b)))
done("grp.order.false-class-of-identity-is-subgroup")


# --- grp.order.false-sharing-a-power -----------------------------------------------
def share_power_transitive(G):
    nid = [x for x in G.elements if x != G.e]
    rel = {(x, y) for x in nid for y in nid if len(G.cyclic(x) & G.cyclic(y)) > 1}
    return is_transitive(nid, rel)


x6, y6, z6 = 3, 1, 2
assert (C6.order_of(x6), C6.order_of(y6), C6.order_of(z6)) == (2, 6, 3)
assert C6.cyclic(x6) & C6.cyclic(y6) == {0, 3} and C6.cyclic(y6) & C6.cyclic(z6) == {0, 2, 4}
assert C6.cyclic(x6) & C6.cyclic(z6) == {0}
assert not share_power_transitive(C6)
small = [cyclic_group(n) for n in range(1, 6)] + [product_group(2, 2)]
assert all(share_power_transitive(G) for G in small)       # every group of order at most 5
done("grp.order.false-sharing-a-power")

# --- grp.order.false-two-axioms-give-classes ---------------------------------------
path = from_blocks([[1, 2]]) | from_blocks([[2, 3]])
assert props(X3, path) == (True, True, False)
cls = lambda X, R, x: frozenset(y for y in X if (x, y) in R)
assert cls(X3, path, 1) == {1, 2} and cls(X3, path, 2) == {1, 2, 3} and cls(X3, path, 3) == {2, 3}
LE = {(a, b) for a in (1, 2) for b in (1, 2) if a <= b}
assert props([1, 2], LE) == (True, False, True)
assert cls([1, 2], LE, 1) == {1, 2} and cls([1, 2], LE, 2) == {2}
# a reflexive symmetric relation on at most two points is transitive
for X in ([1], [1, 2]):
    allpairs = [(a, b) for a in X for b in X]
    for k in range(len(allpairs) + 1):
        for R in combinations(allpairs, k):
            R = set(R)
            if is_reflexive(X, R) and is_symmetric(X, R):
                assert is_transitive(X, R)
# the steps each witness breaks
assert (1, 2) in path and cls(X3, path, 1) != cls(X3, path, 2)                         # 1 => 2
assert cls(X3, path, 1) & cls(X3, path, 3) == {2} and (1, 3) not in path              # 3 => 1
assert (1, 2) in LE and cls([1, 2], LE, 1) != cls([1, 2], LE, 2)                     # 1 => 2
assert cls([1, 2], LE, 2) & cls([1, 2], LE, 1) == {2} and (2, 1) not in LE          # 3 => 1, x = 2, y = 1
assert cls(["a"], set(), "a") == frozenset()                                          # 2 => 3 and covering
done("grp.order.false-two-axioms-give-classes")

# --- x.grp.order.equivalence-and-partition.01 --------------------------------------
Z = range(-12, 13)
rels_Z = {
    "a": (lambda x, y: (x - y) % 2 == 0, (True, True, True)),
    "b": (lambda x, y: abs(x - y) <= 1, (True, True, False)),
    "c": (lambda x, y: x <= y, (True, False, True)),
    "d": (lambda x, y: x * y > 0, (False, True, True)),
}
for key, (f, want) in rels_Z.items():
    R = {(x, y) for x in Z for y in Z if f(x, y)}
    assert props(Z, R) == want, key
S3subs = S3.subgroups()
C4 = cyclic_group(4)


def isomorphic_small(A, B, G):
    """Isomorphism of subgroups of order at most 6: same order and same multiset of element orders."""
    return sorted(G.order_of(x) for x in A) == sorted(G.order_of(x) for x in B)


for G in (S3, D4):
    els = G.elements
    commute = {(x, y) for x in els for y in els if G.mul(x, y) == G.mul(y, x)}
    same_order = {(x, y) for x in els for y in els if G.order_of(x) == G.order_of(y)}
    power = {(x, y) for x in els for y in els if y in G.cyclic(x)}
    subs = G.subgroups()
    conj = {(A, B) for A in subs for B in subs
            if any(frozenset(G.mul(G.mul(g, a), G.inv[g]) for a in A) == B for g in els)}
    iso = {(A, B) for A in subs for B in subs if isomorphic_small(A, B, G)}
    incl = {(A, B) for A in subs for B in subs if A <= B}
    assert props(els, commute) == (True, True, False)
    assert props(els, same_order) == (True, True, True)
    assert props(els, power) == (True, False, True)
    assert props(subs, conj) == (True, True, True)
    assert props(subs, iso) == (True, True, True)
    assert props(subs, incl) == (True, False, True)
assert 2 in C4.cyclic(1) and 1 not in C4.cyclic(2)
done("x.grp.order.equivalence-and-partition.01 (witnesses, and instances in S_3 and D_4 and on a window of Z)")

# --- x.grp.order.equivalence-and-partition.02 --------------------------------------
r2 = compose(r, r)
r3 = compose(r, r2)
D4_classes = conj_classes(D4)
assert D4_classes == {frozenset([D4.e]), frozenset([r2]), frozenset([r, r3]), frozenset([s, compose(r2, s)]),
                      frozenset([compose(r, s), compose(r3, s)])}
assert compose(r, s) == cyc(4, [1, 2], [3, 4]) and compose(r2, s) == cyc(4, [1, 3])
assert compose(r3, s) == cyc(4, [1, 4], [2, 3])
Q8_classes = conj_classes(Q8)
assert Q8_classes == {frozenset([ONE]), frozenset([neg(ONE)]), frozenset([I, neg(I)]), frozenset([J, neg(J)]),
                      frozenset([K, neg(K)])}
# the products of Q_8 that the solution of (a) uses, from its multiplication table (grp.zoo.q8)
assert qmul(I, I) == qmul(J, J) == qmul(K, K) == qmul(qmul(I, J), K) == neg(ONE)
assert qmul(J, I) == neg(K) and qmul(K, J) == neg(I) and qmul(K, I) == J and qmul(I, J) == K
assert Q8.inv[J] == neg(J) and all(qmul(neg(ONE), x) == qmul(x, neg(ONE)) for x in Q8.elements)
assert qmul(qmul(J, I), Q8.inv[J]) == neg(I)
assert all(qmul(qmul(g, I), Q8.inv[g]) == (I if g in (ONE, neg(ONE), I, neg(I)) else neg(I)) for g in Q8.elements)
order_classes =lambda G: classes_of(G.elements, lambda x, y: G.order_of(x) == G.order_of(y))
assert order_classes(D4) == {frozenset([D4.e]), frozenset([r, r3]),
                             frozenset([r2, s, compose(r, s), compose(r2, s), compose(r3, s)])}
assert order_classes(Q8) == {frozenset([ONE]), frozenset([neg(ONE)]), frozenset([I, neg(I), J, neg(J), K, neg(K)])}
for G in (D4, Q8):
    assert refines(conj_classes(G), order_classes(G))
done("x.grp.order.equivalence-and-partition.02")

# --- x.grp.order.equivalence-and-partition.05 --------------------------------------
assert props([1], set()) == (False, True, True)            # (b): symmetric and antisymmetric, not equality
done("x.grp.order.equivalence-and-partition.05 (the witness in (b) only)")

# --- x.grp.order.equivalence-and-partition.06 --------------------------------------
smallest = {}
for n in (0, 1, 2, 3):
    X = list(range(n))
    allpairs = [(a, b) for a in X for b in X]
    for k in range(len(allpairs) + 1):
        for R in combinations(allpairs, k):
            pr = props(X, set(R))
            smallest.setdefault(pr, n)
assert len(smallest) == 8
assert {pr for pr, n in smallest.items() if n == 0} == {(True, True, True)}      # the empty relation on the empty set
assert {pr for pr, n in smallest.items() if n == 1} == {(False, True, True)}
assert {pr for pr, n in smallest.items() if n == 2} == {(True, False, True), (False, False, True), (False, True, False)}
assert {pr for pr, n in smallest.items() if n == 3} == {(True, True, False), (True, False, False), (False, False, False)}
# the witnesses given in the solution
W = {
    (True, True, True): ([], set()),
    (False, True, True): ([0], set()),
    (True, False, True): ([0, 1], {(0, 0), (1, 1), (0, 1)}),
    (False, False, True): ([0, 1], {(0, 1)}),
    (False, True, False): ([0, 1], {(0, 1), (1, 0)}),
    (False, False, False): ([0, 1, 2], {(0, 1), (1, 2)}),
    (True, True, False): ([0, 1, 2], {(0, 0), (1, 1), (2, 2), (0, 1), (1, 0), (1, 2), (2, 1)}),
    (True, False, False): ([0, 1, 2], {(0, 0), (1, 1), (2, 2), (0, 1), (1, 2)}),
}
for pr, (X, R) in W.items():
    assert props(X, R) == pr and len(X) == smallest[pr], pr
done("x.grp.order.equivalence-and-partition.06")


# --- x.grp.order.equivalence-and-partition.07 --------------------------------------
def bell(n):
    return sum(1 for _ in set_partitions(range(n)))


assert [bell(n) for n in range(1, 6)] == [1, 2, 5, 15, 52]
assert bell(0) == 1


def with_block_sizes(n, sizes):
    return sum(1 for p in set_partitions(range(n)) if sorted(len(b) for b in p) == sorted(sizes))


def formula(sizes):
    n = sum(sizes)
    den = 1
    for k in sizes:
        den *= factorial(k)
    for k in set(sizes):
        den *= factorial(sizes.count(k))
    return factorial(n) // den


for sizes, want in (([2, 2], 3), ([2, 2, 2], 15), ([3, 2], 10), ([2, 2, 1], 15), ([2, 1, 1], 6)):
    assert with_block_sizes(sum(sizes), sizes) == want == formula(sizes)
for n in range(1, 7):
    for p in set_partitions(range(n)):
        sizes = sorted(len(b) for b in p)
        assert with_block_sizes(n, sizes) == formula(sizes)
# the three pairings of {1,2,3,4} and the three products of two disjoint transpositions in S_4
pairings = [p for p in set_partitions([1, 2, 3, 4]) if sorted(len(b) for b in p) == [2, 2]]
assert len(pairings) == 3
S4 = sym(4)
double_transpositions = [g for g in S4.elements if cycle_type(g) == (2, 2)]
assert len(double_transpositions) == 3
assert {frozenset(frozenset(b) for b in p) for p in pairings} == \
    {frozenset(frozenset([i, g[i - 1]]) for i in range(1, 5)) for g in double_transpositions}
done("x.grp.order.equivalence-and-partition.07 ((a)-(c) in full, the formula of (d) for n <= 6)")

# --- x.grp.order.equivalence-and-partition.11 --------------------------------------
A_R, B_R = from_blocks([[1, 2], [3]]), from_blocks([[1], [2, 3]])
compo = lambda R, S: {(x, z) for (x, y) in R for (y2, z) in S if y == y2}
RS = compo(A_R, B_R)
assert (1, 3) in RS and (3, 1) not in RS and not is_symmetric(X3, RS)
assert props(X3, A_R & B_R) == (True, True, True)
# restriction and product
Yr = [1, 2]
assert props(Yr, {(x, y) for (x, y) in U if x in Yr and y in Yr}) == (True, True, True)
# (d) for an equivalence relation: classes of the restriction are the non-empty [x] n Y, x in X
for Rr in (A_R, B_R):
    for k in range(4):
        for Yd in combinations(X3, k):
            restr = {(x, y) for (x, y) in Rr if x in Yd and y in Yd}
            assert all(props(list(Yd), restr))
            want = {frozenset(y for y in Yd if (x, y) in Rr) for x in X3} - {frozenset()}
            assert blocks_of(list(Yd), restr) == want
XY = list(product(X3, X3))
prodrel = {((a, b), (c, d)) for (a, c) in A_R for (b, d) in B_R}
assert props(XY, prodrel) == (True, True, True)
assert blocks_of(XY, prodrel) == {frozenset(product(p, q)) for p in ({1, 2}, {3}) for q in ({1}, {2, 3})}
done("x.grp.order.equivalence-and-partition.11 (witnesses, and instances on a three-point set)")

# --- x.grp.order.equivalence-and-partition.12 (instances) ---------------------------
rel_of = lambda G, Sset: {(x, y) for x in G.elements for y in G.elements if G.mul(G.inv[x], y) in Sset}
setprod = lambda G, A, B: frozenset(G.mul(a, b) for a in A for b in B)
for G in (S3, D4, Q8):
    subs = list(G.subgroups())
    for Hs in subs:
        for Ks in subs:
            HK, KH = setprod(G, Hs, Ks), setprod(G, Ks, Hs)
            comp = compo(rel_of(G, Hs), rel_of(G, Ks))
            assert comp == rel_of(G, HK)
            assert all(props(G.elements, comp)) == (comp == compo(rel_of(G, Ks), rel_of(G, Hs))) \
                == (HK == KH) == G.is_subgroup(HK)
done("x.grp.order.equivalence-and-partition.12 (instances in S_3, D_4 and Q_8 only)")

# --- x.grp.order.equivalence-and-partition.13 --------------------------------------
Z12 = list(range(12))
R12 = {(x, (x + 4) % 12) for x in Z12} | {(x, (x + 6) % 12) for x in Z12}
assert blocks_of(Z12, generated_relation(Z12, R12)) == {frozenset(range(0, 12, 2)), frozenset(range(1, 12, 2))}
assert blocks_of(Z12, zigzag_relation(Z12, R12)) == blocks_of(Z12, generated_relation(Z12, R12))
s6 = (3, 6, 5, 4, 1, 2)                                  # 1->3, 2->6, 3->5, 4->4, 5->1, 6->2
assert s6 == cyc(6, [1, 3, 5], [2, 6])
X6 = range(1, 7)
R6 = {(i, s6[i - 1]) for i in X6}
assert blocks_of(X6, generated_relation(X6, R6)) == {frozenset([1, 3, 5]), frozenset([2, 6]), frozenset([4])}
ZZ = list(range(-40, 41))
RZ = {(x, x + 4) for x in ZZ if x + 4 in ZZ} | {(x, x + 6) for x in ZZ if x + 6 in ZZ}
assert blocks_of(ZZ, zigzag_relation(ZZ, RZ)) == {frozenset(x for x in ZZ if x % 2 == 0),
                                                  frozenset(x for x in ZZ if x % 2 == 1)}
done("x.grp.order.equivalence-and-partition.13 ((a), (b) in full, (c) on a window of Z)")

# --- x.grp.order.equivalence-and-partition.15 (instances) ---------------------------
for G in (S3, D4, Q8, cyclic_group(8), cyclic_group(12), product_group(2, 4), sym(4)):
    n = len(G.elements)
    invols = sum(1 for x in G.elements if G.mul(x, x) == G.e)
    assert invols % 2 == n % 2
    if n % 2 == 0:
        assert any(G.order_of(x) == 2 for x in G.elements)
    for d in range(1, n + 1):
        assert sum(1 for x in G.elements if G.order_of(x) == d) % phi(d) == 0
done("x.grp.order.equivalence-and-partition.15 (instances only)")

# --- x.grp.order.equivalence-and-partition.16 (instances) ---------------------------
S4subs = None
Kq = frozenset([S4.e, cyc(4, [1, 2], [3, 4])])
Hq = frozenset(S4.generated([cyc(4, [1, 2], [3, 4]), cyc(4, [1, 3], [2, 4])]))
assert Kq <= Hq and len(Hq) == 4
leftK = {left_coset(S4, x, Kq) for x in S4.elements}
leftH = {left_coset(S4, x, Hq) for x in S4.elements}
assert refines(leftK, leftH)
assert all(len([c for c in leftK if c <= b]) == 2 for b in leftH)
assert len(leftK) == len(leftH) * 2 == 12
done("x.grp.order.equivalence-and-partition.16 (one instance only)")


# --- x.grp.order.equivalence-and-partition.17 --------------------------------------
def coset_partitions(G):
    out = set()
    for Hs in G.subgroups():
        out.add(frozenset(left_coset(G, x, Hs) for x in G.elements))
        out.add(frozenset(right_coset(G, x, Hs) for x in G.elements))
    return out


def equal_size_partitions(G):
    out = set()
    for p in set_partitions(G.elements):
        if len({len(b) for b in p}) == 1:
            out.add(frozenset(frozenset(b) for b in p))
    return out


for G in [cyclic_group(n) for n in (1, 2, 3)]:
    assert equal_size_partitions(G) <= coset_partitions(G)
V4 = product_group(2, 2)
assert equal_size_partitions(V4) <= coset_partitions(V4)
bad = equal_size_partitions(C4) - coset_partitions(C4)
assert bad == {frozenset([frozenset([0, 1]), frozenset([2, 3])]), frozenset([frozenset([0, 3]), frozenset([1, 2])])}
assert not C4.is_subgroup(frozenset([0, 1]))
done("x.grp.order.equivalence-and-partition.17")

# --- x.grp.order.equivalence-and-partition.18 --------------------------------------
for G, n_subs, n_conj, n_iso in ((S3, 6, 4, 4), (D4, 10, 8, 5)):
    subs = list(G.subgroups())
    assert len(subs) == n_subs
    conj_cl = classes_of(subs, lambda A, B: any(frozenset(G.mul(G.mul(g, a), G.inv[g]) for a in A) == B
                                                 for g in G.elements))
    iso_cl = classes_of(subs, lambda A, B: isomorphic_small(A, B, G))
    assert len(conj_cl) == n_conj and len(iso_cl) == n_iso
    assert refines(conj_cl, iso_cl)
D4subs = D4.subgroups()
order2 = [A for A in D4subs if len(A) == 2]
order4 = [A for A in D4subs if len(A) == 4]
assert len(order2) == 5 and len(order4) == 3
cyclic4 = frozenset([D4.e, r, r2, r3])
V_s = frozenset([D4.e, r2, s, compose(r2, s)])
V_rs = frozenset([D4.e, r2, compose(r, s), compose(r3, s)])
assert set(order4) == {cyclic4, V_s, V_rs}
conj_cl = classes_of(list(D4subs), lambda A, B: any(frozenset(D4.mul(D4.mul(g, a), D4.inv[g]) for a in A) == B
                                                     for g in D4.elements))
assert sorted(len(c) for c in conj_cl) == [1, 1, 1, 1, 1, 1, 2, 2]
assert frozenset([frozenset([D4.e, s]), frozenset([D4.e, compose(r2, s)])]) in conj_cl
assert frozenset([frozenset([D4.e, compose(r, s)]), frozenset([D4.e, compose(r3, s)])]) in conj_cl
assert all(frozenset([A]) in conj_cl for A in (frozenset([D4.e]), frozenset([D4.e, r2]), cyclic4, V_s, V_rs,
                                                frozenset(D4.elements)))
iso_D4 = classes_of(list(D4subs), lambda A, B: isomorphic_small(A, B, D4))
assert frozenset([V_s, V_rs]) in iso_D4 and frozenset([cyclic4]) in iso_D4
assert sorted(len(c) for c in iso_D4) == [1, 1, 1, 2, 5]
assert frozenset(order2) in iso_D4 and frozenset([frozenset([D4.e])]) in iso_D4
assert frozenset([frozenset(D4.elements)]) in iso_D4
done("x.grp.order.equivalence-and-partition.18")


# --- x.grp.order.equivalence-and-partition.19 --------------------------------------
def common_cyclic(G):
    nid = [x for x in G.elements if x != G.e]
    return nid, {(x, y) for x in nid for y in nid if y in G.cyclic(x) or x in G.cyclic(y)
                 or any(x in G.cyclic(z) and y in G.cyclic(z) for z in G.elements)}


def maximal_cyclic(G):
    cyc_subs = {G.cyclic(x) for x in G.elements}
    return [A for A in cyc_subs if not any(A < B for B in cyc_subs)]


def criterion(G):
    M = maximal_cyclic(G)
    return all(len(A & B) == 1 for A, B in combinations(M, 2))


verdict = {}
for name, G in (("C2xC4", product_group(2, 4)), ("C6", cyclic_group(6)), ("Q8", Q8), ("S3", S3),
                ("D4", D4), ("V4", V4), ("C8", cyclic_group(8)), ("C2xC2xC2", None), ("S4", S4)):
    if G is None:
        G = Group(product(range(2), repeat=3), lambda a, b: tuple((p + q) % 2 for p, q in zip(a, b)), (0, 0, 0))
    nid, rel = common_cyclic(G)
    assert is_reflexive(nid, rel) and is_symmetric(nid, rel)
    verdict[name] = is_transitive(nid, rel)
    assert verdict[name] == criterion(G), name
assert verdict == {"C2xC4": False, "C6": True, "Q8": False, "S3": True, "D4": True, "V4": True, "C8": True,
                   "C2xC2xC2": True, "S4": True}
nid3, rel3 = common_cyclic(S3)
assert classes_of(nid3, lambda x, y: (x, y) in rel3) == \
    {frozenset([t12]), frozenset([t13]), frozenset([t23]), frozenset([c123, c132])}
for G in (S3, D4, V4, cyclic_group(6), S4):
    assert len(G.elements) - 1 == sum(len(A) - 1 for A in maximal_cyclic(G))
assert all(neg(ONE) in A for A in maximal_cyclic(Q8)) and len(maximal_cyclic(Q8)) == 3
# the failures named in the solution
G24 = product_group(2, 4)
assert (0, 2) in G24.cyclic((0, 1)) and (0, 2) in G24.cyclic((1, 1))
assert not any((0, 1) in G24.cyclic(z) and (1, 1) in G24.cyclic(z) for z in G24.elements)
assert neg(ONE) in Q8.cyclic(I) and neg(ONE) in Q8.cyclic(J)
assert not any(I in Q8.cyclic(z) and J in Q8.cyclic(z) for z in Q8.elements)
assert sorted(len(A) for A in maximal_cyclic(D4)) == [2, 2, 2, 2, 4]
done("x.grp.order.equivalence-and-partition.19 ((b) in full, the criterion of (c) in nine groups)")

# --- x.grp.order.equivalence-and-partition.03 (the witness) -------------------------
C3w = cyclic_group(3)
Ew = from_blocks([[0], [1, 2]])
assert all(props(C3w.elements, Ew)) and C3w.is_subgroup(frozenset([0]))       # the class of e is the subgroup {e}
assert (1, 2) in Ew and C3w.mul(C3w.inv[1], 2) not in {0}                    # a ~ a^2, a^-1 a^2 = a not in H
assert not any({1, 2} <= left_coset(C3w, x, frozenset([0])) for x in C3w.elements)
assert (C3w.mul(2, 1), C3w.mul(2, 2)) == (0, 1) and (0, 1) not in Ew          # step (2) at x = a, y = a^2 gives e ~ a
done("x.grp.order.equivalence-and-partition.03 (the witness only)")

# --- x.grp.order.equivalence-and-partition.04 (instances) ---------------------------
for n in (0, 1, 2, 3):
    X = list(range(n))
    allpairs = [(a, b) for a in X for b in X]
    for k in range(len(allpairs) + 1):
        for R in combinations(allpairs, k):
            R = set(R)
            circular = all((z, x) in R for (x, y) in R for (y2, z) in R if y == y2)
            assert (is_reflexive(X, R) and circular) == all(props(X, R))
done("x.grp.order.equivalence-and-partition.04 (instances on sets of at most three points)")

# --- x.grp.order.equivalence-and-partition.14 (instances) ---------------------------
for n in range(1, 6):
    for s_ in permutations(range(1, n + 1)):
        X = range(1, n + 1)
        R = {(i, s_[i - 1]) for i in X}
        Zr = zigzag_relation(X, R)
        for i in X:
            powers, y = {i}, s_[i - 1]
            while y != i:
                powers.add(y)
                y = s_[y - 1]
            assert {j for j in X if (i, j) in Zr} == powers
Rf = {(1, 1), (2, 1)}                                                           # f(1) = f(2) = 1
assert (1, 2) in zigzag_relation([1, 2], Rf)
done("x.grp.order.equivalence-and-partition.14 (instances for n <= 5, and the map that is not a bijection)")
