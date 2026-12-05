"""Checks of the concrete claims in 02-order-p-squared.md.

Run from the cluster directory: python3 checks/order_p_squared.py
Plain Python; no library is needed. Every group is a list of elements with a multiplication.
Permutations are tuples on 0, ..., n-1 and compose right to left, as in the lesson:
(s t)(i) = s(t(i)). Points are numbered from 0 here, from 1 in the lesson.
"""
from itertools import combinations, product
from math import gcd, factorial


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------
# A small finite-group toolkit


class Group:
    def __init__(self, elements, mul, name=""):
        self.elements = list(elements)
        self.mul = mul
        self.name = name
        self.e = next(x for x in self.elements if all(mul(x, y) == y for y in self.elements))
        self._inv = {x: next(y for y in self.elements if mul(x, y) == self.e) for x in self.elements}
        # sanity: closed and associative on a sample, every element has an inverse
        S = set(self.elements)
        for x in self.elements:
            for y in self.elements:
                assert mul(x, y) in S
        for x, y, z in list(product(self.elements[:8], repeat=3)):
            assert mul(mul(x, y), z) == mul(x, mul(y, z))

    def __len__(self):
        return len(self.elements)

    def inv(self, x):
        return self._inv[x]

    def power(self, x, k):
        out = self.e
        for _ in range(k):
            out = self.mul(out, x)
        return out

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y = self.mul(y, x)
            k += 1
        return k

    def order_counts(self):
        counts = {}
        for x in self.elements:
            o = self.order(x)
            counts[o] = counts.get(o, 0) + 1
        return counts

    def is_abelian(self):
        return all(self.mul(x, y) == self.mul(y, x) for x in self.elements for y in self.elements)

    def centraliser(self, x):
        return frozenset(g for g in self.elements if self.mul(g, x) == self.mul(x, g))

    def centre(self):
        return frozenset(z for z in self.elements if all(self.mul(z, g) == self.mul(g, z) for g in self.elements))

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv(g))

    def classes(self):
        seen, out = set(), []
        for x in self.elements:
            if x not in seen:
                c = frozenset(self.conj(g, x) for g in self.elements)
                seen |= c
                out.append(c)
        return out

    def generate(self, gens):
        H = {self.e}
        frontier = [self.e]
        while frontier:
            new = []
            for h in frontier:
                for g in gens:
                    k = self.mul(h, g)
                    if k not in H:
                        H.add(k)
                        new.append(k)
            frontier = new
        return frozenset(H)

    def subgroups(self, max_gens=2):
        subs = {frozenset([self.e])}
        for r in range(1, max_gens + 1):
            for gens in combinations(self.elements, r):
                subs.add(self.generate(gens))
        return subs

    def is_normal(self, H):
        return all(self.conj(g, h) in H for g in self.elements for h in H)

    def cosets(self, H):
        return {frozenset(self.mul(g, h) for h in H) for g in self.elements}


def cyclic(n):
    return Group(range(n), lambda a, b: (a + b) % n, f"C{n}")


def direct(G, H):
    return Group([(a, b) for a in G.elements for b in H.elements],
                 lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), f"{G.name}x{H.name}")


def dihedral(n):
    """D_n of order 2n: (k, f) is r^k s^f, with s r s^-1 = r^-1."""
    def mul(x, y):
        (a, f), (b, g) = x, y
        return ((a + (b if f == 0 else -b)) % n, (f + g) % 2)
    return Group([(k, f) for k in range(n) for f in range(2)], mul, f"D{n}")


def quaternion8():
    """Q_8: (k, f) is a^k b^f with a of order 4, b^2 = a^2, b a b^-1 = a^-1."""
    def mul(x, y):
        (k, f), (l, g) = x, y
        if f == 0:
            return ((k + l) % 4, g)
        if g == 0:
            return ((k - l) % 4, 1)
        return ((k - l + 2) % 4, 0)
    return Group([(k, f) for k in range(4) for f in range(2)], mul, "Q8")


def heisenberg(p):
    """Upper unitriangular 3x3 matrices over F_p: (a, b, c) has a, b above the diagonal and c in the corner."""
    def mul(x, y):
        return ((x[0] + y[0]) % p, (x[1] + y[1]) % p, (x[2] + y[2] + x[0] * y[1]) % p)
    return Group(list(product(range(p), repeat=3)), mul, f"Heis{p}")


def metacyclic(p):
    """C_(p^2) x| C_p: (i, j) with (i, j)(k, l) = (i + (1+p)^j k, j + l)."""
    n = p * p
    def mul(x, y):
        (i, j), (k, l) = x, y
        return ((i + pow(1 + p, j, n) * k) % n, (j + l) % p)
    return Group([(i, j) for i in range(n) for j in range(p)], mul, f"C{n}:C{p}")


def symmetric(n):
    from itertools import permutations
    return Group(list(permutations(range(n))), lambda s, t: tuple(s[t[i]] for i in range(n)), f"S{n}")


def partitions(n, largest=None):
    if largest is None:
        largest = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def lcm(*xs):
    out = 1
    for x in xs:
        out = out * x // gcd(out, x)
    return out


def element_orders_of_sn(n):
    """The set of orders of elements of S_n: lcms of the cycle lengths of the partitions of n."""
    return {lcm(*q) for q in partitions(n)}


def quotient_group(G, N):
    cos = list(G.cosets(N))
    rep = {c: next(iter(c)) for c in cos}
    which = {x: c for c in cos for x in c}
    return Group(cos, lambda c, d: which[G.mul(rep[c], rep[d])])


def quotient_shape(G, Z):
    """Return (order of G/Z, set of orders of its elements, whether it is abelian)."""
    cos = list(G.cosets(Z))
    rep = {c: next(iter(c)) for c in cos}
    which = {}
    for c in cos:
        for x in c:
            which[x] = c
    def qmul(c, d):
        return which[G.mul(rep[c], rep[d])]
    Q = Group(cos, qmul)
    return len(Q), set(Q.order_counts()), Q.is_abelian()


# Standard groups used below.
C4, V4 = cyclic(4), direct(cyclic(2), cyclic(2))
C9, C3C3 = cyclic(9), direct(cyclic(3), cyclic(3))
C25, C5C5 = cyclic(25), direct(cyclic(5), cyclic(5))
D3, D4, D8 = dihedral(3), dihedral(4), dihedral(8)
Q8 = quaternion8()
H3 = heisenberg(3)
M27 = metacyclic(3)
C2D4 = direct(cyclic(2), D4)
S3 = symmetric(3)

# --- grp.pgroups.pair-c9-and-c3-by-c3 --------------------------------------------
assert C9.order_counts() == {1: 1, 3: 2, 9: 6}
assert C3C3.order_counts() == {1: 1, 3: 8}
assert C4.order_counts() == {1: 1, 2: 1, 4: 2} and V4.order_counts() == {1: 1, 2: 3}
for G in (C9, C3C3, C4, V4):
    assert G.is_abelian() and len(G.centre()) == len(G)
order3_C9 = [x for x in C9.elements if C9.order(x) == 3]
assert sorted(order3_C9) == [3, 6]
subs3 = {S for S in C3C3.subgroups(1) if len(S) == 3}
assert len(subs3) == 4
assert len({S for S in C9.subgroups(1) if len(S) == 3}) == 1
done("grp.pgroups.pair-c9-and-c3-by-c3")

# --- general statements, at small primes (instances only) ------------------------
for p in (2, 3, 5, 7):
    Cp2, CpCp = cyclic(p * p), direct(cyclic(p), cyclic(p))
    assert Cp2.order_counts() == {1: 1, p: p - 1, p * p: p * p - p}
    assert CpCp.order_counts() == {1: 1, p: p * p - 1}
    subsCp2 = Cp2.subgroups(1)
    subsCpCp = CpCp.subgroups(2)
    assert len(subsCp2) == 3 and len(subsCpCp) == p + 3
    assert len([S for S in subsCpCp if len(S) == p]) == p + 1
    assert len([S for S in subsCp2 if len(S) == p]) == 1
done("grp.pgroups.subgroups-of-order-p-squared-group (instances p = 2, 3, 5, 7)")
done("grp.pgroups.order-p-squared-classification (element-order counts, p = 2, 3, 5, 7)")

# --- grp.pgroups.centraliser-sandwich (instances) --------------------------------
for G in (D4, Q8, H3, M27, D8, C2D4, D3):
    Z = G.centre()
    for x in G.elements:
        if x not in Z:
            C = G.centraliser(x)
            assert Z < C < frozenset(G.elements)
            assert len(C) % len(Z) == 0 and len(G) % len(C) == 0
for G, p in ((D4, 2), (Q8, 2), (H3, 3), (M27, 3), (heisenberg(5), 5)):
    Z = G.centre()
    assert len(G) == p ** 3 and len(Z) == p
    assert all(len(G.centraliser(x)) == p * p for x in G.elements if x not in Z)
done("grp.pgroups.centraliser-sandwich (instances: D4, Q8, Heis(3), Heis(5), C9:C3, D8, C2xD4, S3)")

# --- grp.pgroups.eg-order-p-squared-small-orders --------------------------------
assert C25.order_counts() == {1: 1, 5: 4, 25: 20}
assert C5C5.order_counts() == {1: 1, 5: 24}
assert C4.order_counts()[4] == 2
done("grp.pgroups.eg-order-p-squared-small-orders")

# --- grp.pgroups.eg-order-p-squared-lines-in-the-plane ---------------------------
lines = {frozenset(((k * a) % 3, (k * b) % 3) for k in range(3)) for (a, b) in [(1, 0), (0, 1), (1, 1), (1, 2)]}
assert lines == subs3
for p in (2, 3, 5, 7):
    nonzero = [(a, b) for a in range(p) for b in range(p) if (a, b) != (0, 0)]
    spans = {frozenset(((k * a) % p, (k * b) % p) for k in range(p)) for (a, b) in nonzero}
    assert len(spans) == p + 1 == (p * p - 1) // (p - 1)
done("grp.pgroups.eg-order-p-squared-lines-in-the-plane (p = 3 in full; count for p = 2, 3, 5, 7)")

# --- grp.pgroups.eg-order-p-squared-d4-central-quotient --------------------------
Z = D4.centre()
assert Z == frozenset([(0, 0), (2, 0)])
assert quotient_shape(D4, Z) == (4, {1, 2}, True)
assert not D4.is_abelian()
assert D4.centraliser((0, 1)) == frozenset([(0, 0), (2, 0), (0, 1), (2, 1)])   # C(s) = {e, r^2, s, r^2 s}
done("grp.pgroups.eg-order-p-squared-d4-central-quotient")

# --- grp.pgroups.false-order-p-cubed-abelian -------------------------------------
for G in (D4, Q8, H3):
    assert not G.is_abelian()
assert len(D4) == len(Q8) == 8 and len(H3) == 27
assert len(H3.centre()) == 3 and quotient_shape(H3, H3.centre()) == (9, {1, 3}, True)
# Heis(3) has exponent 3; D4 and Q8 have exponent 4; a group of exponent 2 is abelian
assert set(H3.order_counts()) == {1, 3}
assert set(D4.order_counts()) == {1, 2, 4} and set(Q8.order_counts()) == {1, 2, 4}
assert H3.mul((1, 0, 0), (0, 1, 0)) == (1, 1, 1) and H3.mul((0, 1, 0), (1, 0, 0)) == (1, 1, 0)
assert H3.centre() == frozenset((0, 0, c) for c in range(3))
done("grp.pgroups.false-order-p-cubed-abelian")

# --- grp.pgroups.false-abelian-central-quotient ----------------------------------
r, s = (1, 0), (0, 1)
Z = D4.centre()
cos = lambda x: frozenset(D4.mul(x, z) for z in Z)
assert cos(D4.mul(r, s)) == cos(D4.mul(s, r)) and D4.mul(r, s) != D4.mul(s, r)
assert D4.mul(r, s) == D4.mul(D4.mul(s, r), (2, 0))  # rs = sr r^2
done("grp.pgroups.false-abelian-central-quotient")

# --- grp.pgroups.false-order-p-squared-cyclic ------------------------------------
assert max(V4.order_counts()) == 2 and max(C3C3.order_counts()) == 3
done("grp.pgroups.false-order-p-squared-cyclic")

# --- grp.pgroups.false-order-two-primes-abelian ----------------------------------
assert not S3.is_abelian() and len(S3.centre()) == 1
assert sorted(len(c) for c in S3.classes()) == [1, 2, 3]
t12, t23, t13 = (1, 0, 2), (0, 2, 1), (2, 1, 0)           # (1 2), (2 3), (1 3) on 0, 1, 2
assert S3.mul(t12, t23) == (1, 2, 0)                      # (1 2)(2 3) = (1 2 3), right to left
assert S3.mul(t23, t12) == (2, 0, 1)                      # (2 3)(1 2) = (1 3 2)
assert S3.conj(t13, t12) == t23                           # (1 3)(1 2)(1 3)^-1 = (2 3)
sub2 = S3.generate([(1, 0, 2)])
sub3 = S3.generate([(1, 2, 0)])
assert len(sub2) == 2 and not S3.is_normal(sub2)
assert len(sub3) == 3 and S3.is_normal(sub3)
done("grp.pgroups.false-order-two-primes-abelian")

# --- grp.pgroups.false-square-order-abelian --------------------------------------
assert len(D8) == 16 and not D8.is_abelian() and len(D8.centre()) == 2
assert quotient_shape(D8, D8.centre())[0] == 8 and 8 not in quotient_shape(D8, D8.centre())[1]
# D8/Z(D8) is D4: non-abelian of order 8 with five elements of order 2 (Q8 has one)
Q = quotient_group(D8, D8.centre())
assert not Q.is_abelian() and Q.order_counts() == D4.order_counts() == {1: 1, 2: 5, 4: 2}
assert Q8.order_counts() == {1: 1, 2: 1, 4: 6}
S3S3 = direct(S3, S3)
assert len(S3S3) == 36 and len(S3S3.centre()) == 1
# orders 1, 4 and 9 are squares of primes or 1; 16 is the first square order with a non-abelian group
assert all(n in (1, 4, 9) for n in (k * k for k in range(1, 4)))
done("grp.pgroups.false-square-order-abelian")

# --- x.grp.pgroups.order-p-squared.01 --------------------------------------------
assert C9.order_counts() == {1: 1, 3: 2, 9: 6} and C3C3.order_counts() == {1: 1, 3: 8}
assert C25.order_counts() == {1: 1, 5: 4, 25: 20} and C5C5.order_counts() == {1: 1, 5: 24}
done("x.grp.pgroups.order-p-squared.01")

# --- x.grp.pgroups.order-p-squared.04 --------------------------------------------
assert max(V4.order_counts()) == 2                      # (a) no element of order 4
assert len([S for S in C4.subgroups(1) if 1 < len(S) < 4]) == 1   # (b) C4 has one proper non-trivial subgroup
assert 9 not in element_orders_of_sn(6)                  # (d) S6 has no element of order 9
assert max(element_orders_of_sn(6)) == 6
assert sorted(element_orders_of_sn(6)) == [1, 2, 3, 4, 5, 6]
# for p = 2 the statement in (d) holds: C4 = <(1 2 3 4)> and V4 inside S4
S4 = symmetric(4)
assert S4.order((1, 2, 3, 0)) == 4
assert len(S4.generate([(1, 0, 3, 2), (2, 3, 0, 1)])) == 4 and S4.generate([(1, 0, 3, 2), (2, 3, 0, 1)]) != S4.generate([(1, 2, 3, 0)])
done("x.grp.pgroups.order-p-squared.04")

# --- x.grp.pgroups.order-p-squared.06 --------------------------------------------
assert sorted(sorted(S) for S in C9.subgroups(1)) == [[0], [0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 3, 6]]
expected = {frozenset([(0, 0)]), frozenset(C3C3.elements)} | lines
assert C3C3.subgroups(2) == expected and len(expected) == 6
assert len(C25.subgroups(1)) == 3 and len(C5C5.subgroups(2)) == 8
done("x.grp.pgroups.order-p-squared.06")

# --- x.grp.pgroups.order-p-squared.07 --------------------------------------------
# the cosets rZ and sZ commute in D4/Z(D4) and r, s do not
assert cos(D4.mul(r, s)) == cos(D4.mul(s, r)) and D4.mul(r, s) != D4.mul(s, r)
assert D4.generate([r, s]) == frozenset(D4.elements)
done("x.grp.pgroups.order-p-squared.07")

# --- x.grp.pgroups.order-p-squared.08 --------------------------------------------


def homs(G, H):
    """All homomorphisms G -> H, by brute force over all maps when that is small, else by generator images."""
    out = set()
    for images in product(H.elements, repeat=len(G.elements)):
        f = dict(zip(G.elements, images))
        if all(f[G.mul(x, y)] == H.mul(f[x], f[y]) for x in G.elements for y in G.elements):
            out.add(tuple(images))
    return out


def homs_by_generators(G, gens, H):
    """Homomorphisms G -> H, found by trying every tuple of images of `gens` and keeping the
    assignments that extend to a homomorphism (extension by words; then checked on all pairs)."""
    found = set()
    for images in product(H.elements, repeat=len(gens)):
        f = {G.e: H.e}
        frontier = [G.e]
        ok = True
        while frontier and ok:
            new = []
            for x in frontier:
                for g, im in zip(gens, images):
                    y = G.mul(x, g)
                    v = H.mul(f[x], im)
                    if y in f:
                        if f[y] != v:
                            ok = False
                            break
                    else:
                        f[y] = v
                        new.append(y)
                if not ok:
                    break
            frontier = new
        if ok and all(f[G.mul(x, y)] == H.mul(f[x], f[y]) for x in G.elements for y in G.elements):
            found.add(tuple(f[x] for x in G.elements))
    return found


C2, C3 = cyclic(2), cyclic(3)
# p = 2, by brute force over all maps; the targets are C2, V4, C4, C4 (C2 replaces C3 in (a))
assert len(homs(V4, C2)) == 4 and len(homs(C4, V4)) == 4 and len(homs(V4, C4)) == 4 and len(homs(C4, C4)) == 4
assert all(len(set(h)) < 4 for h in homs(C4, V4)) and all(len(set(h)) < 4 for h in homs(V4, C4))
# p = 3: Hom(C3xC3, C3) by brute force; the others by generator images
assert len(homs(C3C3, C3)) == 9
assert len(homs_by_generators(C9, [1], C3C3)) == 9
assert len(homs_by_generators(C3C3, [(1, 0), (0, 1)], C9)) == 9
assert len(homs_by_generators(C9, [1], C9)) == 9
# instance p = 5 of the general remark
assert len(homs_by_generators(direct(cyclic(5), cyclic(5)), [(1, 0), (0, 1)], cyclic(5))) == 25
assert len(homs_by_generators(cyclic(25), [1], direct(cyclic(5), cyclic(5)))) == 25
# none of Hom(C9, C3xC3) is injective, none of Hom(C3xC3, C9) is surjective
assert all(len(set(h)) < 9 for h in homs_by_generators(C9, [1], C3C3))
assert all(len(set(h)) < 9 for h in homs_by_generators(C3C3, [(1, 0), (0, 1)], C9))
done("x.grp.pgroups.order-p-squared.08")

# --- x.grp.pgroups.order-p-squared.09 --------------------------------------------
assert quotient_shape(D4, D4.centre()) == (4, {1, 2}, True)       # (b) D4/Z = V4
assert quotient_shape(Q8, Q8.centre()) == (4, {1, 2}, True)       # (b) Q8/Z = V4 too
assert quotient_shape(H3, H3.centre()) == (9, {1, 3}, True)       # (c) Heis(3)/Z = C3 x C3
assert len(C2D4) == 16 and len(C2D4.centre()) == 4                # (e)
assert C2D4.centre() == frozenset((a, z) for a in range(2) for z in [(0, 0), (2, 0)])
assert quotient_shape(C2D4, C2D4.centre()) == (4, {1, 2}, True)
done("x.grp.pgroups.order-p-squared.09")

# --- x.grp.pgroups.order-p-squared.11 --------------------------------------------
s8 = (0, 1)
Cs = D8.centraliser(s8)
assert len(Cs) == 4 and Cs == frozenset([(0, 0), (4, 0), (0, 1), (4, 1)])  # (c) witness
assert len(D8.centre()) == 2
Z = C2D4.centre()
assert all(len(C2D4.centraliser(x)) == 8 for x in C2D4.elements if x not in Z)  # (d) instance
for G in (D4, Q8, H3, M27, D3, D8, C2D4):                         # (a) instances
    Z = G.centre()
    assert all(len(G.centraliser(x)) >= 2 * len(Z) for x in G.elements if x not in Z)
done("x.grp.pgroups.order-p-squared.11")

# --- x.grp.pgroups.order-p-squared.12 (instances only) ---------------------------
for G, p in ((D4, 2), (Q8, 2), (H3, 3), (M27, 3), (heisenberg(5), 5), (metacyclic(5), 5)):
    Z = G.centre()
    n, orders, ab = quotient_shape(G, Z)
    assert len(Z) == p and n == p * p and orders == {1, p} and ab
done("x.grp.pgroups.order-p-squared.12 (instances: D4, Q8, Heis(3), C9:C3, Heis(5), C25:C5)")

# --- x.grp.pgroups.order-p-squared.13 --------------------------------------------
C16 = cyclic(16)
assert D8.centre() == frozenset([(0, 0), (4, 0)])
assert C2D4.centre() == frozenset((a, z) for a in range(2) for z in [(0, 0), (2, 0)])
assert len(D8.centre()) == 2 and len(C2D4.centre()) == 4 and len(C16.centre()) == 16
done("x.grp.pgroups.order-p-squared.13")

# --- x.grp.pgroups.order-p-squared.14 (instances only) ---------------------------
for p in (2, 3, 5, 7):
    for n in range(1, 2 * p):
        assert factorial(n) % (p * p) != 0
    assert factorial(2 * p) % (p * p) == 0
for p in (2, 3, 5):
    for n in range(1, p * p):
        assert all(o % (p * p) != 0 for o in element_orders_of_sn(n))
    assert p * p in element_orders_of_sn(p * p)
# C3 x C3 inside S6 as <(1 2 3), (4 5 6)>
S6gens = [(1, 2, 0, 3, 4, 5), (0, 1, 2, 4, 5, 3)]


def perm_generate(gens, n):
    comp = lambda s, t: tuple(s[t[i]] for i in range(n))
    e = tuple(range(n))
    H, frontier = {e}, [e]
    while frontier:
        new = []
        for h in frontier:
            for g in gens:
                k = comp(h, g)
                if k not in H:
                    H.add(k)
                    new.append(k)
        frontier = new
    return H, comp


Hc, comp = perm_generate(S6gens, 6)
assert len(Hc) == 9 and all(comp(x, y) == comp(y, x) for x in Hc for y in Hc)
assert all(comp(comp(x, x), x) == tuple(range(6)) for x in Hc)
# C2 x C2 on 4 = 2p points: <(1 2), (3 4)>
Hv, comp4 = perm_generate([(1, 0, 2, 3), (0, 1, 3, 2)], 4)
assert len(Hv) == 4
done("x.grp.pgroups.order-p-squared.14 (instances p = 2, 3, 5, 7)")

# --- x.grp.pgroups.order-p-squared.15 (instances only) ---------------------------


def aut_count_and_orbit(G, gens):
    auts = [h for h in homs_by_generators(G, gens, G) if len(set(h)) == len(G)]
    idx = G.elements.index(gens[0])
    orbit = {h[idx] for h in auts}
    return len(auts), orbit


for p in (2, 3, 5):
    CpCp = direct(cyclic(p), cyclic(p))
    n_aut, orbit = aut_count_and_orbit(CpCp, [(1, 0), (0, 1)])
    assert n_aut == (p * p - 1) * (p * p - p)
    assert orbit == {x for x in CpCp.elements if x != (0, 0)}
    Cp2 = cyclic(p * p)
    n_aut2, orbit2 = aut_count_and_orbit(Cp2, [1])
    assert n_aut2 == p * (p - 1)
    assert orbit2 == {x for x in Cp2.elements if Cp2.order(x) == p * p}
assert aut_count_and_orbit(V4, [(1, 0), (0, 1)])[0] == 6
done("x.grp.pgroups.order-p-squared.15 (instances p = 2, 3, 5)")

# --- x.grp.pgroups.order-p-squared.16 --------------------------------------------


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def factor(n):
    out, d = {}, 2
    while n > 1:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    return out


def criterion(n):
    """n is cube-free and no prime q dividing n divides p^k - 1 for a prime power p^k exactly dividing... :
    for all primes p, q dividing n and 1 <= k <= (exponent of p in n), q does not divide p^k - 1."""
    f = factor(n)
    if any(a >= 3 for a in f.values()):
        return False
    return all((p ** k - 1) % q for p, a in f.items() for k in range(1, a + 1) for q in f)


all_abelian = [n for n in range(1, 31) if criterion(n)]
assert all_abelian == [1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29]
# every n <= 30 in the list is 1, a prime, the square of a prime, or pq with p < q and q not 1 mod p
for n in all_abelian:
    f = factor(n)
    shapes = sorted(f.items())
    assert (n == 1 or (len(f) == 1 and list(f.values())[0] <= 2)
            or (len(f) == 2 and all(a == 1 for a in f.values()) and (shapes[1][0] - 1) % shapes[0][0] != 0))
# witnesses: every other n <= 30 has a divisor d with an explicit non-abelian group of order d
D7, D11, D13 = dihedral(7), dihedral(11), dihedral(13)


def c7_by_c3():
    def mul(x, y):
        (i, j), (k, l) = x, y
        return ((i + pow(2, j, 7) * k) % 7, (j + l) % 3)
    return Group([(i, j) for i in range(7) for j in range(3)], mul, "C7:C3")


witness = {6: D3, 8: D4, 10: dihedral(5), 14: D7, 21: c7_by_c3(), 22: D11, 26: D13, 27: H3}
for d, G in witness.items():
    assert len(G) == d and not G.is_abelian()
for n in range(1, 31):
    if n not in all_abelian:
        assert any(n % d == 0 for d in witness)
# the naive rule (cube-free, and q does not divide p - 1) fails first at n = 75; the group C5^2 x| C3
naive = lambda n: all(a <= 2 for a in factor(n).values()) and all((p - 1) % q for p in factor(n) for q in factor(n))
assert [n for n in range(1, 31) if naive(n)] == all_abelian
assert naive(75) and not criterion(75)
first_disagreement = next(n for n in range(1, 1000) if naive(n) != criterion(n))
assert first_disagreement == 75


def c5c5_by_c3():
    # the matrix A = [[0, -1], [1, -1]] has order 3 in GL_2(F_5)
    A = ((0, 4), (1, 4))
    def act(j, v):
        for _ in range(j):
            v = ((A[0][0] * v[0] + A[0][1] * v[1]) % 5, (A[1][0] * v[0] + A[1][1] * v[1]) % 5)
        return v
    def mul(x, y):
        (v, j), (w, l) = x, y
        aw = act(j, w)
        return (((v[0] + aw[0]) % 5, (v[1] + aw[1]) % 5), (j + l) % 3)
    return Group([((a, b), j) for a in range(5) for b in range(5) for j in range(3)], mul, "C5^2:C3")


G75 = c5c5_by_c3()
assert len(G75) == 75 and not G75.is_abelian()
# the matrix: A^2 + A + I = 0 and A^3 = I over F_5, A != I
def matmul5(X, Y):
    return tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(2)) % 5 for j in range(2)) for i in range(2))
A, I2 = ((0, 4), (1, 4)), ((1, 0), (0, 1))
A2 = matmul5(A, A)
assert all((A2[i][j] + A[i][j] + I2[i][j]) % 5 == 0 for i in range(2) for j in range(2))
assert matmul5(A2, A) == I2 and A != I2
# 3 divides 5^2 - 1 = 24 but not 5 - 1; Aut(C5) and Aut(C25) have orders 4 and 20, prime to 3
assert 24 % 3 == 0 and 4 % 3 != 0
assert sum(1 for k in range(5) if gcd(k, 5) == 1) == 4 and sum(1 for k in range(25) if gcd(k, 25) == 1) == 20
# C7 x| C3: 2^3 = 8 is 1 modulo 7
assert pow(2, 3, 7) == 1
# n = 45: Sylow counts. n_5 divides 9 and is 1 mod 5; n_3 divides 5 and is 1 mod 3
assert [d for d in range(1, 10) if 9 % d == 0 and d % 5 == 1] == [1]
assert [d for d in range(1, 6) if 5 % d == 0 and d % 3 == 1] == [1]
assert naive(45) and criterion(45)
# the corrected rule, read as worded in the lesson: cube-free, and no primes p, q dividing n with
# either q | p - 1, or p^2 | n and q | p^2 - 1. It agrees with criterion() (q does not divide p^a - 1).
def worded_rule(n):
    f = factor(n)
    if any(a >= 3 for a in f.values()):
        return False
    return not any((p - 1) % q == 0 or (n % (p * p) == 0 and (p * p - 1) % q == 0) for p in f for q in f)
assert all(worded_rule(n) == criterion(n) for n in range(1, 2000))
assert [n for n in range(1, 31) if worded_rule(n)] == all_abelian and worded_rule(45) and not worded_rule(75)
done("x.grp.pgroups.order-p-squared.16 (the list, the witnesses, the rules, n = 45 and the group of order 75)")

# --- x.grp.pgroups.order-p-squared.17 (instances only) ---------------------------
for G, p in ((D4, 2), (Q8, 2), (H3, 3), (M27, 3), (heisenberg(5), 5)):
    Z = G.centre()
    assert len(G.classes()) == p * p + p - 1
    subs = {S for S in G.subgroups(2) if len(S) == p * p}
    assert len(subs) == p + 1
    for M in subs:
        assert Z <= M and G.is_normal(M)
        assert all(G.mul(x, y) == G.mul(y, x) for x in M for y in M)
    for x in G.elements:
        if x not in Z:
            containing = [M for M in subs if x in M]
            assert len(containing) == 1 and containing[0] == G.centraliser(x)
    assert frozenset().union(*subs) == frozenset(G.elements)
done("x.grp.pgroups.order-p-squared.17 (instances: D4, Q8, Heis(3), C9:C3, Heis(5))")
