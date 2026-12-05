"""Checks of the concrete claims in 09-cauchy.md.

Run from the cluster directory: python3 checks/cauchy.py
Plain Python; no sympy needed. A permutation of {0, ..., n-1} is a tuple of images; points are
numbered from 0 here, from 1 in the lesson. Products compose right to left, as in the lesson:
mul(s, t)(i) = s(t(i)).
"""
from itertools import combinations, permutations, product
from math import comb, gcd


def done(unit):
    print("ok", unit)


# --- a small library of finite groups ------------------------------------------------
class Group:
    def __init__(self, elements, mul, e):
        self.el = list(elements)
        self.mul = mul
        self.e = e
        self.n = len(self.el)

    def power(self, x, k):
        out = self.e
        for _ in range(k):
            out = self.mul(out, x)
        return out

    def inv(self, x):
        for y in self.el:
            if self.mul(x, y) == self.e:
                return y
        raise AssertionError("no inverse")

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y = self.mul(y, x)
            k += 1
        return k

    def centre(self):
        return [z for z in self.el if all(self.mul(z, g) == self.mul(g, z) for g in self.el)]

    def centraliser(self, a):
        return [g for g in self.el if self.mul(g, a) == self.mul(a, g)]

    def is_abelian(self):
        return len(self.centre()) == self.n

    def count_order(self, d):
        return sum(1 for x in self.el if self.order(x) == d)

    def solutions(self, d):
        return sum(1 for x in self.el if self.power(x, d) == self.e)

    def cyclic_subgroup(self, x):
        out, y = [self.e], x
        while y != self.e:
            out.append(y)
            y = self.mul(y, x)
        return frozenset(out)

    def subgroups_of_prime_order(self, p):
        return {self.cyclic_subgroup(x) for x in self.el if self.order(x) == p}

    def exponent(self):
        out = 1
        for x in self.el:
            d = self.order(x)
            out = out * d // gcd(out, d)
        return out


def pmul(s, t):
    return tuple(s[t[i]] for i in range(len(t)))


def perm_group(gens, n):
    e = tuple(range(n))
    seen, frontier = {e}, [e]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = pmul(g, x)
            if y not in seen:
                seen.add(y)
                frontier.append(y)
    return Group(sorted(seen), pmul, e)


def cyc(n, *cycles):
    """The permutation of {0..n-1} with the given cycles, written 1-based as in the lesson."""
    img = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            img[a - 1] = c[(i + 1) % len(c)] - 1
    return tuple(img)


def is_even(s):
    seen, transpositions = set(), 0
    for i in range(len(s)):
        if i not in seen:
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j = s[j]
                length += 1
            transpositions += length - 1
    return transpositions % 2 == 0


def cyclic(n):
    return Group(range(n), lambda a, b: (a + b) % n, 0)


def direct(G, H):
    return Group([(a, b) for a in G.el for b in H.el],
                 lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), (G.e, H.e))


def S(n):
    return Group(list(permutations(range(n))), pmul, tuple(range(n)))


def A(n):
    return Group([s for s in permutations(range(n)) if is_even(s)], pmul, tuple(range(n)))


def dihedral(n):
    """D_n of order 2n, as permutations of the n vertices 0..n-1; r = rotation, s = reflection."""
    r = tuple((i + 1) % n for i in range(n))
    s = tuple((-i) % n for i in range(n))
    return perm_group([r, s], n), r, s


# Q_8 as 2 x 2 complex matrices with entries in {0, 1, -1, i, -i}, stored as tuples of complex numbers.
def mmul(a, b):
    return (a[0] * b[0] + a[1] * b[2], a[0] * b[1] + a[1] * b[3],
            a[2] * b[0] + a[3] * b[2], a[2] * b[1] + a[3] * b[3])


ONE = (1, 0, 0, 1)
QI = (1j, 0, 0, -1j)
QJ = (0, 1, -1, 0)
QK = mmul(QI, QJ)
neg = lambda a: tuple(-x for x in a)


def closure(gens, mul, e):
    seen, frontier = {e}, [e]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mul(g, x)
            if y not in seen:
                seen.add(y)
                frontier.append(y)
    return seen


Q8 = Group(sorted(closure([QI, QJ], mmul, ONE), key=repr), mmul, ONE)
assert Q8.n == 8 and set(Q8.el) == {ONE, neg(ONE), QI, neg(QI), QJ, neg(QJ), QK, neg(QK)}
assert mmul(QI, QI) == mmul(QJ, QJ) == mmul(QK, QK) == neg(ONE)
# the relations printed for Q_8 in the lesson: ij = k = -ji, jk = i = -kj, ki = j = -ik, -1 central of order 2
assert mmul(QI, QJ) == QK and mmul(QJ, QI) == neg(QK)
assert mmul(QJ, QK) == QI and mmul(QK, QJ) == neg(QI)
assert mmul(QK, QI) == QJ and mmul(QI, QK) == neg(QJ)
assert mmul(neg(ONE), neg(ONE)) == ONE
assert all(mmul(neg(ONE), x) == mmul(x, neg(ONE)) for x in (QI, QJ, QK))

S3, A4, S4, A5, S5 = S(3), A(4), S(4), A(5), S(5)
V4 = direct(cyclic(2), cyclic(2))
D4, r4, s4 = dihedral(4)
D5, r5, s5 = dihedral(5)
assert (S3.n, A4.n, S4.n, A5.n, S5.n, V4.n, D4.n, D5.n) == (6, 12, 24, 60, 120, 4, 8, 10)


def rotation_orbits(G, p):
    """The set X of p-tuples with product e, and the orbits of the rotation on it."""
    X = []
    for head in product(G.el, repeat=p - 1):
        prod = G.e
        for x in head:
            prod = G.mul(prod, x)
        X.append(head + (G.inv(prod),))
    Xs = set(X)
    rot = lambda t: t[1:] + t[:1]
    assert all(rot(t) in Xs for t in X)                      # the rotation keeps X
    orbits = {frozenset(t if k == 0 else _rotk(t, k) for k in range(p)) for t in X}
    fixed = [t for t in X if rot(t) == t]
    return X, orbits, fixed


def _rotk(t, k):
    return t[k:] + t[:k]


def product_in_order(G, t):
    out = G.e
    for x in t:
        out = G.mul(out, x)
    return out


# --- the opening paragraph: the convention, with (1 2)(1 3) = (1 3 2) -------------------
assert pmul(cyc(3, (1, 2)), cyc(3, (1, 3))) == cyc(3, (1, 3, 2))
assert pmul(cyc(3, (1, 3)), cyc(3, (1, 2))) == cyc(3, (1, 2, 3))      # the other order gives the other 3-cycle
print("ok opening paragraph (composition right to left)")

# --- grp.actions.pair-element-orders-in-s3-and-a4 ------------------------------------
assert {d: S3.count_order(d) for d in (1, 2, 3, 6)} == {1: 1, 2: 3, 3: 2, 6: 0}
assert {d: A4.count_order(d) for d in (1, 2, 3, 4, 6, 12)} == {1: 1, 2: 3, 3: 8, 4: 0, 6: 0, 12: 0}
assert (S3.solutions(2), S3.solutions(3)) == (4, 3)
assert (A4.solutions(2), A4.solutions(3)) == (4, 9)
assert sorted(x for x in A4.el if A4.order(x) == 2) == sorted([cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4)),
                                                              cyc(4, (1, 4), (2, 3))])
done("grp.actions.pair-element-orders-in-s3-and-a4")

# --- grp.actions.eg-rotation-proof-in-s3 ---------------------------------------------
X, orbits, fixed = rotation_orbits(S3, 2)
assert len(X) == 6 and len(fixed) == 4
assert sorted(len(o) for o in orbits) == [1, 1, 1, 1, 2]
c, c2 = cyc(3, (1, 2, 3)), cyc(3, (1, 3, 2))
assert frozenset({(c, c2), (c2, c)}) in orbits
assert {t[0] for t in fixed} == {cyc(3), cyc(3, (1, 2)), cyc(3, (1, 3)), cyc(3, (2, 3))}
X, orbits, fixed = rotation_orbits(S3, 3)
assert len(X) == 36 and len(fixed) == 3 and {t[0] for t in fixed} == {cyc(3), c, c2}
assert sorted(len(o) for o in orbits) == [1] * 3 + [3] * 11
t12, t13 = cyc(3, (1, 2)), cyc(3, (1, 3))
# composed left to right instead, the displayed triple would not have product e
assert pmul(pmul(c, t13), t12) != S3.e
assert pmul(t12, t13) == cyc(3, (1, 3, 2))
triple = (t12, t13, cyc(3, (1, 2, 3)))
assert product_in_order(S3, triple) == S3.e
assert frozenset({triple, (t13, c, t12), (c, t12, t13)}) in orbits
done("grp.actions.eg-rotation-proof-in-s3")

# --- grp.actions.eg-class-equation-proof-on-small-groups -----------------------------
assert len(S3.centre()) == 1 and len(A4.centre()) == 1 and len(D5.centre()) == 1
assert len(S3.centraliser(t12)) == 2 and len(S3.centraliser(c)) == 3
assert set(S3.centraliser(c)) == {cyc(3), c, c2}
a = cyc(4, (1, 2), (3, 4))
CA = A4.centraliser(a)
assert len(CA) == 4 and all(A4.order(x) in (1, 2) for x in CA)          # V_4: abelian, all of order 1 or 2
assert len(A4.centraliser(cyc(4, (1, 2, 3)))) == 3
assert len(D5.centraliser(r5)) == 5 and len(D5.centraliser(s5)) == 2
assert set(D5.centraliser(r5)) == D5.cyclic_subgroup(r5) and set(D5.centraliser(s5)) == {D5.e, s5}
assert D5.order(r5) == 5 and D5.order(s5) == 2 and D5.mul(D5.mul(s5, r5), D5.inv(s5)) == D5.inv(r5)
assert set(CA) == {x for x in A4.el if A4.order(x) <= 2}
assert all(A4.mul(x, y) == A4.mul(y, x) for x in CA for y in CA)
assert set(A4.centraliser(cyc(4, (1, 2, 3)))) == A4.cyclic_subgroup(cyc(4, (1, 2, 3)))
# the class equations quoted
def class_sizes(G):
    seen, sizes = set(), []
    for x in G.el:
        if x not in seen:
            cl = {G.mul(G.mul(g, x), G.inv(g)) for g in G.el}
            seen |= cl
            sizes.append(len(cl))
    return sorted(sizes)


assert class_sizes(S3) == [1, 2, 3] and class_sizes(A4) == [1, 3, 4, 4] and class_sizes(D5) == [1, 2, 2, 5]
done("grp.actions.eg-class-equation-proof-on-small-groups")

# --- grp.actions.eg-subset-proof-on-s3 -----------------------------------------------
def translation_orbits(G, k):
    subsets = [frozenset(s) for s in combinations(G.el, k)]
    orbits = {frozenset(frozenset(G.mul(g, x) for x in s) for g in G.el) for s in subsets}
    stab = lambda s: [g for g in G.el if frozenset(G.mul(g, x) for x in s) == s]
    return subsets, orbits, stab


subsets, orbits, stab = translation_orbits(S3, 3)
assert len(subsets) == 20 == comb(6, 3) and 20 % 3 == 2
assert sorted(len(o) for o in orbits) == [2, 6, 6, 6]
A3 = frozenset({cyc(3), c, c2})
transp = frozenset({t12, t13, cyc(3, (2, 3))})
two = [o for o in orbits if len(o) == 2][0]
assert two == frozenset({A3, transp}) and set(stab(A3)) == set(A3) and set(stab(transp)) == set(A3)
assert all(len(stab(s)) == 1 for o in orbits if len(o) == 6 for s in o)
subsets, orbits, stab = translation_orbits(S3, 2)
assert len(subsets) == 15 == comb(6, 2) and 15 % 2 == 1
assert sorted(len(o) for o in orbits) == [3, 3, 3, 6]
assert all(len(stab(s)) == 2 for o in orbits if len(o) == 3 for s in o)
assert all(len(stab(s)) == 1 for o in orbits if len(o) == 6 for s in o)
# the six with trivial stabiliser are the pairs {x, y} with y x^{-1} of order 3
six = [s for o in orbits if len(o) == 6 for s in o]
assert all(S3.order(S3.mul(y, S3.inv(x))) == 3 for s in six for x, y in [tuple(s)])
done("grp.actions.eg-subset-proof-on-s3")

# --- grp.actions.eg-elements-of-order-p-in-small-groups ------------------------------
table = {
    ("A4", 2): (3, 3), ("A4", 3): (8, 4),
    ("S4", 2): (9, 9), ("S4", 3): (8, 4),
    ("A5", 2): (15, 15), ("A5", 3): (20, 10), ("A5", 5): (24, 6),
    ("Q8", 2): (1, 1), ("D4", 2): (5, 5),
}
groups = {"A4": A4, "S4": S4, "A5": A5, "Q8": Q8, "D4": D4}
for (name, p), (els, subs) in table.items():
    G = groups[name]
    assert G.n % p == 0
    assert G.count_order(p) == els and len(G.subgroups_of_prime_order(p)) == subs, (name, p)
    assert els % p == p - 1 and subs % p == 1 and els == (p - 1) * subs
    assert G.solutions(p) == els + 1 and G.solutions(p) % p == 0
done("grp.actions.eg-elements-of-order-p-in-small-groups")

# --- grp.actions.eg-order-six --------------------------------------------------------
C6 = cyclic(6)
assert [C6.count_order(d) for d in (1, 2, 3, 6)] == [1, 1, 2, 2]
assert [S3.count_order(d) for d in (1, 2, 3, 6)] == [1, 3, 2, 0]
assert [x for x in range(6) if C6.order(x) == 6] == [1, 5]
for G in (C6, S3):
    assert len(G.subgroups_of_prime_order(3)) == 1
done("grp.actions.eg-order-six")

# --- the five false statements --------------------------------------------------------
assert V4.count_order(4) == 0 and all(V4.order(x) <= 2 for x in V4.el)
for n in (1, 2, 3):
    C = cyclic(n)
    assert all(C.count_order(d) >= 1 for d in range(1, n + 1) if n % d == 0)
assert {d: A4.count_order(d) for d in (4, 6, 12)} == {4: 0, 6: 0, 12: 0}
closed = lambda H: all(A4.mul(x, y) in H for x in H for y in H)
assert not [H for H in combinations(A4.el, 6) if A4.e in H and closed(set(H))]   # no subgroup of order 6
# with d = 4 in place of p: orbits of size 2 are the (x, y, x, y) with x != y and (xy)^2 = e; and a^4 = e for all a in V_4
for G in (V4, cyclic(4), Q8, D4):
    X, orbits, fixed = rotation_orbits(G, 4)
    size2 = [t for o in orbits if len(o) == 2 for t in o]
    want = {(x, y, x, y) for x in G.el for y in G.el if x != y and G.power(G.mul(x, y), 2) == G.e}
    assert len(size2) == len(set(size2)) == len(want) and set(size2) == want
    assert len(fixed) == G.solutions(4) and len(fixed) % 4 == 0 and len(X) % 4 == 0   # fixed count is in fact 0 mod 4 (Frobenius)
assert len(rotation_orbits(V4, 4)[2]) == 4                                         # in V_4 all four elements give fixed tuples
assert any(len(o) == 2 for o in rotation_orbits(V4, 4)[1]) and V4.solutions(4) == 4
assert sum(1 for x in cyclic(4).el for y in cyclic(4).el if x != y) == 12 \
    and len([o for o in rotation_orbits(cyclic(4), 4)[1] if len(o) == 2]) * 2 == 4   # x != y alone is not enough
done("grp.actions.false-element-of-every-divisor-order")

assert len(V4.subgroups_of_prime_order(2)) == 3 and V4.count_order(2) == 3
assert len(S3.subgroups_of_prime_order(2)) == 3
assert len(S3.subgroups_of_prime_order(3)) == 1 and len(D5.subgroups_of_prime_order(5)) == 1
assert len(cyclic(3).subgroups_of_prime_order(3)) == 1                                # A_3 is cyclic of order 3
assert len(A4.subgroups_of_prime_order(3)) == 4                                       # A_4 already has four
assert len(direct(cyclic(3), cyclic(3)).subgroups_of_prime_order(3)) == 4
done("grp.actions.false-unique-subgroup-of-order-p")

C4 = cyclic(4)                      # g = 1, N = {0, 2}
N = {0, 2}
assert {(1 + n) % 4 for n in N} != N and {(2 + n) % 4 for n in N} == N   # gN != N and (gN)^2 = N
assert C4.order(1) == 4 and C4.order(3) == 4
done("grp.actions.false-lift-has-order-p")

assert C4.count_order(4) == 2 and 2 % 4 != 3 and V4.count_order(4) == 0
done("grp.actions.false-elements-of-order-d-congruence")

sols = [x for x in S3.el if S3.power(x, 2) == S3.e]
assert len(sols) == 4 and 6 % 4 != 0 and pmul(t12, t13) not in sols and S3.order(pmul(t12, t13)) == 3
done("grp.actions.false-solutions-of-x-to-the-p-form-a-subgroup")

# --- x.grp.actions.cauchy.01 ----------------------------------------------------------
X, orbits, fixed = rotation_orbits(Q8, 2)
assert len(X) == 8 and len(fixed) == 2 and {t[0] for t in fixed} == {ONE, neg(ONE)} and len(orbits) == 5
assert mmul(QI, neg(QI)) == ONE
C9 = cyclic(9)
X, orbits, fixed = rotation_orbits(C9, 3)
assert len(X) == 81 and len(fixed) == 3 and {t[0] for t in fixed} == {0, 3, 6} and len(orbits) == 29
assert sorted(len(o) for o in orbits) == [1] * 3 + [3] * 26
done("x.grp.actions.cauchy.01")

# --- x.grp.actions.cauchy.04 ----------------------------------------------------------
C3xC3 = direct(cyclic(3), cyclic(3))
assert C3xC3.count_order(3) == 8 and V4.count_order(2) == 3 and cyclic(3).count_order(3) == 2
subs = D4.subgroups_of_prime_order(2)
assert len(subs) == 5 and 8 % 5 != 0
assert frozenset({D4.e, pmul(r4, r4)}) in subs
r2 = pmul(r4, r4)
named = [r2, s4, pmul(r4, s4), pmul(r2, s4), pmul(pmul(r2, r4), s4)]
assert len(set(named)) == 5 and subs == {frozenset({D4.e, x}) for x in named}
assert {x for x in D4.el if D4.order(x) == 2} == set(named)
done("x.grp.actions.cauchy.04")

# --- x.grp.actions.cauchy.05 ----------------------------------------------------------
assert (S4.count_order(2), len(S4.subgroups_of_prime_order(2))) == (9, 9)
assert (S4.count_order(3), len(S4.subgroups_of_prime_order(3))) == (8, 4)
assert sum(1 for s in S4.el if S4.order(s) == 2 and sum(s[i] != i for i in range(4)) == 2) == 6
assert sum(1 for s in S5.el if S5.order(s) == 2 and sum(s[i] != i for i in range(5)) == 2) == 10
assert sum(1 for s in S5.el if S5.order(s) == 2 and sum(s[i] != i for i in range(5)) == 4) == 15
for p, els, subs in ((2, 25, 25), (3, 20, 10), (5, 24, 6)):
    assert S5.count_order(p) == els and len(S5.subgroups_of_prime_order(p)) == subs
    assert els % p == p - 1 and subs % p == 1
assert S5.count_order(6) == 20                    # the products of a 3-cycle and a disjoint transposition
done("x.grp.actions.cauchy.05")

# --- x.grp.actions.cauchy.06 (instances n = 3, ..., 12 only) ----------------------------
for n in range(3, 13):
    D, r, s = dihedral(n)
    for p in (2, 3, 5, 7, 11):
        if (2 * n) % p:
            continue
        els, subs = D.count_order(p), len(D.subgroups_of_prime_order(p))
        if p == 2:
            assert els == subs == (n if n % 2 else n + 1)
        else:
            assert els == p - 1 and subs == 1
            assert all(x in D.cyclic_subgroup(r) for x in D.el if D.order(x) == p)
done("x.grp.actions.cauchy.06 (instances n = 3 to 12 only)")

# --- x.grp.actions.cauchy.08 ----------------------------------------------------------
# C_6 written additively: g = 1, x = g^2 = 2, N = {0, 2, 4}; y = g has yN of order 2 and y^2 = g^2 != e
N = {0, 2, 4}
assert C6.order(2) == 3 and {(1 + n) % 6 for n in N} != N and {(2 + n) % 6 for n in N} == N
assert C6.order(1) == 6 and (1 + 1) % 6 != 0 and C6.order(3) == 2
done("x.grp.actions.cauchy.08")

# --- x.grp.actions.cauchy.09 ----------------------------------------------------------
N = {0, 2}
coset = {(1 + n) % 4 for n in N}
assert coset == {1, 3} and all(C4.order(x) == 4 for x in coset)
done("x.grp.actions.cauchy.09")

# --- x.grp.actions.cauchy.10 (instances, and the numbers in the remark) ---------------
def is_prime(q):
    return q > 1 and all(q % k for k in range(2, q))


def cycle_lengths(s):
    seen, out = set(), []
    for i in range(len(s)):
        if i not in seen:
            j, L = i, 0
            while j not in seen:
                seen.add(j)
                j, L = s[j], L + 1
            out.append(L)
    return out


for n in range(1, 7):
    Sn, fact = S(n), 1
    for k in range(2, n + 1):
        fact *= k
    for p in (q for q in range(2, n + 1) if is_prime(q) and fact % q == 0):
        pc = tuple(list(range(1, p)) + [0] + list(range(p, n)))       # the p-cycle (1 2 ... p)
        assert Sn.order(pc) == p
        # the elements of order p are the products of one or more disjoint p-cycles
        assert {x for x in Sn.el if Sn.order(x) == p} == \
            {x for x in Sn.el if x != Sn.e and set(cycle_lengths(x)) <= {1, p}}
    assert all(q <= n for q in range(2, fact + 1) if is_prime(q) and fact % q == 0)
gl = lambda n, q: __import__("math").prod(q ** n - q ** i for i in range(n))
assert gl(1, 7) == 6 and 6 % 3 == 0 and 3 > 1
assert gl(2, 5) == 480 and 480 % 3 == 0 and 480 % 5 == 0
print("ok x.grp.actions.cauchy.10 (instances n = 1 to 6, and the remark, only)")

# --- x.grp.actions.cauchy.11 ----------------------------------------------------------
C8 = cyclic(8)
assert Q8.count_order(2) == 1 and C8.count_order(2) == 1 and C8.order(4) == 2
assert not Q8.is_abelian() and mmul(QI, QJ) == QK and mmul(QJ, QI) == neg(QK)
assert len(S3.centre()) == 1 and S3.count_order(2) == 3
done("x.grp.actions.cauchy.11")

# --- x.grp.actions.cauchy.13 ----------------------------------------------------------
assert V4.exponent() == 2 and S3.exponent() == 6 and A4.exponent() == 6 and A4.n == 12
for G in (V4, S3, A4, S4, A5, Q8, D4, D5, C3xC3):
    assert G.n % G.exponent() == 0
    assert {q for q in range(2, G.n + 1) if G.n % q == 0 and all(q % k for k in range(2, q))} == \
        {q for q in range(2, G.exponent() + 1) if G.exponent() % q == 0 and all(q % k for k in range(2, q))}
done("x.grp.actions.cauchy.13")

# --- x.grp.actions.cauchy.14 (instances only) -----------------------------------------
for G in (S3, A4, S4, Q8, D4, D5, C9, C3xC3, A5):
    for p in (2, 3, 5, 7):
        bijective = len({G.power(x, p) for x in G.el}) == G.n
        assert bijective == (G.n % p != 0)
done("x.grp.actions.cauchy.14 (instances only)")

# --- x.grp.actions.cauchy.15 ----------------------------------------------------------
assert S3.count_order(6) == 0 and S3.n == 6
assert min(p * q for p in (2, 3, 5) for q in (2, 3, 5) if p != q) == 6
done("x.grp.actions.cauchy.15")

# --- x.grp.actions.cauchy.16 ----------------------------------------------------------
assert len(C3xC3.subgroups_of_prime_order(3)) == 4 and C3xC3.count_order(3) == 8
assert len(cyclic(9).subgroups_of_prime_order(3)) == 1
for G in (cyclic(3), cyclic(6), S3):                  # small groups with one subgroup of order 3, for comparison
    assert len(G.subgroups_of_prime_order(3)) == 1
assert all(p * p - 1 + 1 >= 9 for p in (3, 5, 7))
done("x.grp.actions.cauchy.16")

# --- x.grp.actions.cauchy.17 (instances only) -----------------------------------------
for p in (3, 5, 7, 11):
    D, r, s = dihedral(p)
    C = cyclic(2 * p)
    for G, cyc_ in ((D, False), (C, True)):
        assert len(G.subgroups_of_prime_order(p)) == 1 and G.count_order(p) == p - 1
        assert G.count_order(2) == (1 if cyc_ else p) and (G.count_order(2 * p) > 0) == cyc_
done("x.grp.actions.cauchy.17 (instances only)")

# --- x.grp.actions.cauchy.18 (instances only) -----------------------------------------
for G in (S3, D5, cyclic(6), cyclic(10), dihedral(7)[0], direct(S3, cyclic(3))):
    assert G.n % 2 == 0 and (G.n // 2) % 2 == 1
    idx = {x: i for i, x in enumerate(G.el)}
    lam = lambda g: tuple(idx[G.mul(g, x)] for x in G.el)
    t = next(x for x in G.el if G.order(x) == 2)
    assert all(lam(t)[i] != i for i in range(G.n)) and not is_even(lam(t))
    kernel = [g for g in G.el if is_even(lam(g))]
    assert 2 * len(kernel) == G.n
    assert all(G.mul(G.mul(g, k), G.inv(g)) in kernel for g in G.el for k in kernel)
done("x.grp.actions.cauchy.18 (instances only)")

# --- x.grp.actions.cauchy.21 (instances only) -----------------------------------------
for G in (S3, A4, S4, A5, Q8, D4, D5):
    assert not G.is_abelian()
    Z = G.centre()
    for p in (2, 3, 5):
        if G.n % p == 0:
            assert any(len(G.centraliser(a)) % p == 0 for a in G.el if a not in Z)
            assert all(len(G.centraliser(a)) % len(Z) == 0 for a in G.el)
done("x.grp.actions.cauchy.21 (instances only)")

# --- x.grp.actions.cauchy.23 (the table; the counts with d = 4 for instances only) ------
expected = {
    "S3": {1: 1, 2: 4, 3: 3, 6: 6},
    "Q8": {1: 1, 2: 2, 4: 8, 8: 8},
    "A4": {1: 1, 2: 4, 3: 9, 4: 4, 6: 12, 12: 12},
    "S4": {1: 1, 2: 10, 3: 9, 4: 16, 6: 18, 8: 16, 12: 24, 24: 24},
}
gs = {"S3": S3, "Q8": Q8, "A4": A4, "S4": S4}
for name, row in expected.items():
    G = gs[name]
    assert sorted(row) == [d for d in range(1, G.n + 1) if G.n % d == 0]
    for d, s in row.items():
        assert G.solutions(d) == s and s % d == 0, (name, d)
for G in (Q8, A4, D4, cyclic(4), cyclic(8), V4):
    assert G.n % 4 == 0
    X, orbits, fixed = rotation_orbits(G, 4)
    s2, s4 = G.solutions(2), G.solutions(4)
    assert len(X) == G.n ** 3 and len(fixed) == s4
    half = [t for t in X if _rotk(t, 2) == t]
    assert len(half) == G.n * s2
    assert sum(1 for o in orbits if len(o) == 2) * 2 == G.n * s2 - s4
    assert sum(1 for o in orbits if len(o) == 4) * 4 == G.n ** 3 - G.n * s2
    assert sum(1 for o in orbits if len(o) == 4) == (G.n ** 3 - G.n * s2) // 4
    assert s4 % 2 == 0
done("x.grp.actions.cauchy.23 (the table; the count with d = 4 for six groups only)")
