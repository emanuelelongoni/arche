"""Checks of the concrete claims in 03-factor-sets.md.

Run from the cluster directory: python3 checks/factor_sets.py
Plain Python, with sympy only for one Smith normal form.

A module is a finite group Q (elements, product, identity) with a finite abelian group A
(elements, addition, zero) and an action x.a of Q on A by automorphisms. Cocycles are
normalised: f(e, y) = f(x, e) = 0, and they are stored as dicts on the pairs of non-identity
elements. Everything is brute force: every normalised function Q x Q -> A is tested against
the cocycle identity x.f(y,z) + f(x,yz) = f(x,y) + f(xy,z).
"""
from collections import Counter
from itertools import permutations, product
from math import gcd

from sympy import ZZ, Matrix
from sympy.matrices.normalforms import smith_normal_form


def done(unit):
    print("ok", unit)


# --- modules ---------------------------------------------------------------------------
class Module:
    def __init__(self, Q, qmul, qe, A, add, zero, act):
        self.Q, self.qmul, self.qe = list(Q), qmul, qe
        self.A, self.add, self.zero, self.act = list(A), add, zero, act
        self.Qs = [x for x in self.Q if x != qe]
        self.pairs = [(x, y) for x in self.Qs for y in self.Qs]
        # the action is by automorphisms, and is an action
        for x in self.Q:
            assert sorted(map(repr, (act(x, a) for a in self.A))) == sorted(map(repr, self.A))
            for a, b in product(self.A, repeat=2):
                assert act(x, add(a, b)) == add(act(x, a), act(x, b))
        for x, y in product(self.Q, repeat=2):
            for a in self.A:
                assert act(qmul(x, y), a) == act(x, act(y, a))
        for a in self.A:
            assert act(qe, a) == a

    def neg(self, a):
        return next(b for b in self.A if self.add(a, b) == self.zero)

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def f(self, cocycle, x, y):
        if x == self.qe or y == self.qe:
            return self.zero
        return cocycle[(x, y)]

    def is_cocycle(self, c):
        for x, y, z in product(self.Qs, repeat=3):
            lhs = self.add(self.act(x, self.f(c, y, z)), self.f(c, x, self.qmul(y, z)))
            rhs = self.add(self.f(c, x, y), self.f(c, self.qmul(x, y), z))
            if lhs != rhs:
                return False
        return True

    def all_functions(self):
        for values in product(self.A, repeat=len(self.pairs)):
            yield dict(zip(self.pairs, values))

    def cocycles(self):
        return [c for c in self.all_functions() if self.is_cocycle(c)]

    def d(self, c1):
        """Coboundary of a normalised 1-cochain c1 (dict on Q with c1[e] = 0)."""
        return {(x, y): self.sub(self.add(c1[x], self.act(x, c1[y])), c1[self.qmul(x, y)])
                for (x, y) in self.pairs}

    def cochains1(self):
        for values in product(self.A, repeat=len(self.Qs)):
            c = dict(zip(self.Qs, values))
            c[self.qe] = self.zero
            yield c

    def coboundaries(self):
        out = []
        for c in self.cochains1():
            b = self.d(c)
            if b not in out:
                out.append(b)
        return out

    def plus(self, f, g):
        return {p: self.add(f[p], g[p]) for p in self.pairs}

    def key(self, f):
        return tuple(repr(f[p]) for p in self.pairs)

    def classes(self, Z=None, B=None):
        Z = self.cocycles() if Z is None else Z
        B = self.coboundaries() if B is None else B
        seen, reps = set(), []
        for f in Z:
            if self.key(f) in seen:
                continue
            reps.append(f)
            for b in B:
                seen.add(self.key(self.plus(f, b)))
        return reps

    def middle(self, f):
        """The group A x Q with (a,x)(b,y) = (a + x.b + f(x,y), xy)."""
        elems = [(a, x) for a in self.A for x in self.Q]

        def mul(g, h):
            (a, x), (b, y) = g, h
            return (self.add(self.add(a, self.act(x, b)), self.f(f, x, y)), self.qmul(x, y))
        return elems, mul, (self.zero, self.qe)


def cyclic_module(n, m, u):
    """Q = C_n = <t> (t^i stored as i), A = Z/m, t acting as multiplication by u."""
    assert pow(u, n, m) == 1 % m
    return Module(range(n), lambda i, j: (i + j) % n, 0, range(m), lambda a, b: (a + b) % m, 0,
                  lambda i, a: (pow(u, i, m) * a) % m)


def c2_on_v4(swap):
    """Q = C2 = <t>, A = V4 = (Z/2)^2; t swaps the coordinates if swap."""
    A = [(p, q) for p in (0, 1) for q in (0, 1)]
    return Module(range(2), lambda i, j: (i + j) % 2, 0, A, lambda a, b: ((a[0] + b[0]) % 2, (a[1] + b[1]) % 2),
                  (0, 0), lambda i, a: (a[1], a[0]) if (swap and i) else a)


def v4_on_c2():
    """Q = V4 = {0,1,2,3} under xor, A = Z/2, trivial action."""
    return Module(range(4), lambda x, y: x ^ y, 0, range(2), lambda a, b: (a + b) % 2, 0, lambda x, a: a)


# --- group tools ---------------------------------------------------------------------------
def order(g, mul, e):
    k, x = 1, g
    while x != e:
        x, k = mul(x, g), k + 1
    return k


def is_associative(elems, mul):
    return all(mul(mul(a, b), c) == mul(a, mul(b, c)) for a in elems for b in elems for c in elems)


def is_abelian(elems, mul):
    return all(mul(a, b) == mul(b, a) for a in elems for b in elems)


def profile(group):
    elems, mul, e = group
    return (len(elems), is_abelian(elems, mul), tuple(sorted(Counter(order(g, mul, e) for g in elems).items())))


NAMES = {
    (4, True, ((1, 1), (2, 3))): "V4",
    (4, True, ((1, 1), (2, 1), (4, 2))): "C4",
    (6, True, ((1, 1), (2, 1), (3, 2), (6, 2))): "C6",
    (6, False, ((1, 1), (2, 3), (3, 2))): "S3",
    (8, True, ((1, 1), (2, 7))): "C2^3",
    (8, True, ((1, 1), (2, 3), (4, 4))): "C4xC2",
    (8, True, ((1, 1), (2, 1), (4, 2), (8, 4))): "C8",
    (8, False, ((1, 1), (2, 5), (4, 2))): "D4",
    (8, False, ((1, 1), (2, 1), (4, 6))): "Q8",
    (9, True, ((1, 1), (3, 8))): "C3xC3",
    (9, True, ((1, 1), (3, 2), (9, 6))): "C9",
}


def name(group):
    return NAMES[profile(group)]


def middle_names(M, reps):
    out = []
    for f in reps:
        g = M.middle(f)
        assert is_associative(g[0], g[1])
        out.append(name(g))
    return sorted(out)


def h2_size(M):
    Z, B = M.cocycles(), M.coboundaries()
    assert len(Z) % len(B) == 0
    return len(Z) // len(B)


# --- grp.extensions.two-cocycle, item 5 : normalised and unnormalised H^2 (instances) ------
def unnormalised_h2(M):
    """|Z^2 / B^2| computed with all functions Q x Q -> A and all functions Q -> A."""
    allpairs = [(x, y) for x in M.Q for y in M.Q]

    def ok(f):
        return all(M.add(M.act(x, f[(y, z)]), f[(x, M.qmul(y, z))]) == M.add(f[(x, y)], f[(M.qmul(x, y), z)])
                   for x, y, z in product(M.Q, repeat=3))
    Z = [f for f in (dict(zip(allpairs, v)) for v in product(M.A, repeat=len(allpairs))) if ok(f)]
    B = set()
    for v in product(M.A, repeat=len(M.Q)):
        c = dict(zip(M.Q, v))
        B.add(tuple(repr(M.sub(M.add(c[x], M.act(x, c[y])), c[M.qmul(x, y)])) for (x, y) in allpairs))
    # every unnormalised cocycle is cohomologous to a normalised one (subtract d of a constant)
    for f in Z:
        a = f[(M.qe, M.qe)]
        g = {(x, y): M.sub(f[(x, y)], M.act(x, a)) for (x, y) in allpairs}
        assert all(g[(M.qe, y)] == M.zero and g[(x, M.qe)] == M.zero for x in M.Q for y in M.Q)
    assert len(Z) % len(B) == 0
    return len(Z) // len(B)


for n, m, u in [(2, 3, 1), (2, 3, 2), (2, 4, 1), (2, 4, 3), (3, 2, 1), (3, 3, 1)]:
    M = cyclic_module(n, m, u)
    assert unnormalised_h2(M) == h2_size(M)
done("grp.extensions.two-cocycle (item 5, instances)")

# --- grp.extensions.pair-carry-and-quaternion-signs ----------------------------------------
# Case 1: Z/100, kernel the multiples of 10, section the digits 0..9.
for x, y in product(range(10), repeat=2):
    f = (x + y - (x + y) % 10) % 100
    assert f == (10 if x + y >= 10 else 0)
    assert f % 10 == 0
assert (7 + 5 - (7 + 5) % 10) == 10 and (3 + 4 - (3 + 4) % 10) == 0

# Case 2: Q8 as 2x2 complex matrices, kernel {1, -1}, section 1, i, j, k.
def mm(p, q):
    return tuple(tuple(sum(p[r][k] * q[k][c] for k in range(2)) for c in range(2)) for r in range(2))


ONE = ((1, 0), (0, 1))
MI = ((1j, 0), (0, -1j))
MJ = ((0, 1), (-1, 0))
MK = mm(MI, MJ)
NEG = lambda p: tuple(tuple(-v for v in row) for row in p)
Q8 = [ONE, MI, MJ, MK, NEG(ONE), NEG(MI), NEG(MJ), NEG(MK)]
assert len(set(Q8)) == 8 and all(mm(p, q) in Q8 for p in Q8 for q in Q8)
section = {"1": ONE, "i": MI, "j": MJ, "k": MK}
labels = list(section)


def bar(p):
    """The coset of p modulo {1, -1}, named by its element in the section."""
    return next(l for l in labels if section[l] in (p, NEG(p)))


signs = {}
for x, y in product(labels, repeat=2):
    prod = mm(section[x], section[y])
    z = bar(prod)
    signs[(x, y)] = 1 if prod == section[z] else -1
expected = {("i", "i"): -1, ("j", "j"): -1, ("k", "k"): -1,
            ("i", "j"): 1, ("j", "k"): 1, ("k", "i"): 1, ("j", "i"): -1, ("k", "j"): -1, ("i", "k"): -1}
for x in labels:
    expected[("1", x)] = expected[(x, "1")] = 1
assert signs == expected
assert signs[("i", "j")] != signs[("j", "i")]
# the quotient is V4 (every element of the quotient squares to 1, and it has order 4)
assert all(bar(mm(section[x], section[x])) == "1" for x in labels)
# associativity constrains the signs: the cocycle identity, multiplicatively, trivial action
qmul_lab = {(x, y): bar(mm(section[x], section[y])) for x, y in product(labels, repeat=2)}
for x, y, z in product(labels, repeat=3):
    assert signs[(y, z)] * signs[(x, qmul_lab[(y, z)])] == signs[(x, y)] * signs[(qmul_lab[(x, y)], z)]
done("grp.extensions.pair-carry-and-quaternion-signs")

# --- grp.extensions.false-any-function-is-a-factor-set -------------------------------------
M = cyclic_module(2, 3, 2)          # C2 inverting C3
f = {(1, 1): 1}
assert not M.is_cocycle(f)
elems, mul, e = M.middle(f)
u = (0, 1)
assert mul(mul(u, u), u) == (1, 1) and mul(u, mul(u, u)) == (2, 1)
assert [a for a in M.A if M.act(1, a) == a] == [0]          # the only fixed element is 0
assert [c[(1, 1)] for c in M.cocycles()] == [0]
done("grp.extensions.false-any-function-is-a-factor-set")

# --- grp.extensions.false-nonzero-factor-set-means-nonsplit --------------------------------
# Z/6 with kernel {0, 2, 4}: section t -> 1 gives f(t,t) = 2, section t -> 3 gives 0.
assert (1 + 1 - 0) % 6 == 2 and (3 + 3 - 0) % 6 == 0
assert {0, 2, 4} == {(2 * k) % 6 for k in range(6)}
assert (3 - 1) % 6 in {0, 2, 4}                          # both sections lie over t
c_t = (1 - 3) % 6                                        # s = c + s'
assert c_t == 4 and (c_t + c_t - 0) % 6 == 2 and (0 + (c_t + c_t)) % 6 == (1 + 1) % 6
M = cyclic_module(2, 3, 1)          # kernel C3 (= 2Z/6, written as Z/3), trivial action
assert len(M.coboundaries()) == 3 and h2_size(M) == 1
# least order: below 6 the only case with both groups non-trivial is C2 by C2, where B^2 = 0
M22 = cyclic_module(2, 2, 1)
assert M22.coboundaries() == [{(1, 1): 0}] and len(M22.cocycles()) == 2
# and order 6 is reached in both shapes: C3 by C2 above; C2 by C3 also has B^2 != 0
assert len(cyclic_module(3, 2, 1).coboundaries()) > 1
done("grp.extensions.false-nonzero-factor-set-means-nonsplit")

# --- grp.extensions.false-classes-count-groups ---------------------------------------------
assert [u for u in (1, 2) if pow(u, 3, 3) == 1] == [1]        # C3 can only act trivially on C3
M33 = cyclic_module(3, 3, 1)
reps = M33.classes()
assert len(reps) == 3 and middle_names(M33, reps) == ["C3xC3", "C9", "C9"]
M = c2_on_v4(False)
reps = M.classes()
assert len(reps) == 4 and middle_names(M, reps) == ["C2^3", "C4xC2", "C4xC2", "C4xC2"]
# least order 8: every (A, Q, action) with |A||Q| < 8 and both non-trivial has |H^2| = number of middle groups
small = [cyclic_module(2, 2, 1), cyclic_module(2, 3, 1), cyclic_module(2, 3, 2), cyclic_module(3, 2, 1)]
for M in small:
    reps = M.classes()
    assert len(reps) == len(set(middle_names(M, reps)))
assert [len(M.classes()) for M in small] == [2, 1, 1, 1]
assert middle_names(small[0], small[0].classes()) == ["C4", "V4"]
# other modules of order 8, for the remark: V4 on C2 (8 classes, 4 groups), C4 on C2
M = v4_on_c2()
reps = M.classes()
assert len(reps) == 8
assert Counter(middle_names(M, reps)) == Counter({"C2^3": 1, "C4xC2": 3, "D4": 3, "Q8": 1})
M = cyclic_module(4, 2, 1)
assert middle_names(M, M.classes()) == ["C4xC2", "C8"]
done("grp.extensions.false-classes-count-groups")

# --- grp.extensions.false-h2-ignores-the-action --------------------------------------------
M = c2_on_v4(True)
reps = M.classes()
assert len(reps) == 1 and middle_names(M, reps) == ["D4"]
assert h2_size(c2_on_v4(False)) == 4
done("grp.extensions.false-h2-ignores-the-action (finite case)")

# --- grp.extensions.eg-inverting-cyclic-index-two -------------------------------------------
for m in range(2, 9):
    M = cyclic_module(2, m, m - 1)
    reps = M.classes()
    assert len(reps) == (2 if m % 2 == 0 else 1)
    invols = []
    for f in reps:
        elems, mul, e = M.middle(f)
        assert is_associative(elems, mul)
        invols.append(sum(1 for g in elems if g != e and mul(g, g) == e))
    # class 0: dihedral, with m involutions outside A (plus one inside when m is even)
    assert invols[0] == m + (1 if m % 2 == 0 else 0)
    if m % 2 == 0:
        # the other class: f(t,t) = m/2, the dicyclic group, with exactly one involution
        assert reps[1][(1, 1)] == m // 2 and invols[1] == 1
done("grp.extensions.eg-inverting-cyclic-index-two (3 <= m <= 8)")

# --- grp.extensions.h2-of-cyclic : instances ------------------------------------------------
def carry(M, n, a):
    return {(i, j): (a if i + j >= n else M.zero) for (i, j) in M.pairs}


def phi(M, n, f):
    total = M.zero
    for k in range(1, n):
        total = M.add(total, M.f(f, k, 1))
    return total


def norm(M, n, b):
    total = M.zero
    for k in range(n):
        total = M.add(total, M.act(k, b))
    return total


instances = [(2, 4, 1), (2, 4, 3), (2, 3, 2), (2, 8, 3), (2, 8, 5), (2, 8, 7), (3, 3, 1), (3, 7, 2),
             (3, 2, 1), (4, 2, 1), (4, 3, 2), (4, 5, 2), (2, 6, 5), (2, 9, 8), (3, 9, 4)]
for n, m, u in instances:
    M = cyclic_module(n, m, u)
    Z, B = M.cocycles(), M.coboundaries()
    fixed = [a for a in M.A if M.act(1, a) == a]
    image = sorted({norm(M, n, b) for b in M.A})
    assert len(Z) // len(B) == len(fixed) // len(image)
    for f in Z:
        assert phi(M, n, f) in fixed
    for c in M.cochains1():
        assert phi(M, n, M.d(c)) == norm(M, n, c[1])
    Bkeys = {M.key(b) for b in B}
    for f in Z:
        assert (M.key(f) in Bkeys) == (phi(M, n, f) in image)
    for a in fixed:
        fa = carry(M, n, a)
        assert M.is_cocycle(fa) and phi(M, n, fa) == a
        for b in fixed:
            assert M.plus(fa, carry(M, n, b)) == carry(M, n, M.add(a, b))
    # every cocycle is cohomologous to the carry cocycle of phi(f)
    for f in Z:
        diff = {p: M.sub(f[p], carry(M, n, phi(M, n, f))[p]) for p in M.pairs}
        assert M.key(diff) in Bkeys
    # a carry cocycle that is not fixed fails the identity (when the action moves something)
    for a in M.A:
        if a not in fixed:
            assert not M.is_cocycle(carry(M, n, a))
# C2 inverting C4 with a = 2 gives Q8
M = cyclic_module(2, 4, 3)
assert name(M.middle(carry(M, 2, 2))) == "Q8" and name(M.middle(carry(M, 2, 0))) == "D4"
done("grp.extensions.h2-of-cyclic (instances)")

# --- x.grp.extensions.factor-sets.01 : two sections of Z/9 over 3Z/9 ------------------------
def factor_set_z(nmod, sec):
    q = len(sec)
    return {(x, y): (sec[x] + sec[y] - sec[(x + y) % q]) % nmod for x in range(q) for y in range(q)}


f1 = factor_set_z(9, [0, 1, 2])
f2 = factor_set_z(9, [0, 4, 2])
assert f1 == {(0, 0): 0, (0, 1): 0, (0, 2): 0, (1, 0): 0, (2, 0): 0, (1, 1): 0, (1, 2): 3, (2, 1): 3, (2, 2): 3}
assert f2 == {(0, 0): 0, (0, 1): 0, (0, 2): 0, (1, 0): 0, (2, 0): 0, (1, 1): 6, (1, 2): 6, (2, 1): 6, (2, 2): 0}
c = {0: 0, 1: 3, 2: 0}
dc = {(x, y): (c[x] + c[y] - c[(x + y) % 3]) % 9 for x in range(3) for y in range(3)}
assert all((f1[p] + dc[p]) % 9 == f2[p] for p in f1)
assert all(v % 3 == 0 for v in list(f1.values()) + list(f2.values()))
assert (f1[(1, 1)] + f1[(2, 1)]) % 9 == 3 and (f2[(1, 1)] + f2[(2, 1)]) % 9 == 3
assert (1 + 1 + 1) % 9 == 3 and (4 + 4 + 4) % 9 == 3 and all((3 * b) % 9 == 0 for b in (0, 3, 6))
done("x.grp.extensions.factor-sets.01")

# --- x.grp.extensions.factor-sets.02 : C2 on C4 and on V4 -----------------------------------
M = cyclic_module(2, 4, 1)
assert middle_names(M, M.classes()) == ["C4xC2", "C8"]
M = cyclic_module(2, 4, 3)
assert middle_names(M, M.classes()) == ["D4", "Q8"]
M = c2_on_v4(False)
assert middle_names(M, M.classes()) == ["C2^3", "C4xC2", "C4xC2", "C4xC2"]
M = c2_on_v4(True)
assert middle_names(M, M.classes()) == ["D4"]
# fixed points and norms quoted in the solution
M = c2_on_v4(True)
assert sorted(a for a in M.A if M.act(1, a) == a) == [(0, 0), (1, 1)]
assert sorted({M.add(b, M.act(1, b)) for b in M.A}) == [(0, 0), (1, 1)]
# Aut(V4) has three elements of order 2, each fixing exactly one non-zero element
V = [(0, 1), (1, 0), (1, 1)]
auts = [dict(zip(V, p)) for p in permutations(V)]
order2 = [a for a in auts if a != dict(zip(V, V)) and all(a[a[v]] == v for v in V)]
assert len(order2) == 3 and all(sum(1 for v in V if a[v] == v) == 1 for a in order2)
done("x.grp.extensions.factor-sets.02")

# --- x.grp.extensions.factor-sets.04 : C2 acting with H^2 = 0 on a group of even order --------
assert h2_size(c2_on_v4(True)) == 1
assert h2_size(cyclic_module(2, 8, 3)) == 1 and h2_size(cyclic_module(2, 8, 5)) == 1
assert h2_size(cyclic_module(2, 4, 1)) == 2 and h2_size(cyclic_module(2, 4, 3)) == 2
assert h2_size(cyclic_module(2, 2, 1)) == 2
assert h2_size(cyclic_module(2, 8, 1)) == 2 and h2_size(cyclic_module(2, 8, 7)) == 2
done("x.grp.extensions.factor-sets.04")

# --- x.grp.extensions.factor-sets.06 : the flawed check (C2 inverting C4, f(t,t) = 1) -------
M = cyclic_module(2, 4, 3)
assert not M.is_cocycle({(1, 1): 1})
elems, mul, e = M.middle({(1, 1): 1})
assert not is_associative(elems, mul)
assert M.act(1, 1) == 3
done("x.grp.extensions.factor-sets.06")

# --- x.grp.extensions.factor-sets.08 : adding the C9 classes -------------------------------
M = cyclic_module(3, 3, 1)
f1, f2 = carry(M, 3, 1), carry(M, 3, 2)
assert M.plus(f1, f2) == carry(M, 3, 0)
assert name(M.middle(M.plus(f1, f1))) == "C9" and M.plus(f1, f1) == f2
assert name(M.middle(f1)) == "C9" and name(M.middle(f2)) == "C9" and name(M.middle(carry(M, 3, 0))) == "C3xC3"
for p in (2, 3):
    Mp = cyclic_module(p, p, 1)
    assert h2_size(Mp) == p
    assert all(Mp.plus(carry(Mp, p, a), carry(Mp, p, b)) == carry(Mp, p, (a + b) % p) for a in range(p) for b in range(p))
done("x.grp.extensions.factor-sets.08")

# --- x.grp.extensions.factor-sets.10 : no symmetric cocycle in the class of Q8 -------------
M = v4_on_c2()
# label the quotient of Q8: 1 -> 0, i -> 1, j -> 2, k -> 3 (xor is the product of V4)
lab = {"1": 0, "i": 1, "j": 2, "k": 3}
assert all(lab[qmul_lab[(x, y)]] == lab[x] ^ lab[y] for x, y in product(labels, repeat=2))
fq8 = {(lab[x], lab[y]): (0 if signs[(x, y)] == 1 else 1) for x, y in product(labels[1:], repeat=2)}
assert M.is_cocycle(fq8) and name(M.middle(fq8)) == "Q8"
cls = [M.plus(fq8, b) for b in M.coboundaries()]
assert len(cls) == 2
assert all(any(g[(x, y)] != g[(y, x)] for (x, y) in M.pairs) for g in cls)
for b in M.coboundaries():
    assert all(b[(x, y)] == b[(y, x)] for (x, y) in M.pairs)
done("x.grp.extensions.factor-sets.10")

# --- x.grp.extensions.factor-sets.11 : f(x, x^-1) and f(x^-1, x) -----------------------------
M = cyclic_module(3, 7, 2)
c = {0: 0, 1: 1, 2: 0}
b = M.d(c)
assert M.is_cocycle(b) and b[(1, 2)] == 1 and b[(2, 1)] == 4
for f in M.cocycles():
    for x in (1, 2):
        assert f[(x, 3 - x)] == M.act(x, f[(3 - x, x)])
done("x.grp.extensions.factor-sets.11")

# --- x.grp.extensions.factor-sets.12 : Z by C_n with trivial action ---------------------------
for k in range(6):
    snf = smith_normal_form(Matrix([[k, -6]]), domain=ZZ)
    assert abs(snf[0, 0]) == gcd(k, 6) and snf[0, 1] == 0
assert [gcd(k, 6) for k in range(6)] == [6, 1, 2, 3, 2, 1]
done("x.grp.extensions.factor-sets.12 (arithmetic only)")

# --- x.grp.extensions.factor-sets.13 : |A^Q / N(A)| = |ker N / (t-1)A| (instances) --------
for n, m, u in instances:
    M = cyclic_module(n, m, u)
    fixed = [a for a in M.A if M.act(1, a) == a]
    image = {norm(M, n, b) for b in M.A}
    kerN = [a for a in M.A if norm(M, n, a) == 0]
    tminus = {M.sub(M.act(1, a), a) for a in M.A}
    assert len(fixed) // len(image) == len(kerN) // len(tminus)
    assert len(fixed) % len(image) == 0 and len(kerN) % len(tminus) == 0
done("x.grp.extensions.factor-sets.13 (instances)")

# --- x.grp.extensions.factor-sets.14 : order 16 with a cyclic subgroup of order 8 -----------
types = {}
for u in (1, 3, 5, 7):
    M = cyclic_module(2, 8, u)
    reps = M.classes()
    for f in reps:
        elems, mul, e = M.middle(f)
        assert len(elems) == 16 and is_associative(elems, mul)
        inv = sum(1 for g in elems if g != e and mul(g, g) == e)
        ab = is_abelian(elems, mul)
        mx = max(order(g, mul, e) for g in elems)
        types[(u, f[(1, 1)])] = (ab, inv, mx)
assert types == {
    (1, 0): (True, 3, 8),    # C8 x C2
    (1, 1): (True, 1, 16),   # C16
    (7, 0): (False, 9, 8),   # D8
    (7, 4): (False, 1, 8),   # Q16
    (3, 0): (False, 5, 8),   # SD16
    (5, 0): (False, 3, 8),   # M16
}
assert len(set(types.values())) == 6
assert len(set((ab, inv) for ab, inv, mx in types.values())) == 6
assert sorted(u for u in range(8) if gcd(u, 8) == 1 and (u * u) % 8 == 1) == [1, 3, 5, 7]
done("x.grp.extensions.factor-sets.14")

# --- x.grp.extensions.factor-sets.15 : every extension of C3 by C4 splits -------------------
assert h2_size(cyclic_module(4, 3, 1)) == 1
assert h2_size(cyclic_module(4, 3, 2)) == 1
for u in (1, 2):
    M = cyclic_module(4, 3, u)
    elems, mul, e = M.middle({p: 0 for p in M.pairs})
    orders = Counter(order(g, mul, e) for g in elems)
    if u == 1:
        assert is_abelian(elems, mul) and orders[12] == 4               # C12
    else:
        assert not is_abelian(elems, mul) and orders[2] == 1            # dicyclic of order 12
        assert orders == Counter({1: 1, 2: 1, 3: 2, 4: 6, 6: 2})
done("x.grp.extensions.factor-sets.15")
