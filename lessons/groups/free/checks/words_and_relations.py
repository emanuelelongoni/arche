"""Checks of the concrete claims in 01-words-and-relations.md.

Run from the cluster directory: python3 checks/words_and_relations.py
Needs sympy (pip install sympy) for coset enumeration of small presentations.
Maps and permutations compose right to left, as in the lesson: (f g)(x) = f(g(x)).
"""
from itertools import combinations, permutations, product
from math import gcd

from sympy.combinatorics.fp_groups import FpGroup
from sympy.combinatorics.free_groups import free_group


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------
# Finite groups as lists of elements with a multiplication


class Group:
    """The closure of `gens` under `mul`; elements must be hashable."""

    def __init__(self, gens, mul, identity):
        self.mul, self.e = mul, identity
        elts, frontier = [identity], [identity]
        seen = {identity}
        while frontier:
            x = frontier.pop()
            for g in gens:
                y = mul(g, x)
                if y not in seen:
                    seen.add(y)
                    elts.append(y)
                    frontier.append(y)
        self.elts = elts

    def __len__(self):
        return len(self.elts)

    def power(self, x, k):
        assert k >= 0
        out = self.e
        for _ in range(k):
            out = self.mul(out, x)
        return out

    def inv(self, x):
        return next(y for y in self.elts if self.mul(x, y) == self.e)

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(y, x), k + 1
        return k

    def generated(self, xs):
        return Group(list(xs) or [self.e], self.mul, self.e)

    def generates(self, xs):
        return len(self.generated(xs)) == len(self)

    def abelian(self):
        return all(self.mul(x, y) == self.mul(y, x) for x in self.elts for y in self.elts)

    def invariant(self):
        """Order, commutativity and the multiset of element orders."""
        return (len(self), self.abelian(), tuple(sorted(self.order(x) for x in self.elts)))


def compose(p, q):
    return tuple(p[i] for i in q)


def perm_group(n, *cycle_lists):
    gens = []
    for cycles in cycle_lists:
        img = list(range(n))
        for c in cycles:
            for i, x in enumerate(c):
                img[x] = c[(i + 1) % len(c)]
        gens.append(tuple(img))
    return Group(gens, compose, tuple(range(n)))


def mat_mul(m, n):
    (a, b), (c, d) = m
    (p, q), (r, s) = n
    return ((a * p + b * r, a * q + b * s), (c * p + d * r, c * q + d * s))


def neg(m):
    return tuple(tuple(-x for x in row) for row in m)


I2 = ((1, 0), (0, 1))
A = ((1j, 0), (0, -1j))
B = ((0, 1), (-1, 0))
C = ((0, 1j), (1j, 0))
Q = Group([A, B], mat_mul, I2)

# every group of order at most 8, up to isomorphism
SMALL = {
    "C1": perm_group(1),
    "C2": perm_group(2, [[0, 1]]),
    "C3": perm_group(3, [[0, 1, 2]]),
    "C4": perm_group(4, [[0, 1, 2, 3]]),
    "V4": perm_group(4, [[0, 1], [2, 3]], [[0, 2], [1, 3]]),
    "C5": perm_group(5, [[0, 1, 2, 3, 4]]),
    "C6": perm_group(6, [[0, 1, 2, 3, 4, 5]]),
    "S3": perm_group(3, [[0, 1, 2]], [[0, 1]]),
    "C7": perm_group(7, [list(range(7))]),
    "C8": perm_group(8, [list(range(8))]),
    "C4xC2": perm_group(6, [[0, 1, 2, 3]], [[4, 5]]),
    "C2^3": perm_group(6, [[0, 1]], [[2, 3]], [[4, 5]]),
    "D4": perm_group(4, [[0, 1, 2, 3]], [[1, 3]]),
    "Q8": Q,
}
assert [len(G) for G in SMALL.values()] == [1, 2, 3, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 8]
assert len({G.invariant() for G in SMALL.values()}) == len(SMALL)   # pairwise non-isomorphic


def fitting(k, condition, order=None, groups=SMALL):
    """Names of the groups with a generating k-tuple satisfying `condition(G, tuple)`."""
    out = []
    for name, G in groups.items():
        if order is not None and len(G) != order:
            continue
        if any(condition(G, xs) and G.generates(xs) for xs in product(G.elts, repeat=k)):
            out.append(name)
    return out


def word(G, *factors):
    """Product of (element, exponent) pairs, read left to right; negative exponents allowed."""
    out = G.e
    for x, k in factors:
        y = G.power(x, abs(k)) if k >= 0 else G.power(G.inv(x), -k)
        out = G.mul(out, y)
    return out


def fp_order(gens, rels_of):
    F, *xs = free_group(gens)
    return FpGroup(F, rels_of(*xs)).order()


def metacyclic(m, n, t):
    """Z/m x Z/n with (i, j)(k, l) = (i + t^j k, j + l): the product rule of the theorem."""
    def mul(x, y):
        (i, j), (k, l) = x, y
        return ((i + pow(t, j, m) * k) % m, (j + l) % n)
    return mul


def maps_of_pairs(m, n, t):
    """The maps alpha (x, y) -> (x + 1, y) and beta (x, y) -> (t x, y + 1) on Z/m x Z/n, as tuples."""
    pts = [(x, y) for x in range(m) for y in range(n)]
    idx = {p: i for i, p in enumerate(pts)}
    alpha = tuple(idx[((x + 1) % m, y)] for (x, y) in pts)
    beta = tuple(idx[((t * x) % m, (y + 1) % n)] for (x, y) in pts)
    return Group([alpha, beta], compose, tuple(range(len(pts)))), alpha, beta, pts, idx


# ---------------------------------------------------------------------------
# grp.free.pair-square-and-collapse
D4 = SMALL["D4"]
r = (1, 2, 3, 0)          # corner i goes to i + 1: the quarter turn
s = (0, 3, 2, 1)          # fixes corners 0 and 2: reflection in a diagonal
G = Group([r, s], compose, D4.e)
assert len(G) == 8
assert G.power(r, 4) == G.e and G.power(s, 2) == G.e
assert G.mul(s, r) == G.mul(G.inv(r), s)
forms = {G.mul(G.power(r, i), G.power(s, j)) for i in range(4) for j in range(2)}
assert len(forms) == 8
# the second recipe: nine forms a^i b^j, but 2^3 = 8 is not 1 mod 3, and the group specified has order 3
assert pow(2, 3, 3) == 2 and fp_order("a b", lambda a, b: [a**3, b**3, b * a * b**-1 * a**-2]) == 3
assert fitting(2, lambda H, x: H.power(x[0], 3) == H.e and H.power(x[1], 3) == H.e
               and H.mul(x[1], x[0]) == H.mul(H.power(x[0], 2), x[1])) == ["C1", "C3"]
# Case 1 bounds every group satisfying the rules by 8; V4, C2 and C1 satisfy them too, and nothing else of order <= 8
assert fitting(2, lambda H, x: H.power(x[0], 4) == H.e and H.power(x[1], 2) == H.e
               and H.mul(x[1], x[0]) == H.mul(H.inv(x[0]), x[1])) == ["C1", "C2", "V4", "D4"]
v4 = SMALL["V4"]
rv, sv = v4.elts[1], v4.elts[2]
assert rv != sv and v4.e not in (rv, sv) and v4.generates([rv, sv])
c2 = SMALL["C2"]
xc = c2.elts[1]
assert xc != c2.e and c2.power(xc, 4) == c2.e and c2.mul(xc, xc) == c2.mul(c2.inv(xc), xc) and c2.generates([xc, xc])
assert v4.power(rv, 4) == v4.e and v4.power(sv, 2) == v4.e and v4.mul(sv, rv) == v4.mul(v4.inv(rv), sv)
done("grp.free.pair-square-and-collapse")

# ---------------------------------------------------------------------------
# grp.free.metacyclic-by-generators (instances only): for m <= 9, n <= 4 and every t mod m,
# the rule is associative with the stated identity exactly when t^n = 1 mod m, the maps of pairs
# generate a group of order m n then, and the order of the group specified is n gcd(m, t^n - 1).
for m in range(1, 10):
    for n in range(1, 5):
        for t in range(m):
            ok = pow(t, n, m) == 1 % m
            if ok:
                mul = metacyclic(m, n, t)
                M = [(i, j) for i in range(m) for j in range(n)]
                assert all(mul(mul(x, y), z) == mul(x, mul(y, z)) for x in M for y in M for z in M)
                H, alpha, beta, pts, idx = maps_of_pairs(m, n, t)
                assert len(H) == m * n
                assert len({H.mul(H.power(alpha, i), H.power(beta, j)) for i in range(m) for j in range(n)}) == m * n
                assert H.mul(H.mul(beta, alpha), H.inv(beta)) == H.power(alpha, t % m if m > 1 else 0)
            if m * n <= 24:
                d = gcd(m, t ** n - 1)
                assert fp_order("a b", lambda a, b: [a**m, b**n, b * a * b**-1 * a**-t]) == n * d
# the remark: Q8 is not of the form with n = 2; -I is its only involution, every other element but I squares to -I,
# and no pair a, b in Q with b^2 = e generates Q
assert [x for x in Q.elts if Q.order(x) == 2] == [Q.power(A, 2)]
assert all(Q.power(x, 2) == Q.power(A, 2) for x in Q.elts if x not in (I2, Q.power(A, 2)))
assert not any(Q.power(b, 2) == I2 and Q.generates([a, b]) for a in Q.elts for b in Q.elts)
done("grp.free.metacyclic-by-generators (instances for m <= 9, n <= 4 only)")

# ---------------------------------------------------------------------------
# grp.free.eg-d4-by-its-rule: the table from the rule matches the square, and the template
# [r, s | |G| = 8, |r| = 4, |s| = 2, s r = r^3 s] is fitted by D4 alone among the groups of order 8.
def d4_rule(x, y):
    (i, j), (k, l) = x, y
    return ((i + (-1) ** j * k) % 4, (j + l) % 2)


val = lambda ij: G.mul(G.power(r, ij[0]), G.power(s, ij[1]))
pairs = [(i, j) for i in range(4) for j in range(2)]
assert all(val(d4_rule(x, y)) == G.mul(val(x), val(y)) for x in pairs for y in pairs)
assert G.mul(G.mul(s, r), G.inv(s)) == G.inv(r)
cond = lambda H, x: (H.order(x[0]) == 4 and H.order(x[1]) == 2
                     and H.mul(x[1], x[0]) == H.mul(H.power(x[0], 3), x[1]))
assert fitting(2, cond, order=8) == ["D4"]
assert pow(3, 2, 4) == 1
assert all(G.order(val((i, 1))) == 2 for i in range(4))     # every r^i s has order 2
# the r, s of the pair: r = (1 2 3 4), s = (2 4) (corners 0-indexed), orders 4 and 2, generating all 8 symmetries
assert r == (1, 2, 3, 0) and s == (0, 3, 2, 1) and G.order(r) == 4 and G.order(s) == 2 and len(G) == 8
assert d4_rule((1, 1), (1, 1)) == (0, 0) and d4_rule((2, 1), (1, 0)) == (1, 1)
done("grp.free.eg-d4-by-its-rule")

# ---------------------------------------------------------------------------
# grp.free.eg-orders-21-and-20
for m, n in ((7, 3), (5, 4)):
    assert pow(2, n, m) == 1
    H, alpha, beta, pts, idx = maps_of_pairs(m, n, 2)
    assert len(H) == m * n and not H.abelian()
    assert H.order(alpha) == m and H.order(beta) == n
    assert H.mul(H.mul(beta, alpha), H.inv(beta)) == H.power(alpha, 2)
    # alpha^i beta^j sends (0, 0) to (i, j)
    for i in range(m):
        for j in range(n):
            assert H.mul(H.power(alpha, i), H.power(beta, j))[idx[(0, 0)]] == idx[(i, j)]
    assert fp_order("a b", lambda a, b: [a**m, b**n, b * a * b**-1 * a**-2]) == m * n
# beta^2 (x, y) = (4x, y + 2) for m = 7, n = 3; the order-20 group: beta^2 (x, y) = (4x, y + 2) = (-x, y + 2)
H, alpha, beta, pts, idx = maps_of_pairs(5, 4, 2)
b2 = H.power(beta, 2)
binv = H.inv(beta)
assert all(pts[binv[idx[(x, y)]]] == ((3 * x) % 5, (y - 1) % 4) for (x, y) in pts)   # beta^-1 (x, y) = (3x, y - 1)
assert H.power(alpha, 5) == H.e and H.mul(H.mul(beta, alpha), binv) == H.power(alpha, 2)
assert set(H.elts) == {H.mul(H.power(alpha, i), H.power(beta, j)) for i in range(5) for j in range(4)}
assert all(pts[b2[idx[(x, y)]]] == ((-x) % 5, (y + 2) % 4) for (x, y) in pts)
# alpha^i beta^j sends (x, y) to (2^j x + i, y + j); the first coordinate gives the 20 maps x -> u x + c, u != 0
first = {}
for i in range(5):
    for j in range(4):
        g = H.mul(H.power(alpha, i), H.power(beta, j))
        assert all(pts[g[idx[(x, y)]]] == ((2 ** j * x + i) % 5, (y + j) % 4) for (x, y) in pts)
        first[(i, j)] = tuple((2 ** j * x + i) % 5 for x in range(5))
assert set(first.values()) == {tuple((u * x + c) % 5 for x in range(5)) for u in range(1, 5) for c in range(5)}
assert len(set(first.values())) == 20 and sorted(pow(2, j, 5) for j in range(4)) == [1, 2, 3, 4]
# reading off the first coordinate respects composition
for g1 in H.elts:
    for g2 in H.elts:
        f = lambda g: tuple(pts[g[idx[(x, 0)]]][0] for x in range(5))
        assert f(H.mul(g1, g2)) == tuple(f(g1)[f(g2)[x]] for x in range(5))
done("grp.free.eg-orders-21-and-20")

# ---------------------------------------------------------------------------
# grp.free.eg-templates-of-order-four
v4_exact = lambda H, x: H.order(x[0]) == 2 and H.order(x[1]) == 2 and H.mul(*x) == H.mul(x[1], x[0])
v4_eqs = lambda H, x: (H.power(x[0], 2) == H.e and H.power(x[1], 2) == H.e and H.mul(*x) == H.mul(x[1], x[0]))
assert fitting(2, v4_exact, order=4) == ["V4"] and fitting(2, v4_eqs, order=4) == ["V4"]
assert fitting(2, v4_eqs) == ["C1", "C2", "V4"]       # the order condition dropped
assert fitting(1, lambda H, x: H.power(x[0], 4) == H.e) == ["C1", "C2", "C4"]
done("grp.free.eg-templates-of-order-four")

# ---------------------------------------------------------------------------
# grp.free.eg-collapsing-templates
# [a, b | |a| = 2, |b| = 3, a^4 = b^2, b a = a b] is inconsistent; [a, b | a^2 = e, b^3 = e, a = b^2] is trivial
assert fitting(2, lambda H, x: H.order(x[0]) == 2 and H.order(x[1]) == 3
               and H.power(x[0], 4) == H.power(x[1], 2) and H.mul(*x) == H.mul(x[1], x[0])) == []
assert fitting(2, lambda H, x: H.power(x[0], 2) == H.e and H.power(x[1], 3) == H.e
               and x[0] == H.power(x[1], 2)) == ["C1"]
assert fp_order("a b", lambda a, b: [a**2, b**3, a * b**-2]) == 1
# the groups above have order at most 6 (a, b are in <b>, of order dividing 3), so the search is complete
done("grp.free.eg-collapsing-templates")

# ---------------------------------------------------------------------------
# grp.free.eg-q8-from-a-template
assert mat_mul(A, A) == mat_mul(B, B) == mat_mul(C, C) == neg(I2)
assert mat_mul(A, B) == C and mat_mul(mat_mul(A, B), C) == neg(I2)
assert len(Q) == 8 and set(Q.elts) == {I2, neg(I2), A, neg(A), B, neg(B), C, neg(C)}
q8_cond = lambda H, x: (H.power(x[0], 2) == H.power(x[1], 2) == H.power(x[2], 2)
                        == H.mul(H.mul(x[0], x[1]), x[2]))
assert fitting(3, q8_cond, order=8) == ["Q8"]
# without the order condition: Q8, V4, C2, C1 (every group fitting has order at most 8)
assert fitting(3, q8_cond) == ["C1", "C2", "V4", "Q8"]
assert fp_order("a b", lambda a, b: [a**2 * b**-2, a**2 * (a * b)**-2]) == 8


# the product rule (a^i b^j)(a^k b^l) = a^(i + (-1)^j k + 2 j l) b^(j + l mod 2), for i, k mod 4 and j, l in {0, 1}
def q8_rule(x, y):
    (i, j), (k, l) = x, y
    return ((i + (-1) ** j * k + 2 * j * l) % 4, (j + l) % 2)


qval = lambda ij: Q.mul(Q.power(A, ij[0]), Q.power(B, ij[1]))
qpairs = [(i, j) for i in range(4) for j in range(2)]
assert len({qval(x) for x in qpairs}) == 8
assert all(qval(q8_rule(x, y)) == Q.mul(qval(x), qval(y)) for x in qpairs for y in qpairs)
# the rule without the correction 2 j l is wrong: it fails exactly when j = l = 1
wrong = lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % 4, (x[1] + y[1]) % 2)
assert {(x[1], y[1]) for x in qpairs for y in qpairs if qval(wrong(x, y)) != Q.mul(qval(x), qval(y))} == {(1, 1)}
# z = -I: z^2 = e and z x = x^3 = x^-1 for x = A, B, C; b a = a^3 b
z = neg(I2)
assert Q.mul(z, z) == I2 and all(Q.mul(z, x) == Q.power(x, 3) == Q.inv(x) for x in (A, B, C))
assert Q.mul(B, A) == Q.mul(Q.power(A, 3), B)
done("grp.free.eg-q8-from-a-template")

# ---------------------------------------------------------------------------
# grp.free.eg-what-a-template-allows
# [a, b | a^3 = b, b^2 = e]: the fitting groups are cyclic of order dividing 6 (so the search is complete)
assert fitting(2, lambda H, x: H.power(x[0], 3) == x[1] and H.power(x[1], 2) == H.e) == ["C1", "C2", "C3", "C6"]
assert all(H.power(x, 6) == H.e for H in SMALL.values() for x in H.elts
           if H.power(H.power(x, 3), 2) == H.e)
# a = b is allowed in [a, b | a^4 = e, b^4 = e, a b = b a]: C1, C2, C4 fit with a = b a generator
for name in ("C1", "C2", "C4"):
    H = SMALL[name]
    assert any(H.power(x, 4) == H.e and H.generates([x]) for x in H.elts)
done("grp.free.eg-what-a-template-allows (the first list; the list of six is checked with Exercise 16)")

# ---------------------------------------------------------------------------
# grp.free.eg-z-squared: instances
vals = {(m_, n_) for m_ in range(-5, 6) for n_ in range(-5, 6)}
assert len(vals) == 121
done("grp.free.eg-z-squared (instances only)")

# ---------------------------------------------------------------------------
# grp.free.eg-two-reflections-of-the-line: the alternating words of length < 12 have different values.
def aff(p, q):
    """(p q)(x) = p(q(x)) for affine maps x -> a x + b stored as (a, b)."""
    return (p[0] * q[0], p[0] * q[1] + p[1])


S_MAP, T_MAP, ID = (-1, 0), (-1, 1), (1, 0)
alts = set()
for length in range(12):
    for first in (S_MAP, T_MAP):
        w, cur = ID, first
        letters = []
        for k in range(length):
            letters.append(cur)
            cur = T_MAP if cur == S_MAP else S_MAP
        for x in letters:
            w = aff(w, x)
        alts.add((length, first, w))
values = {}
for length, first, w in alts:
    key = (length, first) if length else (0, None)
    values[key] = w
assert len(set(values.values())) == len(values)
assert aff(S_MAP, T_MAP) == (1, -1) and aff(T_MAP, S_MAP) == (1, 1)
done("grp.free.eg-two-reflections-of-the-line (words of length below 12 only)")

# ---------------------------------------------------------------------------
# Tables


def is_assoc(T):
    n = len(T)
    return all(T[T[x][y]][z] == T[x][T[y][z]] for x in range(n) for y in range(n) for z in range(n))


def reduced_latin(n):
    T = [[None] * n for _ in range(n)]
    for i in range(n):
        T[0][i] = T[i][0] = i
    cells = [(i, j) for i in range(1, n) for j in range(1, n)]
    out = []

    def rec(k):
        if k == len(cells):
            out.append(tuple(tuple(row) for row in T))
            return
        i, j = cells[k]
        for v in range(n):
            if v in T[i][:j] or any(T[q][j] == v for q in range(i)):
                continue
            T[i][j] = v
            rec(k + 1)
            T[i][j] = None

    rec(0)
    return out


def rows(T):
    n = len(T)
    return {tuple(T[a][x] for x in range(n)) for a in range(n)}


# grp.free.false-latin-square-with-identity-is-a-group
W5 = ((0, 1, 2, 3, 4), (1, 0, 3, 4, 2), (2, 3, 4, 0, 1), (3, 4, 1, 2, 0), (4, 2, 0, 1, 3))
assert all(sorted(row) == list(range(5)) for row in W5) and all(sorted(col) == list(range(5)) for col in zip(*W5))
assert W5[0] == tuple(range(5)) and tuple(r_[0] for r_ in W5) == tuple(range(5))
assert W5[W5[1][1]][2] == 2 and W5[1][W5[1][2]] == 4
assert W5[1][1] == 0                                # 1 would have order 2 in a group of order 5
row1 = W5[1]
assert tuple(row1[row1[x]] for x in range(5)) == (0, 1, 4, 2, 3) and (0, 1, 4, 2, 3) not in rows(W5)
counts = [(len(reduced_latin(n)), sum(map(is_assoc, reduced_latin(n)))) for n in range(1, 6)]
assert counts == [(1, 1), (1, 1), (1, 1), (4, 4), (56, 6)]   # every one of order <= 4 is a group table
assert W5 in reduced_latin(5) and not is_assoc(W5)
done("grp.free.false-latin-square-with-identity-is-a-group")

# grp.free.false-identity-and-inverses-suffice: e, a, b = 0, 1, 2 with a a = e, b b = e, a b = b a = a
T3 = ((0, 1, 2), (1, 0, 1), (2, 1, 0))
assert all(T3[x][y] == T3[y][x] for x in range(3) for y in range(3))
assert all(any(T3[x][y] == 0 == T3[y][x] for y in range(3)) for x in range(3))
assert T3[T3[1][1]][2] == 2 and T3[1][T3[1][2]] == 0
done("grp.free.false-identity-and-inverses-suffice")

# grp.free.false-count-of-normal-forms-is-the-order: 2^3 = 8, so a = a^8; a^7 = e and a^3 = e give a = e
assert 2 ** 3 == 8 and gcd(7, 3) == 1
assert fp_order("a b", lambda a, b: [a**3, b**3, b * a * b**-1 * a**-2]) == 3
done("grp.free.false-count-of-normal-forms-is-the-order")

# grp.free.false-relation-exponent-is-the-order: a = a^4, so a^3 = e, and gcd(3, 5) = 1 gives a = e
assert 2 ** 2 == 4 and gcd(3, 5) == 1
assert fp_order("a b", lambda a, b: [a**5, b**2, b * a * b**-1 * a**-2]) == 2
assert fitting(2, lambda H, x: H.power(x[0], 5) == H.e and H.power(x[1], 2) == H.e
               and H.mul(H.mul(x[1], x[0]), H.inv(x[1])) == H.power(x[0], 2)) == ["C1", "C2"]
done("grp.free.false-relation-exponent-is-the-order")

# grp.free.false-same-relations-same-group
klein = lambda H, x: (H.power(x[0], 2) == H.e and H.power(x[1], 2) == H.e and H.power(H.mul(*x), 2) == H.e)
assert fitting(2, klein) == ["C1", "C2", "V4"]
done("grp.free.false-same-relations-same-group")

# grp.free.false-order-condition-is-redundant (the same search as for the templates of order four)
assert fitting(2, v4_eqs, order=4) == ["V4"] and fitting(2, v4_eqs) == ["C1", "C2", "V4"]
done("grp.free.false-order-condition-is-redundant")

# ---------------------------------------------------------------------------
# Exercises

# x.grp.free.words-and-relations.01: D5 with r^5 = s^2 = e, s r = r^-1 s
D5 = perm_group(5, [[0, 1, 2, 3, 4]], [[1, 4], [2, 3]])
r5, s5 = (1, 2, 3, 4, 0), (0, 4, 3, 2, 1)
assert len(D5) == 10 and len(Group([r5, s5], compose, D5.e)) == 10 and D5.mul(s5, r5) == D5.mul(D5.inv(r5), s5)
P = lambda i, j=0: D5.mul(D5.power(r5, i), D5.power(s5, j))
assert D5.mul(P(2, 1), P(3, 1)) == P(4)
assert word(D5, (s5, 1), (r5, 3), (s5, 1), (r5, 1)) == P(3)
assert D5.inv(word(D5, (r5, 1), (s5, 1), (r5, 2))) == P(4, 1) == word(D5, (r5, 1), (s5, 1), (r5, 2))
done("x.grp.free.words-and-relations.01")

# x.grp.free.words-and-relations.02 and .03: cyclic templates, instances m, n <= 12
for m in range(1, 13):
    cyc = {d: perm_group(d, [list(range(d))]) for d in range(1, 13)}
    fit = [d for d, H in cyc.items() if any(H.power(x, m) == H.e and H.generates([x]) for x in H.elts)]
    assert fit == [d for d in range(1, 13) if m % d == 0]
    for n in range(1, 13):
        fit = [d for d, H in cyc.items() if any(H.order(x) == m and H.power(x, n) == H.e and H.generates([x])
                                               for x in H.elts)]
        assert fit == ([m] if n % m == 0 else [])
done("x.grp.free.words-and-relations.02 (instances m <= 12)")
done("x.grp.free.words-and-relations.03 (instances m, n <= 12)")

# x.grp.free.words-and-relations.04: no group of order 6 fits; 3 / gcd(3, 2) = 3
assert fitting(2, lambda H, x: H.power(x[0], 2) == H.e and H.power(x[1], 3) == H.e
               and x[0] == H.power(x[1], 2), order=6) == []
assert 3 // gcd(3, 2) == 3
done("x.grp.free.words-and-relations.04")

# x.grp.free.words-and-relations.05: [a, b | |a| = 2, b^2 = e, a b = b a] -> C2 and V4
ex5 = lambda H, x: H.order(x[0]) == 2 and H.power(x[1], 2) == H.e and H.mul(*x) == H.mul(x[1], x[0])
assert fitting(2, ex5) == ["C2", "V4"]
C2g = SMALL["C2"]
t2 = C2g.elts[1]
assert ex5(C2g, (t2, C2g.e)) and ex5(C2g, (t2, t2))
done("x.grp.free.words-and-relations.05")

# x.grp.free.words-and-relations.06: which assignments of A, B, C to (a, b, c) fit
good = [p for p in permutations((A, B, C)) if mat_mul(p[0], p[0]) == mat_mul(p[1], p[1]) == mat_mul(p[2], p[2])
        == mat_mul(mat_mul(p[0], p[1]), p[2])]
assert good == [(A, B, C), (B, C, A), (C, A, B)]
assert all(mat_mul(mat_mul(*p[:2]), p[2]) == I2 for p in permutations((A, B, C)) if p not in good)
assert mat_mul(B, C) == A and mat_mul(C, A) == B
done("x.grp.free.words-and-relations.06")

# x.grp.free.words-and-relations.07: orders in D6 and in the quaternion template
D6 = perm_group(6, [list(range(6))], [[1, 5], [2, 4]])
r6, s6 = (1, 2, 3, 4, 5, 0), (0, 5, 4, 3, 2, 1)
assert D6.mul(s6, r6) == D6.mul(D6.inv(r6), s6)
assert D6.order(D6.mul(D6.power(r6, 2), s6)) == 2 and D6.order(D6.mul(r6, s6)) == 2
assert D6.order(D6.power(r6, 2)) == 3 and D6.order(D6.power(r6, 4)) == 3 and D6.order(D6.power(r6, 3)) == 2
assert Q.order(mat_mul(A, B)) == 4 and Q.order(mat_mul(Q.power(A, 2), B)) == 4
assert Q.order(Q.power(A, 2)) == 2
done("x.grp.free.words-and-relations.07")

# x.grp.free.words-and-relations.08 (b): the table on e, a, b = 0, 1, 2 with a a = b, a b = b a = e, b b = e
T8 = ((0, 1, 2), (1, 2, 0), (2, 0, 0))
assert T8[1][1] == 2      # a generates
assert T8[T8[1][1]][1] == T8[1][T8[1][1]]             # the only triple of generators associates
assert T8[T8[1][2]][2] == 2 and T8[1][T8[2][2]] == 1  # (a b) b = b but a (b b) = a
# (a): the only Latin square with identity of order 3 is a group table
assert len(reduced_latin(3)) == 1 and is_assoc(reduced_latin(3)[0])
done("x.grp.free.words-and-relations.08")

# x.grp.free.words-and-relations.09: tables with identity and two-sided inverses of orders 1 and 2 are associative
for n in (1, 2):
    for fill in product(range(n), repeat=(n - 1) ** 2):
        T = [[0] * n for _ in range(n)]
        for i in range(n):
            T[0][i] = T[i][0] = i
        for k, (i, j) in enumerate((i, j) for i in range(1, n) for j in range(1, n)):
            T[i][j] = fill[k]
        if all(any(T[x][y] == 0 == T[y][x] for y in range(n)) for x in range(n)):
            assert is_assoc(T)
assert not is_assoc(T3)
done("x.grp.free.words-and-relations.09")

# x.grp.free.words-and-relations.10: beta^2 is not the identity when m = 5, n = 2, t = 2; <alpha, beta> has 20 elements
assert pow(2, 2, 5) == 4 != 1 and (2 * 3) % 5 == 1
H, alpha, beta, pts, idx = maps_of_pairs(5, 2, 2)
assert H.order(beta) == 4 and H.power(alpha, 5) == H.e
assert H.mul(H.mul(beta, alpha), H.inv(beta)) == H.power(alpha, 2)           # step (4) is right
assert all(pts[H.power(beta, 2)[idx[(x, y)]]] == ((4 * x) % 5, y) for (x, y) in pts)
assert len({H.mul(H.power(alpha, i), H.power(beta, j)) for i in range(5) for j in range(2)}) == 10
assert len(H) == 20
assert H.order(alpha) == 5 and H.power(beta, 4) == H.e
assert all(H.power(beta, k)[idx[(1, 0)]] != idx[(1, 0)] for k in (1, 2, 3))   # beta^k moves (1, 0) for 0 < k < 4
assert len({H.mul(H.power(alpha, i), H.power(beta, j)) for i in range(5) for j in range(4)}) == 20
done("x.grp.free.words-and-relations.10")

# x.grp.free.words-and-relations.16: the groups fitting [a, b | a^4 = e, b^4 = e, a b = b a]
Z4x4 = [(i, j) for i in range(4) for j in range(4)]
add = lambda x, y: ((x[0] + y[0]) % 4, (x[1] + y[1]) % 4)
subgroups = set()
for gens in combinations(Z4x4, 2):
    subgroups.add(frozenset(Group(list(gens), add, (0, 0)).elts))
for g in Z4x4:
    subgroups.add(frozenset(Group([g], add, (0, 0)).elts))


def quotient_invariant(K):
    cosets = {frozenset(add(x, k) for k in K) for x in Z4x4}
    def qorder(x):
        k, y = 1, x
        while y not in K:
            y, k = add(y, x), k + 1
        return k
    return (len(cosets), tuple(sorted(qorder(next(iter(c))) for c in cosets)))


abelian_types = {
    (1, (1,)): "C1", (2, (1, 2)): "C2", (4, (1, 2, 4, 4)): "C4", (4, (1, 2, 2, 2)): "C2xC2",
    (8, (1, 2, 2, 2, 4, 4, 4, 4)): "C2xC4", (16, (1, 2, 2, 2) + (4,) * 12): "C4xC4",
}
assert {abelian_types[quotient_invariant(K)] for K in subgroups} == set(abelian_types.values())
assert len(abelian_types) == 6
done("x.grp.free.words-and-relations.16")
done("grp.free.eg-what-a-template-allows (the list of six, with Exercise 16)")

# x.grp.free.words-and-relations.17: values of t and isomorphism classes
for (m, n), ts, classes in (((7, 3), [1, 2, 4], [[1], [2, 4]]),
                            ((5, 4), [1, 2, 3, 4], [[1], [2, 3], [4]]),
                            ((8, 2), [1, 3, 5, 7], [[1], [3], [5], [7]])):
    assert [t for t in range(m) if pow(t, n, m) == 1] == ts
    grp = {t: Group([(1, 0), (0, 1)], metacyclic(m, n, t), (0, 0)) for t in ts}
    assert all(len(H) == m * n for H in grp.values())
    inv = {t: grp[t].invariant() for t in ts}
    for cl in classes:
        assert len({inv[t] for t in cl}) == 1
    assert len({inv[cl[0]] for cl in classes}) == len(classes)
    # an explicit isomorphism inside each class: b -> b^k with t' = t^k mod m and gcd(k, n) = 1
    for cl in classes:
        t0 = cl[0]
        for t1 in cl[1:]:
            k = next(k for k in range(1, n) if gcd(k, n) == 1 and pow(t0, k, m) == t1)
            H0, H1 = grp[t0], grp[t1]
            bk = H0.power((0, 1), k)
            f = {(i, j): H0.mul(H0.power((1, 0), i), H0.power(bk, j)) for i in range(m) for j in range(n)}
            assert len(set(f.values())) == m * n
            assert all(f[H1.mul(x, y)] == H0.mul(f[x], f[y]) for x in f for y in f)
# the counts of involutions quoted in the solution for order 16
inv16 = {t: sum(1 for x in Group([(1, 0), (0, 1)], metacyclic(8, 2, t), (0, 0)).elts
                if x != (0, 0) and metacyclic(8, 2, t)(x, x) == (0, 0)) for t in (1, 3, 5, 7)}
assert inv16 == {1: 3, 3: 5, 5: 3, 7: 9}
inv20 = {t: sum(1 for x in Group([(1, 0), (0, 1)], metacyclic(5, 4, t), (0, 0)).elts
                if x != (0, 0) and metacyclic(5, 4, t)(x, x) == (0, 0)) for t in (2, 4)}
assert inv20 == {2: 5, 4: 1}
done("x.grp.free.words-and-relations.17")

# x.grp.free.words-and-relations.18: the order n gcd(m, t^n - 1), instances (also asserted above for m n <= 24)
for m, n, t in ((6, 2, 2), (4, 2, 2), (9, 2, 2), (7, 2, 2), (5, 3, 2), (8, 3, 3), (12, 2, 5)):
    assert fp_order("a b", lambda a, b: [a**m, b**n, b * a * b**-1 * a**-t]) == n * gcd(m, t ** n - 1)
assert fp_order("a b", lambda a, b: [a**6, b**2, b * a * b**-1 * a**-2]) == 6
# (a), (6, 2, 2): the model D3 = S3 with a a 3-cycle and b a transposition; six different a^i b^j
S3g = SMALL["S3"]
a3 = next(x for x in S3g.elts if S3g.order(x) == 3)
b3 = next(x for x in S3g.elts if S3g.order(x) == 2)
assert S3g.power(a3, 6) == S3g.e and S3g.power(b3, 2) == S3g.e
assert S3g.mul(S3g.mul(b3, a3), S3g.inv(b3)) == S3g.power(a3, 2)
assert len({S3g.mul(S3g.power(a3, i), S3g.power(b3, j)) for i in range(3) for j in range(2)}) == 6
# (b): the table, found independently in the text, and the test case (10, 2, 3); each against n gcd(m, t^n - 1)
table18 = {(5, 2, 2): 2, (4, 2, 2): 2, (3, 3, 2): 3, (6, 2, 2): 6, (9, 2, 2): 6, (8, 3, 3): 6, (7, 3, 2): 21,
           (12, 2, 5): 24, (10, 2, 3): 4}
for (m, n, t), order in table18.items():
    assert fp_order("a b", lambda a, b: [a**m, b**n, b * a * b**-1 * a**-t]) == order == n * gcd(m, t ** n - 1)
assert [gcd(m, t ** n - 1) for (m, n, t) in table18] == [1, 1, 1, 3, 3, 2, 7, 12, 2]
assert pow(2, 3, 7) == 1 and pow(5, 2, 12) == 1
# models: C2 for (4, 2, 2); D3 also satisfies a^9 = e; C6 with a = x^3, b = x^2 for (8, 3, 3); V4 for (10, 2, 3)
xc2 = SMALL["C2"].elts[1]
C2m = SMALL["C2"]   # a = e, b = the generator: b^2 = e, b a b^-1 = e = a^2, and e, b differ
assert C2m.e != xc2 and C2m.power(xc2, 2) == C2m.e and C2m.mul(C2m.mul(xc2, C2m.e), C2m.inv(xc2)) == C2m.e
assert S3g.power(a3, 9) == S3g.e
C6g = SMALL["C6"]
x6 = next(x for x in C6g.elts if C6g.order(x) == 6)
a6, b6 = C6g.power(x6, 3), C6g.power(x6, 2)
assert C6g.power(a6, 8) == C6g.e and C6g.power(b6, 3) == C6g.e
assert C6g.mul(C6g.mul(b6, a6), C6g.inv(b6)) == C6g.power(a6, 3)
assert len({C6g.mul(C6g.power(a6, i), C6g.power(b6, j)) for i in range(2) for j in range(3)}) == 6
v4g = SMALL["V4"]
av, bv = v4g.elts[1], v4g.elts[2]
assert av != bv and v4g.e not in (av, bv)
assert v4g.power(av, 10) == v4g.e and v4g.power(bv, 2) == v4g.e
assert v4g.mul(v4g.mul(bv, av), v4g.inv(bv)) == v4g.power(av, 3)
assert len({v4g.mul(v4g.power(av, i), v4g.power(bv, j)) for i in range(2) for j in range(2)}) == 4
done("x.grp.free.words-and-relations.18 (instances only)")

# x.grp.free.words-and-relations.19: the template without |G| = 8 (asserted with grp.free.eg-q8-from-a-template)
assert fitting(3, q8_cond) == ["C1", "C2", "V4", "Q8"]
assert sorted(len(SMALL[g]) for g in ("C1", "C2", "V4", "Q8")) == [1, 2, 4, 8]   # no two isomorphic
done("x.grp.free.words-and-relations.19")
