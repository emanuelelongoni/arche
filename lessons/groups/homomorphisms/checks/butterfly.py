"""Checks of the concrete claims in 08-butterfly.md.

Run from the cluster directory: python3 checks/butterfly.py
Plain Python, no libraries. Permutations are tuples on the points 1..n and compose
right to left, as in the lesson: mul(p, q) applies q first, then p.
Every group is turned into a table of indices, so that subsets are frozensets of
integers and products, intersections and normality tests can be cached.
"""
from functools import lru_cache
from itertools import product as cartesian
from math import gcd


def lcm(a, b):
    return a * b // gcd(a, b)


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------
# Permutations


def ident(n):
    return tuple(range(1, n + 1))


def mul(p, q):
    """p after q: (pq)(i) = p(q(i))."""
    return tuple(p[q[i] - 1] for i in range(len(q)))


def inv(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x - 1] = i + 1
    return tuple(r)


def P(text, n=4):
    """A permutation from cycle notation such as '(1 2)(3 4)'; 'e' is the identity.
    The cycles are multiplied right to left (for disjoint cycles the order does not matter)."""
    p = ident(n)
    if text == "e":
        return p
    cycles = [c.split() for c in text.strip("()").split(")(")]
    for c in reversed(cycles):
        c = [int(x) for x in c]
        q = list(ident(n))
        for i, a in enumerate(c):
            q[a - 1] = c[(i + 1) % len(c)]
        p = mul(tuple(q), p)
    return p


# ---------------------------------------------------------------------------
# Finite groups as tables


class Group:
    def __init__(self, elements, op, name):
        self.elts = list(elements)
        self.index = {x: i for i, x in enumerate(self.elts)}
        n = len(self.elts)
        self.table = [[self.index[op(a, b)] for b in self.elts] for a in self.elts]
        self.e = next(i for i in range(n) if all(self.table[i][j] == j for j in range(n)))
        self.inv = [next(j for j in range(n) if self.table[i][j] == self.e) for i in range(n)]
        self.name = name
        self.all = frozenset(range(n))

    def S(self, items):
        """The subset of the group with the given elements (as in the lesson)."""
        return frozenset(self.index[x] for x in items)

    def gen(self, items):
        S = {self.e} | {self.index[x] for x in items}
        frontier = list(S)
        while frontier:
            new = []
            for x in frontier:
                for g in list(S):
                    for y in (self.table[x][g], self.table[g][x]):
                        if y not in S:
                            S.add(y)
                            new.append(y)
            frontier = new
        return frozenset(S)

    def subgroups(self):
        subs = set()
        for a in range(len(self.elts)):
            for b in range(len(self.elts)):
                subs.add(self.gen([self.elts[a], self.elts[b]]))
        return sorted(subs, key=lambda s: (len(s), sorted(s)))


def make_tools(G):
    t, iv = G.table, G.inv

    @lru_cache(maxsize=None)
    def prod(X, Y):
        return frozenset(t[x][y] for x in X for y in Y)

    @lru_cache(maxsize=None)
    def is_sub(X):
        return G.e in X and all(t[x][y] in X for x in X for y in X)

    @lru_cache(maxsize=None)
    def normalises(H, N):
        """Every element of H conjugates N into N (N finite, so onto N)."""
        return all(t[t[h][x]][iv[h]] in N for h in H for x in N)

    def normal_in(N, H):
        return N <= H and normalises(H, N)

    def conj(g, x):
        return t[t[g][x]][iv[g]]

    def coset(x, N):
        return frozenset(t[x][n] for n in N)

    return prod, is_sub, normalises, normal_in, conj, coset


def configuration(G, A, A0, B, B0):
    prod = make_tools.cache[G.name][0]
    C = A & B
    return {
        "C": C, "A0B": A0 & B, "AB0": A & B0,
        "K": prod(A0 & B, A & B0),
        "L": prod(A0, C), "L0": prod(A0, A & B0),
        "R": prod(B0, C), "R0": prod(B0, A0 & B),
    }


make_tools.cache = {}


def tools(G):
    if G.name not in make_tools.cache:
        make_tools.cache[G.name] = make_tools(G)
    return make_tools.cache[G.name]


def check_butterfly(G, A, A0, B, B0):
    """Assert the normality theorem, the lemma on the body and the wings, and the
    butterfly lemma with its explicit maps, for one configuration."""
    prod, is_sub, normalises, normal_in, conj, coset = tools(G)
    c = configuration(G, A, A0, B, B0)
    C, K, L, L0, R, R0 = c["C"], c["K"], c["L"], c["L0"], c["R"], c["R0"]
    # normality theorem
    for X in (C, c["A0B"], c["AB0"], K, L, L0, R, R0):
        assert is_sub(X)
    assert normal_in(c["A0B"], C) and normal_in(c["AB0"], C)
    assert normal_in(K, C) and K == prod(c["AB0"], c["A0B"])
    assert A0 <= L0 <= L <= A and K <= L0 and C <= L and normal_in(L0, L)
    assert B0 <= R0 <= R <= B and K <= R0 and C <= R and normal_in(R0, R)
    # lemma
    assert L == prod(C, L0) == prod(L0, C) and R == prod(C, R0) == prod(R0, C)
    assert C & L0 == K == C & R0
    # the three maps: well defined and bijective (and so isomorphisms, since they
    # are induced by x -> x on representatives in C)
    for top, bottom in ((L, L0), (R, R0)):
        f = {}
        for x in C:
            f.setdefault(coset(x, K), set()).add(coset(x, bottom))
        assert all(len(v) == 1 for v in f.values())                     # well defined
        images = [next(iter(v)) for v in f.values()]
        assert len(set(images)) == len(images)                          # injective
        assert set(images) == {coset(g, bottom) for g in top}           # surjective
    theta = {}
    for x in C:
        theta.setdefault(coset(x, L0), set()).add(coset(x, R0))
    assert all(len(v) == 1 for v in theta.values())
    assert len(theta) == len(L) // len(L0) == len(C) // len(K) == len(R) // len(R0)
    # the inverse of x K -> x L0 sends a x L0 to x K
    for a in A0:
        for x in C:
            assert coset(G.table[a][x], L0) == coset(x, L0)
    # Exercise 12: |L|/|L0| = |C||A0 cap B0| / (|A0 cap B||A cap B0|)
    assert len(L) * len(A0 & B) * len(A & B0) == len(L0) * len(C) * len(A0 & B0)
    return c


# ---------------------------------------------------------------------------
# The groups

S4 = Group([p for p in __import__("itertools").permutations(range(1, 5))], mul, "S4")
S3 = Group([p for p in __import__("itertools").permutations(range(1, 4))], mul, "S3")
prod4, is_sub4, normalises4, normal4, conj4, coset4 = tools(S4)
prod3, is_sub3, normalises3, normal3, conj3, coset3 = tools(S3)


def S4set(*texts):
    return S4.S([P(x, 4) for x in texts])


def S3set(*texts):
    return S3.S([P(x, 3) for x in texts])


V4 = S4set("e", "(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)")
DP = S4set("e", "(1 2 3 4)", "(1 3)(2 4)", "(1 4 3 2)", "(1 3)", "(2 4)", "(1 2)(3 4)", "(1 4)(2 3)")
DQ = S4set("e", "(1 2 4 3)", "(1 4)(2 3)", "(1 3 4 2)", "(1 4)", "(2 3)", "(1 2)(3 4)", "(1 3)(2 4)")
FIX4 = frozenset(i for i, p in enumerate(S4.elts) if p[3] == 4)
FIX2 = frozenset(i for i, p in enumerate(S4.elts) if p[1] == 2)
A3 = S4set("e", "(1 2 3)", "(1 3 2)")
E4 = frozenset([S4.e])
ALL4 = S4.all


def even(p):
    n, seen, sign = len(p), set(), 0
    for i in range(1, n + 1):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j - 1]
            length += 1
        sign += length - 1
    return sign % 2 == 0


A4 = frozenset(i for i, p in enumerate(S4.elts) if even(p))


def centre(G, H):
    t = G.table
    return frozenset(z for z in H if all(t[z][h] == t[h][z] for h in H))


# --- grp.homs.pair-butterflies-in-z-and-s4 -----------------------------------
# Case 1: in Z with A = 2Z, A0 = 8Z, B = 3Z, B0 = 12Z (subgroups mZ named by m)
a, a0, b, b0 = 2, 8, 3, 12
assert lcm(a, b) == 6 and lcm(a0, b) == 24 and lcm(a, b0) == 12
assert gcd(a0, 6) == 2 and gcd(a0, 12) == 4                      # left: 2Z over 4Z
assert gcd(b0, 6) == 6 and gcd(b0, 24) == 12                     # right: 6Z over 12Z
assert gcd(24, 12) == 12                                         # middle: 6Z over 12Z
assert 4 // 2 == 12 // 6 == 12 // 6 == 2 and a0 // a == 4 and b0 // b == 4
assert 6 % 4 != 0 and 6 % 12 != 0 and 6 % 6 == 0                  # 6 represents the non-zero cosets
# Case 2: in S4
assert DP == S4.gen([P("(1 2 3 4)"), P("(1 3)")]) and len(DP) == 8
assert V4 <= DP and normal4(V4, DP) and len(DP) == 2 * len(V4)
assert len(FIX4) == 6 and A3 <= FIX4 and normal4(A3, FIX4)
c = check_butterfly(S4, DP, V4, FIX4, A3)
assert c["C"] == S4set("e", "(1 3)") and c["A0B"] == E4 and c["AB0"] == E4 and c["K"] == E4
assert c["L"] == DP and c["L0"] == V4 and c["R"] == FIX4 and c["R0"] == A3
assert prod4(V4, S4set("(1 3)")) | V4 == DP and prod4(A3, S4set("(1 3)")) | A3 == FIX4
x13 = S4.index[P("(1 3)")]
assert x13 not in V4 and x13 not in A3 and x13 != S4.e
done("grp.homs.pair-butterflies-in-z-and-s4")


# --- grp.homs.eg-butterfly-sign-in-s4 ----------------------------------------
assert normal4(V4, ALL4)
c = check_butterfly(S4, ALL4, V4, FIX4, A3)
assert c["C"] == FIX4 and c["A0B"] == E4 and c["AB0"] == A3 and c["K"] == A3
assert c["L"] == ALL4 and len(prod4(V4, FIX4)) == 24
assert c["L0"] == A4 and len(c["L0"]) == 12
assert c["R"] == FIX4 and c["R0"] == A3
x12 = S4.index[P("(1 2)")]
odd = frozenset(i for i in ALL4 if not even(S4.elts[i]))
assert coset4(x12, A4) == odd
done("grp.homs.eg-butterfly-sign-in-s4")


# --- grp.homs.eg-butterfly-two-sylows-in-s4 -----------------------------------
assert DQ == S4.gen([P("(1 2 4 3)"), P("(1 4)")]) and len(DQ) == 8
assert DP & DQ == V4
ZP, ZQ = centre(S4, DP), centre(S4, DQ)
assert ZP == S4set("e", "(1 3)(2 4)") and ZQ == S4set("e", "(1 4)(2 3)")
c = check_butterfly(S4, DQ, ZQ, DP, E4)
assert c["C"] == V4 and c["A0B"] == ZQ and c["AB0"] == E4 and c["K"] == ZQ
assert c["L"] == V4 and c["L0"] == ZQ and c["R"] == V4 and c["R0"] == ZQ
c = check_butterfly(S4, DQ, ZQ, DP, ZP)
assert c["AB0"] == ZP and c["K"] == V4 == c["C"]
assert c["L0"] == V4 == c["L"] and c["R0"] == V4 == c["R"]
done("grp.homs.eg-butterfly-two-sylows-in-s4")


# --- grp.homs.false-butterfly-without-normality --------------------------------
S3all = S3.all
t12, t13 = S3set("e", "(1 2)"), S3set("e", "(1 3)")
assert not normal3(t12, S3all)
Lset = prod3(t12, S3all & t13)
assert Lset == S3set("e", "(1 2)", "(1 3)", "(1 3 2)") and len(Lset) == 4 and 6 % 4 != 0
assert mul(P("(1 2)", 3), P("(1 3)", 3)) == P("(1 3 2)", 3)
assert not is_sub3(Lset)
# Witness 2
assert prod3(t12, S3all) == S3all
assert mul(mul(P("(1 3)", 3), P("(1 2)", 3)), inv(P("(1 3)", 3))) == P("(2 3)", 3)
K2 = prod3(t12 & S3all, S3all & frozenset([S3.e]))
assert K2 == t12 and not normal3(t12, S3all)
done("grp.homs.false-butterfly-without-normality")


# --- grp.homs.false-intersection-distributes ----------------------------------
V4abs = Group(list(cartesian((0, 1), repeat=2)), lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2), "V4abs")
prodV = tools(V4abs)[0]
ea, eb, eab, ee = (1, 0), (0, 1), (1, 1), (0, 0)
X, Y, Z = V4abs.S([ee, eab]), V4abs.S([ee, ea]), V4abs.S([ee, eb])
assert prodV(Y, Z) == V4abs.all and X & prodV(Y, Z) == X
assert X & Y == X & Z == V4abs.S([ee]) and prodV(X & Y, X & Z) == V4abs.S([ee])
done("grp.homs.false-intersection-distributes")


# --- grp.homs.false-butterfly-denominator -------------------------------------
assert gcd(lcm(8, 3), lcm(2, 12)) == 12 and lcm(8, 12) == 24
assert 24 // 6 == 4 and 12 // 6 == 2
done("grp.homs.false-butterfly-denominator")


# --- grp.homs.false-wing-is-whole-quotient ------------------------------------
# why it is tempting: in Case 2 both wings are the whole quotients; in the sign
# example only the right wing is (L0 = A4, not V4)
c = configuration(S4, DP, V4, FIX4, A3)
assert c["L"] == DP and c["L0"] == V4 and c["R"] == FIX4 and c["R0"] == A3
c = configuration(S4, ALL4, V4, FIX4, A3)
assert c["R"] == FIX4 and c["R0"] == A3 and c["L0"] == A4 != V4
assert 8 // 2 == 4 and 12 // 3 == 4 and gcd(8, 12) // gcd(8, 6) == 2
assert len(ALL4) // len(V4) == 6 and len(FIX4) // len(A3) == 2
done("grp.homs.false-wing-is-whole-quotient")


# --- grp.homs.false-lower-wing-normal-in-a ------------------------------------
E3 = frozenset([S3.e])
c3 = {"C": S3all & t12, "K": prod3(E3 & t12, S3all & t12), "L0": prod3(E3, S3all & t12), "L": prod3(E3, S3all & t12)}
assert c3["C"] == t12 and c3["K"] == t12 and c3["L0"] == t12 and c3["L"] == t12
assert not normal3(t12, S3all)
done("grp.homs.false-lower-wing-normal-in-a")


# --- x.grp.homs.butterfly.01 ---------------------------------------------------
a, a0, b, b0 = 3, 36, 10, 40
C_, A0B, AB0 = lcm(a, b), lcm(a0, b), lcm(a, b0)
K_ = gcd(A0B, AB0)
L_, L0_, R_, R0_ = gcd(a0, C_), gcd(a0, AB0), gcd(b0, C_), gcd(b0, A0B)
assert (C_, A0B, AB0, K_, L_, L0_, R_, R0_) == (30, 180, 120, 60, 6, 12, 10, 20)
assert L0_ // L_ == K_ // C_ == R0_ // R_ == 2 and a0 // a == 12 and b0 // b == 4 and R_ == b
assert R0_ == 20 != b0                                            # each wing a proper slice
done("x.grp.homs.butterfly.01")


# --- x.grp.homs.butterfly.02 ---------------------------------------------------
T = S4set("e", "(1 2 3)", "(1 3 2)")
assert normal4(V4, A4) and V4 & T == E4
c = check_butterfly(S4, A4, V4, T, E4)
assert c["C"] == T and c["K"] == E4 and c["L"] == A4 and c["L0"] == V4 and c["R"] == T and c["R0"] == E4
assert len(c["L"]) // len(c["L0"]) == 3
c = check_butterfly(S4, A4, V4, T, T)
assert c["C"] == c["K"] == T and c["L"] == c["L0"] == A4 and c["R"] == c["R0"] == T
s123 = P("(1 2 3)")
assert mul(mul(s123, P("(1 2)(3 4)")), inv(s123)) == P("(1 4)(2 3)")
assert not normal4(S4set("e", "(1 2)(3 4)"), A4)
# (c), the remark: with B = V4 and B0 = {e} the conclusion still holds
A0c = S4set("e", "(1 2)(3 4)")
c = check_butterfly(S4, A4, A0c, V4, E4)
assert c["C"] == c["L"] == c["R"] == V4 and c["K"] == c["L0"] == c["R0"] == A0c
assert normalises4(c["C"], A0c) and len(V4) // len(A0c) == 2
done("x.grp.homs.butterfly.02")


# --- x.grp.homs.butterfly.03 ---------------------------------------------------
def dmul(x, y):
    """r^i s^j times r^k s^l = r^(i + (-1)^j k) s^(j + l) in D_6."""
    (i, j), (k, l) = x, y
    return ((i + (k if j == 0 else -k)) % 6, (j + l) % 2)


D6 = Group([(i, j) for j in (0, 1) for i in range(6)], dmul, "D6")
prodD, is_subD, _, normalD, _, cosetD = tools(D6)


def r(i, j=0):
    return (i % 6, j)


assert dmul(dmul(r(0, 1), r(1)), D6.elts[D6.inv[D6.index[r(0, 1)]]]) == r(5)   # s r s^-1 = r^-1
A0d = D6.S([r(0), r(2), r(4)])
Bd_elts = [r(0), r(3), r(0, 1), r(3, 1)]
Bd = D6.S(Bd_elts)
assert normalD(A0d, D6.all) and is_subD(Bd)
assert all(dmul(x, y) == dmul(y, x) for x in Bd_elts for y in Bd_elts) and dmul(r(3, 1), r(3, 1)) == r(0)   # B abelian
c = check_butterfly(D6, D6.all, A0d, Bd, D6.S([r(0), r(0, 1)]))
assert c["C"] == Bd and c["A0B"] == D6.S([r(0)]) and c["K"] == D6.S([r(0), r(0, 1)])
assert c["L"] == D6.all and c["L0"] == D6.S([r(0), r(2), r(4), r(0, 1), r(2, 1), r(4, 1)])
assert c["R"] == Bd and c["R0"] == D6.S([r(0), r(0, 1)])
assert cosetD(D6.index[r(3)], c["L0"]) == cosetD(D6.index[r(1)], c["L0"]) != c["L0"]
c = check_butterfly(D6, D6.all, A0d, Bd, D6.S([r(0), r(3)]))
assert c["K"] == D6.S([r(0), r(3)]) and c["L"] == D6.all
assert c["L0"] == D6.S([r(i) for i in range(6)]) and c["R"] == Bd and c["R0"] == D6.S([r(0), r(3)])
assert cosetD(D6.index[r(0, 1)], c["L0"]) == D6.S([r(i, 1) for i in range(6)])
done("x.grp.homs.butterfly.03")


# --- x.grp.homs.butterfly.04 ---------------------------------------------------
Z36 = Group(list(range(36)), lambda x, y: (x + y) % 36, "Z36")


def sub36(d):
    return frozenset(range(0, 36, d))


for d in (1, 2, 3, 4, 6, 9, 12, 18, 36):
    for d2 in (1, 2, 3, 4, 6, 9, 12, 18, 36):
        assert sub36(d) & sub36(d2) == sub36(lcm(d, d2) if lcm(d, d2) <= 36 else 36)
        assert tools(Z36)[0](sub36(d), sub36(d2)) == sub36(gcd(d, d2))
c = check_butterfly(Z36, Z36.all, sub36(9), sub36(2), sub36(12))
assert c["C"] == sub36(2) and c["A0B"] == sub36(18) and c["AB0"] == sub36(12) and c["K"] == sub36(6)
assert c["L"] == sub36(1) and c["L0"] == sub36(3) and c["R"] == sub36(2) and c["R0"] == sub36(6)
assert len(c["L"]) // len(c["L0"]) == len(c["C"]) // len(c["K"]) == len(c["R"]) // len(c["R0"]) == 3
assert 2 not in sub36(3) and 2 not in sub36(6)
done("x.grp.homs.butterfly.04")


# --- x.grp.homs.butterfly.05 ---------------------------------------------------
# (b): the opening pair, Case 2: L = A of order 8 and R = B of order 6
c = configuration(S4, DP, V4, FIX4, A3)
assert len(c["L"]) == 8 and len(c["R"]) == 6
# (a) and (c) on every configuration in S4 (instances of the general proof)
subs4 = S4.subgroups()
assert len(subs4) == 30
npairs4 = [(A, A0) for A in subs4 for A0 in subs4 if normal4(A0, A)]
for (A, A0), (B, B0) in cartesian(npairs4, repeat=2):
    c = configuration(S4, A, A0, B, B0)
    if c["C"] <= A0:
        assert c["L"] == c["L0"] and c["R"] == c["R0"]
    assert (c["L"] == c["L0"]) == (c["R"] == c["R0"])
done("x.grp.homs.butterfly.05 (the witness of (b); (a) and (c) as instances on every configuration in S4)")


# --- x.grp.homs.butterfly.06 ---------------------------------------------------
# (a) V4 with A = B = V4, A0 = <a>, B0 = <b>
A0v, B0v = V4abs.S([ee, ea]), V4abs.S([ee, eb])
c = check_butterfly(V4abs, V4abs.all, A0v, V4abs.all, B0v)
assert c["K"] == c["C"] == V4abs.all and c["L0"] == c["L"]
assert not c["C"] <= A0v and not c["C"] <= B0v
# (b) on every configuration of normal subgroups of S4
normals4 = [N for N in subs4 if normal4(N, ALL4)]
assert sorted(len(N) for N in normals4) == [1, 4, 12, 24]
for A, A0, B, B0 in cartesian(normals4, repeat=4):
    if A0 <= A and B0 <= B:
        c = configuration(S4, A, A0, B, B0)
        for X in (A, A0, B, B0, *c.values()):
            assert normal4(X, ALL4)
# (c) S3 with A = <(1 2)>, A0 = 1, B = B0 = S3
assert normal3(E3, S3all) and normal3(S3all, S3all)
assert prod3(E3, t12 & S3all) == t12 and not normal3(t12, S3all)
done("x.grp.homs.butterfly.06 (the witnesses of (a) and (c); (b) as instances on every configuration of normal subgroups of S4)")


# --- x.grp.homs.butterfly.07 ---------------------------------------------------
c = check_butterfly(S4, FIX2, FIX2, FIX4, FIX4)
assert c["C"] == S4set("e", "(1 3)") == c["K"]
assert conj4(S4.index[P("(1 4)")], x13) == S4.index[P("(3 4)")] and S4.index[P("(3 4)")] not in c["K"]
assert conj4(S4.index[P("(1 2)")], x13) == S4.index[P("(2 3)")] and S4.index[P("(2 3)")] not in c["K"]
assert not normal4(c["K"], FIX2) and not normal4(c["K"], FIX4)
# no witness in S3 or in D4; in S3 two different subgroups include one of order at most 3
subs3 = S3.subgroups()
assert all(min(len(A), len(B)) <= 3 for A in subs3 for B in subs3 if A != B)
# in D4 two different subgroups include one of order at most 4; those are abelian, as are those of S3 of order at most 3
subsD = [X for X in S4.subgroups() if X <= DP]
assert all(min(len(A), len(B)) <= 4 for A in subsD for B in subsD if A != B)
t4, t3 = S4.table, S3.table
assert all(t4[x][y] == t4[y][x] for X in subsD if len(X) <= 4 for x in X for y in X)
assert all(t3[x][y] == t3[y][x] for X in subs3 if len(X) <= 3 for x in X for y in X)
for G, H in ((S3, S3.all), (S4, DP)):
    prodG, _, _, normalG, _, _ = tools(G)
    subsH = [X for X in G.subgroups() if X <= H]
    np = [(A, A0) for A in subsH for A0 in subsH if normalG(A0, A)]
    for (A, A0), (B, B0) in cartesian(np, repeat=2):
        K = prodG(A0 & B, A & B0)
        assert normalG(K, A) or normalG(K, B)
done("x.grp.homs.butterfly.07")


# --- x.grp.homs.butterfly.08 ---------------------------------------------------
c = configuration(S4, DQ, ZQ, DP, E4)
xq = S4.index[P("(1 4)(2 3)")]
assert xq in c["C"] & c["L0"] and xq in ZQ and S4.e in (DQ & E4) and xq not in E4
done("x.grp.homs.butterfly.08 (the witness against line U only)")


# --- x.grp.homs.butterfly.09 ---------------------------------------------------
# the witness to step 2 is the one asserted for grp.homs.false-intersection-distributes;
# the conclusion C cap L0 = K is asserted on every configuration in S4 by check_butterfly below
done("x.grp.homs.butterfly.09 (nothing of its own: see the false statement on distributing intersections and the instances below)")


# --- the three theorems on every configuration in S4 (instances) ---------------
count = 0
for (A, A0), (B, B0) in cartesian(npairs4, repeat=2):
    check_butterfly(S4, A, A0, B, B0)
    count += 1
assert len(npairs4) == 93 and count == 93 * 93
done("grp.homs.butterfly (instances: all 8649 configurations in S4)")


# --- the example on gcd and lcm and the rule of Exercise 15 (instances) --------
def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def wing_order(a, a0, b, b0):
    left = gcd(a0, lcm(a, b0)) // gcd(a0, lcm(a, b))
    body = gcd(lcm(a0, b), lcm(a, b0)) // lcm(a, b)
    right = gcd(b0, lcm(a0, b)) // gcd(b0, lcm(a, b))
    assert gcd(a0, lcm(a, b0)) % gcd(a0, lcm(a, b)) == 0
    assert left == body == right
    return body


primes = [p for p in range(2, 61) if all(p % q for q in range(2, p))]
for a in range(1, 61):
    for a0 in range(a, 61, a):
        for b in range(1, 61):
            for b0 in range(b, 61, b):
                w = wing_order(a, a0, b, b0)
                rule = 1
                for p in primes:
                    al, al0, be, be0 = vp(a, p), vp(a0, p), vp(b, p), vp(b0, p)
                    rule *= p ** max(0, min(al0, be0) - max(al, be))
                assert w == rule
table = {(2, 8, 3, 12): (6, 12, 2), (1, 8, 2, 16): (2, 8, 4), (1, 9, 1, 27): (1, 9, 9),
         (2, 36, 3, 54): (6, 18, 3), (3, 36, 10, 40): (30, 60, 2)}
for (a, a0, b, b0), (l, g, w) in table.items():
    assert lcm(a, b) == l and gcd(lcm(a0, b), lcm(a, b0)) == g and wing_order(a, a0, b, b0) == w
assert lcm(36, 3) == 36 and lcm(2, 54) == 54
done("grp.homs.eg-butterfly-gcd-lcm and x.grp.homs.butterfly.15 (instances, and the table of 15(a))")


# --- x.grp.homs.butterfly.12 (instances) ---------------------------------------
# the formula is asserted inside check_butterfly for every configuration in S4
done("x.grp.homs.butterfly.12 (instances: every configuration in S4)")


# --- x.grp.homs.butterfly.16 ---------------------------------------------------
# (b) the instance
Aw = S4set("e", "(1 4)(2 3)")
B0w = S4set("e", "(1 4)")
assert not normal4(B0w, DQ)
assert conj4(S4.index[P("(1 2 4 3)")], S4.index[P("(1 4)")]) == S4.index[P("(2 3)")]
assert normalises4(Aw & DQ, B0w)
c = configuration(S4, Aw, E4, DQ, B0w)
assert c["C"] == Aw and c["K"] == E4 and c["L"] == Aw and c["L0"] == E4
assert c["R"] == S4set("e", "(1 4)", "(2 3)", "(1 4)(2 3)") and c["R0"] == B0w
assert coset4(xq, B0w) == S4set("(1 4)(2 3)", "(2 3)")
# (a) the weak lemma on every configuration in S4 satisfying its hypotheses
spairs4 = [(A, A0) for A in subs4 for A0 in subs4 if A0 <= A]
weak = 0
for (A, A0), (B, B0) in cartesian(spairs4, repeat=2):
    C = A & B
    if normalises4(C, A0) and normalises4(C, B0):
        # the reduction of the solution: A' = A0 C, B' = B0 C form a butterfly configuration
        A1, B1 = prod4(A0, C), prod4(B0, C)
        assert normal4(A0, A1) and normal4(B0, B1)
        assert A1 & B1 == C and A0 & B1 == A0 & B and A1 & B0 == A & B0
        assert configuration(S4, A1, A0, B1, B0) == configuration(S4, A, A0, B, B0)
        check_butterfly(S4, A1, A0, B1, B0)
        weak += 1
assert weak > 93 * 93
# (c) A != 1, A0 = 1, B = 1, B0 = A: K = A does not lie in C = 1
c = configuration(S4, V4, E4, E4, V4)
assert c["C"] == E4 and c["K"] == V4 and not c["K"] <= c["C"]
done("x.grp.homs.butterfly.16 (the instance, the witness, and the weak lemma on every configuration in S4)")


# --- x.grp.homs.butterfly.17 ---------------------------------------------------
def nonabelian_quotient(H, N):
    t = S4.table
    return any(t[t[x][y]][S4.inv[t[y][x]]] not in N for x in H for y in H)


c = check_butterfly(S4, ALL4, V4, FIX4, E4)
assert c["L"] == ALL4 and c["L0"] == V4 and c["R"] == FIX4 and c["R0"] == E4
assert nonabelian_quotient(c["L"], c["L0"]) and nonabelian_quotient(c["R"], c["R0"])
found = 0
for (A, A0), (B, B0) in cartesian(npairs4, repeat=2):
    c = configuration(S4, A, A0, B, B0)
    if nonabelian_quotient(c["L"], c["L0"]):
        found += 1
        assert A == B or len(A0) == 1 or len(B0) == 1
assert found > 0
# facts about S4 used in (b)
orders = sorted(len(X) for X in subs4)
assert [len(X) for X in subs4 if len(X) >= 6] == [6, 6, 6, 6, 8, 8, 8, 12, 24]
assert [X for X in subs4 if len(X) == 12] == [A4]
D8s = [X for X in subs4 if len(X) == 8]
S3s = [X for X in subs4 if len(X) == 6]
assert all(V4 <= X for X in D8s) and V4 <= A4
assert not any(X <= A4 for X in S3s + D8s)                       # A4 contains no S3 and no D4
assert all({Y for Y in subs4 if X <= Y} == {X, ALL4} for X in S3s)
assert sorted(len(N) for N in subs4 if N <= A4 and normal4(N, A4)) == [1, 4, 12]
assert all(len(N) == 1 or len(X) // len(N) <= 4 for X in D8s for N in subs4 if normal4(N, X))
assert all(len(N) == 1 or len(X) // len(N) <= 2 for X in S3s for N in subs4 if normal4(N, X))
assert sorted(len(N) for N in normals4) == [1, 4, 12, 24] and all(V4 <= N for N in normals4 if len(N) > 1)
done("x.grp.homs.butterfly.17")
