"""Checks for lessons/techniques/split-with-a-section.md.

Plain Python, no external packages. Every finite group is built concretely
(residues, tuples with a twisted product, permutations as tuples, integer and
F_p matrices, signed permutation matrices), and subgroups, normal subgroups,
complements, quotients, lifts and element orders are found by brute force.
Each assertion names the unit it checks; one line is printed per unit checked.

Permutations act on 0..n-1 here (the lesson uses 1..n) and compose right to
left: (st)(i) = s(t(i)).
"""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd

# ---------------------------------------------------------------------------
# A small toolkit for finite groups


class Grp:
    def __init__(self, elements, mul, name=""):
        self.E = list(elements)
        self.S = set(self.E)
        self.mul = mul
        self.name = name
        self.n = len(self.E)
        self.e = next(x for x in self.E if all(mul(x, y) == y for y in self.E))
        self.inv = {}
        for x in self.E:
            if x not in self.inv:
                y = next(y for y in self.E if mul(x, y) == self.e)
                self.inv[x] = y
                self.inv[y] = x
        self._ord = {}

    def m(self, *xs):
        r = self.e
        for x in xs:
            r = self.mul(r, x)
        return r

    def pw(self, x, k):
        if k < 0:
            x, k = self.inv[x], -k
        r = self.e
        for _ in range(k):
            r = self.mul(r, x)
        return r

    def order(self, x):
        if x not in self._ord:
            k, y = 1, x
            while y != self.e:
                y = self.mul(y, x)
                k += 1
            self._ord[x] = k
        return self._ord[x]

    def conj(self, g, x):
        return self.m(g, x, self.inv[g])

    def gen(self, gens):
        S = {self.e}
        frontier = [self.e]
        gens = list(gens)
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.mul(x, g)
                    if y not in S:
                        S.add(y)
                        new.append(y)
            frontier = new
        return frozenset(S)

    def is_normal(self, H):
        return all(self.conj(g, h) in H for g in self.E for h in H)

    def abelian(self):
        return all(self.mul(x, y) == self.mul(y, x) for x in self.E for y in self.E)

    def centre(self):
        return frozenset(z for z in self.E if all(self.mul(z, g) == self.mul(g, z) for g in self.E))

    def subgroups(self):
        if hasattr(self, "_subs"):
            return self._subs
        cyc = {}
        for x in self.E:
            C = self.gen([x])
            cyc.setdefault(C, x)
        subs = set(cyc)
        frontier = list(subs)
        while frontier:
            new = []
            for H in frontier:
                for C in cyc:
                    if not C <= H:
                        K = self.gen(list(H) + list(C))
                        if K not in subs:
                            subs.add(K)
                            new.append(K)
            frontier = new
        self._subs = subs
        return subs

    def normal_subgroups(self):
        return [H for H in self.subgroups() if self.is_normal(H)]

    def complements(self, N):
        k = self.n // len(N)
        return [H for H in self.subgroups() if len(H) == k and len(H & N) == 1]

    def order_stats(self, X=None):
        X = self.E if X is None else X
        st = {}
        for x in X:
            st[self.order(x)] = st.get(self.order(x), 0) + 1
        return tuple(sorted(st.items()))


def sub(G, H, name=""):
    return Grp(sorted(H, key=repr), G.mul, name)


def quotient(G, N):
    """G/N as a Grp whose elements are frozenset cosets."""
    cos = {}
    for g in G.E:
        c = frozenset(G.mul(g, n) for n in N)
        cos.setdefault(c, g)
    rep = dict((c, g) for c, g in cos.items())
    look = {}
    for c in cos:
        for x in c:
            look[x] = c

    def mul(c1, c2):
        return look[G.mul(rep[c1], rep[c2])]

    Q = Grp(list(cos), mul)
    Q.rep = rep
    Q.look = look
    return Q


def isomorphic(A, B):
    if A.n != B.n or A.order_stats() != B.order_stats() or A.abelian() != B.abelian():
        return False
    # a small generating set of A
    gens = []
    H = frozenset([A.e])
    for x in sorted(A.E, key=lambda x: -A.order(x)):
        if x not in H:
            gens.append(x)
            H = A.gen(gens)
            if len(H) == A.n:
                break
    cands = [[y for y in B.E if B.order(y) == A.order(x)] for x in gens]
    for images in product(*cands):
        f = {A.e: B.e}
        frontier = [A.e]
        ok = True
        while frontier and ok:
            new = []
            for x in frontier:
                for g, im in zip(gens, images):
                    y = A.mul(x, g)
                    fy = B.mul(f[x], im)
                    if y in f:
                        if f[y] != fy:
                            ok = False
                            break
                    else:
                        f[y] = fy
                        new.append(y)
                if not ok:
                    break
            frontier = new
        if ok and len(f) == A.n and len(set(f.values())) == B.n:
            if all(f[A.mul(x, y)] == B.mul(f[x], f[y]) for x in A.E for y in A.E):
                return True
    return False


# ---------------------------------------------------------------------------
# Constructions


def cyclic(n):
    return Grp(range(n), lambda a, b: (a + b) % n, f"C{n}")


def abelian(*ns):
    els = list(product(*[range(n) for n in ns]))
    return Grp(els, lambda a, b: tuple((x + y) % n for x, y, n in zip(a, b, ns)), "x".join(f"C{n}" for n in ns))


def dihedral(n):
    # (i, f) stands for r^i s^f, with s r s^-1 = r^-1
    els = [(i, f) for f in (0, 1) for i in range(n)]
    return Grp(els, lambda a, b: ((a[0] + (-1) ** a[1] * b[0]) % n, (a[1] + b[1]) % 2), f"D{n}")


def dicyclic(n):
    # (i, f) stands for a^i b^f, a of order 2n, b^2 = a^n, b a b^-1 = a^-1
    N = 2 * n

    def mul(x, y):
        i, f = x
        j, g = y
        k = (i + (-1) ** f * j) % N
        if f + g == 2:
            return ((k + n) % N, 0)
        return (k, f + g)

    return Grp([(i, f) for f in (0, 1) for i in range(N)], mul, f"Dic{n}")


def pmul(s, t):
    return tuple(s[t[i]] for i in range(len(t)))


def sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s = -s
    return s


def symmetric(n):
    return Grp(list(permutations(range(n))), pmul, f"S{n}")


def alternating(n):
    return Grp([p for p in permutations(range(n)) if sign(p) == 1], pmul, f"A{n}")


def direct(A, B):
    els = [(a, b) for a in A.E for b in B.E]
    return Grp(els, lambda x, y: (A.mul(x[0], y[0]), B.mul(x[1], y[1])), A.name + "x" + B.name)


def heis(p):
    # h(x, y, z) with h h' = h(x+x', y+y', z+z'+x y') mod p
    els = list(product(range(p), repeat=3))
    return Grp(els, lambda a, b: ((a[0] + b[0]) % p, (a[1] + b[1]) % p, (a[2] + b[2] + a[0] * b[1]) % p), f"H{p}")


def matmul(A, B, mod=None):
    n = len(A)
    R = tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)) for i in range(n))
    if mod:
        R = tuple(tuple(x % mod for x in row) for row in R)
    return R


def matpow(A, k, mod=None):
    n = len(A)
    R = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    for _ in range(k):
        R = matmul(R, A, mod)
    return R


def ident(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def det2(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


# The 28 groups of order 1 to 15, one of each isomorphism type. The list is
# taken from the classification of small groups and is not checked here.
SMALL = [cyclic(n) for n in range(1, 16)] + [
    abelian(2, 2), abelian(4, 2), abelian(2, 2, 2), dihedral(4), dicyclic(2),
    abelian(3, 3), dihedral(3), dihedral(5), abelian(6, 2), alternating(4),
    dihedral(6), dicyclic(3), dihedral(7),
]
assert len(SMALL) == 28
assert sorted(G.n for G in SMALL) == sorted([1, 2, 3, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 8, 9, 9, 10, 10, 11,
                                             12, 12, 12, 12, 12, 13, 14, 14, 15])


def report(uid, text):
    print(f"{uid}: {text}")


# ---------------------------------------------------------------------------
# Problem 1: the model of <x, y | x y x^-1 = y^2> on the line

X = lambda t: 2 * t
Xi = lambda t: t / 2
Y = lambda t: t + 1
for t in [Fraction(k, 3) for k in range(-9, 10)]:
    assert X(Y(Xi(t))) == Y(Y(t)), "Problem 1: X Y X^-1 = Y^2"
assert Y(Fraction(0)) != Fraction(0), "Problem 1: Y is not the identity"
report("Problem 1", "the model X(t) = 2t, Y(t) = t + 1 satisfies the relation and Y is not the identity")

# ---------------------------------------------------------------------------
# Problem 2: the units modulo 2^k

for k in range(3, 13):
    M = 2 ** k
    U = [u for u in range(M) if u % 2 == 1]
    o5 = next(j for j in range(1, M) if pow(5, j, M) == 1)
    assert o5 == 2 ** (k - 2), "Problem 2: 5 has order 2^(k-2)"
    ker = sorted(u for u in U if u % 4 == 1)
    assert len(ker) == 2 ** (k - 2), "Problem 2: the kernel has 2^(k-2) elements"
    assert sorted(pow(5, j, M) for j in range(o5)) == ker, "Problem 2: the kernel is <5>"
    assert (M - 1) % 4 == 3 and (M - 1) ** 2 % M == 1, "Problem 2: -1 lies over 3 and squares to 1"
    if k >= 4:
        assert 9 % M != 1, "Problem 2: 3^2 is not 1 for k >= 4"
    good = sorted(u for u in U if u % 4 == 3 and u * u % M == 1)
    assert good == sorted([M - 1, 2 ** (k - 1) - 1]), "Problem 2: exactly two lifts of 3 work"
    assert sorted(set(a * b % M for a in ker for b in (1, M - 1))) == U, "Problem 2: <5><-1> is everything"
report("Problem 2", "k = 3..12: kernel <5>, the lift -1, the failure of 3, exactly two good lifts, U = <5> x <-1>")

# ---------------------------------------------------------------------------
# Problem 3: the corrected lift h = g^(vn), on every coprime cyclic quotient
# of the 28 small groups and of S_3 x C_5


def coprime_cyclic_cases(G):
    out = 0
    for N in G.normal_subgroups():
        n, m = len(N), G.n // len(N)
        if gcd(n, m) != 1 or m == 1:
            continue
        Q = quotient(G, N)
        gens = [c for c in Q.E if Q.order(c) == m]
        if not gens:
            continue  # quotient not cyclic
        c = gens[0]
        u = next(u for u in range(-n * m, n * m) if (1 - u * m) % n == 0)
        v = (1 - u * m) // n
        for g in c:
            h = G.pw(g, v * n)
            assert Q.look[h] == c, "Problem 3: h lies over the same generator"
            assert G.pw(h, m) == G.e, "Problem 3: h^m = e"
            H = G.gen([h])
            assert len(H) == m and len(H & N) == 1, "Problem 3: <h> is a complement"
        out += 1
    return out


cases = sum(coprime_cyclic_cases(G) for G in SMALL)
cases += coprime_cyclic_cases(direct(dihedral(3), cyclic(5)))
assert cases > 10
report("Problem 3", f"the correction h = g^(vn) gives a complement in all {cases} coprime cyclic cases tried")

# ---------------------------------------------------------------------------
# tech.split-with-a-section.eg-sign

for n in range(2, 7):
    G = symmetric(n)
    odd_inv = [p for p in G.E if sign(p) == -1 and G.order(p) == 2]
    An = frozenset(p for p in G.E if sign(p) == 1)
    for t in odd_inv:
        H = G.gen([t])
        assert len(H & An) == 1 and len(H) * len(An) == G.n, "eg-sign: <t> is a complement of A_n"
    if n <= 5:
        comps = G.complements(An)
        assert sorted(map(sorted, comps)) == sorted(sorted(G.gen([t])) for t in odd_inv), \
            "eg-sign: the complements are the <t>"
    if n >= 4:
        c4 = (1, 2, 3, 0) + tuple(range(4, n))
        assert sign(c4) == -1 and G.order(c4) == 4, "eg-sign: the 4-cycle is odd of order 4"
report("tech.split-with-a-section.eg-sign", "n = 2..6: odd involutions give complements of A_n (all of them for n <= 5); (1 2 3 4) odd of order 4")

# ---------------------------------------------------------------------------
# tech.split-with-a-section.eg-torsion-splits-off: Z x Z/2 on a window

T = {(0, 0), (0, 1)}
for gen in [(1, 0), (1, 1)]:
    multiples = {(k * gen[0], (k * gen[1]) % 2) for k in range(-20, 21)}
    assert multiples & T == {(0, 0)}, "eg-torsion-splits-off: the complement meets T trivially"
    sums = {(a[0] + t[0], (a[1] + t[1]) % 2) for a in multiples for t in T}
    window = {(x, y) for x in range(-20, 21) for y in (0, 1)}
    assert window <= sums, "eg-torsion-splits-off: T plus the complement covers the window"
report("tech.split-with-a-section.eg-torsion-splits-off", "both <(1,0)> and <(1,1)> complement T in Z x Z/2 (on a window)")

# ---------------------------------------------------------------------------
# tech.split-with-a-section.eg-cube-rotations-over-the-axes


def pmat(s):
    n = len(s)
    return tuple(tuple(int(s[j] == i) for j in range(n)) for i in range(n))


def det(Mx):
    n = len(Mx)
    total = 0
    for p in permutations(range(n)):
        term = sign(p)
        for i in range(n):
            term *= Mx[i][p[i]]
        total += term
    return total


def diag(ds):
    n = len(ds)
    return tuple(tuple(ds[i] if i == j else 0 for j in range(n)) for i in range(n))


def scal(c, Mx):
    return tuple(tuple(c * x for x in row) for row in Mx)


cube = []
for s in permutations(range(3)):
    for ds in product((1, -1), repeat=3):
        Mx = matmul(diag(ds), pmat(s))
        if det(Mx) == 1:
            cube.append(Mx)
assert len(cube) == 24, "eg-cube: 24 rotations"
Gc = Grp(cube, matmul)


def perm_of(Mx):
    n = len(Mx)
    return tuple(next(i for i in range(n) if Mx[i][j] != 0) for j in range(n))


for A_ in cube:
    for B_ in cube:
        assert perm_of(matmul(A_, B_)) == pmul(perm_of(A_), perm_of(B_)), "eg-cube: pi is a homomorphism"
K = frozenset(Mx for Mx in cube if perm_of(Mx) == (0, 1, 2))
assert len(K) == 4 and all(Gc.order(x) <= 2 for x in K) and Gc.is_normal(K), "eg-cube: kernel V_4"
for s in permutations(range(3)):
    assert det(pmat(s)) == sign(s), "eg-cube: det P_sigma = sgn(sigma)"
    if sign(s) == -1:
        assert pmat(s) not in Gc.S, "eg-cube: P_sigma is not a rotation for odd sigma"
sec = {s: scal(sign(s), pmat(s)) for s in permutations(range(3))}
for s in sec:
    assert sec[s] in Gc.S and perm_of(sec[s]) == s, "eg-cube: s(sigma) is a rotation over sigma"
    for t in sec:
        assert matmul(sec[s], sec[t]) == sec[pmul(s, t)], "eg-cube: s is a homomorphism"
rho, tt = (1, 2, 0), (1, 0, 2)  # (1 2 3) and (1 2) on 0, 1, 2
assert Gc.order(sec[rho]) == 3 and Gc.order(sec[tt]) == 2, "eg-cube: lifts of orders 3 and 2"
prod_ = matmul(sec[tt], sec[rho])
assert prod_ == scal(-1, pmat((0, 2, 1))) and Gc.order(prod_) == 2, "eg-cube: -P_t P_rho = -P_(2 3), order 2"
H = frozenset(sec.values())
assert len(H & K) == 1 and len(H) * len(K) == 24, "eg-cube: the image is a complement"
for Mx in H:
    v = tuple(sum(Mx[i][j] for j in range(3)) for i in range(3))
    assert v in ((1, 1, 1), (-1, -1, -1)), "eg-cube: the image fixes the line through (1,1,1)"
assert len([Mx for Mx in cube if tuple(sum(Mx[i][j] for j in range(3)) for i in range(3)) in ((1, 1, 1), (-1, -1, -1))]) == 6, \
    "eg-cube: the stabiliser of the diagonal has order 6"


def matvec(Mx, v):
    return tuple(sum(Mx[i][j] * v[j] for j in range(len(v))) for i in range(len(Mx)))


for s in sec:
    if sign(s) == 1:
        # the three even elements are rotations about the diagonal: they fix (1, 1, 1)
        assert matvec(sec[s], (1, 1, 1)) == (1, 1, 1), "eg-cube: even elements of H fix (1,1,1)"
    else:
        # the three odd elements are half turns about axes through midpoints of opposite edges
        Mx = sec[s]
        assert Gc.order(Mx) == 2, "eg-cube: odd elements of H are half turns"
        fixed = [v for v in product((-1, 0, 1), repeat=3) if any(v) and matvec(Mx, v) == v]
        assert len(fixed) == 2 and all(sorted(map(abs, v)) == [0, 1, 1] for v in fixed), \
            "eg-cube: the axis of an odd element of H joins midpoints of opposite edges"
assert sorted(fv for s in sec if sign(s) == -1
              for fv in [v for v in product((-1, 0, 1), repeat=3) if any(v) and matvec(sec[s], v) == v][:1]) == \
    sorted([(-1, 0, 1), (-1, 1, 0), (0, -1, 1)]), "eg-cube: the three edge axes, e.g. (1, -1, 0)"
# the four diagonals, as the vertices modulo sign, and the action of G on them
diags = [d for d in product((1, -1), repeat=3) if d[0] == 1]


def on_diagonals(Mx):
    out = []
    for d in diags:
        w = matvec(Mx, d)
        w = w if w[0] == 1 else tuple(-x for x in w)
        out.append(diags.index(w))
    return tuple(out)


assert len(set(on_diagonals(Mx) for Mx in cube)) == 24, "eg-cube: G acts faithfully on the four diagonals"
for Mx in K:
    pk = on_diagonals(Mx)
    if Mx != ident(3):
        assert all(pk[i] != i for i in range(4)) and all(pk[pk[i]] == i for i in range(4)), \
            "eg-cube: K acts on the diagonals as the double transpositions V"
for Mx in H:
    assert on_diagonals(Mx)[diags.index((1, 1, 1))] == diags.index((1, 1, 1)), "eg-cube: H fixes the diagonal (1,1,1)"
report("tech.split-with-a-section.eg-cube-rotations-over-the-axes",
       "24 rotations, kernel V_4, corrected lifts form a complement fixing the diagonal; axes of H; K is V on the diagonals")

# ---------------------------------------------------------------------------
# tech.split-with-a-section.eg-retraction-of-a-free-product: the line model

a_ = lambda t: -t
b_ = lambda t: 1 - t
for t in [Fraction(k, 7) for k in range(-10, 11)]:
    assert a_(b_(t)) == t - 1, "eg-retraction: ab is t -> t - 1"
    assert a_(b_(a_(t))) == -1 - t, "eg-retraction: a b a^-1 is t -> -1 - t"
    assert a_(a_(t)) == t and b_(b_(t)) == t, "eg-retraction: a and b are involutions"
report("tech.split-with-a-section.eg-retraction-of-a-free-product", "line model: ab = (t -> t - 1), a b a^-1 = (t -> -1 - t)")

# ---------------------------------------------------------------------------
# tech.split-with-a-section.false-generators-lift-to-their-orders

D4 = dihedral(4)
r, s_ = (1, 0), (0, 1)
Z = D4.centre()
assert Z == frozenset([(0, 0), (2, 0)]), "false-generators: Z(D_4) = {e, r^2}"
Q = quotient(D4, Z)
assert all(Q.order(c) <= 2 for c in Q.E) and Q.n == 4, "false-generators: D_4/Z is a Klein group"
x_ = Q.look[s_]
y_ = Q.look[D4.m(r, s_)]
assert x_ != y_ and Q.gen([x_, y_]) == frozenset(Q.E), "false-generators: x, y generate the quotient"
lx, ly = sorted(x_), sorted(y_)
assert lx == sorted([s_, (2, 1)]) and ly == sorted([(1, 1), (3, 1)]), "false-generators: the lifts"
for g in lx + ly:
    assert D4.order(g) == 2, "false-generators: the lifts have order 2"
for g in lx:
    for h in ly:
        p_ = D4.mul(g, h)
        assert p_[1] == 0 and p_[0] % 2 == 1, "false-generators: s't' is an odd power of r"
        assert D4.mul(p_, p_) == (2, 0), "false-generators: (s't')^2 = r^2"
assert D4.complements(Z) == [], "false-generators: Z has no complement"
assert sorted(Q.look[(1, 0)]) == [(1, 0), (3, 0)] and D4.order((1, 0)) == 4, "false-generators: lifts of rZ have order 4"


def good_elements(G, N, Q):
    return [c for c in Q.E if any(G.order(g) == Q.order(c) for g in c)]


for G in SMALL:
    if G.n > 7:
        continue
    for N in G.normal_subgroups():
        if G.complements(N):
            continue
        Qn = quotient(G, N)
        good = good_elements(G, N, Qn)
        assert Qn.gen(good) != frozenset(Qn.E), "false-generators: no witness below order 8"
        assert G.n == 4 and len(N) == 2 and G.name == "C4", "false-generators: the only non-split case below 8 is C_4"
# the reasons given in the text for orders 5 to 7
for G in SMALL:
    if G.name in ("C5", "C7"):
        assert len(G.normal_subgroups()) == 2, "false-generators: C_5, C_7 have only the trivial normal subgroups"
C6 = next(G for G in SMALL if G.name == "C6")
assert len(C6.complements(C6.gen([3]))) == 1 and C6.complements(C6.gen([3]))[0] == C6.gen([2]), \
    "false-generators: in C_6 the subgroups of orders 2 and 3 complement each other"
V4g = next(G for G in SMALL if G.name == "C2xC2")
for x in V4g.E:
    if x != V4g.e:
        assert V4g.complements(V4g.gen([x])), "false-generators: in V_4 each subgroup of order 2 has a complement"
C4g = next(G for G in SMALL if G.name == "C4")
assert sorted(c for c in C4g.E if c % 2 == 1) == [1, 3] and all(C4g.order(c) == 4 for c in (1, 3)), \
    "false-generators: in C_4 = Z/4 the two lifts 1, 3 of the generator of C_2 have order 4"
S3g = next(G for G in SMALL if G.name == "D3")
A3g = S3g.gen([(1, 0)])
assert set(S3g.complements(A3g)) == set(S3g.gen([(i, 1)]) for i in range(3)), \
    "false-generators: in S_3, A_3 is complemented by each reflection (transposition)"
# The claim with every element of Q in place of a generating set: every element of Q lifts to its order.
H3 = heis(3)
ZH = frozenset((0, 0, z) for z in range(3))
assert H3.centre() == ZH, "false-generators: the centre of H_3"
QH = quotient(H3, ZH)
assert len(good_elements(H3, ZH, QH)) == QH.n, "false-generators: in H_3 every element lifts to its order"
assert H3.complements(ZH) == [], "false-generators: no complement in H_3"
for G in SMALL:
    for N in G.normal_subgroups():
        if G.complements(N):
            continue
        Qn = quotient(G, N)
        assert len(good_elements(G, N, Qn)) < Qn.n, "false-generators: no witness to the all-elements claim up to 15"
# A smallest witness to the all-elements claim: C_4 x| C_4 over <a^2 b^2>, quotient Q_8.
# (i, j) stands for a^i b^j, with a^4 = b^4 = e and b a b^-1 = a^-1.
C4C4 = Grp([(i, j) for i in range(4) for j in range(4)],
           lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % 4, (x[1] + y[1]) % 4), "C4:C4")
a4, b4 = (1, 0), (0, 1)
assert C4C4.n == 16 and C4C4.order(a4) == 4 and C4C4.order(b4) == 4, "false-generators: a, b of order 4"
assert C4C4.conj(b4, a4) == C4C4.inv[a4] and C4C4.gen([a4, b4]) == frozenset(C4C4.E), \
    "false-generators: b a b^-1 = a^-1, and a, b generate"
assert C4C4.conj(b4, a4) == C4C4.pw(a4, 3) and C4C4.pw(b4, 4) == C4C4.e and C4C4.pw(a4, 4) == C4C4.e, \
    "false-generators: the model satisfies the three relations"
assert sorted(C4C4.m(C4C4.pw(a4, i), C4C4.pw(b4, j)) for i in range(4) for j in range(4)) == sorted(C4C4.E), \
    "false-generators: the 16 products a^i b^j are different elements of the model"
z16 = C4C4.m(a4, a4, b4, b4)
assert z16 == (2, 2) and C4C4.order(z16) == 2 and z16 in C4C4.centre(), "false-generators: a^2 b^2 is central of order 2"
N16 = frozenset([C4C4.e, z16])
Q16 = quotient(C4C4, N16)
assert isomorphic(Q16, dicyclic(2)), "false-generators: G/N is Q_8"
assert sorted(Q16.look[(2, 0)]) == [(0, 2), (2, 0)] and C4C4.order((2, 0)) == 2 and C4C4.order((0, 2)) == 2, \
    "false-generators: the coset of order 2 has the lifts a^2, b^2, both of order 2"
for cset in Q16.E:
    if Q16.order(cset) == 4:
        assert len(cset) == 2 and all(C4C4.order(g) == 4 for g in cset), "false-generators: both lifts of order 4"
assert len([cset for cset in Q16.E if Q16.order(cset) == 4]) == 6, "false-generators: six cosets of order 4"
assert len([cset for cset in Q16.E if Q16.order(cset) == 2]) == 1, "false-generators: one coset of order 2"


def stats8(G):
    return (sum(1 for x in G.E if G.order(x) == 2), sum(1 for x in G.E if G.order(x) == 4))


assert stats8(Q16) == (1, 6), "false-generators: Q has one element of order 2 and six of order 4"
ORDER8 = [G for G in SMALL if G.n == 8]
assert len(ORDER8) == 5
for G8 in ORDER8:
    if G8.name == "C8":
        assert stats8(G8) == (1, 2), "false-generators: C_8 has only two elements of order 4"
    elif isomorphic(G8, dicyclic(2)):
        assert stats8(G8) == (1, 6), "false-generators: Q_8 has one element of order 2 and six of order 4"
    else:
        assert stats8(G8)[0] > 1, f"false-generators: {G8.name} has more than one element of order 2"
assert len(good_elements(C4C4, N16, Q16)) == Q16.n, "false-generators: every element of Q_8 lifts to its order"
assert set(C4C4.mul(g, g) for g in C4C4.E) == {(0, 0), (2, 0), (0, 2)}, "false-generators: the squares are e, a^2, b^2"
for Hs in C4C4.subgroups():
    if len(Hs) == 8:
        assert {(2, 0), (0, 2), z16} <= Hs, "false-generators: a subgroup of index 2 contains a^2, b^2, a^2 b^2"
assert C4C4.complements(N16) == [], "false-generators: N has no complement in C_4 x| C_4"
report("tech.split-with-a-section.false-generators-lift-to-their-orders",
       "D_4 over its centre; no witness below order 8; the all-elements claim: H_3 and C_4 x| C_4 are witnesses, none of order <= 15")

# ---------------------------------------------------------------------------
# tech.split-with-a-section.false-elementwise-coprime-kernel-splits (instances only)

window = range(-50, 51)
assert [x for x in window if x % 2 == 1 and 2 * x == 0] == [], "false-elementwise: no lift of 1 mod 2 has order 2"
assert [x for x in window if any(k * x == 0 for k in range(1, 10)) and x != 0] == [], \
    "false-elementwise: only 0 has finite order in the window"
report("tech.split-with-a-section.false-elementwise-coprime-kernel-splits", "Z -> Z/2 on a window (instance only)")

# ---------------------------------------------------------------------------
# tech.split-with-a-section.false-abstractly-split-means-split

G = direct(cyclic(2), D4)
ZG = G.centre()
assert ZG == frozenset((a, z) for a in (0, 1) for z in [(0, 0), (2, 0)]), "false-abstractly: the centre"
assert all(G.order(x) <= 2 for x in ZG), "false-abstractly: the centre is a Klein group"
QG = quotient(G, ZG)
assert QG.n == 4 and all(QG.order(c) <= 2 for c in QG.E), "false-abstractly: G/N is a Klein group"
invs = [x for x in G.E if G.order(x) == 2 and x not in ZG]
assert sorted(invs) == sorted((a, (i, 1)) for a in (0, 1) for i in range(4)), "false-abstractly: the eight involutions"
for x in invs:
    for y in invs:
        commute = G.mul(x, y) == G.mul(y, x)
        assert commute == ((x[1][0] - y[1][0]) % 2 == 0), "false-abstractly: commute iff i = j mod 2"
        if commute:
            assert G.mul(x, y) in ZG, "false-abstractly: then the product is central"
assert G.complements(ZG) == [], "false-abstractly: N has no complement"
Mm = frozenset((0, g) for g in D4.gen([(2, 0), (0, 1)]))
Kk = frozenset([(0, (0, 0)), (1, (0, 0)), (0, (1, 1)), (1, (1, 1))])
assert G.is_normal(Mm) and all(G.order(x) <= 2 for x in Mm) and len(Mm) == 4, "false-abstractly: M"
assert G.gen(Kk) == Kk and all(G.order(x) <= 2 for x in Kk), "false-abstractly: K is a Klein group"
assert len(Mm & Kk) == 1 and len(Mm) * len(Kk) == G.n, "false-abstractly: G = M x| K"
assert G.conj((0, (1, 1)), (0, (0, 1))) == (0, (2, 1)), "false-abstractly: (0, rs) conjugates (0, s) to (0, r^2 s)"
assert isomorphic(sub(G, Mm), sub(G, ZG)) and isomorphic(sub(G, Kk), QG), "false-abstractly: M = N, K = G/N"
assert not G.abelian(), "false-abstractly: G is not abelian"


def abstract_witnesses(G):
    found = []
    normals = G.normal_subgroups()
    for N in normals:
        if N == frozenset(G.E) or len(N) == 1 or G.complements(N):
            continue
        GN, QN = sub(G, N), quotient(G, N)
        for N2 in normals:
            if len(N2) != len(N) or not isomorphic(sub(G, N2), GN):
                continue
            for H2 in G.complements(N2):
                if isomorphic(sub(G, H2), QN):
                    found.append((N, N2))
    return found


assert abstract_witnesses(G), "false-abstractly: C_2 x D_4 is a witness"
for H_ in SMALL:
    assert abstract_witnesses(H_) == [], f"false-abstractly: no witness of order {H_.n} ({H_.name})"
report("tech.split-with-a-section.false-abstractly-split-means-split",
       "C_2 x D_4 over its centre; none of the 28 groups of order <= 15 is a witness")

# ---------------------------------------------------------------------------
# Near techniques (not units): the finite computations

A42 = abelian(4, 2)
u1 = A42.gen([(2, 1)])
assert len(u1) == 2 and A42.order((1, 0)) == 4 and len(A42.gen([(1, 0)]) & u1) == 1, "near: <(1,0)> complements <(2,1)>"
assert A42.complements(A42.gen([(1, 0)])), "near: <(1,0)> has a complement"
A82 = abelian(8, 2)
u2 = A82.gen([(2, 1)])
Q82 = quotient(A82, u2)
c = Q82.look[(1, 0)]
assert Q82.n == 4 and Q82.order(c) == 4, "near: the quotient is cyclic of order 4"
assert sorted(c) == [(1, 0), (3, 1), (5, 0), (7, 1)] and all(A82.order(g) == 8 for g in c), "near: lifts of order 8"
assert A82.complements(u2) == [], "near: <(2,1)> has no complement in Z/8 x Z/2"
assert [3 * g % 9 for g in (1, 4, 7)] == [3, 3, 3], "near: Z/9 -> Z/3"
Q8 = dicyclic(2)
assert all(Q8.order(x) == 4 for x in Q8.E if x not in Q8.centre()), "near: Q_8 outside its centre"
Aev = {(x, y) for x in range(-12, 13) for y in range(-12, 13) if (x + y) % 2 == 0}
assert all(((x - y) % 2 == 0) for x, y in Aev) and all((x - y) // 2 * 2 + y == x for x, y in Aev), \
    "near: (x, y) = ((x - y)/2)(2, 0) + y(1, 1)"
# Z^2 over D = <(1, 1)>, on a window
W = range(-12, 13)
Dw = {(k, k) for k in range(-30, 31)}
retr = lambda v: (v[1], v[1])  # (x, y) -> y(1, 1)
for x in W:
    for y in W:
        assert (x, y) == (y + (x - y), y), "near: (x, y) = y(1, 1) + (x - y)(1, 0)"
        assert retr((x, y)) in Dw and (retr((x, y)) == (0, 0)) == (y == 0), "near: the retraction, kernel <(1, 0)>"
        assert ((x - y) == 0) == ((x, y) in Dw), "near: (x, y) -> x - y has kernel D"
assert all(retr(d) == d for d in Dw), "near: the retraction is the identity on D"
assert [k for k in W if k != 0 and (k, 0) in Dw] == [], "near: no non-zero multiple of (1, 0) lies in D"
assert (2, 0) == (1 + 1, 1 - 1), "near: 2(1, 0) = (1, 1) + (1, -1)"
assert [d for d in Dw if (2 * d[0], 2 * d[1]) == (1, 1)] == [], "near: no d in D with 2d = (1, 1)"
assert (1 - 0) == 1, "near: (1, 0) maps to the generator 1 of Z^2/D = Z"
report("Near techniques", "Z/4 x Z/2, Z/8 x Z/2, Z/9, Q_8, the subgroup of Z^2 of even coordinate sum, Z^2 over <(1, 1)>")

# ---------------------------------------------------------------------------
# Exercise 1 (instances only)

f = lambda x, y: 2 * x - 3 * y
assert f(6, 4) == 0 and f(2, 1) == 1, "x.01: f kills (6, 4) and f(2, 1) = 1"
sols = [(x, y) for x in range(-30, 31) for y in range(-30, 31) if f(x, y) == 0]
assert all(x % 3 == 0 and y == 2 * x // 3 for x, y in sols), "x.01: ker f = <(3, 2)>"


def in_L(v):
    return v[0] % 6 == 0 and v[1] == 4 * (v[0] // 6)


for t in range(-10, 11):
    assert in_L((3 * t, 2 * t)) == (t % 2 == 0), "x.01: (3t, 2t) in L iff t even"
assert (5 - 2, 3 - 1) == (3, 2) and not in_L((3, 2)), "x.01: the two lifts of 1 differ by the torsion element"
# objection 9: diagonalising with the change of basis kept gives one complement
assert 3 * 1 - 2 * 1 == 1 and (6, 4) == (2 * 3, 2 * 2), "x.01: (3,2), (1,1) is a basis of Z^2 and (6,4) = 2(3,2)"
assert in_L((5 + 1, 3 + 1)) and f(1, 1) == -1, "x.01: [(5,3)] = -[(1,1)], so <[(1,1)]> = <[(5,3)]>"
report("x.tech.split-with-a-section.01", "f, its kernel and the two lifts (instances on a window); the basis (3,2), (1,1)")

# ---------------------------------------------------------------------------
# Exercise 3: U(16)

U16 = [u for u in range(16) if u % 2]
assert sorted(u for u in U16 if u % 8 == 1) == [1, 9], "x.03: the kernel of reduction mod 8"
assert sorted(set(u % 8 for u in U16)) == [1, 3, 5, 7], "x.03 step 1: reduction mod 8 is onto U(8)"
assert all((u * v) % 8 == ((u % 8) * (v % 8)) % 8 for u in U16 for v in U16), "x.03 step 1: a homomorphism"
assert 3 * 3 % 8 == 1 and 7 * 7 % 8 == 1 and 3 * 7 % 8 == 5, "x.03 step 2: 3, 7 of order 2 in U(8), 3 * 7 = 5"
assert sorted(set(pow(3, i, 8) * pow(7, j, 8) % 8 for i in range(2) for j in range(2))) == [1, 3, 5, 7], \
    "x.03 step 2: U(8) = <3> x <7>"
assert 7 * 7 % 16 == 1, "x.03: the lift 7 does satisfy 7^2 = 1 in U(16)"
assert 3 * 3 % 16 == 9 and 11 * 11 % 16 == 9, "x.03: both lifts of 3 square to 9"
assert sorted(u for u in U16 if u % 8 == 3) == [3, 11], "x.03: the lifts of 3"
assert [pow(3, j, 16) for j in range(1, 5)] == [3, 9, 11, 1], "x.03: 3 has order 4"
assert sorted(set(pow(3, i, 16) * pow(15, j, 16) % 16 for i in range(4) for j in range(2))) == U16, \
    "x.03: U(16) = <3> x <15>"
report("x.tech.split-with-a-section.03", "U(16): steps 1 and 2, kernel {1, 9}, 7^2 = 1, lifts 3 and 11 square to 9, U(16) = <3> x <15>")

# ---------------------------------------------------------------------------
# Exercise 5: Dic_3

Dic3 = dicyclic(3)
a1, b1 = (1, 0), (0, 1)
assert Dic3.n == 12 and Dic3.order(a1) == 6 and Dic3.order(b1) == 4, "x.05: orders of a and b"
assert all(Dic3.order((i, 1)) == 4 and Dic3.mul((i, 1), (i, 1)) == (3, 0) for i in range(6)), "x.05: (a^i b)^2 = a^3"
assert [x for x in Dic3.E if Dic3.order(x) == 2] == [(3, 0)], "x.05: a^3 is the only involution"
Na2, Na3, Na = Dic3.gen([(2, 0)]), Dic3.gen([(3, 0)]), Dic3.gen([a1])
for Nx in (Na2, Na3, Na):
    assert Dic3.is_normal(Nx), "x.05: normal"
Q2 = quotient(Dic3, Na2)
assert Q2.order(Q2.look[b1]) == 4, "x.05: the quotient by <a^2> is cyclic of order 4"
assert len(Dic3.gen([b1]) & Na2) == 1, "x.05 (a): <b> is a complement"
assert not quotient(Dic3, Na3).abelian(), "x.05 (b): the quotient by <a^3> is not abelian"
assert Dic3.complements(Na2) and not Dic3.complements(Na3) and not Dic3.complements(Na), "x.05: which split"
report("x.tech.split-with-a-section.05", "Dic_3: (a) splits, (b) and (c) do not")

# ---------------------------------------------------------------------------
# Exercise 6 (instances only)

for x in range(-15, 16):
    for y in range(-15, 16):
        if (y - 3 * x) % 5 == 0:
            k = (y - 3 * x) // 5
            assert (x * 1 + k * 0, x * 3 + k * 5) == (x, y), "x.06: (x, y) = x(1,3) + k(0,5)"
assert 1 * 5 - 3 * 0 == 5, "x.06: the determinant is 5"
report("x.tech.split-with-a-section.06", "the basis (1,3), (0,5) on a window; determinant 5")

# ---------------------------------------------------------------------------
# Exercise 7 (instances only): SL_2(Z) mod 2

I2 = ident(2)
rng = range(-6, 7)
inv2 = []
for p, q, r2, t2 in product(rng, repeat=4):
    Mx = ((p, q), (r2, t2))
    if det2(Mx) == 1 and Mx != I2 and matmul(Mx, Mx) == I2:
        inv2.append(Mx)
assert inv2 == [((-1, 0), (0, -1))], "x.07: -I is the only involution in the box"
E1, E2 = ((1, 1), (0, 1)), ((1, 0), (1, 1))
e1, e2 = E1, E2
assert matpow(e1, 2, 2) == I2 and matpow(e2, 2, 2) == I2, "x.07: E and E' have order 2 mod 2"
pe = matmul(e1, e2, 2)
assert pe == ((0, 1), (1, 1)) and matpow(pe, 3, 2) == I2 and pe != I2, "x.07: the product has order 3 mod 2"
W = ((0, 1), (1, 0))
assert det2(W) % 2 == 1 and matmul(W, W) == I2, "x.07: W in SL_2(F_2) of order 2"
report("x.tech.split-with-a-section.07", "involutions of SL_2(Z) with entries |.| <= 6; surjectivity mod 2")

# ---------------------------------------------------------------------------
# Exercise 8 (instances only): the integer Heisenberg group


def hm(x, y, z):
    return ((1, x, z), (0, 1, y), (0, 0, 1))


for (x1, y1, z1, x2, y2, z2) in product(range(-2, 3), repeat=6):
    assert matmul(hm(x1, y1, z1), hm(x2, y2, z2)) == hm(x1 + x2, y1 + y2, z1 + z2 + x1 * y2), "x.08: product"
Xm, Xinv = hm(1, 0, 0), hm(-1, 0, 0)
assert matmul(Xm, Xinv) == ident(3), "x.08: X^-1"
for y, z in product(range(-4, 5), repeat=2):
    assert matmul(matmul(Xm, hm(0, y, z)), Xinv) == hm(0, y, z + y), "x.08: the action (y, z) -> (y, y + z)"
report("x.tech.split-with-a-section.08", "product formula and action on a window")

# ---------------------------------------------------------------------------
# Exercise 9: Z/4 x Z/4

A44 = abelian(4, 4)
for C in A44.subgroups():
    if len(C) == 4 and any(A44.order(x) == 4 for x in C):
        assert A44.complements(C), "x.09 (a): a cyclic subgroup of order 4 has a complement"
    if len(C) == 2:
        assert not A44.complements(C), "x.09 (b): a subgroup of order 2 has no complement"
assert sorted(A44.gen([(1, 2)])) == [(0, 0), (1, 2), (2, 0), (3, 2)], "x.09: multiples of (1, 2)"
assert len(A44.gen([(1, 2)]) & A44.gen([(0, 1)])) == 1, "x.09: <(0,1)> complements <(1,2)>"
assert sorted(set(A44.mul(x, x) for x in A44.E)) == [(0, 0), (0, 2), (2, 0), (2, 2)], "x.09: 2A"
assert sorted(x for x in A44.E if A44.order(x) == 2) == [(0, 2), (2, 0), (2, 2)], "x.09: three involutions"
report("x.tech.split-with-a-section.09", "Z/4 x Z/4: all cyclic subgroups of order 4 split, none of order 2 does")

# ---------------------------------------------------------------------------
# Exercise 12 (instances): H(F_p) for p = 2, 3, 5

for p in (2, 3, 5):
    Hp = heis(p)
    Zp = frozenset((0, 0, z) for z in range(p))
    assert Hp.is_normal(Zp) and all(Hp.mul(z, g) == Hp.mul(g, z) for z in Zp for g in Hp.E), "x.12: Z central"
    Qp = quotient(Hp, Zp)
    assert Qp.abelian() and Qp.n == p * p and all(Qp.order(c) in (1, p) for c in Qp.E), "x.12: H/Z = C_p x C_p"
    for a in range(p):
        for b in range(p):
            assert Hp.mul((1, 0, a), (0, 1, b)) == (1, 1, (a + b + 1) % p), "x.12: first product"
            assert Hp.mul((0, 1, b), (1, 0, a)) == (1, 1, (a + b) % p), "x.12: second product"
    def comm(g, h):
        return Hp.m(g, h, Hp.inv[g], Hp.inv[h])

    for a in range(p):
        for b in range(p):
            assert comm((1, 0, a), (0, 1, b)) == (0, 0, 1), "x.12: [h(1,0,a), h(0,1,b)] = h(0,0,1) for every choice"
    seen = {}
    for g in Hp.E:
        for h in Hp.E:
            key = (g[0], g[1], h[0], h[1])
            assert seen.setdefault(key, comm(g, h)) == comm(g, h), "x.12: commutators depend only on the cosets of Z"
    if p == 5:
        # complements would have order 25; their existence is ruled out by the commutator computation
        pass
    else:
        assert Hp.complements(Zp) == [], "x.12: no complement"
    if p > 2:
        assert all(Hp.order(g) in (1, p) for g in Hp.E), "x.12: exponent p"
        assert len(good_elements(Hp, Zp, Qp)) == Qp.n, "x.12: every element lifts to its order"
assert isomorphic(heis(2), dihedral(4)), "x.12: H(F_2) is D_4"
report("x.tech.split-with-a-section.12", "p = 2, 3, 5: commutator of lifts, products of lifts, quotient, exponent; no complement for p = 2, 3")

# ---------------------------------------------------------------------------
# Exercise 13 (instances): the subgroup of Q/Z with denominators dividing 720

DEN = 720
Qz = cyclic(DEN)  # k stands for k/720
assert sorted(k for k in Qz.E if (2 * k) % DEN == 360) == [180, 540], "x.13: the lifts of 1/2 are 1/4, 3/4"
assert Qz.order(180) == 4 and Qz.order(540) == 4, "x.13: of order 4"
P2 = frozenset(k for k in Qz.E if Qz.order(k) in (1, 2, 4, 8, 16))
R2 = frozenset(k for k in Qz.E if Qz.order(k) % 2 == 1)
assert len(P2 & R2) == 1 and len(set((x + y) % DEN for x in P2 for y in R2)) == DEN, "x.13 (b): P + R, P and R meet in 0"
report("x.tech.split-with-a-section.13", "denominators dividing 720: lifts of 1/2, and the splitting P + R")

# ---------------------------------------------------------------------------
# Exercise 14: GL_2(Z) modulo 2

Am = ((0, -1), (1, -1))
Bm = ((0, 1), (1, 0))
assert matmul(Am, Am) == ((-1, 1), (-1, 0)) and matpow(Am, 3) == I2, "x.14: A^2 and A^3 = I"
assert matmul(Bm, Bm) == I2, "x.14: B^2 = I"
BA = matmul(Bm, Am)
assert BA == ((1, -1), (0, -1)) and matmul(BA, BA) == I2, "x.14: BA and (BA)^2 = I"
red = lambda Mx: tuple(tuple(x % 2 for x in row) for row in Mx)
Abar, Bbar = red(Am), red(Bm)
assert Abar == ((0, 1), (1, 1)) and Bbar == ((0, 1), (1, 0)), "x.14: reductions"
assert matpow(Abar, 3, 2) == I2 and matpow(Bbar, 2, 2) == I2 and matpow(matmul(Bbar, Abar, 2), 2, 2) == I2, \
    "x.14: the relations in GL_2(F_2)"
GL2F2 = [Mx for Mx in (((p, q), (r2, t2)) for p, q, r2, t2 in product(range(2), repeat=4)) if det2(Mx) % 2 == 1]
assert len(GL2F2) == 6, "x.14: |GL_2(F_2)| = 6"
GF = Grp(GL2F2, lambda X_, Y_: matmul(X_, Y_, 2))
assert GF.gen([Abar, Bbar]) == frozenset(GL2F2), "x.14: Abar, Bbar generate"
GZ = Grp([I2], matmul)  # only used for gen
HAB = GZ.gen([Am, Bm])
assert len(HAB) == 6 and HAB == frozenset([I2, Am, matmul(Am, Am), Bm, matmul(Am, Bm), matmul(matmul(Am, Am), Bm)]), \
    "x.14: <A, B> has the six elements listed"
assert [Mx for Mx in HAB if red(Mx) == I2] == [I2], "x.14: <A, B> meets the kernel only in I"
assert sorted(map(red, HAB)) == sorted(GL2F2), "x.14: <A, B> maps onto GL_2(F_2)"
Fib = ((0, 1), (1, 1))
assert matpow(Fib, 3) == ((1, 2), (2, 3)), "x.14: the cube of the first lift"
assert matpow(((1, 1), (0, 1)), 2) == ((1, 2), (0, 1)), "x.14: the square of the elementary matrix"
report("x.tech.split-with-a-section.14", "lifts A, B, the relations, <A, B> of order 6 meeting the kernel in I")

# ---------------------------------------------------------------------------
# Exercise 15 (instances): sections of W_n^+ -> S_n, by the Coxeter relations


def sp_mul(a, b):
    pa, ea = a
    pb, eb = b
    n = len(pa)
    return (tuple(pa[pb[j]] for j in range(n)), tuple(eb[j] * ea[pb[j]] for j in range(n)))


def sp_det(a):
    p, e = a
    d = sign(p)
    for x in e:
        d *= x
    return d


def sp_pow(a, k):
    n = len(a[0])
    r_ = (tuple(range(n)), (1,) * n)
    for _ in range(k):
        r_ = sp_mul(r_, a)
    return r_


def count_sections(n, stop_at=None):
    Id = (tuple(range(n)), (1,) * n)
    lifts = []
    for i in range(n - 1):
        p = list(range(n))
        p[i], p[i + 1] = p[i + 1], p[i]
        p = tuple(p)
        L = [(p, e) for e in product((1, -1), repeat=n) if sp_det((p, e)) == 1]
        lifts.append([x for x in L if sp_mul(x, x) == Id])
    count = 0

    def extend(chosen):
        nonlocal count
        i = len(chosen)
        if i == n - 1:
            count += 1
            return
        for x in lifts[i]:
            ok = True
            for j, y in enumerate(chosen):
                k = 3 if j == i - 1 else 2
                if sp_pow(sp_mul(y, x), k) != Id:
                    ok = False
                    break
            if ok:
                extend(chosen + [x])

    extend([])
    return count


counts = [count_sections(n) for n in (2, 3, 4, 5)]
assert counts == [0, 4, 0, 16], "x.15: numbers of homomorphic sections for n = 2..5"
assert count_sections(6) == 0, "x.15: none for n = 6"
for n in (3, 5):
    secn = {s: (s, (sign(s),) * n) for s in permutations(range(n))}
    for s in secn:
        assert sp_det(secn[s]) == 1, "x.15: sgn(sigma) P_sigma has determinant 1"
    for s in secn:
        for t in secn:
            assert sp_mul(secn[s], secn[t]) == secn[pmul(s, t)], "x.15: sgn(sigma) P_sigma is a homomorphism"
report("x.tech.split-with-a-section.15", "sections for n = 2..6: 0, 4, 0, 16, 0; sgn(sigma) P_sigma for n = 3, 5")
