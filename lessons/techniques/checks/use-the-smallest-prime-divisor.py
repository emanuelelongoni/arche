"""Checks of the concrete claims in lessons/techniques/use-the-smallest-prime-divisor.md.

Run from the repository root:
    python3 lessons/techniques/checks/use-the-smallest-prime-divisor.py
Plain Python; no packages needed.

Every group is built by hand and stored with its full multiplication table. Groups are
either permutation groups (a permutation of 0..n-1 is a tuple p with p[i] the image of i,
composed right to left), or groups Z/m x| Z/n with product (a, b)(c, d) = (a + t^b c, b + d)
as in the lesson, or direct products of these. Subgroups are found by closing up sets of
generators. Normality, centres, element orders and counts of subgroups are computed from
the table; none of the theorems of the lesson is used.
"""
from itertools import combinations
from math import factorial, gcd


def done(unit):
    print("ok", unit)


# --- groups ---------------------------------------------------------------------------
class Grp:
    def __init__(self, elems, mul, name):
        self.el = list(elems)
        self.name = name
        idx = {x: i for i, x in enumerate(self.el)}
        n = len(self.el)
        self.t = [[idx[mul(x, y)] for y in self.el] for x in self.el]
        self.e = next(i for i in range(n) if all(self.t[i][j] == j for j in range(n)))
        self.inv = [next(j for j in range(n) if self.t[i][j] == self.e) for i in range(n)]
        self._ord = {}

    def __len__(self):
        return len(self.el)

    def mul(self, i, j):
        return self.t[i][j]

    def order(self, i):
        if i not in self._ord:
            k, x = 1, i
            while x != self.e:
                x, k = self.t[x][i], k + 1
            self._ord[i] = k
        return self._ord[i]

    def closure(self, gens):
        seen, todo = {self.e}, [self.e]
        while todo:
            g = todo.pop()
            for x in gens:
                h = self.t[g][x]
                if h not in seen:
                    seen.add(h)
                    todo.append(h)
        return frozenset(seen)

    def conj(self, g, x):
        return self.t[self.t[g][x]][self.inv[g]]

    def conj_set(self, g, S):
        return frozenset(self.conj(g, x) for x in S)

    def is_normal(self, S):
        return all(self.conj(g, x) in S for g in range(len(self)) for x in S)

    def centre(self):
        n = len(self)
        return frozenset(i for i in range(n) if all(self.t[i][j] == self.t[j][i] for j in range(n)))

    def is_abelian(self):
        return len(self.centre()) == len(self)

    def centraliser(self, S):
        return frozenset(g for g in range(len(self)) if all(self.t[g][x] == self.t[x][g] for x in S))

    def normaliser(self, S):
        return frozenset(g for g in range(len(self)) if self.conj_set(g, S) == S)

    def cyclic_subgroups(self, order):
        return {self.closure([i]) for i in range(len(self)) if self.order(i) == order}

    def subgroups_2gen(self):
        if hasattr(self, "_subs"):
            return self._subs
        n = len(self)
        out = {self.closure([i]) for i in range(n)}
        for i, j in combinations(range(n), 2):
            out.add(self.closure([i, j]))
        self._subs = out
        return out

    def core(self, H):
        out = set(H)
        for g in range(len(self)):
            out &= self.conj_set(g, H)
        return frozenset(out)


def gen_elems(gens, mul, e):
    seen, todo = {e}, [e]
    while todo:
        g = todo.pop()
        for x in gens:
            h = mul(g, x)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return seen


def perm(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def pmul(p, q):
    return tuple(p[i] for i in q)


def permgroup(n, gens, name):
    return Grp(gen_elems(gens, pmul, tuple(range(n))), pmul, name)


def semi(m, n, t, name):
    """Z/m x|_t Z/n with (a, b)(c, d) = (a + t^b c, b + d)."""
    assert pow(t, n, m) == 1 % m, (m, n, t)
    elems = [(a, b) for a in range(m) for b in range(n)]
    return Grp(elems, lambda x, y: ((x[0] + pow(t, x[1], m) * y[0]) % m, (x[1] + y[1]) % n), name)


def cyc(n):
    return semi(n, 1, 1, f"C{n}")


def dih(n):
    return semi(n, 2, n - 1, f"D{n}")


def direct(G, H, name=None):
    elems = [(i, j) for i in range(len(G)) for j in range(len(H))]
    return Grp(elems, lambda x, y: (G.t[x[0]][y[0]], H.t[x[1]][y[1]]), name or f"{G.name}x{H.name}")


def phi(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


def smallest_prime(n):
    return next(d for d in range(2, n + 1) if n % d == 0)


def normal_subgroups_of_order(G, k, cyclic=False):
    subs = G.cyclic_subgroups(k) if cyclic else {S for S in G.subgroups_2gen() if len(S) == k}
    return [S for S in subs if G.is_normal(S)]


S3 = permgroup(3, [perm(3, (1, 2)), perm(3, (1, 2, 3))], "S3")
S4 = permgroup(4, [perm(4, (1, 2)), perm(4, (1, 2, 3, 4))], "S4")
A4 = permgroup(4, [perm(4, (1, 2), (3, 4)), perm(4, (1, 2, 3))], "A4")
Q8 = permgroup(8, [perm(8, (1, 2, 3, 4), (5, 6, 7, 8)), perm(8, (1, 5, 3, 7), (2, 8, 4, 6))], "Q8")
D4, D5, D6, D15 = dih(4), dih(5), dih(6), dih(15)
F20 = semi(5, 4, 2, "F20")
F21 = semi(7, 3, 2, "F21")
F55 = semi(11, 5, 3, "F55")
Dic3 = semi(3, 4, 2, "Dic3")
Dic5 = semi(5, 4, 4, "Dic5")
C5F21 = direct(cyc(5), F21, "C5xF21")
assert len(Q8) == 8 and not Q8.is_abelian() and sum(1 for i in range(8) if Q8.order(i) == 2) == 1
assert len(S4) == 24 and len(A4) == 12 and len(F21) == 21 and not F21.is_abelian()


def rot_refl(G, n):
    """In dih(n): r = (1, 0), s = (0, 1)."""
    idx = {x: i for i, x in enumerate(G.el)}
    return idx[(1, 0)], idx[(0, 1)], idx


# --- Problem 1 ------------------------------------------------------------------------
for G in (cyc(105), C5F21):
    subs35 = {S for S in G.subgroups_2gen() if len(S) == 35}
    assert len(subs35) == 1 and G.is_normal(next(iter(subs35))), G.name
assert gcd(105, factorial(3)) == 3 and gcd(35, 3) == 1
done("Problem 1 (orders 105: one subgroup of order 35, normal)")

# --- Problem 2 ------------------------------------------------------------------------
assert smallest_prime(1001) == 7 and 1001 == 7 * 11 * 13 and phi(7) == 6 and gcd(1001, 6) == 1
done("Problem 2 (gcd(1001, 6) = 1)")

# --- Problem 3 ------------------------------------------------------------------------
twice_odd = [dih(3), dih(5), dih(7), dih(9), D15, cyc(10), cyc(30), direct(cyc(3), S3),
             direct(cyc(3), D5), direct(cyc(5), S3), dih(21)]
for G in twice_odd:
    n = len(G)
    assert n % 2 == 0 and (n // 2) % 2 == 1
    odd = frozenset(i for i in range(n) if G.order(i) % 2 == 1)
    assert G.closure(list(odd)) == odd and len(odd) == n // 2 and G.is_normal(odd), G.name
    # the left-multiplication permutation of an involution is odd: n/2 transpositions
    t = next(i for i in range(n) if G.order(i) == 2)
    assert all(G.t[t][x] != x for x in range(n)) and (n // 2) % 2 == 1
done("Problem 3 (odd-order elements form a subgroup of index 2, in 11 groups of order 2m)")

# --- The move, "What it gives" (use 3 in Dic3) ---------------------------------------
# Dic3: cyclic Sylow 2-subgroup, normal 2-complement K of order 3, G/K cyclic of order 4,
# and the preimage of its subgroup of index 2 is a normal subgroup of order 6 and index 2.
K3 = normal_subgroups_of_order(Dic3, 3, cyclic=True)
assert len(K3) == 1
idx2_dic3 = [S for S in Dic3.subgroups_2gen() if len(S) == 6]
assert len(idx2_dic3) == 1 and Dic3.is_normal(idx2_dic3[0]) and K3[0] <= idx2_dic3[0]
assert any(Dic3.order(i) == 4 for i in range(12))
done("The move (use 3 in Dic3: a normal subgroup of order 6 and index 2)")

# --- eg-index-two ---------------------------------------------------------------------
expect = {"S4": 1, "D4": 3, "D6": 3, "Q8": 3, "A4": 0}
for G in (S4, D4, D6, Q8, A4):
    idx2 = [S for S in G.subgroups_2gen() if 2 * len(S) == len(G)]
    assert len(idx2) == expect[G.name], (G.name, len(idx2))
    assert all(G.is_normal(S) for S in idx2)
r, s, idx = rot_refl(D4, 4)
named = {frozenset(idx[(a, 0)] for a in range(4)),
         frozenset(idx[x] for x in [(0, 0), (2, 0), (0, 1), (2, 1)]),
         frozenset(idx[x] for x in [(0, 0), (2, 0), (1, 1), (3, 1)])}
assert named == {S for S in D4.subgroups_2gen() if len(S) == 4}
r6, s6, i6 = rot_refl(D6, 6)
named6 = {D6.closure([r6]), D6.closure([i6[(2, 0)], s6]), D6.closure([i6[(2, 0)], i6[(1, 1)]])}
assert all(len(S) == 6 for S in named6) and len(named6) == 3
assert named6 == {S for S in D6.subgroups_2gen() if len(S) == 6}
assert {S for S in Q8.subgroups_2gen() if len(S) == 4} == Q8.cyclic_subgroups(4) and len(Q8.cyclic_subgroups(4)) == 3
done("tech.use-the-smallest-prime-divisor.eg-index-two")

# --- eg-index-p -----------------------------------------------------------------------
table = [(105, 3, True, 3), (385, 5, True, 5), (567, 3, True, 3), (48, 3, False, 6), (20, 5, False, 20)]
for n, p, smallest, g in table:
    assert (smallest_prime(n) == p) == smallest and gcd(n, factorial(p)) == g, n
assert 385 == 5 * 7 * 11 and 567 == 3 ** 4 * 7
S4C2 = permgroup(6, [perm(6, (1, 2)), perm(6, (1, 2, 3, 4)), perm(6, (5, 6))], "S4xC2")
pidx = {x: i for i, x in enumerate(S4C2.el)}
D4C2 = S4C2.closure([pidx[perm(6, (1, 2, 3, 4))], pidx[perm(6, (1, 3))], pidx[perm(6, (5, 6))]])
assert len(S4C2) == 48 and len(D4C2) == 16 and not S4C2.is_normal(D4C2)
assert S4C2.conj(pidx[perm(6, (1, 2))], pidx[perm(6, (1, 3))]) == pidx[perm(6, (2, 3))]
assert pidx[perm(6, (2, 3))] not in D4C2
F20_4 = [S for S in F20.subgroups_2gen() if len(S) == 4]
assert len(F20_4) == 5 and not any(F20.is_normal(S) for S in F20_4)
# the conclusions of the last two rows: the core of D4 x C2 has order 8, so G/N has order 6;
# the core of a subgroup of order 4 in F20 is trivial, so G/N is all of G
assert len(S4C2.core(D4C2)) == 8 and len(S4C2) // len(S4C2.core(D4C2)) == 6
assert all(F20.core(S) == {F20.e} for S in F20_4)
done("tech.use-the-smallest-prime-divisor.eg-index-p")

# --- eg-central-and-cyclic-quotient ---------------------------------------------------
for q in (3, 5, 7):
    assert len(normal_subgroups_of_order(cyc(2 * q), 2, cyclic=True)) == 1
    Dq = dih(q)
    assert len(Dq.cyclic_subgroups(2)) == q and normal_subgroups_of_order(Dq, 2, cyclic=True) == []
A3 = S3.closure([next(i for i in range(6) if S3.order(i) == 3)])
assert S3.is_normal(A3) and not S3.is_abelian() and gcd(6, 3 - 1) == 2
done("tech.use-the-smallest-prime-divisor.eg-central-and-cyclic-quotient")


# --- eg-order-pqr ---------------------------------------------------------------------
def check_pqr(G, q, r):
    R = G.cyclic_subgroups(r)
    assert len(R) == 1 and G.is_normal(next(iter(R))), G.name
    assert any(G.is_normal(S) for S in G.cyclic_subgroups(q * r)) or \
        any(len(S) == q * r and G.is_normal(S) for S in G.subgroups_2gen()), G.name


thirty = [cyc(30), D15, direct(cyc(3), D5), direct(cyc(5), S3)]
for G in thirty:
    check_pqr(G, 3, 5)
for G in (cyc(105), C5F21):
    check_pqr(G, 5, 7)
assert len(C5F21.cyclic_subgroups(3)) == 7
# counting would do each step: a subgroup of order v in a group of order uv, u < v primes,
# has n_v dividing u and 1 mod v, so n_v = 1
small_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
for i, u in enumerate(small_primes):
    for v in small_primes[i + 1:]:
        assert [d for d in (1, u) if d % v == 1] == [1], (u, v)
# counting reaches Problem 1 by a detour: n_7 in {1, 15}, n_5 in {1, 21}, 174 > 105, and
# a subgroup of order 35 normalising P_7 (or P_5) gives n_7 (or n_5) <= 105/35 = 3
assert [d for d in (1, 3, 5, 15) if d % 7 == 1] == [1, 15] and [d for d in (1, 3, 7, 21) if d % 5 == 1] == [1, 21]
assert 15 * 6 + 21 * 4 == 174 > 105 and 105 // 35 == 3 < 15 and 3 < 21
assert [d for d in (1, 5) if d % 7 == 1] == [1] and [d for d in (1, 7) if d % 5 == 1] == [1]  # order 35
for G in (cyc(105), C5F21):
    P5, P7 = G.cyclic_subgroups(5), G.cyclic_subgroups(7)
    assert len(P5) == 1 and len(P7) == 1, G.name
    P57 = G.closure(list(next(iter(P5)) | next(iter(P7))))
    assert len(P57) == 35 and any(G.order(i) == 35 for i in P57) and P57 <= G.normaliser(next(iter(P7)))
done("tech.use-the-smallest-prime-divisor.eg-order-pqr")

# --- eg-cyclic-sylow-complement -------------------------------------------------------
for p in (2, 3, 5, 7):
    a = 1
    while p ** a <= 49:
        assert phi(p ** a) == p ** (a - 1) * (p - 1)
        a += 1
for G, two, odd in ((cyc(12), 4, 3), (Dic3, 4, 3), (cyc(20), 4, 5), (Dic5, 4, 5), (F20, 4, 5)):
    assert any(G.order(i) == two for i in range(len(G))), G.name  # cyclic Sylow 2-subgroup
    assert all(len(S) != 4 or any(G.order(i) == 4 for i in S) for S in G.subgroups_2gen())
    assert len(normal_subgroups_of_order(G, odd, cyclic=True)) == 1, G.name
P = next(iter(F20.cyclic_subgroups(4)))
assert F20.normaliser(P) == P == F20.centraliser(P)
done("tech.use-the-smallest-prime-divisor.eg-cyclic-sylow-complement")

# --- eg-all-sylow-cyclic-solvable (instance only) -------------------------------------
G = direct(F21, F55, "F21xF55")
assert len(G) == 1155 == 3 * 5 * 7 * 11
el = range(len(G))
K1 = frozenset(i for i in el if G.order(i) % 3 != 0)
K2 = frozenset(i for i in el if gcd(G.order(i), 15) == 1)
K3 = frozenset(i for i in el if G.order(i) in (1, 11))
for K, k in ((K1, 385), (K2, 77), (K3, 11)):
    assert len(K) == k and G.closure(list(K)) == K and G.is_normal(K)
# K1, K2, K3 are exactly the elements of order dividing 385, 77, 11; a subgroup of that
# order has only such elements, so it lies in K_i and equals it (the uniqueness argument)
assert K1 == frozenset(i for i in el if 385 % G.order(i) == 0)
assert K2 == frozenset(i for i in el if 77 % G.order(i) == 0)
assert K3 == frozenset(i for i in el if 11 % G.order(i) == 0)
assert K3 < K2 < K1 and (1155 // 385, 385 // 77, 77 // 11) == (3, 5, 7)
# K1 is C7 x F55 (centre of order 7, not abelian), K2 is C7 x C11 (abelian)
assert sum(1 for a in K1 if all(G.t[a][b] == G.t[b][a] for b in K1)) == 7
assert all(G.t[a][b] == G.t[b][a] for a in K2 for b in K2)
done("tech.use-the-smallest-prime-divisor.eg-all-sylow-cyclic-solvable (instance F21 x F55)")

# --- false-index-p-squared ------------------------------------------------------------
r, s, idx = rot_refl(D4, 4)
Hs = frozenset({D4.e, s})
assert not D4.is_normal(Hs) and D4.conj(r, s) == idx[(2, 1)] and D4.core(Hs) == {D4.e}
H3 = next(iter(A4.cyclic_subgroups(3)))
assert len(A4) // len(H3) == 4 and A4.core(H3) == {A4.e}
assert gcd(8, factorial(4)) == 8 and gcd(12, factorial(4)) == 12
assert all(Q8.is_normal(S) for S in Q8.subgroups_2gen())
done("tech.use-the-smallest-prime-divisor.false-index-p-squared")

# --- false-normal-of-order-p-squared-central ------------------------------------------
R4 = D4.closure([r])
assert D4.is_normal(R4) and not R4 <= D4.centre() and D4.conj(s, r) == D4.inv[r]
assert len(D4) // len(D4.centraliser(R4)) == 2 == phi(4)
i4 = next(iter(Q8.cyclic_subgroups(4)))
assert Q8.is_normal(i4) and not i4 <= Q8.centre()
M27 = semi(9, 3, 4, "M27")
m = {x: i for i, x in enumerate(M27.el)}
N9 = M27.closure([m[(1, 0)]])
assert len(N9) == 9 and M27.is_normal(N9) and not N9 <= M27.centre()
assert M27.conj(m[(0, 1)], m[(1, 0)]) == m[(4, 0)]
V4 = frozenset(i for i in range(12) if A4.order(i) in (1, 2))
assert len(V4) == 4 and A4.is_normal(V4) and not V4 <= A4.centre()
assert len(A4) // len(A4.centraliser(V4)) == 3
done("tech.use-the-smallest-prime-divisor.false-normal-of-order-p-squared-central")

# --- false-abelian-sylow-complement ---------------------------------------------------
assert len(A4.cyclic_subgroups(3)) == 4 and normal_subgroups_of_order(A4, 3, cyclic=True) == []
H3a = next(iter(A4.cyclic_subgroups(3)))
assert {A4.conj_set(g, H3a) for g in range(12)} == A4.cyclic_subgroups(3)  # all conjugate
assert len(A4.normaliser(V4)) // len(A4.centraliser(V4)) == 3
assert normal_subgroups_of_order(S3, 2, cyclic=True) == []
assert len(S3.normaliser(A3)) // len(S3.centraliser(A3)) == 2
assert [n for n in range(2, 12) if smallest_prime(n) ** 2 <= n and n % smallest_prime(n) ** 2 == 0] == [4, 8, 9]
done("tech.use-the-smallest-prime-divisor.false-abelian-sylow-complement")

# --- Near techniques ------------------------------------------------------------------
for G in (cyc(105), C5F21):
    for k in (3, 5):
        for N in normal_subgroups_of_order(G, k, cyclic=True):
            assert N <= G.centre()
N7 = next(iter(C5F21.cyclic_subgroups(7)))
assert C5F21.is_normal(N7) and not N7 <= C5F21.centre()
assert gcd(105, 2) == 1 and gcd(105, 4) == 1 and gcd(105, 6) == 3 and gcd(24, 6) == 6
S4idx = {x: i for i, x in enumerate(S4.el)}
D4inS4 = S4.closure([S4idx[perm(4, (1, 2, 3, 4))], S4idx[perm(4, (1, 3))]])
V4inS4 = frozenset(S4idx[x] for x in [perm(4), perm(4, (1, 2), (3, 4)), perm(4, (1, 3), (2, 4)),
                                      perm(4, (1, 4), (2, 3))])
assert len(D4inS4) == 8 and not S4.is_normal(D4inS4) and S4.core(D4inS4) == V4inS4
assert [d for d in (1, 3) if d % 5 == 1] == [1] and [d for d in (1, 5) if d % 3 == 1] == [1]
done("Near techniques (orders 105, 24, 15)")

# --- Exercise 1 -----------------------------------------------------------------------
assert [n for n in (6, 27, 33, 48, 75) if smallest_prime(n) == 3] == [27, 33, 75]
H2 = frozenset({S3.e, next(i for i in range(6) if S3.order(i) == 2)})
assert not S3.is_normal(H2)
assert not S4C2.is_normal(D4C2) and 3 * len(D4C2) == len(S4C2)
for G in (M27, semi(9, 3, 1, "C9xC3")):
    assert all(G.is_normal(S) for S in G.subgroups_2gen() if 3 * len(S) == 27)
done("x.tech.use-the-smallest-prime-divisor.01")

# --- Exercise 2 -----------------------------------------------------------------------
assert [d for d in (1, 5) if d % 2 == 1] == [1, 5]
f = {x: i for i, x in enumerate(F20.el)}  # (v, b): x -> 2^b x + v
for v in range(5):
    g = f[(v, 1)]
    assert F20.order(g) == 4
fixed = set()
for S in F20_4:
    pts = [x for x in range(5) if all((pow(2, F20.el[i][1], 5) * x + F20.el[i][0]) % 5 == x for i in S)]
    assert len(pts) == 1
    fixed.add(pts[0])
assert fixed == set(range(5))
done("x.tech.use-the-smallest-prime-divisor.02")

# --- Exercise 3 -----------------------------------------------------------------------
sixty_three = [cyc(63), direct(cyc(3), cyc(21)), direct(cyc(3), F21), semi(7, 9, 2, "C7xC9")]
for G in sixty_three:
    assert len(G) == 63
    for N in normal_subgroups_of_order(G, 3, cyclic=True):
        assert N <= G.centre(), G.name
assert any(not G.is_abelian() for G in sixty_three)
r15, s15, i15 = rot_refl(D15, 15)
N3 = D15.closure([i15[(5, 0)]])
assert len(N3) == 3 and D15.is_normal(N3) and not N3 <= D15.centre()
assert D15.conj(s15, i15[(5, 0)]) == i15[(10, 0)] and gcd(30, 2) == 2 and gcd(63, 2) == 1
assert phi(3) == 2 and 63 == 3 ** 2 * 7
done("x.tech.use-the-smallest-prime-divisor.03 (arithmetic, witness and a sample of order 63)")

# --- Exercise 4 -----------------------------------------------------------------------
twelve = {"C12": cyc(12), "Dic3": Dic3, "A4": A4, "C6xC2": direct(cyc(6), cyc(2)), "D6": D6}
has4 = {k for k, G in twelve.items() if any(G.order(i) == 4 for i in range(12))}
assert has4 == {"C12", "Dic3"}
normal3 = {k for k, G in twelve.items() if normal_subgroups_of_order(G, 3, cyclic=True)}
assert normal3 == {"C12", "Dic3", "C6xC2", "D6"}
assert not any(A4.order(i) == 4 for i in range(12))
# third route: n_3 in {1, 4}; n_3 = 4 gives 8 elements of order 3 and leaves 4 (as in A4,
# where those 4 form V4); |Aut(C4)| = 2 is prime to 3
assert [d for d in (1, 2, 4) if d % 3 == 1] == [1, 4] and 4 * 2 + 4 == 12
assert phi(4) == 2 and gcd(3, 2) == 1
assert sum(1 for i in range(12) if A4.order(i) == 3) == 8 and len(A4.cyclic_subgroups(3)) == 4
for k in ("C12", "Dic3"):
    assert len(twelve[k].cyclic_subgroups(3)) == 1
done("x.tech.use-the-smallest-prime-divisor.04")

# --- Exercise 5 (instances only) ------------------------------------------------------
for G in (C5F21, F55, cyc(15), direct(cyc(5), cyc(15)), semi(25, 5, 6, "C25:C5")):
    assert len(G) % 2 == 1
    for N in normal_subgroups_of_order(G, 5, cyclic=True):
        assert N <= G.centre(), G.name
rD5 = D5.closure([rot_refl(D5, 5)[0]])
assert D5.is_normal(rD5) and not rD5 <= D5.centre()
done("x.tech.use-the-smallest-prime-divisor.05 (instances)")

# --- Exercise 6 -----------------------------------------------------------------------
f21 = {x: i for i, x in enumerate(F21.el)}  # (v, b): x -> 2^b x + v on Z/7
P3 = F21.closure([f21[(0, 1)]])
assert len(P3) == 3 and not F21.is_normal(P3) and len(F21.cyclic_subgroups(3)) == 7
c = F21.conj(f21[(1, 0)], f21[(0, 1)])
assert F21.el[c] == (6, 1) and c not in P3  # x -> 2x - 1, which fixes 1
assert len(normal_subgroups_of_order(F21, 7, cyclic=True)) == 1 and not F21.is_abelian()
done("x.tech.use-the-smallest-prime-divisor.06")

# --- Exercise 7 -----------------------------------------------------------------------
assert [d for d in (1, 3, 7, 21) if d % 5 == 1] == [1, 21] and [d for d in (1, 3, 5, 15) if d % 7 == 1] == [1, 15]
assert 21 * 4 + 15 * 6 == 174 > 105
assert len(C5F21.cyclic_subgroups(3)) == 7
sub15 = [S for S in C5F21.subgroups_2gen() if len(S) == 15]
assert sub15 and not any(C5F21.is_normal(S) for S in sub15)
for G in (cyc(105), C5F21):
    assert any(len(S) == 35 and G.is_normal(S) for S in G.subgroups_2gen())
    assert len(G.cyclic_subgroups(7)) == 1
# lines F and A by counting instead: n_7 | 3, n_5 | 3 (in G/S) and n_7 | 5 (in M) are 1
assert [d for d in (1, 3) if d % 7 == 1] == [1] and [d for d in (1, 3) if d % 5 == 1] == [1]
assert [d for d in (1, 5) if d % 7 == 1] == [1]
done("x.tech.use-the-smallest-prime-divisor.07")

# --- Exercise 8 (arithmetic) ----------------------------------------------------------
assert [d for d in (1, 3, 5, 15) if d % 17 == 1] == [1] and gcd(255, 16) == 1
assert [d for d in (1, 17) if d % 5 == 1] == [1] and phi(85) == 64 and gcd(3, 64) == 1
done("x.tech.use-the-smallest-prime-divisor.08 (arithmetic)")

# --- Exercise 9 (instances) -----------------------------------------------------------
odd_groups = [F21, F55, C5F21, M27, semi(19, 3, 7, "F57"), semi(13, 3, 3, "F39")]
for G in odd_groups:
    assert len(G) % 2 == 1
    for x in range(len(G)):
        if x != G.e:
            assert all(G.conj(g, x) != G.inv[x] for g in range(len(G))), G.name
done("x.tech.use-the-smallest-prime-divisor.09 (instances)")


# --- Exercises 10 and 11 (instances) --------------------------------------------------
def ex10_11(G):
    n = len(G)
    p = smallest_prime(n)
    subs = G.subgroups_2gen()
    for H in subs:
        if p * len(H) == n:
            assert G.is_normal(H)
            for K in subs:
                if not K <= H:
                    HK = frozenset(G.t[h][k] for h in H for k in K)
                    KH_ = K & H
                    assert len(HK) == n and len(K) == p * len(KH_)
                    assert all(G.conj(k, x) in KH_ for k in K for x in KH_)
    a = 0
    while n % p ** (a + 1) == 0:
        a += 1
    sylows = [S for S in subs if len(S) == p ** a]
    found = 0
    for N in normal_subgroups_of_order(G, p, cyclic=True):
        assert len(sylows) >= 1 and all(N <= S for S in sylows)
        found += 1
    return found, len(sylows)


tested = {G.name: ex10_11(G) for G in (S3, D5, D6, F21, Dic3, direct(cyc(3), S3))}
assert tested["D6"] == (1, 3) and tested["Dic3"] == (1, 3)
assert all(tested[k][0] == 0 for k in ("S3", "D5", "F21", "C3xS3"))
assert all(A3 <= S for S in S3.subgroups_2gen() if len(S) == 3)
done("x.tech.use-the-smallest-prime-divisor.11 (instances)")

# Exercise 10 as stated: odd order, H of index 3, K (generated by two elements) not in H
odd_with_3 = [F21, M27, semi(9, 3, 1, "C9xC3"), direct(cyc(3), F21), C5F21]
n_pairs = 0
for G in odd_with_3:
    n = len(G)
    assert n % 2 == 1 and n % 3 == 0
    subs = G.subgroups_2gen()
    for H in subs:
        if 3 * len(H) == n:
            assert G.is_normal(H), G.name
            for K in subs:
                if not K <= H:
                    KH_ = K & H
                    HK = frozenset(G.t[h][k] for h in H for k in K)
                    assert len(H) * len(K) // len(KH_) == len(HK) == n
                    assert len(K) == 3 * len(KH_) and all(G.conj(k, x) in KH_ for k in K for x in KH_)
                    n_pairs += 1
assert n_pairs > 0
done("x.tech.use-the-smallest-prime-divisor.10 (instances)")

# --- Exercise 12 (instances) ----------------------------------------------------------
F42 = semi(7, 6, 3, "F42")
two_ten = [cyc(210), dih(105), direct(S3, cyc(35)), direct(cyc(3), dih(35)), direct(cyc(5), dih(21)),
           direct(cyc(7), D15), direct(F21, cyc(10)), direct(cyc(5), F42)]
for G in two_ten:
    assert len(G) == 210
    el = range(210)
    K = frozenset(i for i in el if G.order(i) % 2 == 1)
    L = frozenset(i for i in el if gcd(G.order(i), 6) == 1)
    assert len(K) == 105 and G.closure(list(K)) == K and G.is_normal(K), G.name
    assert len(L) == 35 and G.closure(list(L)) == L and G.is_normal(L), G.name
assert [d for d in (1, 2, 3, 5, 6, 10, 15, 30) if d % 7 == 1] == [1, 15]
assert [d for d in (1, 2, 3, 6, 7, 14, 21, 42) if d % 5 == 1] == [1, 6, 21]
assert 15 * 6 + 21 * 4 == 174 < 210
for G in two_ten:  # the allowed values 6, 15, 21 never occur
    assert len(G.cyclic_subgroups(5)) == 1 and len(G.cyclic_subgroups(7)) == 1, G.name
done("x.tech.use-the-smallest-prime-divisor.12 (instances)")

# --- Exercise 13 (arithmetic and existence) -------------------------------------------
pq = {15: (3, 5), 21: (3, 7), 33: (3, 11), 35: (5, 7), 39: (3, 13), 51: (3, 17), 55: (5, 11), 57: (3, 19)}
ts = {21: 2, 39: 3, 55: 3, 57: 7}
assert {n for n, (p, q) in pq.items() if (q - 1) % p == 0} == set(ts)
for n, (p, q) in pq.items():  # counting: n_q divides p < q and is 1 mod q, so it is 1
    assert p * q == n and p < q and [d for d in (1, p) if d % q == 1] == [1]
for n, t in ts.items():
    p, q = pq[n]
    G = semi(q, p, t, f"F{n}")
    assert len(G) == n and not G.is_abelian() and t % q != 1
done("x.tech.use-the-smallest-prime-divisor.13 (arithmetic and existence)")

# --- Exercise 15 ----------------------------------------------------------------------
assert [d for d in (1, 5) if d % 3 == 1] == [1] and [d % 5 for d in (1, 3, 9)] == [1, 3, 4]
for G in (cyc(45), direct(cyc(3), cyc(15))):
    assert G.is_abelian() and len(G.cyclic_subgroups(5)) == 1
done("x.tech.use-the-smallest-prime-divisor.15")

# --- Exercise 16 (arithmetic) ---------------------------------------------------------
assert [d for d in (1, 2, 4) if d % 3 == 1] == [1, 4] and 24 % 36 != 0
done("x.tech.use-the-smallest-prime-divisor.16 (arithmetic)")
