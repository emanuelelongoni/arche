"""Checks of the concrete claims in 09-no-simple-below-60.md.

Run from the cluster directory: python3 checks/no_simple_below_60.py
Plain Python; sympy is used only for divisors, factorisations and primes.

A finite group is built from a list of elements and a multiplication and stored by its Cayley table.
Nothing relies on sympy's convention for multiplying permutations: permutations are tuples t with
t[i] the image of i, and mul(a, b) applies b first and a last, as in the lesson. Points are numbered
from 0 here and from 1 in the lesson.

The script also prints the table of orders 2 to 59 and checks that every row of the table in the
lesson is the row computed here.
"""
from itertools import product
from math import factorial, gcd
from pathlib import Path

from sympy import divisors, factorint, isprime


def done(unit, what=""):
    print("ok", unit, what)


# --- arithmetic ---------------------------------------------------------------------
def split(n, p):
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a, n


def allowed(n, p):
    """The values of n_p allowed by the counting theorem: divisors of m that are 1 mod p."""
    _, m = split(n, p)
    return [d for d in divisors(m) if d % p == 1 % p]


def forced_primes(n):
    return sorted(p for p in factorint(n) if allowed(n, p) == [1])


def prime_power(n):
    return len(factorint(n)) == 1


def vp(n, p):
    return split(n, p)[0]


def survives_alt(n, p):
    """The allowed values k > 1 of n_p with n dividing k!/2 (the alternating-group test)."""
    return [k for k in allowed(n, p) if k > 1 and (factorial(k) // 2) % n == 0]


def survives_sym(n, p):
    """The allowed values k > 1 of n_p with n dividing k! (the symmetric-group test)."""
    return [k for k in allowed(n, p) if k > 1 and factorial(k) % n == 0]


def pp_test(n, p):
    """The prime-power test excludes n at p: m > 1 and p^a does not divide (m - 1)!."""
    a, m = split(n, p)
    return m > 1 and factorial(m - 1) % p ** a != 0


def twice_odd(n):
    return n % 4 == 2


def fmt_factor(n):
    parts = []
    for p, a in sorted(factorint(n).items()):
        parts.append(f"{p}^{a}" if a > 1 else f"{p}")
    return " \\cdot ".join(parts)


# --- permutations -------------------------------------------------------------------
def mul(a, b):
    return tuple(a[i] for i in b)


def perm(cycles, n):
    t = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            t[x] = c[(i + 1) % len(c)]
    return tuple(t)


def closure_perm(gens):
    n = len(gens[0])
    e = tuple(range(n))
    seen, todo = {e}, [e]
    while todo:
        x = todo.pop()
        for g in gens:
            y = mul(g, x)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def sign(t):
    seen, s = set(), 1
    for i in range(len(t)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = t[j]
            length += 1
        if length % 2 == 0:
            s = -s
    return s


def cycle_lengths(t):
    seen, out = set(), []
    for i in range(len(t)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = t[j]
            length += 1
        out.append(length)
    return sorted(out)


# --- finite groups by Cayley table ----------------------------------------------------
class Group:
    def __init__(self, elements, op, name):
        self.name = name
        self.els = list(elements)
        idx = {x: i for i, x in enumerate(self.els)}
        assert len(idx) == len(self.els)
        self.n = len(self.els)
        self.t = [[idx[op(x, y)] for y in self.els] for x in self.els]
        es = [i for i in range(self.n) if all(self.t[i][j] == j for j in range(self.n))]
        assert len(es) == 1
        self.e = es[0]
        self.inv = [next(j for j in range(self.n) if self.t[i][j] == self.e) for i in range(self.n)]
        self.ord = [self._order(i) for i in range(self.n)]

    def _order(self, i):
        k, x = 1, i
        while x != self.e:
            x, k = self.t[x][i], k + 1
        return k

    def gen(self, gens):
        seen, todo = {self.e}, [self.e]
        while todo:
            x = todo.pop()
            for g in gens:
                y = self.t[g][x]
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        return frozenset(seen)

    def conj(self, g, H):
        return frozenset(self.t[self.t[g][h]][self.inv[g]] for h in H)

    def is_normal(self, H):
        return all(self.conj(g, H) == H for g in range(self.n))

    def normaliser(self, H):
        return frozenset(g for g in range(self.n) if self.conj(g, H) == H)

    def sylow(self, p):
        """All Sylow p-subgroups: grow one maximal p-subgroup, check its order, take conjugates."""
        a, _ = split(self.n, p)
        pel = self.p_elements(p)
        H = frozenset([self.e])
        grown = True
        while grown:
            grown = False
            for x in pel:
                if x in H:
                    continue
                K = self.gen(list(H) + [x])
                if len(K) == p ** split(len(K), p)[0]:
                    H, grown = K, True
                    break
        assert len(H) == p ** a, (self.name, p, len(H))
        return {self.conj(g, H) for g in range(self.n)}

    def n_p(self, p):
        return len(self.sylow(p))

    def p_elements(self, p):
        return [x for x in range(self.n) if self.ord[x] == p ** split(self.ord[x], p)[0]]

    def subgroups_of_order(self, k):
        """Subgroups of order k generated by at most two elements."""
        out = set()
        cand = [x for x in range(self.n) if k % self.ord[x] == 0]
        for x in cand:
            for y in cand:
                H = self.gen([x, y])
                if len(H) == k:
                    out.add(H)
        return out

    def translation(self, g):
        """Left multiplication by g, as a permutation of the indices 0, ..., n-1."""
        return tuple(self.t[g][x] for x in range(self.n))

    def kernel_on_sylows(self, p):
        """The kernel of the conjugation action on Syl_p: the intersection of the normalisers."""
        K = set(range(self.n))
        for P in self.sylow(p):
            K &= self.normaliser(P)
        return frozenset(K)

    def action_on_sylows(self, p):
        """The permutation of Syl_p (in a fixed numbering) induced by each element."""
        syl = sorted(self.sylow(p), key=sorted)
        pos = {P: i for i, P in enumerate(syl)}
        return [tuple(pos[self.conj(g, P)] for P in syl) for g in range(self.n)]


def cyclic(n):
    return Group(range(n), lambda x, y: (x + y) % n, f"C{n}")


def direct(G, H):
    return Group(list(product(range(G.n), range(H.n))),
                 lambda x, y: (G.t[x[0]][y[0]], H.t[x[1]][y[1]]), f"{G.name}x{H.name}")


def semidirect(m, n, t):
    """C_m x| C_n: pairs (i, j), (i, j)(i', j') = (i + t^j i', j + j'); needs t^n = 1 mod m."""
    assert pow(t, n, m) == 1 % m
    return Group(list(product(range(m), range(n))),
                 lambda x, y: ((x[0] + pow(t, x[1], m) * y[0]) % m, (x[1] + y[1]) % n),
                 f"C{m}:{t}C{n}")


def dihedral(k):
    G = semidirect(k, 2, k - 1)
    G.name = f"D{k}"
    return G


def perm_group(gens, name):
    return Group(sorted(closure_perm(gens)), mul, name)


def gl3_f2():
    mats = []
    for bits in product(range(2), repeat=9):
        M = (bits[0:3], bits[3:6], bits[6:9])
        det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
               - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
               + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])) % 2
        if det:
            mats.append(M)

    def mm(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3)) % 2 for j in range(3))
                     for i in range(3))
    return Group(mats, mm, "GL3(F2)")


# --- the groups used ----------------------------------------------------------------
S4 = perm_group([perm([[0, 1, 2, 3]], 4), perm([[0, 1]], 4)], "S4")
A4 = perm_group([perm([[0, 1, 2]], 4), perm([[0, 1], [2, 3]], 4)], "A4")
assert S4.n == 24 and A4.n == 12
A4xC3 = perm_group([perm([[0, 1, 2]], 7), perm([[0, 1], [2, 3]], 7), perm([[4, 5, 6]], 7)], "A4xC3")
assert A4xC3.n == 36
S5 = perm_group([perm([[0, 1, 2, 3, 4]], 5), perm([[0, 1]], 5)], "S5")
A5 = perm_group([perm([[0, 1, 2]], 5), perm([[0, 1, 2, 3, 4]], 5)], "A5")
assert S5.n == 120 and A5.n == 60
S3 = perm_group([perm([[0, 1, 2]], 3), perm([[0, 1]], 3)], "S3")
GL32 = gl3_f2()
assert GL32.n == 168


def idx_of(G, t):
    return G.els.index(t)


# --- grp.sylow.pair-order-24-and-order-36 -----------------------------------------------
U = "grp.sylow.pair-order-24-and-order-36"
assert allowed(24, 2) == [1, 3] and allowed(36, 3) == [1, 4], U
assert factorial(3) % 24 != 0 and factorial(4) % 36 != 0, U
# Case 1: S_4 and its three Sylow 2-subgroups
syl2 = S4.sylow(2)
assert len(syl2) == 3, U
Da = S4.gen([idx_of(S4, perm([[0, 1, 2, 3]], 4)), idx_of(S4, perm([[0, 2]], 4))])
Db = S4.gen([idx_of(S4, perm([[0, 1, 3, 2]], 4)), idx_of(S4, perm([[0, 3]], 4))])
Dc = S4.gen([idx_of(S4, perm([[0, 2, 1, 3]], 4)), idx_of(S4, perm([[0, 1]], 4))])
assert {Da, Db, Dc} == syl2, U
V = frozenset(idx_of(S4, x) for x in [tuple(range(4)), perm([[0, 1], [2, 3]], 4),
                                      perm([[0, 2], [1, 3]], 4), perm([[0, 3], [1, 2]], 4)])
assert Da & Db == V and Da & Dc == V and Db & Dc == V, U
assert all(S4.normaliser(D) == D for D in syl2), U
K = S4.kernel_on_sylows(2)
assert K == V, U
act = S4.action_on_sylows(2)
assert len(set(act)) == 6, U  # image of order 6: all of S_3
done(U, "S4: n_2 = 3, kernel V of order 4, image of order 6; 24 does not divide 3!")
# Case 2: A_4 x C_3 and its four Sylow 3-subgroups
syl3 = A4xC3.sylow(3)
assert len(syl3) == 4, U
c3 = idx_of(A4xC3, perm([[4, 5, 6]], 7))
C3 = A4xC3.gen([c3])
for P in syl3:
    assert len(P) == 9 and C3 <= P and A4xC3.normaliser(P) == P, U
    for Q in syl3:
        if P != Q:
            assert P & Q == C3, U
for fixed in range(4):  # P_i = <t_i, c> with t_i a 3-cycle of A_4 fixing the point i
    others = [x for x in range(4) if x != fixed]
    ti = idx_of(A4xC3, perm([others], 7))
    assert A4xC3.gen([ti, c3]) in syl3, U
K = A4xC3.kernel_on_sylows(3)
assert K == C3, U
assert all(A4xC3.t[c3][g] == A4xC3.t[g][c3] for g in range(A4xC3.n)), U  # C3 is central
act = A4xC3.action_on_sylows(3)
image = set(act)
assert len(image) == 12 and all(sign(t) == 1 for t in image), U  # the image is A_4
done(U, "A4xC3: n_3 = 4, kernel the central C3, image A4 of order 12; 36 does not divide 4!")


# --- the table of orders 2 to 59 (grp.sylow.eg-table-below-60) -------------------------
def proof_a(n):
    """The argument of Proof A for the order n, with an assertion that its hypothesis holds."""
    if isprime(n):
        return "prime: cyclic"
    if prime_power(n):
        return "$p$-group: centre"
    fp = forced_primes(n)
    if fp:
        p = max(fp)
        assert allowed(n, p) == [1]
        return f"forced at ${p}$"
    if n in (12, 24, 48):
        assert allowed(n, 2) == [1, 3] and factorial(3) % n != 0
        return f"$n_2 = 3$ fails: ${n} \\nmid 3!$"
    if n == 36:
        assert allowed(n, 3) == [1, 4] and factorial(4) % n != 0
        return "$n_3 = 4$ fails: $36 \\nmid 4!$"
    if n == 30:
        # order 30: n_3 = n_5 = 10 and 6 would need 20 + 24 elements of orders 3 and 5
        assert allowed(30, 3) == [1, 10] and allowed(30, 5) == [1, 6] and 10 * 2 + 6 * 4 > 29
        return "counting: order $30$"
    if n == 56:
        assert allowed(56, 7) == [1, 8] and 8 * 6 == 56 - 8
        return "counting: order $56$"
    raise AssertionError(f"no test for {n}")


def proof_b(n):
    """The family of Proof B that first covers n, with an assertion that n belongs to it."""
    f = factorint(n)
    ps = sorted(f)
    ex = [f[p] for p in ps]
    if isprime(n):
        return "prime"
    if len(f) == 1:
        return "$p$-group"
    if ex == [1, 1]:
        return "$pq$"
    if len(f) == 2 and sorted(ex) == [1, 2]:
        return "$p^2 q$"
    if ex == [1, 1, 1]:
        return "$pqr$"
    if twice_odd(n):
        return "twice odd"
    if any(1 < split(n, p)[1] < p for p in ps):
        return "$m < p$"
    if n in (24, 48):
        assert allowed(n, 2) == [1, 3] and 3 % 4 != 1
        return "intersection, $p = 2$"
    if n == 36:
        assert allowed(n, 3) == [1, 4] and 4 % 9 != 1
        return "intersection, $p = 3$"
    if n == 40:
        assert allowed(40, 5) == [1]
        return "forced at $5$"
    if n == 56:
        return "counting"
    raise AssertionError(f"no family for {n}")


def table_rows():
    return [f"| ${n}$ | ${fmt_factor(n)}$ | {proof_a(n)} | {proof_b(n)} |" for n in range(2, 60)]


U = "grp.sylow.eg-table-below-60"
import yaml
atom = Path(__file__).resolve().parents[4] / "library/atoms/sylow/grp.sylow.eg-table-below-60.yaml"
text = yaml.safe_load(atom.read_text())["body"].splitlines()
rows = table_rows()
print("\n".join(rows))
for r in rows:
    assert r in text, (U, "row missing from the lesson", r)
lesson_rows = [ln for ln in text if ln.startswith("| $") and ln.split("|")[1].strip()[1:-1].isdigit()
               and 2 <= int(ln.split("|")[1].strip()[1:-1]) <= 59]
assert lesson_rows == rows, U
unforced = [n for n in range(2, 60) if not isprime(n) and not prime_power(n) and not forced_primes(n)]
assert unforced == [12, 24, 30, 36, 48, 56], U
fam_left = [n for n in range(2, 60) if proof_b(n) in ("intersection, $p = 2$", "intersection, $p = 3$",
                                                      "forced at $5$", "counting")]
assert fam_left == [24, 36, 40, 48, 56], U
assert [n for n in range(2, 60) if proof_b(n) == "$m < p$"] == [], U
assert 54 == 2 * 27 and 1 < 2 < 3, U  # 54 is twice odd and also 27 times 2 with 2 < 3
done(U, "58 rows, every order 2..59 handled by a named test; unforced: 12, 24, 30, 36, 48, 56")

# Proof A and Proof B of grp.sylow.no-simple-below-60 rely on the same table
U = "grp.sylow.no-simple-below-60.proof-order-by-order"
assert all(proof_a(n) for n in range(2, 60)), U
done(U, "(numbers only)")
U = "grp.sylow.no-simple-below-60.proof-by-families"
assert [n for n in range(2, 60) if proof_b(n) == "twice odd"] == [54], U
assert [n for n in range(2, 60) if proof_b(n) == "$pqr$"] == [30, 42], U
for n in (24, 48):  # [M:P] divides 3 and is a multiple of n_2(M) >= 3
    assert split(n, 2)[1] == 3, U
assert split(36, 3)[1] == 4 and [d for d in divisors(4) if d % 3 == 1] == [1, 4], U
done(U, "(numbers only)")

# --- grp.sylow.eg-orders-324-3393-4095 ------------------------------------------------
U = "grp.sylow.eg-orders-324-3393-4095"
assert 324 == 2 ** 2 * 3 ** 4 and allowed(324, 3) == [1, 4] and allowed(324, 2) == [1, 3, 9, 27, 81], U
assert factorial(4) % 324 != 0 and gcd(324, 24) == 12 and 324 // 12 == 27, U
assert factorial(3) % 81 != 0, U  # the prime-power test at 3 with m = 4
assert 3393 == 3 ** 2 * 13 * 29, U
assert allowed(3393, 3) == [1, 13] and allowed(3393, 13) == [1, 261] and allowed(3393, 29) == [1, 117], U
assert 117 == 9 * 13 and 261 == 9 * 29 and 117 % 29 == 1 and 261 % 13 == 1, U
assert 261 * 12 == 3132 and 117 * 28 == 3276 and 3132 + 3276 == 6408 and 6408 > 3393, U
assert factorial(13) % 29 != 0 and factorial(13) % 3393 != 0, U
assert 377 == 13 * 29, U
assert not pp_test(3393, 3) and not pp_test(3393, 13) and not pp_test(3393, 29), U
assert 4095 == 3 ** 2 * 5 * 7 * 13, U
assert allowed(4095, 13) == [1, 105] and allowed(4095, 7) == [1, 15], U
assert allowed(4095, 5) == [1, 21, 91] and allowed(4095, 3) == [1, 7, 13, 91], U
assert factorial(7) % 13 != 0, U  # n_3 = 7 is excluded
assert survives_alt(4095, 3) == [13, 91] and survives_alt(4095, 5) == [21, 91], U
assert survives_alt(4095, 7) == [15] and survives_alt(4095, 13) == [105], U
assert not any(pp_test(4095, p) for p in (3, 5, 7, 13)), U
assert 105 * 12 == 1260 and 15 * 6 == 90 and 91 * 4 == 364 and 91 * 8 == 728, U
assert 1 + 1260 + 90 + 364 + 728 == 2443 and 2443 < 4095, U
assert 4095 // 15 == 273 and 273 == 3 * 7 * 13 and allowed(273, 13) == [1], U
assert divisors(21) == [1, 3, 7, 21] and [d % 13 for d in divisors(21)] == [1, 3, 7, 8], U
assert 4095 // 105 == 39 and 39 % 7 != 0 and 39 % 273 != 0 and 15 % 105 != 0, U
done(U, "324, 3393, 4095: allowed values, counts, factorials, normalisers of orders 273 and 39")

# --- false statements ------------------------------------------------------------------
U = "grp.sylow.false-not-simple-means-normal-sylow"
assert S4.n_p(2) == 3 and S4.n_p(3) == 4, U
assert S4.is_normal(V) and S4.is_normal(frozenset(i for i, t in enumerate(S4.els) if sign(t) == 1)), U
assert [n for n in range(2, 24) if not prime_power(n) and not forced_primes(n)] == [12], U
done(U, "S4: n_2 = 3, n_3 = 4, V and A4 normal; below 24 only order 12 is unforced")

U = "grp.sylow.false-factorial-test-without-m-above-one"
for p in (2, 3, 5, 7):
    assert split(p, p) == (1, 1) and factorial(0) % p != 0, U
done(U, "C_p: m = 1 and p does not divide 0! = 1")

U = "grp.sylow.false-abelian-simple-in-alternating"
C2 = cyclic(2)
assert sign(C2.translation(1)) == -1, U
C3g = cyclic(3)
assert all(sign(C3g.translation(g)) == 1 for g in range(3)), U
for p in (3, 5, 7, 11, 13):  # odd p: C_p has no proper non-trivial subgroup, and acts on itself by even permutations
    Cp = cyclic(p)
    assert all(len(Cp.gen([g])) == p for g in range(p) if g != Cp.e), U
    assert cycle_lengths(Cp.translation(1)) == [p] and all(sign(Cp.translation(g)) == 1 for g in range(p)), U
done(U, "C2: the regular action sends the generator to a transposition; C_p for odd p <= 13 lands in A_p")

U = "grp.sylow.false-even-order-index-two"
assert A4.subgroups_of_order(6) == set(), U
t = idx_of(A4, perm([[0, 1], [2, 3]], 4))
assert cycle_lengths(A4.translation(t)) == [2] * 6 and sign(A4.translation(t)) == 1, U
assert all(sign(A4.translation(g)) == 1 for g in range(A4.n)), U
assert [n for n in range(2, 12, 2) if not (prime_power(n) or twice_odd(n))] == [], U
done(U, "A4 has no subgroup of order 6; translations are even; even orders below 12 are 2-powers or twice odd")

U = "grp.sylow.false-sylow-intersection-is-normal"
assert S5.n_p(2) == 15 and 15 % 4 == 3, U
lift = lambda t: idx_of(S5, t + (4,))
Da5 = frozenset(lift(S4.els[i]) for i in Da)
Db5 = frozenset(lift(S4.els[i]) for i in Db)
V5 = frozenset(lift(S4.els[i]) for i in V)
assert Da5 in S5.sylow(2) and Db5 in S5.sylow(2) and Da5 & Db5 == V5, U
assert not S5.is_normal(V5) and len(S5.normaliser(V5)) == 24, U
assert S5.normaliser(V5) == frozenset(i for i, x in enumerate(S5.els) if x[4] == 4), U
assert 24 // 8 == 3 == 2 + 1 and 15 % 3 == 0 and 3 < 15 and 120 // 24 == 5, U  # [M:P] = p + 1, a proper divisor of m
done(U, "S5: two Sylow 2-subgroups meet in V of order 4, N(V) = S4 of index 5")

U = "grp.sylow.false-every-test-passed-means-simple"


def passes_factorial_tests(n):
    """For every p: some allowed k > 1 with n | k!/2, and the prime-power test does not exclude n."""
    return all(survives_alt(n, p) and not pp_test(n, p) for p in factorint(n))


passing = [n for n in range(2, 100) if not prime_power(n) and passes_factorial_tests(n)]
assert passing == [30, 56, 60, 90], U
assert survives_alt(30, 2) == [5, 15] and survives_alt(30, 3) == [10] and survives_alt(30, 5) == [6], U
assert survives_alt(56, 2) == [7] and survives_alt(56, 7) == [8], U
assert twice_odd(30) and twice_odd(90) and not twice_odd(56) and forced_primes(56) == [], U
done(U, "orders below 100 passing every factorial test: 30, 56, 60, 90")

# --- exercises ------------------------------------------------------------------------
U = "x.grp.sylow.no-simple-below-60.01"
assert allowed(72, 2) == [1, 3, 9] and allowed(72, 3) == [1, 4], U
assert factorial(4) % 72 != 0 and factorial(3) % 72 != 0, U
assert gcd(72, 24) == 24 and 72 // 24 == 3, U
done(U, "72: n_2 in {1,3,9}, n_3 in {1,4}; 72 does not divide 4!")

U = "x.grp.sylow.no-simple-below-60.02"
assert allowed(90, 2) == [1, 3, 5, 9, 15, 45] and allowed(90, 3) == [1, 10] and allowed(90, 5) == [1, 6], U
assert forced_primes(90) == [] and twice_odd(90) and 90 in passing, U
for G in (dihedral(45), cyclic(90), direct(dihedral(5), cyclic(9))):
    tt = next(g for g in range(G.n) if G.ord[g] == 2)
    assert cycle_lengths(G.translation(tt)) == [2] * 45 and sign(G.translation(tt)) == -1, U
    H = frozenset(g for g in range(G.n) if sign(G.translation(g)) == 1)
    assert len(H) == 45 and H == frozenset(g for g in range(G.n) if G.ord[g] % 2 == 1), U
done(U, "90 unforced, passes factorial tests; in D45, C90, D5xC9 the even translations form the subgroup of order 45")

U = "x.grp.sylow.no-simple-below-60.03"
H = S3.gen([idx_of(S3, perm([[0, 1]], 3))])
cosets = sorted({frozenset(S3.t[g][h] for h in H) for g in range(S3.n)}, key=sorted)
assert len(cosets) == 3, U
pos = {c: i for i, c in enumerate(cosets)}
images = [tuple(pos[frozenset(S3.t[g][x] for x in c)] for c in cosets) for g in range(S3.n)]
assert len(set(images)) == 6, U  # faithful
g12 = idx_of(S3, perm([[0, 1]], 3))
assert sign(images[g12]) == -1 and cycle_lengths(images[g12]) == [1, 2], U
done(U, "S3 on the three cosets of <(1 2)>: faithful, and (1 2) acts as a transposition")

U = "x.grp.sylow.no-simple-below-60.04"
assert allowed(168, 7) == [1, 8] and allowed(168, 3) == [1, 4, 7, 28] and allowed(168, 2) == [1, 3, 7, 21], U
assert survives_alt(168, 7) == [8] and survives_alt(168, 3) == [7, 28] and survives_alt(168, 2) == [7, 21], U
assert factorial(4) // 2 == 12 and factorial(7) // 2 == 2520 and 2520 // 168 == 15, U
assert not any(pp_test(168, p) for p in (2, 3, 7)), U
assert GL32.n_p(7) == 8 and GL32.n_p(3) == 28 and GL32.n_p(2) == 21, U
done(U, "168: n_7 = 8, n_3 in {7, 28}, n_2 in {7, 21}; GL3(F2) has 8, 28, 21")

U = "x.grp.sylow.no-simple-below-60.05"
assert allowed(48, 2) == [1, 3] and 3 % 4 == 3 and 48 // 3 == 16, U
done(U, "48: n_2 in {1,3}, 3 not 1 mod 4, [M:P] divides 3")

U = "x.grp.sylow.no-simple-below-60.07"
assert allowed(60, 3) == [1, 4, 10] and allowed(60, 2) == [1, 3, 5, 15] and allowed(60, 5) == [1, 6], U
assert factorial(4) % 60 != 0 and factorial(3) % 60 != 0 and 60 // 10 == 6, U
assert 5 % 4 == 1 and 15 % 4 == 3, U
for t_ in (3, 5, 15):
    assert 15 % t_ == 0, U
assert [d for d in divisors(15) if d % 2 == 1 and d >= 3] == [3, 5, 15], U
assert A5.n_p(2) == 5 and A5.n_p(3) == 10, U
syl2_a5 = list(A5.sylow(2))
assert all(len(P & Q) == 1 for P in syl2_a5 for Q in syl2_a5 if P != Q), U
P3 = next(iter(A5.sylow(3)))
assert len(A5.normaliser(P3)) == 6, U
done(U, "60: allowed values; 5 = 1 mod 4; in A5 n_2 = 5 with trivial intersections, |N(P_3)| = 6")

U = "x.grp.sylow.no-simple-below-60.08"
assert 132 == 4 * 3 * 11 and allowed(132, 11) == [1, 12] and allowed(132, 3) == [1, 4, 22], U
assert factorial(4) % 132 != 0 and 22 * 2 + 12 * 10 == 164 and 164 > 131, U
done(U, "132: n_11 in {1,12}, n_3 in {1,4,22}; 4 fails, 44 + 120 > 131")

U = "x.grp.sylow.no-simple-below-60.09"
assert 112 == 16 * 7 and allowed(112, 2) == [1, 7] and allowed(112, 7) == [1, 8], U
assert factorial(7) // 2 == 2520 and 2520 % 112 != 0 and factorial(7) % 112 == 0 and factorial(7) // 112 == 45, U
assert (factorial(8) // 2) % 112 == 0, U
assert factorial(6) // 2 == 360 and 360 % 16 != 0 and vp(360, 2) == 3, U
assert 22 * 112 + 56 == 2520, U
done(U, "112: 7!/2 = 2520 not divisible by 112, though 7! is; |A6| = 360 has 2-part 8")

U = "x.grp.sylow.no-simple-below-60.10"
assert 144 == 16 * 9 and allowed(144, 3) == [1, 4, 16] and factorial(4) % 144 != 0, U
assert 16 % 9 == 7, U
ts = [t_ for t_ in divisors(16) if any(d > 1 and d % 3 == 1 and t_ % d == 0 for d in divisors(t_))]
assert ts == [4, 8, 16], U
assert (factorial(4) // 2) % 144 != 0, U
assert allowed(144, 2) == [1, 3, 9] and survives_alt(144, 2) == [9] and survives_alt(144, 3) == [16], U
assert not pp_test(144, 2) and not pp_test(144, 3) and forced_primes(144) == [], U
assert [16 // t_ for t_ in ts] == [4, 2, 1], U
done(U, "144: n_3 in {1,4,16}; [M:P] in {4,8,16}")

U = "x.grp.sylow.no-simple-below-60.11"
assert 180 == 4 * 9 * 5 and allowed(180, 3) == [1, 4, 10] and allowed(180, 5) == [1, 6, 36], U
assert (factorial(4) // 2) % 180 != 0 and 10 % 9 == 1, U  # 10 = 1 mod 9: the congruence gives nothing
assert factorial(6) // 2 == 360 and 360 // 180 == 2, U
assert 36 * 4 == 144 and 10 * 8 == 80 and 144 + 80 == 224 and 224 > 179, U
ts = [t_ for t_ in divisors(20) if any(d > 1 and d % 3 == 1 and t_ % d == 0 for d in divisors(t_))]
assert ts == [4, 10, 20] and [20 // t_ for t_ in ts] == [5, 2, 1], U
assert (factorial(5) // 2) % 180 != 0 and factorial(5) // 2 == 60, U
done(U, "180: n_5 = 6 gives index 2 in A6; n_5 = 36 and pairwise trivial Sylow 3s give 224 > 179; [M:P] in {4,10,20}")

U = "x.grp.sylow.no-simple-below-60.12"
assert 315 == 9 * 5 * 7, U
assert allowed(315, 3) == [1, 7] and allowed(315, 5) == [1, 21] and allowed(315, 7) == [1, 15], U
assert 315 // 7 == 45 and allowed(45, 5) == [1] and 7 % 21 != 0, U
assert survives_alt(315, 3) == [7] and survives_alt(315, 5) == [21] and survives_alt(315, 7) == [15], U
assert not any(pp_test(315, p) for p in (3, 5, 7)), U
assert 15 * 6 + 21 * 4 == 174 and 315 - 174 == 141 and 141 > 9, U
done(U, "315: n_3 in {1,7}; |N(P_3)| = 45 forced at 5; n_5 = 21 does not divide 7; other tests silent")

U = "x.grp.sylow.no-simple-below-60.13"
assert 120 == 8 * 3 * 5 and allowed(120, 5) == [1, 6], U
assert factorial(6) // 2 == 360 and 360 // 120 == 3 and factorial(3) == 6, U
assert survives_alt(120, 2) == [15] and survives_alt(120, 3) == [10, 40] and survives_alt(120, 5) == [6], U
assert S5.n_p(2) == 15 and S5.n_p(3) == 10 and S5.n_p(5) == 6, U
done(U, "120: n_5 = 6, image of index 3 in A6, and 360 does not divide 3!")

U = "x.grp.sylow.no-simple-below-60.14"
assert allowed(72, 3) == [1, 4] and factorial(4) % 72 != 0 and factorial(7) % 9 == 0 and split(72, 3) == (2, 8), U
first = None
for n in range(2, 72 + 1):
    for p in factorint(n):
        a, m = split(n, p)
        if m == 1 or allowed(n, p) == [1]:
            continue
        if not survives_sym(n, p) and not pp_test(n, p):
            first = first or (n, p)
assert first == (72, 3), U
for n in range(2, 3000):  # the prime-power test at p implies the symmetric test at p
    for p in factorint(n):
        if pp_test(n, p):
            assert survives_sym(n, p) == [], (U, n, p)
done(U, "72 at p = 3 is the smallest witness to the false converse; (a) checked for n < 3000")

U = "x.grp.sylow.no-simple-below-60.15"
F20 = semidirect(5, 4, 2)
Dic3 = semidirect(3, 4, 2)
for G, k in ((F20, 2), (Dic3, 2), (cyclic(12), 2), (semidirect(7, 4, 6), 2)):
    a, m = split(G.n, 2)
    g = next(x for x in range(G.n) if G.ord[x] == 2 ** a)  # the Sylow 2-subgroup is cyclic
    assert cycle_lengths(G.translation(g)) == [2 ** a] * m and m % 2 == 1, U
    assert sign(G.translation(g)) == -1, U
    H = frozenset(x for x in range(G.n) if sign(G.translation(x)) == 1)
    assert len(H) * 2 == G.n and G.is_normal(H), U
done(U, "F20, Dic3, C12, C7:C4: the generator of a cyclic Sylow 2-subgroup translates oddly")

U = "x.grp.sylow.no-simple-below-60.16"
least = {m: next(k for k in range(1, 50) if factorial(m - 1) % 2 ** k) for m in (3, 5, 7, 9)}
assert least == {3: 2, 5: 4, 7: 5, 9: 8}, U
assert vp(factorial(2), 2) == 1 and vp(factorial(4), 2) == 3 and vp(factorial(6), 2) == 4, U
assert vp(factorial(8), 2) == 7, U
for p in (2, 3, 5, 7, 11):
    for m in range(2, 200):
        if m % p == 0:
            continue
        v = vp(factorial(m - 1), p)
        assert v < (m - 1) / (p - 1) or m - 1 == 0, (U, p, m)
        assert v == sum((m - 1) // p ** i for i in range(1, 12)), (U, p, m)
for m in range(2, 60):  # primes p > m: (m-1)/(p-1) < 1 and p does not divide (m-1)!
    for p in (q for q in range(m + 1, 200) if isprime(q)):
        assert (m - 1) / (p - 1) < 1 and factorial(m - 1) % p != 0, (U, m, p)
done(U, "least k for p = 2 and m = 3, 5, 7, 9 is 2, 4, 5, 8; Legendre bound v < (m-1)/(p-1); primes p > m exclude every k >= 1")

U = "x.grp.sylow.no-simple-below-60.17"


def cheap_tests(n):
    if prime_power(n):
        return "prime power"
    if forced_primes(n):
        return "forced"
    if twice_odd(n):
        return "twice odd"
    for p in factorint(n):
        if not survives_alt(n, p):
            return "alternating"
    for p in factorint(n):
        if pp_test(n, p):
            return "prime-power"
    return None


survivors = [n for n in range(2, 200) if cheap_tests(n) is None]
assert survivors == [56, 60, 105, 120, 132, 144, 168, 180], U
without_v = [n for n in range(2, 200) if not prime_power(n) and not forced_primes(n) and not twice_odd(n)
             and all(survives_alt(n, p) for p in factorint(n))]
assert without_v == survivors and [n for n in survivors if n % 2] == [105], U

assert 105 == 3 * 5 * 7 and 56 == 2 ** 3 * 7, U
done(U, "survivors below 200: 56, 60, 105, 120, 132, 144, 168, 180")

U = "x.grp.sylow.no-simple-below-60.18"
assert [d for d in divisors(12)] == [1, 2, 3, 4, 6, 12] and forced_primes(6) == [3], U
assert [factorial(n) // 2 for n in (2, 3, 4)] == [1, 3, 12], U
assert (factorial(5) // 2) == 60 and A5.n == 60, U
done(U, "n!/2 for n = 2, 3, 4 is 1, 3, 12; order 6 is forced at 3")

# --- instances of the theorems (not enough for check=script on a theorem) ---------------
# grp.sylow.simple-embeds-in-alternating: A5 acting on its five Sylow 2-subgroups and on six Sylow 5-subgroups
for p, k in ((2, 5), (3, 10), (5, 6)):
    act = A5.action_on_sylows(p)
    assert len(set(act)) == 60 and all(sign(t) == 1 for t in act) and len(act[0]) == k
# grp.sylow.twice-odd-order: in D_15 and D_5 x C_3 the even translations are the elements of odd order
for G in (dihedral(15), direct(dihedral(5), cyclic(3)), direct(S3, cyclic(5))):
    H = frozenset(g for g in range(G.n) if sign(G.translation(g)) == 1)
    assert len(H) == 15 and H == frozenset(g for g in range(G.n) if G.ord[g] % 2 == 1)
print("instances of the theorems: ok (A5 on its Sylow subgroups; in D15, D5xC3, S3xC5, of order 30, the even translations are the elements of odd order)")
