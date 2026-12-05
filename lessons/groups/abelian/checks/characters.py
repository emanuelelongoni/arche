"""Checks of the concrete claims in 08-characters.md.

Run from the cluster directory: python3 checks/characters.py
Needs sympy (pip install sympy).

A root of unity exp(2 pi i f) is stored exactly as the fraction f in [0, 1), so a product of roots of
unity is a sum of fractions modulo 1, and the complex conjugate of exp(2 pi i f) is exp(-2 pi i f).
A sum of integer multiples of roots of unity is tested exactly: with D a common denominator it is the
value at exp(2 pi i / D) of a polynomial with integer coefficients, and that value is 0 exactly when the
D-th cyclotomic polynomial (the minimal polynomial of exp(2 pi i / D)) divides the polynomial.

Groups are finite sets with an explicit multiplication: products of cyclic groups as tuples of residues
(written additively here; the lesson writes them multiplicatively), unit groups modulo n as residues,
Q_8 as integer quaternions, S_3 as permutations. Characters are found by brute force: every assignment
of |G|-th roots of unity to a generating set is tried, extended along words, and kept only if it is a
homomorphism on all pairs of elements. (Every value of a character is an |G|-th root of unity, since
g^|G| = e.) Subgroups are found by closing up from the trivial subgroup one element at a time, and
isomorphisms by searching through the images of a generating set. No claim is checked with the theorem
it illustrates.
"""
from collections import Counter
from fractions import Fraction as Fr
from itertools import product
from math import gcd, lcm

from sympy import Poly, cyclotomic_poly, symbols

X = symbols("x")


def done(unit):
    print("ok", unit)


# --- exact sums of roots of unity ----------------------------------------------------------------

def is_zero(terms):
    """terms: list of (integer coefficient, fraction f); is the sum of c exp(2 pi i f) zero?"""
    terms = [(c, Fr(f) % 1) for c, f in terms if c]
    if not terms:
        return True
    D = lcm(*[f.denominator for _, f in terms])
    coeffs = Counter()
    for c, f in terms:
        coeffs[int(f * D) % D] += c
    p = sum(c * X ** k for k, c in coeffs.items())
    if p == 0:
        return True
    return Poly(p, X).rem(Poly(cyclotomic_poly(D, X), X)).is_zero


def root_sum_is(fracs, target):
    """Is the sum of exp(2 pi i f) over fracs equal to the integer target?"""
    return is_zero([(1, f) for f in fracs] + [(-target, Fr(0))])


# --- groups --------------------------------------------------------------------------------------

class Group:
    def __init__(self, elems, mul, e):
        self.elems = list(elems)
        self.mul = mul
        self.e = e
        self.index = {g: i for i, g in enumerate(self.elems)}

    def __len__(self):
        return len(self.elems)

    def power(self, g, n):
        out = self.e
        for _ in range(n):
            out = self.mul(out, g)
        return out

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x, k = self.mul(x, g), k + 1
        return k

    def inverse(self, g):
        return self.power(g, self.order(g) - 1)

    def closure(self, gens):
        out, queue = {self.e}, [self.e]
        while queue:
            x = queue.pop()
            for s in gens:
                y = self.mul(x, s)
                if y not in out:
                    out.add(y)
                    queue.append(y)
        return frozenset(out)

    def gens(self):
        chosen, H = [], frozenset([self.e])
        for g in self.elems:
            if g not in H:
                chosen.append(g)
                H = self.closure(chosen)
        return chosen

    def subgroups(self):
        start = frozenset([self.e])
        seen, queue = {start}, [start]
        while queue:
            H = queue.pop()
            for g in self.elems:
                if g not in H:
                    K = self.closure(list(H) + [g])
                    if K not in seen:
                        seen.add(K)
                        queue.append(K)
        return seen

    def is_abelian(self):
        return all(self.mul(a, b) == self.mul(b, a) for a in self.elems for b in self.elems)

    def is_normal(self, H):
        return all(self.mul(self.mul(g, h), self.inverse(g)) in H for g in self.elems for h in H)

    def killed(self, n):
        return frozenset(g for g in self.elems if self.power(g, n) == self.e)

    def powers(self, n):
        return frozenset(self.power(g, n) for g in self.elems)

    def order_stats(self):
        return Counter(self.order(g) for g in self.elems)

    def sub(self, H):
        return Group(sorted(H, key=self.index.get), self.mul, self.e)

    def quotient(self, N):
        coset = {}
        reps = []
        for g in self.elems:
            if g not in coset:
                c = frozenset(self.mul(g, n) for n in N)
                for x in c:
                    coset[x] = c
                reps.append(c)
        rep = {c: min(c, key=self.index.get) for c in reps}
        return Group(reps, lambda A, B: coset[self.mul(rep[A], rep[B])], coset[self.e])


def cyclic_product(*ns):
    elems = list(product(*[range(n) for n in ns]))
    return Group(elems, lambda a, b: tuple((x + y) % n for x, y, n in zip(a, b, ns)), tuple(0 for _ in ns))


def units_mod(n):
    return Group([a for a in range(1, n) if gcd(a, n) == 1], lambda a, b: a * b % n, 1)


def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


Q8_ONE, Q8_MINUS = (1, 0, 0, 0), (-1, 0, 0, 0)
Q8_I, Q8_J = (0, 1, 0, 0), (0, 0, 1, 0)
Q8 = Group([(s * (k == 0), s * (k == 1), s * (k == 2), s * (k == 3)) for s in (1, -1) for k in range(4)],
           qmul, Q8_ONE)


def pmul(s, t):  # (s t)(i) = s(t(i)): right to left
    return tuple(s[t[i]] for i in range(len(t)))


S3 = Group(sorted(set(tuple(p) for p in __import__("itertools").permutations(range(3)))), pmul, (0, 1, 2))


def homs(A, B):
    """All homomorphisms A -> B, as dicts, found by trying every image of a generating set of A."""
    gens = A.gens()
    out = []
    for imgs in product(B.elems, repeat=len(gens)):
        val, queue, ok = {A.e: B.e}, [A.e], True
        while queue and ok:
            x = queue.pop()
            for s, v in zip(gens, imgs):
                y, w = A.mul(x, s), B.mul(val[x], v)
                if y in val:
                    if val[y] != w:
                        ok = False
                        break
                else:
                    val[y] = w
                    queue.append(y)
        if ok and all(val[A.mul(a, b)] == B.mul(val[a], val[b]) for a in A.elems for b in A.elems):
            out.append(val)
    return out


def isomorphic(A, B):
    if len(A) != len(B) or A.order_stats() != B.order_stats():
        return False
    return any(len(set(f.values())) == len(B) for f in homs(A, B))


# --- characters ----------------------------------------------------------------------------------

def mu(N):
    """The N-th roots of unity, as fractions, forming a group under addition mod 1."""
    return Group([Fr(k, N) for k in range(N)], lambda a, b: (a + b) % 1, Fr(0))


def characters(G):
    """All characters of G, each a tuple of fractions aligned with G.elems."""
    return [tuple(f[g] for g in G.elems) for f in homs(G, mu(len(G)))]


def dual(G, chars=None):
    chars = chars if chars is not None else characters(G)
    return Group(chars, lambda a, b: tuple((x + y) % 1 for x, y in zip(a, b)), tuple(Fr(0) for _ in G.elems))


def val(G, chi, g):
    return chi[G.index[g]]


def restrict(G, chi, H):
    return tuple(val(G, chi, h) for h in sorted(H, key=G.index.get))


def annihilator(G, chars, H):
    return frozenset(c for c in chars if all(val(G, c, h) == 0 for h in H))


def lower_annihilator(G, Xs):
    return frozenset(g for g in G.elems if all(val(G, c, g) == 0 for c in Xs))


def is_real_valued(chi):
    return all(v in (Fr(0), Fr(1, 2)) for v in chi)


def char_order(chi):
    return lcm(*[v.denominator for v in chi])


# =================================================================================================
# The pair and the examples

C4 = cyclic_product(4)
chars4 = characters(C4)
assert len(chars4) == 4
assert sorted(val(C4, c, (1,)) for c in chars4) == [Fr(0), Fr(1, 4), Fr(1, 2), Fr(3, 4)]  # 1, i, -1, -i
chi1 = next(c for c in chars4 if val(C4, c, (1,)) == Fr(1, 4))
assert char_order(chi1) == 4 and dual(C4, chars4).closure([chi1]) == frozenset(chars4)
assert isomorphic(dual(C4, chars4), C4)
# rows and columns of the table of C_4: non-trivial rows and columns other than e sum to 0
for c in chars4:
    assert root_sum_is(list(c), 4 if all(v == 0 for v in c) else 0)
for g in C4.elems:
    assert root_sum_is([val(C4, c, g) for c in chars4], 4 if g == (0,) else 0)
# multiplying the row of chi_1 (1, i, -1, -i) by chi_1(g) = i gives (i, -1, -i, 1), a permutation of it
row1 = [val(C4, chi1, (k,)) for k in range(4)]
assert row1 == [Fr(0), Fr(1, 4), Fr(1, 2), Fr(3, 4)]
assert [(v + Fr(1, 4)) % 1 for v in row1] == [Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(0)]
assert sorted((v + Fr(1, 4)) % 1 for v in row1) == sorted(row1)

V4 = cyclic_product(2, 2)
charsV = characters(V4)
assert len(charsV) == 4 and all(is_real_valued(c) for c in charsV)
assert isomorphic(dual(V4, charsV), V4) and all(char_order(c) <= 2 for c in charsV)
for c in charsV:
    for d in charsV:
        # sum over g of chi(g) times the conjugate of psi(g)
        assert root_sum_is([(x - y) % 1 for x, y in zip(c, d)], 4 if c == d else 0)
    assert root_sum_is(list(c), 4 if all(v == 0 for v in c) else 0)
done("grp.abelian.pair-characters-of-c4-and-v4")

# Example: C_4. chi_j(g^k) = i^(jk).
table = {j: next(c for c in chars4 if val(C4, c, (1,)) == Fr(j, 4)) for j in range(4)}
for j in range(4):
    for k in range(4):
        assert val(C4, table[j], (k,)) == Fr(j * k % 4, 4)
D4hat = dual(C4, chars4)
assert {char_order(table[j]) for j in (1, 3)} == {4} and char_order(table[2]) == 2
H2 = frozenset([(0,), (2,)])
assert annihilator(C4, chars4, H2) == frozenset([table[0], table[2]])
assert annihilator(C4, chars4, frozenset([(0,)])) == frozenset(chars4)
assert annihilator(C4, chars4, frozenset(C4.elems)) == frozenset([table[0]])
# exactly two isomorphisms C_4 -> dual, g -> chi_1 and g -> chi_3
isos = [f for f in homs(C4, D4hat) if len(set(f.values())) == 4]
assert sorted(f[(1,)] for f in isos) == sorted([table[1], table[3]])
# the automorphism g -> g^-1 turns the first into the second
inv = {(k,): ((-k) % 4,) for k in range(4)}
f1 = next(f for f in isos if f[(1,)] == table[1])
assert {g: f1[inv[g]] for g in C4.elems}[(1,)] == table[3]
# double dual: ev(g)(chi_j) = i^j
assert all(val(C4, table[j], (1,)) == Fr(j, 4) for j in range(4))
# phi sends each generator u (g and g^-1 = g^3) to the character with value i at u; phi' gives -i
# (these also check the closing remark of grp.abelian.pair-characters-of-c4-and-v4: the choice is i or -i)
f3 = next(f for f in isos if f[(1,)] == table[3])
gens4 = [(1,), (3,)]
assert f1[(3,)] == table[3] and val(C4, table[3], (3,)) == Fr(1, 4)          # chi_3(g^3) = i^9 = i
assert all(val(C4, f1[u], u) == Fr(1, 4) for u in gens4)
assert all(val(C4, f3[u], u) == Fr(3, 4) for u in gens4)
# phi o alpha = phi', and phi'(x) is phi(x) with every value conjugated
assert all(f1[inv[x]] == f3[x] for x in C4.elems)
assert all(val(C4, f3[x], y) == (-val(C4, f1[x], y)) % 1 for x in C4.elems for y in C4.elems)
# both are compatible with both automorphisms: phi(alpha(x)) = phi(x) o alpha^-1
autC4 = [f for f in homs(C4, C4) if len(set(f.values())) == 4]
assert len(autC4) == 2
for f in (f1, f3):
    for al in autC4:
        alinv = {v: k for k, v in al.items()}
        assert all(f[al[x]] == tuple(val(C4, f[x], alinv[y]) for y in C4.elems) for x in C4.elems)
# C_5: no single value z at every generator defines a homomorphism C_5 -> dual(C_5)
C5 = cyclic_product(5)
chars5 = characters(C5)
for z in (Fr(k, 5) for k in range(1, 5)):
    rule = {u: next(c for c in chars5 if val(C5, c, u) == z) for u in C5.elems if u != (0,)}
    rule[(0,)] = tuple(Fr(0) for _ in C5.elems)
    assert not all(rule[C5.mul(x, y)] == tuple((p + q) % 1 for p, q in zip(rule[x], rule[y]))
                   for x in C5.elems for y in C5.elems)
done("grp.abelian.eg-characters-of-c4")

# Example: V_4 = {e, a, b, c}, a = (1, 0), b = (0, 1), c = (1, 1).
e_, a_, b_, c_ = (0, 0), (1, 0), (0, 1), (1, 1)
half = Fr(1, 2)


def vchar(va, vb):
    return next(ch for ch in charsV if val(V4, ch, a_) == va and val(V4, ch, b_) == vb)


x0, x1, x2, x3 = vchar(0, 0), vchar(0, half), vchar(half, 0), vchar(half, half)
assert [val(V4, x1, g) for g in (e_, a_, b_, c_)] == [0, 0, half, half]       # 1, 1, -1, -1
assert [val(V4, x2, g) for g in (e_, a_, b_, c_)] == [0, half, 0, half]       # 1, -1, 1, -1
assert [val(V4, x3, g) for g in (e_, a_, b_, c_)] == [0, half, half, 0]       # 1, -1, -1, 1
prod_rows = [(val(V4, x1, g) + val(V4, x2, g)) % 1 for g in (e_, a_, b_, c_)]
assert prod_rows == [0, half, half, 0] and root_sum_is(prod_rows, 0)            # 1, -1, -1, 1
cols = [(val(V4, ch, b_) + val(V4, ch, c_)) % 1 for ch in (x0, x1, x2, x3)]
assert [val(V4, ch, b_) for ch in (x0, x1, x2, x3)] == [0, half, 0, half]
assert [val(V4, ch, c_) for ch in (x0, x1, x2, x3)] == [0, half, half, 0]
assert cols == [0, 0, half, half] and root_sum_is(cols, 0)                     # 1, 1, -1, -1
for g, h in product(V4.elems, repeat=2):  # columns orthogonal
    assert root_sum_is([(val(V4, ch, g) - val(V4, ch, h)) % 1 for ch in charsV], 4 if g == h else 0)
assert annihilator(V4, charsV, frozenset([e_, a_])) == frozenset([x0, x1])
assert annihilator(V4, charsV, frozenset([e_, b_])) == frozenset([x0, x2])
assert annihilator(V4, charsV, frozenset([e_, c_])) == frozenset([x0, x3])
Vhat = dual(V4, charsV)
order2 = [H for H in Vhat.subgroups() if len(H) == 2]
assert len(order2) == 3
# sigma(H) = phi^{-1}(H^perp) for two choices of phi
phi = {e_: x0, a_: x1, b_: x2, c_: x3}
phi2 = {e_: x0, a_: x2, b_: x1, c_: x3}
for p in (phi, phi2):
    assert all(p[V4.mul(g, h)] == Vhat.mul(p[g], p[h]) for g in V4.elems for h in V4.elems)
pre = lambda p, S: frozenset(g for g in V4.elems if p[g] in S)
A = frozenset([e_, a_])
assert pre(phi, annihilator(V4, charsV, A)) == A
assert pre(phi2, annihilator(V4, charsV, A)) == frozenset([e_, b_])
done("grp.abelian.eg-characters-of-v4")

# =================================================================================================
# False statements

# Q_8
charsQ = characters(Q8)
assert len(charsQ) == 4
assert all(val(Q8, c, Q8_MINUS) == 0 for c in charsQ)
comm = qmul(qmul(Q8_I, Q8_J), qmul(Q8.inverse(Q8_I), Q8.inverse(Q8_J)))
assert comm == Q8_MINUS
Q8_K = qmul(Q8_I, Q8_J)
assert Q8_K == (0, 0, 0, 1) and qmul(Q8_K, Q8_I) == Q8_J
assert Q8.inverse(Q8_I) == (0, -1, 0, 0) and Q8.inverse(Q8_J) == (0, 0, -1, 0)
assert qmul(Q8_K, Q8_K) == Q8_MINUS and qmul(qmul(Q8_I, Q8_I), qmul(Q8_J, Q8_J)) == Q8_ONE
assert all(qmul(x, x) in (Q8_ONE, Q8_MINUS) for x in Q8.elems)
# the character of <i> sending i to the complex number i does not extend: it is -1 at -1
assert not any(val(Q8, c, Q8_I) == Fr(1, 4) for c in charsQ)
# S_3, the smallest non-abelian group: every quotient is isomorphic to a subgroup
subsS0 = S3.subgroups()
assert all(any(isomorphic(S3.quotient(N), S3.sub(H)) for H in subsS0) for N in subsS0 if S3.is_normal(N))
Z = frozenset([Q8_ONE, Q8_MINUS])
assert Q8.is_normal(Z)
QZ = Q8.quotient(Z)
assert QZ.order_stats() == Counter({1: 1, 2: 3}) and isomorphic(QZ, V4)
assert Q8.order_stats()[2] == 1
subsQ = Q8.subgroups()
assert not any(isomorphic(Q8.sub(H), V4) for H in subsQ if len(H) == 4)
# the subgroup <i> = C_4 is not isomorphic to any quotient
normals2 = [N for N in subsQ if len(N) == 2 and Q8.is_normal(N)]
assert normals2 == [Z] and isomorphic(Q8.sub(Q8.closure([Q8_I])), C4)
assert not isomorphic(QZ, C4)
# one subgroup of order 2, three of index 2
assert sum(1 for H in subsQ if len(H) == 2) == 1 and sum(1 for H in subsQ if len(H) == 4) == 3
done("grp.abelian.false-quotient-is-a-subgroup-nonabelian")

# S_3: two characters, three subgroups of order 2, one of index 2, C_3 not a quotient
charsS = characters(S3)
assert len(charsS) == 2
subsS = S3.subgroups()
assert sum(1 for H in subsS if len(H) == 2) == 3 and sum(1 for H in subsS if len(H) == 3) == 1
assert sorted(len(N) for N in subsS if S3.is_normal(N)) == [1, 3, 6]
# the second orthogonality relation fails at a 3-cycle: the sum over the two characters is 2
assert root_sum_is([val(S3, c, (1, 2, 0)) for c in charsS], 2)
# any two distinct transpositions multiply to a 3-cycle; (1 3)(1 2) = (1 2 3) (points 0, 1, 2 here)
transp = [g for g in S3.elems if S3.order(g) == 2]
assert all(S3.order(S3.mul(t, u)) == 3 for t in transp for u in transp if t != u)
assert S3.mul((2, 1, 0), (1, 0, 2)) == (1, 2, 0)
# t c = c^2 t for t = (1 2) and c = (1 2 3); the character of A_3 with c -> zeta_3 does not extend
t12, c123 = (1, 0, 2), (1, 2, 0)
assert S3.mul(t12, c123) == S3.mul(S3.mul(c123, c123), t12) != S3.mul(c123, t12)
assert all(val(S3, ch, c123) == 0 for ch in charsS)
done("grp.abelian.false-dual-has-order-of-group-nonabelian")
done("grp.abelian.false-as-many-subgroups-of-order-as-index-nonabelian")

# homomorphisms into C_2 need not extend: the identity of <2> in C_4 onto C_2
C2 = cyclic_product(2)
assert not any(f[(2,)] == (1,) for f in homs(C4, C2))
done("grp.abelian.false-homomorphisms-into-any-group-extend")

# C_4 with H = <g^2>: the only subgroup isomorphic to G/H is H itself
QH = C4.quotient(H2)
cands = [K for K in C4.subgroups() if isomorphic(C4.sub(K), QH)]
assert cands == [H2]
for f in isos:  # both isomorphisms phi send g^2 to chi_2, so sigma(H) = H
    assert f[(2,)] == table[2] and frozenset(g for g in C4.elems if f[g] in {table[0], table[2]}) == H2
assert not isomorphic(C4, cyclic_product(2, 2))
done("grp.abelian.false-quotient-is-a-complementary-subgroup")

# =================================================================================================
# Exercises

# 1. C_6
C6 = cyclic_product(6)
chars6 = characters(C6)
assert len(chars6) == 6
byj = {int(val(C6, c, (1,)) * 6): c for c in chars6}
for j in range(6):
    for k in range(6):
        assert val(C6, byj[j], (k,)) == Fr(j * k % 6, 6)
assert sorted(j for j in byj if char_order(byj[j]) == 6) == [1, 5]
assert sorted(j for j in byj if char_order(byj[j]) == 3) == [2, 4]
assert sorted(j for j in byj if is_real_valued(byj[j])) == [0, 3]
done("x.grp.abelian.characters.01")

# 2. true-false on values
assert all(6 % v.denominator == 0 for c in chars6 for v in c)                     # (a)
assert not any(v == Fr(1, 4) for c in chars6 for v in c)                          # (b)
C12 = cyclic_product(12)
assert sum(1 for c in characters(C12) if is_real_valued(c)) == 2                 # (d)
assert not any(v in (Fr(1, 4), Fr(3, 4)) for c in charsV for v in c)              # (e)
# (c), one instance: characters of C_2 x C_4 agreeing on the two generators are equal
C2C4 = cyclic_product(2, 4)
chars24 = characters(C2C4)
assert len({(val(C2C4, c, (1, 0)), val(C2C4, c, (0, 1))) for c in chars24}) == len(chars24)
done("x.grp.abelian.characters.02")

# 4. (Z/9)* and (Z/12)*
U9 = units_mod(9)
assert U9.elems == [1, 2, 4, 5, 7, 8] and [pow(2, k, 9) for k in range(1, 7)] == [2, 4, 8, 7, 5, 1]
charsU9 = characters(U9)
assert len(charsU9) == 6
real9 = [c for c in charsU9 if is_real_valued(c)]
assert len(real9) == 2
quad = next(c for c in real9 if any(c))
assert {g for g in U9.elems if val(U9, quad, g) == 0} == {1, 4, 7} == {pow(x, 2, 9) for x in U9.elems}
assert {g for g in U9.elems if val(U9, quad, g) == half} == {2, 8, 5}
U12 = units_mod(12)
assert U12.elems == [1, 5, 7, 11] and all(x * x % 12 == 1 for x in U12.elems) and 5 * 7 % 12 == 11
charsU12 = characters(U12)
assert len(charsU12) == 4 and all(is_real_valued(c) for c in charsU12)
rows = sorted(tuple(-1 if val(U12, c, g) else 1 for g in (1, 5, 7, 11)) for c in charsU12)
assert rows == sorted([(1, 1, 1, 1), (1, -1, 1, -1), (1, 1, -1, -1), (1, -1, -1, 1)])
mod4 = tuple(1 if g % 4 == 1 else -1 for g in (1, 5, 7, 11))
mod3 = tuple(1 if g % 3 == 1 else -1 for g in (1, 5, 7, 11))
assert mod4 == (1, 1, -1, -1) and mod3 == (1, -1, 1, -1)
done("x.grp.abelian.characters.04")

# 5. C_2 x C_4
assert len(chars24) == 8
for c in chars24:
    s, t = val(C2C4, c, (1, 0)) * 2, val(C2C4, c, (0, 1)) * 4
    for x, y in C2C4.elems:
        assert val(C2C4, c, (x, y)) == (Fr(s * x, 2) + Fr(t * y, 4)) % 1
assert Counter(char_order(c) for c in chars24) == Counter({1: 1, 2: 3, 4: 4})
assert C2C4.order_stats() == Counter({1: 1, 2: 3, 4: 4})
D24 = dual(C2C4, chars24)
assert isomorphic(D24, C2C4)
g1 = next(c for c in chars24 if (val(C2C4, c, (1, 0)), val(C2C4, c, (0, 1))) == (half, 0))
g2 = next(c for c in chars24 if (val(C2C4, c, (1, 0)), val(C2C4, c, (0, 1))) == (0, Fr(1, 4)))
assert D24.closure([g1, g2]) == frozenset(chars24) and D24.closure([g1]) & D24.closure([g2]) == {D24.e}
done("x.grp.abelian.characters.05")

# 6. C_4 x C_6
C4C6 = cyclic_product(4, 6)
chars46 = characters(C4C6)
assert len(chars46) == 24
assert sum(1 for c in chars46 if is_real_valued(c)) == 4
oc = Counter(char_order(c) for c in chars46)
assert oc[12] == 8 and oc[4] == 4 and oc[24] == 0
assert C4C6.order_stats()[12] == 8
done("x.grp.abelian.characters.06")

# 7. find-flaw: G = C_4 = <x>, H = <x^2>, psi(x^2) = -1
psi = {(0,): Fr(0), (2,): half}
# with w = 1 the formula gives two values at x^2: psi(x^2) w^0 = -1 and psi(e) w^2 = 1
assert (psi[(2,)] + 0 * 0) % 1 != (psi[(0,)] + 2 * 0) % 1
# the extensions of psi are exactly the characters with chi(x) = i or -i, i.e. w^2 = psi(x^2)
ext = [c for c in chars4 if val(C4, c, (2,)) == half]
assert sorted(val(C4, c, (1,)) for c in ext) == [Fr(1, 4), Fr(3, 4)]
done("x.grp.abelian.characters.07")

# 9. C_3 x C_9
C3C9 = cyclic_product(3, 9)
subs39 = C3C9.subgroups()
assert len(subs39) == 10
assert sum(1 for H in subs39 if len(H) == 3) == 4 and sum(1 for H in subs39 if len(H) == 9) == 4
assert len(C3C9.killed(3)) == 9 and C3C9.order_stats()[9] == 18
assert sum(1 for H in subs39 if len(H) == 9 and any(C3C9.order(g) == 9 for g in H)) == 3
a9, b9 = (1, 0), (0, 1)
pw = lambda g, k: C3C9.power(g, k)
listed3 = {C3C9.closure([a9]), C3C9.closure([pw(b9, 3)]), C3C9.closure([C3C9.mul(a9, pw(b9, 3))]),
           C3C9.closure([C3C9.mul(a9, pw(b9, 6))])}
listed9 = {C3C9.killed(3), C3C9.closure([b9]), C3C9.closure([C3C9.mul(a9, b9)]),
           C3C9.closure([C3C9.mul(pw(a9, 2), b9)])}
assert listed3 == {H for H in subs39 if len(H) == 3} and listed9 == {H for H in subs39 if len(H) == 9}
done("x.grp.abelian.characters.09")

# 12(b). A_4: at most one subgroup of each prime index, not cyclic
def sgn(p):
    return (-1) ** sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])


A4 = Group([p for p in __import__("itertools").permutations(range(4)) if sgn(p) == 1], pmul, (0, 1, 2, 3))
assert len(A4) == 12 and A4.order_stats() == Counter({1: 1, 2: 3, 3: 8})
subsA4 = A4.subgroups()
V = frozenset(g for g in A4.elems if A4.order(g) <= 2)
assert len(V) == 4 and [H for H in subsA4 if len(H) == 4] == [V]                  # index 3: exactly one
assert not any(len(H) == 6 for H in subsA4)                                        # index 2: none
assert sum(1 for H in subsA4 if len(H) == 2) == 3
# (1 2)(3 4) . (1 3)(2 4) = (1 4)(2 3), on the points 0, 1, 2, 3
assert A4.mul((1, 0, 3, 2), (2, 3, 0, 1)) == (3, 2, 1, 0)
# every 3-cycle s is the square of s^2
assert all(A4.power(A4.power(g, 2), 2) == g for g in A4.elems if A4.order(g) == 3)
assert 12 not in A4.order_stats()
done("x.grp.abelian.characters.12")

# 13. smallest witnesses: S_3 (subgroup C_3, no quotient of order 3); Q_8 (quotient V_4, no subgroup V_4)
A3 = S3.closure([(1, 2, 0)])
assert len(A3) == 3 and S3.is_normal(A3)
# conjugating (1 2) by (1 3) gives (3 2)
t13 = (2, 1, 0)
assert S3.mul(S3.mul(t13, (1, 0, 2)), S3.inverse(t13)) == (0, 2, 1)
assert not any(len(N) == 2 and S3.is_normal(N) for N in subsS)
quotsS = [S3.quotient(N) for N in subsS if S3.is_normal(N)]
assert all(any(isomorphic(Q, S3.sub(H)) for H in subsS) for Q in quotsS)
assert not S3.is_abelian() and not Q8.is_abelian()
for G in (cyclic_product(4), cyclic_product(2, 2)):
    assert G.is_abelian()
done("x.grp.abelian.characters.13")

# 14. squares and characters
C2 = cyclic_product(2)
assert not any(char_order(c) == 4 for c in characters(C2)) and C2.powers(4) == {(0,)}
U13 = units_mod(13)
assert [pow(2, k, 13) for k in range(1, 13)] == [2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7, 1]
charsU13 = characters(U13)
quad13 = [c for c in charsU13 if char_order(c) == 2]
assert len(quad13) == 1 and val(U13, quad13[0], 2) == half and val(U13, quad13[0], 10) == 0
assert 6 * 6 % 13 == 10
# (a) on instances: g in G^n iff chi(g) = 1 for all chi with chi^n = 1
for G in (C2C4, C3C9, C4C6, U13, U9):
    cs = characters(G)
    for n in (2, 3, 4, 6):
        Xn = [c for c in cs if all((n * v) % 1 == 0 for v in c)]
        assert lower_annihilator(G, Xn) == G.powers(n)
done("x.grp.abelian.characters.14")

# 15. counting solutions of x^3 = a in (Z/13)*
assert [pow(2, k, 13) for k in range(1, 13)] == [2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7, 1]
assert pow(2, 9, 13) == 5 and sorted(x for x in U13.elems if pow(x, 3, 13) == 5) == [7, 8, 11]
assert [pow(2, k, 13) for k in (3, 7, 11)] == [8, 11, 7] and 8 ** 3 == 512 == 39 * 13 + 5
assert not any(pow(x, 3, 13) == 2 for x in U13.elems)
# (b) the list: x = 2^s has x^3 = 5 = 2^9 iff 3s = 9 mod 12 iff s = 3 mod 4
assert [s for s in range(12) if (3 * s - 9) % 12 == 0] == [s for s in range(12) if s % 4 == 3] == [3, 7, 11]
assert all(pow(2, 3 * s, 13) == pow(pow(2, s, 13), 3, 13) for s in range(12))
cube_killed = [c for c in charsU13 if all((3 * v) % 1 == 0 for v in c)]
assert len(cube_killed) == 3
assert root_sum_is([val(U13, c, 5) for c in cube_killed], 3)
assert root_sum_is([val(U13, c, 2) for c in cube_killed], 0)
# (b) the sum for a = 2^t is 3 if 3 divides t and 0 otherwise
for t in range(12):
    assert root_sum_is([val(U13, c, pow(2, t, 13)) for c in cube_killed], 3 if t % 3 == 0 else 0)
# (a) on instances
for G in (C2C4, C4C6, U13):
    cs = characters(G)
    for n in (2, 3, 4):
        Xn = [c for c in cs if all((n * v) % 1 == 0 for v in c)]
        for a in G.elems:
            count = sum(1 for x in G.elems if G.power(x, n) == a)
            assert root_sum_is([val(G, c, a) for c in Xn], count)
done("x.grp.abelian.characters.15")

# 16. |Hom(G, H)| = |Hom(H, G)|
for A, B, expected in [(C2C4, cyclic_product(8), 8), (C4C6, C12, 24), (C3C9, cyclic_product(27), 27)]:
    assert len(homs(A, B)) == len(homs(B, A)) == expected
assert len(homs(C2, S3)) == 4 and len(homs(S3, C2)) == 2
done("x.grp.abelian.characters.16")

# 17. isomorphisms C_n -> dual commuting with every automorphism exist exactly when n divides 24
def equivariant_exists(n):
    units = [k for k in range(1, n + 1) if gcd(k, n) == 1]
    for a in units:  # phi(g) = chi_a, chi_a(x) = zeta^(a x); phi(g^k) = chi_(a k)
        ok = True
        for k in units:
            kinv = next(m for m in units if (k * m) % n == 1 % n)
            # (phi(g) o alpha_k^{-1})(x) = chi_a(k^{-1} x); compare with phi(g^k)(x) = chi_a(k x)
            if any((a * k * x) % n != (a * kinv * x) % n for x in range(n)):
                ok = False
                break
        if ok:
            return True
    return False


assert [n for n in range(1, 101) if equivariant_exists(n)] == [1, 2, 3, 4, 6, 8, 12, 24]
assert not equivariant_exists(5)
assert pow(2, 2, 9) == 4 and pow(3, 2, 16) == 9 and all(pow(2, 2, p) != 1 for p in (5, 7, 11, 13))
assert all((k * k - 1) % 24 == 0 for k in range(1, 24) if gcd(k, 24) == 1)
# (c) the double dual commutes with every automorphism, checked on C_2 x C_4
auts = [f for f in homs(C2C4, C2C4) if len(set(f.values())) == 8]
for f in auts:
    finv = {v: k for k, v in f.items()}
    for x in C2C4.elems:
        for c in chars24:
            # alpha^{**}(ev(x))(chi) = ev(x)(chi o alpha) = chi(alpha(x))
            assert val(C2C4, c, f[x]) == val(C2C4, tuple(val(C2C4, c, f[g]) for g in C2C4.elems), x)
done("x.grp.abelian.characters.17")

# =================================================================================================
# Instances of the general statements (they do not earn the mark script)

for G in (C4, V4, C6, C2C4, C3C9, U9, U12, C4C6):
    cs = characters(G)
    n = len(G)
    # dual group: same order, isomorphic, |dual[k]| = |G[k]|
    assert len(cs) == n
    Gh = dual(G, cs)
    for k in (2, 3, 4, 6, 9):
        assert sum(1 for c in cs if all((k * v) % 1 == 0 for v in c)) == len(G.killed(k))
    assert Gh.order_stats() == G.order_stats()
    # orthogonality relations, both
    for c in cs:
        assert root_sum_is(list(c), n if all(v == 0 for v in c) else 0)
    for g in G.elems:
        assert root_sum_is([val(G, c, g) for c in cs], n if g == G.e else 0)
    # double dual: ev is injective
    assert len({tuple(val(G, c, g) for c in cs) for g in G.elems}) == n
    # extension and annihilators
    subs = G.subgroups()
    for H in subs:
        Hs = sorted(H, key=G.index.get)
        HG = G.sub(H)
        csH = characters(HG)
        res = Counter(restrict(G, c, H) for c in cs)
        assert set(res) == set(csH) and set(res.values()) == {n // len(H)}
        perp = annihilator(G, cs, H)
        assert len(perp) == n // len(H) and lower_annihilator(G, perp) == H
    perps = {annihilator(G, cs, H) for H in subs}
    assert perps == Gh.subgroups()
    # as many subgroups of order d as of index d
    for d in range(1, n + 1):
        if n % d == 0:
            assert sum(1 for H in subs if len(H) == d) == sum(1 for H in subs if len(H) == n // d)
    # every quotient is isomorphic to a subgroup, and conversely
    quots = [G.quotient(H) for H in subs]
    for Q in quots:
        assert any(len(K) == len(Q) and isomorphic(G.sub(K), Q) for K in subs)
    for H in subs:
        assert any(len(Q) == len(H) and isomorphic(G.sub(H), Q) for Q in quots)
    # Fourier inversion and Plancherel for an integer-valued function
    f = {g: (3 * i * i + 1) % 5 - 2 for i, g in enumerate(G.elems)}
    for g in G.elems:
        terms = [(f[h], val(G, c, g) - val(G, c, h)) for c in cs for h in G.elems]
        assert is_zero(terms + [(-n * f[g], 0)])
    terms = [(f[h] * f[h2], val(G, c, h2) - val(G, c, h)) for c in cs for h in G.elems for h2 in G.elems]
    assert is_zero(terms + [(-n * sum(f[h] ** 2 for h in G.elems), 0)])
    # annihilators of HK and of H cap K
    for H, K in product(list(subs)[:6], repeat=2):
        HK = G.closure(list(H | K))
        assert annihilator(G, cs, HK) == annihilator(G, cs, H) & annihilator(G, cs, K)
        assert annihilator(G, cs, H & K) == Gh.closure(list(annihilator(G, cs, H) | annihilator(G, cs, K)))
done("instances of the theorems on eight groups (not a mark)")
