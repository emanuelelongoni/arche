"""Checks of the concrete claims in 01-homomorphisms.md.

Run from the cluster directory: python3 checks/homomorphisms.py
Needs sympy (pip install sympy).

Permutations are tuples p of images, written with the lesson's points 1..n: p[i - 1] is the image of i.
They compose right to left, as in the lesson: mul(p, q) applies q first, then p.
"""
from itertools import permutations, product
from math import gcd

import sympy as sp


def done(unit):
    print("ok", unit)


# --- permutations, composed right to left ---------------------------------------------

def identity(n):
    return tuple(range(1, n + 1))


def cyc(n, *cycles):
    """The permutation of 1..n with the given cycles, e.g. cyc(3, (1, 2, 3))."""
    img = list(range(1, n + 1))
    for c in cycles:
        for i, x in enumerate(c):
            img[x - 1] = c[(i + 1) % len(c)]
    return tuple(img)


def mul(p, q):
    return tuple(p[q[i] - 1] for i in range(len(p)))


def inv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x - 1] = i + 1
    return tuple(out)


def power(p, k, mul=mul, e=None, inv=inv):
    e = identity(len(p)) if e is None else e
    if k < 0:
        p, k = inv(p), -k
    out = e
    for _ in range(k):
        out = mul(out, p)
    return out


def sym(n):
    return [tuple(p) for p in permutations(range(1, n + 1))]


def sign(p):
    inversions = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
    return -1 if inversions % 2 else 1


def order(x, mul, e):
    k, y = 1, x
    while y != e:
        y, k = mul(y, x), k + 1
    return k


def is_hom(f, G, mulG, mulH):
    return all(f(mulG(a, b)) == mulH(f(a), f(b)) for a in G for b in G)


def closure(gens, mul, e):
    out, frontier = {e}, [e]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mul(x, g)
            if y not in out:
                out.add(y)
                frontier.append(y)
    return out


S3 = sym(3)
e3 = identity(3)
t12, t13, t23 = cyc(3, (1, 2)), cyc(3, (1, 3)), cyc(3, (2, 3))
c123, c132 = cyc(3, (1, 2, 3)), cyc(3, (1, 3, 2))
A3 = {e3, c123, c132}
times = lambda x, y: x * y


def zmod(n):
    return list(range(n)), (lambda x, y: (x + y) % n)


# --- grp.homs.pair-reduction-and-determinant ---------------------------------------------
R = range(-60, 61)
assert all((m + n) % 6 == ((m % 6) + (n % 6)) % 6 for m in R for n in R)
assert [n for n in R if n % 6 == 0] == [n for n in R if n in {6 * k for k in range(-10, 11)}]
assert all(n % 6 == 2 for n in (-4, 2, 8, 14))
assert {n for n in R if n % 6 == 2} == {2 + 6 * k for k in range(-11, 10)} & set(R)
a, b, c, d, p, q, r, s, x, y = sp.symbols("a b c d p q r s x y")
A = sp.Matrix([[a, b], [c, d]])
B = sp.Matrix([[p, q], [r, s]])
assert sp.expand((A * B).det() - A.det() * B.det()) == 0
Ad = sp.Matrix([[x, 0], [0, 1]])
assert Ad.det() == x
assert sp.simplify((Ad.inv() * B).det() - B.det() / x) == 0
done("grp.homs.pair-reduction-and-determinant")

# --- grp.homs.eg-homomorphisms-out-of-s3 ---------------------------------------------------
conj12 = lambda g: mul(mul(t12, g), t12)
maps = {
    "identity": (lambda g: g, mul, {e3}, set(S3)),
    "trivial": (lambda g: e3, mul, set(S3), {e3}),
    "sign": (sign, times, A3, {1, -1}),
    "conjugation by (1 2)": (conj12, mul, {e3}, set(S3)),
}
for name, (f, mulH, kernel, image) in maps.items():
    assert is_hom(f, S3, mul, mulH), name
    unit = 1 if mulH is times else e3
    assert {g for g in S3 if f(g) == unit} == kernel, name
    assert {f(g) for g in S3} == image, name
assert all(conj12(conj12(g)) == g for g in S3)  # conjugation by (1 2) is its own inverse
odd = {g for g in S3 if sign(g) == -1}
assert odd == {t12, t13, t23}
assert odd == {mul(t12, k) for k in A3} == {mul(k, t12) for k in A3}
assert is_hom(lambda g: g, list(A3), mul, mul)  # inclusion of A_3
done("grp.homs.eg-homomorphisms-out-of-s3")

# --- grp.homs.eg-other-structures ----------------------------------------------------------
Z6 = range(6)
h = lambda v: (3 * v) % 6
assert all(h((u + v) % 6) == (h(u) + h(v)) % 6 for u in Z6 for v in Z6)
assert all(h((u * v) % 6) == (h(u) * h(v)) % 6 for u in Z6 for v in Z6)
assert h(1) == 3 != 1 and (3 * 3) % 6 == 3
done("grp.homs.eg-other-structures")

# --- grp.homs.false-monoid-map-preserves-identity ------------------------------------------
N01 = [0, 1]
zero = lambda v: 0
assert all(zero(u * v) == zero(u) * zero(v) for u in N01 for v in N01)
assert all(1 * v == v == v * 1 for v in N01) and zero(1) == 0 != 1
assert 0 * 0 == 0 and not any(0 * v == 1 for v in N01)  # 0 is idempotent, not invertible
diag = lambda t: sp.Matrix([[t, 0], [0, 0]])
assert diag(x) * diag(y) == diag(x * y)
assert diag(1) != sp.eye(2)
done("grp.homs.false-monoid-map-preserves-identity")

# --- grp.homs.false-identity-and-inverses-suffice ------------------------------------------
cube = lambda t: t ** 3
assert cube(0) == 0 and sp.expand(cube(-x) + cube(x)) == 0
assert cube(1 + 1) == 8 and cube(1) + cube(1) == 2
c5 = lambda v: (v ** 3) % 5
assert c5(0) == 0 and all(c5((-v) % 5) == (-c5(v)) % 5 for v in range(5))
assert c5(2) == 3 and (c5(1) + c5(1)) % 5 == 2
done("grp.homs.false-identity-and-inverses-suffice")

# --- grp.homs.false-hom-preserves-order ----------------------------------------------------
Z4, add4 = zmod(4)
Z2, add2 = zmod(2)
red = lambda v: v % 2
assert is_hom(red, Z4, add4, add2)
assert order(1, add4, 0) == 4 and order(red(1), add2, 0) == 2
assert {v for v in Z4 if red(v) == 0} == {0, 2}
# the infinite witness Z -> Z/2, sampled on a range: reduction is additive, and no n * 1 with 1 <= n <= 200 is 0 in Z
assert all((m + n) % 2 == (m % 2 + n % 2) % 2 for m in range(-50, 51) for n in range(-50, 51))
assert all(n * 1 != 0 for n in range(1, 201)) and order(1 % 2, add2, 0) == 2
# a non-injective map that keeps the order of one element: projection Z/2 x Z/2 -> Z/2, (u, v) -> u
V22 = [(u, v) for u in Z2 for v in Z2]
add22 = lambda s_, t_: ((s_[0] + t_[0]) % 2, (s_[1] + t_[1]) % 2)
pr1 = lambda s_: s_[0]
assert is_hom(pr1, V22, add22, add2)
assert {s_ for s_ in V22 if pr1(s_) == 0} == {(0, 0), (0, 1)}
assert order((1, 0), add22, (0, 0)) == 2 == order(pr1((1, 0)), add2, 0)
done("grp.homs.false-hom-preserves-order")

# --- grp.homs.false-trivial-kernel-without-hom ---------------------------------------------
Z3, add3 = zmod(3)
g3 = {0: 0, 1: 1, 2: 1}.get
assert [v for v in Z3 if g3(v) == 0] == [0] and g3(1) == g3(2)
assert g3(add3(1, 1)) == 1 and add3(g3(1), g3(1)) == 2
assert not is_hom(g3, Z3, add3, add3)
# a witness with a smaller target: Z/3 -> Z/2, 0 -> 0, 1, 2 -> 1
g32 = {0: 0, 1: 1, 2: 1}.get
assert [v for v in Z3 if g32(v) == 0] == [0] and g32(1) == g32(2)
assert not is_hom(g32, Z3, add3, add2)
done("grp.homs.false-trivial-kernel-without-hom")

# --- grp.homs.false-trivial-kernel-monoid --------------------------------------------------
M3, M2 = [0, 1, 2], [0, 1]
assert all(max(0, v) == v for v in M3)  # 0 is the identity of both monoids
fm = {0: 0, 1: 1, 2: 1}.get
assert all(fm(max(u, v)) == max(fm(u), fm(v)) for u in M3 for v in M3) and fm(0) == 0
assert [v for v in M3 if fm(v) == 0] == [0] and fm(1) == fm(2)
assert not any(max(1, v) == 0 for v in M3)  # 1 has no inverse
done("grp.homs.false-trivial-kernel-monoid")

# --- x.grp.homs.homomorphisms.01 -----------------------------------------------------------
Z12, add12 = zmod(12)
al = lambda v: (3 * v) % 12
assert is_hom(al, Z12, add12, add12)
assert {v for v in Z12 if al(v) == 0} == {0, 4, 8} and {al(v) for v in Z12} == {0, 3, 6, 9}
be = lambda v: (v + 3) % 12
assert be(0) == 3 and not is_hom(be, Z12, add12, add12)
sq = lambda g: mul(g, g)
assert mul(t12, t13) == c132 and sq(c132) == c123 and mul(sq(t12), sq(t13)) == e3
assert not is_hom(sq, S3, mul, mul)
assert is_hom(conj12, S3, mul, mul) and {conj12(g) for g in S3} == set(S3)
assert [g for g in S3 if conj12(g) == e3] == [e3]
Z6l, add6 = zmod(6)
ep = lambda k: power(c123, k)
assert power(c123, 3) == e3 and all(ep(k) == ep(k + 6) for k in range(-12, 12))
assert is_hom(ep, Z6l, add6, mul)
assert {k for k in Z6l if ep(k) == e3} == {0, 3} and {ep(k) for k in Z6l} == A3
done("x.grp.homs.homomorphisms.01")

# --- x.grp.homs.homomorphisms.02 -----------------------------------------------------------
assert inv(mul(t12, t13)) == mul(t13, t12) != mul(t12, t13) == mul(inv(t12), inv(t13))
assert not is_hom(inv, S3, mul, mul)
assert is_hom(lambda v: (-v) % 6, Z6l, add6, add6)  # instance: inversion on an abelian group
assert all(mul(u, v) == mul(v, u) for u in A3 for v in A3)
assert mul(t12, t13) != mul(t13, t12)
assert {sign(g) for g in S3} == {1, -1}
done("x.grp.homs.homomorphisms.02")

# --- x.grp.homs.homomorphisms.04 -----------------------------------------------------------
# witness: reduction Z/4 -> Z/2, a = 1, m = 2, a^m = 2 lies in the kernel and is not 0
assert order(red(1), add2, 0) == 2 and red((1 + 1) % 4) == 0 and (1 + 1) % 4 != 0
done("x.grp.homs.homomorphisms.04")

# --- x.grp.homs.homomorphisms.05 (instance only: the witness that rejects line F) --------
# the unit is order-lines, so it is not marked script; this asserts only the witness in its solution
assert sign(t12) * sign(t13) == sign(t13) * sign(t12)
assert mul(t12, t13) == c132 and mul(t13, t12) == c123 and c132 != c123
done("x.grp.homs.homomorphisms.05 (witness for line F only)")

# --- x.grp.homs.homomorphisms.06 -----------------------------------------------------------
assert zero(1) * zero(1) == zero(1) and zero(1) != 1  # trivial group {e} -> ({0, 1}, x), e -> 0
Pm = {0: diag(1), 1: diag(-1)}
assert all(Pm[(u + v) % 2] == Pm[u] * Pm[v] for u in Z2 for v in Z2)
assert Pm[0] != sp.eye(2)
assert all(Pm[0] * Pm[v] == Pm[v] == Pm[v] * Pm[0] for v in Z2)
assert Pm[0] * Pm[0] == Pm[0]  # u = f(e) equals its own square
# when u is not the identity of N, the image misses the identity of N
assert 1 not in {zero(1)} and all(Pm[v] != sp.eye(2) for v in Z2)
done("x.grp.homs.homomorphisms.06")

# --- x.grp.homs.homomorphisms.07 -----------------------------------------------------------
S4 = sym(4)
e4 = identity(4)
c1234 = cyc(4, (1, 2, 3, 4))
emb = lambda k: power(c1234, k)
assert power(c1234, 4) == e4 and is_hom(emb, Z4, add4, mul)
assert [k for k in Z4 if emb(k) == e4] == [0]
# V_4 = {e, a, b, c}, encoded as 0, 1, 2, 3 with product given by xor
V4 = [0, 1, 2, 3]
xor = lambda u, v: u ^ v
vmap = {0: e4, 1: cyc(4, (1, 2), (3, 4)), 2: cyc(4, (1, 3), (2, 4)), 3: cyc(4, (1, 4), (2, 3))}.get
assert mul(vmap(1), vmap(2)) == vmap(3)
assert all(mul(vmap(v), vmap(v)) == e4 for v in V4)
# the other five products: yx = z, xz = zx = y, yz = zy = x
assert mul(vmap(2), vmap(1)) == vmap(3)
assert mul(vmap(1), vmap(3)) == vmap(2) == mul(vmap(3), vmap(1))
assert mul(vmap(2), vmap(3)) == vmap(1) == mul(vmap(3), vmap(2))
assert is_hom(vmap, V4, xor, mul) and len({vmap(v) for v in V4}) == 4
assert {order(g, mul, e4) for g in S4} == {1, 2, 3, 4}
done("x.grp.homs.homomorphisms.07")

# --- x.grp.homs.homomorphisms.08 -----------------------------------------------------------
def gl2(pr):
    mats = [(a_, b_, c_, d_) for a_, b_, c_, d_ in product(range(pr), repeat=4) if (a_ * d_ - b_ * c_) % pr]
    det = lambda m: (m[0] * m[3] - m[1] * m[2]) % pr
    mm = lambda m, n: ((m[0] * n[0] + m[1] * n[2]) % pr, (m[0] * n[1] + m[1] * n[3]) % pr,
                       (m[2] * n[0] + m[3] * n[2]) % pr, (m[2] * n[1] + m[3] * n[3]) % pr)
    return mats, det, mm


G3, det3, mm3 = gl2(3)
assert len(G3) == 48 == (9 - 1) * (9 - 3)
assert is_hom(det3, G3, mm3, lambda u, v: (u * v) % 3)
assert {det3(m) for m in G3} == {1, 2} and det3((2, 0, 0, 1)) == 2
assert len([m for m in G3 if det3(m) == 1]) == 24 == len([m for m in G3 if det3(m) == 2])
G2, det2, mm2 = gl2(2)
assert len(G2) == 6 == (4 - 1) * (4 - 2) and {det2(m) for m in G2} == {1}
done("x.grp.homs.homomorphisms.08")

# --- x.grp.homs.homomorphisms.10 -----------------------------------------------------------
assert all(sign(g) == 1 for g in A3) and any(g != e3 for g in A3) and {sign(g) for g in S3} != {1}
done("x.grp.homs.homomorphisms.10")

# --- x.grp.homs.homomorphisms.12 -----------------------------------------------------------
def all_homs(G, mulG, H, mulH):
    out = []
    for values in product(H, repeat=len(G)):
        f = dict(zip(G, values))
        if all(f[mulG(u, v)] == mulH(f[u], f[v]) for u in G for v in G):
            out.append(f)
    return out


assert all(order(v, add3, 0) in (1, 3) for v in Z3)  # every element of a group of order 3 has order dividing 3
to3 = all_homs(S3, mul, Z3, add3)
assert len(to3) == 1 and set(to3[0].values()) == {0}
to2 = all_homs(S3, mul, Z2, add2)
assert len(to2) == 2
assert any(all(f[g] == (0 if sign(g) == 1 else 1) for g in S3) for f in to2)
assert closure([t12, t13, t23], mul, e3) == set(S3)
assert mul(t12, t13) == c132 and mul(c132, c132) == c123
done("x.grp.homs.homomorphisms.12")

# --- x.grp.homs.homomorphisms.14 -----------------------------------------------------------
def power_hom_residues(G, mulG, e, m):
    ks = []
    for k in range(-2 * m, 2 * m + 1):
        pk = lambda g, k=k: power(g, k, mulG, e, lambda u: power(u, order(u, mulG, e) - 1, mulG, e, None))
        if is_hom(pk, G, mulG, mulG):
            ks.append(k % m)
    return set(ks)


def exponent(G, mulG, e):
    out = 1
    for g in G:
        o = order(g, mulG, e)
        out = out * o // gcd(out, o)
    return out


assert exponent(S3, mul, e3) == 6
assert power_hom_residues(S3, mul, e3, 6) == {0, 1}
p3 = lambda g: power(g, 3)
p4 = lambda g: power(g, 4)
assert p3(t12) == t12 and p3(c123) == e3 and p3(mul(t12, t13)) == e3 != mul(p3(t12), p3(t13))
assert p4(t12) == e3 and p4(c132) == c132 and p4(mul(t12, t13)) == c132 != mul(p4(t12), p4(t13))
p2 = lambda g: power(g, 2)
p5 = lambda g: power(g, 5)
assert p2(mul(t12, t13)) == c123 and mul(p2(t12), p2(t13)) == e3
assert all(p5(g) == inv(g) for g in S3)
assert all(p3(t) == t and p4(t) == e3 for t in (t12, t13, t23))
assert all(p3(c) == e3 and p4(c) == c for c in (c123, c132))
r4, s4 = cyc(4, (1, 2, 3, 4)), cyc(4, (2, 4))
D4 = sorted(closure([r4, s4], mul, e4))
assert len(D4) == 8 and exponent(D4, mul, e4) == 4
assert power_hom_residues(D4, mul, e4, 4) == {0, 1}


def qmul(u, v):
    a1, b1, c1, d1 = u
    a2, b2, c2, d2 = v
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2, a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2, a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


one = (1, 0, 0, 0)
Q8 = sorted(closure([(0, 1, 0, 0), (0, 0, 1, 0)], qmul, one))
assert len(Q8) == 8 and exponent(Q8, qmul, one) == 4
assert power_hom_residues(Q8, qmul, one, 4) == {0, 1}
assert any(mul(u, v) != mul(v, u) for u in D4 for v in D4)
assert any(qmul(u, v) != qmul(v, u) for u in Q8 for v in Q8)


# the group of order 27: pairs (i, j), i mod 9, j mod 3, with (i, j)(k, l) = (i + 4^j k, j + l)
def m27(u, v):
    return ((u[0] + pow(4, u[1], 9) * v[0]) % 9, (u[1] + v[1]) % 3)


M27 = [(i, j) for i in range(9) for j in range(3)]
e27 = (0, 0)
assert pow(4, 3, 9) == 1
assert all(m27(m27(u, v), w) == m27(u, m27(v, w)) for u in M27 for v in M27 for w in M27)
assert all(m27(e27, u) == u == m27(u, e27) for u in M27)
assert all(any(m27(u, v) == e27 for v in M27) for u in M27)
assert any(m27(u, v) != m27(v, u) for u in M27 for v in M27)
assert len(M27) == 27 and exponent(M27, m27, e27) == 9
assert order((1, 0), m27, e27) == 9 and order((0, 1), m27, e27) == 3
cube27 = lambda g: m27(g, m27(g, g))
assert is_hom(cube27, M27, m27, m27)
assert cube27((1, 0)) == (3, 0) != e27 and cube27((1, 0)) != (1, 0)
assert m27(m27((0, 1), (1, 0)), (0, 2)) == (4, 0)  # b a b^-1 = a^4
assert {cube27(g) for g in M27} == {(0, 0), (3, 0), (6, 0)}
inv27 = lambda u: next(v for v in M27 if m27(u, v) == e27)
comms = {m27(m27(u, v), m27(inv27(u), inv27(v))) for u in M27 for v in M27}
assert comms == {(0, 0), (3, 0), (6, 0)}  # every commutator has order dividing 3 ...
assert all(m27(z, g) == m27(g, z) for z in comms for g in M27)  # ... and is central
done("x.grp.homs.homomorphisms.14")

# --- x.grp.homs.homomorphisms.15 -----------------------------------------------------------
fi = lambda g: e3 if sign(g) == 1 else t12
assert is_hom(fi, S3, mul, mul) and all(fi(fi(g)) == fi(g) for g in S3)
assert {g for g in S3 if fi(g) == e3} == A3 and {fi(g) for g in S3} == {e3, t12}
assert sorted(mul(k_, x_) for k_ in A3 for x_ in (e3, t12)) == sorted(S3)  # each g = kx exactly once
done("x.grp.homs.homomorphisms.15")
