"""Checks of the concrete claims in lessons/techniques/define-on-generators-and-check-relations.md.

Run from the repository root:
    python3 lessons/techniques/checks/define-on-generators-and-check-relations.py
Needs sympy (pip install sympy), used only for coset enumeration on presentations.

Conventions. A permutation of 1..n is stored as a tuple p on 0..n-1 with p[i] the image
of i, and pmul(p, q) is "p after q": the lesson's product pq, composed right to left.
A finite group is a triple (elements, mul, identity). hom(...) decides whether a choice
of images of generators extends to a homomorphism by building the map element by element
and testing that it is consistent; it does not use von Dyck's theorem, so it checks the
conclusions that the lesson draws from that theorem.
"""
from fractions import Fraction
from itertools import product
from math import factorial, gcd

from sympy.combinatorics.fp_groups import FpGroup
from sympy.combinatorics.free_groups import free_group


def done(unit):
    print("ok", unit)


# --- permutations ---------------------------------------------------------------------
def perm(n, *cycles):
    """The permutation of 1..n with the given cycles (points written from 1)."""
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def pmul(p, q):
    return tuple(p[i] for i in q)


def pinv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


def closure(gens, mul, e):
    seen, todo = {e}, [e]
    while todo:
        g = todo.pop()
        for x in gens:
            h = mul(g, x)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return seen


def pgroup(n, *gens):
    e = tuple(range(n))
    return closure(gens, pmul, e), pmul, e


def power(g, k, mul, e):
    out = e
    for _ in range(k):
        out = mul(out, g)
    return out


def order(g, mul, e):
    k, x = 1, g
    while x != e:
        x, k = mul(x, g), k + 1
    return k


def hom(gens, images, G, H):
    """The homomorphism G -> H sending gens[i] to images[i], as a dict, or None if there is none.

    gens must generate the finite group G. The map is built along products g * x with x a
    generator; if two routes to one element disagree there is no homomorphism. If no two
    disagree then f(g x) = f(g) f(x) for every g and every generator x, and so f is a
    homomorphism, by induction on the length of the second factor as a word in the generators.
    """
    _, mulG, eG = G
    _, mulH, eH = H
    f, todo = {eG: eH}, [eG]
    while todo:
        g = todo.pop()
        for x, y in zip(gens, images):
            gx, fy = mulG(g, x), mulH(f[g], y)
            if gx in f:
                if f[gx] != fy:
                    return None
            else:
                f[gx] = fy
                todo.append(gx)
    assert len(f) == len(G[0]), "the given elements do not generate the source"
    return f


def all_homs(gens, G, H):
    out = []
    for images in product(sorted(H[0]), repeat=len(gens)):
        f = hom(gens, images, G, H)
        if f is not None:
            out.append(f)
    return out


def kernel(f, eH):
    return {g for g, h in f.items() if h == eH}


def is_group(G):
    elts, mul, e = G
    elts = list(elts)
    assert all(mul(e, g) == g == mul(g, e) for g in elts)
    assert all(any(mul(g, h) == e for h in elts) for g in elts)
    assert all(mul(mul(a, b), c) == mul(a, mul(b, c)) for a in elts for b in elts for c in elts)
    return True


def cyclic(n):
    return set(range(n)), (lambda a, b: (a + b) % n), 0


def dihedral(n):
    """D_n as permutations of the corners 1..n of a regular n-gon: r the rotation, s a reflection."""
    r = perm(n, tuple(range(1, n + 1)))
    s = tuple((-i) % n for i in range(n))
    G = pgroup(n, r, s)
    assert len(G[0]) == 2 * n
    assert power(r, n, pmul, G[2]) == G[2] and pmul(s, s) == G[2]
    assert pmul(pmul(s, r), pmul(s, r)) == G[2]
    return G, r, s


def direct(G, H):
    return (set(product(G[0], H[0])),
            (lambda a, b: (G[1](a[0], b[0]), H[1](a[1], b[1]))),
            (G[2], H[2]))


def sign(p):
    return -1 if sum(1 for i in range(len(p)) for j in range(i) if p[j] > p[i]) % 2 else 1


C2pm = ({1, -1}, (lambda a, b: a * b), 1)

# --- matrices over F_3, and Q_8 inside SL_2(F_3) ----------------------------------------


def mmul(A, B, p=3):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) % p for j in range(2)) for i in range(2))


I2 = ((1, 0), (0, 1))
NEG = ((2, 0), (0, 2))
MA = ((0, 2), (1, 0))   # the matrix with rows (0, -1), (1, 0)
MB = ((1, 1), (1, 2))   # the matrix with rows (1, 1), (1, -1)
Q8 = (closure([MA, MB], mmul, I2), mmul, I2)
assert len(Q8[0]) == 8


def minv(A, G=Q8):
    return next(B for B in G[0] if G[1](A, B) == G[2])


S3 = pgroup(3, perm(3, (1, 2)), perm(3, (1, 2, 3)))
S4 = pgroup(4, perm(4, (1, 2)), perm(4, (1, 2, 3, 4)))
A4 = pgroup(4, perm(4, (1, 2), (3, 4)), perm(4, (1, 2, 3)))
assert (len(S3[0]), len(S4[0]), len(A4[0])) == (6, 24, 12)
V4 = direct(cyclic(2), cyclic(2))

# presentations used throughout, checked by coset enumeration
F, x, y = free_group("x,y")
for n in range(3, 9):
    assert FpGroup(F, [x**n, y**2, y * x * y * x]).order() == 2 * n          # D_n
    assert FpGroup(F, [x**2, y**2, (x * y)**n]).order() == 2 * n             # D_n again
assert FpGroup(F, [x**4, x**2 * y**-2, y * x * y**-1 * x]).order() == 8      # Q_8
assert FpGroup(F, [x**2, y**3, (x * y)**2]).order() == 6                      # S_3
assert FpGroup(F, [x**2, y**3, (x * y)**3]).order() == 12                     # A_4
assert FpGroup(F, [x**2, y**2, x * y * x**-1 * y**-1]).order() == 4           # V_4

# ======================================================================================
# Three problems first
# ======================================================================================
# Problem 1: D_6 onto S_3
D6, r, s = dihedral(6)
rho, sigma = perm(3, (1, 2, 3)), perm(3, (1, 2))
assert power(rho, 6, pmul, S3[2]) == S3[2] and pmul(sigma, sigma) == S3[2]
assert pmul(sigma, rho) == perm(3, (2, 3))
assert power(pmul(sigma, rho), 2, pmul, S3[2]) == S3[2]
f = hom([r, s], [rho, sigma], D6, S3)
assert f is not None and set(f.values()) == S3[0]
assert kernel(f, S3[2]) == {D6[2], power(r, 3, pmul, D6[2])}
assert power(r, 3, pmul, D6[2]) != D6[2]

# Problem 2: a non-abelian group of order 21
mu = lambda t, m: tuple((t * v) % m for v in range(m))       # multiplication by t on Z/m
idm = lambda m: tuple(range(m))
assert power(mu(2, 7), 3, pmul, idm(7)) == idm(7)
assert power(mu(3, 7), 3, pmul, idm(7)) == mu(6, 7) != idm(7)
assert (2**3) % 7 == 1 and (3**3) % 7 == 6


def semidirect(m, n, t):
    """Z/m x| C_n with the generator b of C_n acting as multiplication by t; needs t^n = 1 mod m."""
    assert pow(t, n, m) == 1 % m
    elts = set(product(range(m), range(n)))
    mul = lambda a, b: ((a[0] + pow(t, a[1], m) * b[0]) % m, (a[1] + b[1]) % n)
    return elts, mul, (0, 0)


G21 = semidirect(7, 3, 2)
assert len(G21[0]) == 21 and is_group(G21)
assert G21[1]((0, 1), (1, 0)) == (2, 1) and G21[1]((1, 0), (0, 1)) == (1, 1)

# Problem 3: a group of order 8 with a of order 4, b outside <a>, b^2 = a^2, b a b^-1 = a^-1 is Q_8
D4, r4, s4 = dihedral(4)
C8, C4xC2, C2cubed = cyclic(8), direct(cyclic(4), cyclic(2)), direct(cyclic(2), V4)


def inverse(g, G):
    return next(h for h in G[0] if G[1](g, h) == G[2])


def quaternion_pairs(G):
    elts, mul, e = G
    out = []
    for a in elts:
        if order(a, mul, e) != 4:
            continue
        cyc = {power(a, k, mul, e) for k in range(4)}
        for b in elts - cyc:
            if mul(b, b) == mul(a, a) and mul(mul(b, a), inverse(b, G)) == inverse(a, G):
                out.append((a, b))
    return out


assert len(quaternion_pairs(Q8)) == 24
for other in (C8, C4xC2, C2cubed, D4):
    assert len(other[0]) == 8 and quaternion_pairs(other) == []
for a, b in quaternion_pairs(Q8):                # the homomorphism of the solution, each time
    f = hom([MA, MB], [a, b], Q8, Q8)
    assert f is not None and len(set(f.values())) == 8
done("three-problems-first (the three opening problems)")

# ======================================================================================
# Worked instances
# ======================================================================================
# tech.define-on-generators-and-check-relations.eg-homs-out-of-a-cyclic-group
C4, C6 = cyclic(4), cyclic(6)
fourth_roots = [g for g in S4[0] if power(g, 4, pmul, S4[2]) == S4[2]]
assert len(fourth_roots) == 16 == 1 + 6 + 3 + 6
assert len(all_homs([1], C4, S4)) == 16
assert sorted(h[1] for h in all_homs([1], C4, S4)) == sorted(fourth_roots)
assert len(all_homs([1], C4, S3)) == 4 and len(all_homs([1], C6, S3)) == 6
a_, b_ = (1, 0), (0, 1)
commuting = [(h, k) for h in S3[0] for k in S3[0]
             if pmul(h, h) == S3[2] and pmul(k, k) == S3[2] and pmul(h, k) == pmul(k, h)]
assert len(commuting) == 10 == len(all_homs([a_, b_], V4, S3))
done("tech.define-on-generators-and-check-relations.eg-homs-out-of-a-cyclic-group")

# tech.define-on-generators-and-check-relations.eg-dihedral-onto-a-smaller-dihedral
for n, m in ((6, 3), (8, 4), (12, 4), (12, 6), (9, 3), (10, 5)):
    Dn, rn, sn = dihedral(n)
    Dm, rm, sm = dihedral(m)
    f = hom([rn, sn], [rm, sm], Dn, Dm)
    assert f is not None and set(f.values()) == Dm[0]
    assert kernel(f, Dm[2]) == {power(rn, m * k, pmul, Dn[2]) for k in range(n // m)}
    assert len(kernel(f, Dm[2])) == n // m
for n, m in ((6, 4), (8, 3), (10, 4), (7, 3)):
    Dn, rn, sn = dihedral(n)
    Dm, rm, sm = dihedral(m)
    assert power(rm, n, pmul, Dm[2]) != Dm[2]
    assert hom([rn, sn], [rm, sm], Dn, Dm) is None
done("tech.define-on-generators-and-check-relations.eg-dihedral-onto-a-smaller-dihedral (instances)")

# tech.define-on-generators-and-check-relations.eg-the-action-behind-a-semidirect-product
for m in range(2, 31):
    for t in range(1, m):
        if gcd(t, m) != 1:
            continue
        for n in range(1, 9):
            extends = hom([1], [mu(t, m)], cyclic(n), (closure([mu(t, m)], pmul, idm(m)), pmul, idm(m)))
            assert (extends is not None) == (pow(t, n, m) == 1)
assert pow(2, 3, 7) == 1 and pow(2, 4, 5) == 1 and pow(3, 3, 7) == 6
assert all(pow(n - 1, 2, n) == 1 for n in range(3, 40))
G20 = semidirect(5, 4, 2)
assert len(G20[0]) == 20 and is_group(G20) and G20[1]((0, 1), (1, 0)) != G20[1]((1, 0), (0, 1))
done("tech.define-on-generators-and-check-relations.eg-the-action-behind-a-semidirect-product (instances)")

# tech.define-on-generators-and-check-relations.eg-automorphisms-of-q8
elts, mul, e = Q8
fours = [g for g in elts if order(g, mul, e) == 4]
assert len(fours) == 6 and all(mul(g, g) == NEG for g in fours)
assert [g for g in elts if order(g, mul, e) == 2] == [NEG]
pairs = [(u, v) for u in fours for v in fours if v not in (u, minv(u))]
assert len(pairs) == 6 * 4 == 24
for u, v in pairs:
    assert power(u, 4, mul, e) == e and mul(u, u) == mul(v, v) and mul(mul(v, u), minv(v)) == minv(u)
    f = hom([MA, MB], [u, v], Q8, Q8)
    assert f is not None and len(set(f.values())) == 8
autos = [f for f in all_homs([MA, MB], Q8, Q8) if len(set(f.values())) == 8]
assert len(autos) == 24
assert {(f[MA], f[MB]) for f in autos} == set(pairs)
for u in fours:                                   # the centraliser of an element of order 4
    assert {g for g in elts if mul(g, u) == mul(u, g)} == {e, u, NEG, minv(u)}
done("tech.define-on-generators-and-check-relations.eg-automorphisms-of-q8")

# tech.define-on-generators-and-check-relations.eg-two-presentations-of-dn
Fr, r_, s_ = free_group("r,s")
Fu, u_, v_ = free_group("u,v")
for n in range(3, 9):
    G = FpGroup(Fr, [r_**n, s_**2, s_ * r_ * s_ * r_])
    H = FpGroup(Fu, [u_**2, v_**2, (u_ * v_)**n])
    N = 2 * n
    assert G.order() == N == H.order()
    trivial_in = lambda K, w: K.index([w]) == N            # w = e in K iff <w> has index |K|
    # phi: r -> uv, s -> v respects r^n, s^2, srsr
    assert trivial_in(H, (u_ * v_)**n) and trivial_in(H, v_**2)
    assert trivial_in(H, v_ * (u_ * v_) * v_ * (u_ * v_))
    # psi: u -> rs, v -> s respects u^2, v^2, (uv)^n
    assert trivial_in(G, (r_ * s_)**2) and trivial_in(G, s_**2) and trivial_in(G, ((r_ * s_) * s_)**n)
    # the composites fix the generators
    assert trivial_in(G, (r_ * s_) * s_ * r_**-1) and trivial_in(H, (u_ * v_) * v_ * u_**-1)
    # and in the concrete D_n, with u = rs and v = s
    Dn, rn, sn = dihedral(n)
    un, vn = pmul(rn, sn), sn
    assert pmul(un, un) == Dn[2] and pmul(un, vn) == rn and order(pmul(un, vn), pmul, Dn[2]) == n
done("tech.define-on-generators-and-check-relations.eg-two-presentations-of-dn (n = 3, ..., 8)")

# tech.define-on-generators-and-check-relations.eg-sign-from-a-presentation
for n in (3, 4, 5):
    names = ",".join(f"s{i}" for i in range(1, n))
    Fn, *gs = free_group(names)
    rels = [g**2 for g in gs]
    rels += [(gs[i] * gs[i + 1])**3 for i in range(n - 2)]
    rels += [(gs[i] * gs[j])**2 for i in range(n - 1) for j in range(i + 2, n - 1)]
    assert FpGroup(Fn, rels).order() == factorial(n)
    assert all(len(w) % 2 == 0 for w in rels)                 # every relator has even length
    adj = [perm(n, (i, i + 1)) for i in range(1, n)]
    Sn = pgroup(n, *adj)
    assert len(Sn[0]) == factorial(n)
    f = hom(adj, [-1] * (n - 1), Sn, C2pm)
    assert f is not None and all(f[g] == sign(g) for g in Sn[0])
    for i in range(1, n + 1):
        for j in range(i + 1, n + 1):
            assert f[perm(n, (i, j))] == -1
done("tech.define-on-generators-and-check-relations.eg-sign-from-a-presentation (n = 3, 4, 5)")

# ======================================================================================
# Where it fails
# ======================================================================================
# tech.define-on-generators-and-check-relations.false-the-relations-i-know-are-enough
a, b = perm(3, (1, 2)), perm(3, (1, 2, 3))
C3 = cyclic(3)
assert order(a, pmul, S3[2]) == 2 and order(b, pmul, S3[2]) == 3
assert pmul(a, b) == perm(3, (2, 3)) and order(pmul(a, b), pmul, S3[2]) == 2
assert hom([a, b], [0, 1], S3, C3) is None
assert (2 * (0 + 1)) % 3 == 2 != 0                 # the value of (ab)^2 at the images
assert len(all_homs([a, b], S3, C3)) == 1          # only the trivial homomorphism
a4, b4 = perm(4, (1, 2), (3, 4)), perm(4, (1, 2, 3))
assert pmul(a4, a4) == A4[2] and power(b4, 3, pmul, A4[2]) == A4[2]
assert order(pmul(a4, b4), pmul, A4[2]) == 3       # so (ab)^2 = e fails in A_4
assert closure([a4, b4], pmul, A4[2]) == A4[0]
x1, x2 = perm(3, (1, 2)), perm(3, (1, 3))          # V_4 -> S_3: the forgotten relation ab = ba
assert pmul(x1, x2) != pmul(x2, x1)
assert hom([a_, b_], [x1, x2], V4, S3) is None
done("tech.define-on-generators-and-check-relations.false-the-relations-i-know-are-enough")

# tech.define-on-generators-and-check-relations.false-relations-hold-so-the-copy-is-faithful
C2 = cyclic(2)
f = hom([a_, b_], [1, 1], V4, C2)
assert f is not None and order(a_, V4[1], V4[2]) == 2 == order(b_, V4[1], V4[2]) == order(1, C2[1], 0)
assert kernel(f, 0) == {(0, 0), (1, 1)} and set(f.values()) == {0, 1}
assert sorted(len(Gp[0]) for Gp in (V4, C2)) == [2, 4]
done("tech.define-on-generators-and-check-relations.false-relations-hold-so-the-copy-is-faithful")

# tech.define-on-generators-and-check-relations.false-relations-up-to-the-centre
assert hom([1], [1], C2, C4) is None and (1 + 1) % 4 == 2 != 0
i_, j_ = MA, MB
k_ = mmul(i_, j_)
assert mmul(i_, i_) == NEG == mmul(j_, j_) == mmul(k_, k_) and NEG != I2
assert all(mmul(NEG, g) == mmul(g, NEG) for g in Q8[0])
assert hom([a_, b_], [i_, j_], V4, Q8) is None
homs_v4_q8 = all_homs([a_, b_], V4, Q8)
assert len(homs_v4_q8) == 4 and all(set(f.values()) <= {I2, NEG} for f in homs_v4_q8)
assert {g for g in Q8[0] if mmul(g, g) == I2} == {I2, NEG}
# modulo the centre the same choice is a homomorphism, and an isomorphism V_4 -> Q_8/{1,-1}
coset = lambda g: frozenset({g, mmul(NEG, g)})
Qbar = ({coset(g) for g in Q8[0]}, (lambda A, B: coset(mmul(min(A), min(B)))), coset(I2))
f = hom([a_, b_], [coset(i_), coset(j_)], V4, Qbar)
assert f is not None and len(set(f.values())) == 4 == len(Qbar[0])
done("tech.define-on-generators-and-check-relations.false-relations-up-to-the-centre")

# ======================================================================================
# Near techniques (the comparisons in that section; not units)
# ======================================================================================
D4, r4, s4 = dihedral(4)
assert len(all_homs([r4, s4], D4, C2)) == 4                      # D_4 -> C_2: all four candidates work
refl = lambda c: tuple(c - t for t in range(-40, 41))            # x -> c - x on a window of Z
# s: x -> -x and t: x -> 1 - x; st is x -> x - 1, so (st)^k is x -> x - k
neg = lambda v: -v
one_minus = lambda v: 1 - v
assert all(neg(neg(v)) == v and one_minus(one_minus(v)) == v for v in range(-50, 51))
assert all(neg(one_minus(v)) == v - 1 for v in range(-50, 51))
done("near-techniques (the comparisons)")

# ======================================================================================
# Choose the technique
# ======================================================================================
# x.tech.define-on-generators-and-check-relations.01
D5, r5, s5 = dihedral(5)
assert len(all_homs([r5, s5], D5, C2pm)) == 2
assert len(all_homs([r, s], D6, C2pm)) == 4
assert sorted((f[r5], f[s5]) for f in all_homs([r5, s5], D5, C2pm)) == [(1, -1), (1, 1)]
done("x.tech.define-on-generators-and-check-relations.01")

# x.tech.define-on-generators-and-check-relations.02 (instances: S_n is generated by two elements)
for n in range(2, 8):
    assert len(pgroup(n, perm(n, (1, 2)), perm(n, tuple(range(1, n + 1))))[0]) == factorial(n)
done("x.tech.define-on-generators-and-check-relations.02 (instances n = 2, ..., 7)")

# x.tech.define-on-generators-and-check-relations.03
good = [t for t in range(1, 13) if pow(t, 4, 13) == 1]
assert good == [1, 5, 8, 12]
for t in range(1, 13):
    ok = hom([1], [mu(t, 13)], C4, (closure([mu(t, 13)], pmul, idm(13)), pmul, idm(13))) is not None
    assert ok == (t in good)
assert pow(5, 2, 13) == 12 and (5 * 8) % 13 == 1 and pow(12, 2, 13) == 1
assert [order(mu(t, 13), pmul, idm(13)) for t in good] == [1, 4, 4, 2]
done("x.tech.define-on-generators-and-check-relations.03")

# x.tech.define-on-generators-and-check-relations.04
gens4 = [perm(4, (1, 2)), perm(4, (1, 2, 3, 4))]
homs = all_homs(gens4, S4, C4)
assert len(homs) == 2 and all(set(f.values()) <= {0, 2} for f in homs)
transpositions = [g for g in S4[0] if sorted(g) == list(range(4)) and sum(g[i] != i for i in range(4)) == 2]
assert len(transpositions) == 6 and closure(transpositions, pmul, S4[2]) == S4[0]
for t1 in transpositions:                        # any two transpositions are conjugate
    for t2 in transpositions:
        assert any(pmul(pmul(g, t1), pinv(g)) == t2 for g in S4[0])
done("x.tech.define-on-generators-and-check-relations.04")

# x.tech.define-on-generators-and-check-relations.05
assert pmul(a4, b4) == perm(4, (2, 4, 3)) and order(pmul(a4, b4), pmul, A4[2]) == 3
assert ((-1) * 1) ** 3 == -1
homs = all_homs([a4, b4], A4, C2pm)
assert len(homs) == 1 and set(homs[0].values()) == {1}
assert hom([a4, b4], [-1, 1], A4, C2pm) is None
done("x.tech.define-on-generators-and-check-relations.05")

# x.tech.define-on-generators-and-check-relations.07 (the two groups of order 6 as instances)
for G6, gens6 in ((S3, None), (cyclic(6), None)):
    elts, mul, e = G6
    found = [(p, q) for p in elts for q in elts
             if order(p, mul, e) == 3 and order(q, mul, e) == 2 and mul(mul(q, p), q) == inverse(p, G6)]
    if G6 is S3:
        assert len(found) == 6
        for p, q in found:
            f = hom([perm(3, (1, 2, 3)), perm(3, (1, 2))], [p, q], S3, S3)
            assert f is not None and len(set(f.values())) == 6
    else:
        assert found == []
done("x.tech.define-on-generators-and-check-relations.07 (instances)")

# x.tech.define-on-generators-and-check-relations.08
autS3 = [f for f in all_homs([a, b], S3, S3) if len(set(f.values())) == 6]
assert len(autS3) == 6
inner = {tuple(sorted((g, pmul(pmul(c, g), pinv(c))) for g in S3[0])) for c in S3[0]}
assert len(inner) == 6
assert {tuple(sorted(f.items())) for f in autS3} == inner
assert [g for g in S3[0] if all(pmul(g, h) == pmul(h, g) for h in S3[0])] == [S3[2]]
assert len([g for g in S3[0] if order(g, pmul, S3[2]) == 2]) == 3
assert len([g for g in S3[0] if order(g, pmul, S3[2]) == 3]) == 2
done("x.tech.define-on-generators-and-check-relations.08")

# x.tech.define-on-generators-and-check-relations.09
det = lambda M: (M[0][0] * M[1][1] - M[0][1] * M[1][0]) % 3
assert det(MA) == 1 == det(MB)
assert mmul(MA, MA) == NEG == mmul(MB, MB) and mmul(NEG, NEG) == I2
assert mmul(MB, MA) == ((1, 2), (2, 2)) == mmul(mmul(NEG, MA), MB)      # BA = A^-1 B, with A^-1 = -A
assert mmul(MA, mmul(NEG, MA)) == I2
assert mmul(mmul(mmul(MB, MA), minv(MB)), MA) == I2                     # the relator b a b^-1 a
SL2F3 = [M for M in product(product(range(3), repeat=2), repeat=2) if det(M) == 1]
assert len(SL2F3) == 24 and Q8[0] <= set(SL2F3)
assert len(Q8[0]) == 8 and NEG in Q8[0]
normal = []
for size_gens in product(sorted(Q8[0]), repeat=2):                      # every subgroup of Q_8 needs at most 2 generators
    Hs = frozenset(closure(list(size_gens), mmul, I2))
    if all(frozenset(mmul(mmul(g, h), minv(g)) for h in Hs) == Hs for g in Q8[0]):
        normal.append(Hs)
assert all(NEG in Hs for Hs in set(normal) if len(Hs) > 1)              # each non-trivial normal subgroup contains -I
done("x.tech.define-on-generators-and-check-relations.09")

# x.tech.define-on-generators-and-check-relations.10 (the model; the argument for all n is in the text)
# an affine map t -> alpha t + beta is the pair (alpha, beta)
amul = lambda p, q: (p[0] * q[0], p[0] * q[1] + p[1])                   # p after q
X, Y = (Fraction(2), Fraction(0)), (Fraction(1), Fraction(1))
Xinv = (Fraction(1, 2), Fraction(0))
assert amul(X, Xinv) == (1, 0) == amul(Xinv, X)
assert amul(amul(X, Y), Xinv) == amul(Y, Y) == (1, 2)
assert amul(X, Y) == (2, 2) and amul(Y, X) == (2, 1)
P = (Fraction(1), Fraction(0))
for n in range(1, 200):
    P = amul(P, Y)
    assert P == (1, n) and P != (1, 0)
done("x.tech.define-on-generators-and-check-relations.10 (the model, and y^n for n < 200)")

# x.tech.define-on-generators-and-check-relations.11
qa, qb = MA, MB
qc = mmul(qa, qb)
e = I2
assert order(qb, mmul, e) == 4 == order(qc, mmul, e)                    # line A
assert mmul(qc, qc) == mmul(qb, qb)                                     # line B
assert mmul(mmul(qa, qb), qa) == qb                                     # aba = b
assert mmul(mmul(qc, qb), minv(qc)) == minv(qb)                         # line C
phi = hom([qa, qb], [qb, qc], Q8, Q8)                                   # line D
assert phi is not None and len(set(phi.values())) == 8                  # line E
assert mmul(qb, qc) == qa                                               # b . ab = a
assert phi[phi[phi[qa]]] == qa and phi[phi[phi[qb]]] == qb              # line F
assert all(phi[phi[phi[g]]] == g for g in Q8[0]) and phi[qa] != qa
assert phi[phi[qa]] == qc and phi[phi[qb]] == qa
# the distractor: images of order 4 are not enough (a -> b, b -> b^-1 does not extend)
assert order(minv(qb), mmul, e) == 4 and hom([qa, qb], [qb, minv(qb)], Q8, Q8) is None
Fq, fa, fb = free_group("a,b")
Qfp = FpGroup(Fq, [fa**4, fa**2 * fb**-2, fb * fa * fb**-1 * fa])
tq = lambda w: Qfp.index([w]) == 8
fc = fa * fb
assert tq(fb**4) and tq(fb**2 * fc**-2) and tq(fc * fb * fc**-1 * fb)
assert tq(fa * fb * fa * fb**-1) and tq(fb * fa * fb * fa**-1)
done("x.tech.define-on-generators-and-check-relations.11")

# x.tech.define-on-generators-and-check-relations.12
s1, s2, s3 = perm(4, (1, 2)), perm(4, (2, 3)), perm(4, (3, 4))
t1, t2, t3 = perm(3, (1, 2)), perm(3, (2, 3)), perm(3, (1, 2))
E3 = S3[2]
assert pmul(t1, t1) == E3 == pmul(t2, t2)
assert order(pmul(t1, t2), pmul, E3) == 3 == order(pmul(t2, t3), pmul, E3)
assert power(pmul(t1, t3), 2, pmul, E3) == E3
f = hom([s1, s2, s3], [t1, t2, t3], S4, S3)
assert f is not None and set(f.values()) == S3[0]
klein = {S4[2], perm(4, (1, 2), (3, 4)), perm(4, (1, 3), (2, 4)), perm(4, (1, 4), (2, 3))}
assert kernel(f, E3) == klein and pmul(s1, s3) == perm(4, (1, 2), (3, 4))
S5 = pgroup(5, perm(5, (1, 2)), perm(5, (1, 2, 3, 4, 5)))
assert len(S5[0]) == 120
homs = all_homs([perm(5, (1, 2)), perm(5, (1, 2, 3, 4, 5))], S5, S3)
assert len(homs) == 4 and all(len(set(f.values())) <= 2 for f in homs)
assert sorted(len(kernel(f, E3)) for f in homs) == [60, 60, 60, 120]
done("x.tech.define-on-generators-and-check-relations.12")

# x.tech.define-on-generators-and-check-relations.13
q_elts = sorted(Q8[0])
left = lambda g: tuple(q_elts.index(mmul(g, h)) for h in q_elts)        # g acting on Q_8 by left multiplication
LA, LB = left(MA), left(MB)
E8 = tuple(range(8))
assert power(LA, 4, pmul, E8) == E8 and pmul(LA, LA) == pmul(LB, LB)
assert pmul(pmul(LB, LA), pinv(LB)) == pinv(LA)
assert len(closure([LA, LB], pmul, E8)) == 8 and len({left(g) for g in q_elts}) == 8
# no pair in S_7 satisfies the relations of Q_8 with a^2 not the identity
from itertools import permutations
E7 = tuple(range(7))
S7 = list(permutations(range(7)))
squares = {}
for g in S7:
    squares.setdefault(pmul(g, g), []).append(g)
count = 0
for g in S7:
    g2 = pmul(g, g)
    if g2 == E7 or pmul(g2, g2) != E7:
        continue                                  # g must have order exactly 4
    gi = pinv(g)
    for h in squares[g2]:                         # h^2 = g^2
        if pmul(h, g) == pmul(gi, h):             # h g h^-1 = g^-1
            count += 1
assert count == 0
# the subgroups of Q_8, and the sizes of the orbits they allow
subgroups = {frozenset(closure(list(gs), mmul, I2)) for gs in product(q_elts, repeat=2)}
assert sorted(len(Hs) for Hs in subgroups) == [1, 2, 4, 4, 4, 8]
assert all(NEG in Hs for Hs in subgroups if len(Hs) > 1)
done("x.tech.define-on-generators-and-check-relations.13")

# x.tech.define-on-generators-and-check-relations.14 (instances: pairs of involutions in S_6)
S6inv = [g for g in permutations(range(6)) if g != tuple(range(6)) and pmul(g, g) == tuple(range(6))]
E6 = tuple(range(6))
for p in S6inv[::3]:
    for q in S6inv[::5]:
        if p == q:
            continue
        n = order(pmul(p, q), pmul, E6)
        Gpq = closure([p, q], pmul, E6)
        assert len(Gpq) == 2 * n and n >= 2
        if n >= 3:
            Dn, rn, sn = dihedral(n)
            # sigma -> p, tau -> q with sigma = s, tau = s r^-1... take sigma = rs, tau = s: sigma tau = r
            f = hom([pmul(rn, sn), sn], [p, q], Dn, (Gpq, pmul, E6))
            assert f is not None and len(set(f.values())) == 2 * n
        else:
            assert pmul(p, q) == pmul(q, p) and len(Gpq) == 4
done("x.tech.define-on-generators-and-check-relations.14 (instances in S_6)")

# x.tech.define-on-generators-and-check-relations.15 (instances n = 3, ..., 8)
phi_euler = lambda n: sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)
endo_counts = {}
for n in range(3, 9):
    Dn, rn, sn = dihedral(n)
    E = Dn[2]
    rot = lambda i: power(rn, i % n, pmul, E)
    endos = all_homs([rn, sn], Dn, Dn)
    endo_counts[n] = len(endos)
    table = {(f[rn], f[sn]) for f in endos}
    for i in range(n):
        for j in range(n):
            assert (rot(i), pmul(rot(j), sn)) in table            # r -> r^i, s -> r^j s always extends
    autos = [f for f in endos if len(set(f.values())) == 2 * n]
    assert len(autos) == n * phi_euler(n)
    assert {(f[rn], f[sn]) for f in autos} == {(rot(i), pmul(rot(j), sn))
                                               for i in range(n) if gcd(i, n) == 1 for j in range(n)}
    # f_{i,j} sends the reflection r^x s to r^(i x + j) s, and composes like x -> i x + j
    def f_ij(i, j):
        return hom([rn, sn], [rot(i), pmul(rot(j), sn)], Dn, Dn)
    for i in range(n):
        for j in range(n):
            fij = f_ij(i, j)
            for xx in range(n):
                assert fij[pmul(rot(xx), sn)] == pmul(rot(i * xx + j), sn)
                assert fij[rot(xx)] == rot(i * xx)
    for (i, j), (k, l) in product(product(range(n), repeat=2), repeat=2):
        if (i + j + k + l) % 3:                                   # a third of the cases is plenty
            continue
        fij, fkl, comp = f_ij(i, j), f_ij(k, l), f_ij(i * k, i * l + j)
        assert all(fij[fkl[g]] == comp[g] for g in Dn[0])
assert endo_counts[3] == 10 and endo_counts[4] == 36 and endo_counts[5] == 26 and endo_counts[6] == 64, endo_counts
done("x.tech.define-on-generators-and-check-relations.15 (instances n = 3, ..., 8)")

print("all checks passed")
