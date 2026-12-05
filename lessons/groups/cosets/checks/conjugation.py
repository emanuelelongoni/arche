"""Checks of the concrete claims in 07-conjugation.md.

Run from anywhere: python3 checks/conjugation.py
Plain Python. Permutations are tuples p with p[i] the image of i, on points numbered
from 0 here and from 1 in the lesson; they compose right to left, as in the lesson:
mul(p, q) applies q first. Quaternions are 4-tuples (a, b, c, d) = a + bi + cj + dk.
Matrices are 2 x 2 tuples of rows, with exact rational entries. An affine map
q -> alpha q + beta of the rationals is the pair (alpha, beta); compose(f, g) applies g
first. Every product written in the lesson is recomputed here.
"""
from fractions import Fraction as Fr
from itertools import product
from math import gcd


def done(unit):
    print("ok", unit)


# --- permutations ----------------------------------------------------------------
def mul(*ps):
    """The product p1 p2 ... pk, applying pk first."""
    out = ps[-1]
    for p in reversed(ps[:-1]):
        out = tuple(p[i] for i in out)
    return out


def inv(p):
    q = [0] * len(p)
    for i, x in enumerate(p):
        q[x] = i
    return tuple(q)


def P(text, n):
    """Parse a product of cycles written 1-based, e.g. '(1 2)(3 4)', into a permutation
    of n points, multiplying the cycles right to left."""
    result = tuple(range(n))
    text = text.strip()
    if text in ("", "e"):
        return result
    for chunk in reversed(text.replace(")", ")|").split("|")):
        chunk = chunk.strip()
        if not chunk:
            continue
        pts = [int(x) - 1 for x in chunk.strip("()").split()]
        c = list(range(n))
        for i, x in enumerate(pts):
            c[x] = pts[(i + 1) % len(pts)]
        result = mul(tuple(c), result)
    return result


def conj(g, x):
    """g x g^{-1}."""
    return mul(g, x, inv(g))


def closure(gens, op, e):
    S = {e}
    frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = op(g, x)
                if y not in S:
                    S.add(y)
                    new.append(y)
        frontier = new
    return frozenset(S)


def perm_group(gens_text, n):
    return closure([P(t, n) for t in gens_text], mul, tuple(range(n)))


def parity(p):
    seen, sign = set(), 1
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            length += 1
        if length % 2 == 0:
            sign = -sign
    return sign


def order(x, op, e):
    k, y = 1, x
    while y != e:
        y, k = op(x, y), k + 1
    return k


def classes(G, op, invf):
    """Conjugacy classes of a finite group, as a set of frozensets."""
    return {frozenset(op(op(g, x), invf(g)) for g in G) for x in G}


def subgroups(G, op, e):
    subs = {closure([g], op, e) for g in G}
    changed = True
    while changed:
        changed = False
        current = list(subs)
        for A in current:
            for B in current:
                C = closure(list(A | B), op, e)
                if C not in subs:
                    subs.add(C)
                    changed = True
    return subs


def conj_set(g, S):
    return frozenset(conj(g, s) for s in S)


S3 = perm_group(["(1 2)", "(1 2 3)"], 3)
S4 = perm_group(["(1 2)", "(1 2 3 4)"], 4)
A4 = frozenset(p for p in S4 if parity(p) == 1)
e3, e4 = P("e", 3), P("e", 4)
assert len(S3) == 6 and len(S4) == 24 and len(A4) == 12


def dihedral(n):
    """D_n on the corners 1..n of a regular n-gon, numbered anticlockwise:
    r = (1 2 ... n), s = the reflection fixing corner 1, i -> 2 - i mod n."""
    r = tuple((i + 1) % n for i in range(n))
    s = tuple((-i) % n for i in range(n))
    e = tuple(range(n))
    els = {}
    for k in range(n):
        rk = e
        for _ in range(k):
            rk = mul(r, rk)
        els[("r", k)] = rk
        els[("rs", k)] = mul(rk, s)
    assert len(set(els.values())) == 2 * n
    return r, s, e, els


# --- pair -------------------------------------------------------------------------
r, s = P("(1 2 3 4)", 4), P("(2 4)", 4)
r2 = mul(r, r)
assert conj(r, s) == P("(1 3)", 4)
assert conj(r2, s) == s
assert mul(r2, s) == P("(1 3)", 4)
assert {conj(g, s) for g in closure([r, s], mul, e4)} == {s, P("(1 3)", 4)}
c, sigma = P("(1 2 3)", 4), P("(1 2 4)", 4)
assert conj(sigma, c) == P("(2 4 3)", 4)
for i in range(4):  # sigma c sigma^{-1} sends sigma(i) to sigma(c(i))
    assert conj(sigma, c)[sigma[i]] == sigma[c[i]]
# the same relabelling rule for every conjugate of every element of S4
for g in S4:
    for x in S4:
        for i in range(4):
            assert conj(g, x)[g[i]] == g[x[i]]
done("grp.cosets.pair-square-reflection-and-relabelled-cycle")

# --- grp.cosets.conjugate-subset (the union and the family differ) ---------------
H12 = frozenset({e3, P("(1 2)", 3)})
union = frozenset(conj(t, h) for t in S3 for h in H12)
family = {conj_set(t, H12) for t in S3}
assert union == frozenset({e3, P("(1 2)", 3), P("(1 3)", 3), P("(2 3)", 3)})
assert len(union) == 4 and len(family) == 3 and all(len(F) == 2 for F in family)
done("grp.cosets.conjugate-subset")

# --- grp.cosets.false-conjugate-twice-by-gh --------------------------------------
g, h, x = P("(1 2)", 3), P("(1 3)", 3), P("(1 2)", 3)
assert mul(h, g) == P("(1 2 3)", 3) and mul(g, h) == P("(1 3 2)", 3)
assert conj(g, x) == x
assert conj(h, conj(g, x)) == P("(2 3)", 3) == conj(mul(h, g), x)
assert conj(mul(g, h), x) == P("(1 3)", 3)
done("grp.cosets.false-conjugate-twice-by-gh")


# --- quaternions ------------------------------------------------------------------
def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


def qinv(p):  # unit quaternions with integer entries
    return (p[0], -p[1], -p[2], -p[3])


one, qi, qj, qk = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
neg = lambda p: tuple(-a for a in p)
Q8 = closure([qi, qj], qmul, one)
assert len(Q8) == 8
assert qmul(qi, qj) == qk and qmul(qj, qk) == qi and qmul(qk, qi) == qj and qmul(qi, qi) == neg(one)

# --- grp.cosets.eg-classes-of-small-groups ---------------------------------------
cS3 = classes(S3, mul, inv)
assert sorted(len(C) for C in cS3) == [1, 2, 3]
assert frozenset({P("(1 2 3)", 3), P("(1 3 2)", 3)}) in cS3
assert frozenset({P("(1 2)", 3), P("(1 3)", 3), P("(2 3)", 3)}) in cS3
D4 = closure([r, s], mul, e4)
D = {"e": e4, "r": r, "r2": r2, "r3": mul(r, r2), "s": s, "rs": mul(r, s), "r2s": mul(r2, s), "r3s": mul(r, r2, s)}
cD4 = classes(D4, mul, inv)
assert cD4 == {frozenset({D["e"]}), frozenset({D["r2"]}), frozenset({D["r"], D["r3"]}),
               frozenset({D["s"], D["r2s"]}), frozenset({D["rs"], D["r3s"]})}
cQ8 = classes(Q8, qmul, qinv)
assert cQ8 == {frozenset({one}), frozenset({neg(one)}), frozenset({qi, neg(qi)}),
               frozenset({qj, neg(qj)}), frozenset({qk, neg(qk)})}
cA4 = classes(A4, mul, inv)
assert sorted(len(C) for C in cA4) == [1, 3, 4, 4]
three_a = frozenset(P(t, 4) for t in ["(1 2 3)", "(1 3 4)", "(1 4 2)", "(2 4 3)"])
three_b = frozenset(P(t, 4) for t in ["(1 3 2)", "(1 4 3)", "(1 2 4)", "(2 3 4)"])
dbl = frozenset(P(t, 4) for t in ["(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)"])
assert cA4 == {frozenset({e4}), dbl, three_a, three_b}
assert D["rs"] == P("(1 2)(3 4)", 4) and D["r3s"] == P("(1 4)(2 3)", 4) and D["r2s"] == P("(1 3)", 4)
done("grp.cosets.eg-classes-of-small-groups")


# --- matrices ---------------------------------------------------------------------
def mmul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def det(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def minv(A):
    d = Fr(det(A))
    return ((A[1][1] / d, -A[0][1] / d), (-A[1][0] / d, A[0][0] / d))


def mconj(Pm, A):
    return mmul(mmul(Pm, A), minv(Pm))


def M(a, b, c, d):
    return ((Fr(a), Fr(b)), (Fr(c), Fr(d)))


I2 = M(1, 0, 0, 1)
Pu = M(1, 1, 0, 1)
assert minv(Pu) == M(1, -1, 0, 1)
assert mmul(Pu, M(1, 0, 0, 2)) == M(1, 2, 0, 2)
assert mconj(Pu, M(1, 0, 0, 2)) == M(1, 1, 0, 2)
# Q^{-1} A Q is the matrix of x -> Ax in the basis of columns of Q
A = M(1, 1, 0, 2)
v1, v2 = (Fr(1), Fr(0)), (Fr(1), Fr(1))
Av = lambda v: (A[0][0] * v[0] + A[0][1] * v[1], A[1][0] * v[0] + A[1][1] * v[1])
assert Av(v1) == v1 and Av(v2) == (2 * v2[0], 2 * v2[1])
assert mmul(mmul(minv(Pu), A), Pu) == M(1, 0, 0, 2)
for Pm in [Pu, M(0, 1, 1, 0), M(2, 1, 5, 3), M(1, 2, 3, 4)]:
    B = mconj(Pm, A)
    assert det(B) == det(A) and B[0][0] + B[1][1] == A[0][0] + A[1][1]
# an upper triangular matrix conjugate to a lower triangular one (as in Exercise 17(b))
assert mconj(M(0, 1, 1, 0), M(1, 1, 0, 1)) == M(1, 0, 1, 1)
done("grp.cosets.eg-similar-matrices")

# --- grp.cosets.eg-conjugate-subgroups-s3-d4 --------------------------------------
subsS3 = subgroups(S3, mul, e3)
assert sorted(len(K) for K in subsS3) == [1, 2, 2, 2, 3, 6]
for K in subsS3:
    conjugates = {conj_set(t, K) for t in S3}
    if len(K) == 2:
        assert conjugates == {L for L in subsS3 if len(L) == 2}
    else:
        assert conjugates == {K}
subsD4 = subgroups(D4, mul, e4)
assert sorted(len(K) for K in subsD4) == [1, 2, 2, 2, 2, 2, 4, 4, 4, 8]
gen = lambda *names: closure([D[n] for n in names], mul, e4)
assert {conj_set(t, gen("s")) for t in D4} == {gen("s"), gen("r2s")}
assert {conj_set(t, gen("rs")) for t in D4} == {gen("rs"), gen("r3s")}
for K in subsD4:
    if len(K) in (1, 4, 8) or K == gen("r2"):
        assert {conj_set(t, K) for t in D4} == {K}
stab = {i: frozenset(p for p in S4 if p[i] == i) for i in range(4)}
for p in S4:
    for i in range(4):
        assert conj_set(p, stab[i]) == stab[p[i]]
assert conj_set(P("(1 3)", 3), frozenset({e3, P("(1 2)", 3)})) == frozenset({e3, P("(2 3)", 3)})
assert conj_set(P("(2 3)", 3), frozenset({e3, P("(1 2)", 3)})) == frozenset({e3, P("(1 3)", 3)})
done("grp.cosets.eg-conjugate-subgroups-s3-d4")

# --- grp.cosets.eg-classes-of-dn and x.grp.cosets.conjugation.02 ------------------
for n in range(3, 13):
    rn, sn, en, els = dihedral(n)
    Dn = frozenset(els.values())
    assert conj(sn, rn) == inv(rn)
    for k in range(n):
        for j in range(n):
            # r^j (r^k s) r^{-j} = r^{k+2j} s and s (r^k s) s^{-1} = r^{-k} s
            assert conj(els[("r", j)], els[("rs", k)]) == els[("rs", (k + 2 * j) % n)]
            assert conj(sn, els[("rs", k)]) == els[("rs", (-k) % n)]
        assert {conj(g, els[("r", k)]) for g in Dn} == {els[("r", k)], els[("r", (-k) % n)]}
    cDn = classes(Dn, mul, inv)
    refl = frozenset(els[("rs", k)] for k in range(n))
    if n % 2:
        assert refl in cDn and len(cDn) == (n + 3) // 2
    else:
        ev = frozenset(els[("rs", k)] for k in range(0, n, 2))
        od = frozenset(els[("rs", k)] for k in range(1, n, 2))
        assert ev in cDn and od in cDn and len(cDn) == (n + 6) // 2
        assert frozenset({els[("r", n // 2)]}) in cDn
    if n == 5:
        assert sorted(len(C) for C in cDn) == [1, 2, 2, 5]
    if n == 6:
        assert sorted(len(C) for C in cDn) == [1, 1, 2, 2, 3, 3]
        assert frozenset({els[("rs", 0)], els[("rs", 2)], els[("rs", 4)]}) in cDn
rn, sn, en, els = dihedral(5)
assert classes(frozenset(els.values()), mul, inv) == {frozenset({en}), frozenset({els[("r", 1)], els[("r", 4)]}),
    frozenset({els[("r", 2)], els[("r", 3)]}), frozenset(els[("rs", k)] for k in range(5))}
rn, sn, en, els = dihedral(6)
assert classes(frozenset(els.values()), mul, inv) == {frozenset({en}), frozenset({els[("r", 3)]}),
    frozenset({els[("r", 1)], els[("r", 5)]}), frozenset({els[("r", 2)], els[("r", 4)]}),
    frozenset({els[("rs", 0)], els[("rs", 2)], els[("rs", 4)]}), frozenset({els[("rs", 1)], els[("rs", 3)], els[("rs", 5)]})}
done("grp.cosets.eg-classes-of-dn")
done("x.grp.cosets.conjugation.02")


# --- affine maps of Q ---------------------------------------------------------------
def compose(f, g):
    """f after g: q -> f(g(q))."""
    return (f[0] * g[0], f[0] * g[1] + f[1])


def ainv(f):
    return (1 / Fr(f[0]), -Fr(f[1]) / f[0])


def apow(f, k):
    out = (Fr(1), Fr(0))
    base = f if k >= 0 else ainv(f)
    for _ in range(abs(k)):
        out = compose(base, out)
    return out


def aconj(g, x):
    return compose(compose(g, x), ainv(g))


a, t = (Fr(2), Fr(0)), (Fr(1), Fr(1))
assert ainv(a) == (Fr(1, 2), Fr(0))
assert aconj(a, t) == apow(t, 2) == (Fr(1), Fr(2))
for n in range(-30, 31):
    assert apow(t, n) == (Fr(1), Fr(n))
    assert aconj(a, apow(t, n)) == apow(t, 2 * n)
assert aconj(ainv(a), t) == (Fr(1), Fr(1, 2))  # a^{-1} t a : q -> q + 1/2
# no power of t is q -> q + 1/2, since t^m is q -> q + m with m an integer
for k in range(0, 8):
    assert aconj(apow(a, k), t) == apow(t, 2 ** k)
for k in range(1, 8):
    assert aconj(apow(a, -k), t) == (Fr(1), Fr(1, 2 ** k))
# a <t> a^{-1} is the translations by even integers: it misses t
done("grp.cosets.eg-affine-group-of-q")
done("grp.cosets.false-conjugate-into-is-equal")
done("x.grp.cosets.conjugation.10")

# --- x.grp.cosets.conjugation.05: the finite case, in the group of order 21 -------
N = 7
x7 = tuple((i + 1) % N for i in range(N))      # q -> q + 1
a7 = tuple((2 * i) % N for i in range(N))      # q -> 2q
e7 = tuple(range(N))
F21 = closure([x7, a7], mul, e7)
assert len(F21) == 21
xp = lambda m: tuple((i + m) % N for i in range(N))
assert conj(a7, x7) == xp(2)
assert conj(inv(a7), x7) == xp(4) and (2 * 4) % 7 == 1
ak = e7
for k in range(0, 7):
    assert conj(ak, x7) == xp(pow(2, k, 7))
    ak = mul(a7, ak)
ak = e7
for k in range(0, 7):
    assert conj(ak, x7) == xp(pow(4, k, 7))   # a^{-k} x a^{k} = x^{4^k}
    ak = mul(inv(a7), ak)
# the witness for k = -1, with x : q -> q + 1 and t = 2 (x is the map called t above)
xq = (Fr(1), Fr(1))
assert aconj(a, xq) == apow(xq, 2)
assert aconj(ainv(a), xq) == (Fr(1), Fr(1, 2)) and Fr(1, 2).denominator != 1
assert all(apow(xq, m) == (Fr(1), Fr(m)) for m in range(-30, 31))  # x has infinite order
# t = -1 with x of infinite order: the infinite dihedral group as maps of Q,
# a : q -> -q, x : q -> q + 1; a^k x a^{-k} = x^{(-1)^k} for every integer k
ad = (Fr(-1), Fr(0))
assert aconj(ad, xq) == apow(xq, -1) == (Fr(1), Fr(-1))
for k in range(-12, 13):
    assert aconj(apow(ad, k), xq) == apow(xq, 1 if k % 2 == 0 else -1)
# t = 1 is the commuting case: a power of a translation, here a = x^3
for k in range(-12, 13):
    assert aconj(apow(apow(xq, 3), k), xq) == xq
done("x.grp.cosets.conjugation.05")

# --- x.grp.cosets.conjugation.01 ------------------------------------------------------
assert conj(P("(1 2)(3 4)", 4), P("(1 3 4)", 4)) == P("(2 4 3)", 4)
assert conj(P("(1 2 3)", 4), P("(1 2)(3 4)", 4)) == P("(2 3)(1 4)", 4)
assert conj(r, s) == D["r2s"] and conj(s, r) == D["r3"]
assert qmul(qmul(qi, qj), qinv(qi)) == neg(qj)
assert qmul(qmul(qj, qi), qinv(qj)) == neg(qi)
assert qmul(qj, qi) == neg(qk) and qmul(qk, qj) == neg(qi)
assert mconj(Pu, M(1, 0, 0, 2)) == M(1, 1, 0, 2)
done("x.grp.cosets.conjugation.01")

# --- x.grp.cosets.conjugation.06 ------------------------------------------------------
def cl(G, x):
    return frozenset(conj(g, x) for g in G)


A3 = frozenset(p for p in S3 if parity(p) == 1)
assert cl(H12, P("(1 2)", 3)) == {P("(1 2)", 3)} and len(cl(S3, P("(1 2)", 3))) == 3
assert cl(A3, P("(1 2 3)", 3)) == {P("(1 2 3)", 3)}
assert cl(S3, P("(1 2 3)", 3)) & A3 == {P("(1 2 3)", 3), P("(1 3 2)", 3)}
for hh in A4:
    C = frozenset(g for g in S4 if mul(g, hh) == mul(hh, g))
    HC = frozenset(mul(k, cc) for k in A4 for cc in C)
    assert (cl(S4, hh) == cl(A4, hh)) == (HC == S4)
    assert cl(A4, hh) <= cl(S4, hh) & A4
assert len(cl(S4, P("(1 2 3)", 4))) == 8 and len(cl(A4, P("(1 2 3)", 4))) == 4
assert cl(S4, P("(1 2)(3 4)", 4)) == cl(A4, P("(1 2)(3 4)", 4)) == dbl
assert mul(P("(1 2)", 4), P("(1 2)(3 4)", 4)) == mul(P("(1 2)(3 4)", 4), P("(1 2)", 4))
C123 = frozenset(g for g in S4 if mul(g, P("(1 2 3)", 4)) == mul(P("(1 2 3)", 4), g))
assert C123 == frozenset({e4, P("(1 2 3)", 4), P("(1 3 2)", 4)}) and C123 <= A4
# the remark on index 2: HC is H or G according as C <= H or not, and Cl_G(h) is Cl_H(h)
# when C is not inside H, and otherwise the union of two disjoint H-classes of equal size
idx2 = [(S3, A3), (S4, A4)]
for n in (5, 6):
    rn, sn, en, els = dihedral(n)
    idx2.append((frozenset(els.values()), frozenset(els[("r", k)] for k in range(n))))
for G, H in idx2:
    assert 2 * len(H) == len(G)
    gout = next(g for g in G if g not in H)
    # left and right cosets are H and G \ H, and every conjugate of H is H
    assert all(conj_set(g, H) == H for g in G)
    for g in G:
        gH = frozenset(mul(g, k) for k in H)
        Hg = frozenset(mul(k, g) for k in H)
        assert gH == Hg == (H if g in H else G - H)
    for hh in H:
        C = frozenset(g for g in G if mul(g, hh) == mul(hh, g))
        HC = frozenset(mul(k, cc) for k in H for cc in C)
        assert HC == (H if C <= H else G)
        ClG, ClH, ClH2 = cl(G, hh), cl(H, hh), cl(H, conj(gout, hh))
        assert ClG == ClH | ClH2 and len(ClH) == len(ClH2) and ClG <= H
        if C <= H:
            assert not (ClH & ClH2) and len(ClG) == 2 * len(ClH)
        else:
            assert ClG == ClH
done("x.grp.cosets.conjugation.06")

# --- x.grp.cosets.conjugation.07 ------------------------------------------------------
pa, pb, pc = P("(1 2)", 3), P("(1 3)", 3), P("(1 2 3)", 3)
assert mul(pa, pb, pc) == e3
assert mul(pa, pc, pb) == P("(1 2 3)", 3)
assert mul(pb, pc, pa) == conj(inv(pa), mul(pa, pb, pc))
for u, v, w in product(S3, repeat=3):
    assert mul(v, w, u) in cl(S3, mul(u, v, w)) and mul(w, u, v) in cl(S3, mul(u, v, w))
done("x.grp.cosets.conjugation.07")

# --- x.grp.cosets.conjugation.08 ------------------------------------------------------
subsA4 = subgroups(A4, mul, e4)
assert sorted(len(K) for K in subsA4) == [1, 2, 2, 2, 3, 3, 3, 3, 4, 12]
for K in subsA4:
    conjugates = {conj_set(t, K) for t in A4}
    if len(K) in (2, 3):
        assert conjugates == {L for L in subsA4 if len(L) == len(K)}
    else:
        assert conjugates == {K}
assert frozenset(dbl | {e4}) in subsA4
assert conj(P("(1 2 3)", 4), P("(1 2)(3 4)", 4)) == P("(2 3)(1 4)", 4)
assert conj(P("(1 3 2)", 4), P("(1 2)(3 4)", 4)) == P("(3 1)(2 4)", 4)
assert [P(t, 4)[3] for t in ["(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)"]] == [2, 1, 0]
assert frozenset(p for p in A4 if p[3] == 3) == perm_group(["(1 2 3)"], 4) == frozenset({e4, P("(1 2 3)", 4), P("(1 3 2)", 4)})
for sg in A4:
    assert conj_set(sg, perm_group(["(1 2 3)"], 4)) == perm_group(["(%d %d %d)" % tuple(sg[i] + 1 for i in range(3))], 4)
assert conj(P("(1 3)(2 4)", 4), P("(1 2)", 4)) == P("(3 4)", 4)
assert conj(P("(2 3)", 4), P("(1 2)(3 4)", 4)) == P("(1 3)(2 4)", 4)
done("x.grp.cosets.conjugation.08")

# --- x.grp.cosets.conjugation.09 ------------------------------------------------------
for n in range(3, 13):
    rn, sn, en, els = dihedral(n)
    Dn = frozenset(els.values())
    for y in Dn:
        assert inv(y) in cl(Dn, y)
assert P("(1 3 2)", 4) not in cl(A4, P("(1 2 3)", 4))
fixed = lambda p: sum(1 for i in range(len(p)) if p[i] == i)
t12, t1234 = P("(1 2)", 4), P("(1 2)(3 4)", 4)
assert order(t12, mul, e4) == order(t1234, mul, e4) == 2
assert fixed(t12) == 2 and fixed(t1234) == 0
for g in S4:
    for y in S4:
        assert fixed(conj(g, y)) == fixed(y)
assert t1234 not in cl(S4, t12)
movers = {g for g in S4 if conj(g, P("(1 2 3)", 4)) == P("(1 3 2)", 4)}
assert movers == {P("(2 3)", 4), P("(1 3)", 4), P("(1 2)", 4)} and all(parity(g) == -1 for g in movers)
done("x.grp.cosets.conjugation.09")

# --- grp.cosets.false-same-order-conjugate, false-same-order-subgroups-conjugate,
#     false-conjugate-in-subgroup, false-element-conjugate-to-inverse -------------------
assert order(D["s"], mul, e4) == order(D["r2"], mul, e4) == 2
assert cl(D4, D["r2"]) == {D["r2"]}
done("grp.cosets.false-same-order-conjugate")
V4 = frozenset(dbl | {e4})
for y in V4:
    K = frozenset({e4, y})
    assert {conj_set(t, K) for t in V4} == {K}
assert gen("s") not in {conj_set(t, gen("r2")) for t in D4}
done("grp.cosets.false-same-order-subgroups-conjugate")
assert conj(P("(2 3)", 3), P("(1 2 3)", 3)) == P("(1 3 2)", 3)
assert P("(1 3 2)", 3) not in cl(A3, P("(1 2 3)", 3))
done("grp.cosets.false-conjugate-in-subgroup")
assert cl(A4, P("(1 2 3)", 4)) == three_a and P("(1 3 2)", 4) in three_b
centre_A4 = [z for z in A4 if all(mul(g, z) == mul(z, g) for g in A4)]
assert centre_A4 == [e4]
done("grp.cosets.false-element-conjugate-to-inverse")

# --- x.grp.cosets.conjugation.11 (the witness that line C is false in general) ----
assert conj_set(P("(1 3)", 3), H12) == frozenset({e3, P("(2 3)", 3)}) != H12
done("x.grp.cosets.conjugation.11")

# --- x.grp.cosets.conjugation.12 ------------------------------------------------------
for n in range(3, 13):
    rn, sn, en, els = dihedral(n)
    for k in range(n):
        assert order(els[("rs", k)], mul, en) == 2
        assert (order(els[("r", k)], mul, en) == n) == (gcd(k, n) == 1)
assert [K for K in subsS3 if len(K) == 3] == [A3]
rn, sn, en, els = dihedral(4)
D4n = frozenset(els.values())
order4 = [K for K in subgroups(D4n, mul, en) if len(K) == 4]
assert len(order4) == 3
cyc4 = [K for K in order4 if any(order(y, mul, en) == 4 for y in K)]
assert cyc4 == [closure([rn], mul, en)]
assert frozenset({en, els[("r", 2)], els[("rs", 0)], els[("rs", 2)]}) in order4
assert frozenset({en, els[("r", 2)], els[("rs", 1)], els[("rs", 3)]}) in order4
done("x.grp.cosets.conjugation.12")

# --- x.grp.cosets.conjugation.13 ------------------------------------------------------
a13 = P("(1 3)", 3)
aH = frozenset(mul(a13, y) for y in H12)
cH = conj_set(a13, H12)
assert cH == frozenset({e3, P("(2 3)", 3)})
assert aH == frozenset(mul(y, a13) for y in cH)
assert aH not in {frozenset(mul(y, g) for y in H12) for g in S3}
assert aH == frozenset({P("(1 3)", 3), P("(1 2 3)", 3)})
assert frozenset(mul(y, P("(1 3)", 3)) for y in H12) == frozenset({P("(1 3)", 3), P("(1 3 2)", 3)})
assert frozenset(mul(y, P("(2 3)", 3)) for y in H12) == frozenset({P("(2 3)", 3), P("(1 2 3)", 3)})
done("x.grp.cosets.conjugation.13")

# --- x.grp.cosets.conjugation.14 ------------------------------------------------------
roots = lambda G, y: sum(1 for z in G if mul(z, z) == y)
for g in S4:
    for y in S4:
        assert roots(S4, conj(g, y)) == roots(S4, y)
        Cy = frozenset(z for z in S4 if mul(z, y) == mul(y, z))
        Cgy = frozenset(z for z in S4 if mul(z, conj(g, y)) == mul(conj(g, y), z))
        assert Cgy == conj_set(g, Cy)
assert roots(S4, P("(1 2 3)", 4)) == 1 and roots(S4, e4) == 10
g14 = P("(1 2 3 4)", 4)
assert conj(g14, P("(1 2 3)", 4)) == P("(2 3 4)", 4) and conj(g14, P("(1 3 2)", 4)) == P("(2 4 3)", 4)
assert [z for z in S4 if mul(z, z) == P("(1 2 3)", 4)] == [P("(1 3 2)", 4)]
assert [z for z in S4 if mul(z, z) == P("(2 3 4)", 4)] == [P("(2 4 3)", 4)]
assert {order(z, mul, e4) for z in S4} == {1, 2, 3, 4}
done("x.grp.cosets.conjugation.14")

# --- x.grp.cosets.conjugation.15 ------------------------------------------------------
for G, op, invf in [(S3, mul, inv), (S4, mul, inv), (A4, mul, inv), (D4, mul, inv), (Q8, qmul, qinv), (F21, mul, inv)]:
    for C in classes(G, op, invf):
        assert len(G) % len(C) == 0
done("x.grp.cosets.conjugation.15")

# --- x.grp.cosets.conjugation.16 ------------------------------------------------------
assert pow(2, 3, 5) == 3 and [pow(2, m, 5) for m in range(1, 5)] == [2, 4, 3, 1]
assert pow(2, 3, 7) == 1 and order(a7, mul, e7) == 3 and order(x7, mul, e7) == 7
done("x.grp.cosets.conjugation.16")

# --- x.grp.cosets.conjugation.17 ------------------------------------------------------
assert mconj(Pu, M(1, 0, 0, 2)) == M(1, 1, 0, 2)
assert mconj(M(0, 1, 1, 0), M(1, 1, 0, 1)) == M(1, 0, 1, 1)
# (a) by eigenvectors: (1, 0) and (1, 1) are eigenvectors of B for 1 and 2, the columns of Pu
B17 = M(1, 1, 0, 2)
assert Pu == M(1, 1, 0, 1) and mmul(mmul(minv(Pu), B17), Pu) == M(1, 0, 0, 2)
for Pm in [Pu, M(0, 1, 1, 0), M(2, 1, 5, 3), M(1, 2, 3, 4)]:
    assert mconj(Pm, I2) == I2
assert det(M(2, 0, 0, 1)) == 2 and det(M(1, 0, 0, 3)) == 3
GL2F2 = [m for m in product(range(2), repeat=4) if (m[0] * m[3] - m[1] * m[2]) % 2]
assert len(GL2F2) == 6


def m2mul(A, B):
    a1, b1, c1, d1 = A
    a2, b2, c2, d2 = B
    return ((a1 * a2 + b1 * c2) % 2, (a1 * b2 + b1 * d2) % 2, (c1 * a2 + d1 * c2) % 2, (c1 * b2 + d1 * d2) % 2)


def m2inv(A):
    return next(B for B in GL2F2 if m2mul(A, B) == (1, 0, 0, 1))


cGL = classes(GL2F2, m2mul, m2inv)
assert sorted(len(C) for C in cGL) == [1, 2, 3]
trace2 = lambda m: (m[0] + m[3]) % 2
for C in cGL:
    ords = {order(m, m2mul, (1, 0, 0, 1)) for m in C}
    assert len(ords) == 1
    if len(C) == 3:
        assert ords == {2} and {trace2(m) for m in C} == {0}
    if len(C) == 2:
        assert ords == {3} and {trace2(m) for m in C} == {1}
Sm, Qm = (0, 1, 1, 0), (1, 1, 0, 1)
assert m2mul(Qm, Qm) == (1, 0, 0, 1)
assert m2mul(m2mul(Qm, Sm), m2inv(Qm)) == (1, 0, 1, 1)
assert m2mul(m2mul(Sm, (1, 1, 0, 1)), m2inv(Sm)) == (1, 0, 1, 1)
assert m2mul(m2mul(Sm, (0, 1, 1, 1)), m2inv(Sm)) == (1, 1, 1, 0)
assert {m for m in GL2F2 if order(m, m2mul, (1, 0, 0, 1)) == 2} == {(0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)}
assert {m for m in GL2F2 if order(m, m2mul, (1, 0, 0, 1)) == 3} == {(0, 1, 1, 1), (1, 1, 1, 0)}
done("x.grp.cosets.conjugation.17")

# --- x.grp.cosets.conjugation.18 ------------------------------------------------------
for G, n in [(F21, 21), (closure([P("(1 2 3)", 3)], mul, e3), 3), (closure([P("(1 2 3 4 5)", 5)], mul, P("e", 5)), 5)]:
    assert len(G) == n
    eG = next(y for y in G if all(mul(y, z) == z for z in G))
    for y in G:
        if y != eG:
            assert inv(y) not in cl(G, y)
    assert len(classes(G, mul, inv)) % 2 == 1
assert len(classes(F21, mul, inv)) == 5
aff = lambda al, be: tuple((al * i + be) % 7 for i in range(7))
c21 = classes(F21, mul, inv)
assert c21 == {frozenset({e7}), frozenset({xp(1), xp(2), xp(4)}), frozenset({xp(3), xp(5), xp(6)}),
               frozenset(aff(2, b) for b in range(7)), frozenset(aff(4, b) for b in range(7))}
assert inv(a7) == aff(4, 0)
done("x.grp.cosets.conjugation.18")

# --- x.grp.cosets.conjugation.19 ------------------------------------------------------
H19, K19, g19 = perm_group(["(1 2 3 4)"], 4), perm_group(["(1 3)"], 4), P("(1 2)", 4)
HK = frozenset(mul(p, q) for p in H19 for q in K19)
assert HK == D4 and len(HK) == 8
cHK = frozenset(mul(p, q) for p in conj_set(g19, H19) for q in conj_set(g19, K19))
assert cHK == conj_set(g19, HK) and closure(list(cHK), mul, e4) == cHK
H2, K2 = perm_group(["(1 2)"], 3), perm_group(["(1 3)"], 3)
HK2 = frozenset(mul(p, q) for p in H2 for q in K2)
g2 = P("(2 3)", 3)
assert len(HK2) == 4 and frozenset(mul(p, q) for p in conj_set(g2, H2) for q in conj_set(g2, K2)) == conj_set(g2, HK2)
assert conj_set(g2, H2) == K2 and conj_set(g2, K2) == H2
KH2 = frozenset(mul(q, p) for p in H2 for q in K2)
assert conj_set(g2, HK2) == KH2 and len(KH2) == 4 and closure(list(KH2), mul, e3) != KH2 and closure(list(HK2), mul, e3) != HK2
done("x.grp.cosets.conjugation.19")

# --- grp.cosets.conjugation-respects-meets-and-joins (instances in S4) --------------
subsS4 = list(subgroups(S4, mul, e4))
assert len(subsS4) == 30
for g in [P("(1 2)", 4), P("(1 2 3)", 4), P("(1 2 3 4)", 4)]:
    for H in subsS4[::3]:
        for K in subsS4[::4]:
            assert conj_set(g, H & K) == conj_set(g, H) & conj_set(g, K)
            assert conj_set(g, closure(list(H | K), mul, e4)) == closure(list(conj_set(g, H) | conj_set(g, K)), mul, e4)
done("grp.cosets.conjugation-respects-meets-and-joins (instances in S4 only)")
