"""Checks of the concrete claims in 04-kernels-and-projections.md.

Run from the cluster directory: python3 checks/kernels_and_projections.py
Plain Python. Permutations are tuples of images of 0, ..., n-1; they are written in the
lesson with points 1, ..., n, and `cyc` reads the lesson's 1-based cycle notation.
Products follow the lesson: (a b)(i) = a(b(i)), so b is applied first.
For claims about the infinite group Z the script checks a window of integers that is
several periods long; every set involved is a union of residue classes, so a window
of length a multiple of the period decides each claim.
"""
from itertools import combinations, permutations, product
from math import gcd


def lcm(a, b):
    return a * b // gcd(a, b)


def done(unit):
    print("ok", unit)


def partial(unit, what):
    # The unit also makes general claims (proofs, characterisations, the step of a
    # find-flaw) that a script cannot assert; only `what` is asserted here.
    print("ok", unit, f"({what} only)")


# --------------------------------------------------------------------------------
# A finite group is a triple (elements, mul, e).

def cyc(text, n):
    """The permutation of {0, ..., n-1} written in 1-based cycle notation, e.g. '(1 2)(3 4)'."""
    img = list(range(n))
    for part in text.replace(")", "").split("("):
        pts = [int(x) - 1 for x in part.split()]
        for i, p in enumerate(pts):
            img[p] = pts[(i + 1) % len(pts)]
    return tuple(img)


def pmul(a, b):
    return tuple(a[b[i]] for i in range(len(a)))


def sym(n):
    return ([tuple(p) for p in permutations(range(n))], pmul, tuple(range(n)))


def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            length += 1
        s *= (-1) ** (length - 1)
    return s


def inv(G, a):
    elts, mul, e = G
    return next(b for b in elts if mul(a, b) == e)


def closure(G, gens):
    elts, mul, e = G
    out, frontier = {e}, [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in out:
                    out.add(y)
                    new.append(y)
        frontier = new
    return frozenset(out)


def subgroups(G):
    """All subgroups, as frozensets; every subgroup of the groups used here has two generators."""
    elts = G[0]
    return {closure(G, [a, b]) for a in elts for b in elts}


def is_subgroup(G, X):
    elts, mul, e = G
    return e in X and all(mul(a, inv(G, b)) in X for a in X for b in X)


def conj(G, g, x):
    return G[1](G[1](g, x), inv(G, g))


def is_normal_in(G, A, N):
    """N is normal in the subgroup A of G (N inside A)."""
    return all(conj(G, a, n) in N for a in A for n in N)


def is_normal(G, N):
    return is_normal_in(G, G[0], N)


def normaliser(G, X):
    return frozenset(g for g in G[0] if frozenset(conj(G, g, x) for x in X) == X)


def image(f, X):
    return frozenset(f(x) for x in X)


def preimage(f, G, Y):
    return frozenset(x for x in G[0] if f(x) in Y)


def setmul(G, X, Y):
    return frozenset(G[1](x, y) for x in X for y in Y)


def is_hom(f, G, H):
    return all(f(G[1](a, b)) == H[1](f(a), f(b)) for a in G[0] for b in G[0])


def quotient(G, N):
    """G/N as a group whose elements are the cosets (frozensets); N must be normal."""
    cosets = {setmul(G, [a], N) for a in G[0]}
    def qmul(X, Y):
        return setmul(G, X, Y)
    return (list(cosets), qmul, frozenset(N))


def projection(G, N):
    return lambda a: setmul(G, [a], N)


# --- the groups ------------------------------------------------------------------
S3, S4 = sym(3), sym(4)
A3 = frozenset(p for p in S3[0] if sign(p) == 1)
A4 = frozenset(p for p in S4[0] if sign(p) == 1)

r, s = cyc("(1 2 3 4)", 4), cyc("(2 4)", 4)
e4 = tuple(range(4))
D4 = (list(closure(S4, [r, s])), pmul, e4)
assert len(D4[0]) == 8


def w(*xs):
    """The product of the factors as the lesson writes it, e.g. w(r, r, s) = r^2 s."""
    out = e4
    for x in xs:
        out = pmul(out, x)
    return out


r2, r3 = w(r, r), w(r, r, r)
rs, r2s, r3s = w(r, s), w(r2, s), w(r3, s)
assert rs == cyc("(1 2)(3 4)", 4) and r2s == cyc("(1 3)", 4) and r3s == cyc("(1 4)(2 3)", 4)
assert w(s, r, s) == r3                                 # s r s^-1 = r^-1
Z4 = frozenset({e4, r2})                                # the centre of D_4
assert frozenset(g for g in D4[0] if all(pmul(g, x) == pmul(x, g) for x in D4[0])) == Z4

# Q_8 as quaternions (a, b, c, d) = a + bi + cj + dk with integer entries
def qmul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


one, I, J, K = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
neg = lambda x: tuple(-t for t in x)
Q8 = ([one, neg(one), I, neg(I), J, neg(J), K, neg(K)], qmul, one)
assert qmul(I, J) == K and qmul(J, K) == I and qmul(K, I) == J and qmul(I, I) == neg(one)
assert closure(Q8, [I, J]) == frozenset(Q8[0])

# V_4 = {e, a, b, ab} as pairs mod 2, written multiplicatively in the lesson
V4 = ([(0, 0), (1, 0), (0, 1), (1, 1)], lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2), (0, 0))
va, vb, vab = (1, 0), (0, 1), (1, 1)

# Z/n as a finite group
def zmod(n):
    return (list(range(n)), lambda x, y: (x + y) % n, 0)


# --- grp.homs.pair-projections-of-z-and-d4 -------------------------------------------
window = range(-60, 60)                       # ten periods of 6 and of 12
pi6 = lambda a: a % 6
assert all(pi6(a + b) == (pi6(a) + pi6(b)) % 6 for a in window for b in window)
assert {a for a in window if pi6(a) == 0} == {a for a in window if a % 6 == 0}      # kernel 6Z
assert {a for a in window if pi6(a) in {0, 2, 4}} == {a for a in window if a % 2 == 0}  # preimage 2Z
assert {0, 2, 4} == {(2 * k) % 6 for k in range(6)}                                  # a subgroup of Z/6
piD = projection(D4, Z4)
DQ = quotient(D4, Z4)
assert len(DQ[0]) == 4 and is_hom(piD, D4, DQ)
assert preimage(piD, D4, {Z4}) == Z4                                                # kernel N
S_r = frozenset({Z4, piD(r)})
assert is_subgroup(DQ, S_r)
assert preimage(piD, D4, S_r) == closure(D4, [r]) == Z4 | piD(r)                    # <r> = N u rN
assert piD(r) == frozenset({r, r3})
done("grp.homs.pair-projections-of-z-and-d4")

# --- the general rules, as instances on explicit maps --------------------------------
# maps: (name, G, H, f)
C2 = ([1, -1], lambda x, y: x * y, 1)
c12 = cyc("(1 2)", 3)
incl_G = (list(closure(S3, [c12])), pmul, tuple(range(3)))
maps = [
    ("sign on S_3", S3, C2, sign),
    ("sign on S_4", S4, C2, sign),
    ("D_4 onto D_4/Z", D4, DQ, piD),
    ("Q_8 onto Q_8/Z", Q8, quotient(Q8, frozenset({one, neg(one)})), projection(Q8, frozenset({one, neg(one)}))),
    ("V_4 onto C_2", V4, zmod(2), lambda x: (x[0] + x[1]) % 2),
    ("inclusion of <(1 2)> in S_3", incl_G, S3, lambda x: x),
    ("Z/12 onto Z/4", zmod(12), zmod(4), lambda x: x % 4),
]
for name, G, H, f in maps:
    assert is_hom(f, G, H), name
    ker = preimage(f, G, {H[2]})
    assert is_subgroup(G, ker) and is_normal(G, ker), name                       # kernel-normal
    for L in subgroups(H):
        P = preimage(f, G, L)
        assert is_subgroup(G, P) and ker <= P, name                              # preimage-of-subgroup
        assert all(setmul(G, [x], ker) <= P for x in P), name                     # union of cosets
        if is_normal(H, L):
            assert is_normal(G, P), name
        assert image(f, P) == L & image(f, G[0]), name                          # f(f^-1(L)) = L cap im f
    imG = image(f, G[0])
    for A in subgroups(G):
        fA = image(f, A)
        assert is_subgroup(H, fA), name
        if is_normal(G, A):
            assert is_normal_in(H, imG, fA), name                                # normal in im f
        assert preimage(f, G, fA) == setmul(G, A, ker) == setmul(G, ker, A), name  # formula
        assert (ker <= A) == (preimage(f, G, fA) == A), name
    if len(G[0]) <= 8:                                                           # every subset
        elts = G[0]
        subsets = [frozenset(c) for k in range(len(elts) + 1) for c in combinations(elts, k)]
        for X in subsets:
            assert preimage(f, G, image(f, X)) == setmul(G, X, ker), name
            assert X <= preimage(f, G, image(f, X)), name
            for Y in subsets[:64]:
                assert image(f, X | Y) == image(f, X) | image(f, Y), name
                assert image(f, X & Y) <= image(f, X) & image(f, Y), name
                if preimage(f, G, image(f, X)) == X:
                    assert image(f, X & Y) == image(f, X) & image(f, Y), name
print("ok instances of the general rules on", len(maps), "maps (instances only)")

# --- grp.homs.eg-reduction-mod-12 -----------------------------------------------------
Z12 = zmod(12)
subs12 = subgroups(Z12)
assert subs12 == {frozenset(range(0, 12, d)) for d in (1, 2, 3, 4, 6, 12)}
for d in (1, 2, 3, 4, 6, 12):
    L = frozenset(range(0, 12, d))
    assert {a for a in window if a % 12 in L} == {a for a in window if a % d == 0}
for m in range(1, 25):
    img = frozenset((m * k) % 12 for k in range(12))
    assert img == frozenset(range(0, 12, gcd(m, 12)))
    assert {a for a in window if a % 12 in img} == {a for a in window if a % gcd(m, 12) == 0}
done("grp.homs.eg-reduction-mod-12")

# --- grp.homs.eg-sign-on-s3 -----------------------------------------------------------
assert preimage(sign, S3, {1}) == A3 and len(A3) == 3
assert A3 == closure(S3, [cyc("(1 2 3)", 3)])
H12 = closure(S3, [c12])
assert image(sign, H12) == {1, -1} and image(sign, A3) == {1}
assert preimage(sign, S3, image(sign, H12)) == frozenset(S3[0]) == setmul(S3, H12, A3)
assert image(sign, H12 & A3) == {1}
assert setmul(S3, H12, A3) == frozenset(S3[0])             # T A_3 = S_3
done("grp.homs.eg-sign-on-s3")

# --- grp.homs.false-every-subgroup-is-a-kernel ---------------------------------------
c13, c23 = cyc("(1 3)", 3), cyc("(2 3)", 3)
assert pmul(pmul(c13, c12), c13) == c23 and c23 not in H12
assert not is_normal(S3, H12)
done("grp.homs.false-every-subgroup-is-a-kernel")

# --- grp.homs.false-image-of-normal-is-normal ----------------------------------------
assert is_normal_in(S3, H12, H12) and not is_normal(S3, H12)
done("grp.homs.false-image-of-normal-is-normal")

# --- grp.homs.false-normal-image-means-normal ----------------------------------------
assert image(sign, H12) == {1, -1} and is_normal(C2, frozenset({1, -1}))
assert not is_normal(S3, H12) and not A3 <= H12
done("grp.homs.false-normal-image-means-normal")

# --- grp.homs.false-image-of-intersection / false-preimage-of-image ------------------
fV = lambda x: (x[0] + x[1]) % 2
assert preimage(fV, V4, {0}) == frozenset({(0, 0), vab})                  # kernel <ab>
Aa, Ab = closure(V4, [va]), closure(V4, [vb])
assert Aa & Ab == {(0, 0)}
assert image(fV, Aa) == image(fV, Ab) == {0, 1} and image(fV, Aa & Ab) == {0}
done("grp.homs.false-image-of-intersection")
assert preimage(fV, V4, image(fV, Aa)) == frozenset(V4[0]) != Aa
done("grp.homs.false-preimage-of-image")

# --- grp.homs.false-normal-preimage-means-normal -------------------------------------
incl = lambda x: x
assert preimage(incl, incl_G, H12) == frozenset(incl_G[0]) and is_normal(incl_G, H12)
assert not is_normal(S3, H12)
done("grp.homs.false-normal-preimage-means-normal")

# --- grp.homs.false-union-of-cosets-is-subgroup --------------------------------------
U = {a for a in window if a % 4 in (0, 1)}
assert 1 in U and 0 in U and 2 not in U
done("grp.homs.false-union-of-cosets-is-subgroup")

# --- x.grp.homs.kernels-and-projections.01 -------------------------------------------
Z18 = zmod(18)
win18 = range(-180, 180)                      # twenty periods of 18
subs18 = subgroups(Z18)
assert subs18 == {frozenset(range(0, 18, d)) for d in (1, 2, 3, 6, 9, 18)} and len(subs18) == 6
for d in (1, 2, 3, 6, 9, 18):
    assert {a for a in win18 if a % 18 in range(0, 18, d)} == {a for a in win18 if a % d == 0}
assert frozenset(range(0, 18, 9)) == {0, 9} and frozenset(range(0, 18, 6)) == {0, 6, 12}
assert frozenset(range(0, 18, 3)) == {0, 3, 6, 9, 12, 15}
for m, g, listed in ((8, 2, set(range(0, 18, 2))), (12, 6, {0, 6, 12}), (15, 3, {0, 3, 6, 9, 12, 15})):
    img = {(m * k) % 18 for k in range(18)}
    assert img == listed and gcd(m, 18) == g
    assert {a for a in win18 if a % 18 in img} == {a for a in win18 if a % g == 0}
    assert {a for a in win18 if a % g == 0} == {x + y for x in range(-180 * m, 180 * m, m)
                                                for y in range(-360, 360, 18)} & set(win18)
assert [(8 * k) % 18 for k in range(1, 10)] == [8, 16, 6, 14, 4, 12, 2, 10, 0]
assert [(12 * k) % 18 for k in range(1, 4)] == [12, 6, 0]
assert [(15 * k) % 18 for k in range(1, 7)] == [15, 12, 9, 6, 3, 0]
done("x.grp.homs.kernels-and-projections.01")

# --- x.grp.homs.kernels-and-projections.02 -------------------------------------------
named = {
    "{e}": frozenset({e4}), "<r^2>": Z4, "<s>": frozenset({e4, s}), "<r^2 s>": frozenset({e4, r2s}),
    "<rs>": frozenset({e4, rs}), "<r^3 s>": frozenset({e4, r3s}), "<r>": closure(D4, [r]),
    "V_s": frozenset({e4, r2, s, r2s}), "V_rs": frozenset({e4, r2, rs, r3s}), "D_4": frozenset(D4[0]),
}
assert set(named.values()) == subgroups(D4) and len(subgroups(D4)) == 10
Nb, Rb, Sb, RSb = Z4, piD(r), piD(s), piD(rs)
assert Rb == {r, r3} and Sb == {s, r2s} and RSb == {rs, r3s}
expected = {
    "{e}": {Nb}, "<r^2>": {Nb}, "<r>": {Nb, Rb}, "<s>": {Nb, Sb}, "<r^2 s>": {Nb, Sb}, "V_s": {Nb, Sb},
    "<rs>": {Nb, RSb}, "<r^3 s>": {Nb, RSb}, "V_rs": {Nb, RSb}, "D_4": {Nb, Rb, Sb, RSb},
}
for k, A in named.items():
    assert image(piD, A) == expected[k], k
    assert len(image(piD, A)) * 2 == len(setmul(D4, A, Z4)), k
assert len({image(piD, A) for A in named.values()}) == 5
assert {k for k, A in named.items() if Z4 <= A} == {"<r^2>", "<r>", "V_s", "V_rs", "D_4"}
assert subgroups(DQ) == {image(piD, A) for A in named.values()}
for img in {image(piD, A) for A in named.values()}:                # the largest in each row
    row = [A for A in named.values() if image(piD, A) == img]
    top = max(row, key=len)
    assert all(A <= top for A in row) and Z4 <= top
    assert all(setmul(D4, A, Z4) == top for A in row)
done("x.grp.homs.kernels-and-projections.02")

# --- x.grp.homs.kernels-and-projections.03 -------------------------------------------
ZQ = frozenset({one, neg(one)})
QQ = quotient(Q8, ZQ)
piQ = projection(Q8, ZQ)
assert len(QQ[0]) == 4 and all(QQ[1](X, X) == ZQ for X in QQ[0])
subsQQ = subgroups(QQ)
assert len(subsQQ) == 5
pre_Q = {preimage(piQ, Q8, S) for S in subsQQ}
assert pre_Q == {ZQ, closure(Q8, [I]), closure(Q8, [J]), closure(Q8, [K]), frozenset(Q8[0])}
assert closure(Q8, [I]) == frozenset({one, neg(one), I, neg(I)})
assert all(is_normal(Q8, P) for P in pre_Q)
assert [x for x in Q8[0] if len(closure(Q8, [x])) == 2] == [neg(one)]
subsQ = subgroups(Q8)
assert len(subsQ) == 6 and subsQ == pre_Q | {frozenset({one})}
assert all(is_normal(Q8, P) for P in subsQ)
done("x.grp.homs.kernels-and-projections.03")

# --- x.grp.homs.kernels-and-projections.06 -------------------------------------------
X = frozenset({tuple(range(3))})
assert image(sign, frozenset(S3[0]) - X) == {1, -1}
assert {1, -1} - image(sign, X) == {-1}
partial("x.grp.homs.kernels-and-projections.06", "the witness")

# --- x.grp.homs.kernels-and-projections.07 -------------------------------------------
L13 = closure(S3, [c13])
assert preimage(incl, incl_G, L13) == {tuple(range(3))}
assert image(incl, preimage(incl, incl_G, L13)) == {tuple(range(3))} != L13
assert L13 & frozenset(incl_G[0]) == {tuple(range(3))}
partial("x.grp.homs.kernels-and-projections.07", "the witness")

# --- x.grp.homs.kernels-and-projections.08 -------------------------------------------
fS = lambda p: tuple(range(3)) if sign(p) == 1 else c12
assert is_hom(fS, S3, S3)
assert image(fS, S3[0]) == H12 and not is_normal(S3, H12)
assert image(fS, A3) == {tuple(range(3))}
Vs = named["V_s"]
VsG = (list(Vs), pmul, e4)
Ns = frozenset({e4, s})
assert is_normal(VsG, Ns) and is_normal(D4, Vs) and len(D4[0]) == 2 * len(Vs)
assert w(r, s, r3) == r2s and r2s not in Ns and not is_normal(D4, Ns)
assert w(s, r3) == w(r, s)                                 # s r^3 = r s
partial("x.grp.homs.kernels-and-projections.08", "the examples in (a) and (b)")

# --- x.grp.homs.kernels-and-projections.09 -------------------------------------------
Kp = preimage(incl, incl_G, L13)
assert Kp == {tuple(range(3))}
NGK = normaliser(incl_G, Kp)
assert NGK == frozenset(incl_G[0])
NHL = normaliser(S3, L13)
assert NHL == L13 and preimage(incl, incl_G, NHL) == {tuple(range(3))}
for name, G, H, f in maps:                                      # instances of (a) and (c)
    onto = image(f, G[0]) == frozenset(H[0])
    for L in subgroups(H):
        P = preimage(f, G, L)
        inner = preimage(f, G, normaliser(H, L))
        assert inner <= normaliser(G, P), name
        if onto:
            assert inner == normaliser(G, P), name
partial("x.grp.homs.kernels-and-projections.09", "the example in (d), and instances of (a) and (c)")

# --- x.grp.homs.kernels-and-projections.10 -------------------------------------------
assert image(sign, H12) == {1, -1} and not is_normal(S3, H12) and not A3 <= H12
for name, G, H, f in maps:                                      # instances of the true statement
    ker = preimage(f, G, {H[2]})
    for A in subgroups(G):
        if ker <= A and is_normal_in(H, image(f, G[0]), image(f, A)):
            assert is_normal(G, A), name
partial("x.grp.homs.kernels-and-projections.10", "the witness, and instances of the statement")

# --- x.grp.homs.kernels-and-projections.13 -------------------------------------------
cosD = [Z4, piD(r), piD(s), piD(rs)]
U = Z4 | piD(r) | piD(s)
assert len(U) == 6 and w(r, s) not in U and not is_subgroup(D4, U)
unions = {frozenset().union(*c) for k in range(5) for c in combinations(cosD, k)}
assert len(unions) == 16
good = {X for X in unions if is_subgroup(D4, X)}
assert len(good) == 5 and good == {preimage(piD, D4, S) for S in subgroups(DQ)}
assert good == {Z4, named["<r>"], named["V_s"], named["V_rs"], named["D_4"]}
for X in unions:                                                # (b) and (c) for this N
    assert is_subgroup(D4, X) == (len(X) > 0 and is_subgroup(DQ, frozenset(C for C in cosD if C <= X)))
partial("x.grp.homs.kernels-and-projections.13", "parts (a) and (d), and (b) and (c) for this N")

# --- x.grp.homs.kernels-and-projections.14 -------------------------------------------
for n in range(1, 41):
    for a in range(1, 41):
        for b in range(1, 41):
            assert gcd(lcm(a, b), n) == lcm(gcd(a, n), gcd(b, n))
for n in range(1, 25):
    for a in range(0, 25):
        for b in range(0, 25):
            fa = {(a * k) % n for k in range(n)}
            fb = {(b * k) % n for k in range(n)}
            m = lcm(a, b) if a and b else 0
            fab = {(m * k) % n for k in range(n)}
            assert fab == fa & fb
print("ok x.grp.homs.kernels-and-projections.14 (instances only)")

# --- x.grp.homs.kernels-and-projections.15 -------------------------------------------
def preserves(G, f):
    subs = subgroups(G)
    return all(image(f, A & B) == image(f, A) & image(f, B) for A in subs for B in subs)


def lattice_form(G, f):
    ker = preimage(f, G, {f(G[2])})
    subs = subgroups(G)
    return all(setmul(G, A & B, ker) == setmul(G, A, ker) & setmul(G, B, ker) for A in subs for B in subs)


tests = {
    "V_4 onto C_2": (V4, fV, False),
    "sign on S_3": (S3, sign, False),
    "D_4 onto D_4/Z": (D4, piD, False),
    "Q_8 onto Q_8/Z": (Q8, piQ, True),
    "Z/4 onto Z/2": (zmod(4), lambda x: x % 2, True),
    "Z/6 onto Z/3": (zmod(6), lambda x: x % 3, True),
    "Z/6 onto Z/2": (zmod(6), lambda x: x % 2, True),
    "identity of S_3": (S3, lambda x: x, True),
    "trivial map on S_3": (S3, lambda x: 0, True),
    "sign on S_4": (S4, sign, False),
}
for name, (G, f, verdict) in tests.items():
    assert preserves(G, f) == verdict == lattice_form(G, f), name
# the witnesses named in the solution
assert image(sign, H12 & L13) == {1} and image(sign, H12) & image(sign, L13) == {1, -1}
A_s, A_r2s = named["<s>"], named["<r^2 s>"]
assert A_s & A_r2s == {e4} and image(piD, A_s) == image(piD, A_r2s) == {Z4, Sb}
# every subgroup of Q_8 is comparable with its centre
assert all(ZQ <= A or A <= ZQ for A in subgroups(Q8))
# Z/6 onto Z/3: the kernel {0, 3} and the subgroup {0, 2, 4} are not comparable
k6 = frozenset({0, 3}); t6 = frozenset({0, 2, 4})
assert preimage(lambda x: x % 3, zmod(6), {0}) == k6 and t6 in subgroups(zmod(6))
assert not (k6 <= t6 or t6 <= k6)
# the failures in (b) have A cap B inside K and AK = BK strictly larger than K
for G, f, A, B in ((S3, sign, H12, L13), (S4, sign, closure(S4, [cyc("(1 2)", 4)]), closure(S4, [cyc("(1 3)", 4)])),
                   (D4, piD, A_s, A_r2s)):
    ker = preimage(f, G, {f(G[2])})
    assert A & B <= ker and setmul(G, A, ker) == setmul(G, B, ker) and ker < setmul(G, A, ker)
    assert image(f, A & B) != image(f, A) & image(f, B)
# the dual remark: f^-1(LM) = f^-1(L) f^-1(M) for L, M inside im f (instances)
for name, G, H, f in maps:
    imG = image(f, G[0])
    subsH = [L for L in subgroups(H) if L <= imG]
    for L in subsH:
        for M in subsH:
            assert preimage(f, G, setmul(H, L, M)) == setmul(G, preimage(f, G, L), preimage(f, G, M)), name
partial("x.grp.homs.kernels-and-projections.15", "part (b), the witnesses, and instances of the remarks")
