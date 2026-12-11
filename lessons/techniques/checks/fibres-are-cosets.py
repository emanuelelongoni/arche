"""Checks of the concrete claims in lessons/techniques/fibres-are-cosets.md.

Run from the repository root:
    python3 lessons/techniques/checks/fibres-are-cosets.py
Plain Python; no packages are needed.

Conventions. A permutation of 1..n is stored as a tuple p on 0..n-1 with p[i] the image
of i, and pmul(p, q) is "p after q": the lesson's product pq, composed right to left.
A 2 x 2 matrix over F_p with rows (a, b) and (c, d) is the tuple (a, b, c, d).
Every count is made by brute force (listing elements, fibres, cosets); none uses the
formulas that the lesson derives, so the script tests their conclusions.
"""
from collections import Counter
from itertools import permutations, product
from math import factorial, gcd


def done(unit):
    print("ok", unit)


# --- permutations ---------------------------------------------------------------------
def perm(n, *cycles, base=1):
    """The permutation of base..base+n-1 with the given cycles."""
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - base] = c[(i + 1) % len(c)] - base
    return tuple(p)


def pmul(p, q):
    return tuple(p[i] for i in q)


def pinv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


def ident(n):
    return tuple(range(n))


def sym(n):
    return list(permutations(range(n)))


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
        if length % 2 == 0:
            s = -s
    return s


def alt(n):
    return [p for p in sym(n) if sign(p) == 1]


def order(p):
    k, q = 1, p
    while q != ident(len(p)):
        q = pmul(p, q)
        k += 1
    return k


def conj(g, x):
    return pmul(pmul(g, x), pinv(g))


def generated(gens, mul, e):
    S = {e}
    frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in S:
                    S.add(y)
                    new.append(y)
        frontier = new
    return S


def left_coset(g, H, mul):
    return frozenset(mul(g, h) for h in H)


def right_coset(H, g, mul):
    return frozenset(mul(h, g) for h in H)


# --- every group of order less than 6, by brute force over multiplication tables --------
def groups_of_order(n):
    """All associative tables on 0..n-1 with identity 0 and inverses (Latin squares)."""
    out = []
    T = [[None] * n for _ in range(n)]
    for i in range(n):
        T[0][i] = i
        T[i][0] = i
    cells = [(i, j) for i in range(1, n) for j in range(1, n)]

    def fill(k):
        if k == len(cells):
            if all(T[T[a][b]][x] == T[a][T[b][x]] for a in range(n) for b in range(n) for x in range(n)):
                out.append([row[:] for row in T])
            return
        i, j = cells[k]
        for v in range(n):
            if v in T[i][:j] or v in [T[r][j] for r in range(i)]:
                continue
            T[i][j] = v
            fill(k + 1)
            T[i][j] = None

    fill(0)
    return out


# --- 2 x 2 matrices over F_p ----------------------------------------------------------
def mmul(A, B, p):
    a, b, c, d = A
    e, f, g, h = B
    return ((a * e + b * g) % p, (a * f + b * h) % p, (c * e + d * g) % p, (c * f + d * h) % p)


def det(A, p):
    a, b, c, d = A
    return (a * d - b * c) % p


def gl2(p):
    return [A for A in product(range(p), repeat=4) if det(A, p) != 0]


def scal(a, p, A):
    return tuple((a * x) % p for x in A)


def squares(p):
    return {(x * x) % p for x in range(1, p)}


# ======================================================================================
# Three problems first (not units; checked all the same)

# Problem 1: 2 x 2 matrices over F_5 with determinant 3.
G5 = gl2(5)
assert len(G5) == 480
counts = Counter(det(A, 5) for A in G5)
assert all(counts[d] == 120 for d in range(1, 5))
SL5 = [A for A in G5 if det(A, 5) == 1]
assert len(SL5) == 120
D3 = (3, 0, 0, 1)
assert {mmul(D3, S, 5) for S in SL5} == {A for A in G5 if det(A, 5) == 3}
done("Problem 1: 120 matrices of determinant 3 over F_5, the coset diag(3,1) SL_2(F_5)")

# Problem 2: sigma c sigma^{-1} = c^2 in the permutations of 0..6.
c = perm(7, (0, 1, 2, 3, 4, 5, 6), base=0)
c2 = pmul(c, c)
S7 = sym(7)
sols = {s for s in S7 if conj(s, c) == c2}
affine = {tuple((2 * x + b) % 7 for x in range(7)) for b in range(7)}
assert sols == affine and len(sols) == 7
cent = {s for s in S7 if conj(s, c) == c}
assert cent == generated([c], pmul, ident(7)) and len(cent) == 7
assert sum(1 for s in S7 if order(s) == 7 and all(s[i] != i for i in range(7))) == 720
sig = tuple((2 * x) % 7 for x in range(7))
assert sols == left_coset(sig, cent, pmul)
# sigma c^k is x -> 2x + 2k
for k in range(7):
    ck = generated([c], pmul, ident(7))
    assert pmul(sig, [q for q in ck if q[0] == k][0]) == tuple((2 * x + 2 * k) % 7 for x in range(7))
# <c> is not normal: S_7 has 720 seven-cycles, 6 in each subgroup of order 7, so 120 such subgroups
subs7 = {frozenset(generated([q], pmul, ident(7))) for q in S7 if order(q) == 7}
assert len(subs7) == 120
# <c> is not normal, shown directly: (0 1) c (0 1)^{-1} = (1 0 2 3 4 5 6) is not a power of c
t01 = perm(7, (0, 1), base=0)
cc = conj(t01, c)
assert cc == perm(7, (1, 0, 2, 3, 4, 5, 6), base=0) and cc[1] == 0 and cc[0] == 2
assert cc not in cent
# every element of order 7 in S_7 is a 7-cycle (moves every point), and all 120 subgroups are conjugate to <c>
assert all(all(q[i] != i for i in range(7)) for q in S7 if order(q) == 7)
assert {frozenset(conj(x, q) for q in cent) for x in S7} == subs7
done("Problem 2: seven solutions x -> 2x + b, a coset of <c>")

# Problem 3: x^2 = 4 mod 35.
sol = [x for x in range(35) if (x * x) % 35 == 4]
assert sol == [2, 12, 23, 33]
assert all(gcd(x, 35) == 1 for x in sol)
K = [x for x in range(35) if (x * x) % 35 == 1]
assert K == [1, 6, 29, 34]
assert sorted((2 * k) % 35 for k in K) == sol
U = [x for x in range(35) if gcd(x, 35) == 1]
assert len(U) == 24 and len({(x * x) % 35 for x in U}) == 6
assert [x for x in range(35) if x % 7 in (1, 6) and x % 5 in (1, 4)] == K
done("Problem 3: x^2 = 4 mod 35 has the four solutions 2, 12, 23, 33 = 2K")

# ======================================================================================
# Worked instances

# eg-sign-halves-the-symmetric-group
for n in range(2, 7):
    Sn = sym(n)
    An = [p for p in Sn if sign(p) == 1]
    odd = {p for p in Sn if sign(p) == -1}
    assert len(An) == factorial(n) // 2
    t = perm(n, (1, 2))
    assert odd == left_coset(t, An, pmul)
    # sign is a homomorphism (spot check on S_4, all pairs)
    if n == 4:
        assert all(sign(pmul(p, q)) == sign(p) * sign(q) for p in Sn for q in Sn)
assert pmul(perm(3, (1, 2)), perm(3, (1, 2, 3))) == perm(3, (2, 3))
assert pmul(perm(3, (1, 2)), perm(3, (1, 3, 2))) == perm(3, (1, 3))
done("tech.fibres-are-cosets.eg-sign-halves-the-symmetric-group")

# eg-matrices-behind-a-projective-group
G7 = gl2(7)
assert len(G7) == 2016
Z7 = [A for A in G7 if all(mmul(A, B, 7) == mmul(B, A, 7) for B in [(1, 1, 0, 1), (1, 0, 1, 1)])]
assert sorted(Z7) == sorted((a, 0, 0, a) for a in range(1, 7))
SL7 = [A for A in G7 if det(A, 7) == 1]
assert len(SL7) == 336
ZSL7 = [A for A in SL7 if all(mmul(A, B, 7) == mmul(B, A, 7) for B in [(1, 1, 0, 1), (1, 0, 1, 1)])]
assert sorted(ZSL7) == [(1, 0, 0, 1), (6, 0, 0, 6)]
pgl_classes = {frozenset(scal(a, 7, A) for a in range(1, 7)) for A in G7}
assert len(pgl_classes) == 336 and all(len(C) == 6 for C in pgl_classes)
psl_classes = {frozenset(scal(a, 7, A) for a in (1, 6)) for A in SL7}
assert len(psl_classes) == 168 and all(len(C) == 2 for C in psl_classes)
done("tech.fibres-are-cosets.eg-matrices-behind-a-projective-group")

# eg-three-pairings
S4 = sym(4)


def pairing_image(g, P):
    return frozenset(frozenset(g[x] for x in pair) for pair in P)


P1 = frozenset([frozenset([0, 1]), frozenset([2, 3])])
P2 = frozenset([frozenset([0, 2]), frozenset([1, 3])])
P3 = frozenset([frozenset([0, 3]), frozenset([1, 2])])
assert {pairing_image(g, P1) for g in S4} == {P1, P2, P3}
D = [g for g in S4 if pairing_image(g, P1) == P1]
Dexp = {ident(4), perm(4, (1, 2)), perm(4, (3, 4)), perm(4, (1, 2), (3, 4)), perm(4, (1, 3), (2, 4)),
        perm(4, (1, 4), (2, 3)), perm(4, (1, 3, 2, 4)), perm(4, (1, 4, 2, 3))}
assert set(D) == Dexp and len(D) == 8
h = perm(4, (2, 3))
assert pairing_image(h, P1) == P2
assert pairing_image(perm(4, (2, 4)), P1) == P3
assert sum(1 for g in S4 if pairing_image(g, P1) == P3) == 8
carry = {g for g in S4 if pairing_image(g, P1) == P2}
assert carry == left_coset(h, D, pmul) and len(carry) == 8
kernel = {g for g in S4 if all(pairing_image(g, P) == P for P in (P1, P2, P3))}
V4 = {ident(4), perm(4, (1, 2), (3, 4)), perm(4, (1, 3), (2, 4)), perm(4, (1, 4), (2, 3))}
assert kernel == V4
# fibres of the homomorphism S_4 -> Sym{P1,P2,P3} are the cosets of V4
labels = [P1, P2, P3]


def act_perm(g):
    return tuple(labels.index(pairing_image(g, P)) for P in labels)


fib = {}
for g in S4:
    fib.setdefault(act_perm(g), set()).add(g)
assert len(fib) == 6 and all(len(F) == 4 for F in fib.values())
assert all(F == left_coset(next(iter(F)), V4, pmul) for F in fib.values())
assert all(act_perm(pmul(a, b)) == pmul(act_perm(a), act_perm(b)) for a in S4 for b in S4)
done("tech.fibres-are-cosets.eg-three-pairings")

# eg-a-product-set-in-a4
A4 = alt(4)
H = generated([perm(4, (1, 2, 3))], pmul, ident(4))
Kg = generated([perm(4, (1, 2, 4))], pmul, ident(4))
assert len(H) == 3 and len(Kg) == 3 and H & Kg == {ident(4)}
HK = {pmul(a, b) for a in H for b in Kg}
assert len(HK) == 9 and HK <= set(A4)
assert not all(pmul(a, b) in HK for a in HK for b in HK)
assert {pmul(a, pinv(b)) for a in H for b in Kg} == HK
stab = [(a, b) for a in H for b in Kg if pmul(pmul(a, ident(4)), pinv(b)) == ident(4)]
assert stab == [(ident(4), ident(4))]
assert len(generated([perm(4, (1, 2, 3)), perm(4, (1, 2, 4))], pmul, ident(4))) == 12
# H \cap K is not K: (1 2 4) lies in K and moves 4, while every element of H fixes 4
assert perm(4, (1, 2, 4)) in Kg and perm(4, (1, 2, 4))[3] != 3
assert all(a[3] == 3 for a in H)
done("tech.fibres-are-cosets.eg-a-product-set-in-a4")

# eg-commutators-with-a-fixed-element
g = perm(4, (1, 2))
vals = Counter(pmul(pmul(pmul(x, g), pinv(x)), pinv(g)) for x in S4)
expected = {ident(4), perm(4, (1, 2), (3, 4)), perm(4, (1, 2, 3)), perm(4, (1, 2, 4)), perm(4, (1, 3, 2)),
            perm(4, (1, 4, 2))}
assert set(vals) == expected and all(v == 4 for v in vals.values())
C = {x for x in S4 if pmul(x, g) == pmul(g, x)}
assert len(C) == 4
for v in vals:
    F = {x for x in S4 if pmul(pmul(pmul(x, g), pinv(x)), pinv(g)) == v}
    assert F == left_coset(next(iter(F)), C, pmul)
assert pmul(perm(4, (1, 3)), g) == perm(4, (1, 2, 3))
assert pmul(perm(4, (1, 4)), g) == perm(4, (1, 2, 4))
assert pmul(perm(4, (2, 3)), g) == perm(4, (1, 3, 2))
assert pmul(perm(4, (2, 4)), g) == perm(4, (1, 4, 2))
# the general claim, on S_3 and D_4-in-S_4 and A_4, for every g
for Gr in (sym(3), A4, S4):
    for gg in Gr:
        Cg = {x for x in Gr if pmul(x, gg) == pmul(gg, x)}
        vals = Counter(pmul(pmul(pmul(x, gg), pinv(x)), pinv(gg)) for x in Gr)
        cls = {conj(x, gg) for x in Gr}
        assert len(vals) == len(cls) == len(Gr) // len(Cg) and set(vals.values()) == {len(Cg)}
S3 = sym(3)
g3 = perm(3, (1, 2, 3))
vals3 = Counter(pmul(pmul(pmul(x, g3), pinv(x)), pinv(g3)) for x in S3)
assert vals3 == Counter({ident(3): 3, g3: 3})
done("tech.fibres-are-cosets.eg-commutators-with-a-fixed-element")

# ======================================================================================
# Where it fails

# false-squaring-has-equal-fibres
sq = Counter(pmul(x, x) for x in S3)
assert sq == Counter({ident(3): 4, perm(3, (1, 3, 2)): 1, perm(3, (1, 2, 3)): 1})
# no smaller witness: every group of order < 6 (every multiplication table, so C_4 and V_4 both
# appear at order 4) is abelian, and squaring has equal non-empty fibres in each
small_groups = {n: groups_of_order(n) for n in range(1, 6)}
for n, tables in small_groups.items():
    assert tables
    for T in tables:
        assert all(T[a][b] == T[b][a] for a in range(n) for b in range(n))
        cnt = Counter(T[x][x] for x in range(n))
        assert len(set(cnt.values())) == 1
# V_4 explicitly, as pairs mod 2: every element squares to e, one fibre of size 4
V4pairs = [(a, b) for a in range(2) for b in range(2)]
assert Counter(((2 * a) % 2, (2 * b) % 2) for a, b in V4pairs) == Counter({(0, 0): 4})
# and order 4 has exactly the two groups C_4 (an element of order 4) and V_4 (none), up to relabelling
assert {any(T[T[x][x]][T[x][x]] == 0 and T[x][x] != 0 for x in range(4)) for T in small_groups[4]} == {True, False}
assert pmul(perm(3, (1, 2)), perm(3, (1, 3))) == perm(3, (1, 3, 2))
assert not all(pmul(a, b) in {x for x in S3 if pmul(x, x) == ident(3)} for a in S3 for b in S3
               if pmul(a, a) == ident(3) and pmul(b, b) == ident(3))
done("tech.fibres-are-cosets.false-squaring-has-equal-fibres")

# false-a-right-coset-of-the-stabiliser
G1 = {x for x in S3 if x[0] == 0}
G2 = {x for x in S3 if x[1] == 1}
assert G1 == {ident(3), perm(3, (2, 3))}
carry12 = {x for x in S3 if x[0] == 1}
assert carry12 == {perm(3, (1, 2)), perm(3, (1, 2, 3))}
assert carry12 == left_coset(perm(3, (1, 2)), G1, pmul)
assert right_coset(G1, perm(3, (1, 2)), pmul) == {perm(3, (1, 2)), perm(3, (1, 3, 2))}
assert all(carry12 != right_coset(G1, x, pmul) for x in S3)
assert carry12 == right_coset(G2, perm(3, (1, 2)), pmul)
assert pmul(perm(3, (2, 3)), perm(3, (1, 2))) == perm(3, (1, 3, 2))
assert pmul(perm(3, (1, 2)), perm(3, (2, 3))) == perm(3, (1, 2, 3))
assert pmul(perm(3, (1, 3)), perm(3, (1, 2))) == perm(3, (1, 2, 3))
# h G_x = G_y h in the witness
assert left_coset(perm(3, (1, 2)), G1, pmul) == right_coset(G2, perm(3, (1, 2)), pmul)
# no smaller witness: every group of order < 6 is abelian (asserted above), so its left and right cosets agree
for n, tables in small_groups.items():
    for T in tables:
        for Hs in ({frozenset([0])} | {frozenset(range(n))} | {frozenset(generated([x], lambda a, b: T[a][b], 0)) for x in range(n)}):
            assert all(frozenset(T[g][h_] for h_ in Hs) == frozenset(T[h_][g] for h_ in Hs) for g in range(n))
assert len(S3) == 6 and pmul(perm(3, (1, 2)), perm(3, (2, 3))) != pmul(perm(3, (2, 3)), perm(3, (1, 2)))
done("tech.fibres-are-cosets.false-a-right-coset-of-the-stabiliser")

# false-every-fibre-is-non-empty
assert [x for x in range(2) if (2 * x) % 2 == 1] == []
assert [x for x in range(2) if (2 * x) % 2 == 0] == [0, 1]
assert Counter((2 * x) % 4 for x in range(4)) == Counter({0: 2, 2: 2})
done("tech.fibres-are-cosets.false-every-fibre-is-non-empty")

# ======================================================================================
# Near techniques (not units)
S5 = sym(5)
ords = Counter(order(p) for p in S5)
assert ords[5] == 24 and ords[3] == 20 and ords[2] == 25
assert ords[5] % 4 == 0 and ords[3] % 2 == 0
# the 4 generators of a subgroup of order 5 are not a coset of any subgroup of S_5 of order 4
c5 = perm(5, (1, 2, 3, 4, 5))
gens5 = {c5, pmul(c5, c5), pmul(c5, pmul(c5, c5)), pinv(c5)}
assert len(gens5) == 4
assert pmul(pinv(c5), c5) == ident(5)
# a coset of a subgroup of order 4 containing x is x*L with L = x^{-1} * (the set); check it is not a subgroup
x0 = next(iter(gens5))
Lset = {pmul(pinv(x0), y) for y in gens5}
assert not all(pmul(a, b) in Lset for a in Lset for b in Lset)
# the lesson's argument: X^{-1} X and X X^{-1} are all of <c5>, with 5 elements, not 4
C5 = generated([c5], pmul, ident(5))
assert len(C5) == 5
assert {pmul(pinv(a), b) for a in gens5 for b in gens5} == C5
assert {pmul(a, pinv(b)) for a in gens5 for b in gens5} == C5
# directly: no left or right coset of a subgroup of order 4 of S_5 is the set X
subs4 = set()
for a in S5:
    for b in S5:
        Sg = frozenset(generated([a, b], pmul, ident(5)))
        if len(Sg) == 4:
            subs4.add(Sg)
assert subs4
assert all(left_coset(x, L, pmul) != gens5 and right_coset(L, x, pmul) != gens5 for L in subs4 for x in gens5)
# the bijection x^k -> y^k between the pieces of two subgroups of order 5
c5b = perm(5, (1, 3, 2, 4, 5))
assert generated([c5b], pmul, ident(5)) != C5
def pw(x, k):
    q = ident(len(x))
    for _ in range(k):
        q = pmul(x, q)
    return q


bij = {pw(c5, k): pw(c5b, k) for k in range(1, 5)}
assert set(bij) == gens5 and len(set(bij.values())) == 4
assert set(bij.values()) == {q for q in generated([c5b], pmul, ident(5)) if order(q) == 5}
# the general claim: the exponents j - i with 1 <= i, j <= p - 1 cover every residue mod p
# exactly when p >= 3; for p = 2 they give only 0
for p in (2, 3, 5, 7, 11, 13):
    diffs = {(j - i) % p for i in range(1, p) for j in range(1, p)}
    assert len(diffs) == (1 if p == 2 else p)
# and in groups: the piece <x> minus e of an element x of prime order p, for p = 2, 3, 5, 7 in S_7
for cyc, p in (((1, 2), 2), ((1, 2, 3), 3), ((1, 2, 3, 4, 5), 5), ((1, 2, 3, 4, 5, 6, 7), 7)):
    xx = perm(7, cyc)
    Cx = generated([xx], pmul, ident(7))
    assert len(Cx) == p
    Xp = Cx - {ident(7)}
    LL = {pmul(pinv(a), b) for a in Xp for b in Xp}
    RR = {pmul(a, pinv(b)) for a in Xp for b in Xp}
    if p == 2:
        assert Xp == {xx} and LL == RR == {ident(7)}  # a coset of {e}
    else:
        assert LL == RR == Cx and len(LL) == p != len(Xp)
# for p = 3, directly: the piece of <(1 2 3)> is no left or right coset of a subgroup of order 2 of S_4
S4all = sym(4)
X3 = {perm(4, (1, 2, 3)), perm(4, (1, 3, 2))}
subs2 = {frozenset({ident(4), t}) for t in S4all if order(t) == 2}
assert all(left_coset(x, L, pmul) != X3 and right_coset(L, x, pmul) != X3 for L in subs2 for x in X3)
# tetrahedron: rotation group A_4 on vertices; 3 elements carry vertex 1 to vertex 2
assert {p for p in A4 if p[0] == 1} == {perm(4, (1, 2), (3, 4)), perm(4, (1, 2, 3)), perm(4, (1, 2, 4))}
assert len([p for p in A4 if p[0] == 0]) == 3
assert len(G5) // len(SL5) == 4
done("Near techniques: counts in S_5, the tetrahedron and GL_2(F_5)")

# ======================================================================================
# Exercises

# 01: 9x = 6 and 9x = 5 in Z/24
assert [x for x in range(24) if (9 * x) % 24 == 6] == [6, 14, 22]
assert [x for x in range(24) if (9 * x) % 24 == 5] == []
assert [x for x in range(24) if (9 * x) % 24 == 0] == [0, 8, 16]
assert sorted({(9 * x) % 24 for x in range(24)}) == list(range(0, 24, 3))
done("x.tech.fibres-are-cosets.01")

# 02: D_5 as permutations of the vertices 0..4: r: i -> i+1, s: i -> -i
r = tuple((i + 1) % 5 for i in range(5))
s = tuple((-i) % 5 for i in range(5))
D5 = generated([r, s], pmul, ident(5))
assert len(D5) == 10 and pmul(pmul(s, r), s) == pinv(r)


def rp(k):
    q = ident(5)
    for _ in range(k % 5):
        q = pmul(r, q)
    return q


rs = pmul(r, s)
found = {x for x in D5 if conj(x, s) == rs}
assert found == {rp(3), pmul(rp(3), s)}
assert {x for x in D5 if pmul(x, s) == pmul(s, x)} == {ident(5), s}
done("x.tech.fibres-are-cosets.02")

# 03: square determinants in GL_2(F_7)
assert squares(7) == {1, 2, 4}
nsq = sum(1 for A in G7 if det(A, 7) in squares(7))
assert nsq == 1008 and 2 * nsq == len(G7)
done("x.tech.fibres-are-cosets.03")

# 04: traces in GL_2(F_3)
G3 = gl2(3)
assert len(G3) == 48
tr = Counter((A[0] + A[3]) % 3 for A in G3)
assert tr == Counter({0: 18, 1: 15, 2: 15})
assert sum(1 for A in product(range(3), repeat=4) if (A[0] + A[3]) % 3 == 0 and det(A, 3) == 0) == 9
assert sum(1 for A in product(range(3), repeat=4) if (A[0] + A[3]) % 3 == 1 and det(A, 3) == 0) == 12
assert all(det(scal(2, 3, A), 3) == det(A, 3) for A in G3)
# A -> -A maps GL_2(F_3) into itself, is its own inverse, and swaps traces 1 and 2
assert all(scal(2, 3, A) in set(G3) and scal(2, 3, scal(2, 3, A)) == A for A in G3)
assert all((scal(2, 3, A)[0] + scal(2, 3, A)[3]) % 3 == (-(A[0] + A[3])) % 3 for A in G3)
# the trace of a product is not determined by the traces of the factors
I3 = (1, 0, 0, 1)
Aw, Bw = (1, 1, 0, 1), (1, 0, 1, 1)
assert all(M in set(G3) for M in (I3, Aw, Bw))
assert (I3[0] + I3[3]) % 3 == 2 and (Aw[0] + Aw[3]) % 3 == 2 and (Bw[0] + Bw[3]) % 3 == 2
assert mmul(I3, I3, 3) == I3
assert mmul(Aw, Bw, 3) == (2, 1, 1, 1) and (2 + 1) % 3 == 0
# over F_3, every pair of factor traces occurs with all three product traces
seen_tr = {}
for A in G3:
    for B in G3:
        P = mmul(A, B, 3)
        seen_tr.setdefault(((A[0] + A[3]) % 3, (B[0] + B[3]) % 3), set()).add((P[0] + P[3]) % 3)
assert len(seen_tr) == 9 and all(v == {0, 1, 2} for v in seen_tr.values())
done("x.tech.fibres-are-cosets.04")

# 05: squaring injective implies odd order (checked on small groups of each kind)
for n in range(1, 13):
    inj = len({(2 * x) % n for x in range(n)}) == n
    assert inj == (n % 2 == 1)
for Gr in (S3, A4, S4, list(D5)):
    assert len({pmul(x, x) for x in Gr}) < len(Gr)
# a group of odd order: the non-abelian group of order 21 as maps x -> a x + b of F_7 with a in {1,2,4}
F21 = [(a, b) for a in (1, 2, 4) for b in range(7)]


def m21(u, v):
    return ((u[0] * v[0]) % 7, (u[0] * v[1] + u[1]) % 7)


assert len({m21(x, x) for x in F21}) == 21
done("x.tech.fibres-are-cosets.05")

# 06: f: C_3 -> C_2 with f(e) = e and f(g^{-1}) = f(g)^{-1}
f = {0: 0, 1: 1, 2: 1}
assert f[0] == 0 and all(f[(-x) % 3] == (-f[x]) % 2 for x in range(3))
assert sorted(Counter(f.values()).values()) == [1, 2]
# f is not a homomorphism: f(a a) = b while f(a) f(a) = e
assert f[(1 + 1) % 3] == 1 and (f[1] + f[1]) % 2 == 0
# order 1: one fibre
assert len(Counter({0: 0}.values())) == 1
# order 2: every such map has equal fibres
for fa in (0, 1):
    fm = {0: 0, 1: fa}
    assert len(set(Counter(fm.values()).values())) == 1
done("x.tech.fibres-are-cosets.06")

# 07: a group of order 24 transitive on 6 points: transporters have 4 elements.
# Instance: S_4 acting on the 6 two-element subsets of {1,2,3,4}.
subsets = [frozenset(p) for p in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]]
for X in subsets:
    for Y in subsets:
        assert sum(1 for g in S4 if frozenset(g[i] for i in X) == Y) == 4
done("x.tech.fibres-are-cosets.07")

# 08: rotation group of the icosahedron has order 60
phi = (1 + 5 ** 0.5) / 2
V = []
for s1 in (1, -1):
    for s2 in (1, -1):
        V += [(0, s1, s2 * phi), (s1, s2 * phi, 0), (s2 * phi, 0, s1)]
assert len(V) == 12


def close(u, v):
    return all(abs(a - b) < 1e-9 for a, b in zip(u, v))


def vidx(u):
    m = [i for i, v in enumerate(V) if close(u, v)]
    return m[0] if m else None


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


edge2 = min(dot((a - b, c - d, e - f_), (a - b, c - d, e - f_)) for (a, c, e), (b, d, f_) in
            [(V[0], V[j]) for j in range(1, 12)])
adj = [(i, j) for i in range(12) for j in range(12) if i != j and
       abs(dot(tuple(a - b for a, b in zip(V[i], V[j])), tuple(a - b for a, b in zip(V[i], V[j]))) - edge2) < 1e-9]
assert all(sum(1 for (i, j) in adj if i == k) == 5 for k in range(12))


def solve3(M, y):
    # solve M x = y for 3x3 M by Cramer
    def d3(A):
        return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
                + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))
    dm = d3(M)
    out = []
    for k in range(3):
        A = [list(row) for row in M]
        for i in range(3):
            A[i][k] = y[i]
        out.append(d3(A) / dm)
    return out


rot_perms = set()
v0, w0 = V[adj[0][0]], V[adj[0][1]]
B0 = [v0, w0, cross(v0, w0)]  # columns
Mb = [[B0[j][i] for j in range(3)] for i in range(3)]
for (i, j) in adj:
    v1, w1 = V[i], V[j]
    B1 = [v1, w1, cross(v1, w1)]
    # R with R B0 = B1: rows of R solve Mb^T r = (row of B1)
    MbT = [[Mb[j][i] for j in range(3)] for i in range(3)]
    R = [solve3(MbT, [B1[k][row] for k in range(3)]) for row in range(3)]
    img = [vidx(tuple(dot(R[row], u) for row in range(3))) for u in V]
    if None not in img and len(set(img)) == 12:
        rot_perms.add(tuple(img))
assert len(rot_perms) == 60
assert len([q for q in rot_perms if q[0] == 0]) == 5
assert {q[0] for q in rot_perms} == set(range(12))
# (b): for every pair of vertices v, w exactly 5 rotations carry v to w, a left coset of the stabiliser
for vv in range(12):
    Rv = {q for q in rot_perms if q[vv] == vv}
    assert len(Rv) == 5
    for ww in range(12):
        carry_vw = {q for q in rot_perms if q[vv] == ww}
        assert len(carry_vw) == 5
        hq = next(iter(carry_vw))
        assert carry_vw == {tuple(hq[q[i]] for i in range(12)) for q in Rv}
done("x.tech.fibres-are-cosets.08")

# 09: B -> (a, d) is a homomorphism with kernel the unitriangular matrices (spot check over F_5)
B5 = [A for A in G5 if A[2] == 0]
assert all((mmul(X, Y, 5)[0], mmul(X, Y, 5)[3]) == ((X[0] * Y[0]) % 5, (X[3] * Y[3]) % 5) for X in B5 for Y in B5)
assert len([A for A in B5 if A[0] == 1 and A[3] == 1]) == 5
done("x.tech.fibres-are-cosets.09 (instance over F_5 only)")

# 10: number of conjugates of a subgroup equals the index of its normaliser (instances)
for Gr, gens in ((S4, [perm(4, (1, 2))]), (S4, [perm(4, (1, 2, 3, 4))]), (A4, [perm(4, (1, 2, 3))]),
                 (S4, [perm(4, (1, 2, 3)), perm(4, (1, 2))])):
    Hs = frozenset(generated(gens, pmul, ident(4)))
    conjs = {frozenset(conj(x, hh) for hh in Hs) for x in Gr}
    N = [x for x in Gr if frozenset(conj(x, hh) for hh in Hs) == Hs]
    assert len(conjs) * len(N) == len(Gr)
    for x in Gr:
        Kx = frozenset(conj(x, hh) for hh in Hs)
        assert {y for y in Gr if frozenset(conj(y, hh) for hh in Hs) == Kx} == left_coset(x, N, pmul)
done("x.tech.fibres-are-cosets.10 (instances in S_4 and A_4)")

# 11: index-two subgroups are normal (instances), and decoy G: an index-two subgroup of an infinite group exists
for Gr, Hs in ((S4, set(A4)), (sym(3), set(alt(3))), (list(D5), generated([r], pmul, ident(5)))):
    assert 2 * len(Hs) == len(Gr)
    assert all(left_coset(x, Hs, pmul) == right_coset(Hs, x, pmul) for x in Gr)
# decoy G: in Z/4 the subgroup {0, 2} has index 2 and 1 has order 4
assert {(2 * x) % 4 for x in range(4)} == {0, 2} and [k for k in range(1, 5) if (k * 1) % 4 == 0] == [4]
done("x.tech.fibres-are-cosets.11 (instances only)")

# 12: A in GL_2(F_5) with A (1,1)^T = (1,1)^T and det A = 2
v = (1, 1)


def app(A, u, p):
    return ((A[0] * u[0] + A[1] * u[1]) % p, (A[2] * u[0] + A[3] * u[1]) % p)


St = [A for A in G5 if app(A, v, 5) == v]
assert len(St) == 20
assert Counter(det(A, 5) for A in St) == Counter({1: 5, 2: 5, 3: 5, 4: 5})
assert sum(1 for A in G5 if app(A, v, 5) == v and det(A, 5) == 2) == 5
assert len({app(A, v, 5) for A in G5}) == 24
# the matrix fixing v = (1,1) and scaling w = (0,1) by d has determinant d
for d in range(1, 5):
    A = (1, 0, (1 - d) % 5, d)
    assert app(A, v, 5) == v and app(A, (0, 1), 5) == (0, d) and det(A, 5) == d
# general claim for q = 2, 3, 5, 7: each (v, d) gives q matrices
for q in (2, 3, 5, 7):
    Gq = gl2(q)
    for u in [(1, 0), (1, 1)]:
        cnt = Counter(det(A, q) for A in Gq if app(A, u, q) == u)
        assert set(cnt) == set(range(1, q)) and set(cnt.values()) == {q}
done("x.tech.fibres-are-cosets.12")

# 13: a group of order 25 acting on 11 points fixes a point: no orbit of size 25 fits, and 11 is not a sum of 5s
assert 25 > 11 and all(11 - 5 * a != 0 for a in range(3))
assert 11 % 5 == 1
done("x.tech.fibres-are-cosets.13")

# 14: N normal, gcd(|N|, [G:N]) = 1: N is the only subgroup of its order. Instances: the subgroup of
# order 3 in S_3, of order 5 in D_5, of order 7 in the group of order 21, and V_4 in A_4.
def subgroups_of_order(Gr, mul, e, k, gens_pool):
    found = set()
    for a in gens_pool:
        for b in gens_pool:
            Sg = frozenset(generated([a, b], mul, e))
            if len(Sg) == k:
                found.add(Sg)
    return found


assert len(subgroups_of_order(S3, pmul, ident(3), 3, S3)) == 1
assert len(subgroups_of_order(list(D5), pmul, ident(5), 5, list(D5))) == 1
assert len(subgroups_of_order(F21, m21, (1, 0), 7, F21)) == 1
assert len(subgroups_of_order(A4, pmul, ident(4), 4, A4)) == 1  # V_4: order 4, index 3, coprime
done("x.tech.fibres-are-cosets.14 (instances only)")

# 15: no group is the union of the conjugates of a proper subgroup (instances in S_4 and A_4)
for Gr in (S4, A4, S3):
    seen = set()
    for a in Gr:
        for b in Gr:
            Hs = frozenset(generated([a, b], pmul, ident(len(a))))
            if Hs in seen or len(Hs) == len(Gr):
                continue
            seen.add(Hs)
            union = {conj(x, hh) for x in Gr for hh in Hs}
            assert len(union) < len(Gr)
            nconj = len({frozenset(conj(x, hh) for hh in Hs) for x in Gr})
            m = len(Gr) // len(Hs)
            assert len(union) <= nconj * (len(Hs) - 1) + 1 <= len(Gr) - m + 1
done("x.tech.fibres-are-cosets.15 (instances only)")

# 16: image of SL_2(F_p) in PGL_2(F_p)
for p, (sl, img, pgl) in {2: (6, 6, 6), 3: (24, 12, 24), 5: (120, 60, 120), 11: (1320, 660, 1320)}.items():
    Gp = gl2(p)
    SLp = [A for A in Gp if det(A, p) == 1]
    assert len(SLp) == sl == p * (p * p - 1)
    cls = {frozenset(scal(a, p, A) for a in range(1, p)) for A in Gp}
    assert len(cls) == pgl
    imgs = {frozenset(scal(a, p, A) for a in range(1, p)) for A in SLp}
    assert len(imgs) == img
    assert len(cls) // len(imgs) == gcd(2, p - 1)
    if p in (3, 5, 11):
        sq = squares(p)
        for C in cls:
            A = next(iter(C))
            assert (C in imgs) == (det(A, p) in sq)
        assert len(sq) == (p - 1) // 2
        assert [a for a in range(1, p) if (a * a) % p == 1] == [1, p - 1]
done("x.tech.fibres-are-cosets.16 (p = 2, 3, 5, 11)")

print("all checks passed")
