"""Checks of the concrete claims in 07-quaternion-group.md.

Run from the cluster directory: python3 checks/q8.py
Plain Python, no sympy. Matrices are 2 x 2 tuples (a, b, c, d) meaning [[a, b], [c, d]], with
Gaussian-integer or mod-3 entries, so every product is exact. Permutations are tuples p with
p[i] the image of i, points numbered from 0; they compose right to left as in the lesson:
compose(s, t)[i] = s[t[i]], that is (st)(i) = s(t(i)).
"""
from itertools import combinations, permutations, product


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------- generic finite-group helpers
def mmul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def neg(x):
    return tuple(-t for t in x)


def closure(gens, mul, e):
    elts = {e}
    frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in elts:
                    elts.add(y)
                    new.append(y)
        frontier = new
    return frozenset(elts)


def order(x, mul, e):
    n, y = 1, x
    while y != e:
        y = mul(y, x)
        n += 1
    return n


def inverse(x, elts, mul, e):
    return next(y for y in elts if mul(x, y) == e)


def all_subgroups(elts, mul, e, max_gens=3):
    subs = set()
    elts = list(elts)
    for k in range(0, max_gens + 1):
        for gens in combinations(elts, k):
            subs.add(closure(gens, mul, e))
    return subs


def is_normal(H, elts, mul, e):
    return all(mul(mul(g, h), inverse(g, elts, mul, e)) in H for g in elts for h in H)


def classes(elts, mul, e):
    out = []
    seen = set()
    for x in elts:
        if x in seen:
            continue
        c = frozenset(mul(mul(g, x), inverse(g, elts, mul, e)) for g in elts)
        seen |= c
        out.append(c)
    return out


def centre(elts, mul):
    return frozenset(z for z in elts if all(mul(z, g) == mul(g, z) for g in elts))


def order_counts(elts, mul, e):
    counts = {}
    for x in elts:
        n = order(x, mul, e)
        counts[n] = counts.get(n, 0) + 1
    return counts


def compose(s, t):
    return tuple(s[i] for i in t)


# ---------------------------------------------------------------- Q8 as complex matrices
I2 = (1, 0, 0, 1)
A = (1j, 0, 0, -1j)
B = (0, 1, -1, 0)
C = (0, 1j, 1j, 0)
mI, mA, mB, mC = neg(I2), neg(A), neg(B), neg(C)
Q8 = [I2, mI, A, mA, B, mB, C, mC]
NAME = {I2: "I", mI: "-I", A: "A", mA: "-A", B: "B", mB: "-B", C: "C", mC: "-C"}
Q = frozenset(Q8)

# grp.zoo.q8: eight distinct matrices, each of determinant 1
assert len(Q) == 8
for x in Q8:
    assert x[0] * x[3] - x[1] * x[2] == 1
done("grp.zoo.q8")

# grp.zoo.q8-multiplication: the relations and the full table, as printed in the lesson
assert mmul(A, A) == mmul(B, B) == mmul(C, C) == mI
assert mmul(A, B) == C and mmul(B, A) == mC
assert mmul(B, C) == A and mmul(C, B) == mA
assert mmul(C, A) == B and mmul(A, C) == mB
assert mmul(mmul(A, B), C) == mI
TABLE = {  # row x, column y: entry xy, for x, y in A, B, C
    ("A", "A"): "-I", ("A", "B"): "C", ("A", "C"): "-B",
    ("B", "A"): "-C", ("B", "B"): "-I", ("B", "C"): "A",
    ("C", "A"): "B", ("C", "B"): "-A", ("C", "C"): "-I",
}
for (r, c), v in TABLE.items():
    x = {"A": A, "B": B, "C": C}[r]
    y = {"A": A, "B": B, "C": C}[c]
    assert NAME[mmul(x, y)] == v
for x, y in product(Q8, Q8):
    assert mmul(x, y) in Q  # closed
inv = {x: inverse(x, Q8, mmul, I2) for x in Q8}
assert inv[I2] == I2 and inv[mI] == mI
for x in (A, B, C, mA, mB, mC):
    assert inv[x] == neg(x)
# the sign rule: (sx)(ty) = (st)(xy) since -I is central
for x, y in product(Q8, Q8):
    assert mmul(neg(x), y) == neg(mmul(x, y)) == mmul(x, neg(y))
done("grp.zoo.q8-multiplication")
done("grp.zoo.q8-multiplication.proof-multiply-the-matrices")

ORD = {x: order(x, mmul, I2) for x in Q8}
assert ORD[I2] == 1 and ORD[mI] == 2
assert all(ORD[x] == 4 for x in (A, mA, B, mB, C, mC))

# grp.zoo.q8-generators: any two of A, B, C generate; no single element does; presentation
for x, y in combinations([A, B, C], 2):
    assert closure([x, y], mmul, I2) == Q
for x in Q8:
    assert len(closure([x], mmul, I2)) < 8
# minimal: each single generator gives a proper subgroup (checked above); any x, y of order 4
# with y not in <x> generate Q8
for x, y in product(Q8, Q8):
    if ORD[x] == 4 and ORD[y] == 4 and y not in closure([x], mmul, I2):
        assert closure([x, y], mmul, I2) == Q
# relations a^4 = e, a^2 = b^2, b a b^-1 = a^-1 hold for a = A, b = B
assert mmul(mmul(A, A), mmul(A, A)) == I2
assert mmul(A, A) == mmul(B, B)
assert mmul(mmul(B, A), inv[B]) == inv[A]
# normal form: the eight words a^i b^j, 0 <= i < 4, 0 <= j < 2, give the eight matrices
def mpow(x, n):
    y = I2
    for _ in range(n):
        y = mmul(y, x)
    return y
words = {mmul(mpow(A, i), mpow(B, j)) for i in range(4) for j in range(2)}
assert words == Q
done("grp.zoo.q8-generators")
done("grp.zoo.q8-generators.proof-normal-form-from-the-relations")

# grp.zoo.q8-subgroup-lattice
SUBS = all_subgroups(Q8, mmul, I2, max_gens=2)
assert SUBS == all_subgroups(Q8, mmul, I2, max_gens=3)
Z = frozenset([I2, mI])
expected = {frozenset([I2]), Z, frozenset([I2, mI, A, mA]), frozenset([I2, mI, B, mB]),
            frozenset([I2, mI, C, mC]), Q}
assert SUBS == expected and len(SUBS) == 6
assert sorted(len(H) for H in SUBS) == [1, 2, 4, 4, 4, 8]
assert [x for x in Q8 if ORD[x] == 2] == [mI]  # the only involution
for H in SUBS:
    if len(H) > 1:
        assert mI in H
done("grp.zoo.q8-subgroup-lattice")
done("grp.zoo.q8-subgroup-lattice.proof-list-by-order")

# grp.zoo.q8-hamiltonian
assert all(is_normal(H, Q8, mmul, I2) for H in SUBS)
assert mmul(A, B) != mmul(B, A)
# proof B: every conjugate of x is x or x^-1
for g, x in product(Q8, Q8):
    assert mmul(mmul(g, x), inv[g]) in (x, inv[x])
done("grp.zoo.q8-hamiltonian")
done("grp.zoo.q8-hamiltonian.proof-index-two-or-central")

# grp.zoo.eg-q8-centre
assert mmul(A, B) != mmul(B, A) and mmul(A, C) != mmul(C, A) and mmul(B, C) != mmul(C, B)
assert centre(Q8, mmul) == Z
done("grp.zoo.eg-q8-centre")

# grp.zoo.q8-classes-and-centre
CL = classes(Q8, mmul, I2)
assert set(CL) == {frozenset([I2]), frozenset([mI]), frozenset([A, mA]), frozenset([B, mB]),
                   frozenset([C, mC])}
comms = {mmul(mmul(x, y), mmul(inv[x], inv[y])) for x, y in product(Q8, Q8)}
assert comms == Z  # commutators are exactly I and -I, so the derived subgroup is Z
cosets = {frozenset(mmul(x, z) for z in Z) for x in Q8}
assert len(cosets) == 4
for x in Q8:
    assert mmul(x, x) in Z  # every element squares into Z, so Q8/Z has exponent 2
done("grp.zoo.q8-classes-and-centre")
done("grp.zoo.q8-classes-and-centre.proof-conjugate-by-the-generators")

# ---------------------------------------------------------------- D4 as permutations of 4 corners
r = (1, 2, 3, 0)          # corner i -> i+1: the quarter turn (1 2 3 4) in the lesson's labels
s = (0, 3, 2, 1)          # (2 4) in the lesson's labels
e4 = (0, 1, 2, 3)
D4 = sorted(closure([r, s], compose, e4))
assert len(D4) == 8
ZD = centre(D4, compose)
r2 = compose(r, r)
assert ZD == frozenset([e4, r2])
CLD = classes(D4, compose, e4)
assert sorted(len(c) for c in CLD) == [1, 1, 2, 2, 2]
D4_SUBS = all_subgroups(D4, compose, e4, max_gens=2)
assert D4_SUBS == all_subgroups(D4, compose, e4, max_gens=3)
assert len(D4_SUBS) == 10
assert order_counts(D4, compose, e4) == {1: 1, 2: 5, 4: 2}
assert order_counts(Q8, mmul, I2) == {1: 1, 2: 1, 4: 6}
for x in D4:
    assert compose(x, x) in ZD
assert len({frozenset(compose(x, z) for z in ZD) for x in D4}) == 4
# non-normal subgroup of D4: <s>
S = frozenset([e4, s])
assert not is_normal(S, D4, compose, e4)
# grp.zoo.q8-hamiltonian.proof-conjugates-are-the-element-or-its-inverse, the comparison paragraph:
# D4 has five subgroups of order 2: the centre {e, r^2}, normal, and four generated by reflections,
# none normal; Q8 has only {+-I}, its centre
D4_ORDER2 = [H for H in D4_SUBS if len(H) == 2]
assert len(D4_ORDER2) == 5
assert [H for H in D4_ORDER2 if is_normal(H, D4, compose, e4)] == [ZD]
refl = [x for x in D4 if x not in closure([r], compose, e4)]
assert len(refl) == 4 and all(order(x, compose, e4) == 2 for x in refl)
assert {H for H in D4_ORDER2 if H != ZD} == {frozenset([e4, x]) for x in refl}
assert [H for H in SUBS if len(H) == 2] == [Z]
done("grp.zoo.q8-hamiltonian.proof-conjugates-are-the-element-or-its-inverse")
done("grp.zoo.pair-q8-and-d4")
done("grp.zoo.q8-versus-d4")
done("grp.zoo.q8-versus-d4.proof-count-involutions")
done("grp.zoo.false-class-equation-determines-the-group")


# ---------------------------------------------------------------- automorphisms
def hom_from_images(x, y):
    """The map sending A^i B^j to x^i y^j, or None if it is not an automorphism."""
    f = {}
    for i in range(4):
        for j in range(2):
            src = mmul(mpow(A, i), mpow(B, j))
            tgt = mmul(mpow(x, i), mpow(y, j))
            f[src] = tgt
    if len(set(f.values())) != 8:
        return None
    for u, v in product(Q8, Q8):
        if f[mmul(u, v)] != mmul(f[u], f[v]):
            return None
    return f


AUT = []
for x, y in product(Q8, Q8):
    f = hom_from_images(x, y)
    if f is not None:
        AUT.append(f)
assert len(AUT) == 24
# exactly the pairs (x, y) of order 4 with y not +-x
pairs = [(x, y) for x, y in product(Q8, Q8) if ORD[x] == 4 and ORD[y] == 4 and y not in (x, neg(x))]
assert len(pairs) == 24
assert {(f[A], f[B]) for f in AUT} == set(pairs)
# proof A, item 4: every automorphism fixes -I, so phi(-x) = -phi(x)
for f in AUT:
    assert f[mI] == mI and all(f[neg(x)] == neg(f[x]) for x in Q8)

def key(f):
    return tuple(f[x] for x in Q8)

def acomp(f, g):  # f after g
    return {x: f[g[x]] for x in Q8}

idQ = {x: x for x in Q8}
inner = {key({x: mmul(mmul(g, x), inv[g]) for x in Q8}) for g in Q8}
assert len(inner) == 4
for k in inner:
    f = dict(zip(Q8, k))
    assert key(acomp(f, f)) == key(idQ)  # every inner automorphism has order 1 or 2
# Aut permutes the three subgroups of order 4; the kernel of that action is Inn
quads = [frozenset([I2, mI, A, mA]), frozenset([I2, mI, B, mB]), frozenset([I2, mI, C, mC])]
images = set()
kernel = set()
for f in AUT:
    p = tuple(quads.index(frozenset(f[x] for x in H)) for H in quads)
    images.add(p)
    if p == (0, 1, 2):
        kernel.add(key(f))
assert len(images) == 6 and kernel == inner
# the cube model: send A, B, C to e1, e2, e3; each automorphism becomes a signed permutation matrix
VEC = {A: (1, 0, 0), mA: (-1, 0, 0), B: (0, 1, 0), mB: (0, -1, 0), C: (0, 0, 1), mC: (0, 0, -1)}

def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])

for x, y in product(VEC, VEC):
    if y not in (x, neg(x)):
        assert VEC[mmul(x, y)] == cross(VEC[x], VEC[y])  # xy matches the cross product

def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))

mats = set()
for f in AUT:
    cols = (VEC[f[A]], VEC[f[B]], VEC[f[C]])
    m = tuple(tuple(cols[j][i] for j in range(3)) for i in range(3))
    assert det3(m) == 1
    mats.add(m)
assert len(mats) == 24
# the 24 rotations of the cube permute the 4 long diagonals faithfully: so they form S_4
diags = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]

def apply(m, v):
    return tuple(sum(m[i][j] * v[j] for j in range(3)) for i in range(3))

def on_diag(m):
    out = []
    for d in diags:
        w = apply(m, d)
        out.append(next(k for k, d2 in enumerate(diags) if w == d2 or w == tuple(-t for t in d2)))
    return tuple(out)

perms = {on_diag(m) for m in mats}
assert len(perms) == 24 == len(set(permutations(range(4))))
# composition of automorphisms matches composition of the diagonal permutations
mat_of = {}
for f in AUT:
    cols = (VEC[f[A]], VEC[f[B]], VEC[f[C]])
    mat_of[key(f)] = tuple(tuple(cols[j][i] for j in range(3)) for i in range(3))
for f, g in product(AUT, AUT):
    assert on_diag(mat_of[key(acomp(f, g))]) == compose(on_diag(mat_of[key(f)]), on_diag(mat_of[key(g)]))
# order counts of Aut(Q8) agree with S_4: 1, 9, 8, 6
autc = {}
for f in AUT:
    n, g = 1, f
    while key(g) != key(idQ):
        g = acomp(f, g)
        n += 1
    autc[n] = autc.get(n, 0) + 1
assert autc == {1: 1, 2: 9, 3: 8, 4: 6}
done("grp.zoo.q8-automorphisms")
done("grp.zoo.q8-automorphisms.proof-count-ordered-generating-pairs")

# proof B: Q8 inside GL_2(F_3)
P = 3

def fmul(x, y):
    return tuple(t % P for t in mmul(x, y))

def fdet(x):
    return (x[0] * x[3] - x[1] * x[2]) % P

E3 = (1, 0, 0, 1)
GL = [m for m in product(range(P), repeat=4) if fdet(m) != 0]
assert len(GL) == 48
SL = [m for m in GL if fdet(m) == 1]
assert len(SL) == 24
A3, B3 = (0, 1, 2, 0), (1, 1, 1, 2)
Q3 = closure([A3, B3], fmul, E3)
assert len(Q3) == 8
assert Q3 == frozenset(m for m in SL if fmul(fmul(m, m), fmul(m, m)) == E3)
# the trace-0, determinant-1 count: 2 with a = 0, 2 with a = 1, 2 with a = 2
for a, cnt in ((0, 2), (1, 2), (2, 2)):
    assert sum(1 for b in range(P) for c in range(P) if (-a * a - b * c) % P == 1) == cnt
mE3 = (2, 0, 0, 2)
ftr = lambda m: (m[0] + m[3]) % P
TR0 = [m for m in SL if ftr(m) == 0]
assert len(TR0) == 6 and all(fmul(m, m) == mE3 for m in TR0)  # trace 0 gives g^2 = -I
assert ftr(E3) != 0 and ftr(mE3) != 0
assert [m for m in SL if fmul(m, m) == E3] == sorted([E3, mE3])  # only +-I square to I
assert Q3 == frozenset(TR0) | {E3, mE3}
# an isomorphism Q8 -> Q3 sending A -> A3, B -> B3
phi = {}
for i in range(4):
    for j in range(2):
        a3 = E3
        for _ in range(i):
            a3 = fmul(a3, A3)
        b3 = E3
        for _ in range(j):
            b3 = fmul(b3, B3)
        phi[mmul(mpow(A, i), mpow(B, j))] = fmul(a3, b3)
assert len(set(phi.values())) == 8
for u, v in product(Q8, Q8):
    assert phi[mmul(u, v)] == fmul(phi[u], phi[v])
GLinv = {g: inverse(g, GL, fmul, E3) for g in GL}
for g in GL:
    assert frozenset(fmul(fmul(g, q), GLinv[g]) for q in Q3) == Q3  # normal in GL_2(F_3)
cent = [g for g in GL if all(fmul(g, q) == fmul(q, g) for q in Q3)]
assert sorted(cent) == sorted([(1, 0, 0, 1), (2, 0, 0, 2)])
conj_auts = {tuple(fmul(fmul(g, q), GLinv[g]) for q in sorted(Q3)) for g in GL}
assert len(conj_auts) == 24
# commuting with A3 forces h = [[x, y], [-y, x]]
assert all(g[3] == g[0] and g[2] == (-g[1]) % P for g in GL if fmul(g, A3) == fmul(A3, g))
# item 1 by Proof B: the 24 conjugations send (A3, B3) to the 24 admissible pairs of Q3, once each
QORD = {q: order(q, fmul, E3) for q in Q3}
adm3 = {(x, y) for x in Q3 for y in Q3 if QORD[x] == 4 and QORD[y] == 4 and y not in (x, fmul(mE3, x))}
assert len(adm3) == 24
conj_pairs = {(fmul(fmul(g, A3), GLinv[g]), fmul(fmul(g, B3), GLinv[g])) for g in GL}
assert conj_pairs == adm3
lines = [(1, 0), (0, 1), (1, 1), (1, 2)]

def on_lines(g):
    out = []
    for v in lines:
        w = ((g[0] * v[0] + g[1] * v[1]) % P, (g[2] * v[0] + g[3] * v[1]) % P)
        out.append(next(k for k, l in enumerate(lines) if any(((l[0] * t) % P, (l[1] * t) % P) == w for t in (1, 2))))
    return tuple(out)

assert len({on_lines(g) for g in GL}) == 24
assert [g for g in GL if on_lines(g) == (0, 1, 2, 3)] == [(1, 0, 0, 1), (2, 0, 0, 2)]
done("grp.zoo.q8-automorphisms.proof-conjugation-inside-gl2-f3")

# grp.zoo.q8-minimal-permutation-degree: every non-trivial subgroup contains -I (above), and the
# regular action gives an embedding in S_8
idx = {x: k for k, x in enumerate(Q8)}
reg = {x: tuple(idx[mmul(x, y)] for y in Q8) for x in Q8}
assert len(set(reg.values())) == 8
for x, y in product(Q8, Q8):
    assert reg[mmul(x, y)] == compose(reg[x], reg[y])
done("grp.zoo.q8-minimal-permutation-degree")
done("grp.zoo.q8-minimal-permutation-degree.proof-every-nontrivial-stabiliser-contains-minus-one")

# grp.zoo.false-all-subgroups-normal-implies-abelian: witness Q8 (all normal, AB != BA)
done("grp.zoo.false-all-subgroups-normal-implies-abelian")

# grp.zoo.false-every-quotient-is-isomorphic-to-a-subgroup: Q8/Z has 4 elements, each squaring to
# the identity coset; Q8 has no subgroup of order 4 with three involutions
for H in SUBS:
    if len(H) == 4:
        assert order_counts(H, mmul, I2) == {1: 1, 2: 1, 4: 2}
done("grp.zoo.false-every-quotient-is-isomorphic-to-a-subgroup")

# grp.zoo.false-unique-subgroup-of-order-p-means-cyclic
assert [H for H in SUBS if len(H) == 2] == [Z]
assert all(ORD[x] < 8 for x in Q8)
done("grp.zoo.false-unique-subgroup-of-order-p-means-cyclic")

# grp.zoo.false-nonabelian-group-is-a-semidirect-product
for H, K in product(SUBS, SUBS):
    if len(H) > 1 and len(K) > 1:
        assert len(H & K) >= 2
done("grp.zoo.false-nonabelian-group-is-a-semidirect-product")

# ---------------------------------------------------------------- exercises
# Exercise 1: the table in letters, from i^2 = j^2 = k^2 = ijk = -1 (realised by A, B, C)
LET = {I2: "1", mI: "-1", A: "i", mA: "-i", B: "j", mB: "-j", C: "k", mC: "-k"}
ROW = ["1", "-1", "i", "-i", "j", "-j", "k", "-k"]
BYLET = {v: k for k, v in LET.items()}
assert mmul(mmul(A, B), C) == mI
EX1 = [
    "1 -1 i -i j -j k -k",
    "-1 1 -i i -j j -k k",
    "i -i -1 1 k -k -j j",
    "-i i 1 -1 -k k j -j",
    "j -j -k k -1 1 i -i",
    "-j j k -k 1 -1 -i i",
    "k -k j -j -i i -1 1",
    "-k k -j j i -i 1 -1",
]
for rname, line in zip(ROW, EX1):
    for cname, v in zip(ROW, line.split()):
        assert LET[mmul(BYLET[rname], BYLET[cname])] == v
done("x.grp.zoo.quaternion-group.01")

# Exercise 2: orders, square roots
assert sum(1 for x in Q8 if mmul(x, x) == I2) == 2
assert sum(1 for x in Q8 if mmul(x, x) == mI) == 6
done("x.grp.zoo.quaternion-group.02")

# Exercise 3: lattice, meets and joins
names = {frozenset([I2]): "1", Z: "Z", quads[0]: "<i>", quads[1]: "<j>", quads[2]: "<k>", Q: "Q8"}
covers = set()
for H, K in product(SUBS, SUBS):
    if H < K and not any(H < L < K for L in SUBS):
        covers.add((names[H], names[K]))
assert covers == {("1", "Z"), ("Z", "<i>"), ("Z", "<j>"), ("Z", "<k>"), ("<i>", "Q8"), ("<j>", "Q8"), ("<k>", "Q8")}
for H, K in combinations(quads, 2):
    assert H & K == Z and closure(list(H | K), mmul, I2) == Q
# lattice is not distributive: <i> meet (<j> join <k>) != (<i> meet <j>) join (<i> meet <k>)
assert (quads[0] & Q) != closure(list((quads[0] & quads[1]) | (quads[0] & quads[2])), mmul, I2)
done("x.grp.zoo.quaternion-group.03")
done("grp.zoo.eg-q8-hasse-diagram")

# Exercise 4: (a) every subgroup of Q8 normal; (b) false, witness Q8; (c) D4 has a non-normal subgroup
assert all(is_normal(H, Q8, mmul, I2) for H in SUBS) and mmul(A, B) != mmul(B, A)
assert not is_normal(frozenset([e4, s]), D4, compose, e4)
done("x.grp.zoo.quaternion-group.04")

# Exercise 5: Q8 and D4, each with central N of order 2 and G/N of order 4 and exponent 2
assert len(Z) == 2 and len(ZD) == 2
assert all(mmul(x, x) in Z for x in Q8) and all(compose(x, x) in ZD for x in D4)
assert order_counts(Q8, mmul, I2) != order_counts(D4, compose, e4)

# Exercise 5, the simpler abelian answer: C4 and C2 x C2, each with a subgroup of order 2 and
# quotient of order 2, not isomorphic (C4 has an element of order 4, C2 x C2 none)
C4 = [0, 1, 2, 3]
add4 = lambda u, v: (u + v) % 4
V = [(a, b) for a in range(2) for b in range(2)]
addv = lambda u, v: ((u[0] + v[0]) % 2, (u[1] + v[1]) % 2)
assert len(closure([2], add4, 0)) == 2 and len({frozenset(add4(x, t) for t in (0, 2)) for x in C4}) == 2
Nv = frozenset([(0, 0), (1, 0)])
assert len(closure([(1, 0)], addv, (0, 0))) == 2 and len({frozenset(addv(x, t) for t in Nv) for x in V}) == 2
assert order(1, add4, 0) == 4 and all(order(x, addv, (0, 0)) <= 2 for x in V)
done("x.grp.zoo.quaternion-group.05")

# Exercise 6 (find-flaw) has no concrete claim beyond Q8 itself.

# Exercise 8: the extra line E is false: Q8 acting on its 8 elements by left multiplication plus a
# ninth point fixed by everything is a faithful action on 9 points with a fixed point; and in the
# regular action every stabiliser is trivial, so each orbit has 8 / 1 = 8 points
reg9 = {x: reg[x] + (8,) for x in Q8}
assert len(set(reg9.values())) == 8  # faithful
for x, y in product(Q8, Q8):
    assert reg9[mmul(x, y)] == compose(reg9[x], reg9[y])
assert all(reg9[x][8] == 8 for x in Q8)
assert all([x for x in Q8 if reg[x][pt] == pt] == [I2] for pt in range(8))
done("x.grp.zoo.quaternion-group.08")

# Exercise 9: the quotients of Q8 by its normal subgroups
for H in quads:
    assert len({frozenset(mmul(x, h) for h in H) for x in Q8}) == 2
done("x.grp.zoo.quaternion-group.09")

# Exercise 10: automorphisms fixing A
stabA = [f for f in AUT if f[A] == A]
assert len(stabA) == 4
cyc = [f for f in stabA if f[B] == C]
assert len(cyc) == 1
f = cyc[0]
assert f[C] == mB
n, g = 1, f
while key(g) != key(idQ):
    g = acomp(f, g)
    n += 1
assert n == 4
assert len([f for f in stabA if key(f) in inner]) == 2
assert not any(f[A] == B for f in AUT if key(f) in inner)
assert len([f for f in AUT if f[A] == B]) == 4
# the automorphism A -> B -> C -> A has order 3
cyc3 = [f for f in AUT if f[A] == B and f[B] == C]
assert len(cyc3) == 1 and cyc3[0][C] == A
done("x.grp.zoo.quaternion-group.10")

# Exercise 11: Q8 x C2 is Hamiltonian, Q8 x C4 is not (C_n written additively mod n)
for n, hamiltonian in ((2, True), (4, False)):
    G = [(x, t) for x in Q8 for t in range(n)]
    gmul = lambda u, v, n=n: (mmul(u[0], v[0]), (u[1] + v[1]) % n)
    eG = (I2, 0)
    cyclic = [closure([g], gmul, eG) for g in G]
    ok = all(is_normal(H, G, gmul, eG) for H in cyclic)
    assert ok == hamiltonian
    if n == 2:
        subs = all_subgroups(G, gmul, eG, max_gens=3)
        assert all(is_normal(H, G, gmul, eG) for H in subs)
        assert any(gmul(u, v) != gmul(v, u) for u in G for v in G)
    else:
        H = closure([(A, 1)], gmul, eG)
        assert len(H) == 4 and (mA, 1) not in H
        assert gmul(gmul((B, 0), (A, 1)), (mB, 0)) == (mA, 1)
done("x.grp.zoo.quaternion-group.11")

# Exercise 12: embeddings. (a) S_8 yes (regular action, above); (b) S_7 no (theorem);
# (c) GL_2(F_3) yes (phi above, A3 and B3 of determinant 1); (d) A_8 yes: the regular permutations are even
assert fdet(A3) == 1 and fdet(B3) == 1
assert order(A3, fmul, E3) == 4 and B3 not in closure([A3], fmul, E3)

def cycle_lengths(p):
    seen, out = set(), []
    for i in range(len(p)):
        if i not in seen:
            n, j = 0, i
            while j not in seen:
                seen.add(j)
                j = p[j]
                n += 1
            out.append(n)
    return sorted(out)

for x in Q8:
    cl = cycle_lengths(reg[x])
    assert cl == {1: [1] * 8, 2: [2] * 4, 4: [4, 4]}[ORD[x]]
    assert sum(c - 1 for c in cl) % 2 == 0
done("x.grp.zoo.quaternion-group.12")

# Exercise 14: the 24 unit quaternions with half-integer or integer coordinates
def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)

from fractions import Fraction as F
h = F(1, 2)
one = (1, 0, 0, 0)
Hq = set()
for k in range(4):
    for sgn in (1, -1):
        v = [0, 0, 0, 0]
        v[k] = sgn
        Hq.add(tuple(F(t) for t in v))
for signs in product((1, -1), repeat=4):
    Hq.add(tuple(h * t for t in signs))
assert len(Hq) == 24
for p, q in product(Hq, Hq):
    assert qmul(p, q) in Hq
Q8q = {p for p in Hq if all(t.denominator == 1 for t in p)}
assert len(Q8q) == 8
iq, jq, kq = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
assert qmul(iq, jq) == kq and qmul(qmul(iq, jq), kq) == (-1, 0, 0, 0)
w = (h, h, h, h)
winv = (h, -h, -h, -h)
assert qmul(w, winv) == (1, 0, 0, 0)
assert qmul(qmul(w, iq), winv) == jq and qmul(qmul(w, jq), winv) == kq and qmul(qmul(w, kq), winv) == iq
for g in Hq:
    ginv = (g[0], -g[1], -g[2], -g[3])
    assert {qmul(qmul(g, q), ginv) for q in Q8q} == Q8q
assert qmul(qmul(w, w), w) == (-1, 0, 0, 0)  # w has order 6
assert qmul(w, w) == (-h, h, h, h)
def qorder(p):
    n, y = 1, p
    while y != one:
        y = qmul(y, p)
        n += 1
    return n
counts = {}
for p in Hq:
    counts[qorder(p)] = counts.get(qorder(p), 0) + 1
assert counts == {1: 1, 2: 1, 4: 6, 6: 8, 3: 8}
assert order_counts(SL, fmul, E3) == {1: 1, 2: 1, 4: 6, 6: 8, 3: 8}
# the trace count in SL_2(F_3): traces 0, 1, 2 occur 6, 9, 9 times; trace 1 means g^3 = -I
# (-I and eight of order 6); trace 2 = -1 means g^3 = I (I and eight of order 3)
assert [sum(1 for m in SL if ftr(m) == t) for t in range(3)] == [6, 9, 9]
for m in SL:
    m3 = fmul(fmul(m, m), m)
    if ftr(m) == 1:
        assert m3 == mE3 and (m == mE3 or order(m, fmul, E3) == 6)
    if ftr(m) == 2:
        assert m3 == E3 and (m == E3 or order(m, fmul, E3) == 3)
assert sorted(order(m, fmul, E3) for m in SL if ftr(m) == 1) == [2] + [6] * 8
assert sorted(order(m, fmul, E3) for m in SL if ftr(m) == 2) == [1] + [3] * 8
# associativity of quaternion multiplication: it is trilinear, so the 64 basis triples suffice
basis = [(1, 0, 0, 0), iq, jq, kq]
for x, y, z in product(basis, repeat=3):
    assert qmul(qmul(x, y), z) == qmul(x, qmul(y, z))
# q qbar = qbar q = a^2 + b^2 + c^2 + d^2: each coordinate has degree at most 2 in each variable,
# so agreement on the grid {-1, 0, 1}^4 gives the identity
for q in product((-1, 0, 1), repeat=4):
    qb = (q[0], -q[1], -q[2], -q[3])
    nq = (sum(t * t for t in q), 0, 0, 0)
    assert qmul(q, qb) == nq and qmul(qb, q) == nq
for p in Hq:
    if p[0] == h:
        assert qorder(p) == 6
    if p[0] == -h:
        assert qorder(p) == 3
# w Q8 is the 8 half-type elements with an even number of minus signs
wQ = {qmul(w, q) for q in Q8q}
assert wQ == {p for p in Hq if p[0].denominator == 2 and sum(1 for t in p if t < 0) % 2 == 0}
cosetsH = {frozenset(qmul(g, q) for q in Q8q) for g in Hq}
assert len(cosetsH) == 3
done("x.grp.zoo.quaternion-group.14")
