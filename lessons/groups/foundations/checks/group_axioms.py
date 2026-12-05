"""Checks of the concrete claims in 02-group-axioms.md.

Runs from any directory: python3 lessons/groups/foundations/checks/group_axioms.py
Needs sympy (pip install sympy). Prints one line per unit checked.
Permutations are dicts on 1..n and compose right to left, as in the lesson.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd

import sympy as sp


def done(unit):
    print("ok", unit)


def compose(f, g):
    """The lesson's f g = f o g: apply g first."""
    return {i: f[g[i]] for i in g}


def cycle_perm(cycles, n):
    p = {i: i for i in range(1, n + 1)}
    for c in cycles:
        for k, x in enumerate(c):
            p[x] = c[(k + 1) % len(c)]
    return p


def inverse(f):
    return {v: k for k, v in f.items()}


def is_group(elts, op):
    """Brute-force test of formulation (a) of the definition on a finite set."""
    elts = list(elts)
    s = set(elts)
    if not elts:
        return False
    if any(op(a, b) not in s for a in elts for b in elts):
        return False
    if any(op(op(a, b), c) != op(a, op(b, c)) for a in elts for b in elts for c in elts):
        return False
    ids = [e for e in elts if all(op(e, a) == a == op(a, e) for a in elts)]
    if not ids:
        return False
    e = ids[0]
    return all(any(op(a, b) == e == op(b, a) for b in elts) for a in elts)


def identity_of(elts, op):
    ids = [e for e in elts if all(op(e, a) == a == op(a, e) for a in elts)]
    return ids[0] if ids else None


def phi(n):
    return sum(1 for a in range(1, n + 1) if gcd(a, n) == 1)


# --- grp.foundations.pair-two-equations ---------------------------------------------
a, b = Fraction(3, 4), Fraction(5, 2)
assert a * Fraction(10, 3) == b and b / a == Fraction(10, 3)
f = cycle_perm([[1, 2, 3]], 3)
g = cycle_perm([[1, 2]], 3)
S3 = [dict(zip((1, 2, 3), p)) for p in permutations((1, 2, 3))]
left_solutions = [x for x in S3 if compose(f, x) == g]
assert left_solutions == [cycle_perm([[2, 3]], 3)]
assert compose(inverse(f), g) == cycle_perm([[2, 3]], 3)
assert inverse(f) == cycle_perm([[1, 3, 2]], 3)
right_solutions = [x for x in S3 if compose(x, f) == g]
assert right_solutions == [cycle_perm([[1, 3]], 3)]
assert compose(g, inverse(f)) == cycle_perm([[1, 3]], 3)
# the check that a^{-1} b is a solution uses the partner on the other side: f o f^{-1} = id
id3 = {1: 1, 2: 2, 3: 3}
assert compose(f, inverse(f)) == id3 == compose(inverse(f), f)
assert compose(f, compose(inverse(f), g)) == g
assert Fraction(4, 3) * a == 1 == a * Fraction(4, 3)
done("grp.foundations.pair-two-equations")

# --- grp.foundations.eg-residues-under-addition -------------------------------------
table4 = [[(i + j) % 4 for j in range(4)] for i in range(4)]
assert table4 == [[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 1, 2]]
assert is_group(range(4), lambda x, y: (x + y) % 4)
for n in range(1, 9):
    assert is_group(range(n), lambda x, y, n=n: (x + y) % n)
    # well defined: changing representatives does not change the class of the sum or product
    for x, y, k, l in product(range(-n, 2 * n), range(-n, 2 * n), range(-2, 3), range(-2, 3)):
        assert ((x + k * n) + (y + l * n)) % n == (x + y) % n
        assert ((x + k * n) * (y + l * n)) % n == (x * y) % n
done("grp.foundations.eg-residues-under-addition")

# --- grp.foundations.eg-integers-under-multiplication -------------------------------
# among non-zero integers with |a|, |b| <= 50, ab = 1 only for a = b = 1 and a = b = -1
pairs = [(x, y) for x in range(-50, 51) for y in range(-50, 51) if x and y and x * y == 1]
assert sorted(pairs) == [(-1, -1), (1, 1)]
done("grp.foundations.eg-integers-under-multiplication (a finite window only)")

# --- grp.foundations.eg-bijections-of-a-set -----------------------------------------
maps = [dict(zip((1, 2, 3), v)) for v in product((1, 2, 3), repeat=3)]
ident = {1: 1, 2: 2, 3: 3}
assert len(maps) == 27
invertible = [m for m in maps if any(compose(m, k) == ident == compose(k, m) for k in maps)]
assert len(invertible) == 6 and all(sorted(m.values()) == [1, 2, 3] for m in invertible)
assert is_group([tuple(m[i] for i in (1, 2, 3)) for m in invertible],
                lambda p, q: tuple(p[q[i] - 1] for i in range(3)))
t12, t23 = cycle_perm([[1, 2]], 3), cycle_perm([[2, 3]], 3)
assert compose(t12, t23) == cycle_perm([[1, 2, 3]], 3)
assert compose(t23, t12) == cycle_perm([[1, 3, 2]], 3)
done("grp.foundations.eg-bijections-of-a-set")

# --- grp.foundations.eg-invertible-matrices -----------------------------------------
A = sp.Matrix([[1, 1], [0, 1]])
B = sp.Matrix([[1, 0], [1, 1]])
assert A * B == sp.Matrix([[2, 1], [1, 1]]) and B * A == sp.Matrix([[1, 1], [1, 2]])
assert A.det() == 1 and B.det() == 1
assert sp.Matrix([[1, 2], [2, 4]]).det() == 0
done("grp.foundations.eg-invertible-matrices")

# --- grp.foundations.eg-circle-operation --------------------------------------------
x, y, z, s, t, c = sp.symbols("x y z s t c")
circ = lambda u, v: u + v + u * v
assert sp.expand(circ(x, y) + 1 - (x + 1) * (y + 1)) == 0
assert sp.expand(circ(circ(x, y), z) - circ(x, circ(y, z))) == 0
assert sp.expand(circ(circ(x, y), z) - (x + y + z + x * y + x * z + y * z + x * y * z)) == 0
assert sp.simplify(circ(x, -x / (1 + x))) == 0
assert sp.solve(sp.Eq(-x / (1 + x), -1), x) == []
assert sp.expand(circ(s - 1, t - 1) - (s * t - 1)) == 0
assert sp.simplify((1 / (x + 1) - 1) - (-x / (x + 1))) == 0
done("grp.foundations.eg-circle-operation")

# --- grp.foundations.eg-symmetric-difference ----------------------------------------
subsets3 = [frozenset(S) for r in range(4) for S in combinations((1, 2, 3), r)]
assert len(subsets3) == 8
assert is_group(subsets3, lambda P, Q: P ^ Q)
assert identity_of(subsets3, lambda P, Q: P ^ Q) == frozenset()
assert all(P ^ P == frozenset() for P in subsets3)
for P, Q, R in product(subsets3, repeat=3):
    for i in (1, 2, 3):
        assert (i in (P ^ Q ^ R)) == ((int(i in P) + int(i in Q) + int(i in R)) % 2 == 1)
done("grp.foundations.eg-symmetric-difference")

# --- grp.foundations.eg-abstract-and-concrete ---------------------------------------
M = sp.Matrix([[2, 1], [1, 1]])
N = sp.Matrix([[1, 0], [3, 1]])
X = M.inv() * N
assert M * X == N and X == sp.Matrix([[-2, -1], [5, 2]])
assert Fraction(5, 2) / Fraction(3, 4) == Fraction(10, 3)
done("grp.foundations.eg-abstract-and-concrete")

# --- grp.foundations.false-units-of-a-structure-without-associativity ---------------
E_, A_, B_, Z_ = "e", "a", "b", "z"
def magma(p, q):
    if p == E_:
        return q
    if q == E_:
        return p
    if p == q and p in (A_, B_):
        return E_
    return Z_
elts4 = [E_, A_, B_, Z_]
assert all(magma(E_, u) == u == magma(u, E_) for u in elts4)
units = [u for u in elts4 if any(magma(u, v) == E_ == magma(v, u) for v in elts4)]
assert units == [E_, A_, B_]
assert magma(A_, B_) == Z_ and Z_ not in units
assert magma(magma(A_, A_), B_) == B_ and magma(A_, magma(A_, B_)) == Z_
assert magma(magma(A_, B_), magma(B_, A_)) == Z_
assert magma(magma(A_, magma(B_, B_)), A_) == E_
done("grp.foundations.false-units-of-a-structure-without-associativity")

# --- grp.foundations.false-a-finite-set-is-a-group ----------------------------------
ops2 = list(product(range(2), repeat=4))
assert len(ops2) == 16
group_ops2 = [v for v in ops2 if is_group(range(2), lambda p, q, v=v: v[2 * p + q])]
assert len(group_ops2) == 2
assert sorted(identity_of(range(2), lambda p, q, v=v: v[2 * p + q]) for v in group_ops2) == [0, 1]
assert not is_group([0, 1], lambda p, q: p * q)
done("grp.foundations.false-a-finite-set-is-a-group")

# --- grp.foundations.false-coprime-residues-below-n-for-every-n ---------------------
assert [a for a in range(1, 1) if gcd(a, 1) == 1] == []
assert gcd(0, 1) == 1 and phi(1) == 1
assert is_group([0], lambda p, q: (p * q) % 1)
for n in range(2, 40):
    reps = [a for a in range(1, n) if gcd(a, n) == 1]
    assert len(reps) == phi(n) and is_group(reps, lambda p, q, n=n: (p * q) % n)
done("grp.foundations.false-coprime-residues-below-n-for-every-n")

# --- grp.foundations.units-mod-n-form-a-group (instances only) ----------------------
for n in range(1, 40):
    inv = [a for a in range(n) if any((a * b) % n == 1 % n for b in range(n))]
    assert inv == [a for a in range(n) if gcd(a, n) == 1]
    assert len(inv) == phi(n)
    for a in inv:  # multiplication by a unit is injective on the n residues
        assert len({(a * x) % n for x in range(n)}) == n
done("grp.foundations.units-mod-n-form-a-group (instances n < 40 only)")

# --- x.grp.foundations.group-axioms.01 ----------------------------------------------
assert (1 - 2) - 3 != 1 - (2 - 3)                         # (b)
assert (1 + 1) % 2 == 0                                   # (e)
star = lambda u, v: u + v - 1                             # (f)
assert sp.expand(star(star(x, y), z) - star(x, star(y, z))) == 0
assert star(1, x) == x and sp.expand(star(x, 2 - x)) == 1
quarter = [1, -1, sp.I, -sp.I]                            # (g)
assert is_group(quarter, lambda u, v: sp.expand(u * v))
div = lambda u, v: Fraction(u) / Fraction(v)              # (h)
assert div(div(1, 1), 2) == Fraction(1, 2) and div(1, div(1, 2)) == 2
assert div(2, 1) == 2 and div(1, 2) != 2
done("x.grp.foundations.group-axioms.01")

# --- x.grp.foundations.group-axioms.02 ----------------------------------------------
U12 = [a for a in range(12) if gcd(a, 12) == 1]
assert U12 == [1, 5, 7, 11]
assert all((u * u) % 12 == 1 for u in U12)
assert [[(u * v) % 12 for v in U12] for u in U12] == [[1, 5, 7, 11], [5, 1, 11, 7], [7, 11, 1, 5], [11, 7, 5, 1]]
assert is_group(U12, lambda u, v: (u * v) % 12)
done("x.grp.foundations.group-axioms.02")

# --- x.grp.foundations.group-axioms.03 ----------------------------------------------
for size in range(1, 5):
    S = list(range(size))
    for u in S:
        const = lambda p, q, u=u: u
        assert all(const(const(p, q), r) == const(p, const(q, r)) for p in S for q in S for r in S)
        assert is_group(S, const) == (size == 1)
done("x.grp.foundations.group-axioms.03")

# --- x.grp.foundations.group-axioms.04 ----------------------------------------------
assert not is_group([0, 1], lambda p, q: p * q)           # (a)
for n in range(1, 7):                                     # (b), (c): any chosen point as identity
    for x0 in range(n):
        h = lambda k, n=n, x0=x0: (k + x0) % n            # a bijection Z/n -> X sending 0 to x0
        hinv = lambda w, n=n, x0=x0: (w - x0) % n
        op = lambda p, q, h=h, hinv=hinv, n=n: h((hinv(p) + hinv(q)) % n)
        assert is_group(range(n), op) and identity_of(range(n), op) == x0
for n in (1, 2):                                          # (d): every group on 1 or 2 points is abelian
    for vals in product(range(n), repeat=n * n):
        op = lambda p, q, vals=vals, n=n: vals[p * n + q]
        if is_group(range(n), op):
            assert all(op(p, q) == op(q, p) for p in range(n) for q in range(n))
done("x.grp.foundations.group-axioms.04")

# --- x.grp.foundations.group-axioms.05 ----------------------------------------------
for n in range(1, 30):
    for a in range(n):
        for b in range(n):
            if (a * b) % n == 1 % n:
                q = (a * b - 1) // n
                assert a * b - q * n == 1 and gcd(a, n) == 1
done("x.grp.foundations.group-axioms.05")

# --- x.grp.foundations.group-axioms.06 ----------------------------------------------
five = lambda p, q: p + q - 5
assert sp.expand(five(five(x, y), z) - five(x, five(y, z))) == 0
assert five(5, x) == x and five(x, 10 - x) == 5
hN = lambda k: 2 * k if k >= 0 else -2 * k - 1            # Z -> N
assert sorted(hN(k) for k in range(-50, 51)) == list(range(101))
hNinv = lambda m: m // 2 if m % 2 == 0 else -(m + 1) // 2
assert all(hNinv(hN(k)) == k for k in range(-50, 51))
opN = lambda p, q: hN(hNinv(p) + hNinv(q))
assert opN(1, 2) == 0 and opN(0, 7) == 7 and opN(3, 3) == 7
window = range(0, 15)
assert all(opN(opN(p, q), r) == opN(p, opN(q, r)) for p in window for q in window for r in window)
u, v = sp.symbols("u v", positive=True)
fwd = lambda w: w / (1 - w)                               # (0, 1) -> (0, oo)
back = lambda w: w / (1 + w)
opI = lambda p, q: p * q / (1 - p - q + 2 * p * q)
assert sp.simplify(back(fwd(x) * fwd(y)) - opI(x, y)) == 0
assert sp.simplify(back(fwd(x)) - x) == 0 and sp.simplify(fwd(back(u)) - u) == 0
assert sp.expand((1 - x) * (1 - y) + x * y - (1 - x - y + 2 * x * y)) == 0
assert sp.simplify(opI(sp.Rational(1, 2), y) - y) == 0
assert sp.simplify(opI(x, 1 - x) - sp.Rational(1, 2)) == 0
done("x.grp.foundations.group-axioms.06")

# --- x.grp.foundations.group-axioms.07 ----------------------------------------------
def latin_completions(fixed):
    out = []
    for vals in product(range(4), repeat=9):
        t = [[None] * 4 for _ in range(4)]
        for i in range(4):
            t[0][i] = i
            t[i][0] = i
        for (i, j), w in zip([(i, j) for i in range(1, 4) for j in range(1, 4)], vals):
            t[i][j] = w
        if any(t[i][j] != w for (i, j), w in fixed.items()):
            continue
        if all(len(set(row)) == 4 for row in t) and all(len({t[i][j] for i in range(4)}) == 4 for j in range(4)):
            out.append(t)
    return out
# e = 0, a = 1, b = 2, c = 3; the only datum is a a = b
comps = latin_completions({(1, 1): 2})
assert len(comps) == 1
T = comps[0]
assert T == [[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 1, 2]]
assert T == table4
R = sp.Matrix([[0, -1], [1, 0]])
mats = [sp.eye(2), R, R ** 2, R ** 3]
assert len({tuple(m) for m in mats}) == 4
for i in range(4):
    for j in range(4):
        assert mats[i] * mats[j] == mats[T[i][j]]
done("x.grp.foundations.group-axioms.07")

# --- x.grp.foundations.group-axioms.08 ----------------------------------------------
def subset_product(P, Q, op):
    return frozenset(op(p, q) for p in P for q in Q)
for n in (1, 2, 3, 4):
    G = list(range(n))
    op = lambda p, q, n=n: (p + q) % n
    allsub = [frozenset(S) for r in range(n + 1) for S in combinations(G, r)]
    prod_ = lambda P, Q, op=op: subset_product(P, Q, op)
    e_set = frozenset([0])
    assert identity_of(allsub, prod_) == e_set
    assert all(prod_(frozenset(), P) == frozenset() == prod_(P, frozenset()) for P in allsub)
    assert not is_group(allsub, prod_)
    nonempty = [P for P in allsub if P]
    assert is_group(nonempty, prod_) == (n == 1)
    full = frozenset(G)
    assert all(prod_(full, P) == full for P in nonempty)
    units_ = [P for P in allsub if any(prod_(P, Q) == e_set == prod_(Q, P) for Q in allsub)]
    assert sorted(units_, key=sorted) == sorted([frozenset([g_]) for g_ in G], key=sorted)
# a non-abelian case: S_3
S3t = [tuple(p) for p in permutations((0, 1, 2))]
opS = lambda p, q: tuple(p[q[i]] for i in range(3))
idS = (0, 1, 2)
sub3 = [frozenset(S) for r in range(1, 3) for S in combinations(S3t, r)]
units_S3 = [P for P in sub3 if any(subset_product(P, Q, opS) == frozenset([idS]) == subset_product(Q, P, opS) for Q in sub3)]
assert len(units_S3) == 6 and all(len(P) == 1 for P in units_S3)
done("x.grp.foundations.group-axioms.08")

# --- x.grp.foundations.group-axioms.09 ----------------------------------------------
assert (2 * 2) % 4 == 0 and (2 * 3) % 6 == 0
for p in (2, 3, 5, 7, 11, 13):
    nz = list(range(1, p))
    assert is_group(nz, lambda q, r, p=p: (q * r) % p)
for n in (4, 6, 8, 9, 10, 12):
    nz = list(range(1, n))
    assert any((q * r) % n == 0 for q in nz for r in nz)
done("x.grp.foundations.group-axioms.09")

# --- x.grp.foundations.group-axioms.11 ----------------------------------------------
n = 2 * 3 ** 2 * 5 ** 3
assert n == 2250
div_by = lambda d: n // d
ie = n - div_by(2) - div_by(3) - div_by(5) + div_by(6) + div_by(10) + div_by(15) - div_by(30)
assert (div_by(2), div_by(3), div_by(5), div_by(6), div_by(10), div_by(15), div_by(30)) == (1125, 750, 450, 375, 225, 150, 75)
assert ie == 600 == phi(n) == sp.totient(n)
assert Fraction(n) * Fraction(1, 2) * Fraction(2, 3) * Fraction(4, 5) == 600
assert sp.totient(2) * sp.totient(9) * sp.totient(125) == 1 * 6 * 100 == 600
done("x.grp.foundations.group-axioms.11")

# --- x.grp.foundations.group-axioms.12 ----------------------------------------------
for n in range(2, 40):
    reps = [a for a in range(1, n) if gcd(a, n) == 1]
    units_n = [a for a in range(n) if gcd(a, n) == 1]
    assert reps == units_n            # 0 is not a unit when n >= 2
    assert is_group(reps, lambda p, q, n=n: (p * q) % n)
assert [a for a in range(1) if gcd(a, 1) == 1] == [0]
assert [a for a in range(1, 1) if gcd(a, 1) == 1] == []   # n = 1: U is empty
done("x.grp.foundations.group-axioms.12")

# --- x.grp.foundations.group-axioms.13 ----------------------------------------------
vel = lambda p, q: (p + q) / (1 + p * q)
gmap = lambda w: (1 + w) / (1 - w)
ginv = lambda w: (w - 1) / (w + 1)
assert sp.simplify(gmap(vel(x, y)) - gmap(x) * gmap(y)) == 0
assert sp.simplify(1 - vel(x, y) - (1 - x) * (1 - y) / (1 + x * y)) == 0
assert sp.simplify(1 + vel(x, y) - (1 + x) * (1 + y) / (1 + x * y)) == 0
assert sp.simplify(gmap(ginv(u)) - u) == 0 and sp.simplify(ginv(gmap(x)) - x) == 0
assert vel(0, x) == x and sp.simplify(vel(x, -x)) == 0
assert sp.simplify(vel(vel(x, y), z) - vel(x, vel(y, z))) == 0
assert sp.simplify(vel(vel(x, y), z) - (x + y + z + x * y * z) / (1 + x * y + y * z + z * x)) == 0
done("x.grp.foundations.group-axioms.13")

# --- x.grp.foundations.group-axioms.14 ----------------------------------------------
cop = lambda p, q: p + q + c * p * q
assert sp.expand(cop(cop(x, y), z) - cop(x, cop(y, z))) == 0
assert sp.simplify(cop(-1 / c, y) + 1 / c) == 0
fc = lambda w: (w - 1) / c
assert sp.simplify(cop(fc(s), fc(t)) - fc(s * t)) == 0
assert sp.simplify(1 + c * fc(s) - s) == 0
assert sp.simplify(cop(x, -x / (1 + c * x))) == 0
assert sp.simplify(fc(-1) + 2 / c) == 0
assert sp.simplify(cop(-2 / c, -2 / c)) == 0
assert sp.expand(cop(cop(x, y), z) - (x + y + z + c * (x * y + x * z + y * z) + c ** 2 * x * y * z)) == 0
# the remark: alpha + beta (x + y) + gamma x y is associative iff alpha gamma = beta^2 - beta, and then
# for gamma != 0 the change of variable x -> gamma x + beta turns it into multiplication
al, be, ga = sp.symbols("alpha beta gamma")
gen = lambda p, q: al + be * (p + q) + ga * p * q
assert sp.factor(sp.expand(gen(gen(x, y), z) - gen(x, gen(y, z)))) == sp.factor(-(x - z) * (al * ga - be ** 2 + be))
gen2 = lambda p, q: (be ** 2 - be) / ga + be * (p + q) + ga * p * q
assert sp.simplify(ga * gen2(x, y) + be - (ga * x + be) * (ga * y + be)) == 0
# gamma = 0: associativity forces beta in {0, 1}; beta = 1 is x + y + alpha, addition carried across
# x -> x - alpha, with neutral element -alpha; beta = 0 is the constant alpha, with no neutral element
gen0 = lambda p, q, b: al + b * (p + q)
assert set(sp.solve(sp.expand(gen0(gen0(x, y, be), z, be) - gen0(x, gen0(y, z, be), be)).coeff(x), be)) == {0, 1}
assert sp.expand(gen0((s - al), (t - al), 1) - ((s + t) - al)) == 0
assert sp.expand(gen0(-al, y, 1) - y) == 0
assert sp.expand(gen0(x, y, 0) - al) == 0  # constant: e * y = alpha for every y, so no e with e * y = y for two different y
# c = 0: * is addition
assert sp.expand(cop(x, y).subs(c, 0) - (x + y)) == 0
done("x.grp.foundations.group-axioms.14")

# --- x.grp.foundations.group-axioms.15 ----------------------------------------------
def maximal_group(n, e):
    k, m = gcd(n, e), gcd(n, e - 1)
    assert k * m == n and gcd(k, m) == 1
    return [s for s in range(n) if s % k == 0 and gcd(s, m) == 1], k, m
assert maximal_group(10, 6)[0] == [2, 4, 6, 8]
assert maximal_group(15, 6)[0] == [3, 6, 9, 12]
assert maximal_group(15, 10)[0] == [5, 10]
assert sorted(e for e in range(10) if (e * e) % 10 == e) == [0, 1, 5, 6]
assert [maximal_group(10, e)[0] for e in (0, 1, 5, 6)] == [[0], [1, 3, 7, 9], [5], [2, 4, 6, 8]]
assert sorted(sum((maximal_group(10, e)[0] for e in (0, 1, 5, 6)), [])) == list(range(10))
assert sorted(sum((maximal_group(4, e)[0] for e in (0, 1)), [])) == [0, 1, 3]
for n in range(1, 31):
    idem = [e for e in range(n) if (e * e) % n == e]
    seen = set()
    for e in idem:
        G_e = set(maximal_group(n, e)[0])
        assert not (G_e & seen)
        seen |= G_e
assert sorted(s_ % 5 for s_ in [2, 4, 6, 8]) == [1, 2, 3, 4] and [(2 * 8) % 10, (4 * 4) % 10] == [6, 6]
P_ = sp.Matrix([[1, 0], [0, 0]])
for a1, a2 in [(2, 3), (-1, sp.Rational(1, 2))]:
    Ma, Mb = sp.Matrix([[a1, 0], [0, 0]]), sp.Matrix([[a2, 0], [0, 0]])
    assert Ma * Mb == sp.Matrix([[a1 * a2, 0], [0, 0]]) and P_ * Ma == Ma == Ma * P_
for n in range(1, 13):
    idem = [e for e in range(n) if (e * e) % n == e]
    assert len(idem) == 2 ** len(sp.primefactors(n))
    for e in idem:
        G_e, k, m = maximal_group(n, e)
        assert is_group(G_e, lambda p, q, n=n: (p * q) % n) and identity_of(G_e, lambda p, q, n=n: (p * q) % n) == e
        assert len(G_e) == phi(m)
        assert sorted(s % m for s in G_e) == [r for r in range(m) if gcd(r, m) == 1] or m == 1
    for r in range(1, n + 1):
        for S in combinations(range(n), r):
            op = lambda p, q, n=n: (p * q) % n
            if is_group(S, op):
                e = identity_of(S, op)
                assert (e * e) % n == e and set(S) <= set(maximal_group(n, e)[0])
done("x.grp.foundations.group-axioms.15")

# --- x.grp.foundations.group-axioms.16 ----------------------------------------------
def count_group_operations(n):
    """Count the group operations on {0, ..., n-1}, by choosing the identity and filling the rest."""
    total = 0
    for e in range(n):
        others = [i for i in range(n) if i != e]
        cells = [(i, j) for i in others for j in others]
        for vals in product(range(n), repeat=len(cells)):
            t = {}
            for i in range(n):
                t[(e, i)] = i
                t[(i, e)] = i
            t.update(zip(cells, vals))
            if any(len({t[(i, j)] for j in range(n)}) < n for i in range(n)):
                continue
            if any(len({t[(i, j)] for i in range(n)}) < n for j in range(n)):
                continue
            if all(t[(t[(p, q)], r)] == t[(p, t[(q, r)])] for p in range(n) for q in range(n) for r in range(n)):
                total += 1
    return total
counts = [count_group_operations(n) for n in (1, 2, 3, 4)]
assert counts == [1, 2, 3, 16]


def count_by_backtracking(n):
    """The same count, filling the table cell by cell with no value twice in a row or column."""
    total = 0
    for e in range(n):
        others = [i for i in range(n) if i != e]
        cells = [(i, j) for i in others for j in others]
        t = {}
        for i in range(n):
            t[(e, i)] = i
            t[(i, e)] = i

        def fill(k):
            nonlocal total
            if k == len(cells):
                if all(t[(t[(p, q)], r)] == t[(p, t[(q, r)])] for p in range(n) for q in range(n) for r in range(n)):
                    total += 1
                return
            i, j = cells[k]
            row = {t[(i, jj)] for jj in range(n) if (i, jj) in t}
            col = {t[(ii, j)] for ii in range(n) if (ii, j) in t}
            for w in range(n):
                if w not in row and w not in col:
                    t[(i, j)] = w
                    fill(k + 1)
                    del t[(i, j)]
        fill(0)
    return total
assert [count_by_backtracking(n) for n in (1, 2, 3, 4, 5)] == [1, 2, 3, 16, 30]
done("x.grp.foundations.group-axioms.16")
