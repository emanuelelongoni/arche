"""Checks of the concrete claims in 03-first-consequences.md.

Run from anywhere: python3 lessons/groups/foundations/checks/first_consequences.py
Needs sympy (pip install sympy) for the matrix and map examples.

Permutations are tuples p with p[i - 1] the image of i, and they compose right to left as in the
lesson: mul(p, q) applies q first, then p. A finite operation is a dict (x, y) -> x * y.
"""
from itertools import combinations, permutations, product

import sympy


# --- helpers -----------------------------------------------------------------------------

def cyc(text, n):
    """The permutation of 1..n written in cycle notation, e.g. cyc('(1 2)(3 4)', 4)."""
    img = list(range(1, n + 1))
    for part in text.replace(")", "").split("(")[1:]:
        pts = [int(t) for t in part.split()]
        for i, x in enumerate(pts):
            img[x - 1] = pts[(i + 1) % len(pts)]
    return tuple(img)


def mul(*ps):
    """The product p1 p2 ... pk: apply pk first and p1 last."""
    n = len(ps[0])
    out = tuple(range(1, n + 1))
    for p in reversed(ps):
        out = tuple(p[out[i] - 1] for i in range(n))
    return out


def inv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x - 1] = i + 1
    return tuple(out)


def ident(n):
    return tuple(range(1, n + 1))


def power(p, k):
    out = ident(len(p))
    base = p if k >= 0 else inv(p)
    for _ in range(abs(k)):
        out = mul(out, base)
    return out


def all_perms(n):
    return [tuple(p) for p in permutations(range(1, n + 1))]


def closure(gens):
    n = len(gens[0])
    seen, frontier = {ident(n)}, [ident(n)]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return seen


def table_of(elts, op):
    return {(x, y): op(x, y) for x in elts for y in elts}


def is_latin(elts, t):
    s = set(elts)
    rows = all({t[(x, y)] for y in elts} == s for x in elts)
    cols = all({t[(x, y)] for x in elts} == s for y in elts)
    return rows and cols


def is_associative(elts, t):
    return all(t[(t[(x, y)], z)] == t[(x, t[(y, z)])] for x in elts for y in elts for z in elts)


def two_sided_identities(elts, t):
    return [e for e in elts if all(t[(e, x)] == x and t[(x, e)] == x for x in elts)]


def left_identities(elts, t):
    return [e for e in elts if all(t[(e, x)] == x for x in elts)]


def from_rows(symbols, rows):
    """A table given as strings of symbols, row by row, in the order of `symbols`."""
    t = {}
    for x, row in zip(symbols, rows):
        for y, z in zip(symbols, row.split()):
            t[(x, y)] = z
    return t


def done(unit):
    print("ok", unit)


S3 = all_perms(3)
E3 = ident(3)

# --- grp.foundations.pair-residues-mod-4-and-rectangle ------------------------------------
Z4 = list(range(4))
t_z4 = table_of(Z4, lambda x, y: (x + y) % 4)
# Corners of the rectangle: 1 top right, 2 top left, 3 bottom left, 4 bottom right.
rect = {"e": ident(4), "r": cyc("(1 3)(2 4)", 4), "h": cyc("(1 4)(2 3)", 4), "v": cyc("(1 2)(3 4)", 4)}
name = {p: k for k, p in rect.items()}
R = list(rect)
t_rect = {(x, y): name[mul(rect[x], rect[y])] for x in R for y in R}
assert t_rect == from_rows(R, ["e r h v", "r e v h", "h v e r", "v h r e"])
assert [t_z4[(1, y)] for y in Z4] == [1, 2, 3, 0]
for elts, t in ((Z4, t_z4), (R, t_rect)):
    assert is_latin(elts, t) and is_associative(elts, t)
assert sum(t_z4[(x, x)] == 0 for x in Z4) == 2 and sum(t_rect[(x, x)] == "e" for x in R) == 4
assert not any(all(f[t_z4[(x, y)]] == t_rect[(f[x], f[y])] for x in Z4 for y in Z4)
               for f in (dict(zip(Z4, img)) for img in permutations(R)))
done("grp.foundations.pair-residues-mod-4-and-rectangle")

# --- grp.foundations.cayley-table (instances: S_3 and the pair) -----------------------------
t_s3 = table_of(S3, mul)
assert is_latin(S3, t_s3) and is_associative(S3, t_s3)
abelian = all(mul(x, y) == mul(y, x) for x in S3 for y in S3)
symmetric = all(t_s3[(x, y)] == t_s3[(y, x)] for x in S3 for y in S3)
assert abelian == symmetric == False
assert all(t_z4[(x, y)] == t_z4[(y, x)] for x in Z4 for y in Z4)
done("grp.foundations.cayley-table (instances)")

# --- grp.foundations.eg-reversal-for-matrices-and-maps -------------------------------------
A, B = sympy.Matrix([[1, 1], [0, 1]]), sympy.Matrix([[1, 0], [1, 1]])
assert A * B == sympy.Matrix([[2, 1], [1, 1]])
assert (A * B).inv() == sympy.Matrix([[1, -1], [-1, 2]]) == B.inv() * A.inv()
assert A.inv() * B.inv() == sympy.Matrix([[2, -1], [-1, 1]]) != (A * B).inv()
x, y = sympy.symbols("x y")
f, g = (lambda t: 2 * t), (lambda t: t + 1)
f_inv, g_inv = (lambda t: t / 2), (lambda t: t - 1)
assert sympy.expand(f(g(x))) == 2 * x + 2
assert sympy.simplify(g_inv(f_inv(f(g(x)))) - x) == 0
assert sympy.simplify(f_inv(g_inv(y)) - (y - 1) / 2) == 0
assert sympy.simplify(f_inv(g_inv(f(g(x)))) - x) != 0
done("grp.foundations.eg-reversal-for-matrices-and-maps")

# --- grp.foundations.eg-table-with-no-identity ---------------------------------------------
T3 = ["1", "a", "b"]
t3 = from_rows(T3, ["1 b a", "b a 1", "a 1 b"])
assert is_latin(T3, t3)
assert left_identities(T3, t3) == [] and two_sided_identities(T3, t3) == []
assert all(t3[(s, s)] == s for s in T3)
assert t3[(t3[("1", "a")], "b")] == "b" and t3[("1", t3[("a", "b")])] == "1"
assert not is_associative(T3, t3)
done("grp.foundations.eg-table-with-no-identity")


# --- grp.foundations.eg-tables-of-order-at-most-four ---------------------------------------
def reduced_latin_squares(n, fixed=None):
    """All Latin squares on 0..n-1 whose row 0 and column 0 are the identity, with optional fixed entries."""
    fixed = fixed or {}
    cells = [(i, j) for i in range(1, n) for j in range(1, n)]
    grid = {(0, j): j for j in range(n)}
    grid.update({(i, 0): i for i in range(n)})
    out = []

    def fill(k):
        if k == len(cells):
            out.append(dict(grid))
            return
        i, j = cells[k]
        choices = [fixed[(i, j)]] if (i, j) in fixed else range(n)
        for v in choices:
            if any(grid.get((i, jj)) == v for jj in range(n)) or any(grid.get((ii, j)) == v for ii in range(n)):
                continue
            grid[(i, j)] = v
            fill(k + 1)
            del grid[(i, j)]

    for (i, j), v in fixed.items():
        if i == 0 or j == 0:
            if grid[(i, j)] != v:
                return []
    fill(0)
    return out


counts = {}
for n in range(1, 5):
    squares = reduced_latin_squares(n)
    counts[n] = len(squares)
    assert all(is_associative(list(range(n)), s) for s in squares)
assert counts == {1: 1, 2: 1, 3: 1, 4: 4}
# Order 4, symbols e, a, b, c = 0, 1, 2, 3: the four tables, sorted by the value of a*a.
sq4 = reduced_latin_squares(4)
by_aa = {}
for s in sq4:
    by_aa.setdefault(s[(1, 1)], []).append(s)
assert sorted((k, len(v)) for k, v in by_aa.items()) == [(0, 2), (2, 1), (3, 1)]
# a*a = e: one table has every square e (the rectangle), the other is cyclic generated by b.
kinds = sorted(sum(s[(i, i)] == 0 for i in range(4)) for s in by_aa[0])
assert kinds == [2, 4]
# The tables derived by hand, and the renamings named in the text.
E4 = ["e", "a", "b", "c"]
hand = {
    "aa=e, bb=e": from_rows(E4, ["e a b c", "a e c b", "b c e a", "c b a e"]),
    "aa=e, bb=a": from_rows(E4, ["e a b c", "a e c b", "b c a e", "c b e a"]),
    "aa=b": from_rows(E4, ["e a b c", "a b c e", "b c e a", "c e a b"]),
    "aa=c": from_rows(E4, ["e a b c", "a c e b", "b e c a", "c b a e"]),
}
as_ints = lambda tab: {(E4.index(x), E4.index(y)): E4.index(z) for (x, y), z in tab.items()}
assert sorted(map(lambda d: sorted(d.items()), map(as_ints, hand.values()))) == sorted(sorted(d.items()) for d in sq4)


def renames(tab, ren, target):
    return all(target[(ren[x], ren[y])] == ren[tab[(x, y)]] for x in ren for y in ren)


assert renames(hand["aa=e, bb=e"], {"e": "e", "a": "r", "b": "h", "c": "v"}, t_rect)
assert renames(hand["aa=e, bb=a"], {"e": 0, "b": 1, "a": 2, "c": 3}, t_z4)
assert renames(hand["aa=b"], {"e": 0, "a": 1, "b": 2, "c": 3}, t_z4)
assert renames(hand["aa=c"], {"e": 0, "a": 1, "c": 2, "b": 3}, t_z4)
E3s = ["e", "a", "b"]
t_three = from_rows(E3s, ["e a b", "a b e", "b e a"])
assert renames(t_three, {"e": 0, "a": 1, "b": 2}, table_of(range(3), lambda s, r: (s + r) % 3))
assert {(E3s.index(x), E3s.index(y)): E3s.index(z) for (x, y), z in t_three.items()} == reduced_latin_squares(3)[0]
done("grp.foundations.eg-tables-of-order-at-most-four")

# --- grp.foundations.false-latin-square-is-a-group-table -----------------------------------
T5 = ["e", "a", "b", "c", "d"]
t5 = from_rows(T5, ["e a b c d", "a e c d b", "b d e a c", "c b d e a", "d c a b e"])
assert is_latin(T5, t5) and two_sided_identities(T5, t5) == ["e"]
assert t5[(t5[("a", "a")], "b")] == "b" and t5[("a", t5[("a", "b")])] == "d"
assert not is_associative(T5, t5)
done("grp.foundations.false-latin-square-is-a-group-table")

# --- the two-element semigroups x*y = y (right zero) and x*y = x (left zero) --------------
P = ["p", "q"]
right_zero = {(s, t): t for s in P for t in P}
left_zero = {(s, t): s for s in P for t in P}
for t in (right_zero, left_zero):
    assert is_associative(P, t) and two_sided_identities(P, t) == []
# x*y = y: every element is a left identity, and a*e = e gives right inverses for the left identity e.
assert left_identities(P, right_zero) == P
assert all(right_zero[(a, e)] == e for a in P for e in P)
done("grp.foundations.false-left-identity-with-right-inverses")
assert all(right_zero[(a, s)] != right_zero[(a, t)] for a in P for s in P for t in P if s != t)  # left cancellation
assert any(right_zero[(s, a)] == right_zero[(t, a)] for a in P for s in P for t in P if s != t)  # no right cancellation
done("grp.foundations.false-one-sided-cancellation-suffices")
assert all({right_zero[(a, s)] for s in P} == set(P) for a in P)  # aS = S for every a
assert all({right_zero[(s, a)] for s in P} == {a} for a in P)  # Sa = {a}
done("grp.foundations.false-one-sided-division")
assert all({left_zero[(s, a)] for s in P} == set(P) for a in P)  # Sa = S for every a
assert all({left_zero[(a, s)] for s in P} == {a} for a in P)  # aS = {a}
# Part (c): the residues 0, 1 mod 2 under multiplication; 1S = S1 = S, but 0 has no inverse.
M2 = [0, 1]
t_m2 = table_of(M2, lambda s, r: s * r % 2)
assert is_associative(M2, t_m2) and two_sided_identities(M2, t_m2) == [1] and left_identities(M2, t_m2) == [1]
assert {t_m2[(1, s)] for s in M2} == set(M2) == {t_m2[(s, 1)] for s in M2}
assert all(t_m2[(0, y)] != 1 for y in M2)


def is_group(elts, t):
    ids = two_sided_identities(elts, t)
    return is_associative(elts, t) and bool(ids) and all(
        any(t[(x, y)] == ids[0] == t[(y, x)] for y in elts) for x in elts)


def zeros(elts, t):
    return [z for z in elts if all(t[(z, x)] == z and t[(x, z)] == z for x in elts)]


# "Where else": on one element the only semigroup is a group; on two elements the semigroups that
# are not groups and have no zero element are exactly x*y = x and x*y = y.
assert is_group([0], {(0, 0): 0})
found = []
for vals in product(P, repeat=4):
    t = dict(zip([(s, r) for s in P for r in P], vals))
    if is_associative(P, t) and not is_group(P, t) and not zeros(P, t):
        found.append(t)
assert sorted(map(lambda t: sorted(t.items()), found)) == sorted(sorted(t.items()) for t in (left_zero, right_zero))
done("x.grp.foundations.first-consequences.13")

# --- grp.foundations.false-inverse-of-product-keeps-the-order and false-square-of-product --
fp, gp = cyc("(1 2)", 3), cyc("(2 3)", 3)
assert mul(fp, gp) == cyc("(1 2 3)", 3) and inv(mul(fp, gp)) == cyc("(1 3 2)", 3)
assert mul(inv(gp), inv(fp)) == cyc("(1 3 2)", 3)
assert mul(inv(fp), inv(gp)) == cyc("(1 2 3)", 3) != inv(mul(fp, gp))
for a in S3:
    for b in S3:
        commute = mul(a, b) == mul(b, a)
        assert (inv(mul(a, b)) == mul(inv(a), inv(b))) == commute
        assert (power(mul(a, b), 2) == mul(power(a, 2), power(b, 2))) == commute
assert power(mul(fp, gp), 2) == cyc("(1 3 2)", 3) and mul(power(fp, 2), power(gp, 2)) == E3
done("grp.foundations.false-inverse-of-product-keeps-the-order")
done("grp.foundations.false-square-of-product")

# --- grp.foundations.eg-relation-forces-a-fifth-power (instances) and Exercise 12 ---------
# Instances only: every pair (a, b) in S_5 with a^2 = e and a b^2 a = b^3 has b^5 = e.
S5 = all_perms(5)
hits = 0
for a in S5:
    if mul(a, a) != ident(5):
        continue
    for b in S5:
        if mul(a, power(b, 2), a) == power(b, 3):
            hits += 1
            assert power(b, 5) == ident(5)
assert hits > 0
# D_5 on the vertices 1..5: b the rotation, a the reflection i -> 2 - i mod 5 (fixing vertex 1).
b5 = cyc("(1 2 3 4 5)", 5)
a5 = tuple(((2 - i) % 5) or 5 for i in range(1, 6))
assert mul(a5, a5) == ident(5) and a5 != ident(5)
assert mul(a5, power(b5, 2), a5) == power(b5, 3)
assert [k for k in range(1, 6) if power(b5, k) == ident(5)] == [5]
assert len(closure([a5, b5])) == 10
done("grp.foundations.eg-relation-forces-a-fifth-power (instances in S_5; D_5 attains |b| = 5)")
# Exercise 12: m = 1, n = 2 in S_3, attained with |b| = 3.
a3, b3 = cyc("(1 2)", 3), cyc("(1 2 3)", 3)
assert mul(a3, b3, a3) == power(b3, 2) and power(b3, 3) == E3 and b3 != E3
# The general claim b^(n^2 - m^2) = e, tested on every pair in S_4 for -6 <= m, n <= 6 (instances),
# and the remark that for m = 0 the relation gives b^n = e directly.
S4 = all_perms(4)
for a in S4:
    if mul(a, a) != ident(4):
        continue
    for b in S4:
        for m in range(-6, 7):
            for n in range(-6, 7):
                if mul(a, power(b, m), a) == power(b, n):
                    assert power(b, n * n - m * m) == ident(4)
                    if m == 0:
                        assert power(b, n) == ident(4)
# Part (d): on the residues mod k (1 <= k <= 12), a(x) = -x and b(x) = x + 1, composed right to
# left, satisfy a^2 = e and a b a = b^-1, hence a b^m a = b^-m for every m; and b has order exactly k.
for k in range(1, 13):
    # as permutations of 1..k, the residue x standing for the point x + 1
    bk = tuple(((x + 1) % k) + 1 for x in range(k))
    ak = tuple(((-x) % k) + 1 for x in range(k))
    assert mul(ak, ak) == ident(k) and mul(ak, bk, ak) == inv(bk)
    for m in range(-5, 6):
        assert mul(ak, power(bk, m), ak) == power(bk, -m)
    assert [j for j in range(1, k + 1) if power(bk, j) == ident(k)] == [k]
# The same formulas on the integers (instances on a window): a b a (x) = x - 1, and b^j(0) = j.
def a_z(x):
    return -x


def b_z(x):
    return x + 1


for x in range(-50, 51):
    assert a_z(a_z(x)) == x and a_z(b_z(a_z(x))) == x - 1 and b_z(x - 1) == x
y = 0
for j in range(1, 51):
    y = b_z(y)
    assert y == j != 0
done("x.grp.foundations.first-consequences.12")

# --- Exercise 1: solve a x b = c in S_3 ------------------------------------------------------
a1, b1, c1 = cyc("(1 2 3)", 3), cyc("(1 2)", 3), cyc("(2 3)", 3)
x1 = mul(inv(a1), c1, inv(b1))
assert x1 == cyc("(1 2 3)", 3) and mul(a1, x1, b1) == c1
assert [x for x in S3 if mul(a1, x, b1) == c1] == [x1]
assert mul(inv(a1), inv(b1), c1) == E3 and mul(a1, E3, b1) != c1
assert mul(c1, inv(a1), inv(b1)) != x1
done("x.grp.foundations.first-consequences.01")

# --- Exercise 2(b): a monoid with an idempotent other than the identity ----------------------
assert 0 * 0 == 0 and 0 != 1
assert 0 * 1 == 0 * 2 and 1 != 2  # 0 cannot be cancelled
# Finite witnesses: the residues mod 2 and mod 4 under multiplication, identity 1.
for n, idem in ((2, [0, 1]), (4, [0, 1])):
    t = table_of(range(n), lambda s, r: s * r % n)
    assert is_associative(list(range(n)), t) and two_sided_identities(list(range(n)), t) == [1]
    assert [x for x in range(n) if t[(x, x)] == x] == idem
done("x.grp.foundations.first-consequences.02")

# --- Exercise 4: the units mod 5 and mod 8 ---------------------------------------------------
for n, want_squares in ((5, 2), (8, 4)):
    U = [u for u in range(1, n) if sympy.gcd(u, n) == 1]
    t = table_of(U, lambda s, r: s * r % n)
    assert len(U) == 4 and is_latin(U, t) and is_associative(U, t)
    assert all(t[(s, r)] == t[(r, s)] for s in U for r in U)
    assert sum(t[(s, s)] == 1 for s in U) == want_squares
t8 = table_of([1, 3, 5, 7], lambda s, r: s * r % 8)
assert [t8[(3, r)] for r in [1, 3, 5, 7]] == [3, 1, 7, 5]
assert [t8[(5, r)] for r in [1, 3, 5, 7]] == [5, 7, 1, 3]
assert [t8[(7, r)] for r in [1, 3, 5, 7]] == [7, 5, 3, 1]
ren8 = {1: "e", 3: "h", 5: "v", 7: "r"}
assert all(ren8[t8[(s, r)]] == t_rect[(ren8[s], ren8[r])] for s in ren8 for r in ren8)
for img in permutations(["r", "h", "v"]):  # every renaming with 1 -> e works
    ren = dict(zip([1, 3, 5, 7], ["e", *img]))
    assert all(ren[t8[(s, r)]] == t_rect[(ren[s], ren[r])] for s in ren for r in ren)
t5u = table_of([1, 2, 3, 4], lambda s, r: s * r % 5)
assert [[t5u[(s, r)] for r in [1, 2, 3, 4]] for s in [1, 2, 3, 4]] == [[1, 2, 3, 4], [2, 4, 1, 3], [3, 1, 4, 2], [4, 3, 2, 1]]
assert [pow(2, k, 5) for k in range(5)] == [1, 2, 4, 3, 1]
ren5 = {1: 0, 2: 1, 4: 2, 3: 3}
assert all(ren5[t5u[(s, r)]] == t_z4[(ren5[s], ren5[r])] for s in ren5 for r in ren5)
done("x.grp.foundations.first-consequences.04")

# --- Exercise 6: (ab)^k = a^k b^k for k = -1, 2, 3 -------------------------------------------
p3 = 3


def mat_mul(m1, m2):
    return tuple(tuple(sum(m1[i][k] * m2[k][j] for k in range(3)) % p3 for j in range(3)) for i in range(3))


I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
H = [((1, u, w), (0, 1, v), (0, 0, 1)) for u, v, w in product(range(3), repeat=3)]
assert len(set(H)) == 27
assert all(mat_mul(m1, m2) in H for m1 in H for m2 in H)
for m1 in H:
    for m2 in H:
        u1, w1, v1 = m1[0][1], m1[0][2], m1[1][2]
        u2, w2, v2 = m2[0][1], m2[0][2], m2[1][2]
        pr = mat_mul(m1, m2)
        assert (pr[0][1], pr[1][2], pr[0][2]) == ((u1 + u2) % 3, (v1 + v2) % 3, (w1 + w2 + u1 * v2) % 3)
for m in H:
    u, w, v = m[0][1], m[0][2], m[1][2]
    assert mat_mul(m, ((1, -u % 3, (u * v - w) % 3), (0, 1, -v % 3), (0, 0, 1))) == I3
cube = lambda m: mat_mul(m, mat_mul(m, m))
assert all(cube(m) == I3 for m in H)
assert all(cube(mat_mul(m1, m2)) == mat_mul(cube(m1), cube(m2)) for m1 in H for m2 in H)
X, Y = ((1, 1, 0), (0, 1, 0), (0, 0, 1)), ((1, 0, 0), (0, 1, 1), (0, 0, 1))
assert mat_mul(X, Y) == ((1, 1, 1), (0, 1, 1), (0, 0, 1)) and mat_mul(Y, X) == ((1, 1, 0), (0, 1, 1), (0, 0, 1))
done("x.grp.foundations.first-consequences.06")

# --- Exercise 7 (find-flaw): the conclusion fails for x*y = y, already checked above ---------
done("x.grp.foundations.first-consequences.07 (witness: the semigroup x*y = y)")

# --- Exercise 10: completing a table of order 6 ---------------------------------------------
L6 = ["e", "a", "b", "c", "d", "f"]
ix = {s: i for i, s in enumerate(L6)}
given_a = {("a", "a"): "b", ("a", "b"): "e", ("c", "c"): "e", ("c", "a"): "d", ("a", "c"): "f"}
fixed = {(ix[s], ix[t]): ix[v] for (s, t), v in given_a.items()}
completions = [s for s in reduced_latin_squares(6, fixed) if is_associative(list(range(6)), s)]
assert len(completions) == 1
sol = {(L6[i], L6[j]): L6[v] for (i, j), v in completions[0].items()}
assert sol == from_rows(L6, [
    "e a b c d f",
    "a b e f c d",
    "b e a d f c",
    "c d f e a b",
    "d f c b e a",
    "f c d a b e",
])
# The renaming into S_3 with a = (1 2 3), c = (1 2).
aS, cS = cyc("(1 2 3)", 3), cyc("(1 2)", 3)
toS3 = {"e": E3, "a": aS, "b": mul(aS, aS), "c": cS, "d": mul(cS, aS), "f": mul(aS, cS)}
assert len(set(toS3.values())) == 6
assert toS3["d"] == cyc("(2 3)", 3) and toS3["f"] == cyc("(1 3)", 3)
assert all(toS3[sol[(s, t)]] == mul(toS3[s], toS3[t]) for s in L6 for t in L6)
# Part (b): c c = a, c a = d, a c = f admits no group table.
given_b = {("c", "c"): "a", ("c", "a"): "d", ("a", "c"): "f"}
fixed_b = {(ix[s], ix[t]): ix[v] for (s, t), v in given_b.items()}
latin_b = reduced_latin_squares(6, fixed_b)
assert latin_b and not any(is_associative(list(range(6)), s) for s in latin_b)
done("x.grp.foundations.first-consequences.10")

# --- Exercise 11 (instance): a finite set of permutations closed under composition -----------
gens = [cyc("(1 2 3 4)", 4), cyc("(1 3)", 4)]
Pset = closure(gens)
assert len(Pset) == 8 and ident(4) in Pset and all(inv(p) in Pset for p in Pset)
done("x.grp.foundations.first-consequences.11 (instance only)")

# --- Exercise 14 (instances): idempotents in finite semigroups --------------------------------
# The full transformation monoid on 3 points: every element has an idempotent power a^(ik).
maps3 = list(product(range(3), repeat=3))
comp = lambda s, t: tuple(s[t[i]] for i in range(3))
for m in maps3:
    pw, seq = m, [m]
    while True:
        pw = comp(pw, m)
        if pw in seq:
            i = seq.index(pw) + 1  # a^i = a^(len(seq) + 1)
            k = len(seq) + 1 - i
            break
        seq.append(pw)
    e = m
    for _ in range(i * k - 1):
        e = comp(e, m)
    assert comp(e, e) == e
done("x.grp.foundations.first-consequences.14 (instances in the maps of a 3-element set)")

# --- Exercise 15: |A| > |G|/2 gives A A = G ------------------------------------------------
for k in range(4, 7):
    for A_ in combinations(S3, k):
        assert {mul(s, t) for s in A_ for t in A_} == set(S3)
Z2 = [0, 1]
assert {(s + t) % 2 for s in [0] for t in [0]} == {0}
Z4A = [0, 1]
assert {(s + t) % 4 for s in Z4A for t in Z4A} == {0, 1, 2}
done("x.grp.foundations.first-consequences.15 (all subsets of S_3; sharpness witnesses)")
