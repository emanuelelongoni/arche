"""Checks of the concrete claims in 01-binary-operations.md.

Run from anywhere: python3 checks/binary_operations.py (from the cluster directory) or with a full path.
Needs sympy (pip install sympy). Maps of a finite set {1, ..., n} are tuples (f(1), ..., f(n)),
and compose(f, g) is the lesson's f o g: apply g first, then f.
"""
import random
from fractions import Fraction
from itertools import permutations, product

import sympy as sp


def done(unit):
    print("ok", unit)


# --- helpers ----------------------------------------------------------------------------

def compose(f, g):
    """The map x -> f(g(x)) on {1, ..., n}, maps given as tuples of values."""
    return tuple(f[g[x] - 1] for x in range(len(g)))


def all_maps(n):
    return [tuple(t) for t in product(range(1, n + 1), repeat=n)]


def table_op(elements, rows):
    """A binary operation from a table: rows[x][j] is x * (elements[j])."""
    idx = {x: j for j, x in enumerate(elements)}
    return lambda x, y: rows[x][idx[y]]


def is_assoc(E, f):
    return all(f(f(x, y), z) == f(x, f(y, z)) for x in E for y in E for z in E)


def is_comm(E, f):
    return all(f(x, y) == f(y, x) for x in E for y in E)


def left_neutrals(E, f):
    return [l for l in E if all(f(l, x) == x for x in E)]


def right_neutrals(E, f):
    return [r for r in E if all(f(x, r) == x for x in E)]


def neutrals(E, f):
    return [e for e in left_neutrals(E, f) if e in right_neutrals(E, f)]


def ops_on(n):
    """Every binary operation on {0, ..., n-1}, as a function."""
    E = range(n)
    for t in product(E, repeat=n * n):
        yield (lambda t: (lambda x, y: t[x * n + y]))(t)


ID3 = (1, 2, 3)
MAPS3 = all_maps(3)

# --- grp.foundations.pair-adding-and-composing ------------------------------------------
assert (2 + 3) + 4 == 2 + (3 + 4) == 9 and 2 + 3 == 3 + 2 and 5 + 0 == 0 + 5 == 5
f, g, h = (2, 3, 1), (1, 1, 3), (3, 2, 2)
assert compose(g, h) == (3, 1, 1)
assert compose(f, compose(g, h)) == (1, 2, 2)
assert compose(f, g) == (2, 2, 1)
assert compose(compose(f, g), h) == (1, 2, 2)
assert compose(g, f) == (1, 3, 1) != compose(f, g)
assert len(MAPS3) == 27
assert all(compose(compose(a, b), c) == compose(a, compose(b, c)) for a in MAPS3 for b in MAPS3 for c in MAPS3)
assert all(compose(ID3, a) == a == compose(a, ID3) for a in MAPS3)
undoable = [a for a in MAPS3 if any(compose(b, a) == ID3 for b in MAPS3)]
assert sorted(undoable) == sorted(permutations((1, 2, 3)))
done("grp.foundations.pair-adding-and-composing")

# --- grp.foundations.operation (number of tables) ----------------------------------------
for n in (1, 2, 3):
    assert sum(1 for _ in ops_on(n)) == n ** (n * n)
done("grp.foundations.operation")

# --- grp.foundations.neutral-element-unique (instances) ----------------------------------
for n in (1, 2, 3):
    for op in ops_on(n):
        E = range(n)
        for l in left_neutrals(E, op):
            for r in right_neutrals(E, op):
                assert l == r
done("grp.foundations.neutral-element-unique (instances: every operation on 1, 2, 3 points)")

# --- grp.foundations.generalised-associativity (instances) -------------------------------

def bracketings(seq, op):
    """The set of values of all bracketings of the sequence."""
    if len(seq) == 1:
        return {seq[0]}
    out = set()
    for k in range(1, len(seq)):
        for x in bracketings(seq[:k], op):
            for y in bracketings(seq[k:], op):
                out.add(op(x, y))
    return out


def count_bracketings(n):
    if n == 1:
        return 1
    return sum(count_bracketings(k) * count_bracketings(n - k) for k in range(1, n))


assert [count_bracketings(n) for n in range(1, 7)] == [1, 1, 2, 5, 14, 42]
random.seed(1)
for _ in range(200):
    seq = [random.choice(MAPS3) for _ in range(random.randint(1, 6))]
    assert len(bracketings(seq, compose)) == 1
assert bracketings([1, 1, 1], lambda a, b: a - b) == {-1, 1}
done("grp.foundations.generalised-associativity (instances)")

# --- grp.foundations.powers-in-a-monoid (instances) --------------------------------------

def power(a, n, op=compose, e=ID3):
    out = e
    for _ in range(n):
        out = op(out, a)
    return out


for a in MAPS3:
    for m in range(4):
        for n in range(4):
            assert power(a, m + n) == compose(power(a, m), power(a, n))
            assert power(power(a, m), n) == power(a, m * n)
for a in MAPS3:
    for b in MAPS3:
        if compose(a, b) == compose(b, a):
            for n in range(5):
                assert power(compose(a, b), n) == compose(power(a, n), power(b, n))
done("grp.foundations.powers-in-a-monoid (instances)")

# --- grp.foundations.powers-in-a-monoid.proof-count-the-factors (instances) ---------------
# every replacement of an adjacent b, a by a, b lowers the number of out-of-order pairs
# (a b at the earlier position, an a at the later one) by exactly one

def out_of_order(seq):
    return sum(1 for i in range(len(seq)) for j in range(i + 1, len(seq)) if seq[i] == "b" and seq[j] == "a")


for length in range(2, 9):
    for seq in product("ab", repeat=length):
        for i in range(length - 1):
            if seq[i] == "b" and seq[i + 1] == "a":
                swapped = seq[:i] + ("a", "b") + seq[i + 2:]
                assert out_of_order(swapped) == out_of_order(seq) - 1
        if out_of_order(seq) > 0:
            assert any(seq[i] == "b" and seq[i + 1] == "a" for i in range(length - 1))
done("grp.foundations.powers-in-a-monoid.proof-count-the-factors (instances: a/b sequences of length 2 to 8)")

# --- grp.foundations.eg-integers-as-two-monoids ------------------------------------------
units_mult = [a for a in range(-20, 21) if any(a * b == 1 for b in range(-20, 21))]
assert units_mult == [-1, 1]
done("grp.foundations.eg-integers-as-two-monoids")

# --- grp.foundations.eg-maps-of-a-set-under-composition ----------------------------------
c1, c2 = (1, 1, 1), (2, 2, 2)
assert compose(c1, c2) == c1 and compose(c2, c1) == c2
c1_2, c2_2, sw = (1, 1), (2, 2), (2, 1)
assert compose(c1_2, c2_2) == c1_2 and compose(c2_2, c1_2) == c2_2
E12, E21 = sp.Matrix([[0, 1], [0, 0]]), sp.Matrix([[0, 0], [1, 0]])
assert E12 * E21 == sp.Matrix([[1, 0], [0, 0]]) and E21 * E12 == sp.Matrix([[0, 0], [0, 1]])
done("grp.foundations.eg-maps-of-a-set-under-composition")

# --- grp.foundations.eg-cross-product ----------------------------------------------------
i, j, k = sp.Matrix([1, 0, 0]), sp.Matrix([0, 1, 0]), sp.Matrix([0, 0, 1])
u = sp.Matrix(sp.symbols("u1:4"))
v = sp.Matrix(sp.symbols("v1:4"))
assert i.cross(i).cross(j) == sp.zeros(3, 1)
assert i.cross(i.cross(j)) == -j
assert i.cross(j) == k and j.cross(i) == -k and j.cross(k) == i and k.cross(i) == j
w = sp.Matrix(sp.symbols("w1:4"))
assert sp.expand(u.cross(v.cross(w)) + v.cross(w.cross(u)) + w.cross(u.cross(v))) == sp.zeros(3, 1)
assert sp.expand(u.cross(v).dot(v)) == 0
done("grp.foundations.eg-cross-product")

# --- grp.foundations.eg-square-then-multiply ---------------------------------------------
sq = lambda a, b: a * a * b
assert sq(sq(2, 1), 1) == 16 and sq(2, sq(1, 1)) == 4
a_, b_, c_ = sp.symbols("a b c")
assert sp.expand(sq(sq(a_, b_), c_)) == a_**4 * b_**2 * c_ and sp.expand(sq(a_, sq(b_, c_))) == a_**2 * b_**2 * c_
R = range(-30, 31)
assert [l for l in R if all(sq(l, x) == x for x in R)] == [-1, 1]
assert [r for r in R if all(sq(x, r) == x for x in R)] == []
assert sq(1, -1) == -1 != 1 and sq(-1, 1) == 1 != -1  # x = 1 needs r = 1, x = -1 needs r = -1
assert sq(-17, 1) == 289 and sq(1, -17) == -17 and sq(2, 1) != sq(1, 2)
done("grp.foundations.eg-square-then-multiply")

# --- grp.foundations.eg-subsets-of-a-monoid ----------------------------------------------

def subsets(xs):
    xs = list(xs)
    return [frozenset(x for x, keep in zip(xs, bits) if keep) for bits in product((0, 1), repeat=len(xs))]


def set_product(op):
    return lambda A, B: frozenset(op(a, b) for a in A for b in B)


MAPS2 = all_maps(2)
PM = subsets(MAPS2)
sp_op = set_product(compose)
assert len(PM) == 16
assert is_assoc(PM, sp_op)
assert neutrals(PM, sp_op) == [frozenset({(1, 2)})]
assert all(sp_op(frozenset(), A) == frozenset() == sp_op(A, frozenset()) for A in PM)
done("grp.foundations.eg-subsets-of-a-monoid")

# --- grp.foundations.eg-table-without-neutral-element ------------------------------------
L = ["1", "a", "b"]
latin = table_op(L, {"1": ["1", "b", "a"], "a": ["b", "a", "1"], "b": ["a", "1", "b"]})
assert neutrals(L, latin) == [] and left_neutrals(L, latin) == [] and right_neutrals(L, latin) == []
assert is_comm(L, latin) and all(latin(x, x) == x for x in L)
assert all(sorted(latin(x, y) for y in L) == sorted(L) for x in L)  # each row lists every element once
assert latin(latin("1", "1"), "a") == "b" and latin("1", latin("1", "a")) == "a"
done("grp.foundations.eg-table-without-neutral-element")

# --- grp.foundations.eg-closure-inside-the-reals -----------------------------------------
assert Fraction(-1, 2) * Fraction(-1, 3) == Fraction(1, 6) > 0
evens = range(-20, 21, 2)
assert all((-x) % 2 == 0 and (x + y) % 2 == 0 and (x * y) % 2 == 0 for x in evens for y in evens)
assert 0 in evens and 1 not in evens
done("grp.foundations.eg-closure-inside-the-reals")

# --- grp.foundations.eg-subtraction -----------------------------------------------------
assert (1 - 1) - 1 == -1 and 1 - (1 - 1) == 1
assert all(x - 0 == x for x in range(-5, 6)) and 0 - 1 == -1 and 1 - 2 != 2 - 1
done("grp.foundations.eg-subtraction")

# --- grp.foundations.false-commutative-implies-associative ------------------------------
mean = lambda x, y: Fraction(x + y, 2)
assert mean(mean(0, 0), 4) == 2 and mean(0, mean(0, 4)) == 1
dist = lambda x, y: abs(x - y)
assert dist(dist(1, 2), 3) == 2 and dist(1, dist(2, 3)) == 0
done("grp.foundations.false-commutative-implies-associative")

# --- grp.foundations.false-left-neutral-element-is-unique --------------------------------
for n in (2, 3, 4):
    E = range(n)
    right = lambda x, y: y
    assert is_assoc(E, right) and left_neutrals(E, right) == list(E) and right_neutrals(E, right) == []
done("grp.foundations.false-left-neutral-element-is-unique")

# --- grp.foundations.false-one-sided-inverse-is-two-sided --------------------------------
s = lambda n: n + 1
t = lambda n: n - 1 if n >= 1 else 0
assert all(t(s(n)) == n for n in range(100))
assert s(t(0)) == 1 and all(s(n) != 0 for n in range(100))
t5 = lambda n: n - 1 if n >= 1 else 5
assert all(t5(s(n)) == n for n in range(100)) and t5(0) != t(0)
done("grp.foundations.false-one-sided-inverse-is-two-sided")

# --- grp.foundations.false-powers-of-a-product-split -------------------------------------
sw2, k1 = (2, 1), (1, 1)
ab2 = compose(sw2, k1)
assert ab2 == (2, 2) and compose(ab2, ab2) == (2, 2)
assert compose(sw2, sw2) == (1, 2) and compose(k1, k1) == k1
assert compose(compose(sw2, sw2), compose(k1, k1)) == (1, 1) != compose(ab2, ab2)
assert compose(k1, sw2) == (1, 1) != ab2
done("grp.foundations.false-powers-of-a-product-split")

# --- grp.foundations.false-inverses-agree-without-associativity --------------------------
U = ["e", "u", "v"]
uv = table_op(U, {"e": ["e", "u", "v"], "u": ["u", "e", "e"], "v": ["v", "e", "e"]})
assert neutrals(U, uv) == ["e"]
assert [x for x in U if uv("u", x) == "e" == uv(x, "u")] == ["u", "v"]
assert uv("v", uv("u", "u")) == "v" and uv(uv("v", "u"), "u") == "u"
done("grp.foundations.false-inverses-agree-without-associativity")

# --- x.grp.foundations.binary-operations.01 ----------------------------------------------
assert 1 - 2 < 0 and Fraction(0 + 1, 2) == Fraction(1, 2) and Fraction(1, 2).denominator != 1
assert sp.Matrix([1, 0, 0]).dot(sp.Matrix([1, 0, 0])) == 1
done("x.grp.foundations.binary-operations.01")

# --- x.grp.foundations.binary-operations.02 ----------------------------------------------
assert 1 + 2 == 3 and 3 not in {2 ** e for e in range(-5, 6)}           # powers of 2 under +
assert Fraction(1, 2) * Fraction(1, 2) == Fraction(1, 4)                 # 2^k times 2^l
assert (1 + 1) % 3 == 2 and (-1) % 3 == 2                                # 1 mod 3: + and negation
xa, xb = sp.symbols("xa xb", integer=True)
assert sp.expand((3 * xa + 1) * (3 * xb + 1) - 1) == sp.expand(3 * (3 * xa * xb + xa + xb))
assert sp.sqrt(2) + (-sp.sqrt(2)) == 0 and sp.sqrt(2) * sp.sqrt(2) == 2  # irrationals
assert Fraction(1, 2) + Fraction(1, 2) == 1                              # (0, 1) under +
assert 1 + 1 == 2 and 2 not in {-1, 0, 1}                                # {-1, 0, 1} under +
assert {x * y for x in (-1, 0, 1) for y in (-1, 0, 1)} <= {-1, 0, 1}
p1, q1, p2, q2 = sp.symbols("p1 q1 p2 q2", integer=True)
prod_ = sp.expand((p1 + q1 * sp.sqrt(2)) * (p2 + q2 * sp.sqrt(2)))
assert sp.expand(prod_ - ((p1 * p2 + 2 * q1 * q2) + (p1 * q2 + q1 * p2) * sp.sqrt(2))) == 0
done("x.grp.foundations.binary-operations.02")

# --- x.grp.foundations.binary-operations.03 ----------------------------------------------
P3 = ["p", "q", "r"]
T1 = table_op(P3, {"p": ["p", "p", "p"], "q": ["p", "q", "q"], "r": ["p", "q", "r"]})
T2 = table_op(P3, {"p": ["r", "p", "q"], "q": ["p", "q", "r"], "r": ["q", "r", "p"]})
T3 = table_op(P3, {"p": ["p", "q", "r"], "q": ["q", "r", "q"], "r": ["r", "r", "q"]})
T4 = table_op(P3, {"p": ["p", "p", "p"], "q": ["q", "q", "q"], "r": ["r", "r", "r"]})
expected = {  # associative, commutative, left neutral, right neutral
    "T1": (T1, True, True, ["r"], ["r"]),
    "T2": (T2, True, True, ["q"], ["q"]),
    "T3": (T3, False, False, ["p"], ["p"]),
    "T4": (T4, True, False, [], ["p", "q", "r"]),
}
for name, (op, a, c, ln, rn) in expected.items():
    assert is_assoc(P3, op) == a and is_comm(P3, op) == c, name
    assert left_neutrals(P3, op) == ln and right_neutrals(P3, op) == rn, name
order = {"p": 0, "q": 1, "r": 2}
assert all(T1(x, y) == min(x, y, key=order.get) for x in P3 for y in P3)
relabel = {"q": 0, "r": 1, "p": 2}
assert all(relabel[T2(x, y)] == (relabel[x] + relabel[y]) % 3 for x in P3 for y in P3)
assert T3(T3("q", "q"), "r") == "q" and T3("q", T3("q", "r")) == "r"
assert T3("q", "r") == "q" and T3("r", "q") == "r"
done("x.grp.foundations.binary-operations.03")

# --- x.grp.foundations.binary-operations.04 ----------------------------------------------
for n in (1, 2, 3):
    E = range(n)
    ops = list(ops_on(n))
    assert len(ops) == n ** (n * n)
    assert sum(is_comm(E, op) for op in ops) == n ** (n * (n + 1) // 2)
    assert sum(bool(neutrals(E, op)) for op in ops) == n * n ** ((n - 1) ** 2)
    assert sum(len(neutrals(E, op)) for op in ops) == n * n ** ((n - 1) ** 2)  # never two
assert (2 ** 4, 2 ** 3, 2 * 2 ** 1) == (16, 8, 4) and (3 ** 9, 3 ** 6, 3 * 3 ** 4) == (19683, 729, 243)
done("x.grp.foundations.binary-operations.04")

# --- x.grp.foundations.binary-operations.05 ----------------------------------------------
two_left = table_op(P3, {"p": ["p", "q", "r"], "q": ["p", "q", "r"], "r": ["r", "r", "r"]})
assert is_assoc(P3, two_left)
assert left_neutrals(P3, two_left) == ["p", "q"] and right_neutrals(P3, two_left) == []
done("x.grp.foundations.binary-operations.05")

# --- x.grp.foundations.binary-operations.06 ----------------------------------------------
idem = [a for a in MAPS3 if compose(a, a) == a]
assert c1 in idem and (1, 1, 3) in idem
assert [a for a in idem if a in undoable] == [ID3]
assert 0 * 0 == 0
done("x.grp.foundations.binary-operations.06")

# --- x.grp.foundations.binary-operations.07 ----------------------------------------------
for a in undoable:
    a_inv = next(b for b in MAPS3 if compose(b, a) == ID3)
    for n in range(7):
        assert compose(power(a, n), power(a_inv, n)) == ID3 == compose(power(a_inv, n), power(a, n))
done("x.grp.foundations.binary-operations.07 (instances: the bijections of three points)")

# --- x.grp.foundations.binary-operations.09 ----------------------------------------------
assert len(bracketings([1, 1, 1], lambda a, b: a - b)) == 2
done("x.grp.foundations.binary-operations.09")

# --- x.grp.foundations.binary-operations.10 ----------------------------------------------
a2, b2 = (1, 1), (2, 1)   # constant map with value 1, and the swap of {1, 2}
ab = compose(a2, b2)
assert ab == a2 and compose(a2, a2) == a2 and compose(b2, b2) == (1, 2)
assert compose(ab, ab) == compose(compose(a2, a2), compose(b2, b2)) == a2
assert compose(b2, a2) == (2, 2) != ab
done("x.grp.foundations.binary-operations.10")

# --- x.grp.foundations.binary-operations.11 ----------------------------------------------
for n in (1, 2, 3):
    Mn, idn = all_maps(n), tuple(range(1, n + 1))
    for fm in Mn:
        inj = len(set(fm)) == n
        surj = set(fm) == set(idn)
        assert any(compose(gm, fm) == idn for gm in Mn) == inj
        assert any(compose(fm, gm) == idn for gm in Mn) == surj
        assert any(compose(gm, fm) == idn == compose(fm, gm) for gm in Mn) == (inj and surj)
done("x.grp.foundations.binary-operations.11")

# --- x.grp.foundations.binary-operations.12 ----------------------------------------------
x_, y_ = sp.symbols("x y")
D = lambda z: sp.Matrix([[z, 0], [0, 0]])
assert D(x_) * D(y_) == D(x_ * y_)
assert D(1) * D(x_) == D(x_) == D(x_) * D(1) and D(1) != sp.eye(2)
assert D(1) * D(1) == D(1) and D(1).det() == 0
done("x.grp.foundations.binary-operations.12")

# --- x.grp.foundations.binary-operations.13 ----------------------------------------------
for a in MAPS3:
    for b in MAPS3:
        if compose(a, b) == ID3:
            assert compose(b, a) == ID3
F2 = [sp.Matrix(2, 2, list(t)) for t in product((0, 1), repeat=4)]
I2 = sp.eye(2)
mod2 = lambda m: m.applyfunc(lambda z: z % 2)
for A in F2:
    for B in F2:
        if mod2(A * B) == I2:
            assert mod2(B * A) == I2
done("x.grp.foundations.binary-operations.13 (instances: maps of three points, 2 by 2 matrices mod 2)")

# --- x.grp.foundations.binary-operations.14 ----------------------------------------------

def units(E, op, e):
    return [x for x in E if any(op(x, y) == e == op(y, x) for y in E)]


for (Mo, op, e) in ((MAPS2, compose, (1, 2)), (list(range(3)), lambda x, y: (x + y) % 3, 0),
                    (list(range(4)), lambda x, y: (x * y) % 4, 1)):
    P = subsets(Mo)
    sop = set_product(op)
    assert sorted(units(P, sop, frozenset({e})), key=sorted) == \
        sorted((frozenset({u_}) for u_ in units(Mo, op, e)), key=sorted)
assert len(subsets(range(3))) == 8
done("x.grp.foundations.binary-operations.14")

# --- x.grp.foundations.binary-operations.15 ----------------------------------------------
random.seed(2)
for _ in range(200):
    seq = [random.randrange(1, 50) for _ in range(random.randint(1, 7))]
    perm = random.sample(seq, len(seq))
    prod1 = prod2 = 1
    for z in seq:
        prod1 = (prod1 * z) % 101
    for z in perm:
        prod2 = (prod2 * z) % 101
    assert prod1 == prod2
done("x.grp.foundations.binary-operations.15 (instances: multiplication mod 101)")

# --- x.grp.foundations.binary-operations.16 ----------------------------------------------
names = {
    (0, 0, 0, 0): "zero", (0, 0, 0, 1): "and", (0, 0, 1, 1): "first", (0, 1, 0, 1): "second",
    (0, 1, 1, 0): "xor", (0, 1, 1, 1): "or", (1, 0, 0, 1): "xnor", (1, 1, 1, 1): "one",
    (1, 0, 0, 0): "nor", (1, 1, 1, 0): "nand",
}
assoc2, comm2, neut2 = [], [], []
for t in product((0, 1), repeat=4):
    op = (lambda t: (lambda x, y: t[2 * x + y]))(t)
    if is_assoc((0, 1), op):
        assoc2.append(t)
    if is_comm((0, 1), op):
        comm2.append(t)
    if neutrals((0, 1), op):
        neut2.append((t, neutrals((0, 1), op)))
assert sorted(names[t] for t in assoc2) == sorted(["zero", "and", "first", "second", "xor", "or", "xnor", "one"])
assert sorted(names[t] for t in comm2) == sorted(["zero", "and", "xor", "or", "nor", "xnor", "nand", "one"])
assert len(set(assoc2) & set(comm2)) == 6
assert all((1, 0, 0, 1)[2 * x + y] == (x + y + 1) % 2 for x in (0, 1) for y in (0, 1))
assert all((0, 1, 1, 0)[2 * x + y] == (x + y) % 2 for x in (0, 1) for y in (0, 1))
assert sorted((names[t], e) for t, e in neut2) == [("and", [1]), ("or", [0]), ("xnor", [1]), ("xor", [0])]
E3 = range(3)
with_neutral = [op for op in ops_on(3) if neutrals(E3, op)]
assert len(with_neutral) == 243 and sum(is_assoc(E3, op) for op in with_neutral) == 33
assert sum(is_assoc(E3, op) for op in ops_on(3)) == 113
witnesses = {(0, 0, 1, 0): (1, 0, 1), (0, 1, 0, 0): (1, 0, 1), (1, 0, 1, 0): (0, 0, 0), (1, 1, 0, 0): (0, 0, 0),
             (1, 0, 1, 1): (0, 1, 0), (1, 1, 0, 1): (0, 1, 0), (1, 0, 0, 0): (0, 0, 1), (1, 1, 1, 0): (1, 1, 0)}
assert set(witnesses) == set(product((0, 1), repeat=4)) - set(assoc2)
for t, (x, y, z) in witnesses.items():
    op = (lambda t: (lambda x, y: t[2 * x + y]))(t)
    assert op(op(x, y), z) != op(x, op(y, z))
W = ["e", "a", "b"]
w = table_op(W, {"e": ["e", "a", "b"], "a": ["a", "b", "a"], "b": ["b", "a", "a"]})
assert neutrals(W, w) == ["e"] and w(w("a", "a"), "b") == "a" and w("a", w("a", "b")) == "b"
done("x.grp.foundations.binary-operations.16")

# --- x.grp.foundations.binary-operations.17 ----------------------------------------------
a, b, c, p, q, r, s_ = sp.symbols("a b c p q r s")
op = lambda x, y, p=p, q=q, r=r, s=s_: r + p * x + q * y + s * x * y
diff = sp.Poly(sp.expand(op(op(a, b), c) - op(a, op(b, c))), a, b, c)
coeffs = {m: sp.expand(v) for m, v in diff.as_dict().items()}
assert coeffs == {(0, 0, 0): sp.expand(r * (p - q)), (1, 0, 0): sp.expand(p**2 - p - r * s_),
                  (0, 0, 1): sp.expand(q - q**2 + r * s_), (1, 0, 1): sp.expand(s_ * (p - q))}
families = [
    dict(p=0, q=0, r=r, s=0),             # constant r
    dict(p=1, q=1, r=r, s=0),             # a + b + r
    dict(p=1, q=0, r=0, s=0),             # a
    dict(p=0, q=1, r=0, s=0),             # b
    dict(p=q, q=q, r=(q**2 - q) / s_, s=s_),  # s != 0
]
for fam in families:
    o = lambda x, y: op(x, y, **fam)
    assert sp.simplify(o(o(a, b), c) - o(a, o(b, c))) == 0
for rv in (0, 3, sp.Rational(-5, 2)):
    o = lambda x, y: op(x, y, p=1, q=1, r=rv, s=0)
    assert sp.simplify(o(o(a, b), c) - o(a, o(b, c))) == 0 and o(-rv, b) == b == o(b, -rv)
    assert sp.simplify(o(a, -a - 2 * rv) - (-rv)) == 0
    o = lambda x, y: op(x, y, p=0, q=0, r=rv, s=0)
    assert o(o(a, b), c) == o(a, o(b, c)) == rv
# s != 0: phi(x) = s x + q carries * to multiplication; neutral (1 - q)/s; absorbing -q/s
o = lambda x, y: op(x, y, p=q, q=q, r=(q**2 - q) / s_, s=s_)
phi = lambda x: s_ * x + q
assert sp.simplify(phi(o(a, b)) - phi(a) * phi(b)) == 0
e_ = (1 - q) / s_
assert sp.simplify(o(e_, b) - b) == 0 and sp.simplify(o(b, e_) - b) == 0
assert sp.simplify(o(-q / s_, b) + q / s_) == 0
# the factorisation that suggests phi: s (a * b) + q = (s a + q)(s b + q)
assert sp.expand(s_ * o(a, b) + q - (s_ * a + q) * (s_ * b + q)) == 0
# a is invertible exactly when a != -q/s, with inverse phi^{-1}(1 / phi(a))
inv = (1 / (s_ * a + q) - q) / s_
assert sp.simplify(o(a, inv) - e_) == 0 and sp.simplify(o(inv, a) - e_) == 0
# -q/s is absorbing and not neutral (e_ - (-q/s) = 1/s != 0), so it has no inverse
assert sp.simplify(e_ - (-q / s_) - 1 / s_) == 0
# circle operation: s = 1, q = 1, r = 0
assert sp.expand(op(a, b, p=1, q=1, r=0, s=1)) == sp.expand(a + b + a * b)
# a two-sided neutral element forces associativity in this family
e = sp.symbols("e")
sols = sp.solve(sp.Poly(sp.expand(op(e, b) - b), b).coeffs() + sp.Poly(sp.expand(op(b, e) - b), b).coeffs(),
                [p, q, r], dict=True)
for sol in sols:
    fam = dict(p=sol.get(p, p), q=sol.get(q, q), r=sol.get(r, r), s=s_)
    o = lambda x, y: op(x, y, **fam)
    assert sp.simplify(o(o(a, b), c) - o(a, o(b, c))) == 0
for sv in (0,):
    sols0 = sp.solve([sp.expand(op(e, b, s=0) - b).coeff(b, 1), sp.expand(op(e, b, s=0) - b).coeff(b, 0),
                      sp.expand(op(b, e, s=0) - b).coeff(b, 1), sp.expand(op(b, e, s=0) - b).coeff(b, 0)],
                     [p, q, r], dict=True)
    assert sols0 == [{p: 1, q: 1, r: -e}]
done("x.grp.foundations.binary-operations.17")
