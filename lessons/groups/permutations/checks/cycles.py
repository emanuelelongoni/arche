"""Checks of the concrete claims in 01-cycles.md.

Run from the cluster directory: python3 checks/cycles.py
Plain Python, no libraries needed. A permutation is a dict sending each point to its image.
Products are composed RIGHT TO LEFT, as in the lesson: compose(s, t) means "t first, then s",
so compose(s, t)[x] == s[t[x]]. (sympy's Permutation product p*q applies p first; it is not used.)
"""
from itertools import permutations
from math import comb, factorial


# ---------------------------------------------------------------------------
# Helpers


def perm(text, points):
    """The permutation of `points` written in cycle notation, e.g. perm("(1 2 3)(4 5)", range(1, 6))."""
    p = {x: x for x in points}
    text = text.strip()
    if text in ("", "e"):
        return p
    assert text[0] == "(" and text[-1] == ")", text
    for chunk in text[1:-1].split(")("):
        entries = [int(t) for t in chunk.split()]
        assert len(set(entries)) == len(entries), text
        for i, a in enumerate(entries):
            assert a in p, (a, text)
            p[a] = entries[(i + 1) % len(entries)]
    return p


def compose(*ps):
    """Right-to-left product: compose(a, b, c)[x] == a[b[c[x]]]."""
    pts = list(ps[0])
    r = {x: x for x in pts}
    for p in reversed(ps):
        r = {x: p[r[x]] for x in pts}
    return r


def compose_left_to_right(*ps):
    """The product read with the other convention: the leftmost factor acts first."""
    return compose(*reversed(ps))


def inverse(p):
    return {v: k for k, v in p.items()}


def identity(points):
    return {x: x for x in points}


def is_bijection(f):
    return sorted(f.values()) == sorted(f)


def cycles(p):
    """Cycle notation with each cycle starting at its least point, cycles ordered by first point,
    fixed points left out; 'e' for the identity."""
    seen, out = set(), []
    for x in sorted(p):
        if x in seen:
            continue
        c, y = [x], p[x]
        seen.add(x)
        while y != x:
            c.append(y)
            seen.add(y)
            y = p[y]
        if len(c) > 1:
            out.append("(" + " ".join(map(str, c)) + ")")
    return "".join(out) or "e"


def shape(p):
    """Sorted cycle lengths, fixed points counted as 1."""
    seen, lengths = set(), []
    for x in p:
        if x in seen:
            continue
        n, y = 1, p[x]
        seen.add(x)
        while y != x:
            seen.add(y)
            n += 1
            y = p[y]
        lengths.append(n)
    return tuple(sorted(lengths, reverse=True))


def support(p):
    return {x for x in p if p[x] != x}


def all_perms(points):
    points = list(points)
    for img in permutations(points):
        yield dict(zip(points, img))


def order(p):
    k, q, e = 1, p, identity(p)
    while q != e:
        q = compose(p, q)
        k += 1
    return k


def N(n):
    return range(1, n + 1)


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------
# The convention, checked against a product worked by hand.
# (1 3) acts first: 1 -> 3, then (1 2) fixes 3, so 1 -> 3; 3 -> 1 -> 2; 2 -> 2 -> 1.
s, t = perm("(1 2)", N(3)), perm("(1 3)", N(3))
st = compose(s, t)
assert st[1] == 3 and st[3] == 2 and st[2] == 1
assert cycles(st) == "(1 3 2)"
assert cycles(compose(t, s)) == "(1 2 3)"
print("ok convention: compose((1 2),(1 3)) = (1 3 2), right to left")


# ---------------------------------------------------------------------------
# Pair

six = {1: 3, 2: 5, 3: 6, 4: 4, 5: 2, 6: 1}
assert is_bijection(six) and cycles(six) == "(1 3 6)(2 5)"
assert shape(six) == (3, 2, 1)
dbl7 = {x: (2 * x) % 7 for x in range(7)}
assert is_bijection(dbl7) and cycles(dbl7) == "(1 2 4)(3 6 5)" and dbl7[0] == 0
assert shape(dbl7) == (3, 3, 1)
done("grp.permutations.pair-cycles-two-loop-pictures")


# ---------------------------------------------------------------------------
# Statements with concrete content

# order of S_n, both counts, for small n
for n in range(1, 8):
    assert sum(1 for _ in all_perms(N(n))) == factorial(n)
    # Proof B: the permutations sending n to a given point i number (n-1)!, for each i.
    if n <= 6:
        for i in N(n):
            assert sum(1 for p in all_perms(N(n)) if p[n] == i) == factorial(n - 1)
    # Proof B: every left coset sigma H of H = Stab(n) is T_{sigma(n)}, so there are exactly n of them
    if n <= 5:
        Gn = list(all_perms(N(n)))
        H = [p for p in Gn if p[n] == n]
        key = lambda p: tuple(sorted(p.items()))
        cosets = set()
        for sg_ in Gn:
            left = frozenset(key(compose(sg_, h)) for h in H)
            assert left == frozenset(key(p) for p in Gn if p[n] == sg_[n])
            cosets.add(left)
        assert len(cosets) == n
done("grp.permutations.order-of-sn")

# S_X abelian iff |X| <= 2; the witness (x y)(x z) vs (x z)(x y)
for n in range(1, 6):
    G = list(all_perms(N(n)))
    abelian = all(compose(a, b) == compose(b, a) for a in G for b in G)
    assert abelian == (n <= 2)
a, b = perm("(1 2)", N(3)), perm("(1 3)", N(3))
assert compose(a, b)[1] == 3 and compose(b, a)[1] == 2
assert cycles(compose(perm("(1 2)", N(3)), perm("(2 3)", N(3)))) == "(1 2 3)"
assert cycles(compose(perm("(2 3)", N(3)), perm("(1 2)", N(3)))) == "(1 3 2)"
done("grp.permutations.sn-nonabelian")

S4_all = list(all_perms(N(4)))

# disjoint permutations commute: exhaustive in S_5
G5 = list(all_perms(N(5)))
for p in G5:
    for q in G5:
        if not (support(p) & support(q)):
            assert compose(p, q) == compose(q, p)
            assert support(compose(p, q)) == support(p) | support(q)
done("grp.permutations.disjoint-permutations-commute")

# cycle decomposition: the cycles read off by `cycles` are disjoint and multiply back to p,
# for all of S_5 and S_6; and no other set of disjoint cycles of length >= 2 does (checked in S_4)
def factors_of(p):
    text = cycles(p)
    if text == "e":
        return []
    return [perm("(" + c + ")", list(p)) for c in text[1:-1].split(")(")]


for n in (5, 6):
    for p in all_perms(N(n)):
        fs = factors_of(p)
        assert compose(*fs) == p if fs else p == identity(N(n))
        sups = [support(f) for f in fs]
        assert all(not (sups[i] & sups[j]) for i in range(len(fs)) for j in range(i))
cyc4 = [p for p in S4_all if len(shape(p)) == 4 - len(support(p)) + 1 and support(p)]
for p in S4_all:
    found = set()
    for k in range(0, 3):
        from itertools import combinations
        for fs in combinations(cyc4, k):
            sups = [support(f) for f in fs]
            if any(sups[i] & sups[j] for i in range(k) for j in range(i)):
                continue
            prod = compose(*fs) if fs else identity(N(4))
            if prod == p:
                found.add(frozenset(cycles(f) for f in fs))
    assert found == {frozenset(cycles(f) for f in factors_of(p))}
done("grp.permutations.cycle-decomposition")

# orbits of a permutation: the orbit of x has m elements, m least with sigma^m(x) = x
for p in G5:
    for x in N(5):
        orbit, y = {x}, p[x]
        m = 1
        while y != x:
            orbit.add(y)
            y = p[y]
            m += 1
        # all integer powers give the same set
        q, pts = identity(N(5)), set()
        for _ in range(120):
            pts.add(q[x])
            q = compose(p, q)
        pi, q = inverse(p), identity(N(5))
        for _ in range(120):
            pts.add(q[x])
            q = compose(pi, q)
        assert pts == orbit and len(orbit) == m
done("grp.permutations.orbits-of-a-permutation")


# ---------------------------------------------------------------------------
# Examples

S3 = list(all_perms(N(3)))
assert sorted(cycles(p) for p in S3) == sorted(["e", "(1 2)", "(1 3)", "(2 3)", "(1 2 3)", "(1 3 2)"])
S4 = list(all_perms(N(4)))
by_shape = {}
for p in S4:
    by_shape.setdefault(shape(p), []).append(cycles(p))
assert {k: len(v) for k, v in by_shape.items()} == {
    (1, 1, 1, 1): 1, (2, 1, 1): 6, (2, 2): 3, (3, 1): 8, (4,): 6}
assert sorted(by_shape[(2, 2)]) == ["(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)"]
assert sorted(by_shape[(3, 1)]) == sorted(["(1 2 3)", "(1 3 2)", "(1 2 4)", "(1 4 2)",
                                           "(1 3 4)", "(1 4 3)", "(2 3 4)", "(2 4 3)"])
assert sorted(by_shape[(4,)]) == sorted(["(1 2 3 4)", "(1 2 4 3)", "(1 3 2 4)",
                                         "(1 3 4 2)", "(1 4 2 3)", "(1 4 3 2)"])
done("grp.permutations.eg-cycles-s3-and-s4-by-shape")

# products right to left
p = compose(perm("(1 2 3)", N(4)), perm("(2 3 4)", N(4)))
assert cycles(p) == "(1 2)(3 4)"
assert cycles(compose(perm("(2 3 4)", N(4)), perm("(1 2 3)", N(4)))) == "(1 3)(2 4)"
sig = compose(perm("(1 5 3)", N(6)), perm("(5 2 6)", N(6)))
assert sig[5] == 2 and sig[6] == 3 and sig[1] == 5 and sig[2] == 6 and sig[3] == 1 and sig[4] == 4
assert cycles(sig) == "(1 5 2 6 3)"
two_line = {1: 5, 2: 4, 3: 3, 4: 2, 5: 6, 6: 1}
assert cycles(two_line) == "(1 5 6)(2 4)" and two_line[3] == 3
w1 = [perm(c, N(5)) for c in ("(1 2 3)", "(1 2 4)", "(4 2 5)")]
w2 = [perm(c, N(5)) for c in ("(3 5 1)", "(3 5 4)", "(4 5 2)")]
assert cycles(compose(*w1)) == "(1 3)(2 5)" == cycles(compose(*w2))
assert cycles(compose_left_to_right(*w1)) == "(1 2 3 5 4)"
assert cycles(compose_left_to_right(*w2)) == "(1 2 4 3 5)"
done("grp.permutations.eg-cycles-products-right-to-left")

# names, inverses, one-line notation
assert perm("(1 2 3)", N(3)) == perm("(2 3 1)", N(3)) == perm("(3 1 2)", N(3))
assert perm("(1 2 3)", N(3)) != perm("(1 3 2)", N(3))
for k in range(2, 7):
    c = perm("(" + " ".join(map(str, N(k))) + ")", N(k))
    spellings = set()
    for word in permutations(N(k)):
        if perm("(" + " ".join(map(str, word)) + ")", N(k)) == c:
            spellings.add(word)
    assert len(spellings) == k
    back = perm("(" + " ".join(map(str, reversed(N(k)))) + ")", N(k))
    assert inverse(c) == back
one_line_312 = {1: 3, 2: 1, 3: 2}
assert cycles(one_line_312) == "(1 3 2)" and cycles(perm("(3 1 2)", N(3))) == "(1 2 3)"
x = perm("(1 3 5)(2 4)", N(5))
assert cycles(inverse(x)) == "(1 5 3)(2 4)"
done("grp.permutations.eg-cycles-names-and-inverses")

# out-shuffle of 8 cards, positions 0..7, top card stays on top
def out_shuffle(m):
    return {i: (2 * i if i < m else 2 * (i - m) + 1) for i in range(2 * m)}


def in_shuffle(m):
    return {i: (2 * i if i <= m else 2 * (i - m) - 1) for i in range(1, 2 * m + 1)}


o8 = out_shuffle(4)
deck_after = [None] * 8
for i in range(8):
    deck_after[o8[i]] = i
assert deck_after == [0, 4, 1, 5, 2, 6, 3, 7]
assert cycles(o8) == "(1 2 4)(3 6 5)" and o8[0] == 0 and o8[7] == 7
assert all(o8[i] == (2 * i) % 7 for i in range(7))
assert compose(o8, o8, o8) == identity(range(8)) and compose(o8, o8) != identity(range(8))
done("grp.permutations.eg-cycles-out-shuffle-of-8")

# doubling on Z/6 is not a permutation
d6 = {x: (2 * x) % 6 for x in range(6)}
assert not is_bijection(d6)
assert d6[1] == 2 and d6[2] == 4 and d6[4] == 2 and d6[0] == 0 and d6[3] == 0 and d6[5] == 4
assert sorted(set(d6.values())) == [0, 2, 4]
done("grp.permutations.eg-cycles-doubling-mod-6")


# ---------------------------------------------------------------------------
# False statements

assert compose(perm("(1 2)", N(3)), perm("(2 3)", N(3))) != compose(perm("(2 3)", N(3)), perm("(1 2)", N(3)))
done("grp.permutations.false-cycles-commute")

u, v = perm("(1 2)(3 4)", N(4)), perm("(1 3)(2 4)", N(4))
assert compose(u, v) == compose(v, u) and cycles(compose(u, v)) == "(1 4)(2 3)"
assert support(u) == support(v) == {1, 2, 3, 4}
assert order(u) == order(v) == 2 and u != v and u != identity(N(4)) and v != identity(N(4))
done("grp.permutations.false-commuting-means-disjoint")

assert cycles(compose(perm("(1 2)", N(3)), perm("(1 3)", N(3)))) == "(1 3 2)"
assert cycles(compose(perm("(1 3)", N(3)), perm("(1 2)", N(3)))) == "(1 2 3)"
assert cycles(compose(perm("(1 2)", N(3)), perm("(2 3)", N(3)))) == "(1 2 3)"
done("grp.permutations.false-product-of-cycles-is-its-decomposition")



# ---------------------------------------------------------------------------
# Exercises

# 01: notations
s1 = {1: 4, 2: 6, 3: 1, 4: 3, 5: 7, 6: 2, 7: 5}
assert cycles(s1) == "(1 4 3)(2 6)(5 7)"
t1 = perm("(1 5 2)(3 7)", N(7))
assert [t1[i] for i in N(7)] == [5, 1, 7, 4, 2, 6, 3]
word = {1: 2, 2: 4, 3: 1, 4: 3}  # one-line word 2 4 1 3
assert cycles(word) == "(1 2 4 3)" and cycles(perm("(2 4 1 3)", N(4))) == "(1 3 2 4)"
assert word != perm("(2 4 1 3)", N(4)) and word[1] == 2 and perm("(2 4 1 3)", N(4))[1] == 3
done("x.grp.permutations.cycles.01")

# 02: products and inverses
A = perm("(1 2 3 4)", N(5))
B = perm("(2 4 5)", N(5))
assert cycles(compose(A, B)) == "(1 2)(3 4 5)"
assert cycles(compose(B, A)) == "(1 4)(2 3 5)"
assert cycles(compose_left_to_right(A, B)) == "(1 4)(2 3 5)"
assert cycles(compose(perm("(1 2)", N(4)), perm("(1 3)", N(4)), perm("(1 4)", N(4)))) == "(1 4 3 2)"
assert cycles(inverse(perm("(1 4 2)(3 5)", N(5)))) == "(1 2 4)(3 5)"
assert cycles(inverse(compose(A, B))) == "(1 2)(3 5 4)"
assert inverse(compose(A, B)) == compose(inverse(B), inverse(A))
assert cycles(compose(inverse(A), inverse(B))) == "(1 4)(2 5 3)"
done("x.grp.permutations.cycles.02")

# 03: the flawed computation; the true product
q = compose(perm("(1 2)", N(3)), perm("(2 3)", N(3)))
assert q == {1: 2, 2: 3, 3: 1} and cycles(q) == "(1 2 3)"
# step (1) reads the other convention: (1 2) first gives 1 -> 3; steps (2), (3) are right
assert compose_left_to_right(perm("(1 2)", N(3)), perm("(2 3)", N(3)))[1] == 3
assert q[2] == 3 and q[3] == 1 and q[1] != 3
done("x.grp.permutations.cycles.03")

# 04: spellings
assert perm("(1 3 2 4)", N(4)) == perm("(2 4 1 3)", N(4))
assert perm("(1)", N(3)) == perm("(2)", N(3)) == identity(N(3))
assert perm("(1 2)", N(2)) == perm("(2 1)", N(2))
done("x.grp.permutations.cycles.04")

# 05: supports
for p in G5:
    assert support(inverse(p)) == support(p)
    for k in range(1, 7):
        pk = identity(N(5))
        for _ in range(k):
            pk = compose(p, pk)
        assert support(pk) <= support(p)
for p in G5:
    for q in G5:
        assert support(compose(p, q)) <= support(p) | support(q)
        conj = compose(q, p, inverse(q))
        assert support(conj) == {q[x] for x in support(p)}
w = compose(perm("(1 2 3)", N(3)), perm("(1 2)", N(3)))
assert cycles(w) == "(1 3)" and support(w) == {1, 3}
sq = perm("(1 2)(3 4 5)", N(5))
assert cycles(compose(sq, sq)) == "(3 5 4)"
done("x.grp.permutations.cycles.05")

# 06: shapes in S_5
counts = {}
for p in G5:
    counts[shape(p)] = counts.get(shape(p), 0) + 1
assert counts == {(1, 1, 1, 1, 1): 1, (2, 1, 1, 1): 10, (3, 1, 1): 20, (4, 1): 30, (5,): 24,
                  (2, 2, 1): 15, (3, 2): 20}
assert sum(counts.values()) == 120
done("x.grp.permutations.cycles.06")

# 07: the number of k-cycles in S_n (instances; the formula is proved in the text)
for n in range(2, 8):
    Gn = list(all_perms(N(n)))
    for k in range(2, n + 1):
        cnt = sum(1 for p in Gn if sorted(shape(p), reverse=True)[:1] == [k] and
                  shape(p).count(1) == n - k and len(shape(p)) == n - k + 1)
        assert cnt == factorial(n) // (k * factorial(n - k)) == comb(n, k) * factorial(k - 1)
print("ok x.grp.permutations.cycles.07 (instances n <= 7 only)")

# 08: equations in S_5
sg = perm("(1 2 3)(4 5)", N(5))
ta = perm("(1 4)(2 5 3)", N(5))
rh = perm("(1 2 3 4 5)", N(5))
x1 = compose(ta, inverse(sg))
assert compose(x1, sg) == ta and cycles(x1) == "(1 2 4 3 5)"
assert [p for p in G5 if compose(p, sg) == ta] == [x1]
x2 = compose(inverse(sg), rh, inverse(ta))
assert compose(sg, x2, ta) == rh and cycles(x2) == "(1 4)(2 5)"
assert [p for p in G5 if compose(sg, p, ta) == rh] == [x2]
y1 = compose(inverse(sg), ta)
assert compose(sg, y1) == ta and cycles(y1) == "(1 5 2 4 3)"
assert [p for p in G5 if compose(sg, p) == ta] == [y1] and y1 != x1
assert cycles(inverse(sg)) == "(1 3 2)(4 5)" and cycles(inverse(ta)) == "(1 4)(2 3 5)"
done("x.grp.permutations.cycles.08")

# 12: structured maps
def from_map(f, pts):
    return {x: f(x) for x in pts}


m1 = from_map(lambda x: (-x) % 9, range(9))
assert cycles(m1) == "(1 8)(2 7)(3 6)(4 5)" and m1[0] == 0
m2 = from_map(lambda x: (3 * x + 1) % 8, range(8))
assert cycles(m2) == "(0 1 4 5)(2 7 6 3)"
m3 = from_map(lambda x: (2 * x) % 9, range(9))
assert cycles(m3) == "(1 2 4 8 7 5)(3 6)" and m3[0] == 0
assert cycles(from_map(lambda i: 8 - i, N(7))) == "(1 7)(2 6)(3 5)"
assert cycles(from_map(lambda i: 9 - i, N(8))) == "(1 8)(2 7)(3 6)(4 5)"
m4 = from_map(lambda x: (4 * x + 3) % 10, range(10))
assert not is_bijection(m4)
done("x.grp.permutations.cycles.12")

# 13: products of transpositions, 3-cycles
assert cycles(compose(perm("(1 2 3)", N(5)), perm("(3 4 5)", N(5)))) == "(1 2 3 4 5)"
assert cycles(compose(perm("(1 2)", N(3)), perm("(1 3)", N(3)))) == "(1 3 2)"
assert cycles(compose(perm("(1 2 3)", N(4)), perm("(3 4)", N(4)))) == "(1 2 3 4)"
for n in (4, 5, 6):
    pts = N(n)
    trans = [perm(f"({i} {j})", pts) for i in pts for j in pts if i < j]
    assert {order(compose(a, b)) for a in trans for b in trans} == {1, 2, 3}
done("x.grp.permutations.cycles.13")

# 14: permutations commuting with (1 2) and (2 3)
for n in range(3, 7):
    a, b = perm("(1 2)", N(n)), perm("(2 3)", N(n))
    C = [p for p in all_perms(N(n)) if compose(p, a) == compose(a, p) and compose(p, b) == compose(b, p)]
    assert all(p[1] == 1 and p[2] == 2 and p[3] == 3 for p in C)
    assert len(C) == factorial(n - 3)
    Ca = [p for p in all_perms(N(n)) if compose(p, a) == compose(a, p)]
    assert all({p[1], p[2]} == {1, 2} for p in Ca) and len(Ca) == 2 * factorial(n - 2)
done("x.grp.permutations.cycles.14")

# 15: stabilisers in S_5 (instance)
stab_pt = [p for p in G5 if p[5] == 5]
assert len(stab_pt) == 24 and 120 // 24 == 5
stab_set = [p for p in G5 if {p[1], p[2]} == {1, 2}]
assert len(stab_set) == 12 and 120 // 12 == 10 == comb(5, 2)
for p in stab_set:
    for q in stab_set:
        assert {compose(p, q)[1], compose(p, q)[2]} == {1, 2}
print("ok x.grp.permutations.cycles.15 (instance n = 5 only)")

# 16: triangle and square
sq_edges = {frozenset(e) for e in [(1, 2), (2, 3), (3, 4), (4, 1)]}
D4 = [p for p in S4 if {frozenset((p[a], p[b])) for a, b in map(tuple, sq_edges)} == sq_edges]
assert sorted(cycles(p) for p in D4) == sorted(
    ["e", "(1 2 3 4)", "(1 3)(2 4)", "(1 4 3 2)", "(2 4)", "(1 3)", "(1 2)(3 4)", "(1 4)(2 3)"])
for p in D4:
    for q in D4:
        assert compose(p, q) in D4
r = perm("(1 2 3 4)", N(4))
s_ = perm("(2 4)", N(4))
assert cycles(compose(r, s_)) == "(1 2)(3 4)" and cycles(compose(s_, r)) == "(1 4)(2 3)"
tri_edges = {frozenset(e) for e in [(1, 2), (2, 3), (3, 1)]}
assert all({frozenset((p[a], p[b])) for a, b in map(tuple, tri_edges)} == tri_edges for p in S3)
assert 24 // 8 == 3
# P is closed under inverses, and every element is determined by p(1) and p(2)
assert all(inverse(p) in D4 for p in D4)
assert len({(p[1], p[2]) for p in D4}) == len(D4) == 8
assert perm("(1 2)", N(4)) not in D4
# (a): rotations and reflections of the triangle; the reflection through corner i fixes i
assert sorted(cycles(p) for p in S3) == sorted(["e", "(1 2 3)", "(1 3 2)", "(2 3)", "(1 3)", "(1 2)"])
assert perm("(2 3)", N(3))[1] == 1 and perm("(1 3)", N(3))[2] == 2 and perm("(1 2)", N(3))[3] == 3
done("x.grp.permutations.cycles.16")

# 17: left multiplication on S_4 (instances)
for g in S4:
    lam = {cycles(x): cycles(compose(g, x)) for x in S4}
    assert set(shape(lam)) == {order(g)} and len(shape(lam)) == 24 // order(g)
print("ok x.grp.permutations.cycles.17 (instances G = S_4 only)")

# 19: shuffles
assert cycles(out_shuffle(3)) == "(1 2 4 3)"
assert cycles(out_shuffle(4)) == "(1 2 4)(3 6 5)"
assert cycles(out_shuffle(5)) == "(1 2 4 8 7 5)(3 6)"
assert cycles(in_shuffle(3)) == "(1 2 4)(3 6 5)"
assert cycles(in_shuffle(4)) == "(1 2 4 8 7 5)(3 6)"
assert cycles(in_shuffle(5)) == "(1 2 4 8 5 10 9 7 3 6)"
for m in range(1, 30):
    o, i_ = out_shuffle(m), in_shuffle(m)
    assert all(o[x] == (2 * x) % (2 * m - 1) for x in range(2 * m - 1)) and o[2 * m - 1] == 2 * m - 1
    assert all(i_[x] == (2 * x) % (2 * m + 1) for x in range(1, 2 * m + 1))
    o2 = out_shuffle(m + 1)
    assert all(o2[x] == i_[x] for x in range(1, 2 * m + 1))
assert pow(2, 8, 51) == 1 and all(pow(2, k, 51) != 1 for k in range(1, 8))
print("ok x.grp.permutations.cycles.19 (decks of 6, 8, 10 cards; formulas for decks up to 60 only)")

# 20: the point 1 in a cycle of length k
for n in range(1, 8):
    Gn = list(all_perms(N(n)))
    for k in range(1, n + 1):
        cnt = 0
        for p in Gn:
            L, y = 1, p[1]
            while y != 1:
                y = p[y]
                L += 1
            cnt += (L == k)
        assert cnt == factorial(n - 1)
print("ok x.grp.permutations.cycles.20 (instances n <= 7 only)")

# 21: a cycle as a product of two involutions
s21, t21 = perm("(2 5)(3 4)", N(5)), perm("(1 2)(3 5)", N(5))
assert cycles(compose(t21, s21)) == "(1 2 3 4 5)"
assert compose(s21, s21) == identity(N(5)) == compose(t21, t21)
c6 = perm("(1 2 3 4 5 6)", N(6))
s6, t6 = perm("(2 6)(3 5)", N(6)), perm("(1 2)(3 6)(4 5)", N(6))
assert compose(t6, s6) == c6
for n in range(1, 7):
    invols = [p for p in all_perms(N(n)) if compose(p, p) == identity(N(n))]
    prods = {tuple(sorted(compose(a, b).items())) for a in invols for b in invols}
    assert len(prods) == factorial(n)
print("ok x.grp.permutations.cycles.21 (the two worked cycles; all of S_n for n <= 6)")

# 10: the witness to candidate (iv): in (1 2)(2 3), the factor (2 3) moves 2
assert 2 in support(perm("(2 3)", N(3))) and 2 in support(perm("(1 2)", N(3)))
print("ok x.grp.permutations.cycles.10 (the witness to candidate (iv) only)")

# 22: orders of symmetric groups of small sets
assert [factorial(n) for n in range(0, 6)] == [1, 1, 2, 6, 24, 120]
assert all(factorial(n + 1) > factorial(n) for n in range(1, 20))
done("x.grp.permutations.cycles.22")

# 23: decompositions, powers and products
e23a = dict(zip(N(8), [6, 4, 3, 2, 8, 1, 7, 5]))
assert is_bijection(e23a) and cycles(e23a) == "(1 6)(2 4)(5 8)" and e23a[3] == 3 and e23a[7] == 7
e23b = dict(zip(N(8), [5, 6, 1, 7, 8, 4, 2, 3]))
assert is_bijection(e23b) and cycles(e23b) == "(1 5 8 3)(2 6 4 7)"
s23 = {1: 4, 2: 1, 3: 5, 4: 2, 5: 3}
t23 = {1: 3, 2: 1, 3: 4, 4: 5, 5: 2}
assert cycles(s23) == "(1 4 2)(3 5)" and cycles(t23) == "(1 3 4 5 2)"
assert cycles(compose(s23, s23)) == "(1 2 4)" and cycles(compose(s23, s23, s23)) == "(3 5)"
st23, ts23 = compose(s23, t23), compose(t23, s23)
assert cycles(st23) == "(1 5)(2 4 3)" and cycles(ts23) == "(1 5 4)(2 3)"
assert st23[5] == 1 and ts23[5] == 4 and shape(st23) == shape(ts23)
assert ts23 == compose(inverse(s23), st23, s23)
done("x.grp.permutations.cycles.23")

# order of S_n, Proof B comparison: S_{k-1} (fixing k) has index k in S_k, for k <= 6
for k in range(2, 7):
    Gk = list(all_perms(N(k)))
    assert len(Gk) // sum(1 for p in Gk if p[k] == k) == k
print("ok index of S_(k-1) in S_k is k, for k <= 6 (instances only)")

print("all checks of 01-cycles.md passed")
