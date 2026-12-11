"""Checks of the concrete claims in 08-class-splitting.md.

Run from the cluster directory: python3 checks/class_splitting.py
Plain Python; no sympy. A permutation of {1, ..., n} is a tuple p with p[i-1] = image of i.
Products compose right to left, as in the lesson: mul(s, t) applies t first, then s.
For Exercise 18 the points are 0, ..., p-1 and a permutation is a tuple indexed from 0.
"""
from collections import Counter
from itertools import combinations, permutations
from math import factorial, prod

# ---------------------------------------------------------------- basics


def ident(n):
    return tuple(range(1, n + 1))


def cyc(n, *cycles):
    p = list(range(1, n + 1))
    for c in cycles:
        for i, a in enumerate(c):
            p[a - 1] = c[(i + 1) % len(c)]
    return tuple(p)


def compose(s, t):
    """s after t: (s t)(i) = s(t(i))."""
    return tuple(s[t[i] - 1] for i in range(len(t)))


def mul(*ps):
    r = ps[-1]
    for p in reversed(ps[:-1]):
        r = compose(p, r)
    return r


def inv(p):
    q = [0] * len(p)
    for i, a in enumerate(p):
        q[a - 1] = i + 1
    return tuple(q)


def conj(g, x):
    return mul(g, x, inv(g))


def power(x, k):
    n = len(x)
    if k < 0:
        x, k = inv(x), -k
    r = ident(n)
    for _ in range(k):
        r = mul(x, r)
    return r


def cycles(p):
    seen, out = set(), []
    for i in range(1, len(p) + 1):
        if i in seen:
            continue
        c, j = [i], p[i - 1]
        seen.add(i)
        while j != i:
            c.append(j)
            seen.add(j)
            j = p[j - 1]
        out.append(tuple(c))
    return out


def ctype(p):
    return tuple(sorted((len(c) for c in cycles(p)), reverse=True))


def sign(p):
    return (-1) ** (len(p) - len(cycles(p)))


def even(p):
    return sign(p) == 1


def sym(n):
    return [tuple(q) for q in permutations(range(1, n + 1))]


def alt(n):
    return [p for p in sym(n) if even(p)]


def centraliser(x, group):
    return [g for g in group if mul(g, x) == mul(x, g)]


def conjugators(x, y, group):
    return [g for g in group if conj(g, x) == y]


def classes(group):
    """Conjugacy classes of the finite group `group` (a list of tuples), as frozensets."""
    seen, out = set(), []
    for x in group:
        if x in seen:
            continue
        c = frozenset(conj(g, x) for g in group)
        seen |= c
        out.append(c)
    return out


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def type_size(t):
    n = sum(t)
    m = Counter(t)
    return factorial(n) // prod(i ** mi * factorial(mi) for i, mi in m.items())


def even_type(t):
    return sum(1 for k in t if k % 2 == 0) % 2 == 0


def distinct_odd(t):
    return all(k % 2 == 1 for k in t) and len(set(t)) == len(t)


def done(unit):
    print("ok", unit)


# The composition rule, against a product computed by hand in the lesson's pair:
# (2 3)(1 2 3) = (1 3).
assert mul(cyc(3, (2, 3)), cyc(3, (1, 2, 3))) == cyc(3, (1, 3))

S = {n: sym(n) for n in range(1, 8)}
A = {n: alt(n) for n in range(1, 8)}
CL_A = {n: classes(A[n]) for n in range(1, 8)}
CL_S = {n: classes(S[n]) for n in range(1, 6)}

# --- grp.permutations.pair-splitting-3-cycles-in-a4-and-a5 -------------------------
x4, y4 = cyc(4, (1, 2, 3)), cyc(4, (1, 3, 2))
assert conj(cyc(4, (2, 3)), x4) == y4
C = centraliser(x4, S[4])
assert sorted(C) == sorted([ident(4), x4, mul(x4, x4)])
assert mul(cyc(4, (2, 3)), x4) == cyc(4, (1, 3)) and mul(cyc(4, (2, 3)), y4) == cyc(4, (1, 2))
cs = conjugators(x4, y4, S[4])
assert sorted(cs) == sorted([cyc(4, (2, 3)), cyc(4, (1, 3)), cyc(4, (1, 2))])
assert all(sign(g) == -1 for g in cs)
V = [ident(4), cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4)), cyc(4, (1, 4), (2, 3))]
images = [conj(g, x4) for g in V]
assert images == [x4, cyc(4, (1, 4, 2)), cyc(4, (1, 3, 4)), cyc(4, (2, 4, 3))]
clx = frozenset(conj(g, x4) for g in A[4])
assert clx == frozenset(images) and len(A[4]) // len(centraliser(x4, A[4])) == 4
assert sorted([i for i in range(1, 5) if c[i - 1] == i][0] for c in images) == [1, 2, 3, 4]
other = frozenset(t for t in S[4] if ctype(t) == (3, 1)) - clx
assert other == frozenset(inv(c) for c in clx)
# round 2: the inverses form a class of A_4, disjoint from the class of x
assert other in CL_A[4] and not (other & clx)
x5, y5 = cyc(5, (1, 2, 3)), cyc(5, (1, 3, 2))
C5 = centraliser(x5, S[5])
assert len(C5) == 6 and cyc(5, (4, 5)) in C5
assert sorted(C5) == sorted([ident(5), x5, mul(x5, x5), cyc(5, (4, 5)), mul(x5, cyc(5, (4, 5))), mul(x5, x5, cyc(5, (4, 5)))])
cs5 = conjugators(x5, y5, S[5])
listed = [cyc(5, (2, 3)), cyc(5, (1, 3)), cyc(5, (1, 2)), cyc(5, (2, 3), (4, 5)), cyc(5, (1, 3), (4, 5)), cyc(5, (1, 2), (4, 5))]
assert sorted(cs5) == sorted(listed)
assert Counter(sign(g) for g in cs5) == Counter({1: 3, -1: 3})
done("grp.permutations.pair-splitting-3-cycles-in-a4-and-a5")

# --- grp.permutations.conjugators-of-one-parity -----------------------------------
for n in (4, 5):
    for x in S[n]:
        C = centraliser(x, S[n])
        has_odd = any(sign(c) == -1 for c in C)
        cl = {conj(g, x) for g in S[n]}
        for y in cl:
            signs = {sign(g) for g in conjugators(x, y, S[n])}
            assert signs == ({1, -1} if has_odd else {sign(next(g for g in S[n] if conj(g, x) == y))})
        # part 4: x conjugate to itself by an odd permutation iff it commutes with one
        assert has_odd == any(sign(g) == -1 for g in conjugators(x, x, S[n]))
# part 2: parities multiply (exhaustive on S_4 triples of conjugators)
for g in S[4]:
    for h in S[4]:
        assert sign(mul(h, g)) == sign(h) * sign(g)
# the S_3 example of part 4
a, b = cyc(3, (1, 2, 3)), cyc(3, (1, 3, 2))
assert conj(cyc(3, (2, 3)), a) == b and conj(cyc(3, (2, 3)), b) == a
assert all(sign(g) == 1 for g in conjugators(a, a, S[3]))
done("grp.permutations.conjugators-of-one-parity")

# --- at-most-two-classes, splitting-by-centraliser, class-splitting-in-an ---------
for n in range(2, 8):
    An = set(A[n])
    for t in partitions(n):
        if not even_type(t):
            continue
        K = frozenset(p for p in S[n] if ctype(p) == t)
        assert K <= An and len(K) == type_size(t)
        pieces = [c for c in CL_A[n] if c <= K]
        assert sum(len(c) for c in pieces) == len(K)
        assert len(pieces) <= 2                                     # at-most-two-classes
        x = min(K)
        CS = centraliser(x, S[n])
        CA = [c for c in CS if even(c)]
        odd = any(sign(c) == -1 for c in CS)
        assert all(any(sign(c) == -1 for c in centraliser(y, S[n])) == odd for y in list(K)[:30])  # part 3
        if odd:
            assert len(pieces) == 1 and len(CA) * 2 == len(CS)       # parts 1 and 4
        else:
            assert len(pieces) == 2 and len(CA) == len(CS)           # parts 2 and 4
            assert len(pieces[0]) == len(pieces[1]) == len(K) // 2
            for tt in [cyc(n, (1, 2)), cyc(n, (1, 2, 3, 4)) if n >= 4 else cyc(n, (1, 2))]:
                p0 = next(c for c in pieces if x in c)
                p1 = next(c for c in pieces if c != p0)
                assert frozenset(conj(tt, y) for y in p0) == p1
                assert frozenset(conj(tt, y) for y in p1) == p0             # part 2: each onto the other
        # round 2, the comparison after Proof B: |K|/|[x]| = 2/[C : C n A_n] = [S_n : A_n C]
        px = next(c for c in pieces if x in c)
        assert len(K) * len(CS) == 2 * len(px) * len(CA) and len(K) // len(px) == (1 if odd else 2)
        assert (len(pieces) == 2) == distinct_odd(t)                # class-splitting-in-an
        if distinct_odd(t):
            assert len(pieces[0]) == factorial(n) // (2 * prod(t))
        else:
            # the explicit odd centralising element of the theorem
            cs_ = cycles(x)
            evens = [c for c in cs_ if len(c) % 2 == 0]
            if evens:
                w = cyc(n, evens[0])
            else:
                c1, c2 = next((c1, c2) for c1, c2 in combinations(cs_, 2) if len(c1) == len(c2))
                w = cyc(n, *[(c1[i], c2[i]) for i in range(len(c1))])
            assert sign(w) == -1 and mul(w, x) == mul(x, w)
done("grp.permutations.at-most-two-classes")
done("grp.permutations.splitting-by-centraliser")
done("grp.permutations.class-splitting-in-an")
# grp.permutations.splitting-by-centraliser and grp.permutations.class-splitting-in-an at the edges:
# n = 1: nothing splits; n = 2: A_2 = {e}, type 1,1 repeats the part 1, one class
assert len(CL_A[1]) == 1 and A[1] == S[1]
assert A[2] == [ident(2)] and len(CL_A[2]) == 1 and not distinct_odd((1, 1))
assert mul(cyc(2, (1, 2)), ident(2)) == mul(ident(2), cyc(2, (1, 2))) and sign(cyc(2, (1, 2))) == -1

# --- grp.permutations.classes-of-a5 ------------------------------------------------
assert sorted(len(c) for c in CL_A[5]) == [1, 12, 12, 15, 20]
x = cyc(5, (1, 2, 3, 4, 5))
cx = next(c for c in CL_A[5] if x in c)
assert power(x, 4) == inv(x) == cyc(5, (1, 5, 4, 3, 2)) and power(x, 4) in cx
assert power(x, 2) == cyc(5, (1, 3, 5, 2, 4)) and power(x, 2) not in cx and power(x, 3) not in cx
assert conj(cyc(5, (2, 5), (3, 4)), x) == power(x, 4) and even(cyc(5, (2, 5), (3, 4)))
assert conj(cyc(5, (2, 3, 5, 4)), x) == power(x, 2) and sign(cyc(5, (2, 3, 5, 4))) == -1
c2 = next(c for c in CL_A[5] if power(x, 2) in c)
assert power(x, 3) in c2
assert sorted(centraliser(x, S[5])) == sorted(power(x, k) for k in range(5))
P = {power(x, k) for k in range(5)}
NS = [g for g in S[5] if {conj(g, p) for p in P} == P]
assert len(NS) == 20 and sum(1 for g in NS if even(g)) == 10
done("grp.permutations.classes-of-a5")

# --- grp.permutations.classes-of-small-an -----------------------------------------
expected = {
    3: {(1, 1, 1): [1], (3,): [1, 1]},
    4: {(1, 1, 1, 1): [1], (2, 2): [3], (3, 1): [4, 4]},
    6: {(1,) * 6: [1], (2, 2, 1, 1): [45], (3, 1, 1, 1): [40], (3, 3): [40], (4, 2): [90], (5, 1): [72, 72]},
    7: {(1,) * 7: [1], (2, 2, 1, 1, 1): [105], (3, 1, 1, 1, 1): [70], (3, 2, 2): [210], (3, 3, 1): [280],
        (4, 2, 1): [630], (5, 1, 1): [504], (7,): [360, 360]},
}
for n, table in expected.items():
    got = {}
    for c in CL_A[n]:
        got.setdefault(ctype(min(c)), []).append(len(c))
    assert {t: sorted(v) for t, v in got.items()} == {t: sorted(v) for t, v in table.items()}
    assert sum(sum(v) for v in table.values()) == factorial(n) // 2
assert len([t for t in partitions(6) if not even_type(t)]) == 5 and len(list(partitions(6))) == 11
assert len([t for t in partitions(7) if not even_type(t)]) == 7
assert type_size((2, 2, 1, 1)) == 45 and type_size((3, 3)) == 40
done("grp.permutations.classes-of-small-an")


# --- grp.permutations.number-of-classes-of-an -------------------------------------
def e_(n):
    return sum(1 for t in partitions(n) if even_type(t))


def d_(n):
    return sum(1 for t in partitions(n) if distinct_odd(t))


assert [e_(n) for n in range(2, 9)] == [1, 2, 3, 4, 6, 8, 12]
assert [d_(n) for n in range(2, 9)] == [0, 1, 1, 1, 1, 1, 2]
assert [e_(n) + d_(n) for n in range(2, 9)] == [1, 3, 4, 5, 7, 9, 14]
for n in range(2, 8):
    assert len(CL_A[n]) == e_(n) + d_(n)
done("grp.permutations.number-of-classes-of-an")


# --- grp.permutations.conjugate-to-inverse-in-an ----------------------------------
def reverser(x):
    n = len(x)
    images = list(range(1, n + 1))
    for c in cycles(x):
        k = len(c)
        for i in range(1, k):
            images[c[i] - 1] = c[k - i]
    return tuple(images)


for n in range(2, 8):
    for c in CL_A[n]:
        x = min(c)
        t = ctype(x)
        conj_inv = inv(x) in c
        if not distinct_odd(t):
            assert conj_inv
        else:
            assert conj_inv == (sum(1 for k in t if k % 4 == 3) % 2 == 0)
for n in range(2, 13):
    for t in partitions(n):
        if not distinct_odd(t):
            continue
        pts, cs_ = 1, []
        for k in t:
            cs_.append(tuple(range(pts, pts + k)))
            pts += k
        x = cyc(n, *[c for c in cs_ if len(c) > 1])
        r = reverser(x)
        assert conj(r, x) == inv(x)
        assert even(r) == (sum(1 for k in t if k % 4 == 3) % 2 == 0)
assert inv(cyc(4, (1, 2, 3))) not in next(c for c in CL_A[4] if cyc(4, (1, 2, 3)) in c)
x7 = cyc(7, (1, 2, 3, 4, 5, 6, 7))
assert inv(x7) not in next(c for c in CL_A[7] if x7 in c)
done("grp.permutations.conjugate-to-inverse-in-an")

# --- examples ---------------------------------------------------------------------
assert sorted(len(c) for c in CL_A[3]) == [1, 1, 1] and len(CL_S[3]) == 3
assert frozenset([cyc(3, (1, 2, 3)), cyc(3, (1, 3, 2))]) in CL_S[3]
assert conj(cyc(3, (2, 3)), cyc(3, (1, 2, 3))) == cyc(3, (1, 3, 2))
done("grp.permutations.eg-class-splitting-a3-and-subgroup-conjugacy")

half1 = frozenset([cyc(4, (1, 2, 3)), cyc(4, (1, 4, 2)), cyc(4, (1, 3, 4)), cyc(4, (2, 4, 3))])
half2 = frozenset([cyc(4, (1, 3, 2)), cyc(4, (1, 2, 4)), cyc(4, (1, 4, 3)), cyc(4, (2, 3, 4))])
assert set(CL_A[4]) == {frozenset([ident(4)]), frozenset(V[1:]), half1, half2}
assert mul(cyc(4, (1, 2)), V[1]) == mul(V[1], cyc(4, (1, 2)))
assert half2 == frozenset(inv(c) for c in half1)
assert frozenset(conj(cyc(4, (1, 2)), c) for c in half1) == half2
assert conj(cyc(4, (1, 2)), cyc(4, (1, 2, 3))) == cyc(4, (1, 3, 2))
for h in (half1, half2):
    assert sorted(next(i for i in range(1, 5) if c[i - 1] == i) for c in h) == [1, 2, 3, 4]
done("grp.permutations.eg-class-splitting-a4")

table = {1: [(1,)], 2: [], 3: [(3,)], 4: [(3, 1)], 5: [(5,)], 6: [(5, 1)], 7: [(7,)],
         8: [(7, 1), (5, 3)], 9: [(9,), (5, 3, 1)], 10: [(9, 1), (7, 3)]}
for n, ts in table.items():
    assert sorted(t for t in partitions(n) if distinct_odd(t)) == sorted(ts)
done("grp.permutations.eg-class-splitting-distinct-odd-types")

x = cyc(5, (1, 2, 3, 4, 5))
cx = next(c for c in CL_A[5] if x in c)
count_even = 0
for arr in permutations([2, 3, 4, 5]):
    sigma = tuple([1] + list(arr))  # sigma fixes 1 and sends 2, 3, 4, 5 to arr
    z = cyc(5, (1,) + arr)
    assert conj(sigma, x) == z
    assert (z in cx) == even(sigma)
    count_even += even(sigma)
assert count_even == 12
assert tuple([1, 2, 3, 5, 4]) == cyc(5, (4, 5)) and cyc(5, (1, 2, 3, 5, 4)) not in cx
assert tuple([1, 3, 5, 2, 4]) == cyc(5, (2, 3, 5, 4)) and power(x, 2) not in cx
assert sorted(centraliser(x, A[5])) == sorted(centraliser(x, S[5]))
done("grp.permutations.eg-class-splitting-which-5-cycles")

for n in (5, 6, 7):
    K = frozenset(p for p in S[n] if ctype(p) == (3,) + (1,) * (n - 3))
    assert K in CL_A[n]
y6, w6 = cyc(6, (1, 2, 3), (4, 5, 6)), cyc(6, (1, 4), (2, 5), (3, 6))
assert conj(w6, y6) == y6 and sign(w6) == -1
assert next(c for c in CL_A[6] if y6 in c) == frozenset(p for p in S[6] if ctype(p) == (3, 3))
assert len(next(c for c in CL_A[6] if y6 in c)) == 40
done("grp.permutations.eg-class-splitting-classes-that-stay-whole")

# --- false statements -------------------------------------------------------------
assert all(sign(g) == -1 for g in conjugators(x4, y4, S[4]))
assert not any(conj(g, cyc(3, (1, 2, 3))) == cyc(3, (1, 3, 2)) for g in A[3])
done("grp.permutations.false-same-type-conjugate-in-an")

assert frozenset(V[1:]) in CL_A[4]
assert conj(cyc(4, (1, 3, 2)), V[1]) == V[2] and conj(cyc(4, (1, 2, 3)), V[1]) == V[3]
done("grp.permutations.false-every-class-splits")

assert len(next(c for c in CL_A[5] if x5 in c)) == 20
assert frozenset(p for p in S[6] if ctype(p) == (3, 3)) in CL_A[6]
# "why it is tempting": the false criterion holds for every non-identity element of A_3 and A_4,
# and the identity (of any A_n, n >= 2) is a witness
for n in (3, 4):
    for c in CL_A[n]:
        xx = min(c)
        splits = len([d for d in CL_A[n] if ctype(min(d)) == ctype(xx)]) == 2
        all_odd = all(k % 2 == 1 for k in ctype(xx))
        assert (all_odd == splits) == (xx != ident(n))
for n in range(2, 8):
    assert frozenset([ident(n)]) in CL_A[n] and all(k % 2 == 1 for k in ctype(ident(n)))
# round 2: the odd swaps named in "where the argument fails"
t45 = cyc(5, (4, 5))
assert sign(t45) == -1 and mul(t45, x5) == mul(x5, t45)
y6, w6 = cyc(6, (1, 2, 3), (4, 5, 6)), cyc(6, (1, 4), (2, 5), (3, 6))
assert sign(w6) == -1 and mul(w6, y6) == mul(y6, w6)
done("grp.permutations.false-splits-iff-all-cycles-odd")

assert all(sign(g) == -1 for g in conjugators(x, power(x, 2), S[5]))
done("grp.permutations.false-5-cycle-conjugate-to-all-powers")

assert conj(cyc(5, (2, 3)), x5) == y5 and conj(cyc(5, (2, 3), (4, 5)), x5) == y5
done("grp.permutations.false-odd-conjugator-means-not-conjugate-in-an")

assert inv(x) in cx
done("grp.permutations.false-split-means-not-conjugate-to-inverse")

# --- exercises --------------------------------------------------------------------
# 1
for n, ans in {8: {(7, 1): 5760, (5, 3): 2688}, 9: {(9,): 40320, (5, 3, 1): 24192}}.items():
    assert {t: type_size(t) for t in partitions(n) if distinct_odd(t)} == ans
    assert all(even_type(t) for t in ans)
assert [5760 // 2, 2688 // 2, 40320 // 2, 24192 // 2] == [2880, 1344, 20160, 12096]
done("x.grp.permutations.class-splitting.01")

# 2
y, x = cyc(5, (1, 2, 3, 5, 4)), cyc(5, (1, 2, 3, 4, 5))
cs = conjugators(y, x, S[5])
listed = [cyc(5, (4, 5)), cyc(5, (1, 2, 3, 4)), cyc(5, (1, 3, 5), (2, 4)), cyc(5, (1, 4, 3), (2, 5)), cyc(5, (1, 5, 3, 2))]
assert sorted(cs) == sorted(listed) and all(sign(g) == -1 for g in cs)
assert sorted(cs) == sorted(mul(cyc(5, (4, 5)), power(y, j)) for j in range(5))
assert mul(cyc(5, (4, 5)), y) == cyc(5, (1, 2, 3, 4))
done("x.grp.permutations.class-splitting.02")

# 3
assert conj(cyc(5, (2, 3), (4, 5)), x5) == y5 and even(cyc(5, (2, 3), (4, 5)))   # (a)
a6, b6 = cyc(6, (1, 2, 3, 4, 5)), cyc(6, (2, 1, 3, 4, 5))
assert conj(cyc(6, (1, 2)), a6) == b6 and b6 == cyc(6, (1, 3, 4, 5, 2))
assert not any(conj(g, a6) == b6 for g in A[6])                                   # (b)
z = cyc(7, (1, 2, 3), (4, 5, 6))
w = cyc(7, (1, 4), (2, 5), (3, 6))
assert mul(w, z) == mul(z, w) and sign(w) == -1                                  # (c)
assert distinct_odd(ctype(cyc(9, (1, 2, 3, 4, 5), (6, 7, 8))))                    # (d)
assert all(distinct_odd((n,)) for n in range(3, 40, 2))                           # (e)
f8 = cyc(8, (1, 2, 3, 4), (5, 6))
assert even(f8) and not distinct_odd(ctype(f8))
assert mul(cyc(8, (1, 2, 3, 4)), f8) == mul(f8, cyc(8, (1, 2, 3, 4)))            # (f)
for n, rep, splits in [(5, x5, False), (6, a6, True), (7, z, False)]:
    assert (len([c for c in CL_A[n] if ctype(min(c)) == ctype(rep)]) == 2) == splits
done("x.grp.permutations.class-splitting.03")

# 4
reps = [(ident(5), 120, 60, 1), (cyc(5, (1, 2), (3, 4)), 8, 4, 15), (cyc(5, (1, 2, 3)), 6, 3, 20), (x, 5, 5, 12)]
for r, cs_, ca, k in reps:
    CS = centraliser(r, S[5])
    CA = centraliser(r, A[5])
    assert len(CS) == cs_ and len(CA) == ca and len(next(c for c in CL_A[5] if r in c)) == k and ca * k == 60
assert cyc(5, (1, 2)) in centraliser(cyc(5, (1, 2), (3, 4)), S[5])
assert cyc(5, (4, 5)) in centraliser(cyc(5, (1, 2, 3)), S[5])
assert sorted(centraliser(cyc(5, (1, 2), (3, 4)), A[5])) == sorted([ident(5), cyc(5, (1, 2), (3, 4)), cyc(5, (1, 3), (2, 4)), cyc(5, (1, 4), (2, 3))])
eight = [ident(5), cyc(5, (1, 2)), cyc(5, (3, 4)), cyc(5, (1, 2), (3, 4)), cyc(5, (1, 3), (2, 4)), cyc(5, (1, 4), (2, 3)), cyc(5, (1, 3, 2, 4)), cyc(5, (1, 4, 2, 3))]
assert sorted(centraliser(cyc(5, (1, 2), (3, 4)), S[5])) == sorted(eight)
done("x.grp.permutations.class-splitting.04")

# 5
p_ = [len(list(partitions(m))) for m in range(1, 8)]
assert p_ == [1, 2, 3, 5, 7, 11, 15]
counts = [e_(n) + d_(n) for n in range(2, 9)]
assert [n for n in range(2, 9) if counts[n - 2] > p_[n - 2]] == [3, 4]
listed8 = {(1,) * 8, (2, 2, 1, 1, 1, 1), (2, 2, 2, 2), (3, 1, 1, 1, 1, 1), (3, 2, 2, 1), (3, 3, 1, 1),
           (4, 2, 1, 1), (4, 4), (5, 1, 1, 1), (5, 3), (6, 2), (7, 1)}
assert {t for t in partitions(8) if even_type(t)} == listed8 and len(list(partitions(8))) == 22
done("x.grp.permutations.class-splitting.05")

# 6
assert not any(conj(g, a6) == cyc(6, (1, 2, 3, 5, 4)) for g in A[6])                         # (a)
a7 = cyc(7, (1, 2, 3, 4, 5))
g7 = cyc(7, (4, 5), (6, 7))
assert even(g7) and conj(g7, a7) == cyc(7, (1, 2, 3, 5, 4))                                  # (b)
s6 = cyc(6, (1, 4), (2, 5, 3, 6))
assert even(s6) and conj(s6, cyc(6, (1, 2, 3), (4, 5, 6))) == cyc(6, (1, 3, 2), (4, 5, 6))   # (c)
assert conj(cyc(6, (2, 3)), cyc(6, (1, 2, 3), (4, 5, 6))) == cyc(6, (1, 3, 2), (4, 5, 6))
assert s6 == tuple([4, 5, 6, 1, 3, 2])
x8 = cyc(8, (1, 2, 3), (4, 5, 6, 7, 8))
r8 = cyc(8, (2, 3), (5, 8), (6, 7))
assert conj(r8, x8) == inv(x8) and sign(r8) == -1                                           # (d)
C8 = [mul(power(cyc(8, (1, 2, 3)), a), power(cyc(8, (4, 5, 6, 7, 8)), b)) for a in range(3) for b in range(5)]
for g in C8:
    assert mul(g, x8) == mul(x8, g) and even(g)
assert type_size((5, 3)) * len(set(C8)) == factorial(8)   # so C8 is the whole centraliser
assert sorted(centraliser(a6, S[6])) == sorted(power(a6, k) for k in range(5))              # (a), centraliser in the solution
done("x.grp.permutations.class-splitting.06")

# 7
x, y = cyc(4, (1, 2)), cyc(4, (3, 4))
assert conj(cyc(4, (1, 3), (2, 4)), x) == y and even(cyc(4, (1, 3), (2, 4)))
assert mul(cyc(4, (1, 3), (2, 4)), cyc(4, (1, 2))) == cyc(4, (1, 4, 2, 3))
assert conj(cyc(4, (1, 4, 2, 3)), x) == y and sign(cyc(4, (1, 4, 2, 3))) == -1                # (a)
assert {sign(g) for g in conjugators(x4, y4, S[4])} == {-1}                                    # (b)
z4 = cyc(4, (1, 3, 4))
assert conj(cyc(4, (2, 3, 4)), x4) == z4 and {sign(g) for g in conjugators(x4, z4, S[4])} == {1}  # (c)
good = {ctype(p) for p in S[4] if all({sign(g) for g in conjugators(p, q, S[4])} == {1, -1} for q in {conj(h, p) for h in S[4]})}
assert good == {(1, 1, 1, 1), (2, 1, 1), (2, 2), (4,)}                                         # (d)
done("x.grp.permutations.class-splitting.07")

# 8
for n in (5, 6):
    assert all(inv(min(c)) in c for c in CL_A[n])
assert not all(inv(min(c)) in c for c in CL_A[7])
assert reverser(x7) == cyc(7, (2, 7), (3, 6), (4, 5)) and conj(reverser(x7), x7) == inv(x7) == cyc(7, (1, 7, 6, 5, 4, 3, 2))
assert sign(reverser(x7)) == -1
done("x.grp.permutations.class-splitting.08")

# 9
assert cyc(5, (4, 5)) in centraliser(x5, S[5]) and len(centraliser(x5, S[5])) == 6
# Where else: in S_4 the conclusion of step 2 holds (lengths 3 and 1 distinct): C = powers of (1 2 3), all even
assert sorted(centraliser(x4, S[4])) == sorted(power(x4, k) for k in range(3)) and all(even(g) for g in centraliser(x4, S[4]))
assert len(next(c for c in CL_A[5] if x5 in c)) == 20
done("x.grp.permutations.class-splitting.09")

# 12
order3 = [p for p in A[6] if p != ident(6) and power(p, 3) == ident(6)]
assert len(order3) == 80
cls3 = [c for c in CL_A[6] if next(iter(c)) in order3]
assert sorted(len(c) for c in cls3) == [40, 40] and sum(len(c) for c in cls3) == 80
H9 = sorted({mul(power(cyc(6, (1, 2, 3)), a), power(cyc(6, (4, 5, 6)), b)) for a in range(3) for b in range(3)})
assert sorted(centraliser(cyc(6, (1, 2, 3)), A[6])) == H9
assert sorted(centraliser(cyc(6, (1, 2, 3), (4, 5, 6)), A[6])) == H9
assert len(centraliser(cyc(6, (1, 2, 3)), S[6])) == 18 and len(centraliser(cyc(6, (1, 2, 3), (4, 5, 6)), S[6])) == 18
done("x.grp.permutations.class-splitting.12")

# 13
assert inv(cyc(5, (1, 2, 3, 4, 5))) in next(c for c in CL_A[5] if cyc(5, (1, 2, 3, 4, 5)) in c)   # (a)
for n in range(2, 8):
    for c in CL_A[n]:
        xx = min(c)
        t = ctype(xx)
        if inv(xx) not in c:
            assert distinct_odd(t)                                                         # (b)
        if len(centraliser(xx, A[n])) == len(centraliser(xx, S[n])):
            assert distinct_odd(t)                                                         # (c)
        if distinct_odd(t):
            assert distinct_odd(ctype(power(xx, 2)))                                       # (d)
assert power(x4, 3) == ident(4) and not distinct_odd((1, 1, 1, 1))                         # (e)
done("x.grp.permutations.class-splitting.13")


# 15 (dihedral groups as permutations of the vertices 1..n, and Q_8 by its regular action)
def dihedral(n):
    r = cyc(n, tuple(range(1, n + 1)))
    s = tuple([1] + list(range(n, 1, -1)))
    rots = [power(r, k) for k in range(n)]
    return r, s, rots, rots + [mul(q, s) for q in rots]


for n in range(3, 11):
    r, s, rots, D = dihedral(n)
    assert conj(s, r) == inv(r)
    for k in range(n):
        rk = power(r, k)
        cl = {conj(g, rk) for g in D}
        assert cl == {rk, power(r, -k)}
        pieces = {frozenset(conj(g, q) for g in rots) for q in cl}
        assert (len(pieces) == 2) == (power(r, 2 * k) != ident(n)) == (2 * k % n != 0)
# Q_8: elements as (sign, unit) with units 1, i, j, k
units = ["1", "i", "j", "k"]
table_q = {("1", u): (1, u) for u in units}
table_q.update({(u, "1"): (1, u) for u in units})
table_q.update({("i", "i"): (-1, "1"), ("j", "j"): (-1, "1"), ("k", "k"): (-1, "1"),
                ("i", "j"): (1, "k"), ("j", "k"): (1, "i"), ("k", "i"): (1, "j"),
                ("j", "i"): (-1, "k"), ("k", "j"): (-1, "i"), ("i", "k"): (-1, "j")})
Q = [(e, u) for e in (1, -1) for u in units]


def qmul(a, b):
    sgn, u = table_q[(a[1], b[1])]
    return (a[0] * b[0] * sgn, u)


def qinv(a):
    return next(b for b in Q if qmul(a, b) == (1, "1"))


assert qmul((1, "j"), qmul((1, "i"), qinv((1, "j")))) == (-1, "i")
Hq = [(1, "1"), (1, "i"), (-1, "1"), (-1, "i")]
qclasses = {frozenset(qmul(g, qmul(a, qinv(g))) for g in Q) for a in Q}
inside = [c for c in qclasses if c <= set(Hq)]
assert sorted(sorted(c) for c in inside) == sorted([[(1, "1")], [(-1, "1")], sorted([(1, "i"), (-1, "i")])])
assert sorted(g for g in Q if qmul(g, (1, "i")) == qmul((1, "i"), g)) == sorted(Hq)
for c in inside:
    pieces = {frozenset(qmul(h, qmul(a, qinv(h))) for h in Hq) for a in c}
    assert len(pieces) == (2 if len(c) == 2 else 1)
done("x.grp.permutations.class-splitting.15")

# 16
sizes5 = [15, 20, 12, 12]
sums = sorted({1 + sum(sub) for r_ in range(5) for sub in combinations(sizes5, r_)})
assert sums == [1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60]
assert [v for v in sums if 60 % v == 0] == [1, 60]
sums4 = sorted({1 + sum(sub) for r_ in range(4) for sub in combinations([3, 4, 4], r_)})
assert sums4 == [1, 4, 5, 8, 9, 12] and [v for v in sums4 if 12 % v == 0] == [1, 4, 12]
Vset = set(V)
assert all(mul(a, b) in Vset for a in V for b in V) and all(conj(g, v) in Vset for g in A[4] for v in V)
done("x.grp.permutations.class-splitting.16")


# 18 (points 0..p-1)
def pmul(s, t):
    return tuple(s[t[i]] for i in range(len(t)))


def psign(p):
    seen, c = set(), 0
    for i in range(len(p)):
        if i not in seen:
            c += 1
            j = i
            while j not in seen:
                seen.add(j)
                j = p[j]
    return (-1) ** (len(p) - c)


def pcycles(p):
    seen, out = set(), []
    for i in range(len(p)):
        if i in seen:
            continue
        c, j = [i], p[i]
        seen.add(i)
        while j != i:
            c.append(j)
            seen.add(j)
            j = p[j]
        if len(c) > 1:
            out.append(tuple(c))
    return out


def is_prime(m):
    return m > 1 and all(m % d for d in range(2, int(m ** 0.5) + 1))


for p in [q for q in range(3, 24) if is_prime(q)]:
    xp = tuple((i + 1) % p for i in range(p))
    squares = {(a * a) % p for a in range(1, p)}
    # round 2, (c) and (d): (p-1)/2 non-zero squares, so N_{A_p}(<x>) has p(p-1)/2 elements
    assert len(squares) == (p - 1) // 2
    affine = {tuple((k * i + c) % p for i in range(p)) for k in range(1, p) for c in range(p)}
    assert len(affine) == p * (p - 1) and sum(1 for g in affine if psign(g) == 1) == p * (p - 1) // 2
    for k in range(1, p):
        mk = tuple((k * i) % p for i in range(p))
        mk_inv = tuple(pow(k, -1, p) * i % p for i in range(p))
        xk = tuple((i + k) % p for i in range(p))
        assert pmul(mk, pmul(xp, mk_inv)) == xk
        assert (psign(mk) == 1) == (k in squares)
    if p <= 7:
        from itertools import permutations as perms
        Sp = [tuple(q) for q in perms(range(p))]
        Pset = {tuple((i + b) % p for i in range(p)) for b in range(p)}
        aff = {tuple((k * i + c) % p for i in range(p)) for k in range(1, p) for c in range(p)}
        for k in range(1, p):
            xk = tuple((i + k) % p for i in range(p))
            conjs = {g for g in Sp if pmul(g, xp) == pmul(xk, g)}
            assert conjs == {tuple((k * i + c) % p for i in range(p)) for c in range(p)}
            inAp = any(psign(g) == 1 for g in conjs)
            assert inAp == (k in squares)
        N = [g for g in Sp if {pmul(pmul(g, q), tuple(sorted(range(p), key=lambda i: g[i]))) for q in Pset} == Pset]
        assert set(N) == aff and len(N) == p * (p - 1)
        assert sum(1 for g in N if psign(g) == 1) == p * (p - 1) // 2
# The statement's x = (1 2 ... p) on the points 1..p, with p renamed 0: m_k fixes p and has the same cycles.
for p in (5, 7):
    xp1 = cyc(p, tuple(range(1, p + 1)))
    for k in range(1, p):
        mk1 = tuple(((k * i) % p) or p for i in range(1, p + 1))
        assert conj(mk1, xp1) == power(xp1, k) and mk1[p - 1] == p
        assert [c for c in cycles(mk1) if len(c) > 1] == pcycles(tuple((k * i) % p for i in range(p)))
m5 = {k: pcycles(tuple((k * i) % 5 for i in range(5))) for k in range(2, 5)}
assert m5 == {2: [(1, 2, 4, 3)], 3: [(1, 3, 4, 2)], 4: [(1, 4), (2, 3)]}
m7 = {k: pcycles(tuple((k * i) % 7 for i in range(7))) for k in range(2, 7)}
assert m7 == {2: [(1, 2, 4), (3, 6, 5)], 3: [(1, 3, 2, 6, 4, 5)], 4: [(1, 4, 2), (3, 5, 6)],
              5: [(1, 5, 4, 6, 2, 3)], 6: [(1, 6), (2, 5), (3, 4)]}
done("x.grp.permutations.class-splitting.18")


# 19
def transpose(lam):
    return tuple(sum(1 for part in lam if part >= j) for j in range(1, (lam[0] if lam else 0) + 1))


def hooks(lam):
    lt = transpose(lam)
    q = sum(1 for i, part in enumerate(lam, 1) if part >= i)
    return tuple(1 + (lam[i - 1] - i) + (lt[i - 1] - i) for i in range(1, q + 1))


def from_hooks(hs):
    cells = set()
    for i, h in enumerate(hs, 1):
        a = (h - 1) // 2
        cells |= {(i, i + b) for b in range(a + 1)} | {(i + b, i) for b in range(a + 1)}
    rows = Counter(r for r, _ in cells)
    return tuple(rows[r] for r in sorted(rows))


assert [d_(n) for n in range(1, 11)] == [1, 0, 1, 1, 1, 1, 1, 2, 2, 2]
selft = {n: [lam for lam in partitions(n) if transpose(lam) == lam] for n in range(1, 15)}
assert [len(selft[n]) for n in range(1, 11)] == [1, 0, 1, 1, 1, 1, 1, 2, 2, 2]
assert sorted(selft[8]) == sorted([(4, 2, 1, 1), (3, 3, 2)])
assert sorted(selft[9]) == sorted([(5, 1, 1, 1, 1), (3, 3, 3)])
for n in range(1, 15):
    image = sorted(hooks(lam) for lam in selft[n])
    assert image == sorted(t for t in partitions(n) if distinct_odd(t))
    for lam in selft[n]:
        assert from_hooks(hooks(lam)) == lam
    for h in partitions(n):
        if distinct_odd(h):
            lam = from_hooks(h)
            assert sum(lam) == n and list(lam) == sorted(lam, reverse=True)   # a partition of n
            assert transpose(lam) == lam and hooks(lam) == h               # self-transposed, hooks h
assert e_(8) + len(selft[8]) == 14
done("x.grp.permutations.class-splitting.19")

# 20
for n in range(1, 6):
    for xx in A[n]:
        for yy in {conj(g, xx) for g in S[n]}:
            X, Y = xx + (n + 1, n + 2), yy + (n + 1, n + 2)
            sigma = next(g for g in S[n] if conj(g, xx) == yy) + (n + 1, n + 2)
            g = sigma if even(sigma) else mul(sigma, cyc(n + 2, (n + 1, n + 2)))
            assert even(g) and conj(g, X) == Y
assert not any(conj(g, cyc(4, (1, 2, 3))) == cyc(4, (1, 3, 2)) for g in A[4])
done("x.grp.permutations.class-splitting.20")
