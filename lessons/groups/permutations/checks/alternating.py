"""Checks of the concrete claims in 06-alternating-group.md.

Run from the cluster directory: python3 checks/alternating.py
Plain Python; no sympy. A permutation of {1, ..., n} is a tuple p with p[i-1] = image of i.
Products compose right to left, as in the lesson: compose(s, t) applies t first, then s.
"""
import random
from collections import Counter
from itertools import combinations, permutations
from math import factorial, lcm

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


def comm(x, y):
    return mul(x, y, inv(x), inv(y))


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


def sgn(p):
    """Sign by counting inversions."""
    n, s = len(p), 1
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] > p[j]:
                s = -s
    return s


def sgn_by_cycles(p):
    return (-1) ** (len(p) - len(cycles(p)))


def ctype(p):
    return tuple(sorted((len(c) for c in cycles(p)), reverse=True))


def order(p):
    r = 1
    for c in cycles(p):
        r = lcm(r, len(c))
    return r


def gen(gens, n):
    e = ident(n)
    S, frontier = {e}, [e]
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = compose(g, x)
                if y not in S:
                    S.add(y)
                    nxt.append(y)
        frontier = nxt
    return S


def Sn(n):
    return [tuple(p) for p in permutations(range(1, n + 1))]


def An(n):
    return {p for p in Sn(n) if sgn(p) == 1}


def three_cycles(n):
    out = set()
    for a, b, c in permutations(range(1, n + 1), 3):
        out.add(cyc(n, (a, b, c)))
    return out


def double_transpositions(n):
    return {p for p in Sn(n) if sorted(len(c) for c in cycles(p) if len(c) > 1) == [2, 2]}


def is_subgroup(S, n):
    return ident(n) in S and all(compose(a, b) in S for a in S for b in S)


def ok(uid):
    print(f"ok  {uid}")


# The composition rule, against a product computed by hand: (1 2)(1 3) applies (1 3) first,
# so 1 -> 3 -> 3, 3 -> 1 -> 2, 2 -> 2 -> 1: it is (1 3 2).
assert compose(cyc(3, (1, 2)), cyc(3, (1, 3))) == cyc(3, (1, 3, 2))
assert compose(cyc(3, (1, 2)), cyc(3, (1, 3)))[0] == 3
# and the two ways of computing the sign agree on S_6
assert all(sgn(p) == sgn_by_cycles(p) for p in Sn(6))
print("ok  composition convention and sign")

n6 = 6
S6 = Sn(6)

# ---------------------------------------------------------------- pair
uid = "grp.permutations.pair-alternating-halves-of-s3-and-s4"
t3 = cyc(3, (1, 2))
even3 = [ident(3), cyc(3, (1, 2, 3)), cyc(3, (1, 3, 2))]
odd3 = [cyc(3, (1, 2)), cyc(3, (1, 3)), cyc(3, (2, 3))]
assert {p for p in Sn(3) if sgn(p) == 1} == set(even3)
assert {p for p in Sn(3) if sgn(p) == -1} == set(odd3)
assert [compose(t3, p) for p in even3] == [cyc(3, (1, 2)), cyc(3, (2, 3)), cyc(3, (1, 3))]
assert [compose(p, t3) for p in even3] == [cyc(3, (1, 2)), cyc(3, (1, 3)), cyc(3, (2, 3))]
t4 = cyc(4, (1, 2))
table = [
    ((), ((1, 2),)), (((1, 2), (3, 4)), ((3, 4),)), (((1, 3), (2, 4)), ((1, 3, 2, 4),)),
    (((1, 4), (2, 3)), ((1, 4, 2, 3),)), (((2, 3, 4),), ((1, 2, 3, 4),)), (((2, 4, 3),), ((1, 2, 4, 3),)),
    (((1, 2, 3),), ((2, 3),)), (((1, 3, 2),), ((1, 3),)), (((1, 2, 4),), ((2, 4),)),
    (((1, 4, 2),), ((1, 4),)), (((1, 3, 4),), ((1, 3, 4, 2),)), (((1, 4, 3),), ((1, 4, 3, 2),)),
]
evens4 = [cyc(4, *a) for a, _ in table]
assert set(evens4) == An(4) and len(evens4) == 12
for a, b in table:
    assert compose(t4, cyc(4, *a)) == cyc(4, *b)
odds4 = {cyc(4, *b) for _, b in table}
assert odds4 == {p for p in Sn(4) if sgn(p) == -1}
assert Counter(ctype(p) for p in odds4) == {(2, 1, 1): 6, (4,): 6}
assert Counter(ctype(p) for p in evens4) == {(1, 1, 1, 1): 1, (2, 2): 3, (3, 1): 8}
# the odd half is both the left and the right coset of (1 2)
assert {compose(t4, p) for p in evens4} == {compose(p, t4) for p in evens4} == odds4
ok(uid)

# ---------------------------------------------------------------- statements: instances only
for n in range(1, 8):
    A = An(n)
    assert len(A) == max(factorial(n) // 2, 1)
    assert is_subgroup(A, n)
    assert all(conj(g, x) in A for g in Sn(n) for x in list(A)[:30])
print("ok  grp.permutations.alternating-group (instances n <= 7)")

# half-even: every subgroup generated by two elements of S_4
S4 = Sn(4)
seen_subgroups = set()
for a in S4:
    for b in S4:
        H = frozenset(gen([a, b], 4))
        if H in seen_subgroups:
            continue
        seen_subgroups.add(H)
        E = {h for h in H if sgn(h) == 1}
        if E != H:
            assert 2 * len(E) == len(H)
            h = next(x for x in H if sgn(x) == -1)
            assert {compose(h, x) for x in E} == H - E
            assert all(conj(g, x) in E for g in H for x in E)
print("ok  grp.permutations.subgroup-half-even (instances: subgroups of S_4 with two generators)")

for n in range(3, 9):
    A = An(n)
    assert gen(list(three_cycles(n)), n) == A
print("ok  grp.permutations.an-generated-by-3-cycles (instances 3 <= n <= 8)")

# the algorithm of Proof B uses at most n - 2 three-cycles (Proof A's count is checked below)
def proof_b_factors(sigma):
    n = len(sigma)
    count = 0
    tau = sigma
    for k in range(n, 2, -1):
        m = tau[k - 1]
        if m != k:
            other = next(x for x in range(1, k + 1) if x not in (m, k))
            rho = cyc(n, (m, k, other))
            assert rho[m - 1] == k
            tau = compose(rho, tau)
            count += 1
        assert tau[k - 1] == k
    assert tau == ident(n)
    return count


for n in range(3, 8):
    for s in An(n):
        assert proof_b_factors(s) <= n - 2
        assert (n - len(cycles(s))) % 2 == 0
print("ok  grp.permutations.an-generated-by-3-cycles.proof-fix-a-point-and-induct (algorithm, n <= 7)")

# the comparison paragraph inside grp.permutations.an-generated-by-3-cycles.proof-fix-a-point-and-induct:
# Proof A turns m transpositions into between m/2 and m three-cycles; from a shortest factorisation
# (m = n - c) the count can exceed n - 2.
uid = "grp.permutations.an-generated-by-3-cycles.proof-fix-a-point-and-induct"


def proof_a_count(ts):
    total = 0
    for t, u in zip(ts[0::2], ts[1::2]):
        shared = len(set(t) & set(u))
        total += {2: 0, 1: 1, 0: 2}[shared]
    return total


def shortest_factorisations(sigma):
    n = len(sigma)
    m = n - len(cycles(sigma))
    trans = list(combinations(range(1, n + 1), 2))
    tp = {t: cyc(n, t) for t in trans}
    out = []

    def rec(prefix, current):
        if len(prefix) == m:
            if current == sigma:
                out.append(tuple(prefix))
            return
        for t in trans:
            rec(prefix + [t], compose(current, tp[t]))

    rec([], ident(n))
    return m, out


exceeds = False
for n in range(3, 6):
    for sig in An(n):
        m, facts = shortest_factorisations(sig)
        assert facts and m % 2 == 0
        counts = {proof_a_count(f) for f in facts}
        assert min(counts) >= m // 2 and max(counts) <= m
        if max(counts) > n - 2:
            exceeds = True
assert exceeds
five = cyc(5, (1, 2, 3, 4, 5))
wit = [(1, 2), (3, 5), (2, 5), (3, 4)]
assert mul(*[cyc(5, t) for t in wit]) == five and 5 - len(cycles(five)) == 4 == len(wit)
assert proof_a_count(wit) == 4 > 5 - 2
assert proof_a_count([(1, 2), (1, 2)]) == 0  # an equal pair gives the empty product
dt = cyc(4, (1, 2), (3, 4))
assert dt not in three_cycles(4) and (4 - len(cycles(dt))) // 2 == 1
m, facts = shortest_factorisations(dt)
assert m == 2 and set(facts) == {((1, 2), (3, 4)), ((3, 4), (1, 2))}
assert {proof_a_count(f) for f in facts} == {2}
print(f"ok  {uid} (comparison: Proof A counts for every shortest factorisation, n <= 5; witnesses)")

# letter identities of Proof A, for every choice of distinct letters in S_6
for a, b, c, d in permutations(range(1, 7), 4):
    assert mul(cyc(6, (a, b)), cyc(6, (a, c))) == cyc(6, (a, c, b))
    assert mul(cyc(6, (a, b)), cyc(6, (c, d))) == mul(cyc(6, (a, c, b)), cyc(6, (a, c, d)))
    assert compose(cyc(6, (a, c, b)), cyc(6, (a, c, b))) == cyc(6, (a, b, c))
    assert comm(cyc(6, (a, b)), cyc(6, (a, c))) == cyc(6, (a, b, c))
print("ok  grp.permutations.an-generated-by-3-cycles.proof-pair-up-transpositions (identities)")

# smaller generating sets
for n in range(3, 9):
    A = An(n)
    assert gen([cyc(n, (1, 2, i)) for i in range(3, n + 1)], n) == A
    assert gen([cyc(n, (i, i + 1, i + 2)) for i in range(1, n - 1)], n) == A
    if n >= 5:
        assert gen(list(double_transpositions(n)), n) == A
for i, j, k in permutations(range(3, 8), 3):
    n = 7
    g = cyc(n, (1, 2, i))
    assert conj(g, cyc(n, (1, 2, j))) == cyc(n, (2, i, j))
    assert conj(g, cyc(n, (2, j, i))) == cyc(n, (1, i, j))
    assert conj(inv(g), cyc(n, (1, j, k))) == cyc(n, (i, j, k))
    assert inv(g) == cyc(n, (1, i, 2))
for n in range(4, 9):
    assert conj(inv(cyc(n, (2, 3, 4))), cyc(n, (1, 2, 3))) == cyc(n, (1, 4, 2)) == inv(cyc(n, (1, 2, 4)))
    for k in range(4, n):
        assert conj(cyc(n, (k - 1, k, k + 1)), cyc(n, (1, 2, k))) == cyc(n, (1, 2, k + 1))
for a, b, c, d, e in permutations(range(1, 7), 5):
    assert mul(cyc(6, (a, b), (c, d)), cyc(6, (a, b), (d, e))) == cyc(6, (c, d, e))
print("ok  grp.permutations.smaller-generating-sets-of-an (instances n <= 8; identities)")

# only subgroup of index 2, and none in A_n: search all subsets closed under products is too
# slow, so use that a subgroup of index 2 contains every square and is a union of cosets.
for n in range(2, 6):
    G = Sn(n)
    squares = {compose(g, g) for g in G}
    assert gen(list(squares), n) == An(n)
    A = An(n)
    sq_in_A = {compose(g, g) for g in A}
    assert gen(list(sq_in_A), n) == A
# brute force over subgroups generated by two elements (every subgroup of S_4 and of A_5 is)
orders4 = Counter(len(H) for H in {frozenset(gen([a, b], 4)) for a in S4 for b in S4})
assert orders4[12] == 1 and orders4[6] == 4
subsA4 = {frozenset(gen([a, b], 4)) for a in An(4) for b in An(4)}
assert all(len(H) != 6 for H in subsA4)
A5 = sorted(An(5))
subsA5 = {frozenset(gen([a, b], 5)) for a in A5 for b in A5}
assert all(len(H) != 30 for H in subsA5) and Counter(len(H) for H in subsA5)[12] == 5
print("ok  grp.permutations.unique-subgroup-of-index-two and an-has-no-subgroup-of-index-two (n <= 5)")

for n in (5, 6):
    A = An(n)
    T = three_cycles(n)
    x = cyc(n, (1, 2, 3))
    assert {conj(g, x) for g in A} == T
print("ok  grp.permutations.three-cycles-conjugate-in-an (instances n = 5, 6)")

for n in range(1, 6):
    G = Sn(n)
    C = {comm(x, y) for x in G for y in G}
    assert all(sgn(c) == 1 for c in C)
    assert gen(list(C), n) == An(n)
print("ok  grp.permutations.commutators-in-sn (instances n <= 5)")

# ---------------------------------------------------------------- examples
uid = "grp.permutations.eg-alternating-a3-and-a4"
assert An(3) == {ident(3), cyc(3, (1, 2, 3)), cyc(3, (1, 3, 2))}
assert compose(cyc(3, (1, 2, 3)), cyc(3, (1, 2, 3))) == cyc(3, (1, 3, 2))
assert Counter(ctype(p) for p in An(4)) == {(1, 1, 1, 1): 1, (2, 2): 3, (3, 1): 8}
assert double_transpositions(4) == {cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4)), cyc(4, (1, 4), (2, 3))}
assert all(sgn(p) == -1 for p in Sn(4) if ctype(p) in ((2, 1, 1), (4,)))
assert mul(cyc(4, (1, 2, 3)), cyc(4, (1, 2, 4))) == cyc(4, (1, 3), (2, 4))
assert mul(cyc(4, (1, 2, 4)), cyc(4, (1, 2, 3))) == cyc(4, (1, 4), (2, 3))
ok(uid)

uid = "grp.permutations.eg-alternating-a5-by-type"
c5 = Counter(ctype(p) for p in Sn(5))
even_types = {t: m for t, m in c5.items() if sgn(next(p for p in Sn(5) if ctype(p) == t)) == 1}
odd_types = {t: m for t, m in c5.items() if t not in even_types}
assert even_types == {(1, 1, 1, 1, 1): 1, (2, 2, 1): 15, (3, 1, 1): 20, (5,): 24}
assert odd_types == {(2, 1, 1, 1): 10, (4, 1): 30, (3, 2): 20}
assert sum(even_types.values()) == 60 == sum(odd_types.values())
ok(uid)

uid = "grp.permutations.eg-alternating-products-of-3-cycles"
assert mul(cyc(5, (1, 2, 3)), cyc(5, (3, 4, 5))) == cyc(5, (1, 2, 3, 4, 5))
for r in range(1, 6):
    n = 2 * r + 1
    factors = [cyc(n, (2 * i - 1, 2 * i, 2 * i + 1)) for i in range(1, r + 1)]
    assert mul(*factors) == cyc(n, tuple(range(1, n + 1)))
assert mul(cyc(4, (1, 3, 2)), cyc(4, (1, 3, 4))) == cyc(4, (1, 2), (3, 4))
assert order(cyc(4, (1, 2), (3, 4))) == 2 and order(cyc(4, (1, 2, 3))) == 3
ok(uid)

uid = "grp.permutations.eg-alternating-dihedral-in-s4"
r, s = cyc(4, (1, 2, 3, 4)), cyc(4, (1, 3))
D = gen([r, s], 4)
assert len(D) == 8
assert compose(r, r) == cyc(4, (1, 3), (2, 4)) and mul(r, r, r) == cyc(4, (1, 4, 3, 2))
assert {p for p in D if sgn(p) == 1} == {ident(4), cyc(4, (1, 3), (2, 4)), cyc(4, (1, 2), (3, 4)), cyc(4, (1, 4), (2, 3))}
assert {p for p in D if sgn(p) == -1} == {r, mul(r, r, r), cyc(4, (1, 3)), cyc(4, (2, 4))}
# the reflections in lines through midpoints of opposite sides swap 1,2 and 3,4, or 1,4 and 2,3
ok(uid)


def embed(sigma, n):
    """S_n -> A_(n+2): sigma, or sigma times (n+1 n+2)."""
    big = tuple(list(sigma) + [n + 1, n + 2])
    if sgn(sigma) == 1:
        return big
    return compose(big, cyc(n + 2, (n + 1, n + 2)))


uid = "grp.permutations.eg-alternating-sn-inside-an-plus-2"
for n in range(1, 6):
    G = Sn(n)
    img = {g: embed(g, n) for g in G}
    assert all(sgn(v) == 1 for v in img.values())
    assert len(set(img.values())) == len(G)
    for a in G:
        for b in G[:40]:
            assert img[compose(a, b)] == compose(img[a], img[b])
image3 = {embed(g, 3) for g in Sn(3)}
assert image3 == {ident(5), cyc(5, (1, 2, 3)), cyc(5, (1, 3, 2)), cyc(5, (1, 2), (4, 5)),
                  cyc(5, (1, 3), (4, 5)), cyc(5, (2, 3), (4, 5))}
ok(uid)

uid = "grp.permutations.eg-alternating-a4-not-generated-by-involutions"
V = {ident(4)} | double_transpositions(4)
assert {p for p in An(4) if order(p) == 2} == double_transpositions(4)
assert mul(cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4))) == cyc(4, (1, 4), (2, 3))
for a in double_transpositions(4):
    for b in double_transpositions(4):
        if a != b:
            assert compose(a, b) in double_transpositions(4) - {a, b}
assert gen(list(double_transpositions(4)), 4) == V and len(V) == 4
ok(uid)

# ---------------------------------------------------------------- false statements
uid = "grp.permutations.false-odd-permutations-form-a-subgroup"
assert [p for p in Sn(2) if sgn(p) == -1] == [cyc(2, (1, 2))]
assert compose(cyc(2, (1, 2)), cyc(2, (1, 2))) == ident(2)
for n in range(2, 6):
    O = [p for p in Sn(n) if sgn(p) == -1]
    assert ident(n) not in O
    assert all(sgn(compose(a, b)) == 1 for a in O[:20] for b in O[:20])
ok(uid)

uid = "grp.permutations.false-3-cycles-conjugate-in-every-an"
x, y = cyc(3, (1, 2, 3)), cyc(3, (1, 3, 2))
assert all(conj(g, x) == x for g in An(3))
x4, y4 = cyc(4, (1, 2, 3)), cyc(4, (1, 3, 2))
conjugators = {g for g in Sn(4) if conj(g, x4) == y4}
assert conjugators == {cyc(4, (2, 3)), cyc(4, (1, 3)), cyc(4, (1, 2))}
assert all(sgn(g) == -1 for g in conjugators)
for n in (3, 4):
    xn = cyc(n, (1, 2, 3))
    cent = {g for g in Sn(n) if compose(g, xn) == compose(xn, g)}
    assert cent == {ident(n), xn, compose(xn, xn)} and all(sgn(g) == 1 for g in cent)
assert {compose(cyc(4, (2, 3)), c) for c in (ident(4), x4, compose(x4, x4))} == conjugators
ok(uid)

uid = "grp.permutations.false-double-transpositions-generate-a4"
assert gen(list(double_transpositions(4)), 4) == V != An(4)
ok(uid)

uid = "grp.permutations.false-k-cycles-generate-an"
four_cycles = [p for p in Sn(4) if ctype(p) == (4,)]
assert len(four_cycles) == 6 and all(sgn(p) == -1 for p in four_cycles)
assert gen(four_cycles, 4) == set(Sn(4))
ok(uid)

uid = "grp.permutations.false-at-most-one-subgroup-of-index-two"
subs2 = [frozenset({ident(4), a}) for a in double_transpositions(4)]
assert len(subs2) == 3 and all(is_subgroup(set(H), 4) for H in subs2)
assert all(compose(v, v) == ident(4) for v in V)
ok(uid)

uid = "grp.permutations.false-alternating-odd-subgroup-contains-a-transposition"
C = gen([cyc(4, (1, 2, 3, 4))], 4)
assert C == {ident(4), cyc(4, (1, 2, 3, 4)), cyc(4, (1, 3), (2, 4)), cyc(4, (1, 4, 3, 2))}
assert sum(1 for p in C if sgn(p) == -1) == 2
assert not any(ctype(p) == (2, 1, 1) for p in C)
ok(uid)

# ---------------------------------------------------------------- exercises
uid = "x.grp.permutations.alternating-group.01"
assert sgn(cyc(6, (1, 2, 3, 4, 5, 6))) == -1
assert sgn(cyc(9, (1, 2), (3, 4, 5), (6, 7, 8, 9))) == 1
pc = (3, 1, 2, 7, 4, 5, 6)
assert pc == cyc(7, (1, 3, 2), (4, 7, 6, 5)) and sgn(pc) == -1
rev = tuple(9 - i for i in range(1, 9))
assert rev == cyc(8, (1, 8), (2, 7), (3, 6), (4, 5)) and sgn(rev) == 1
pe = mul(cyc(5, (1, 2, 3)), cyc(5, (2, 3, 4)), cyc(5, (4, 5)))
assert pe == cyc(5, (1, 2), (3, 4, 5)) and sgn(pe) == -1
ok(uid)

uid = "x.grp.permutations.alternating-group.02"
c6 = Counter(ctype(p) for p in S6 if sgn(p) == 1)
assert c6 == {(1,) * 6: 1, (2, 2, 1, 1): 45, (3, 1, 1, 1): 40, (3, 3): 40, (4, 2): 90, (5, 1): 144}
assert sum(c6.values()) == 360
odd6 = {ctype(p) for p in S6 if sgn(p) == -1}
assert odd6 == {(2, 1, 1, 1, 1), (2, 2, 2), (3, 2, 1), (4, 1, 1), (6,)}
assert len(odd6) + len(c6) == 11
ok(uid)

uid = "x.grp.permutations.alternating-group.03"
assert mul(cyc(4, (1, 2)), cyc(4, (2, 3))) == cyc(4, (1, 2, 3))
assert {p for p in Sn(2) if sgn(p) == -1} | {ident(2)} == set(Sn(2))
for n in range(2, 6):
    G = Sn(n)
    tau = cyc(n, (1, 2))
    E = [p for p in G if sgn(p) == 1]
    assert sorted(compose(tau, p) for p in E) == sorted(p for p in G if sgn(p) == -1)
assert all(sgn(mul(a, b, c)) == 1 for a in list(three_cycles(5))[:8] for b in list(three_cycles(5))[:8]
           for c in list(three_cycles(5))[:8])
ok(uid)

uid = "x.grp.permutations.alternating-group.06"
sigma = cyc(6, (1, 2, 3, 4), (5, 6))
assert sgn(sigma) == 1
assert mul(cyc(6, (1, 4)), cyc(6, (1, 3)), cyc(6, (1, 2))) == cyc(6, (1, 2, 3, 4))
assert mul(cyc(6, (1, 4)), cyc(6, (1, 3))) == cyc(6, (1, 3, 4))
assert mul(cyc(6, (1, 2)), cyc(6, (5, 6))) == mul(cyc(6, (1, 5, 2)), cyc(6, (1, 5, 6)))
assert mul(cyc(6, (1, 3, 4)), cyc(6, (1, 5, 2)), cyc(6, (1, 5, 6))) == sigma
g = {i: cyc(6, (1, 2, i)) for i in range(3, 7)}
# (b): (1 5 2) = (1 2 5)^{-1}, and (1 i j) = (1 2 j)(1 2 i)^{-1} for distinct i, j >= 3
assert cyc(6, (1, 5, 2)) == inv(g[5])
for i, j in permutations(range(3, 7), 2):
    assert inv(g[i]) == cyc(6, (1, i, 2))
    assert mul(g[j], inv(g[i])) == cyc(6, (1, i, j))
assert mul(g[4], inv(g[3])) == cyc(6, (1, 3, 4)) and mul(g[6], inv(g[5])) == cyc(6, (1, 5, 6))
assert mul(g[4], inv(g[3]), inv(g[5]), g[6], inv(g[5])) == sigma
assert mul(cyc(6, (1, 2, 3)), cyc(6, (3, 4, 5)), cyc(6, (4, 5, 6))) == sigma
assert mul(cyc(6, (1, 2, 3, 4, 5)), cyc(6, (4, 5, 6))) == sigma
ok(uid)

uid = "x.grp.permutations.alternating-group.08"
for n in range(4, 9):
    G = {i: cyc(n, (1, 2, i)) for i in range(3, n + 1)}
    for sigma in An(n):
        m = sigma[n - 1]
        if m == n:
            rho = ident(n)
        elif m == 1:
            rho = inv(G[n])
            assert rho == cyc(n, (1, n, 2))
        elif m == 2:
            rho = G[n]
        else:
            rho = compose(inv(G[n]), G[m])
        assert compose(rho, sigma)[n - 1] == n
assert An(3) == {ident(3), cyc(3, (1, 2, 3)), compose(cyc(3, (1, 2, 3)), cyc(3, (1, 2, 3)))}
ok(uid)

uid = "x.grp.permutations.alternating-group.09"
assert conjugators == {cyc(4, (2, 3)), cyc(4, (1, 3)), cyc(4, (1, 2))}
assert not any(conj(g, x4) == y4 for g in An(4))
ok(uid)

uid = "x.grp.permutations.alternating-group.10"
for n in range(1, 4):
    assert double_transpositions(n) == set()
    assert gen([], n) == {ident(n)}
    assert ({ident(n)} == An(n)) == (n in (1, 2))
assert gen(list(double_transpositions(4)), 4) == V and len(An(4)) == 12
assert gen(list(double_transpositions(5)), 5) == An(5)
assert mul(cyc(5, (1, 2), (3, 4)), cyc(5, (1, 2), (4, 5))) == cyc(5, (3, 4, 5))
ok(uid)

uid = "x.grp.permutations.alternating-group.13"
for a, b, c, d, e in permutations(range(1, 6), 5):
    xx, yy = cyc(5, (a, b), (d, e)), cyc(5, (a, c), (d, e))
    assert sgn(xx) == sgn(yy) == 1
    assert compose(xx, yy) == cyc(5, (a, c, b))
    assert comm(xx, yy) == cyc(5, (a, b, c))
A4 = An(4)
assert is_subgroup(V, 4) and all(conj(g, v) in V for g in Sn(4) for v in V)
commA4 = {comm(p, q) for p in A4 for q in A4}
assert commA4 == V
assert comm(cyc(4, (1, 2, 3)), cyc(4, (1, 2, 4))) == cyc(4, (1, 2), (3, 4))
assert conj(cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))) == cyc(4, (1, 4), (2, 3))
assert conj(cyc(4, (1, 3, 2)), cyc(4, (1, 2), (3, 4))) == cyc(4, (1, 3), (2, 4))
assert not (three_cycles(4) & commA4)
ok(uid)

uid = "x.grp.permutations.alternating-group.14"


def has_subgroup_iso(m, target_order, test):
    """Search the subgroups of A_m generated by at most two elements."""
    A = sorted(An(m))
    for a in A:
        for b in A:
            H = gen([a, b], m)
            if len(H) == target_order and test(H, m):
                return True
    return False


def is_s3(H, m):
    return sum(1 for h in H if order(h) == 2) == 3 and sum(1 for h in H if order(h) == 3) == 2


def is_c4(H, m):
    return any(order(h) == 4 for h in H)


# (a) S_2: A_3 has odd order 3; A_4 has (1 2)(3 4)
assert len(An(3)) % 2 == 1 and cyc(4, (1, 2), (3, 4)) in An(4)
# (b) S_3: none in A_4, one in A_5
assert not has_subgroup_iso(4, 6, is_s3)
assert len(image3) == 6 and is_s3(image3, 5) and image3 <= An(5)
# (c) C_4: no element of order 4 in A_m for m <= 5; one in A_6
assert all(order(p) != 4 for m in range(1, 6) for p in An(m))
assert order(cyc(6, (1, 2, 3, 4), (5, 6))) == 4 and sgn(cyc(6, (1, 2, 3, 4), (5, 6))) == 1
# (d) S_4: 24 divides neither 12 nor 60; embedded in A_6
assert 12 % 24 and 60 % 24
img4 = {embed(g, 4) for g in Sn(4)}
assert len(img4) == 24 and img4 <= An(6) and is_subgroup(img4, 6)
ok(uid)

uid = "x.grp.permutations.alternating-group.15"


def dihedral(n):
    rot = cyc(n, tuple(range(1, n + 1)))
    ref = tuple(((n + 2 - i - 1) % n) + 1 for i in range(1, n + 1))  # i -> 2 - i mod n, fixes 1
    assert ref[0] == 1
    G = gen([rot, ref], n)
    assert len(G) == 2 * n
    return rot, G


for n in range(3, 17):
    rot, G = dihedral(n)
    rotations = [ident(n)]
    for _ in range(n - 1):
        rotations.append(compose(rot, rotations[-1]))
    reflections = [g for g in G if g not in rotations]
    for k, rk in enumerate(rotations):
        assert sgn(rk) == (-1) ** (k * (n - 1))
    through_vertex = [g for g in reflections if any(g[i] == i + 1 for i in range(n))]
    through_sides = [g for g in reflections if g not in through_vertex]
    if n % 2:
        assert len(through_vertex) == n
        assert all(sgn(g) == (1 if n % 4 == 1 else -1) for g in reflections)
    else:
        assert len(through_vertex) == len(through_sides) == n // 2
        vs = 1 if n % 4 == 2 else -1
        assert all(sgn(g) == vs for g in through_vertex)
        assert all(sgn(g) == -vs for g in through_sides)
    evens = [g for g in G if sgn(g) == 1]
    assert (len(evens) == 2 * n) == (n % 4 == 1)
    if n % 4 != 1:
        assert len(evens) == n
ok(uid)

uid = "x.grp.permutations.alternating-group.16"


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def an_has_order_n(n):
    for p in partitions(n):
        l = 1
        for k in p:
            l = lcm(l, k)
        if l == n and sum(1 for k in p if k % 2 == 0) % 2 == 0:
            return True
    return False


for n in range(1, 41):
    is_power_of_two = n & (n - 1) == 0
    expected = (n % 2 == 1) or (not is_power_of_two and n != 6)
    assert an_has_order_n(n) == expected, n
for n, ans in [(2, False), (4, False), (6, False), (8, False), (10, True), (12, True)]:
    assert an_has_order_n(n) == ans
w10 = cyc(10, (1, 2, 3, 4, 5), (6, 7), (8, 9))
assert order(w10) == 10 and sgn(w10) == 1
w12 = cyc(12, (1, 2, 3, 4), (5, 6, 7), (8, 9))
assert order(w12) == 12 and sgn(w12) == 1
# the construction in (c): lengths 2^a, m, 2 fit when (2^a - 1)(m - 1) >= 3
for n in range(2, 41, 2):
    a, m = 0, n
    while m % 2 == 0:
        a, m = a + 1, m // 2
    if m >= 3 and (a, m) != (1, 3):
        assert 2 ** a + m + 2 <= n and (2 ** a - 1) * (m - 1) >= 3
        assert lcm(2 ** a, m, 2) == n
ok(uid)

uid = "x.grp.permutations.alternating-group.17"
for n in range(3, 10):
    A = An(n) if n <= 8 else None
    if n % 2:
        c = cyc(n, tuple(range(1, n + 1)))
        for k in range(0, n - 2):
            ck = ident(n)
            for _ in range(k):
                ck = compose(c, ck)
            assert conj(ck, cyc(n, (1, 2, 3))) == cyc(n, (k + 1, k + 2, k + 3))
        H = gen([cyc(n, (1, 2, 3)), c], n)
    else:
        d = cyc(n, tuple(range(2, n + 1)))
        assert sgn(d) == 1
        for k in range(0, n - 2):
            dk = ident(n)
            for _ in range(k):
                dk = compose(d, dk)
            assert conj(dk, cyc(n, (1, 2, 3))) == cyc(n, (1, k + 2, k + 3))
        for j in range(3, n):
            u = cyc(n, (1, j, j + 1))
            assert mul(inv(u), cyc(n, (1, 2, j)), u) == inv(cyc(n, (1, 2, j + 1)))
        H = gen([cyc(n, (1, 2, 3)), d], n)
        if n >= 4:
            assert len(gen([cyc(n, (1, 2, 3)), cyc(n, tuple(range(1, n + 1)))], n)) == factorial(n)
    assert len(H) == factorial(n) // 2 and all(sgn(h) == 1 for h in list(H)[:200])
    if A is not None:
        assert H == A
ok(uid)

uid = "x.grp.permutations.alternating-group.19"
assert sgn(cyc(4, (1, 2))) == -1
K = {ident(4), cyc(4, (1, 2)), cyc(4, (3, 4)), cyc(4, (1, 2), (3, 4))}
assert is_subgroup(K, 4)
H = {ident(4), cyc(4, (1, 2))}
assert is_subgroup(H, 4) and {k for k in K if sgn(k) == 1} == {ident(4), cyc(4, (1, 2), (3, 4))} != H
for n in range(1, 6):
    assert gen([compose(g, g) for g in Sn(n)], n) == An(n)
    T = [p for p in Sn(n) if sorted(len(c) for c in cycles(p) if len(c) > 1) == [2]]
    if n >= 2:
        assert gen(T, n) == set(Sn(n))
        assert {conj(g, cyc(n, (1, 2))) for g in Sn(n)} == set(T)
assert 60 // 30 == 2
ok(uid)

# ---------------------------------------------------------------- instances of general exercises
# Ex 5 (d): odd order implies even; in a subgroup of order 2k, k odd, with an odd element,
# the even elements are those of odd order
for n in range(1, 7):
    assert all(sgn(p) == 1 for p in Sn(n) if order(p) % 2 == 1)
for n in (4, 5):
    Gn = sorted(Sn(n))
    subs = {frozenset(gen([a, b], n)) for a in Gn for b in Gn[:40]} | {frozenset(gen([a], n)) for a in Gn}
    seen_k = set()
    for H in subs:
        if len(H) % 4 == 2 and any(sgn(h) == -1 for h in H):
            seen_k.add(len(H))
            assert {h for h in H if sgn(h) == 1} == {h for h in H if order(h) % 2 == 1}
    assert {2, 6} <= seen_k
assert [order(p) for p in sorted(An(3))] and sorted(order(p) for p in An(3)) == [1, 3, 3]
assert all(order(p) == 2 for p in Sn(3) if sgn(p) == -1)
print("ok  x.grp.permutations.alternating-group.05 (instances n <= 6; not a script mark)")

for n in range(3, 8):
    for m in range(2, n + 1):
        mc = [p for p in Sn(n) if sorted(len(c) for c in cycles(p) if len(c) > 1) == [m]]
        H = gen(mc, n)
        assert len(H) == (factorial(n) // 2 if m % 2 else factorial(n))
        if m >= 3:
            sig = cyc(n, tuple(range(1, m + 1)))
            t = cyc(n, (1, 2))
            assert mul(sig, t, inv(sig), inv(t)) == cyc(n, (1, 3, 2))
            assert ctype(conj(t, inv(sig))) == ctype(sig)
print("ok  x.grp.permutations.alternating-group.11 (instances 3 <= m <= n <= 7; not a script mark)")

for n in range(1, 7):
    A = list(An(n))
    centre = [z for z in A if all(compose(z, g) == compose(g, z) for g in A)]
    abelian = len(centre) == len(A)
    assert abelian == (n <= 3)
    if n >= 4:
        assert centre == [ident(n)]
print("ok  x.grp.permutations.alternating-group.12 (instances n <= 6; not a script mark)")

random.seed(6)
for trial in range(300):
    n = random.randint(3, 7)
    T3 = sorted(three_cycles(n))
    T = random.sample(T3, random.randint(1, min(5, len(T3))))
    G = gen(T, n)
    orbit = {g[0] for g in G}
    if len(orbit) == n:
        assert G == An(n)
for a, b, c, x, y in permutations(range(1, 6), 5):
    tt = cyc(5, (a, x, y))
    gg = cyc(5, (a, b, c))
    ss = conj(gg, tt)
    assert ss == cyc(5, (b, x, y))
    assert compose(tt, inv(ss)) == cyc(5, (a, x, b))
print("ok  x.grp.permutations.alternating-group.18 (identities and random instances; not a script mark)")
