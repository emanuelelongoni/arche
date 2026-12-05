"""Checks for lessons/groups/permutations/03-conjugacy.md.

Permutations of {1, ..., n} are tuples p with p[i - 1] the image of i.
compose(s, t) is "t first, then s", the convention of the library:
(s t)(i) = s(t(i)).
"""
from collections import Counter
from itertools import permutations
from math import factorial, gcd, prod


def perm(cycles, n):
    p = list(range(1, n + 1))
    for c in cycles:
        for i, a in enumerate(c):
            p[a - 1] = c[(i + 1) % len(c)]
    return tuple(p)


def compose(s, t):
    """t first, then s."""
    return tuple(s[t[i] - 1] for i in range(len(t)))


def inverse(s):
    r = [0] * len(s)
    for i, x in enumerate(s):
        r[x - 1] = i + 1
    return tuple(r)


def conj(s, t):
    """s t s^-1."""
    return compose(compose(s, t), inverse(s))


def identity(n):
    return tuple(range(1, n + 1))


def power(s, k):
    n = len(s)
    if k < 0:
        s, k = inverse(s), -k
    r = identity(n)
    for _ in range(k):
        r = compose(s, r)
    return r


def cycles_of(p, keep_fixed=False):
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
        if len(c) > 1 or keep_fixed:
            out.append(tuple(c))
    return out


def ctype(p):
    return tuple(sorted((len(c) for c in cycles_of(p, keep_fixed=True)), reverse=True))


def order(p):
    k, q = 1, p
    while q != identity(len(p)):
        q, k = compose(p, q), k + 1
    return k


def sym(n):
    return [tuple(x) for x in permutations(range(1, n + 1))]


def centraliser(t, G):
    return [g for g in G if compose(g, t) == compose(t, g)]


def generated(gens, n):
    group, frontier = {identity(n)}, [identity(n)]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = compose(g, x)
                if y not in group:
                    group.add(y)
                    new.append(y)
        frontier = new
    return group


def partitions(n, largest=None):
    largest = n if largest is None else largest
    if n == 0:
        yield ()
        return
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def z(lam):
    m = Counter(lam)
    return prod(i ** mi * factorial(mi) for i, mi in m.items())


def done(unit):
    print("ok", unit)


# The convention, against a product worked by hand: (1 2)(1 3) sends 1 -> 3 -> 3,
# 3 -> 1 -> 2, 2 -> 2 -> 1, so it is (1 3 2).
assert compose(perm([(1, 2)], 3), perm([(1, 3)], 3)) == perm([(1, 3, 2)], 3)
assert compose(perm([(1, 3)], 3), perm([(1, 2)], 3)) == perm([(1, 2, 3)], 3)

S = {n: sym(n) for n in range(1, 8)}

# --- pair ----------------------------------------------------------------------------
tau = perm([(1, 2, 3), (4, 5)], 5)
sigma = perm([(1, 4), (2, 5, 3)], 5)
assert [sigma[i - 1] for i in range(1, 6)] == [4, 5, 2, 1, 3]
assert [inverse(sigma)[i - 1] for i in range(1, 6)] == [4, 3, 5, 1, 2]
x = conj(sigma, tau)
assert [x[i - 1] for i in range(1, 6)] == [3, 4, 1, 5, 2]
assert x == perm([(1, 3), (2, 4, 5)], 5) == perm([(4, 5, 2), (1, 3)], 5)
t12 = perm([(1, 2)], 5)
y = conj(t12, tau)
assert [y[i - 1] for i in range(1, 6)] == [3, 1, 2, 5, 4]
assert y == perm([(2, 1, 3), (4, 5)], 5) == perm([(1, 3, 2), (4, 5)], 5)
done("grp.permutations.pair-conjugacy-relabel-two-ways")

# --- instances of the theorems (instance checks only) ----------------------------------
for n in range(1, 7):
    G = S[n]
    for t in G:
        for s in G:
            r = conj(s, t)
            assert r == perm([tuple(s[a - 1] for a in c) for c in cycles_of(t)], n)
            assert ctype(r) == ctype(t)
print("instances: grp.permutations.conjugation-relabels for n <= 6")
for n in range(1, 7):
    G = S[n]
    classes = {}
    for t in G:
        classes.setdefault(frozenset(conj(s, t) for s in G), t)
    assert len(classes) == len(list(partitions(n)))
    by_type = Counter(ctype(t) for t in G)
    for cl in classes:
        types = {ctype(t) for t in cl}
        assert len(types) == 1 and len(cl) == by_type[types.pop()]
    for t in G:
        assert len(centraliser(t, G)) == z(ctype(t))
    assert [g for g in G if all(compose(g, h) == compose(h, g) for h in G)] == ([identity(n)] if n >= 3 else G)
print("instances: conjugacy-is-cycle-type, number-of-classes-of-sn, centraliser-of-permutation, centre-of-sn for n <= 6")
assert [len(list(partitions(n))) for n in range(1, 9)] == [1, 2, 3, 5, 7, 11, 15, 22]
print("ok p(1), ..., p(8) in grp.permutations.number-of-classes-of-sn")

# The structure R W in centraliser-of-permutation, for every element of S_6.
for t in S[6]:
    cyc = cycles_of(t, keep_fixed=True)
    C = set(centraliser(t, S[6]))
    R = generated([perm([c], 6) for c in cyc if len(c) > 1], 6)
    W = set()
    for pi in permutations(range(len(cyc))):
        if all(len(cyc[pi[j]]) == len(cyc[j]) for j in range(len(cyc))):
            w = [0] * 6
            for j, c in enumerate(cyc):
                for u, a in enumerate(c):
                    w[a - 1] = cyc[pi[j]][u]
            W.add(tuple(w))
    assert R <= C and W <= C and len(R) * len(W) == len(C)
    assert {compose(r, w) for r in R for w in W} == C
print("instances: the factorisation C = R W of centraliser-of-permutation for n = 6")

# centraliser-distinct-cycle-lengths and the A_n clause (sign by counting inversions)
def sign(p):
    n = len(p)
    return (-1) ** sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])


for n in range(1, 8):
    for lam in partitions(n):
        if len(set(lam)) != len(lam):
            continue
        t, start, cyc = None, 1, []
        for k in lam:
            cyc.append(tuple(range(start, start + k)))
            start += k
        t = perm(cyc, n)
        C = set(centraliser(t, S[n]))
        powers = {identity(n)}
        for c in cyc:
            powers = {compose(power(perm([c], n), e), q) for q in powers for e in range(len(c))}
        assert C == powers and len(C) == prod(lam)
        assert sum(1 for s in S[n] if ctype(s) == lam) == factorial(n) // prod(lam)
        if all(k % 2 for k in lam):
            assert all(sign(c) == 1 for c in C)
print("instances: grp.permutations.centraliser-distinct-cycle-lengths for n <= 7")

for n in range(1, 8):
    a = perm([tuple(range(1, n + 1))], n)
    assert set(centraliser(a, S[n])) == {power(a, j) for j in range(n)}
    assert sum(1 for s in S[n] if ctype(s) == (n,)) == factorial(n - 1)
    if n >= 3:
        b = perm([tuple(range(1, n))], n)
        assert set(centraliser(b, S[n])) == {power(b, j) for j in range(n - 1)}
b2 = identity(2)
assert len(centraliser(b2, S[2])) == 2  # n = 2: the "1-cycle" is e and its centraliser is S_2
print("instances: grp.permutations.centraliser-of-n-cycle for n <= 7")

for n in range(1, 8):
    for lam in partitions(n):
        m = Counter(lam)
        lhs = prod(i ** mi * factorial(mi) for i, mi in m.items())
        mid = prod(factorial(i * mi) for i, mi in m.items())
        assert lhs <= mid <= factorial(n)
        if lhs == factorial(n):
            assert lam == (1,) * n or lam == (2,)
print("instances: the inequality in grp.permutations.centre-of-sn.proof-classes-of-size-one for n <= 7")

for n in range(1, 7):
    for s in S[n]:
        m = order(s)
        for k in range(-m, 2 * m + 1):
            if gcd(k, m) == 1:
                assert ctype(power(s, k)) == ctype(s)
            else:
                assert m == 1 or ctype(power(s, k)) != ctype(s)
print("instances: grp.permutations.conjugate-to-coprime-powers for n <= 6")

# --- examples -------------------------------------------------------------------------
S4 = S[4]
table = {(1, 1, 1, 1): (1, 24), (2, 1, 1): (6, 4), (2, 2): (3, 8), (3, 1): (8, 3), (4,): (6, 4)}
cnt = Counter(ctype(t) for t in S4)
for lam, (size, cent) in table.items():
    assert cnt[lam] == size and z(lam) == cent and size * cent == 24
assert sum(cnt.values()) == 24 and len(cnt) == 5
assert cnt[(4,)] == 6 and cnt[(2, 2)] == 3
done("grp.permutations.eg-conjugacy-classes-of-s4")

t = perm([(1, 2, 3), (4, 5)], 5)
r = perm([(1, 4, 2), (3, 5)], 5)
sols = {g for g in S[5] if conj(g, t) == r}
expected = {perm(c, 5) for c in ([(2, 4, 3)], [(2, 4, 5, 3)], [(1, 2), (3, 4)], [(1, 2), (3, 4, 5)],
                                  [(1, 4, 3)], [(1, 4, 5, 3)])}
assert sols == expected and len(sols) == 6
s0 = perm([(2, 4, 3)], 5)
assert {compose(s0, c) for c in centraliser(t, S[5])} == sols
# the six alignments: rotate (1 4 2) and flip (3 5)
aligned = set()
for top in ([(1, 2, 3), (4, 5)],):
    for bottom3 in ((1, 4, 2), (4, 2, 1), (2, 1, 4)):
        for bottom2 in ((3, 5), (5, 3)):
            g = [0] * 5
            for a, b in zip((1, 2, 3, 4, 5), bottom3 + bottom2):
                g[a - 1] = b
            aligned.add(tuple(g))
assert aligned == sols
done("grp.permutations.eg-conjugacy-all-conjugators")

t = perm([(1, 2), (3, 4)], 4)
C = set(centraliser(t, S4))
assert C == {perm(c, 4) for c in ([], [(1, 2)], [(3, 4)], [(1, 2), (3, 4)], [(1, 3), (2, 4)],
                                    [(1, 4), (2, 3)], [(1, 3, 2, 4)], [(1, 4, 2, 3)])}
assert C == generated([perm([(1, 3, 2, 4)], 4), perm([(1, 2)], 4)], 4)
assert order(perm([(1, 3, 2, 4)], 4)) == 4
assert conj(perm([(1, 2)], 4), perm([(1, 3, 2, 4)], 4)) == inverse(perm([(1, 3, 2, 4)], 4))
done("grp.permutations.eg-conjugacy-centraliser-of-double-transposition")

S6 = sym(6)
t = perm([(1, 2, 3), (4, 5, 6)], 6)
C = set(centraliser(t, S6))
assert len(C) == 18
R = generated([perm([(1, 2, 3)], 6), perm([(4, 5, 6)], 6)], 6)
w = perm([(1, 4), (2, 5), (3, 6)], 6)
assert len(R) == 9 and w in C and C == R | {compose(r, w) for r in R}
assert conj(w, perm([(1, 2, 3)], 6)) == perm([(4, 5, 6)], 6)
assert compose(w, perm([(1, 2, 3)], 6)) != compose(perm([(1, 2, 3)], 6), w)
done("grp.permutations.eg-conjugacy-centraliser-of-two-3-cycles")

s = perm([(1, 2, 3), (4, 5, 6, 7)], 7)
C = set(centraliser(s, S[7]))
assert len(C) == 12 and order(s) == 12 and C == {power(s, j) for j in range(12)}
assert power(s, 4) == perm([(1, 2, 3)], 7) and power(s, 9) == perm([(4, 5, 6, 7)], 7)
assert sum(1 for g in S[7] if ctype(g) == (4, 3)) == 5040 // 12 == 420
done("grp.permutations.eg-conjugacy-centraliser-3-4-in-s7")

cnt6 = Counter(ctype(t) for t in S6)
assert cnt6[(2, 1, 1, 1, 1)] == 15 and cnt6[(2, 2, 2)] == 15
assert z((2, 1, 1, 1, 1)) == 48 == z((2, 2, 2))
assert order(perm([(1, 2)], 6)) == 2 == order(perm([(1, 2), (3, 4), (5, 6)], 6))
done("grp.permutations.eg-conjugacy-equal-class-sizes-in-s6")

# --- false statements -----------------------------------------------------------------
s3 = sym(3)
s = perm([(1, 2, 3)], 3)
t = perm([(1, 2)], 3)
assert conj(s, t) == perm([(2, 3)], 3)
assert perm([(inverse(s)[0], inverse(s)[1])], 3) == perm([(1, 3)], 3) != conj(s, t)
assert compose(compose(inverse(s), t), s) == perm([(1, 3)], 3)
done("grp.permutations.false-conjugation-by-the-inverse")

a, b = perm([(1, 2)], 4), perm([(1, 2), (3, 4)], 4)
assert order(a) == order(b) == 2 and all(conj(g, a) != b for g in S4)
done("grp.permutations.false-same-order-conjugate")

A3 = [identity(3), perm([(1, 2, 3)], 3), perm([(1, 3, 2)], 3)]
assert all(conj(g, A3[1]) == A3[1] for g in A3)
assert ctype(A3[1]) == ctype(A3[2])
assert any(conj(g, A3[1]) == A3[2] for g in s3)
done("grp.permutations.false-same-type-conjugate-in-a-subgroup")

C = set(centraliser(perm([(1, 2)], 4), S4))
assert len(C) == 4 and perm([(3, 4)], 4) in C
assert C == {identity(4), perm([(1, 2)], 4), perm([(3, 4)], 4), perm([(1, 2), (3, 4)], 4)}
assert all(len(centraliser(perm([tuple(range(1, k + 1))], n), sym(n))) == k
           for n in range(1, 4) for k in range(2, n + 1))
c4 = perm([(1, 2, 3, 4)], 6)
assert compose(c4, perm([(5, 6)], 6)) == compose(perm([(5, 6)], 6), c4)
assert perm([(5, 6)], 6) not in {power(c4, j) for j in range(4)}
assert len(centraliser(c4, S6)) == 8
done("grp.permutations.false-centraliser-of-a-cycle-is-cyclic")

c = perm([(1, 2, 3)], 3)
assert {g for g in s3 if conj(g, c) == c} == set(A3)
done("grp.permutations.false-conjugator-is-unique")

assert all(compose(g, h) == compose(h, g) for g in S[2] for h in S[2]) and len(S[2]) == 2
done("grp.permutations.false-centre-trivial-for-all-n")

t = perm([(1, 2)], 4)
assert sum(1 for g in S4 if ctype(g) == ctype(t)) == 6 != 24 // 2
assert len(centraliser(t, S4)) == 4 == 2 * 1 * 1 * factorial(2)
done("grp.permutations.false-conjugacy-class-size-ignores-repeats")

# --- exercises ------------------------------------------------------------------------
a = perm([(3, 2, 5, 4, 1)], 5)
sg = perm([(1, 3), (2, 4, 5)], 5)
assert conj(sg, a) == perm([(1, 4, 2, 5, 3)], 5)
assert inverse(sg) == perm([(1, 3), (2, 5, 4)], 5)
assert compose(compose(inverse(sg), a), sg) == perm([(1, 5, 4, 2, 3)], 5)
x = perm([(1, 2), (3, 4, 5)], 5)
assert conj(perm([(1, 5, 2)], 5), x) == perm([(5, 1), (3, 4, 2)], 5) == perm([(1, 5), (2, 3, 4)], 5)
done("x.grp.permutations.conjugacy.01")

for n in range(3, 10):
    a = perm([tuple(range(1, n + 1))], n)
    assert conj(perm([(1, 2)], n), a) == perm([(2, 1) + tuple(range(3, n + 1))], n)
    assert conj(perm([(1, n)], n), a) == perm([(n,) + tuple(range(2, n)) + (1,)], n)
    rev = tuple(n + 1 - i for i in range(1, n + 1))
    assert conj(rev, a) == inverse(a) == perm([tuple(range(n, 0, -1))], n)
    assert conj(perm([(1, 2)], n), a) != a
done("x.grp.permutations.conjugacy.02 (n = 3, ..., 9)")

tau = perm([(5, 3, 4, 1, 2)], 7)
mu = perm([(3, 4, 2, 1, 5)], 7)
s = perm([(5, 3, 4, 2), (6, 7)], 7)
assert conj(s, tau) == mu
assert conj(inverse(s), tau) != mu and conj(inverse(s), tau) == perm([(2, 5, 3, 1, 4)], 7)
assert compose(compose(inverse(s), tau), s) == perm([(2, 5, 3, 1, 4)], 7)
sols = {g for g in S[7] if conj(g, tau) == mu}
C = set(centraliser(tau, S[7]))
assert len(C) == 10 and C == {compose(power(tau, j), e) for j in range(5) for e in (identity(7), perm([(6, 7)], 7))}
assert sols == {compose(s, c) for c in C} and len(sols) == 10
fix67 = {g for g in sols if g[5] == 6 and g[6] == 7}
assert len(fix67) == 5 and perm([(1, 2)], 7) in fix67
assert fix67 == {perm(c, 7) for c in ([(2, 5, 3, 4)], [(1, 2)], [(1, 3), (2, 4, 5)], [(1, 4, 3, 5)], [(1, 5, 4), (2, 3)])}
assert perm([(5, 3, 4, 2)], 7) == perm([(2, 5, 3, 4)], 7)
done("x.grp.permutations.conjugacy.03")

S5 = S[5]
cnt5 = Counter(ctype(t) for t in S5)
table5 = {(1, 1, 1, 1, 1): (1, 120), (2, 1, 1, 1): (10, 12), (2, 2, 1): (15, 8), (3, 1, 1): (20, 6),
          (3, 2): (20, 6), (4, 1): (30, 4), (5,): (24, 5)}
assert len(cnt5) == 7 == len(table5)
for lam, (size, cent) in table5.items():
    assert cnt5[lam] == size and z(lam) == cent and size * cent == 120
    assert len(centraliser(next(t for t in S5 if ctype(t) == lam), S5)) == cent
assert sum(size for size, _ in table5.values()) == 120
orders = {lam: order(next(t for t in S5 if ctype(t) == lam)) for lam in table5}
assert orders == {(1, 1, 1, 1, 1): 1, (2, 1, 1, 1): 2, (2, 2, 1): 2, (3, 1, 1): 3, (3, 2): 6, (4, 1): 4, (5,): 5}
done("x.grp.permutations.conjugacy.04")

C = set(centraliser(perm([(1, 2)], 5), S5))
assert len(C) == 12
assert C == {compose(e, q) for e in (identity(5), perm([(1, 2)], 5))
             for q in S5 if q[0] == 1 and q[1] == 2}
assert len(centraliser(perm([(1, 2), (3, 4), (5, 6)], 6), S6)) == 48 == 2 ** 3 * 6
assert len(centraliser(perm([(1, 2, 3, 4, 5, 6)], 6), S6)) == 6
assert z((3, 3, 3)) == 162 and z((3, 2, 1)) == 6
assert len(centraliser(perm([(1, 2, 3), (4, 5)], 6), S6)) == 6
done("x.grp.permutations.conjugacy.05")

r = perm([(1, 2, 3, 4)], 4)
f = perm([(1, 3)], 4)
D4 = generated([r, f], 4)
assert D4 == {perm(c, 4) for c in ([], [(1, 2, 3, 4)], [(1, 3), (2, 4)], [(1, 4, 3, 2)], [(1, 3)], [(2, 4)],
                                    [(1, 2), (3, 4)], [(1, 4), (2, 3)])}
assert conj(r, perm([(1, 2), (3, 4)], 4)) == perm([(1, 4), (2, 3)], 4)
assert conj(r, perm([(1, 3)], 4)) == perm([(2, 4)], 4)
r2 = perm([(1, 3), (2, 4)], 4)
assert all(compose(g, r2) == compose(r2, g) for g in D4)
V = [identity(4), perm([(1, 2), (3, 4)], 4), perm([(1, 3), (2, 4)], 4), perm([(1, 4), (2, 3)], 4)]
assert all(compose(g, h) == compose(h, g) for g in V for h in V)
A4 = [t for t in S4 if ctype(t) in ((1, 1, 1, 1), (3, 1), (2, 2))]
assert len(A4) == 12 and set(A4) == generated([perm([(1, 2, 3)], 4), perm([(1, 2), (3, 4)], 4)], 4)
x3, y3 = perm([(1, 2, 3)], 4), perm([(1, 3, 2)], 4)
conjugators = {g for g in S4 if conj(g, x3) == y3}
assert conjugators == {perm([(2, 3)], 4), perm([(1, 3)], 4), perm([(1, 2)], 4)}
assert compose(perm([(2, 3)], 4), x3) == perm([(1, 3)], 4)
assert compose(perm([(2, 3)], 4), y3) == perm([(1, 2)], 4)
assert not conjugators & set(A4)
assert conj(perm([(1, 3, 2)], 4), perm([(1, 2), (3, 4)], 4)) == perm([(1, 3), (2, 4)], 4)
done("x.grp.permutations.conjugacy.06")

# Exercise 7: the witness, and the step that fails.
assert [i for i in range(1, 5) if x3[i - 1] == i] == [4]
assert not any(conj(g, x3) == y3 for g in A4)
x5 = perm([(1, 2, 3)], 5)
assert compose(perm([(4, 5)], 5), x5) == compose(x5, perm([(4, 5)], 5))
done("x.grp.permutations.conjugacy.07 (the witness and the count of unmoved points)")

# Exercise 10: the three cases.
for n in range(3, 7):
    for sg in sym(n):
        if sg == identity(n):
            continue
        cyc = cycles_of(sg)
        long = [c for c in cyc if len(c) >= 3]
        if long:
            a_, b_ = long[0][0], long[0][1]
            t = perm([(a_, b_)], n)
            assert conj(sg, t) == perm([(sg[a_ - 1], sg[b_ - 1])], n) != t
        elif len(cyc) >= 2:
            (a_, b_), (c_, d_) = cyc[0], cyc[1]
            t = perm([(a_, c_)], n)
            assert conj(sg, t) == perm([(b_, d_)], n) != t
        else:
            (a_, b_), = cyc
            c_ = next(i for i in range(1, n + 1) if i not in (a_, b_))
            t = perm([(a_, c_)], n)
            assert conj(sg, t) == perm([(b_, c_)], n) != t
done("x.grp.permutations.conjugacy.10 (each case checked on every non-identity element for n = 3, ..., 6)")

c4 = perm([(1, 2, 3, 4)], 6)
assert set(centraliser(c4, S6)) == {compose(power(c4, j), e) for j in range(4) for e in (identity(6), perm([(5, 6)], 6))}
assert len(centraliser(c4, S6)) == 4 * factorial(2)
done("x.grp.permutations.conjugacy.11 (the instance (1 2 3 4) in S_6)")

e2 = perm([(1, 2)], 2)
assert power(e2, 2) == identity(2) != e2
for n in range(1, 7):
    for sg in S[n]:
        m = order(sg)
        same2 = ctype(power(sg, 2)) == ctype(sg)
        assert same2 == (m % 2 == 1)
a, b = perm([(1, 2), (3, 4)], 4), perm([(1, 3), (2, 4)], 4)
assert compose(a, b) == compose(b, a) and conj(perm([(2, 3)], 4), a) == b
done("x.grp.permutations.conjugacy.12")

for n, k in ((3, 3), (4, 5), (5, 7)):
    G = S[n]
    pairs = sum(1 for g in G for h in G if compose(g, h) == compose(h, g))
    assert pairs == k * factorial(n)
from fractions import Fraction
assert Fraction(3 * 6, 36) == Fraction(1, 2) and Fraction(5 * 24, 576) == Fraction(5, 24)
assert Fraction(7 * 120, 120 ** 2) == Fraction(7, 120)
done("x.grp.permutations.conjugacy.13")

def normaliser(H, G):
    return {g for g in G if {conj(g, h) for h in H} == H}


H4 = generated([perm([(1, 2, 3, 4)], 4)], 4)
conjs = {frozenset(conj(g, h) for h in H4) for g in S4}
assert len(conjs) == 3 and len(normaliser(H4, S4)) == 8
assert normaliser(H4, S4) == D4
assert conj(perm([(1, 3)], 4), perm([(1, 2, 3, 4)], 4)) == perm([(1, 4, 3, 2)], 4)
assert sum(1 for t in S4 if ctype(t) == (4,)) == 6
H5 = generated([perm([(1, 2, 3, 4, 5)], 5)], 5)
conjs5 = {frozenset(conj(g, h) for h in H5) for g in S5}
assert len(conjs5) == 6 and len(normaliser(H5, S5)) == 20
rho = perm([(2, 3, 5, 4)], 5)
assert conj(rho, perm([(1, 2, 3, 4, 5)], 5)) == perm([(1, 3, 5, 2, 4)], 5) == power(perm([(1, 2, 3, 4, 5)], 5), 2)
assert normaliser(H5, S5) == generated([perm([(1, 2, 3, 4, 5)], 5), rho], 5)
assert sum(1 for t in S5 if ctype(t) == (5,)) == 24
done("x.grp.permutations.conjugacy.14")

Vs = set(V)
assert generated(V, 4) == Vs and {conj(g, v) for g in S4 for v in V} == Vs
assert compose(V[1], V[2]) == V[3]
T = {identity(4), perm([(1, 2), (3, 4)], 4)}
assert conj(perm([(2, 3)], 4), perm([(1, 2), (3, 4)], 4)) == perm([(1, 3), (2, 4)], 4)
assert 24 % 9 != 0 and 24 % 7 != 0
assert sum(1 for t in S4 if ctype(t) == (3, 1)) == 8
assert conj(perm([(1, 2)], 4), perm([(1, 2, 3, 4)], 4)) == perm([(1, 3, 4, 2)], 4) not in H4
done("x.grp.permutations.conjugacy.15")

def self_centralising(sg, G):
    return len(centraliser(sg, G)) == order(sg)


for n in range(1, 8):
    G = S[n]
    for lam in partitions(n):
        sg = next(t for t in G if ctype(t) == lam) if n <= 6 else perm(
            [tuple(range(sum(lam[:i]) + 1, sum(lam[:i]) + k + 1)) for i, k in enumerate(lam)], n)
        crit = len(set(lam)) == len(lam) and all(gcd(lam[i], lam[j]) == 1 for i in range(len(lam)) for j in range(i))
        if n <= 6:
            assert self_centralising(sg, G) == crit
        assert (z(lam) == order(sg)) == crit
small = [n for n in range(1, 8) for lam in partitions(n)
         if lam not in ((n,), (n - 1, 1)) and len(set(lam)) == len(lam)
         and all(gcd(lam[i], lam[j]) == 1 for i in range(len(lam)) for j in range(i))]
assert min(small) == 5 and (3, 2) in [lam for lam in partitions(5)]
assert self_centralising(perm([(1, 2, 3), (4, 5)], 5), S5)
assert self_centralising(perm([(1, 2, 3), (4, 5, 6, 7)], 7), S[7])
assert z((4, 3, 1)) == 12 == order(perm([(1, 2, 3), (4, 5, 6, 7)], 8))
assert z((6, 3)) == 18 != order(perm([(1, 2, 3), (4, 5, 6, 7, 8, 9)], 9)) == 6
done("x.grp.permutations.conjugacy.16")

for n in range(3, 13):
    sizes = {lam: factorial(n) // z(lam) for lam in partitions(n)}
    big = max(sizes.values())
    assert [lam for lam, v in sizes.items() if v == big] == [(n - 1, 1)] and big == n * factorial(n - 2)
    assert all(z(lam) > n - 1 for lam in sizes if lam != (n - 1, 1))
    nonid = {lam: v for lam, v in sizes.items() if lam != (1,) * n}
    small = min(nonid.values())
    smallest = sorted(lam for lam, v in nonid.items() if v == small)
    if n == 3:
        assert smallest == [(3,)] and small == 2
    elif n == 4:
        assert smallest == [(2, 2)] and small == 3
    elif n == 6:
        assert smallest == sorted([(2, 1, 1, 1, 1), (2, 2, 2)]) and small == 15
    else:
        assert smallest == [(2,) + (1,) * (n - 2)] and small == n * (n - 1) // 2
assert {lam: factorial(7) // z(lam) for lam in [(6, 1), (7,), (5, 2), (4, 3)]} == {(6, 1): 840, (7,): 720, (5, 2): 504, (4, 3): 420}
for n in range(5, 13):
    assert z((3,) + (1,) * (n - 3)) == 3 * factorial(n - 3) < 2 * factorial(n - 2)
    assert z((2, 2) + (1,) * (n - 4)) == 8 * factorial(n - 4) < 2 * factorial(n - 2)
for n in range(6, 13):
    assert z((2, 2, 2) + (1,) * (n - 6)) == 48 * factorial(n - 6)
    assert (48 * factorial(n - 6) < 2 * factorial(n - 2)) == (n >= 7)
done("x.grp.permutations.conjugacy.17 (the table for n = 3, ..., 12)")

for n in range(1, 7):
    for sg in S[n]:
        Sx, Tx = list(range(1, n + 1)), list(range(1, n + 1))
        for c in cycles_of(sg, keep_fixed=True):
            k = len(c)
            for i in range(k):
                Sx[c[i] - 1] = c[(-i) % k]
                Tx[c[i] - 1] = c[(1 - i) % k]
        Sx, Tx = tuple(Sx), tuple(Tx)
        assert compose(Sx, Sx) == identity(n) == compose(Tx, Tx)
        assert compose(Tx, Sx) == sg
        assert conj(Sx, sg) == inverse(sg)
done("x.grp.permutations.conjugacy.18 (every element of S_n, n <= 6)")

for n in range(1, 6):
    G = S[n]
    subs = {}
    for g in G:
        subs.setdefault(frozenset(generated([g], n)), set()).add(ctype(g))
    for H, types in subs.items():
        assert len(types) == 1
    for H1 in subs:
        for H2 in subs:
            conjugate = any(frozenset(conj(g, h) for h in H1) == H2 for g in G)
            assert conjugate == (subs[H1] == subs[H2])
done("x.grp.permutations.conjugacy.19 (n <= 5)")


# --- added after attack round 1 (2026-12-05) -------------------------------------------------
# Objection 1, beside grp.permutations.centre-of-sn.proof-classes-of-size-one: the strict bound
# needs n >= 3; in S_2 the centraliser of (1 2) has order 2 = 2!.
assert len(centraliser(perm([(1, 2)], 2), S[2])) == factorial(2)
for n in range(3, 8):
    assert all(z(lam) < factorial(n) for lam in partitions(n) if lam != (1,) * n)
done("grp.permutations.centre-of-sn.proof-classes-of-size-one (strict bound for n = 3, ..., 7; equality for (1 2) in S_2)")

# Objection 6, beside grp.permutations.conjugate-to-coprime-powers.proof-same-cycle-type and
# x.grp.permutations.conjugacy.18: the reversal a_i -> a_(k+1-i) and the map s: a_i -> a_(-i) differ.
c4 = perm([(1, 2, 3, 4)], 4)
rev = perm([(1, 4), (2, 3)], 4)
s_ = perm([(2, 4)], 4)
assert conj(rev, c4) == inverse(c4) == conj(s_, c4) and compose(rev, rev) == identity(4) and rev != s_
assert conj(perm([(1, 2)], 2), perm([(1, 2)], 2)) == perm([(1, 2)], 2)  # for a 2-cycle s = e also works
done("grp.permutations.conjugate-to-coprime-powers.proof-same-cycle-type (the reversal (1 4)(2 3) and s = (2 4) for (1 2 3 4))")


def phi(k):
    return sum(1 for a in range(1, k + 1) if gcd(a, k) == 1)


# Exercise 20: the normaliser of <(1 2 ... k)> in S_n, every 1 <= k <= n <= 6, with the description.
for n in range(1, 7):
    G = S[n]
    for k in range(1, n + 1):
        c = perm([tuple(range(1, k + 1))], n)
        H = generated([c], n)
        N = normaliser(H, G)
        assert len(N) == (factorial(n) if k == 1 else phi(k) * k * factorial(n - k))
        if k >= 2:
            assert len(centraliser(c, G)) == k * factorial(n - k)
            affine = {g for g in G if set(g[:k]) == set(range(1, k + 1))
                      and any(all((g[i - 1] - (a * i + b)) % k == 0 for i in range(1, k + 1))
                              for a in range(1, k + 1) if gcd(a, k) == 1 for b in range(k))}
            assert N == affine
        if k == 2:
            assert N == set(centraliser(c, G))
assert phi(4) * 4 == 8 and phi(5) * 5 == 20
# (b): n = 7, k = 5, by the coset count and by counting 5-cycles.
c5 = perm([(1, 2, 3, 4, 5)], 7)
assert len(centraliser(c5, S[7])) == 5 * factorial(2)
assert sum(1 for g in S[7] if any(conj(g, c5) == power(c5, a) for a in (1, 2, 3, 4))) == 40 == phi(5) * 5 * factorial(2)
assert sum(1 for t in S[7] if ctype(t) == (5, 1, 1)) == 504 and 504 // 4 == 126 == 5040 // 40
done("x.grp.permutations.conjugacy.20 (the formula and the description for n <= 6; 40 and 126 in S_7)")

# Exercise 21: the explicit construction on every element of S_4, ..., S_7; the witnesses in S_2, S_3.
def is_involution(g):
    return g != identity(len(g)) and compose(g, g) == identity(len(g))


for n in range(4, 8):
    for sg in S[n]:
        cyc = cycles_of(sg, keep_fixed=True)
        if any(len(c) >= 3 for c in cyc):
            Sx, Tx = list(range(1, n + 1)), list(range(1, n + 1))
            for c in cyc:
                k = len(c)
                for i in range(k):
                    Sx[c[i] - 1] = c[(-i) % k]
                    Tx[c[i] - 1] = c[(1 - i) % k]
            al, be = tuple(Tx), tuple(Sx)
        elif sg == identity(n):
            al = be = perm([(1, 2)], n)
        else:
            tr = cycles_of(sg)
            if len(tr) >= 2:
                al, be = perm(tr[:1], n), perm(tr[1:], n)
            else:
                (a_, b_), = tr
                c_, d_ = [i for i in range(1, n + 1) if i not in (a_, b_)][:2]
                al, be = perm([(a_, b_), (c_, d_)], n), perm([(c_, d_)], n)
        assert is_involution(al) and is_involution(be) and compose(al, be) == sg
for n in (2, 3):
    invs = [g for g in S[n] if is_involution(g)]
    prods = {compose(a, b) for a in invs for b in invs}
    assert perm([(1, 2)], n) not in prods
assert {compose(perm([(1, 2)], 3), perm([(1, 3)], 3))} == {perm([(1, 3, 2)], 3)}
for n in range(4, 8):
    invs = [g for g in S[n] if is_involution(g)]
    t3 = perm([(1, 2, 3)], n)
    assert all(not (compose(a, b) == compose(b, a) and compose(a, b) == t3) for a in invs for b in invs)
done("x.grp.permutations.conjugacy.21 ((a) by the construction on all of S_4, ..., S_7; (b) and (c) witnesses)")

# Exercise 22.
def from_row(row):
    return tuple(row)


s_a = from_row((6, 4, 3, 2, 8, 1, 7, 5))
s_b = from_row((5, 6, 1, 7, 8, 4, 2, 3))
assert s_a == perm([(1, 6), (2, 4), (5, 8)], 8) and ctype(s_a) == (2, 2, 2, 1, 1)
assert s_b == perm([(1, 5, 8, 3), (2, 6, 4, 7)], 8) and ctype(s_b) == (4, 4)
assert factorial(8) // z(ctype(s_a)) == 40320 // 96 == 420
assert factorial(8) // z(ctype(s_b)) == 40320 // 32 == 1260
s_c = perm([(1, 5, 9, 2), (3, 7, 4), (6, 8)], 9)
assert ctype(s_c) == (4, 3, 2) and factorial(9) // z((4, 3, 2)) == 362880 // 24 == 15120
# brute-force class sizes for types (2,2,2,1,1) and (4,4) in S_8, by counting permutations of the type
from itertools import permutations as _perms
cnt8 = Counter(ctype(tuple(p)) for p in _perms(range(1, 9)))
assert cnt8[(2, 2, 2, 1, 1)] == 420 and cnt8[(4, 4)] == 1260
done("x.grp.permutations.conjugacy.22")


# --- added after attack round 2 (2026-12-05) -------------------------------------------------
# Objection 1, x.grp.permutations.conjugacy.06: in A_3, which is abelian, the two 3-cycles are not
# conjugate; A_4 is the first non-abelian A_n, where part (d) shows the same.
A3 = [g for g in S[3] if sign(g) == 1]
assert set(A3) == {identity(3), perm([(1, 2, 3)], 3), perm([(1, 3, 2)], 3)}
assert all(compose(g, h) == compose(h, g) for g in A3 for h in A3)
assert not any(conj(g, perm([(1, 2, 3)], 3)) == perm([(1, 3, 2)], 3) for g in A3)
assert set(A4) == {g for g in S4 if sign(g) == 1}
assert not all(compose(g, h) == compose(h, g) for g in A4 for h in A4)
done("x.grp.permutations.conjugacy.06 (the smallest split class is in A_3; A_4 is the first non-abelian case)")

# Objections 2 and 3, grp.permutations.centre-of-sn.proof-classes-of-size-one: the class of sigma has
# at least n!/prod (i m_i)! elements; for a transposition this is C(n, 2), the exact size;
# for n <= 2 every element is central.
for n in range(1, 9):
    for lam in partitions(n):
        m = Counter(lam)
        bound = factorial(n) // prod(factorial(i * mi) for i, mi in m.items())
        assert factorial(n) // z(lam) >= bound
        assert (factorial(n) // z(lam) == bound) == (lam == (1,) * n or lam == (2,) + (1,) * (n - 2))
    if n >= 2:
        tr = (2,) + (1,) * (n - 2)
        assert factorial(n) // z(tr) == factorial(n) // (factorial(2) * factorial(n - 2)) == n * (n - 1) // 2
for n in (1, 2):
    assert all(compose(g, h) == compose(h, g) for g in S[n] for h in S[n])
done("grp.permutations.centre-of-sn.proof-classes-of-size-one (the lower bound for n <= 8, exact for transpositions; Z(S_n) = S_n for n <= 2)")

# Objection 11, grp.permutations.centraliser-distinct-cycle-lengths: for n = 1, A_1 = S_1.
assert [g for g in S[1] if sign(g) == 1] == S[1]
done("grp.permutations.centraliser-distinct-cycle-lengths (the remark: A_1 = S_1)")

# Objection 10, x.grp.permutations.conjugacy.16: for 2 <= n <= 6, if C(sigma) = <sigma> and sigma is
# even, no odd permutation commutes with sigma, and the S_n-class of sigma is two A_n-classes.
for n in range(2, 7):
    An = [g for g in S[n] if sign(g) == 1]
    for lam in partitions(n):
        sg = next(t for t in S[n] if ctype(t) == lam)
        if sign(sg) == 1 and self_centralising(sg, S[n]):
            assert all(sign(c) == 1 for c in centraliser(sg, S[n]))
            cls = {conj(g, sg) for g in S[n]}
            an_cls = {conj(g, sg) for g in An}
            assert len(an_cls) * 2 == len(cls)
done("x.grp.permutations.conjugacy.16 (the Where else remark, 2 <= n <= 6)")

# Objection 7, x.grp.permutations.conjugacy.17 (a): the full lists for n = 3, 6, 7, by brute force.
lists = {
    3: {(1, 1, 1): 1, (2, 1): 3, (3,): 2},
    6: {(1,) * 6: 1, (2, 1, 1, 1, 1): 15, (2, 2, 1, 1): 45, (2, 2, 2): 15, (3, 1, 1, 1): 40,
        (3, 2, 1): 120, (3, 3): 40, (4, 1, 1): 90, (4, 2): 90, (5, 1): 144, (6,): 120},
    7: {(1,) * 7: 1, (2,) + (1,) * 5: 21, (2, 2, 1, 1, 1): 105, (2, 2, 2, 1): 105, (3, 1, 1, 1, 1): 70,
        (3, 2, 1, 1): 420, (3, 2, 2): 210, (3, 3, 1): 280, (4, 1, 1, 1): 210, (4, 2, 1): 630,
        (4, 3): 420, (5, 1, 1): 504, (5, 2): 504, (6, 1): 840, (7,): 720},
}
for n, L in lists.items():
    assert dict(Counter(ctype(g) for g in S[n])) == L and sum(L.values()) == factorial(n)
assert len(lists[6]) == 11 and len(lists[7]) == 15
done("x.grp.permutations.conjugacy.17 ((a): the full lists for n = 3, 6, 7)")

# Objection 6, x.grp.permutations.conjugacy.18: for each g, "g is a product of two elements of order
# at most 2" is equivalent to "some element of order at most 2 conjugates g to g^-1" (n <= 5); the
# dihedral group <(1 2 ... n), reversal> has the property, for 3 <= n <= 7.
for n in range(1, 6):
    low = [g for g in S[n] if compose(g, g) == identity(n)]
    for g in S[n]:
        a = any(compose(t, s) == g for s in low for t in low)
        b = any(conj(s, g) == inverse(g) for s in low)
        assert a == b == True
for n in range(3, 8):
    rot = perm([tuple(range(1, n + 1))], n)
    refl = tuple(n + 1 - i for i in range(1, n + 1))
    Dn = generated([rot, refl], n)
    low = [g for g in Dn if compose(g, g) == identity(n)]
    assert len(Dn) == 2 * n and all(any(compose(t, s) == g for s in low for t in low) for g in Dn)
done("x.grp.permutations.conjugacy.18 (Where else: the equivalence for n <= 5; dihedral groups for 3 <= n <= 7)")
