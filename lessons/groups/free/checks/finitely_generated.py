"""Checks of the concrete claims in 02-finitely-generated-groups.md.

Run from the cluster directory: python3 checks/finitely_generated.py
Needs sympy (pip install sympy). Points are numbered from 0 here, from 1 in the lesson.
Lines ending "(instances)" check instances of a general claim only; they do not earn the mark `script`.
"""
import random
from fractions import Fraction
from itertools import combinations, product
from math import gcd

from sympy.combinatorics import Permutation, PermutationGroup

random.seed(20261205)


def perm(cycles, n):
    """A permutation of 0..n-1 from 1-based cycles, as the lesson writes them."""
    return Permutation([[i - 1 for i in c] for c in cycles], size=n)


def after(*gs):
    """The lesson's product g1 g2 ... gn: apply gn first and g1 last (sympy's a * b applies a first)."""
    out = gs[-1]
    for g in reversed(gs[:-1]):
        out = out * g
    return out


def elements(gens):
    return list(PermutationGroup(gens).generate())


def order_of(gens):
    return PermutationGroup(gens).order()


def done(unit, partial=False):
    print("ok", unit, "(instances)" if partial else "")


# Affine maps u -> m u + r of Q, as pairs (m, r) of Fractions; compose(f, g) is f after g.
def compose(f, g):
    return (f[0] * g[0], f[0] * g[1] + f[1])


def inverse(f):
    return (1 / f[0], -f[1] / f[0])


def power(f, k):
    out = (Fraction(1), Fraction(0))
    base = f if k >= 0 else inverse(f)
    for _ in range(abs(k)):
        out = compose(out, base)
    return out


ID = (Fraction(1), Fraction(0))
A = (Fraction(2), Fraction(0))   # u -> 2u
B = (Fraction(1), Fraction(1))   # u -> u + 1


# --- grp.free.pair-even-integers-and-dyadic-translations ------------------------------------
# a^-j b^m a^j is the translation by m / 2^j
for j in range(0, 6):
    for m in range(-5, 6):
        assert compose(power(A, -j), compose(power(B, m), power(A, j))) == (1, Fraction(m, 2 ** j))
# every product of a, b and their inverses has the form u -> 2^k u + r with r of denominator a power of 2
for _ in range(300):
    f = ID
    for _ in range(random.randint(0, 12)):
        f = compose(f, random.choice([A, B, inverse(A), inverse(B)]))
    k = f[0]
    assert k > 0 and (k.numerator == 1 or k.denominator == 1)
    d = f[1].denominator
    assert d & (d - 1) == 0
# the square of the translation by 2^-(k+1) is the translation by 2^-k
for k in range(6):
    t = (Fraction(1), Fraction(1, 2 ** (k + 1)))
    assert compose(t, t) == (1, Fraction(1, 2 ** k))
done("grp.free.pair-even-integers-and-dyadic-translations", partial=True)

# --- grp.free.fg-subgroup-not-fg.proof-finitary-permutations-of-the-integers ---------------
# On a window of the integers: t^u sigma t^-u = (u u+1), where t is n -> n+1 and sigma = (0 1).
def shift_pow(u):
    return lambda n: n + u


def sigma(n):
    return {0: 1, 1: 0}.get(n, n)


for u in range(-6, 7):
    for n in range(-20, 21):
        image = shift_pow(u)(sigma(shift_pow(-u)(n)))
        expected = {u: u + 1, u + 1: u}.get(n, n)
        assert image == expected
done("grp.free.fg-subgroup-not-fg.proof-finitary-permutations-of-the-integers", partial=True)

# --- grp.free.eg-conjugates-of-x-by-positive-powers-of-y -----------------------------------
# x -> beta (u -> u + 1), y -> eta (u -> u / 2): y^k x y^-k goes to the translation by 2^-k.
ETA = (Fraction(1, 2), Fraction(0))
for k in range(1, 10):
    assert compose(power(ETA, k), compose(B, power(ETA, -k))) == (1, Fraction(1, 2 ** k))
# the translations by 2^-k, k >= 1, generate the dyadic translations: 1 = 2 * (1/2), m/2^j = m * 2^-j
assert 2 * Fraction(1, 2) == 1
done("grp.free.eg-conjugates-of-x-by-positive-powers-of-y", partial=True)


# Free group words: lists of (letter, exponent +-1); reduction by a stack.
def reduce_word(w):
    out = []
    for letter in w:
        if out and out[-1][0] == letter[0] and out[-1][1] == -letter[1]:
            out.pop()
        else:
            out.append(letter)
    return out


def is_reduced(w):
    return all(not (w[i][0] == w[i + 1][0] and w[i][1] == -w[i + 1][1]) for i in range(len(w) - 1))


def syl(letter, k):
    return [(letter, 1 if k > 0 else -1)] * abs(k)


def g_power(k, a):
    """The word y^k x^a y^-k."""
    return syl("y", k) + syl("x", a) + syl("y", -k)


def leading_y(w):
    n = 0
    while n < len(w) and w[n] == ("y", 1):
        n += 1
    return n


# --- x.grp.free.finitely-generated-groups.12 -------------------------------------------------
# The flawed step: with consecutive equal indices the multiplied-out word need not be reduced.
naive = g_power(1, 1) + g_power(1, -1) + g_power(2, 1)
assert not is_reduced(naive)
assert reduce_word(naive) == g_power(2, 1) and leading_y(reduce_word(naive)) == 2
# The repair: with consecutive indices distinct and non-zero exponents, the word
# y^k1 x^a1 y^(k2-k1) x^a2 ... x^at y^-kt is reduced, is the reduced form, and begins with exactly k1 letters y.
for _ in range(2000):
    t = random.randint(1, 6)
    ks = [random.randint(1, 5)]
    while len(ks) < t:
        k = random.randint(1, 5)
        if k != ks[-1]:
            ks.append(k)
    exps = [random.choice([-3, -2, -1, 1, 2, 3]) for _ in range(t)]
    product_word = sum((g_power(k, a) for k, a in zip(ks, exps)), [])
    explicit = syl("y", ks[0])
    for i in range(t):
        explicit += syl("x", exps[i])
        explicit += syl("y", (ks[i + 1] - ks[i]) if i + 1 < t else -ks[i])
    assert is_reduced(explicit)
    assert reduce_word(product_word) == explicit
    assert leading_y(explicit) == ks[0]
# g_m = y^m x y^-m is reduced and begins with exactly m letters y
for m in range(1, 8):
    assert is_reduced(g_power(m, 1)) and leading_y(g_power(m, 1)) == m
done("x.grp.free.finitely-generated-groups.12")

# --- grp.free.eg-schreier-generators --------------------------------------------------------
# A_3 in S_3, S = {(1 2), (1 2 3)}, right transversal T = {e, (1 2)}.
e3 = perm([], 3)
s12, c123 = perm([[1, 2]], 3), perm([[1, 2, 3]], 3)
S3 = elements([s12, c123])
assert len(S3) == 6
A3 = [g for g in S3 if g.is_even]
T = [e3, s12]


def rep_right(g, T, H):
    """The element of T in the right coset H g."""
    hits = [t for t in T if after(g, t ** -1) in H]
    assert len(hits) == 1
    return hits[0]


gamma = {}
for t in T:
    for s in (s12, c123):
        gamma[(t, s)] = after(t, s, rep_right(after(t, s), T, A3) ** -1)
        assert gamma[(t, s)] in A3
assert gamma[(e3, s12)] == e3 and gamma[(s12, s12)] == e3
assert gamma[(e3, c123)] == c123
assert after(s12, c123) == perm([[2, 3]], 3)
assert gamma[(s12, c123)] == perm([[1, 3, 2]], 3)
assert order_of([gamma[k] for k in gamma]) == 3
# Proof B's version: left transversal L = T^-1 = T, letters W = S u S^-1 (three letters, as (1 2) is an involution).
W = [s12, c123, c123 ** -1]
L = [t ** -1 for t in T]


def rep_left(g, L, H):
    hits = [l for l in L if after(l ** -1, g) in H]
    assert len(hits) == 1
    return hits[0]


delta = {(w, l): after(rep_left(after(w, l), L, A3) ** -1, w, l) for w in W for l in L}
assert all(d in A3 for d in delta.values())
assert order_of(list(delta.values())) == 3
assert len(delta) == 6 and len(delta) <= 2 * 2 * 2
# delta(w, t^-1) = gamma(t, w^-1)^-1, with gamma defined for all letters
for w in W:
    for t in T:
        v = w ** -1
        g = after(t, v, rep_right(after(t, v), T, A3) ** -1)
        assert delta[(w, t ** -1)] == g ** -1
# the pairing: gamma(t, s^-1) = gamma(u, s)^-1 with u the representative of H t s^-1
for t in T:
    for s in (s12, c123):
        u = rep_right(after(t, s ** -1), T, A3)
        lhs = after(t, s ** -1, rep_right(after(t, s ** -1), T, A3) ** -1)
        rhs = after(u, s, rep_right(after(u, s), T, A3) ** -1) ** -1
        assert lhs == rhs
# The infinite dihedral group as pairs (eps, m): n -> eps n + m on Z; s = (-1, 0), t = (-1, 1).
def dcomp(f, g):
    return (f[0] * g[0], f[0] * g[1] + f[1])


def dinv(f):
    return (f[0], -f[0] * f[1])


de, ds, dt = (1, 0), (-1, 0), (-1, 1)
assert dcomp(dt, ds) == (1, 1) and dcomp(ds, dt) == (1, -1)
# representative of the right coset H g, H = translations: e if eps = 1, s if eps = -1
drep = lambda g: de if g[0] == 1 else ds
dg = {(t, s): dcomp(dcomp(t, s), dinv(drep(dcomp(t, s)))) for t in (de, ds) for s in (ds, dt)}
assert dg[(de, ds)] == de and dg[(ds, ds)] == de
assert dg[(de, dt)] == (1, 1) and dg[(ds, dt)] == (1, -1)
assert dcomp(dt, dinv(ds)) == (1, 1)
done("grp.free.eg-schreier-generators")

# --- x.grp.free.finitely-generated-groups.06 ------------------------------------------------
c4 = perm([[1, 2, 3, 4]], 4)
tau = perm([[1, 2]], 4)
S4 = elements([c4, tau])
assert len(S4) == 24
H4 = [g for g in S4 if g(3) == 3]  # the stabiliser of the point 4
T4 = [c4 ** j for j in range(4)]
assert sorted((c4 ** -j)(3) + 1 for j in range(4)) == [1, 2, 3, 4]
assert [(c4 ** -j)(3) + 1 for j in range(4)] == [4, 3, 2, 1]
gens6 = {}
for j, t in enumerate(T4):
    for name, s in (("c", c4), ("tau", tau)):
        gens6[(j, name)] = after(t, s, rep_right(after(t, s), T4, H4) ** -1)
        assert gens6[(j, name)] in H4
for j in range(4):
    assert gens6[(j, "c")] == perm([], 4)
assert gens6[(0, "tau")] == perm([[1, 2]], 4)
assert gens6[(1, "tau")] == perm([[2, 3]], 4)
assert gens6[(2, "tau")] == perm([[1, 3, 2]], 4)
assert gens6[(3, "tau")] == perm([[1, 2, 3]], 4)
assert rep_right(after(T4[2], tau), T4, H4) == T4[3] and rep_right(after(T4[3], tau), T4, H4) == T4[2]
assert order_of([gens6[(j, "tau")] for j in range(4)]) == 6
assert len(H4) == 6
done("x.grp.free.finitely-generated-groups.06")

# --- grp.free.false-generator-number-monotone -----------------------------------------------
S6 = PermutationGroup([perm([[1, 2]], 6), perm([[1, 2, 3, 4, 5, 6]], 6)])
assert S6.order() == 720
H6 = elements([perm([[1, 2]], 6), perm([[3, 4]], 6), perm([[5, 6]], 6)])
assert len(H6) == 8 and all(g ** 2 == perm([], 6) for g in H6)
assert PermutationGroup(H6).is_abelian
assert max(order_of([u, v]) for u, v in combinations(H6, 2)) == 4
assert not S6.is_cyclic and 720 // 8 == 90
# where the argument fails: S meets H only in (1 2), which generates a subgroup of order 2
S6gens = [perm([[1, 2]], 6), perm([[1, 2, 3, 4, 5, 6]], 6)]
assert [g for g in S6gens if g in H6] == [perm([[1, 2]], 6)]
assert all({g(0), g(1)} == {0, 1} for g in H6) and S6gens[1](1) == 2  # 0-based: H keeps {1, 2}; the 6-cycle sends 2 to 3
assert order_of([perm([[1, 2]], 6)]) == 2
done("grp.free.false-generator-number-monotone")

# --- x.grp.free.finitely-generated-groups.11 ------------------------------------------------
a = perm([[1, 2, 3, 4], [5, 6, 7, 8]], 8)
c = perm([[1, 5], [3, 7]], 8)
b = after(c, a, c ** -1, a ** -1)
e8 = perm([], 8)
assert b == perm([[1, 5], [2, 6], [3, 7], [4, 8]], 8)
assert after(a, a) == perm([[1, 3], [2, 4], [5, 7], [6, 8]], 8)
assert a.order() == 4 and c.order() == 2 and b.order() == 2
V = elements([after(a, a), b, c])
assert len(V) == 8 and all(g ** 2 == e8 for g in V) and PermutationGroup(V).is_abelian
assert max(order_of([u, v]) for u, v in combinations(V, 2)) == 4
assert after(a, c, a ** -1) == perm([[2, 6], [4, 8]], 8) == after(b, c)
assert after(b, c) == perm([[2, 6], [4, 8]], 8) and after(c, b) == after(b, c)
assert after(after(a, a), c, after(a, a) ** -1) == c
bc_group = [perm([], 8), b, c, after(b, c)]
assert after(a, a) not in bc_group and [g(0) + 1 for g in bc_group] == [1, 5, 5, 1] and after(a, a)(0) + 1 == 3
assert after(a, b, a ** -1) == b and after(a, after(a, a), a ** -1) == after(a, a)
assert a not in V
G16 = elements([a, c])
assert len(G16) == 16
assert set(G16) == set(V) | {after(a, v) for v in V}
assert not PermutationGroup(G16).is_cyclic
done("x.grp.free.finitely-generated-groups.11")

# --- x.grp.free.finitely-generated-groups.14 and the theorem on subgroups of index n ---------
S3_all = S3
transitive = [(x, y) for x in S3_all for y in S3_all if len(PermutationGroup([x, y]).orbit(0)) == 3]
assert len(transitive) == 26
assert len([1 for x, y in transitive if order_of([x, y]) == 6]) == 18
assert len([1 for x, y in transitive if order_of([x, y]) == 3]) == 8
assert len(S3_all) ** 2 // 2 == 18 == 3 * 6 ** (2 - 1)
assert 26 // 2 == 13 and 26 % 2 == 0
# the transitive pairs of commuting permutations: the 8 pairs in A_3 other than (e, e)
commuting = [(x, y) for x, y in transitive if after(x, y) == after(y, x)]
assert len(commuting) == 8 and all(x.is_even and y.is_even for x, y in commuting)
done("x.grp.free.finitely-generated-groups.14")


# instances of: number of subgroups of index n = (homs with transitive image) / (n-1)!
def subgroups_of_index(group_elts, n):
    G = PermutationGroup(group_elts)
    found = set()
    for r in range(1, 4):
        for gs in combinations(group_elts, r):
            Hh = PermutationGroup(list(gs))
            if Hh.order() * n == G.order():
                found.add(frozenset(tuple(h.array_form) for h in Hh.generate()))
    return found


from math import factorial

for gens, n in [([s12, c123], 2), ([s12, c123], 3), ([perm([[1, 2]], 4), perm([[3, 4]], 4)], 2)]:
    elts = elements(gens)
    count_subgroups = len(subgroups_of_index(elts, n))
    images = list(elements([perm([[1, 2]], n)] + ([perm([[1, 2, 3]], n)] if n == 3 else [])))
    # homomorphisms determined by images of the two generators; test which pairs extend
    homs = 0
    for ix, iy in product(images, repeat=2):
        # build the map by BFS over words and check it is well defined
        table = {tuple(perm([], len(gens[0].array_form)).array_form): perm([], n)}
        frontier = [perm([], len(gens[0].array_form))]
        ok = True
        while frontier and ok:
            g = frontier.pop()
            for gen, im in ((gens[0], ix), (gens[1], iy)):
                h = after(g, gen)
                v = after(table[tuple(g.array_form)], im)
                key = tuple(h.array_form)
                if key in table:
                    ok = ok and table[key] == v
                else:
                    table[key] = v
                    frontier.append(h)
        if ok and len(PermutationGroup([ix, iy]).orbit(0)) == n:
            homs += 1
    assert homs == count_subgroups * factorial(n - 1)
done("grp.free.finitely-many-subgroups-of-index-n", partial=True)

# --- x.grp.free.finitely-generated-groups.09 ------------------------------------------------
# subgroups of index 2 in (Z/2)^2 and of index 3 in (Z/3)^2 (subgroups of index p of (Z/p)^2 are the lines)
def lines(p):
    vecs = [(i, j) for i in range(p) for j in range(p) if (i, j) != (0, 0)]
    return {frozenset(((k * v[0]) % p, (k * v[1]) % p) for k in range(p)) for v in vecs}


assert len(lines(2)) == 3 and len(lines(3)) == 4
# the infinite dihedral group: phi1 = sign, phi2 = m mod 2 are homomorphisms; (phi1, phi2) is onto C_2^2
for _ in range(500):
    f = (random.choice([1, -1]), random.randint(-9, 9))
    g = (random.choice([1, -1]), random.randint(-9, 9))
    fg = dcomp(f, g)
    assert fg[0] == f[0] * g[0]
    assert fg[1] % 2 == (f[1] + g[1]) % 2
sig = lambda f: 0 if f[0] == 1 else 1
par = lambda f: f[1] % 2
assert (sig(ds), par(ds)) == (1, 0) and (sig(dt), par(dt)) == (1, 1)
# the three kernels, on a window: translations; maps with m even; translations by even and reflections with m odd
window = [(eps, m) for eps in (1, -1) for m in range(-6, 7)]
kers = [lambda f: sig(f) == 0, lambda f: par(f) == 0, lambda f: (sig(f) + par(f)) % 2 == 0]
for ker in kers:
    for f in window:
        for g in window:
            if ker(f) and ker(g):
                assert ker(dcomp(f, g)) and ker(dinv(f))
assert {f for f in window if kers[2](f)} == {f for f in window if (f[0] == 1 and f[1] % 2 == 0) or (f[0] == -1 and f[1] % 2 == 1)}
done("x.grp.free.finitely-generated-groups.09", partial=True)

# --- x.grp.free.finitely-generated-groups.02 ------------------------------------------------
assert 6 + 10 - 15 == 1
assert gcd(6, 10) == 2 and gcd(6, 15) == 3 and gcd(10, 15) == 5
for x_ in (6, 10, 15):
    assert x_ != 1 and x_ != -1
# in C_6 = Z/6: {2, 3} generates, neither 2 nor 3 alone does
span = lambda gs: {sum(k * g for k, g in zip(ks, gs)) % 6 for ks in product(range(6), repeat=len(gs))}
assert span([2, 3]) == set(range(6)) and span([2]) == {0, 2, 4} and span([3]) == {0, 3}
done("x.grp.free.finitely-generated-groups.02")

# --- grp.free.eg-cayley-graphs --------------------------------------------------------------
def distances(elts, gens, mul, e):
    """Distance from e in the Cayley graph, edges g -> g s used in both directions."""
    dist = {e: 0}
    frontier = [e]
    while frontier:
        nxt = []
        for g in frontier:
            for s in gens:
                for h in (mul(g, s[0]), mul(g, s[1])):
                    if h not in dist:
                        dist[h] = dist[g] + 1
                        nxt.append(h)
        frontier = nxt
    return dist


add6 = lambda g, h: (g + h) % 6
d1 = distances(range(6), [(1, 5)], add6, 0)
assert d1 == {0: 0, 1: 1, 5: 1, 2: 2, 4: 2, 3: 3}
d23 = distances(range(6), [(2, 4), (3, 3)], add6, 0)
assert d23 == {0: 0, 2: 1, 4: 1, 3: 1, 5: 2, 1: 2}
# compared with {1}: largest distance 3 -> 2, sum of distances 9 -> 7, but the distances to 1 and 5 grow 1 -> 2
assert max(d1.values()) == 3 and max(d23.values()) == 2
assert sum(d1.values()) == 9 and sum(d23.values()) == 7
assert d1[1] == d1[5] == 1 and d23[1] == d23[5] == 2
assert not {1} <= {2, 3}
# C_6 with {2, 3}: the +2 edges form two triangles, the +3 edges join i to i + 3 in both directions
assert {frozenset({i, (i + 2) % 6}) for i in range(6)} == {frozenset(p) for p in [(0, 2), (2, 4), (4, 0), (1, 3), (3, 5), (5, 1)]}
pm = lambda g, h: after(g, h)
x12, x23 = perm([[1, 2]], 3), perm([[2, 3]], 3)
dS = distances(S3, [(x12, x12), (x23, x23)], pm, e3)
assert max(dS.values()) == 3 and [g for g in dS if dS[g] == 3] == [perm([[1, 3]], 3)]
assert sorted(dS.values()) == [0, 1, 1, 2, 2, 3]
assert sorted(g.array_form for g in dS if dS[g] == 2) == sorted([after(x12, x23).array_form, after(x23, x12).array_form])
assert after(x12, x23, x12) == perm([[1, 3]], 3)
dS2 = distances(S3, [(x12, x12), (c123, c123 ** -1)], pm, e3)
assert sorted(dS2.values()) == [0, 1, 1, 1, 2, 2]
assert {g for g in dS2 if dS2[g] == 1} == {x12, c123, c123 ** -1}
assert {g for g in dS2 if dS2[g] == 2} == {x23, perm([[1, 3]], 3)}
# the (1 2 3)-arrows form two triangles, through the even and through the odd permutations
for g in S3:
    tri = {g, after(g, c123), after(g, c123, c123)}
    assert len(tri) == 3 and len({h.is_even for h in tri}) == 1 and after(g, c123, c123, c123) == g
# same undirected shape as C_6 with {2, 3}: an isomorphism of the undirected graphs, triangles to triangles
def undirected(elts, gens, mul):
    return {frozenset({g, mul(g, s)}) for g in elts for s in gens if mul(g, s) != g}
E6 = undirected(range(6), [2, 3], add6)
ES = undirected(S3, [x12, c123], pm)
from itertools import permutations as _perms
S3list = list(S3)
assert any({frozenset({S3list[f[i]] for i in e}) for e in E6} == ES for f in _perms(range(6)))
assert len(E6) == len(ES) == 9
# S_3 with {(1 2), (2 3)}: six edges, every vertex with two neighbours, connected: a hexagon
EH = undirected(S3, [x12, x23], pm)
assert len(EH) == 6 and all(sum(1 for e_ in EH if g in e_) == 2 for g in S3) and len(dS) == 6
# C_6 with {1}: the hexagon of arrows i -> i + 1
assert len(undirected(range(6), [1], add6)) == 6
# with labels the groups differ: the two kinds of arrow commute in C_6 and not in S_3
assert (2 + 3) % 6 == (3 + 2) % 6 and after(x12, c123) != after(c123, x12)
done("grp.free.eg-cayley-graphs")

# --- x.grp.free.finitely-generated-groups.10 ------------------------------------------------
cc = c123
assert after(cc ** -1, x12, cc) == perm([[1, 3]], 3)
nbrs = {after(cc, x12), after(cc, x23)}
assert after(x12, cc) not in nbrs
# left multiplication preserves labelled edges
for g in S3:
    for v in S3:
        for s in (x12, x23):
            assert after(after(g, v), s) == after(g, after(v, s))
done("x.grp.free.finitely-generated-groups.10")

# --- x.grp.free.finitely-generated-groups.15 ------------------------------------------------
def ball_sizes(gens, mul, e, radius):
    dist = {e: 0}
    frontier = [e]
    sizes = [1]
    for r in range(1, radius + 1):
        nxt = []
        for g in frontier:
            for s in gens:
                h = mul(g, s)
                if h not in dist:
                    dist[h] = r
                    nxt.append(h)
        frontier = nxt
        sizes.append(len(dist))
    return sizes, dist


R = 9
z1, _ = ball_sizes([1, -1], lambda g, s: g + s, 0, R)
assert z1 == [2 * n + 1 for n in range(R + 1)]
z2, _ = ball_sizes([(1, 0), (-1, 0), (0, 1), (0, -1)], lambda g, s: (g[0] + s[0], g[1] + s[1]), (0, 0), R)
assert z2 == [2 * n * n + 2 * n + 1 for n in range(R + 1)]
dinf, dd = ball_sizes([ds, dt], dcomp, de, R)
assert dinf == [2 * n + 1 for n in range(R + 1)]
for j in range(-4, 5):
    assert dd[(1, j)] == 2 * abs(j)
for cval in range(-4, 5):
    assert dd[(-1, cval)] == (2 * cval - 1 if cval >= 1 else 1 - 2 * cval)
bs, _ = ball_sizes([A, B, inverse(A), inverse(B)], compose, ID, 11)
assert bs[:5] == [1, 5, 17, 43, 93] and z2[:5] == [1, 5, 13, 25, 41] and dinf[:5] == [1, 3, 5, 7, 9]
for m in range(0, 5):
    assert bs[2 * m + 1] >= 2 ** (m + 1)
for n in range(1, 12):
    assert bs[n] <= 2 * 3 ** n - 1
# the words b^e0 a b^e1 a ... a b^em send 0 to sum e_i 2^i
for m in range(0, 6):
    values = set()
    for es in product((0, 1), repeat=m + 1):
        f = power(B, es[m])
        for i in range(m - 1, -1, -1):
            f = compose(power(B, es[i]), compose(A, f))
        assert f[1] == sum(es[i] * 2 ** i for i in range(m + 1)) and f[0] == 2 ** m
        values.add(f)
    assert len(values) == 2 ** (m + 1)
done("x.grp.free.finitely-generated-groups.15", partial=True)

# --- grp.free.eg-finitely-generated-groups --------------------------------------------------
# SL_2(Z) = <A, B> by Euclid's algorithm: reduce random matrices of determinant 1.
def mat_mul(X, Y):
    return ((X[0][0] * Y[0][0] + X[0][1] * Y[1][0], X[0][0] * Y[0][1] + X[0][1] * Y[1][1]),
            (X[1][0] * Y[0][0] + X[1][1] * Y[1][0], X[1][0] * Y[0][1] + X[1][1] * Y[1][1]))


MA = ((0, -1), (1, 0))
MB = ((1, 1), (0, 1))
I2 = ((1, 0), (0, 1))
assert mat_mul(MA, MA) == ((-1, 0), (0, -1))


def mpow(X, k):
    out = I2
    Xi = ((X[1][1], -X[0][1]), (-X[1][0], X[0][0]))
    for _ in range(abs(k)):
        out = mat_mul(out, X if k >= 0 else Xi)
    return out


for _ in range(300):
    M = I2
    for _ in range(random.randint(0, 15)):
        M = mat_mul(M, random.choice([MA, MB, mpow(MA, -1), mpow(MB, -1)]))
    steps = 0
    N = M
    while N[1][0] != 0:
        q = -(N[0][0] // N[1][0])  # a + q c lies in [0, |c|) when c > 0, in (c, 0] when c < 0
        N1 = mat_mul(mpow(MB, q), N)
        assert abs(N1[0][0]) < abs(N1[1][0])
        N = mat_mul(MA, N1)
        steps += 1
    assert N[0][0] * N[1][1] == 1 and N[0][0] in (1, -1)
    if N[0][0] == 1:
        assert N == mpow(MB, N[0][1])
    else:
        assert N == mat_mul(mat_mul(MA, MA), mpow(MB, -N[0][1]))
done("grp.free.eg-finitely-generated-groups", partial=True)

# --- x.grp.free.finitely-generated-groups.01 ------------------------------------------------
for n in range(3, 9):
    r_, s_ = Permutation(list(range(1, n)) + [0]), Permutation([0] + list(range(n - 1, 0, -1)))
    Dn = PermutationGroup([r_, s_])
    assert Dn.order() == 2 * n and not Dn.is_abelian
for n in range(3, 7):
    Sn = PermutationGroup([perm([[1, 2]], n), perm([list(range(1, n + 1))], n)])
    assert Sn.order() == factorial(n) and not Sn.is_abelian
A4 = PermutationGroup([perm([[1, 2, 3]], 4), perm([[1, 2], [3, 4]], 4)])
assert A4.order() == 12 and max(g.order() for g in A4.generate()) == 3
for m in range(2, 9):
    for n in range(2, 9):
        # Z/m x Z/n is cyclic iff some element has order mn; the order of (i, j) is the lcm of the orders
        orders = [(m // gcd(i, m)) * (n // gcd(j, n)) // gcd(m // gcd(i, m), n // gcd(j, n))
                  for i in range(m) for j in range(n)]
        cyc = max(orders) == m * n
        assert cyc == (gcd(m, n) == 1)
for n in range(1, 5):
    vecs = list(product((0, 1), repeat=n))
    for k in range(0, n):
        for gs in combinations(vecs, k):
            spanned = {tuple(sum(c_ * v[i] for c_, v in zip(cs, gs)) % 2 for i in range(n))
                       for cs in product((0, 1), repeat=k)}
            assert len(spanned) <= 2 ** k < 2 ** n
done("x.grp.free.finitely-generated-groups.01", partial=True)
