"""Checks of the concrete claims in 11-divisible.md.

Run from the cluster directory: python3 checks/divisible.py
Plain Python; no sympy needed.

Elements of Q/Z are Fractions reduced into [0, 1). The Prufer group Z(p^infinity) is the set of classes
with p-power denominator; its layer L_n is the set of classes a/p^n. Statements about the whole (infinite)
group are checked inside a layer large enough to contain every solution, and the comment says why it is.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd


def done(unit, note=""):
    print("ok", unit + (f" ({note})" if note else ""))


def cls(x):
    """The class of the rational x in Q/Z, as a Fraction in [0, 1)."""
    x = F(x)
    return x - (x.numerator // x.denominator)


def layer(p, n):
    return [F(a, p ** n) for a in range(p ** n)]


def order(x):
    return cls(x).denominator


def solutions(n, x, pool):
    return sorted(y for y in pool if cls(n * y) == cls(x))


def vp(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


# ---------------------------------------------------------------------------
# grp.abelian.pair-dividing-in-q-and-among-two-power-roots
# i = e^{2 pi i / 4} is the class 1/4. A solution y of n y = 1/4 with n <= 6 is killed by 4n <= 24, so in
# the 2-power part it lies in L_5 (denominator 32); search L_7 to be safe.
P2 = layer(2, 7)
assert solutions(2, F(1, 4), P2) == [F(1, 8), F(5, 8)]
assert solutions(3, F(1, 4), P2) == [F(3, 4)]
assert solutions(6, F(1, 4), P2) == [F(3, 8), F(7, 8)]
all_cube_roots = solutions(3, F(1, 4), [F(a, 12) for a in range(12)])
assert all_cube_roots == [F(1, 12), F(5, 12), F(9, 12)]
assert [order(y) for y in all_cube_roots] == [12, 12, 4]
assert solutions(2, F(3, 4), P2) == [F(3, 8), F(7, 8)]            # the square roots of -i
assert solutions(2, F(1, 8), layer(2, 3)) == []                    # no square root inside mu_8
assert [len(solutions(n, 0, P2)) for n in (2, 3, 6)] == [2, 1, 2]  # kernels of y -> y^n
assert F(1, 4) / 6 == F(1, 24)                                     # Case 1
done("grp.abelian.pair-dividing-in-q-and-among-two-power-roots")

# grp.abelian.subgroups-of-prufer, instances (the unit is not marked script)
for p in (2, 3, 5):
    for n in range(1, 31):
        v = vp(n, p)
        pool = layer(p, v + 3)           # x in L_2, n y = x  =>  y killed by n p^2  =>  y in L_{v+2}
        for x in layer(p, 2):
            assert len(solutions(n, x, pool)) == p ** v
    for n in range(0, 4):                # P[p^n] = L_n, cyclic of order p^n
        killed = [y for y in layer(p, 5) if cls(p ** n * y) == 0]
        assert sorted(killed) == sorted(layer(p, n)) and order(F(1, p ** n)) == p ** n
done("grp.abelian.subgroups-of-prufer", "instances: p = 2, 3, 5; n <= 30; not a script mark")

# grp.abelian.eg-q-mod-z-into-prufer-groups
assert 3 * 15 + 2 * 20 - 7 * 12 == 1
x = F(7, 60)
assert order(x) == 60
assert (cls(45 * x), cls(40 * x), cls(-84 * x)) == (F(1, 4), F(2, 3), F(1, 5))
assert F(1, 4) + F(2, 3) + F(1, 5) == F(67, 60) == 1 + F(7, 60)
done("grp.abelian.eg-q-mod-z-into-prufer-groups")

# grp.abelian.eg-embedding-cyclic-groups
pool = sorted({cls(F(a, b)) for b in range(1, 61) for a in range(b)})
killed12 = [y for y in pool if cls(12 * y) == 0]
assert killed12 == [F(a, 12) for a in range(12)] and order(F(1, 12)) == 12
sums = {}
for u in layer(2, 2):
    for v in [F(a, 3) for a in range(3)]:
        sums.setdefault(cls(u + v), []).append((u, v))
assert sorted(sums) == killed12 and all(len(w) == 1 for w in sums.values())
assert [y for y in pool if order(y) == 2] == [F(1, 2)]
done("grp.abelian.eg-embedding-cyclic-groups")

# grp.abelian.false-division-is-unique
assert solutions(2, F(1, 2), P2) == [F(1, 4), F(3, 4)]
assert solutions(2, 0, P2) == [0, F(1, 2)]
done("grp.abelian.false-division-is-unique")

# grp.abelian.false-extension-without-divisible-target
assert not [d for d in range(-1000, 1001) if 2 * d == 1]
homs_4_to_2 = [c for c in range(2) if (4 * c) % 2 == 0]           # g(1) = c
assert len(homs_4_to_2) == 2 and all((2 * c) % 2 == 0 for c in homs_4_to_2)   # each sends 2 to 0, not to 1
done("grp.abelian.false-extension-without-divisible-target")

# grp.abelian.false-extension-from-subgroup-of-nonabelian-group
# Permutations of {0, 1, 2} as tuples; composition right to left: (s * u)(i) = s(u(i)).
from itertools import permutations
S3 = list(permutations(range(3)))
mul = lambda s, u: tuple(s[u[i]] for i in range(3))
inv = lambda s: tuple(s.index(i) for i in range(3))
c, t = (1, 2, 0), (1, 0, 2)                                        # c = (1 2 3), t = (1 2), on 0, 1, 2
assert mul(mul(t, c), inv(t)) == inv(c) == (2, 0, 1)
assert mul(mul(mul(t, c), inv(t)), inv(c)) == c                    # c is the commutator t c t^-1 c^-1
homs = []                                                          # all homomorphisms S_3 -> Z/6
for gc in range(6):
    for gt in range(6):
        g, frontier = {(0, 1, 2): 0, c: gc, t: gt}, [c, t]
        ok = True
        while frontier and ok:
            s = frontier.pop()
            for u, gu in ((c, gc), (t, gt)):
                w, gw = mul(s, u), (g[s] + gu) % 6
                if w in g:
                    ok = ok and g[w] == gw
                else:
                    g[w] = gw
                    frontier.append(w)
        if ok and all(g[mul(s, u)] == (g[s] + g[u]) % 6 for s in S3 for u in S3):
            homs.append(g)
assert len(homs) == 2 and all(g[c] == 0 for g in homs)             # the image of c would have to be 2 or 4
done("grp.abelian.false-extension-from-subgroup-of-nonabelian-group")

# grp.abelian.false-every-subgroup-is-a-summand
subgroups_z4 = {frozenset((k * g) % 4 for k in range(4)) for g in range(4)}
assert subgroups_z4 == {frozenset({0}), frozenset({0, 2}), frozenset({0, 1, 2, 3})}
assert all(2 in s for s in subgroups_z4 if s != frozenset({0}))
done("grp.abelian.false-every-subgroup-is-a-summand")

# grp.abelian.false-complement-of-divisible-part-unique
for q in (F(0), F(1, 3), F(-7, 2), F(22, 7)):
    for n in range(-5, 6):
        assert (q - n) + n == q                                    # (q, n) = (q - n, 0) + (n, n)
assert [n for n in range(-50, 51) if n == 0] == [0]                # (n, n) in Q + 0 only for n = 0
G = [(a, b) for a in layer(2, 3) for b in range(2)]                # L_3 + Z/2 inside Z(2^inf) + Z/2
add = lambda u, v: (cls(u[0] + v[0]), (u[1] + v[1]) % 2)
for gen in [(F(0), 1), (F(1, 2), 1)]:
    C = {(F(0), 0), gen}
    assert add(gen, gen) == (F(0), 0)
    assert [c for c in C if c[1] == 0] == [(F(0), 0)]              # C meets D = L_3 + 0 in 0
    assert {add((d, 0), c) for d in layer(2, 3) for c in C} == set(G)
done("grp.abelian.false-complement-of-divisible-part-unique")

# ---------------------------------------------------------------------------
# Exercises

# 01: 6 y = 1/9 in Z(3^inf); y is killed by 54, so y lies in L_3. Search L_5.
assert solutions(6, F(1, 9), layer(3, 5)) == [F(5, 27), F(14, 27), F(23, 27)]
done("x.grp.abelian.divisible.01")

# 02
x = F(17, 90)
assert 45 - 8 * 10 + 2 * 18 == 1
assert (cls(45 * x), cls(-80 * x), cls(36 * x)) == (F(1, 2), F(8, 9), F(4, 5))
assert F(1, 2) + F(8, 9) + F(4, 5) == 2 + x
done("x.grp.abelian.divisible.02")

# 05 (b): pairs in L_4 x L_4 whose double lies in N = <(1/2, 1/2)>; classes modulo N
N = [(F(0), F(0)), (F(1, 2), F(1, 2))]
pairs = [(a, b) for a in layer(2, 4) for b in layer(2, 4) if (cls(2 * a), cls(2 * b)) in N]
assert len(pairs) == 8
classes = {frozenset((cls(a + n[0]), cls(b + n[1])) for n in N) for a, b in pairs}
assert len(classes) == 4
# 05 (c): elements of Q/Z[1/3] killed by p. A rational a/(m 3^k) with gcd(m, 3) = 1 is determined modulo
# Z[1/3] by m and by a * (3^k)^{-1} modulo m.
def mod_z13(x):
    x = F(x)
    m, k = x.denominator, 0
    while m % 3 == 0:
        m //= 3
        k += 1
    return (m, (x.numerator * pow(3 ** k, -1, m)) % m) if m > 1 else (1, 0)
for p in (2, 3, 5, 7):
    killed = {mod_z13(F(a, p * 27)) for a in range(p * 27)}        # all x with p x in (1/27) Z
    assert len(killed) == (1 if p == 3 else p)
done("x.grp.abelian.divisible.05", "parts (b) and (c); not a script mark")

# 06 (a), (b)
assert all(6 ** n % 5 != 0 for n in range(0, 40))                  # 1/5 is not a / 6^n
triples = [t for t in product(layer(2, 3), repeat=3)]
assert sum(1 for t in triples if any(t) and all(cls(2 * c) == 0 for c in t)) == 7
done("x.grp.abelian.divisible.06", "parts (a) and (b); not a script mark")

# 13: G = Z/8, H = {0, 2, 4, 6}. A homomorphism H -> Q/Z is given by d = f(2) with 4 d = 0; an extension
# by e = g(1) with 8 e = 0 and 2 e = d.
pool = [F(a, 64) for a in range(64)]
homs_H = [d for d in pool if cls(4 * d) == 0]
assert len(homs_H) == 4
for d in homs_H:
    assert len([e for e in pool if cls(8 * e) == 0 and cls(2 * e) == d]) == 2
assert len([e for e in pool if cls(8 * e) == 0]) == 8              # |Hom(Z/8, Q/Z)| = 8 = |Z/8|
done("x.grp.abelian.divisible.13", "the instance Z/8")

# 14
pool = sorted({cls(F(a, b)) for b in (12, 24, 48, 64, 96) for a in range(b)})
assert len([d for d in pool if cls(12 * d) == 0]) == 12                                   # (a)
P2 = layer(2, 7)
assert len([d for d in P2 if cls(12 * d) == 0]) == 4                                      # (b)
# (c): a homomorphism Z(2^inf) -> Z/8 restricted to L_6 is a -> a c mod 8 on a/64; it must vanish on L_3,
# because every element of L_3 is 8 times an element of L_6. Then it vanishes on every layer.
assert all((8 * a * c) % 8 == 0 for a in range(8) for c in range(8))
assert len([(d1, d2) for d1 in P2 for d2 in P2 if cls(4 * d1) == 0 and cls(2 * d2) == 0]) == 8   # (d)
assert [e for e in P2 if cls(8 * e) == 0 and cls(2 * e) == F(1, 4)] == [F(1, 8), F(5, 8)]        # (e)
done("x.grp.abelian.divisible.14")

# 15 (b): complements of D = L_3 + 0 in L_3 + Z/4, among all subgroups generated by at most two elements
G = [(a, b) for a in layer(2, 3) for b in range(4)]
add = lambda u, v: (cls(u[0] + v[0]), (u[1] + v[1]) % 4)
def span(gens):
    S = {(F(0), 0)}
    frontier = list(S)
    while frontier:
        new = []
        for s in frontier:
            for g in gens:
                t = add(s, g)
                if t not in S:
                    S.add(t)
                    new.append(t)
        frontier = new
    return frozenset(S)
D = {(a, 0) for a in layer(2, 3)}
complements = set()
for g1 in G:
    for g2 in G:
        C = span([g1, g2])
        if C & D == {(F(0), 0)} and len(C) * len(D) == len(G):
            complements.add(C)
assert len(complements) == 4
assert complements == {span([(d, 1)]) for d in (F(0), F(1, 4), F(1, 2), F(3, 4))}
done("x.grp.abelian.divisible.15", "part (b)")

# 18: sequences with a_{n+1} = a_n mod p^n; kernels of multiplication on a layer; the sequence 2, 7, 57
for p in (2, 3, 5):
    seqs = [(a,) for a in range(p)]
    for n in range(1, 4):
        seqs = [s + (b,) for s in seqs for b in range(p ** (n + 1)) if b % p ** n == s[-1]]
        assert len(seqs) == p ** (n + 1)
    L = layer(p, 4)
    for a in range(p ** 4):
        kernel = [y for y in L if cls(a * y) == 0]
        k = min(vp(a, p), 4) if a else 4
        assert sorted(kernel) == sorted(layer(p, k))               # the kernel is a layer
        assert (len({cls(a * y) for y in L}) == len(L)) == (a % p != 0)
assert 7 % 5 == 2 and 57 % 25 == 7
assert (2 * 2 + 1) % 5 == 0 and (7 * 7 + 1) % 25 == 0 and (57 * 57 + 1) % 125 == 0 and 57 * 57 == 3249
done("x.grp.abelian.divisible.18")

# 19: the direct sum cut off at n <= 4. H = Z/p^2 x Z/p^3 x Z/p^4 x Z/p^5.
for p in (2, 3):
    mods = [p ** (n + 1) for n in range(1, 5)]
    def e(n, c=1):
        return tuple((c if i == n - 1 else 0) % mods[i] for i in range(4))
    def plus(u, v):
        return tuple((a + b) % m for a, b, m in zip(u, v, mods))
    def times(c, u):
        return tuple((c * a) % m for a, m in zip(u, mods))
    gens = [plus(e(n, p ** n), times(-1, e(1, p))) for n in (2, 3, 4)]
    assert all(times(p, g) == (0, 0, 0, 0) for g in gens)          # each generator of N has order p
    Nsub = set()
    for cs in product(range(p), repeat=3):
        s = (0, 0, 0, 0)
        for c, g in zip(cs, gens):
            s = plus(s, times(c, g))
        Nsub.add(s)
    assert len(Nsub) == p ** 3
    a = e(1, p)
    assert a not in Nsub and times(p, a) == (0, 0, 0, 0)           # (a)
    for n in (1, 2, 3, 4):                                         # (b): p^n e_n = a modulo N
        assert plus(e(n, p ** n), times(-1, a)) in Nsub
    NA = {plus(s, times(c, a)) for s in Nsub for c in range(p)}    # (c): N + <p e_1> = sum of <p^n e_n>
    assert NA == {tuple(c * p ** (i + 1) % mods[i] for i, c in enumerate(cs)) for cs in product(range(p), repeat=4)}
done("x.grp.abelian.divisible.19", "p = 2, 3; direct sum cut off at n <= 4")

print("all checks passed")
