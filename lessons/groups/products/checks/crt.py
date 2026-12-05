"""Checks of the concrete claims in 03-crt.md.

Run from the cluster directory: python3 checks/crt.py
Plain Python; sympy is used only for the totient, for factorint and for permutations of S_3.
Groups Z/n are written additively, as in the lesson.
"""
from functools import reduce
from itertools import product
from math import gcd, lcm, prod

from sympy import factorint, totient
from sympy.combinatorics import Permutation, PermutationGroup


def done(unit):
    print("ok", unit)


def crt_map(x, mods):
    return tuple(x % m for m in mods)


def order_in_cyclic_product(elt, mods):
    """Order of an element of Z/m_1 x ... x Z/m_k (additive)."""
    k = 1
    while any((k * a) % m for a, m in zip(elt, mods)):
        k += 1
    return k


def elements(mods):
    return list(product(*[range(m) for m in mods]))


def is_cyclic_product(mods):
    N = prod(mods)
    return any(order_in_cyclic_product(e, mods) == N for e in elements(mods))


def order_counts(mods):
    counts = {}
    for e in elements(mods):
        o = order_in_cyclic_product(e, mods)
        counts[o] = counts.get(o, 0) + 1
    return counts


def units(n):
    return [x for x in range(n) if gcd(x, n) == 1] if n > 1 else [0]


def mult_order(x, n):
    if n == 1:
        return 1
    k, y = 1, x % n
    while y != 1:
        y = (y * x) % n
        k += 1
    return k


def unit_order_counts(n):
    counts = {}
    for x in units(n):
        o = mult_order(x, n)
        counts[o] = counts.get(o, 0) + 1
    return counts


def solve_system(residues, mods):
    """All x mod lcm(mods) solving x = r_i mod m_i."""
    L = reduce(lcm, mods, 1)
    return [x for x in range(L) if all(x % m == r % m for r, m in zip(residues, mods))]


# --- grp.products.pair-z6-and-z8 -------------------------------------------------
table6 = [crt_map(x, (2, 3)) for x in range(6)]
assert table6 == [(0, 0), (1, 1), (0, 2), (1, 0), (0, 1), (1, 2)]
assert sorted(table6) == sorted(product(range(2), range(3)))
table8 = [crt_map(x, (2, 4)) for x in range(8)]
assert table8 == [(0, 0), (1, 1), (0, 2), (1, 3), (0, 0), (1, 1), (0, 2), (1, 3)]
hit = set(table8)
assert hit == {(0, 0), (1, 1), (0, 2), (1, 3)}
assert all(table8.count(p) == 2 for p in hit)
missed = set(product(range(2), range(4))) - hit
assert missed == {(0, 1), (1, 0), (0, 3), (1, 2)}
assert all((a - b) % 2 == 0 for a, b in hit) and all((a - b) % 2 for a, b in missed)
done("grp.products.pair-z6-and-z8")

# --- grp.products.crt-general-gcd (instances) --------------------------------------
for m in range(1, 13):
    for n in range(1, 13):
        g, l = gcd(m, n), lcm(m, n)
        image = {crt_map(k, (m, n)) for k in range(m * n)}
        D = {(a, b) for a in range(m) for b in range(n) if (a - b) % g == 0}
        assert image == D and len(D) == l
        # Z/m x Z/n and Z/g x Z/l have the same number of elements of each order
        assert order_counts((m, n)) == order_counts((g, l))
done("grp.products.crt-general-gcd (instances m, n <= 12 only)")

# --- grp.products.crt (instances) -------------------------------------------------
for m in range(1, 16):
    for n in range(1, 16):
        injective = len({crt_map(x, (m, n)) for x in range(m * n)}) == m * n
        assert injective == (gcd(m, n) == 1) == is_cyclic_product((m, n))
        if gcd(m, n) == 1:
            # the Bezout inverse (a, b) -> a v n + b u m
            u = pow(m, -1, n) if n > 1 else 0
            v = (1 - u * m) // n
            assert u * m + v * n == 1
            for a in range(m):
                for b in range(n):
                    x = (a * v * n + b * u * m) % (m * n)
                    assert crt_map(x, (m, n)) == (a, b)
        else:
            p = min(q for q in range(2, gcd(m, n) + 1) if gcd(m, n) % q == 0)
            assert order_counts((m, n)).get(p, 0) == p * p - 1
done("grp.products.crt (instances m, n <= 15 only)")

# --- grp.products.crt-prime-powers.proof-split-inside (instances) -------------------
# reduction mod the d_i equals (beta_1 x ... x beta_r) o mu^{-1}, where x = sum x_i with x_i in <n/d_i>
for n in range(2, 250):
    ds = [p ** a for p, a in factorint(n).items()]
    es = [n // d for d in ds]
    for e, d in zip(es, ds):
        assert gcd(e, d) == 1 and len({(k * e) % n % d for k in range(d)}) == d
    seen = set()
    for ks in product(*[range(d) for d in ds]):
        x = sum(k * e for k, e in zip(ks, es)) % n
        seen.add(x)
        assert crt_map(x, ds) == tuple(((k * e) % n) % d for k, e, d in zip(ks, es, ds))
    assert len(seen) == n
assert [((3 * s_ + 2 * t) % 2, (3 * s_ + 2 * t) % 3) for s_, t in ((0, 1), (1, 1))] == [(0, 2), (1, 2)]
done("grp.products.crt-prime-powers.proof-split-inside (instances n < 250 only)")

# --- grp.products.eg-solve-by-idempotents -------------------------------------------
for e, i in ((70, 0), (21, 1), (15, 2)):
    assert crt_map(e, (3, 5, 7)) == tuple(1 if j == i else 0 for j in range(3))
x = 2 * 70 + 3 * 21 + 2 * 15
assert x == 233 and x % 105 == 23
assert crt_map(23, (3, 5, 7)) == (2, 3, 2)
assert solve_system((2, 3, 2), (3, 5, 7)) == [23]
done("grp.products.eg-solve-by-idempotents")

# --- grp.products.eg-euler-idempotents ----------------------------------------------
mods = (3, 5, 7)
M = 105
ys = []
for i, mi in enumerate(mods):
    z = M // mi
    y = pow(z, int(totient(mi)), M)
    ys.append(y)
    assert crt_map(y, mods) == tuple(1 if j == i else 0 for j in range(3))
assert (35, 21, 15) == tuple(M // mi for mi in mods)
assert [pow(35, 2, M), pow(21, 4, M), pow(15, 6, M)] == ys
assert ys == [70, 21, 15]
done("grp.products.eg-euler-idempotents")

# --- grp.products.eg-z4-times-z6 ----------------------------------------------------
mods = (4, 6)
u_, v_ = (0, 3), (1, 2)
assert order_in_cyclic_product(u_, mods) == 2 and order_in_cyclic_product(v_, mods) == 12
span = {((a * u_[0] + b * v_[0]) % 4, (a * u_[1] + b * v_[1]) % 6) for a in range(2) for b in range(12)}
assert len(span) == 24
multiples_v = {((k * 1) % 4, (k * 2) % 6) for k in range(12)}
assert (0, 3) not in multiples_v
assert order_counts((4, 6)) == order_counts((2, 12))
done("grp.products.eg-z4-times-z6")

# --- grp.products.eg-four-factors ---------------------------------------------------
a = (2, 9, 13, 35)
assert prod(a) == 8190 and reduce(lcm, a) == 8190
assert all(gcd(a[i], a[j]) == 1 for i in range(4) for j in range(i + 1, 4))
b = (2, 9, 14, 35)
assert prod(b) == 8820 and reduce(lcm, b) == 630
assert gcd(2, 14) == 2 and gcd(14, 35) == 7
done("grp.products.eg-four-factors")

# --- grp.products.eg-units-15-and-21 ------------------------------------------------
for n, (m1, m2), shape in ((15, (3, 5), (2, 4)), (21, (3, 7), (2, 6))):
    U = units(n)
    image = {(x % m1, x % m2) for x in U}
    assert image == {(a, b) for a in units(m1) for b in units(m2)}
    assert len(U) == len(units(m1)) * len(units(m2))
    assert unit_order_counts(n) == order_counts(shape)
    assert max(unit_order_counts(n)) < len(U)
assert mult_order(2, 5) == 4 and mult_order(3, 7) == 6
assert mult_order(2, 3) == 2
done("grp.products.eg-units-15-and-21")


# --- subgroups (for the example and Exercise 16) ------------------------------------
def closure(gens, mul, e):
    S = {e}
    frontier = [e]
    while frontier:
        new = []
        for s in frontier:
            for g in gens:
                t = mul(s, g)
                if t not in S:
                    S.add(t)
                    new.append(t)
        frontier = new
    return frozenset(S)


def subgroups(elts, mul, e, max_gens=2):
    subs = set()
    for k in range(max_gens + 1):
        for gens in product(elts, repeat=k):
            subs.add(closure(gens, mul, e))
    return subs


def add_mod(mods):
    return lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, mods))


def is_product_subgroup(L, proj_split):
    A = {proj_split(x)[0] for x in L}
    B = {proj_split(x)[1] for x in L}
    return len(L) == len(A) * len(B)


subs23 = subgroups(elements((2, 3)), add_mod((2, 3)), (0, 0))
assert len(subs23) == 4 and all(is_product_subgroup(L, lambda x: (x[0], x[1])) for L in subs23)
subs22 = subgroups(elements((2, 2)), add_mod((2, 2)), (0, 0))
assert len(subs22) == 5
nonprod = [L for L in subs22 if not is_product_subgroup(L, lambda x: (x[0], x[1]))]
assert nonprod == [frozenset({(0, 0), (1, 1)})]
done("grp.products.eg-subgroups-of-c2-c3-and-c2-c2")

# --- grp.products.eg-non-coprime-system ---------------------------------------------
assert solve_system((1, 2), (4, 6)) == []
assert solve_system((1, 3), (4, 6)) == [9]
done("grp.products.eg-non-coprime-system")

# --- false statements ---------------------------------------------------------------
assert not is_cyclic_product((2, 2)) and max(order_counts((2, 2))) == 2
assert all(is_cyclic_product((m, n)) for m in range(1, 4) for n in range(1, 4) if m * n < 4)
assert [(m, n) for m in range(1, 5) for n in range(1, 5) if m * n <= 4 and gcd(m, n) > 1] == [(2, 2)]
done("grp.products.false-crt-without-coprime (with: no smaller witness)")
assert gcd(gcd(2, 2), 3) == 1 and not is_cyclic_product((2, 2, 3))
assert order_counts((2, 2, 3)) == order_counts((2, 6)) and max(order_counts((2, 2, 3))) == 6
done("grp.products.false-pairwise-versus-jointly-coprime")


def automorphisms_of_abelian(mods):
    """Automorphisms of Z/m_1 x ... x Z/m_k, as images of the standard generators."""
    elts = elements(mods)
    k = len(mods)
    autos = []
    for imgs in product(elts, repeat=k):
        # the image of the j-th generator must have order dividing m_j
        if any(mods[j] % order_in_cyclic_product(imgs[j], mods) for j in range(k)):
            continue
        f = {}
        for x in elts:
            f[x] = tuple(sum(x[j] * imgs[j][i] for j in range(k)) % mods[i] for i in range(k))
        if len(set(f.values())) == len(elts):
            autos.append(f)
    return autos


assert len(automorphisms_of_abelian((2, 2))) == 6
assert len(automorphisms_of_abelian((2,))) == 1
done("grp.products.false-aut-of-product")

# grp.products.false-splitting-without-coprime
assert {(2 * k) % 4 for k in range(4)} == {0, 2}
assert {(x + y) % 4 for x in (0, 2) for y in (0, 2)} == {0, 2}
assert (2 + 2) % 4 == 0 and gcd(2, 2) == 2
done("grp.products.false-splitting-without-coprime")

# grp.products.false-units-product-without-coprime
assert units(4) == [1, 3] and len(units(2)) ** 2 == 1
assert {(x % 2, x % 2) for x in units(4)} == {(1, 1)}
assert totient(4) == 2 and totient(2) ** 2 == 1
done("grp.products.false-units-product-without-coprime")

cyclic_U = [n for n in range(1, 30) if max(unit_order_counts(n)) == len(units(n))]
assert 8 not in cyclic_U and all(n in cyclic_U for n in range(1, 8))
assert unit_order_counts(8) == {1: 1, 2: 3}
assert unit_order_counts(15) == order_counts((2, 4))
for n, gen in zip(range(1, 8), (1, 1, 2, 3, 2, 5, 3)):
    assert mult_order(gen, n) == len(units(n))
assert [len(units(n)) for n in range(1, 8)] == [1, 1, 2, 2, 4, 2, 6]
for n in (12, 15, 20, 21, 24, 28):
    assert max(unit_order_counts(n)) < len(units(n))
done("grp.products.false-units-cyclic")

# --- Exercises ----------------------------------------------------------------------
# 01
for e, i in ((45, 0), (100, 1), (36, 2)):
    assert crt_map(e, (4, 9, 5)) == tuple(1 if j == i else 0 for j in range(3))
assert (45 * 1 + 100 * 2 + 36 * 3) == 353 and 353 % 180 == 173
assert solve_system((1, 2, 3), (4, 9, 5)) == [173]
assert solve_system((3, 8), (10, 15)) == [23]
assert solve_system((3, 4), (10, 15)) == []
done("x.grp.products.crt.01")

# 02
verdicts = {(2, 9): True, (3, 9): False, (4, 15): True, (6, 10): False, (2, 3, 5): True}
for mods, cyc in verdicts.items():
    assert is_cyclic_product(mods) == cyc
for mods in [(2, 9), (4, 15), (2, 3, 5)]:
    one = tuple(1 for _ in mods)
    assert order_in_cyclic_product(one, mods) == prod(mods)
assert max(order_counts((3, 9))) == 9 and max(order_counts((6, 10))) == 30
assert order_counts((6, 10)) == order_counts((2, 30))
done("x.grp.products.crt.02")

# 03
groups3 = {"C6xC4": (6, 4), "C12xC2": (12, 2), "C24": (24,), "C3xC8": (3, 8), "C2xC2xC6": (2, 2, 6)}
oc = {k: order_counts(v) for k, v in groups3.items()}
assert oc["C6xC4"] == oc["C12xC2"] and oc["C24"] == oc["C3xC8"]
assert oc["C6xC4"] != oc["C24"] and oc["C2xC2xC6"] != oc["C6xC4"] and oc["C2xC2xC6"] != oc["C24"]
assert oc["C2xC2xC6"].get(4, 0) == 0 and oc["C6xC4"].get(4, 0) == 4
assert oc["C6xC4"][2] == 3 and oc["C2xC2xC6"][2] == 7 and oc["C24"][2] == 1
done("x.grp.products.crt.03")

# 04 (instances of the true part; witnesses of the false part)
for mods in [(2, 3, 5), (3, 4, 5), (4, 9, 5, 7), (2, 9, 13)]:
    M = prod(mods)
    assert len({crt_map(x, mods) for x in range(M)}) == M
assert solve_system((0, 1), (2, 4)) == []
sols = [x for x in range(8) if x % 2 == 1 and x % 4 == 1]
assert sols == [1, 5]
done("x.grp.products.crt.04 (instances and witnesses only)")

# 05 (instances)
for ds in [(4, 9, 5), (2, 3, 5, 7), (8, 27, 25, 11), (1, 6, 35)]:
    d = prod(ds)
    assert reduce(gcd, [d // x for x in ds]) == 1
for ds in [(2, 2, 3), (2, 6, 5), (4, 6, 35)]:
    d = prod(ds)
    assert reduce(gcd, [d // x for x in ds]) > 1
done("x.grp.products.crt.05 (instances only)")

# 07 (instances)
for mods in [(2, 3), (4, 6), (2, 9, 5), (3, 3), (4, 5, 3), (2, 4, 3)]:
    N = prod(mods)
    for e in elements(mods):
        orders = [order_in_cyclic_product((x,), (m,)) for x, m in zip(e, mods)]
        lhs = reduce(lcm, orders) == N
        coprime = all(gcd(mods[i], mods[j]) == 1 for i in range(len(mods)) for j in range(i + 1, len(mods)))
        rhs = all(o == m for o, m in zip(orders, mods)) and coprime
        assert lhs == rhs
done("x.grp.products.crt.07 (instances only)")

# 08 (instances): (a, b) generates Z/n x Z/m iff both entries generate, when coprime
for n in range(1, 13):
    for m in range(1, 13):
        if gcd(n, m) != 1:
            continue
        gens = [e for e in elements((n, m)) if order_in_cyclic_product(e, (n, m)) == n * m]
        assert set(gens) == {(a, b) for a in range(n) for b in range(m) if gcd(a, n) == 1 and gcd(b, m) == 1}
        assert len(gens) == totient(n) * totient(m) == totient(n * m)
done("x.grp.products.crt.08 (instances only)")

# 10
ker = [x for x in range(8) if crt_map(x, (2, 4)) == (0, 0)]
assert ker == [0, 4]
done("x.grp.products.crt.10")

# 11 (instances)
for m in range(1, 13):
    for n in range(1, 13):
        g, l = gcd(m, n), lcm(m, n)
        for a_ in range(m):
            for b_ in range(n):
                s = solve_system((a_, b_), (m, n))
                assert (len(s) == 1) == ((a_ - b_) % g == 0)
                assert len(s) <= 1
done("x.grp.products.crt.11 (instances only)")

# 12
assert 360 == 8 * 9 * 5 and totient(360) == 96 and totient(8) * totient(9) * totient(5) == 4 * 6 * 4 == 96
gens = [x for x in range(360) if gcd(x, 360) == 1]
assert len(gens) == 96
assert len({crt_map(x, (8, 9, 5)) for x in range(360)}) == 360
for e, i in ((225, 0), (280, 1), (216, 2)):
    assert crt_map(e, (8, 9, 5)) == tuple(1 if j == i else 0 for j in range(3))
assert (225 + 280 + 216) % 360 == 1
assert 45 % 8 == 5 and (5 * 5) % 8 == 1 and 40 % 9 == 4 and (4 * 7) % 9 == 1 and 72 % 5 == 2
done("x.grp.products.crt.12")

# 13
shapes = {21: (2, 6), 35: (4, 6), 45: (6, 4), 50: (20,), 60: (2, 2, 4)}
for n, shape in shapes.items():
    assert unit_order_counts(n) == order_counts(shape), n
# the prime-power forms of the answer
pp_shapes = {21: (2, 2, 3), 35: (2, 4, 3), 45: (2, 4, 3), 50: (4, 5), 60: (2, 2, 4)}
for n, shape in pp_shapes.items():
    assert all(len(factorint(q)) == 1 for q in shape), n
    assert unit_order_counts(n) == order_counts(shape), n
    assert order_counts(shape) == order_counts(shapes[n]), n
assert order_counts((6,)) == order_counts((2, 3)) and order_counts((20,)) == order_counts((4, 5))
assert order_counts((4, 6)) == order_counts((2, 12)) and order_counts((6, 4)) == order_counts((2, 12))
assert [n for n in shapes if max(unit_order_counts(n)) == len(units(n))] == [50]
assert mult_order(2, 9) == 6 and mult_order(2, 25) == 20 and mult_order(3, 4) == 2
assert totient(21) == 12 and totient(35) == 24 and totient(45) == 24 and totient(50) == 20 and totient(60) == 16
assert [pow(2, k, 9) for k in range(1, 7)] == [2, 4, 8, 7, 5, 1]
assert pow(2, 10, 25) == 24 and pow(2, 4, 25) == 16 and mult_order(2, 25) == 20
assert [pow(3, k, 7) for k in range(1, 7)] == [3, 2, 6, 4, 5, 1]
done("x.grp.products.crt.13")


# 14 (instances): Hom(Z/m, Z/n) is the subgroup of Z/n generated by n/g
for m in range(1, 16):
    for n in range(1, 16):
        g = gcd(m, n)
        images = [y for y in range(n) if (m * y) % n == 0]
        assert images == [k * (n // g) for k in range(g)]
done("x.grp.products.crt.14 (instances m, n <= 15 only)")

# 15 (instances)
def sq_roots_of_one(n):
    return [x for x in range(n) if (x * x - 1) % n == 0] if n > 1 else [0]


def predicted(n):
    from sympy import factorint
    c = 1
    for p, a in factorint(n).items():
        if p == 2:
            c *= 1 if a == 1 else 2 if a == 2 else 4
        else:
            c *= 2
    return c


for n in range(2, 400):
    k = len(sq_roots_of_one(n))
    assert k == predicted(n) and k & (k - 1) == 0
assert sq_roots_of_one(8) == [1, 3, 5, 7] and sq_roots_of_one(16) == [1, 7, 9, 15]
for n in range(2, 200):
    if len(sq_roots_of_one(n)) >= 4:
        assert max(unit_order_counts(n)) < len(units(n))
done("x.grp.products.crt.15 (instances n < 400 only)")

# 16
c36 = subgroups(elements((4, 9)), add_mod((4, 9)), (0, 0))
assert len(c36) == 9
S3 = list(PermutationGroup([Permutation([1, 0, 2]), Permutation([1, 2, 0])]).generate())
S3el = [tuple(p.array_form) for p in S3]


def mul_s3c5(x, y):
    p, a = x
    q, b = y
    comp = tuple(p[q[i]] for i in range(3))
    return (comp, (a + b) % 5)


elts = [(p, a) for p in S3el for a in range(5)]
subs = subgroups(elts, mul_s3c5, ((0, 1, 2), 0), max_gens=2)
assert len(subs) == 12
assert all(is_product_subgroup(L, lambda x: (x[0], x[1])) for L in subs)
subs_s3 = subgroups(S3el, lambda p, q: tuple(p[q[i]] for i in range(3)), (0, 1, 2), max_gens=2)
assert len(subs_s3) == 6
done("x.grp.products.crt.16")

# 17
assert len(automorphisms_of_abelian((15,))) == 8 and unit_order_counts(15) == order_counts((2, 4))
assert len(automorphisms_of_abelian((2, 3, 5))) == 8
assert unit_order_counts(30) == order_counts((2, 4))
assert len(automorphisms_of_abelian((4,))) == 2 and len(automorphisms_of_abelian((2, 2))) == 6
A = automorphisms_of_abelian((2, 2))
compose = lambda f, h: {x: f[h[x]] for x in h}
assert any(compose(f, h) != compose(h, f) for f in A for h in A)
nz = [(0, 1), (1, 0), (1, 1)]
assert len({tuple(f[x] for x in nz) for f in A}) == 6
done("x.grp.products.crt.17")

# 18
homs = []
for x in range(36):
    for y in range(36):
        if (12 * x) % 36 == 0 and (18 * y) % 36 == 0:
            homs.append((x, y))
assert (3, 2) in homs
assert len({(3 * a + 2 * b) % 36 for a in range(12) for b in range(18)}) == 36
homs24 = [(x, y) for x in range(24) for y in range(24) if (12 * x) % 24 == 0 and (18 * y) % 24 == 0]
assert all(len({(x * a + y * b) % 24 for a in range(12) for b in range(18)}) < 24 for x, y in homs24)
assert lcm(12, 18) == 36 and 36 % 24 != 0
assert (3 * 1 + 2 * 17) % 36 == 1
done("x.grp.products.crt.18")

# 19 (instances): when a prime divides both orders, a subgroup that is not a product exists
for mods in [(2, 2), (2, 4), (3, 6), (4, 6)]:
    subs = subgroups(elements(mods), add_mod(mods), tuple(0 for _ in mods))
    assert any(not is_product_subgroup(L, lambda x: (x[0], x[1])) for L in subs)
for mods in [(2, 3), (4, 9), (5, 6)]:
    subs = subgroups(elements(mods), add_mod(mods), tuple(0 for _ in mods))
    assert all(is_product_subgroup(L, lambda x: (x[0], x[1])) for L in subs)
done("x.grp.products.crt.19 (instances only)")

# 20 (instances)
for m in range(1, 13):
    for n in range(1, 13):
        g, l = gcd(m, n), lcm(m, n)
        img = [crt_map(x, (m, n)) for x in range(m * n)]
        assert len(set(img)) == l
        assert all(img.count(p) == g for p in set(img))
done("x.grp.products.crt.20 (instances m, n <= 12 only)")
