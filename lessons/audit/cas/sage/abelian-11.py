"""Independent, exact tests for lessons/groups/abelian/11-divisible.md.

Run with SageMath: sage -python abelian-11-sage.py.
All tests of universally quantified statements use finite ranges.
"""
from collections import Counter
from itertools import product

from sage.all import (
    QQ, ZZ, AbelianGroup, CyclotomicField, Zmod, gcd, libgap, matrix,
    prime_range,
)


def mod_one(x):
    x = QQ(x)
    return x - x.floor()


def classes_killed_by(n):
    return {QQ(i) / n for i in range(n)}


def roots_in_q_mod_z(x, n):
    return {mod_one((x + i) / n) for i in range(n)}


def in_prufer_layer(x, p):
    denominator = ZZ(x.denominator())
    return denominator == p ** denominator.valuation(p)


def roots_in_prufer(x, n, p):
    return {y for y in roots_in_q_mod_z(x, n) if in_prufer_layer(y, p)}


def primary_components(x):
    x = QQ(x)
    n = x.denominator()
    return {
        ZZ(p): mod_one(x * (n // p**k) * Zmod(p**k)(n // p**k).inverse_of_unit().lift())
        for p, k in n.factor()
    }


assert QQ(1) / 4 / 6 == QQ(1) / 24
assert roots_in_prufer(QQ(1) / 4, 2, 2) == {QQ(a) / 8 for a in [1, 5]}
assert roots_in_prufer(QQ(1) / 4, 3, 2) == {QQ(3) / 4}
assert roots_in_prufer(QQ(1) / 4, 6, 2) == {QQ(a) / 8 for a in [3, 7]}
assert roots_in_q_mod_z(QQ(1) / 4, 3) == {QQ(a) / 12 for a in [1, 5, 9]}
assert not any(mod_one(2 * y) == QQ(1) / 8 for y in classes_killed_by(8))
assert not (QQ(1) / 2).is_integer()

for p in (2, 3, 5, 7):
    for k in range(5):
        order = ZZ(p**k)
        layer = classes_killed_by(order)
        assert len(layer) == order
        assert {mod_one(a * QQ(1) / order) for a in range(order)} == layer
        assert set(roots_in_prufer(QQ(0), order, p)) == layer
        for n in (1, 2, 3, 4, 5, 6, 9, 12, 16, 25):
            for x in {QQ(0), QQ(1) / order, QQ(order - 1) / order, QQ(2) / order}:
                roots = roots_in_prufer(x, n, p)
                assert len(roots) == p ** ZZ(n).valuation(p)
                assert all(mod_one(n * y) == mod_one(x) for y in roots)
            if gcd(p, n) == 1:
                assert {mod_one(n * x) for x in layer} == layer

assert mod_one(45 * QQ(7) / 60) == QQ(1) / 4
assert mod_one(40 * QQ(7) / 60) == QQ(2) / 3
assert mod_one(-84 * QQ(7) / 60) == QQ(1) / 5
assert 3 * 15 + 2 * 20 - 7 * 12 == 1
assert primary_components(QQ(7) / 60) == {2: QQ(1) / 4, 3: QQ(2) / 3, 5: QQ(1) / 5}
assert primary_components(QQ(17) / 90) == {2: QQ(1) / 2, 3: QQ(8) / 9, 5: QQ(4) / 5}
assert 45 - 8 * 10 + 2 * 18 == 1
assert 765 == 8 * 90 + 45 and -1360 == -16 * 90 + 80 and 612 == 6 * 90 + 72
assert roots_in_prufer(QQ(1) / 9, 6, 3) == {QQ(a) / 27 for a in [5, 14, 23]}

for n in range(1, 111):
    layer = classes_killed_by(n)
    assert len(layer) == n
    for x in layer:
        components = primary_components(x)
        assert mod_one(sum(components.values(), QQ(0))) == x
        assert all(in_prufer_layer(y, p) for p, y in components.items())

assert {
    mod_one(a + b)
    for a, b in product(classes_killed_by(4), classes_killed_by(3))
} == classes_killed_by(12)
assert len(classes_killed_by(2) - {0}) == 1
assert len(set(product(classes_killed_by(2), repeat=2)) - {(0, 0)}) == 3
assert len(set(product(classes_killed_by(2), repeat=3)) - {(0, 0, 0)}) == 7
assert len(classes_killed_by(3) & classes_killed_by(8)) == 1
assert not in_prufer_layer(QQ(1) / 3, 2)
for k in range(7):
    assert (QQ(1) / (6**k) / 2).denominator().prime_divisors() in ([], [2], [2, 3])
    assert (QQ(1) / (6**k) / 3).denominator().prime_divisors() in ([], [3], [2, 3])
assert 5 in (QQ(1) / 5).denominator().prime_divisors()
assert {2 * x for x in Zmod(5)} == set(Zmod(5))
assert {3 * x for x in Zmod(5)} == set(Zmod(5))

complex_24 = CyclotomicField(24)
zeta = complex_24.gen()
assert {zeta**(3 * a) for a in [1, 5]} == {zeta**3, -zeta**3}
assert {(zeta**(3 * a))**2 for a in [1, 5]} == {zeta**6}
assert {(zeta**(2 * a))**3 for a in [1, 5, 9]} == {zeta**6}
assert {ZZ((zeta**(2 * a)).multiplicative_order()) for a in [1, 5, 9]} == {4, 12}
assert {(zeta**(3 * a))**6 for a in [3, 7]} == {zeta**6}
assert {(zeta**(3 * a))**2 for a in [2, 6]} == {-1}

# Extension and summand counterexamples in C4 and S3.
assert len(classes_killed_by(4) & classes_killed_by(2)) == 2
assert {mod_one(2 * x) for x in classes_killed_by(2)} == {0}
c4 = libgap.CyclicGroup(4)
order_two = [h for h in c4.AllSubgroups() if int(h.Size()) == 2]
assert len(order_two) == 1
s3 = libgap.SymmetricGroup(3)
a3 = s3.DerivedSubgroup()
assert a3.Size() == 3 and a3.IsCyclic()
c = a3.GeneratorsOfGroup()[0]
t = libgap.eval("(1,2)")
assert t * c * t.Inverse() == c.Inverse()
assert t * c * t.Inverse() * c.Inverse() == c
assert all(f.Image(c).IsOne() for f in libgap.AllHomomorphisms(s3, libgap.CyclicGroup(6)))

# The diagonal order-two relation in (Z/2^j)^2 and the quotient p-torsion.
for j in range(2, 8):
    n = 2**j
    relations = matrix(ZZ, [[n, 0], [0, n], [n // 2, n // 2]])
    smith = relations.smith_form()[0]
    assert [smith[0, 0], smith[1, 1]] == [n // 2, n]
    assert AbelianGroup([smith[0, 0], smith[1, 1]]).order() == n * n // 2
    assert gcd(smith[0, 0], 2) * gcd(smith[1, 1], 2) == 4
p2 = classes_killed_by(4)
assert sum(
    tuple(mod_one(2 * c) for c in pt) in [(0, 0), (QQ(1) / 2, QQ(1) / 2)]
    for pt in product(p2, repeat=2)
) == 8

# Q/Z[1/3]: quotient a finite cyclic layer of Q/Z by its 3-primary subgroup.
for p in prime_range(2, 30):
    for j in range(1, 6):
        n = ZZ(p * 3**j)
        order_quotient = n // (3 ** n.valuation(3))
        assert gcd(order_quotient, p) == (1 if p == 3 else p)
        for a in range(p):
            x = QQ(a) / (p * 3**j)
            if p == 3:
                assert in_prufer_layer(x, 3)
            else:
                u = Zmod(p)(3**j).inverse_of_unit().lift()
                assert in_prufer_layer(x - QQ(a * u) / p, 3)

# One-element extension and general restriction-count examples.
for n in range(1, 33):
    all_images = classes_killed_by(n)
    for d in ZZ(n).divisors():
        source_generator = n // d
        fibres = Counter(mod_one(source_generator * value) for value in all_images)
        assert set(fibres) == classes_killed_by(d)
        assert set(fibres.values()) == {source_generator}

for a, b in [(2, 2), (4, 2), (4, 4), (6, 2), (6, 3)]:
    A = libgap.AbelianGroup([a, b])
    target = libgap.CyclicGroup(ZZ(a).lcm(b))
    maps = libgap.AllHomomorphisms(A, target)
    for H in A.AllSubgroups():
        counts = Counter(tuple(str(f.Image(x)) for x in H.GeneratorsOfGroup()) for f in maps)
        assert len(counts) == int(H.Size())
        assert set(counts.values()) == {int(A.Size() / H.Size())}

assert len(classes_killed_by(12)) == 12
assert len(roots_in_prufer(0, 12, 2)) == 4
assert len(list(product(roots_in_prufer(0, 4, 2), roots_in_prufer(0, 2, 2)))) == 8
assert {x for x in classes_killed_by(8) if mod_one(2 * x) == QQ(1) / 4} == {QQ(1) / 8, QQ(5) / 8}
assert {mod_one(8 * x) for x in classes_killed_by(8)} == {0}
for power in range(1, 9):
    target = Zmod(8)
    # Any map on the layer three levels up is zero on this layer.
    assert {2**3 * a for a in target if 2 ** (power + 3) * a == 0} == {target(0)}

# Compare all complements with graphs on finite ambient layers.
for j in range(2, 5):
    ambient = libgap.AbelianGroup([2**j, 4])
    d, r = ambient.GeneratorsOfGroup()
    dgroup = libgap.Group([d])
    groups = [
        c for c in ambient.AllSubgroups()
        if c.Size() == 4 and dgroup.Intersection(c).Size() == 1
    ]
    graphs = [libgap.Group([d**(k * 2**(j - 2)) * r]) for k in range(4)]
    assert len(groups) == 4 and all(any(h == g for h in groups) for g in graphs)

# Layers of the endomorphism ring and the explicit square root of -1.
for p in [2, 3, 5, 7]:
    for k in range(1, 4):
        order = p**k
        for a in range(order):
            assert sum(1 for x in Zmod(order) if a * x == 0) == gcd(a, order)
            assert len({a * x for x in Zmod(order)}) == order // gcd(a, order)
            assert sum(1 for b in range(p * order) if b % order == a) == p
residue = ZZ(2)
lifts = [residue]
for k in range(1, 12):
    modulus = 5**k
    candidates = [
        residue + c * modulus for c in range(5)
        if (residue + c * modulus)**2 % (5 * modulus) == 5 * modulus - 1
    ]
    assert len(candidates) == 1
    residue = candidates[0]
    assert int(residue) in [int(x) for x in Zmod(5 * modulus)(-1).sqrt(all=True)]
    lifts.append(residue)
assert lifts[:3] == [2, 7, 57]

# Finite truncations of Exercise 19; depth grows with cutoff.
for p in (2, 3, 5, 7):
    for k in range(1, 8):
        rels = matrix.diagonal(ZZ, [p ** (n + 1) for n in range(1, k + 1)])
        glue = matrix(ZZ, k - 1, k)
        for n in range(2, k + 1):
            glue[n - 2, 0] = -p
            glue[n - 2, n - 1] = p**n
        rels = rels.stack(glue)
        smith = rels.smith_form()[0]
        assert [smith[n, n] for n in range(k)] == [
            p**n for n in range(1, k)
        ] + [p ** (k + 1)]
        kill_a = matrix(ZZ, [[p] + [0] * (k - 1)])
        smith_quotient = rels.stack(kill_a).smith_form()[0]
        assert [smith_quotient[n, n] for n in range(k)] == [p**n for n in range(1, k + 1)]
        smith_kill_a_twice = rels.stack(2 * kill_a if p == 2 else p * kill_a).smith_form()[0]
        assert [smith_kill_a_twice[n, n] for n in range(k)] == [
            p**n for n in range(1, k)
        ] + [p ** (k + 1)]

print("Abelian/11: exact SageMath computations passed.")
