"""Finite Sage/GAP replay for the order-pq and multiplier atoms."""

from itertools import permutations, product
from math import gcd

from sage.all import divisors, prime_range
from sage.env import SAGE_VERSION
from sage.libs.gap.libgap import libgap


def multipliers(n, m):
    return [k for k in range(n) if pow(k, m, n) == 1 % n]


def generated_units(n, m, k):
    return frozenset(pow(k, j, n) for j in range(m))


class Semidirect:
    def __init__(self, n, m, k):
        self.n = n
        self.m = m
        self.elements = tuple(product(range(n), range(m)))
        self.powers = tuple(pow(k, j, n) for j in range(m))

    def multiply(self, a, b):
        y, j = a
        z, l = b
        return (y + self.powers[j] * z) % self.n, (j + l) % self.m

    def order(self, a):
        power = a
        for exponent in range(1, len(self.elements) + 1):
            if power == (0, 0):
                return exponent
            power = self.multiply(power, a)
        raise AssertionError(a)

    def is_abelian(self):
        return all(self.multiply(a, b) == self.multiply(b, a)
                   for a, b in product(self.elements, repeat=2))

    def gap_group(self):
        # The two coordinate generators act by left multiplication.
        indices = {element: i for i, element in enumerate(self.elements, 1)}
        generators = [(1 % self.n, 0), (0, 1 % self.m)]
        group = libgap.Group([
            libgap.PermList([indices[self.multiply(g, a)] for a in self.elements])
            for g in generators
        ])
        assert int(group.Size()) == len(self.elements)
        return group


def check_coordinate_iso(source, target, r):
    image = {a: (a[0], r * a[1] % source.m) for a in source.elements}
    assert set(image.values()) == set(target.elements)
    for a, b in product(source.elements, repeat=2):
        assert image[source.multiply(a, b)] == target.multiply(image[a], image[b])


def conjugacy_classes(elements, identity, multiply):
    inverses = {a: next(b for b in elements if multiply(a, b) == identity)
                for a in elements}
    remaining = set(elements)
    classes = set()
    while remaining:
        a = next(iter(remaining))
        orbit = frozenset(multiply(multiply(g, a), inverses[g]) for g in elements)
        assert orbit <= remaining
        classes.add(orbit)
        remaining.difference_update(orbit)
    return classes


def check_criterion_and_uniqueness():
    primes = list(map(int, prime_range(24)))
    action_pairs = 0
    for p, q in product(primes, repeat=2):
        roots = multipliers(q, p)
        assert len(roots) == gcd(p, q - 1), (p, q)
        for t in roots:
            group = Semidirect(q, p, t)
            assert group.is_abelian() == (t == 1), (p, q, t)
            if t == 1:
                assert any(group.order(a) == p * q for a in group.elements) == (p != q)
        if (q - 1) % p == 0:
            for s, t in product((u for u in roots if u != 1), repeat=2):
                assert len(generated_units(q, p, s)) == len(generated_units(q, p, t)) == p
                exponents = [k for k in range(1, p) if pow(t, k, q) == s]
                assert len(exponents) == 1, (p, q, s, t)
                check_coordinate_iso(Semidirect(q, p, s), Semidirect(q, p, t), exponents[0])
                action_pairs += 1
    print(f"Criterion: all {len(primes)**2} ordered prime pairs through 23")
    print(f"Uniqueness: all {action_pairs} ordered pairs of nontrivial actions through 23")


def check_affine_classes():
    for q in map(int, prime_range(32)):
        subgroup_orders = list(map(int, divisors(q - 1)))
        for d in subgroup_orders:
            units = multipliers(q, d)
            assert len(units) == d
            elements = tuple(product(units, range(q)))

            def compose(a, b):
                c, k = a
                e, l = b
                return c * e % q, (k + c * l) % q

            expected = {frozenset({(1, 0)})}
            expected.update(frozenset((1, c * s % q) for c in units) for s in range(1, q))
            expected.update(frozenset((c, k) for k in range(q)) for c in units if c != 1)
            assert conjugacy_classes(elements, (1, 0), compose) == expected, (q, d)
        print(f"Affine class sets over F_{q}: all subgroup orders {subgroup_orders}")


def check_order_pq_classes():
    primes = list(map(int, prime_range(61)))
    for p, q in product(primes, repeat=2):
        if not (p < q and p * q <= 120 and (q - 1) % p == 0):
            continue
        assert int(libgap.NumberSmallGroups(p * q)) == 2, (p, q)
        for t in multipliers(q, p):
            if t == 1:
                continue
            group = Semidirect(q, p, t)
            assert not group.is_abelian(), (p, q, t)
            classes = conjugacy_classes(group.elements, (0, 0), group.multiply)
            sizes = [1] + [p] * ((q - 1) // p) + [q] * (p - 1)
            assert sorted(map(len, classes)) == sizes, (p, q, t)
            assert set().union(*(c for c in classes if len(c) == p)) == {
                (y, 0) for y in range(1, q)
            }
        print(f"Order {p*q} ({p}, {q}): class sizes {sizes} for all nontrivial actions; GAP count 2")


def factor_pairs(bound):
    return ((n, m) for n in range(1, bound + 1) for m in range(1, bound // n + 1))


def check_equal_subgroups():
    action_pairs = 0
    for n, m in factor_pairs(48):
        roots = multipliers(n, m)
        subgroups = {k: generated_units(n, m, k) for k in roots}
        for k, l in product(roots, repeat=2):
            if subgroups[k] != subgroups[l]:
                continue
            exponents = [r for r in range(m) if gcd(r, m) == 1 and pow(l, r, n) == k]
            assert exponents, (n, m, k, l)
            source, target = Semidirect(n, m, k), Semidirect(n, m, l)
            for r in exponents:
                check_coordinate_iso(source, target, r)
            action_pairs += 1
    print(f"Equal multiplier subgroups: {action_pairs} ordered pairs through nm = 48")


def check_failed_multiplier_claim():
    failures = []
    for n, m in factor_pairs(31):
        roots = multipliers(n, m)
        orders = {k: len(generated_units(n, m, k)) for k in roots}
        ids = {k: Semidirect(n, m, k).gap_group().IdGroup() for k in roots}
        failures_at_pair = [(k, l) for k, l in product(roots, repeat=2)
                            if orders[k] == orders[l] and ids[k] != ids[l]]
        if failures_at_pair:
            failures.append((n, m))
            print(f"Multiplier counterexamples at (n, m) = {(n, m)}: {failures_at_pair}")
    assert all(n * m >= 16 for n, m in failures)
    assert (8, 2) in failures and (15, 2) in failures

    assert all(len(generated_units(8, 2, k)) == 2 for k in (3, 5, 7))
    groups_8 = [Semidirect(8, 2, k) for k in (3, 5, 7)]
    involutions = [sum(g.order(a) == 2 for a in g.elements) for g in groups_8]
    assert involutions == [5, 3, 9]
    print(f"Modulus 8: involution counts {involutions}")

    assert all(len(generated_units(15, 2, k)) == 2 for k in (4, 11, 14))
    groups_15 = [Semidirect(15, 2, k).gap_group() for k in (4, 11, 14)]
    centres = [int(g.Centre().Size()) for g in groups_15]
    assert centres == [3, 5, 1]
    models = [
        libgap.DirectProduct(libgap.CyclicGroup(3), libgap.DihedralGroup(10)),
        libgap.DirectProduct(libgap.CyclicGroup(5), libgap.SymmetricGroup(3)),
        libgap.DihedralGroup(30),
    ]
    assert [g.IdGroup() for g in groups_15] == [g.IdGroup() for g in models]
    print(f"Modulus 15: centre orders {centres}; isomorphic to C3 x D5, C5 x S3, D15")


def check_failed_existence_claim():
    residues = range(5)
    identity = tuple(residues)
    automorphisms = [f for f in permutations(residues) if
                     all(f[(a + b) % 5] == (f[a] + f[b]) % 5
                         for a, b in product(residues, repeat=2))]
    assert len(automorphisms) == 4
    # Images of a generator are exactly the automorphisms whose cube is the identity.
    assert [f for f in automorphisms if tuple(f[f[f[a]]] for a in residues) == identity] == [identity]
    assert int(libgap.NumberSmallGroups(15)) == 1
    primes = list(map(int, prime_range(31)))
    failures = [(p, q) for p, q in product(primes, repeat=2)
                if p < q and p * q <= 60 and (q - 1) % p != 0]
    assert failures == [(3, 5), (3, 11), (3, 17), (5, 7)]
    print(f"No nontrivial action C3 on C5; GAP count at 15 is 1; failures through pq = 60: {failures}")


if __name__ == "__main__":
    gap_version = str(libgap.eval("GAPInfo.Version")).strip('"')
    print(f"Sage {SAGE_VERSION}; GAP {gap_version}")
    check_criterion_and_uniqueness()
    check_affine_classes()
    check_order_pq_classes()
    check_equal_subgroups()
    check_failed_multiplier_claim()
    check_failed_existence_claim()
