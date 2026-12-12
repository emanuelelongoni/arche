from sage.all import *

from collections import Counter
from itertools import combinations, product
from math import gcd
from sage.libs.gap.libgap import libgap


LIMIT = 24
EXERCISE = "x.grp.cosets.product-of-subgroups."


def report(atom, cases):
    print(f"{atom}: {cases}", flush=True)


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class GroupTable:
    def __init__(self, group, order, number):
        elements = tuple(group.AsList())
        positions = {element: i for i, element in enumerate(elements)}
        self.label = (order, number)
        self.order = order
        self.whole = (1 << order) - 1
        self.identity = 1 << positions[group.One()]
        self.mul = tuple(tuple(positions[x * y] for y in elements) for x in elements)
        self.inv = tuple(positions[x.Inverse()] for x in elements)
        self.subgroups = tuple(
            sum(1 << positions[x] for x in subgroup.AsList())
            for subgroup in libgap.AllSubgroups(group)
        )
        self.subgroup_sets = set(self.subgroups)
        self.products = {}

    def multiply(self, left, right):
        pair = (left, right)
        if pair not in self.products:
            result = 0
            for x in members(left):
                for y in members(right):
                    result |= 1 << self.mul[x][y]
            self.products[pair] = result
        return self.products[pair]

    def inverse(self, subset):
        return sum(1 << self.inv[x] for x in members(subset))


def check_subset_rules(g):
    # For any output element, a subset product is an OR over the tuples
    # that produce it. A tuple contributes exactly when each argument
    # contains its corresponding entry. Thus comparing all tuple outputs
    # compares the full Boolean functions, including empty inputs.
    for x, y in product(range(g.order), repeat=2):
        assert g.inv[g.mul[x][y]] == g.mul[g.inv[y]][g.inv[x]], g.label
        for z in range(g.order):
            assert g.mul[g.mul[x][y]][z] == g.mul[x][g.mul[y][z]], g.label
    for h in g.subgroups:
        assert g.multiply(h, h) == h == g.inverse(h), g.label
        assert g.multiply(h, g.identity) == h == g.multiply(g.identity, h), g.label
        for k in g.subgroups:
            assert (h | k) & ~g.multiply(h, k) == 0, g.label


def check_large_subsets(g):
    # For a fixed output t, put an edge (x,y) where xy=t. Verify that
    # these edges form a perfect matching. A pair of subsets missing t
    # chooses neither endpoint, only the left, or only the right on each
    # edge. The recurrence lists the sizes of all such pairs exactly.
    bad_sizes = {(0, 0)}
    for t in range(g.order):
        partners = [
            [y for y in range(g.order) if g.mul[x][y] == t]
            for x in range(g.order)
        ]
        assert all(len(row) == 1 for row in partners), (g.label, t)
        assert sorted(row[0] for row in partners) == list(range(g.order)), (g.label, t)
        x = 0
        y = partners[x][0]
        left, right = g.whole ^ (1 << x), 1 << y
        assert left.bit_count() + right.bit_count() == g.order, (g.label, t)
        assert g.multiply(left, right) == g.whole ^ (1 << t), (g.label, t)
    for _ in range(g.order):
        bad_sizes |= {(a + 1, b) for a, b in bad_sizes} | {
            (a, b + 1) for a, b in bad_sizes
        }
    assert max(a + b for a, b in bad_sizes) == g.order, g.label


def check_prime_order_subgroups(g):
    counterexamples = []
    for p in prime_divisors(g.order):
        m = g.order // p
        subgroups = [h for h in g.subgroups if h.bit_count() == p]
        if m < p:
            assert len(subgroups) <= 1, (g.label, p)
        elif len(subgroups) > 1:
            counterexamples.append((g.label, int(p)))
        if m == p:
            for h, k in combinations(subgroups, 2):
                assert g.multiply(h, k) == g.whole, (g.label, p)
                assert g.multiply(k, h) == g.whole, (g.label, p)
    return counterexamples


def sweep_small_groups():
    prime_counterexamples = []
    size_data = {}
    count = 0
    for order in range(1, LIMIT + 1):
        assert libgap.SmallGroupsAvailable(order) == libgap.true, order
        group_count = int(libgap.NumberSmallGroups(order))
        assert group_count > 0, order
        for number in range(1, group_count + 1):
            count += 1
            g = GroupTable(libgap.SmallGroup(order, number), order, number)
            check_subset_rules(g)
            check_large_subsets(g)
            prime_counterexamples.extend(check_prime_order_subgroups(g))

            # A join is the intersection of all subgroups containing both.
            joins = {}
            for k, l in product(g.subgroups, repeat=2):
                join = g.whole
                for candidate in g.subgroups:
                    if (k | l) & ~candidate == 0:
                        join &= candidate
                assert join in g.subgroup_sets, (g.label, k, l)
                joins[k, l] = join

            for h, k in product(g.subgroups, repeat=2):
                hk = g.multiply(h, k)
                kh = g.multiply(k, h)
                overlap = (h & k).bit_count()
                pairs = h.bit_count() * k.bit_count()
                counts = Counter(g.mul[x][y] for x in members(h) for y in members(k))
                unique = all(value == 1 for value in counts.values())
                assert unique == (overlap == 1), (g.label, h, k)
                assert unique == (hk.bit_count() == pairs), (g.label, h, k)

                m, n = order // h.bit_count(), order // k.bit_count()
                if gcd(m, n) == 1:
                    assert order // overlap == m * n, (g.label, h, k)
                    assert hk == g.whole, (g.label, h, k)

                for l in g.subgroups:
                    hl, lh = g.multiply(h, l), g.multiply(l, h)
                    if hk == kh and hl == lh:
                        j = joins[k, l]
                        assert g.multiply(h, j) == g.multiply(j, h), (g.label, h, k, l)

                    hkl = g.multiply(hk, l).bit_count()
                    kl_overlap = (k & l).bit_count()
                    key = (h.bit_count(), k.bit_count(), l.bit_count(), overlap,
                           (h & l).bit_count(), kl_overlap, (h & k & l).bit_count())
                    size_data.setdefault(key, set()).add(hkl)
                    if hk == kh and hl == lh and g.multiply(k, l) == g.multiply(l, k):
                        hk_overlap = (hk & l).bit_count()
                        assert hkl * hk_overlap == hk.bit_count() * l.bit_count(), (
                            g.label, h, k, l
                        )
                        assert hkl * overlap * hk_overlap == pairs * l.bit_count(), (
                            g.label, h, k, l
                        )

    assert ((6, 1), 2) in prime_counterexamples
    assert {4, 6, 8} <= size_data[2, 2, 2, 1, 1, 1, 1]
    groups = f"all {count} Small Groups Library groups of orders 1 through {LIMIT}"
    report("grp.cosets.product-set",
           f"{groups}, subset associativity and inverse reversal via every input element tuple, "
           "subgroup product and inverse rules for every subgroup, and containment for every subgroup pair")
    report(EXERCISE + "10",
           f"{groups}, both uniqueness equivalences for every ordered subgroup pair via multiplication fibres")
    report(EXERCISE + "11",
           f"{groups}, all subset pairs represented by perfect matchings for each target, "
           "with an explicit equality-case failure for each target")
    report(EXERCISE + "13",
           f"{groups}, every prime divisor and every order-p subgroup, every distinct order-p pair "
           "in groups of order p^2, and SmallGroup(6,1) as a counterexample without m < p")
    report(EXERCISE + "16",
           f"{groups}, join permutability for every ordered subgroup triple satisfying the two hypotheses")
    report(EXERCISE + "17",
           f"{groups}, intersection index and full product for every ordered subgroup pair of coprime indices")
    return groups


def compose(left, right):
    # Tuples are images of 0, 1, ...; compose the right permutation first.
    return tuple(left[i] for i in right)


def permutation_power(permutation, exponent):
    result = tuple(range(len(permutation)))
    for _ in range(exponent):
        result = compose(permutation, result)
    return result


def multiply_sets(left, right):
    return {compose(x, y) for x in left for y in right}


def symmetric_permutations(n):
    return {tuple(int(g(i)) - 1 for i in range(1, n + 1)) for g in SymmetricGroup(n)}


def transposition(n, i, j):
    images = list(range(n))
    images[i], images[j] = images[j], images[i]
    return tuple(images)


def check_s3_solutions():
    e = tuple(range(3))
    transpositions = [transposition(3, i, j) for i, j in combinations(range(3), 2)]
    s3 = symmetric_permutations(3)
    a3 = {tuple(int(g(i)) - 1 for i in range(1, 4)) for g in AlternatingGroup(3)}
    assert len(a3) == 3 and len(a3) + len(a3) == len(s3) == 6
    assert multiply_sets(a3, a3) == a3 < s3
    report(EXERCISE + "11.solution", "S3 with S=T=A3: subgroup order 3, size sum 6, and product A3")
    sage_subgroups = {
        frozenset(tuple(int(g(i)) - 1 for i in range(1, 4)) for g in subgroup)
        for subgroup in SymmetricGroup(3).subgroups() if subgroup.order() == 2
    }
    assert len(s3) == 6 == 2 * 3 and 3 > 2
    assert sage_subgroups == {frozenset({e, t}) for t in transpositions}
    report(EXERCISE + "13.solution",
           "S3 of order 6=2*3 with 3>2, and exactly three order-2 subgroups generated by the transpositions")


def check_symmetric_factorizations():
    for n in range(2, 5):
        group = symmetric_permutations(n)
        assert len(group) == factorial(n) <= LIMIT
        stabilizer = {g for g in group if g[n - 1] == n - 1}
        cycle = tuple(range(1, n)) + (0,)
        powers = [permutation_power(cycle, k) for k in range(n)]
        forward = Counter(compose(tau, power) for tau, power in product(stabilizer, powers))
        assert set(forward) == group and set(forward.values()) == {1}, n
        assert multiply_sets(powers, stabilizer) == group, n
    report(EXERCISE + "14",
           "S2, S3 and S4 (all Sn with n>=2 and order at most 24), both product orders "
           "and every factorization in stabilizer-then-cycle order")


def check_dihedral(n, concrete=False):
    e = tuple(range(n))
    reflection = tuple((-i) % n for i in range(n))
    rotation = tuple((i + 1) % n for i in range(n))
    powers = [permutation_power(rotation, k) for k in range(n)]
    reflections = [compose(reflection, r) for r in powers]
    assert len(set(reflections)) == n and not (set(reflections) & set(powers)), n
    assert set(powers + reflections) == {
        tuple(int(g(i)) - 1 for i in range(1, n + 1)) for g in DihedralGroup(n)
    }, n

    # Vertices have arguments 2*pi*i/n. Since a reflection maps vertex
    # 0 to vertex j, its linear action is z -> zeta^(2*j) * conjugate(z).
    # Its mirror is represented by the fixed direction zeta^j.
    zeta = CyclotomicField(2 * n).gen()
    mirror = {}
    for a, f in enumerate(reflections):
        fixed = [j for j in range(n) if zeta ** (2 * f[0] - j) == zeta ** j]
        assert len(fixed) == 1, (n, a)
        mirror[a] = fixed[0]
        assert all(zeta ** (2 * f[0] - 2 * i) == zeta ** (2 * f[i])
                   for i in range(n)), (n, a)

    working = set()
    for a, b in product(range(n), repeat=2):
        if a == b:
            continue
        f, other = reflections[a], reflections[b]
        h, k = {e, f}, {e, other}
        assert compose(f, f) == e == compose(other, other), (n, a, b)
        hk, kh = multiply_sets(h, k), multiply_sets(k, h)
        delta = (b - a) % n
        assert hk == {e, f, other, powers[delta]}, (n, a, b)
        assert kh == {e, f, other, powers[-delta]}, (n, a, b)
        subgroup = multiply_sets(hk, hk) == hk
        assert subgroup == (n % 2 == 0 and delta == n // 2), (n, a, b)
        angle = (mirror[a] - mirror[b]) % n
        assert angle == delta, (n, a, b)
        assert subgroup == (2 * angle == n), (n, a, b)
        if subgroup:
            working.add(tuple(sorted((a, b))))
            half_turn = powers[n // 2]
            assert compose(f, other) == half_turn == compose(other, f), (n, a, b)
            assert all(compose(x, x) == e for x in hk) and len(hk) == 4, (n, a, b)

        if concrete:
            step = powers[delta]
            join = {e}
            while True:
                larger = join | multiply_sets(join, {f, other})
                if larger == join:
                    break
                join = larger
            d = gcd(n, delta)
            rotations = {permutation_power(step, i) for i in range(n // d)}
            assert join == rotations | multiply_sets({f}, rotations), (n, a, b)
            assert len(join) == 2 * n // d and len(hk) == 4, (n, a, b)
            assert (join == hk) == subgroup, (n, a, b)
            for unit in range(1, n):
                if gcd(unit, n) == 1:
                    assert (mirror[unit * a % n] - mirror[unit * b % n]) % n == unit * delta % n
    return working


def check_dihedral_exercises():
    for n in range(3, 13):
        check_dihedral(n)
    report(EXERCISE + "18",
           "D3 through D12 (all Dn with n>=3 and order at most 24), every ordered distinct "
           "reflection pair, both products, subgroup criterion, and exact mirror angles modulo pi")
    expected = {3: set(), 4: {(0, 2), (1, 3)}, 5: set(), 6: {(0, 3), (1, 4), (2, 5)}}
    for n, pairs in expected.items():
        assert check_dihedral(n, concrete=True) == pairs, n
    report(EXERCISE + "18.solution",
           "D3, D4, D5 and D6, every distinct reflection pair: product sets, respectively "
           "0, 2, 0 and 3 working unordered pairs, with the D4 pairs {0,2} and {1,3}; "
           "also mirror angles, half turns, four-groups and join orders in those groups")


def check_three_named_products(groups):
    v4 = {tuple(int(g(i)) - 1 for i in range(1, 5)) for g in KleinFourGroup()}
    e4 = tuple(range(4))
    a, b, ab = sorted(v4 - {e4})
    assert compose(a, b) == ab
    s3 = symmetric_permutations(3)
    e3 = tuple(range(3))
    # Exercise 19 refers to Exercise 7, which orders H, K, L this way.
    s3_factors = tuple({e3, transposition(3, i, j)} for i, j in ((0, 1), (0, 2), (1, 2)))
    e6 = tuple(range(6))
    independent = [transposition(6, i, i + 1) for i in (0, 2, 4)]
    elementary = {
        compose(compose(x, y), z)
        for x, y, z in product(*({e6, t} for t in independent))
    }
    assert len(elementary) == 8
    for group, e, expected in ((v4, e4, 4), (s3, e3, 6), (elementary, e6, 8)):
        involutions = [g for g in group - {e} if compose(g, g) == e]
        assert len(involutions) == {4: 3, 6: 3, 8: 7}[expected]
        for x, y, z in product(involutions, repeat=3):
            if len({x, y, z}) != 3:
                continue
            if expected == 8 and compose(x, y) == z:
                continue
            assert multiply_sets(multiply_sets({e, x}, {e, y}), {e, z}) == group

    examples = (
        (v4, e4, ({e4, a}, {e4, b}, {e4, ab}), 4),
        (s3, e3, s3_factors, 6),
        (elementary, e6, tuple({e6, t} for t in independent), 8),
    )
    for group, e, (h, k, l), expected in examples:
        assert all(len(factor) == 2 for factor in (h, k, l))
        assert h & k == h & l == k & l == h & k & l == {e}
        hk = multiply_sets(h, k)
        counts = Counter(compose(compose(x, y), z) for x, y, z in product(h, k, l))
        assert set(counts) == group and len(counts) == expected
        candidate = len(h) * len(k) * len(l) * len(h & k & l) // (
            len(h & k) * len(h & l) * len(k & l)
        )
        assert candidate == 8 and (candidate == expected) == (expected == 8)
        if expected == 4:
            assert hk == v4 and hk & l == l
        if expected == 6:
            assert counts[(2, 0, 1)] == 2  # (1 3 2) in one-based cycle notation
            assert counts[(1, 0, 2)] == 1  # (1 2)
        if expected == 8:
            assert set(counts.values()) == {1}
    report(EXERCISE + "19",
           f"V4, S3 and C2^3, all qualifying ordered involution triples; {groups}, "
           "all ordered subgroup triples for the order-and-intersection data and both "
           "formulas under pairwise permutability")
    report(EXERCISE + "19.solution",
           "V4, S3 and C2^3 with the stated factors: subgroup and intersection orders, "
           "product sizes 4, 6 and 8, the candidate value 8 in all three, HK intersect L = L "
           "in V4, and the two stated factorization multiplicities in S3")


if __name__ == "__main__":
    groups_swept = sweep_small_groups()
    check_s3_solutions()
    check_symmetric_factorizations()
    check_dihedral_exercises()
    check_three_named_products(groups_swept)
