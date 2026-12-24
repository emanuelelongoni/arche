from sage.all import *

from collections import Counter
from itertools import combinations, product
from math import gcd
from sage.libs.gap.libgap import libgap


LIMIT = 24
EXERCISE = "x.grp.cosets.normal-subgroups."


def report(atom, cases):
    print(f"{atom}: {cases}", flush=True)


class GroupTable:
    def __init__(self, group, order, number):
        self.label = (order, number)
        self.elements = range(order)
        self.whole = frozenset(self.elements)
        elements = tuple(group.AsList())
        positions = {x: i for i, x in enumerate(elements)}
        assert len(positions) == order, self.label
        self.identity = positions[group.One()]
        self.mul = tuple(tuple(positions[x * y] for y in elements) for x in elements)
        self.inv = tuple(positions[x.Inverse()] for x in elements)
        self.orders = tuple(int(x.Order()) for x in elements)
        self.subgroups = {
            frozenset(positions[x] for x in subgroup.AsList())
            for subgroup in group.AllSubgroups()
        }
        self.conjugations = tuple(
            tuple(self.mul[self.mul[g][x]][self.inv[g]] for x in self.elements)
            for g in self.elements
        )
        self.classes = tuple(
            frozenset(row[x] for row in self.conjugations) for x in self.elements
        )
        self.central = frozenset(x for x in self.elements if len(self.classes[x]) == 1)
        self.normal = set()

    def set_product(self, left, right):
        return frozenset(self.mul[a][b] for a in left for b in right)

    def generated(self, subset):
        # The smallest listed subgroup containing the subset is unique.
        return min((h for h in self.subgroups if subset <= h), key=len)


def check_subgroups(table):
    elements, mul = table.elements, table.mul
    rejected_commuting = rejected_representatives = False
    for h in table.subgroups:
        label = (table.label, sorted(h))
        conjugates = tuple(frozenset(row[x] for x in h) for row in table.conjugations)
        left = tuple(table.set_product((a,), h) for a in elements)
        right = tuple(table.set_product(h, (a,)) for a in elements)
        left_family, right_family = set(left), set(right)
        normal = all(image == h for image in conjugates)
        inclusions = all(image <= h for image in conjugates)
        aligned_cosets = left == right
        left_to_right = left_family <= right_family
        right_to_left = right_family <= left_family
        class_union = frozenset().union(*(table.classes[x] for x in h)) == h
        symmetric_membership = all(
            (mul[a][b] in h) == (mul[b][a] in h) for a, b in product(elements, repeat=2)
        )

        coset_products = {
            (first, second): table.set_product(first, second)
            for first, second in product(left_family, repeat=2)
        }
        product_is_coset = all(value in left_family for value in coset_products.values())
        assert all(condition == normal for condition in (
            inclusions, aligned_cosets, left_to_right, right_to_left,
            class_union, symmetric_membership, product_is_coset,
        )), label
        if product_is_coset:
            assert all(
                coset_products[left[a], left[b]] == left[mul[a][b]]
                for a, b in product(elements, repeat=2)
            ), label

        # Exercises 04, 05, 11 and 14(b).
        assert not inclusions or normal, label
        assert not left_to_right or normal, label
        assert (left_family == right_family) == normal, label
        for a in elements:
            if conjugates[a] <= h and conjugates[table.inv[a]] <= h:
                assert conjugates[a] == h, (label, a)
            assert not conjugates[a] < h, (label, a)
            for b in elements:
                if left[a] == right[b]:
                    assert left[a] == right[a] and right[b] == right[a], (label, a, b)
                    rejected_representatives |= left_to_right and a != b
            if left_to_right:
                rejected_commuting |= any(mul[a][x] != mul[x][a] for x in h)

        # Exercise 17(b,c): the actual permutations of the left cosets.
        representatives = {coset: a for a, coset in enumerate(left)}
        reps = tuple(representatives.values())
        positions = {coset: i for i, coset in enumerate(representatives)}
        action = tuple(
            tuple(positions[left[mul[g][x]]] for x in reps) for g in elements
        )
        identity = tuple(range(len(reps)))
        for g in elements:
            assert tuple(sorted(action[g])) == identity, (label, g)
            assert all(left[mul[g][x]] == left[mul[g][y]]
                       for x, y in product(elements, repeat=2) if left[x] == left[y]), (
                label, g
            )
            for k in elements:
                assert action[mul[g][k]] == tuple(action[g][j] for j in action[k]), (
                    label, g, k
                )
        fixed_all = frozenset(g for g in elements if action[g] == identity)
        core = h.intersection(*conjugates)
        assert fixed_all == core and core in table.subgroups, label
        assert all(frozenset(row[x] for x in core) == core for row in table.conjugations), label
        if normal:
            assert fixed_all == h, label
            table.normal.add(h)
        else:
            assert fixed_all < h, label
    return rejected_commuting, rejected_representatives


def check_generated_subgroups(table):
    classes = set(table.classes)
    assert sum(map(len, classes)) == len(table.elements), table.label
    # Invariant subsets are precisely the choices of conjugacy classes.
    # After including or excluding a class, subsets with the same generated
    # subgroup have identical transitions. Track their multiplicities.
    states = Counter({frozenset({table.identity}): 1})
    for cls in classes:
        assert all(frozenset(row[x] for x in cls) == cls for row in table.conjugations)
        next_states = states.copy()
        for subgroup, count in states.items():
            next_states[table.generated(subgroup | cls)] += count
        states = next_states
    assert sum(states.values()) == 2 ** len(classes), table.label
    assert states.keys() <= table.normal, table.label

    # n beyond the group order gives the same empty generating set.
    for n in range(1, len(table.elements) + 2):
        subset = frozenset(x for x in table.elements if table.orders[x] == n)
        assert table.generated(subset) in table.normal, (table.label, n)
    squares = frozenset(table.mul[x][x] for x in table.elements)
    assert table.generated(squares) in table.normal, table.label
    return sum(states.values())


def check_prime_and_coprime_orders(table):
    order = len(table.elements)
    primes = tuple(int(p) for p in prime_divisors(order))
    for subgroup in table.subgroups:
        size = len(subgroup)
        if size in primes and order // size < size:
            assert subgroup in table.normal, (table.label, sorted(subgroup))
        if primes and size == primes[0] and subgroup in table.normal:
            assert subgroup <= table.central, (table.label, sorted(subgroup))
        if subgroup in table.normal and gcd(size, order // size) == 1:
            same_order = {h for h in table.subgroups if len(h) == size}
            assert same_order == {subgroup}, (table.label, sorted(subgroup))


def check_homomorphism_kernels(group, table, catalogue):
    # A homomorphism has the same kernel when restricted to its image.
    # GQuotients enumerates epimorphisms to each image type up to target
    # automorphisms, which preserve the kernel.
    elements = tuple(group.AsList())
    kernels = set()
    for size in divisors(len(elements)):
        for target in catalogue[int(size)]:
            for mapping in group.GQuotients(target):
                images = tuple(mapping.Image(x) for x in elements)
                assert len(set(images)) == int(size), table.label
                kernel = frozenset(
                    i for i, image in enumerate(images) if image == target.One()
                )
                assert kernel in table.normal, (table.label, sorted(kernel))
                kernels.add(kernel)
    assert kernels == table.normal, table.label


def sweep_small_groups():
    catalogue = {}
    for order in range(1, LIMIT + 1):
        assert libgap.SmallGroupsAvailable(order) == libgap.true, order
        count = int(libgap.NumberSmallGroups(order))
        assert count > 0, order
        catalogue[order] = [libgap.SmallGroup(order, i) for i in range(1, count + 1)]

    rejected_commuting = rejected_representatives = False
    subset_count = 0
    for order, groups in catalogue.items():
        for number, group in enumerate(groups, 1):
            table = GroupTable(group, order, number)
            commuting, representatives = check_subgroups(table)
            rejected_commuting |= commuting
            rejected_representatives |= representatives
            subset_count += check_generated_subgroups(table)
            check_prime_and_coprime_orders(table)
            check_homomorphism_kernels(group, table, catalogue)
    assert rejected_commuting and rejected_representatives
    count = sum(map(len, catalogue.values()))
    return f"all {count} Small Groups Library groups of orders 1–{LIMIT}", subset_count


def compose(left, right):
    # Sage permutation multiplication acts left to right.
    return right * left


def conjugate(g, x):
    return compose(g, compose(x, g.inverse()))


def generated(group, *elements):
    return frozenset(group.subgroup(elements))


def normal_subgroups(group):
    return {frozenset(h) for h in group.subgroups() if h.is_normal(group)}


def klein_four_cases():
    group = SymmetricGroup(4)
    identity = group.one()
    a = group("(1,2)(3,4)")
    b = group("(1,3)(2,4)")
    c = group("(1,4)(2,3)")
    klein = frozenset({identity, a, b, c})
    assert klein in normal_subgroups(group)
    report(EXERCISE + "06", "the four listed elements form a normal subgroup V of S4")

    classes = {frozenset(conjugate(g, x) for g in group) for x in (identity, a)}
    assert classes == {frozenset({identity}), frozenset({a, b, c})}
    for x in group:
        assert {conjugate(g, x) for g in group} == {
            y for y in group if y.cycle_type() == x.cycle_type()
        }
    assert {x for x in group if list(x.cycle_type()) == [2, 2]} == {a, b, c}
    assert {x(1) for x in (a, b, c)} == {2, 3, 4}
    swap = group("(1,2)")
    cycle = group("(1,2,3,4)")
    assert generated(group, swap, cycle) == frozenset(group)
    assert generated(group, a, b) == klein and compose(a, b) == c
    assert conjugate(swap, a) == group("(2,1)(3,4)") == a
    assert conjugate(swap, b) == group("(2,3)(1,4)") == c
    assert conjugate(cycle, a) == group("(2,3)(4,1)") == c
    assert conjugate(cycle, b) == group("(2,4)(3,1)") == b
    report(EXERCISE + "06.solution", "S4 classes by cycle type, the listed identity and double-transposition classes, three partners of 1, both generating sets, the product of the V generators, all four stated conjugations, and normality of V")


def alternating_five_cases():
    group = AlternatingGroup(5)
    sizes = [len(cls) for cls in group.conjugacy_classes()]
    assert sorted(sizes) == [1, 12, 12, 15, 20]
    assert normal_subgroups(group) == {frozenset({group.one()}), frozenset(group)}
    report(EXERCISE + "08", "A5 conjugacy class sizes 1, 15, 20, 12, 12 and its two listed normal subgroups")

    assert group.order() == 60
    nonidentity_sizes = (15, 20, 12, 12)
    assert sorted(nonidentity_sizes) == sorted(size for size in sizes if size != 1)
    sums = [
        1 + sum(choice) for length in range(5)
        for choice in combinations(nonidentity_sizes, length)
    ]
    frequencies = Counter(sums)
    assert len(sums) == 16 and max(frequencies.values()) == 2
    assert {total for total, count in frequencies.items() if count == 2} == {13, 28, 33, 48}
    assert sorted(set(sums)) == [1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60]
    factors = list(divisors(60))
    assert factors == [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]
    assert set(sums).intersection(factors) == {1, 60}
    report(EXERCISE + "08.solution", "order 60 of A5, all 16 class selections and the stated distinct sums, all divisors of 60, their intersection {1, 60}, and the two normal subgroups")


def dihedral(n):
    group = DihedralGroup(n)
    r = group(tuple(range(1, n + 1)))
    s = next(x for x in group if all(x(i + 1) == (-i) % n + 1 for i in range(n)))
    assert r.order() == n and s.order() == 2 and conjugate(s, r) == r.inverse()
    assert group.order() == 2 * n and generated(group, r, s) == frozenset(group)
    return group, r, s


def square_cases(sweep, subset_count):
    s4 = SymmetricGroup(4)
    a4 = frozenset(x for x in s4 if x.sign() == 1)
    assert a4 == frozenset(s4(x) for x in AlternatingGroup(4))
    squares_s4 = {x**2 for x in s4}
    assert generated(s4, *squares_s4) == a4

    d4, r, s = dihedral(4)
    identity = d4.one()
    reflections = {compose(r**j, s) for j in range(4)}
    squares_d4 = {x**2 for x in d4}
    involutions = {x for x in d4 if x.order() == 2}
    assert generated(d4, *squares_d4) == generated(d4, r**2)
    assert generated(d4, *involutions) == frozenset(d4)
    report(EXERCISE + "10", f"{sweep}: (a) all {subset_count} invariant subsets and (b) every element-order set and the squares; (c) the three generated subgroups in S4 and D4")

    transpositions = {x for x in s4 if list(x.cycle_type()) == [2, 1, 1]}
    double_swaps = {x for x in s4 if list(x.cycle_type()) == [2, 2]}
    three_cycles = {x for x in s4 if list(x.cycle_type()) == [3, 1]}
    four_cycles = {x for x in s4 if list(x.cycle_type()) == [4]}
    assert {x**2 for x in transpositions | double_swaps} == {s4.one()}
    assert len(three_cycles) == 8 and len(double_swaps) == 3
    for x in three_cycles:
        a, b, c = x.cycle_tuples()[0]
        assert x**2 == s4((a, c, b)) and x.inverse()**2 == x
    assert {x**2 for x in four_cycles} == double_swaps
    assert s4("(1,3,2,4)")**2 == s4("(1,2)(3,4)")
    assert s4("(1,2,3,4)")**2 == s4("(1,3)(2,4)")
    assert s4("(1,2,4,3)")**2 == s4("(1,4)(2,3)")
    assert squares_s4 == {s4.one()} | three_cycles | double_swaps == a4

    assert len(reflections) == 4
    assert [(r**j)**2 for j in range(4)] == [identity, r**2, identity, r**2]
    assert {x**2 for x in reflections} == {identity}
    assert squares_d4 == {identity, r**2}
    rs = compose(r, s)
    assert involutions == {r**2} | reflections and {s, rs} <= involutions
    assert compose(rs, s) == r
    report(EXERCISE + "10.solution", "S4 squares by cycle type, counts of 3-cycles and double transpositions, all three named square identities and A4 as the square subgroup; all D4 rotation and reflection squares, its five involutions, (rs)s = r, and both generated subgroups")


def rotation_and_affine_cases():
    for n in range(3, LIMIT // 2 + 1):
        group, r, _ = dihedral(n)
        rotations = generated(group, r)
        assert {frozenset(h) for h in group.subgroups() if frozenset(h) <= rotations} <= normal_subgroups(group)
    scaling = matrix(QQ, [[2, 0], [0, 1]])
    assert scaling * vector(QQ, [1, 1]) == vector(QQ, [2, 1])
    # For this diagonal rational matrix, the order is the lcm of the
    # diagonal entries' multiplicative orders, and is infinite if either is.
    assert QQbar(scaling[0, 0]).multiplicative_order() == Infinity
    report(EXERCISE + "13", "all rotation subgroups of D3 through D12; infinite order of the named rational scaling q ↦ 2q, computed from its diagonal eigenvalue")
    report(EXERCISE + "13.solution", "infinite order of m_2 from the exact multiplicative order of its rational eigenvalue 2")


def shift_witness():
    # A transposition fixes every integer off its two-point support.
    swap = {ZZ(0): ZZ(1), ZZ(1): ZZ(0)}
    assert set(swap) == {0, 1} and swap[0] == 1 and swap[1] == 0
    assert all(n >= 0 for n in swap)
    # The only possible preimage of this transposition under conjugation
    # by the shift is its conjugate by the inverse shift.
    assert swap.get(ZZ(-1) + 1, ZZ(-1) + 1) - 1 == 0
    report(EXERCISE + "14.solution", "the transposition (0 1) has nonnegative support and moves 0; its inverse-shift conjugate sends −1 to 0, excluding the transposition from the conjugate subgroup")


def dihedral_normal_cases():
    explicit_rotation_exponents = {3: (3, 1), 4: (4, 2, 1), 5: (5, 1), 6: (6, 3, 2, 1)}
    counts = {3: 3, 4: 6, 5: 3, 6: 7}
    divisor_counts = {3: 2, 4: 3, 5: 2, 6: 4}
    for n in range(3, LIMIT // 2 + 1):
        group, r, s = dihedral(n)
        whole = frozenset(group)
        rotations = generated(group, r)
        actual = normal_subgroups(group)
        rotation_subgroups = {generated(group, r**m) for m in divisors(n)}
        assert rotation_subgroups == {
            frozenset(h) for h in group.subgroups() if frozenset(h) <= rotations
        }
        assert len(rotation_subgroups) == len(divisors(n))
        expected = rotation_subgroups | {whole}
        if n % 2 == 0:
            rs = compose(r, s)
            even = generated(group, r**2, s)
            odd = generated(group, r**2, rs)
            assert len(even) == len(odd) == n and len(whole) // n == 2
            assert even == {r**(2*i) for i in range(n // 2)} | {
                compose(r**(2*i), s) for i in range(n // 2)
            }
            assert even != odd and not even <= rotations and not odd <= rotations
            expected.update((even, odd))
        assert actual == expected and len(actual) == len(divisors(n)) + (1 if n % 2 else 3)
        if n in explicit_rotation_exponents:
            listed = {generated(group, r**m) for m in explicit_rotation_exponents[n]} | {whole}
            if n % 2 == 0:
                listed.update((even, odd))
            assert actual == listed and len(actual) == counts[n]
            assert len(divisors(n)) == divisor_counts[n]

        centre = frozenset(group.center())
        assert centre == (generated(group, r**(n // 2)) if n % 2 == 0 else {group.one()})
    report(EXERCISE + "18", "all normal subgroups in D3, D4, D5 and D6, and the divisor-count formula in D3 through D12")
    report(EXERCISE + "18.solution", "the four stated normal-subgroup lists, counts 3, 6, 3, 7 and divisor counts 2, 3, 2, 4; rotation-subgroup lists, normal-subgroup counts, even-case subgroup sizes and indices, and centres in D3 through D12")


def smallest_prime_example():
    s3 = SymmetricGroup(3)
    a3 = generated(s3, s3("(1,2,3)"))
    assert a3 == frozenset(s3(x) for x in AlternatingGroup(3))
    assert a3 in normal_subgroups(s3) and len(a3) == 3 and is_prime(len(a3))
    assert s3.order() == 6 and list(prime_divisors(6)) == [2, 3]
    cycle, swap = s3("(1,2,3)"), s3("(1,2)")
    assert cycle in a3 and compose(cycle, swap) != compose(swap, cycle)
    report(EXERCISE + "19.solution", "A3 normal of prime order 3 in S3 of order 6, smallest prime divisor 2, and noncommutation of (1 2 3) with (1 2)")


def coprime_order_example():
    a4 = AlternatingGroup(4)
    klein = frozenset(a4(x) for x in ("()", "(1,2)(3,4)", "(1,3)(2,4)", "(1,4)(2,3)"))
    assert len(klein) == 4 and a4.order() // len(klein) == 3 and gcd(4, 3) == 1
    assert klein in normal_subgroups(a4)
    assert {frozenset(h) for h in a4.subgroups() if h.order() == 4} == {klein}
    report(EXERCISE + "20.solution", "V4 normal of order 4 and index 3 in A4 and the only subgroup of order 4")


def main():
    sweep, subset_count = sweep_small_groups()
    report("grp.cosets.normal-subgroup", f"{sweep}: all subgroups, seven conditions including both coset-family directions, and the conditional coset-product formula")
    report(EXERCISE + "04", f"{sweep}: all subgroups and conjugators for the two inclusions and the implication from condition 2 to condition 1")
    report(EXERCISE + "05", f"{sweep}: all subgroups and coset representatives for the proposed implication and failures of both discarded lines")
    klein_four_cases()
    alternating_five_cases()
    square_cases(sweep, subset_count)
    report(EXERCISE + "11", f"{sweep}: all subgroups and representative pairs for mixed coset equality and the coset-partition criterion")
    report(EXERCISE + "12", f"{sweep}: all order-p subgroups for primes p with |G|/p < p")
    rotation_and_affine_cases()
    report(EXERCISE + "14", f"{sweep}: all subgroups and conjugators for the finite obstruction in part (b), with no strict conjugate containment")
    shift_witness()
    report(EXERCISE + "17", f"{sweep}: all homomorphism kernels via epimorphisms to every possible image type up to target automorphisms, and all left-coset actions and their kernels for normal and nonnormal subgroups")
    dihedral_normal_cases()
    report(EXERCISE + "19", f"{sweep}: all normal subgroups of order equal to the smallest prime divisor, checked for centrality")
    smallest_prime_example()
    report(EXERCISE + "20", f"{sweep}: all normal subgroups with coprime order and index, compared with every subgroup of the same order")
    coprime_order_example()


if __name__ == "__main__":
    main()
