from sage.all import *

from itertools import product
from math import gcd

from sage.libs.gap.libgap import libgap


EXERCISE = "x.grp.cosets.dedekind-law."
LIMIT = 24


def report(atom, cases):
    print(f"{atom}: {cases}", flush=True)


class GroupTable:
    def __init__(self, group):
        self.elements = tuple(group.AsList())
        self.position = {element: i for i, element in enumerate(self.elements)}
        self.order = len(self.elements)
        self.whole = frozenset(range(self.order))
        self.one = self.subset(group.One())
        self.table = tuple(
            tuple(self.position[x * y] for y in self.elements)
            for x in self.elements
        )
        self.subgroups = {
            self.subset(*subgroup.AsList())
            for subgroup in libgap.AllSubgroups(group)
        }
        self.products = {}
        self.joins = {}

    def subset(self, *elements):
        return frozenset(self.position[element] for element in elements)

    def generated(self, *generators):
        return self.subset(*libgap.Group(list(generators)).AsList())

    def multiply(self, left, right):
        pair = (left, right)
        if pair not in self.products:
            self.products[pair] = frozenset(self.table[x][y] for x in left for y in right)
        return self.products[pair]

    def join(self, left, right):
        combined = left | right
        if combined not in self.joins:
            self.joins[combined] = frozenset.intersection(
                *(subgroup for subgroup in self.subgroups if combined <= subgroup)
            )
        return self.joins[combined]

    def permuting(self):
        return all([
            self.multiply(h, k) == self.multiply(k, h)
            for h, k in product(self.subgroups, repeat=2)
        ])

    def modular(self):
        # Compute both sides for every triple, including in nonmodular groups.
        return all([
            self.join(h, k & l) == self.join(h, k) & l
            for h, l in product(self.subgroups, repeat=2) if h <= l
            for k in self.subgroups
        ])

    def covers(self, lower, upper):
        return lower < upper and not any(
            lower < middle < upper for middle in self.subgroups
        )

    def maximal_chain_lengths(self):
        lengths = {self.one: {0}}
        for upper in sorted(self.subgroups - {self.one}, key=len):
            lengths[upper] = {
                length + 1
                for lower, lower_lengths in lengths.items() if self.covers(lower, upper)
                for length in lower_lengths
            }
        return lengths[self.whole]


def perm(degree, *cycles):
    # GAP multiplies permutations as right actions. Store inverse images so
    # a product a*b encodes the lesson's composition applying b before a.
    images = list(range(1, degree + 1))
    for cycle in cycles:
        for index, point in enumerate(cycle):
            images[point - 1] = cycle[index - 1]
    return libgap.PermList(images)


def image(point, permutation):
    return int(libgap.OnPoints(point, permutation.Inverse()))


def check_index_comparison():
    s4 = GroupTable(libgap.SymmetricGroup(4))
    r, s = perm(4, (1, 2, 3, 4)), perm(4, (1, 3))
    h, l = s4.generated(s), s4.generated(r, s)
    k = s4.subset(*(x for x in s4.elements if image(1, x) == 1))
    assert {image(1, s4.elements[x]) for x in l} == {1, 2, 3, 4}
    hk, lk = s4.multiply(h, k), s4.multiply(l, k)
    middle = hk & l
    assert hk not in s4.subgroups and middle in s4.subgroups
    assert h <= middle <= l and h & k <= k & l
    assert len(middle) == 2 * len(h)
    assert len(k & l) == 2 * len(h & k)
    assert len(l) == 2 * len(middle)
    assert lk == s4.whole and len(lk) == 24 and len(hk) == 12
    assert QQ(len(lk)) / len(hk) == QQ(len(l)) / len(middle) == 2
    report(
        "grp.cosets.index-splits-across-a-subgroup.proof-two-towers.comparison",
        "S4 Case 2 with square symmetry group L, H=<(1 3)> and K=Stab(1): "
        "orbit of 1 under L, HK not a subgroup, HK intersect L a subgroup, "
        "all three indices equal to 2, and LK=S4 with product sizes 24 and 12",
    )


def check_subset_exercise(group):
    for l in group.subgroups:
        for h, k in product(l, group.whole):
            # Both sides preserve unions in H and K. Singleton equality for
            # every pair therefore checks the equality for all subsets.
            assert (group.table[h][k] in l) == (k in l)

    # For arbitrary L only membership of h, k and hk matters to a singleton
    # test. Enumerate all traces of subsets L on these points containing h.
    # A larger H or K cannot fail unless one singleton pair already fails.
    witness = False
    for h, k in product(group.whole, repeat=2):
        hk = group.table[h][k]
        optional = {k, hk} - {h}
        for flags in product((False, True), repeat=len(optional)):
            l = {h} | {point for point, keep in zip(optional, flags) if keep}
            left = {hk} & l
            right = {hk} if k in l else set()
            assert (left != right) == ((hk in l) != (k in l))
            if left != right:
                assert l not in group.subgroups
                witness = True
    assert witness == (group.order > 1)


def check_factorisation_exercise(group):
    for h, k in product(group.subgroups, repeat=2):
        if h & k == group.one and group.multiply(h, k) == group.whole:
            for l in group.subgroups:
                if h <= l:
                    assert group.multiply(h, l & k) == l
                    assert h & (l & k) == group.one


def check_coprime_exercise(group):
    witness = False
    for n, h in product(group.subgroups, repeat=2):
        if gcd(group.order // len(h), len(n)) != 1:
            continue
        nh = group.multiply(n, h)
        if nh in group.subgroups:
            assert n <= h
        elif not n <= h:
            witness = True
    return witness


def sweep_small_groups():
    count = 0
    nontrivial_subset_witnesses = 0
    coprime_witness_groups = set()
    modular_count = 0
    for order in range(1, LIMIT + 1):
        assert libgap.SmallGroupsAvailable(order) == libgap.true
        for number in range(1, int(libgap.NumberSmallGroups(order)) + 1):
            count += 1
            group = libgap.SmallGroup(order, number)
            g = GroupTable(group)
            assert g.order == order
            check_subset_exercise(g)
            nontrivial_subset_witnesses += order > 1
            check_factorisation_exercise(g)
            if check_coprime_exercise(g):
                coprime_witness_groups.add((order, number))
            permuting, modular = g.permuting(), g.modular()
            if permuting:
                assert modular, (order, number)
            lengths = g.maximal_chain_lengths()
            if modular:
                modular_count += 1
                assert len(lengths) == 1, (order, number)
            if order < 8:
                assert modular, (order, number)
                if libgap.IsAbelian(group) == libgap.false:
                    assert not all(libgap.IsNormal(group, h) == libgap.true
                                   for h in libgap.AllSubgroups(group)), (order, number)

    assert count == 74 and nontrivial_subset_witnesses == 73
    assert (6, 1) in coprime_witness_groups and modular_count > 0
    return f"all {count} Small Groups Library groups of orders 1 through {LIMIT}"


def check_integer_witness():
    h, k, l = {ZZ(1)}, {ZZ(-1), ZZ(0)}, {ZZ(0), ZZ(1)}
    hk = {x + y for x, y in product(h, k)}
    assert hk == hk & l == {0, 1}
    assert k & l == {0}
    assert {x + y for x, y in product(h, k & l)} == {1}
    assert 1 + ZZ(-1) == 0 and 0 in l
    assert 0 - ZZ(1) == -1 and -1 not in l
    report(EXERCISE + "08.solution", "exact integer witness H={1}, K={-1,0}, L={0,1}: both sumsets, both intersections and the subtraction obstruction")


def check_s4_factorisation():
    s4 = GroupTable(libgap.SymmetricGroup(4))
    r, s = perm(4, (1, 2, 3, 4)), perm(4, (1, 3))
    c, d = s4.generated(perm(4, (1, 2, 3))), s4.generated(r, s)
    edges = {frozenset(edge) for edge in [(1, 2), (2, 3), (3, 4), (4, 1)]}
    square_symmetries = {
        x for x in s4.whole
        if {frozenset(image(point, s4.elements[x]) for point in edge) for edge in edges} == edges
    }
    assert d == square_symmetries and len(d) == 8
    assert c & d == s4.one and len(c) == 3
    assert s4.multiply(c, d) == s4.whole and s4.order == 3 * 8 == 24
    a4 = s4.subset(*libgap.AlternatingGroup(4).AsList())
    double_transpositions = [perm(4, (1, 3), (2, 4)), perm(4, (1, 2), (3, 4)),
                             perm(4, (1, 4), (2, 3))]
    v4 = s4.subset(libgap.SymmetricGroup(4).One(), *double_transpositions)
    assert v4 in s4.subgroups and v4 == a4 & d
    assert d - a4 == s4.subset(r, r.Inverse(), s, perm(4, (2, 4)))
    stabilizer = s4.subset(*(x for x in s4.elements if image(4, x) == 4))
    assert stabilizer & d == s4.generated(s) == s4.one | s4.subset(s)
    assert s4.multiply(c, v4) == a4 and len(a4) == 3 * 4 == 12
    assert s4.multiply(c, stabilizer & d) == stabilizer and len(stabilizer) == 3 * 2 == 6


def check_s3_coprime_witness(s3):
    a, b = perm(3, (1, 2)), perm(3, (1, 3))
    h, n = s3.generated(a), s3.generated(b)
    assert s3.order == 6 and len(n) == 2 and s3.order // len(h) == 3
    assert gcd(3, len(n)) == 1 and not n <= h
    assert b * a == perm(3, (1, 2, 3))
    nh = s3.multiply(n, h)
    assert nh == s3.one | s3.subset(a, b, b * a)
    assert len(nh) == 4 and 6 % len(nh) != 0 and nh not in s3.subgroups


def order_eight_groups():
    quaternion = libgap.QuaternionGroup(8)
    r, s = perm(4, (1, 2, 3, 4)), perm(4, (2, 4))
    dihedral = libgap.Group([r, s])
    groups = [
        libgap.CyclicGroup(8), libgap.AbelianGroup([4, 2]),
        libgap.AbelianGroup([2, 2, 2]), dihedral, quaternion,
    ]
    assert {int(libgap.IdGroup(g)[1]) for g in groups} == set(range(1, 6))
    assert all(int(libgap.Size(g)) == 8 for g in groups)
    return groups, r, s, quaternion


def check_permuting_examples(s3, groups, d4, r, s, quaternion):
    assert [g.permuting() for g in groups] == [True, True, True, False, True]
    assert [g.modular() for g in groups] == [True, True, True, False, True]

    i, j = quaternion.MinimalGeneratingSet()
    k, minus_one = i * j, i**2
    identity = quaternion.One()
    assert j**2 == k**2 == minus_one and int(minus_one.Order()) == 2
    assert int(libgap.Size(libgap.Centre(quaternion))) == 2
    q8 = groups[-1]
    assert q8.whole == q8.subset(identity, minus_one, i, minus_one * i,
                                 j, minus_one * j, k, minus_one * k)
    cyclic = [q8.generated(x) for x in (i, j, k)]
    center = q8.subset(identity, minus_one)
    assert q8.subgroups == {q8.one, center, *cyclic, q8.whole}
    for x in q8.elements:
        if x not in (identity, minus_one):
            assert int(x.Order()) == 4 and q8.generated(x) in cyclic
    for a, b in product(q8.subgroups, repeat=2):
        if a <= b or b <= a:
            assert q8.multiply(a, b) == q8.multiply(b, a) == a | b
        else:
            assert len(a) == len(b) == 4 and a & b == center and len(center) == 2
            assert q8.multiply(a, b) == q8.whole and q8.order == 4 * 4 // 2 == 8
            for x, y in product(a - center, b - center):
                assert q8.generated(q8.elements[x], q8.elements[y]) == q8.whole

    assert libgap.IsAbelian(quaternion) == libgap.false
    assert all(libgap.IsNormal(quaternion, h) == libgap.true
               for h in libgap.AllSubgroups(quaternion))

    h, k = d4.generated(s), d4.generated(s * r)
    assert d4.multiply(h, k) == d4.one | d4.subset(s, s * r, r)
    assert d4.multiply(k, h) == d4.one | d4.subset(s * r, s, r**3)
    assert d4.multiply(h, k) != d4.multiply(k, h)

    a, b = perm(3, (1, 2)), perm(3, (1, 3))
    c, inverse = perm(3, (1, 2, 3)), perm(3, (1, 3, 2))
    h, k = s3.generated(a), s3.generated(b)
    assert a * b == inverse and b * a == c
    assert s3.multiply(h, k) == s3.one | s3.subset(a, b, inverse)
    assert s3.multiply(k, h) == s3.one | s3.subset(a, b, c)
    assert s3.modular() and not s3.permuting()


def check_order_27_example():
    # The affine group generated by x -> x+1 and x -> 4*x on Z/9.
    translation = libgap.PermList([(x + 1) % 9 + 1 for x in range(9)])
    dilation = libgap.PermList([4 * x % 9 + 1 for x in range(9)])
    group = libgap.Group([translation, dilation])
    table = GroupTable(group)
    assert table.order == 27 and int(libgap.Exponent(group)) == 9
    assert libgap.IsAbelian(group) == libgap.false and table.permuting()
    assert libgap.IsNormal(group, libgap.Group([dilation])) == libgap.false


def check_chains(z12, q8, d4, s3, quaternion):
    a4 = GroupTable(libgap.AlternatingGroup(4))
    assert [g.maximal_chain_lengths() for g in (z12, q8, d4, a4, s3)] == [
        {3}, {3}, {3}, {2, 3}, {2},
    ]
    assert z12.order == a4.order == 12 and q8.order == d4.order == 8 and s3.order == 6
    cyclic_subgroups = {len(h): h for h in z12.subgroups}
    assert len(cyclic_subgroups) == len(z12.subgroups)
    assert set(cyclic_subgroups) == set(divisors(12))
    for orders in [(1, 2, 4, 12), (1, 3, 6, 12)]:
        assert all(z12.covers(cyclic_subgroups[a], cyclic_subgroups[b])
                   for a, b in zip(orders, orders[1:]))
    assert all(is_prime(len(b) // len(a)) for a, b in product(z12.subgroups, repeat=2)
               if z12.covers(a, b))

    i = quaternion.MinimalGeneratingSet()[0]
    minus_one = q8.subset(quaternion.One(), i**2)
    assert q8.covers(q8.one, minus_one)
    assert q8.covers(minus_one, q8.generated(i))
    assert q8.covers(q8.generated(i), q8.whole)
    assert all(minus_one <= h for h in q8.subgroups if len(h) == 4)
    assert all(any(h < k and len(k) == 4 for k in d4.subgroups)
               for h in d4.subgroups if len(h) == 2)

    h = a4.generated(perm(4, (1, 2), (3, 4)))
    k = a4.generated(perm(4, (1, 2, 3)))
    v4 = a4.generated(perm(4, (1, 2), (3, 4)), perm(4, (1, 3), (2, 4)))
    assert not any(len(subgroup) == 6 for subgroup in a4.subgroups)
    assert len(h) == 2 and len(k) == 3 and len(v4) == 4
    assert a4.covers(a4.one, k) and a4.covers(k, a4.whole)
    assert a4.covers(a4.one, h) and a4.covers(h, v4) and a4.covers(v4, a4.whole)
    assert k & v4 == a4.one and a4.join(h, k & v4) == h
    assert a4.join(h, k) == a4.whole and a4.join(h, k) & v4 == v4
    assert h != v4 and not a4.modular() and not d4.modular()
    for g in (z12, q8, s3):
        assert g.modular()
        assert g.maximal_chain_lengths() == {sum(power for _, power in factor(g.order))}


def main():
    check_index_comparison()
    sweep = sweep_small_groups()
    report(EXERCISE + "08", sweep + "; every subgroup L and every singleton pair for (a), equivalent to all subsets H and K; every singleton pair and membership trace of arbitrary L for (b), with witnesses in all 73 nontrivial groups")
    check_integer_witness()
    check_s4_factorisation()
    report(EXERCISE + "09", sweep + "; every exact subgroup factorisation and intermediate subgroup; named S4 factorisation, square symmetry group of order 8, and intersections with A4 and Stab(4)")
    report(EXERCISE + "09.solution", "S4: orders 3, 8 and 24, trivial C intersect D, full product CD, all even and odd elements of D, exact intersections with A4 and Stab(4), and product orders 12 and 6")
    s3 = GroupTable(libgap.SymmetricGroup(3))
    check_s3_coprime_witness(s3)
    report(EXERCISE + "10", sweep + "; every subgroup pair with coprime order and index, checking the implication for subgroup products and finding a counterexample without that hypothesis in S3")
    report(EXERCISE + "10.solution", "S3: index 3, order 2, coprimality, noncontainment, right-to-left product (1 3)(1 2)=(1 2 3), and the exact four-element non-subgroup NH in the group of order 6")

    named_groups, r, s, quaternion = order_eight_groups()
    groups = [GroupTable(group) for group in named_groups]
    d4, q8 = groups[-2:]
    check_permuting_examples(s3, groups, d4, r, s, quaternion)
    report(EXERCISE + "13", sweep + "; every subgroup pair for permutability and every triple H<=L and K for modularity; all five named order-8 types and the S3 counterexample to the converse")
    check_order_27_example()
    report(EXERCISE + "13.solution", "all five order-8 types for both properties; Q8 element and subgroup lists, orders, intersections, products and generation; both named D4 and S3 product sets and S3 modularity; Q8 nonabelian with every subgroup normal and all groups of order below 8 for minimality and modularity; the order-27 affine group is nonabelian of exponent 9, with permuting subgroups and a nonnormal subgroup")
    z12 = GroupTable(libgap.CyclicGroup(12))
    check_chains(z12, q8, d4, s3, quaternion)
    report(EXERCISE + "14", sweep + "; every triple H<=L and K for modularity and all maximal chains from the trivial subgroup to the whole group; lengths for Z/12, Q8, D4 and A4, with D4 refuting the converse")
    report(EXERCISE + "14.solution", "Z/12, Q8, D4, A4 and S3 maximal chain length sets; both named Z/12 chains and its divisor lattice covers, the named Q8 chain and containment, D4 containment and nonmodularity, both named A4 chains, orders, absence of an order-6 subgroup and the modularity witness; prime-factor counts for Z/12, Q8 and S3")


if __name__ == "__main__":
    main()
