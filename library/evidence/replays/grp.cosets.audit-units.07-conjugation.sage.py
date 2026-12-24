from sage.all import *

from collections import Counter
from itertools import combinations, product
from sage.libs.gap.libgap import libgap


LIMIT = 24
EXERCISE = "x.grp.cosets.conjugation."


class GroupTable:
    """Small Groups Library operations tabulated for exhaustive iteration."""

    def __init__(self, group, order, number):
        self.label = (order, number)
        self.elements = range(order)
        elements = tuple(group.AsList())
        assert len(elements) == order, self.label
        positions = {x: i for i, x in enumerate(elements)}
        self.identity = positions[group.One()]
        self.mul = tuple(tuple(positions[x * y] for y in elements) for x in elements)
        self.inv = tuple(positions[x.Inverse()] for x in elements)
        self.orders = tuple(int(x.Order()) for x in elements)
        self.subgroups = {
            frozenset(positions[x] for x in h.AsList())
            for h in libgap.AllSubgroups(group)
        }
        self.whole = frozenset(self.elements)
        self.conjugation = tuple(
            tuple(self.mul[self.mul[g][x]][self.inv[g]] for x in self.elements)
            for g in self.elements
        )

    def image(self, g, subset):
        return frozenset(self.conjugation[g][x] for x in subset)

    def left_coset(self, x, subgroup):
        return frozenset(self.mul[x][h] for h in subgroup)

    def right_coset(self, subgroup, x):
        return frozenset(self.mul[h][x] for h in subgroup)

    def set_product(self, left, right):
        return frozenset(self.mul[x][y] for x in left for y in right)

    def powers(self, x, start, stop):
        current = self.identity
        base = x if start == 0 else self.inv[x]
        for _ in range(stop):
            yield current
            current = self.mul[current][base]


def check_elements(table):
    elements = table.elements
    classes = tuple(
        frozenset(table.conjugation[g][x] for g in elements) for x in elements
    )
    centralizers = tuple(
        frozenset(g for g in elements if table.mul[g][x] == table.mul[x][g])
        for x in elements
    )
    roots = tuple(frozenset(z for z in elements if table.mul[z][z] == x) for x in elements)

    for x in elements:
        # Reflexivity, symmetry and transitivity (the latter two together:
        # y in the class of x implies that their full classes coincide).
        assert x in classes[x], (table.label, x)
        assert all(classes[y] == classes[x] for y in classes[x]), (table.label, x)
        assert len(elements) % len(classes[x]) == 0, (table.label, x)
        for g in elements:
            y = table.conjugation[g][x]
            assert centralizers[y] == table.image(g, centralizers[x]), (table.label, g, x)
            assert len(roots[y]) == len(roots[x]), (table.label, g, x)

            # A complete residue cycle in each direction covers all positive
            # and negative exponents because both elements have the same order.
            n = table.orders[x]
            assert table.orders[y] == n, (table.label, g, x)
            for direction in (0, -1):
                powers_x = tuple(table.powers(x, direction, n + 1))
                powers_y = tuple(table.powers(y, direction, n + 1))
                assert powers_x[-1] == powers_y[-1] == table.identity, (table.label, g, x)
                assert powers_y == tuple(table.conjugation[g][p] for p in powers_x), (
                    table.label, g, x, direction
                )
                if direction == 0:
                    gx, gi = table.mul[g][x], table.inv[g]
                    for current, following, current_y, following_y in zip(
                        powers_x, powers_x[1:], powers_y, powers_y[1:]
                    ):
                        assert table.mul[current_y][y] == following_y, (table.label, g, x)
                        assert table.mul[table.mul[g][current]][gi] == current_y, (
                            table.label, g, x
                        )
                        assert table.mul[table.mul[table.mul[g][current]][x]][gi] == (
                            table.mul[table.mul[g][following]][gi]
                        ) == following_y, (table.label, g, x)
                    for t, power in enumerate(powers_x[:-1]):
                        if y == power:
                            assert pow(t, table.orders[g], n) == 1 % n, (table.label, g, x, t)
                    if table.orders[g] == 3 and n == 5:
                        assert y != powers_x[2], (table.label, g, x)
        if len(elements) % 2:
            assert (table.inv[x] in classes[x]) == (x == table.identity), (table.label, x)
    if len(elements) % 2:
        assert len(set(classes)) % 2 == 1, table.label
    return classes, centralizers


def check_subgroups(table, classes, centralizers):
    elements = table.elements
    subgroup_sizes = Counter(map(len, table.subgroups))
    escapes = False
    splits = False
    images = {}
    for h in table.subgroups:
        conjugates = tuple(table.image(g, h) for g in elements)
        images[h] = conjugates
        normalizer = frozenset(g for g in elements if conjugates[g] == h)
        assert normalizer in table.subgroups and h <= normalizer, (table.label, h)
        n_cosets = tuple(table.left_coset(g, normalizer) for g in elements)
        assert len(set(conjugates)) == len(set(n_cosets)) == len(elements) // len(normalizer), (
            table.label, h
        )
        for x, y in product(elements, repeat=2):
            assert (conjugates[x] == conjugates[y]) == (
                table.mul[table.inv[y]][x] in normalizer
            ) == (n_cosets[x] == n_cosets[y]), (table.label, h, x, y)
        if subgroup_sizes[len(h)] == 1:
            assert all(image == h for image in conjugates), (table.label, h)

        right_cosets = {table.right_coset(h, g) for g in elements}
        for g in elements:
            assert (table.left_coset(g, h) in right_cosets) == (conjugates[g] == h), (
                table.label, h, g
            )
        for x in h:
            smaller = frozenset(table.conjugation[g][x] for g in h)
            larger = classes[x]
            assert smaller <= larger & h, (table.label, h, x)
            escapes |= not larger <= h
            splits |= smaller != larger & h
            assert (smaller == larger) == (table.set_product(h, centralizers[x]) == table.whole), (
                table.label, h, x
            )

    products = {(h, k): table.set_product(h, k) for h, k in product(table.subgroups, repeat=2)}
    for (h, k), hk in products.items():
        kh = products[k, h]
        for g in elements:
            gh, gk = images[h][g], images[k][g]
            conjugated_product = products[gh, gk]
            assert table.image(g, hk) == conjugated_product, (table.label, h, k, g)
            if hk in table.subgroups:
                assert conjugated_product in table.subgroups, (table.label, h, k, g)
            assert (hk == kh) == (conjugated_product == products[gk, gh]), (
                table.label, h, k, g
            )
    return escapes, splits


def sweep_small_groups():
    escape_found = False
    split_found = False
    count = 0
    for order in range(1, LIMIT + 1):
        assert libgap.SmallGroupsAvailable(order) == libgap.true, order
        number_of_groups = int(libgap.NumberSmallGroups(order))
        assert number_of_groups > 0, order
        for number in range(1, number_of_groups + 1):
            table = GroupTable(libgap.SmallGroup(order, number), order, number)
            classes, centralizers = check_elements(table)
            escapes, splits = check_subgroups(table, classes, centralizers)
            escape_found |= escapes
            split_found |= splits
            count += 1
    assert escape_found and split_found
    assert count == 74
    return f"all {count} Small Groups Library groups of orders 1 through {LIMIT}"


def compose(left, right):
    # Sage's permutation group products act left first. The lesson acts right first.
    return right * left


def conjugate(g, subset):
    return frozenset(compose(compose(g, x), ~g) for x in subset)


def conjugacy_class(elements, x):
    return frozenset(next(iter(conjugate(g, (x,)))) for g in elements)


def set_product(left, right):
    return frozenset(compose(x, y) for x in left for y in right)


def is_subgroup(subset, identity):
    return identity in subset and set_product(subset, {~x for x in subset}) == subset


def centralizer(elements, x):
    return frozenset(g for g in elements if compose(g, x) == compose(x, g))


def alternating_group_inside(group):
    return frozenset(g for g in group if g.sign() == 1)


def check_conjugate_subset(s3):
    identity = s3.one()
    transpositions = {s3("(1,2)"), s3("(1,3)"), s3("(2,3)")}
    h = frozenset({identity, s3("(1,2)")})
    family = {conjugate(g, h) for g in s3}
    union = frozenset().union(*family)
    assert family == {frozenset({identity, t}) for t in transpositions}
    assert len(family) == 3 and all(is_subgroup(k, identity) for k in family)
    assert union == transpositions | {identity} and len(union) == 4
    assert not is_subgroup(union, identity)


def check_s4_classes(s4):
    a4 = alternating_group_inside(s4)
    h = s4("(1,2,3)")
    s4_class = conjugacy_class(s4, h)
    a4_class = conjugacy_class(a4, h)
    c = centralizer(s4, h)
    assert s4_class == {s4([(i, j, k)]) for i, j, k in product(range(1, 5), repeat=3)
                        if i < j and i < k and j != k}
    assert len(s4_class) == 8 and len(a4_class) == 4 and a4_class != s4_class
    assert c == {s4.one(), h, s4("(1,3,2)")} and c <= a4
    assert set_product(a4, c) == a4 != frozenset(s4)

    h = s4("(1,2)(3,4)")
    expected = {s4("(1,2)(3,4)"), s4("(1,3)(2,4)"), s4("(1,4)(2,3)")}
    assert conjugacy_class(s4, h) == conjugacy_class(a4, h) == expected
    c = centralizer(s4, h)
    t = s4("(1,2)")
    assert t in c and t.sign() == -1
    assert a4 | set_product(a4, {t}) == set_product(a4, c) == frozenset(s4)


def check_index_two_splitting(group, subgroup):
    whole = frozenset(group)
    outside = whole - subgroup
    assert len(whole) == 2 * len(subgroup)
    for g in group:
        expected_coset = subgroup if g in subgroup else outside
        assert set_product({g}, subgroup) == set_product(subgroup, {g}) == expected_coset
        assert conjugate(g, subgroup) == subgroup
    for h in subgroup:
        c = centralizer(group, h)
        h_class = conjugacy_class(subgroup, h)
        g_class = conjugacy_class(group, h)
        assert set_product(subgroup, c) == (subgroup if c <= subgroup else whole)
        assert len(g_class) == (2 if c <= subgroup else 1) * len(h_class)
        for g in outside:
            gh = next(iter(conjugate(g, (h,))))
            second = conjugacy_class(subgroup, gh)
            assert g_class == h_class | second and len(h_class) == len(second)
            assert second == h_class or second.isdisjoint(h_class)
            assert (second != h_class) == (c <= subgroup)


def check_06_solution(s3, s4):
    transpositions = {s3("(1,2)"), s3("(1,3)"), s3("(2,3)")}
    h = s3("(1,2)")
    subgroup = {s3.one(), h}
    assert is_subgroup(subgroup, s3.one())
    assert conjugacy_class(s3, h) == transpositions
    assert len(transpositions - subgroup) == 2

    h = s3("(1,2,3)")
    a3 = alternating_group_inside(s3)
    assert all(compose(x, y) == compose(y, x) for x, y in product(a3, repeat=2))
    assert conjugacy_class(a3, h) == {h}
    assert conjugacy_class(s3, h) & a3 == {h, s3("(1,3,2)")}

    check_s4_classes(s4)
    check_index_two_splitting(s3, a3)
    check_index_two_splitting(s4, alternating_group_inside(s4))
    for n in (5, 6):
        group = DihedralGroup(n)
        r = group(tuple(range(1, n + 1)))
        check_index_two_splitting(group, frozenset(r**k for k in range(n)))


def check_dihedral():
    for n in range(3, LIMIT // 2 + 1):
        group = DihedralGroup(n)
        assert group.order() == 2 * n
        r = group(tuple(range(1, n + 1)))
        rotations = frozenset(r**k for k in range(n))
        assert len(rotations) == n and is_subgroup(rotations, group.one())
        assert all(conjugate(g, rotations) == rotations for g in group)


def check_d4_subgroups():
    group = DihedralGroup(4)
    r = group("(1,2,3,4)")
    s = group("(2,4)")
    e = group.one()
    rotations = frozenset(r**k for k in range(4))
    first = frozenset({e, r**2, s, compose(r**2, s)})
    second = frozenset({e, r**2, compose(r, s), compose(r**3, s)})
    order_four = {
        frozenset(elements) for elements in combinations(group, 4)
        if is_subgroup(frozenset(elements), e)
    }
    assert order_four == {rotations, first, second}
    assert len(order_four) == 3
    assert r.order() == 4 and all(x.order() == 2 for x in frozenset(group) - rotations)
    assert all(x.order() != 4 for x in first | second)


def check_s3_cosets(s3):
    e = s3.one()
    t12, t13, t23 = (s3(c) for c in ("(1,2)", "(1,3)", "(2,3)"))
    c123, c132 = s3("(1,2,3)"), s3("(1,3,2)")
    h = frozenset({e, t12})
    assert is_subgroup(h, e)
    assert compose(t13, t12) == compose(t23, t13) == c123
    conjugated = conjugate(t13, h)
    assert conjugated == {e, s3("(3,2)")} == {e, t23}
    assert is_subgroup(conjugated, e)
    left = set_product({t13}, h)
    assert left == {t13, c123} == set_product(conjugated, {t13})
    right_cosets = {set_product(h, {g}) for g in s3}
    assert set_product(h, {t13}) == {t13, c132}
    assert set_product(h, {t23}) == {t23, c123}
    assert right_cosets == {h, frozenset({t13, c132}), frozenset({t23, c123})}
    assert left not in right_cosets


def check_square_roots(s4):
    x, y = s4("(1,2,3)"), s4("(2,3,4)")
    root_x, root_y = s4("(1,3,2)"), s4("(2,4,3)")
    g = s4("(1,2,3,4)")
    assert {z for z in s4 if z**2 == x} == {root_x}
    assert {z for z in s4 if z**2 == y} == {root_y}
    assert all(z**6 == s4.one() and z**2 != s4.one() and z**2 == ~z
               for z in (root_x, root_y))
    assert conjugate(g, (x, root_x)) == {y, root_y}
    assert conjugate(g, (x,)) == {y}
    assert conjugate(g, (root_x,)) == {root_y}
    assert {tuple(sorted(z.cycle_type())) for z in s4} == {
        (1, 1, 1, 1), (1, 1, 2), (1, 3), (4,), (2, 2)
    }
    assert {z.order() for z in s4} == {1, 2, 3, 4}


def affine(s7, multiplier, translation):
    return s7([(multiplier * q + translation) % 7 + 1 for q in range(7)])


def check_affine_maps():
    s7 = SymmetricGroup(7)
    a, x = affine(s7, 2, 0), affine(s7, 1, 1)
    assert ~a == affine(s7, 4, 0)
    assert 2 * 4 == 8 and 8 % 7 == 1
    assert conjugate(a, (x,)) == {affine(s7, 8, 2)} == {affine(s7, 1, 2)} == {x**2}
    assert a.order() == Zmod(7)(2).multiplicative_order() == 3 and x.order() == 7
    assert 2**3 == 8 and 8 % 5 == 3 and 8 % 7 == 1

    group = PermutationGroup([a, x])
    assert frozenset(group) == {affine(s7, m, b) for m in (1, 2, 4) for b in range(7)}
    assert group.order() == 21
    return s7, group, x


def check_affine_classes(s7, group, x):
    e = group.one()
    residues = frozenset({x, x**2, x**4})
    nonresidues = frozenset({x**3, x**5, x**6})
    multiplier_two = frozenset(affine(s7, 2, b) for b in range(7))
    multiplier_four = frozenset(affine(s7, 4, b) for b in range(7))
    classes = {conjugacy_class(group, g) for g in group}
    assert classes == {frozenset({e}), residues, nonresidues, multiplier_two, multiplier_four}
    assert len(classes) == 5 and sorted(map(len, classes)) == [1, 3, 3, 7, 7]
    assert frozenset(~g for g in residues) == {x**6, x**5, x**3} == nonresidues
    assert frozenset(~g for g in multiplier_two) == multiplier_four
    assert (2 * 4) % 7 == 1
    for g in group:
        assert (~g in conjugacy_class(group, g)) == (g == e)


def check_s3_products(s3):
    e = s3.one()
    h, k = frozenset({e, s3("(1,2)")}), frozenset({e, s3("(1,3)")})
    g = s3("(2,3)")
    assert is_subgroup(h, e) and is_subgroup(k, e)
    hk, kh = set_product(h, k), set_product(k, h)
    assert conjugate(g, h) == k and conjugate(g, k) == h
    assert conjugate(g, hk) == kh and conjugate(g, kh) == hk and hk != kh
    assert len(hk) == len(kh) == 4
    assert not is_subgroup(hk, e) and not is_subgroup(kh, e)


def report(atom, cases):
    print(f"{atom}: {cases}", flush=True)


def exercise(number, cases):
    report(EXERCISE + number, cases)


def main():
    s3, s4 = SymmetricGroup(3), SymmetricGroup(4)
    assert compose(s3("(1,3)"), s3("(1,2)")) == s3("(1,2,3)")
    groups = sweep_small_groups()
    report("grp.cosets.conjugate", f"{groups}, conjugacy equivalence and classes for every element, "
           "inclusion of every subgroup class in its ambient class, and existence of strict inclusion")
    check_conjugate_subset(s3)
    report("grp.cosets.conjugate-subset", "S3, all conjugates of {e,(1 2)}, the three stated subgroups "
           "and their four-element union, which fails the subgroup test")
    exercise("03", f"{groups}, every ordered pair (g,x), all exponent residues in both directions "
             "including zero, and every induction-step equality through the missing expression")
    exercise("04", f"{groups}, every subgroup and every ordered pair (x,y) for both equivalences, "
             "the normalizer subgroup and containment, and the conjugate count and coset index")
    check_s4_classes(s4)
    exercise("06", f"{groups}, every subgroup and each of its elements for inclusion and the "
             "centralizer-product equivalence, both requested kinds of witnesses, and both named A4 in S4 tests")
    check_06_solution(s3, s4)
    exercise("06.solution", "S3 transposition and A3 3-cycle witnesses, both named A4 in S4 class "
             "and centralizer-product computations, and index-two splitting for all elements of A3, A4, "
             "and the rotation subgroups of D5 and D6 in their ambient groups")
    check_dihedral()
    check_d4_subgroups()
    exercise("12", f"{groups}, every uniquely sized subgroup and every conjugator, "
             "all conjugates of the rotations in D3 through D12, and the three order-four subgroups of D4")
    exercise("12.solution", "D4, complete order-four subgroup list, the cyclic rotation subgroup "
             "and the two stated noncyclic subgroups, and order two for all reflections")
    check_s3_cosets(s3)
    exercise("13", f"{groups}, every subgroup and every element for the left/right coset criterion, "
             "and the named S3 left coset, conjugate subgroup and right cosets")
    exercise("13.solution", "S3, the named permutation products and conjugate subgroup, the left coset "
             "and its expression as a right coset of the conjugate subgroup, and all three original right cosets")
    check_square_roots(s4)
    exercise("14", f"{groups}, every ordered pair (g,x) for centralizer transport and equal square-root counts, "
             "and all square roots of (1 2 3) and (2 3 4) in S4")
    exercise("14.solution", "S4, the two complete square-root sets, the two stated conjugations by "
             "(1 2 3 4), and all cycle types and element orders")
    exercise("15", f"{groups}, divisibility of every conjugacy class size by testing each element")
    s7, affine_group, x = check_affine_maps()
    for group in (s3, s4, AlternatingGroup(4), DihedralGroup(4), QuaternionGroup(), affine_group):
        assert all(group.order() % len(conjugacy_class(group, g)) == 0 for g in group)
    exercise("15.solution", "every conjugacy class in S3, S4, A4, D4, Q8 and the affine group of order 21 "
             "satisfies class-size divisibility")
    exercise("16", f"{groups}, every ordered pair (a,x) and every qualifying exponent residue modulo "
             "the order of x, exclusion of the order-3/order-5 case, and the two affine maps of Z/7 with "
             "their orders, conjugation and congruence")
    exercise("16.solution", "2 cubed modulo 5 and modulo 7, and all seven inputs of the affine maps "
             "of Z/7 for the stated inverse and conjugation, with both map orders")
    check_affine_classes(s7, affine_group, x)
    exercise("18", f"every odd-order group among {groups} checked by element for inverse conjugacy and "
             "by group for odd class count, plus the affine group of order 21 and its five classes")
    exercise("18.solution", "the affine group of order 21, the complete five-class list and its sizes, "
             "both inverse class pairs, and the inverse-conjugacy criterion for every element")
    check_s3_products(s3)
    exercise("19", f"{groups}, every ordered subgroup pair and every conjugator for product transport, "
             "the subgroup implication and the permutability equivalence, plus the stated S3 product and its conjugate")
    exercise("19.solution", "S3, the two conjugations exchanging the named subgroups and their products, "
             "and both four-element products failing the subgroup test")


if __name__ == "__main__":
    main()
