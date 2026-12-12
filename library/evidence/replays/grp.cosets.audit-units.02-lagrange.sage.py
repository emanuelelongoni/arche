"""Finite case checks for the audited units of lesson 02-lagrange."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import isqrt

from sage.all import *

import itertools


MAX_ORDER = 24


def report(atom, cases):
    print(f"{atom}: {cases}", flush=True)


def exercise(number, cases, *, solution=False):
    suffix = ".solution" if solution else ""
    report(f"x.grp.cosets.lagrange.{number}{suffix}", cases)


@lru_cache(maxsize=None)
def small_groups(order):
    assert libgap.SmallGroupsAvailable(order) == libgap.true, order
    count = int(libgap.NumberSmallGroups(order))
    assert count > 0, order
    groups = tuple(libgap.SmallGroup(order, i) for i in range(1, count + 1))
    assert all(int(group.Size()) == order for group in groups), order
    return groups


@lru_cache(maxsize=None)
def group_data(order, index):
    group = small_groups(order)[index]
    elements = list(group.AsList())
    assert len(elements) == order
    orders = [int(element.Order()) for element in elements]
    identity = elements.index(group.One())
    subgroups = [
        frozenset(elements.index(element) for element in subgroup.AsList())
        for subgroup in libgap.AllSubgroups(group)
    ]
    assert len(set(subgroups)) == len(subgroups)
    assert all(identity in subgroup for subgroup in subgroups)
    return group, elements, orders, identity, subgroups


def catalogue(orders):
    for order in orders:
        for index in range(len(small_groups(order))):
            yield order, group_data(order, index)


def subgroup_orders(group):
    return {int(subgroup.Size()) for subgroup in libgap.AllSubgroups(group)}


def check_totient():
    # For p^a other than 2, phi(p^a) >= sqrt(p^a). The factor 2 can
    # cost sqrt(2), so phi(n) <= MAX_ORDER implies n <= 2 * MAX_ORDER**2.
    for n in range(1, 2 * MAX_ORDER**2 + 1):
        totient = euler_phi(n)
        if totient > MAX_ORDER:
            continue
        residues = Zmod(n)
        units = {a for a in residues if a.is_unit()}
        coprime = {residues(k) for k in range(1, n + 1) if gcd(k, n) == 1}
        assert units == coprime and len(units) == totient, n
        assert residues.one() in units
        assert all(a * (~a) == residues.one() and (~a) in units for a in units), n
        assert all(a * b in units for a, b in itertools.product(units, repeat=2)), n
        if n == 1:
            assert totient == 1
        if n == 12:
            assert totient == 4 and sorted(int(a) for a in units) == [1, 5, 7, 11]
        factors = list(factor(n))
        if len(factors) == 1:
            p, k = factors[0]
            assert totient == p**k - p**(k - 1), n
            assert len([j for j in range(1, n + 1) if j % p == 0]) == p**(k - 1), n
            if k == 1:
                assert totient == p - 1, n
    report(
        "grp.cosets.euler-phi",
        "phi(1)=1 and phi(12)=4 with representatives 1,5,7,11; coprimality, "
        "inverses, unit-group size and closure for every modulus with phi(n)<=24 "
        "(searched 1<=n<=1152), including prime and prime-power formulas and "
        "counts of multiples of p where applicable",
    )


def check_witnesses():
    klein_four = AbelianGroup([2, 2])
    assert klein_four.order() == 4 > 2
    assert all(2 % g.order() == 0 for g in klein_four)
    assert 2 % klein_four.order() != 0
    report(
        "grp.cosets.coprime-orders-meet-trivially.proof-element-orders.comparison",
        "V4 has order 4, every element order divides d=2, and 4 does not divide 2",
    )

    integers = FreeModule(ZZ, 1)
    even = integers.submodule([(2,)])
    assert integers((1,)) not in even and integers((2,)) in even
    assert even.index_in(integers) == 2
    # In the bases (1) and (2), multiplication by two has matrix [1].
    image = even.coordinate_vector(2 * integers.basis()[0])
    doubling = matrix(ZZ, [list(image)])
    assert doubling == identity_matrix(ZZ, 1)
    assert doubling * doubling.inverse() == identity_matrix(ZZ, 1)
    residues = Zmod(2)
    assert {int(r) for r in residues} == {0, 1}
    assert residues(2) == residues(0) and residues(1) != residues(0)
    report(
        "grp.cosets.false-proper-subgroup-is-smaller.witness",
        "2Z is proper (2 is in it and 1 is outside); doubling Z onto 2Z has invertible "
        "matrix [1] in their respective integer bases; index 2 and the even and odd "
        "cosets represented by residues 0 and 1 modulo 2",
    )


def check_fill_step_and_cosets():
    for order, (group, elements, orders, _, subgroups) in catalogue((4, 9)):
        p = isqrt(order)
        assert any(len(subgroup) == p for subgroup in subgroups)
        for g, g_order in zip(elements, orders):
            if g == group.One():
                continue
            assert g_order in (p, order)
            generator = g if g_order == p else g**p
            assert int(generator.Order()) == p
            cyclic = frozenset(elements.index(generator**k) for k in range(p))
            assert len(cyclic) == p and cyclic in subgroups
    exercise("03", "all Small Groups of orders 4 and 9; subgroup existence and the "
             "two generator branches for every nonidentity element")

    group = SymmetricGroup(3)
    h, g = group("(1,2)"), group("(1,3)")
    subgroup = group.subgroup([h])
    assert set(subgroup) == {group.one(), h}

    def compose(left, right):
        # Sage multiplies permutations left to right, the lesson right to left.
        composed = right * left
        assert all(composed(i) == left(right(i)) for i in (1, 2, 3))
        return composed

    left_coset = {compose(g, member) for member in subgroup}
    right_coset = {compose(member, g) for member in subgroup}
    assert left_coset != right_coset
    assert group.one() not in left_coset
    exercise("05", "S3: H={e,(1 2)} is a subgroup; (1 3)H differs from H(1 3) "
             "in right-to-left composition and lacks the identity", solution=True)


def check_small_abelian_groups():
    cases = list(catalogue(range(1, 6)))
    for _, (_, elements, _, _, _) in cases:
        assert all(a * b == b * a for a, b in itertools.product(elements, repeat=2))
    exercise("10", "all six Small Groups of orders 1 through 5; every element pair commutes")

    for order, (group, elements, orders, _, _) in cases:
        assert group.IsAbelian() == libgap.true
        if order == 1:
            assert elements == [group.One()] and orders == [1]
        elif order in (2, 3, 5):
            assert is_prime(order) and group.IsCyclic() == libgap.true
        else:
            assert set(orders) <= {1, 2, 4}
            if 4 in orders:
                assert group.IsCyclic() == libgap.true
                for element, element_order in zip(elements, orders):
                    if element_order == 4:
                        assert all(x in [element**k for k in range(4)] for x in elements)
            else:
                assert all(g**2 == group.One() for g in elements)
    exercise("10", "all groups of the stated orders 1,2,3,4,5: trivial group, "
             "cyclic prime-order groups, both order-4 cases and abelianness", solution=True)


def check_prime_subgroups():
    witness_found = False
    for order, (_, _, orders, identity, subgroups) in catalogue(range(1, MAX_ORDER + 1)):
        for p in (p for p in prime_range(MAX_ORDER + 1) if order % p == 0):
            prime_subgroups = [subgroup for subgroup in subgroups if len(subgroup) == p]
            assert all(a & b == {identity} for a, b in combinations(prime_subgroups, 2))
            assert orders.count(p) == (p - 1) * len(prime_subgroups)
        assert orders.count(3) % 2 == 0
        witness_found |= orders.count(3) == 8
    assert witness_found
    exercise("11", "all Small Groups of orders 1 through 24; all pairs of distinct "
             "equal prime-order subgroups, element counts for each prime dividing "
             "the group order, even count for order 3 and existence of a count of 8")

    group = AlternatingGroup(4)
    three_cycles = {x for x in group if x.cycle_type(singletons=False) == [3]}
    order_three = {x for x in group if x.order() == 3}
    subgroups = [set(subgroup) for subgroup in group.subgroups() if subgroup.order() == 3]
    assert three_cycles == order_three and len(order_three) == 8
    assert len(subgroups) == 4
    assert all(sum(x in subgroup for subgroup in subgroups) == 1 for x in order_three)
    assert len(order_three) == 2 * len(subgroups)
    exercise("11", "A4: the eight elements of order 3 are its 3-cycles, each in "
             "exactly one of four order-3 subgroups", solution=True)


def check_power_maps():
    for order, (_, elements, orders, _, _) in catalogue(range(1, MAX_ORDER + 1)):
        # Every power map depends only on k modulo the group order.
        assert all(order % element_order == 0 for element_order in orders)
        for k in range(order):
            if gcd(k, order) == 1:
                images = [elements.index(x**k) for x in elements]
                assert sorted(images) == list(range(order)), (order, k)

    group = SymmetricGroup(3)
    assert {x**5 for x in group} == set(group)
    assert len({x**2 for x in group}) < group.order()
    exercise("12", "all Small Groups of orders 1 through 24, every element and "
             "every coprime exponent class modulo the group order; S3 at k=5 and k=2")

    assert group.order() == 6 and gcd(5, 6) == 1
    assert all(x**6 == group.one() and x**5 == ~x and ~(~x) == x for x in group)
    transpositions = {group(cycle) for cycle in ("(1,2)", "(1,3)", "(2,3)")}
    assert {x for x in group if x**2 == group.one()} == transpositions | {group.one()}
    assert len(transpositions) + 1 == 4
    assert {x**2 for x in group} == {group.one(), group("(1,2,3)"), group("(1,3,2)")}
    exercise("12", "all six elements of S3: gcd(5,6)=1, fifth powers equal inverses "
             "and inversion is involutive; the square map has the stated three "
             "values and identity has four preimages", solution=True)


def check_fermat_and_subgroup_bounds():
    for p in prime_range(MAX_ORDER + 1):
        for a in GF(p):
            assert a**p == a
            if a:
                assert a**(p - 1) == 1
    exercise("13", "every residue for prime moduli 2,3,5,7,11,13,17,19,23, "
             "checking both congruences on their stated domains")

    odd_primes = prime_range(3, MAX_ORDER // 2 + 1)
    for order, (_, _, orders, _, _) in catalogue([2 * p for p in odd_primes]):
        assert order // 2 in orders
    exercise("15", "all Small Groups of orders 6,10,14,22; each has an element of "
             "order half the group order")

    for order, (_, _, _, _, subgroups) in catalogue(range(2, MAX_ORDER + 1)):
        p = ZZ(order).prime_divisors()[0]
        proper = [subgroup for subgroup in subgroups if len(subgroup) < order]
        assert all(p * len(subgroup) <= order for subgroup in proper)
        if order % 2:
            assert all(len(a | b) < order for a, b in combinations_with_replacement(proper, 2))
    exercise("16", "all Small Groups of orders 2 through 24; size bound for every "
             "proper subgroup and union bound for every proper-subgroup pair at odd orders")

    subgroup = {QQ(-1), QQ(1)}
    assert len(subgroup) == 2 and 1 in subgroup and 0 not in subgroup
    assert all(~a in subgroup for a in subgroup)
    assert {a * b for a, b in itertools.product(subgroup, repeat=2)} == subgroup
    exercise("17", "part (c): the exact rational products and inverses of 1 and -1 "
             "give a two-element subgroup of the nonzero reals", solution=True)


def check_converse_orders():
    converse = {}
    for n in range(1, MAX_ORDER + 1):
        orders = set(divisors(n))
        all_subgroup_orders = [
            {len(subgroup) for subgroup in subgroups}
            for _, (_, _, _, _, subgroups) in catalogue((n,))
        ]
        converse[n] = all(found == orders for found in all_subgroup_orders)

    through_fifteen = [n for n in range(1, 16) if converse[n]]
    assert through_fifteen == [n for n in range(1, 16) if n != 12]
    assert all(converse[n] for n in range(2, MAX_ORDER + 1) if len(factor(n)) == 1)
    assert all(converse[2 * p] for p in prime_range(3, MAX_ORDER // 2 + 1))
    exercise("18", "all subgroups of all Small Groups of orders 1 through 24; "
             "1 through 15 are converse orders except 12, and all prime powers "
             "and twice-odd-prime orders through 24 are converse orders")

    listed_divisors = {
        1: {1}, 2: {1, 2}, 3: {1, 3}, 4: {1, 2, 4}, 5: {1, 5},
        6: {1, 2, 3, 6}, 7: {1, 7}, 8: {1, 2, 4, 8}, 9: {1, 3, 9},
        10: {1, 2, 5, 10}, 11: {1, 11}, 13: {1, 13}, 14: {1, 2, 7, 14},
    }
    for n, expected in listed_divisors.items():
        assert set(divisors(n)) == expected
        assert all(
            {len(subgroup) for subgroup in subgroups} == expected
            for _, (_, _, _, _, subgroups) in catalogue((n,))
        )

    for _, (_, elements, orders, identity, subgroups) in catalogue((8,)):
        assert set(orders) <= {1, 2, 4, 8}
        for g, order in zip(elements, orders):
            if g != elements[identity]:
                assert int((g**(order // 2)).Order()) == 2
            if order == 8:
                assert int((g**2).Order()) == 4
            if order == 4:
                cyclic = frozenset(elements.index(g**k) for k in range(4))
                assert len(cyclic) == 4 and cyclic in subgroups
        if 4 not in orders and 8 not in orders:
            assert all(g**2 == elements[identity] for g in elements)
            for a, b in combinations(elements[:identity] + elements[identity + 1:], 2):
                subgroup = frozenset(elements.index(x) for x in (elements[identity], a, b, a*b))
                assert len(subgroup) == 4 and subgroup in subgroups

    a4 = AlternatingGroup(4)
    assert not a4.is_abelian() and a4.order() == 12
    assert all(h.order() != 6 for h in a4.subgroups())
    for _, (group, _, element_orders, _, _) in catalogue((15,)):
        assert group.IsCyclic() == libgap.true
        assert 3 in element_orders and 5 in element_orders
    assert 15 - 1 == 14 and converse[15]
    assert [(a, 14 - a) for a in range(0, 15, 2) if (14 - a) % 4 == 0] == [
        (2, 12), (6, 8), (10, 4), (14, 0)
    ]
    assert min(n for n, satisfies in converse.items() if not satisfies) == 12

    assert subgroup_orders(libgap.CyclicGroup(24)) == set(divisors(24))
    assert subgroup_orders(libgap.SymmetricGroup(4)) == set(divisors(24))
    sl = SL(2, GF(3))
    assert sl.order() == 24 and not converse[24]
    assert 12 not in subgroup_orders(libgap.SL(2, 3))
    elements = list(sl)
    assert len(elements) == 24 and set(elements) == {
        sl(matrix(GF(3), 2, 2, entries))
        for entries in itertools.product(GF(3), repeat=4)
        if matrix(GF(3), 2, 2, entries).det() == 1
    }
    identity = sl.one()
    minus_identity = sl(-identity.matrix())
    orders = {x: x.order() for x in elements}
    assert Counter(orders.values()) == {1: 1, 2: 1, 3: 8, 4: 6, 6: 8}
    assert {x for x in elements if orders[x] == 1} == {identity}
    assert {x for x in elements if orders[x] == 2} == {minus_identity}
    assert all(x**2 == minus_identity for x in elements if orders[x] == 4)
    order_three = {x for x in elements if orders[x] == 3}
    assert all(x == x**4 == (x**2)**2 for x in order_three)
    order_six_products = {minus_identity * x for x in order_three}
    assert all(minus_identity * x == sl(-x.matrix()) for x in order_three)
    assert order_six_products == {x for x in elements if orders[x] == 6}
    assert len({identity, minus_identity} | order_three | order_six_products) == 18 > 12
    exercise("18", "orders 1 through 15, including stated divisor lists, order-8 "
             "element and subgroup cases, A4 without an order-6 subgroup, cyclic "
             "order 15 with elements of orders 3 and 5, and the four count splits of 14; "
             "order 24: C24 and S4 "
             "have every divisor order, while SL(2,3) lacks an order-12 subgroup; "
             "all 24 matrices, stated element-order counts, squares and 18-element count",
             solution=True)


if __name__ == "__main__":
    check_totient()
    check_witnesses()
    check_fill_step_and_cosets()
    check_small_abelian_groups()
    check_prime_subgroups()
    check_power_maps()
    check_fermat_and_subgroup_bounds()
    check_converse_orders()
