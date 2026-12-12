"""Finite case replay for the audited units of lesson 05-poincare."""

from sage.all import *

from itertools import combinations, permutations, product


MAX_ORDER = 24


def report(atom, cases):
    print(f"{atom}: {cases}", flush=True)


def exercise(number, cases):
    report(f"x.grp.cosets.poincare.{number}", cases)


def product_set(left, right, multiply):
    return {multiply(a, b) for a in left for b in right}


class GroupCases:
    def __init__(self, order, number):
        self.label = (order, number)
        self.order = order
        group = libgap.SmallGroup(order, number)
        elements = tuple(group.AsList())
        positions = {element: i for i, element in enumerate(elements)}
        self.elements = tuple(range(order))
        self.whole = frozenset(self.elements)
        self.identity = positions[group.One()]
        self.mul = tuple(
            tuple(positions[a * b] for b in elements) for a in elements
        )
        inverse = tuple(positions[a ** -1] for a in elements)
        self.subgroups = tuple(sorted(
            (frozenset(positions[a] for a in h.AsList())
             for h in libgap.AllSubgroups(group)),
            key=len,
        ))
        assert len(elements) == order and self.subgroups[-1] == self.whole, self.label
        assert self.subgroups[0] == {self.identity}, self.label
        self.subgroup_set = set(self.subgroups)
        assert len(self.subgroup_set) == len(self.subgroups), self.label

        self.cosets = {}
        self.coset_of = {}
        self.conjugates = {}
        for h in self.subgroups:
            lookup = {}
            for g in self.elements:
                if g not in lookup:
                    coset = frozenset(self.mul[g][x] for x in h)
                    for x in coset:
                        lookup[x] = coset
            self.cosets[h] = frozenset(lookup.values())
            self.coset_of[h] = tuple(lookup[x] for x in self.elements)
            self.conjugates[h] = {
                frozenset(self.mul[self.mul[g][x]][inverse[g]] for x in h)
                for g in self.elements
            }
        self.index = {h: len(self.cosets[h]) for h in self.subgroups}
        self.normal = {h for h in self.subgroups if self.conjugates[h] == {h}}
        self.products = {
            (h, k): frozenset().union(*(self.coset_of[k][x] for x in h))
            for h, k in product(self.subgroups, repeat=2)
        }

    def generator_rank(self):
        # Extend each reachable subgroup by one element. Subgroups are ordered
        # by size, so the first overgroup containing that element is the join.
        ranks = {self.subgroups[0]: 0}
        for h in self.subgroups:
            for x in self.whole - h:
                join = next(k for k in self.subgroups if x in k and h < k)
                ranks[join] = min(ranks.get(join, self.order), ranks[h] + 1)
        return ranks[self.whole]


def catalogue():
    groups = []
    for order in range(1, MAX_ORDER + 1):
        assert libgap.SmallGroupsAvailable(order) == libgap.true, order
        count = int(libgap.NumberSmallGroups(order))
        assert count > 0, order
        groups.extend(GroupCases(order, number) for number in range(1, count + 1))
    return groups


def check_infinite_witnesses():
    for n in range(1, MAX_ORDER + 1):
        residues = Integers(n)
        assert residues.cardinality() == n
        assert tuple(residues(i).lift() for i in range(n)) == tuple(range(n))
        assert residues(n) == residues(0)
    report("grp.cosets.false-infinite-intersection-finite-index.witness",
           "indices of nZ in Z for n=1 through 24 via exact residue quotients; "
           "the intersection over all n is outside this check")

    zero = {ZZ(0)}
    assert zero & zero == product_set(zero, zero, lambda x, y: x + y) == {0}
    assert ZZ(1) not in zero
    # The free ranks determine the quotient types, and positive finite free
    # rank gives countably infinite underlying sets.
    assert AdditiveAbelianGroup([0]).invariants() == (0,)
    assert AdditiveAbelianGroup([0, 0]).invariants() == (0, 0)
    diagonal = matrix(ZZ, [[1], [1]])
    assert diagonal.right_kernel().rank() == 0
    assert vector(ZZ, [0, 1]) not in diagonal.column_module()
    report("grp.cosets.false-equality-criterion-infinite-index.witness",
           "H=K={0} in Z: intersection and sum {0}, 1 outside the sum, "
           "free ranks 1 and 2 for the quotient and its square, and diagonal "
           "with zero kernel and (0,1) outside its image")


def check_coset_pairs(groups, sweep):
    for g in groups:
        for h, k in product(g.subgroups, repeat=2):
            hk = g.products[h, k]
            if hk == g.whole:
                assert all(a & b for a, b in product(g.cosets[h], g.cosets[k])), g.label
            if h == k or g.index[h] != 2 or g.index[k] != 2:
                continue
            overlap = h & k
            assert hk == g.whole and g.index[overlap] == 4, g.label
            assert overlap in g.normal, g.label
            assert all(g.mul[x][x] in overlap for x in g.elements), g.label
    exercise("08", f"{sweep}, every ordered subgroup pair with HK=G and every left-coset pair: nonempty intersection")
    exercise("10", f"{sweep}, every ordered distinct index-2 subgroup pair: HK=G, "
             "intersection of index 4 and normal, and all quotient squares trivial")


def check_index_two_solution(groups, sweep):
    klein = AdditiveAbelianGroup([2, 2])
    assert klein.cardinality() == 4
    assert {x.order() for x in klein if x != klein.zero()} == {2}
    for g in groups:
        index_two = [h for h in g.subgroups if g.index[h] == 2]
        for h, k in product(index_two, repeat=2):
            if h <= k:
                assert len({g.coset_of[h][x] for x in k}) == 1, g.label
            if h == k:
                continue
            x = next(iter(h - k))
            assert g.cosets[k] == {k, g.coset_of[k][x]}, g.label
            overlap = h & k
            assert g.index[overlap] == 4 == g.index[h] * g.index[k], g.label
            for coset in g.cosets[overlap] - {overlap}:
                assert all(g.mul[x][x] in overlap for x in coset), g.label
    exercise("10.solution", f"{sweep}: relative index 1 for nested index-2 pairs; "
             "the two cosets K and hK, intersection index and quotient order 4, "
             "and every nonidentity quotient element of order 2 for distinct index-2 pairs; "
             "order and nonidentity element orders of V4")


def check_triples(groups):
    found_pairwise_counterexample = False
    for g in groups:
        for a, b, c in product(g.subgroups, repeat=3):
            d = a & b
            overlap = d & c
            ab, dc = g.products[a, b], g.products[d, c]
            index = g.index[overlap]
            bound = g.index[a] * g.index[b] * g.index[c]
            ordered_condition = ab == dc == g.whole
            assert index <= bound, g.label
            assert (index == bound) == ordered_condition, g.label

            if ab in g.subgroup_set and dc in g.subgroup_set:
                assert bound == index * g.index[ab] * g.index[dc], g.label
                assert bound % index == 0, g.label
            if ab == g.products[b, a] and c in g.normal:
                assert bound % index == 0, g.label

            # Each ordered triple occurs in the loop. Compare with all five
            # other orders explicitly, then count the tuples hit by elements.
            for h, k, l in permutations((a, b, c)):
                assert ordered_condition == (g.products[h, k] == g.products[h & k, l] == g.whole), g.label
            if bound > g.order:
                # The set of coset triples is larger than the entire domain.
                common_point_for_all = False
            else:
                hit = set(zip(g.coset_of[a], g.coset_of[b], g.coset_of[c]))
                common_point_for_all = len(hit) == bound
            assert ordered_condition == common_point_for_all, g.label
            if ab == g.products[b, c] == g.products[c, a] == g.whole:
                found_pairwise_counterexample |= not ordered_condition
    assert found_pairwise_counterexample


def check_integer_triples():
    # The indices and sums here are computed in Z itself. The kernel of
    # simultaneous reduction is lcm(a,b,c)Z, so that index counts exactly
    # the compatible residue triples, without sampling integers.
    for a, b, c in product(range(1, MAX_ORDER + 1), repeat=3):
        ab = gcd(a, b)
        bc = gcd(b, c)
        ca = gcd(c, a)
        overlap_ab = lcm(a, b)
        index = lcm(overlap_ab, c)
        ordered_condition = ab == gcd(overlap_ab, c) == 1
        assert ordered_condition == (ab == bc == ca == 1), (a, b, c)
        assert ordered_condition == (index == a * b * c), (a, b, c)


def check_parity_example():
    field = GF(2)
    zero, x, y, xy = tuple(vector(field, v, immutable=True)
                           for v in [(0, 0), (1, 0), (0, 1), (1, 1)])
    whole = {zero, x, y, xy}
    a = {v for v in whole if not v[0]}
    b = {v for v in whole if not v[1]}
    c = {v for v in whole if not (v[0] + v[1])}
    add = lambda u, v: tuple(u + v)
    as_tuples = {tuple(v) for v in whole}
    assert product_set(a, b, add) == as_tuples
    assert product_set(a & b, c, add) == {tuple(v) for v in c} < as_tuples
    assert product_set(b, c, add) == product_set(c, a, add) == as_tuples
    assert len(whole) // len(a & b & c) == 4 < prod(len(whole) // len(h) for h in (a, b, c))


def check_divisibility_example():
    permutations_3 = tuple(permutations(range(3)))
    identity, t12, t13 = (0, 1, 2), (1, 0, 2), (2, 1, 0)
    whole = set(product(permutations_3, repeat=2))
    a = set(product(permutations_3, (identity, t12)))
    b = {(s, s) for s in permutations_3}
    c = set(product((identity, t13), permutations_3))

    def multiply(left, right):
        # Function composition in each coordinate, with the right factor first.
        return tuple(tuple(s[t[i]] for i in range(3)) for s, t in zip(left, right))

    assert len(whole) == 36
    for h, k in ((a, b), (b, c), (c, a)):
        assert product_set(h, k, multiply) == whole
    index = len(whole) // len(a & b & c)
    bound = prod(len(whole) // len(h) for h in (a, b, c))
    assert index == 36 and bound == 54 and bound % index != 0


def check_symmetry_solution(groups):
    field = GF(2)
    e, a, b, ab = tuple(vector(field, v, immutable=True)
                        for v in [(0, 0), (1, 0), (0, 1), (1, 1)])
    whole = {tuple(v) for v in (e, a, b, ab)}
    a_set, b_set, c_set = {e, a}, {e, b}, {e, ab}
    add = lambda u, v: tuple(u + v)
    assert tuple(a + b) == tuple(ab)
    involutions = [v for v in (a, b, ab) if 2 * v == e]
    assert {frozenset({e, v}) for v in involutions} == {
        frozenset(h) for h in (a_set, b_set, c_set)
    }
    for h, k in permutations((a_set, b_set, c_set), 2):
        assert len(h) == len(k) == 2 and h & k == {e}
        assert product_set(h, k, add) == whole and len(whole) == 2 * 2 // 1 == 4
    assert a_set & b_set & c_set == {e}
    assert len(whole) // len(a_set & b_set & c_set) == 4 < 2 * 2 * 2 == 8
    a_coset_c = product_set({a}, c_set, add)
    assert a_coset_c == {tuple(a), tuple(b)} and tuple(e) not in a_coset_c
    assert not ({tuple(v) for v in a_set & b_set} & a_coset_c)
    dc = product_set(a_set & b_set, c_set, add)
    ac = product_set(a_set, c_set, add)
    bc = product_set(b_set, c_set, add)
    assert dc == {tuple(v) for v in c_set} < ac & bc == whole

    algebra = QuaternionAlgebra(QQ, -1, -1)
    i, j, k = algebra.gens()
    one = algebra.one()
    q8 = {one, -one, i, -i, j, -j, k, -k}
    multiply = lambda x, y: x * y
    assert len(q8) == 8 and product_set(q8, q8, multiply) == q8
    assert i * j == k
    cyclic = tuple({v ** n for n in range(4)} for v in (i, j, k))
    for h, l in permutations(cyclic, 2):
        assert len(h) == len(l) == 4 and h & l == {one, -one}
        assert len(q8) // len(h) == len(q8) // len(l) == 2
        assert product_set(h, l, multiply) == q8 and len(q8) == 4 * 4 // 2 == 8
    assert cyclic[0] & cyclic[1] & cyclic[2] == {one, -one}
    assert len(q8) // len({one, -one}) == 4 < 2 * 2 * 2
    # Count the order-4 subgroups in this explicit multiplication model.
    assert {frozenset(h) for h in combinations(q8, 4) if product_set(h, h, multiply) == set(h)} == {
        frozenset(h) for h in cyclic
    }

    for g in groups:
        if g.order < 4:
            assert len(g.subgroups) - 1 == (0 if g.order == 1 else 1), g.label
    check_parity_example()


def check_core_problems(groups, sweep):
    for g in groups:
        for h in g.subgroups:
            core = frozenset.intersection(*g.conjugates[h])
            n = g.index[h]
            assert core <= h and core in g.normal and g.index[core] <= n ** n, g.label
    exercise("14", f"{sweep}, every subgroup: normal core contained in H with index at most n^n")

    for g in groups:
        rank = g.generator_rank()
        for n in range(1, g.order + 1):
            of_index_n = sum(index == n for index in g.index.values())
            assert of_index_n <= factorial(n) ** rank, g.label
            family = [h for h in g.subgroups if g.index[h] <= n]
            m_n = frozenset.intersection(*family)
            assert m_n in g.normal and g.index[m_n] <= g.order, g.label
    exercise("16", f"{sweep}, every n from 1 through |G|: subgroup counts against "
             "(n!)^r at minimum generating rank, and M_n normal and of finite index; "
             "larger n have zero exact-index subgroups and the same intersection as n=|G|")


def check_coordinate_solution():
    # These are finite-support representatives for the two classes of the
    # coordinate-1 projection, whose kernel is the stated subgroup.
    field = GF(2)
    representatives = ({}, {1: field.one()})
    images = tuple(sequence.get(1, field.zero()) for sequence in representatives)
    assert images == (field.zero(), field.one())
    assert set(images) == set(field) and field.cardinality() == 2
    exercise("16.solution", "coordinate-1 kernel in the binary sequence group: "
             "exact quotient F2 with two classes represented by zero and the coordinate unit sequence")


def main():
    check_infinite_witnesses()
    groups = catalogue()
    sweep = f"all {len(groups)} Small Groups Library groups of orders 1 through {MAX_ORDER}"
    check_coset_pairs(groups, sweep)
    check_index_two_solution(groups, sweep)
    check_triples(groups)
    exercise("11", f"{sweep}, every ordered subgroup triple: index bound and the ordered equality criterion")
    check_parity_example()
    exercise("11.solution", "Exercise 3 in Z^2 via exact reduction modulo 2: AB=G and (A intersect B)C is proper")
    exercise("12", f"{sweep}, every ordered subgroup triple: index identity and divisibility when both "
             "products are subgroups, and divisibility when AB=BA and C is normal")
    check_divisibility_example()
    exercise("12.solution", "cited S3 x S3 witness: all three pairwise products equal G and index 36 does not divide 54")
    check_integer_triples()
    exercise("13", f"{sweep}, every ordered subgroup triple: all six orders of the equality criterion, "
             "the common-coset-point criterion, and failure of pairwise sufficiency; "
             "in Z all ordered triples of moduli 1 through 24 by exact gcd and lcm indices")
    check_symmetry_solution(groups)
    exercise("13.solution", "V4 and Q8: stated subgroup orders, intersections, products and index comparisons; "
             "V4 also the stated coset and distributivity failure; every group of order 1, 2 or 3 for "
             "proper-subgroup counts; Exercise 3 in Z^2 via exact reduction modulo 2")
    check_core_problems(groups, sweep)
    check_coordinate_solution()


if __name__ == "__main__":
    main()
