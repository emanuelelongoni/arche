"""Finite case checks for the audited units of lesson 01-cosets."""

from sage.all import *

from collections import defaultdict
from copy import copy
from functools import cached_property
from itertools import combinations, product
from math import lcm as integer_lcm


MAX_ORDER = 24
SWEEP = "every Small Groups library group of orders 1 through 24"


def report(atom, cases):
    print(f"{atom}: {cases}", flush=True)


def exercise(number, cases, *, solution=False):
    suffix = ".solution" if solution else ""
    report(f"x.grp.cosets.cosets.{number}{suffix}", cases)


class GroupTable:
    """Index the elements given by Sage's GAP interface for fast finite checks."""

    def __init__(self, group, order, index):
        elements = list(group.AsList())
        self.label = (order, index)
        self.elements = tuple(range(order))
        self.universe = frozenset(self.elements)
        assert len(elements) == int(group.Size()) == order, self.label
        indices = {element: i for i, element in enumerate(elements)}
        self.identity = indices[group.One()]
        self.mul = tuple(tuple(indices[a * b] for b in elements) for a in elements)
        self.inv = tuple(indices[a ** -1] for a in elements)
        self.orders = tuple(int(a.Order()) for a in elements)
        self.abelian = group.IsAbelian() == libgap.true
        self.subgroups = tuple(
            frozenset(indices[h] for h in subgroup.AsList())
            for subgroup in libgap.AllSubgroups(group)
        )
        self.subgroup_set = frozenset(self.subgroups)
        assert len(self.subgroup_set) == len(self.subgroups), self.label

    @cached_property
    def cosets(self):
        return {
            h: (
                tuple(frozenset(self.mul[g][k] for k in h) for g in self.elements),
                tuple(frozenset(self.mul[k][g] for k in h) for g in self.elements),
            )
            for h in self.subgroups
        }

    def conjugate(self, g, h):
        return frozenset(self.mul[self.mul[g][k]][self.inv[g]] for k in h)


def catalogue():
    for order in range(1, MAX_ORDER + 1):
        assert libgap.SmallGroupsAvailable(order) == libgap.true, order
        count = int(libgap.NumberSmallGroups(order))
        assert count > 0, order
        for index in range(1, count + 1):
            yield GroupTable(libgap.SmallGroup(order, index), order, index)


def set_product(left, right, multiply):
    return frozenset(multiply(a, b) for a in left for b in right)


def check_set_product(groups):
    empty = frozenset()
    for group in groups:
        multiply = lambda a, b: group.mul[a][b]
        for a in group.elements:
            assert set_product(empty, {a}, multiply) == empty
            assert set_product({a}, empty, multiply) == empty
            for b in group.elements:
                assert set_product({a}, {b}, multiply) == {group.mul[a][b]}
            # The diagonal products present in SS for all subsets containing a.
            assert group.mul[a][a] in set_product({a}, {a}, multiply)

    c2 = groups[1]
    assert c2.label == (2, 1)
    multiply = lambda a, b: c2.mul[a][b]
    subset = c2.universe
    squares = {multiply(a, a) for a in subset}
    assert squares == {c2.identity} < set_product(subset, subset, multiply) == subset
    inverses = {c2.inv[a] for a in subset}
    assert set_product(subset, inverses, multiply) == subset != {c2.identity}
    report("grp.cosets.set-product",
           f"{SWEEP}: empty factors and singleton translations by their element "
           "contributions; C2 with S=C2: squares are strictly contained in SS "
           "and SS^(-1) is C2, which has two elements")


def check_coset_definition(groups):
    for group in groups:
        for left, right in group.cosets.values():
            for g in group.elements:
                assert g in left[g] and g in right[g], group.label
    report("grp.cosets.coset",
           f"{SWEEP}, every subgroup and representative: membership in its "
           "own left and right cosets")


def check_coset_space(groups):
    for group in groups:
        for h, (left, right) in group.cosets.items():
            left_cosets = set(left)
            assert len(left_cosets) == len(set(right)) == len(group.elements) // len(h)
            assert len(left_cosets) * len(h) == len(group.elements)
            assert frozenset.union(*left_cosets) == group.universe
            assert sum(map(len, left_cosets)) == len(group.elements)

            # For each coset, X can occupy any number of its elements,
            # independently of other cosets. Compare each block of X/H and XH.
            for block in left_cosets:
                assert all(left[x] == block for x in block)
                assert all(left[x] != block for x in group.universe - block)
                for occupancy in range(len(block) + 1):
                    selected = frozenset(sorted(block)[:occupancy])
                    reached = {left[x] for x in selected}
                    translated = frozenset(y for x in selected for y in left[x])
                    assert reached == ({block} if occupancy else set())
                    assert len(reached) == int(bool(selected & block))
                    assert (block in reached) == bool(selected & block)
                    assert (translated == selected) == (occupancy in (0, len(block)))
                    if translated == selected:
                        assert (block in reached) == (block <= selected)
                        assert translated == frozenset(y for coset in reached for y in coset)
            for k in group.subgroups:
                kh = frozenset(y for x in k for y in left[x])
                assert kh == frozenset(y for x in kh for y in left[x])
    report("grp.cosets.coset-space",
           f"{SWEEP}, every subgroup H: left and right counts and index formula, "
           "all subsets X by independent coset occupancies (cosets met, saturation "
           "and disjoint union), and saturation of KH for every subgroup K")


def check_transversal(groups):
    for group in groups:
        for h, (left, right) in group.cosets.items():
            for side, cosets in enumerate((left, right)):
                for g in group.elements:
                    # Each entry records the possible representative for one h.
                    candidates = [
                        group.mul[g][group.inv[k]] if side == 0
                        else group.mul[group.inv[k]][g]
                        for k in h
                    ]
                    assert len(candidates) == len(set(candidates))
                    assert set(candidates) == cosets[g]
                    for t, k in zip(candidates, h):
                        actual = group.mul[t][k] if side == 0 else group.mul[k][t]
                        assert actual == g

                # Arbitrary T chooses representatives independently in each block.
                # Candidate sets computed above exhaust the possibilities for
                # every g in the block, so factorisation counts depend on occupancy.
                for block in set(cosets):
                    assert {cosets[t] for t in block} == {block}
                    for occupancy in range(len(block) + 1):
                        selected = set(sorted(block)[:occupancy])
                        counts = defaultdict(int)
                        for t, k in product(selected, h):
                            g = group.mul[t][k] if side == 0 else group.mul[k][t]
                            counts[g] += 1
                        assert set(counts) <= block
                        assert all(counts[g] == occupancy for g in block)
                        assert (set(counts.values()) == {1}) == (occupancy == 1)

                representatives = {min(block) for block in set(cosets)}
                assert {cosets[t] for t in representatives} == set(cosets)
                assert len(representatives) == len(set(cosets))
                identity_block = cosets[group.identity]
                for member in identity_block:
                    modified = (representatives - identity_block) | {member}
                    assert {cosets[t] for t in modified} == set(cosets)
                    assert len(modified) == len(set(cosets))
    report("grp.cosets.transversal",
           f"{SWEEP}, every subgroup: both factorisation tests for all subsets "
           "by independent coset occupancies, coset bijection, existence and "
           "every choice in the identity coset")


def check_integer_examples():
    integers = FreeModule(ZZ, 1)
    for n in range(1, MAX_ORDER + 1):
        multiples = integers.submodule([(n,)])
        ring = Zmod(n)
        assert multiples.index_in(integers) == n
        reps = tuple(ring(a) for a in range(n))
        assert len(set(reps)) == n and set(reps) == set(ring)
        for a, b in product(range(n), repeat=2):
            assert (reps[a] == reps[b]) == (integers((b - a,)) in multiples)
            assert reps[a] + reps[b] == reps[b] + reps[a]
        assert all(ZZ(a).quo_rem(n) == (0, a) for a in range(n))
    zero = integers.submodule([(0,)])
    assert zero.rank() == 0 and list(zero) == [integers.zero()]
    report("grp.cosets.eg-residue-classes",
           "n=0: zero lattice has only 0; n=1 through 24: lattice indices, "
           "all quotient residues and representative pairs, left/right agreement "
           "in the additive quotients, and remainders of the listed representatives")

    ring = Zmod(2)
    odd, even = ring(1), ring(0)
    assert set(ring) == {even, odd} and odd != even
    assert {odd + a for a in {even}} == {odd}
    assert even not in {odd} and odd not in {even}
    assert odd + odd == even
    assert odd - odd + odd == odd
    report("grp.cosets.eg-odd-integers",
           "both residues modulo 2: the odd coset, exclusion of 0, "
           "1 outside 2Z, sum of two odds and ternary closure of odds")

    naturals = Polyhedron(ambient_dim=1, vertices=[(0,)], rays=[(1,)], base_ring=QQ)
    translate = naturals + vector(QQ, [1])
    assert naturals.contains((0,)) and naturals + naturals == naturals
    assert translate == Polyhedron(ambient_dim=1, vertices=[(1,)], rays=[(1,)], base_ring=QQ)
    assert naturals.intersection(translate) == translate
    assert naturals.contains((1,)) and translate.contains((1,))
    assert not translate.contains((0,))
    assert not naturals.contains((-1,))
    report("grp.cosets.false-translates-of-a-submonoid-partition.witness",
           "exact rational half-lines for N and 1+N, then integer points: "
           "0 is in N, addition preserves the half-line, 1 lies in both "
           "translates, 0 lies only in N, and the difference 1-0 is in N "
           "while 0-1 is outside")


def immutable_matrix(matrix_value):
    result = copy(matrix_value)
    result.set_immutable()
    return result


def check_determinants():
    for q, n in product((2, 3), (1, 2)):
        field = GF(q)
        general = [immutable_matrix(g.matrix()) for g in GL(n, field)]
        special = [immutable_matrix(g.matrix()) for g in SL(n, field)]
        fibres = defaultdict(set)
        for matrix_a in general:
            fibres[matrix_a.det()].add(matrix_a)
        assert set(fibres) == set(field) - {field.zero()}
        assert set(special) == fibres[field.one()]
        for determinant, fibre in fibres.items():
            diagonal = diagonal_matrix(field, [determinant] + [field.one()] * (n - 1))
            assert diagonal.det() == determinant and immutable_matrix(diagonal) in fibre
        for matrix_a in general:
            fibre = fibres[matrix_a.det()]
            left = {immutable_matrix(matrix_a * m) for m in special}
            right = {immutable_matrix(m * matrix_a) for m in special}
            assert left == fibre == right
    report("grp.cosets.eg-matrices-of-fixed-determinant",
           "all matrices in GL(1,2), GL(1,3), GL(2,2) and GL(2,3): both "
           "SL cosets equal every determinant fibre, with the diagonal representative "
           "for each nonzero determinant")


def permutation_product(left, right):
    # Reverse Sage's left-to-right product to follow the lesson.
    result = right * left
    assert all(result(i) == left(right(i)) for i in (1, 2, 3))
    return result


def check_exercise_12(groups, s3):
    for group in groups:
        for h, k in product(group.subgroups, repeat=2):
            left_h = group.cosets[h][0]
            left_k = group.cosets[k][0]
            left_intersection = group.cosets[h & k][0]
            for a in group.elements:
                assert left_h[a] & left_k[a] == left_intersection[a]
            for a_h, b_k in product(set(left_h), set(left_k)):
                assert not a_h <= b_k or h <= k
                assert a_h != b_k or h == k
        for h in group.subgroups:
            for a in group.elements:
                conjugate = group.conjugate(a, h)
                assert conjugate in group.subgroup_set
                assert group.cosets[h][0][a] == group.cosets[conjugate][1][a]

    h = frozenset(s3.subgroup([s3("(1,2)")]))
    assert h == {s3.one(), s3("(1,2)")}
    left = {set_product({a}, h, permutation_product) for a in s3}
    right = {set_product(h, {a}, permutation_product) for a in s3}
    other_right = {
        set_product(k, {a}, permutation_product)
        for subgroup in s3.subgroups()
        if (k := frozenset(subgroup)) != h
        for a in s3
    }
    assert (left - right) & other_right
    exercise("12", f"{SWEEP}, all subgroup and representative pairs for "
             "inclusion, uniqueness, intersection and conjugation; S3 with "
             "H={e,(1 2)} admits the requested coset")

    a, b, c = s3("(1,3)"), s3("(1,2)"), s3("(2,3)")
    cycle, inverse_cycle = s3("(1,2,3)"), s3("(1,3,2)")
    multiply = permutation_product
    assert multiply(multiply(a, b), a) == c
    assert {multiply(multiply(a, x), a ** -1) for x in h} == {s3.one(), c}
    assert multiply(c, a) == cycle
    assert set_product({a}, h, multiply) == {a, cycle}
    assert set_product({s3.one(), c}, {a}, multiply) == {a, cycle}
    assert right == {h, frozenset({a, inverse_cycle}), frozenset({c, cycle})}
    assert frozenset({a, cycle}) not in right
    matching_subgroups = {
        frozenset(subgroup) for subgroup in s3.subgroups()
        if any(set_product(subgroup, {g}, multiply) == {a, cycle} for g in s3)
    }
    assert matching_subgroups == {frozenset({s3.one(), c})}
    exercise("12", "S3: (1 3) conjugates (1 2) to (2 3); "
             "(2 3)(1 3)=(1 2 3), the displayed left coset and all three "
             "right cosets of H, and {e,(2 3)} as the unique subgroup giving "
             "the displayed coset on the right", solution=True)


def check_exercise_13(groups):
    for group in groups:
        for target in group.elements:
            for opposite in (False, True):
                # For a fixed output, the contributing pairs form a matching.
                # Each pair has independent S, T and U membership bits.
                partners = [
                    group.mul[target][group.inv[a]] if opposite
                    else group.mul[group.inv[a]][target]
                    for a in group.elements
                ]
                assert set(partners) == group.universe
                for a, b in zip(group.elements, partners):
                    actual = group.mul[b][a] if opposite else group.mul[a][b]
                    assert actual == target
                contributions = {
                    ((s & (t | u)) << 3) | ((s & t) << 2) |
                    ((s & u) << 1) | (s & t & u)
                    for s, t, u in product((0, 1), repeat=3)
                }
                # OR accumulates the four product membership flags over all
                # pairs. Multiple assignments may reach the same flag mask.
                reachable = {0}
                for _ in partners:
                    reachable = {mask | local for mask, local in product(reachable, contributions)}
                for flags in reachable:
                    union, in_t, in_u, intersection = (bool(flags & bit) for bit in (8, 4, 2, 1))
                    assert union == (in_t or in_u)
                    assert not intersection or (in_t and in_u)

            for a in group.elements:
                row = group.mul[a]
                preimages = [x for x in group.elements if row[x] == target]
                assert len(preimages) == 1
                b = preimages[0]
                for t, u in product((set(), {b}), repeat=2):
                    assert {row[x] for x in t & u} == (
                        {row[x] for x in t} & {row[x] for x in u}
                    )
    exercise("13", f"{SWEEP}: all subset triples for both union equalities "
             "and both intersection inclusions by exhaustive output-membership "
             "states, plus every singleton multiplier and both subset inputs "
             "for the intersection equality by output preimage")


def check_exercise_16(groups, s3):
    for group in groups:
        if not group.abelian:
            continue
        exponent = integer_lcm(*group.orders)
        powers = [group.identity] * len(group.elements)
        for _ in range(exponent):
            powers = [group.mul[power][x] for x, power in enumerate(powers)]
            fibres = defaultdict(set)
            for x, power in enumerate(powers):
                fibres[power].add(x)
            h = frozenset(fibres[group.identity])
            assert h in group.subgroup_set
            left, right = group.cosets[h]
            for c in group.elements:
                fibre = fibres.get(c, set())
                for x in fibre:
                    assert fibre == left[x] == right[x]
        assert set(powers) == {group.identity}

    ring = Zmod(12)
    kernel = {int(x) for x in ring if 4 * x == 0}
    solutions = {int(x) for x in ring if 4 * x == 4}
    assert kernel == {0, 3, 6, 9} and solutions == {1, 4, 7, 10}
    assert {int(1 + ring(x)) for x in kernel} == solutions
    e, a, b, c = s3.one(), s3("(1,2)"), s3("(1,3)"), s3("(2,3)")
    involutions = frozenset(x for x in s3 if x ** 2 == e)
    assert involutions == {e, a, b, c}
    for subgroup, g in product(s3.subgroups(), s3):
        assert involutions != set_product({g}, subgroup, permutation_product)
        assert involutions != set_product(subgroup, {g}, permutation_product)
    exercise("16", f"abelian members of {SWEEP}, every positive power modulo "
             "the group exponent and every target: subgroup kernels and "
             "nonempty coset fibres; all residues in Z/12 and all subgroup "
             "cosets in S3 for the two named instances")

    assert 4 * ring(1) == 4
    for residue, value in ((4, 16), (7, 28), (10, 40)):
        assert 4 * ZZ(residue) == value and ring(value) == 4
    cycle, inverse_cycle = s3("(1,2,3)"), s3("(1,3,2)")
    assert permutation_product(a, b) == permutation_product(a, b ** -1) == inverse_cycle
    assert inverse_cycle not in involutions
    assert inverse_cycle ** 2 == cycle != permutation_product(a ** 2, (b ** 2) ** -1)
    assert all(permutation_product(e ** -1, x) ** 2 == permutation_product(e ** -2, x ** 2)
               for x in s3)
    assert inverse_cycle ** -1 == cycle
    assert permutation_product(cycle, a) == b and b ** 2 == e
    assert permutation_product(inverse_cycle ** -2, a ** 2) == inverse_cycle
    exercise("16", "Z/12: kernel 0,3,6,9, coset 1,4,7,10 and all stated "
             "integer products and congruences; S3: full square-identity fibre, "
             "failure to be either coset, and both stated permutation calculations",
             solution=True)


def named_dihedral(n):
    group = DihedralGroup(n)
    r = group(tuple(range(1, n + 1)))
    # On vertices 1,...,n, reflect the index i-1 to -(i-1) mod n.
    reflection = [(i, n + 2 - i) for i in range(2, n + 1) if i < n + 2 - i]
    s = group(reflection)
    e = group.one()
    assert group.order() == 2 * n and r.order() == n and s.order() == 2
    assert (s * r) * s ** -1 == r ** -1
    assert set(group) == {r ** k for k in range(n)} | {r ** k * s for k in range(n)}
    return group, r, s, frozenset({e, s})


def check_named_dihedral_table(n, expected):
    group, r, s, h = named_dihedral(n)
    left_cosets = {frozenset(member * g for member in h) for g in group}
    right_cosets = {frozenset(g * member for member in h) for g in group}
    agreed = left_cosets & right_cosets
    # Compute the rows using the lesson's composition order.
    left_by_power = {}
    right_by_power = set()
    for k in range(n):
        rotation = r ** k
        left = frozenset(member * rotation for member in h)
        right = frozenset(rotation * member for member in h)
        assert left == {rotation, s * rotation}
        assert right == {rotation, s * (r ** -k)}
        assert rotation * s == s * (r ** -k)
        assert (r ** (2 * k) == group.one()) == (k in expected)
        left_by_power[k] = left
        right_by_power.add(right)
    assert set(left_by_power.values()) == left_cosets
    assert right_by_power == right_cosets
    assert {k for k, coset in left_by_power.items() if coset in agreed} == expected
    assert agreed == {left_by_power[k] for k in expected}
    assert agreed == {frozenset({r ** k, s * r ** k}) for k in expected}
    assert {k for k in range(n) if 2 * k % n == 0} == expected
    elements = {
        g for g in group if {member * g for member in h} == {g * member for member in h}
    }
    expected_elements = {group.one(), s}
    if n % 2 == 0:
        half_turn = r ** (n // 2)
        expected_elements |= {half_turn, s * half_turn}
        assert half_turn.order() == 2
        assert all(half_turn * g == g * half_turn for g in group)
    assert elements == frozenset.union(*agreed) == expected_elements
    assert len(elements) == (4 if n % 2 == 0 else 2)


def check_exercise_17(groups):
    named_rows = {3: {0}, 4: {0, 2}, 5: {0}, 6: {0, 3}}
    for n, expected in named_rows.items():
        check_named_dihedral_table(n, expected)

    found = defaultdict(set)
    for group in groups:
        order, _ = group.label
        if order < 6 or order % 2:
            continue
        n = order // 2
        e = group.identity
        for r in group.elements:
            if group.orders[r] != n:
                continue
            powers = [e]
            for _ in range(1, n):
                powers.append(group.mul[powers[-1]][r])
            for s in group.elements:
                if group.orders[s] != 2 or s in powers:
                    continue
                if group.mul[group.mul[s][r]][s] != group.inv[r]:
                    continue
                found[n].add(group.label)
                h = frozenset({e, s})
                left, right = group.cosets[h]
                expected_powers = {0, n // 2} if n % 2 == 0 else {0}
                expected_cosets = {left[powers[k]] for k in expected_powers}
                assert set(left) & set(right) == expected_cosets
                assert {k for k, g in enumerate(powers) if left[g] in set(right)} == expected_powers
                expected_elements = {
                    x for k in expected_powers for x in (powers[k], group.mul[powers[k]][s])
                }
                equal_at = {g for g in group.elements if left[g] == right[g]}
                assert equal_at == expected_elements
                assert len(equal_at) == (4 if n % 2 == 0 else 2)
                if n % 2 == 0:
                    half_turn = powers[n // 2]
                    assert all(group.mul[half_turn][g] == group.mul[g][half_turn]
                               for g in group.elements)
    assert set(found) == set(range(3, 13))
    assert all(len(labels) == 1 for labels in found.values())
    exercise("17", "D3,D4,D5,D6: common cosets and element counts; "
             f"{SWEEP}: every dihedral generating pair in D3 through D12, "
             "common cosets and exactly which elements give equal left and right cosets")

    # The solution's table gives four specific polygon sizes.
    for n, expected in named_rows.items():
        check_named_dihedral_table(n, expected)
    exercise("17", "D3,D4,D5,D6: orders 6,8,10,12, rotations, reflections, "
             "the four table rows (k=0; 0,2; 0; 0,3), the corresponding "
             "left and right coset formulas, common cosets and element counts "
             "2,4,2,4, and central half turns in D4 and D6", solution=True)


def check_exercise_18(groups):
    for group in groups:
        for h, (left, right) in group.cosets.items():
            n = frozenset(g for g in group.elements if group.conjugate(g, h) == h)
            assert n in group.subgroup_set and h <= n
            common = set(left) & set(right)
            for g in group.elements:
                assert (left[g] in common) == (g in n)
            contained = {coset for coset in left if coset <= n}
            quotient = {left[g] for g in n}
            assert common == contained == quotient
            assert len(common) * len(h) == len(n)
    exercise("18", f"{SWEEP}, every subgroup and element: normaliser "
             "subgroup and containment, its common cosets and their index count")

    for n in range(3, 13):
        group, r, s, h = named_dihedral(n)
        normaliser = {g for g in group if {g ** -1 * x * g for x in h} == h}
        expected = set(h)
        if n % 2 == 0:
            half_turn = r ** (n // 2)
            expected |= {half_turn, s * half_turn}
        assert normaliser == expected
        quotient = {frozenset(x * g for x in h) for g in normaliser}
        assert len(quotient) == (2 if n % 2 == 0 else 1)
    exercise("18", "D3 through D12 for the stated reflection subgroup: "
             "normaliser element lists and quotient counts 1 for odd n and 2 for even n",
             solution=True)


def check_exercise_19(groups, s3):
    for group in groups:
        for left, right in group.cosets.values():
            left_cosets, right_cosets = set(left), set(right)
            graph = BipartiteGraph()
            graph.add_vertices([(0, c) for c in left_cosets], left=True)
            graph.add_vertices([(1, c) for c in right_cosets], right=True)
            graph.add_edges([((0, a), (1, b)) for a, b in product(left_cosets, right_cosets)
                             if a & b])
            matching = graph.matching()
            assert len(matching) == len(left_cosets) == len(right_cosets)
            transversal = {min(a[1] & b[1]) for a, b, _ in matching}
            assert all(len(c & transversal) == 1 for c in left_cosets | right_cosets)
    exercise("19", f"{SWEEP}, every subgroup: a maximum matching of the "
             "coset intersection graph yields a common transversal")

    e, a, b = s3.one(), s3("(1,3)"), s3("(2,3)")
    s, c, d = s3("(1,2)"), s3("(1,2,3)"), s3("(1,3,2)")
    multiply = permutation_product
    h = frozenset(s3.subgroup([s]))
    assert h == {e, s} and len(h) == 2
    left = {set_product({g}, h, multiply) for g in s3}
    right = {set_product(h, {g}, multiply) for g in s3}
    double_cosets = {set_product(h, set_product({g}, h, multiply), multiply) for g in s3}
    assert double_cosets == {h, frozenset(set(s3) - h)}
    left_ordered = (frozenset({a, c}), frozenset({b, d}))
    right_ordered = (frozenset({a, d}), frozenset({b, c}))
    assert left == {h, *left_ordered} and right == {h, *right_ordered}
    assert all(len(x & y) == 1 for x, y in product(left_ordered, right_ordered))

    common = {
        frozenset(t) for t in combinations(s3, 3)
        if all(len(coset.intersection(t)) == 1 for coset in left | right)
    }
    paired = {
        frozenset({member, *[next(iter(x & y)) for x, y in zip(left_ordered, pairing)]})
        for member in h for pairing in (right_ordered, right_ordered[::-1])
    }
    assert len(common) == len(paired) == 4 and common == paired
    assert frozenset({e, a, b}) in common
    exercise("19", "S3: the two double cosets, both displayed left and right "
             "coset lists outside H, all four singleton intersections and all "
             "four common transversals, including {e,(1 3),(2 3)}", solution=True)


def main():
    groups = list(catalogue())
    s3 = SymmetricGroup(3)
    check_set_product(groups)
    check_coset_definition(groups)
    check_coset_space(groups)
    check_transversal(groups)
    check_integer_examples()
    check_determinants()
    check_exercise_12(groups, s3)
    check_exercise_13(groups)
    check_exercise_16(groups, s3)
    check_exercise_17(groups)
    check_exercise_18(groups)
    check_exercise_19(groups, s3)


if __name__ == "__main__":
    main()
