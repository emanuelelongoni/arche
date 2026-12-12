"""Finite case checks for the audited units of lesson 03-index."""

from sage.all import *

from dataclasses import dataclass


MAX_ORDER = 24


@dataclass
class GroupCases:
    label: tuple
    elements: tuple
    subgroups: tuple
    left: dict
    right: dict
    orders: dict
    ranks: dict
    heights: dict

    @property
    def size(self):
        return self.label[0]

    @property
    def whole(self):
        return self.subgroups[-1]


def catalogue():
    for order in range(1, MAX_ORDER + 1):
        assert libgap.SmallGroupsAvailable(order) == libgap.true, order
        count = int(libgap.NumberSmallGroups(order))
        assert count > 0, order
        for number in range(1, count + 1):
            group = libgap.SmallGroup(order, number)
            elements = tuple(group.AsList())
            subgroups = tuple(sorted(
                (frozenset(h.AsList()) for h in libgap.AllSubgroups(group)),
                key=len,
            ))
            label = (order, number)
            assert len(elements) == order and subgroups[-1] == frozenset(elements), label
            assert subgroups[0] == {group.One()}, label
            assert len(set(subgroups)) == len(subgroups), label
            left = {
                h: {g: frozenset(g * x for x in h) for g in elements}
                for h in subgroups
            }
            right = {
                h: {frozenset(x * g for x in h) for g in elements}
                for h in subgroups
            }
            orders = {g: int(g.Order()) for g in elements}

            # Extend each subgroup by one element. The first overgroup
            # containing that element is the unique subgroup they generate.
            ranks = {subgroups[0]: 0}
            heights = {}
            for h in subgroups:
                heights[h] = max((heights[k] + 1 for k in heights if k < h), default=0)
                for g in subgroups[-1] - h:
                    generated = next(k for k in subgroups if g in k and h < k)
                    rank = ranks[h] + 1
                    ranks[generated] = min(rank, ranks.get(generated, rank))

            yield GroupCases(label, elements, subgroups, left, right, orders, ranks, heights)


def report(atom, cases):
    print(f"{atom}: {cases}", flush=True)


def exercise(number, cases):
    report(f"x.grp.cosets.index.{number}", cases)


def check_index(groups, sweep):
    for group in groups:
        for h in group.subgroups:
            cosets = set(group.left[h].values())
            index = len(cosets)
            assert index == len(group.right[h]), group.label
            assert index * len(h) == group.size, group.label
            assert (index == 1) == (h == group.whole), group.label
            if index == 1:
                assert cosets == {h}, group.label
            if len(h) == 1:
                assert index == group.size, group.label
                assert cosets == {frozenset({g}) for g in group.elements}, group.label
    report("grp.cosets.index",
           f"{sweep}, every subgroup: left and right coset counts, order quotient, "
           "index one exactly for the whole group, and singleton cosets of the trivial subgroup")


def check_empty_tower(groups, sweep):
    for group in groups:
        assert len(set(group.left[group.whole].values())) == prod(()) == 1, group.label
    report("grp.cosets.index-multiplicative.proof-refine-the-partition",
           f"{sweep}, length-zero tower only: self-index and empty product both 1")


def quotient_invariants(rank, generators):
    """Return free rank and the nontrivial torsion factors of the lattice quotient."""
    relations = matrix(ZZ, len(generators), rank, [x for row in generators for x in row])
    diagonal = [d for d in relations.smith_form()[0].diagonal() if d]
    return rank - len(diagonal), tuple(d for d in diagonal if d != 1)


def relative_residues(ambient_step, subgroup_step):
    # Scaling the ambient generator to 1 identifies this quotient with ZZ/nZZ.
    n, remainder = ZZ(subgroup_step).quo_rem(ambient_step)
    assert remainder == 0 and n > 0
    return tuple(int(r) for r in Integers(n))


def check_lattice_cases():
    assert quotient_invariants(1, [(2,)]) == (0, (2,))
    assert quotient_invariants(1, [(3,)]) == (0, (3,))
    assert quotient_invariants(1, [(6,)]) == (0, (6,))
    assert relative_residues(1, 2) == (0, 1)
    assert relative_residues(2, 6) == (0, 1, 2)
    assert relative_residues(1, 6) == (0, 1, 2, 3, 4, 5)
    assert all(matrix(ZZ, [[step]]).rank() == 1 for step in (1, 2, 6))
    report("grp.cosets.index-multiplicative.proof-divide-orders.comparison",
           "6Z <= 2Z <= Z: quotient indices 2, 3, 6 by residues and all three groups of rank 1")
    report("grp.cosets.false-proper-subgroup-infinite-index.witness",
           "2Z < Z: quotient residues 0 and 1, giving index 2")

    assert quotient_invariants(2, [(0, 1)]) == (1, ())
    assert quotient_invariants(2, [(0, 2)]) == (1, (2,))
    assert Integers(2)(1) != 0
    exercise("03.solution",
             "Z^2 witness: quotients by {0} x Z and {0} x 2Z have invariants Z and Z x C2, "
             "respectively, so both indices are countably infinite; the vertical unit vector "
             "distinguishes the two subgroups")
    exercise("05.solution",
             "6Z <= 2Z <= Z: successive indices 2 and 3 by residues and all three groups of rank 1")

    assert matrix(ZZ, [[1, 0]]).rank() == 1
    assert quotient_invariants(2, [(1, 0)]) == (1, ())
    assert matrix(ZZ, 0, 1).rank() == 0
    exercise("06.solution",
             "horizontal subgroup of Z^2 has rank 1 and quotient Z; the zero subgroup of Z has rank 0")

    integers = AdditiveAbelianGroup([0])
    zero = AdditiveAbelianGroup([])
    assert integers.gen(0).order() == Infinity
    assert zero.cardinality() == zero.zero().order() == 1
    assert quotient_invariants(1, []) == (1, ())
    exercise("07.solution",
             "Z with H={0}: H has one element of order 1, the generator 1 has infinite order, "
             "and Z/H is free of rank 1")

    rationals = VectorSpace(QQ, 1)
    assert rationals.quotient(rationals).cardinality() == 1
    exercise("10.solution", "Q as its own additive subgroup: index 1")

    transversal = relative_residues(1, 2)
    generators = {1}
    symmetric = generators | {-x for x in generators}
    assert gcd(list(generators)) == 1
    assert transversal == (0, 1)
    positive = {x + t - (x + t) % 2 for x in generators for t in transversal}
    all_steps = {x + t - (x + t) % 2 for x in symmetric for t in transversal}
    assert positive == {0, 2} and all_steps == {-2, 0, 2}
    assert gcd(list(positive)) == gcd(list(all_steps)) == 2
    exercise("16.solution",
             "Z generated by {1}, H=2Z and T={0,1}: R={-2,0,2} and R_X={0,2}, both generating 2Z")


def check_tower_problems(groups, sweep):
    for group in groups:
        for h in group.subgroups:
            h_cosets = group.left[h]
            gh = len(set(h_cosets.values()))
            for k in group.subgroups:
                if not k <= h:
                    continue
                k_cosets = group.left[k]
                gk = len(set(k_cosets.values()))
                hk = len({k_cosets[x] for x in h})
                # Exercise 03(c,d), including the finite restriction of (c).
                assert gh != gk or h == k, group.label
                assert gk % hk == 0, group.label
                # Exercise 05: the proposed conclusion and the finite
                # order-quotient calculations in steps (2) through (4).
                assert gk == gh * hk, group.label
                assert gh * len(h) == gk * len(k) == group.size, group.label
                assert hk * len(k) == len(h), group.label
                # Exercise 14: surjective map and the restricted coset family.
                relation = set((k_cosets[x], h_cosets[x]) for x in group.elements)
                assert len(relation) == gk, group.label
                assert len({coarse for _, coarse in relation}) == gh <= gk, group.label
                assert hk <= gk, group.label
    exercise("03",
             f"{sweep}, all towers: (c) equality of indices forces equality in finite groups, "
             "and (d) divisibility; (a) and (b) have no finite ambient instances")
    exercise("05",
             f"{sweep}, all towers: finite order quotients and the tower-law conclusion; "
             "the finiteness inference has no finite counterexample")
    exercise("14",
             f"{sweep}, all towers and representatives: well-definedness and surjectivity "
             "of gK -> gH and both finite index inequalities")


def check_other_finite_problems(groups, sweep):
    assert sum(m for _, m in factor(12)) == 3
    for group in groups:
        # All positive powers are represented by one period of the power maps.
        exponent = lcm(list(group.orders.values()))
        image_sizes = [
            len({g ** m for g in group.elements})
            for m in range(1, int(exponent) + 1)
        ]
        power_surjective = all(size == group.size for size in image_sizes)
        for h in group.subgroups:
            # Exercise 07(a) is automatic on a finite ambient group, but the
            # hypothesis and conclusion are both evaluated on every element.
            assert all(group.orders[g] > 0 for g in h), group.label
            assert all(group.orders[g] > 0 for g in group.elements), group.label
            assert not power_surjective or h == group.whole, group.label

            # Minimum generator counts suffice for every finite generating set:
            # increasing the size of X only increases the claimed upper bound.
            index = len(set(group.left[h].values()))
            assert group.ranks[h] <= 2 * index * group.ranks[group.whole], group.label

        if group.size > 1:
            omega = sum(m for _, m in factor(group.size))
            assert group.heights[group.whole] <= omega, group.label
            assert 2 ** omega <= group.size, group.label
            assert 2 ** group.ranks[group.whole] <= group.size, group.label
            if max(group.orders.values()) == 2:
                assert group.size == 2 ** omega, group.label
                assert group.heights[group.whole] == group.ranks[group.whole] == omega, group.label

    exercise("07",
             f"{sweep}, every subgroup and element: (a) torsion implication, automatic for finite "
             "ambient groups; (b) has no finite witness")

    # An index-two quotient of Q would be killed by 2 and hence would factor
    # through Q/2Q. The image of doubling is the span of 2 in the 1D Q-space.
    rationals = VectorSpace(QQ, 1)
    doubled = rationals.subspace([rationals([2])])
    assert rationals.quotient(doubled).cardinality() == 1
    exercise("10",
             f"{sweep}, every subgroup and power map over a full exponent period: "
             "(a) the hypothesis holds only for the trivial group, which has no proper subgroup; "
             "(b) Q/2Q has one element, ruling out an index-2 subgroup of Q")
    exercise("11",
             f"{sweep} with order > 1: maximum strict tower lengths, minimum generating-set sizes, "
             "and equality for elementary abelian 2-groups; Omega(12)=3")
    exercise("16",
             f"{sweep}, every subgroup: minimum generator counts verify the bound "
             "2[G:H]|X| for every generating set X")


def check_hyperplanes(prime, rank, expected):
    space = VectorSpace(GF(prime), rank)
    hyperplanes = {frozenset(tuple(v) for v in h) for h in space.subspaces(rank - 1)}
    kernels = {
        frozenset(tuple(v) for v in space if a.dot_product(v) == 0)
        for a in space if a
    }
    assert kernels == hyperplanes
    assert all(prime * len(h) == space.cardinality() for h in hyperplanes)
    assert len(hyperplanes) == len(list(space.subspaces(1))) == expected


def check_index_counts():
    for rank, expected in ((1, 1), (2, 3), (3, 7)):
        check_hyperplanes(2, rank, expected)
    exercise("17",
             "Z^n for n=1,2,3 via the exact quotients modulo 2: 1, 3, 7 subgroups of index 2")
    check_hyperplanes(3, 2, 4)
    exercise("17.solution",
             "Z^n for n=1,2,3: parity kernels give 1, 3, 7 index-2 subgroups; "
             "Z^2 modulo 3: 4 index-3 subgroups and 4 lines in F_3^2")


def main():
    groups = list(catalogue())
    sweep = f"all {len(groups)} Small Groups library groups of orders 1 through {MAX_ORDER}"
    check_index(groups, sweep)
    check_empty_tower(groups, sweep)
    check_lattice_cases()
    check_tower_problems(groups, sweep)
    check_other_finite_problems(groups, sweep)
    check_index_counts()


if __name__ == "__main__":
    main()
