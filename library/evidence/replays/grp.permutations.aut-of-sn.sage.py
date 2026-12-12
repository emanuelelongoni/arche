"""Finite Sage/GAP replay for the symmetric and alternating automorphism atoms."""

from itertools import combinations
from math import factorial
from pathlib import Path
import re

from sage.all import libgap
from sage.version import version


def cycle(*points):
    images = list(range(1, max(points) + 1))
    for point, image in zip(points, points[1:] + points[:1]):
        images[point - 1] = image
    return libgap.PermList(images)


def product(*permutations):
    # GAP acts on the right, so reverse the factors for the library convention.
    result = libgap.PermList([1])
    for permutation in reversed(permutations):
        result *= permutation
    return result


def support(permutation):
    return set(permutation.MovedPoints().sage())


def class_size(n, length, k):
    numerator = factorial(n)
    denominator = length**k * factorial(k) * factorial(n - length*k)
    quotient, remainder = divmod(numerator, denominator)
    assert remainder == 0
    return quotient


def check_classes():
    example = Path("library/atoms/permutations/"
                   "grp.permutations.eg-class-sizes-of-orders-two-and-three-up-to-degree-nine.yaml")
    table = {}
    for line in example.read_text().splitlines():
        row = re.fullmatch(r"\s*\| ([2-9]) \| (.*?) \| (.*?) \|", line)
        if row:
            n, twos, threes = row.groups()
            assert int(n) not in table
            table[int(n)] = [
                [int(number) for number in re.findall(r"\d+", cell)]
                for cell in (twos, threes)
            ]
    assert set(table) == set(range(2, 10))
    for n in range(2, 10):
        classes = libgap.SymmetricGroup(n).ConjugacyClasses()
        for length, expected_table in zip((2, 3), table[n]):
            found = {}
            for conjugacy_class in classes:
                p = conjugacy_class.Representative()
                if int(p.Order()) == length:
                    cycle_type = tuple(sorted(libgap.CycleLengths(p, list(range(1, n + 1))).sage()))
                    assert cycle_type not in found
                    found[cycle_type] = int(conjugacy_class.Size())
            expected = {
                (1,)*(n - length*k) + (length,)*k: class_size(n, length, k)
                for k in range(1, n//length + 1)
            }
            assert found == expected, (n, length, found, expected)
            assert list(expected.values()) == expected_table, (n, length, expected_table)
        print(f"S{n} class sizes by k (orders 2, 3): {table[n]}")
    for length, equal_expected, smaller_expected in (
        (2, [(6, 3)], [(4, 2)]), (3, [(6, 2)], [])
    ):
        equal, smaller = [], []
        for n in range(length, 301):
            first = class_size(n, length, 1)
            for k in range(2, n//length + 1):
                size = class_size(n, length, k)
                if size == first:
                    equal.append((n, k))
                elif size < first:
                    smaller.append((n, k))
        assert equal == equal_expected and smaller == smaller_expected
        print(f"Order {length} formulas through degree 300: equal {equal}, smaller {smaller}")


def three_cycles(n):
    return [cycle(*oriented) for a, b, c in combinations(range(1, n + 1), 3)
            for oriented in ((a, b, c), (a, c, b))]


def check_centralisers():
    for n, expected in enumerate((1, 2, 3, 1, 1, 1, 1, 1), start=1):
        symmetric = libgap.SymmetricGroup(n)
        size = int(symmetric.Centralizer(libgap.AlternatingGroup(n)).Size())
        assert size == expected
        print(f"C_S{n}(A{n}) order: {size}")
        if 4 <= n <= 7:
            cycles = three_cycles(n)
            commuting = [p for p in symmetric.Elements() if all(p*u == u*p for u in cycles)]
            assert commuting == [symmetric.One()]
            print(f"S{n}: only the identity commutes with every 3-cycle")


def check_products():
    swaps = [cycle(a, b) for a, b in combinations(range(1, 8), 2)]
    for s, t in combinations(swaps, 2):
        assert (int(product(s, t).Order()) == 3) == bool(support(s) & support(t))
    print("S7: transposition product criterion on every distinct pair")

    cycles = [(u, support(u)) for u in three_cycles(7)]
    for u, u_support in cycles:
        for v, v_support in cycles:
            common = u_support & v_support
            same_direction = len(common) == 2 and any(
                u.Cycle(a)[1] == v.Cycle(a)[1] and int(u.Cycle(a)[1]) in common
                for a in common
            )
            assert (int(product(u, v).Order()) == 2) == same_direction
    print("S7: 3-cycle product criterion on every ordered pair")

    for i in range(4, 8):
        assert product(cycle(1, 2), cycle(1, 3), cycle(1, i)) == cycle(1, i, 3, 2)
    for i in range(5, 8):
        assert product(cycle(1, 2, 3), cycle(1, 2, 4), cycle(1, 2, i)) == cycle(1, 4, 2, i, 3)
    for i in range(2, 8):
        for j in range(2, 8):
            if i != j:
                assert product(cycle(1, i), cycle(1, j)) == cycle(1, j, i)
                if min(i, j) >= 3:
                    assert product(cycle(1, 2, i), cycle(1, 2, j)) == product(cycle(1, i), cycle(2, j))
    print("S7: all four displayed identity families with admissible indices")


# All comparisons of automorphisms use the images of one fixed generating set.
conjugation_signatures = libgap.eval("""
function(ambient, generators)
    return Set(List(Elements(ambient),
        s -> List(generators, x -> x ^ s)));
end
""")
automorphism_signatures = libgap.eval("""
function(automorphisms, generators)
    return Set(List(automorphisms, a -> List(generators, x -> Image(a, x))));
end
""")
preserving = libgap.eval("""
function(automorphisms, cycles)
    local targets;
    targets := Set(cycles);
    return Filtered(automorphisms, a -> ForAll(targets, x -> Image(a, x) in targets));
end
""")


def check_recipe(n, group, automorphisms, length):
    identity = group.One()
    generators = group.GeneratorsOfGroup()
    automorphism = next(a for a in automorphisms if any(a.Image(g) != g for g in generators))
    first_tip = length
    if length == 2:
        images = [automorphism.Image(cycle(1, i)) for i in range(first_tip, n + 1)]
        common = set.intersection(*(support(u) for u in images))
        assert len(common) == 1
        points = list(common)
    else:
        images = [automorphism.Image(cycle(1, 2, i)) for i in range(first_tip, n + 1)]
        common = set.intersection(*(support(u) for u in images))
        assert len(common) == 2
        a, b = common
        if int(images[0].Cycle(a)[1]) != b:
            a, b = b, a
        assert all(int(image.Cycle(a)[1]) == b for image in images)
        points = [a, b]
    for image in images:
        tip, = support(image) - common
        points.append(tip)
    assert sorted(points) == list(range(1, n + 1))
    sigma = libgap.PermList(points)
    assert sigma != identity
    assert all(automorphism.Image(g) == product(sigma, g, sigma.Inverse()) for g in generators)
    print(f"{'S' if length == 2 else 'A'}{n}: reconstructed nonidentity conjugator {points}")


def check_automorphisms(alternating, expected_orders):
    for n, expected in enumerate(expected_orders, start=1):
        ambient = libgap.SymmetricGroup(n)
        group = libgap.AlternatingGroup(n) if alternating else ambient
        name = f"{'A' if alternating else 'S'}{n}"
        automorphism_group = group.AutomorphismGroup()
        size = int(automorphism_group.Size())
        assert size == expected, (name, size, expected)
        automorphisms = automorphism_group.Elements()
        generators = group.GeneratorsOfGroup()
        all_maps = automorphism_signatures(automorphisms, generators)
        assert len(all_maps) == size
        inner_maps = conjugation_signatures(group, generators)
        if alternating:
            ambient_maps = conjugation_signatures(ambient, generators)
            if n in (4, 5, 7, 8):
                assert ambient_maps == all_maps and len(ambient_maps) == factorial(n)
                assert len(inner_maps) == int(group.Size())
                assert bool(libgap.IsSubset(ambient_maps, inner_maps))
                print(f"Aut({name}) order {size}: unique S{n} conjugators, precisely even ones inner")
            else:
                print(f"Aut({name}) order {size}")
        else:
            ambient_maps = inner_maps
            all_inner = all_maps == inner_maps
            assert all_inner == (n != 6)
            print(f"Aut({name}) order {size}: all inner = {all_inner}")

        if not alternating and 3 <= n <= 6:
            swaps = [cycle(a, b) for a, b in combinations(range(1, n + 1), 2)]
            selected = preserving(automorphisms, swaps)
            assert automorphism_signatures(selected, generators) == inner_maps
            assert len(selected) == (720 if n == 6 else size)
            print(f"{name}: {len(selected)} transposition-preserving automorphisms, all inner")

        if (3 if alternating else 4) <= n <= 6:
            selected = preserving(automorphisms, three_cycles(n))
            assert automorphism_signatures(selected, generators) == ambient_maps
            assert len(selected) == (720 if n == 6 else size)
            print(f"{name}: {len(selected)} 3-cycle-preserving automorphisms, all S{n} conjugations")

        if not alternating and n == 5:
            check_recipe(n, group, automorphisms, 2)
        if alternating and n == 7:
            check_recipe(n, group, automorphisms, 3)


if __name__ == "__main__":
    gap_version = libgap.eval("GAPInfo.Version").sage()
    print(f"Sage {version}, GAP {gap_version}", flush=True)
    check_classes()
    check_centralisers()
    check_products()
    check_automorphisms(False, (1, 1, 6, 24, 120, 1440, 5040))
    check_automorphisms(True, (1, 1, 2, 24, 120, 1440, 5040, 40320))
