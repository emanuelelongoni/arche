"""Finite Sage/GAP replay of the exceptional degree-six automorphism atoms."""

from collections import Counter
from itertools import permutations
from math import factorial

from sage.all import libgap as gap
from sage.version import version


def cycle(*points):
    images = list(range(1, max(points) + 1))
    for point, image in zip(points, points[1:] + points[:1]):
        images[point - 1] = image
    return gap.PermList(images)


def cycle_type(element, degree):
    return tuple(sorted(map(int, gap.CycleLengths(element, list(range(1, degree + 1))))))


def point_stabilisers(group, degree):
    return [group.Stabilizer(point) for point in range(1, degree + 1)]


def check_index_subgroups():
    # The low-index algorithm returns one subgroup per conjugacy class.
    low_index = gap.eval("""
        function(G, n)
            local iso, subgroups;
            if n = 1 then return [G]; fi;
            iso := IsomorphismFpGroup(G);
            subgroups := LowIndexSubgroupsFpGroup(Image(iso), n);
            return List(Filtered(subgroups, H -> Index(Image(iso), H) = n),
                        H -> PreImage(iso, H));
        end
    """)
    for n in range(1, 8):
        group = gap.SymmetricGroup(n)
        points = point_stabilisers(group, n)
        classes = [group.ConjugacyClassSubgroups(rep) for rep in low_index(group, n)]
        sizes = sorted(int(cls.Size()) for cls in classes)
        assert sizes == ([6, 6] if n == 6 else [1 if n <= 2 else n]), (n, sizes)
        for cls in classes:
            representative = cls.Representative()
            assert int(group.Index(representative)) == n
            assert bool(gap.IsConjugate(group, representative, points[0])) or n == 6
        if n == 6:
            assert sum(bool(gap.IsConjugate(group, cls.Representative(), points[0]))
                       for cls in classes) == 1
        for cls in classes:
            subgroups = cls.AsList() if n <= 6 else [cls.Representative()]
            for subgroup in subgroups:
                is_point = subgroup in points
                assert int(subgroup.Size()) == factorial(n - 1)
                if n == 6:
                    assert gap.IsomorphismGroups(subgroup, gap.SymmetricGroup(5)) != gap.fail
                    assert bool(subgroup.IsTransitive(list(range(1, 7)))) == (not is_point)
                # GAP composes permutations as right actions. Its product H*x
                # is xH in the atom's convention, and right multiplication in
                # GAP is left multiplication in that convention.
                cosets = group.RightCosets(subgroup)
                action = group.ActionHomomorphism(cosets, gap.OnRight)
                assert bool(action.IsInjective()) and int(action.Image().Size()) == factorial(n)
                assert action.Image(subgroup) == group.Stabilizer(1 + list(cosets).index(
                    gap.RightCoset(subgroup, group.One())))
                generators = group.GeneratorsOfGroup()
                assert (signature(action, generators) in
                        conjugation_signatures(group, generators)) == is_point
        checked = "one per class" if n == 7 else "all subgroups"
        representatives = [(str(cls.Representative().GeneratorsOfGroup()), int(cls.Size()))
                           for cls in classes]
        print(f"S{n} index {n}: classes (representative generators, size) {representatives}; coset actions checked for {checked}")


def check_s5_action():
    group = gap.SymmetricGroup(5)
    words = [(1, 2, *tail) for tail in permutations((3, 4, 5))]
    generators = [cycle(*word) for word in words]
    subgroups = [gap.Group(generator) for generator in generators]
    order_five = [element for element in group.Elements() if int(element.Order()) == 5]
    assert len(order_five) == 24
    assert all(int(subgroup.Size()) == 5 for subgroup in subgroups)
    assert all(sum(element in subgroup for subgroup in subgroups) == 1 for element in order_five)
    assert all([element for element in subgroup.Elements() if element != group.One() and element.Cycle(1)[1] == 2] == [gen]
               for subgroup, gen in zip(subgroups, generators))
    for subgroup in subgroups:
        normaliser = group.Normalizer(subgroup)
        assert int(normaliser.Size()) == 20
        assert Counter(cycle_type(g, 5) for g in normaliser.Elements()) == {
            (1, 1, 1, 1, 1): 1, (5,): 4, (1, 2, 2): 5, (1, 4): 10,
        }
    # GAP's right-action product g^-1 * Q * g relabels the points of Q by g.
    # Verify that convention independently against literal cycle relabelling.
    action = group.ActionHomomorphism(subgroups, gap.OnPoints)
    assert bool(action.IsInjective())
    image = action.Image()
    assert int(image.Size()) == 120 and bool(image.IsTransitive(list(range(1, 7))))
    assert int(gap.SymmetricGroup(6).Index(image)) == 6
    rows = [
        (cycle(1, 2), (1, 1, 1, 2), cycle(1, 6) * cycle(2, 4) * cycle(3, 5), (2, 2, 2)),
        (cycle(1, 2) * cycle(3, 4), (1, 2, 2), cycle(1, 5) * cycle(3, 6), (1, 1, 2, 2)),
        (cycle(1, 2, 3), (1, 1, 3), cycle(1, 3, 4) * cycle(2, 5, 6), (3, 3)),
        (cycle(1, 2, 3, 4), (1, 4), cycle(1, 4, 5, 2), (1, 1, 4)),
        (cycle(1, 2, 3, 4, 5), (5,), cycle(2, 4, 6, 5, 3), (1, 5)),
        (cycle(1, 2, 3) * cycle(4, 5), (2, 3), cycle(1, 5, 4, 2, 3, 6), (6,)),
    ]
    for g, source_type, expected, target_type in rows:
        actual = action.Image(g)
        for i, word in enumerate(words, start=1):
            relabelled = cycle(*(int(gap.OnPoints(point, g)) for point in word))
            target = int(gap.OnPoints(i, actual))
            assert relabelled in subgroups[target - 1], (g, i, relabelled, target)
        assert actual == expected, (g, actual, expected)
        assert cycle_type(g, 5) == source_type and cycle_type(actual, 6) == target_type
    assert {row[1] for row in rows} == {cycle_type(g, 5) for g in group.Elements()} - {(1,) * 5}
    print("S5 on six subgroups: numbering, action, all six table permutations and cycle types, and all normaliser counts passed")


def signature(mapping, generators):
    return tuple(str(mapping.Image(g)) for g in generators)


def conjugation_signatures(group, generators):
    return {tuple(str(g ** s) for g in generators) for s in group.Elements()}


def image_subgroup(mapping, subgroup):
    return gap.Group([mapping.Image(g) for g in subgroup.GeneratorsOfGroup()], subgroup.One())


def check_symmetric_automorphisms():
    for n in range(1, 7):
        group = gap.SymmetricGroup(n)
        automorphisms = group.AutomorphismGroup()
        generators = group.GeneratorsOfGroup()
        inner = conjugation_signatures(group, generators)
        points = point_stabilisers(group, n)
        maps = list(automorphisms.Elements())
        assert len({signature(a, generators) for a in maps}) == int(automorphisms.Size())
        for a in maps:
            assert (signature(a, generators) in inner) == (image_subgroup(a, points[0]) in points)
        print(f"S{n}: point-stabiliser criterion holds for all {len(maps)} automorphisms")

    assert len(maps) == 1440 and len(inner) == 720
    outer = [a for a in maps if signature(a, generators) not in inner]
    assert len(outer) == 720
    representative = outer[0]
    # Explicitly compare the entire outer set with the coset of the inner
    # group. The index-two quotient then also gives closure of outer products
    # into the inner group. Check the square of the representative directly.
    representatives_images = [representative.Image(g) for g in generators]
    assert conjugation_signatures(group, representatives_images) == {
        signature(a, generators) for a in outer
    }
    assert tuple(str(representative.Image(g)) for g in representatives_images) in inner

    swaps = [((1, 1, 1, 1, 2), (2, 2, 2)), ((1, 1, 1, 3), (3, 3)), ((6,), (1, 2, 3))]
    targets = {a: b for pair in swaps for a, b in (pair, pair[::-1])}
    sizes = {(1,) * 6: 1, (1, 1, 2, 2): 45, (1, 1, 4): 90, (2, 4): 90, (1, 5): 144}
    for (a, b), size in zip(swaps, (15, 40, 120)):
        sizes[a] = sizes[b] = size
    assert Counter(cycle_type(g, 6) for g in group.Elements()) == sizes
    for g in group.Elements():
        source = cycle_type(g, 6)
        assert cycle_type(representative.Image(g), 6) == targets.get(source, source)
    transitive = [image_subgroup(representative, point) for point in points]
    assert len(gap.Set(transitive)) == 6 and all(q not in points for q in transitive)
    assert all(bool(q.IsTransitive(list(range(1, 7)))) for q in transitive)
    assert gap.Set([image_subgroup(representative, q) for q in transitive]) == gap.Set(points)
    assert int(automorphisms.Center().Size()) == 1
    direct_product = gap.DirectProduct(group, gap.CyclicGroup(gap.IsPermGroup, 2))
    assert int(direct_product.Center().Size()) == 2
    print("Aut(S6): 1440 maps, Inn index 2, outer coset checked; all 11 class sizes and the exchanges of element and subgroup classes checked for a representative; centres 1 and 2")
    return group, maps


def check_alternating_automorphisms(symmetric, symmetric_maps):
    group = gap.AlternatingGroup(6)
    generators = group.GeneratorsOfGroup()
    automorphisms = group.AutomorphismGroup()
    all_maps = {signature(a, generators) for a in automorphisms.Elements()}
    restricted = {signature(a, generators) for a in symmetric_maps}
    assert int(automorphisms.Size()) == len(all_maps) == 1440
    assert all(all(a.Image(g) in group for g in generators) for a in symmetric_maps)
    assert len(restricted) == len(symmetric_maps) and restricted == all_maps
    conjugations = conjugation_signatures(symmetric, generators)
    inner = conjugation_signatures(group, generators)
    assert len(conjugations) == 720 and len(inner) == 360
    assert inner <= conjugations <= all_maps
    classes = {(1, 1, 1, 3), (3, 3)}
    order_three = [(g, cycle_type(g, 6)) for g in group.Elements() if int(g.Order()) == 3]
    assert Counter(kind for _, kind in order_three) == {kind: 40 for kind in classes}
    for a in automorphisms.Elements():
        in_image = signature(a, generators) in conjugations
        for g, kind in order_three:
            expected = kind if in_image else next(iter(classes - {kind}))
            assert cycle_type(a.Image(g), 6) == expected
    print("Aut(A6): 1440 distinct restrictions, all automorphisms reached; S6-conjugations index 2, Inn index 4; all order-3 class actions checked")


if __name__ == "__main__":
    gap_version = gap.eval("GAPInfo.Version").sage()
    print(f"Sage {version}, GAP {gap_version}", flush=True)
    check_index_subgroups()
    check_s5_action()
    check_alternating_automorphisms(*check_symmetric_automorphisms())
