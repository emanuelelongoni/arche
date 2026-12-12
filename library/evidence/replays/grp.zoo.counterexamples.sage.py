"""Finite least-counterexample searches for the Archē concrete-groups zoo."""

from functools import lru_cache
from itertools import combinations, product
from math import factorial, lcm, prod

from sage.all import libgap as gap
from sage.version import version as sage_version


PREFIX = "grp.zoo.false-"


def size(group):
    return int(gap.Size(group))


def order(element):
    return int(gap.Order(element))


def subgroups(group):
    return list(gap.AllSubgroups(group))


def normal_subgroups(group):
    return list(gap.NormalSubgroups(group))


def representatives(classes):
    return [gap.Representative(cls) for cls in classes]


def isomorphic(left, right):
    if size(left) != size(right):
        return False
    return gap.IsomorphismGroups(left, right) != gap.fail


@lru_cache(maxsize=32)
def small_groups(n):
    assert gap.SmallGroupsAvailable(n) == gap.true, n
    count = int(gap.NumberSmallGroups(n))
    assert count > 0, n
    groups = []
    for index in range(1, count + 1):
        group = gap.SmallGroup(n, index)
        assert size(group) == n
        assert list(map(int, gap.IdGroup(group))) == [n, index]
        groups.append(group)
    return groups


def identify(group):
    index = group_id(group)
    return f"{index} {gap.StructureDescription(group).sage()}"


def group_id(group):
    index = tuple(map(int, gap.IdGroup(group)))
    assert index[0] == size(group)
    return index


def search_orders(predicate, limit, *, through_limit=False):
    first = None
    tested = 0
    for n in range(1, limit + 1):
        groups = small_groups(n)
        failures = [group for group in groups if predicate(group)]
        tested += len(groups)
        if failures and first is None:
            first = (n, failures)
            if not through_limit:
                break
    assert first is not None, (predicate, limit)
    n, failures = first
    return f"{coverage(1, n, limit if through_limit else n, 'orders')}; " + (
        f"{', '.join(map(identify, failures))}; {tested} groups tested"
    )


def coverage(start, first, end, unit, step=1):
    checked = range(start, end + 1, step)
    earlier = range(start, first, step)

    def format_range(values):
        if not values:
            return "none"
        if len(values) == 1:
            return str(values[0])
        return f"{values[0]}-{values[-1]}" + (f" by {step}" if step != 1 else "")

    return (
        f"{unit} checked {format_range(checked)}, no failure at "
        f"{format_range(earlier)}, first failure at {first}"
    )


@lru_cache(maxsize=None)
def dihedral(n):
    # Regular action on pairs (i, j), with r shifting i and s negating i
    # and swapping the two layers. This includes the two degenerate cases.
    r = gap.PermList([j * n + (i + 1) % n + 1 for j in range(2) for i in range(n)])
    s = gap.PermList([(1 - j) * n + (-i) % n + 1 for j in range(2) for i in range(n)])
    group = gap.Group([r, s])
    rotations = gap.Group([r])
    assert size(group) == 2 * n and size(rotations) == n
    assert order(s) == 2 and s * r * s**-1 == r**-1 and s not in rotations
    return group, rotations


def cyclic_index_two(group):
    return [sub for sub in subgroups(group) if 2 * size(sub) == size(group)
            and gap.IsCyclic(sub) == gap.true]


def not_dihedral(group, first_degree):
    n = size(group) // 2
    return n < first_degree or not isomorphic(group, dihedral(n)[0])


def inverting_outside(group, first_degree, nonabelian=False):
    if size(group) % 2 or (nonabelian and gap.IsAbelian(group) == gap.true):
        return False
    # Inversion on the generators of the cyclic subgroup suffices.
    return any(
        b not in sub and all(b * c * b**-1 == c**-1 for c in gap.GeneratorsOfGroup(sub))
        for sub in cyclic_index_two(group) for b in gap.Elements(group)
    ) and not_dihedral(group, first_degree)


def two_generators(group, first_degree):
    n = size(group) // 2
    # The cyclic subgroup has index two, so ANY element outside it
    # completes a generating pair. Require both sides of G ~= D_n to exist.
    return (size(group) % 2 == 0 and n >= first_degree
            and bool(cyclic_index_two(group)) and not_dihedral(group, first_degree))


def prime_exponent(group):
    if gap.IsAbelian(group) == gap.true:
        return False
    orders = {order(x) for x in gap.Elements(group)}
    orders.remove(1)
    return len(orders) == 1 and gap.IsPrimeInt(next(iter(orders))) == gap.true


def product_order(group):
    elements = [(x, order(x)) for x in gap.Elements(group)]
    return any(lcm(a, b) % order(x * y) for (x, a), (y, b) in product(elements, repeat=2))


def repeated(values):
    values = list(values)
    return len(set(values)) < len(values)


def union_of_maximals(group):
    # Every proper subgroup of a finite group lies in a maximal one.
    maximals = list(gap.MaximalSubgroups(group)) if size(group) > 1 else []
    assert all(size(sub) < size(group) and gap.IsSubgroup(group, sub) == gap.true
               for sub in maximals)
    return all(any(x in sub for sub in maximals) for x in gap.Elements(group))


def every_divisor(group):
    # Subgroup order is constant on each subgroup conjugacy class.
    subgroup_orders = {size(sub) for sub in representatives(gap.ConjugacyClassesSubgroups(group))}
    assert subgroup_orders <= set(map(int, gap.DivisorsInt(size(group))))
    return (len(subgroup_orders) == len(gap.DivisorsInt(size(group)))
            and gap.IsNilpotentGroup(group) == gap.false)


def centreless_factors(group):
    if size(gap.Centre(group)) == 1:
        return False
    factors = [sub for sub in subgroups(group) if size(gap.Centre(sub)) == 1]
    return any(
        size(left) * size(right) == size(group) * size(gap.Intersection(left, right))
        for left, right in product(factors, repeat=2)
    )


def is_complement(group, normal, sub):
    return (size(normal) * size(sub) == size(group)
            and size(gap.Intersection(normal, sub)) == 1)


def faithful_action(group, nontrivial):
    if size(gap.Centre(group)) == 1:
        return False
    subs = subgroups(group)
    return any(
        (not nontrivial or size(sub) > 1)
        and is_complement(group, normal, sub)
        and size(gap.Intersection(sub, gap.Centralizer(group, normal))) == 1
        for normal in normal_subgroups(group) if gap.IsAbelian(normal) == gap.true
        for sub in subs
    )


def characteristic_failure(group):
    if gap.IsAbelian(group) == gap.false:
        return False
    generators = list(gap.GeneratorsOfGroup(gap.AutomorphismGroup(group)))
    # Invariance under the generators is equivalent to invariance under all automorphisms.
    return any(gap.Image(auto, sub) != sub for sub in subgroups(group) for auto in generators)


def class_failure(group):
    generators = list(gap.GeneratorsOfGroup(gap.AutomorphismGroup(group)))
    # The class-preserving automorphisms form a subgroup of Aut(G).
    return any(gap.IsConjugate(group, rep, gap.Image(auto, rep)) == gap.false
               for rep in representatives(gap.ConjugacyClasses(group)) for auto in generators)


def quotient_failure(group):
    # Isomorphism type is constant on each subgroup conjugacy class.
    subs = representatives(gap.ConjugacyClassesSubgroups(group))
    return any(
        not any(isomorphic(quotient, sub) for sub in subs)
        for quotient in (gap.FactorGroup(group, normal) for normal in normal_subgroups(group))
    )


def perfect(group):
    return size(group) > 1 and gap.DerivedSubgroup(group) == group


def simple_failure(group):
    # The nontriviality test in perfect excludes the trivial group.
    if not perfect(group) or len(normal_subgroups(group)) != 2:
        return False
    return any(gap.IsConjugate(group, rep, rep**-1) == gap.false
               for rep in representatives(gap.ConjugacyClasses(group)))


def semidirect_products(normal, acting):
    aut = gap.AutomorphismGroup(normal)
    generators = list(gap.GeneratorsOfGroup(acting))
    # Every homomorphism has one tuple of generator images. Their orders
    # divide the generator orders. GAP tests all remaining relations via
    # GroupHomomorphismByImages, which returns fail for an invalid tuple.
    candidates = [[x for x in gap.Elements(aut) if order(g) % order(x) == 0]
                  for g in generators]
    types = {}
    hom_count = 0
    trivial_count = 0
    for images in product(*candidates):
        action = gap.GroupHomomorphismByImages(acting, aut, generators, list(images))
        if action == gap.fail:
            continue
        hom_count += 1
        assert all(gap.Image(action, g) == x for g, x in zip(generators, images))
        if size(gap.Image(action)) == 1:
            trivial_count += 1
            continue
        group = gap.SemidirectProduct(acting, action, normal)
        assert size(group) == size(normal) * size(acting)
        complement = gap.Image(gap.Embedding(group, 1))
        base = gap.Image(gap.Embedding(group, 2))
        assert size(complement) == size(acting) and size(base) == size(normal)
        assert gap.IsNormal(group, base) == gap.true and is_complement(group, base, complement)
        # One representative per isomorphism type, retaining every action as a count.
        index = group_id(group)
        description, count = types.get(index, (gap.StructureDescription(group).sage(), 0))
        types[index] = (description, count + 1)
    assert trivial_count == 1 and sum(count for _, count in types.values()) == hom_count - 1
    return types, hom_count


def semidirect_search(limit):
    tested_pairs = tested_maps = 0
    for n in range(1, limit + 1):
        failures = []
        # A trivial factor only admits the trivial action, so can be omitted.
        for divisor in map(int, gap.DivisorsInt(n)):
            if divisor in (1, n):
                continue
            for normal, acting in product(small_groups(divisor), small_groups(n // divisor)):
                types, hom_count = semidirect_products(normal, acting)
                tested_pairs += 1
                tested_maps += hom_count
                if len(types) > 1:
                    results = ", ".join(f"{index} {description} (actions={count})"
                                        for index, (description, count) in sorted(types.items()))
                    failures.append(f"N={identify(normal)}, H={identify(acting)} "
                                    f"({hom_count} homomorphisms): {results}")
        if failures:
            return (f"{coverage(1, n, n, 'product orders')}; "
                    f"{tested_pairs} ordered nontrivial factor pairs, {tested_maps} homomorphisms; "
                    + "; ".join(failures))
    raise AssertionError("no nonisomorphic products within the search bound")


def reflection_pairs(n, predicate):
    group, rotations = dihedral(n)
    reflections = [x for x in gap.Elements(group) if x not in rotations]
    assert len(reflections) == n and all(order(x) == 2 for x in reflections)
    return any(predicate(group, x, y) for x, y in combinations(reflections, 2))


def normal_outside_rotations(n):
    group, rotations = dihedral(n)
    return any(sub != group and gap.IsSubgroup(rotations, sub) == gap.false
               for sub in normal_subgroups(group))


def splits_centre(n):
    group, _ = dihedral(n)
    return isomorphic(group, gap.DirectProduct(gap.CyclicGroup(2), dihedral(n // 2)[0]))


def equal_order_subgroups(n):
    group, _ = dihedral(n)
    return repeated(map(size, representatives(gap.ConjugacyClassesSubgroups(group))))


def alternating_split(n):
    group = gap.AlternatingGroup(n)
    assert size(group) == (factorial(n) // 2 if n >= 2 else 1)
    # The moved cycle lengths determine cycle type at fixed degree, including fixed points.
    cycle_types = [tuple(sorted(map(int, gap.CycleLengths(rep, list(range(1, n + 1))))))
                   for rep in representatives(gap.ConjugacyClasses(group))]
    return repeated(cycle_types)


def symmetric_group(n):
    group = gap.SymmetricGroup(n)
    assert size(group) == factorial(n)
    return group


def symmetric_extra_normal(n):
    group = symmetric_group(n)
    alt = gap.AlternatingGroup(n)
    return any(1 < size(sub) < size(group) and sub != alt for sub in normal_subgroups(group))


@lru_cache(maxsize=None)
def dicyclic(n):
    free = gap.FreeGroup(2)
    a, b = gap.GeneratorsOfGroup(free)
    quotient_by_relators = gap.eval("function(F, relators) return F / relators; end")
    fp = quotient_by_relators(free, [a**(2 * n), b**2 * a**-n, b * a * b**-1 * a])
    group = gap.Image(gap.IsomorphismPermGroup(fp))
    assert size(group) == 4 * n
    return group


def dicyclic_no_split(n):
    group = dicyclic(n)
    return not any(
        is_complement(group, normal, sub)
        for normal in normal_subgroups(group) if size(normal) == n and gap.IsCyclic(normal) == gap.true
        for sub in subgroups(group) if size(sub) == 4 and gap.IsCyclic(sub) == gap.true
    )


def search_parameter(predicate, start, limit, family, group, step=1):
    for n in range(start, limit + 1, step):
        if predicate(n):
            return f"{coverage(start, n, n, 'parameters', step)}; {family}_{n} {identify(group(n))}"
    raise AssertionError((family, start, limit))


def gl_order(n, q):
    return prod(q**n - q**i for i in range(n))


def gl_search(limit):
    # GL_1 has order q-1 and embeds in every GL_n. GL_3(F_2) has
    # order 168, the order formula increases with q, and GL_3 embeds for n >= 3.
    assert gl_order(3, 2) == 168 > limit
    cases = sorted((gl_order(n, q), n, q) for q in range(2, limit + 2)
                   if gap.IsPrimePowerInt(q) == gap.true
                   for n in (1, 2) if gl_order(n, q) <= limit)
    results, failures = [], []
    for expected_size, n, q in cases:
        gl = gap.GL(n, q)
        sl = gap.SL(n, q)
        field = gap.GF(q)
        unit_matrix = gap.IdentityMat(n, field)
        scalars = gap.Group([x * unit_matrix for x in gap.Elements(field) if x != gap.Zero(field)])
        assert size(gl) == expected_size and size(sl) * (q - 1) == size(gl)
        assert size(scalars) == q - 1
        assert gap.IsNormal(gl, sl) == gap.true and gap.IsSubgroup(gap.Centre(gl), scalars) == gap.true
        intersection = size(gap.Intersection(sl, scalars))
        passes = intersection == 1 and size(sl) * size(scalars) == size(gl) * intersection
        results.append(f"({n},{q}) order {expected_size}: {'passes' if passes else 'fails'}")
        if not passes:
            failures.append((expected_size, n, q, identify(gl)))
    assert failures
    return f"all finite cases through order {limit}; first failure {failures[0]}; " + ", ".join(results)


def main():
    assert gap.LoadPackage("smallgrp") == gap.true
    print(f"Sage {sage_version}, GAP {gap.eval('GAPInfo.Version').sage()}, "
          f"SmallGrp {gap.PackageInfo('smallgrp')[0]['Version'].sage()}", flush=True)

    def report(claim, result):
        print(f"{PREFIX}{claim}: {result}", flush=True)

    report("inverting-element-outside-cyclic-index-two-means-dihedral", "; ".join(
        f"{label}: {search_orders(lambda g: inverting_outside(g, start, nonabelian), 12)}"
        for start, convention in ((3, "strict"), (1, "extended"))
        for nonabelian, label in ((False, convention), (True, f"{convention}, nonabelian"))
    ))
    report("order-and-two-orders-give-dihedral", "; ".join(
        f"{label}: {search_orders(lambda g: two_generators(g, start), 8)}"
        for start, label in ((3, "strict"), (1, "extended"))
    ))
    exponent = search_orders(prime_exponent, 27)
    report("exponent-p-implies-abelian", exponent)
    report("exponent-p-means-abelian", exponent)
    report("group-of-even-order-has-a-central-involution", search_orders(
        lambda g: size(g) % 2 == 0 and all(order(x) != 2 for x in gap.Elements(gap.Centre(g))), 6))
    report("order-of-a-product-divides-lcm", search_orders(product_order, 6))
    report("unique-involution-means-cyclic-or-two-group", search_orders(
        lambda g: size(g) & (size(g) - 1) != 0 and gap.IsCyclic(g) == gap.false
        and sum(order(x) == 2 for x in gap.Elements(g)) == 1, 12))
    report("involutions-are-conjugate", search_orders(
        lambda g: sum(order(rep) == 2 for rep in representatives(gap.ConjugacyClasses(g))) > 1, 8))
    # Prime index is constant on each conjugacy class of maximal subgroups.
    report("a4-maximal-subgroups-have-prime-index", search_orders(
        lambda g: size(g) > 1 and any(gap.IsPrimeInt(size(g) // size(sub)) == gap.false
                                     for sub in gap.MaximalSubgroupClassReps(g)), 12))
    report("no-group-is-a-union-of-proper-subgroups", search_orders(union_of_maximals, 4))
    report("subgroups-of-every-order-means-nilpotent", search_orders(every_divisor, 24))
    report("normal-subgroup-of-prime-order-is-central", search_orders(
        lambda g: any(gap.IsPrimeInt(size(sub)) == gap.true
                      and gap.IsSubgroup(gap.Centre(g), sub) == gap.false
                      for sub in normal_subgroups(g)), 20))
    report("normal-subgroups-of-equal-order-are-isomorphic", search_orders(
        lambda g: any(size(a) == size(b) and not isomorphic(a, b)
                      for a, b in combinations(normal_subgroups(g), 2)), 8))
    report("subgroups-of-abelian-groups-are-characteristic", search_orders(characteristic_failure, 4))
    report("centreless-factor-gives-centreless-product", search_orders(centreless_factors, 12))
    report("faithful-action-gives-trivial-centre", "; ".join(
        f"{label}: {search_orders(lambda g: faithful_action(g, nontrivial), 8)}"
        for nontrivial, label in ((False, "H possibly trivial"), (True, "H nontrivial"))
    ))
    report("nontrivial-semidirect-products-of-same-factors-are-isomorphic", semidirect_search(16))
    report("every-quotient-is-isomorphic-to-a-subgroup", search_orders(quotient_failure, 8))
    report("quotient-by-centre-has-trivial-centre", search_orders(
        lambda g: size(gap.Centre(gap.FactorGroup(g, gap.Centre(g)))) > 1, 8))
    report("abelian-group-has-abelian-automorphism-group", search_orders(
        lambda g: gap.IsAbelian(g) == gap.true
        and gap.IsAbelian(gap.AutomorphismGroup(g)) == gap.false, 4))
    # With |Aut(G)| = |G|, |Inn(G)| = |G|/|Z(G)| is smaller iff |Z(G)| > 1.
    report("aut-isomorphic-to-g-means-all-inner", search_orders(
        lambda g: size(gap.Centre(g)) > 1 and isomorphic(g, gap.AutomorphismGroup(g)), 8))
    report("automorphisms-fix-each-class", search_orders(class_failure, 12))
    report("derived-subgroup-is-always-proper", search_orders(perfect, 60))
    report("elements-of-simple-groups-are-conjugate-to-their-inverses",
           search_orders(simple_failure, 168, through_limit=True))

    for claim, predicate in (
        ("two-reflections-always-generate-dn", lambda n: reflection_pairs(
            n, lambda g, x, y: size(gap.Group([x, y])) != size(g))),
        ("all-reflections-are-conjugate", lambda n: reflection_pairs(
            n, lambda g, x, y: gap.IsConjugate(g, x, y) == gap.false)),
        ("subgroups-of-equal-order-are-conjugate", equal_order_subgroups),
        ("normal-subgroups-of-dn-lie-in-the-rotations", normal_outside_rotations),
    ):
        report(claim, "; ".join(
            f"{label}: {search_parameter(predicate, start, 4, 'D', lambda n: dihedral(n)[0])}"
            for start, label in ((3, "strict"), (1, "extended"))
        ))
    report("dn-splits-off-its-centre", "; ".join(
        f"{label}: {search_parameter(lambda n: not splits_centre(n), start, 8, 'D', lambda n: dihedral(n)[0], step=2)}"
        for start, label in ((6, "strict"), (2, "extended"))
    ))
    report("conjugate-in-sn-means-conjugate-in-an", search_parameter(
        alternating_split, 1, 4, "A", gap.AlternatingGroup))
    report("permutations-of-equal-order-are-conjugate", search_parameter(
        lambda n: repeated(map(order, representatives(gap.ConjugacyClasses(symmetric_group(n))))),
        1, 4, "S", symmetric_group))
    report("normal-subgroups-of-sn-have-index-at-most-two", search_parameter(
        symmetric_extra_normal, 1, 4, "S", symmetric_group))
    report("dicyclic-is-always-cn-by-c4", search_parameter(dicyclic_no_split, 1, 2, "Dic", dicyclic))
    report("gl-is-sl-times-scalars", gl_search(48))


if __name__ == "__main__":
    main()
