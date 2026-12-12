"""Finite replay for the affine two-transitivity criterion and the affine-line holomorph boundary.

Run with: python library/evidence/replays/grp.linear.affine-two-transitive-criterion.sage.py
Every check is exhaustive for the finite case named in its output line. The general
statements are proved in the atoms; these computations test them on small cases.
"""
from itertools import permutations, product

from sage.all import GF, GL, ZZ, VectorSpace, gap
from sage.env import SAGE_VERSION


def affine_maps(points, linear_parts, add=lambda x, y: x + y):
    """All maps v -> h(v) + b, as tuples of images in the order of `points`."""
    return {tuple(add(h[v], b) for v in points) for h in linear_parts for b in points}


def two_transitive(points, maps):
    """`maps` is a group, so it is transitive on ordered pairs of distinct points
    exactly when the orbit of one such pair is the set of all of them."""
    reached = {(m[0], m[1]) for m in maps}
    return len(reached) == len(points) * (len(points) - 1)


def transitive_on_nonzero(points, zero, linear_parts):
    nonzero = [v for v in points if v != zero]
    return {h[nonzero[0]] for h in linear_parts} == set(nonzero)


def check_family(points, zero, linear_parts, label, add=lambda x, y: x + y):
    """Stabiliser of zero, and both directions of the criterion, for one H."""
    maps = affine_maps(points, linear_parts, add)
    assert len(maps) == len(points) * len(linear_parts), label
    index = {v: i for i, v in enumerate(points)}
    stabiliser = {m for m in maps if m[index[zero]] == zero}
    assert stabiliser == {tuple(h[v] for v in points) for h in linear_parts}, label
    # The stabiliser of any point p is the conjugate of H by the translation t_p.
    for p in points:
        minus_p = next(v for v in points if add(p, v) == zero)
        conjugate = {tuple(add(h[add(v, minus_p)], p) for v in points) for h in linear_parts}
        assert {m for m in maps if m[index[p]] == p} == conjugate, label
    lhs = two_transitive(points, maps)
    rhs = transitive_on_nonzero(points, zero, linear_parts)
    assert lhs == rhs, label
    return lhs


def line_cases(q):
    """All subgroups H of F_q^x acting on the line F_q."""
    F = GF(q, "w")
    points = list(F)
    g = F.multiplicative_generator()
    results = []
    for d in ZZ(q - 1).divisors():
        gen = g ** ((q - 1) // d)
        H = [{v: gen ** k * v for v in points} for k in range(d)]
        results.append((int(d), check_family(points, F.zero(), H, f"F_{q}, |H| = {d}")))
    # Only the full group of scalars is transitive on the q - 1 non-zero elements.
    assert all(ok == (d == q - 1) for d, ok in results)
    return results


def space_cases(n, q):
    """Representatives of all conjugacy classes of subgroups H of GL_n(F_q) acting on F_q^n."""
    F = GF(q, "w")
    V = VectorSpace(F, n)
    vectors = list(V)
    points = [tuple(v) for v in vectors]
    zero = tuple(V.zero())
    add = lambda x, y: tuple(a + b for a, b in zip(x, y))
    G = GL(n, F)
    count = passed = 0
    for H in G.conjugacy_classes_subgroups():
        parts = []
        for h in H:
            m = h.matrix()
            parts.append({tuple(v): tuple(m * v) for v in vectors})
        ok = check_family(points, zero, parts, f"F_{q}^{n}, |H| = {H.order()}", add)
        count += 1
        passed += ok
        if H.order() == G.order():
            assert ok, "the full general linear group must pass"
    return count, passed


def additive_automorphisms(q):
    """All bijections of F_q that preserve addition, found by exhaustive search."""
    F = GF(q, "w")
    points = list(F)
    nonzero = [v for v in points if v != 0]
    found = []
    for images in permutations(nonzero):
        phi = dict(zip(nonzero, images))
        phi[F.zero()] = F.zero()
        if all(phi[x + y] == phi[x] + phi[y] for x, y in product(points, repeat=2)):
            found.append(phi)
    scalars = [phi for phi in found if any(all(phi[x] == a * x for x in points) for a in nonzero)]
    return F, points, found, scalars


def main():
    print(f"Sage {SAGE_VERSION}")

    # 1. The criterion and the stabiliser of zero on lines.
    for q in (2, 3, 4, 5, 7, 8, 9, 11, 13):
        results = line_cases(q)
        print(f"line over F_{q}: subgroup orders and two-transitivity {results}")

    # 2. The criterion in higher dimension, over a prime field and an extension field.
    for n, q in ((2, 2), (3, 2), (2, 3), (2, 4)):
        count, passed = space_cases(n, q)
        print(f"F_{q}^{n}: criterion verified for {count} subgroup classes of GL_{n}(F_{q}), "
              f"{passed} of them two-transitive, including the full group")

    # 3. Additive automorphisms against scalars: prime fields and proper extensions.
    for q in (2, 3, 5, 7):
        F, points, found, scalars = additive_automorphisms(q)
        assert len(found) == len(scalars) == q - 1
        print(f"F_{q}: {len(found)} additive automorphisms, all of them scalar")
    for q, expected in ((4, 6), (8, 168), (9, 48)):
        F, points, found, scalars = additive_automorphisms(q)
        # The count is the order of GL_n(F_p) for q = p^n, and the index of the scalars is at least 2.
        assert expected == GL(F.degree(), GF(F.characteristic())).order()
        assert expected % (q - 1) == 0 and expected // (q - 1) >= 2
        assert len(found) == expected and len(scalars) == q - 1 and expected > q - 1
        print(f"F_{q}: {len(found)} additive automorphisms, {len(scalars)} scalar")

    # 4. The witness over the field of four elements.
    F, points, found, scalars = additive_automorphisms(4)
    w = F.gen()
    assert w ** 2 == w + 1
    square = {x: x ** 2 for x in points}
    assert square in found and square not in scalars
    assert square[F.zero()] == 0 and square[F.one()] == 1 and square[w] == w + 1 and square[w + 1] == w
    affine = affine_maps(points, scalars)
    holomorph = affine_maps(points, found)
    assert len(affine) == 12 and len(holomorph) == 24 and affine < holomorph
    assert two_transitive(points, affine) and two_transitive(points, holomorph)
    # No affine map fixes 0 and 1 except the identity; the squaring map does.
    i0, i1 = points.index(F.zero()), points.index(F.one())
    assert [m for m in affine if m[i0] == 0 and m[i1] == 1] == [tuple(points)]
    as_perm = lambda maps: gap.Group([gap.PermList([points.index(y) + 1 for y in m]) for m in maps])
    A, H = as_perm(affine), as_perm(holomorph)
    assert str(gap.StructureDescription(A)) == "A4" and str(gap.StructureDescription(H)) == "S4"
    assert int(gap.Transitivity(A, list(range(1, 5)))) == 2
    print("F_4: squaring is additive and not scalar; Aff(F_4) = A4 of order 12 inside the holomorph S4 of order 24")

    # 5. The prime-field comparison: F_5 with all scalars and with the subgroup {1, -1}.
    F = GF(5)
    points = list(F)
    full = affine_maps(points, [{v: a * v for v in points} for a in F if a != 0])
    pm = affine_maps(points, [{v: a * v for v in points} for a in (F(1), F(-1))])
    assert len(full) == 20 and two_transitive(points, full)
    assert len(pm) == 10 and not two_transitive(points, pm)
    assert not any(m[0] == 0 and m[1] == 2 for m in pm)
    print("F_5: the 20 affine maps are two-transitive; the 10 maps x -> +-x + b are not")


if __name__ == "__main__":
    main()
