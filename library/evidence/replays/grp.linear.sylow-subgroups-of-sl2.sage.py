"""Finite SageMath and GAP checks for the SL(2) Sylow atoms and GL(2) witness."""

from itertools import product

from sage.all import GF, diagonal_matrix, identity_matrix, matrix, vector
from sage.libs.gap.libgap import libgap
from sage.version import version

FIELDS = (2, 3, 4, 5, 7, 8, 9, 11, 13, 17)
# Order, rank of the elementary abelian p-subgroup, p-Sylow count, other
# odd Sylows as (prime, order, torus order), and orders of quaternion/dihedral
# groups (V_4 has order 4). A zero means the table leaves that cell blank.
TABLE = {
    2: (6, 1, 3, ((3, 3, 3),), 0, 2),
    3: (24, 1, 4, (), 8, 4),
    4: (60, 2, 5, ((3, 3, 3), (5, 5, 5)), 0, 4),
    5: (120, 1, 6, ((3, 3, 6),), 8, 4),
    7: (336, 1, 8, ((3, 3, 6),), 16, 8),
    8: (504, 3, 9, ((3, 9, 9), (7, 7, 7)), 0, 8),
    9: (720, 2, 10, ((5, 5, 10),), 16, 8),
    17: (4896, 1, 18, ((3, 9, 18),), 32, 16),
}


def prime_part(order, prime):
    power = 1
    while order % prime == 0:
        order //= prime
        power *= prime
    return power


def isomorphic(left, right):
    assert left.IsomorphismGroups(right) != libgap.fail


def check_sl(q):
    field = GF(q)
    p = int(field.characteristic())
    g = libgap.SL(2, q)
    order = int(g.Size())
    assert order == q * (q - 1) * (q + 1)
    one = identity_matrix(field, 2)
    u = [matrix(field, [[1, a], [0, 1]]) for a in field]
    assert len(set(tuple(a.list()) for a in u)) == q
    assert all(a.det() == 1 and a**p == one for a in u)
    u_entries = {tuple(a.list()) for a in u}
    assert all(a * b == b * a and tuple((a * b).list()) in u_entries
               for a, b in product(u, repeat=2))
    assert any(a != one for a in u) and q == prime_part(order, p)

    # Convert the entire field consistently in GAP's standard representation.
    # Build these two subgroups inside the same matrix group to test equality.
    gap_field = libgap.GF(q)
    gap_one, gap_zero = gap_field.One(), gap_field.Zero()
    gap_u = g.Subgroup([[[gap_one, a], [gap_zero, gap_one]]
                        for a in gap_field.AsList()])
    gap_borel = g.Subgroup([[[a, b], [gap_zero, a**-1]]
                            for a in gap_field.AsList() if a != gap_zero
                            for b in gap_field.AsList()])
    assert int(gap_u.Size()) == q
    assert int(gap_borel.Size()) == q * (q - 1)
    normalizer = g.Normalizer(gap_u)
    assert normalizer == gap_borel
    sylow_count = int(g.Index(normalizer))
    assert sylow_count == q + 1

    # These determinant-one matrices send the first coordinate vector to
    # representatives of every line. Compute each conjugate's fixed vectors.
    representatives = [matrix(field, [[1, 0], [t, 1]]) for t in field]
    representatives.append(matrix(field, [[0, -1], [1, 0]]))
    vectors = [vector(field, v) for v in product(field, repeat=2)]
    fixed_lines = set()
    for change in representatives:
        conjugate = [change * a * change.inverse() for a in u]
        fixed = frozenset(tuple(v) for v in vectors
                          if all(a * v == v for a in conjugate))
        generator = next(v for v in fixed if any(v))
        assert fixed == frozenset(tuple(t * x for x in generator) for t in field)
        assert len(fixed) == q
        fixed_lines.add(fixed)
    assert len(fixed_lines) == sylow_count

    # Enumerate SL directly by determinant to check every square and trace.
    matrices = [matrix(field, [[a, b], [c, d]])
                for a, b, c, d in product(field, repeat=4) if a*d - b*c == 1]
    assert len(matrices) == order
    square_one = [a for a in matrices if a*a == one]
    if p == 2:
        assert all((a*a == one) == (a.trace() == 0) for a in matrices)
        assert len(square_one) - 1 == q*q - 1
    else:
        assert len(square_one) == 2 and -one in square_one

    odd_types = []
    for prime in range(3, q + 2, 2):
        if not libgap.IsPrimeInt(prime) or order % prime or prime == p:
            continue
        torus_orders = [m for m in (q - 1, q + 1) if m % prime == 0]
        assert len(torus_orders) == 1
        torus_order, = torus_orders
        sylow = g.SylowSubgroup(prime)
        assert sylow.IsCyclic()
        assert sylow.Size() == prime_part(torus_order, prime)
        odd_types.append((prime, int(sylow.Size()), torus_order))

    quaternion_order = 0
    projective_two_order = q
    if p == 2:
        assert g.Centre().Size() == 1
    else:
        gap_minus_one = [[-gap_one, gap_zero], [gap_zero, -gap_one]]
        centre = g.Subgroup([gap_minus_one])
        assert centre.Size() == 2 and g.Centre() == centre
        quotient = g.NaturalHomomorphismByNormalSubgroup(centre)
        projective = quotient.Image()
        sylow = g.SylowSubgroup(2)
        quaternion_order = int(sylow.Size())
        assert quaternion_order == prime_part(q*q - 1, 2)
        assert quaternion_order >= 8
        assert libgap(gap_minus_one) in sylow
        assert sum(a.Order() == 2 for a in sylow.AsList()) == 1
        isomorphic(sylow, libgap.QuaternionGroup(quaternion_order))
        image = quotient.Image(sylow)
        projective_two_order = int(image.Size())
        assert projective_two_order == quaternion_order // 2
        isomorphic(image, projective.SylowSubgroup(2))
        if quaternion_order == 8:
            isomorphic(image, libgap.AbelianGroup([2, 2]))
        else:
            isomorphic(image, libgap.DihedralGroup(projective_two_order))
        assert (quaternion_order == 8) == (q % 8 in (3, 5))
        for prime in range(3, q + 2, 2):
            if libgap.IsPrimeInt(prime) and order % prime == 0:
                odd_sylow = g.SylowSubgroup(prime)
                odd_image = quotient.Image(odd_sylow)
                assert odd_image.Size() == odd_sylow.Size()
                isomorphic(odd_image, projective.SylowSubgroup(prime))

        x, y = next((x, y) for x, y in product(field, repeat=2)
                    if x*x + y*y == -1)
        w = matrix(field, [[0, 1], [-1, 0]])
        b = matrix(field, [[x, y], [y, -x]])
        assert w.det() == b.det() == 1
        assert w*w == b*b == -one and b*w == -(w*b)
        eight = [sign * a for sign in (1, -1) for a in (one, w, b, w*b)]
        entries = {tuple(a.list()) for a in eight}
        assert len(entries) == 8
        assert all(tuple((a*b).list()) in entries for a, b in product(eight, repeat=2))
        isomorphic(libgap.Group([libgap(w), libgap(b)]), libgap.QuaternionGroup(8))

    if q in TABLE:
        assert (order, int(field.degree()), sylow_count, tuple(odd_types),
                quaternion_order, projective_two_order) == TABLE[q]
    print(f"SL(2,{q}): order {order}, {sylow_count} fixed lines, "
          f"{len(square_one) - 1} involutions; Sylow and quotient checks passed", flush=True)


def check_witness():
    field = GF(4)
    g = libgap.GL(2, 4)
    diagonal = [diagonal_matrix(field, [a, b]) for a, b in product(field, repeat=2)
                if a and b]
    subgroup = libgap.Group([libgap(a) for a in diagonal])
    assert g.Size() == 180
    assert len(diagonal) == subgroup.Size() == prime_part(int(g.Size()), 3) == 9
    assert not subgroup.IsCyclic()
    assert all(a**3 == identity_matrix(field, 2) for a in diagonal)
    isomorphic(subgroup, libgap.AbelianGroup([3, 3]))
    gl2 = libgap.GL(2, 2)
    assert gl2.Size() == 6 and gl2.SylowSubgroup(3).Size() == 3
    gl3 = libgap.GL(2, 3)
    assert gl3.Size() == 48 and list(gl3.Size().FactorsInt()) == [2, 2, 2, 2, 3]
    print("GL(2,2), GL(2,3), GL(2,4): minimal-field witness checks passed", flush=True)


if __name__ == "__main__":
    print(f"Sage {version}, GAP {libgap.eval('GAPInfo.Version')}", flush=True)
    for q in FIELDS:
        check_sl(q)
    check_witness()
