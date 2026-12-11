"""Check Iwasawa's finite examples independently with SageMath and GAP."""

from sage.all import AlternatingGroup, GF, PermutationGroup, SL, SymmetricGroup, VectorSpace, libgap


def subgroup_orders(group):
    return sorted(int(n.Size()) for n in libgap.NormalSubgroups(group))


a5 = AlternatingGroup(5)
s5 = SymmetricGroup(5)
x, y = a5("(1,2,3)"), a5("(1,2,4)")
v = a5("(1,2)(3,4)")
assert y**-1 * x**-1 * y * x == v  # Sage permutations apply the left factor first.
v4 = a5.subgroup([v, a5("(1,3)(2,4)")])
stabilizer = a5.stabilizer(5)
assert libgap.IsNormal(stabilizer, v4)
assert libgap.NormalClosure(a5, v4).Size() == 60
assert subgroup_orders(a5) == [1, 60]
assert libgap.NormalClosure(s5, s5.subgroup([s5("(1,2)")])).Size() == 120
assert subgroup_orders(SL(2, GF(3))) == [1, 2, 8, 24]
assert subgroup_orders(SL(2, GF(5))) == [1, 2, 120]

for q, orders in [(5, [1, 5, 10, 20]), (7, [1, 7, 14, 21, 42])]:
    field = GF(q)
    symmetric = SymmetricGroup(q)
    translation = symmetric([int(field(i) + 1) + 1 for i in range(q)])
    scale = symmetric([int(field.multiplicative_generator() * field(i)) + 1 for i in range(q)])
    affine = PermutationGroup([translation, scale])
    assert affine.order() == q * (q - 1)
    assert subgroup_orders(affine) == orders
    assert libgap.DerivedSubgroup(affine).Size() == q

for q, n, order in [(4, 2, 960), (2, 3, 1344)]:
    field = GF(q)
    space = VectorSpace(field, n)
    points = list(space)
    indices = {tuple(v): i + 1 for i, v in enumerate(points)}
    symmetric = SymmetricGroup(len(points))
    generators = [
        symmetric([indices[tuple(g.matrix() * v)] for v in points])
        for g in SL(n, field).gens()
    ]
    translations = [symmetric([indices[tuple(v + t)] for v in points]) for t in points if t]
    affine = PermutationGroup(generators + translations)
    assert affine.order() == order
    assert libgap.DerivedSubgroup(affine).Size() == order
    assert libgap.IsNormal(affine, PermutationGroup(translations))
    assert libgap.Orbit(affine, 1).Size() == len(points)
    assert libgap.Orbit(libgap.Stabilizer(affine, 1), 2).Size() == len(points) - 1

print("Finite Iwasawa examples, including both perfect affine witnesses, agree.")
