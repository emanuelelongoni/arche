"""Check class data, exceptional matrices, and minimum indices with SageMath."""

from itertools import product

from sage.all import GF, GL, PSL, SL, libgap, matrix

class_sizes = {
    2: [1, 2, 3],
    3: [1, 3, 4, 4],
    4: [1, 12, 12, 15, 20],
    5: [1, 12, 12, 15, 20],
    7: [1, 21, 24, 24, 42, 56],
    8: [1, 56, 56, 56, 56, 63, 72, 72, 72],
    9: [1, 40, 40, 45, 72, 72, 90],
}
for q, sizes in class_sizes.items():
    group = PSL(2, q)
    assert sorted(int(c.Size()) for c in libgap.ConjugacyClasses(group)) == sizes
    group_order = group.order()
    orders = {1 + sum(size * bit for size, bit in zip(sizes[1:], flags))
              for flags in product((0, 1), repeat=len(sizes) - 1)}
    proper_orders = {order for order in orders if group_order % order == 0}
    assert proper_orders == {1, group_order} | ({3} if q == 2 else {4} if q == 3 else set())

for q, index in [(4, 5), (5, 5), (7, 7), (8, 9), (9, 6), (11, 11), (13, 14)]:
    group = PSL(2, q)
    maximal_orders = [g.Size() for g in libgap.MaximalSubgroupClassReps(group)]
    assert group.order() // int(max(maximal_orders)) == index

field = GF(3)
special = SL(2, field)
trace_zero = [g.matrix() for g in special if g.matrix().trace() == 0]
assert len(trace_zero) == 6
assert all(g**2 == -matrix.identity(field, 2) for g in trace_zero)
derived_orders = [int(g.Size()) for g in libgap.DerivedSeriesOfGroup(GL(2, field))]
assert derived_orders == [48, 24, 8, 2, 1]

print("PSL class sizes, minimum subgroup indices, and exceptional matrices agree.")
