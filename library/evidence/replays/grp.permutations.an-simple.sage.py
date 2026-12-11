"""Replay the chosen cycle identities in right-to-left composition."""
from collections import Counter

from sage.all import AlternatingGroup, SymmetricGroup
from sage.libs.gap.libgap import libgap
from sage.version import version


def cycle(group, *points):
    return group([tuple(points)])


def compose(a, b):
    # Sage's permutation group elements compose left to right.
    return b * a


def commutator(g, x):
    return compose(compose(compose(g, x), ~g), ~x)


def long_cycle(group, x, points):
    a, b, c, d = points[:4]
    w = commutator(cycle(group, a, b, c), x)
    assert w == cycle(group, a, b, d)
    return w


def reduce_to_three(group, x, degree):
    rows = x.cycle_tuples()
    if any(len(row) >= 4 for row in rows):
        return 1, long_cycle(group, x, next(row for row in rows if len(row) >= 4))
    triples = [row for row in rows if len(row) == 3]
    if len(triples) >= 2:
        a, b, c = triples[0]
        d, e, _ = triples[1]
        w = commutator(cycle(group, a, b, d), x)
        assert w == cycle(group, a, b, e, c, d)
        result = long_cycle(group, w, (a, b, e, c, d))
        assert result == cycle(group, a, b, c)
        return 2, result
    if triples:
        a, b, c = triples[0]
        result = x**2
        assert result == cycle(group, a, c, b)
        return 3, result
    assert len(rows) >= 2
    (a, b), (c, d) = rows[:2]
    u = commutator(cycle(group, a, b, c), x)
    assert u == group([(a, c), (b, d)])
    f = next(z for z in range(1, degree + 1) if z not in (a, b, c, d))
    result = commutator(cycle(group, a, c, f), u)
    assert result == cycle(group, a, f, c)
    return 4, result


print(f"Sage {version}")
for n in range(5, 9):
    symmetric = SymmetricGroup(n)
    alternating = AlternatingGroup(n)
    counts = Counter()
    for element in alternating:
        if element.is_one():
            continue
        case, result = reduce_to_three(symmetric, symmetric(element), n)
        assert result.order() == 3 and len(result.cycle_tuples()) == 1
        counts[case] += 1
    assert sum(counts.values()) == alternating.order() - 1
    print(f"A_{n} nonidentity elements by case: {[counts[i] for i in range(1, 5)]}")

for n in range(9, 13):
    symmetric = SymmetricGroup(n)
    representatives = AlternatingGroup(n).conjugacy_classes_representatives()
    count = 0
    for element in representatives:
        if element.is_one():
            continue
        _, result = reduce_to_three(symmetric, symmetric(element), n)
        assert result.order() == 3 and len(result.cycle_tuples()) == 1
        count += 1
    print(f"A_{n} nonidentity class representatives: {count}")

for n in range(5, 10):
    assert libgap.IsSimpleGroup(libgap.AlternatingGroup(n))
assert [AlternatingGroup(n).order() for n in range(1, 5)] == [1, 1, 3, 12]
assert libgap.IsSimpleGroup(libgap.AlternatingGroup(3))
a4 = libgap.AlternatingGroup(4)
assert not libgap.IsSimpleGroup(a4)
assert sorted(int(group.Size()) for group in a4.NormalSubgroups()) == [1, 4, 12]
print("A_3 simple; A_1 and A_2 trivial; A_4 normal subgroup orders 1, 4, 12.")
print("Simplicity test passed for A_5 through A_9.")
