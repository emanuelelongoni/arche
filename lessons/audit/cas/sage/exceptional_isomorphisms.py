"""Check exceptional coincidences and their permutation actions with SageMath."""

from sage.all import AlternatingGroup, GF, GL, PGL, PSL, SymmetricGroup, libgap

for left, right in [
    (PGL(2, 5), SymmetricGroup(5)),
    (PSL(2, 7), GL(3, GF(2))),
    (PSL(2, 9), AlternatingGroup(6)),
    (GL(4, GF(2)), AlternatingGroup(8)),
]:
    assert libgap.IsomorphismGroups(left, right) != libgap.fail

projective = PSL(3, 4)
alternating = AlternatingGroup(8)


def cycle_classes(group, order):
    return sorted(
        int(c.Size()) for c in libgap.ConjugacyClasses(group)
        if c.Representative().Order() == order
    )


assert cycle_classes(projective, 2) == [315]
assert cycle_classes(alternating, 2) == [105, 210]
assert {int(c.Representative().Order()) for c in libgap.ConjugacyClasses(projective)} == {
    1, 2, 3, 4, 5, 7
}

for q in (4, 5, 7, 8, 9, 11, 13):
    pgl = PGL(2, q)
    assert pgl.is_subgroup(AlternatingGroup(q + 1)) == (q % 2 == 0)

field = GF(9, "a")
i = next(z for z in field if z**2 == -1)
labels = [None] + [field(a) + field(b) * i for a in range(3) for b in range(3)]
letters = frozenset(range(1, 7))


def splitting(part):
    part = frozenset(part)
    return frozenset([part, letters - part])


label_to_split = {None: splitting([1, 2, 3])}
for a in range(3):
    for b in range(3):
        label_to_split[field(a) + field(b) * i] = splitting({a + 1} | ({4, 5, 6} - {b + 4}))
assert len(set(label_to_split.values())) == 10
symmetric = SymmetricGroup(6)
for generator, transform in [
    (symmetric("(1,2,3)"), lambda z: None if z is None else z + 1),
    (symmetric("(4,5,6)"), lambda z: None if z is None else z + i),
    (symmetric("(1,2,4)"), lambda z: field.zero() if z is None else None if z == 1 else 1 / (1 - z)),
]:
    for z in labels:
        moved = frozenset(frozenset(generator(point) for point in part) for part in label_to_split[z])
        assert moved == label_to_split[transform(z)]

print("Exceptional isomorphisms, projective signs, involution classes and splitting labels agree.")
