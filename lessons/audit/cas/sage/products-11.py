"""Check regular normalisers and holomorph coincidences with SageMath/GAP."""

from collections import Counter, defaultdict

from sage.all import libgap


def perm(elements, function):
    return libgap.PermList([1 + elements.index(function(x)) for x in elements])


def regular_models(group):
    elements = list(group.Elements())
    generators = list(group.GeneratorsOfGroup()) or [group.One()]
    left = libgap.Group([perm(elements, lambda x: g * x) for g in generators])
    right = libgap.Group([perm(elements, lambda x: x * g.Inverse()) for g in generators])
    ambient = libgap.SymmetricGroup(len(elements))
    normaliser = ambient.Normalizer(left)
    assert ambient.Centralizer(left) == right
    inversion = perm(elements, lambda x: x.Inverse())
    assert left ** inversion == right
    assert normaliser ** inversion == normaliser
    assert normaliser.Size() == group.Size() * group.AutomorphismGroup().Size()
    return ambient, normaliser


counts = defaultdict(list)
matching_regular = {}
for size in range(1, 12):
    counts.clear()
    for group in libgap.AllSmallGroups(size):
        ambient, normaliser = regular_models(group)
        counts[int(normaliser.Size())].append(
            sum(int(x.Order()) == 4 for x in normaliser.Elements())
        )
        identifier = tuple(map(int, group.IdGroup()))
        if identifier in {(4, 1), (4, 2), (6, 1)}:
            matching_regular[identifier] = sum(
                h.Size() == size
                and len(h.Orbit(1)) == size
                and h.IdGroup() == group.IdGroup()
                and ambient.Normalizer(h) == normaliser
                for h in normaliser.NormalSubgroups()
            )
    collisions = [sorted(count) for count in counts.values() if len(count) > 1]
    assert collisions == ([[20, 36]] if size == 8 else [])
assert matching_regular == {(4, 1): 1, (4, 2): 1, (6, 1): 2}


def check_twist(m, carry):
    elements = [(i, j) for j in range(2) for i in range(2 * m)]

    def multiply(left, right):
        i, j = left
        k, ell = right
        quotient, remainder = divmod(j + ell, 2)
        return (i + (-1)**j * k + carry * quotient) % (2 * m), remainder

    def twist(element):
        i, j = element
        return (i + m * j) % (2 * m), j

    rotation = perm(elements, lambda x: multiply((1, 0), x))
    reflection = perm(elements, lambda x: multiply((0, 1), x))
    twisted_reflection = perm(elements, lambda x: multiply((0, 1), twist(x)))
    regular = libgap.Group(rotation, reflection)
    twisted = libgap.Group(rotation, twisted_reflection)
    ambient = libgap.SymmetricGroup(4 * m)
    normaliser = ambient.Normalizer(regular)
    assert twisted_reflection**2 == rotation**(m - carry)
    assert rotation ** twisted_reflection == rotation.Inverse()
    assert twisted.Size() == 4 * m and len(twisted.Orbit(1)) == 4 * m
    assert normaliser.IsNormal(twisted)
    twisted_normaliser = ambient.Normalizer(twisted)
    if m > 2:
        assert normaliser == twisted_normaliser
    else:
        assert (normaliser.Size(), twisted_normaliser.Size()) == (64, 192)


for m in range(2, 8):
    check_twist(m, 0)
    if m > 2:
        check_twist(m, m)

print("Regular normalisers, small-group counts and dihedral–dicyclic twists verified.")
