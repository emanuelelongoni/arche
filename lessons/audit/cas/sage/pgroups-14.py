"""Enumerate small automorphism groups and Frattini actions via SageMath/GAP."""
from collections import Counter
from math import prod

from sage.all import libgap


def data(group):
    aut = group.AutomorphismGroup()
    phi = group.FrattiniSubgroup()
    projection = group.NaturalHomomorphismByNormalSubgroup(phi)
    quotient = projection.Image()
    elements = list(quotient.Elements())
    lifts = [projection.PreImagesRepresentative(element) for element in elements]
    perms = [
        libgap.PermList([1 + elements.index(projection.Image(a.Image(lift)))
                         for lift in lifts])
        for a in aut.GeneratorsOfGroup()
    ]
    image = libgap.Group(perms or [libgap.PermList(list(range(1, len(elements)+1)))])
    return int(quotient.Size()), int(aut.Size()), int(image.Size())


expected_order_16 = Counter([
    (2, 8, 1), (4, 16, 2), (4, 96, 6), (8, 192, 24), (16, 20160, 20160),
    (4, 32, 2), (4, 32, 2), (4, 16, 1), (4, 16, 2), (4, 32, 2), (4, 32, 2),
    (8, 64, 8), (8, 192, 24), (8, 48, 6),
])
assert Counter(data(group) for group in libgap.AllSmallGroups(16)) == expected_order_16
assert Counter(data(group) for group in libgap.AllSmallGroups(8)) == Counter([
    (2, 4, 1), (4, 8, 2), (8, 168, 168), (4, 8, 2), (4, 24, 6),
])

for p, n in [(2, 5), (3, 3), (3, 4), (5, 3), (7, 3)]:
    for group in libgap.AllSmallGroups(p**n):
        quotient_order, aut_order, image_order = data(group)
        d = 0
        while p**d < quotient_order:
            d += 1
        kernel = aut_order // image_order
        assert p**(d*(n-d)) % kernel == 0
        if n > d:
            assert kernel >= p**d
        assert prod(quotient_order - p**i for i in range(d)) % image_order == 0
        assert aut_order % p**2 == 0
        inn_order = p**n // int(group.Centre().Size())
        assert (aut_order // inn_order) % p == 0
        if n == 3 and not group.IsAbelian():
            if int(group.Exponent()) == p:
                assert aut_order == p**3*(p-1)**2*(p+1)
            else:
                assert aut_order == p**3*(p-1)
            assert kernel == inn_order

q8 = libgap.QuaternionGroup(8)
assert Counter(int(a.Order()) for a in q8.AutomorphismGroup().Elements()) == {1: 1, 2: 9, 3: 8, 4: 6}
gl = libgap.GL(2, 3)
assert gl.FactorGroup(gl.Centre()).IdGroup() == libgap.SymmetricGroup(4).IdGroup()
print("Frattini images and small automorphism groups passed.")
