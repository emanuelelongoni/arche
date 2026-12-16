"""Exhaustive fixed-point and inclusion checks in one finite ambient field."""

from sage.all import GF
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}")
ambient = GF(2 ** 12, name="t", modulus="conway")
degrees = (1, 2, 3, 4, 6, 12)
fields = {d: {x for x in ambient if x ** (2 ** d) == x} for d in degrees}
sizes = [len(fields[d]) for d in degrees]
assert sizes == [2, 4, 8, 16, 64, 4096]
print(f"Sizes at degrees {degrees} = {sizes}")

for d in degrees:
    for m in degrees:
        assert (fields[d] <= fields[m]) == (m % d == 0)
print("All 36 ordered inclusion tests passed")

cubic = fields[3] - fields[1]
assert len(cubic) == 6
assert cubic.isdisjoint(fields[1] | fields[2] | fields[4])
assert cubic <= fields[6]
print("All six non-base cubic elements miss degrees 1, 2 and 4 and occur at 3! = 6")
