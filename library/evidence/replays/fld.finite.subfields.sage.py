"""Enumerate the fixed sets for every exponent from one to the ambient degree."""

from sage.all import GF
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}")


def fixed_sets(order, expected):
    field = GF(order, name="t", modulus="conway")
    p = int(field.characteristic())
    sets = {frozenset(x for x in field if x ** (p ** d) == x)
            for d in range(1, int(field.degree()) + 1)}
    sizes = sorted(map(len, sets))
    assert sizes == expected
    print(f"GF({order}) distinct fixed sets by size: {sizes}")
    return {len(elements): elements for elements in sets}


binary = fixed_sets(1024, [2, 4, 32, 1024])
four = binary[4]
assert {x ** 2 for x in four} == four and any(x ** 2 != x for x in four)
print("In GF(1024) squaring moves an element but preserves the four-element set")
fixed_sets(729, [3, 9, 27, 729])
large = fixed_sets(4096, [2, 4, 8, 16, 64, 4096])
over_four = sorted(k for k, s in large.items() if large[4] <= s)
assert over_four == [4, 16, 64, 4096]
print(f"GF(4096) fixed sets containing the one of size four: {over_four}")
