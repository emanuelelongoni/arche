"""Finite checks for the four bags and the two separate failure tests."""
from itertools import product

from sage.all import ZZ
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}")
bits = list(product((0, 1), repeat=2))
labels = dict(zip(bits, [1, 5, 3, 15]))
assert sorted(labels.values()) == ZZ(15).divisors()


def le(x, y):
    return all(a <= b for a, b in zip(x, y, strict=True))


flip = {x: (1 - x[0], 1 - x[1]) for x in bits}
extra = {x: y + (min(y), max(y)) for x, y in flip.items()}
for x, y in product(bits, repeat=2):
    assert le(x, y) == (labels[y] % labels[x] == 0)
    assert flip[flip[x]] == x
    assert le(x, y) == le(flip[y], flip[x]) == le(extra[y], extra[x])
print("16 ordered pairs agree on divisibility and both reversed comparisons.")
a, b = (1, 0), (0, 1)
for op, start, end in [(max, (1, 1), (0, 0, 0, 1)), (min, (0, 0), (1, 1, 0, 1))]:
    assert tuple(map(op, a, b)) == start
    assert tuple(map(op, flip[a], flip[b])) != flip[start]
    opposite = min if op is max else max
    assert tuple(map(opposite, extra[a], extra[b])) == end
    assert end not in extra.values()
print("Complement exchanges extrema. Both four-bit rivals are absent.")
