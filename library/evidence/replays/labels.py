"""M090. Search ordered nonzero pairs in two specified additive tables."""
from itertools import product

from sage.all import Zmod
from sage.version import version


def table(*sizes):
    points = list(product(*(Zmod(n) for n in sizes)))
    zero = points[0]

    def double(p):
        return tuple(v + v for v in p)

    marks = [p for p in points if p != zero and double(p) == zero]
    rivals = [(a, b) for a in marks for b in marks if a != b]
    print(sizes, "nonzero self-inverses", marks, "ordered rivals", len(rivals))
    return marks, rivals


print("Sage", version)
dial, misses = table(4)
bits, hits = table(2, 2)
assert dial == [(2,)] and not misses
assert bits == [(0, 1), (1, 0), (1, 1)] and ((1, 0), (0, 1)) in hits
