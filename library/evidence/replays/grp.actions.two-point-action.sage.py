"""Replay the two controller rules and compare both orders of two distinct swaps."""

from itertools import product

from sage.all import Zmod
from sage.env import SAGE_VERSION


def failures(move):
    # Instructions are added modulo two. In g h, apply h first, then g.
    group = Zmod(2)
    assert all(move(group(0), x) == x for x in group)
    return [(g, h, x) for g, h, x in product(group, repeat=3)
            if move(g + h, x) != move(g, move(h, x))]


def toggle(g, x):
    return x + g


def stuck(g, x):
    return x if g == 0 else 1


print(f"Sage {SAGE_VERSION}")
assert failures(toggle) == []
assert failures(stuck) == [(1, 1, 0)]
print("Both identities hold. Of eight triples per rule, only stuck (1, 1, 0) fails.")

# Images of 0, 1 and 2, respectively. Use function evaluation to fix the convention.
h, g = (1, 0, 2), (0, 2, 1)
assert (g[h[0]], h[g[0]]) == (2, 1)
print("On three points, h then g takes 0 to 2. The reverse order takes 0 to 1.")
