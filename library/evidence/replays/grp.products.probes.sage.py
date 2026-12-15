"""Count lifts, then test the mixed readings on the two-element group only."""
from itertools import product

from sage.all import Zmod
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}")


def homs(source, target):
    for images in product(target, repeat=len(source)):
        f = dict(zip(source, images))
        if all(f[x + y] == f[x] + f[y] for x, y in product(source, repeat=2)):
            yield f


point, bits = Zmod(1), Zmod(2)
projection, = homs(point, bits)
for S in [point, bits]:
    requests = list(product(homs(S, bits), repeat=2))
    lifts = [sum(all((projection[u[x]], projection[u[x]]) == (a[x], b[x]) for x in S)
                 for u in homs(S, point)) for a, b in requests]
    assert lifts == ([1] if S is point else [1, 0, 0, 0])
    if S is bits:
        assert any(a[bits(1)] == 1 and b[bits(1)] == 0 and n == 0
                   for (a, b), n in zip(requests, lifts))
    print(f"Source C{len(S)}. Number of lifts in request order {lifts}")

rows = list(product(bits, repeat=2))
for a, b in rows:
    assert [(x, y) for x, y in rows if (x, x+y) == (a, b)] == [(a, b-a)]
    for x, y in rows:
        assert (a+x)+(b+y) == (a+b)+(x+y)
print("Mixed readings on C2 squared. Four unique rows and 16 sums checked.")
