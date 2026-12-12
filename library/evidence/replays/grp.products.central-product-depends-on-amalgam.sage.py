"""All external central products of two copies of C4, in exponent coordinates."""
from itertools import permutations, product
from sage.all import Zmod
from sage.version import version

print("Sage", version)
C = Zmod(4)
P = set(product(C, repeat=2))


def subgroups():
    # A finite nonempty subset closed under differences is a subgroup.
    for mask in range(1, 16):
        S = tuple(x for x in C if mask & (1 << int(x)))
        if all(x - y in S for x, y in product(S, repeat=2)):
            yield S


data = []
for A, B in product(subgroups(), subgroups()):
    if len(A) != len(B):
        continue
    for images in permutations(B):
        theta = dict(zip(A, images))
        if all(theta[x + y] == theta[x] + theta[y] for x, y in product(A, repeat=2)):
            data.append((A, B, images))

zero, even, full = (0,), (0, 2), (0, 1, 2, 3)
assert sorted(data, key=lambda row: (len(row[0]), row[2])) == [(zero, zero, zero), (even, even, even),
                        (full, full, full), (full, full, (0, 3, 2, 1))]


def add(p, q):
    return tuple(x + y for x, y in zip(p, q))


for A, B, images in sorted(data, key=lambda row: (len(row[0]), row[2])):
    D = {(x, -y) for x, y in zip(A, images)}
    if len(A) == 1:
        assert D == {(0, 0)}
        target, label, order = P, "C4 x C4", 16
        f = {p: p for p in P}
    elif len(A) == 2:
        assert D == {(0, 0), (2, 2)}
        target, label, order = set(product(C, Zmod(2))), "C4 x C2", 8
        f = {(m, n): (m + n, Zmod(2)(int(n))) for m, n in P}
    else:
        eps = 1 if images[1] == 1 else -1
        assert D == {(x, -eps*x) for x in C}
        target, label, order = {(x,) for x in C}, "C4", 4
        f = {(m, n): (eps*m + n,) for m, n in P}
    assert all(f[add(p, q)] == add(f[p], f[q]) for p in P for q in P)
    assert set(f.values()) == target
    assert {p for p in P if all(x == 0 for x in f[p])} == D

    # Form actual cosets and check the induced bijection on their addition table.
    coset = {p: frozenset(add(p, d) for d in D) for p in P}
    quotient = set(coset.values())
    assert len(quotient) == order == len(target)
    iso = {X: f[next(iter(X))] for X in quotient}
    assert all(iso[X] == f[p] for X in quotient for p in X)
    assert set(iso.values()) == target
    for X, Y in product(quotient, repeat=2):
        Z = frozenset(add(p, q) for p in X for q in Y)
        assert Z in quotient and iso[Z] == add(iso[X], iso[Y])
    print(f"|A|={len(A)}, images={images}: onto homomorphism, kernel D, quotient {label}, order {order}")
