"""Finite replay of the two order-p-cubed constructions.
mkdir -p build/dot_sage && DOT_SAGE=build/dot_sage sage -python library/evidence/replays/grp.products.order-p-cubed-as-semidirect.sage.py
"""
from collections import Counter
from itertools import product
from math import lcm
from random import Random

from sage.all import GF, matrix
from sage.env import SAGE_VERSION
from sage.libs.gap.libgap import libgap


def check_group(p, family, elements, mul, generators):
    e = elements[0]
    index = {x: i for i, x in enumerate(elements, 1)}
    assert len(index) == len(elements) == p**3
    assert all(mul(x, y) in index for x, y in product(elements, repeat=2))
    assert any(mul(x, y) != mul(y, x) for x, y in product(elements, repeat=2))
    rng = Random(148 + p)
    triples = (product(elements, repeat=3) if p <= 3 else
               (rng.choices(elements, k=3) for _ in range(20000)))
    for x, y, z in triples:
        assert mul(mul(x, y), z) == mul(x, mul(y, z))

    orders = {}
    for x in elements:
        assert mul(e, x) == mul(x, e) == x
        assert any(mul(x, y) == mul(y, x) == e for y in elements)
        power = e
        for n in range(1, p**3 + 1):
            power = mul(power, x)
            if power == e:
                orders[x] = n
                break
        assert x in orders
        if p != 2:
            power = e
            for _ in range(p):
                power = mul(power, x)
            if family == "A":
                assert power == (p*x[0] % (p*p), 0)
                assert (orders[x] == p) == (x != e and x[0] % p == 0)
            else:
                assert power == e

    counts = Counter(orders.values())
    exponent = lcm(*orders.values())
    if family == "A":
        assert orders[1, 0] == exponent == p*p
    if p == 2:
        assert counts == {1: 1, 2: 5, 4: 2} and exponent == 4
    elif family == "A":
        assert counts == {1: 1, p: p*p-1, p*p: p**3-p*p}
    else:
        assert counts == {1: 1, p: p**3-1} and exponent == p

    # Left translations of the coordinate generators give a regular copy.
    group = libgap.Group([libgap.PermList([index[mul(g, x)] for x in elements])
                          for g in generators])
    assert group.Size() == p**3
    gid = tuple(map(int, group.IdGroup()))
    if p == 2:
        assert gid == tuple(map(int, libgap.DihedralGroup(8).IdGroup()))
    print(f"{family}_{p}: orders={dict(sorted(counts.items()))}, exponent={exponent}, IdGroup={gid}")
    return gid


def replay(p):
    field = range(p)
    ring = range(p*p)
    plane = list(product(field, repeat=2))
    shear = plane
    scale = list(ring)
    for k in range(p+1):
        assert pow(1+p, k, p*p) == (1+k*p) % (p*p)
        assert shear == [((x+k*y) % p, y) for x, y in plane]
        assert scale == [(1+k*p)*a % (p*p) for a in ring]
        assert (shear == plane) == (scale == list(ring)) == (k in (0, p))
        shear = [((x+y) % p, y) for x, y in shear]
        scale = [(1+p)*a % (p*p) for a in scale]

    def B(g, h):
        ((x, y), k), ((u, v), j) = g, h
        return (((x+u+k*v) % p, (y+v) % p), (k+j) % p)

    def A(g, h):
        (a, k), (b, j) = g, h
        return ((a+(1+k*p)*b) % (p*p), (k+j) % p)

    bs = list(product(plane, field))
    if p == 2:
        u = ((0, 1), 1)
        assert B(u, u) == ((1, 0), 0)
    F = GF(p)

    def U(a, b, c):
        m = matrix(F, [[1, a, c], [0, 1, b], [0, 0, 1]])
        m.set_immutable()
        return m

    theta = {((x, y), k): U(k, y, x) for (x, y), k in bs}
    assert len(set(theta.values())) == len(bs)
    assert set(theta.values()) == {U(*t) for t in product(field, repeat=3)}
    for g, h in product(bs, repeat=2):
        assert theta[B(g, h)] == theta[g] * theta[h]
    bid = check_group(p, "B", bs, B, [((1, 0), 0), ((0, 1), 0), ((0, 0), 1)])
    aid = check_group(p, "A", list(product(ring, field)), A, [(1, 0), (0, 1)])
    assert (aid == bid) == (p == 2)


if __name__ == "__main__":
    print(f"Sage {SAGE_VERSION}; GAP " + str(libgap.eval("GAPInfo.Version")).strip('"'))
    for prime in (2, 3, 5, 7):
        replay(prime)
