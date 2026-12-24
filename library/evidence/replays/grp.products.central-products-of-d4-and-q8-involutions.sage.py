"""Finite replay of grp.products.central-products-of-d4-and-q8-involutions."""
from itertools import product
from sage.all import DihedralGroup, QuadraticField, matrix
from sage.version import version

print(f"Sage {version}")


def freeze(x):
    if hasattr(x, "set_immutable"):
        x.set_immutable()
    return x


def factor(name, u, v, expected):
    one, z = freeze(u**0), freeze(u**2)
    elements, q = set(), {}
    for a, b in product(range(2), repeat=2):
        x = freeze(u**a * v**b)
        coset = frozenset((x, freeze(z*x)))
        assert len(coset) == 2 and elements.isdisjoint(coset)
        elements.update(coset)
        bit = (a + a*b + (b if name == "Q8" else 0)) % 2
        assert bit == expected[2*a+b]
        assert all(g**2 == z**bit for g in coset)
        q[coset] = bit
    assert len(elements) == 8 and len(q) == 4
    assert all(freeze(x*y) in elements for x, y in product(elements, repeat=2))
    assert {x for x in elements if all(x*y == y*x for y in elements)} == {one, z}
    counts = tuple(sum(g**2 == t for g in elements) for t in (one, z))
    assert counts == ((6, 2) if name == "D4" else (2, 6))
    print(f"{name} squares (1,z)={counts}, q(00,01,10,11)={expected}")
    return name, one, z, elements, q


def check(G, H, zeros, row):
    left, e, s, X, f = G
    right, i, t, Y, h = H

    def pi(x, y):
        return frozenset(((x, y), (freeze(s*x), freeze(t*y))))

    def mul(p, r):
        x, y = next(iter(p))
        u, v = next(iter(r))
        return pi(freeze(x*u), freeze(y*v))

    P = {pi(x, y) for x, y in product(X, Y)}
    one, z = pi(e, i), pi(s, i)
    assert len(P) == 32 and all(len(p) == 2 for p in P)
    assert z == pi(e, t) != one and mul(z, z) == one
    assert {p for p in P if all(mul(p, r) == mul(r, p) for r in P)} == {one, z}
    square = {p: mul(p, p) for p in P}
    for x, y in product(X, Y):
        assert square[pi(x, y)] == pi(freeze(x**2), freeze(y**2))
        assert (square[pi(x, y)] == one) == ((x**2 == e and y**2 == i)
                                             or (x**2 == s and y**2 == t))
    assert all(square[square[p]] == one for p in P)
    assert row == (sum(square[p] == one for p in P),
                   sum(p != one and square[p] == one for p in P),
                   sum(square[p] != one for p in P))

    V = {frozenset((p, mul(p, z))) for p in P}
    assert len(V) == 16 and all(len(v) == 2 for v in V)
    q, kappa = {}, {}
    for v in V:
        bits = {int(square[p] == z) for p in v}
        assert len(bits) == 1 and all(square[p] in (one, z) for p in v)
        q[v] = bits.pop()
    for c, d in product(f, h):
        v = frozenset(pi(x, y) for x, y in product(c, d))
        assert v in V and q[v] == (f[c] + h[d]) % 2
        kappa[c, d] = v
    assert len(kappa) == 16 and set(kappa.values()) == V
    assert sum(b == 0 for b in q.values()) == zeros == row[0] // 2
    assert zeros == sum(list(f.values()).count(b)*list(h.values()).count(b) for b in (0, 1))
    print(f"{left} o {right} order 32, fourth powers trivial, row={row}, bijection 16/16, zeros={zeros}")
    return row[1]


D = DihedralGroup(4)
r = next(x for x in D if x.order() == 4)
s = next(x for x in D if x.order() == 2 and x != r**2)
dihedral = factor("D4", r, s, (0, 0, 1, 0))
K = QuadraticField(-1, "i")
j = K.gen()
quaternion = factor("Q8", matrix(K, [[j, 0], [0, -j]]),
                    matrix(K, [[0, 1], [-1, 0]]), (0, 1, 1, 1))
dd = check(dihedral, dihedral, 10, (20, 19, 12))
dq = check(dihedral, quaternion, 6, (12, 11, 20))
qq = check(quaternion, quaternion, 10, (20, 19, 12))
assert dq not in (dd, qq)
