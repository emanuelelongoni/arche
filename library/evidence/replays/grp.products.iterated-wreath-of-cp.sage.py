"""Finite checks for grp.products.iterated-wreath-of-cp, its proof and example."""

from collections import Counter
from itertools import product
from sage.all import ZZ, factorial
from sage.env import SAGE_VERSION
from sage.libs.gap.libgap import libgap as gap


def elements(p, k):
    if k == 1:
        return list(range(p))
    return list(product(product(elements(p, k - 1), repeat=p), range(p)))


def mul(p, k, a, b):
    if k == 1:
        return (a + b) % p
    f, u = a
    g, v = b
    return (tuple(mul(p, k - 1, f[t], g[(t-u) % p]) for t in range(p)),
            (u + v) % p)


def act(p, a, x):
    if len(x) == 1:
        return ((x[0] + a) % p,)
    f, u = a
    s = (x[0] + u) % p
    return (s,) + act(p, f[s], x[1:])


def triangular(p, k, points, index):
    # A separate lookup table on all input prefixes for each output digit.
    domains = [list(product(range(p), repeat=j)) for j in range(k)]
    tables = [[dict(zip(d, vals)) for vals in product(range(p), repeat=len(d))]
              for d in domains]
    for data in product(*tables):
        yield tuple(index[tuple((x[j] + data[j][x[:j]]) % p for j in range(k))]
                    for x in points)


def compose(a, b):
    return tuple(a[i] for i in b)


def perm(a):
    return gap.PermList([i + 1 for i in a])


def check(p, k):
    points = list(product(range(p), repeat=k))
    index = {x: i for i, x in enumerate(points)}
    group = elements(p, k)
    images = {a: tuple(index[act(p, a, x)] for x in points) for a in group}
    identity = tuple(range(p**k))
    assert images[group[0]] == identity
    assert all(tuple(sorted(m)) == identity for m in images.values())
    for a, b in product(group, repeat=2):
        assert images[mul(p, k, a, b)] == compose(images[a], images[b])
    assert len(set(images.values())) == len(group) == p**sum(p**i for i in range(k))
    assert len(group) == p**ZZ(factorial(p**k)).valuation(p)
    assert set(images.values()) == set(triangular(p, k, points, index))
    if k > 1:
        symmetric = gap.SymmetricGroup(len(points))
        image = gap.Group([perm(m) for m in images.values()])
        assert gap.Size(image) == len(group)
        assert gap.IsConjugate(symmetric, image, gap.SylowSubgroup(symmetric, p))
    if (p, k) == (2, 2):
        b = images[((1, 0), 0)]
        assert b == (1, 0, 2, 3)
        assert images[((0, 1), 0)] == (0, 1, 3, 2)
        assert images[((0, 0), 1)] == (2, 3, 0, 1)
        a = images[((1, 0), 1)]
        assert a == (2, 3, 1, 0)
        assert compose(b, compose(a, b)) == (3, 2, 0, 1)
        assert gap.Size(gap.Group([perm(a), perm(b)])) == 8
        assert gap.IsDihedralGroup(image) and gap.Size(image) == 8
        print("Square: three involutions, (0 2 1 3), inversion and D4 of order 8")
    if (p, k) == (3, 2):
        orders = Counter()
        for (f, u), m in images.items():
            n = int(gap.Order(perm(m)))
            orders[n] += 1
            if u:
                assert compose(m, compose(m, m)) == images[((sum(f) % 3,)*3, 0)]
            if n == 9:
                assert gap.Length(gap.Orbit(gap.Group([perm(m)]), 1)) == 9
        assert orders == {1: 1, 3: 44, 9: 36} and gap.Exponent(image) == 9
        centre = {a for a in group if all(mul(p, k, a, b) == mul(p, k, b, a)
                                          for b in group)}
        assert centre == {((c, c, c), 0) for c in range(3)}
        print("C3 wr C3: 44 of order 3, 36 nine-cycles, exponent 9, centre = 3 constants")
    print(f"p={p} k={k}: {len(group)} faithful triangular images, "
          f"{len(group)**2} products, full p-part" + (", GAP Sylow conjugacy" if k > 1 else ""))


print(f"Sage {SAGE_VERSION}; GAP {gap.eval('GAPInfo.Version').sage()}")
for case in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1)]:
    check(*case)

for p in (2, 3, 5, 7):
    previous = ZZ(factorial(1)).valuation(p)
    assert previous == 0
    for k in range(1, 7):
        b = ZZ(factorial(p**k)).valuation(p)
        assert b == sum(p**i for i in range(k)) == p**(k-1) + previous == p*previous + 1
        previous = b
    print(f"p={p}, k=1..6: factorial valuations, geometric sums and both recursions")

for p, k, points, size, fact, cofactor in [
        (2, 1, 2, 2, 2, 1), (2, 2, 4, 8, 24, 3), (2, 3, 8, 128, 40320, 315),
        (3, 1, 3, 3, 6, 2), (3, 2, 9, 81, 362880, 4480),
        (5, 2, 25, 15625, factorial(25), factorial(25) // 15625)]:
    assert p**k == points and size == p**sum(p**i for i in range(k))
    assert factorial(points) == fact == size * cofactor and cofactor % p != 0
    assert ZZ(size).valuation(p) == ZZ(fact).valuation(p)
assert ZZ(factorial(25)).valuation(5) == 6
print("Example table: all six rows including 25! (arithmetic only for W2 at p=5)")
