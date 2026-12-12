"""Finite tests for grp.linear.finite-subgroups-of-integer-matrices."""
from itertools import permutations, product
from sage.all import GL, QQ, ZZ, identity_matrix, matrix, prod
from sage.env import SAGE_VERSION

print("Sage", SAGE_VERSION)


def box(n, b):
    for entries in product(range(-b, b + 1), repeat=n*n):
        yield matrix(ZZ, n, entries)


def divisible(a, m):
    return all(x % m == 0 for x in a.list())


def torsion(n, b):
    # A finite-order rational matrix is semisimple with cyclotomic factors
    # of degree <= 3. phi(d) <= 3 gives d in {1,2,3,4,6}, all dividing 12.
    eye = identity_matrix(ZZ, n)
    counts = dict.fromkeys((2, 3, 4, 5), 0)
    total = finite = samples = 0
    for g in box(n, b):
        if abs(g.det()) != 1:
            continue
        total += 1
        tors = g**12 == eye
        if total % 31 == 1:
            f = g.change_ring(QQ).minpoly()
            x = f.parent().gen()
            assert tors == ((x**12 - 1) % f == 0)
            samples += 1
        if tors:
            finite += 1
            for m in counts:
                if divisible(g - eye, m):
                    counts[m] += 1
                    assert (g**2 if m == 2 else g) == eye
    print(f"n={n} bound={b} unimodular={total} finite={finite} finite in kernels={counts} minpoly samples={samples}")


def expand():
    eye = identity_matrix(ZZ, 2)
    for p, k in product((2, 3, 5), (1, 2)):
        if (p, k) == (2, 1):
            a = -eye
            assert not divisible(a, p) and (eye + 2*a)**2 == eye
            print("p=2 k=1 A=-I r=2 gives I")
            continue
        tests = 0
        for a in box(2, 2):
            if divisible(a, p):
                continue
            for r in (2, 3, 5, 7):
                assert (eye + p**k*a)**r != eye
                tests += 1
        print(f"p={p} k={k} nonidentity powers={tests}")


def embed(name, group, size):
    n = group[0].nrows()
    assert len(group) == len({tuple(g.list()) for g in group}) == size
    images = {}
    orders = {}
    for p in (2, 3, 5):
        images[p] = len({tuple(x % p for x in g.list()) for g in group})
        if p == 2:
            assert images[p] < size
        else:
            assert images[p] == size
            orders[p] = prod(p**n - p**i for i in range(n))
            assert orders[p] == GL(n, p).order() and orders[p] % size == 0
    print(f"{name} order={size} images={images} GL orders={orders}")


torsion(2, 4)
torsion(3, 1)
expand()
for n, size in ((2, 8), (3, 48), (4, 384)):
    group = [matrix(ZZ, n, n, lambda i, j: signs[i] if perm[i] == j else 0)
             for perm in permutations(range(n)) for signs in product((-1, 1), repeat=n)]
    embed(f"signed permutations n={n}", group, size)

u = matrix(ZZ, [[0, -1], [1, 1]])
v = matrix(ZZ, [[1, 1], [0, -1]])
group = [u**i * v**j for i in range(6) for j in range(2)]
assert all(g*t in group for g in group for t in (u, v))
embed("two generators n=2", group, 12)
