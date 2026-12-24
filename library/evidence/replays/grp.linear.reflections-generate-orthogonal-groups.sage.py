"""Exact rational samples for reflection length, not a test of the general theorem."""
from itertools import permutations, product

from sage.all import QQ, diagonal_matrix, identity_matrix, matrix, vector
from sage.version import version


def mirror(a):
    assert a != 0
    I = identity_matrix(QQ, len(a))
    s = I - (2 / a.dot_product(a)) * a.column() * a.row()
    assert s.transpose() * s == I and s.det() == -1
    assert s * a == -a and s * s == I
    return s


def reduce_length(A):
    n = A.nrows()
    I = identity_matrix(QQ, n)
    assert A.transpose() * A == I
    fixed = (A - I).right_kernel()
    d = n - fixed.dimension()
    determinant = A.det()
    k = 0
    while A != I:
        x = next(e for e in I.columns() if A * e != e)
        s = mirror(A * x - x)
        assert s * (A * x) == x
        A = s * A
        larger = (A - I).right_kernel()
        assert fixed.is_subspace(larger) and fixed.dimension() < larger.dimension()
        fixed = larger
        k += 1
    assert k == d and determinant == (-1)**k
    return k


def row(label, A, basis, normals, order=None):
    n = A.nrows()
    I = identity_matrix(QQ, n)
    assert (A - I).right_kernel() == (QQ**n).span(basis)
    P = I
    for a in normals:
        P = P * mirror(a)
    assert P == A and reduce_length(A) == len(normals)
    if order:
        assert A**order == I and A**(order // 2) != I
    print(f"O({n}) {label}: fixed dimension {len(basis)}, length {len(normals)}, det {A.det()}")


print(f"Sage {version}")
for n, expected in enumerate((2, 8, 48, 384), start=1):
    count = 0
    for p in permutations(range(n)):
        for signs in product((-1, 1), repeat=n):
            A = matrix(QQ, n, n, lambda i, j: signs[j] if i == p[j] else 0)
            reduce_length(A)
            count += 1
    assert count == expected
    print(f"n={n}: all {count} signed permutation matrices passed")

I = identity_matrix(QQ, 2)
u, v = I.columns()
row("I", I, [u, v], [])
# The line spanned by (2,1) makes half the angle of the rotation below.
a = -u + 2*v
row("Ref along (2,1)", matrix(QQ, [[3, 4], [4, -3]]) / 5, [2*u + v], [a], 2)
row("Rot(3/5,4/5)", matrix(QQ, [[3, -4], [4, 3]]) / 5, [], [a, v])

I = identity_matrix(QQ, 3)
x, y, z = I.columns()
row("I", I, [x, y, z], [])
row("s_(1,1,1)", I - (QQ(2)/3)*matrix(QQ, 3, 3, [1]*9), [x-y, y-z], [x+y+z], 2)
row("half turn", diagonal_matrix(QQ, [1, -1, -1]), [x], [y, z], 2)
row("-I", -I, [], [x, y, z], 2)
row("quarter turn and reflection", matrix(QQ, [[0, -1, 0], [1, 0, 0], [0, 0, -1]]),
    [], [x-y, y, z], 4)
