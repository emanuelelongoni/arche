"""Exact rational samples for Euler's rotation theorem and its boundaries."""

from itertools import permutations, product
from math import factorial

from sage.all import QQ, block_diagonal_matrix, identity_matrix, matrix
from sage.version import version


def signed_permutations(n):
    for p in permutations(range(n)):
        for signs in product((-1, 1), repeat=n):
            yield matrix(QQ, n, n, {(i, p[i]): signs[i] for i in range(n)})


def check_rotation(A):
    I = identity_matrix(QQ, 3)
    assert A.transpose() * A == I and A.det() == 1
    fixed = (A - I).right_kernel()
    assert fixed.dimension() == (3 if A == I else 1)
    x = fixed.basis()[0]
    assert x != 0 and A * x == x
    plane = matrix(QQ, [x]).right_kernel()
    v = plane.basis()[0]
    w = x.cross_product(v)
    P = matrix(QQ, [x, v, w]).transpose()
    assert P.det() > 0 and v.dot_product(w) == 0
    assert v in plane and w in plane and A * v in plane and A * w in plane
    B = P.inverse() * A * P
    assert B[0, 0] == 1 and B[0, 1] == B[0, 2] == B[1, 0] == B[2, 0] == 0
    C = B[1:, 1:]
    assert C.det() == 1 and C.trace() == A.trace() - 1 and abs(C.trace()) <= 2


print("Sage", version)
rotations = []
for n in range(1, 6):
    I = identity_matrix(QQ, n)
    total = missing = 0
    for A in signed_permutations(n):
        total += 1
        d = A.det()
        assert A.transpose() * A == I and d in (-1, 1)
        fixed = (A - I).right_kernel().dimension()
        if d == -1:
            assert (A + I).right_kernel().dimension() > 0
            if n % 2 == 0:
                assert fixed > 0
        elif n % 2:
            assert fixed > 0
            if n == 3:
                rotations.append(A)
        elif fixed == 0:
            missing += 1
    assert total == 2**n * factorial(n)
    extra = f", det +1 without eigenvalue 1: {missing}" if n % 2 == 0 else ""
    print(f"n={n}: {total} signed permutations{extra}")

assert len(rotations) == 24
for A in rotations:
    check_rotation(A)
print("SO(3): 24 signed permutations passed")

I = identity_matrix(QQ, 3)
count = 0
for a, b, c in product(range(-2, 3), repeat=3):
    S = matrix(QQ, [[0, a, b], [-a, 0, c], [-b, -c, 0]])
    check_rotation((I - S) * (I + S).inverse())
    count += 1
assert count == 125
print("SO(3): 125 Cayley transforms passed")

J = matrix(QQ, [[0, -1], [1, 0]])
for A in (-identity_matrix(QQ, 2), -identity_matrix(QQ, 4), J, block_diagonal_matrix(J, J)):
    I = identity_matrix(QQ, A.nrows())
    assert A.transpose() * A == I and A.det() == 1
    assert (A - I).right_kernel().dimension() == 0
print("SO(2) and SO(4): -I in both dimensions, J and diag(J,J) fix only zero")
