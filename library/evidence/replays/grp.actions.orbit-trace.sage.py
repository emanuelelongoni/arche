"""A four-counter switch and the rational sign representation."""
from sage.all import GF, QQ, identity_matrix, matrix
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}")
# Column x is the image of the basis vector at x.
swap = matrix(QQ, 4, 4, lambda y, x: int(y == [1, 0, 2, 3][x]))
idle = identity_matrix(QQ, 4)
assert swap * swap == idle
assert list(swap.diagonal()) == [0, 0, 1, 1]
assert (idle.trace(), swap.trace()) == (4, 2)
for K in [QQ, GF(2), GF(3), GF(5)]:
    A, B = idle.change_ring(K), swap.change_ring(K)
    assert (B - A).right_kernel().dimension() == 3
    if K.characteristic() == 2:
        assert K(2) == 0
        print("F2: fixed dimension 3, division by two unavailable")
        continue
    P = (A + B) * (K(1) / K(2))
    assert list(P.diagonal()) == [K(1) / K(2), K(1) / K(2), K(1), K(1)]
    assert P * P == P and B * P == P and P.rank() == 3 and P.trace() == K(3)
    print(f"characteristic {K.characteristic()}: rank {P.rank()}, trace {P.trace()}")
negative = matrix(QQ, [[-1]])
assert negative**2 == identity_matrix(QQ, 1)
assert negative.trace() == -1 and (negative - 1).right_kernel().dimension() == 0
print("Q sign line: traces 1 and -1, fixed dimension 0")
