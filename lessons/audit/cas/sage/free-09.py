"""Verify finite presentations and exact affine witnesses in SageMath."""

from itertools import product
from math import factorial

from sage.all import CyclotomicField, FreeGroup, libgap, matrix


free = FreeGroup("a,b")
a, b = free.gens()
commutator = a * b * a**-1 * b**-1
for n, order in [(2, 6), (3, 12), (4, 24), (5, 60)]:
    group = free / [a**2, b**3, (a*b)**n]
    assert group.order() == order
for n, expected in {
    6: {k: 6*k*k for k in range(1, 9)},
    7: {1: 1, 2: 1, 3: 1, 4: 168, 5: 1},
}.items():
    for k, order in expected.items():
        group = free / [a**2, b**3, (a*b)**n, commutator**k]
        assert group.order() == order

for n in range(1, 9):
    assert (free / [a**n*b**-2, b*a*b**-1*a]).order() == 4*n
for n in range(2, 8):
    runs = [
        [tuple(range(m - 1, k - 1, -1)) for k in range(1, m + 1)]
        for m in range(2, n + 1)
    ]
    # GAP acts on the right, so evaluate the words in reverse order.
    swaps = {}
    for i in range(1, n):
        images = list(range(1, n + 1))
        images[i - 1], images[i] = images[i], images[i - 1]
        swaps[i] = libgap.PermList(images)
    values = set()
    for choices in product(*runs):
        word = [i for run in choices for i in run]
        value = libgap.PermList(list(range(1, n + 1)))
        for i in reversed(word):
            value *= swaps[i]
        values.add(value)
    assert len(values) == factorial(n)

field = CyclotomicField(3)
omega = field.gen()


def affine(slope, offset):
    return matrix(field, [[slope, offset], [0, 1]])


alpha = affine(-1, 0)
beta = affine(omega, 1)
identity = affine(1, 0)
c = alpha * beta
u = alpha * c**3
assert alpha**2 == beta**3 == c**6 == identity
assert u == affine(1, -2*omega)
assert c**2*u*c**-2 == affine(1, -2)
assert alpha*beta*alpha**-1*beta**-1 == affine(1, -2)

print("Finite presentations, symmetric-group normal forms and affine translations verified.")
