"""Recompute the concrete representation calculations with sage -python."""
from itertools import product

from sage.all import (
    GF, QQ, ZZ, CyclotomicField, GL, identity_matrix, libgap, matrix,
    span, vector,
)


def cyclic_shift(field, dimension):
    return matrix(field, dimension, lambda i, j: int(i == (j+1) % dimension))


def invariant_subspaces(field, generators):
    space = field**generators[0].nrows()
    return [U for d in range(space.dimension()+1) for U in space.subspaces(d)
            if all(g*u in U for g in generators for u in U.basis())]


M = matrix(QQ, [[0, -1], [1, -1]])
T = matrix(QQ, [[0, 1], [1, 0]])
cyclic = [M**k for k in range(3)]
assert M**3 == identity_matrix(QQ, 2) and T*M*T == M**-1
assert not M.charpoly().roots(QQ)
S = sum(g.transpose()*g for g in cyclic)
assert S == matrix(QQ, [[4, -2], [-2, 4]]) and M.transpose()*S*M == S
H = [g*T**e for g, e in product(cyclic, range(2))]
assert len({tuple(g.list()) for g in H}) == 6
S = sum(g.transpose()*g for g in H)
assert S == matrix(QQ, [[8, -4], [-4, 8]])
assert all(g.transpose()*S*g == S for g in H)

F = GF(3)
I = identity_matrix(F, 3)
C = cyclic_shift(F, 3)
N = C-I
assert [int((N**j).right_nullity()) for j in (1, 2, 3)] == [1, 2, 3]
assert [U.dimension() for U in invariant_subspaces(F, [C])] == [0, 1, 2, 3]
swaps = [matrix(F, [list(row) for row in I.rows()]) for _ in range(2)]
swaps[0].swap_rows(0, 1)
swaps[1].swap_rows(1, 2)
assert [U.dimension() for U in invariant_subspaces(F, swaps)] == [0, 1, 2, 3]
assert span([vector(F, [1, 1, 1])]) == N.right_kernel()

for n in (3, 4):
    field = CyclotomicField(n)
    z = field.gen()
    shift = cyclic_shift(field, n)
    columns = [vector(field, [z**(-j*k) for j in range(n)]) for k in range(n)]
    assert matrix(field, columns).rank() == n
    assert all(shift*v == z**k*v for k, v in enumerate(columns))

for p, expected in [(2, 1), (3, 0), (5, 2)]:
    F = GF(p)
    J = matrix(F, [[0, -1], [1, 0]])
    assert sum(U.dimension() == 1 for U in invariant_subspaces(F, [J])) == expected
for p in (2, 3, 5, 7, 11):
    F = GF(p)
    assert GL(2, F)(matrix(F, [[1, 1], [0, 1]])).order() == p

groups = [libgap.SymmetricGroup(3), libgap.AlternatingGroup(4),
          libgap.QuaternionGroup(8), libgap.DihedralGroup(8)]
assert [g.Size() / g.DerivedSubgroup().Size() for g in groups] == [2, 3, 4, 4]

A = matrix(QQ, [[0, QQ(1)/2], [2, 0]])
B = matrix(QQ, [[QQ(1)/2, 0], [0, 1]])
assert B.inverse()*A*B == matrix(ZZ, [[0, 1], [1, 0]])
print("Representations: exact averaging, invariant subspaces and matrix checks passed.")
