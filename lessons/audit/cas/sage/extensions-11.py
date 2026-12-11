"""Recompute exact character calculations with sage -python and GAP."""
from sage.all import (
    CyclotomicField, QQ, diagonal_matrix, identity_matrix, libgap, matrix, vector,
)


def table_for(group):
    table = group.CharacterTable()
    sizes = [int(size) for size in table.SizesConjugacyClasses()]
    field = CyclotomicField(int(group.Exponent()))
    rows = matrix(field, [
        [value.sage(ring=field) for value in character.ValuesOfClassFunction()]
        for character in table.Irr()
    ])
    return rows, sizes


def check_orthogonality(rows, sizes):
    order = sum(sizes)
    adjoint = rows.conjugate_transpose()
    assert rows * diagonal_matrix(sizes) * adjoint == order * identity_matrix(len(sizes))
    assert adjoint * rows == diagonal_matrix([QQ(order) / size for size in sizes])
    assert [j for j, col in enumerate(rows.columns())
            if all(value in QQ and QQ(value) > 0 for value in col)] == [0]


for group in [libgap.CyclicGroup(3), libgap.SymmetricGroup(3),
              libgap.AlternatingGroup(4), libgap.SymmetricGroup(4),
              libgap.DihedralGroup(8), libgap.QuaternionGroup(8),
              libgap.AlternatingGroup(5)]:
    rows, sizes = table_for(group)
    check_orthogonality(rows, sizes)
    if int(group.Size()) == 60:
        assert sorted(sizes) == [1, 12, 12, 15, 20]

s3 = libgap.SymmetricGroup(3)
rows, sizes = table_for(s3)
classes = s3.ConjugacyClasses()
fixed_points = vector(rows.base_ring(), [
    sum(libgap.OnPoints(point, conjugacy_class.Representative()) == point
        for point in range(1, 4))
    for conjugacy_class in classes
])
assert sorted((int(row[0]), int(row * diagonal_matrix(sizes) * fixed_points / 6))
              for row in rows) == [(1, 0), (1, 1), (2, 1)]
pairs = vector(rows.base_ring(), [value**2 for value in fixed_points])
assert sorted((int(row[0]), int(row * diagonal_matrix(sizes) * pairs / 6))
              for row in rows) == [(1, 1), (1, 2), (2, 3)]

for prime in [2, 3, 5]:
    for group in libgap.AllSmallGroups(prime**3):
        if group.IsAbelian():
            continue
        rows, sizes = table_for(group)
        assert sorted(int(row[0]) for row in rows) == [1]*prime**2 + [prime]*(prime-1)
        assert sizes.count(1) == prime and set(sizes) == {1, prime}
        assert all(row[j] == 0 for row in rows if row[0] != 1
                   for j, size in enumerate(sizes) if size != 1)

for n in range(3, 15):
    rows, sizes = table_for(libgap.DihedralGroup(2*n))
    linear = 2 if n % 2 else 4
    assert sorted(int(row[0]) for row in rows) == [1]*linear + [2]*((2*n-linear)//4)
    root = CyclotomicField(n).gen()
    exact_values = matrix(root.parent(), [
        [root**(j*k) + root**(-j*k) for j in range(n)]
        for k in range(1, (n+1)//2)
    ])
    assert exact_values * exact_values.conjugate_transpose() == 2*n*identity_matrix((n-1)//2)
print("Exact character, permutation, dihedral and order-p^3 checks passed.")
