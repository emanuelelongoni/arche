"""Enumerate small transitive actions and check grid words with SageMath."""

from itertools import product

from sage.all import FreeGroup, Permutations, factorial


def connected(permutations):
    orbit = {1}
    pending = [1]
    while pending:
        point = pending.pop()
        for permutation in permutations:
            image = permutation[point - 1]
            if image not in orbit:
                orbit.add(image)
                pending.append(image)
    return len(orbit) == len(permutations[0])


for rank, expected in [(2, [1, 3, 13, 71, 461]), (3, [1, 7, 97, 2143])]:
    for k, count in enumerate(expected, 1):
        permutations = [tuple(p) for p in Permutations(k)]
        transitive = sum(connected(action) for action in product(permutations, repeat=rank))
        assert transitive == factorial(k - 1) * count

free = FreeGroup("a,b")
a, b = free.gens()
grid_basis = set()
for m, n in product(range(-4, 5), repeat=2):
    representative = a**m * b**n
    horizontal = representative * a * (a**(m + 1) * b**n)**-1
    vertical = representative * b * (a**m * b**(n + 1))**-1
    assert vertical == free.one()
    assert horizontal == a**m * b**n * a * b**-n * a**(-m - 1)
    if n == 0:
        assert horizontal == free.one()
    else:
        letters = horizontal.Tietze()
        assert letters.count(1) == letters.count(-1)
        assert letters.count(2) == letters.count(-2)
        assert horizontal != free.one()
        grid_basis.add(horizontal)
assert len(grid_basis) == 72
print("Small transitive action counts and 72 distinct grid generators agree.")
