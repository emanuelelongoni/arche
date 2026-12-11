"""Recompute the index-three actions and their Schreier bases in SageMath."""

from collections import Counter, deque
from itertools import product

from sage.all import FreeGroup, SymmetricGroup

free = FreeGroup("a,b")
a, b = free.gens()
identity = free.one()
symmetric = SymmetricGroup(3)
cycle = symmetric("(1,2,3)")
s = symmetric("(2,3)")
t = symmetric("(1,2)")
trivial = symmetric.one()
transitive = {
    (p, q)
    for p, q in product(symmetric, repeat=2)
    if len(symmetric.subgroup([p, q]).orbit(1)) == 3
}
assert len(transitive) == 26


def relabel(pair, sigma):
    return tuple(sigma**-1 * p * sigma for p in pair)


classes = {frozenset(relabel(pair, sigma) for sigma in symmetric) for pair in transitive}
assert Counter(map(len, classes)) == {2: 4, 6: 3}
assert len({frozenset([pair, relabel(pair, s)]) for pair in transitive}) == 13


def schreier_basis(p, q):
    representatives = {1: identity}
    pending = deque([1])
    moves = [(a, p), (a**-1, p**-1), (b, q), (b**-1, q**-1)]
    while pending:
        point = pending.popleft()
        for letter, permutation in moves:
            destination = permutation(point)
            if destination not in representatives:
                representatives[destination] = representatives[point] * letter
                pending.append(destination)
    return {
        word * letter * representatives[permutation(point)]**-1
        for point, word in representatives.items()
        for letter, permutation in [(a, p), (b, q)]
    } - {identity}


rows = {
    (trivial, cycle): {a, b**-1*a*b, b*a*b**-1, b**3},
    (cycle, trivial): {b, a**-1*b*a, a*b*a**-1, a**3},
    (cycle, cycle): {a**-1*b, b*a**-1, a**3, a*b*a},
    (cycle, cycle**-1): {a*b, b*a, a**-1*b*a**-1, a**3},
    (s, t): {a, b**2, b*a**2*b**-1, b*a*b*a**-1*b**-1},
    (s, cycle): {a, b**-1*a*b**-1, b*a*b, b**3},
    (cycle, s): {b, a**-1*b*a**-1, a**3, a*b*a},
}
assert all(schreier_basis(*pair) == expected for pair, expected in rows.items())
assert all(sum(pair in orbit for pair in rows) == 1 for orbit in classes)
print("All seven Schreier bases and index-three action counts agree.")
