"""Check Bruhat double cosets and the adjacent-cell rule by finite enumeration."""

from collections import Counter
from itertools import product

from sage.all import GF, GL, Permutations, SL, matrix


def label(g):
    n = g.nrows()
    ranks = [[g[i:, :j].rank() for j in range(n + 1)] for i in range(n)]
    return tuple(
        max(i + 1 for i in range(n) if ranks[i][j] > ranks[i][j - 1])
        for j in range(1, n + 1)
    )


for n, q in [(1, 3), (2, 3), (2, 4), (2, 5), (3, 2)]:
    field = GF(q)
    permutations = [tuple(w) for w in Permutations(n)]
    representatives = {
        w: matrix(field, n, n, lambda i, j: int(i + 1 == w[j]))
        for w in permutations
    }
    matrices = [g.matrix() for g in GL(n, field)]
    trivial = tuple(range(1, n + 1))
    borel = [g for g in matrices if label(g) == trivial]
    counts = Counter(map(label, matrices))
    for w in permutations:
        inversions = sum(w[i] > w[j] for i in range(n) for j in range(i + 1, n))
        assert counts[w] == len(borel) * q**inversions
        for i in range(1, n):
            swap = list(trivial)
            swap[i - 1], swap[i] = swap[i], swap[i - 1]
            simple = representatives[tuple(swap)]
            sw = tuple(swap[value - 1] for value in w)
            predicted = {sw} if w.index(i) < w.index(i + 1) else {sw, w}
            assert {label(simple * b * representatives[w]) for b in borel} == predicted

for q in (2, 3, 4, 5):
    field = GF(q)
    swap = matrix(field, [[0, -1], [1, 0]])
    upper = [matrix(field, [[a, b], [0, a**-1]]) for a, b in product(field, repeat=2) if a]
    big = {tuple((u * swap * v).list()) for u, v in product(upper, repeat=2)}
    assert len(big) == q**2 * (q - 1)
    assert big == {tuple(g.matrix().list()) for g in SL(2, field) if g.matrix()[1, 0]}

print("Bruhat cell sizes, adjacent-cell products, and the SL(2) decomposition agree.")
