"""Compute each entry by solving the equation in the middle group."""
from itertools import product

from sage.all import GF, Integers, VectorSpace
from sage.env import SAGE_VERSION


def entries(move, hidden):
    section = (move - move, move)
    table = []
    for x, y in product((0, 1), repeat=2):
        destination = section[(x + y) % 2]
        labels = [a for a, k in enumerate(hidden) if k + destination == section[x] + section[y]]
        assert len(labels) == 1
        table.append(labels[0])
    return table


print(f"Sage {SAGE_VERSION}")
dial = Integers(4)
pair = VectorSpace(GF(2), 2)
for u in dial:
    if int(u) % 2:
        assert entries(u, [dial(0), dial(2)]) == [0, 0, 0, 1]
for v in pair:
    if v[1] == 1:
        assert entries(v, [pair((0, 0)), pair((1, 0))]) == [0, 0, 0, 0]
print("Both odd steps give 0001. Both pair switches give 0000.")

wheel = Integers(10)
hidden = [wheel(2*b) for b in range(5)]
labels = []
for k in hidden:
    move = wheel(3) + k
    assert int(move) % 2 == 1
    table = entries(move, hidden)
    assert table[:3] == [0, 0, 0]
    labels.append(table[3])
assert labels == [3, 0, 2, 4, 1]
print("C10 starting at 3, corners in adjustment order", labels)
