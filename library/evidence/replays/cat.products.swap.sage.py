"""One-cue tests and two translations of all four lamp messages."""
from itertools import product

from sage.all import Set
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}")
# The physical columns always read left, then right.
table = {"N": (0, 0), "E": (0, 1), "S": (1, 1), "W": (1, 0)}
requests = list(product((0, 1), repeat=2))
assert Set(table.values()) == Set(requests)
for i, other in enumerate(("E", "W")):
    assert table["N"][i] == table[other][i] == 0
    assert table["N"][1-i] != table[other][1-i]
    print(f"Only column {i+1}: N and {other} agree")

for borrowed, expected in ((False, "NEWS"), (True, "NWES")):
    readings = {stop: pair[::-1] if borrowed else pair for stop, pair in table.items()}
    select = {pair: stop for stop, pair in readings.items()}
    actual = "".join(select[pair] for pair in requests)
    assert actual == expected
    assert all(readings[select[pair]] == pair for pair in requests)
    assert all(select[readings[stop]] == stop for stop in table)
    print(("Borrowed" if borrowed else "Old") + f" (00, 01, 10, 11): {actual}, both trips OK")
