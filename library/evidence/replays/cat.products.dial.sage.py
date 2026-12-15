"""Finite check of the two circuits in the dial exercise."""

from itertools import product

from sage.all import Set
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}")
# Left then right, off = 0. Keep all four stops with either wiring.
rows = {"N": (0, 0), "E": (0, 1), "S": (1, 1), "W": (1, 0)}
requests = list(product((0, 1), repeat=2))
assert Set(rows).cardinality() == len(requests) == 4
assert [d for d, (x, _) in rows.items() if not x] == ["N", "E"]

for changed, expected in [(False, ["N", "E", "W", "S"]), (True, ["NE", "", "", "SW"])]:
    outputs = {d: (x, x if changed else y) for d, (x, y) in rows.items()}
    stops = ["".join(d for d, reading in outputs.items() if reading == cue) for cue in requests]
    assert stops == expected
    print(("Copied" if changed else "Original") + " (00, 01, 10, 11): " + ", ".join(s or "none" for s in stops))
