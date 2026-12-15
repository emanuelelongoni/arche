"""A finite check of the rehearsal chart, including a card outside both rows."""

from itertools import product

from sage.all import Set
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}")
# Amber, Blue down the page. First, second across. 0 is dark.
chart = ((1, 1), (0, 1))
visitor = (1, 0)
assert chart[1] == (0, 1) and chart[0][1] == 1
assert visitor not in Set(chart)
print("Blue: 01, Amber second: 1, visitor: 10 (absent)")

# Exhaust charts entered by column and pairs of programmes entered by row.
cards = list(product((0, 1), repeat=2))
families = list(product(cards, repeat=2))
positions = [(name, beat) for beat in range(2) for name in range(2)]
charts = [dict(zip(positions, bits)) for bits in product((0, 1), repeat=4)]

def perform(g):
    return {(a, b): g[a][b] for a, b in positions}

def rows(f):
    return tuple(tuple(f[a, b] for b in range(2)) for a in range(2))

for f in charts:
    assert perform(rows(f)) == f
    assert [g for g in families if perform(g) == f] == [rows(f)]
for g in families:
    assert rows(perform(g)) == g
print(f"{len(charts)} charts with unique families, {len(families)} families recovered")
