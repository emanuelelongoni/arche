"""Draw the figures of the pages on groups of matrices (library/pages) into library/drills/figures.

    python3 tools/page_figures_matrices.py
"""
import math

from drill_figures import Fig, n1

# The nine places over the field with three elements, with a basis (1, 0) -> (1, 1), (0, 1) -> (0, 1).
with Fig("nine", 172) as f:
    at = lambda x, y: (70 + 58 * x, 138 - 52 * y)
    for x in range(3):
        for y in range(3):
            f.dot(*at(x, y), "c", 6)
    f.arrow(*at(0, 0), *at(1, 1), 0, "l", (9, 9))
    f.arrow(*at(0, 0), *at(0, 1), 0, "h", (9, 9))
    f.text(at(1, 1)[0] + 12, at(1, 1)[1] + 5, "(1, 0)", "start")
    f.text(at(0, 1)[0] - 12, at(0, 1)[1] + 5, "(0, 1)", "end")
    f.text(at(0, 0)[0] - 14, at(0, 0)[1] + 5, "0", "end")

# A small picture under three rounded shears, whose product is nearly the turn by 30 degrees.
F = ["11111", "1....", "1....", "1111.", "1....", "1....", "1...."]
cells = [(x - 2, 3 - y) for y, row in enumerate(F) for x, c in enumerate(row) if c == "1"]
a = math.radians(30)
t, s = math.tan(a / 2), math.sin(a)
steps = [cells]
steps.append([(x + round(-t * y), y) for x, y in steps[-1]])
steps.append([(x, y + round(s * x)) for x, y in steps[-1]])
steps.append([(x + round(-t * y), y) for x, y in steps[-1]])
assert all(len(set(c)) == len(cells) for c in steps)
for (x, y), (u, v) in zip(cells, steps[-1]):
    assert abs(u - (math.cos(a) * x - s * y)) <= 1.5 and abs(v - (s * x + math.cos(a) * y)) <= 1
with Fig("threeshears", 104) as f:
    d = 6
    for i, c in enumerate(steps):
        ox, oy = 34 + 63 * i, 42
        for x, y in c:
            f.raw(f'<rect class="{"a" if i in (0, 3) else "b"}" x="{n1(ox + d * x - d / 2 + .4)}" y="{n1(oy - d * y - d / 2 + .4)}" width="{d - .8}" height="{d - .8}"/>')
        f.text(ox, 88, ["", "rows", "columns", "rows"][i], size=11.5)
