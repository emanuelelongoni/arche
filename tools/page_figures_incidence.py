"""Draw the figures of the pages on points and lines (library/pages) into library/drills/figures.

    python3 tools/page_figures_incidence.py
"""
import itertools as it
import math

from drill_figures import Fig, n1

cross = lambda a, b, c: (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

# Nine trees in ten rows of three, and the six pairs that are left.
with Fig("trees", 150) as f:
    T = [(0, 2), (2, 2), (4, 2), (1, 1), (2, 1), (3, 1), (0, 0), (2, 0), (4, 0)]
    at = lambda p: (28 + 50 * p[0], 124 - 50 * p[1])
    rows = [r for r in it.combinations(T, 3) if not cross(*r)]
    assert len(rows) == 10
    poor = [q for q in it.combinations(T, 2) if not any(set(q) <= set(r) for r in rows)]
    assert len(poor) == 6
    for a, b in poor:
        f.path("M%s %sL%s %s" % tuple(map(n1, at(a) + at(b))), "h", ' stroke-dasharray="4 4"')
    for r in rows:
        a, b = max(it.combinations(r, 2), key=lambda q: math.dist(*q))
        f.line(*at(a), *at(b))
    for p in T:
        f.dot(*at(p))

# Seven points with six straight rows of three, and one bent row through the middles.
with Fig("nolist", 190) as f:
    A = [(128 + 88 * math.cos(math.radians(w)), 108 - 88 * math.sin(math.radians(w))) for w in (90, 210, 330)]
    M = [tuple((A[(i + 1) % 3][k] + A[(i + 2) % 3][k]) / 2 for k in (0, 1)) for i in range(3)]
    for i in range(3):
        f.line(*A[i], *A[(i + 1) % 3])
        f.line(*A[i], *M[i])
    f.raw('<circle class="l" cx="128" cy="108" r="44" stroke-dasharray="5 4"/>')
    for p in (*A, *M, (128, 108)):
        f.dot(*p)

# The field with its trees.
with Fig("field", 214) as f:
    C = [(0, 0), (7, 1), (8, 5), (3, 7)]
    at = lambda p: (28 + 25 * p[0], 194 - 25 * p[1])
    side = lambda p: [cross(C[i], C[(i + 1) % 4], p) for i in range(4)]
    G = list(it.product(range(9), range(8)))
    inside = [p for p in G if min(side(p)) > 0]
    assert len(inside) == 33 and [p for p in G if min(side(p)) == 0] == sorted(C)
    d = "M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(at, C)) + "Z"
    f.path(d, "wash"); f.path(d)
    for p in G:
        f.dot(*at(p), "a" if p in inside or p in C else "c", 5 if p in C else 3.2 if p in inside else 2)
