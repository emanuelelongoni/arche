"""Draw the figures that the lane linear-1 added when it raised its readings. Positions are computed from the mathematics.

    python3 tools/reading_figures_raise_linear_1.py [name of a reading, or a part of it]
"""
import sys

import drill_figures as df

DEVS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig
WANTED = sys.argv[1] if len(sys.argv) > 1 else ""


def reading(dev):
    """Draw into this reading's folder. False if another reading was asked for."""
    df.HERE = DEVS / dev / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)
    return WANTED in dev


if reading("dev.lin.spaces.span.what-is-reached"):
    # A finished board: dark what a and b make possible, hollow the same with lamp 1 changed.
    with Fig("halves", 204) as f:
        ex, ey, ez = (92, 14), (44, -36), (0, -92)
        P = lambda v: (44 + sum(c * e[0] for c, e in zip(v, (ex, ey, ez))), 152 + sum(c * e[1] for c, e in zip(v, (ex, ey, ez))))
        V = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
        for v in V:
            for i in range(3):
                if not v[i]:
                    f.line(*P(v), *P(tuple(c + (k == i) for k, c in enumerate(v))), "l" if i == 0 else "h")
        a, b = (1, 1, 0), (0, 1, 1)
        reached = {tuple((p * x + q * y) % 2 for x, y in zip(a, b)) for p in (0, 1) for q in (0, 1)}
        losing = {((x + 1) % 2, y, z) for x, y, z in reached}
        assert len(reached) == 4 and reached | losing == set(V) and not reached & losing
        for v in V:
            f.dot(*P(v), "a" if v in reached else "c", 5.4)
        for v, s, dx, dy in (((0, 0, 0), "0", -13, 6), (a, "_a_", 14, 6), (b, "_b_", 14, -6), ((1, 0, 0), "_t_", 6, 21)):
            f.text(P(v)[0] + dx, P(v)[1] + dy, s)

    # The slice of the space that contains t and b - a, with the levels of T = x - y + z.
    with Fig("levels", 190) as f:
        T = lambda v: v[0] - v[1] + v[2]
        d, t = (-1, 0, 1), (1, 0, 0)
        at = lambda p, q: (66 + 92 * p + 20 * q, 156 - 62 * q)  # the point p(b - a) + qt
        for q in (0, 1, 2):
            y = at(0, q)[1]
            f.line(34, y, 214, y, "h")
            f.text(224, y + 5, str(q), at="start")
        c = tuple(x + 2 * y for x, y in zip(d, t))
        assert c == (1, 0, 1) and (T(d), T(t), T(c)) == (0, 1, 2)
        f.line(*at(1, 0), *at(1, 2), "h")
        f.arrow(*at(1, 0), *at(1, 1), cut=(6, 2)); f.arrow(*at(1, 1), *at(1, 2), cut=(2, 6))
        f.arrow(*at(0, 0), *at(0, 1), cut=(5, 6))
        for p, q, k, s, dx, dy in ((0, 0, "a", "0", 0, 20), (1, 0, "a", "_b_ − _a_", 0, 20), (0, 1, "b", "_t_", -14, 4), (1, 2, "b", "_c_", 0, -12)):
            x, y = at(p, q)
            f.dot(x, y, k); f.text(x + dx, y + dy, s)
        f.text(at(1, 0)[0] + 24, (at(1, 0)[1] + at(1, 1)[1]) / 2 + 5, "_t_"); f.text(at(1, 1)[0] + 24, (at(1, 1)[1] + at(1, 2)[1]) / 2 + 5, "_t_")
