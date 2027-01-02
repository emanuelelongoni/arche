"""Draw the new figures of the readings that the lane topology raises. Every position that states something is computed.

    python3 tools/reading_figures_raise_topology.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[1] / "developments"
Fig, n1 = df.Fig, df.n1


def reading(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def dashed(f, d, k="l"):
    f.path(d, k, ' stroke-dasharray="3 4"')


# ---------------------------------------------------------------- Which points does a set touch?
reading("dev.top.nearness.touching.from-outside")

# A set of numbers: pieces ("i", a, b, left, right), ("p", a) and ("q", a, b), the fractions from a to b.
# `left` and `right` say whether the end belongs to it (None: it goes on).


def number_line(f, X, y, pieces, lo, hi):
    f.line(X(lo), y, X(hi), y, "h")
    for q in pieces:
        if q[0] == "i":
            _, a, b, left, right = q
            f.line(X(a), y, X(b), y, "l")
        elif q[0] == "p":
            f.dot(X(q[1]), y, "a", 4)
        else:
            n = 13
            for i in range(n):
                f.dot(X(q[1] + (q[2] - q[1]) * i / (n - 1)), y, "a", 1.3)
    for q in pieces:
        if q[0] == "i":
            for t, e in ((q[1], q[3]), (q[2], q[4])):
                if e is not None:
                    f.dot(X(t), y, "a" if e else "c", 4)


I = lambda a, b, left=0, right=0: ("i", a, b, left, right)

# The set with a slit, and its three outsides.
with Fig("thrice", 168) as f:
    lo, hi = -1.15, 3.15
    X = lambda t: 50 + 46 * (t - lo)
    U, out, two = [I(0, 1), I(1, 2)], [I(lo, 0, None, 0), I(2, hi, 0, None)], [I(0, 2)]
    for i, (name, s) in enumerate((("_U_", U), ("1st", out), ("2nd", two), ("3rd", out))):
        y = 18 + 36 * i
        f.text(20, y + 5, name, size=14)
        number_line(f, X, y, s, lo, hi)
    for t in (0, 1, 2):
        f.text(X(t), 154, str(t))

# An open set W that misses A. Three of its points.
with Fig("shield", 176) as f:
    f.raw('<path class="wash" d="M8 20C60 4 112 30 104 84C98 132 60 168 8 160Z"/>')
    f.path("M8 20C60 4 112 30 104 84C98 132 60 168 8 160", "l")
    f.text(46, 92, "_A_")
    x, y, r = 178, 88, 66
    dashed(f, f"M{x - r} {y}A{r} {r} 0 1 1 {x + r} {y}A{r} {r} 0 1 1 {x - r} {y}Z")
    for u, v in ((126, 82), (176, 52), (206, 110)):
        assert math.hypot(u - x, v - y) < r
        f.dot(u, v, "a", 4)
    f.text(168, 98, "_W_")

# The seven bounded sets of the example with fourteen.
with Fig("seven", 246) as f:
    X = lambda t: 54 + 37 * t
    rows = [("A", [I(0, 1), I(1, 2), ("p", 3), ("q", 4, 5)]),
            ("soA", [I(0, 2, 1, 1), ("p", 3), I(4, 5, 1, 1)]),
            ("ooA", [I(0, 2), I(4, 5)]),
            ("soooA", [I(0, 2, 1, 1), I(4, 5, 1, 1)]),
            ("osA", [I(0, 1), I(1, 2)]),
            ("soosA", [I(0, 2, 1, 1)]),
            ("ooosA", [I(0, 2)])]
    for i, (name, parts) in enumerate(rows):
        y = 16 + 30 * i
        f.text(20, y + 5, f"_{name}_", size=13)
        number_line(f, X, y, parts, -.2, 5.2)
    for t in range(6):
        f.text(X(t), 240, str(t), size=13)

# Two functions that differ at x differ near x: one stays below t, the other above it.
with Fig("between", 182) as f:
    x, t, d = 132, 84, 34
    F = lambda u: 112 + 20 * math.sin((u - x) / 34) * (1 if u < x else .7)
    G = lambda u: 56 - 15 * math.sin((u - x) / 42)
    assert all(F(u) > t + 4 and G(u) < t - 4 for u in range(x - d, x + d + 1))
    f.box(x - d, 16, 2 * d, 138, "wash", 0)
    f.line(14, 154, 244, 154, "h")
    dashed(f, f"M14 {t}H244", "h")
    for h in (F, G):
        f.path("M" + "L".join(f"{u} {n1(h(u))}" for u in range(18, 241, 3)), "l")
    f.dot(x, F(x), "a", 4); f.dot(x, G(x), "a", 4); f.dot(x, 154, "a", 3)
    f.text(x, 173, "_x_"); f.text(20, t - 6, "_t_")
    f.text(232, F(232) - 9, "_f_"); f.text(232, G(232) - 9, "_g_")

# Small open intervals around all fractions between 0 and 1, of total length 1/10, to scale, and the three outsides.
with Fig("bet", 168) as f:
    X = lambda t: 50 + 196 * t
    fractions = [(p, q) for q in range(2, 40) for p in range(1, q) if math.gcd(p, q) == 1]
    for i, name in enumerate(("_U_", "1st", "2nd", "3rd")):
        y = 18 + 36 * i
        f.text(20, y + 5, name, size=14)
        number_line(f, X, y, [I(0, 1)] if i == 2 else [], 0, 1)
    for n, (p, q) in enumerate(fractions[:12], 1):
        w = .1 / 2 ** n
        f.raw(f'<rect class="a" x="{X(p / q - w / 2):.2f}" y="13" width="{196 * w:.2f}" height="10"/>')
    for t in (0, 1):
        f.text(X(t), 154, str(t))

# Measurements that decide whether x > 0, and one that does not.
with Fig("silent", 104) as f:
    X = lambda u: 128 + 50 * u
    f.line(8, 60, 248, 60, "h"); f.line(X(0), 54, X(0), 66, "l"); f.text(X(0), 88, "0")
    for a, b, word in ((-1.9, -1, "no"), (-.45, .45, "?"), (1, 1.9, "yes")):
        f.line(X(a), 60, X(b), 60, "l"); f.dot(X(a), 60, "c", 4); f.dot(X(b), 60, "c", 4)
        f.text(X((a + b) / 2), 36, word)
