"""Draw the figures of the readings on free groups. Positions are computed.

    python3 tools/reading_figures_free.py [name of a reading, or a part of it]
"""
import math

from reading_figures_alternating import Fig, reading

STEP = {"a": (1, 0), "A": (-1, 0), "b": (0, 1), "B": (0, -1)}


def ball(n):
    """All reduced words with at most n letters. A capital is the inverse of its small letter."""
    edge, out = [""], [""]
    for _ in range(n):
        edge = [r + c for r in edge for c in "aAbB" if not r.endswith(c.swapcase())]
        out += edge
    return out


def spot(r, first, ratio):
    x = y = 0
    l = first
    for c in r:
        x, y, l = x + l * STEP[c][0], y + l * STEP[c][1], l * ratio
    return x, y


if reading("dev.grp.free.reduced-words.dead-ends"):
    with Fig("tree", 236) as f:
        at = lambda r: (128 + spot(r, 58, .49)[0], 118 - spot(r, 58, .49)[1])
        for r in ball(3)[1:]:
            f.line(*at(r[:-1]), *at(r), "h")
        for i in range(3):
            f.line(*at("aBa"[:i]), *at("aBa"[:i + 1]), "l")
        f.dot(*at("")); f.dot(*at("aBa"), "a")
        f.text(118, 110, "_ε_"); f.text(at("a")[0] - 26, 110, "_a_"); f.text(118, 78, "_b_")

if reading("dev.grp.free.basis-from-spanning-tree.even-words"):
    with Fig("two", 168) as f:
        p, q = (52, 84), (204, 84)
        for bend, x, k in ((26, "a", "x"), (84, "b", "l")):
            f.arrow(*p, *q, -bend, k); f.arrow(*q, *p, -bend, "l")
            f.text(128, 84 - bend / 2 - 6, f"_{x}_"); f.text(128, 84 + bend / 2 + 15, f"_{x}_")
        f.dot(*p); f.dot(*q, "b")
        f.text(30, 89, "even", size=13); f.text(228, 89, "odd", size=13)
    with Fig("three", 128) as f:
        x, y = (62, 128, 194), 74
        side = lambda u, s: (f.path(f"M{u + s * 7} {y - 5}C{u + s * 40} {y - 28} {u + s * 40} {y + 28} {u + s * 7} {y + 5}"), f.text(u + s * 46, y + 5, "_a_" if s < 0 else "_b_"))
        side(x[0], -1); side(x[2], 1)
        for i, c, first in ((0, "b", True), (1, "a", True)):
            f.arrow(x[i], y, x[i + 1], y, -34, "x" if first else "l"); f.arrow(x[i + 1], y, x[i], y, -34)
            m = (x[i] + x[i + 1]) / 2
            f.text(m, y - 24, f"_{c}_"); f.text(m, y + 34, f"_{c}_")
        for i in range(3):
            f.dot(x[i], y, "a" if i == 0 else "b"); f.text(x[i], y - 14, str(i + 1), size=13)

if reading("dev.grp.free.hopfian.no-pair-lost"):
    with Fig("row", 92) as f:
        x = [26 + 51 * i for i in range(5)]
        for i, (letter, back) in enumerate((("b", True), ("a", True), ("b", False), ("a", False))):
            f.arrow(x[i + 1] - 5, 52, x[i] + 5, 52, k="x" if letter == "b" else "l") if back else f.arrow(x[i] + 5, 52, x[i + 1] - 5, 52, k="x" if letter == "b" else "l")
            f.text((x[i] + x[i + 1]) / 2, 40, f"_{letter}_")
        for i in range(5):
            f.dot(x[i], 52, "a" if i in (0, 4) else "b"); f.text(x[i], 78, str(i), size=13)

if reading("dev.grp.free.schreier-index-formula.ten-by-ten"):
    with Fig("comb", 212) as f:
        s, X, Y = 38, 128, 106
        for i in range(-2, 3):
            f.path(f"M{X + i * s} {Y - 2.5 * s}L{X + i * s} {Y + 2.5 * s}", "x")
            f.path(f"M{X - 2.5 * s} {Y + i * s}L{X + 2.5 * s} {Y + i * s}", "x" if i == 0 else "l")
        for i in range(-2, 3):
            for j in range(-2, 3):
                f.dot(X + i * s, Y + j * s, "a" if i == j == 0 else "b")

if reading("dev.grp.letters.one-relation.same-twelve"):
    with Fig("bunch", 190) as f:
        X, Y = 128, 95
        for t, name in ((8, "a"), (52, "ab"), (94, "b"), (138, "ba^2b^{-1}")):
            c, d = math.cos(math.radians(t)), math.sin(math.radians(t))
            f.path(f"M{X - 84 * c:.1f} {Y + 84 * d:.1f}L{X + 84 * c:.1f} {Y - 84 * d:.1f}")
            for k in (-3, -2, -1, 1, 2, 3):
                f.dot(X + 24 * k * c, Y - 24 * k * d, "b")
        f.dot(X, Y)
        f.text(X + 100, Y - 10, "_a_"); f.text(X + 66, Y - 68, "_ab_"); f.text(X + 14, Y - 80, "_b_"); f.text(X - 78, Y - 58, "_bab_⁻¹"); f.text(X + 18, Y + 46, "_e_")
    with Fig("feet", 128) as f:
        for y, k, n in ((40, "x", "u"), (88, "l", "v")):
            f.path(f"M14 {y}L242 {y}", "l")
            for i in range(5):
                side = -1 if i % 2 else 1
                f.raw(f'<ellipse class="{"a" if k == "x" else "b"}" cx="{34 + 44 * i}" cy="{y + side * 11}" rx="11" ry="4.6"/>')
            f.text(248, y + 5, f"_{n}_")

if reading("dev.grp.free.conjugacy-in-free-groups.round-a-ring"):
    with Fig("ring", 190) as f:
        X, Y, R = 128, 98, 58
        f.raw(f'<circle class="l" cx="{X}" cy="{Y}" r="{R}"/>')
        for i, c in enumerate("aabb"):
            t = math.pi / 2 * i
            x, y = X + R * math.sin(t), Y - R * math.cos(t)
            f.dot(x, y, "a" if c == "a" else "b", 7)
            f.text(X + (R + 20) * math.sin(t), Y - (R + 20) * math.cos(t) + 5, f"_{c}_")

if reading("dev.grp.free.ping-pong.four-jumps"):
    with Fig("cones", 220) as f:
        X, Y = 128, 110
        f.path(f"M{X} {Y}L{X - 104} {Y - 104}L{X - 104} {Y + 104}ZM{X} {Y}L{X + 104} {Y - 104}L{X + 104} {Y + 104}Z", "wash")
        seat = []
        for x, y in ((1, 0), (1, -2), (-3, -2), (-3, -8), (-19, -8)):
            r = math.hypot(x, y); d = (24 + 18 * math.log2(r)) / r
            seat.append((X + x * d, Y - y * d))
        for p, q in zip(seat, seat[1:]):
            f.arrow(*p, *q, 0, "x")
        for i, p in enumerate(seat):
            f.dot(*p, "a" if i in (0, 4) else "b")
        f.text(X + 88, Y - 40, "_A_"); f.text(X - 88, Y - 40, "_A_"); f.text(X, Y - 84, "_B_"); f.text(X + 4, Y + 100, "_B_")
        f.text(seat[0][0] + 26, seat[0][1] - 8, "(1, 0)", size=12)
        f.text(seat[4][0] + 6, seat[4][1] - 12, "(−19, −8)", size=12)
