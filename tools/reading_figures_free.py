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
