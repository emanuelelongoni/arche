"""Draw the figures of readings on groups that were raised in January 2027. Positions are computed from the mathematics.

    python3 tools/reading_figures_raise_groups_3.py [name of a reading, or a part of it]
"""
import itertools as it
import math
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


def place(k, n, cx, cy, r):
    """Place k of n on a circle, clockwise, beginning at the top."""
    a = 2 * math.pi * k / n
    return cx + r * math.sin(a), cy - r * math.cos(a)


def compose(q, p):
    """First p, then q, as tuples of the values at 0, 1, ..."""
    return tuple(q[x] for x in p)


if reading("dev.grp.cosets.lagrange.equal-cosets"):
    square, rectangle = [0, 3, 6, 9], [0, 1, 6, 7]

    with Fig("two-pieces", 150) as f:
        for s, cx, name in ((square, 64, "square"), (rectangle, 192, "rectangle")):
            pts = [place(k, 12, cx, 62, 44) for k in s]
            f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts) + "Z", "wash")
            for k in range(12):
                f.dot(*place(k, 12, cx, 62, 44), "a" if k in s else "c", 4.6 if k in s else 3)
                if k in s:
                    x, y = place(k, 12, cx, 62, 57)
                    f.text(x, y + 4.5, str(k), size=13)
            f.text(cx, 142, name, size=14)

    # A piece S and its copy gS, paired off: to multiply by g can be undone.
    with Fig("carried", 172) as f:
        for cx, tone, name in ((58, "a", "_S_"), (198, "b", "_gS_")):
            f.raw(f'<ellipse class="wash" cx="{cx}" cy="78" rx="32" ry="70"/>')
            for y in (34, 63, 92, 121):
                f.dot(cx, y, tone, 4.6)
            f.text(cx, 166, name)
        for y in (34, 63, 92, 121):
            f.path(f"M68 {y}C110 {y - 13} 146 {y - 13} 188 {y}", "l")
        f.arrow(108, 14, 150, 14, 0); f.text(128, 9, "_g_ ·", size=13)
        f.arrow(150, 146, 108, 146, 0); f.text(128, 164, "_g_⁻¹ ·", size=13)

    # A copy gH that meets an old copy aH at x: one step of H leads from x back to g, inside aH.
    with Fig("back", 158) as f:
        f.raw('<ellipse class="wash" cx="98" cy="76" rx="84" ry="54"/>')
        f.raw('<ellipse class="h" cx="172" cy="88" rx="74" ry="50" fill="none" stroke-dasharray="4 4"/>')
        f.dot(48, 60, "a"); f.text(48, 50, "_a_")
        f.dot(146, 56, "b"); f.text(155, 50, "_x_", at="start")
        f.dot(136, 106, "b"); f.text(128, 121, "_g_", at="end")
        f.arrow(48, 60, 146, 56, -10); f.text(98, 44, "_h′_")
        f.arrow(146, 56, 136, 106, -12); f.text(133, 84, "_h_⁻¹", at="end")
        f.text(42, 146, "_aH_"); f.text(222, 150, "_gH_")

    # The rectangle, laid at 0 and 3 (nothing more fits), and at 0, 2, 4 (the ring is full).
    with Fig("ends", 150) as f:
        for at, cx in (((0, 3), 64), ((0, 2, 4), 192)):
            cover = {(a + s) % 12: i for i, a in enumerate(at) for s in rectangle}
            assert len(cover) == 4 * len(at)
            free = [x for x in range(12) if x not in cover]
            assert all(any((g + s) % 12 in cover for s in rectangle) for g in free)
            for k in range(12):
                x, y = place(k, 12, cx, 62, 44)
                if k in cover:
                    f.dot(x, y, "abc"[cover[k]], 5.4)
                else:
                    f.dot(x, y, "x", 5.4)
                x, y = place(k, 12, cx, 62, 27)
                f.text(x, y + 4, str(k), size=11)
            f.text(cx, 142, f"{len(at)} copies", size=14)

    # A_4 in six pairs {x, gx} with g = (1 2)(3 4), one of each pair taken.
    a4 = [p for p in it.permutations(range(4)) if sum(p[i] > p[j] for i, j in it.combinations(range(4), 2)) % 2 == 0]
    g = (1, 0, 3, 2)
    pairs, seen = [], set()
    for x in a4:
        if x not in seen:
            pairs.append((x, compose(g, x))); seen |= set(pairs[-1])
    assert len(pairs) == 6 and compose(g, g) == (0, 1, 2, 3)
    up = [0, 1, 0, 0, 1, 0]
    s = [p[u] for p, u in zip(pairs, up)]
    assert set(s) | {compose(g, x) for x in s} == set(a4)
    with Fig("six-pairs", 122) as f:
        for i, u in enumerate(up):
            x = 38 + 36 * i
            f.box(x - 14, 14, 28, 76, "wash", 14)
            f.dot(x, 30, "a" if u == 0 else "b"); f.dot(x, 74, "a" if u == 1 else "b")
            f.arrow(x, 30, x, 74, 7); f.arrow(x, 74, x, 30, 7)
        f.text(128, 113, "six dark: _S_, six pale: _gS_", size=13)
