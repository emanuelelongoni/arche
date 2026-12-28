"""Draw the figures of the reading on spaces of dimension four that no procedure recognises.

    python3 tools/reading_figures_surgery.py
"""
import math

import drill_figures as df

ROOT = df.HERE.parents[2]
df.HERE = ROOT / "library/developments/dev.top.surgery.no-procedure.the-suspects/figures"
df.HERE.mkdir(parents=True, exist_ok=True)
Fig, n1 = df.Fig, df.n1
WIDE = ' style="stroke-width:3.5"'
DASH = ' style="stroke-dasharray:3 5"'


def curve(points, close=False):
    return "M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in points) + ("Z" if close else "")


# Two strands over the sheet, seen from the side. One of them takes a bridge.
with Fig("bridge", 140) as f:
    place = lambda x, y, z: (28 + 150 * x + 50 * y, 118 - 62 * y - 60 * z)
    f.path(curve([place(0, 0, 0), place(1, 0, 0), place(1, 1, 0), place(0, 1, 0)], True), "wash")
    f.path(curve([place(.5, .06, 0), place(.5, .94, 0)]), "h", WIDE)
    f.path(curve([place(.28, .5, 0), place(.72, .5, 0)]), "h", DASH)
    height = lambda t: 0 if abs(t - .5) > .25 else (1 + math.cos(4 * math.pi * (t - .5))) / 2
    f.path(curve([place(t / 60, .5, .72 * height(t / 60)) for t in range(3, 58)]), "l", WIDE)

# A cut through the sheet with two holes. The size of the sphere over a point is the height of the lens there.
with Fig("spun", 122) as f:
    y = 52
    for left, right in ((14, 76), (100, 156), (180, 242)):
        middle, half = (left + right) / 2, (right - left) / 2
        size = lambda x: 28 * math.sqrt(max(0, 1 - ((x - middle) / half) ** 4))
        xs = [left + (right - left) * i / 40 for i in range(41)]
        f.path(curve([(x, y - size(x)) for x in xs] + [(x, y + size(x)) for x in reversed(xs)], True), "wash")
        for s in (-.8, -.4, 0, .4, .8):
            x = middle + half * s
            f.raw(f'<ellipse class="h" cx="{n1(x)}" cy="{y}" rx="{n1(size(x) / 5)}" ry="{n1(size(x))}"/>')
        f.line(left, y, right, y, "l")
        f.dot(left, y, "b", 3.6)
        f.dot(right, y, "b", 3.6)
    for x in (88, 168):
        f.text(x, 108, "hole", size=13)

# A ring, a curve on it with the band around it, and the ball that is left when two discs take the place of the band.
with Fig("flat", 132) as f:
    y, big, small = 58, 46, 19
    cut = .42  # half the angle of the band

    def arc(cx, r, start, end):
        return [(cx + r * math.cos(start + (end - start) * i / 40), y + r * math.sin(start + (end - start) * i / 40)) for i in range(41)]

    for cx, open_ in ((60, False), (194, True)):
        if open_:
            body = arc(cx, big, cut, 2 * math.pi - cut) + arc(cx, small, 2 * math.pi - cut, cut)
            f.path(curve(body, True), "wash")
            f.path(curve(body, True), "l")
            for a in (cut, -cut):
                mx, my = cx + (big + small) / 2 * math.cos(a), y + (big + small) / 2 * math.sin(a)
                f.dot(mx, my, "b")
        else:
            f.path(curve(arc(cx, big, 0, 2 * math.pi)) + "Z" + curve(arc(cx, small, 2 * math.pi, 0)) + "Z", "wash", ' fill-rule="evenodd"')
            f.path(curve(arc(cx, big, 0, 2 * math.pi)), "l")
            f.path(curve(arc(cx, small, 0, 2 * math.pi)), "l")
            for a in (cut, -cut):
                f.path(curve([(cx + r * math.cos(a), y + r * math.sin(a)) for r in (small, big)]), "h", DASH)
            f.raw(f'<ellipse class="l" cx="{n1(cx + (big + small) / 2)}" cy="{y}" rx="{n1((big - small) / 2)}" ry="5" style="fill:none;stroke-width:3"/>')
            f.text(cx + (big + small) / 2, y - 9, "_c_")
    f.arrow(110, y, 144, y, cut=(2, 2))
    f.text(60, 126, "a curve", size=13)
    f.text(194, 126, "two points", size=13)
