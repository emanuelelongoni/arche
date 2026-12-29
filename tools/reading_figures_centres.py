"""Draw the figures of the readings on centres of rotations. Positions are computed.

    python3 tools/reading_figures_centres.py [name of a reading, or a part of it]
"""
import cmath
import itertools
import math

import drill_figures as df
from reading_figures_alternating import Fig, reading

n1, rad = df.n1, math.radians


def view(p, turned=25, tilt=.38):
    """From space to the sheet: turned about the upright axis, seen a little from above. The third number says how near a point is."""
    x, y, z = p
    a = rad(turned)
    u, v = x * math.cos(a) - y * math.sin(a), x * math.sin(a) + y * math.cos(a)
    return u, z * math.cos(tilt) + v * math.sin(tilt), -v * math.cos(tilt) + z * math.sin(tilt)


def flag(f, m, at, foot, k="l", size=1.0, over=1, fill="none"):
    """A flag as a pole and a cloth, moved by m, drawn by the map `at`."""
    P = [(0, 0), (0, over * size), (size * .75, over * size * .72), (0, over * size * .45)]
    q = [at(m(complex(foot[0] + x, foot[1] + y))) for x, y in P]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in q), k)


if reading("dev.grp.linear.pole-counting-equation.two-more"):
    with Fig("pins", 224) as f:
        cx, cy, r = 128, 112, 100
        f.raw(f'<circle class="h" cx="{cx}" cy="{cy}" r="{r}" fill="none"/>')
        at = lambda p: (cx + r * p[0], cy - r * p[1])
        c = 1 / math.sqrt(3)
        corners = [tuple(c * s for s in t) for t in itertools.product((1, -1), repeat=3)]
        for p, q in itertools.combinations(corners, 2):
            if sum(a != b for a, b in zip(p, q)) == 1:
                f.line(*at(view(p)), *at(view(q)), "h")
        pins = []
        for t in itertools.product((-1, 0, 1), repeat=3):
            n = sum(map(abs, t))
            if n:
                pins.append((view([s / math.sqrt(n) for s in t]), n))
        assert [sum(k == n for _, n in pins) for k in (1, 2, 3)] == [6, 12, 8]
        for p, n in sorted(pins, key=lambda x: x[0][2]):
            x, y = at(p)
            f.raw(f'<circle class="{"abc"[(0, 2, 1)[n - 1]]}" cx="{n1(x)}" cy="{n1(y)}" r="{(6, 4.2, 5)[n - 1]}"' + (' opacity=".28"' if p[2] < 0 else "") + "/>")

if reading("dev.grp.linear.su2-covers-so3.half-the-angle"):
    with Fig("twice", 216) as f:
        cx, cy = 128, 108
        f.raw(f'<circle class="l" cx="{cx}" cy="{cy}" r="46" fill="none"/>')
        # The outer line runs round twice, a little further out in the second round.
        path = []
        for t in range(0, 721, 6):
            R = 78 + 11 * math.cos(rad(t / 2))
            path.append((cx + R * math.sin(rad(t)), cy - R * math.cos(rad(t))))
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in path), "l")
        for t, name in ((0, "1"), (360, "−1")):
            R = 78 + 11 * math.cos(rad(t / 2))
            f.dot(cx, cy - R, "a")
            f.text(cx, cy - R + 17, name, size=13)
        for t, name, dx in ((180, "_u_", 0), (540, "−_u_", 0)):
            R = 78 + 11 * math.cos(rad(t / 2))
            f.dot(cx, cy + R, "b")
        f.text(cx - 20, cy + 95, "_u_", size=13)
        f.text(cx + 22, cy + 95, "−_u_", size=13)
        f.dot(cx, cy - 46, "a"); f.dot(cx, cy + 46, "b")
        f.text(cx, cy - 26, "0°", size=13); f.text(cx, cy + 36, "180°", size=13)

if reading("dev.grp.reflections.crystal.five-arrows"):
    with Fig("five", 184) as f:
        cx, cy, r = 128, 100, 76
        tip = [(cx + r * math.sin(rad(72 * k)), cy - r * math.cos(rad(72 * k))) for k in range(5)]
        s = (tip[1][0] + tip[4][0] - cx, tip[1][1] + tip[4][1] - cy)
        assert abs(math.hypot(s[0] - cx, s[1] - cy) - r * 2 * math.cos(rad(72))) < 1e-9
        for p in tip:
            f.arrow(cx, cy, *p, 0, cut=(3, 0))
        for p in (tip[1], tip[4]):
            f.path(f"M{n1(p[0])} {n1(p[1])}L{n1(s[0])} {n1(s[1])}", "h")
        f.dot(*s, "b", r=5.5); f.dot(cx, cy, "a")

if reading("dev.grp.centres.two-centres.paper-on-the-table"):
    with Fig("flags", 168) as f:
        p, q, w = 0, 1, cmath.exp(1j * rad(120))
        turn = lambda c, u: (lambda z: u * (z - c) + c)
        moves = [turn(q, 1 / w), turn(p, 1 / w), turn(q, w), turn(p, w)]
        ms = [lambda z: z]
        for t in moves:
            ms.append(lambda z, t=t, m=ms[-1]: t(m(z)))
        assert abs(abs(ms[4](0)) - 3) < 1e-9
        foot = (.35, .3)
        flagpts = [m(complex(foot[0] + a, foot[1] + b)) for m in ms for a, b in ((0, 0), (0, .62), (.47, .45))] + [0, 1]
        x0, x1 = min(z.real for z in flagpts), max(z.real for z in flagpts)
        y0, y1 = min(z.imag for z in flagpts), max(z.imag for z in flagpts)
        s = min(216 / (x1 - x0), 132 / (y1 - y0))
        at = lambda z: (128 + s * (z.real - (x0 + x1) / 2), 84 - s * (z.imag - (y0 + y1) / 2))
        for i, m in enumerate(ms):
            flag(f, m, at, foot, "l" if i in (0, 4) else "h", size=.62)
            c = at(m(complex(foot[0] + .2, foot[1] - .24)))
            f.text(c[0], c[1] + 4, str(i), size=12)
        for z, n in ((p, "_p_"), (q, "_q_")):
            x, y = at(complex(z)); f.dot(x, y, "a"); f.text(x, y + 18, n)

if reading("dev.grp.centres.count.three-kinds"):
    with Fig("cell", 200) as f:
        S, ox, oy = 76, 52, 176
        for i in range(3):
            f.line(ox + i * S, oy + 14, ox + i * S, oy - 2 * S - 14, "h"); f.line(ox - 14, oy - i * S, ox + 2 * S + 14, oy - i * S, "h")
        for i in range(5):
            for j in range(5):
                x, y = ox + i * S / 2, oy - j * S / 2
                if i % 2 == j % 2: f.dot(x, y, "a" if i % 2 == 0 else "b", r=6)
                else: f.dot(x, y, "c", r=3.6)
    with Fig("slant", 176) as f:
        S, ox, oy = 44, 40, 154
        P = lambda x, y: (ox + S * x, oy - S * y)
        # (1 − A) for the quarter turn A carries (1, 0) to (1, −1) and (0, 1) to (1, 1).
        a, b, o = (1, -1), (1, 1), (1, 2)
        cell = [P(*o), P(o[0] + a[0], o[1] + a[1]), P(o[0] + a[0] + b[0], o[1] + a[1] + b[1]), P(o[0] + b[0], o[1] + b[1])]
        f.raw(f'<path class="wash" d="M' + "L".join(f"{n1(x)} {n1(y)}" for x, y in cell) + 'Z"/>')
        for i in range(4): f.line(*cell[i], *cell[(i + 1) % 4], "l")
        q = [P(3, 0), P(4, 0), P(4, 1), P(3, 1)]
        for i in range(4): f.line(*q[i], *q[(i + 1) % 4], "h")
        for x in range(5):
            for y in range(4):
                f.dot(*P(x, y), "a" if (x + y - sum(o)) % 2 == 0 else "b")

if reading("dev.grp.crystal.seventeen.footprints"):
    with Fig("field", 172) as f:
        for row in range(3):
            y = 30 + 56 * row
            for i in range(6):
                x, up = 24 + 42 * i, 1 if i % 2 else -1
                # A sole and a heel. The sole bends towards the middle line.
                f.raw(f'<g transform="translate({n1(x)} {n1(y + up * 9)}) scale(1 {up})"><ellipse class="a" cx="5" cy="0" rx="8" ry="4.4" transform="rotate(8)"/><circle class="a" cx="-8" cy="-1" r="3.6"/></g>')
    with Fig("three", 132) as f:
        for g, (ox, name) in enumerate(((10, "pm"), (94, "pg"), (178, "cm"))):
            U, w, h = 34, 68, 102
            f.raw(f'<clipPath id="fp{g}"><rect x="{ox}" y="6" width="{w}" height="{h}"/></clipPath><g clip-path="url(#fp{g})">')
            at = lambda z: (ox + U * z.real, 6 + h - U * z.imag)
            for i in range(-2, 7):
                for j in range(-2, 9):
                    x, y = i / 2, j / 2
                    whole = i % 2 == 0 and j % 2 == 0
                    half = i % 2 == 1 and j % 2 == 1
                    foot, k = (.14, .1), .3
                    if whole or (name == "cm" and half):
                        flag(f, lambda z: z, at, (x + foot[0], y + foot[1]), "l", k)
                    # The elements that turn over are (x + s, c − y).
                    if (name == "pm" and whole) or (name == "pg" and i % 2 == 1 and j % 2 == 0) or (name == "cm" and (whole or half)):
                        flag(f, lambda z: z, at, (x + foot[0], y - foot[1]), "l", k, over=-1)
            if name != "pg":
                for j in range(0, 7):
                    f.path(f"M{ox} {n1(6 + h - U * j / 2)}H{ox + w}", "h")
            f.raw("</g>")
            f.text(ox + w / 2, 126, name, size=13)
