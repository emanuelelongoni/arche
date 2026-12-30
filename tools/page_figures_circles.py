"""Draw the figures of the full pages on circles, into library/drills/figures.

    python3 tools/page_figures_circles.py
"""
import cmath
import math

import drill_figures
from drill_figures import Fig

HERE = drill_figures.HERE
from reading_figures_triangle import DASH, MOSS, WARM, dots, frame, name, poly, ring, seg  # noqa: E402

drill_figures.HERE = HERE  # the import points it at the folder of a reading

with Fig("seven-rods", 190) as f:
    a, b = 3.4, 1.6  # the long and the short rods, so that the product is a^2 - b^2 = 9
    at = frame(16, 95, 41)
    s = (a * a - b * b)
    P = 1 + cmath.exp(1j * math.radians(38))  # on the circle through O with the centre 1
    Q = s / P.conjugate()
    M = (P + Q) / 2
    h = math.sqrt(a * a - abs(M) ** 2)
    assert abs(math.hypot(h, abs(Q - P) / 2) - b) < 1e-9
    n = P / abs(P) * 1j
    A, B = M + h * n, M - h * n
    ring(f, at, 1, 1, "h", DASH)
    seg(f, at, 4.5 - 2.25j, 4.5 + 2.25j, "h", DASH)
    assert abs(Q.real - 4.5) < 1e-9
    for p, q in ((0, A), (0, B)):
        seg(f, at, p, q)
    poly(f, at, [A, P, B, Q], "l", MOSS)
    seg(f, at, 1, P, "l", WARM)
    dots(f, at, [0, 1], "b", 4)
    dots(f, at, [A, B, P, Q])
    for z, t, dx, dy in ((0, "O", -4, 20), (A, "A", -4, -8), (B, "B", 0, 19), (P, "P", 14, 10), (Q, "Q", 14, 4)):
        name(f, at, z, t, dx, dy)

with Fig("kissing-four", 130) as f:
    rs = [1.5, 1.1, 0.8]
    x, y, z = rs
    P = [0, x + y, 0]
    c = ((x + z) ** 2 - (y + z) ** 2 + (x + y) ** 2) / (2 * (x + y))
    P[2] = complex(c, math.sqrt((x + z) ** 2 - c * c))
    ks = [1 / r for r in rs]
    root = 2 * math.sqrt(ks[0] * ks[1] + ks[1] * ks[2] + ks[2] * ks[0])
    # curvature times centre obeys the same equation; the sign of the root is found by a check
    ws = [k * p for k, p in zip(ks, P)]
    wroot = 2 * cmath.sqrt(ws[0] * ws[1] + ws[1] * ws[2] + ws[2] * ws[0])
    out = []
    for sg in (1, -1):
        k = sum(ks) + sg * root
        found = [(sum(ws) + t * wroot) / k for t in (1, -1)]
        u = min(found, key=lambda u: sum(abs(abs(u - p) - abs(1 / k + r)) for p, r in zip(P, rs)))
        assert sum(abs(abs(u - p) - abs(1 / k + r)) for p, r in zip(P, rs)) < 1e-9
        out.append((u, abs(1 / k)))
    s = 56 / out[1][1]
    for i, ox in enumerate((62, 194)):
        o = out[1][0]
        at = frame(ox - s * o.real, 65 + s * o.imag, s)
        for p, r in zip(P, rs):
            ring(f, at, p, r)
        ring(f, at, *out[i], "l", WARM)

with Fig("lamp-and-globe", 140) as f:
    at = frame(128, 74, 46)
    ring(f, at, 0, 1)
    seg(f, at, -2.7, 2.7, "h")
    for t, col in ((-60, MOSS), (-20, MOSS), (20, WARM), (45, WARM)):
        p = cmath.exp(1j * math.radians(t))
        z = p.real / (1 - p.imag)
        end = p if t < 0 else z
        seg(f, at, 1j, end, "l", col + DASH)
        dots(f, at, [p, z], "a" if t < 0 else "b", 3)
    dots(f, at, [1j], "a", 4)
    name(f, at, 1j, "N", 0, -8)
