"""Draw the figures of the full pages on curves, into library/drills/figures.

    python3 tools/page_figures_curves.py
"""
import cmath
import math

import drill_figures
from drill_figures import Fig

HERE = drill_figures.HERE
from reading_figures_triangle import DASH, MOSS, WARM, dots, frame, name, poly, ring, seg  # noqa: E402

drill_figures.HERE = HERE  # the import points it at the folder of a reading
TAU = 2 * math.pi

with Fig("ear-of-a-polygon", 170) as f:
    ps = [0, 3, 4.4 + 1.2j, 2.8 + 1.5j, 3.6 + 3.4j, 1.4 + 2.6j, -0.6 + 3.2j, 0.4 + 1.4j]
    at = frame(48, 146, 38)
    poly(f, at, ps, "wash")
    poly(f, at, ps, "l", MOSS)
    seg(f, at, ps[3], ps[1], "l", WARM)
    seg(f, at, ps[3], ps[7], "h", DASH)
    seg(f, at, ps[3], ps[0], "h", DASH)
    seg(f, at, ps[3], ps[5], "h", DASH)
    seg(f, at, ps[5], ps[7], "h", DASH)
    dots(f, at, ps, "a", 3)

# An egg from its radii, and the smallest circle around it.
with Fig("smallest-circle", 210) as f:
    rho = lambda t: 2 + 0.75 * math.cos(2 * t) + 0.35 * math.sin(3 * t)
    n, z, zs = 1440, 0, []
    for k in range(n):
        zs.append(z)
        z += TAU / n * rho(TAU * (k + 0.5) / n) * cmath.exp(1j * TAU * (k + 0.5) / n)
    assert abs(z) < 1e-9
    c = sum(zs) / n
    step = 0.1
    while step > 1e-9:  # walk to the centre of the smallest circle
        far = max(abs(z - c) for z in zs)
        for d in (1, -1, 1j, -1j, 1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j):
            if max(abs(z - c - step * d) for z in zs) < far - 1e-13:
                c += step * d
                break
        else:
            step /= 2
    R = max(abs(z - c) for z in zs)
    touch = [z for z in zs if abs(z - c) > R - 2e-5]
    at = frame(128 - 96 / R * c.real, 105 + 96 / R * c.imag, 96 / R)
    ring(f, at, c, R, "l", WARM)
    poly(f, at, zs, "wash")
    poly(f, at, zs, "l", MOSS)
    groups = []
    for z in touch:
        if all(abs(z - g) > 0.3 for g in groups):
            groups.append(z)
    assert 2 <= len(groups) <= 3, groups
    dots(f, at, groups, "a", 4)
    dots(f, at, [c], "c", 2.6)

# The directions of a closed way in space, as a way on the sphere, seen from the side.
with Fig("directions-on-a-sphere", 190) as f:
    at = frame(128, 95, 84)
    T = lambda t: (math.cos(t), math.sin(t) * math.cos(0.75 * math.cos(2 * t)), math.sin(t) * math.sin(0.75 * math.cos(2 * t)))
    k = 0.42
    see = lambda p: (complex(p[0], p[2] * math.cos(k) + p[1] * math.sin(k)), p[1] * math.cos(k) - p[2] * math.sin(k))
    ring(f, at, 0, 1)
    pts = [see(T(TAU * i / 240)) for i in range(241)]
    eq = [see((math.cos(TAU * i / 240), math.sin(TAU * i / 240), 0)) for i in range(241)]
    for way, k1, m1, k2, m2 in ((eq, "h", "", "h", DASH), (pts, "l", MOSS, "h", DASH)):
        run = [way[0][0]]
        for (p, a), (q, b) in zip(way, way[1:]):
            run.append(q)
            if (a < 0) != (b < 0) or q is way[-1][0]:
                poly(f, at, run, *((k1, m1) if a < 0 else (k2, m2)), False)
                run = [q]
