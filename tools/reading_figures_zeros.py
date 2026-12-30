"""Draw the figures of the readings on integral elements and on zeros of polynomials. What the figures state is computed.

    python3 tools/reading_figures_zeros.py
"""
import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def folder(name):
    df.HERE = READINGS / f"dev.ring.{name}" / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def way(ps):
    return "M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in ps)


def span(a, b, n=80):
    return [a + (b - a) * i / n for i in range(n + 1)]


OPEN = ' style="fill:var(--air);stroke:var(--redpen);stroke-width:2"'
RAY = ' style="stroke:var(--redpen);stroke-width:1.4;fill:none"'


def hyperbola(f, P, lo, hi):
    for s in (1, -1):
        f.path(way([P(s * x, s / x) for x in (lo * (hi / lo) ** (i / 80) for i in range(81))]), "l")


# ---------------------------------------------------------------- a curve and its shadow
folder("over.projection.missing-point")
P = lambda x, y: (128 + 34 * x, 96 - 26 * y)
with Fig("hyper", 200) as f:
    f.line(*P(-3.5, 0), *P(3.5, 0), "h")
    hyperbola(f, P, .3, 3.3)
    for x in (.5, 1, 2, -.5, -1, -2):
        f.path(way([P(x, 1 / x), P(x, 0)]), "h", RAY)
        f.dot(*P(x, 1 / x), "a", 3.4)
        f.dot(*P(x, 0), "x", 3)
    f.raw(f'<circle cx="{P(0, 0)[0]}" cy="{P(0, 0)[1]}" r="4.6"{OPEN}/>')
with Fig("asymptotes", 190) as f:
    P2 = lambda x, y: (128 + 30 * x, 92 - 26 * y)
    f.line(*P2(-3.9, 0), *P2(3.9, 0), "h")
    f.line(*P2(0, -3.3), *P2(0, 3.3), "h")
    hyperbola(f, P2, .3, 3.6)
    f.arrow(*P2(.55, 2.3), *P2(.55 - .2, 3.4), 0, "l", cut=(0, 0))
    f.arrow(*P2(2.4, .75), *P2(3.8, .55), 0, "l", cut=(0, 0))
with Fig("patched", 200) as f:
    f.line(*P(-3.5, 0), *P(3.5, 0), "h")
    hyperbola(f, P, .3, 3.3)
    f.dot(*P(0, 0), "a", 5.4)

# ---------------------------------------------------------------- a tip and a double point
folder("over.closed.slope-at-the-tip")
with Fig("cusp", 200) as f:
    P = lambda x, y: (40 + 62 * x, 100 - 32 * y)
    f.line(*P(-.4, 0), *P(3.2, 0), "h")
    curve = [P(s * s, s ** 3) for s in span(-1.42, 1.42)]
    s = 1.25
    f.path(way([P(0, 0), P(s * s * 1.5, s ** 3 * 1.5)]), "h", RAY)
    f.path(way(curve), "l")
    f.dot(*P(s * s, s ** 3), "a", 4.4)
    f.dot(*P(0, 0), "x", 4)
with Fig("node", 200) as f:
    P = lambda x, y: (104 + 62 * x, 100 - 40 * y)
    f.line(*P(-1.4, 0), *P(2, 0), "h")
    for m in (1, -1):
        f.path(way([P(-1.1, -1.1 * m), P(1.4, 1.4 * m)]), "h", RAY)
    f.path(way([P(t * t - 1, t ** 3 - t) for t in span(-1.62, 1.62, 120)]), "l")
    f.dot(*P(0, 0), "a", 4.4)

# ---------------------------------------------------------------- a cone and a family of orbits
folder("over.orbits.same-numbers")
with Fig("cone", 210) as f:
    # u + w is the axis, u - w and 2v the plane of the circles: uw = v² means (u+w)² = (u-w)² + (2v)².
    cx, cy, h, r = 128, 104, 74, 74
    for s, name in ((-1, "real pairs"), (1, "pairs (_ix_, _iy_)")):
        f.path(f"M{cx} {cy}L{cx - r} {cy + s * h}M{cx} {cy}L{cx + r} {cy + s * h}", "l")
        f.raw(f'<ellipse class="l" cx="{cx}" cy="{cy + s * h}" rx="{r}" ry="15" style="fill:var(--moss-soft);fill-opacity:.7"/>')
        f.text(cx, cy + s * h + 5, name, size=13)
    f.dot(cx, cy, "a", 4.4)
with Fig("torus", 210) as f:
    P = lambda x, y: (128 + 28 * x, 104 - 28 * y)
    for c in (.35, 1.2, 2.6):
        for sx, sy in ((1, 1), (-1, -1), (1, -1), (-1, 1)):
            lo, hi = c / 3.4, 3.4
            f.path(way([P(sx * x, sy * c / x) for x in (lo * (hi / lo) ** (i / 60) for i in range(61))]), "h")
    f.line(*P(-3.5, 0), *P(3.5, 0), "l")
    f.line(*P(0, -3.5), *P(0, 3.5), "l")
    f.raw(f'<circle cx="{P(0, 0)[0]}" cy="{P(0, 0)[1]}" r="5"{OPEN}/>')

# ---------------------------------------------------------------- four points, each joined to each
folder("zeros.reason.eight-and-nine")
with Fig("kfour", 190) as f:
    q = {"a": (128, 24), "b": (34, 164), "c": (222, 164), "d": (128, 112)}
    for i, a in enumerate("abcd"):
        for b in "abcd"[i + 1:]:
            f.line(*q[a], *q[b], "l")
    for n, (x, y) in q.items():
        f.raw(f'<circle cx="{x}" cy="{y}" r="12" style="fill:var(--air);stroke:var(--canopy);stroke-width:2"/>')
        f.text(x, y + 5, f"_{n}_", size=15)

# ---------------------------------------------------------------- parallel curves
folder("zeros.turn.free-coordinates")
with Fig("bent", 210) as f:
    P = lambda x, y: (112 + 24 * x, 104 - 28 * y)
    for u in (-4, -2, 0, 2):
        ys = [y for y in span(-3.4, 3.4, 160) if -4.5 <= u + y * y <= 5.8]
        for part in (([y for y in ys if y <= 0]), ([y for y in ys if y >= 0])):
            f.path(way([P(u + y * y, y) for y in part]), "h", RAY)
    hyperbola(f, P, .3, 4.4)

# ---------------------------------------------------------------- a line that touches
folder("zeros.remember.forgotten-powers")
with Fig("touch", 170) as f:
    P = lambda x, y: (128 + 44 * x, 140 - 30 * y)
    f.path(way([P(x, x * x) for x in span(-2, 2)]), "l")
    f.line(*P(-2.6, 0), *P(2.6, 0), "h")
    f.path(way([P(-2.6, 1), P(2.6, 1)]), "h", RAY)
    for x in (-1, 1):
        f.dot(*P(x, 1), "x", 4)
    f.dot(*P(0, 0), "a", 5)
