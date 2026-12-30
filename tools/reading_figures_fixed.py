"""Draw the figures of the readings on points that stay put. Positions that state something are computed.

    python3 tools/reading_figures_fixed.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1


def reading(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def ring(f, x, y, r, k="h"):
    f.raw(f'<circle class="{k}" cx="{n1(x)}" cy="{n1(y)}" r="{n1(r)}"/>')


def curve(f, g, X, Y, a, b, k="l", n=80):
    poly(f, [(X(a + (b - a) * i / n), Y(g(a + (b - a) * i / n))) for i in range(n + 1)], k)


def poly(f, pts, k="l"):
    """A line through points. `m` is the line that the reader is to follow."""
    strong = k == "m"
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), "l" if strong else k, ' style="stroke-width:2.1;stroke:var(--canopy)"' if strong else "")


def main():
    reading("dev.top.fixed.multiplier.cosine-key")
    with Fig("cobwebs", 150) as f:
        for left, a, x, steps, size, mid in ((14, 1, .3, 7, 88, .7), (142, 2, .93, 6, 88, 1.03)):
            p = .7390851 if a == 1 else 1.0298665
            r = .5 if a == 1 else .42
            X = lambda t: left + 50 + 50 * (t - p) / r
            Y = lambda t: 75 - 50 * (t - p) / r
            g = lambda t: a * math.cos(t)
            curve(f, lambda t: t, X, Y, p - r, p + r, "h")
            lo, hi = p - r, p + r
            pts = [(p - r + 2 * r * i / 80) for i in range(81)]
            poly(f, [(X(t), Y(g(t))) for t in pts if abs(g(t) - p) <= r * 1.2], "l")
            way = [(X(x), Y(x))]
            for _ in range(steps):
                y = g(x)
                if abs(y - p) > r * 1.25:
                    break
                way += [(X(x), Y(y)), (X(y), Y(y))]
                x = y
            poly(f, way, "m")
            f.dot(X(p), Y(p), "b", 3.6)

    reading("dev.top.fixed.line-attracts.two-runners")
    with Fig("house", 124) as f:
        y = 74
        f.line(14, y, 242, y, "h")
        u, z, e = 62, 128, 206
        for x in (u, z, e):
            f.line(x, y - 5, x, y + 5)
        f.text(u, y + 40, "−_u_"), f.text(z, y + 40, "0"), f.text(e, y + 40, "_e_")
        f.arrow(188, y, 78, y, 56), f.arrow(78, y, 160, y, 26)
        f.dot(188, y, "a"), f.dot(78, y, "b"), f.dot(160, y, "a")
        f.text(133, 36, "_f_", size=15), f.text(98, 104, "_f_", size=15)

    with Fig("plane", 210) as f:
        C, R = (118, 105), 70
        P = lambda r, t: (C[0] + R * r * math.cos(t), C[1] - R * r * math.sin(t))
        ring(f, *C, R)
        for r, t in ((1, .12), (.25, .9), (1.38, 1.2)):
            pts = []
            r0, t0 = r, t
            for i in range(6000):
                pts.append(P(r, t))
                r += .01 * r * (1 - r)
                t += .01 * (1 - math.cos(t))
                if t > 2 * math.pi - .06:
                    break
            poly(f, pts[::12] + [pts[-1]], "m" if r0 == 1 else "l")
            f.dot(*P(r0, t0), "a", 3.6)
        f.dot(*P(1, 0), "b", 5)
        f.text(P(1, 0)[0] + 12, C[1] + 5, "(1, 0)", at="start", size=15)

    reading("dev.top.fixed.eigenvalues.beyond-a-million")
    with Fig("cone", 190) as f:
        C = (128, 95)
        for s in (1, -1):
            f.path(f"M{C[0]} {C[1]}L{C[0] + s * 88} {C[1] - 88}L{C[0] + s * 88} {C[1] + 88}Z", "wash")
        f.line(24, C[1], 232, C[1], "h"), f.line(C[0], 4, C[0], 186, "h")
        f.text(240, C[1] + 5, "_V_"), f.text(C[0] + 14, 16, "_W_")
        # The linear step multiplies v by 1.7 and w by 1.1.
        x, y = 24, 20
        for _ in range(2):
            u, v = 1.7 * x, 1.1 * y
            f.arrow(C[0] + x, C[1] - y, C[0] + u, C[1] - v, 0, "l", (6, 6))
            f.dot(C[0] + x, C[1] - y, "a", 3.6)
            x, y = u, v
        f.dot(C[0] + x, C[1] - y, "b", 3.6)

    reading("dev.top.fixed.equilibrium.standing-pendulum")
    with Fig("portraits", 220) as f:
        X = lambda t: 128 + 38 * t
        Y = lambda d: 140 - 38 * d
        f.line(10, Y(0), 246, Y(0), "h"), f.line(X(0), 8, X(0), 212, "h")
        curve(f, lambda t: t * t / 4, X, Y, -3.05, 3.05, "l")
        f.text(240, Y(0) + 18, "_T_"), f.text(X(0) + 13, 16, "_Δ_")

        def portrait(cx, cy, T, D, starts, r=17, k="l"):
            for a in starts:
                x, y = r * math.cos(a), r * math.sin(a)
                pts = [(x, y)]
                sign = -1 if T > 0 else 1
                for _ in range(900):
                    vx, vy = y, -D * x + T * y
                    x, y = x + sign * .01 * vx, y + sign * .01 * vy
                    if math.hypot(x, y) > r * 1.25 or math.hypot(x, y) < 1.2:
                        break
                    pts.append((x, y))
                poly(f, [(cx + p, cy - q) for p, q in pts[::6]], k)
            f.dot(cx, cy, "b", 2.6)

        portrait(X(-1.1), Y(2.3), -.45, 1, (0, math.pi))
        portrait(X(1.1), Y(2.3), .45, 1, (0, math.pi))
        portrait(X(0), Y(1.55), 0, 1, (0,), 10)
        portrait(X(0), Y(1.55), 0, 1, (0,), 17)
        portrait(X(-2.55), Y(.62), -2.6, 1, [math.pi * i / 3 + .3 for i in range(6)])
        portrait(X(2.55), Y(.62), 2.6, 1, [math.pi * i / 3 - .3 for i in range(6)])
        cx, cy = X(0), Y(-1.05)
        f.line(cx - 20, cy - 20, cx + 20, cy + 20), f.line(cx - 20, cy + 20, cx + 20, cy - 20)
        for s, t in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            pts = [(math.sinh(v / 10), math.cosh(v / 10)) for v in range(-13, 14)]
            poly(f, [(cx + 10 * (s * q if s else p), cy + 10 * (t * q if t else p)) for p, q in pts], "l")
        f.dot(cx, cy, "b", 2.6)

    reading("dev.top.fixed.watching.water-in-a-bowl")
    with Fig("bowl", 158) as f:
        X = lambda x: 128 + 88 * x
        h = lambda x: x * x * (1.05 + .28 * x)
        Y = lambda v: 132 - 92 * v
        m = min(h(-1), h(1))
        w = m * .82
        lo = min(x / 1000 for x in range(-1000, 1) if h(x / 1000) <= w)
        hi = max(x / 1000 for x in range(0, 1001) if h(x / 1000) <= w)
        pts = [lo + (hi - lo) * i / 60 for i in range(61)]
        f.path("M" + "L".join(f"{n1(X(x))} {n1(Y(h(x)))}" for x in pts) + "Z", "wash")
        curve(f, h, X, Y, -1, 1, "l")
        f.line(X(-1.25), Y(m), X(1.25), Y(m), "h")
        f.dot(X(-1), Y(h(-1)), "c"), f.dot(X(1), Y(h(1)), "c"), f.dot(X(0), Y(0), "b")
        f.text(X(0), 152, "_p_"), f.text(X(1.3), Y(m) + 5, "_m_", at="start")

    reading("dev.top.fixed.one-step-decides.half-and-sine")
    with Fig("stairs", 212) as f:
        Y = lambda v: 196 - 180 * v
        a = [1.0]
        while len(a) < 60:
            a.append(math.sin(a[-1]))
        f.line(70, Y(0), 70, Y(1), "h"), f.line(186, Y(0), 186, Y(1), "h")
        for n in range(6):
            f.line(60, Y(a[n]), 80, Y(a[n])), f.line(176, Y(2 ** -n), 196, Y(2 ** -n))
            f.line(80, Y(a[n]), 176, Y(2 ** -n), "h")
        f.text(48, (Y(a[0]) + Y(a[1])) / 2 + 5, "1", size=14), f.text(208, (Y(1) + Y(.5)) / 2 + 5, "1", size=14)
        f.text(48, (Y(a[1]) + Y(a[2])) / 2 + 5, "2", size=14), f.text(208, (Y(.5) + Y(.25)) / 2 + 5, "2", size=14)
        f.text(48, (Y(a[2]) + Y(a[3])) / 2 + 5, "3", size=14), f.text(208, (Y(.25) + Y(.125)) / 2 + 5, "3", size=14)
        f.text(30, Y(1) + 5, "1", size=14), f.text(226, Y(1) + 5, "1", size=14)
        f.text(30, Y(0) + 5, "0", size=14), f.text(226, Y(0) + 5, "0", size=14)

    reading("dev.top.hyperbolic-dynamics.stable.who-comes-in")
    with Fig("perron", 140) as f:
        xs = [40 + 48 * i for i in range(4)]
        for i, x in enumerate(xs):
            f.dot(x, 40, "b"), f.dot(x, 98, "a")
            f.text(x, 124, f"_x_{'₀₁₂₃'[i]}", size=15)
            if i < 3:
                f.arrow(xs[i + 1], 40, x, 40)
                f.arrow(x, 98, xs[i + 1], 98)
        f.arrow(xs[3] + 44, 40, xs[3], 40, 0, "l", (0, 8)), f.arrow(xs[3], 98, xs[3] + 44, 98, 0, "l", (8, 0))
        f.text(14, 103, "_ξ_"), f.text(246, 45, "…"), f.text(246, 103, "…")
        f.text(xs[1] + 24, 20, "what grows", size=14), f.text(xs[1] + 24, 78, "what shrinks", size=14)

    with Fig("incoming", 210) as f:
        X = lambda t: 24 + 190 * t
        Y = lambda t: 84 - 96 * t
        f.line(10, Y(0), 246, Y(0), "h"), f.line(X(0), 8, X(0), 202, "h")
        curve(f, lambda t: -4 / 7 * t * t, X, Y, 0, 1.13, "m")
        for y, k in ((-.3, "a"), (-4 / 7, "b"), (-.84, "a")):
            p, way = (1, y), []
            while abs(p[1]) < 1.3 and len(way) < 5 and 8 < Y(p[1]) < 202:
                way.append(p)
                p = (p[0] / 2, 2 * p[1] + p[0] ** 2)
            if k == "a":
                poly(f, [(X(a), Y(b)) for a, b in way], "h")
            for a, b in way:
                f.dot(X(a), Y(b), k, 3.6)
        f.text(240, Y(0) - 8, "_x_", size=15), f.text(X(0) + 13, 18, "_y_", size=15)


if __name__ == "__main__":
    main()
