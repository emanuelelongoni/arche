"""Draw the figures that came in when the older readings on numbers were raised. Positions and marks are computed from the numbers.

    python3 tools/reading_figures_raise_numbers.py
"""
import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def into(reading):
    df.HERE = READINGS / reading / "figures"


def payable(n, a, b):
    return n >= 0 and any((n - a * x) % b == 0 for x in range(n // a + 1))


# ------------------------------------------------- which numbers can be reached from two?
into("dev.nt.division.linear-equation.reached-from-two")

with Fig("mirror", 262, 480) as f:
    W, H, X0, Y0 = 76, 56, 58, 20
    at = lambda x, y: (X0 + (x + .5) * W, Y0 + (1 - y + .5) * H)
    inside = {}
    for y in (1, 0, -1, -2):
        for x in range(5):
            n, (u, v) = 3 * x + 5 * y, at(x, y)
            assert (y >= 0) == payable(n, 3, 5)
            if y >= 0:
                f.box(u - W / 2 + 3, v - H / 2 + 3, W - 6, H - 6, "wash", r=7)
            if 0 <= n <= 7:
                inside[n] = (u, v)
    cx, cy = at(2, -.5)
    for n in range(4):                     # the two places of a pair lie opposite each other
        (x, y), (u, v) = inside[n], inside[7 - n]
        assert abs(x + u - 2 * cx) < 1e-9 and abs(y + v - 2 * cy) < 1e-9
        f.line(x, y, u, v, "l")
    for n, (u, v) in inside.items():
        f.raw(f'<circle class="{"a" if payable(n, 3, 5) else "c"}" cx="{df.n1(u)}" cy="{df.n1(v)}" r="13"/>')
    for y in (1, 0, -1, -2):
        f.text(28, at(0, y)[1] + 5, f"{y}".replace("-", "−"), size=12)
        for x in range(5):
            n, (u, v) = 3 * x + 5 * y, at(x, y)
            if n in inside:
                f.raw(f'<text x="{df.n1(u)}" y="{df.n1(v + 5)}" text-anchor="middle"{" style=" + chr(34) + "fill:var(--air)" + chr(34) if payable(n, 3, 5) else ""}>{n}</text>')
            else:
                f.text(u, v + 5, f"{n}".replace("-", "−"))
    f.line(X0 - 40, cy, X0 + 5 * W + 4, cy, "l")
    for x in range(5):
        f.text(at(x, 0)[0], 13, str(x), size=12)
    f.text(X0 - 8, 13, "_x_", size=12)
    f.text(10, at(0, 1)[1] + 5, "_y_", size=12)
