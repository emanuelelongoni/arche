"""Draw the figures of the readings on Banach spaces. Positions that state something are computed.

    python3 tools/reading_figures_banach.py
"""
import math

from reading_figures_fixed import Fig, curve, poly, reading, ring

RED = ' style="stroke-width:2;stroke:var(--other)"'
BLUE = ' style="stroke-width:2;stroke:var(--canopy)"'
WASH = ' style="fill:var(--moss);opacity:.28;stroke:none"'
WARM = ' style="fill:var(--other);opacity:.25;stroke:none"'
INK = ' style="fill:var(--ink-2);stroke:none"'


def box(f, x, y, w, h, style=WASH):
    f.path(f"M{x:.1f} {y:.1f}h{w:.1f}v{h:.1f}h{-w:.1f}Z", "h", style)


def shape(f, pts, style=WASH):
    f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts) + "Z", "h", style)


def cost(apples, pears):
    """The least cost at the dealer's: the heap is s baskets (3, 1) and t baskets (1, 2)."""
    s, t = (2 * apples - pears) / 5, (3 * pears - apples) / 5
    return max(10 * s, 9 * s) + max(9.5 * t, 8 * t)


def main():
    reading("dev.ana.measure.hahn-banach.price-of-a-pear")
    with Fig("crowd", 150) as f:
        X, Y = lambda a: 128 + 13 * a, lambda q: min(146, max(4, 134 - 16 * q))
        for k in range(18):
            a = -8.5 + k
            up, low = cost(a, 1) - 2 * a, 2 * a - cost(a, -1)
            f.path(f"M{X(a):.1f} 4V{Y(up):.1f}", "h", RED)
            f.path(f"M{X(a):.1f} 146V{Y(low):.1f}", "h", BLUE)
        f.line(12, Y(3.75), 244, Y(3.75), "h")
        f.line(12, Y(3), 244, Y(3), "h")

    reading("dev.ana.duality.distance.cart-in-one-second")
    with Fig("near", 130) as f:
        X, Y = lambda t: 38 + 180 * t, lambda v: 116 - 100 * v
        shape(f, [(X(0), Y(1)), (X(.5), Y(.5)), (X(0), Y(.5))])
        shape(f, [(X(1), Y(0)), (X(.5), Y(.5)), (X(1), Y(.5))])
        f.line(X(0), Y(0), X(1), Y(0), "h"), f.line(X(0), Y(0), X(0), Y(1), "h")
        f.path(f"M{X(0)} {Y(1)}L{X(1)} {Y(0)}", "h", BLUE)
        f.path(f"M{X(0)} {Y(.5)}H{X(1)}", "h", RED)

    reading("dev.ana.duality.banach-limit.never-settles")
    with Fig("window", 112) as f:
        w = 7.6
        first = [n % 2 for n in range(32)]
        second = [b % 2 for b in range(6) for _ in range(2 ** b)][:32]
        for y, lamp, starts in ((14, first, (3, 18)), (72, second, (7, 17))):
            for n, on in enumerate(lamp):
                box(f, 6 + w * n, y, w - 1.4, 20, INK if not on else ' style="fill:var(--moss);opacity:.45;stroke:none"')
            for s in starts:
                f.path(f"M{6 + w * s - 1.6:.1f} {y - 4}h{8 * w + 1.2:.1f}v28h{-8 * w - 1.2:.1f}Z", "h", ' style="fill:none;stroke-width:2;stroke:var(--other)"')

    reading("dev.ana.duality.separation.last-entry")
    with Fig("gauge", 170) as f:
        egg = [(1.25 * math.cos(a) + .35, .95 * math.sin(a) + .25 * math.cos(a) + .1) for a in (2 * math.pi * k / 72 for k in range(72))]
        for t, s in ((2, None), (1, WASH), (.5, None)):
            pts = [(104 + 34 * t * x, 92 - 34 * t * y) for x, y in egg]
            if s:
                shape(f, pts, s)
            poly(f, pts + pts[:1], "m" if t == 1 else "h")
        x, y = 2 * egg[8][0], 2 * egg[8][1]
        f.line(104, 92, 104 + 34 * x, 92 - 34 * y, "h")
        f.dot(104, 92, "a", 4), f.dot(104 + 34 * x, 92 - 34 * y, "b", 4)

    reading("dev.ana.duality.mazur.fine-stripes")
    with Fig("stripes", 140) as f:
        for n in range(1, 5):
            y, w = 8 + 33 * (n - 1), 180 / 2 ** n
            for k in range(0, 2 ** n, 2):
                f.path(f"M{6 + k * w:g} {y}h{w:g}v24h{-w:g}Z", "h", INK)  # not rounded: the window has to hold exactly one half
            f.path(f"M6 {y}h180v24h-180Z", "h")
            # What the window from 0.3 to 0.8 sees: the darkness of the disc is one minus the share of white.
            a, b = .3, .8
            white = sum(max(0, min(b, (k + 1) / 2 ** n) - max(a, k / 2 ** n)) for k in range(1, 2 ** n, 2)) / (b - a)
            f.path(f"M{6 + 180 * a:.1f} {y - 3}h{180 * (b - a):.1f}v30h{-180 * (b - a):.1f}Z", "h", ' style="fill:none;stroke-width:1.6;stroke:var(--other)"')
            f.path(f"M206 {y}h40v24h-40Z", "h", f' style="fill:var(--ink-2);fill-opacity:{1 - white:.3f}"')

    reading("dev.ana.duality.alaoglu.one-question-at-a-time")
    with Fig("needles", 150) as f:
        X, Y = lambda t: 24 + 208 * t, lambda v: 138 - 15.5 * v
        f.line(14, 138, 246, 138, "h")
        for n in (1, 2, 4, 8):
            f.path(f"M{X(0)} {Y(0)}V{Y(n)}H{X(1 / n)}V{Y(0)}", "h", BLUE if n == 8 else ' style="stroke-width:1.4;stroke:var(--moss)"')

    reading("dev.ana.duality.reflexive.never-quite-one")
    with Fig("steep", 130) as f:
        X, Y = lambda t: 18 + 220 * t, lambda v: 65 - 52 * v
        s = .3
        shape(f, [(X(.5 - s), Y(1)), (X(.5), Y(1)), (X(.5), Y(0))], WARM)
        shape(f, [(X(.5 + s), Y(-1)), (X(.5), Y(-1)), (X(.5), Y(0))], WARM)
        f.line(X(0), Y(0), X(1), Y(0), "h")
        for s in (.3, .12, .03):
            poly(f, [(X(0), Y(1)), (X(.5 - s), Y(1)), (X(.5 + s), Y(-1)), (X(1), Y(-1))], "m" if s == .03 else "l")

    reading("dev.ana.measure.open-mapping.half-and-half-again")
    with Fig("moved", 130) as f:
        f.dot(60, 84, "a", 4)
        ring(f, 60, 84, 34, "l")
        ring(f, 186, 46, 36)
        f.dot(186, 46, "b", 3.4)
        z = (24, -20)
        f.path(f"M60 84l{z[0]} {z[1]}", "h", BLUE), f.path(f"M186 46l{z[0]} {z[1]}", "h", BLUE)
        f.dot(60 + z[0], 84 + z[1], "a", 3), f.dot(186 + z[0], 46 + z[1], "b", 3)

    reading("dev.ana.measure.closed-graph.infinite-table")
    with Fig("table", 170) as f:
        for i in range(1, 11):
            for j in range(1, 16):
                f.path(f"M{6 + 16 * (j - 1)} {4 + 16 * (i - 1)}h15v15h-15Z", "h", f' style="fill:var(--ink-2);fill-opacity:{2 / (i + j) * .9:.3f};stroke:none"')

    reading("dev.ana.duality.krein-milman.ball-without-corners")
    with Fig("faces", 150) as f:
        c, r = 128, 52
        arc = [(c + r * math.cos(a), 66 - r * math.sin(a)) for a in (math.pi * k / 48 for k in range(49))]
        pts = arc + [(c - r, 138), (c + r, 138)]
        shape(f, pts)
        poly(f, pts + pts[:1], "l")
        f.path(f"M{c - r} 138H{c + r}", "h", ' style="stroke-width:3;stroke:var(--other)"')
        f.dot(c - r, 138, "b", 4), f.dot(c + r, 138, "b", 4), f.dot(*arc[14], "b", 4)

    # For the full pages.
    reading("dev.ana.measure.hahn-banach.price-of-a-pear")
    with Fig("turning", 130) as f:
        shape(f, [(20, 34), (84, 34), (84, 98), (20, 98)])
        poly(f, [(20, 34), (84, 34), (84, 98), (20, 98), (20, 34)], "l")
        for t in (.2, .5, .8):
            # t a + (1 - t) b = 1 in the coordinates of the square, whose corner (1, 1) lies at (84, 34).
            u, v = 1 - t, -t
            k = 27 / math.hypot(u, v)
            f.line(84 - k * u, 34 + k * v, 84 + k * u, 34 - k * v, "h")
        f.dot(84, 34, "b", 4)
        ring(f, 186, 70, 36, "l")
        x, y = 186 + 36 * math.cos(.7), 70 - 36 * math.sin(.7)
        f.line(x - 34 * math.sin(.7), y - 34 * math.cos(.7), x + 34 * math.sin(.7), y + 34 * math.cos(.7), "h")
        f.dot(x, y, "b", 4)

    reading("dev.ana.duality.alaoglu.one-question-at-a-time")
    with Fig("flat", 110) as f:
        f.line(8, 98, 250, 98, "h")
        for n in (1, 2, 4, 8):
            f.path(f"M12 98V{98 - 84 / n:.1f}H{12 + 28 * n}V98", "h", BLUE if n == 8 else ' style="stroke-width:1.4;stroke:var(--moss)"')

    reading("dev.ana.measure.open-mapping.half-and-half-again")
    with Fig("image", 130) as f:
        ring(f, 48, 65, 32, "l")
        f.arrow(88, 65, 122, 65)
        # The image of the unit disc under a map that stretches by 1.9 and 0.8, seen at an angle.
        a = .45
        pts = [(186 + 32 * (1.9 * math.cos(t) * math.cos(a) - .8 * math.sin(t) * math.sin(a)), 65 - 32 * (1.9 * math.cos(t) * math.sin(a) + .8 * math.sin(t) * math.cos(a))) for t in (2 * math.pi * k / 90 for k in range(91))]
        shape(f, pts)
        poly(f, pts, "m")
        ring(f, 186, 65, 32 * .8)
        f.dot(186, 65, "b", 3)


if __name__ == "__main__":
    main()
