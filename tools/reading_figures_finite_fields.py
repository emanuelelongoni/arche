#!/usr/bin/env python3
"""Draw the figures of the readings on finite fields into library/developments/<id>/figures/.

    python3 tools/reading_figures_finite_fields.py [reading name ...]

Every position that states something is computed, in the style of tools/reading_figures_fields.py.
"""
import math
import sys

from reading_figures_fields import ROOT, arrow, circle, dot, path, save, sup, text

TAU = 2 * math.pi


def on(cx, cy, r, k, n):
    t = TAU * k / n
    return cx + r * math.sin(t), cy - r * math.cos(t)


def eight_elements():
    me = "dev.fld.power.one-field.eight-elements"
    s, x0, y0 = 40, 48, 186
    at = lambda a, b: (x0 + s * a, y0 - s * b)
    out = [path("h", (x0 - 16, y0), (x0 + 4 * s + 16, y0)), path("h", (x0, y0 + 16), (x0, y0 - 4 * s - 16))]
    for a in range(5):
        for b in range(5):
            # (a + b r)^2 = a^2 + 2 b^2 + 2ab r
            square = ((a * a + 2 * b * b) % 5, 2 * a * b % 5)
            if square == (2, 0):
                out.append(dot("a", *at(a, b), 7))
            elif square == (3, 0):
                out.append(dot("b", *at(a, b), 7))
            else:
                out.append(dot("c", *at(a, b), 3))
    for a in range(5):
        out.append(text(at(a, 0)[0], y0 + 20, a))
    out += [text(x0 - 15, at(0, b)[1] + 5, (str(b) if b > 1 else "") + "r", "i") for b in range(1, 5)]
    save(me, "grid", y0 + 26, out)


def steps_that_return():
    me = "dev.fld.power.returning.steps-that-return"
    where = {1: (1, 0), 2: (0, 1), 3: (2, 1), 4: (0, 2), 6: (2, 2), 12: (1, 3)}
    out = []
    for x0, name in ((14, str), (142, lambda d: str(2 ** d))):
        at = {d: (x0 + 50 * u, 196 - 56 * v) for d, (u, v) in where.items()}
        for a in where:
            for b in where:
                if a < b and b % a == 0 and not any(a < c < b and c % a == 0 and b % c == 0 for c in where):
                    (x, y), (u, v) = at[a], at[b]
                    d = math.hypot(u - x, v - y)
                    g = 15 / d
                    out.append(path("l", (x + (u - x) * g, y + (v - y) * g), (u - (u - x) * g, v - (v - y) * g)))
        out += [text(x, y + 5, name(d)) for d, (x, y) in at.items()]
    save(me, "twelve", 212, out)

    # 64 elements: 2 shared, 2 more in the field with 4, 6 more in the field with 8, 54 outside both
    out = ['<ellipse class="wash" cx="96" cy="70" rx="44" ry="30"/>', '<ellipse class="l" fill="none" cx="96" cy="70" rx="44" ry="30"/>', '<ellipse class="l" fill="none" cx="146" cy="70" rx="66" ry="42"/>']
    shared, four, eight = [(112, 62), (112, 80)], [(68, 62), (68, 80)], [(158, 52), (178, 62), (192, 78), (160, 90), (178, 96), (160, 71)]
    out += [dot("a", *p, 4.5) for p in shared + four + eight]
    out += [text(68, 34, "4"), text(170, 22, "8")]
    out += [dot("c", 16 + 13.2 * (k % 18), 138 + 18 * (k // 18), 3.4) for k in range(54)]
    assert len(shared + four + eight) + 54 == 64
    save(me, "sixtyfour", 184, out)


def cycles(n):
    seen, rings = set(), []
    for k in [None] + list(range(2 ** n - 1)):
        if k is None:
            rings.append([None])
            continue
        if k in seen:
            continue
        r = [k]
        while (2 * r[-1]) % (2 ** n - 1) != k:
            r.append(2 * r[-1] % (2 ** n - 1))
        seen.update(r)
        rings.append(r)
    return sorted(rings, key=len)


def counted_by_orbits():
    me = "dev.fld.power.orbit-polynomial.counted-by-orbits"
    rings = cycles(6)
    assert [len(r) for r in rings] == [1, 1, 2, 3, 3] + [6] * 9
    out = []
    spots = [(26, 26, 0), (58, 26, 0), (98, 26, 11), (152, 26, 14), (212, 26, 14)] + [(44 + 84 * (k % 3), 92 + 62 * (k // 3), 23) for k in range(9)]
    for ring, (cx, cy, r) in zip(rings, spots):
        n = len(ring)
        if n > 1:
            out.append(circle(cx, cy, r))
        out += [dot("a" if n < 6 else "c", *on(cx, cy, r, k, n), 4.2) for k in range(n)]
    save(me, "rings", 246, out)


def beads_on_a_ring():
    me = "dev.fld.power.digits.beads-on-a-ring"
    digits = "142857"
    assert str(999999 // 7) == digits
    out, cx, cy = [circle(128, 104, 56)], 128, 104
    for k in range(6):
        x, y = on(cx, cy, 56, k, 6)
        out += [f'<circle style="fill:var(--air)" cx="{x:.1f}" cy="{y:.1f}" r="13"/>', circle(x, y, 13, "l"), text(x, y + 5, digits[k])]
        u, v = on(cx, cy, 90, k, 6)
        r = 10 ** k % 7
        assert str(r * 999999 // 7) == digits[k:] + digits[:k]
        out.append(text(u, v + 5, r, "i"))
    save(me, "seventh", 208, out)

    out = []
    for cx, word, name in ((66, "001", "exponent"), (190, "110", "coordinates")):
        cy, r = 74, 40
        out.append(circle(cx, cy, r))
        for k, c in enumerate(word):
            x, y = on(cx, cy, r, k, 3)
            out += [f'<circle style="fill:var(--{"canopy" if c == "1" else "air"})" cx="{x:.1f}" cy="{y:.1f}" r="12"/>', circle(x, y, 12, "l")]
            out.append(f'<text style="fill:var(--{"air" if c == "1" else "ink"})" x="{x:.1f}" y="{y + 5:.1f}" text-anchor="middle">{c}</text>')
        out.append(text(cx, 142, name))
        # squaring moves every digit one place to the left, against the clock
        a, b = on(cx, cy, 22, 0.9, 3), on(cx, cy, 22, 0.1, 3)
        out.append(arrow(*a, *b, 0))
    save(me, "eight", 152, out)


def five_cards():
    me = "dev.fld.power.longest-sequence.five-cards"
    u = [0, 0, 0, 0, 1]
    while len(u) < 31:
        u.append((u[-3] + u[-5]) % 2)
    assert "".join(map(str, u)) == "0000100101100111110001101110101"
    cx, cy, r = 128, 116, 88
    out = []
    at = next(k for k in range(31) if [u[(k + j) % 31] for j in range(5)] == [0, 1, 0, 0, 1])
    arc = [on(cx, cy, r + 15, at - 0.5 + 5 * j / 20, 31) for j in range(21)]
    inner = [on(cx, cy, r - 15, at - 0.5 + 5 * j / 20, 31) for j in range(20, -1, -1)]
    out.append(path("l", *(arc + inner + arc[:1])))
    out += [dot("b" if c else "a", *on(cx, cy, r, k, 31), 6.5) for k, c in enumerate(u)]
    out += [text(cx, cy + 5, "31 cards")]
    save(me, "ring", 232, out)


def no_finite_quaternions():
    me = "dev.ring.witt.wedderburn.no-finite-quaternions"
    cx, cy, u = 88, 92, 66
    q = (cx + 2 * u, cy)
    out = [path("h", (8, cy), (248, cy)), circle(cx, cy, u)]
    for k in range(6):
        t = TAU * k / 6
        p = (cx + u * math.cos(t), cy - u * math.sin(t))
        prime = math.gcd(k, 6) == 1
        if prime:
            out.append(path("l", q, p, dashed=True))
        out.append(dot("a" if prime else "c", *p, 5.5 if prime else 4))
    out += [dot("b", *q, 5.5), text(q[0], cy + 22, "2"), text(cx + u + 9, cy + 20, "1")]
    save(me, "circle", 182, out)


def pages():
    """The margin pictures of the pages on finite fields, in library/drills/figures."""
    def put(name, h, parts):
        f = ROOT / "library/drills/figures" / f"{name}.svg"
        f.write_text(f'<svg class="fig" viewBox="0 0 256 {h}" aria-hidden="true" xmlns="http://www.w3.org/2000/svg">\n' + "\n".join(parts) + "\n</svg>\n", encoding="utf-8")

    names, x0, y0, s = ["1", "w", "w+1"], 78, 60, 48
    out = [path("h", (x0 - 26, y0 - 22), (x0 + 2.5 * s, y0 - 22)), path("h", (x0 - 26, y0 - 22), (x0 - 26, y0 + 2.5 * s))]
    for i in range(3):
        out += [text(x0 + i * s, y0 - 32, names[i], "i"), text(x0 - 34, y0 + i * s + 5, names[i], "i", anchor="end")]
        out += [text(x0 + j * s, y0 + i * s + 5, names[(i + j) % 3], "i" if (i + j) % 3 else "") for j in range(3)]
    put("table-of-four", 182, out)

    cx, cy, r = 128, 116, 84
    ring = [3, 6, 12, 9]
    out = [circle(cx, cy, r)]
    for k in range(15):
        a, b = on(cx, cy, r, k, 15), on(cx, cy, r, 2 * k % 15, 15)
        if k and k not in ring:
            out.append(path("h", a, b))
    out += [path("l", on(cx, cy, r, k, 15), on(cx, cy, r, 2 * k % 15, 15)) for k in ring]
    for k in range(15):
        x, y = on(cx, cy, r + 17, k, 15)
        out += [dot("a" if k in ring else "c", *on(cx, cy, r, k, 15), 5.5 if k in ring else 4), text(x, y + 5, k)]
    put("rings-of-sixteen", 234, out)


ALL = {f.__name__: f for f in (eight_elements, steps_that_return, counted_by_orbits, beads_on_a_ring, five_cards, no_finite_quaternions, pages)}

if __name__ == "__main__":
    for name in sys.argv[1:] or ALL:
        ALL[name]()
