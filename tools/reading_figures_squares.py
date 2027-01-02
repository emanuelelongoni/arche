#!/usr/bin/env python3
"""Draw the figures of the readings on sums of squares into library/developments/<id>/figures/.

    python3 tools/reading_figures_squares.py

In the style of tools/reading_figures_fields.py.
"""
import math

from reading_figures_fields import ROOT, box, circle, dot, path, save, sup, text

ME = "dev.nt.squares."
SAVE = save


def save(reading, name, height, parts, width=256):
    SAVE(reading, name, height, parts)
    if width != 256:
        f = ROOT / "library/developments" / reading / "figures" / f"{name}.svg"
        f.write_text(f.read_text(encoding="utf-8").replace('viewBox="0 0 256 ', f'viewBox="0 0 {width} ', 1), encoding="utf-8")


is_sum = lambda n: any(math.isqrt(n - x * x) ** 2 == n - x * x for x in range(math.isqrt(n) + 1))


def bars(x, y, w, steps, name):
    """Multiples as bars, one under the other. The length goes with the logarithm, so that a halving is always the same distance."""
    unit = w / math.log2(2 * steps[0])
    out = [text(x, y - 14, name, anchor="start", size=14)]
    for i, m in enumerate(steps):
        v = y + 30 * i
        out += [path("l", (x, v), (x + unit * math.log2(2 * m), v)), dot("a", x + unit * math.log2(2 * m), v, 4), text(x + unit * math.log2(2 * m) + 9, v + 5, str(m), anchor="start")]
    return out


def stairs():
    save(ME + "descent.times-one-hundred-and-thirty", "stairs", 142, bars(24, 32, 176, [130, 25, 5, 1], "times 773"))
    save(ME + "four.the-bad-case", "two", 142, bars(10, 32, 86, [130, 25, 5, 1], "times 773") + bars(158, 32, 50, [2, 1], "times 79"))


def square():
    out, u, x0 = [], 20, 38
    for n in range(1, 101):
        x, y = x0 + u * ((n - 1) % 10), 14 + u * ((n - 1) // 10)
        out.append(dot("b", x, y, 5.5) if is_sum(n) else circle(x, y, 2))
        if n % 3 == 0:
            out.append(circle(x, y, 8.6, "l"))
    save(ME + "which.three-comes-twice", "square", 208, out)


def ring():
    # The part of the ring between the radii sqrt(1493) and sqrt(1508) with x from 24 to 34, and the crossings near it.
    u, x0, y0 = 21, 24, 20
    at = lambda x, y: (18 + u * (x - x0), 208 - u * (y - y0))
    arc = lambda n: [at(x0 + t / 8, math.sqrt(n - (x0 + t / 8) ** 2)) for t in range(0, 85) if y0 <= math.sqrt(n - (x0 + t / 8) ** 2) <= y0 + 9.8]
    inner, outer = arc(1493), arc(1508)
    out = ['<path class="wash" d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in inner + outer[::-1]) + 'Z"/>', path("l", *inner), path("l", *outer)]
    for x in range(x0, x0 + 11):
        for y in range(y0, y0 + 10):
            n = x * x + y * y
            assert not 1493 < n < 1508
            out.append(dot("a" if n in (1493, 1508) else "c", *at(x, y), 3.4 if n in (1493, 1508) else 1.9))
    save(ME + "next.fifteen-steps", "ring", 220, out)


def middle_of_two():
    # The circle with the diameter 9 cuts the line to the right between two crossings. The first crossings outside are (5, 0) and (4, 3).
    u, x0, y0 = 30, 20, 176
    at = lambda x, y: (x0 + u * x, y0 - u * y)
    arc = lambda r: [at(r * math.cos(k * math.pi / 120), r * math.sin(k * math.pi / 120)) for k in range(61)]
    out = ['<path class="wash" d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in arc(4.5) + arc(5)[::-1]) + 'Z"/>', path("l", *arc(4.5)), path("h", *arc(5)), path("h", at(0, 0), at(7, 0))]
    for x in range(8):
        for y in range(6):
            n = x * x + y * y
            assert not 81 < 4 * n < 100
            out.append(dot("a" if n == 25 else "c", *at(x, y), 3.6 if n == 25 else 2.2))
    save(ME + "next.fifteen-steps", "middle", 186, out)


def sum_of_two(n):
    """The same as is_sum for numbers of up to thirty digits, by their prime factors."""
    small = [q for q in range(2, 2000) if all(q % r for r in range(2, math.isqrt(q) + 1))]

    def prime(n):
        d, s = n - 1, 0
        while d % 2 == 0:
            d, s = d // 2, s + 1
        for a in small[:13]:
            x = pow(a, d, n)
            if x not in (1, n - 1) and all((x := x * x % n) != n - 1 for _ in range(s - 1)):
                return False
        return True

    def split(n):
        if n == 1:
            return []
        if n < 2000**2 or prime(n):
            return [n]
        for c in range(1, 99):
            x = y = 2
            d = 1
            while d == 1:
                prod = 1
                for _ in range(200):
                    x = (x * x + c) % n
                    y = (y * y + c) % n
                    y = (y * y + c) % n
                    if x == y:
                        break
                    prod = prod * (x - y) % n
                d = math.gcd(prod, n)
                if x == y and d == 1:
                    d = n
            if d < n:
                return split(d) + split(n // d)
        raise ValueError(n)

    for q in small:
        e = 0
        while n % q == 0:
            n, e = n // q, e + 1
        if q % 4 == 3 and e % 2:
            return False
    if n % 4 == 3:
        return False
    rest = split(n)
    return all(q % 4 == 1 or rest.count(q) % 2 == 0 for q in rest)


def chance(m):
    """The number of the first chance at which the circle with the odd diameter m meets a crossing."""
    return next(j for j in range(1, 10**4) if sum_of_two((m * m + 4 * j - 1) // 4))


def both():
    # Diameter and number of the chance at which the paper hits, both on logarithmic scales.
    fx, fy = (lambda m: 72 + 44 * math.log10(m)), (lambda j: 366 - 47 * math.log10(j))
    end, orbit = 10**14, 30224453345163
    column = lambda m: math.sqrt(2 * m - 2) + 1
    line = [(fx(10 ** (k / 10)), fy(column(10 ** (k / 10)))) for k in range(141)]
    out = ['<path class="wash" d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in line + [(fx(1), line[-1][1])]) + 'Z"/>', path("l", *line)]
    # Diameters that are safe by their factors for the first k chances, the smallest ones by the rule of the text.
    need = lambda m, t: any(q % 4 == 3 and all(q % r for r in range(2, math.isqrt(q) + 1)) and (e := power(t, q)) % 2 and 2 * power(m, q) > e for q in range(3, t + 1, 4) if t % q == 0)
    safe, m = [], 1
    for q in (3, 7, 11, 19, 23, 3, 31, 43, 47, 59, 67):
        m *= q
        k = next(k for k in range(1, 99) if not need(m, 4 * k - 1)) - 1
        safe.append((m, k))
    stairs, low = [], fy(1)
    for m, k in safe:
        stairs += [(fx(m), low), (fx(m), fy(k))]
        low = fy(k)
    out.append(path("l", (fx(1), fy(1)), *stairs, (fx(end), low)))
    diameters = sorted({int(10 ** (i / 9)) // 2 * 2 + 1 for i in range(14 * 9)})
    assert len(diameters) == 121
    for m in diameters:
        j = chance(m)
        assert j <= column(m) + 1e-9
        out.append(dot("c", fx(m), fy(j), 3))
    assert chance(orbit) == 27
    out.append(dot("a", fx(orbit), fy(27), 6))
    big = lambda e: f'<tspan dy="-9" font-size="17">{e}</tspan>'
    out += [path("h", (fx(1), fy(1) + 10), (fx(end), fy(1) + 10)), path("h", (fx(1) - 10, fy(1)), (fx(1) - 10, fy(10**7)))]
    for e in (1, 5, 10, 14):
        out.append(text(fx(10**e), fy(1) + 36, "10" + (big(e) if e > 1 else ""), size=24))
    for e in (1, 3, 5, 7):
        out.append(text(fx(1) - 16, fy(10**e) + 8, "10" + (big(e) if e > 1 else ""), anchor="end", size=24))
    save(ME + "next.fifteen-steps", "both", 410, out, 720)


def power(n, q):
    return 0 if n % q else 1 + power(n // q, q)


def column():
    # The same ring to the right of the centre, and the column 38, which goes from the inner circle to the outer one in one step.
    u, x0, top = 21, 33, 9.8
    at = lambda x, y: (18 + u * (x - x0), 212 - u * y)
    arc = lambda n: [at(math.sqrt(n - (top * t / 60) ** 2), top * t / 60) for t in range(61)]
    inner, outer = arc(1493), arc(1508)
    out = ['<path class="wash" d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in inner + outer[::-1]) + 'Z"/>', path("h", at(38, 0), at(38, top)), path("l", *inner), path("l", *outer)]
    for x in range(x0, x0 + 11):
        for y in range(10):
            n = x * x + y * y
            assert not 1493 < n < 1508
            out.append(dot("a" if n in (1493, 1508) else "c", *at(x, y), 3.4 if n in (1493, 1508) else 1.9))
    save(ME + "next.fifteen-steps", "column", 224, out)


def ways():
    r, u = math.sqrt(325), 5.6
    out = [circle(128, 112, r * u)]
    z = lambda s, t: (2 + 1j) ** s * (2 - 1j) ** (2 - s) * (3 + 2j if t else 3 - 2j)
    for s, cls in ((0, "a"), (1, "b"), (2, "c")):
        for t in (0, 1):
            for q in range(4):
                w = z(s, t) * 1j ** q
                assert round(abs(w) ** 2) == 325
                out.append(dot(cls, 128 + u * w.real, 112 - u * w.imag, 5))
    out += [path("h", (128, 6), (128, 218)), path("h", (22, 112), (234, 112))]
    save(ME + "ways.twenty-four-points", "circle", 224, out)


def disc():
    r, u = 5, 18
    out = []
    pts = [(x, y) for x in range(-r, r + 1) for y in range(-r, r + 1) if x * x + y * y <= r * r]
    for x, y in pts:
        out += [box(128 + u * (x - 0.5), 108 + u * (y - 0.5), u, u, "wash", 0), box(128 + u * (x - 0.5), 108 + u * (y - 0.5), u, u, "h", 0)]
    out += [dot("a", 128 + u * x, 108 + u * y, 2.2) for x, y in pts]
    out.append(circle(128, 108, r * u, "l"))
    save(ME + "circle.three-hundred-and-sixteen", "disc", 216, out)


def line():
    u, cx, cy = 36, 122, 108
    at = lambda x, y: (cx + u * x, cy - u * y)
    out = []
    for k in range(-2, 4):
        out.append(path("h", at(k, -2.7), at(k, 2.7)))
    for k in range(-2, 3):
        out.append(path("h", at(-2.8, k), at(3.4, k)))
    out += [circle(cx, cy, u * math.sqrt(5), "l"), path("l", at(0.6, -2.8), at(3.1, 2.2)), dot("c", *at(2, 0), 4.5), dot("b", *at(2.2, 0.4), 4.5), dot("a", *at(1, -2), 5)]
    out += [text(*at(2.42, 0.42), "x", "i"), text(*at(1.72, 0.12), "y", "i")]
    save(ME + "three.a-line-through-a-sphere", "line", 216, out)


def pairs():
    out = []
    for i, two in enumerate((((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))):
        c = [(26 + 84 * i, 24), (70 + 84 * i, 24), (26 + 84 * i, 68), (70 + 84 * i, 68)]
        out += [path("l", c[a], c[b]) for a, b in two]
        for j, (x, y) in enumerate(c):
            out += [dot("a", x, y, 5), text(x, y + (-10 if j < 2 else 20), str(j + 1), size=14)]
    save(ME + "four-ways.eight-times", "pairs", 96, out)


def seven():
    u = 7
    all_ = [(k, l, x, (u - k * x) // l) for k in range(1, u) for l in range(1, u) for x in range(1, 2 * l, 2) if k * x < u and (u - k * x) % l == 0 and (u - k * x) // l % 2]
    partner = lambda s: (s[1], s[0], s[3] % (2 * s[0]), s[2] + 2 * s[1] * (s[3] // (2 * s[0])))
    top = [s for s in all_ if s[0] % 2 == 0]
    low = [s for s in all_ if s[0] % 2]
    assert len(all_) == 10 and sorted(map(partner, top)) == sorted(low)
    x = lambda i: 26 + 51 * i
    out = [path("l", (x(i), 44), (x(low.index(partner(s))), 112)) for i, s in enumerate(top)]
    for row, y, d, cls in ((top, 38, -14, "a"), (low, 118, 24, "b")):
        for i, s in enumerate(row):
            out += [dot(cls, x(i), y, 5), text(x(i), y + d, " ".join(map(str, s)), size=13)]
    save(ME + "four-ways.eight-times", "seven", 152, out)


def middle():
    a, b = (28, 128), 80
    out = [box(a[0], a[1] - b, b, b, "l", 0), path("h", a, (a[0] + b / 2, a[1] - b / 2)), dot("b", a[0] + b / 2, a[1] - b / 2, 5)]
    o, ex, ey, ez = (148, 134), (62, 0), (0, -62), (30, -22)
    at = lambda i, j, k: tuple(o[t] + i * ex[t] + j * ey[t] + k * ez[t] for t in (0, 1))
    for i in (0, 1):
        for j in (0, 1):
            out += [path("h" if (i, j) == (0, 0) else "l", at(i, j, 0), at(i, j, 1)), path("h" if (i, j) == (0, 1) else "l", at(i, 0, j), at(i, 1, j)), path("h" if (i, j) == (0, 1) else "l", at(0, i, j), at(1, i, j))]
    out += [path("h", at(0, 0, 0), at(0.5, 0.5, 0.5)), dot("b", *at(0.5, 0.5, 0.5), 5)]
    out += [text(a[0] + b / 2, 162, "≈ 0.707", size=14), text(194, 162, "≈ 0.866", size=14)]
    save(ME + "halves.one-single-point", "middle", 170, out)


if __name__ == "__main__":
    for f in (stairs, square, ring, middle_of_two, both, column, ways, disc, line, pairs, seven, middle):
        f()
