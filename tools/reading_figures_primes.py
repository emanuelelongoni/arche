"""Draw the figures of the reading on Littlewood's theorem. Positions are computed from the mathematics.

    python3 tools/reading_figures_primes.py
"""
import math
import re

import drill_figures as df

ROOT = df.HERE.parents[2]
df.HERE = ROOT / "library/developments/dev.nt.oscillation.littlewood.no-table/figures"
df.HERE.mkdir(parents=True, exist_ok=True)
Fig, n1 = df.Fig, df.n1
TEXT = (ROOT / "web/components/study/hands/nt-oscillation/zeros.ts").read_text().split("[", 1)[1]
ZEROS = [float(x) for x in re.findall(r"\d+\.\d+", TEXT)]
DASH = ' style="stroke-dasharray:4 5"'


def polyline(points):
    return "M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in points)


def primes(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes(len(range(p * p, n + 1, p)))
    return [i for i in range(n + 1) if sieve[i]]


def li(x):
    u, term, out = math.log(x), 1.0, 0.0
    for k in range(1, 100):
        term *= u / k
        out += term / k
    return 0.5772156649015329 + math.log(u) + out


# pi(x) - li(x) on the scale sqrt(x)/ln(x), at 240 times ln x from 10^2 to 10^7.
P = primes(10**7)
with Fig("lead", 170) as f:
    X = lambda u: 14 + 228 * (u - math.log(100)) / math.log(10**5)
    Y = lambda d: 24 + 46 * -d
    points, count = [], 0
    for i in range(241):
        u = math.log(100) + math.log(10**5) * i / 240
        x = math.exp(u) * (1 + 1e-12)
        while count < len(P) and P[count] <= x:
            count += 1
        points.append((X(u), Y((count - li(x)) * u / math.sqrt(x))))
    f.line(14, Y(0), 242, Y(0), "h")
    f.path(f"M14 {n1(Y(-1))}H242", "h", DASH)
    f.path(polyline(points), "l")
    f.text(14, Y(0) - 7, "0", "start")
    for k in (2, 7):
        x = X(k * math.log(10))
        f.raw(f'<text x="{n1(x)}" y="164" text-anchor="{"start" if k == 2 else "end"}">10<tspan dy="-5" style="font-size:9px">{k}</tspan></text>')

# Four waves near 0 and near their first return, moved apart.
def lift(n, u):
    return -sum(2 / math.hypot(0.5, g) * math.cos(g * u - math.atan(2 * g)) for g in ZEROS[:n])


back = 8.043  # all four are within a tenth of a turn, as the unit test of the tool finds
assert all(abs(g * back / (2 * math.pi) - round(g * back / (2 * math.pi))) <= 0.1 for g in ZEROS[:4])
with Fig("return", 190) as f:
    for start, base, words in ((0, 46, "near _u_ = 0"), (back, 140, "near _u_ = 8.04")):
        f.line(8, base, 248, base, "h")
        f.path(polyline([(128 + 280 * v / 100, base - 82 * lift(4, start + v / 100)) for v in [i / 2 for i in range(-84, 85)]]), "l")
        f.text(8, base + 44, words, "start")

# The time in tables, and the time at which a crossing is known.
with Fig("short", 74) as f:
    X = lambda u: 12 + 226 * u / 760
    f.line(12, 34, 244, 34, "h")
    f.path(f"M12 34H{n1(X(19 * math.log(10)))}", "l", ' style="stroke-width:6"')
    f.dot(X(727.95), 34, "b")
    f.text(12, 60, "tables", "start")
    f.text(X(727.95) + 6, 60, "a known lead", "end")

# The weight for N = 6.
with Fig("weight", 120) as f:
    f.line(8, 98, 248, 98, "h")
    pts = []
    for i in range(241):
        u = -2 * math.pi + 4 * math.pi * i / 240
        s = sum(complex(math.cos(j * u), math.sin(j * u)) for j in range(6))
        pts.append((8 + i, 98 - 14 * abs(s) ** 2 / 6))
    f.path(polyline(pts), "l")
    f.text(128, 115, "_u_ = 0")
