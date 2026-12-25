"""Draw the figures of the readings on primes in the plane, spectra and local properties.

    python3 tools/reading_figures_spectra.py
"""
import math

import drill_figures as df

DEV = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def folder(name):
    df.HERE = DEV / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


# ---------------------------------------------------------------- Which primes touch a given set of primes?
folder("dev.ring.spec.touching.what-odd-primes-know")
PRIMES = [2, 3, 5, 7, 11, 13, 17]

with Fig("odd", 62) as f:
    X = lambda i: 20 + 32 * i
    f.path(f"M8 26H{X(6) + 14}", "h")
    for i, p in enumerate(PRIMES):
        f.dot(X(i), 26, "a" if p % 2 else "c")
        f.text(X(i), 52, str(p))
    f.path(f"M{X(0) - 11} 26a11 11 0 1 0 22 0a11 11 0 1 0 -22 0", "x")
    f.text(244, 30, "…")

with Fig("six", 132) as f:
    f.box(28, 72, 200, 44, "wash", 22)
    f.dot(76, 94); f.dot(180, 94); f.dot(128, 26, "c")
    f.text(56, 99, "(2)"); f.text(204, 99, "(3)"); f.text(128, 13, "(6)")
    f.path("M128 34V68", "l"); f.path("M124 62L128 68L132 62", "l")

with Fig("witness", 150) as f:
    f.box(12, 84, 104, 46, "wash", 20); f.box(140, 84, 104, 46, "wash", 20)
    for x in (32, 64, 96, 160, 192, 224):
        f.dot(x, 107, "a", 3.6)
    f.dot(128, 30, "c")
    f.text(128, 16, "_P_"); f.text(24, 146, "_A_"); f.text(232, 146, "_B_")
    f.line(120, 36, 64, 82, "h"); f.line(136, 36, 192, 82, "h")
    f.text(76, 48, "_f_ ≠ 0", "end", 13); f.text(180, 48, "_g_ ≠ 0", "start", 13)
    f.text(82, 146, "_f_ = 0", size=13); f.text(172, 146, "_g_ = 0", size=13)
    f.text(128, 62, "_fg_ ≠ 0", size=13)

with Fig("stripe", 84) as f:
    X = lambda i: 26 + 32 * i
    f.box(6, 14, 244, 32, "wash", 16)
    for i, p in enumerate(PRIMES):
        f.dot(X(i), 30)
        f.text(X(i), 66, str(p))
    f.text(242, 66, "…")

with Fig("two", 62) as f:
    f.dot(76, 26); f.dot(180, 26, "c")
    f.arrow(76, 26, 180, 26)
    f.text(76, 52, "(5)"); f.text(180, 52, "(0)")

with Fig("cover", 142) as f:
    X = {2: 92, 3: 132, 5: 172, 7: 212}
    for p, x in X.items():
        f.text(x, 18, str(p))
    f.text(244, 18, "…"); f.text(244, 131, "…")
    for r, n in enumerate((36, 100, 225)):
        y = 44 + 40 * r
        f.path(f"M74 {y}H232", "h")
        f.text(46, y + 5, str(n))
        for p, x in X.items():
            f.dot(x, y, "a" if n % p == 0 else "c")
        if r < 2:
            f.text(244, y + 5, "…")
