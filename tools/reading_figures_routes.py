"""Draw the figures of the readings on taking groups apart. Numbers are computed.

    python3 tools/reading_figures_routes.py [name of a reading, or a part of it]
"""
import math

import drill_figures as df
from reading_figures_alternating import Fig, arc, place, reading


def box(f, x, y, w, h, k="l", fill="none"):
    f.raw(f'<rect class="{k}" x="{df.n1(x)}" y="{df.n1(y)}" width="{df.n1(w)}" height="{df.n1(h)}" rx="4" fill="{fill}"/>')


if reading("dev.grp.series.jordan-holder.two-routes-down"):
    D = [[12, 6, 3, 1], [6, 3, 3, 1], [2, 1, 1, 1], [1, 1, 1, 1]]
    with Fig("places", 132) as f:
        for i in range(3):
            for j in range(3):
                q = D[i][j] * D[i + 1][j + 1] // (D[i + 1][j] * D[i][j + 1])
                x, y = 92 + 44 * j, 26 + 34 * i
                box(f, x, y, 38, 28, "l" if q > 1 else "h")
                f.text(x + 19, y + 19, str(q))
        for j, t in enumerate("223"): f.text(111 + 44 * j, 17, t, size=13)
        for i, t in enumerate("232"): f.text(78, 45 + 34 * i, t, size=13)
    with Fig("fall", 112) as f:
        f.text(14, 26, "_S_"); f.text(14, 92, "_e_")
        ys = [22, 22, 22, 88, 88, 88]
        for j, y in enumerate(ys):
            x = 44 + 38 * j
            f.dot(x, y, "a")
            if j < 5: f.line(x, y, x + 38, ys[j + 1], "l" if y != ys[j + 1] else "h")
            f.text(x, 108 if y > 50 else 44, f"_B_{'₀₁₂₃₄₅'[j]}", size=13)

if reading("dev.grp.series.length-additive.pieces-of-the-cube"):
    with Fig("cut", 128) as f:
        names, qs = ["_S_₄", "_A_₄", "_V_", "_K_", "_e_"], ["2", "3", "2", "2"]
        for i, n in enumerate(names):
            y = 14 + 25 * i
            f.dot(90, y, "a"); f.text(66, y + 5, n)
            if i < 4: f.line(90, y, 90, y + 25); f.text(102, y + 18, qs[i], size=13)
        for a, b, t in ((14, 62, "_S_₄/_V_"), (66, 114, "_V_")):
            f.raw(f'<path class="h" fill="none" d="M126 {a}h8v{b - a}h-8"/>'); f.text(164, (a + b) / 2 + 5, t)
    with Fig("scale", 140) as f:
        X, Y = lambda d: 26 + 204 * d / 165, lambda k: 118 - 9 * k
        f.line(22, 118, 246, 118, "h"); f.line(22, 118, 22, 10, "h")
        for k in (0, 5, 10): f.text(12, Y(k) + 5, str(k), size=12)
        for d in (50, 100, 150): f.text(X(d), 134, str(d), size=12)
        for size, k, t, dx, dy in ((1024, 10, "_C_₁₀₂₄", 32, 4), (24, 4, "_S_₄", 18, 4), (math.factorial(100), 2, "_S_₁₀₀", 0, -10), (math.factorial(50), 2, "_S_₅₀", 0, -10)):
            x = X(len(str(size)))
            f.dot(x, Y(k), "a"); f.text(x + dx, Y(k) + dy, t, size=13)

if reading("dev.grp.pieces.large-lower-piece.two-blocks"):
    with Fig("towers", 124) as f:
        for cx, kind, t in ((44, "side", "_A_₅ × _C_₂"), (128, "top", "_S_₅"), (212, "low", "matrices")):
            if kind == "side":
                box(f, cx - 32, 34, 40, 60); f.text(cx - 12, 69, "_A_₅"); box(f, cx + 12, 70, 24, 24); f.text(cx + 24, 87, "_C_₂", size=12)
            else:
                y5, y2 = (34, 8) if kind == "top" else (8, 70)
                box(f, cx - 20, y5, 40, 60); f.text(cx, y5 + 35, "_A_₅"); box(f, cx - 20, y2, 40, 24); f.text(cx, y2 + 17, "_C_₂", size=12)
            f.text(cx, 116, t, size=13)
    with Fig("split", 118) as f:
        P = {"_G_": (128, 18), "_N_": (72, 60), "_C_": (184, 60), "_e_": (128, 102)}
        for a, b in (("_G_", "_N_"), ("_G_", "_C_"), ("_N_", "_e_"), ("_C_", "_e_")): f.line(*P[a], *P[b])
        for (n, (x, y)), (dx, dy) in zip(P.items(), ((16, 2), (-14, 5), (15, 5), (15, 10))): f.dot(x, y, "a"); f.text(x + dx, y + dy, n)
        f.text(84, 32, "_A_₅", size=13); f.text(174, 94, "_A_₅", size=13)
    with Fig("arrows", 84) as f:
        for x0, l in ((26, (3, 5, 17)), (160, (3, 5, 7))):
            for i, p in enumerate(l):
                f.dot(x0 + 36 * i, 48, "a"); f.text(x0 + 36 * i, 70, str(p))
                for j, q in enumerate(l):
                    if q != p and (q - 1) % p == 0: f.arrow(x0 + 36 * i, 48, x0 + 36 * j, 48, -16 if j > i else 16)

if reading("dev.grp.series.composition-series-iff-chain-conditions.no-last-piece"):
    with Fig("ladders", 168) as f:
        for cx, left in ((62, True), (190, False)):
            f.line(cx - 26, 18, cx + 26, 18); f.line(cx - 26, 146, cx + 26, 146)
            f.text(cx + 40, 23, "ℤ" if left else "_T_"); f.text(cx + 40, 151, "0" if left else "1")
            for k in range(1, 9):
                d = 128 * .62 ** k
                y = 146 - d if left else 18 + d
                f.line(cx - 22, y, cx + 22, y, "l")
                if k < 4: f.text(cx + 42, y + 5, f"{2 ** k}ℤ" if left else f"_T_{'₀₁₂₃₄'[k]}", size=12)
    with Fig("shift", 92) as f:
        for i in range(6):
            x = 26 + 40 * i
            f.dot(x, 26, "c" if i == 0 else "a"); f.text(x, 14, str(i + 1), size=13)
            if i < 5: f.dot(x, 72, "a"); f.text(x, 91, str(i + 1), size=13)
            if i: f.arrow(x, 26, x - 40, 72)
        f.text(246, 32, "…"); f.text(210, 78, "…")

if reading("dev.grp.series.schreier-refinement.four-and-six"):
    with Fig("grid", 110) as f:
        T = (("2", "2"), ("3", "ℤ"))
        for i in range(2):
            for j in range(2):
                x, y = 92 + 60 * j, 28 + 40 * i
                box(f, x, y, 54, 34); f.text(x + 27, y + 23, T[i][j])
        f.text(119, 18, "to 6ℤ", size=13); f.text(179, 18, "to 0", size=13)
        f.text(62, 50, "to 4ℤ", size=13); f.text(62, 90, "to 0", size=13)

if reading("dev.grp.series.counting-composition-series.ways-down"):
    primes = lambda n: [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]
    ways = lambda n: sum(ways(n // p) for p in primes(n)) if n > 1 else 1
    om = lambda n: sum(1 for p in primes(n) for k in range(1, 9) if n % p ** k == 0)
    with Fig("sixty", 196) as f:
        D = [d for d in range(60, 0, -1) if 60 % d == 0]
        rows = [[d for d in D if om(d) == k] for k in (4, 3, 2, 1, 0)]
        P = {d: (128 + 58 * (i - (len(r) - 1) / 2), 16 + 41 * n) for n, r in enumerate(rows) for i, d in enumerate(r)}
        for d in D:
            for p in primes(d): f.line(*P[d], *P[d // p], "h")
        for d, (x, y) in P.items():
            f.dot(x, y, "a"); f.text(x + 14, y - 4, str(ways(d)), size=13)

if reading("dev.grp.series.operator-jordan-holder-equivalence.kept-by-the-turn"):
    with Fig("planes", 116) as f:
        for cx, p in ((38, 2), (122, 3), (212, 5)):
            s = 74 / p
            kept = [[((k * t) % p, t) for t in range(p)] for k in range(p) if (k * k + 1) % p == 0]
            for x in range(p):
                for y in range(p):
                    on = [i for i, l in enumerate(kept) if (x, y) in l]
                    X, Y = cx + s * (x - (p - 1) / 2), 50 - s * (y - (p - 1) / 2)
                    f.dot(X, Y, "a" if 0 in on else "b" if on else "c")
            f.text(cx, 110, f"_p_ = {p}", size=13)

if reading("dev.grp.series.jordan-holder.two-routes-down"):
    with Fig("classes", 132) as f:
        for i, n in enumerate((1, 12, 12, 15, 20)):
            y = 14 + 26 * i
            f.text(18, y + 5, str(n), size=13)
            for k in range(n): f.dot(38 + 11 * k, y, "b" if n == 1 else "a")
