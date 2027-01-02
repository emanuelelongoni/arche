"""Draw the figures of the readings on the symmetries of a group. Positions are computed.

    python3 tools/reading_figures_aut.py [name of a reading, or a part of it]
"""
import math

import drill_figures as df
from reading_figures_alternating import Fig, arc, place, reading


def box(f, x, y, w, h, k="l", fill="none"):
    f.raw(f'<rect class="{k}" x="{df.n1(x)}" y="{df.n1(y)}" width="{df.n1(w)}" height="{df.n1(h)}" rx="4" fill="{fill}"/>')


if reading("dev.grp.self.no-three.exactly-three"):
    with Fig("shear", 128) as f:
        P = {"0": (80, 104), "_u_": (176, 104), "_v_": (80, 30), "_u_ + _v_": (176, 30)}
        for n, (x, y) in P.items():
            f.dot(x, y, "a"); f.text(x + (-16 if x < 100 else 26), y + 5, n)
        arc(f, 86, 30, 170, up=True, flat=.06); arc(f, 170, 34, 86, up=False, flat=.06)

if reading("dev.grp.zoo.q8-automorphisms.names-on-a-cube"):
    with Fig("cube", 164) as f:
        c, s = 62 * math.cos(math.pi / 6), 31
        x, y = 128, 88
        L, R, T, B = (x - c, y - s), (x + c, y - s), (x, y - 62), (x, y + 62)
        l2, r2 = (x - c, y + s), (x + c, y + s)
        for a, b in (((x, y), L), ((x, y), R), ((x, y), B), (L, T), (T, R), (L, l2), (l2, B), (B, r2), (r2, R)): f.line(*a, *b, "l")
        f.text(x - c / 2, y + 22, "_i_"); f.text(x + c / 2, y + 22, "_j_"); f.text(x, y - 27, "_k_")
        q = [(x + 17 * math.cos(math.radians(a)), y - 17 * math.sin(math.radians(a))) for a in (215, 325, 85)]
        f.path("M" + "L".join(f"{df.n1(x + 15 * math.cos(math.radians(a)))} {df.n1(y - 15 * math.sin(math.radians(a)))}" for a in range(215, 425, 6)), "h")
        f.arrow(x + 15 * math.cos(math.radians(412)), y - 15 * math.sin(math.radians(412)), x + 15 * math.cos(math.radians(440)), y - 15 * math.sin(math.radians(440)), 0, cut=(0, 0))

if reading("dev.grp.self.translations.move-from-outside"):
    with Fig("glass", 96) as f:
        import math
        # the angle of each corner, seen from the middle, after no, one, two and three moves; the line is the diagonal at 45 degrees
        for i in range(4):
            cx, cy, R = 34 + 64 * i, 48, 30
            at = [45 + 90 * k for k in range(4)]
            if i >= 1:
                at = [a - 45 for a in at]
            if i >= 2:
                at = [90 - a for a in at]
            if i >= 3:
                at = [a + 45 for a in at]
            spot = lambda a, r=R: (cx + r * math.cos(math.radians(a)), cy - r * math.sin(math.radians(a)))
            old = [spot(45 + 90 * k) for k in range(4)]
            for k in range(4):
                f.line(*old[k], *old[(k + 1) % 4], "h")
            f.line(*spot(45, 40), *spot(225, 40), "x")
            for k in range(4):
                f.line(*spot(at[k]), *spot(at[(k + 1) % 4]), "l")
            f.dot(*spot(at[1]), "a")
    with Fig("star", 124) as f:
        for cx, a in ((66, 1), (190, 2)):
            pts = [place(a * i % 5, 5, cx, 64, 42) for i in range(5)]
            for i in range(5):
                f.line(*pts[i], *pts[(i + 1) % 5], "l")
            for i in range(5):
                f.dot(*pts[i], "a"); X, Y = place(a * i % 5, 5, cx, 64, 55); f.text(X, Y + 5, str(i), size=13)
        f.arrow(116, 64, 140, 64, 0, cut=(0, 0))

if reading("dev.grp.homs.characteristic-in-normal.without-pointing"):
    with Fig("fold", 196) as f:
        P = {"all": (128, 18), "_K_": (62, 66), "turns": (128, 66), "_K_′": (194, 66), "centre": (128, 122), "_e_": (128, 178)}
        refl = {"_s_": (32, 122), "_r_²_s_": (76, 122), "_rs_": (180, 122), "_r_³_s_": (224, 122)}
        lines = [("all", k) for k in ("_K_", "turns", "_K_′")] + [(k, "centre") for k in ("_K_", "turns", "_K_′")] + [("centre", "_e_")]
        for a, b in lines: f.line(*P[a], *P[b], "h")
        for n, p in refl.items():
            f.line(*p, *P["_K_" if p[0] < 128 else "_K_′"], "h"); f.line(*p, *P["_e_"], "h")
        for n, p in {**P, **refl}.items():
            f.dot(*p, "a" if p[0] == 128 else "c")
            f.text(p[0] + (24 if n == "turns" else 27 if n == "centre" else 15 if p[0] >= 128 else -14), p[1] + (-6 if p[1] < 150 else 5), n, size=12)

if reading("dev.grp.self.centreless.when-the-tower-stops"):
    with Fig("tower", 128) as f:
        for r, (nums, eq) in enumerate(((("10", "20", "20"), (0, 1)), (("60", "120", "120"), (0, 1)), (("8", "8", "8"), (0, 0)))):
            y = 14 + 40 * r
            for i, n in enumerate(nums):
                x = 34 + 76 * i
                box(f, x, y - 2, 40, 26); f.text(x + 20, y + 16, n)
                if i:
                    if eq[i - 1]: f.line(x - 30, y + 8, x - 6, y + 8, "l"); f.line(x - 30, y + 13, x - 6, y + 13, "l")
                    else: f.arrow(x - 32, y + 11, x - 4, y + 11, 0, cut=(0, 0))

if reading("dev.grp.self.all-alike.which-numbers"):
    with Fig("beads", 186) as f:
        for r, (n, parts) in enumerate((("_V_₄", (1, 3)), ("_C_₅", (1, 4)), ("_Q_", (1, 1, 6)), ("_C_₂³", (1, 7)), ("_A_₅", (1, 15, 20, 24)))):
            x, y = 62, 20 + 36 * r
            f.text(24, y + 5, n, size=13)
            for k in parts:
                rad = 5 + 2.1 * math.sqrt(k)
                x += rad
                f.raw(f'<circle class="l" cx="{df.n1(x)}" cy="{y}" r="{df.n1(rad)}" fill="none"/>'); f.text(x, y + 4.5, str(k), size=11)
                x += rad + 9

if reading("dev.grp.self.three-quarters.sixty-one-of-eighty"):
    with Fig("overlap", 112) as f:
        x0, w = 18, 220
        q = 61 / 80
        for y, a, b, t in ((26, 0, q, "_S_"), (52, 1 - q, 1, "_x_⁻¹_S_")):
            f.line(x0, y, x0 + w, y, "h"); f.raw(f'<rect class="l" x="{df.n1(x0 + a * w)}" y="{y - 7}" width="{df.n1((b - a) * w)}" height="14" rx="4" fill="none"/>')
            f.text(x0 + (a + b) / 2 * w, y + 5, t, size=12)
        l, r = x0 + (1 - q) * w, x0 + q * w
        f.line(l, 14, l, 78, "h"); f.line(r, 14, r, 78, "h")
        f.line(l, 78, r, 78, "l"); f.text((l + r) / 2, 96, "more than one half", size=13)
