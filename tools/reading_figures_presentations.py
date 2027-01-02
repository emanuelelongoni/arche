"""Draw the figures of the readings on presentations of groups. Every position that states something is computed.

    python3 tools/reading_figures_presentations.py
"""
import math

import drill_figures as df
from reading_figures_pieces import curve, dashed, disc, reading, ring

Fig, n1 = df.Fig, df.n1

# ---------------------------------------------------------------- Is a group known when the rules for its generators are known?
reading("dev.grp.free.von-dyck.two-short-rules")

with Fig("images", 176) as f:
    f.box(24, 14, 112, 62); f.text(80, 40, "six elements"); f.text(80, 60, "_e_, _a_, _a_², _b_, _ab_, _a_²_b_", size=11.5)
    f.box(150, 68, 88, 46); f.text(194, 96, "_e_, _b_")
    f.box(92, 130, 52, 36, r=14); f.text(118, 153, "_e_")
    f.arrow(136, 54, 156, 70, 0, cut=(3, 0)); f.arrow(82, 76, 106, 130, 0, cut=(4, 3)); f.arrow(172, 114, 144, 140, 0, cut=(4, 3))

# ---------------------------------------------------------------- What did Hamilton's line leave open?
reading("dev.grp.obey.hamilton.lost-minus-one")

with Fig("jaws", 142) as f:
    X = lambda k: 20 + 27 * k
    f.line(X(0), 72, X(8), 72, "h")
    for k in range(9):
        f.line(X(k), 68, X(k), 76, "h")
        if k in (0, 4, 8):
            f.text(X(k), 92, str(k))
    f.box(X(0), 28, X(8) - X(0), 14, "wash", 7); f.line(X(8), 22, X(8), 64)
    f.text(X(0), 18, "at most 8, by calculation", "start", 12)
    f.box(X(0), 104, X(4) - X(0), 10, "wash", 5); f.box(X(0), 122, X(8) - X(0), 10, "wash", 5)
    f.text(X(4) + 6, 113, "_C_₂ × _C_₂", "start", 11); f.dot(X(4), 109, "b", 3.6); f.dot(X(8), 127, "a", 3.6); f.text(X(4), 131, "_Q_₈", size=10)

with Fig("mirrors", 196) as f:
    cx, cy, r = 128, 102, 74
    at = lambda t, s=r: (cx + s * math.sin(t), cy - s * math.cos(t))
    P = [at(2 * math.pi * i / 5) for i in range(5)]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in P) + "Z", "h")
    for t, name in ((0, "_u_"), (math.pi / 5, "_v_")):
        f.line(*at(t, 88), *at(t + math.pi, 88)); f.text(*at(t + .1, 92), name)
    a, b = at(0, 34), at(math.pi / 5, 34)
    f.path(f"M{n1(a[0])} {n1(a[1])}A34 34 0 0 1 {n1(b[0])} {n1(b[1])}")
    f.text(*at(math.pi / 10, 50), "36°", size=11)
    for p in P:
        f.dot(*p)

# ---------------------------------------------------------------- When does a table of cosets come to an end?
reading("dev.grp.presentations.table.twelve-rows")

A = {1: 2, 2: 1, 3: 4, 4: 3, 5: 6, 6: 5, 7: 8, 8: 7, 9: 10, 10: 9, 11: 12, 12: 11}
B = {1: 3, 3: 2, 2: 1, 4: 5, 5: 7, 7: 4, 6: 8, 8: 9, 9: 6, 10: 11, 11: 12, 12: 10}
for s in A:  # the three rules hold in the table, and ab leads from 1 to 1
    x = s
    for _ in range(5):
        x = B[A[x]]
    assert x == s == A[A[s]] == B[B[B[s]]]
assert B[A[1]] == 1
with Fig("icosa", 156) as f:
    at = {1: (28, 44), 2: (28, 112), 3: (58, 78), 4: (88, 78), 5: (116, 44), 7: (116, 112), 6: (148, 44), 8: (148, 112), 9: (176, 78), 10: (202, 78), 11: (228, 44), 12: (228, 112)}
    for t in ((1, 3, 2), (4, 5, 7), (6, 8, 9), (10, 11, 12)):
        assert B[t[0]] == t[1] and B[t[1]] == t[2]
        f.path("M" + "L".join(f"{at[i][0]} {at[i][1]}" for i in t) + "Z", "wash")
    for s, t in A.items():
        if s < t:
            (x, y), (u, v) = at[s], at[t]
            bow = {1: -26, 11: 26}.get(s)
            f.path(f"M{x} {y}C{x + bow} {y + 12} {u + bow} {v - 12} {u} {v}" if bow else f"M{x} {y}L{u} {v}", "l")
    for s, (x, y) in at.items():
        f.dot(x, y, "a", 3.8)
        f.text(x, y + (-9 if y < 100 else 18), str(s), size=12)

with Fig("walk", 78) as f:
    X = lambda k: 16 + 24.8 * (k - 1)
    for k in range(1, 11):
        if k < 10:
            f.line(X(k), 38, X(k + 1), 38); f.text((X(k) + X(k + 1)) / 2, 26, f"_s_{'₁₂₃₄₅₆₇₈₉'[k - 1]}", size=11)
        f.text(X(k), 62, "_K_" + ("₁₂₃₄₅₆₇₈₉"[k - 1] if k < 10 else "₁₀"), size=11)
    for k in range(1, 11):
        f.dot(X(k), 38, "a", 4)

# ---------------------------------------------------------------- If a, b and ab have finite order, must the group be finite?
reading("dev.grp.obey.three-orders.one-number")

turn = lambda c, t: (lambda z: c + (z - c) * complex(math.cos(t), math.sin(t)))
with Fig("turns", 176) as f:
    p, q = complex(0, 0), complex(1, 0)
    a, a1, b, b1 = turn(p, math.pi), turn(p, -math.pi), turn(q, 2 * math.pi / 3), turn(q, -2 * math.pi / 3)
    go = lambda z: a(b(a1(b1(z))))
    d = go(0j) - 0j
    assert all(abs(go(z) - z - d) < 1e-12 for z in (1 + 2j, 3j, -2 + 1j)) and abs(d) > 1
    S = 20
    pts = [complex(x, y) for x, y in ((0, 0), (1, 0), (-1.2, .9), (1.6, 1.1))]
    mx, my = 168, 128
    at = lambda z: (mx + S * z.real, my - S * z.imag)
    for z in pts:
        f.arrow(*at(z), *at(z + d), 0, "h", cut=(6, 1)); f.dot(*at(z), "c", 3)
    f.dot(*at(p)); f.dot(*at(q), "b")
    f.text(at(p)[0] - 10, at(p)[1] + 16, "_P_"); f.text(at(q)[0] + 10, at(q)[1] + 16, "_Q_")

with Fig("triangles", 140) as f:
    X = lambda t: 22 + 53 * (t + 1)
    f.line(X(-1.2), 96, X(3.25), 96, "h")
    dashed(f, X(2), 16, X(2), 104)
    for n in range(2, 13):
        t = 4 * math.cos(math.pi / n) ** 2 - 1
        f.dot(X(t), 96, "a" if t < 2 - 1e-9 else "c" if abs(t - 2) < 1e-9 else "b", 4 if n < 9 else 2.6)
        if n < 8:
            f.text(X(t) + (-3 if n == 6 else 4 if n == 7 else 0), 82 if n % 2 else 116, f"{n}", size=11)
    f.text(X(-1), 134, "_n_ = 2, 3, 4, …", "start", 11)
    tri = [(-.5, .3), (.5, .3), (0, -.57)]
    for c, bow in ((X(.35), .16), (X(2), 0), (X(2.98), -.12)):
        s, y = 40, 44
        d = ""
        for i in range(3):
            (x0, y0), (x1, y1) = tri[i], tri[(i + 1) % 3]
            m = ((x0 + x1) / 2, (y0 + y1) / 2); l = math.hypot(*m) or 1
            k = 2 * bow / l
            mx, my = m[0] * (1 + k), m[1] * (1 + k)
            d += (f"M{n1(c + s * x0)} {n1(y + s * y0)}" if i == 0 else "") + f"Q{n1(c + s * mx)} {n1(y + s * my)} {n1(c + s * x1)} {n1(y + s * y1)}"
        f.path(d + "Z", "wash"); f.path(d + "Z", "l", ' fill="none"')

# ---------------------------------------------------------------- How much does one see if the order of the letters no longer matters?
reading("dev.grp.obey.shadowless.two-hidden-relations")

with Fig("paper", 214) as f:
    S, ox, oy = 25, 62, 38
    at = lambda x, y: (ox + S * x, oy - S * y)
    u, v = (1, -2), (3, -4)
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in (at(0, 0), at(*u), at(u[0] + v[0], u[1] + v[1]), at(*v))) + "Z", "wash")
    det = u[0] * v[1] - u[1] * v[0]
    assert abs(det) == 2
    zero = lambda x, y: (x * v[1] - y * v[0]) % det == 0 and (y * u[0] - x * u[1]) % det == 0
    for x in range(-2, 8):
        for y in range(-7, 2):
            f.dot(*at(x, y), "a" if zero(x, y) else "h", 4 if zero(x, y) else 2.4)
    f.arrow(*at(0, 0), *at(*u), 0, cut=(5, 5)); f.arrow(*at(0, 0), *at(*v), 0, cut=(5, 5))
    f.text(at(*u)[0] - 14, at(*u)[1] + 14, "(1, −2)", "end", 11); f.text(at(*v)[0] + 9, at(*v)[1] - 7, "(3, −4)", "start", 11)

# ---------------------------------------------------------------- When do two lists of rules describe the same group?
reading("dev.grp.free.tietze.over-the-pass")

with Fig("pass", 172) as f:
    f.box(58, 12, 140, 50); f.text(128, 33, "_X_, _Y_ | _R_, _S_,"); f.text(128, 52, "_y_ = _w_, _x_ = _v_", size=12)
    f.box(12, 116, 88, 40); f.text(56, 141, "_X_ | _R_"); f.box(156, 116, 88, 40); f.text(200, 141, "_Y_ | _S_")
    f.arrow(60, 116, 98, 62, 0, cut=(4, 3)); f.arrow(158, 62, 196, 116, 0, cut=(3, 4))
    f.text(70, 88, "add", "end", 12); f.text(190, 88, "leave out", "start", 12)

with Fig("counts", 176) as f:
    X, Y = lambda k: 58 + 24 * (k - 3) / 2 * 1.0 + 0, lambda n: 24 + 16 * (n - 1) / 2
    ks, ns = range(3, 18, 2), range(1, 18, 2)
    for k in ks:
        f.text(X(k), 172, str(k), size=11)
    for n in ns:
        f.text(34, Y(n) + 4, str(n), "end", 11)
        for k in ks:
            f.dot(X(k), Y(n), "a" if n % k == 0 else "h", 4.4 if n % k == 0 else 1.8)
    f.text(20, 12, "_n_"); f.text(246, 172, "_k_")

# ---------------------------------------------------------------- Does a group always need only finitely many rules?
reading("dev.grp.obey.lamps.million-rules")

lit, here = set(), 0
for c in "a" + "tt" + "a" + "TTT" + "a":
    if c == "a":
        lit ^= {here}
    else:
        here += 1 if c == "t" else -1
assert lit == {0, 2, -1} and here == -1
with Fig("street", 112) as f:
    X = lambda i: 128 + 32 * i
    f.line(6, 74, 250, 74, "h")
    for i in range(-3, 4):
        f.line(X(i), 74, X(i), 42, "h")
        if i in lit:
            disc(f, X(i), 34, 13); f.dot(X(i), 34, "a", 6)
        else:
            ring(f, X(i), 34, 6)
        f.text(X(i), 104, str(i).replace("-", "−"), size=12)
    f.path(f"M{X(here) - 6} 88L{X(here)} 78L{X(here) + 6} 88Z", "wash"); f.path(f"M{X(here) - 6} 88L{X(here)} 78L{X(here) + 6} 88Z", "l")

with Fig("false", 190) as f:
    m, k = 3, 2
    X = lambda i: 24 + 34.5 * i
    swap = {"12": (1, 0, 2), "23": (0, 2, 1), None: (0, 1, 2)}
    for y, s in ((14, 0), (94, k)):
        for i in range(7):
            what = "12" if i == s else "23" if i == m + s else None
            if what:
                f.box(X(i) - 15, y - 6, 30, 70, "wash", 8)
            for a, b in enumerate(swap[what]):
                x, u = X(i) + 9 * (a - 1), X(i) + 9 * (b - 1)
                f.path(f"M{n1(x)} {y}V{y + 8}L{n1(u)} {y + 50}V{y + 58}", "l" if a != b else "h")
    for i in range(7):
        f.text(X(i), 178, {0: "0", m: "_m_", k: "_k_", m + k: "_m_+_k_"}.get(i, "·"), size=12)

# ---------------------------------------------------------------- Can a few harmless rules leave a group that no finite group can show?
reading("dev.grp.free.higman-relations-no-finite-quotients.four-in-a-circle")

SPOT = {"a": (78, 34), "b": (178, 34), "c": (178, 134), "d": (78, 134)}
with Fig("circle", 168) as f:
    for x, y, bend in (("a", "b", -14), ("b", "c", -14), ("c", "d", -14), ("d", "a", -14)):
        f.arrow(*SPOT[x], *SPOT[y], bend, cut=(18, 18))
    for s, (x, y) in SPOT.items():
        disc(f, x, y, 15); f.text(x, y + 5, f"_{s}_")

with Fig("descent", 188) as f:
    X, Y = lambda p: 26 + 4.9 * p, lambda q: 160 - 3.4 * q
    f.line(X(0), Y(0), X(45), Y(0), "h"); f.line(X(0), Y(0), X(0), Y(44), "h")
    dashed(f, X(0), Y(0), X(43), Y(43), "h")
    for p in range(3, 44, 2):
        if any(p % d == 0 for d in range(3, p, 2)):
            continue
        r = next(r for r in range(1, p) if pow(2, r, p) == 1)
        q = next(d for d in range(2, r + 1) if r % d == 0)
        assert q < p
        f.dot(X(p), Y(q), "a", 3.8)
        if p in (3, 7, 23, 31, 43) or p == 47:
            f.text(X(p), 178, str(p), size=11)
    for q in (2, 11):
        f.text(20, Y(q) + 4, str(q), "end", 11)

with Fig("halves", 172) as f:
    L, R = {"a": (86, 26), "c": (86, 146), "b": (30, 86)}, {"a": (170, 26), "c": (170, 146), "d": (226, 86)}
    for S, ways in ((L, (("a", "b"), ("b", "c"))), (R, (("c", "d"), ("d", "a")))):
        for x, y in ways:
            f.arrow(*S[x], *S[y], 0, cut=(18, 18))
        for s, (x, y) in S.items():
            disc(f, x, y, 15); f.text(x, y + 5, f"_{s}_")
    for s in "ac":
        dashed(f, L[s][0] + 18, L[s][1], R[s][0] - 18, R[s][1], "h")
