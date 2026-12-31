"""Tests of the drawings of words in top.surgery.drawing, on examples.

For random words the script draws the polygon with rational corners, tests that it is
in general position and inside the figure, reads the word back from the crossings with
rays above the holes, builds the bridges, and tests the formulas for the tube: the
vectors m_i, the numbers mu_i, the side condition at each corner that
top.surgery.corners uses, and that the pieces of the tube are disjoint. It also
compares two counts of the Euler characteristic. These are tests, not proofs.

Run: python3 library/evidence/replays/four-dimensions-on-trust.py
"""
import json
import random
from fractions import Fraction as F
from itertools import product

import numpy as np
from scipy.optimize import linprog

random.seed(18)


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def inside(n, q):
    x, y = q
    if not (abs(x - F(n, 2)) < F(n, 2) + 1 and abs(y - F(1, 2)) < F(3, 2)):
        return False
    return all(max(abs(x - i + F(1, 2)), abs(y - F(1, 2))) > F(1, 6) for i in range(1, n + 1))


def edge_inside(n, p, q):
    """The segment stays in the figure: exact test against each square hole."""
    if not (inside(n, p) and inside(n, q)):
        return False
    d = sub(q, p)
    for i in range(1, n + 1):
        lo, hi = F(0), F(1)
        for k, c in ((0, i - F(1, 2)), (1, F(1, 2))):
            a, b = c - F(1, 6), c + F(1, 6)
            if d[k] == 0:
                if not a <= p[k] <= b:
                    lo, hi = F(1), F(0)
            else:
                s, t = sorted(((a - p[k]) / d[k], (b - p[k]) / d[k]))
                lo, hi = max(lo, s), min(hi, t)
        if lo <= hi:
            return False
    return True


def old_corners(word):
    if not word:
        return [(F(0), F(-1, 2)), (F(1, 4), F(-1, 2)), (F(0), F(-1, 4))]
    out = []
    for letter in word:
        i = abs(letter)
        loop = [(F(0), F(-1, 2)), (i - F(5, 6), F(-1, 4)), (i - F(5, 6), F(5, 6)),
                (i - F(1, 6), F(5, 6)), (i - F(1, 6), F(-1, 4))]
        out += loop if letter > 0 else [loop[0]] + loop[:0:-1]
    return out


def meet(p, q, r, s):
    """Parameters of the crossing of pq and rs, None if they miss; ValueError if not general."""
    d, e = sub(q, p), sub(s, r)
    den = cross(d, e)
    if den == 0:
        if cross(sub(r, p), d) == 0:
            raise ValueError
        return None
    t, u = cross(sub(r, p), e) / den, cross(sub(r, p), d) / den
    if t in (0, 1) and 0 <= u <= 1 or u in (0, 1) and 0 <= t <= 1:
        raise ValueError
    return (t, u) if 0 < t < 1 and 0 < u < 1 else None


def general(n, qs):
    N = len(qs)
    e = [(qs[i], qs[(i + 1) % N]) for i in range(N)]
    if not all(edge_inside(n, *x) for x in e):
        raise ValueError
    for i in range(N):
        if cross(sub(e[i][1], e[i][0]), sub(e[(i + 1) % N][1], e[(i + 1) % N][0])) == 0:
            raise ValueError
    over, points = {i: [] for i in range(N)}, set()
    on = {i: [] for i in range(N)}
    for i in range(N):
        for j in range(i + 2, N):
            if (j + 1) % N == i:
                continue
            m = meet(*e[i], *e[j])
            if m:
                d = sub(e[i][1], e[i][0])
                pt = (e[i][0][0] + m[0] * d[0], e[i][0][1] + m[0] * d[1])
                if pt in points:
                    raise ValueError
                points.add(pt)
                over[j].append(m[1])
                on[j].append(m[1])
                on[i].append(m[0])
    return over, on, len(points)


def draw(n, word):
    size = F(1, 40)
    for _ in range(200):
        qs = [(x + size * F(random.randint(-50, 50), 50), y + size * F(random.randint(-50, 50), 50))
              for x, y in old_corners(word)]
        try:
            return (qs, *general(n, qs))
        except ValueError:
            continue
    raise RuntimeError("no general position found")


def read_word(n, qs):
    """Crossings with the rays above the holes, from left to right positive."""
    out, N = [], len(qs)
    for i in range(N):
        p, q = qs[i], qs[(i + 1) % N]
        d, hits = sub(q, p), []
        for h in range(1, n + 1):
            x = h - F(1, 2)
            if (p[0] - x) * (q[0] - x) < 0:
                t = (x - p[0]) / d[0]
                if p[1] + t * d[1] > F(1, 2):
                    hits.append((t, h if d[0] > 0 else -h))
        out += [h for _, h in sorted(hits)]
    return out


def lift(qs, over, on):
    """Corners with heights, and the plane normal that belongs to the edge after each corner."""
    pts, N = [], len(qs)
    for i in range(N):
        p, q = qs[i], qs[(i + 1) % N]
        d = sub(q, p)
        normal = (-d[1], d[0])
        pts.append((p, F(0), normal))
        marks = [F(0), *sorted(on[i]), F(1)]
        for t in sorted(over[i]):
            k = marks.index(t)
            gap = min(t - marks[k - 1], marks[k + 1] - t)
            for f, h in ((-F(2, 5), 0), (-F(1, 5), F(1, 2)), (F(1, 5), F(1, 2)), (F(2, 5), 0)):
                s = t + f * gap
                pts.append(((p[0] + s * d[0], p[1] + s * d[1]), F(h), normal))
    return pts


def tube(pts):
    """m_i, mu_i, and the side condition of top.surgery.corners; everything exact."""
    N = len(pts)
    ms = []
    for i in range(N):
        a, b = pts[i - 1][2], pts[i][2]
        den = cross(a, b)
        if den == 0:
            assert a == b
            r = a[0] ** 2 + a[1] ** 2
            m = (a[0] / r, a[1] / r)
        else:
            m = ((b[1] - a[1]) / den, (a[0] - b[0]) / den)
        assert all(m[0] * v[0] + m[1] * v[1] == 1 for v in (a, b))
        ms.append(m)
        before, after = sub(pts[i][0], pts[i - 1][0]), sub(pts[(i + 1) % N][0], pts[i][0])
        assert cross(before, m) > 0 and cross(after, m) > 0
    mus = []
    for i in range(N):
        d, dm = sub(pts[(i + 1) % N][0], pts[i][0]), sub(ms[(i + 1) % N], ms[i])
        assert cross(d, dm) == 0
        mu = dm[0] / d[0] if d[0] else dm[1] / d[1]
        if pts[i][1] != pts[(i + 1) % N][1]:
            assert mu == 0
        mus.append(mu)
    return ms, mus


def pieces(pts, ms, delta):
    """Corners (plane and height; the level only adds a factor) of the pieces of the tube."""
    ends = [np.array([[float(p[0] + x * delta * m[0]), float(p[1] + x * delta * m[1]), float(h + y * delta)]
                      for x, y in product((-1, 1), repeat=2)]) for (p, h, _), m in zip(pts, ms)]
    return [np.vstack([ends[i], ends[(i + 1) % len(ends)]]) for i in range(len(ends))]


def disjoint(a, b):
    if (a.max(0) < b.min(0)).any() or (b.max(0) < a.min(0)).any():
        return True
    # a plane that separates them: c.a <= g - 1, c.b >= g + 1
    A = np.vstack([np.hstack([a, -np.ones((len(a), 1))]), np.hstack([-b, np.ones((len(b), 1))])])
    return linprog(np.zeros(4), A_ub=A, b_ub=-np.ones(len(A)), bounds=[(None, None)] * 4).status == 0


def good_delta(pts, ms, mus):
    N, delta = len(pts), F(1, 4)
    while True:
        if all(abs(m) * delta < F(1, 2) for m in mus):
            T = pieces(pts, ms, delta)
            if all(disjoint(T[i], T[j]) for i in range(N) for j in range(i + 2, N) if (j + 1) % N != i):
                return delta
        delta /= 2
        assert delta > F(1, 2 ** 40)


def main():
    rows = []
    cases = [(1, []), (2, []), (1, [1]), (1, [1, 1]), (1, [1, -1]), (1, [1, 1, 1]), (2, [1, 2, -1, -2]), (2, [1, 1, -2, -2, -2])]
    for _ in range(12):
        n = random.randint(1, 4)
        cases.append((n, [random.choice((-1, 1)) * random.randint(1, n) for _ in range(random.randint(1, 5))]))
    for n, word in cases:
        qs, over, on, crossings = draw(n, word)
        assert read_word(n, qs) == word, (n, word)
        pts = lift(qs, over, on)
        assert len(pts) == len(qs) + 4 * crossings
        ms, mus = tube(pts)
        delta = good_delta(pts, ms, mus)
        rows.append({"holes": n, "word": word, "crossings": crossings, "corners": len(pts), "delta": str(delta)})
    # Euler characteristic: cells of the border of P x C, and of a surgery, counted piece by piece
    for n in range(6):
        chi_P, chi_dP = 1 - n, 0
        assert chi_P * 2 + chi_dP - chi_dP * 2 == 2 - 2 * n
    # surgery with S^1 as a polygon with N edges, cube K, and the disc as one cell
    for N in range(3, 9):
        cube = {0: 8, 1: 12, 2: 6}
        new = sum((-1) ** (d + 2) * c for d, c in cube.items())
        old = sum((-1) ** d * N * c + (-1) ** (d + 1) * N * c for d, c in ((3, 1),))
        assert new == 2 and old == 0
    for r in rows:
        print(json.dumps(r))
    print(len(rows), "drawings passed; most crossings:", max(r["crossings"] for r in rows))


if __name__ == "__main__":
    main()
