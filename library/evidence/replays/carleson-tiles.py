"""Numerical tests of statements used in the proof of Carleson's theorem and of Kolmogorov's. Tests, not proofs."""
import math
import random
import sys
from fractions import Fraction

import numpy as np

random.seed(19)
rng = np.random.default_rng(19)
bad = 0


def check(name, ok, note=""):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + name + (" " + note if note else ""))


def hat(z):
    """A smooth bump on [-1/10, 1/10]."""
    y = 1 - (10 * np.asarray(z, float)) ** 2
    out = np.zeros_like(y)
    out[y > 0] = np.exp(-1 / y[y > 0])
    return out


# 1. One scale of the grid, averaged over its positions in frequency (ana.tiles.average.proof, steps 4 and 5).
def mu(tau, n=4000):
    v = 0.25 + 0.5 * (np.arange(n) + 0.5) / n
    return 0.5 * np.mean(hat(tau + v) ** 2)


worst = 0.0
for _ in range(20):
    k, kappa, a = random.randint(-3, 3), random.random(), random.uniform(-5, 5)
    zeta = a - 2.0 ** (k + kappa) * random.uniform(0.1, 0.9)
    big = 2.0 ** 5
    etap = big * (np.arange(200000) + 0.5) / 200000
    X = 2 ** -kappa * a - etap
    b = np.floor(X / 2.0 ** k) * 2.0 ** k
    right = X - b >= 2.0 ** (k - 1)
    lam = 2 ** kappa * (b + 2.0 ** (k - 2) + etap)
    mean = np.mean(np.where(right, hat((zeta - lam) / 2 ** (k + kappa)) ** 2, 0))
    worst = max(worst, abs(mean - mu((zeta - a) / 2 ** (k + kappa))))
check("mean over the grid is mu", worst < 2e-3 * mu(-0.5), f"largest error {worst:.1e}, mu(-1/2) = {mu(-0.5):.4f}")

r = np.linspace(-6, 6, 2401)
values = []
for dist in (0.3, 1.0, 1.7, 5.0):
    total = np.array([mu(-dist * 2.0 ** -t, 800) for t in np.linspace(-9, 9, 3601)]).sum() * (18 / 3600)
    values.append(total)
check("mean over the scales does not depend on the distance", max(values) - min(values) < 1e-3 * values[0],
      " ".join(f"{v:.6f}" for v in values))


# 2. Tiles, trees and the order of the choice (ana.tiles.size.proof, steps 1 to 3).
class Tile:
    def __init__(self, k, j, m):
        # I = [j, j+1) 2^k, omega = [m, m+1) 2^-k
        self.k, self.j, self.m = k, j, m
        u = Fraction(2) ** k
        self.I = (j * u, (j + 1) * u)
        self.w = (m / u, (m + 1) / u)
        self.w1 = (m / u, (2 * m + 1) / (2 * u))
        self.w2 = ((2 * m + 1) / (2 * u), (m + 1) / u)


def inside(a, b):
    return b[0] <= a[0] and a[1] <= b[1]


def meet(a, b):
    return a[0] < b[1] and b[0] < a[1]


def below(s, t):
    return inside(s.I, t.I) and inside(t.w, s.w)


grid = [Tile(k, j, m) for k in range(5) for j in range(2 ** (4 - k)) for m in range(2 ** k * 2)]
pairs = later = 0
fine = True
for trial in range(60):
    S = random.sample(grid, 60)
    a2 = {s: random.random() ** 4 * float(s.I[1] - s.I[0]) for s in S}

    def best(R):
        out = None
        for t in grid:
            T = [s for s in R if below(s, t) and inside(t.w2, s.w2)]
            if sum(a2[s] for s in T) > level * float(t.I[1] - t.I[0]):
                if out is None or t.w2[0] < out[1].w2[0]:
                    out = (T, t)
        return out

    level, R, chosen = 0.15, list(S), []
    while (c := best(R)) is not None:
        chosen.append(c)
        R = [s for s in R if not below(s, c[1])]
    for i, (Ti, ti) in enumerate(chosen):
        for s in Ti:
            hit = [(j, u) for j, (Tj, _) in enumerate(chosen) for u in Tj if u is not s and inside(s.w, u.w1)]
            pairs += len(hit)
            for j, u in hit:
                later += j > i
                fine &= j > i and not meet(u.I, ti.I)
            for x in range(len(hit)):
                for y in range(x):
                    fine &= not meet(hit[x][1].I, hit[y][1].I)
check("disturbing tiles come later, outside of the top, and are disjoint", fine and pairs > 0, f"{pairs} pairs")

fine = True
for t in grid:
    T = [s for s in grid if below(s, t) and inside(t.w2, s.w2)]
    z = (t.w2[0] + t.w2[1]) / 2
    for s in T:
        L = s.w[1] - s.w[0]
        c = (s.w1[0] + s.w1[1]) / 2
        fine &= Fraction(15, 100) * L <= z - c - L / 10 and z - c + L / 10 <= Fraction(85, 100) * L
        fine &= all(s.k == u.k or not meet(s.w1, u.w1) for u in T)
check("upper trees: packets of different scales are orthogonal, distance to the top frequency", fine)


# 3. Kolmogorov's sums (ana.fourier-mean.kolmogorov.proof, step 3).
for n in (3, 5):
    pts = (np.arange(n) + rng.random(n)) / n
    M = np.arange(400000 if n == 5 else 100000)
    low = math.inf
    for x in rng.random(12):
        y = x - pts
        total = np.zeros(len(M))
        for yj in y:
            total += np.sin((2 * M + 1) * np.pi * yj) / np.sin(np.pi * yj)
        low = min(low, total.max() / n / (math.log(n) / (3 * math.pi)))
    check(f"largest partial sum of {n} masses", low >= 1, f"at least {low:.1f} times ln n / 3 pi")


# 4. The logarithm on short arcs (ana.fourier-mean.null-sets.proof, steps 1 and 2).
centres, lengths = np.array([0.13, 0.42, 0.77]), np.array([4e-4, 1e-4, 2e-4])
delta = lengths.sum()
N = 2 ** 20
x = np.arange(N) / N
z = np.exp(2j * np.pi * x)
Q = sum(l / delta / (1 - z / ((1 + l) * np.exp(2j * np.pi * c))) for c, l in zip(centres, lengths))
on = np.any([np.abs(x - c) < l / 2 for c, l in zip(centres, lengths)], axis=0)
check("real part of Q", Q.real.min() > 0.5 and Q.real[on].min() >= 1 / (50 * delta),
      f"on the arcs at least {Q.real[on].min():.0f}, bound {1 / (50 * delta):.0f}")
c = np.fft.fft(np.log(Q)) / N
d = 60000
half = np.zeros(N, complex)
half[1:d + 1] = c[1:d + 1]
G = np.fft.ifft(half) * N
v = (G - G.conj()) / 2j / 2
check("a bounded polynomial with a large partial sum",
      np.abs(v).max() <= 1 and np.abs(G[on]).min() / 4 >= math.log(1 / (50 * delta)) / 4 - 1,
      f"largest value {np.abs(v).max():.2f}, partial sum on the arcs at least {np.abs(G[on]).min() / 4:.2f}")

# 5. The powers of two (x.ana.fourier-mean.powers-of-two.solution, step 2).
top = max(sum(n * n / 4 ** k for k in range(60) if 2 ** k >= n) for n in range(1, 3000))
check("inner sum over the powers of two", top <= 4 / 3 + 1e-12, f"largest {top:.4f}")
sys.exit(bool(bad))
