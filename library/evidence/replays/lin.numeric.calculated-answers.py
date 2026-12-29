"""The experiments of the inquiry `numerics`: every number that its readings report from a machine.

Run:  python3 library/evidence/replays/lin.numeric.calculated-answers.py
Arithmetic: `decimal` with three digits (round half even) where the text says three digits,
otherwise IEEE double precision (binary64). The programs are written out here; NumPy is used for
arrays, for condition numbers and for the symmetric eigenvalue routine. Random numbers have fixed seeds.
The result is printed as JSON and kept beside this file.
"""
import json
import math
import platform
from decimal import Decimal as D, getcontext, ROUND_HALF_EVEN
from fractions import Fraction

import numpy as np

out = {"python": platform.python_version(), "numpy": np.__version__}


def three():
    getcontext().prec, getcontext().rounding = 3, ROUND_HALF_EVEN


def solve_upper(R, c):
    n = len(c)
    y = np.zeros(n)
    for i in range(n - 1, -1, -1):
        s = c[i]
        for j in range(i + 1, n):
            s -= R[i, j] * y[j]
        y[i] = s / R[i, i]
    return y


def eliminate(A, b):
    """Elimination; in each column the first row with the largest entry becomes the pivot row."""
    A, b, n, swaps = A.copy(), b.copy(), len(b), 0
    for k in range(n):
        p = k + int(np.argmax(abs(A[k:, k])))
        if p != k:
            A[[k, p]], b[[k, p]], swaps = A[[p, k]], b[[p, k]], swaps + 1
        for i in range(k + 1, n):
            f = A[i, k] / A[k, k]
            A[i, k:] -= f * A[k, k:]
            b[i] -= f * b[k]
            A[i, k] = 0
    return solve_upper(A, b), abs(A).max(), swaps


def rotations(A, b):
    A, b, n = A.copy(), b.copy(), len(b)
    for p in range(n):
        for q in range(p + 1, n):
            x, y = A[p, p], A[q, p]
            if x == 0 and y == 0:
                continue
            r = math.sqrt(x * x + y * y)
            c, s = x / r, y / r
            A[p], A[q] = c * A[p] + s * A[q], c * A[q] - s * A[p]
            b[p], b[q] = c * b[p] + s * b[q], c * b[q] - s * b[p]
            A[q, p] = 0
    return solve_upper(A, b)


T = np.array([[1, .99], [.99, 1]])

# 1. Three digits
three()
l = D(1) / D("0.0001")
u, c = 1 - l * 1, 2 - l * 1
y = c / u
first = [str((1 - y) / D("0.0001")), str(y)]
l = D("0.0001") / 1
u, c = 1 - l * 1, 1 - l * 2
y = c / u
out["small pivot, three digits"] = {"as given (x, y)": first, "exchanged (x, y)": [str(2 - y), str(y)]}

a, b = D(1), D("0.99")
r = (a * a + b * b).sqrt()
c, s = a / r, b / r
R11, R12, R22 = c * a + s * b, c * b + s * a, c * a - s * b
e1, e2 = c * D("1.99") + s * D("1.99"), c * D("1.99") - s * D("1.99")
y = e2 / R22
x = (e1 - R12 * y) / R11
getcontext().prec = 30
out["two lines by a rotation, three digits"] = {
    "r c s": [str(r), str(c), str(s)], "triangle": [str(R11), str(R12), str(R22)], "right side": [str(e1), str(e2)],
    "answer": [str(x), str(y)], "residual": [str(D("1.99") - x - b * y), str(D("1.99") - b * x - y)]}
three()
out["A^T A of the two lines, three digits"] = [str(1 * D(1) + b * b), str(b + b)]

# 2. Double precision: the matrix whose last column doubles
rows = []
for n in (10, 20, 30, 40, 50, 60):
    W = np.eye(n) - np.tril(np.ones((n, n)), -1)
    W[:, -1] = 1
    x = np.random.default_rng(1).standard_normal(n)
    y, big, swaps = eliminate(W, W @ x)
    z = rotations(W, W @ x)
    rows.append({"n": n, "condition": round(float(np.linalg.cond(W)), 2), "largest entry": big, "swaps": swaps,
                 "relative error, elimination": float(np.linalg.norm(y - x) / np.linalg.norm(x)),
                 "relative error, rotations": float(np.linalg.norm(z - x) / np.linalg.norm(x))})
out["doubling matrix"] = rows
z = rotations(T, np.array([1.99, 1.99]))
out["two lines by a rotation, double"] = {"answer": z.tolist(), "relative error": float(np.linalg.norm(z - 1) / math.sqrt(2))}

# 3. Repeated corrections for the two lines, from (0, 0) to (0, 2)
goal, rhs = np.array([0., 2.]), np.array([1.98, 2.])
rounds = {}
for name in ("Jacobi", "Gauss-Seidel"):
    x, k = np.zeros(2), 0
    while abs(x - goal).max() > 1e-3:
        x0 = 1.98 - .99 * x[1]
        x = np.array([x0, 2 - .99 * (x0 if name == "Gauss-Seidel" else x[0])])
        k += 1
    rounds[name] = k
out["rounds until the largest error is at most 0.001"] = rounds


# 4. Downhill
def f_norm(A, v):
    return math.sqrt(v @ (A @ v))


def descend(A, b, x, goal, tol, kind):
    """steps until the A-norm of the error is at most tol times the first one"""
    L = float(np.linalg.eigvalsh(A)[-1])
    e0, k = f_norm(A, x - goal), 0
    r = b - A @ x
    p, path = r.copy(), [x.copy()]
    while f_norm(A, x - goal) > tol * e0 and k < 10 ** 6:
        if kind == "fixed":
            x = x + (b - A @ x) / L
        elif kind == "steepest":
            r = b - A @ x
            x = x + (r @ r) / (r @ (A @ r)) * r
        else:
            Ap = A @ p
            al = (r @ r) / (p @ Ap)
            x = x + al * p
            new = r - al * Ap
            p = new + (new @ new) / (r @ r) * p
            r = new
        k += 1
        path.append(x.copy())
    return k, path


res = {}
for kind in ("fixed", "steepest", "conjugate"):
    res[kind] = descend(T, rhs, np.zeros(2), goal, 1e-3, kind)[0]
out["two lines, start (0,0), steps until the A-norm of the error has fallen to a thousandth"] = res
start = np.array([1 / .01 * 1., 1 / 1.99 * 1.])   # in the axes of the bowl: x.ana.optimisation.zigzag
B = np.diag([.01, 1.99])
res = {}
for kind in ("fixed", "steepest", "conjugate"):
    res[kind] = descend(B, np.zeros(2), start, np.zeros(2), 1e-3, kind)[0]
out["the same bowl from its worst start for steepest descent"] = res

n = 100
S = 2 * np.eye(n) - np.eye(n, k=1) - np.eye(n, k=-1)
x = np.random.default_rng(1).standard_normal(n)
res = {"condition": round(float(np.linalg.cond(S)), 1)}
for kind in ("fixed", "conjugate"):
    res[kind] = descend(S, S @ x, np.zeros(n), x, 1e-6, kind)[0]
out["chain of 100 unknowns, steps to a millionth in the A-norm"] = res

lam = np.logspace(0, 8, 12)
A, one = np.diag(lam), np.ones(12)
x, r, res = np.zeros(12), lam.copy(), {}
p = r.copy()
for k in range(1, 41):
    Ap = A @ p
    al = (r @ r) / (p @ Ap)
    x, new = x + al * p, r - al * Ap
    p, r = new + (new @ new) / (r @ r) * p, new
    if k in (6, 12, 18, 24, 31, 40):
        res[k] = f_norm(A, x - one) / f_norm(A, one)
out["twelve eigenvalues from 1 to 10^8, relative A-norm of the error after k steps"] = res

# 5. Eigenvalues
v = np.array([1., 0.])
steps = []
for k in range(4):
    w = rotations(T, v)
    steps.append({"solution": w.tolist(), "quotient of its entries": w[1] / w[0]})
    v = w / np.linalg.norm(w)
out["solving with the two lines again and again from (1,0)"] = steps

rng = np.random.default_rng(1)
Q = np.linalg.qr(rng.standard_normal((20, 20)))[0]
M = Q @ np.diag(np.arange(1., 21)) @ Q.T
M = (M + M.T) / 2
out["symmetric matrix with the eigenvalues 1..20, largest error of the eigenvalues"] = float(
    abs(np.linalg.eigvalsh(M) - np.arange(1, 21)).max())
coef = [Fraction(1)]
for k in range(1, 21):
    coef = [a - k * b for a, b in zip(coef + [Fraction(0)], [Fraction(0)] + coef)]
out["coefficient of x^19"] = int(coef[1])
rates = {}
for z in (1, 5, 10, 14, 15, 16, 20):
    dp = math.prod(z - j for j in range(1, 21) if j != z)
    rates[z] = float(Fraction(z ** 19, abs(dp)))
out["rate at which the zero z moves when the coefficient of x^19 changes"] = rates
roots = np.roots([float(c) for c in coef])
out["zeros found from the rounded coefficients"] = sorted([round(float(z.real), 4) for z in roots])


def exact_zero(p, lo, hi):
    """A zero of the polynomial between two points where its signs differ, by bisection in exact fractions."""
    def value(t):
        s = Fraction(0)
        for a in p:
            s = s * t + a
        return s
    below = value(lo) > 0
    assert (value(hi) > 0) != below
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if (value(mid) > 0) == below else (lo, mid)
    return float(lo)


rounded = [Fraction(float(c)) for c in coef]
out["true zeros 13, 14, 15 of the polynomial with the rounded coefficients"] = [
    round(exact_zero(rounded, z - Fraction(1, 2), z + Fraction(1, 2)), 5) for z in (13, 14, 15)]

A = np.array([[2., 1.], [1., 2.]])
hist = [A.tolist()]
for k in range(4):
    c, s = A[0, 0] / math.hypot(A[0, 0], A[1, 0]), A[1, 0] / math.hypot(A[0, 0], A[1, 0])
    G = np.array([[c, s], [-s, c]])
    A = G @ A @ G.T
    hist.append(np.round(A, 5).tolist())
out["repeated factorisation of (2 1; 1 2)"] = hist

print(json.dumps(out, indent=1))
