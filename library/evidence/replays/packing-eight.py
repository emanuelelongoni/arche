"""The functions behind the packing bound in eight dimensions, tested with floating point numbers.

A test against slips of sign and factor. It proves nothing. Needs mpmath and takes a minute and a half:
    python3 library/evidence/replays/packing-eight.py
"""
from mpmath import exp, mp, mpc, mpf, pi, quad, sin

mp.dps = 30
TERMS = 60
SECOND = 36 / pi**2


def sigma(k, n):
    return sum(d**k for d in range(1, n + 1) if n % d == 0)


SIGMA = {k: [0] + [sigma(k, n) for n in range(1, 2 * TERMS)] for k in (1, 3, 5)}
R4 = [1] + [8 * sum(d for d in range(1, n + 1) if n % d == 0 and d % 4) for n in range(1, 2 * TERMS)]


def forms(z):
    """E2, E4, E6, U, V, W and Delta at z."""
    p, q = exp(1j * pi * z), exp(2j * pi * z)

    def eisenstein(k, c):
        return 1 + c * sum(SIGMA[k][n] * q**n for n in range(1, TERMS))

    u = 16 * sum(SIGMA[1][n] * p**n for n in range(1, 2 * TERMS, 2))
    v = sum(R4[n] * p**n for n in range(2 * TERMS))
    w = sum((-1) ** n * R4[n] * p**n for n in range(2 * TERMS))
    delta = q
    for n in range(1, TERMS):
        delta *= (1 - q**n) ** 24
    return eisenstein(1, -24), eisenstein(3, 240), eisenstein(5, -504), u, v, w, delta


def small(name, *values, below):
    worst = max(abs(x) for x in values)
    assert worst < below, (name, worst)
    print(f"{name}: at most {float(worst):.1e}")


# The identities between the forms.
z = mpc("0.13", "0.9")
e2, e4, e6, u, v, w, delta = forms(z)
small("identities", u + w - v, e4 - (u * u + u * w + w * w), e6 - (u + v) * (v + w) * (w - u) / 2,
      256 * delta - (u * v * w) ** 2, below=1e-25)

# The derivatives, by a difference quotient.
h = mpf(10) ** -8
up, down = forms(z + h), forms(z - h)
de2, de4, de6, du, dv, dw, _ = [(a - b) / (2 * h) / (2j * pi) for a, b in zip(up, down)]
small("derivatives", de2 - (e2**2 - e4) / 12, de4 - (e2 * e4 - e6) / 3, de6 - (e2 * e6 - e4**2) / 2,
      du - e2 * u / 6 - u * (u + 2 * w) / 6, dw - e2 * w / 6 + w * (2 * u + w) / 6, below=1e-13)


# The two solutions of the functional equation.
def phi(z):
    e2, e4, e6, *_, delta = forms(z)
    return (e2 * e4 - e6) ** 2 / delta


def psi(z):
    _, _, _, u, v, w, _ = forms(z)
    return 128 * ((u + v) / w**2 + (u - w) / v**2)


def companion(rho, sign):
    return lambda z: sign * z * z * rho(-1 / z)


phi_s, psi_s = companion(phi, 1), companion(psi, -1)
for name, rho, sign, big in (("first solution", phi, 1, phi_s), ("second solution", psi, -1, psi_s)):
    small(name, rho(z + 1) - sign * rho(z), big(z + 1) - 2 * big(z) + big(z - 1) - 2 * rho(z), below=1e-20)


def phi_s_high(z):
    e2, e4, e6, *_, delta = forms(z)
    a = e2 * e4 - e6
    return z * z * a * a / delta - 12j / pi * z * a * e4 / delta - SECOND * e4**2 / delta


def psi_s_high(z):
    _, _, _, u, v, w, _ = forms(z)
    return 128 * ((v + w) / u**2 + (w - u) / v**2)


small("the companions near i infinity", phi_s_high(z) - phi_s(z), psi_s_high(z) - psi_s(z), below=1e-20)

# The leading terms at i t, as used for the values at 0 and at the square root of 2.
t = mpf(3)
small("leading terms at 3i", phi_s_high(1j * t) - (-SECOND * exp(2 * pi * t) + 8640 * t / pi - 18144 / pi**2),
      psi_s_high(1j * t) - (exp(2 * pi * t) + 144), below=0.5)

# The functions f+ and f- of s = |x|^2, once by the paths and once by the sine formula.
mp.dps = 15


def by_paths(rho, big, s):
    def leg(a, g):
        way = 1j - a
        return quad(lambda c: g(a + way * c) * exp(1j * pi * s * (a + way * c)) * way, [0.02, 0.3, 1], maxdegree=5)

    total = leg(-1, lambda z: big(z + 1)) + leg(1, lambda z: big(z - 1)) - 2 * leg(0, big)
    total += 2 * quad(lambda t: rho(1j * t) * exp(-pi * s * t) * 1j, [1, 3, 8], maxdegree=5)
    return (1j * total).real


def by_sine(big, high, s):
    def value(t):
        return (big(1j * t) if t < 1 else high(1j * t)).real * exp(-pi * s * t)

    return 4 * sin(pi * s / 2) ** 2 * quad(value, [0.02, 1, 4, 12], maxdegree=5)


for s in (0, 0.7, 2, 2.5, 3):
    plus, minus = by_paths(phi, phi_s, s), by_paths(psi, psi_s, s)
    g, g_hat = plus - SECOND * minus, plus + SECOND * minus
    if s == 0:
        small("values at 0", g - 8640 / pi, g_hat - 8640 / pi, below=1e-4)
    if s == 2:
        small("g at the square root of 2", g, below=1e-4)
    if s > 2:
        small(f"two formulas at {s}", plus - by_sine(phi_s, phi_s_high, s), minus - by_sine(psi_s, psi_s_high, s),
              below=1e-4)
        assert g < 0
    assert g_hat > -1e-6
    print(f"|x|^2 = {s}: g = {float(g):.6f}, its transform = {float(g_hat):.6f}")

for t in (0.5, 1, 2):
    quotient = (phi(1j * t) / psi(1j * t)).real
    assert 0 < quotient < SECOND
    print(f"quotient at {t}: {float(quotient):.4f} < {float(SECOND):.4f}")
