"""Checks with numbers for the entries of docs/commissions/primes-on-trust. They are tests of the text, not proofs.

Needs mpmath and numpy. Runs in about a minute.
"""
import math

import mpmath as mp
import numpy as np

# 1. The primes up to ten million against the logarithmic integral.
N = 10**7
sieve = np.ones(N + 1, dtype=bool)
sieve[:2] = False
for p in range(2, int(N**0.5) + 1):
    if sieve[p]:
        sieve[p * p :: p] = False
primes = np.nonzero(sieve)[0]
log = np.log(primes.astype(float))
# li(x) = Euler + ln ln x + sum (ln x)^k / (k k!)
li = 0.5772156649015329 + np.log(log)
term = np.ones_like(log)
for k in range(1, 80):
    term = term * log / k
    li += term / k
lead = np.arange(1, len(primes) + 1) - li
assert (lead < 0).all()
large = primes > 100
after = lead[large] * log[large] / np.sqrt(primes[large])
before = (lead[large] - 1) * log[large] / np.sqrt(primes[large])
print("pi < li at every prime up to 10^7; quotient between", round(before.min(), 2), "and", round(after.max(), 2))
for k in range(2, 8):
    count = int(np.searchsorted(primes, 10**k, side="right"))
    value = float(mp.li(10**k))
    print(f"10^{k}", count, round(value, 2), round((count - value) * k * math.log(10) / 10 ** (k / 2), 2))

# 2. Shares by the last digit.
for k in range(2, 8):
    some = primes[primes <= 10**k]
    print(f"10^{k}", [int((some % 10 == d).sum()) for d in (1, 3, 7, 9)])

# 3. The first zeros, all on the line, and the partial fractions of the logarithmic derivative.
mp.mp.dps = 15
gammas = [float(mp.zetazero(n).imag) for n in range(1, 101)]
top = gammas[-1]
tail = (math.log(top / (2 * math.pi)) + 1) / (2 * math.pi * top)  # about sum of 1/gamma^2 beyond the last zero
for s in (2.0, 3.0, 10.0):
    waves = sum(2 * (s / (complex(0.5, g) * complex(s - 0.5, -g))).real for g in gammas)
    trivial = float((mp.digamma(1 + s / 2) + mp.euler) / 2)
    right = math.log(2 * math.pi) - s / (s - 1) + waves - trivial
    left = float(mp.zeta(s, derivative=1) / mp.zeta(s))
    # a pair beyond the last zero adds about 2 s^2 / gamma^2 at most, so the gap stays below 2 s^2 * tail
    assert abs(left - right) < 2 * s * s * tail
    print("s =", s, "left", round(left, 5), "right with 100 zeros", round(right, 5))


# 4. Riemann's formula with 0, 10 and 100 zeros.
def smooth(x):
    rest = mp.quad(lambda u: 1 / (u * (u * u - 1) * mp.log(u)), [x, 2 * x, 20 * x, mp.inf])
    return mp.li(x) - mp.log(2) + rest


def wave(g, x):
    return 2 * (mp.ei(mp.mpc(0.5, g) * mp.log(x))).real


MOBIUS = {1: 1, 2: -1, 3: -1, 5: -1, 6: 1, 7: -1, 10: 1, 11: -1, 13: -1, 14: 1, 15: 1, 17: -1, 19: -1}
for x in (10**3, 10**4, 10**6):
    row = []
    for zeros in (0, 10, 100):
        total = 0
        for m, sign in MOBIUS.items():
            y = mp.mpf(x) ** (mp.mpf(1) / m)
            if y >= 2:
                total += sign / mp.mpf(m) * (smooth(y) - sum(wave(g, y) for g in gammas[:zeros]))
        row.append(round(float(total), 2))
    print("R(x) for x =", x, row, "count", int(np.searchsorted(primes, x, side="right")))
