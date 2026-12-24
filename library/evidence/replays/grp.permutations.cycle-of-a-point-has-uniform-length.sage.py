"""Enumerate first returns, including one-step returns at fixed points."""
from sage.all import SymmetricGroup, factorial
from sage.version import version

for n in range(1, 8):
    points = range(1, n + 1)
    counts = {(a, k): 0 for a in points for k in points}
    for sigma in SymmetricGroup(n):
        for a in points:
            x = a
            for k in points:
                x = sigma(x)
                if x == a:
                    counts[a, k] += 1
                    break
            else:
                raise AssertionError((n, sigma, a))

    expected = factorial(n - 1)
    for (a, k), count in counts.items():
        assert count == expected, (n, a, k, count)
    if n in (3, 4):
        for k in points:
            assert counts[1, k] == (2 if n == 3 else 6), (n, k)
    print(f"Sage {version} n={n}: all points and lengths give {expected}; "
          f"N({n}, k) = {[counts[1, k] for k in points]}")
