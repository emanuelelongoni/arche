"""Finite rehearsal of M055. Exercise all four-digit prefixes in four bases."""
from itertools import product

from sage.all import ZZ, Zmod
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}")
count = 0
for p in (2, 3, 5, 7):
    for digits in product(range(p), repeat=4):
        value = ZZ(digits, base=p)
        reports = [Zmod(p**r)(value).lift() for r in range(5)]
        assert all(reports[r] % p**s == reports[s] for r in range(5) for s in range(r+1))
        assert tuple(reports[r+1] // p**r for r in range(4)) == digits
        assert reports[-1] == value
        count += 1
    assert all(p**r % (p+1) for r in range(5))
print(f"{count} four-digit prefixes in bases 2, 3, 5 and 7. Modulus p + 1 missed through level 4.")
bad = [2, 5, 14, 50]
assert [r for r in range(1, 4) if bad[r] % 3**r != bad[r-1]] == [3]
assert [50 % 3**r for r in range(1, 5)] == [2, 5, 23, 50]
assert [13 % 2**r for r in range(1, 5)] == [1, 1, 5, 13]
print("First clash at 81 to 27. Repaired slip and binary practice passed.")
