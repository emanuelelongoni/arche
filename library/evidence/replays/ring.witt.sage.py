"""Finite integer checks of the cyclotomic exercises. No division ring enumeration."""
from sage.all import ZZ, cyclotomic_polynomial
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}")
sizes = exact = attempts = 0
for n in range(1, 13):
    poly = cyclotomic_polynomial(n)
    for base in range(2, 13):
        a = ZZ(base)
        factor = poly(a)
        assert abs(factor) > a - 1 if n > 1 else factor == a - 1
        sizes += 1
        for d in range(1, n):
            attempts += 1
            q, remainder = (a**n - 1).quo_rem(a**d - 1)
            assert (remainder == 0) == (n % d == 0)
            if remainder == 0:
                assert q % factor == 0
                exact += 1
print(f"{sizes} size tests, {attempts} strict exponent pairs with base, {exact} exact quotients")
assert 12 % 4 == 12 % 2 == 0 and (12 // 2) % 4 != 0
assert [cyclotomic_polynomial(i)(3) for i in [1, 2]] == [2, 4]
assert (4**3 - 1) == 63 and (63 // 3) == cyclotomic_polynomial(3)(4) == 21
assert (63 // 63) % 21 != 0
print("Loss at 12/2, common factor at 3 and both trials at 4 passed")
