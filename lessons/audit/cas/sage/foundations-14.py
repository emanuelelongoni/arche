"""Recompute concrete claims in foundations lesson 14 with sage -python."""
from sage.all import (
    GF, QQ, ZZ, PolynomialRing, QuaternionAlgebra, Zmod, gcd, libgap,
    prime_range,
)


def roots(n, exponent, value):
    ring = Zmod(n)
    return [int(x) for x in ring if x**exponent == ring(value)]


def orders(n, units):
    return [Zmod(n)(g).multiplicative_order() for g in units]


for n, exponents, counts in (
    (7, [1, 2, 3, 6], [1, 2, 3, 6]),
    (8, [1, 2, 4], [1, 4, 4]),
    (9, [1, 2, 3, 6], [1, 2, 3, 6]),
    (12, [1, 2, 4], [1, 4, 4]),
    (15, [1, 2, 4, 8], [1, 4, 8, 8]),
    (16, [1, 2, 4, 8], [1, 4, 8, 8]),
):
    assert [len(roots(n, d, 1)) for d in exponents] == counts
assert [roots(13, d, a) for d, a in [(5, 7), (4, 3), (3, 2), (2, 10)]] == [
    [11], [2, 3, 10, 11], [], [6, 7]
]
assert [n for n in range(1, 41) if not Zmod(n).is_field()
        and n > 2 and max(x.multiplicative_order() for x in Zmod(n) if x.is_unit())
        < Zmod(n).unit_group().order()] == [
    8, 12, 15, 16, 20, 21, 24, 28, 30, 32, 33, 35, 36, 39, 40
]

primes = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
least_roots = [next(g for g in range(1, p) if orders(p, [g])[0] == p-1)
               for p in primes]
assert least_roots == [3, 2, 2, 3, 2, 5, 2, 3, 2, 6]
assert [g for g in range(1, 31) if Zmod(31)(g).multiplicative_order() == 30] == [
    3, 11, 12, 13, 17, 21, 22, 24
]
assert orders(41, [2, 3, 4, 5, 6]) == [20, 8, 10, 20, 40]
assert [orders(n, [g])[0] for n, g in [(19, 8), (13, 8), (31, 27)]] == [6, 4, 10]

polynomials = PolynomialRing(GF(3), "x")
x = polynomials.gen()
field = GF(9, name="i", modulus=x*x+1)
i = field.gen()
assert [(1+i)**k for k in range(1, 9)] == [
    1+i, 2*i, 1+2*i, field(2), 2+2*i, i, 2+i, field(1)
]
polynomials = PolynomialRing(GF(2), "x")
x = polynomials.gen()
omega = GF(4, name="w", modulus=x*x+x+1).gen()
t = GF(8, name="t", modulus=x**3+x+1).gen()
assert [omega**k for k in range(1, 4)] == [omega, omega+1, 1]
assert [t**k for k in range(1, 8)] == [t, t*t, t+1, t*t+t, t*t+t+1, t*t+1, 1]

quaternions = QuaternionAlgebra(QQ, -1, -1)
i, j, k = quaternions.gens()
assert (j-i)*(j+i) == -2*k
assert sum(q*q == -1 for q in (quaternions(1), quaternions(-1), i, -i, j, -j, k, -k)) == 6

for n in range(1, 31):
    for group in libgap.AllSmallGroups(n):
        element_orders = [int(x.Order()) for x in group.Elements()]
        bounded = all(sum(d % m == 0 for m in element_orders) <= d for d in ZZ(n).divisors())
        assert bounded == bool(group.IsCyclic())

for n in range(1, 301):
    a = ZZ(n).valuation(2)
    odd_primes = sum(p != 2 for p in ZZ(n).prime_divisors())
    assert len(roots(n, 2, 1)) == 2**odd_primes * (1 if a < 2 else 2 if a == 2 else 4)
assert orders(25, [2, 7, 12, 17, 22]) == [20, 4, 20, 20, 20]
assert orders(9, [2, 5, 8]) == [6, 6, 2]
assert orders(49, [3, 10, 17, 24, 31, 38, 45]) == [42, 42, 42, 42, 6, 42, 42]
exceptions = []
for p in prime_range(3, 100):
    for g in range(2, p):
        if Zmod(p)(g).multiplicative_order() != p-1:
            continue
        if pow(int(g), int(p-1), int(p*p)) == 1:
            exceptions.append((p, g))
        a = (ZZ(g)**(p-1)-1)//p
        assert [j for j in range(p) if Zmod(p*p)(g+j*p).multiplicative_order() == p-1] == [
            int(Zmod(p)(a*g))
        ]
        lift = g+p if int(Zmod(p)(a*g)) == 0 else g
        assert all(Zmod(p**k)(lift).multiplicative_order() == p**(k-1)*(p-1)
                   for k in range(1, 5))
assert exceptions == [(29, 14), (37, 18), (43, 19), (71, 11)]
print("Foundations lesson 14: exact arithmetic and finite group checks passed.")
