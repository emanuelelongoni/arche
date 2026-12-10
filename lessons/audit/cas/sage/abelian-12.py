"""Recompute concrete claims in abelian lesson 12 with sage -python."""
from sage.all import QQ, ZZ, Zmod, factorial, gcd, lcm, matrix, prime_range, xgcd


def rational_generator(values):
    denominator = lcm([value.denominator() for value in values])
    return QQ(gcd([ZZ(denominator * value) for value in values])) / denominator


assert [rational_generator(list(map(QQ, values))) for values in (
    ("3/4", "5/6"), ("4/3", "10/9"), ("6/35", "9/14", "5/7")
)] == list(map(QQ, ("1/12", "2/9", "1/70")))
assert 5 * QQ("5/7") - 5 * QQ("9/14") - 2 * QQ("6/35") == QQ("1/70")
assert QQ("1/8") / QQ("1/12") not in ZZ
assert 8 * QQ("1/12") == QQ("2/3") and 15 * QQ("1/12") == QQ("5/4")
assert QQ("2/3") + QQ("3/4") - QQ("5/12") == 1
assert [QQ(value).denominator() for value in ("5/12", "2/3", "3/4")] == [12, 3, 4]
for n in range(2, 31):
    for a in range(1, n):
        assert n * (QQ(a) / n**2) == QQ(a) / n

orders = [12, 18, 20]
assert [prime**exponent for n in orders for prime, exponent in ZZ(n).factor()] == [
    4, 3, 2, 9, 4, 5
]
assert list(matrix.diagonal(ZZ, orders).smith_form(transformation=False).diagonal()) == [2, 12, 180]
assert len([x for x in Zmod(12) if 2*x == 0]) == 2
assert len([x for x in Zmod(18) if 2*x == 0]) == 2
assert len([x for x in Zmod(20) if 2*x == 0]) == 2

for n, value, support, sample, expected in (
    (6, 1, [2, 3], [5, 7, 11, 13, 17], [1, 6, 2, 11, 3]),
    (10, 2, [2, 5], [3, 7, 11, 13], [2, 3, 9, 8]),
):
    roots = {}
    residual_orders = {}
    for p in prime_range(200):
        x = Zmod(p)(1 if p == 2 else value)
        y = x / Zmod(p)(n) if n % p else Zmod(p)(0)
        roots[p] = int(y)
        residual = x - n*y
        if residual:
            residual_orders[p] = residual.additive_order()
    assert [roots[p] for p in sample] == expected
    assert list(residual_orders) == support
    assert lcm(list(residual_orders.values())) == n

quotient_orders = []
for n in [2, 3, 4, 5, 10, 35, 36]:
    # The images of the 6-primary coordinates disappear under localisation.
    quotient_orders.append(Zmod(n).cardinality().prime_to_m_part(6))
assert quotient_orders == [1, 1, 1, 5, 5, 35, 1]
for n in range(1, 25):
    ring = Zmod(2**n)
    assert ring(2**(n//2)).additive_order() == 2**(n - n//2)
    assert ring(2**(n-1)).additive_order() == 2
    for k in range(1, n//2 + 1):
        assert 2**k * ring(2**(n//2-k)) == ring(2**(n//2))
    assert all(factorial(n) % k == 0 for k in range(1, n+1))
    d, a, b = xgcd(2**n, 3**n)
    assert d == a * 2**n + b * 3**n == 1
for p in prime_range(50):
    assert QQ(1/p).denominator().is_squarefree()
    assert not QQ(1/p**2).denominator().is_squarefree()

print("Abelian lesson 12: exact arithmetic and finite checks passed.")
