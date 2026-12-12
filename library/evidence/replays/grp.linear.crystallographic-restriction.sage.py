"""Finite exact checks for grp.linear.crystallographic-restriction."""
from itertools import combinations, permutations, product
from math import gcd, lcm
from sage.all import ZZ, QQ, QuadraticField, CyclotomicField, matrix, identity_matrix, vector
from sage.env import SAGE_VERSION

print("Sage", SAGE_VERSION)
allowed = {1, 2, 3, 4, 6}


def integral(x):
    return x in ZZ


def check_order(A, d):
    assert A**d == 1
    assert all(A**(d // p) != 1 for p in ZZ(d).prime_divisors())


for N in range(1, 61):
    m = lcm(N, 12 if N <= 24 else 4)
    K = CyclotomicField(m)
    z = K.gen()
    i = z**(m // 4)
    if N <= 24:
        root3 = z**(m // 12) + z**(-m // 12)
        assert root3**2 == 3
        bases = [(identity_matrix(K, 2), {1, 2, 4}),
                 (matrix(K, [[1, QQ(1)/2], [0, root3/2]]), {1, 2, 3, 6}),
                 (matrix(K, [[1, 0], [0, 2]]), {1, 2}),
                 (matrix(K, [[1, QQ(1)/3], [0, QQ(5)/7]]), {1, 2})]
    for j in range(N):
        w = z**(j * (m // N))
        c, s = (w + 1/w)/2, (w - 1/w)/(2*i)
        A = matrix(K, [[c, -s], [s, c]])
        d = N // gcd(N, j)
        check_order(A, d)
        assert integral(2*c) == (d in allowed)
        if N <= 24:
            for B, expected in bases:
                M = B.inverse() * A * B
                assert all(map(integral, M.list())) == (d in expected)
                if d in expected:
                    assert M.det() == 1 and M.trace() == A.trace()
print("Angles: all 1830 pairs through N=60, exact powers and twice cosine")
print("Plane: 300 pairs through N=24 on each of square, hexagonal, rectangular, oblique")


def order(A):
    return next(k for k in range(1, 61) if A**k == 1)


E = identity_matrix(ZZ, 3)
cube = [matrix(ZZ, [a*x for a, x in zip(signs, rows)])
        for rows in permutations(E.rows()) for signs in product([-1, 1], repeat=3)]
cube = [A for A in cube if A.det() == 1]
assert len({tuple(A.list()) for A in cube}) == 24
for A in cube:
    assert integral(A.trace()) and order(A) in {1, 2, 3, 4}
    for B in (E, matrix(ZZ, 3, [0,1,1,1,0,1,1,1,0]),
              matrix(ZZ, 3, [-1,1,1,1,-1,1,1,1,-1])):
        assert all(map(integral, (B.inverse()*A*B).list()))
print("Space: 24 cube rotations on simple, face-centred and body-centred cubic lattices")

K = QuadraticField(5, 'r')
phi = (1 + K.gen())/2
X = [vector(K, t[k:] + t[:k]) for t in product([0], [1,-1], [phi,-phi])
     for k in range(3)]
inv = next(B.inverse() for cols in combinations(X, 3)
           if (B := matrix(K, cols).transpose()).det())
ico = set()
for cols in permutations(X, 3):
    A = matrix(K, cols).transpose() * inv
    if A.det() == 1 and A.transpose()*A == E and all(A*x in X for x in X):
        A.set_immutable()
        ico.add(A)
assert len(ico) == 60
five = [A.trace() for A in ico if order(A) == 5]
assert len(five) == 24 and set(five) == {phi, 1-phi} and not any(map(integral, five))
assert {A.trace() for A in ico if order(A) != 5} == {K(3), K(-1), K(0)}
print("Icosahedron: 60 rotations, exactly the 24 of order five have nonintegral trace")

# Finite order iff the rational minimal polynomial divides some x^k - 1,
# equivalently it is squarefree with all irreducible factors cyclotomic.
counts = []
for n, bound in [(2, 4), (3, 1)]:
    total = finite = 0
    for entries in product(range(-bound, bound+1), repeat=n*n):
        A = matrix(ZZ, n, entries)
        if A.det() != 1:
            continue
        total += 1
        if all(e == 1 and f.is_cyclotomic() for f, e in A.change_ring(QQ).minpoly().factor()):
            finite += 1
            assert order(A) in allowed and -2 <= A.trace() - (n-2) <= 2
    counts.append((n, finite, total))
print("Integer boxes (dimension, finite order, determinant one):", counts)
