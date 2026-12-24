"""Finite exact checks for the quaternion covering and its examples."""
from itertools import product
from math import isqrt
from sage.all import QQ, CyclotomicField, QuaternionAlgebra, matrix, vector, identity_matrix
from sage.version import version

print("Sage", version)
H = QuaternionAlgebra(QQ, -1, -1)
i, j, k = H.gens()
one = H.one()
basis = (one, i, j, k)
for a, row in zip(basis, [basis, (i, -one, k, -j), (j, -k, -one, i), (k, j, -i, -one)]):
    assert tuple(a*b for b in basis) == row
print("Hamilton table: all 16 products")

F = CyclotomicField(4)
I = F.gen()


def psi(q):
    a, b, c, d = q.coefficient_tuple()
    return matrix(F, [[a+b*I, c+d*I], [-c+d*I, a-b*I]])


sample = [H(list(x))/2 for x in product(range(-1, 2), repeat=4)]
for p in sample:
    assert psi(p.conjugate()) == psi(p).conjugate_transpose()
    assert psi(p).det() == p.reduced_norm()
    for q in sample:
        assert psi(p*q) == psi(p)*psi(q)
print("Psi: adjoints and determinants on 81 inputs, multiplication on 6561 pairs")


def pi(q):
    assert q.reduced_norm() == 1
    cols = [(q*x*q.conjugate()).coefficient_tuple() for x in q.parent().gens()]
    assert all(x[0] == 0 for x in cols)
    return matrix(q.parent().base_ring(), [x[1:] for x in cols]).transpose()


E = identity_matrix(QQ, 3)
units = [-one]
for x in product(range(-2, 3), repeat=3):
    n = sum(a*a for a in x)
    units.append(H([1-n] + [2*a for a in x])/(1+n))
images = [pi(q) for q in units]
for p, A in zip(units, images):
    a, *x = p.coefficient_tuple()
    assert A.transpose()*A == E and A.det() == 1
    assert A*vector(x) == vector(x) and A.trace() == 4*a*a-1
    assert pi(-p) == A and (A == E) == (p in (one, -one))
    for q, B in zip(units, images):
        assert pi(p*q) == A*B
print("126 units: purity, SO(3), fixed vector, trace, signs, kernel, 15876 products")


def cayley(a, b, c):
    X = matrix(QQ, [[0, -c, b], [c, 0, -a], [-b, a, 0]])
    return (E+X)*(E-X).inverse()


def pure(v):
    return H([0]+list(v))


circle = [(-QQ.one(), QQ.zero())]
for n in range(-4, 5):
    circle.append((QQ(1-n*n)/(1+n*n), QQ(2*n)/(1+n*n)))
for x in product(range(-1, 2), repeat=3):
    P = cayley(*x)
    assert P.transpose()*P == E and P.det() == 1
    u, v, w = P.columns()
    U, V, W = map(pure, (u, v, w))
    assert U*V == W and V*W == U and W*U == V
    for c, s in circle:
        A = pi(c+s*U)
        assert A*u == u and A*v == (c*c-s*s)*v+2*c*s*w
        assert A*w == -2*c*s*v+(c*c-s*s)*w
print("27 positive Cayley frames: cyclic products and doubled angle at 10 points each")

count = 0
for x in product(range(-3, 4), repeat=3):
    n = 1+sum(a*a for a in x)
    r = isqrt(n)
    if r*r == n:
        A = cayley(*x)
        assert A.det() == 1 and A.transpose()*A == E
        assert pi(H([1]+list(x))/r) == A
        count += 1
assert count >= 20
print("Cayley lifts:", count, "rational rotations")


def order_check(x, n):
    assert x**n == 1 and all(x**m != 1 for m in range(1, n))


K = CyclotomicField(24)
z = K.gen()
r2, r3 = z**3+z**-3, z**2+z**-2
assert r2**2 == 2 and r3**2 == 3
L = QuaternionAlgebra(K, -1, -1)
i, j, k = L.gens()
p, q = (1+i)/r2, (1+j)/r2
omega = (1+i+j+k)/2
axis = (i+j+k)/r3
X = matrix(QQ, [[1, 0, 0], [0, 0, -1], [0, 1, 0]])
Y = matrix(QQ, [[0, 0, 1], [0, 1, 0], [-1, 0, 0]])
C = matrix(QQ, [[0, 0, 1], [1, 0, 0], [0, 1, 0]])
for h, m, A, n, power, u in [
        (-L.one(), 2, E, 1, 12, i), (i, 4, X**2, 2, 6, i),
        (p, 8, X, 4, 3, i), (omega, 6, C, 3, 4, axis),
        (omega**2, 3, C**2, 3, 8, axis)]:
    t = z**power
    assert h == (t+1/t)/2 + (t-1/t)/(2*z**6)*u
    order_check(h, m)
    assert pi(h) == A
    order_check(pi(h), n)
assert p*p == i and omega**2 == (-1+i+j+k)/2
assert pi(q) == Y and p*q == omega and X*Y == C
assert q*p == (1+i+j-k)/2 and pi(q*p) == Y*X != C
assert q*p == K(1)/2 + (r3/2)*((i+j-k)/r3)
print("Five polar forms, orders and matrices, p squared and both quarter-turn products")
