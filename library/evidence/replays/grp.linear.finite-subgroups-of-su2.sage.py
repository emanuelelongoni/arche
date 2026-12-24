"""Exact finite samples for the SU(2) classification and nonsplitting witness."""
from collections import Counter
from itertools import permutations, product
from math import lcm

from sage.all import CyclotomicField, identity_matrix, matrix, vector
from sage.version import version

print("Sage", version)
signatures = set()


def frozen(A):
    A = A.dense_matrix()
    A.set_immutable()
    return A


class Hamilton(tuple):
    """Hamilton coordinates in the current cyclotomic field, with exact tuple equality."""

    def __new__(cls, coords):
        return super().__new__(cls, map(F, coords))

    def __mul__(self, other):
        a,b,c,d = self
        w,x,y,z = other
        return Hamilton((a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y,
                         a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w))

    def __neg__(self):
        return Hamilton(-x for x in self)

    def __truediv__(self, t):
        return Hamilton(x/t for x in self)

    def __pow__(self, n):
        p = one
        for _ in range(n):
            p = p*self
        return p

    def conjugate(self):
        a,b,c,d = self
        return Hamilton((a,-b,-c,-d))


def pi(q):
    assert q*q.conjugate() == one
    cols = [q*x*q.conjugate() for x in (i,j,k)]
    assert all(v[0] == 0 for v in cols), (q, cols)
    return frozen(matrix(F, [v[1:] for v in cols]).transpose())


def order(q, bound):
    x = one
    for m in range(1, bound+1):
        x *= q
        if x == one:
            return m
    raise AssertionError(q)


def check(G, size, target=None):
    assert len(G) == size
    assert one in G and all(x*y in G for x in G for y in G)
    assert (-one in G) == (size % 2 == 0)
    assert {q for q in G if q*q == one} == G.intersection({one, -one})
    orders = tuple(sorted(order(x, size) for x in G))
    assert orders.count(2) == int(size % 2 == 0)
    assert orders not in signatures
    signatures.add(orders)
    hits = Counter(map(pi, G))
    if size % 2:
        assert len(hits) == size
    else:
        assert hits == Counter({A: 2 for A in target})


def conjugacy(G):
    a = Hamilton([1, 2, 2, 4])/5
    A = pi(a)
    assert {pi(a*q*a.conjugate()) for q in G} == {frozen(A*pi(q)*A.inverse()) for q in G}


def turns(A, B, rotations):
    E = identity_matrix(A.base_ring(), 3)
    assert A != B and all(X in rotations and X != E and X*X == E for X in (A, B))


for m in range(1, 13):
    N = lcm(4, m)
    F = CyclotomicField(N)
    one, i, j, k = map(Hamilton, identity_matrix(F, 4).rows())
    w = F.gen()**(N//m)
    u = F.gen()**(N//4)

    def trig(z):
        return (z+1/z)/2, (z-1/z)/(2*u)

    x, y = trig(w)
    c = Hamilton([x, y, 0, 0])
    C = {c**t for t in range(m)}
    assert C == {Hamilton([*trig(w**t), 0, 0]) for t in range(m)}
    if m % 2:
        check(C, m)
        continue
    n = m//2
    x, y = trig(w**2)
    r = frozen(matrix(F, [[1,0,0], [0,x,-y], [0,y,x]]))
    h = frozen(matrix.diagonal(F, [-1,1,-1]))
    Z = {frozen(r**t) for t in range(n)}
    assert pi(c) == r and pi(j) == h
    check(C, m, Z)
    if n == 1:
        continue
    D = Z | {frozen(A*h) for A in Z}
    turns(h, frozen(r*h), D)
    B = C | {q*j for q in C}
    check(B, 4*n, D)
    assert order(c, m) == m and order(j, 4) == 4 and j*c*(-j) == c.conjugate()
    if n == 2:
        assert B == {p for q in (one, i, j, k) for p in (q, -q)}
    if n == 3:
        conjugacy(B)
print("C_1..C_12: orders, lists, odd injections and double covers of Z_1..Z_6")
print("2D_2..2D_6: double covers, standard pairs, two half turns, Q8 and 2D_3 conjugation")


def rotations(X):
    # Every rotation is determined by the images of one independent triple.
    def frame(t):
        return matrix(F, t).transpose()

    P = next(frame(t) for t in permutations(X, 3) if frame(t).det())
    gram, inv = P.transpose()*P, P.inverse()
    result = set()
    for t in permutations(X, 3):
        Q = frame(t)
        if Q.transpose()*Q != gram or Q.det() != P.det():
            continue
        A = Q*inv
        if all(tuple(A*vector(F, v)) in X for v in X):
            result.add(frozen(A))
    return result


F = CyclotomicField(40)
z = F.gen()
phi = z**4 + z**(-4)
root2 = z**5 + z**(-5)
assert phi**2 == phi+1 and root2**2 == 2
one, i, j, k = map(Hamilton, identity_matrix(F, 4).rows())
d = frozen(matrix.diagonal(F, [1,-1,-1]))
e = frozen(matrix.diagonal(F, [-1,1,-1]))
signs = (-1, 1)
cube = set(product(signs, repeat=3))
tetra = {(x,y,t) for x,y,t in cube if x*y*t == 1}
ico = {v for x,y in product(signs, repeat=2)
       for v in [(0,x,y*phi), (x,y*phi,0), (y*phi,0,x)]}
cycle = Hamilton([1,1,1,1])/2
# The last lift rotates around (0,1,phi) through 2*pi/5.
for name, X, extra, size in [
        ("2T", tetra, i, 24),
        ("2O", cube, Hamilton([1,1,0,0])/root2, 48),
        ("2I", ico, Hamilton([phi,0,phi-1,1])/2, 120)]:
    R = rotations(X)
    turns(d, e, R)
    gens = [-one, cycle, extra]
    assert all(pi(g) in R for g in gens)
    G = {one}
    todo = list(G)
    while todo:
        q = todo.pop()
        for g in gens:
            if q*g not in G:
                G.add(q*g)
                todo.append(q*g)
                assert len(G) <= size
    check(G, size, R)
    if name == "2T":
        conjugacy(G)
    print(f"{name}: {size} lifts of {len(R)} vertex rotations, both diagonal half turns")

E = frozen(identity_matrix(F, 3))
assert pi(i) == d and pi(-i) == d and order(i, 4) == order(-i, 4) == 4
pairs = {(d, 0), (E, 1), (d, 1)}
assert len(pairs) == 3 and (E, 0) not in pairs
assert all((A*A, (b+b)%2) == (E, 0) for A,b in pairs)
assert len(signatures) == 20
print("20 distinct element-order multisets, only +/-1 square to 1, three product involutions")
