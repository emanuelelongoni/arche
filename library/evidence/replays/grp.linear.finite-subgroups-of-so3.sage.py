"""Exact matrix enumeration. Each group is represented by its full set of matrices."""
from collections import Counter
from itertools import product, permutations, combinations
from sage.all import CyclotomicField, QQ, identity_matrix, diagonal_matrix, matrix, vector
from sage.env import SAGE_VERSION

print("Sage", SAGE_VERSION)


def frozen(x):
    x.set_immutable()
    return x


def trig(K, n):
    z = K.gen() ** (K.gen().multiplicative_order() // n)
    i = K.gen() ** (K.gen().multiplicative_order() // 4)
    assert z.multiplicative_order() == n and i*i == -1
    return (z + 1/z)/2, (z - 1/z)/(2*i)


def order(g, bound):
    x = g
    for d in range(1, bound + 1):
        if x == 1:
            return d
        x = x*g
    raise AssertionError("order exceeds bound")


pairs = set()


def check(G, size, maximum):
    E = identity_matrix(next(iter(G)).base_ring(), 3)
    assert len(G) == size and frozen(E) in G
    for g in G:
        assert g.det() == 1 and g.transpose()*g == E and g.conjugate() == g
        assert frozen(g.transpose()) in G
        assert all(frozen(g*x) in G for x in G)
    pair = len(G), max(order(g, size) for g in G)
    assert pair == (size, maximum) and pair not in pairs
    pairs.add(pair)


for n in range(1, 13):
    K = CyclotomicField(4*n)
    a, b = trig(K, n)
    r = matrix(K, [[1,0,0], [0,a,-b], [0,b,a]])
    Z = {frozen(r**j) for j in range(n)}
    check(Z, n, n)
    if n >= 2:
        h = diagonal_matrix(K, [-1,1,-1])
        D = Z | {frozen(g*h) for g in Z}
        check(D, 2*n, n)
        assert h*r*h.inverse() == r.inverse()
        assert all(order(g, 2) == 2 for g in D-Z)
print("Z: n=1..12, pairs (n,n)")
print("D: n=2..12, pairs (2n,n), inversion and outside involutions")

K = CyclotomicField(60)
E = identity_matrix(K, 3)
S = matrix(QQ, [[0,1,2], [-1,0,3], [-2,-3,0]])
A = ((1-S)*(1+S).inverse()).change_ring(K)
assert A != E and A.transpose()*A == E and A.det() == 1
a, b = trig(K, 5)
root5 = 4*a+1
phi = (1+root5)/2
c = 1/root5
assert root5**2 == 5 and (2*b)**2 == phi+2


def vertices(rows, radius):
    return {frozen(vector(K, row)/radius) for row in rows}


T = vertices([s for s in product([-1,1], repeat=3) if s[0]*s[1]*s[2] == 1],
             2*trig(K, 6)[1])
O = vertices([s*x for x in E.rows() for s in [-1,1]], 1)
I = vertices([t[j:]+t[:j] for t in product([0], [-1,1], [-phi,phi])
              for j in range(3)], 2*b)


def rotations(X):
    B = next(B for triple in combinations(X, 3)
             if (B := matrix(K, triple).transpose()).det())
    inv = B.inverse()
    G = set()
    for triple in permutations(X, 3):
        g = matrix(K, triple).transpose()*inv
        if g.det() == 1 and g.transpose()*g == E and {frozen(g*x) for x in X} == X:
            G.add(frozen(g))
    return G


def axis(x):
    return frozen(x/next(t for t in x if t))


def pole_orbit(G, X, m):
    # Each nonidentity contributes once to the stabiliser of each end of its axis.
    counts = Counter()
    for g in G:
        if g != E:
            u, = (g-E).right_kernel().basis()
            counts[axis(u)] += 1
    assert max(counts.values()) == m-1
    assert {u for u in counts if counts[u] == m-1} == {axis(x) for x in X}
    assert all(x*x == 1 and sum(g*x == x for g in G) == m for x in X)
    orbit = {frozen(g*next(iter(X))) for g in G}
    assert orbit == X
    # T has two such orbits, exchanged by negation.
    return list(orbit)


for name, X, size, m in [('T', T, 12, 3), ('O', O, 24, 4), ('I', I, 60, 5)]:
    G = rotations(X)
    check(G, size, m)
    assert size != m and size != 2*m
    U = pole_orbit(G, X, m)
    assert len(U)*m == size
    B = matrix(K, U)
    gram = B*B.transpose()
    if name == 'T':
        assert all(x == -K(1)/3 for row in gram.rows() for x in row if x != 1)
        assert {frozen(g*(-U[0])) for g in G} == {frozen(-x) for x in U}
        assert X.isdisjoint({frozen(-x) for x in U})
    elif name == 'O':
        assert all(Counter(row) == Counter({1:1, -1:1, 0:4}) for row in gram.rows())
        F = matrix(K, list({axis(x) for x in U}))
        assert F*F.transpose() == E
    else:
        assert all(Counter(row) == Counter({1:1, -1:1, c:5, -c:5}) for row in gram.rows())
        assert B.transpose()*B == 4*E
        p = U[0]
        q = next(x for x in U if p*x == c)
        v = (q-c*p)/(2*c)
        P = matrix(K, [p, v, p.cross_product(v)]).transpose()
        assert P.transpose()*P == E and P.det() == 1
        r = matrix(K, [[1,0,0], [0,a,-b], [0,b,a]])
        Y = [E.column(0)] + [r**j*vector(K, [c,2*c,0]) for j in range(5)]
        assert {frozen(s*(P*y)) for y in Y for s in [-1,1]} == X
    moved = {frozen(A*x) for x in U}
    H = {frozen(A*g*A.transpose()) for g in G}
    assert set(pole_orbit(H, moved, m)) == moved
    print(f"{name}: pair ({size},{m}), {len(U)} poles in orbit, Gram and Cayley checks passed")
assert len(pairs) == 26
