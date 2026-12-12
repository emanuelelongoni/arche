"""Exact pole orbits and an independent bounded search for the pole equation."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product

from sage.all import (AA, QQ, CyclotomicField, QuadraticField, diagonal_matrix,
                      identity_matrix, lcm, matrix, vector)
from sage.version import version

atoms = [
    "grp.linear.pole-counting-equation",
    "grp.linear.poles-of-a-finite-rotation-group",
    "grp.linear.eg-poles-of-the-finite-rotation-groups",
]
print("Sage", version)


def ray(v):
    # Each oriented ray represents exactly one unit vector. Use a positive
    # divisor so antipodes remain distinct even outside the base field's sphere.
    a = next(x for x in v if x)
    return tuple(v / (a if AA(a) > 0 else -a))


def solids(K, vertices):
    V = [vector(K, v) for v in vertices]
    B = next(M for t in combinations(V, 3) if (M := matrix(K, t)).det())
    inverse = B.inverse()
    # Row images B*g^t determine g uniquely. Try every ordered image triple.
    for t in permutations(V, 3):
        A = (inverse * matrix(K, t)).transpose()
        if A.det() == 1 and A.transpose() * A == 1 and all(A*v in V for v in V):
            yield A


def rows(N):
    yield (N, N)
    if N % 2 == 0 and N >= 4:
        yield (2, 2, N//2)
    if N in (12, 24, 60):
        yield (2, 3, {12: 3, 24: 4, 60: 5}[N])


def check(name, group, N, expected):
    G = list(group)
    assert len(G) == N == len({tuple(g.list()) for g in G})
    K = G[0].base_ring()
    I = identity_matrix(K, 3)
    poles = set()
    for g in G:
        assert g.det() == 1 and g.transpose()*g == I
        if g == I:
            continue
        axis = (g-I).right_kernel()
        assert axis.dimension() == 1
        u = axis.basis()[0]
        assert AA(u*u) > 0 and g*u == u and ray(u) != ray(-u)
        poles.update([ray(u), ray(-u)])
    assert len(poles) == sum(len(points) for points, _ in expected)
    actual = []
    for p in poles:
        v = vector(K, p)
        orbit = frozenset(ray(g*v) for g in G)
        H = [g for g in G if g*v == v]
        m = len(H)
        assert len(orbit)*m == N and m >= 2
        assert any(len({tuple((g**i).list()) for i in range(m)}) == m for g in H)
        if (orbit, m) not in actual:
            actual.append((orbit, m))
    assert len(actual) == len(expected) and all(t in actual for t in expected)
    orders = tuple(sorted(m for _, m in actual))
    assert sum(1-Q(1, m) for m in orders) == 2-2*Q(1, N)
    assert len(poles) == (len(orders)-2)*N + 2
    assert orders in rows(N)
    print(f"{name} N={N} poles={len(poles)} orbits={sorted(map(lambda t: len(t[0]), actual))}"
          f" cyclic stabilisers={orders}")


signs = (-1, 1)
for n in range(2, 7):
    d = lcm(2*n, 4)
    K = CyclotomicField(d)
    z, i = K.gen()**(d//(2*n)), K.gen()**(d//4)

    def cs(j):
        return (z**j + z**(-j))/2, (z**j - z**(-j))/(2*i)

    c, s = cs(2)
    r = matrix(K, [[1, 0, 0], [0, c, -s], [0, s, c]])
    h = diagonal_matrix(K, [-1, 1, -1])
    Z = [r**j for j in range(n)]
    ends = [(K(a), K(0), K(0)) for a in signs]
    check(f"Z{n}", Z, n, [({p}, n) for p in ends])
    circles = [{ray(vector(K, [0, *cs(j)])) for j in range(b, 2*n, 2)} for b in (0, 1)]
    assert all(len(o) == n for o in circles)
    check(f"D{n}", Z + [g*h for g in Z], 2*n, [(set(ends), n), *( (o, 2) for o in circles)])


def solid(name, K, vertices, N, edge_square, face_size, orders):
    V = [vector(K, p) for p in vertices]
    edges = [t for t in combinations(V, 2) if (t[0]-t[1]).dot_product(t[0]-t[1]) == edge_square]
    if face_size == 3:
        faces = [t for t in combinations(V, 3) if all(e in edges for e in combinations(t, 2))]
    else:
        faces = [[v for v in V if v[j] == a] for j in range(3) for a in signs]
    sets = [{ray(v) for v in V}, {ray(sum(t)) for t in faces}, {ray(sum(t)) for t in edges}]
    assert [len(o) for o in sets] == [N//m for m in orders]
    check(name, solids(K, vertices), N, list(zip(sets, orders)))


cube = list(product(signs, repeat=3))
solid("T", QQ, [(a,b,c) for a,b,c in cube if a*b*c == 1], 12, 8, 3, (3,3,2))
solid("O", QQ, cube, 24, 4, 4, (3,4,2))
F = QuadraticField(5, 'w')
phi = (1+F.gen())/2
icosa = [t[j:]+t[:j] for a,b in product(signs, repeat=2)
         for t in [(0, a, b*phi)] for j in range(3)]
solid("I", F, icosa, 60, 4, 3, (5,3,2))


def search(N, k, low, target):
    # For sorted continuations, the remaining sum lies between k copies
    # of the smallest and largest available term. Prune only by these bounds.
    if not k:
        if target == 0:
            yield ()
        return
    if target > k*terms[N]:
        return
    for m in range(low, N+1):
        if k*terms[m] > target:
            break
        for tail in search(N, k-1, m, target-terms[m]):
            yield (m, *tail)


terms = [0] + [1-Q(1, m) for m in range(1, 201)]
count = 0
for N in range(2, 201):
    found = {t for k in range(1, 7) for t in search(N, k, 2, 2*terms[N])}
    assert found == set(rows(N))
    count += len(found)
print(f"Arithmetic 2 <= N <= 200, 1 <= k <= 6: {count} solutions, exactly the table")
