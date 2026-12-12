"""Exact matrix and coset replay of grp.products.d4-d4-is-q8-q8."""
from itertools import product

from sage.all import QuadraticField, identity_matrix, matrix
from sage.version import version


def freeze(m):
    m.set_immutable()
    return m


K = QuadraticField(-1, "i")
i = K.gen()
I = freeze(identity_matrix(K, 2))
r = freeze(matrix(K, [[0, -1], [1, 0]]))
s = freeze(matrix(K, [[-1, 0], [0, 1]]))
A = freeze(matrix(K, [[i, 0], [0, -i]]))
B = freeze(matrix(K, [[0, 1], [-1, 0]]))
C = freeze(matrix(K, [[0, i], [i, 0]]))
D = {freeze(r**j * s**k) for j in range(4) for k in range(2)}
Q = {freeze(sign*x) for x in (I, A, B, C) for sign in (1, -1)}
assert A*B == C and A**2 == B**2 == r**2 == -I
print(f"Sage {version}")
for name, group, count in (("D4", D, 5), ("Q8", Q, 1)):
    assert len(group) == 8 and I in group
    assert all(freeze(x*y) in group for x, y in product(group, repeat=2))
    assert {x for x in group if all(x*y == y*x for y in group)} == {I, freeze(-I)}
    assert sum(x != I and x*x == I for x in group) == count
    print(f"{name}: 8 matrices, centre +/-I, {count} involutions")


def mul(x, y):
    return freeze(x[0]*y[0]), freeze(x[1]*y[1])


one = (I, I)
minus = (freeze(-I), freeze(-I))


def quotient(name, left, right, count):
    pairs = set(product(left, right))
    assert len(pairs) == 64 and minus in pairs and mul(minus, minus) == one
    assert all(mul(x, minus) == mul(minus, x) for x in pairs)
    pi = {x: frozenset((x, mul(x, minus))) for x in pairs}
    classes = set(pi.values())
    assert len(classes) == 32 and all(len(c) == 2 for c in classes)
    assert pi[one] == {one, minus}
    table = {}
    for x, y in product(pairs, repeat=2):
        c = pi[mul(x, y)]
        assert table.setdefault((pi[x], pi[y]), c) == c
    assert sum(c != pi[one] and table[c, c] == pi[one] for c in classes) == count
    print(f"{name}: 64 pairs, 32 cosets, {count} involutions")
    return pi, table


d, dt = quotient("D4 o D4", D, D, 19)
q, qt = quotient("Q8 o Q8", Q, Q, 19)
quotient("D4 o Q8", D, Q, 11)
e = d[one]
z = d[freeze(r**2), I]
assert z == d[I, freeze(r**2)] != e and dt[z, z] == e
u1, v1, u2, v2 = d[r, I], d[s, r], d[I, r], d[r, s]


def inv(c):
    return next(t for t in set(d.values()) if dt[c, t] == dt[t, c] == e)


for u, v, ui in ((u1, v1, d[freeze(r**3), I]), (u2, v2, d[I, freeze(r**3)])):
    assert dt[u, u] == dt[v, v] == z and dt[dt[u, u], dt[u, u]] == e
    assert dt[dt[v, u], inv(v)] == inv(u) == ui
print("Step 1: both pairs have the common square z, fourth power 1 and inversion action")
xy, yx = mul((s, r), (r, s)), mul((r, s), (s, r))
assert xy != yx and xy == mul(minus, yx)
for x, y, rep in ((u1, u2, (r, r)), (u1, v2, (freeze(r**2), s)),
                  (v1, u2, (s, freeze(r**2))), (v1, v2, xy)):
    assert dt[x, y] == dt[y, x] == d[rep]
print("Step 2: all four cross pairs commute, only the reflections need the quotient")


def factor(u, v):
    f = {freeze(A**j * B**k): dt[t, (e, v)[k]]
         for j, t in enumerate((e, u, z, inv(u))) for k in range(2)}
    assert f.keys() == Q and f[A] == u and f[B] == v and len(set(f.values())) == 8
    assert all(f[freeze(x*y)] == dt[f[x], f[y]] for x, y in product(Q, repeat=2))
    return f


alpha, beta = factor(u1, v1), factor(u2, v2)
assert all(dt[x, y] == dt[y, x] for x, y in product(alpha.values(), beta.values()))
print("Step 3: two injective homomorphisms with elementwise commuting images")
phi = {(x, y): dt[alpha[x], beta[y]] for x, y in q}
gens = [(A, I), (B, I), (I, A), (I, B)]
images = [u1, v1, u2, v2]
assert [phi[g] for g in gens] == images
assert dt[v1, inv(u2)] == d[s, I] and dt[v2, inv(u1)] == d[I, s]
assert all(phi[mul(x, y)] == dt[phi[x], phi[y]] for x, y in product(q, repeat=2))
assert set(phi.values()) == set(d.values())
assert {x for x in q if phi[x] == e} == {one, minus}
print("Steps 4-5: 4096 products, onto, kernel exactly {(I,I),(-I,-I)}")
iso = {}
for x in q:
    assert iso.setdefault(q[x], phi[x]) == phi[x]
assert len(iso) == len(set(iso.values())) == 32 and set(iso.values()) == set(d.values())
assert all(iso[qt[x, y]] == dt[iso[x], iso[y]] for x, y in qt)
assert [iso[q[g]] for g in gens] == images
print("Induced isomorphism: 32 classes, 1024 products, all four prescribed values")
