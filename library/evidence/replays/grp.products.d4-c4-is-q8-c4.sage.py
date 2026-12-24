"""grp.products.d4-c4-is-q8-c4. Use exponents modulo four for C4."""
from itertools import product
from sage.all import QuadraticField, matrix, ZZ
from sage.version import version

print(f"Sage {version}")


def freeze(x):
    x.set_immutable()
    return x


r = matrix(ZZ, [[0, -1], [1, 0]])
s = matrix(ZZ, [[-1, 0], [0, 1]])
e = r.parent().one()
i = QuadraticField(-1, "i").gen()
A = matrix(i.parent(), [[i, 0], [0, -i]])
B = matrix(i.parent(), [[0, 1], [-1, 0]])
I = A.parent().one()
for generator in (r, s, e, A, B, I):
    freeze(generator)
D = {freeze(s**j * r**k) for j, k in product(range(2), range(4))}
Q = {freeze(x) for x in (I, -I, A, -A, B, -B, A*B, -A*B)}
assert len(D) == len(Q) == 8


def mul(x, y):
    return freeze(x[0]*y[0]), (x[1]+y[1]) % 4


def quotient(G, z, one, label):
    pairs = set(product(G, range(4)))
    d = (freeze(z), 2)
    assert mul(d, d) == (one, 0)
    assert all(mul(d, x) == mul(x, d) for x in pairs)
    pi = {x: frozenset((x, mul(d, x))) for x in pairs}
    classes = set(pi.values())
    assert len(classes) == 16 and all(len(x) == 2 for x in classes)
    table = {}
    for x, y in product(pairs, repeat=2):
        xy = pi[mul(x, y)]
        assert table.setdefault((pi[x], pi[y]), xy) == xy
    unit = pi[one, 0]
    squares = {x: table[x, x] for x in classes}
    assert all(table[y, y] == unit for y in squares.values())
    assert sum(x != unit and y == unit for x, y in squares.items()) == 7
    assert sum(y != unit for y in squares.values()) == 8
    print(f"{label} o C4: 16 classes, 7 of order 2, 8 of order 4")
    return pi, table


p, m = quotient(D, r**2, e, "D4")
q, n = quotient(Q, -I, I, "Q8")
u, t, w = p[r, 0], p[s, 1], p[e, 1]
one, z = p[e, 0], p[freeze(r**2), 0]
assert z == p[e, 2] != one and m[z, z] == one
assert m[u, u] == m[t, t] == m[w, w] == z
assert m[m[t, u], p[s, 3]] == p[freeze(r**3), 0]
assert all(m[w, x] == m[x, w] for x in p.values())
print("u^2 = t^2 = w^2 = z of order 2, t inverts u, w central")

# Extend along words and check every product independently.
images = {(I, 0): one}
gens = {(A, 0): u, (B, 0): t, (I, 1): w}
todo = list(images)
while todo:
    x = todo.pop()
    for g, v in gens.items():
        y = mul(x, g)
        if y not in images:
            todo.append(y)
        assert images.setdefault(y, m[images[x], v]) == m[images[x], v]
assert images.keys() == q.keys() and set(images.values()) == set(p.values())
assert all(images[mul(x, y)] == m[images[x], images[y]] for x, y in product(q, repeat=2))
assert {x for x in q if images[x] == one} == {(I, 0), (freeze(-I), 2)}
print("Q8 x C4: 1024 products checked, onto, kernel {(I,e),(-I,c^2)}")
iso = {q[x]: v for x, v in images.items()}
assert all(iso[q[x]] == images[x] for x in q)
assert len(iso) == len(set(iso.values())) == 16
assert all(iso[n[x, y]] == m[iso[x], iso[y]] for x, y in n)
assert all(iso[q[g]] == v for g, v in gens.items())
print("Induced isomorphism: 256 products and all three generator values checked")
