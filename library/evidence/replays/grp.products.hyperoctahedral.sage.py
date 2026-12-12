"""Finite checks for the hyperoctahedral group. Permutations act on the left."""
from itertools import permutations, product
from math import factorial
from random import Random

from sage.all import ZZ, diagonal_matrix, identity_matrix, matrix, vector
from sage.version import version

SEED = 150723


def key(g):
    return tuple(g.list())


def compose(p, q):
    return tuple(p[j] for j in q)


def centre(group):
    return {key(a) for a in group if all(a*b == b*a for b in group)}


def square(B, R, I):
    r = matrix(ZZ, [[0, -1], [1, 0]])
    s = diagonal_matrix(ZZ, [1, -1])
    assert r**2 == -I and r**4 == s**2 == I and s*r*s == r.inverse() != r
    powers = {key(r**k) for k in range(4)}
    assert len(powers) == 4 and powers == set(R)
    # D4 as the permutations x -> k + (-1)^j x of Z/4.
    iso = {tuple((k + (-1)**j*x) % 4 for x in range(4)): r**k*s**j
           for k, j in product(range(4), range(2))}
    assert len(iso) == len(B) == 8 and {key(a) for a in iso.values()} == set(B)
    assert all(iso[compose(p, q)] == iso[p]*iso[q] for p in iso for q in iso)
    assert r*s != s*r and len(centre(B.values())) < 8
    direct = list(product(R.values(), (1, -1)))
    assert len(direct) == 8
    assert all((a*b, i*j) == (b*a, j*i) for (a, i), (b, j) in product(direct, repeat=2))


def cube(B, R):
    axes = [vector(ZZ, v) for v in [(1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]]
    label = {tuple(sign*v): i for i, v in enumerate(axes) for sign in (-1, 1)}
    action = {k: tuple(label[tuple(g*v)] for v in axes) for k, g in R.items()}
    assert len(B) == 48 and len(R) == 24 and set(action.values()) == set(permutations(range(4)))
    assert all(action[key(g*h)] == compose(action[k], action[l])
               for k, g in R.items() for l, h in R.items())
    iso = {key(s*g): (action[k], s) for k, g in R.items() for s in (1, -1)}
    assert set(iso) == set(B) and len(set(iso.values())) == 48
    for k, g in B.items():
        p, i = iso[k]
        for l, h in B.items():
            q, j = iso[l]
            assert iso[key(g*h)] == (compose(p, q), i*j)


def check(n):
    indices = range(n)
    I = identity_matrix(ZZ, n)
    signs = list(product((1, -1), repeat=n))
    V = [vector(ZZ, v) for v in signs]
    vertices = set(signs)
    perms = list(permutations(indices))
    P = {p: matrix(ZZ, n, lambda i, j: int(i == p[j])) for p in perms}
    D = {f: diagonal_matrix(ZZ, f) for f in signs}
    # Enumerate independently by column signs, then recover the row signs.
    B = {}
    for p in perms:
        for eps in signs:
            g = matrix(ZZ, n, lambda i, j: eps[j] if i == p[j] else 0)
            B[key(g)] = g
    psi = {(f, p): D[f]*P[p] for f in signs for p in perms}
    assert len(B) == len(psi) == 2**n*factorial(n)
    assert {key(g) for g in psi.values()} == set(B)
    labels = list(psi)
    rng = Random(SEED)
    pairs = (product(labels, repeat=2) if n <= 3 else
             ((rng.choice(labels), rng.choice(labels)) for _ in range(4096)))
    count = 0
    for (f, p), (h, q) in pairs:
        shift = tuple(h[p.index(i)] for i in indices)
        w = tuple(a*b for a, b in zip(f, shift)), compose(p, q)
        lhs = psi[f, p]*psi[h, q]
        assert P[p]*D[h]*P[p].transpose() == D[shift]
        assert lhs == D[f]*D[shift]*P[w[1]] == psi[w]
        count += 1
    assert count == (len(B)**2 if n <= 3 else 4096)

    def onto(g):
        return {tuple(g*v) for v in V} == vertices

    assert all(g.transpose()*g == I and onto(g) for g in B.values())
    if n <= 3:
        assert {a for a in product((-1, 0, 1), repeat=n*n)
                if onto(matrix(ZZ, n, n, a))} == set(B)
    R = {k: g for k, g in B.items() if g.det() == 1}
    assert 2*len(R) == len(B)
    assert centre(B.values()) == {key(I), key(-I)}
    if n % 2:
        # Normal determinant kernel and central factor.
        assert key(-I) not in R and set(R) | {key(-g) for g in R.values()} == set(B)
        detail = 'internal direct product'
    else:
        Z = centre(R.values())
        assert {key(I), key(-I)} <= Z
        zsize = len(set(product(Z, (1, -1))))
        assert zsize >= 4 > 2
        detail = f'product centre {zsize}, nonisomorphic'
    if n == 1:
        assert set(R) == {key(I)} and set(B) == {key(I), key(-I)}
    if n == 2:
        square(B, R, I)
        detail += ', D4 vs abelian C4 x C2'
    if n == 3:
        cube(B, R)
        detail += ', diagonal action S4, full S4 x C2'
    if n == 4:
        assert len(B) == 2*len(R) == 384
    mode = 'exhaustive, ternary converse' if n <= 3 else f'seed {SEED}'
    print(f'n={n}: B={len(B)}, rotations={len(R)}, centre=2, {count} products ({mode}), {detail}')


print('Sage', version)
for degree in range(1, 6):
    check(degree)
