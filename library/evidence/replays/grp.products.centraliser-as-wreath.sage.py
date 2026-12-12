"""Finite replay of grp.products.centraliser-as-wreath and its worked examples."""
from itertools import permutations, product
from math import factorial, prod
from random import Random

from sage.all import Partitions, SymmetricGroup, DihedralGroup, CyclicPermutationGroup, matrix, ZZ
from sage.env import SAGE_VERSION
from sage.libs.gap.libgap import libgap as gap

SEED = 1502026
rng = Random(SEED)


def compose(p, q):
    # Zero-based images, with the rightmost map applied first.
    return tuple(p[j] for j in q)


def multiply(lengths, g, h):
    return tuple((tuple((f[j] + a[p.index(j)]) % m for j in range(len(p))),
                  compose(p, q))
                 for m, (f, p), (a, q) in zip(lengths, g, h))


def check(n, shape):
    S = SymmetricGroup(n)
    blocks = {}
    start = 1
    for m in shape:
        blocks.setdefault(m, []).append(tuple(range(start, start + m)))
        start += m
    lengths = list(blocks)
    cycles = [b for family in blocks.values() for b in family]
    tau = S(cycles)
    central = S.centralizer(tau)
    factors = [product(product(range(m), repeat=len(bs)), permutations(range(len(bs))))
               for m, bs in blocks.items()]

    def phi(g):
        images = list(range(n))
        for m, (f, p) in zip(lengths, g):
            for i, cycle in enumerate(blocks[m]):
                j = p[i]
                for t, x in enumerate(cycle):
                    images[x - 1] = blocks[m][j][(t + f[j]) % m] - 1
        return tuple(images)

    def images_of(group):
        return {tuple(x(i) - 1 for i in range(1, n + 1)) for x in group}

    T = tuple(tau(i) - 1 for i in range(1, n + 1))
    data = list(product(*factors))
    image = {g: phi(g) for g in data}
    order = prod(m**len(bs) * factorial(len(bs)) for m, bs in blocks.items())
    assert len(data) == len(image) == len(set(image.values())) == order == central.order()
    assert all(compose(x, T) == compose(T, x) for x in image.values())
    assert set(image.values()) == images_of(central)
    assert {x for g, x in image.items() if all(p == tuple(range(len(p))) for f, p in g)} == (
        images_of(S.subgroup([S(b) for b in cycles])))
    assert {x for g, x in image.items() if all(not any(f) for f, p in g)} == {
        x for x in images_of(central) if all(x[b[0]-1]+1 in {a[0] for a in blocks[len(b)]}
                                           for b in cycles)}
    pairs = (product(data, repeat=2) if order <= 200 else
             ((data[j // order], data[j % order])
              for j in rng.sample(range(order**2), 2000)))
    for g, h in pairs:
        assert image[multiply(lengths, g, h)] == compose(image[g], image[h])
    return order > 200


def row(n, cycles, shape, order):
    S = SymmetricGroup(n)
    tau = S(cycles)
    C = S.centralizer(tau)
    assert list(tau.cycle_type()) == shape and C.order() == order
    # Relabel consecutive cycles of the representative onto the displayed entries.
    labels = [i for b in cycles for i in b]
    a = S(labels + [i for i in range(1, n+1) if i not in labels])
    k, rep = 1, []
    for m in shape:
        rep.append(tuple(range(k, k+m)))
        k += m
    # Sage permutation groups apply the left factor first.
    assert (~a) * S(rep) * a == tau
    assert {(~a) * g * a for g in S.centralizer(S(rep))} == set(C)
    return S, tau, C


print(f"Sage {SAGE_VERSION}; GAP {gap.eval('GAPInfo.Version').sage()}")
for n in range(1, 8):
    flags = [check(n, list(map(int, shape))) for shape in Partitions(n)]
    print(f"S{n}: {len(flags)} types, {flags.count(False)} exhaustive, "
          f"{sum(flags)} sampled (2000 pairs each, stream seed {SEED})")

S, t, C = row(6, [(1, 2, 3), (4, 5)], [3, 2, 1], 6)
assert S.subgroup([t]) == C == S.subgroup([S((1, 2, 3)), S((4, 5))])
print("3+2+1: cyclic of order 6")

for n, shape, size in [(4, [2, 2], 8), (6, [2, 2, 1, 1], 16)]:
    S, t, C = row(n, [(1, 2), (3, 4)], shape, size)
    x, y, w = S((1, 2)), S((3, 4)), S([(1, 3), (2, 4)])
    assert w*x*w == y != x and w*y*w == x
    assert S.subgroup([x, y]).order() == 4 and not C.is_abelian()
    D = S.subgroup([x, y, w])
    assert D.order() == 8 and D.is_isomorphic(DihedralGroup(4))
    if n == 4:
        assert D == C
    else:
        z = S((5, 6))
        assert S.subgroup([x, y, w, z]) == C and all(z*a == a*z for a in D)
        assert S.order() == 720 and S.order() // size % 2 == 1 and size == 2**4
        assert C.is_isomorphic(S.sylow_subgroup(2))
print("2+2: dihedral of order 8; 2+2+1+1: Sylow of order 16")

S, t, C = row(6, [(1, 2, 3), (4, 5, 6)], [3, 3], 18)
u, v, w = S((1, 2, 3)), S((4, 5, 6)), S([(1, 4), (2, 5), (3, 6)])
B, H = S.subgroup([u, v]), S.subgroup([t])
d = u * ~v
K = S.subgroup([d, w])
assert B.order() == 9 and u*v == t and all(t*a == a*t for a in [u, v, w])
assert w*u*w == v and w*v*w == u and w*d*w == v*~u == ~d
assert d == S([(1, 2, 3), (4, 6, 5)])
assert set(K) == {w**j * d**i for i in range(3) for j in range(2)}
assert K.order() == 6 and not K.is_abelian() and K.is_isomorphic(SymmetricGroup(3))
assert set(K) & set(B) == {d**i for i in range(3)}
assert H.order() == 3 and set(H) & set(K) == {S.one()}
assert all(x*y == y*x for x in H for y in K)
assert {x*y for x in H for y in K} == set(C) and H.is_normal(C) and K.is_normal(C)
assert C.is_isomorphic(CyclicPermutationGroup(3).direct_product(SymmetricGroup(3), maps=False))
print("3+3: internal <tau> x K, C3 x S3 of order 18")

S, t, C = row(6, [(1, 2), (3, 4), (5, 6)], [2, 2, 2], 48)
base = [S((i, i+1)) for i in (1, 3, 5)]
r, s = S([(1, 3, 5), (2, 4, 6)]), S([(1, 3), (2, 4)])
assert [~r*x*r for x in base] == base[1:] + base[:1]
assert [s*x*s for x in base] == [base[1], base[0], base[2]]
assert S.subgroup(base).order() == 8 and S.subgroup([r, s]).order() == 6
assert S.subgroup(base + [r, s]) == C
assert C.is_isomorphic(SymmetricGroup(4).direct_product(CyclicPermutationGroup(2), maps=False))


def signed(g):
    # Pair (2j+1, 2j+2) represents the two signs of the j-th basis vector.
    A = matrix(ZZ, 3, 3)
    for j in range(3):
        i, sign = divmod(g(2*j+1) - 1, 2)
        assert g(2*j+2) == 2*i + 2 - sign
        A[i, j] = (-1)**sign
    assert A.transpose() * A == 1
    A.set_immutable()
    return A


matrices = {g: signed(g) for g in C}
assert len(set(matrices.values())) == 2**3 * factorial(3)
assert all(matrices[h*g] == matrices[g] * matrices[h] for g in C for h in C)
print("2+2+2: all 48 signed permutation matrices, S4 x C2")
