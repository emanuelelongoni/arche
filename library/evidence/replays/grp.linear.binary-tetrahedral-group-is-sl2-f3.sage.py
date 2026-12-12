"""Exact finite checks for the binary tetrahedral group, plus a dyadic sample."""
from collections import Counter
from itertools import permutations, product
from random import Random

from sage.all import GF, QQ, QuaternionAlgebra, identity_matrix, matrix, vector
from sage.version import version

atoms = ["grp.linear.binary-tetrahedral-group-is-sl2-f3"]
print("Sage", version)
D = QuaternionAlgebra(QQ, -1, -1)
i, j, k = D.gens()
one = D.one()
basis = (one, i, j, k)
Q = {s*x for s in (-1, 1) for x in basis}
half = {D(list(t)) for t in product((QQ(-1)/2, QQ(1)/2), repeat=4)}
H = Q | half
w = (1+i+j+k)/2
assert w**2 == (-1+i+j+k)/2 and w**3 == -1
assert [w*x/w for x in (i, j, k)] == [j, k, i]
L, M = ({x*w**r for x in Q} for r in (1, 2))
assert L | M == half and not (L & M or Q & half)
assert [len(x) for x in (Q, L, M, H)] == [8, 8, 8, 24]
print("Powers, conjugation cycle and three disjoint cosets of size 8 passed")
for x in H:
    assert x.reduced_norm() == 1 and ~x in H
    assert {x*y/x for y in Q} == Q
    for y in H:
        assert x*y in H
print("24 norms and inverses, 576 products and normality of Q passed")


def key(A):
    return tuple(A.list())


T = [vector(QQ, t) for t in product((-1, 1), repeat=3) if t[0]*t[1]*t[2] == 1]
B = matrix(QQ, T[:3]).transpose()
rot = {}
# Three independent columns force the candidate for every vertex permutation.
for p in permutations(range(4)):
    A = matrix(QQ, [T[n] for n in p[:3]]).transpose() * B.inverse()
    if A.det() == 1 and A.transpose()*A == 1 and all(A*T[n] == T[p[n]] for n in range(4)):
        rot[key(A)] = p
pi = {x: matrix(QQ, [list(x*y/x)[1:] for y in (i, j, k)]).transpose() for x in H}
assert len(rot) == 12 and Counter(map(key, pi.values())) == Counter({r: 2 for r in rot})
assert [key(pi[x]) for x in (i, j, k, w)] == [
    (1,0,0,0,-1,0,0,0,-1), (-1,0,0,0,1,0,0,0,-1),
    (-1,0,0,0,-1,0,0,0,1), (0,0,1,1,0,0,0,1,0)]
print("24 vertex permutations tested, 12 rotations each hit twice, generator actions passed")

F = GF(3)
I = identity_matrix(F, 2)
a, b, c = [matrix(F, 2, t) for t in ((0,1,-1,0), (1,1,1,-1), (1,-1,-1,-1))]


def phi(x):
    return sum(F(t)*A for t, A in zip(x, (I, a, b, c)))


for x, y in product(Q, repeat=2):
    assert phi(x*y) == phi(x)*phi(y)
assert [phi(x) for x in (-one, i, j, k, w)] == [-I, a, b, c, matrix(F, 2, (0,-1,1,1))]
print("Signed basis table (64 products) and five specified images passed")
SL = {t for t in product(F, repeat=4) if matrix(F, 2, t).det() == 1}
image = {x: phi(x) for x in H}
assert len(SL) == 24 and set(map(key, image.values())) == SL
assert all(A.det() == 1 for A in image.values())
for x, y in product(H, repeat=2):
    assert image[x*y] == image[x]*image[y]
print("Phi determinant one, 576 products, bijection onto SL(2,3) among all 81 matrices passed")
rng = Random(145)


def dyadic():
    return D([QQ(rng.randint(-512, 512))/2**rng.randrange(10) for _ in basis])


for _ in range(256):
    x, y = dyadic(), dyadic()
    assert phi(x+y) == phi(x)+phi(y) and phi(x*y) == phi(x)*phi(y)
    for z in (x, y):
        assert phi(z).det() == F(z.reduced_norm())
print("256 dyadic pairs passed addition, multiplication and both norm identities")


def pm(x):
    return frozenset((x, -x))


def project(A):
    return frozenset((key(A), key(-A)))


psl = {project(matrix(F, 2, t)) for t in SL}
induced = {pm(x): project(image[x]) for x in H}
action = {project(image[x]): rot[key(pi[x])] for x in H}
even = {p for p in permutations(range(4))
        if sum(p[r] > p[s] for r in range(4) for s in range(r+1, 4)) % 2 == 0}
assert len(induced) == len(psl) == 12 and set(induced.values()) == psl
assert set(action.values()) == set(rot.values()) == even
for x in H:
    assert induced[pm(x)] == project(image[x])
    assert action[induced[pm(x)]] == rot[key(pi[x])]
    for y in H:
        p, q = action[induced[pm(x)]], action[induced[pm(y)]]
        assert induced[pm(x*y)] == project(image[x]*image[y])
        assert pi[x*y] == pi[x]*pi[y]
        assert action[induced[pm(x*y)]] == tuple(p[n] for n in q)
print("H/{±1} -> PSL(2,3) -> Rot(T) -> A4 bijections and all 576 representative products passed")
