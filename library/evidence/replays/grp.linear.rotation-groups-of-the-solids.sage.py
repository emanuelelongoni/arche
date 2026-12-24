"""Exact orthogonal stabilizers via images of an ordered basis."""
from collections import Counter
from itertools import product, permutations, combinations
from sage.all import (QuadraticField, matrix, vector, identity_matrix,
                      diagonal_matrix, PermutationGroup, AlternatingGroup)
from sage.env import SAGE_VERSION

print("Sage", SAGE_VERSION)
K = QuadraticField(5, 's')
p = (1 + K.gen()) / 2
q = 1 / p
E = identity_matrix(K, 3)


def frozen(x):
    x.set_immutable()
    return x


def v(*xs):
    return frozen(vector(K, xs))


def families(seed):
    return [v(*t[i:], *t[:i]) for i in range(3)
            for t in product(*[(a, -a) if a else (0,) for a in seed])]


T = [v(1,1,1), v(1,-1,-1), v(-1,1,-1), v(-1,-1,1)]
C = families((1,1,1))[:8]
O = families((1,0,0))
I = families((0,1,p))
D = C + families((q,0,p))


def symmetries(X):
    B = next(b for t in combinations(X, 3)
             if (b := matrix(K, t).transpose()).det())
    inv = B.inverse()
    group = set()
    for t in permutations(X, 3):
        m = matrix(K, t).transpose() * inv
        if m.transpose()*m == E and {frozen(m*x) for x in X} == set(X):
            assert m.det() in (-1, 1)
            group.add(frozen(m))
    return group


def order(m):
    a = E
    for n in range(1, 121):
        a = a*m
        if a == E:
            return n
    raise AssertionError(m)


sym, rot = {}, {}
for name, X, size, counts in [
        ('T', T, 12, {1:1, 2:3, 3:8}),
        ('C', C, 24, {1:1, 2:9, 3:8, 4:6}),
        ('O', O, 24, {1:1, 2:9, 3:8, 4:6}),
        ('I', I, 60, {1:1, 2:15, 3:20, 5:24}),
        ('D', D, 60, {1:1, 2:15, 3:20, 5:24})]:
    S = sym[name] = symmetries(X)
    G = rot[name] = {m for m in S if m.det() == 1}
    assert len(S) == 2*size and len(G) == size
    assert Counter(map(order, G)) == counts
    assert (frozen(-E) in S) == (name != 'T')
    print(f"{name}: Rot {size}, Sym {2*size}, orders {counts}, -Id in Sym {name != 'T'}")

signed = {frozen(matrix(K, [a*x for a,x in zip(signs, rows)]))
          for rows in permutations(E.rows()) for signs in product([1,-1], repeat=3)}
assert sym['C'] == sym['O'] == signed
assert rot['C'] == rot['O'] == {m for m in signed if m.det() == 1}
assert sym['I'] == sym['D'] and rot['I'] == rot['D']
print("Dual groups coincide for both pairs, cube groups are the signed permutations by determinant")


def action(m, X, pairs=False):
    def index(y):
        return X.index(-y if pairs and y not in X else y) + 1
    return tuple(index(m*x) for x in X)


def sign(t):
    return (-1)**sum(a > b for a,b in combinations(t, 2))


s4 = set(permutations(range(1,5)))
assert {action(m,T) for m in rot['T']} == {t for t in s4 if sign(t) == 1}
assert {action(m,T,True) for m in rot['C']} == s4
assert {action(m,T) for m in sym['T']} == s4
assert all(m.det() == sign(action(m,T)) for m in sym['T'])
odd = sym['T'] - rot['T']
assert sum((m-E).rank() == 1 for m in odd) == sum(order(m) == 4 for m in odd) == 6
print("Faithful T vertices (A4 and S4, det = sign, 6 reflections and 6 improper order 4), C diagonals (S4)")
image = PermutationGroup([list(action(m,I)) for m in rot['I']])
assert image.order() == 60 and image.is_isomorphic(AlternatingGroup(5))
print("Icosahedral vertex action faithful with image isomorphic to A5")

halves = [frozen(diagonal_matrix(t)) for t in T[1:]]
cycle = frozen(matrix(K, [[0,0,1],[1,0,0],[0,1,0]]))
R = frozen(matrix(K, [[q,-p,1],[p,1,q],[-1,q,p]]) / 2)
gens = halves + [cycle,R]
assert set(gens) <= rot['I'] and order(R) == 5 and order(cycle) == 3
H = {frozen(E)}
todo = [E]
while todo:
    a = todo.pop()
    for b in gens:
        c = frozen(a*b)
        if c not in H:
            H.add(c)
            todo.append(c)
assert H == rot['I']
print("D1,D2,D3,C,R generate all 60 rotations, C and R have orders 3 and 5")


def check_cycles(X, cycles):
    seen = []
    for row in cycles:
        for a,b in zip(row, row[1:] + row[:1]):
            assert R*a == b and R*(-a) == -b
            seen.extend([a, frozen(-a)])
    assert len(seen) == len(set(seen)) == len(X) and set(seen) == set(X)


check_cycles(I, [[v(0,1,p)], [v(1,p,0),v(-1,p,0),v(-p,0,1),v(0,-1,p),v(p,0,1)]])
check_cycles(D, [[v(1,1,1),v(0,p,q),v(-1,1,1),v(-q,0,p),v(q,0,p)],
                 [v(1,-1,1),v(p,q,0),v(0,p,-q),v(-p,q,0),v(-1,-1,1)]])
print("R cycles including antipodes match on all 12 and 20 vertices")
faces = [t for t in combinations(I,3)
         if all((a-b).dot_product(a-b) == 4 for a,b in combinations(t,2))]
assert len(faces) == 20 and {frozen(sum(t)/p**2) for t in faces} == set(D)
print("20 equilateral triples of side 2 give D by scaled sums")

axes = E.columns()
pairs = {m:action(m,axes,True) for m in rot['C']}
kernel = {m for m,t in pairs.items() if t == (1,2,3)}
assert kernel == {E,*halves} and all(m*m == E for m in kernel)
assert halves[0]*halves[1] == halves[2] and len(set(pairs.values())) == 6
print("Face pairs: image S3, kernel {Id,D1,D2,D3} Klein four")
g = frozen(matrix(K, [[-1,0,0],[0,0,1],[0,-1,0]]))
assert g in sym['T'] and order(g) == 4 and action(g,T) == (3,4,2,1)
assert all(not ((a**4,c**4) == (E,1) and (a**2,c**2) != (E,1)) for a in rot['T'] for c in (1,-1))
print("T witness g acts by (1 3 2 4), order 4 absent in A4 x C2")
