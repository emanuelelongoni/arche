"""Finite checks for grp.linear.finite-subgroups-of-gl2-z and
grp.linear.eg-symmetries-of-the-square-and-hexagonal-lattices."""
from collections import Counter
from itertools import product, combinations_with_replacement
from sage.all import (ZZ, GF, QuadraticField, matrix, identity_matrix,
                      PermutationGroup, DihedralGroup, CyclicPermutationGroup)
from sage.env import SAGE_VERSION

print("Sage", SAGE_VERSION)


def key(x):
    x.set_immutable()
    return x


def mat(*entries):
    return key(matrix(ZZ, 2, entries))


I = mat(1, 0, 0, 1)
orders = {1, 2, 3, 4, 6}


def torsion(x):
    # Over Q finite order iff the minimal polynomial is squarefree
    # and all its irreducible factors are cyclotomic.
    p = x.minpoly()
    return p.is_squarefree() and all(f.is_cyclotomic() for f, _ in p.factor())


box = [x for x in (mat(*t) for t in product(range(-6, 7), repeat=4))
       if abs(x.det()) == 1]
finite = [x for x in box if torsion(x)]
counts = Counter()
for x in finite:
    k = 1
    while x**k != I:
        k += 1
    assert k in orders and (x.det() == 1 or k == 2)
    counts[k] += 1
assert set(counts) == orders
print("a", len(box), "unimodular, finite orders", sorted(counts.items()),
      "infinite", len(box)-len(finite))


def close(gens):
    seen, todo = {I}, [I]
    while todo:
        x = todo.pop()
        for g in gens:
            y = key(x*g)
            if y not in seen:
                seen.add(y)
                if len(seen) > 24:
                    return None
                todo.append(y)
    return frozenset(seen)


def regular(H):
    # Faithful permutation representation by left multiplication.
    xs = sorted(H, key=lambda x: x.list())
    perms = [[xs.index(g*x)+1 for x in xs] for g in xs]
    A = PermutationGroup(perms)
    assert A.order() == len(H)
    return A


r, s = mat(0,-1,1,0), mat(1,0,0,-1)
rho, sigma = mat(0,-1,1,1), mat(1,1,0,-1)
G4, G6 = close([r,s]), close([rho,sigma])
assert rho**2 == mat(-1,-1,1,0) and rho**3 == -I and rho.trace() == 1
assert rho.inverse() == mat(1,1,-1,0) and r**2 == -I
u = QuadraticField(3, 'u').gen()
v = QuadraticField(2, 'v').gen()
P = matrix([[4,2],[0,2*u]])
assert P*rho*P.inverse() == matrix([[1,-u],[u,1]])/2
assert P*sigma*P.inverse() == s
assert {h for h in G4 if h.T*h == I} == G4
assert {h for h in G6 if h.T*h == I} == {I,key(-I),key(r*s),key(-r*s)}
for H, n, x, y, expected in [(G4,4,r,s,8*I),(G6,6,rho,sigma,mat(16,8,8,16))]:
    assert len(H) == 2*n and regular(H).is_isomorphic(DihedralGroup(n))
    assert y**2 == I and y*x*y == x.inverse() and x**n == I
    assert H == {key(x**i*z) for i in range(n) for z in [I,y]}
    assert close([x]) == {h for h in H if h.det() == 1} and len(close([x])) == n
    S = sum(h.T*h for h in H)
    assert S == expected
    a,b,_,c = S.list()
    assert a > 0 and a*c > b*b
    K = (v if n == 4 else u).parent()
    root = K(a).sqrt()
    tail = K((a*c-b*b)/a).sqrt()
    Q = matrix(K, [[abs(root),b/abs(root)],[0,abs(tail)]])
    assert Q == (2*v*I if n == 4 else P)
    assert Q.T*Q == S and Q.det()**2 == S.det()
    for h in H:
        A = Q*h*Q.inverse()
        assert h.T*S*h == S and A.T*A == I
        assert A.det() == h.det() and A.trace() == h.trace()
print("b G4 and G6: D4 and D6, relations, rotations, sums, factors and conjugations OK")


def classify(H, compare=False):
    pos = frozenset(h for h in H if h.det() == 1)
    n = len(pos)
    assert n in orders and any(close([x]) == pos for x in pos)
    if H == pos:
        target = CyclicPermutationGroup(n) if compare else None
        name = f"C{n}"
    else:
        assert len(H) == 2*n
        for y in H-pos:
            assert y != I and y*y == I and all(y*x*y*x == I for x in pos)
        # Unique normal forms x^i, x^i y with the dihedral product.
        target = DihedralGroup(n) if compare else None
        name = {1:"C2",2:"C2xC2"}.get(n,f"D{n}")
    if compare:
        assert regular(H).is_isomorphic(target)
    return name


def subgroups(H):
    # Adjoin each missing element, starting at the trivial subgroup.
    todo = [close([])]
    seen = set(todo)
    while todo:
        A = todo.pop()
        for x in H-A:
            B = close([*A,x])
            if B not in seen:
                seen.add(B)
                todo.append(B)
    return seen


subs = [subgroups(H) for H in (G4,G6)]
types = {classify(A,True) for L in subs for A in L}
assert types == {"C1","C2","C3","C4","C6","C2xC2","D3","D4","D6"}
for L, rows in zip(subs, [[([], "C1"), ([-I],"C2"), ([r],"C4"), ([s],"C2"),
                           ([-I,s],"C2xC2"), ([r,s],"D4")],
                          [([rho**2],"C3"), ([rho],"C6"), ([rho**2,sigma],"D3"),
                           ([rho,sigma],"D6")]]):
    for gens, name in rows:
        A = close(gens)
        assert A in L and classify(A) == name
print("c subgroup counts", list(map(len,subs)), "types", sorted(types))

swap = mat(0,1,1,0)
assert swap in G4 and len(close([swap])) == len(close([s])) == 2
assert s.change_ring(GF(2)) == I.change_ring(GF(2)) != swap.change_ring(GF(2))
assert all(g*s != swap*g for g in box)
U = (v/2)*mat(1,-1,1,1)
assert U.T*U == I and U.det() == 1 and U*s*U.inverse() == swap
print("d distinct mod 2, no conjugator in box, pi/4 conjugator OK")

small = [x for x in finite if max(map(abs,x.list())) <= 2]
sizes = Counter()
for pair in combinations_with_replacement(small,2):
    H = close(pair)
    if H is None:
        sizes[0] += 1
    else:
        assert len(H) in orders | {8,12}
        assert classify(H) in types
        sizes[len(H)] += 1
print("e", len(small), "generators,",sum(sizes.values()),"unordered pairs incl repeats,",
      sizes.pop(0,0),"exceeded 24, closed by size",sorted(sizes.items()))
