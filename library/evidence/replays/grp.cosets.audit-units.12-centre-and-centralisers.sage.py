"""Finite instances for 12-centre-and-centralisers. Run with sage -python."""
from sage.all import *
from sage.libs.gap.libgap import libgap
from itertools import product
from collections import Counter
from math import gcd


def exercise(n, cases, solution=False):
    suffix = ".solution" if solution else ""
    print(f"x.grp.cosets.centre-and-centralisers.{n:02}{suffix}: {cases}")


def check_subsets(X, subs, C, central):
    # Include/exclude each element. Equal states have identical continuations.
    # Compute generation from the subgroup lattice independently of commutation.
    states = Counter({(frozenset([0]), X): 1})
    for x in X:
        updated = states.copy()
        for (H, intersection), count in states.items():
            K = min((U for U in subs if H <= U and x in U), key=len)
            updated[K, intersection & C[x]] += count
        states = updated
    assert sum(states.values()) == 2**len(X)
    assert states[frozenset([0]), X] == 2  # empty set and {identity}
    assert frozenset(g for g in X if all(x in C[g] for x in ())) == X
    for H, intersection in states:
        assert intersection in subs and intersection == central[H]
    # Every nested subset pair generates a nested subgroup pair.
    for H in subs:
        for K in subs:
            if H <= K:
                assert central[K] <= central[H]


counts = Counter()


def sweep(G):
    elements = list(G.AsList())
    elements.remove(G.One())
    elements.insert(0, G.One())
    index = {x:i for i,x in enumerate(elements)}
    T = [[index[x*y] for y in elements] for x in elements]
    X = frozenset(range(len(T)))
    n = len(X)
    inv = [row.index(0) for row in T]
    # Index columns explicitly, independent of set traversal order.
    conj = [[T[T[g][x]][inv[g]] for x in range(n)] for g in range(n)]
    def members(U):
        return frozenset(index[x] for x in U.AsList())
    subs = {members(U):U for U in G.AllSubgroups()}
    normals = {members(U) for U in G.NormalSubgroups()}
    C = {x:frozenset(g for g in X if T[g][x] == T[x][g]) for x in X}
    central = {H:frozenset(g for g in X if H <= C[g]) for H in subs}
    classes = {x:frozenset(row[x] for row in conj) for x in X}
    k = len(set(classes.values()))
    Z = members(G.Centre())
    abelian = bool(G.IsAbelian())
    counts['groups'] += 1
    counts['subgroups'] += len(subs)
    counts['elements'] += n
    check_subsets(X, subs, C, central)
    assert Z == central[X] == X.intersection(*C.values())
    assert Z == {x for x in X if len(classes[x]) == 1}
    assert Z in subs and bool(subs[Z].IsAbelian()) and Z in normals
    assert (Z == X) == abelian
    for z in Z:
        for g in X:
            assert g == T[T[inv[z]][g]][z]
            assert T[g][inv[z]] == T[inv[z]][g] and inv[z] in Z

    orders = [int(x.Order()) for x in elements]
    involutions = {x for x in X if orders[x] == 2}
    if len(involutions) == 1:
        assert involutions <= Z
        counts['unique'] += 1
    for x in X:
        assert x in C[x] and C[x] in subs
        assert C[x] == {g for g in X if conj[g][x] == x}
        y = 0
        for r in range(orders[x]):
            assert C[x] <= C[y]
            if gcd(r, orders[x]) == 1:
                assert C[x] == C[y]
            y = T[y][x]
        assert y == 0
        # Exercise 13, including counterinstances to the distractor.
        left = [frozenset(T[g][c] for c in C[x]) for g in range(n)]
        right = [frozenset(T[c][g] for c in C[x]) for g in range(n)]
        assert (left == right) == (C[x] in normals)
        counts['false_H'] += int(left != right)
        for g,h in product(X, repeat=2):
            u = T[inv[h]][g]
            assert (conj[g][x] == conj[h][x]) == (conj[u][x] == x) == (u in C[x]) == (left[g] == left[h])
        images = {left[g]:conj[g][x] for g in X}
        assert set(images.values()) == classes[x]
        assert len(images) == len(classes[x]) == n // len(C[x])

    for H,U in subs.items():
        for x in H:
            assert members(U.Centralizer(elements[x])) == H & C[x]
        if H <= Z:
            assert H in normals
        assert H & central[H] == members(U.Centre())
        if H in normals:
            assert central[H] in normals
            if len(H) == 3:
                assert (H <= Z and central[H] == X) or (not H <= Z and n == 2*len(central[H]))
                counts['three'] += 1
        elif central[H] not in normals:
            counts['counter'] += 1

    d = n // len(Z)
    assert not is_prime(d) and (d > 3 or abelian)
    assert sum(T[x][y] == T[y][x] for x in X for y in X) == k*n
    factors = list(ZZ(n).factor())
    if len(factors) == 1:
        p,a = factors[0]
        counts['powers'] += 1
        assert len(Z) > 1
        if a == 3 and not abelian:
            counts['cubes'] += 1
            assert len(Z) == p and k == p**2+p-1
            assert all(len(C[x]) == p**2 for x in X-Z)
    for degree in range(1,5):
        if factorial(degree) == n and G.IdGroup() == libgap.SymmetricGroup(degree).IdGroup():
            counts['symmetric'] += 1
            assert Z == (X if degree <= 2 else {0})
    if n >= 6 and n%2 == 0 and G.IdGroup() == libgap.DihedralGroup(n).IdGroup():
        counts['dihedral'] += 1
        # Test every presentation by a rotation and a reflection.
        presentations = 0
        m = n//2
        for r in X:
            if orders[r] != m:
                continue
            R = [0]
            for j in range(1,m):
                R.append(T[R[-1]][r])
            for s in involutions - set(R):
                if T[s][r] != T[inv[r]][s]:
                    continue
                presentations += 1
                F = [T[y][s] for y in R]
                assert set(R+F) == X
                for j in range(m):
                    assert C[R[j]] == (X if 2*j%m == 0 else set(R))
                    assert C[F[j]] == {y for i in range(m) if 2*i%m == 0 for y in (R[i],F[(j+i)%m])}
                    assert len(classes[R[j]]) == (1 if 2*j%m == 0 else 2)
                    assert len(classes[F[j]]) == m//gcd(m,2)
                assert k == (m+(3 if m%2 else 6))//2
        assert presentations


for size in range(1,25):
    for i in range(1,int(libgap.NumberSmallGroups(size))+1):
        sweep(libgap.SmallGroup(size,i))
assert counts['groups'] == 74 and counts['subgroups'] == 989
assert counts['symmetric'] == 4 and counts['dihedral'] == 10 and counts['cubes'] == 2
assert counts['counter'] and counts['false_H']
bound = "All 74 SmallGroups types of orders 1-24"
print(f"grp.cosets.centraliser: {bound}, all {counts['elements']} elements, conjugation criterion, self-membership, subgroup and generation identities for every subset including empty by counted states, inclusion reversal for all nested generated subgroups, restrictions to all 989 subgroups.")
print(f"grp.cosets.centre: {bound}, full centraliser, intersection and singleton classes, abelian subgroup, normality of all central subgroups, whole group iff abelian.")
exercise(6, f"{bound}, every central z and every g, g = z^-1 g z, inverse commutation and centrality.")
exercise(10, f"{bound}, all involutions in the {counts['unique']} unique-involution groups and all {counts['three']} normal order-three subgroups, centrality or index two.")
exercise(13, f"{bound}, every x,g,h, conjugation equivalences, left coset bijection and class size, line H fails for {counts['false_H']} choices of group and x.")
exercise(14, f"{bound}, centre index never prime and index at most three implies abelian.")
exercise(15, f"{bound}, all 989 subgroups, intersection with centraliser equals own centre, normality implication, {counts['counter']} nonnormal subgroups with nonnormal centraliser.")
exercise(18, f"All {counts['powers']} SmallGroups types of prime-power orders 2-24, centre size greater than one.")


def commuting(G, x):
    return {g for g in G if g*x == x*g}


def centre(G):
    return {x for x in G if len(commuting(G,x)) == len(G)}


def orbit(G, x):
    return frozenset(g*x*~g for g in G)


def pairs(G):
    return sum(x*y == y*x for x,y in product(G, repeat=2))


S = SymmetricGroup(3)
e, t, c = S.one(), S("(1,2)"), S("(1,2,3)")
A = {g for g in S if g.sign() == 1}
assert A == {e,c,c**2} and len(A) == 3 and c**3 == e
assert {(c**2)**j for j in range(3)} == A
# In Z x S3 compare both integer coordinates as polynomials in arbitrary m.
# Integer units are precisely the possible k with ka = 1.
m = PolynomialRing(ZZ, 'm').gen()
assert ZZ(1).additive_order() == infinity and {s*d for d in divisors(1) for s in (-1,1)} == {-1,1}
for r,second,expected in [(0,e,set(S)), (1,c,A), (2,S("(1,3,2)"),A), (3,e,set(S))]:
    a,b = sum([ZZ(1)]*r, ZZ(0)), c**r
    assert (a,b) == (r,second)
    assert {g for g in S if (m+a,g*b) == (a+m,b*g)} == expected
assert A < set(S)
witness = "Z x S3, (1,(123)) of infinite order, powers 0,1,2,3 with S3 centraliser factors S3,A3,A3,S3 for symbolic integer first coordinate"
exercise(9, f"{bound}, all elements and all exponent residues modulo element order, inclusion and coprime equality. {witness}.")
exercise(9, witness + ", square cycle generates A3, integer units +/-1.", True)

# Realise Q8 by the eight signed quaternion basis elements.
B = QuaternionAlgebra(QQ,-1,-1)
Q = {s*x for x in [B.one(),*B.gens()] for s in [-1,1]}
assert len(Q) == 8 and all(x*y in Q for x,y in product(Q, repeat=2))
assert {x for x in Q if x != 1 and x*x == 1} == {-B.one()} <= centre(Q)
# Sage permutation multiplication acts left to right, so reverse the factors.
assert ~t*c*t == S("(1,3,2)") == ~c
assert all(~g*x*g in A for g in S for x in A)
assert set(S).intersection(*(commuting(S,x) for x in A)) == A and len(S) == 2*len(A)
D = set(product(Zmod(3), S))
N = {(a,e) for a in Zmod(3)}
assert len(N) == 3 and len(D) == 18
assert all((a+b,x*y) == (b+a,y*x) for (a,x),(b,y) in product(N,D))
for x in A-{e}:
    assert {e,x,~x} == A and x.order() == 3
    assert orbit(S,x) == {x,~x} and commuting(S,x) == A
for x in Zmod(3):
    if x != 0:
        assert {Zmod(3)(0),x,-x} == set(Zmod(3)) and x.additive_order() == 3
exercise(10, "Q8 unique central involution -1, S3 normal A3, (12) sends (123) to (132), centraliser A3 of index 2, central C3 x {e} in C3 x S3, both generators in each order-three subgroup.", True)

assert [i for i in srange(0,4) if i > 0] == [1,2,3]
assert [i for i in range(1,4) if not is_prime(i)] == [1]
exercise(14, "Positive integers at most 3 are 1,2,3 and only 1 is nonprime.", True)
H = {e,t}
assert t**2 == e and commuting(S,t) == set(S).intersection(*(commuting(S,x) for x in H)) == H
assert any(~g*t*g not in H for g in S)
exercise(15, "S3, {e,(12)} equals its centraliser and that of (12), and is not normal.", True)


def dihedral(n):
    G = DihedralGroup(n)
    r,s = G.gens()
    assert r.order() == n and s.order() == 2 and len(G) == 2*n
    R = [r**j for j in range(n)]
    F = [s*x for x in R]  # lesson's r^j s
    assert set(R+F) == set(G)
    d = gcd(n,2)
    vertex_axes = set()
    for k,(x,y) in enumerate(zip(R,F)):
        assert x*s == s*~x
        assert commuting(G,x) == (set(G) if 2*k%n == 0 else set(R))
        assert orbit(G,x) == {x,~x}
        assert len(orbit(G,x)) == (1 if 2*k%n == 0 else 2)
        expected = {G.one(),y}
        if d == 2:
            expected.update([R[n//2],F[(k+n//2)%n]])
            # The polygon action on vertices and on adjacent vertex pairs.
            fixed = sum(y(i) == i for i in range(1,n+1))
            assert fixed in (0,2)
            if fixed:
                vertex_axes.add(y)
            edges = [{i,r(i)} for i in range(1,n+1)]
            assert sum({y(i) for i in edge} == edge for edge in edges) == 2-fixed
        assert commuting(G,y) == expected
        assert len(orbit(G,y)) == n//d
        for j,(u,v) in enumerate(zip(R,F)):
            assert x*v == F[(j-k)%n] and v*y == R[(k-j)%n]
            assert (v*y == y*v) == (2*(k-j)%n == 0)
            assert ~u*y*u == F[(k+2*j)%n] and ~v*y*v == F[(2*j-k)%n]
    rotations = {orbit(G,x) for x in R}
    reflections = {orbit(G,x) for x in F}
    if d == 2:
        assert frozenset(vertex_axes) in reflections and frozenset(set(F)-vertex_axes) in reflections
    assert len(rotations) == d+(n-d)//2 and len(reflections) == d
    k = len(rotations | reflections)
    b = 3*d
    assert k == (n+b)//2
    if n <= 6:
        assert k == [3,5,4,6][n-3]
    count = pairs(G)
    assert count == sum(len(commuting(G,x)) for x in G) == n*n+b*n == 2*n*k
    ratio = QQ(count)/(2*n)**2
    assert ratio == QQ(n+b)/(4*n) <= QQ(5)/8
    assert (ratio == QQ(5)/8) == (n == 4)


for n in range(3,21):
    dihedral(n)
# At u = 1/n the two stated rational functions extend regularly to u = 0.
u = PolynomialRing(QQ, "u").fraction_field().gen()
for b in (3,6):
    f = (1/u+b)/(4/u)
    assert f.denominator()(0) != 0 and f(0) == QQ(1)/4
exercise(16, "SmallGroups dihedral types of orders 6,8,...,24 with every rotation/reflection generator pair, plus D_n for n=3..20, all centralisers, class sizes and counts, commuting pairs and comparison with order times class count.")
exercise(16, "D_n for n=3..20, all rotation and reflection centralisers, products, conjugates, class sizes and totals (3,5,4,6 for n=3..6), even vertex/edge axes, commuting counts and proportions, maximum 5/8 at n=4 in this range, both stated proportions at reciprocal parameter zero give 1/4.", True)

for G,n,k,total in [(S,6,3,18),(AlternatingGroup(4),12,4,48),(SymmetricGroup(4),24,5,120)]:
    classes = {orbit(G,x) for x in G}
    assert len(G) == n and len(classes) == k and pairs(G) == total == n*k
    if n == 24:
        reps = [G(w) for w in ["()","(1,2)","(1,2)(3,4)","(1,2,3)","(1,2,3,4)"]]
        assert {orbit(G,x) for x in reps} == classes
        assert all(orbit(G,x) == {y for y in G if x.cycle_type() == y.cycle_type()} for x in reps)
named = "S3, A4, S4 respectively 3*6=18, 4*12=48, 5*24=120 commuting ordered pairs."
exercise(17, f"{bound}, all ordered pairs counted against class count times order. {named}")
exercise(17, named + " S4 representatives e,(12),(12)(34),(123),(1234) and their cycle types.", True)


def unitriangular(p):
    F = GF(p)
    G = set()
    for a,b,c in product(F, repeat=3):
        x = matrix(F, [[1,a,b],[0,1,c],[0,0,1]])
        x.set_immutable()
        G.add(x)
    entries = {tuple(x.list()) for x in G}
    assert len(G) == p**3 and all(tuple((x*y).list()) in entries for x,y in product(G,repeat=2))
    return G


D4 = set(DihedralGroup(4))
U2,U3 = unitriangular(2),unitriangular(3)
D4C2 = DihedralGroup(4).direct_product(CyclicPermutationGroup(2), maps=False)
for G,p in [(D4,2),(Q,2),(U2,2),(U3,3),(D4C2,2)]:
    Z = centre(G)
    assert len(Z) == (4 if len(G) == 16 else p)
    assert len(G) in (p**3,p**4)
    for x in G:
        conj = [g*x*~g for g in G]
        size = len({tuple(y.list()) for y in conj} if G is U2 or G is U3 else set(conj))
        assert size*len(commuting(G,x)) == len(G)
        assert (size == 1) == (x in Z) and (size == 1 or size%p == 0)
assert len(D4C2) == 16
exercise(18, "D4, Q8, UT3(F2), UT3(F3), D4 x C2, centre sizes 2,2,2,3,4 respectively, all class sizes and centraliser indices.", True)

for n in range(1,5):
    G = SymmetricGroup(n)
    assert len(G) == factorial(n)
    assert centre(G) == (set(G) if n < 3 else {G.one()})
    if n <= 2:
        assert len(G) == n and G.is_abelian()
exercise(19, "SmallGroups representatives and permutation models of S1,S2,S3,S4, centres respectively whole, whole, trivial, trivial.")
exercise(19, "S1 and S2 of orders 1 and 2, both abelian and equal to their centres.", True)

for G,p,k in [(D4,2,5),(Q,2,5),(U3,3,11)]:
    Z = centre(G)
    assert len(G) == p**3 and len(Z) == p
    classes = set()
    for x in G:
        if x not in Z:
            assert len(commuting(G,x)) == p**2
        if G is U3:
            K = frozenset(tuple((g*x*~g).list()) for g in G)
        else:
            K = orbit(G,x)
        assert len(K) == (1 if x in Z else p)
        classes.add(K)
    assert len(classes) == k == p**2+p-1
    assert QQ(pairs(G))/len(G)**2 == QQ(k)/p**3
    if p == 2:
        assert QQ(k)/p**3 == QQ(5)/8
exercise(22, "Both nonabelian prime-cube SmallGroups types through order 24 and named D4,Q8, centre size 2, every noncentral centraliser size 4, five classes.")
exercise(22, "D4,Q8,UT3(F3), centre sizes 2,2,3, noncentral centraliser sizes 4,4,9, classes of sizes 1 or p with totals 5,5,11, commuting probabilities 5/8,5/8,11/27.", True)
