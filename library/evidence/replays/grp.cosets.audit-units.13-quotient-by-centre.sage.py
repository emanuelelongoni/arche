"""Finite computations for lesson 13, using Sage's embedded SmallGroups library."""
from sage.all import *
from sage.libs.gap.libgap import libgap as gap
from itertools import product


def report(number, cases):
    print(f"x.grp.cosets.quotient-by-centre.{number}: {cases}")


def iso(G, H):
    return G.IdGroup() == H.IdGroup()


def centreless(G):
    return int(G.Centre().Size()) == 1


def comm(x, y):
    return x*y*x**-1*y**-1


groups = [gap.SmallGroup(n, i) for n in range(1, 25)
          for i in range(1, int(gap.NumberSmallGroups(n))+1)]
assert len(groups) == 74
scope = "All 74 SmallGroups types of orders 1-24"
V4 = gap.ElementaryAbelianGroup(4)
Q = gap.QuaternionGroup(8)
D = gap.DihedralGroup(8)
S = gap.SymmetricGroup(3)
C = gap.CyclicGroup
direct = gap.DirectProduct

assert divisors(4) == [1, 2, 4] and is_prime(2) and is_prime(3)
four = [G for G in groups if G.Size() == 4 and not G.IsCyclic()]
assert len(four) == 1 and iso(four[0], V4)
assert sorted(int(x.Order()) for x in four[0].AsList()) == [1, 2, 2, 2]
print("grp.cosets.central-quotient-not-prime.proof-prime-order-is-cyclic: "
      "2 and 3 prime, divisors of 4, sole noncyclic order-4 type V4 with orders 1,2,2,2.")
assert not is_prime(1)
print("grp.cosets.central-quotient-not-prime.proof-factor-through-a-centraliser: "
      "1 is not prime.")
assert QQ(1 + QQ(1)/4)/2 == QQ(5)/8
assert [(a, 4//a) for a in divisors(4) if 1 < a < 4] == [(2, 2)]
print("grp.cosets.commuting-probability.proof-bound-centralisers-and-centre: "
      "(1+1/4)/2 = 5/8 and only factorisation of 4 with both factors >1 is 2 times 2.")

for G in groups:
    n, z = int(G.Size()), int(G.Centre().Size())
    assert (n//z < 4) == (4*z > n)
    if n//z < 4 or 4*z > n:
        assert G.IsAbelian()
    if is_prime_power(n) and n > 1:
        assert z > 1
        if n == int(ZZ(n).prime_divisors()[0])**2:
            assert G.IsAbelian()
report("08", scope + ", centre index <4 and centre size >|G|/4 implications, "
       "nontrivial prime-power centres and abelian prime-square cases (4,9).")
assert list(range(1, 4)) == [1, 2, 3]
assert [d for d in range(1, 4) if not is_prime(d)] == [1]
report("08.solution", "Positive indices below 4 are 1,2,3 with primes 2,3.")

for G in groups:
    X = list(G.AsList())
    Z = set(G.Centre().AsList())
    # Compose as functions, with the rightmost map applied first.
    maps = {g: {x:g*x*g**-1 for x in X} for g in X}
    for g, f in maps.items():
        assert set(f.values()) == set(X)
        for x in X:
            assert maps[g**-1][f[x]] == x
            for y in X:
                assert f[x*y] == f[x]*f[y]
    for g, h in product(X, repeat=2):
        assert (maps[g] == maps[h]) == (h**-1*g in Z)
        assert all(maps[g][maps[h][x]] == maps[g*h][x] for x in X)
    inner = gap.Group([gap.InnerAutomorphism(G, g) for g in X])
    assert int(inner.Size()) == len({tuple(f.values()) for f in maps.values()})
    aut = G.AutomorphismGroup()
    if inner.IsCyclic():
        assert G.IsAbelian()
    if aut.IsCyclic():
        assert G.IsAbelian()
report("09", scope + ", all conjugations, products, inverses, compositions and "
       "equal-map criteria on all elements, cyclic Inn and cyclic Aut implications.")

for G in groups:
    if not G.IsAbelian():
        Z = set(G.Centre().AsList())
        orders = [int(x.Order()) for x in G.AsList() if x not in Z]
        assert max(orders) > 2
report("14", scope + ", all noncentral element orders in each nonabelian group, maximum >2.")


def dihedral_generators(G, n):
    r = next(x for x in G.AsList() if x.Order() == n)
    s = next(x for x in G.AsList() if x not in G.Centre() and x.Order() == 2)
    assert s*r*s == r**-1 and gap.Group([r, s]) == G
    return r, s


r, s = dihedral_generators(D, 4)
i, j = list(Q.GeneratorsOfGroup())[:2]
k = i*j
minus = i**2
assert gap.Group([i, j]) == Q and j**2 == k**2 == minus != Q.One()
assert j*i == minus*k and minus.Order() == 2
for G, expected in [(S, {gap.eval("(1,2,3)"), gap.eval("(1,3,2)")}),
                    (D, {r, r**-1}), (Q, {u*t for u in (i,j,k) for t in (Q.One(),minus)})]:
    assert {x for x in G.AsList() if x not in G.Centre() and x.Order() > 2} == expected
# Every nontranslation acts as t -> a-t with arbitrary integer a.
R = PolynomialRing(ZZ, names=("a", "t"))
a, t = R.gens()
assert a-t != t and a-(a-t) == t
report("14.solution", "Both S3 3-cycles, D4 rotations r^±1 and Q8 ±i,±j,±k "
       "exactly the noncentral elements of order >2, symbolic reflection t -> a-t has order 2.")


def containing(G, Z, size):
    return {frozenset(H.AsList()) for H in G.AllSubgroups()
            if H.Size() == size and H.IsSubgroup(Z)}


def check_cube(G, p):
    Z = G.Centre()
    assert G.Size() == p**3 and not G.IsAbelian() and Z.Size() == p
    quotient = G.FactorGroup(Z)
    assert quotient.Size() == p**2 and not quotient.IsCyclic()
    assert all(x.Order() == p for x in quotient.AsList() if x != quotient.One())
    family = set()
    for x in G.AsList():
        assert x**p in Z
        if x not in Z:
            H = gap.Group(list(Z.AsList())+[x])
            assert H.IsAbelian() and H.Size() == p**2 and H == G.Centralizer(x)
            family.add(frozenset(H.AsList()))
    assert family == containing(G, Z, p**2) and len(family) == p+1
    assert set.union(set(), *family) == set(G.AsList())
    return family


cubes = [G for G in groups if G.Size() == 8 and not G.IsAbelian()]
assert len(cubes) == 2 and {tuple(g.IdGroup()) for g in cubes} == {tuple(g.IdGroup()) for g in (D,Q)}
for G in cubes + [D,Q]:
    check_cube(G, 2)
report("15", scope + ", both nonabelian prime cubes D4,Q8 (also checked explicitly), "
       "centre, all quotient orders, powers, generated subgroups and centralisers, "
       "three order-4 subgroups over the centre and full coverage.")


def unitriangular(p):
    F = gap.GF(p)
    one, zero = F.One(), F.Zero()
    A = gap([[one,one,zero],[zero,one,zero],[zero,zero,one]])
    B = gap([[one,zero,zero],[zero,one,one],[zero,zero,one]])
    G = gap.Group([A,B])
    assert G.Size() == p**3
    return G


U3 = unitriangular(3)
for G in (D,Q):
    assert G.Centre().Size() == 2 and iso(G.FactorGroup(G.Centre()), V4)
assert containing(D, D.Centre(), 4) == {
    frozenset(r**a for a in range(4)),
    frozenset([D.One(), r**2, s, r**2*s]),
    frozenset([D.One(), r**2, r*s, r**3*s])}
assert containing(Q, Q.Centre(), 4) == {
    frozenset([Q.One(),minus,x,minus*x]) for x in (i,j,k)}
assert U3.Centre().Size() == 3 and len(containing(U3,U3.Centre(),9)) == 4
report("15.solution", "Both nonabelian order-8 types D4,Q8, centres of order 2, V4 quotients, "
       "exact three listed subgroups each, UT3(F3) order 27 with four order-9 subgroups over its centre.")

for G in groups:
    n, Z = int(G.Size()), G.Centre()
    if n == 12:
        assert Z.Size() != 3
    if not iso(G.FactorGroup(Z), V4):
        continue
    X = set(G.AsList())
    assert n % 8 == 0 and any(x.Order() == 2 for x in Z.AsList())
    for x in X:
        assert x**2 in Z and len({g*x*g**-1 for g in X}) in (1,2)
        for y in X:
            assert comm(x,y)**2 == G.One()
    family = containing(G,Z,n//2)
    assert len(family) == 3 and set.union(set(), *family) == X
    for H in family:
        assert gap.Group(list(H)).IsAbelian()
        for x in H - set(Z.AsList()):
            assert set(G.Centralizer(x).AsList()) == H
report("16", scope + ", all V4 central quotients, all squares, classes, commutator squares, "
       "central involution, three abelian index-2 subgroups over the centre, centralisers, "
       "coverage and divisibility by 8, no order-12 group with centre of order 3.")
assert all(x**2 == V4.One() for x in V4.AsList())
assert len(containing(V4, V4.TrivialSubgroup(), 2)) == 3
assert 12//3 == 4 and 3 % 2 == 1 and 4 == 2*2
report("16.solution", "V4 squares and three order-2 subgroups, 4 = 2 times 2, 12/3 = 4 and 3 odd.")

witnesses = set()
for G in groups:
    Z = set(G.Centre().AsList())
    for N in G.NormalSubgroups():
        F = G.FactorGroup(N)
        a0, b0 = centreless(N), centreless(F)
        assert Z.intersection(N.AsList()) <= set(N.Centre().AsList())
        if b0:
            assert Z <= set(N.AsList())
        if a0 and b0:
            assert centreless(G)
        witnesses.add((a0,b0,centreless(G)))
assert {(False,True,False),(True,False,False),(False,False,True)} <= witnesses
report("17", scope + ", all normal subgroups, both centre inclusions, centreless extension, "
       "counterexamples to dropping either hypothesis and to the converse.")


def projections(A, B):
    G = direct(A,B)
    first, second = G.Projection(1), G.Projection(2)
    assert first.IsGroupHomomorphism() and second.IsGroupHomomorphism()
    assert first.IsSurjective() and second.IsSurjective()
    N1, N2 = second.Kernel(), first.Kernel()
    assert G.IsNormal(N1) and G.IsNormal(N2)
    assert iso(N1,A) and iso(N2,B)
    assert iso(G.FactorGroup(N1),B) and iso(G.FactorGroup(N2),A)
    assert {(first.Image(x),second.Image(x)) for x in G.AsList()} == set(product(A.AsList(),B.AsList()))
    return G,N1,N2


A = C(2)
u = A.GeneratorsOfGroup()[0]
assert {u**a for a in range(2)} == set(A.AsList())
assert all(u**a*u**b == u**((a+b)%2) for a,b in product(range(2),repeat=2))
G,N1,N2 = projections(A,S)
assert centreless(S) and G.Centre() == N1 == N1.Centre() and N1.Size() == 2
assert centreless(N2) and centreless(G.FactorGroup(N1))
assert G.FactorGroup(N2).Centre().Size() == 2
A3 = gap.AlternatingGroup(3)
assert S.IsNormal(A3) and A3.IsAbelian() and A3.Centre().Size() == 3
assert S.FactorGroup(A3).Size() == S.FactorGroup(A3).Centre().Size() == 2
G,N1,N2 = projections(S,S)
assert centreless(G) and centreless(N1) and centreless(G.FactorGroup(N1))
report("17.solution", "C2 addition mod 2, both factors in C2 x S3, A3 in S3, "
       "first factor in S3 x S3, normality, centres, quotient types and product projections.")


def bound(p):
    return QQ(p**2+p-1)/p**3


def probability(G):
    assert not G.IsAbelian()
    n = int(G.Size())
    p = int(ZZ(n).prime_divisors()[0])
    pairs = sum(1 for x,y in product(G.AsList(), repeat=2) if x*y == y*x)
    assert pairs == n*len(G.ConjugacyClasses())
    fraction = QQ(pairs)/n**2
    assert fraction <= bound(p)
    assert (fraction == bound(p)) == (n == p**2*int(G.Centre().Size()))
    assert fraction != QQ(5)/8 or n % 2 == 0
    assert n % 2 == 0 or fraction <= QQ(11)/27
    return fraction


for G in groups:
    if not G.IsAbelian():
        probability(G)
F21, = [G for G in groups if G.Size() == 21 and not G.IsAbelian()]
assert centreless(F21) and len(F21.ConjugacyClasses()) == 5
assert probability(F21) == QQ(5)/21 < bound(3)
assert probability(U3) == bound(3) == QQ(11)/27
assert bound(2) == QQ(5)/8
report("19", scope + " and UT3(F3), all pairs in nonabelian cases, least-prime bound "
       "(p^2+p-1)/p^3 with equality iff centre index p^2, odd-order bound 11/27, "
       "UT3(F3) 11/27 and centreless order-21 group with five classes 5/21.")

# Reproduce the constructions in lessons/groups/cosets/checks/quotient_by_centre.py.
D5, D6, D8 = [gap.DihedralGroup(n) for n in (10,12,16)]
dic = gap.SmallGroup(12,1)
assert any(x.Order() == 3 and y.Order() == 4 and y*x*y**-1 == x**-1
           for x,y in product(dic.AsList(),repeat=2))
examples = [S,gap.SymmetricGroup(4),gap.AlternatingGroup(4),D,D5,D6,D8,Q,U3,
            unitriangular(2),dic,direct(D,C(2)),direct(D,C(3)),direct(Q,C(3)),
            direct(S,C(2)),unitriangular(5),D5,D6,F21]
assert len(examples) == 19 and len({id(G) for G in examples}) == 17
values = [probability(G) for G in examples]
assert len(U3.ConjugacyClasses()) == 11 and values[8] == QQ(11*27)/27**2 == bound(3)
assert values[-1] == QQ(5*21)/21**2 < bound(3) and centreless(F21)
assert bound(2) == QQ(4+2-1)/8 == QQ(5)/8 and bound(3) == QQ(9+3-1)/27
report("19.solution", "All pairs for S3,S4,A4,D4,D5,D6,D8,Q8,UT3(F3),UT3(F2),Dic3,"
       "D4 x C2,D4 x C3,Q8 x C3,S3 x C2,UT3(F5),D5,D6,C7:C3 (17 constructions, two repeats), "
       "least-prime bound and equality, 5/8 at p=2, 11 classes and 11/27 for UT3(F3), 5/21 for C7:C3.")


def cyclic_normal(G):
    return all([G.IsNormal(gap.Group([x])) for x in G.AsList()])


def check_pairs(G, powers=False):
    X = list(G.AsList())
    cycles = {x:[x**a for a in range(int(x.Order()))] for x in X}
    for x in X:
        assert 0 < x.Order() <= G.Size() and x**int(x.Order()) == G.One()
        for y in X:
            c = comm(x,y)
            assert c in cycles[x] and c in cycles[y]
            assert x*c == c*x and y*c == c*y
            if x*y != y*x:
                assert c != G.One() and 1 < c.Order() <= G.Size()
                assert c**int(c.Order()) == G.One()
            if powers:
                period = lcm(len(cycles[c]),len(cycles[y]))
                for a in range(period):
                    assert x*y**a*x**-1 == c**a*y**a


eligible = []
for G in groups:
    if not G.IsAbelian() and cyclic_normal(G):
        eligible.append(G)
        check_pairs(G)
assert eligible and cyclic_normal(Q) and not Q.IsAbelian()
assert comm(i,j) == i**2 == j**2 and minus in Q.Centre()
# In additive Z the multiple map n -> n*1 is injective (unit coefficient).
assert a+t == t+a and a+t-a == t and (a*ZZ.one()).coefficient(a) == 1
report("20", scope + ", every cyclic subgroup in nonabelian types, all elements and pairs "
       "in qualifying types (orders, commutator membership and commutation), Q8 i,j, "
       "additive Z symbolic conjugation and unit multiple map.")
assert i**-1 == minus*i and j**-1 == minus*j
assert comm(i,j) == i*j*(minus*i)*(minus*j) == k*i*j == k*k == minus
assert minus == i**2 == j**2 and minus in Q.Centre() and minus**2 == Q.One()
assert a+t-a == t and a*ZZ.one() == a
for n in (1,2,3,5,6):
    G = direct(Q,C(n))
    assert G.Size() == 8*n and cyclic_normal(G)
    assert all(G.IsNormal(H) for H in G.AllSubgroups())
    check_pairs(G, powers=True)
report("20.solution", "Additive Z symbolic conjugation and n times 1, Q8 inverses, "
       "[i,j]=k^2=i^2=j^2=-1 central of order 2, Q8 x Cn for n=1,2,3,5,6 "
       "all subgroups normal, all pairs in (a) and conjugation powers modulo the joint period.")


def type_id(G):
    return tuple(int(v) for v in G.IdGroup())


E = gap.ElementaryAbelianGroup(8)
B = direct(C(4),C(2))
catalogue = [C(n) for n in range(1,9)] + [V4,S,B,E,D,Q]
assert len(catalogue) == 14
assert {type_id(G) for G in catalogue} == {type_id(G) for G in groups if G.Size() <= 8}
assert len({type_id(G) for G in catalogue}) == 14
observed = set()
for G in groups:
    F = G.FactorGroup(G.Centre())
    if F.Size() <= 8:
        observed.add(type_id(F))
assert observed == {type_id(G) for G in (C(1),V4,S,D)}

# Bit 0 represents the first coordinate in F2^3. XOR adds vectors.
V = range(8)


def beta(u,v):
    a,b = u & 1,(u >> 1) & 1
    d,e = (v >> 1) & 1,(v >> 2) & 1
    return (a*d) | ((a*e) << 1) | ((b*e) << 2)


for u,v,w in product(V,repeat=3):
    assert beta(u^v,w) == beta(u,w)^beta(v,w)
    assert beta(u,v^w) == beta(u,v)^beta(u,w)
for u in range(1,8):
    v = 2 if u & 1 else 1
    assert (beta(u,v)^beta(v,u)) & (2 if u == 4 else 1)

X = set(product(V,repeat=2))
T = {x:{y:(x[0]^y[0],x[1]^y[1]^beta(x[0],y[0])) for y in X} for x in X}
assert len(X) == 64
for x,y,z in product(X,repeat=3):
    assert T[T[x][y]][z] == T[x][T[y][z]]
for x in X:
    u,w = x
    inverse = (u,w^beta(u,u))
    assert T[x][0,0] == T[0,0][x] == x
    assert T[x][inverse] == T[inverse][x] == (0,0)
    for y in X:
        assert (T[x][y] == T[y][x]) == (beta(u,y[0]) == beta(y[0],u))
        assert T[x][y][0] == u^y[0]
Z64 = {x for x in X if all(T[x][y] == T[y][x] for y in X)}
assert Z64 == {(0,w) for w in V} and len(Z64) == 8
for x in X:
    assert {T[x][z] for z in Z64} == {(x[0],w) for w in V}
report("21", scope + ", complete 14-type catalogue through 8, central quotients of size <=8 "
       "seen through ambient order 24 exactly C1,V4,S3,D4, plus C2^3 from the order-64 construction.")

trivial = C(1)
assert iso(trivial.FactorGroup(trivial.Centre()), trivial)
assert iso(D.FactorGroup(D.Centre()),V4) and centreless(S) and iso(S.FactorGroup(S.Centre()),S)
r8,s8 = dihedral_generators(D8,8)
Z8 = D8.Centre()
assert D8.Size() == 16 and set(Z8.AsList()) == {D8.One(),r8**4}
assert comm(r8,s8) == r8*r8 == r8**2 and r8**2 not in Z8
projection = gap.NaturalHomomorphismByNormalSubgroup(D8,Z8)
F = projection.Image()
assert F.Size() == 8 and not F.IsAbelian() and iso(F,D)
assert projection.Image(r8).Order() == 4
reflections = {projection.Image(r8**a*s8) for a in range(8)}
involutions = {x for x in F.AsList() if x.Order() == 2}
assert len(reflections) == 4 and len(involutions) == 5
assert involutions == reflections | {projection.Image(r8**2)}
assert Q.Size() == 8 and not Q.IsAbelian() and gap.Group([i,j]) == Q
assert {x for x in Q.AsList() if x.Order() == 2} == {minus}
assert i**2 == j**2 == minus != Q.One()
assert B.IsAbelian() and any(x.Order() == 4 and y.Order() == 2 and gap.Group([x,y]) == B
                             for x,y in product(B.AsList(),repeat=2))
report("21.solution", "C1,S3,D4,D8 centres and quotients, D8 rotation, reflection, commutator "
       "and five quotient involutions, Q8 generators, squares and sole involution, C4 x C2 generators, "
       "order-64 model all beta sums, triples, identities, inverses, commuting pairs, stated "
       "noncommuting witnesses, order-8 centre and projection onto C2^3.")

