"""Independent SageMath 10.10 checks for classification lesson 10."""
from itertools import product
from math import gcd
from sage.all import (
    GF, GL, ZZ, euler_phi, identity_matrix, libgap as gap, matrix,
    number_of_partitions,
)


def small(n):
    return list(gap.AllSmallGroups(n))


def cyclic(n):
    return gap.eval("n -> CyclicGroup(IsPermGroup,n)")(n)


def diel(n):
    return gap.DihedralGroup(2 * n)


def semidirect(normal, actors, domain_gens, images):
    normal_generators = gap.GeneratorsOfGroup(normal)
    automorphisms = [
        gap.GroupHomomorphismByImages(normal, normal, normal_generators, img)
        for img in images
    ]
    image_group = gap.Group(automorphisms)
    action = gap.GroupHomomorphismByImages(actors, image_group, domain_gens, automorphisms)
    assert action != gap.fail
    return gap.SemidirectProduct(actors, action, normal)


def meta(m, k, twist):
    n, h = cyclic(m), cyclic(k)
    a, = gap.GeneratorsOfGroup(n)
    b, = gap.GeneratorsOfGroup(h)
    return semidirect(n, h, [b], [[a**twist]])


def dp(*groups):
    return gap.DirectProduct(*groups)


def ids(groups):
    return {tuple(int(v) for v in gap.IdGroup(group)) for group in groups}


def stats(group):
    return tuple(tuple(int(v) for v in pair) for pair in
                 gap.Collected(gap.List(gap.Elements(group), gap.Order)))


decomposable = gap.eval('''
function(G)
    local A, B, ns, k;
    ns := Filtered(NormalSubgroups(G), N -> 1 < Size(N) and Size(N) < Size(G));
    for A in ns do
        for B in ns do
            if Size(A) * Size(B) = Size(G) and Size(Intersection(A,B)) = 1 then
                return true;
            fi;
        od;
    od;
    return false;
end
''')
check_cubes = gap.eval(
    'G -> ForAll(Elements(G), x -> ForAll(Elements(G), y -> (x*y)^3 = x^3*y^3))'
)
counts = [0] + [int(gap.NumberSmallGroups(n)) for n in range(1, 53)]
assert counts[16:32] == [14, 1, 5, 1, 5, 2, 2, 1, 15, 2, 2, 5, 4, 1, 4, 1]
assert (sum(counts[1:16]), sum(counts[16:32]), sum(counts[:32]), sum(counts[:51])) == (28, 65, 93, 257)
assert sum(counts[n] for n in range(16, 51, 16)) == 117
assert sum(counts[n] for n in range(8, 51, 8)) == 151
assert sum(ZZ(n).is_prime() for n in range(1, 51)) == 15
assert [pow(x, 3, 5) for x in range(1, 5)] == [1, 3, 2, 4]
assert [int(euler_phi(n)) for n in (5,8,9,15,16)] == [4,4,6,8,8]
assert [counts[n] for n in (15, 16, 17, 18, 32)] == [1, 14, 1, 5, 51]
assert [int(number_of_partitions(k)) for k in range(1, 6)] == [1, 2, 3, 5, 7]
assert all(sum(bool(gap.IsAbelian(group)) for group in small(2**k)) == number_of_partitions(k)
           for k in range(1, 6))
assert dict(stats(diel(8)))[2] == 9
q8, q16, q24, q28, q32 = [gap.QuaternionGroup(n) for n in (8,16,24,28,32)]
assert dict(stats(q16))[2] == 1

normal = dp(cyclic(4), cyclic(2))
a, c = gap.GeneratorsOfGroup(normal)
actor = cyclic(2)
d, = gap.GeneratorsOfGroup(actor)
twist16 = semidirect(normal, actor, [d], [[a*c, c]])
field = GF(5)
I = identity_matrix(field, 2)
X = matrix(field, [[0, 1], [1, 0]])
Z = matrix(field, [[1, 0], [0, -1]])
assert gap.Size(gap.Group([gap(X), gap(Z)])) == 8
assert gap.Size(gap.Intersection(gap.Group([gap(X), gap(Z)]),gap.Group([gap(2*I)]))) == 2
cp16 = gap.Group([gap(X), gap(Z), gap(2*I)])
order16 = [
    cyclic(16), dp(cyclic(8), cyclic(2)), dp(cyclic(4), cyclic(4)),
    dp(cyclic(4), cyclic(2), cyclic(2)), dp(*[cyclic(2)]*4),
    dp(cyclic(2), diel(4)), dp(cyclic(2), q8), diel(8), q16,
    meta(8, 2, 3), meta(8, 2, 5), meta(4, 4, 3), twist16, cp16,
]
assert len(ids(order16)) == 14 and ids(order16) == ids(small(16))
assert sum(8 in dict(stats(group)) for group in order16) == 6
assert not any(bool(decomposable(group)) for group in order16[7:])
assert [bool(gap.IsAbelian(group)) for group in order16] == [True]*5 + [False]*9

normal, actor = cyclic(3), diel(4)
a, = gap.GeneratorsOfGroup(normal)
# Choose an actual rotation and reflection, rather than relying on GAP's generator order.
r = next(g for g in gap.Elements(actor) if gap.Order(g) == 4)
s = next(g for g in gap.Elements(actor) if gap.Order(g) == 2 and g not in gap.Group([r]))
twist24 = semidirect(normal, actor, [r,s], [[a**-1], [a]])
twist24_cyclic_kernel = semidirect(normal, actor, [r,s], [[a], [a**-1]])
assert ids([twist24_cyclic_kernel]) == ids([diel(12)])
assert gap.Size(gap.Group([r**2,s])) == 4 and gap.Exponent(gap.Group([r**2,s])) == 2
order24 = [
    cyclic(24), dp(cyclic(12),cyclic(2)), dp(cyclic(6),cyclic(2),cyclic(2)),
    dp(cyclic(2), gap.AlternatingGroup(4)), dp(cyclic(2),diel(6)),
    dp(cyclic(2), gap.QuaternionGroup(12)), dp(cyclic(3),diel(4)), dp(cyclic(3),q8),
    dp(cyclic(4),gap.SymmetricGroup(3)), gap.SymmetricGroup(4), gap.SL(2,3),
    diel(12), q24, meta(3,8,2), twist24,
]
assert len(ids(order24)) == 15 and ids(order24) == ids(small(24))
assert len(set(map(stats, order24))) == 15
assert not any(bool(decomposable(group)) for group in order24[9:])
abelian24 = [bool(gap.IsAbelian(group)) for group in order24]
assert abelian24 == [True]*3 + [False]*12
print('Order 24, nonabelian models across families 2 and 3:', abelian24.count(False))
assert ids([diel(6)]) == ids([dp(cyclic(2),gap.SymmetricGroup(3))])

field = GF(3)
I = identity_matrix(field, 3)
E12 = matrix(field, 3, 3, {(0,1):1})
E23 = matrix(field, 3, 3, {(1,2):1})
H3 = gap.Group([gap(I+E12), gap(I+E23)])
order27 = [cyclic(27), dp(cyclic(9),cyclic(3)), dp(*[cyclic(3)]*3), H3, meta(9,3,4)]
assert len(ids(order27)) == 5 and ids(order27) == ids(small(27))
assert [int(gap.Exponent(group)) for group in order27] == [27,9,3,3,9]
assert [int(gap.Size(gap.Centre(group))) for group in order27] == [27,27,27,3,3]
assert [dict(stats(group))[3] for group in order27] == [2,8,26,26,8]
assert [len([S for S in gap.AllSubgroups(group) if gap.Size(S)==3]) for group in order27] == [1,4,13,13,4]
for group in order27[-2:]:
    assert bool(check_cubes(group))
    quotient = group / gap.Centre(group)
    assert gap.Size(quotient) == 9 and gap.Exponent(quotient) == 3 and gap.IsAbelian(quotient)
    assert any(gap.Size(N) == 9 and gap.Size(P) == 3 and gap.Size(gap.Intersection(N,P)) == 1
               for N in gap.NormalSubgroups(group) for P in gap.AllSubgroups(group))
assert not bool(gap.IsCyclic(H3))
assert not any(gap.IsCyclic(S) and gap.Size(S)==9 for S in gap.AllSubgroups(H3))
assert [t for t in range(9) if t**3%9 == 1] == [1,4,7]
assert not bool(gap.eval('G -> ForAll(Elements(G), x -> ForAll(Elements(G), y -> (x*y)^2 = x^2*y^2))')(q8))
assert len([S for S in gap.AllSubgroups(q8) if gap.Size(S)==2]) == 1
assert all(gap.IsAbelian(group) for n in (1,3,4,9,45) for group in small(n))


def generalized_dihedral(p):
    normal = dp(cyclic(p),cyclic(p))
    actor = cyclic(2)
    return semidirect(normal,actor,list(gap.GeneratorsOfGroup(actor)),
                      [[x**-1 for x in gap.GeneratorsOfGroup(normal)]])


table_models = {
    18: [cyclic(18), dp(cyclic(6), cyclic(3)), diel(9), dp(gap.SymmetricGroup(3),cyclic(3)), generalized_dihedral(3)],
    20: [cyclic(20), dp(cyclic(10),cyclic(2)), diel(10), gap.QuaternionGroup(20), meta(5,4,2)],
    21: [cyclic(21), meta(7,3,2)], 22: [cyclic(22),diel(11)],
    25: [cyclic(25),dp(cyclic(5),cyclic(5))], 26: [cyclic(26),diel(13)],
    28: [cyclic(28),dp(cyclic(14),cyclic(2)),diel(14),q28],
    30: [cyclic(30),diel(15),dp(cyclic(5),gap.SymmetricGroup(3)),dp(cyclic(3),diel(5))],
    50: [cyclic(50),diel(25),dp(cyclic(5),cyclic(5),cyclic(2)),generalized_dihedral(5),dp(cyclic(5),diel(5))],
}
assert all(len(ids(groups)) == len(groups) and ids(groups) == ids(small(n)) for n,groups in table_models.items())
assert [sum(bool(gap.IsAbelian(group)) for group in small(n)) for n in (36,40,45,48,50)] == [4,3,2,5,2]
assert ids([dp(two,three) for two,three in product([cyclic(4),dp(cyclic(2),cyclic(2))],
                                                   [cyclic(9),dp(cyclic(3),cyclic(3))])]) == \
       ids(group for group in small(36) if gap.IsAbelian(group))
assert [dict(stats(group))[2] for group in (gap.SymmetricGroup(4),gap.SL(2,3),dp(cyclic(2),gap.AlternatingGroup(4)))] == [9,1,7]
assert gap.Size(gap.Centre(gap.SymmetricGroup(4))) == 1
assert gap.Size(gap.Centre(gap.SL(2,3))) == 2
assert 4 not in dict(stats(dp(cyclic(2),gap.AlternatingGroup(4))))
assert not gap.IsAbelian(meta(31,5,2)) and gap.Size(meta(31,5,2)) == 155
assert gcd(561,euler_phi(561)) == 1 and gcd(2015,euler_phi(2015)) > 1
assert list(ZZ(561).factor()) == [(3,1),(11,1),(17,1)] and euler_phi(561) == 320
assert 31*5*13 == 2015 and [pow(2,j,31) for j in range(1,6)] == [2,4,8,16,1]
pair1 = dp(cyclic(2),q8),meta(4,4,3)
pair2 = twist16,cp16
for pair, expected in ((pair1,((1,1),(2,3),(4,12))),(pair2,((1,1),(2,7),(4,8)))):
    assert all(stats(group) == expected and gap.Size(gap.Centre(group))==4 for group in pair)
    assert len(ids(pair)) == 2
assert [int(gap.Size(gap.Set(gap.List(gap.Elements(group),gap.eval('x -> x^2'))))) for group in pair1] == [2,3]
assert [bool(gap.IsCyclic(gap.Centre(group))) for group in pair2] == [False,True]
good = [n for n in range(1,51) if gcd(n,euler_phi(n)) == 1]
assert good == [1,2,3,5,7,11,13,15,17,19,23,29,31,33,35,37,41,43,47]
assert good == [n for n in range(1,51) if counts[n] == 1]
assert [n for n in range(4,51) if not ZZ(n).is_prime() and ZZ(n).is_squarefree()] == [6,10,14,15,21,22,26,30,33,34,35,38,39,42,46]
assert euler_phi(21) == 12 and gcd(21,12) == 3 and not gap.IsCyclic(meta(7,3,2))
assert GL(3,GF(3)).order() == 11232 and ZZ(11232).factor().value() == 2**5*3**3*13
assert gap.Size(H3) == 27 and not gap.IsAbelian(H3) and gap.Exponent(H3) == 3
J4 = matrix(field, 4, 4, {(0,1):1,(1,2):1,(2,3):1})
unipotent = identity_matrix(field,4) + J4
assert unipotent**3 != identity_matrix(field,4) and unipotent**9 == identity_matrix(field,4)
assert [n for n in range(3,16,2) if counts[n] == 1 and counts[2*n] != 2] == [15]
assert [t for t in range(15) if t**2 % 15 == 1] == [1,4,11,14]
assert [d for d in ZZ(15).divisors() if d%17 == 1] == [1]
assert [d for d in ZZ(85).divisors() if d%3 == 1] == [1,85]
assert gcd(255,16) == 1
assert gap.NumberSmallGroups(255) == 1 and gap.IsCyclic(gap.SmallGroup(255,1))
assert all(counts[2*n] >= counts[n]+1 and gap.Size(gap.Centre(diel(n))) == 1 for n in range(3,26,2))
order32 = [cyclic(32),dp(cyclic(16),cyclic(2)),diel(16),meta(16,2,7),meta(16,2,9),q32]
assert len(ids(order32)) == 6 and ids(order32) == ids(group for group in small(32) if 16 in dict(stats(group)))
assert [dict(stats(group))[2] for group in order32[2:]] == [17,9,3,1]
assert [n for n in range(16) if n*n % 16 == 1] == [1,7,9,15]
for t in (1,7,9,15):
    admissible = [s for s in range(16) if s*(t-1) % 16 == 0]
    orbits = [{(s+(t+1)*i) % 16 for i in range(16)} for s in admissible]
    assert len({tuple(sorted(O)) for O in orbits}) == {1:2,7:1,9:1,15:2}[t]
assert [counts[n] for n in (33,34,35,38,39,44,46,50,51,52)] == [1,2,1,2,2,4,2,5,1,5]
assert gap.Size(gap.Units(gap.ZmodnZ(25))) == 20
assert sum(t*t%25 == 1 for t in range(1,25)) == 2
assert len([c for c in gap.ConjugacyClasses(gap.GL(2,5)) if gap.Order(gap.Representative(c)) in (1,2)]) == 3

def bilinear_group(r, s, entries):
    coords = list(product(range(2), repeat=r+s))
    indices = {x:i+1 for i,x in enumerate(coords)}
    def multiply(x, y):
        return tuple(a^b for a,b in zip(x[:r],y[:r])) + tuple(
            (x[r+l]+y[r+l]+sum(x[i]*y[j]*entries[(i*r+j)*s+l] for i in range(r) for j in range(r)))%2
            for l in range(s))
    basis = [tuple(int(i==j) for j in range(r+s)) for i in range(r+s)]
    return gap.Group([gap.PermList([indices[multiply(x,b)] for x in coords]) for b in basis])

for k, n_classes in ((3,4),(4,8)):
    classes = set()
    for r in range(k+1):
        for entries in product(range(2), repeat=r*r*(k-r)):
            group = bilinear_group(r,k-r,entries)
            assert gap.Size(group) == 2**k and gap.Exponent(group) <= 4
            classes.update(ids([group]))
    assert len(classes) == n_classes
    assert classes == ids(group for group in small(2**k) if gap.Exponent(group)<=4)
for entries, group in [((1,0,0,0),dp(cyclic(4),cyclic(2))),((0,1,0,0),diel(4)),((1,1,0,1),q8)]:
    assert ids([bilinear_group(2,1,entries)]) == ids([group])
assert len([S for S in gap.AllSubgroups(cyclic(15)) if gap.Size(S)==5]) == 1
assert all(gap.Size(N) < n and n%int(gap.Size(N)) == 0
           for n in range(2,53) for group in small(n) for N in gap.NormalSubgroups(group)
           if N != group)
assert all(any(ZZ(n // int(gap.Size(N))).is_prime() for N in gap.NormalSubgroups(group))
           for n in range(2,53) for group in small(n))
for n in range(1,27):
    for m in range(2,52//n+1):
        assert len(ids(dp(group,cyclic(m)) for group in small(n))) == counts[n] <= counts[n*m]
for n in range(1,53):
    for p,a in ZZ(n).factor():
        if a >= 2:
            witness = dp(cyclic(p),cyclic(n//p))
            assert gap.Size(witness) == n and not gap.IsCyclic(witness)
        for q,_ in ZZ(n).factor():
            if (p-1)%q == 0:
                u = next(u for u in range(2,p) if pow(u,int(q),int(p)) == 1)
                witness = dp(meta(p,q,u),cyclic(n//(p*q)))
                assert gap.Size(witness) == n and not gap.IsAbelian(witness)
print('All remaining independent concrete checks passed.')
