from itertools import product
from math import lcm

from sage.all import GF, QQ, ZZ, matrix, vector
from sage.libs.gap.libgap import libgap as gap


def groups(order):
    return [gap.SmallGroup(order, i)
            for i in range(1, int(gap.NumberSmallGroups(order)) + 1)]


def centre_quotient(group):
    return group.FactorGroup(group.Center())


def size(obj):
    return int(obj.Size())


def order(element):
    return int(element.Order())


def equal_subgroups(left, right):
    return set(left.Elements()) == set(right.Elements())


def commuting_count(group):
    elements = list(group.Elements())
    return sum(x * y == y * x for x, y in product(elements, repeat=2))


def comm(x, y):
    return x * y * x ** -1 * y ** -1


def direct(left, right):
    return gap.DirectProduct(left, right)


def summary(group):
    n = size(group)
    pairs = commuting_count(group)
    return n, size(group.Center()), len(group.ConjugacyClasses()), pairs, QQ(pairs) / n**2


def assert_index_four(group):
    n = size(group)
    elements = list(group.Elements())
    z = group.Center()
    quotient = group.FactorGroup(z)
    assert size(quotient) == 4 and quotient.IsAbelian()
    assert n % 8 == 0
    noncentral = [x for x in elements if x not in z]
    assert all(x**2 in z for x in elements)
    assert {size(c) for c in group.ConjugacyClasses()} == {1, 2}
    commutators = {comm(x, y) for x, y in product(elements, repeat=2)}
    assert sorted(order(c) for c in commutators) == [1, 2]
    centralisers = [group.Centralizer(x) for x in noncentral]
    lifts = {frozenset(c.Elements()) for c in centralisers}
    assert len(lifts) == 3
    assert all(size(c) * 2 == n and c.IsAbelian() for c in centralisers)
    for x, c in zip(noncentral, centralisers):
        assert equal_subgroups(c, gap.Group(list(z.GeneratorsOfGroup()) + [x]))
    assert set().union(*lifts) == set(elements)


s3 = gap.SymmetricGroup(3)
d4 = gap.DihedralGroup(8)
q8 = gap.QuaternionGroup(8)
a4 = gap.AlternatingGroup(4)
d5 = gap.DihedralGroup(10)
s4 = gap.SymmetricGroup(4)
c2 = gap.CyclicGroup(2)
c4 = gap.CyclicGroup(4)
d6 = gap.DihedralGroup(12)
order21 = next(g for g in groups(21) if not g.IsAbelian())

# The lesson composes permutations right to left, so reverse GAP's product.
r = gap.eval('(1,2,3,4)')
s = gap.eval('(2,4)')
square = gap.Group(r, s)
permutations = [square.One(), r, r**2, r**3, s, s*r, s*r**2, s*r**3]
assert permutations == [gap.eval(p) for p in [
    '()', '(1,2,3,4)', '(1,3)(2,4)', '(1,4,3,2)', '(2,4)',
    '(1,2)(3,4)', '(1,3)', '(1,4)(2,3)'
]]
assert set(square.Center().Elements()) == {square.One(), r**2}
for x, partner, subgroup in [
    (r, r**3, {square.One(), r, r**2, r**3}),
    (s, s*r**2, {square.One(), r**2, s, s*r**2}),
    (s*r, s*r**3, {square.One(), r**2, s*r, s*r**3}),
]:
    assert {x*z for z in square.Center().Elements()} == {x, partner}
    assert set(square.Centralizer(x).Elements()) == subgroup
    assert set(square.Centralizer(partner).Elements()) == subgroup
    assert x**2 in square.Center()
i, j, minus_one = q8.GeneratorsOfGroup()
k = i*j
assert i**2 == j**2 == k**2 == minus_one == comm(i, j)
assert j*i == minus_one*k
assert set(q8.Center().Elements()) == {q8.One(), minus_one}
for x in [i, j, k]:
    assert set(q8.Centralizer(x).Elements()) == {q8.One(), minus_one, x, minus_one*x}
    assert set((x*q for q in q8.Center().Elements())) == {x, minus_one*x}
assert_index_four(d4)
assert_index_four(q8)
print("Opening pair: square permutations and all three centraliser/coset descriptions; quaternion relations and cosets")

t = gap.eval('(1,2)')
y = gap.eval('(1,2,3)')
# With GAP product reversed, the right-to-left commutator is y^-1*x^-1*y*x.
def permutation_comm(x, y):
    return y**-1 * x**-1 * y * x
assert permutation_comm(t, y) == y
assert permutation_comm(t, y**2) == y**2
assert permutation_comm(t**2, y) == s3.One() != y**2
assert y*t == gap.eval('(2,3)')
assert t*y == gap.eval('(1,3)')
assert permutation_comm(r, s) == r**2
assert s*r != r*s and r*s == s*r**3
assert set(s3.Centralizer(t).Elements()) == {s3.One(), t}
assert sorted(size(c) for c in s3.ConjugacyClasses()) == [1, 2, 3]
assert sorted(size(c) for c in a4.ConjugacyClasses()) == [1, 3, 4, 4]
assert sorted(size(c) for c in d5.ConjugacyClasses()) == [1, 2, 2, 5]
assert sorted(size(c) for c in s4.ConjugacyClasses()) == [1, 3, 6, 6, 8]

assert [summary(g) for g in [s3, d4, q8, a4, d5, s4, order21]] == [
    (6, 1, 3, 18, QQ(1)/2),
    (8, 2, 5, 40, QQ(5)/8),
    (8, 2, 5, 40, QQ(5)/8),
    (12, 1, 4, 48, QQ(1)/3),
    (10, 1, 4, 40, QQ(2)/5),
    (24, 1, 5, 120, QQ(5)/24),
    (21, 1, 5, 105, QQ(5)/21),
]
assert all(g.IsCyclic() for g in groups(15))
assert all(size(g.Center()) == 1 for n in (6, 10) for g in groups(n) if not g.IsAbelian())
assert all(size(g.Center()) == 2 for g in groups(8) if not g.IsAbelian())
assert size(d6.Center()) == 2
assert list(d6.FactorGroup(d6.Center()).IdGroup()) == list(s3.IdGroup())
rotation = next(x for x in d6.Elements() if order(x) == 6)
reflection = next(x for x in d6.Elements() if order(x) == 2 and x not in d6.Center())
assert reflection * rotation * reflection**-1 == rotation**-1
assert set(d6.Center().Elements()) == {d6.One(), rotation**3}
cosets = {
    frozenset([x, x*rotation**3])
    for x in [rotation**k * reflection**power for k, power in product(range(3), range(2))]
}
assert len(cosets) == 6 and set().union(*cosets) == set(d6.Elements())
g = c4.GeneratorsOfGroup()[0]
n = gap.Group(g**2)
assert size(n) == 2 and c4.FactorGroup(n).IsCyclic() and size(c4.Center()) == 4
a3 = gap.AlternatingGroup(3)
assert s3.IsNormal(a3) and a3.IsCyclic() and s3.FactorGroup(a3).IsCyclic()
assert size(s3.FactorGroup(a3)) == 2
assert {int(n): [int(d) for d in ZZ(n).divisors()
                 if (n // d) != 1 and not (ZZ(n) // d).is_prime()]
        for n in [21, 12, 16, 30]} == {21: [1], 12: [1, 2, 3], 16: [1, 2, 4], 30: [1, 2, 3, 5]}
print("Exercises 1–4, 6–7, 10–11 and finite witnesses: fractions, classes, centre divisors, quotient types and permutation arithmetic")

# Exact finite-field computations for upper unitriangular matrices.
for p in (2, 3, 5):
    field = GF(p)
    coords = list(product(field, repeat=3))
    zero, one = field.zero(), field.one()
    def to_matrix(a, b, c):
        return matrix(field, [[one, a, b], [zero, one, c], [zero, zero, one]])
    mats = [to_matrix(*triple) for triple in coords]
    assert len({tuple(m.list()) for m in mats}) == p**3
    assert all(to_matrix(a,b,c)*to_matrix(d,e,f) == to_matrix(a+d,b+e+a*f,c+f)
               for (a,b,c), (d,e,f) in product(coords, repeat=2))
    centre = [triple for triple, m in zip(coords, mats) if all(m*h == h*m for h in mats)]
    assert set(centre) == {(zero, b, zero) for b in field}
    assert len({(a,c) for a,b,c in coords}) == p*p
    assert all(p*vector(field, [a,c]) == vector(field, [0,0]) for a,b,c in coords)
    nr_pairs = sum(m*h == h*m for m,h in product(mats, repeat=2))
    assert QQ(nr_pairs)/len(mats) == p**2+p-1
    if p == 2:
        assert sum(m**2 == to_matrix(0,0,0) for m in mats) == 6
        assert nr_pairs == 40
    print(f"Unitriangular example and Exercises 15 and 19: p={p}, classes={nr_pairs//len(mats)}, commuting pairs={nr_pairs}")

# Model the infinite dihedral group over ZZ using exact affine transformations.
def affine(a, b):
    return matrix(ZZ, [[a,b], [0,1]])
reflect0 = affine(-1, 0)
assert all(affine(-1, b)**2 == affine(1, 0) for b in range(-20,21))
translate = affine(1,1)
assert reflect0 * affine(-1,1) == translate**-1
assert affine(-1,1) * reflect0 == translate
assert all(translate**k == affine(1,k) for k in range(-100,101))
# Check the finite factor of the D4 x ZZ witness via direct product with several cyclic groups.
for m in (1, 2, 3, 5):
    prod = direct(d4, gap.CyclicGroup(m))
    assert size(prod.Center()) == 2*m
    assert list(centre_quotient(prod).IdGroup()) == [4,2]
    assert QQ(commuting_count(prod))/size(prod)**2 == QQ(5)/8
print("Infinite dihedral affine calculations; direct-product centre witnesses and Exercises 12, 14 and 18")

for n in range(3, 51):
    d = gap.DihedralGroup(2*n)
    expected = (n+3)//2 if n % 2 else (n+6)//2
    assert len(d.ConjugacyClasses()) == expected
    assert size(d.Center()) == (1 if n % 2 else 2)
    assert (QQ(expected)/(2*n) == QQ(5)/8) == (n == 4)

for p in [2,3,5]:
    for group in groups(p**3):
        if group.IsAbelian():
            continue
        z = group.Center()
        assert size(z) == p
        quotient = group.FactorGroup(z)
        assert size(quotient) == p**2 and quotient.IsAbelian()
        assert {order(x) for x in quotient.Elements()} == {1,p}
        centralisers = []
        for x in group.Elements():
            if x not in z:
                c = group.Centralizer(x)
                assert size(c) == p**2 and c.IsAbelian()
                assert equal_subgroups(c, gap.Group(list(z.GeneratorsOfGroup())+[x]))
                centralisers.append(c)
        assert len({frozenset(c.Elements()) for c in centralisers}) == p+1
        assert set().union(*(set(c.Elements()) for c in centralisers)) == set(group.Elements())
        assert QQ(commuting_count(group))/size(group)**2 == (QQ(p**2+p-1)/p**3)
        assert all(order(comm(x,y)) in {1,p} for x,y in product(group.Elements(), repeat=2))
print("Exercises 13, 15, 16, 19: dihedral family n=3..50 and all nonabelian groups of order 2^3, 3^3 and 5^3")

for parent, subgroup_fn, expected in [
    (direct(c2,s3), lambda g: g.Embedding(1).Image(), (2,2,1)),
    (direct(c2,s3), lambda g: g.Embedding(2).Image(), (2,1,2)),
    (s3, lambda g: a3, (1,3,2)),
    (direct(s3,s3), lambda g: g.Embedding(1).Image(), (1,1,1)),
]:
    subgroup = subgroup_fn(parent)
    assert parent.IsNormal(subgroup)
    assert (size(parent.Center()), size(subgroup.Center()),
            size(parent.FactorGroup(subgroup).Center())) == expected
for m in (1,2,3,4,5,6):
    gp = direct(q8, gap.CyclicGroup(m))
    es = list(gp.Elements())
    cycs = {x: gap.Group(x) for x in es}
    assert all(gp.IsNormal(c) for c in cycs.values()) == (m != 4)
    if m == 4:
        continue
    for x,y in product(es, repeat=2):
        c = comm(x,y)
        assert c in cycs[x] and c in cycs[y]
        for k in (-4,-1,0,1,4):
            assert comm(x,y**k) == c**k and comm(x**k,y) == c**k
print("Exercises 17 and 20: all centreless-extension witnesses, and Hamiltonian cyclic subgroups and commutators")

field = GF(2)
V = [tuple(u) for u in product(field, repeat=3)]
zero = (field.zero(),)*3

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

def beta(u,v):
    return (u[0]*v[1],u[0]*v[2],u[1]*v[2])

def mul(a,b):
    u,w = a
    v,z = b
    return (add(u,v), add(add(w,z),beta(u,v)))

def inv(a):
    u,w = a
    return (u,add(w,beta(u,u)))

elements = list(product(V, repeat=2))
identity = (zero,zero)
for a in elements:
    assert mul(a,identity) == a == mul(identity,a)
    assert mul(a,inv(a)) == identity == mul(inv(a),a)
assert all(add(beta(u,v), beta(add(u,v),w)) == add(beta(v,w), beta(u,add(v,w)))
           for u,v,w in product(V, repeat=3))
assert {a for a in elements if all(mul(a,b) == mul(b,a) for b in elements)} == {(zero,w) for w in V}
for (u,w),(v,z) in product(elements, repeat=2):
    assert mul((u,w),(v,z))[0] == add(u,v)
d8 = gap.DihedralGroup(16)
d8q = centre_quotient(d8)
assert list(d8q.IdGroup()) == list(d4.IdGroup())
assert sum(order(x)==2 for x in d8q.Elements()) == 5
print("Exercise 21: witnessed group of order 64, order-eight centre and elementary-abelian quotient; dihedral witness")

sweep = [g for n in range(1,33) for g in groups(n)]
small_equal_orders = set()
small_abelian_quotient_orders = set()
seen_small_capable = set()
for g in sweep:
    n = size(g)
    z = g.Center()
    center_order = size(z)
    quotient = g.FactorGroup(z)
    idx = size(quotient)
    cls = len(g.ConjugacyClasses())
    pairs = commuting_count(g)
    assert pairs == cls*n
    assert not ZZ(idx).is_prime()
    assert (idx == 1) == bool(g.IsAbelian())
    assert bool(quotient.IsCyclic()) == (idx == 1)
    if idx <= 8:
        seen_small_capable.add(tuple(map(int, quotient.IdGroup())))
    if g.IsAbelian():
        continue
    p = int(ZZ(n).prime_divisors()[0])
    assert pairs <= QQ(p**2+p-1)*n*n/p**3
    assert (pairs == QQ(p**2+p-1)*n*n/p**3) == (idx == p*p)
    assert pairs <= QQ(n)*(n+center_order)/2 <= QQ(5)*n*n/8
    assert (pairs == QQ(5)*n*n/8) == (idx == 4)
    assert n != 12 or center_order != 3
    es = list(g.Elements())
    assert any(order(x) > 2 and x not in z for x in es)
    for x in es:
        if x not in z:
            index = n // size(g.Centralizer(x))
            assert 1 < index < idx and idx % index == 0
            for y in z.Elements():
                assert (y*x)*x**-1 == x**-1*(y*x) == y
                assert lcm(order(y*x),order(x)) % order(y) == 0
    if n <= 24 and idx == 4:
        small_equal_orders.add(n)
    if quotient.IsAbelian():
        small_abelian_quotient_orders.add(n)
assert small_equal_orders == {8,16,24}
assert min(small_abelian_quotient_orders) == 8
assert seen_small_capable == {(1,1),(4,2),(6,1),(8,3),(8,5)}
print(f"Swept {len(sweep)} isomorphism types of groups of orders 1–32: centre-index restrictions, commuting-pair bounds with equality, and minimal witnesses")
