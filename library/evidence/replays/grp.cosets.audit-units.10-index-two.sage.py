"""Finite evidence for 10-index-two. Run with sage -python."""
from sage.all import *
from sage.libs.gap.libgap import libgap
from itertools import product
from collections import Counter


def emit(atom, cases):
    print(f"{atom}: {cases}")


S2 = SymmetricGroup(2)
assert {tuple(p(i) for i in (1, 2)) for p in S2} == {(1, 2), (2, 1)}
assert all(p(3-i) == 3-i for p in S2 for i in (1, 2) if p(i) == i)
emit("grp.cosets.index-two-normal.proof-action-on-the-two-cosets", "Both permutations of two points, each possible fixed point forces the other fixed.")
assert S2.order() == 2 and {p.sign() for p in S2} == {-1, 1}
emit("grp.cosets.index-two-normal.proof-action-on-the-two-cosets.comparison", "S2 has order 2, with signs +1 and -1.")

signs = (1, -1)
assert all((a*b == 1) == (a == b) for a, b in product(signs, repeat=2))
assert all(ZZ(-1)**(-1) * a == -a for a in map(ZZ, signs))
emit("grp.cosets.index-two-parity.proof-only-two-cosets", "All four sign products give +1 exactly for equal signs, and inverse -1 flips either sign.")
assert libgap.NumberSmallGroups(2) == 1
E, C = sorted(libgap.SmallGroup(2, 1).AsList(), key=lambda x: int(x.Order()))
assert (E*E, E*C, C*E, C*C) == (E, C, C, E)
emit("grp.cosets.index-two-parity.proof-multiply-in-the-quotient", "Unique order-2 type, products EE, EC, CE, CC are E, C, C, E.")
assert {sum(t == -1 for t in (a, b, a, b)) for a, b in product(signs, repeat=2)} == {0, 2, 4}
emit("grp.cosets.index-two-contains-squares.proof-parity-rule", "Four inside/outside assignments for a,b with matching inverse labels give outside counts 0, 2, 4.")
assert all(x*x == E and x*y == y*x and x*y*x.Inverse()*y.Inverse() == E
           for x, y in product((E, C), repeat=2))
emit("grp.cosets.index-two-contains-squares.proof-quotient-of-order-two", "Both squares and all four commutators in C2 are trivial, all pairs commute.")
assert ZZ(-1)**(-1) == -1 and (-1)*(-1) == 1 and (-1)*1 == -1
emit("grp.cosets.index-two-meets-subgroup.proof-restrict-the-parity-map", "In the sign group -1 is self-inverse, (-1)(-1) = 1 and (-1)(1) = -1.")

V = set(product(signs, repeat=2))
kernels = [{p for p in V if f(*p) == 1} for f in (lambda a,b:a, lambda a,b:b, lambda a,b:a*b)]
assert len(V) == 4 and all((a*a,b*b) == (1,1) for a,b in V)
assert {frozenset(k) for k in kernels} == {frozenset([(1,1),p]) for p in V-{(1,1)}}
assert sum(U.Size()==2 for U in libgap.AbelianGroup([2,2]).AllSubgroups()) == 3
assert all((a*b,c*d) in K for K in kernels for (a,c),(b,d) in product(K,repeat=2))
assert (-1*1,1*(-1)) == (-1,-1)
emit("grp.cosets.two-subgroups-of-index-two.proof-parity-in-each", "V4 as four sign pairs, all squares trivial, (-1,1)(1,-1)=(-1,-1), three distinct order-2 sign kernels.")

# Membership depends exactly on residues modulo the common period.
assert lcm([2,3,4,6]) == 12
R = set(range(12))
H, K, L, M = [{x for x in R if x%d == 0} for d in (2,3,4,6)]
assert len(R) == 2*len(H) and 3 in K-H and L <= H and K & H == M
assert {frozenset((k+x)%12 for x in M) for k in K} == {frozenset(M), frozenset({3,9})}
P = set(product(range(2), repeat=2))
B = {(x,y) for x,y in P if (x+y)%2 == 0}
assert B == {(x,y) for x,y in P if (-1)**(x+y)==1} == {(0,0),(1,1)}
assert len(P)==2*len(B) and B & {(0,0),(1,0)} == {(0,0)}
emit("grp.cosets.eg-cut-in-half-without-counting", "Modulo 12, 3Z meets 2Z in 6Z with cosets 0,3 mod 6 and 4Z lies in 2Z. Modulo 2 the sum kernel is the diagonal, index 2 also on the first axis.")
assert (PolynomialRing(AA, 't').gen()**2 + 1).roots() == []
emit("grp.cosets.eg-every-element-a-square", "The real comparison witness -1 has no real square root (exact real roots of t^2+1).")

# Sign and valuation parity give four exhaustive residue classes by
# multiplicativity, all attained by the indicated rational representatives.
def bits(x):
    return (int(x < 0), int(x.valuation(2)%2))


reps = tuple(map(QQ, (1,-1,2,-2)))
assert QQ(-1).valuation(2) == 0 and bits(QQ(-1)) == (1,0)
assert set(map(bits,reps)) == P
for x,y in product(reps, repeat=2):
    assert bits(x*y) == tuple((a+b)%2 for a,b in zip(bits(x),bits(y)))
cuts = [{p for p in P if f(*p)==0} for f in (lambda a,b:a, lambda a,b:b, lambda a,b:(a+b)%2)]
assert len(set(map(frozenset,cuts))) == 3
for cut in cuts:
    assert len(cut)==2 and all(((a+c)%2,(b+d)%2) in cut for (a,b),(c,d) in product(cut,repeat=2))
emit("x.grp.cosets.index-two.07", "Part d, three distinct index-2 kernels in the full sign and v2 parity image of Q*, represented by 1,-1,2,-2.")
assert cuts == [{(0,0),(0,1)}, {(0,0),(1,0)}, {(0,0),(1,1)}]
emit("x.grp.cosets.index-two.07.solution", "Part d, v2(-1)=0 with negative sign, and positive sign, even v2 and equal bits select the three stated pairs of classes.")

nonnormal_indices = set()


def check_group(group, n):
    G = frozenset(group.AsList())
    e = group.One()
    assert len(G) == n
    subs = {frozenset(h.AsList()) for h in group.AllSubgroups()}
    assert G in subs and frozenset([e]) in subs
    inv = {x:x.Inverse() for x in G}
    mul = {x:{y:x*y for y in G} for x in G}
    conj = {g:{x:mul[mul[g][x]][inv[g]] for x in G} for g in G}

    def image(g, H):
        return frozenset(conj[g][h] for h in H)

    def normal(H, K):
        return H <= K and all(image(g,H)==H for g in K)

    squares = {mul[x][x] for x in G}
    Q = frozenset.intersection(*(H for H in subs if squares <= H))
    halves = {H for H in subs if 2*len(H)==n}
    p = int(ZZ(n).prime_divisors()[0]) if n > 1 else None
    exceptions = 0
    for H in subs:
        left = {frozenset(mul[x][h] for h in H) for x in G}
        right = {frozenset(mul[h][x] for h in H) for x in G}
        d = len(left)
        assert d == len(right) and d*len(H)==n and (d==2)==(H in halves)
        is_normal = normal(H,G)
        if not is_normal:
            nonnormal_indices.add(d)
        if squares <= H or d in (1,2,p):
            assert is_normal
        if is_normal and not squares <= H:
            exceptions += 1
        if d == p:
            core = frozenset.intersection(*(image(g,H) for g in G))
            assert core == H
    assert normal(Q,G)
    coset = {x:frozenset(mul[x][q] for q in Q) for x in G}
    assert all(coset[mul[x][x]]==Q for x in G)
    assert all(coset[mul[x][y]]==coset[mul[y][x]] for x,y in product(G,repeat=2))
    index = len(set(coset.values()))
    assert index*len(Q)==n and index & (index-1)==0
    assert len(halves)==index-1 and bool(halves)==(Q != G)
    if n%2:
        assert squares == G
    if squares == G:
        assert not halves
    if n%4 == 2:
        involutions = {t for t in G if t!=e and mul[t][t]==e}
        assert involutions and halves
        for t in involutions:
            pairs = {frozenset([x,mul[t][x]]) for x in G}
            assert len(pairs)==n//2 and all(len(pair)==2 for pair in pairs)
            assert all(mul[t][mul[t][x]]==x for x in G)
        if n>2:
            assert any(1<len(H)<n and normal(H,G) for H in subs)
    for H in halves:
        for S in subs:
            for s in S-H:
                assert {mul[s][x] for x in S&H} == S-H and 2*len(S&H)==len(S)
            if normal(S,H):
                images = {g:image(g,S) for g in G}
                core = frozenset.intersection(*images.values())
                assert normal(core,G)
                for g in G-H:
                    assert images[g] in subs and normal(images[g],H) and S & images[g] == core
        for x in H:
            big = {conj[g][x] for g in G}
            small = {conj[h][x] for h in H}
            if any(conj[g][x]==x for g in G-H):
                assert small==big
            else:
                for g in G-H:
                    other = {conj[h][conj[g][x]] for h in H}
                    assert small.isdisjoint(other) and small|other==big and len(small)==len(other)
    return exceptions, len(halves), index


results = {}
for n in range(1,25):
    for i in range(1,int(libgap.NumberSmallGroups(n))+1):
        results[n,i] = check_group(libgap.SmallGroup(n,i),n)
assert len(results)==74
bound = f"All {len(results)} SmallGroups types of orders 1-24, "
emit("grp.cosets.index-two-subgroup", bound+"every subgroup, equal left/right counts, order ratio and index 2 iff half size.")
assert sum(v[0] for v in results.values()) > 0
emit("x.grp.cosets.index-two.10", bound+"every subgroup containing all squares and every index-2 subgroup normal, normal subgroups missing squares found.")
emit("x.grp.cosets.index-two.16", bound+"orders 2 mod 4, involutions exist, every involution acts by |G|/2 disjoint swaps, index 2 exists and proper nontrivial normal subgroup for |G|>2.")
emit("x.grp.cosets.index-two.20", bound+"square-generated Q normal, all quotient squares trivial and all pairs commute, index a power of 2, index-2 count [G:Q]-1 and positive iff Q proper.")

# Match each named model to its library entry.
def group_id(group):
    return tuple(map(int,group.IdGroup()))


for n in range(1,13):
    D = libgap.DihedralGroup(2*n) if n>1 else libgap.CyclicGroup(2)
    assert group_id(D) in results
    # Include every cyclic rotation subgroup with involutory complement.
    found = False
    for U in D.AllSubgroups():
        if int(U.Size())!=n or not U.IsCyclic():
            continue
        R = set(U.AsList())
        F = set(D.AsList())-R
        if all(int(s.Order())==2 for s in F):
            found = True
            assert len(R)==len(F)==n
            assert all(s*t in R for s,t in product(F,repeat=2))
            assert all(r*s in F and s*r in F for r,s in product(R,F))
    assert found
emit("x.grp.cosets.index-two.04", "Part a, D_n for n=1..12 (D1=C2), all cyclic rotation subgroups with involutory complement, all reflection pairs and both mixed orders.")

C3 = libgap.CyclicGroup(3)
c = C3.GeneratorsOfGroup()[0]
assert set(C3.AsList())=={C3.One(),c,c**2} and (c**2)**2==c!=C3.One()
assert libgap.IsNormal(C3,C3.TrivialSubgroup())
emit("x.grp.cosets.index-two.10.solution", "C3 consists of e,c,c^2 and the normal trivial subgroup misses c=(c^2)^2.")

for n in range(1,5):
    S = SymmetricGroup(n)
    A = frozenset(x for x in S if x.sign()==1)
    subgroups = [frozenset(S(x) for x in U) for U in S.subgroups()]
    for U in subgroups:
        if len(U)%2:
            assert U <= A
        if U-A:
            assert len(U-A)==len(U&A)
    if n>=2:
        assert [U for U in subgroups if 2*len(U)==S.order()] == [A]
    if n==2:
        assert S.order()==2 and A=={S.one()}
emit("x.grp.cosets.index-two.11", bound+"all index-2 H, subgroups S crossing H and outside multipliers in S, bijection and half count. All subgroups of S1 to S4 for sign counts.")

A5 = AlternatingGroup(5)
assert A5.order()==60 and not any(U.order()==30 for U in A5.subgroups())
emit("x.grp.cosets.index-two.12", "All subgroups of A5 exclude index 2, and all subgroups of S2 through S4 give only A_n at index 2.")
types = Counter((tuple(x.cycle_type()),int(x.order())) for x in A5)
assert 5*4*3//3==20 and factorial(4)==24
assert types == {((1,1,1,1,1),1):1, ((3,1,1),3):20, ((5,),5):24, ((2,2,1),2):15}
assert sum(x.order()%2 for x in A5)==45>60//2==30
emit("x.grp.cosets.index-two.12.solution", "A5 order 60, identity, 3-cycles, 5-cycles and double transpositions have counts 1,20,24,15 and orders 1,3,5,2. Odd orders total 45>30. S2 order 2, only A2 trivial at index 2.")

A4 = AlternatingGroup(4)
assert A4.order()==12==2*6 and all(U.order()!=6 for U in A4.subgroups())
three = {x for x in A4 if tuple(x.cycle_type())==(3,1)}
double = {x for x in A4 if tuple(x.cycle_type())==(2,2)}
assert A4.one()**2==A4.one()
assert len(three)==8 and len(double)==3 and A4("(1,2)(3,4)") in double
assert {x*x for x in three}==three and {x*x for x in double}=={A4.one()}
assert {x*x for x in A4}==three|{A4.one()}==set(A4)-double
emit("x.grp.cosets.index-two.13", bound+"odd orders have all elements square, all-square groups lack index 2. A4 lacks index 2 but has nonsquares.")
emit("x.grp.cosets.index-two.13.solution", "A4 has no index 2, squares are identity and eight 3-cycles, all three double transpositions including (12)(34) are nonsquares and square to identity.")
emit("x.grp.cosets.index-two.16.solution", "A4 order 12 = 2 times 6, no subgroup of index 2.")

# Sage permutation multiplication acts on the right. Reverse factors
# for lesson products, including conjugation.
def compose(x,y):
    return y*x


def conjugate(g,x):
    return compose(compose(g,x),~g)


for n, cycle, size, half, witness in [
    (4,"(1,2,3)",8,4,None), (4,"(1,2)(3,4)",3,3,"(1,2)"),
    (5,"(1,2,3)",20,20,"(4,5)"), (5,"(1,2,3,4,5)",24,12,None)
]:
    S = SymmetricGroup(n)
    x = S(cycle)
    A = {g for g in S if g.sign()==1}
    central = {g for g in S if compose(g,x)==compose(x,g)}
    big = {conjugate(g,x) for g in S}
    small = {conjugate(g,x) for g in A}
    assert S.order()==factorial(n)==2*len(A) and x in A
    assert big=={g for g in S if g.cycle_type()==x.cycle_type()}
    assert len(big)==size and len(small)==half and len(central)*size==S.order()
    if witness:
        assert S(witness) in central-A and big==small
    else:
        assert central=={x**i for i in range(n-1 if n==4 else n)} and central<=A
        assert len(central)==(3 if n==4 else 5)
        for g in set(S)-A:
            other = {conjugate(h,conjugate(g,x)) for h in A}
            assert len(other)==half and other==big-small
emit("x.grp.cosets.index-two.17", bound+"every index-2 H and x in H, both centraliser cases and all outside conjugators. S4 classes 8=4+4 and 3 unsplit, S5 classes 20 unsplit and 24=12+12.")
emit("x.grp.cosets.index-two.17.solution", "S4 (123) cyclic centraliser 3, 8=4+4, (12)(34) commutes with odd (12), 3 unsplit. S5 (123) commutes with odd (45), 20 unsplit, (12345) cyclic centraliser 5, 24=12+12.")

D = DihedralGroup(4)
r,s = D.gens()
e = D.one()
z = compose(r**2,s)
H,N = {e,r**2,s,z},{e,s}
assert D.order()==8 and r.order()==4 and s.order()==2 and r not in H
assert len(H)==4 and len(N)==2
assert all(compose(x,y)==compose(y,x) in H for x,y in product(H,repeat=2))
assert all(compose(x,y) in N for x,y in product(N,repeat=2))
T = {conjugate(r,x) for x in N}
assert conjugate(r,s)==z and T=={e,z} and T!=N and T&N=={e}
assert all({conjugate(h,x) for x in K}==K for h in H for K in (N,T))
assert set.intersection(*({conjugate(g,x) for x in N} for g in D))=={e}
emit("x.grp.cosets.index-two.19", bound+"every index-2 H, N normal in H and g outside H, conjugate normal in H and intersection normal in G equal to core. D4 gives {e,r^2s} and {e}.")
emit("x.grp.cosets.index-two.19.solution", "D4, H={e,r^2,s,r^2s} abelian, rsr^-1=r^2s, N={e,s} and rNr^-1={e,r^2s} normal in H, N nonnormal in D4 with trivial intersection and core.")

S = SymmetricGroup(3)
h,g,t,u,v = map(S,["(1,2)","(1,3)","(2,3)","(1,2,3)","(1,3,2)"])
assert all(compose(a,b)(i)==a(b(i)) for a,b in product(S,repeat=2) for i in (1,2,3))
K = frozenset([S.one(),h])


def translate(a,B):
    return frozenset(compose(a,b) for b in B)


X,Y = translate(g,K),translate(t,K)
assert K==translate(h,K) and X=={g,u} and Y=={t,v}
assert {translate(a,K) for a in S}=={K,X,Y} and len(set(S)-K)==2*len(X)
assert {compose(k,g) for k in K}=={g,v}!=X
assert conjugate(g,h)==t and t in Y-K-X
assert compose(h,g)==v and translate(v,K)==Y and translate(h,X)==Y and translate(h,Y)==X
assert {a for a in S if all(translate(a,B)==B for B in (K,X,Y))}=={S.one()}!=K
for n in (3,4):
    S = SymmetricGroup(n)
    stabiliser = {a for a in S if a(n)==n}
    assert len(stabiliser)==factorial(n-1) and len(stabiliser)*n==S.order()
    moved = {conjugate(S((1,n)),a) for a in stabiliser}
    assert moved=={a for a in S if a(1)==1} and S((2,n)) in moved-stabiliser
assert nonnormal_indices.isdisjoint({1,2}) and {3,4} <= nonnormal_indices
indices = ",".join(map(str,sorted(nonnormal_indices)))
emit("x.grp.cosets.index-two.21", bound+f"nonnormal indices encountered {indices}, "+"all index-1, index-2 and least-prime-index subgroups normal, least-prime cores equal subgroups. Nonnormal point stabilisers in S3,S4 and S3 coset failures.")
emit("x.grp.cosets.index-two.21.solution", "S3 K={e,(12)}, other left cosets {(13),(123)}, {(23),(132)}, K(13)={(13),(132)}, (13)(12)(13)^-1=(23), (12)(13)=(132), (12) fixes K and swaps the others, trivial action kernel.")

# Identify the 24 groups independently by model, including square subgroups.
named = {}


def register(group, expected, count):
    key = group_id(group)
    assert key not in named
    elements = set(group.AsList())
    squares = list({x*x for x in elements})
    Q = set(group.Subgroup(squares).AsList())
    assert Q == expected and len(Q)*(count+1)==len(elements)
    assert results[key][1:]==(count,count+1)
    named[key] = count


for n in range(1,13):
    G = libgap.CyclicGroup(n)
    a = next(x for x in G.AsList() if x.Order()==n)
    register(G,{a**(2*i) for i in range(n)},int(n%2==0))
for d in (2,3):
    G = libgap.AbelianGroup([2]*d)
    register(G,{G.One()},2**d-1)
    if d==3:
        basis = list(G.GeneratorsOfGroup())
        assert len(basis)==3
        bits3 = list(product(range(2),repeat=3))
        points = {b:basis[0]**b[0]*basis[1]**b[1]*basis[2]**b[2] for b in bits3}
        assert set(points.values())==set(G.AsList())
        planes = {frozenset(points[b] for b in bits3 if sum(x*y for x,y in zip(a,b))%2==0)
                  for a in bits3 if any(a)}
        assert len(planes)==7 and planes=={frozenset(U.AsList()) for U in G.AllSubgroups() if U.Size()==4}
G = libgap.AbelianGroup([4,2])
a = next(x for x in G.AsList() if x.Order()==4)
register(G,{G.One(),a**2},3)
G = libgap.AbelianGroup([6,2])
register(G,{x for x in G.AsList() if x**3==G.One()},3)
G = libgap.AbelianGroup([3,3])
register(G,set(G.AsList()),0)
for n in (3,4,5,6):
    G = libgap.DihedralGroup(2*n)
    a = next(x for x in G.AsList() if x.Order()==n)
    if n==3:
        assert group_id(G)==group_id(libgap.SymmetricGroup(3))
    register(G,{a**(2*i) for i in range(n)},1 if n%2 else 3)
G = libgap.QuaternionGroup(8)
minus_one, = [x for x in G.AsList() if x.Order()==2]
register(G,{G.One(),minus_one},3)
G = libgap.SmallGroup(12,1)
a,b = next((x,y) for x,y in product(G.AsList(),repeat=2)
           if x.Order()==3 and y.Order()==4 and y*x*y.Inverse()==x.Inverse())
assert G.Subgroup([a,b]).Size()==12
register(G,{a**i*b**j for i in range(3) for j in (0,2)},1)
G = libgap.AlternatingGroup(4)
register(G,set(G.AsList()),0)
assert set(named)=={key for key in results if key[0]<=12}
assert len(named)==24 and Counter(named.values())=={0:8,1:9,3:6,7:1}
emit("x.grp.cosets.index-two.18", "All 24 types through order 12, counts 0,1,3,7 for 8,9,6,1 types respectively. All 74 types through order 24 satisfy count [G:Q]-1, never 2, zero in odd order.")
emit("x.grp.cosets.index-two.18.solution", "Square subgroups and index-2 counts for all 24 types through order 12. Zero for odd orders and A4, one for even cyclic, S3,D5,Dic3, three for V4,C4xC2,D4,Q8,C6xC2,D6, seven planes for C2^3. Dic3 generators of orders 3,4 with inversion, Q of order 6.")


F = GF(2)
assert F.order()==2 and set(F)=={F(0),F(1)}
assert all(F(0)*a==0 and F(1)*a==a for a in F)
emit("x.grp.cosets.index-two.20.solution", "F2 consists of 0 and 1, with zero and identity scalar actions on both field elements.")
