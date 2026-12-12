"""Finite evidence for 11-quotient-group. Run with sage -python."""
from sage.all import *
from sage.libs.gap.libgap import libgap
from itertools import product
from collections import Counter
from math import gcd


def emit(atom, cases):
    print(f"{atom}: {cases}")


def exercise(number, cases, solution=False):
    emit(f"x.grp.cosets.quotient-group.{number:02}" + (".solution" if solution else ""), cases)


# The zero modulus in the cyclic proof. Formal integer translates of {0}.
R = PolynomialRing(ZZ, names=('a', 'b'))
a, b = R.gens()
zero = {R(0)}
assert ZZ.ideal(0).is_zero() and ZZ.ideal(1).is_one()
assert {a+x for x in zero} == {a}
assert {(a+x)+(b+y) for x in zero for y in zero} == {a+b}
emit("grp.cosets.quotient-of-cyclic.proof-coset-of-a-generator-generates",
     "0Z and 1Z as integer ideals, singleton translates and their symbolic sum for modulus 0.")

# A separate finite counterexample to the refuted claim.
M = range(3)
add = lambda x, y: min(2, x+y)
assert all(add(0,x) == add(x,0) == x for x in M)
assert all(add(add(x,y),z) == add(x,add(y,z)) for x,y,z in product(M, repeat=3))
assert all((add(x,y)>0) == (add(u,v)>0) for x,y,u,v in product(M, repeat=4)
           if (x>0)==(u>0) and (y>0)==(v>0))
assert all({add(x,0)} != {1,2} for x in M)
emit("grp.cosets.false-compatible-partition-in-a-monoid",
     "All triples and representative changes on {0,1,2} with addition capped at 2, blocks {0},{1,2}, no translate of {0} equals {1,2}.")

# Positive inputs are 1+a or 1+b for arbitrary nonnegative a,b.
# Coefficientwise nonnegativity and a positive constant certify positivity.
def positive(f):
    return f.constant_coefficient() > 0 and all(c >= 0 for c in f.coefficients())


for i,j in product(range(2),repeat=2):
    f = i*(1+a) + j*(1+b)
    assert (f == 0) if i+j == 0 else positive(f)
assert {ZZ(1)+x for x in [0]} == {1} and 1>0 and 2>0 and -1 not in NN
emit("grp.cosets.false-compatible-partition-in-a-monoid.witness",
     "All four zero/positive sum classes via nonnegative polynomial coefficients, 1 and 2 positive, 1+{0}={1}, -1 outside N.")

# P(m,p): each class is a singleton or r+p*t with t nonnegative.
# The least tail representatives run from m to m+p-1.
def partition(m,p):
    def label(x):
        return x if x<m else m+(x-m)%p
    labels = range(m+p)
    table = {}
    for i,j in product(labels,repeat=2):
        f = R(i+j) + (p*a if i>=m else 0) + (p*b if j>=m else 0)
        k = label(i+j)
        if k<m:
            assert f == k
        else:
            assert all(c>=0 and c%p==0 for c in (f-k).coefficients())
        table[i,j] = k
    assert all(table[0,i]==table[i,0]==i for i in labels)
    assert all(table[table[i,j],k]==table[i,table[j,k]] for i,j,k in product(labels,repeat=3))
    if m:
        assert label(0)==0 and label(m)==label(m+p)!=0 and label(p)!=0
    else:
        assert all(table[i,j]==(i+j)%p for i,j in product(labels,repeat=2))


for p in range(1,25):
    for m in range(25-p):
        partition(m,p)
exercise(23, "Every P(m,p) with m+p <= 24, all class sums by symbolic tails, singleton zero for m>0 and Z/p addition for m=0.")
assert ZZ.is_integral_domain()
assert positive(1+a) and positive(1+a+b)  # m >= 1 and every tail m+t
assert (1+a)*(1+b) == 1+a+b+a*b and positive((1+a)*(1+b))
assert (1+a)*0 == 0*(1+b) == 0*0 == 0
block = lambda x: (x>=2)-(x<=-2)
assert block(0)==block(1)==0 and block(2)==1
assert 0*2==0 and 1*2==2 and block(0*2)!=block(1*2)
exercise(23, "Singleton zero for positive thresholds via symbolic tails, zero/nonzero products via ZZ being an integral domain, incompatible integer blocks from 0*2=0 and 1*2=2.", True)

# Exact n-torsion in Q/Z: nx integral iff x belongs to (1/n)Z.
# Compute the inverse image lattice and reduce modulo Z.
for n in range(1,25):
    L = matrix(QQ, [[n]]).inverse()
    step = L[0,0]
    assert n*step == 1 and step == QQ(1)/n
    residues = {k*step-floor(k*step) for k in range(n)}
    assert len(residues)==n and all(n*x in ZZ for x in residues)
    assert all(x+y-floor(x+y) in residues for x,y in product(residues,repeat=2))
    # Identify the full kernel with Z/n by the inverse lattice basis.
    assert all((i*step+j*step)-((i+j)%n)*step in ZZ for i,j in product(range(n),repeat=2))
    kernel = libgap.CyclicGroup(n)
    assert sum(U.Size()==n for U in kernel.AllSubgroups())==1
exercise(18, "Part (a), n=1..24, inverse image of Z under x -> nx on Q, n distinct residues with Z/n addition and a unique order-n subgroup in that kernel.")


# Enumerate invariant equivalences independently of the subgroup list.
# Join the orbits of (e,x) under all right translations. Every invariant
# equivalence is a union of such orbits, hence occurs among these joins.
def invariant_partitions(T):
    n = len(T)
    start = tuple(range(n))
    seen = {start}
    todo = [start]
    while todo:
        P = todo.pop()
        for x in range(n):
            if P[x]==P[0]:
                continue
            labels = list(P)
            for i,j in enumerate(T[x]):
                u,v = labels[i],labels[j]
                if u!=v:
                    lo,hi = sorted((u,v))
                    labels = [lo if t==hi else t for t in labels]
            Q = tuple(labels)
            if Q not in seen:
                seen.add(Q)
                todo.append(Q)
    return seen


def gid(G):
    return tuple(map(int,G.IdGroup()))


def powers_of(p, values):
    return all(set(ZZ(x).prime_divisors()) <= {p} for x in values)


counts = Counter()
primes = list(prime_range(25))
dihedral = {gid(libgap.DihedralGroup(2*n)): n for n in range(1,13)}


def sweep(G):
    key = gid(G)
    elements = list(G.AsList())
    e = G.One()
    elements.remove(e)
    elements.insert(0,e)
    index = {x:i for i,x in enumerate(elements)}
    T = [[index[x*y] for y in elements] for x in elements]
    X = range(len(T))
    inv = [row.index(0) for row in T]
    orders = [int(x.Order()) for x in elements]
    comm = {T[T[T[x][y]][inv[x]]][inv[y]] for x in X for y in X}
    sub = {frozenset(index[x] for x in H.AsList()):H for H in G.AllSubgroups()}
    normals = {frozenset(index[x] for x in H.AsList()) for H in G.NormalSubgroups()}
    partitions = invariant_partitions(T)
    expected = {tuple(min(T[h][x] for h in H) for x in X) for H in sub}
    assert partitions == expected and len(partitions)==len(sub)
    counts['groups'] += 1
    counts['sub'] += len(sub)
    counts['normal'] += len(normals)
    abelian = bool(G.IsAbelian())
    cyclic = bool(G.IsCyclic())
    for P in partitions:
        H = frozenset(i for i in X if P[i]==P[0])
        assert H in sub
        blocks = set(P)
        assert all({y for y in X if P[y]==P[x]} == {T[h][x] for h in H} for x in X)
        right = all(P[T[x][y]]==P[T[P[x]][y]] for x in X for y in X)
        left = all(P[T[x][y]]==P[T[x][P[y]]] for x in X for y in X)
        compatible = all(P[T[x][y]]==P[T[P[x]][P[y]]] for x in X for y in X)
        assert right and compatible==(right and left) and compatible==(H in normals)
        if key==(6,1) and not compatible:
            counts['s3'] += 1
        m = len(H)
        ho = {orders[h] for h in H}
        assert sub[H].IsFinite() and all(1<=k<=m for k in ho)
        assert not cyclic or sub[H].IsCyclic()
        assert not abelian or sub[H].IsAbelian()
        assert set(orders)!={1} or ho=={1}
        if comm<=H:
            counts['comm'] += 1
            assert H in normals
        if H not in normals:
            continue
        Q = G.FactorGroup(sub[H])
        q = len(blocks)
        assert Q.Size()==q and Q.IsFinite()
        mul = {(x,y):P[T[x][y]] for x in blocks for y in blocks}
        assert all(mul[0,x]==mul[x,0]==x for x in blocks)
        assert all(mul[P[inv[x]],P[x]]==mul[P[x],P[inv[x]]]==0 for x in X)
        assert all(mul[mul[x,y],z]==mul[x,mul[y,z]] for x,y,z in product(blocks,repeat=3))
        assert not (comm<=H or abelian) or Q.IsAbelian()
        assert not cyclic or Q.IsCyclic()
        generators = [P[index[g]] for g in G.GeneratorsOfGroup()]
        reached = {0}
        while True:
            new = {mul[x,y] for x in reached for y in generators} - reached
            if not new:
                break
            reached.update(new)
        assert reached==blocks
        qo = set()
        for x in blocks:
            y = x
            k = 1
            while y!=0 and k<=q:
                y = mul[y,x]
                k += 1
            assert k<=q
            qo.add(k)
            lifts = {orders[t] for t in X if P[t]==x}
            if gcd(m,k)==1:
                counts['lift'] += 1
                assert k in lifts
            elif k not in lifts:
                counts['fail'] += 1
        if gcd(m,q)==1:
            counts['unique'] += 1
            assert [K for K in sub if len(K)==m]==[H]
        for p in primes:
            if powers_of(p,[m,q]):
                assert powers_of(p,[len(X)])
            if powers_of(p,ho|qo):
                assert powers_of(p,orders)
            if ho|qo <= {1,p} and not set(orders)<={1,p}:
                counts['exponent'] += 1

    if abelian:
        counts['abelian'] += 1
        assert Counter(gid(U) for U in sub.values()) == Counter(gid(G.FactorGroup(U)) for U in sub.values())

    if key in dihedral:
        n = dihedral[key]
        assert len(X)==2*n
        for r in X:
            if orders[r]!=n:
                continue
            rotations = {0}
            x = 0
            for _ in range(n):
                x = T[r][x]
                rotations.add(x)
            for H,U in sub.items():
                if H <= rotations:
                    d,rem = divmod(n,len(H))
                    assert rem==0 and H in normals and gid(G.FactorGroup(U))==gid(libgap.DihedralGroup(2*d))
                    counts['rotation'] += 1
                    counts['d'+str(d)] += 1


for size in range(1,25):
    for i in range(1,int(libgap.NumberSmallGroups(size))+1):
        sweep(libgap.SmallGroup(size,i))
assert counts['groups']==74 and len(dihedral)==12
assert counts['s3']==3 and counts['fail'] and counts['exponent']
bound = "All 74 SmallGroups types of orders 1-24"
assert block(0*2)!=block(1*2)
emit("grp.cosets.compatible-partition", f"{bound}, all {counts['normal']} compatible partitions, all representative products, block triples, identities and inverses, plus P(m,p) for m+p <= 24 and the integer 0*2 versus 1*2 conflict.")
assert ZZ.characteristic()==0 and ZZ.is_integral_domain()
assert Zmod(2)(1).additive_order()==2 and ZZ(1).additive_order()==Infinity
emit("grp.cosets.inherited-property", f"{bound}, {counts['sub']} subgroups and {counts['normal']} quotients, abelian, cyclic, finite and periodic inheritance, torsion-free subgroup case for trivial parent, quotient generation by generator images, Z a characteristic-zero domain, additive orders of 1 in Z and Z/2.")
exercise(10, f"{bound}, every coset of every normal subgroup, {counts['lift']} coprime cases with exact-order lifts and {counts['fail']} noncoprime failures.")
exercise(11, f"{bound}, every normal subgroup and primes <= 24, group orders and all element orders for p-powers, {counts['exponent']} failures for exact order p off the identity.")
exercise(16, f"{bound}, D1 through D12, {counts['rotation']} rotation-generator/subgroup pairs, normality and quotient type D_d of order 2d.")
exercise(24, f"{bound}, {counts['unique']} coprime normal subgroup/index cases compared with all subgroups of matching order.")


# Sage permutations act on the right. Reverse factors for lesson notation.
def compose(*factors):
    return prod(reversed(factors))


S = SymmetricGroup(3)
t,u,v,c = [S(s) for s in ("(1,2)","(1,3)","(2,3)","(1,2,3)")]
A = {S.one(),c,c**-1}
D = SymmetricGroup(4).subgroup(["(1,2,3,4)","(2,4)"])
r,s = D.gens()
if r.order()!=4:
    r,s = s,r
assert D.order()==8 and r.order()==4 and s.order()==2
Z = {D.one(),r**2}
for G,H,x,y,z in [(S,A,t,u,c),(D,Z,r,s,r**2)]:
    values = {compose(i,j,i**-1,j**-1) for i in G for j in G}
    assert values==H and compose(x,y,x**-1,y**-1)==z and set(G.subgroup([z]))==H
    U = G.subgroup(list(H))
    assert U.is_normal(G) and G.quotient(U).is_abelian()
    assert all(H<=set(K) for K in G.subgroups() if values<=set(K))
assert t**-1==t and u**-1==u and compose(t,u,t,u)==c
assert A==set(AlternatingGroup(3)) and S.order()//len(A)==2
assert compose(s,r**-1,s**-1)==r and compose(r,r)==r**2
assert gid(libgap(D.quotient(D.subgroup([r**2]))))==(4,2)
exercise(9, f"{bound}, all pairs and subgroups, {counts['comm']} containing all commutators are normal with abelian quotient, minima A3 in S3 and <r^2> in D4.")
exercise(9, "Full commutator sets A3={e,(123),(132)} and {e,r^2}, normal with quotients C2 and V4, [(12),(13)]=(123) and [r,s]=r^2 generate them, s r^-1 s^-1=r.", True)

H = {S.one(),t}
coset = lambda g: frozenset(compose(h,g) for h in H)
assert not S.subgroup([t]).is_normal(S)
assert all(coset(compose(x,y))==coset(compose(w,y)) for x,w,y in product(S,repeat=3)
           if coset(x)==coset(w))
assert coset(S.one())==coset(t)==H and compose(u,t)==c
assert coset(u)=={u,c**-1} and coset(v)==coset(c)=={v,c} and coset(u)!=coset(c)
exercise(21, f"{bound}, all {counts['sub']} right-invariant equivalences versus every subgroup's right cosets, left and joint compatibility on each, three right-only S3 partitions including <(12)> cosets.")
exercise(21, "S3, nonnormal H={e,(12)}, all right translations, (13)(12)=(123), H(13)={(13),(132)} and H(23)={(23),(123)} distinct.", True)

for p in (2,3):
    R = Zmod(p*p)
    N = {i*R(p) for i in range(p)}
    assert len(N)==p and R(p).additive_order()==p
    assert all(x.additive_order()==p for x in N if x)
    classes = {frozenset(x+y for y in N) for x in R}
    assert len(classes)==p and all(next(k for k in range(1,p+1) if k*x in N)==p
                                    for x in R if x not in N)
    assert R(1).additive_order()==p*p
    if p==2:
        assert N=={R(0),R(2)} and R(1)+R(1)==R(2) and gcd(2,len(N))==2
        assert {R(1)+x for x in N}=={R(1),R(3)} and R(3).additive_order()==4
        exercise(10, "Z/4, N={0,2}, 1+N={1,3} of order 2, gcd(2,2)=2 and both lifts have order 4.", True)
exercise(11, "p=2,3 in Z/p^2, all multiples of p and quotient classes, both groups of order p with nonzero orders p, 1 of order p^2, 1+1=2 in Z/4.", True)

V = libgap.AbelianGroup([2,2])
pairs = [U for U in V.AllSubgroups() if U.Size()==2]
assert len(pairs)==3 and all(V.IsNormal(U) and V.Index(U)==2 for U in pairs)
exercise(24, "All three order-2 subgroups of V4 normal of index 2.", True)
for d,target in [(1,libgap.CyclicGroup(2)),(2,V)]:
    B = libgap.DihedralGroup(2*d)
    assert counts['d'+str(d)] and B.Size()==2*d and gid(B)==gid(target)
    assert all(x**2==B.One() for x in B.AsList())
    for x,y in product(B.AsList(),repeat=2):
        if x.Order()==d and y not in B.Subgroup([x]).AsList():
            assert y**2==B.One() and y*x*y.Inverse()==x.Inverse() and (x*y)**2==B.One()
exercise(16, "Boundary types D1=C2 and D2=V4 of orders 2 and 4, every square and every rotation/reflection pair in these types.", True)


# Match each kernel individually, retaining repeated isomorphism types.
def inventory(G, kernels, types, missing):
    actual = {frozenset(U.AsList()):gid(G.FactorGroup(U)) for U in G.NormalSubgroups()}
    expected = {frozenset(K):typ for K,typ in zip(kernels,types,strict=True)}
    assert len(expected)==len(kernels) and actual==expected
    subgroups = list(G.AllSubgroups())
    assert set(actual.values())-{gid(U) for U in subgroups}==missing
    return {frozenset(U.AsList()) for U in subgroups}


one,two,four = (1,1),(2,1),gid(V)
B = libgap(D)
x,y = libgap(r),libgap(s)
e = B.One()
even = {e,x**2,y,x**2*y}
odd = {e,x**2,x*y,x**3*y}
rot = {x**k for k in range(4)}
kernels = [{e},{e,x**2},rot,even,odd,B.AsList()]
subs = inventory(B,kernels,[gid(B),four,two,two,two,one],set())
assert len(subs)==10 and set(B.Centre().AsList())=={e,x**2}
assert gid(B.Subgroup([x**2,y]))==four and gid(B.Subgroup([y]))==two
assert set(B.Subgroup([x**2,y]).AsList())==even
assert subs-{frozenset(K) for K in kernels}=={frozenset([e,x**k*y]) for k in range(4)}
assert all(x*(x**k*y)*x.Inverse()==x**(k+2)*y for k in range(4))

B = libgap.QuaternionGroup(8)
e = B.One()
z, = [g for g in B.AsList() if g.Order()==2]
i,j = next((g,h) for g,h in product(B.AsList(),repeat=2) if g*h!=h*g)
assert set(B.Centre().AsList())=={e,z}
assert all(g**2==z for g in [i,j,i*j])
kernels = [{e},{e,z}]+[{e,z,g,z*g} for g in [i,j,i*j]]+[B.AsList()]
assert len(inventory(B,kernels,[gid(B),four,two,two,two,one],{four}))==6

B = libgap.CyclicGroup(12)
x = next(g for g in B.AsList() if g.Order()==12)
sizes = [1,2,3,4,6,12]
kernels = [{x**(k*(12//d)) for k in range(d)} for d in sizes]
assert [len(K) for K in kernels]==sizes
assert len(inventory(B,kernels,[gid(libgap.CyclicGroup(12//d)) for d in sizes],set()))==6

B = libgap.SymmetricGroup(4)
K = {B.One()} | {libgap(SymmetricGroup(4)(w)) for w in ["(1,2)(3,4)","(1,3)(2,4)","(1,4)(2,3)"]}
three_sym = gid(libgap.SymmetricGroup(3))
inventory(B,[{B.One()},K,libgap.AlternatingGroup(4).AsList(),B.AsList()],
          [gid(B),three_sym,two,one],set())
assert gid(B.Stabilizer(4))==three_sym and gid(B.Subgroup([libgap(SymmetricGroup(4)("(1,2)"))]))==two
exercise(17, f"D4,Q8,C12,S4, all normal subgroups, quotient types and subgroup matches. Equal quotient/subgroup type multiplicities for all {counts['abelian']} abelian SmallGroups types through order 24.")
exercise(17, "Exact normal lists (6,6,6,4) for D4,Q8,C12,S4. First two give parent,V4,3 C2,1 with 10 and 6 subgroups, only Q8 lacks V4. Four reflection conjugates, both centres, V4 and C2 embeddings in D4. C12 gives C12,C6,C4,C3,C2,1. S4 gives S4,S3,C2,1 with Stab(4) and <(12)> checked.", True)

