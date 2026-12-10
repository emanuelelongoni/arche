from sage.all import libgap as g,euler_phi,gcd,prime_divisors,is_squarefree,is_prime,Partitions,matrix,CyclotomicField,GF
from itertools import product
from collections import Counter
import sage.version
print(sage.version.version,g.eval("GAPInfo.Version"))
N=lambda n:int(g.NrSmallGroups(n))
G=lambda n:list(g.AllSmallGroups(n))
I=lambda h:int(h.IdGroup()[1])
A=lambda *xs:g.AbelianGroup(list(xs))
P=g.DirectProduct
D=lambda n:g.DihedralGroup(2*n)
S=g.SymmetricGroup(3)
z=lambda h:int(h.Centre().Size())
stat=lambda h:Counter(int(x.Order()) for x in h.Elements())
def regular(E,mul,gens=None):
 idx={x:i+1 for i,x in enumerate(E)}
 # GAP right permutations R_x:R_z -> R_zx on underlying points z.
 h=g.Group([g.PermList([idx[mul(y,x)] for y in E]) for x in (gens or E)])
 assert int(h.Size())==len(E)
 return h
def T(n,m,t,s=0):
 assert pow(t,m,n)==1 and (t-1)*s%n==0
 return regular(list(product(range(n),range(m))),lambda x,y:((x[0]+y[0]*t**x[1]+s*((x[1]+y[1])//m))%n,(x[1]+y[1])%m),[(1,0),(0,1)])
Q=lambda n:T(2*n,2,-1,n)
def dih(p):
 return regular(list(product(range(p),range(p),range(2))),lambda x,y:tuple((x[i]+(-1)**x[2]*y[i])%p for i in range(2))+((x[2]+y[2])%2,))
ns=[N(i) for i in range(1,60)]
print('census 1..59',ns)
assert sum(ns[:15])==28 and sum(ns[:31])==93 and sum(ns[:50])==257
assert [sum(ns[d-1:50:d]) for d in (16,8)]==[117,151]
assert all(any(is_prime(n//int(k.Size())) for k in h.NormalSubgroups()) for n in range(2,60) for h in G(n))
print('missing counts',g.eval('Filtered([1..2000], n->not NumberSmallGroupsAvailable(n))'),N(1024))
print('known total',g.eval('Sum(Filtered([1..2000],NumberSmallGroupsAvailable),NrSmallGroups)'))
v=[n for n in range(1,51) if N(n)==1]
print(v,[n for n in range(2,51) if not is_prime(n) and is_squarefree(n)])
assert [int(euler_phi(n)) for n in [5,8,9,15,16,21,561]]==[4,4,6,8,8,12,320]
assert [i**3%5 for i in range(1,5)]==[1,3,2,4]
for n in range(1,60):
 assert (N(n)==1)==(gcd(n,euler_phi(n))==1)
 for p in map(int,prime_divisors(n)):
  if n%(p*p)==0:assert not A(p,n//p).IsCyclic()
  for q in map(int,prime_divisors(n)):
   if (p-1)%q==0:
    u=next(i for i in range(2,p) if pow(i,q,p)==1)
    h=P(T(p,q,u),A(n//(p*q)))
    assert not h.IsAbelian() and int(h.Size())==n
 for m in range(1,60//n+1):
  assert len({I(P(h,A(m))) for h in G(n)})==N(n)<=N(n*m)
 if n%2 and 3<=n<60:assert N(2*n)>N(n) and z(D(n))==1
assert all(h.IsAbelian() for n in [1,3,4,9,45] for h in G(n))
assert all(h.IsAbelian() or int(h.Exponent())!=3 for n in range(1,27) for h in G(n))
assert N(255)==N(561)==1 and gcd(255,16)==1 and 85%3==1
w=P(T(31,5,2),A(13))
assert int(w.Size())==2015 and not w.IsAbelian()
print('abelian counts',[(n,sum(bool(h.IsAbelian()) for h in G(n))) for n in [2,4,8,16,32,36,40,45,48,50]])
assert len(set(map(I,[A(4,9),A(2,2,9),A(4,3,3),A(2,2,3,3)])))==4
print('partitions',[Partitions(k).cardinality() for k in range(1,6)])
def act(a,b):
 return regular(list(product(range(3),range(4),range(2))),lambda x,y:((x[0]+(-1)**(a*x[1]+b*x[2])*y[0])%3,(x[1]+(-1)**x[2]*y[1])%4,(x[2]+y[2])%2))
assert I(act(0,1))==I(D(12)) and I(D(6))==I(P(S,A(2)))
B=regular(list(product(range(4),range(2),range(2))),lambda x,y:((x[0]+y[0])%4,(x[1]+y[1]+x[2]*y[0])%2,(x[2]+y[2])%2))
K=CyclotomicField(4)
X,Z,J=[matrix(K,2,a) for a in [[0,1,1,0],[1,0,0,-1],[K.gen(),0,0,K.gen()]]]
def tup(m):return tuple(m.list())
E={tup((X*Z)**i*X**j) for i,j in product(range(4),range(2))}
assert len(E)==8 and E.intersection(tup(J**i) for i in range(4))=={tup(J**0),tup(J**2)}
L=list({tup(matrix(K,2,x)*J**i) for x in E for i in range(4)})
C=regular(L,lambda x,y:tup(matrix(K,2,x)*matrix(K,2,y)))
U=regular(list(product(range(3),repeat=3)),lambda x,y:((x[0]+y[0])%3,(x[1]+y[1])%3,(x[2]+y[2]+x[0]*y[1])%3))
M={16:[A(16),A(8,2),A(4,4),A(4,2,2),A(2,2,2,2),P(A(2),D(4)),P(A(2),Q(2)),D(8),Q(4),T(8,2,3),T(8,2,5),T(4,4,-1),B,C],
18:[A(18),A(6,3),D(9),P(S,A(3)),dih(3)],20:[A(20),A(10,2),D(10),Q(5),T(5,4,2)],21:[A(21),T(7,3,2)],22:[A(22),D(11)],
24:[A(24),A(12,2),A(6,2,2),P(A(2),g.AlternatingGroup(4)),P(A(2),D(6)),P(A(2),Q(3)),P(A(3),D(4)),P(A(3),Q(2)),P(A(4),S),g.SymmetricGroup(4),g.SL(2,3),D(12),Q(6),T(3,8,-1),act(1,0)],
25:[A(25),A(5,5)],26:[A(26),D(13)],27:[A(27),A(9,3),A(3,3,3),U,T(9,3,4)],28:[A(28),A(14,2),D(14),Q(7)],30:[A(30),D(15),P(A(5),S),P(A(3),D(5))],50:[A(50),D(25),A(5,5,2),dih(5),P(A(5),D(5))]}
for n in [*range(16,32),50]:
 hs=M.get(n,[A(n)])
 print(n,list(map(I,hs)))
 assert all(int(h.Size())==n for h in hs) and sorted(map(I,hs))==list(range(1,N(n)+1))
for n in (16,24,27):
 for h in M[n]:
  print(n,I(h),bool(h.IsAbelian()),sorted(stat(h).items()),z(h),bool(h.Centre().IsCyclic()),int(h.Exponent()),int(g.eval('G->Length(Set(Elements(G),x->x^2))')(h)))
assert len({tuple(sorted(stat(h).items())) for h in M[24]})==15
for n,cut in [(16,7),(24,9)]:
 products={I(P(a,b)) for d in range(2,n) if n%d==0 for a in G(d) for b in G(n//d)}
 assert all(I(h) not in products for h in M[n][cut:])
for h in M[27][-2:]:
 assert g.eval('G->Size(Centre(G))=3 and AbelianInvariants(G/Centre(G))=[3,3] and ForAll(G,x->ForAll(G,y->(x*y)^3=x^3*y^3))')(h)
 print('complemented order-9 types',g.eval('G->Set(Filtered(AllSubgroups(G),N->Size(N)=9 and IsNormal(G,N) and ForAny(G,b->Order(b)=3 and not b in N)),AbelianInvariants)')(h))
assert g.eval('G->ForAll(AllSubgroups(G),N->Size(N)<>4 or ForAll(G,x->Order(x)<>2 or x in N))')(Q(2))
assert g.eval('G->ForAll(Filtered(Elements(G),x->Order(x)=9),a->ForAll(Filtered(Elements(G),b->not b in Group(a) and b*a/b=a^4),b->ForAll(Filtered([0..2],k->b^3=a^(3*k)),k->Order(b*a^(-k))=3)))')(M[27][-1])
gl=g.GL(3,3)
assert int(gl.Size())==11232 and I(gl.SylowSubgroup(3))==I(U)
assert int(g.eval('Length(Filtered(ConjugacyClasses(GL(2,5)),c->Order(Representative(c))<=2))'))==3
for n,r in [(15,[1,4,11,14]),(16,[1,7,9,15]),(25,[1,24])]:
 assert [i for i in range(n) if i*i%n==1]==r
H=[A(32),A(16,2),D(16),T(16,2,7),T(16,2,9),Q(8)]
assert sorted(map(I,H))==sorted(I(h) for h in G(32) if stat(h)[16])
print('32 IDs and involutions',[(I(h),stat(h)[2]) for h in H])
for t in [1,7,9,15]:
 print('all admissible s for twist',t,[(s,I(T(16,2,t,s))) for s in range(16) if s*(t-1)%16==0])
for k in (3,4):
 seen=set()
 for r in range(k+1):
  s=k-r
  for code in range(1<<(r*r*s)):
   def mul(x,y):
    v=x^y
    for i,j in product(range(r),repeat=2):
     if (x>>i)&(y>>j)&1:v^=((code>>(s*(r*i+j)))&((1<<s)-1))<<r
    return v
   h=regular(range(1<<k),mul,[1<<i for i in range(k)])
   seen.add(I(h))
   if k==3 and r==2 and code in [0,1,2,11]:print('beta',code,I(h),h.StructureDescription())
 print('k, beta IDs',k,sorted(seen))
 assert seen=={I(h) for h in G(1<<k) if int(h.Exponent())<=4}
print('PASS')
# Normal form at one prime-index kernel in every small group
check=g.eval('''function(G)
local M,p,x,i,j,y,b,z;
M:=First(NormalSubgroups(G),H->IsPrimeInt(Index(G,H)));
p:=Index(G,M); x:=First(G,a->not a in M); z:=x^p;
for i in [0..p-1] do for j in [0..p-1] do
 for y in M do for b in M do
 if (y*x^i)*(b*x^j)<>y*(x^i*b/x^i)*z^QuoInt(i+j,p)*x^((i+j) mod p) then return false;fi;
 od;od;
od;od;
return true;end''')
assert all(check(h) for n in range(2,60) for h in G(n))
assert [i for i in range(9) if i**3%9==1]==[1,4,7]
assert g.eval('G->ForAll(G,x->ForAll(G,y->x*y=y*x or (function(c,L) return Length(Set(List(L,u->x^u[1]*y^u[2]*c^u[3])))=27 and ForAll(L,u->ForAll(L,v->(x^u[1]*y^u[2]*c^u[3])*(x^v[1]*y^v[2]*c^v[3])=x^(u[1]+v[1])*y^(u[2]+v[2])*c^(u[3]+v[3]-u[2]*v[1]))); end)(x*y/x/y,Tuples([0..2],3))))')(U)
assert g.eval('ForAll(Elements(GL(3,3)),x->not (IsUpperTriangularMat(x) and DiagonalOfMat(x)=[One(GF(3)),One(GF(3)),One(GF(3))]) or Order(x)<=3)')
assert g.eval('IsCyclic(Units(Integers mod 25))')
assert I(T(8,2,-1))==I(D(8)) and I(T(16,2,-1))==I(D(16))
assert I(A(6,2,2))==I(A(3,2,2,2))
print('extended checks PASS')
