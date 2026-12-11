from sage.all import ZZ,QQ,Integers,euler_phi as f,moebius as mu,prod,divisors,prime_range,CyclotomicField,libgap as g,version
from math import gcd
from collections import Counter
print(version(),g.eval('GAPInfo.Version'))
U=lambda n:[a for a in range(n) if gcd(a,n)==1]
rows={}
rec={}
for n in range(1,513):
 D=divisors(n)
 a=[k for k in range(1,n+1) if gcd(k,n)==1]
 assert len(a)==len(U(n))==f(n)==Integers(n).unit_group_order()
 assert (len([k for k in a if k<n])==f(n))==(n!=1)
 assert (f(n)==n-1)==ZZ(n).is_prime()
 assert (2*sum(a)==n*f(n))==(n!=1)
 if n>=3:assert not f(n)%2 and all(k!=n-k and n-k in a for k in a)
 rec[n]=n-sum(rec[d] for d in D[:-1])
 assert rec[n]==f(n)==prod(p**(k-1)*(p-1) for p,k in ZZ(n).factor())==sum(mu(d)*(n//d) for d in D)
 assert all(f(n)%f(d)==0 for d in D)
 assert all(f(n**k)==n**(k-1)*f(n) for k in range(1,5))
 for p in (2,3):assert f(p*n)==(p if n%p==0 else p-1)*f(n)
 assert sum(gcd(k,n) for k in range(1,n+1))==sum(d*f(n//d) for d in D)
 if n<=80:
  assert all({k%d for k in U(n)}==set(U(d)) for d in D)
  R=Integers(n)
  rows[n]={d:[k for k in range(n) if R(k).additive_order()==d] for d in D}
  for d,L in rows[n].items():
   assert L==[r*(n//d) for r in U(d)] and len(L)==f(d)
   assert [(QQ(k or n)/n).numerator() for k in L]==(U(d) if d>1 else [1])
   assert all((QQ(k or n)/n).denominator()==d for k in L)
  for k in range(-n,n+1):
   assert any((k*u-1)%n==0 for u in range(n))==(gcd(k,n)==1)
assert rows[12]=={1:[0],2:[6],3:[4,8],4:[3,9],6:[2,10],12:[1,5,7,11]}
assert rows[30][30]==[1,7,11,13,17,19,23,29] and rows[30][5]==[6,12,18,24] and rows[30][6]==[5,25]
assert list(map(len,rows[30].values()))==[1,1,2,4,2,4,8,8]
assert list(rec.values())[:24]==[1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8]
assert [f(n) for n in (36,97,100,210,1001,1024,2250)]==[12,96,40,48,720,512,600]
assert [gcd(k,12) for k in range(1,13)]==[1,2,3,4,1,6,1,4,3,2,1,12]
assert sum(gcd(k,12) for k in range(1,13))==40
assert next(n for n in rec if n%f(n))==3 and next(n for n in rec if 2*f(n)<n)==6
assert next(n for n in rec if f(3*n)!=2*f(n))==3
for m in range(1,101):
 for n in range(1,101):
  c=gcd(m,n)
  assert f(m)*f(n)*c==f(m*n)*f(c)
  assert (f(m*n)==f(m)*f(n))==(c==1)
  if max(m,n)<=25:
   assert (len({(x%m,x%n) for x in range(m*n)})==m*n)==(c==1)
   assert all((gcd(x,m*n)==1)==(gcd(x%m,m)==gcd(x%n,n)==1) for x in range(m*n))
for m,expected in zip([1,2,4,6,8,14],[[1,2],[3,4,6],[5,8,10,12],[7,9,14,18],[15,16,20,24,30],[]]):
 # Independent bound n<=2 phi(n)^2 by prime powers
 b=prod(p**(1+ZZ(m).valuation(p)) for p in prime_range(m+2) if m%(p-1)==0)
 ans=[n for n in range(1,2*m*m+1) if len(U(n))==m]
 assert ans==expected==[d for d in divisors(b) if f(d)==m]
 print('inverse',m,b,ans)
for p,h,seq in [(19,2,[2,4,8,16,13,7,14,9,18,17,15,11,3,6,12,5,10,1]),(23,5,[5,2,10,4,20,8,17,16,11,9,22,18,21,13,19,3,15,6,7,12,14,1])]:
 assert [pow(h,k,p) for k in range(1,p)]==seq
 bins={d:[k for k in range(p-1) if Integers(p)(pow(h,k,p)).multiplicative_order()==d] for d in divisors(p-1)}
 assert bins==rows[p-1]
 print(p,[(d,L,[pow(h,k,p) for k in L]) for d,L in bins.items()])
for n in range(1,73):
 z=CyclotomicField(n).gen()
 assert sum(z**i for i in range(n))==int(n==1)
 prim=[z**i for i in range(n) if (z**i).multiplicative_order()==n]
 assert len(prim)==f(n) and sum(prim)==mu(n)
 for k in range(n+1):
  d=n//gcd(k,n)
  assert sum(x**k for x in prim)==mu(d)*f(n)/f(d)
assert [mu(n) for n in range(1,13)]==[1,-1,-1,0,-1,1,-1,0,0,1,-1,0]
stats=g.eval('''function(G)
local X,C;
X:=Elements(G);
C:=Set(List(X,x->Group([x])));
return [Collected(List(X,Order)),Collected(List(C,Size))];
end''')
for expr,expected in [('QuaternionGroup(8)',{1:1,2:1,4:6}),('AlternatingGroup(4)',{1:1,2:3,3:8}),('AlternatingGroup(5)',{1:1,2:15,3:20,5:24}),('SymmetricGroup(4)',{1:1,2:9,3:8,4:6}),('SymmetricGroup(3)',{1:1,2:3,3:2}),('AbelianGroup([2,2])',{1:1,2:3}),('CyclicGroup(7)',{1:1,7:6})]:
 E,C=map(dict,stats(g.eval(expr)).sage())
 print(expr,E,C)
 assert E==expected=={d:f(d)*v for d,v in C.items()}
for n in range(1,17):
 for G in g.AllSmallGroups(n):
  E,C=map(dict,stats(G).sage())
  assert E=={d:f(d)*v for d,v in C.items()}
  if n<4:assert E=={d:f(d) for d in divisors(n)}
  if n<3:assert all(n%v==0 for v in E.values())
assert int(g.eval('Number(Elements(SymmetricGroup(3)),x->x^2=())'))==4
assert int(g.eval('Length(Set(List([(1,2,3,4),(1,3,2,4),(1,2,4,3)],x->Group([x]))))'))==3
for n in range(1,31):assert int(g.Size(g.AutomorphismGroup(g.CyclicGroup(n))))==f(n)
for p in prime_range(20):
 L={frozenset(((i*a)%p,(i*b)%p) for i in range(p)) for a in range(p) for b in range(p) if a or b}
 assert len(L)==p+1 and all(len(H)==p for H in L)
 if p==3:print('lines',L)
print('PASS')
