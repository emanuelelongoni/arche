# DOT_SAGE=/tmp/arche-sage-permutations sage -python permutations-attack.py
from sage.all import libgap as g, version
print(version())
def check(s):
    import re
    s="\n".join(re.sub(r'Assert\(0,(.*?)\);',lambda m:'if not ('+m[1]+') then Error("assert line '+str(n)+'"); fi;',line) for n,line in enumerate(s.splitlines(),8))
    for row in g.eval('function() '+s+' return log; end()'): print(row)
check("""
local S,A,T,B,D,r,s,t,u,w,c,d,V,W,e,p,f,h,k,z,X,Y,i,j,N,P,L,H,F,Q,R,K,M,a,b,cs,ns,ss,all,sz,orders,sub,comm,log; log:=[];
S:=SymmetricGroup(4); A:=AlternatingGroup(4); T:=SymmetricGroup(3); B:=AlternatingGroup(3);
r:=(1,2,3,4); s:=(1,3); t:=(1,2); u:=(2,3); w:=(3,4); c:=(1,2,3); e:=();
D:=Group(r,s); d:=[(1,2)(3,4),(1,3)(2,4),(1,4)(2,3)]; V:=Group(d); W:=Group(t,w);
sz:=Size; all:=AllSubgroups; sub:=G->Collected(List(all(G),Size)); orders:=G->Collected(List(Elements(G),Order));
cs:=function(G) return SortedList(List(ConjugacyClasses(G),Size)); end;
ss:=function(G) local l; l:=cs(G); Remove(l,1); return Set(Combinations(l),x->1+Sum(x)); end;
ns:=G->Set(NormalSubgroups(G));
if GAPInfo.Version="" then Error("version"); fi; Add(log,[GAPInfo.Version]);
Assert(0,Group(t,r)=S and IsAbelian(V) and IsSubset(A,V) and Set(d)=Difference(Elements(V),[e]));
for i in [1..4] do Assert(0,Orbit(V,i)=[1..4] or Set(Orbit(V,i))=[1..4]); od;
for i in d do for j in d do Assert(0,(i=j and i*j=e) or (i<>j and Set([i,j,i*j])=Set(d))); od; od;
p:=[[[1,2],[3,4]],[[1,3],[2,4]],[[1,4],[2,3]]];
f:=ActionHomomorphism(S,p,OnSetsSets);
Assert(0,Kernel(f)=V and Image(f)=T and Size(Image(f,A))=3 and Order(Image(f,c))=3);
# x^g is lesson g x g^-1; y*x is lesson x y.
for i in S do Assert(0,Image(f,i)=Permutation(i,d,OnPoints)); od;
Assert(0,List(Concatenation([t,c,r],d),i->Image(f,i))=[u,c^-1,s,e,e,e]);
Assert(0,Centralizer(S,V)=V and Size(AutomorphismGroup(V))=6 and Size(AutomorphismGroup(A))=24 and Size(Centralizer(S,A))=1);
h:=GroupHomomorphismByImages(S,T,[t,r],[t,t]);
Assert(0,Kernel(h)=A and Image(h)=Group(t));
Assert(0,cs(S)=[1,3,6,6,8] and cs(A)=[1,3,4,4]);
Assert(0,ss(S)=[1,4,7,9,10,12,13,15,16,18,21,24] and ss(A)=[1,4,5,8,9,12]);
K:=Group(e); Assert(0,ns(S)=Set([K,V,A,S]) and ns(A)=Set([K,V,A]));
Assert(0,(1,2,4,3)*r=c^-1 and s*t=c^-1 and t*s=c);
Assert(0,List([d[1],t,c,r],x->NormalClosure(S,Group(x)))=[V,S,A,S] and NormalClosure(A,Group(d[1]))=V);
Assert(0,Set(A,x->x^2)=Set(Filtered(Elements(A),x->Order(x)<>2)) and orders(A)=[[1,1],[2,3],[3,8]]);
for i in Filtered(Elements(A),x->Order(x)=3) do
Assert(0,(i^-1)^2=i and Size(Orbit(V,i))=4 and not i^-1 in Orbit(V,i));
for j in Filtered(Elements(A),x->Order(x)=3 and not x in Group(i)) do Assert(0,Group(i,j)=A); od; od;
Assert(0,Size(Centre(A))=1 and ForAll(all(A),x->x=A or IsAbelian(x)));
L:=[e,t,s,u,c,c^-1]; X:=List(L,i->List(Concatenation([e],d),j->j*i));
Add(log,["cosets in printed column order ",X," actions ",List(L,i->Image(f,i))]);
Assert(0,X=[Concatenation([e],d),[t,w,(1,3,2,4),(1,4,2,3)],[s,r,(2,4),r^-1],[u,(1,3,4,2),(1,2,4,3),(1,4)],[c,(1,3,4),(2,4,3),(1,4,2)],[c^-1,(2,3,4),(1,2,4),(1,4,3)]]);
Assert(0,List(L,i->Image(f,i))=[e,u,s,t,c^-1,c]);
Assert(0,Set(Flat(X))=Elements(S) and ForAll(L,x->x in T) and Number(X,l->l[1] in A)=3);
Assert(0,Set(X[5])=Elements(ConjugacyClass(A,c)) and Set(X[6])=Elements(ConjugacyClass(A,c^-1)));
Assert(0,sub(S)=[[1,1],[2,9],[3,4],[4,7],[6,4],[8,3],[12,1],[24,1]] and sub(A)=[[1,1],[2,3],[3,4],[4,1],[12,1]]);
Assert(0,t^s=u and d[1]^s=d[3] and d[1]^c=d[3] and c^d[1]=(1,4,2) and t^(2,4)=(1,4));
Assert(0,ss(T)=[1,3,4,6] and ns(T)=Set([K,B,T]) and cs(D)=[1,1,2,2,2]);
Assert(0,ns(D)=Set([K,Group(r^2),Group(r),Group(r^2,s),Group(r^2,s*r),D]));
for i in [0..3] do Assert(0,s^(r^i)=s*r^(2*i) and s^(s*r^i)=s*r^(2*i)); od;
P:=List(p,x->Stabilizer(S,x,OnSetsSets));
Assert(0,P[1]=Group((1,3,2,4),t) and P[2]=D and ForAll(P,x->Core(S,x)=V and IdGroup(x)=IdGroup(D) and Intersection(x,A)=V and not IsNormal(S,x)));
Assert(0,Set(Filtered(all(S),x->Intersection(A,x)=V and x<>V))=Set(P));
Assert(0,Filtered(all(S),x->IsSubset(x,V))<>[] and Set(Filtered(all(S),x->IsSubset(x,V)))=Set(Concatenation(P,[V,A,S])));
Assert(0,List(P,x->Image(f,x))=[Group(u),Group(s),Group(t)]);
Assert(0,ForAll(Filtered(all(S),x->Size(x)=6),x->Size(Intersection(A,x))=3 and not d[1] in x));
Assert(0,List(d,x->t^x)=[t,w,w] and List(Concatenation(d,[s]),x->r^x)=[r^-1,r,r^-1,r^-1]);
for Q in [[S,[K,Group(t),Group(d[1]),Group(c),Group(r),V,W,T,P[1],A,S],[S,W,P[1],T,P[2],S,P[1],T,P[1],S,S]],[A,[K,Group(d[1]),B,V,A],[A,V,B,A,A]]] do
X:=Q[1]; Y:=Q[2]; Assert(0,List(Y,x->Normalizer(X,x))=Q[3]);
F:=List(Y,x->Orbit(X,x)); Add(log,["subgroup orbits ",List(F,Size)]);
Assert(0,Sum(F,Size)=Size(all(X)) and Set(Concatenation(F))=Set(all(X)));
for H in all(X) do Assert(0,IsNormal(X,H)=ForAll(ConjugacyClasses(X),z->ForAll(z,x->not x in H) or ForAll(z,x->x in H))); od;
od;
Assert(0,Size(AutomorphismGroup(T))=6 and Size(Centre(T))=1);
for Q in [[S,Group(t),2],[S,B,1],[A,B,3],[A,Group(t),1],[S,T,10]] do
X:=Q[1]; Y:=Q[2]; L:=GeneratorsOfGroup(X);
F:=Filtered(List(Tuples(Elements(Y),Length(L)),z->GroupHomomorphismByImages(X,Y,L,z)),x->x<>fail);
Add(log,["hom kernel sizes ",Collected(List(F,x->Size(Kernel(x))))]); Assert(0,Length(F)=Q[3]); od;
X:=SymmetricGroup(5); Y:=AlternatingGroup(5);
Assert(0,ns(X)=Set([K,Y,X]) and IsSimpleGroup(Y) and IsSimpleGroup(B) and not IsSimpleGroup(A));
Assert(0,cs(Y)=[1,12,12,15,20] and Intersection(ss(Y),DivisorsInt(60))=[1,60]);
Assert(0,Size(ConjugacyClass(Y,c))=20 and not c in K);
a:=(1,2,3,4,5); Assert(0,Size(ConjugacyClass(X,d[1]))=15 and Size(ConjugacyClass(X,a))=24 and Number(X,x->Order(x)=5)=24 and a*d[1]=(2,4,5));
Assert(0,cs(Group(r))=[1,1,1,1] and not r^2 in [e,r]);
for i in [1..12] do for X in AllSmallGroups(i) do
F:=Set(all(X),Size); Assert(0,(F=DivisorsInt(i))=(IdGroup(X)<>IdGroup(A)));
if i mod 4=2 then
L:=Elements(X); R:=Filtered(L,x->SignPerm(Permutation(x,L,OnRight))=1);
Assert(0,2*Size(R)=i and Size(Group(R))=Size(R)); fi;
if i in [6,12] then Add(log,[StructureDescription(X)," ",orders(X)," ",F]); fi;
if i=12 and orders(X)=[[1,1],[2,1],[3,2],[4,6],[6,2]] then
a:=First(X,x->Order(x)=6); b:=First(X,x->Order(x)=4);
Assert(0,b^2=a^3 and a^b=a^-1 and Group(a,b)=X and ForAll([0..5],j->(b*a^j)^2=a^3)); fi;
od; od;
Assert(0,Set(AllSmallGroups(12),orders)=Set([orders(A),[[1,1],[2,1],[3,2],[4,2],[6,2],[12,4]],[[1,1],[2,3],[3,2],[6,6]],[[1,1],[2,7],[3,2],[6,2]],[[1,1],[2,1],[3,2],[4,6],[6,2]]]));
Assert(0,Set(List([1..4],i->Stabilizer(A,i)))=Set(Filtered(all(A),H->Size(H)=3)));
Assert(0,Number(all(A),H->Size(H)=3 and Number(all(A),J->IsSubset(J,H))=2)=4);
Assert(0,NormalClosure(A,Group(d[1]))=V and IsSolvableGroup(S));
Assert(0,Size(SymmetricGroup(1))=1 and Size(Centre(SymmetricGroup(2)))=2);
Assert(0,ForAll([5..7],i->IsSimpleGroup(AlternatingGroup(i)) and Size(NormalSubgroups(SymmetricGroup(i)))=3));
X:=SL(2,3); a:= -One(X); Add(log,["SL ",orders(X)]);
Assert(0,orders(X)=[[1,1],[2,1],[3,8],[4,6],[6,8]] and not 12 in Set(all(X),Size));
Assert(0,ForAll(Filtered(Elements(X),x->Order(x)=4),x->x^2=a) and ForAll(Filtered(Elements(X),x->Order(x)=3),x->Order(a*x)=6));
""")
print('passed')
