# GAP checks for the solvable cluster: lessons/groups/solvable/*.md
# Run: timeout 900 gap -q solvable.g < /dev/null
# Each line printed starts with the unit id, or several full unit ids joined by " / "
# when one computation serves several units; indented lines continue the unit above. Compare by eye with the lesson text.
# Conventions (see README.md): lesson products compose right to left, LP(l) = Product(Reversed(l));
# lesson commutator [a,b] = a b a^-1 b^-1: LComm for permutations (lesson product), GComm otherwise;
# D_n has order 2n. Sweeps over AllSmallGroups use GAP's product, which is harmless:
# every group is isomorphic to its opposite group.
# solvable.g -- CAS check of lessons/groups/solvable/*.md with GAP 4.12.
# Run: timeout 900 gap -q solvable.g < /dev/null
# Each line prints a unit id (or a short tag) and the value GAP computed.
# Conventions (README.md and the lessons' own): the lessons compose permutations
# right to left, so the lesson product a b c of permutations is GAP's c*b*a (LP).
# The cluster's commutator is [a,b] = a b a^-1 b^-1 (lesson 01).  For permutations
# that is LComm(a,b) = LP([a,b,a^-1,b^-1]) = GAP Comm(b,a).  For groups that are not
# permutation groups (pc groups, matrices) the lesson product is GAP's product and
# the commutator is GComm(a,b) = a*b*a^-1*b^-1.  Sweeps over AllSmallGroups use
# GAP's own product; every group is isomorphic to its opposite, so a sweep over all
# groups of an order is unaffected.  D_n has order 2n.  GAP's DerivedSubgroup is
# the same subgroup under either commutator convention.
SizeScreen([4000, 100]);;
P := function(arg) local a; for a in arg do Print(a); od; Print("\n"); end;
LP := l -> Product(Reversed(l));
LComm := function(a, b) return LP([a, b, a^-1, b^-1]); end;
GComm := function(a, b) return a*b*a^-1*b^-1; end;
SD := G -> StructureDescription(G);
DS := G -> List(DerivedSeriesOfGroup(G), Size);
T0 := Runtime();; TM := function(tag) P("#time ", tag, " ", Runtime() - T0, " ms"); end;
P("\n===== 01-commutators.md");
M := 0;; xx := 0;; yy := 0;; c := 0;; rr := 0;; ss := 0;; # pre-bind globals used in lambdas

S3 := SymmetricGroup(3);;
x := (1,2);; y := (1,2,3);;
P("grp.solvable.pair-commutators-in-s3-and-d4: S3 [x,y]=", LComm(x,y), " [y,x]=", LComm(y,x),
  " xyx^-1=", LP([x,y,x^-1]), " counts over 36 pairs: ", Collected(List(Cartesian(S3,S3), p -> LComm(p[1],p[2]))));
r := (1,2,3,4);; s := (2,4);; D4 := Group(r,s);;
P("  D4: |D4|=", Size(D4), " srs^-1=", LP([s,r,s^-1]), " (r^-1=", r^-1, ") rsr^-1=", LP([r,s,r^-1]), " (r^2 s=", LP([r^2,s]), ")",
  " [r,s]=", LComm(r,s), " counts over 64 pairs: ", Collected(List(Cartesian(D4,D4), p -> LComm(p[1],p[2]))));
P("  D4 classes: ", List(ConjugacyClasses(D4), c -> AsSortedList(c)), " centre ", AsSortedList(Centre(D4)));
P("  set of commutators a subgroup/normal: S3 ", Set(List(Cartesian(S3,S3), p -> LComm(p[1],p[2]))) = AsSortedList(DerivedSubgroup(S3)),
  " D4 ", Set(List(Cartesian(D4,D4), p -> LComm(p[1],p[2]))) = AsSortedList(DerivedSubgroup(D4)), " |D4/D4'|=", Index(D4, DerivedSubgroup(D4)),
  " abelian ", IsAbelian(D4/DerivedSubgroup(D4)));
# commutator identities, all triples in S4 with lesson product
S4 := SymmetricGroup(4);;
ok := ForAll(S4, a -> ForAll(S4, b -> LComm(a,b)^-1 = LComm(b,a) and LP([a,b]) = LP([LComm(a,b),b,a])
   and ForAll(S4, c -> LComm(LP([a,b]),c) = LP([a,LComm(b,c),a^-1,LComm(a,c)]) and
      LComm(a,LP([b,c])) = LP([LComm(a,b),b,LComm(a,c),b^-1]) and
      LP([c,LComm(a,b),c^-1]) = LComm(LP([c,a,c^-1]),LP([c,b,c^-1])))));
P("grp.solvable.commutator-identities: identities 1-5 for all a,b,c,g in S4 (lesson product): ", ok);
Q8 := QuaternionGroup(8);;
P("grp.solvable.eg-commutators-in-q8: counts over 64 pairs: ", Collected(List(Cartesian(Q8,Q8), p -> Order(GComm(p[1],p[2])))),
  " (order 1 = identity, order 2 = -1) centre size ", Size(Centre(Q8)), " #commuting pairs ", Number(Cartesian(Q8,Q8), p -> p[1]*p[2]=p[2]*p[1]));
# Heisenberg group over Z/n as matrices
Heis := function(n) local R, one, zero; R := ZmodnZ(n); one := One(R); zero := Zero(R);
  return function(a,b,z) return [[one, a*one, z*one],[zero, one, b*one],[zero,zero,one]]; end; end;
for n in [3,5,4] do
  M := Heis(n);; one := One(ZmodnZ(n));;
  els := List(Cartesian([0..n-1],[0..n-1],[0..n-1]), t -> M(t[1],t[2],t[3]));;
  okprod := ForAll(Cartesian([0..n-1],[0..n-1],[0..n-1]), t -> ForAll(Cartesian([0..n-1],[0..n-1],[0..n-1]), u ->
     M(t[1],t[2],t[3])*M(u[1],u[2],u[3]) = M(t[1]+u[1], t[2]+u[2], t[3]+u[3]+t[1]*u[2]) and
     GComm(M(t[1],t[2],t[3]),M(u[1],u[2],u[3])) = M(0,0,t[1]*u[2]-u[1]*t[2])));
  okinv := ForAll(Cartesian([0..n-1],[0..n-1],[0..n-1]), t -> M(t[1],t[2],t[3])^-1 = M(-t[1],-t[2],-t[3]+t[1]*t[2]));
  U := Group(els);; xx := M(1,0,0);; yy := M(0,1,0);; c := GComm(xx,yy);;
  okpow := ForAll([-12..12], m -> ForAll([-12..12], k -> GComm(xx^m, yy^k) = c^(m*k)))
     and ForAll([-12..12], k -> (xx*yy)^k = xx^k*yy^k*GComm(yy,xx)^(k*(k-1)/2) and (xx*yy)^k = M(k,k,k*(k+1)/2))
     and ForAll(Cartesian([0..n-1],[0..n-1],[0..n-1]), t -> ForAll([-6..6], k -> M(t[1],t[2],t[3])^k = M(k*t[1],k*t[2],k*t[3]+t[1]*t[2]*k*(k-1)/2)));
  P("grp.solvable.eg-commutators-in-heisenberg: Z/", n, ": |U|=", Size(U), " product+commutator formula ", okprod, " inverse ", okinv,
    " |Z(U)|=", Size(Centre(U)), " centre = {(0,0,w)} ", AsSortedList(Centre(U)) = AsSortedList(List([0..n-1], w -> M(0,0,w))),
    " c=(0,0,1) ", c = M(0,0,1), " power rules ", okpow);
od;
# S4 examples
V4 := Group((1,2)(3,4),(1,3)(2,4));; A4 := AlternatingGroup(4);; D4b := Group((1,2,3,4),(1,3));;
LCommSub := function(H, K) return Group(Concatenation([()], List(Cartesian(H,K), p -> LComm(p[1],p[2])))); end;
P("grp.solvable.eg-commutator-subgroups-in-s4: |D4b|=", Size(D4b), " [A4,V4]=V4 ", LCommSub(A4,V4)=V4, " [S4,V4]=V4 ", LCommSub(S4,V4)=V4,
  " set {[g,v]}=V4 ", Set(List(Cartesian(S4,V4), p -> LComm(p[1],p[2]))) = AsSortedList(V4),
  " [(1,2,3),(1,2)(3,4)]=", LComm((1,2,3),(1,2)(3,4)), " [S4,A4]=A4 ", LCommSub(S4,A4)=A4, " [(1,2),(1,2,3)]=", LComm((1,2),(1,2,3)));
P("  [D4,V4]=", AsSortedList(LCommSub(D4b,V4)), " centre D4b ", AsSortedList(Centre(D4b)), " [(1,2,3,4),(1,2)(3,4)]=", LComm((1,2,3,4),(1,2)(3,4)),
  " [V4,V4]=", AsSortedList(LCommSub(V4,V4)), " [<(1,2)>,<(3,4)>]=", AsSortedList(LCommSub(Group((1,2)),Group((3,4)))),
  " [<(1,2)>,<(2,3)>]=", AsSortedList(LCommSub(Group((1,2)),Group((2,3)))), " commutator set ", Set(List(Cartesian(Group((1,2)),Group((2,3))), p -> LComm(p[1],p[2]))));
a := (1,2);; b := (1,2);; c := (1,2,3);;
P("grp.solvable.false-commutator-is-multiplicative: [ab,c]=", LComm(LP([a,b]),c), " [a,c][b,c]=", LP([LComm(a,c),LComm(b,c)]));
x := (1,2);; y := (1,2,3);;
P("grp.solvable.false-commutator-power-rule-without-centrality: c=", LComm(x,y), " c^2=", LComm(x,y)^2, " [x^2,y]=", LComm(x^2,y),
  " xcx^-1=", LP([x,LComm(x,y),x^-1]), " [x,y^n]=c^n n=-6..6: ", ForAll([-6..6], k -> LComm(x,y^k)=LComm(x,y)^k));
P("grp.solvable.false-power-of-product-without-centrality: xy=", LP([x,y]), " (xy)^2=", LP([x,y])^2, " x^2y^2[y,x]=", LP([x^2,y^2,LComm(y,x)]));
P("grp.solvable.false-commutator-subgroup-inside-intersection: [(1,2),(2,3)]=", LComm((1,2),(2,3)), " [H,K]=", AsSortedList(LCommSub(Group((1,2)),Group((2,3)))),
  " (1,2)(2,3)(1,2)=", LP([(1,2),(2,3),(1,2)]));
N := Group((1,2));;
P("grp.solvable.false-subgroup-without-commutators-central: commutators of S3 ", Set(List(Cartesian(S3,S3), p -> LComm(p[1],p[2]))),
  " N meets them in ", Intersection(AsSortedList(N), Set(List(Cartesian(S3,S3), p -> LComm(p[1],p[2])))), " Z(S3)=", AsSortedList(Centre(S3)));
P("x.grp.solvable.commutators.01: [s,t]=", LComm((1,2,3),(2,3,4)), " [t,s]=", LComm((2,3,4),(1,2,3)), " sts^-1=", LP([(1,2,3),(2,3,4),(1,2,3)^-1]));
P("x.grp.solvable.commutators.03(a): [r,s]=", LComm(r,s), " [s,r]=", LComm(s,r), " rs=sr? ", LP([r,s])=LP([s,r]));
cnt := 0;; for n in [1,3..63] do for G in AllSmallGroups(n) do
  if ForAny(G, a -> ForAny(G, b -> GComm(a,b) = GComm(b,a) and a*b <> b*a)) then cnt := cnt+1; fi; od; od;
P("  (b) sweep odd orders 1..63: groups with [a,b]=[b,a] but ab<>ba: ", cnt);
for n in [3..12] do
  rr := PermList(Concatenation([2..n],[1]));; ss := PermList(List([1..n], i -> ((2-i-1) mod n)+1));;
  Dn := Group(rr,ss);;
  ok := LP([ss,rr,ss^-1]) = rr^-1 and ForAll([0..n-1], i -> ForAll([0..n-1], j -> LComm(rr^i,rr^j)=() and LComm(rr^i,LP([ss,rr^j]))=rr^(2*i)
      and ForAll([0..n-1], k -> LComm(LP([ss,rr^j]),LP([ss,rr^k])) = rr^(2*(k-j)))));
  cs := Set(List(Cartesian(Dn,Dn), p -> LComm(p[1],p[2])));
  P("x.grp.solvable.commutators.05: n=", n, " formulas ", ok, " #commutators ", Length(cs), " = <r^2> ", cs = AsSortedList(Group(rr^2)));
od;
a := (1,2);; b := (1,2,3);; c := (1,2);;
P("x.grp.solvable.commutators.08: [b,c]=", LComm(b,c), " [a,c]=", LComm(a,c), " [b,c][a,c]=", LP([LComm(b,c),LComm(a,c)]), " ab=", LP([a,b]),
  " [ab,c]=", LComm(LP([a,b]),c), " steps 1-3 rule holds in S4 (see identities line)");
# Ex 9: affine maps z -> u z + v of F_7, u in {1,2,4}, as permutations of {0..6} -> points 1..7
Aff := function(p, u, v) return PermList(List([0..p-1], z -> ((u*z+v) mod p)+1)); end;
t := Aff(7,1,1);; mu := Aff(7,2,0);; G21 := Group(t, mu);;
P("x.grp.solvable.commutators.09: |G|=", Size(G21), " IdGroup ", IdGroup(G21), " mu t mu^-1 = t^2 ", LP([mu,t,mu^-1]) = t^2,
  " [mu,t]=t ", LComm(mu,t)=t, " [t,mu]=t^-1 ", LComm(t,mu)=t^-1, " conjugate? ", IsConjugate(G21, LComm(mu,t), LComm(t,mu)),
  " conjugates of t are translations by ", Set(List(G21, g -> (1^(t^g)) - 1)));
first := 0;; for n in [1..21] do for G in AllSmallGroups(n) do
  if first = 0 and ForAny(G, a -> ForAny(G, b -> not IsConjugate(G, GComm(a,b), GComm(b,a)))) then first := [n, IdGroup(G)]; fi; od; od;
P("  smallest order of a group with [a,b] not conjugate to [b,a] (sweep 1..21): ", first);
cnt := 0;; for n in [1..48] do for G in AllSmallGroups(n) do
  if not ForAll(G, a -> ForAll(G, b -> (a*b)^-1*GComm(a,b)*(a*b) = GComm(a^-1,b^-1))) then cnt := cnt+1; fi; od; od;
P("  'what is true' [a,b] conjugated by (ab)^-1 is [a^-1,b^-1], failures over orders 1..48: ", cnt);
r := (1,2,3,4);; s := (2,4);;
P("x.grp.solvable.commutators.11(b): (sr)^2=", LP([s,r])^2, " s^2r^2=", LP([s^2,r^2]), " D4 commutators central of square e: ",
  ForAll(Cartesian(D4,D4), p -> LComm(p[1],p[2]) in Centre(D4) and IsOne(LComm(p[1],p[2])^2)));
G27 := Group(List([[1,1],[4,0]], uv -> PermList(List([0..8], z -> ((uv[1]*z+uv[2]) mod 9)+1))));;
cube := GroupHomomorphismByFunction(G27, G27, g -> g^3);;
P("  (a) instance: |G|=", Size(G27), " max element order ", Maximum(List(G27, Order)), " commutators central ", IsSubgroup(Centre(G27), DerivedSubgroup(G27)),
  " exponent of G' ", Exponent(DerivedSubgroup(G27)), " cubing hom ", ForAll(G27, a -> ForAll(G27, b -> (a*b)^3 = a^3*b^3)),
  " |image of cubing| ", Size(Set(List(G27, g -> g^3))), " IdGroup ", IdGroup(G27));
M := Heis(4);;
P("x.grp.solvable.commutators.12(a): D4 orders r,s,[r,s]: ", [Order(r),Order(s),Order(LComm(r,s))],
  " Q8 orders i,j,[i,j]: ", [Order(Q8.1),Order(Q8.2),Order(GComm(Q8.1,Q8.2))], " Q8.1*Q8.2<>Q8.2*Q8.1 ", Q8.1*Q8.2<>Q8.2*Q8.1,
  " Heis Z/4 (1,0,0),(0,1,0): ", [Order(M(1,0,0)),Order(M(0,1,0)),Order(GComm(M(1,0,0),M(0,1,0)))],
  " (1,0,0),(0,2,0): ", [Order(M(1,0,0)),Order(M(0,2,0)),Order(GComm(M(1,0,0),M(0,2,0)))], " [x,y]=(0,0,2) ", GComm(M(1,0,0),M(0,2,0)) = M(0,0,2));
cnt := 0;; for n in [1..48] do for G in AllSmallGroups(n) do
  if ForAny(G, a -> ForAny(G, b -> GComm(a,b)*a = a*GComm(a,b) and GComm(a,b)*b = b*GComm(a,b) and Gcd(Order(a),Order(b)) mod Order(GComm(a,b)) <> 0)) then cnt := cnt+1; fi; od; od;
P("  (b) conjecture: ord[x,y] | gcd(ord x, ord y) when [x,y] commutes with x,y; failures over orders 1..48: ", cnt);
P("  (c) S3 x=(1,2),y=(1,2,3): ord[x,y]=", Order(LComm((1,2),(1,2,3))));
x := (1,2,3);; y := (1,2);; c := LComm(x,y);;
P("x.grp.solvable.commutators.13: x=(1,2,3),y=(1,2): yx^-1y^-1=", LP([y,x^-1,y^-1]), " c=", c, " cx=xc ", LP([c,x])=LP([x,c]), " cy=yc ", LP([c,y])=LP([y,c]),
  " [x,y^2]=", LComm(x,y^2), " c^2=", c^2);
x := (2,3,4);; y := (1,2)(3,4);; c := LComm(x,y);;
P("  A4 pair: xyx^-1=", LP([x,y,x^-1]), " c=", c, " cy=yc ", LP([c,y])=LP([y,c]), " cx=xc ", LP([c,x])=LP([x,c]), " xy=", LP([x,y]), " (xy)^2=", LP([x,y])^2,
  " x^2y^2c^k k=0,1: ", List([0,1], k -> LP([x^2,y^2,c^k])), " (xy)^3=", LP([x,y])^3, " x^3y^3c^k: ", List([0,1], k -> LP([x^3,y^3,c^k])),
  " (yx)^2=", LP([y,x])^2, " y^2x^2c^k: ", List([0,1], k -> LP([y^2,x^2,c^k])));
cnt := 0;; tot := 0;; for n in [1..64] do for G in AllSmallGroups(n) do
  if IsSubgroup(Centre(G), DerivedSubgroup(G)) then tot := tot+1;
    if ForAny(ConjugacyClasses(G), C -> Size(Centre(G)) mod Size(C) <> 0) then cnt := cnt+1; fi; fi; od; od;
P("x.grp.solvable.commutators.14(c): groups of order <=64 with G' <= Z(G): ", tot, ", with a class size not dividing |Z(G)|: ", cnt);
P("  checks: class sizes D4 ", Set(List(ConjugacyClasses(D4),Size)), " Q8 ", Set(List(ConjugacyClasses(Q8),Size)),
  " Heis F3 ", Set(List(ConjugacyClasses(Group(List(Cartesian([0..2],[0..2],[0..2]), t -> Heis(3)(t[1],t[2],t[3])))),Size)));
for n in [2..6] do M := Heis(n);; U := Group(M(1,0,0), M(0,1,0));;
  P("x.grp.solvable.commutators.15: n=", n, " |<x,y>| in Heis(Z/", n, ")=", Size(U), " n^3=", n^3,
    " [x,y] central ", GComm(M(1,0,0),M(0,1,0)) in Centre(U), " #elements of order 2 ", Number(U, g -> Order(g)=2), " ", SD(U)); od;
# Ex 16
Ex16 := function(G) return ForAny(G, x -> ForAny(G, y -> GComm(x,y)*x = x*GComm(x,y) and GComm(x,y)*y = y*GComm(x,y) and not GComm(x,y) in Centre(G))); end;
first := 0;; for n in [1..24] do for G in AllSmallGroups(n) do if first = 0 and Ex16(G) then first := [n, IdGroup(G), SD(G)]; fi; od; od;
x := (1,2,3,4);; y := (1,3);; c := LComm(x,y);;
P("x.grp.solvable.commutators.16: smallest order with a witness (sweep 1..24): ", first, "; S4 x=(1,2,3,4),y=(1,3): xyx^-1=", LP([x,y,x^-1]),
  " c=", c, " =x^2 ", c=x^2, " cy=yc ", LP([c,y])=LP([y,c]), " (1,2)c(1,2)=", LP([(1,2),c,(1,2)]), " #groups of order 24 with a witness ", Number(AllSmallGroups(24), Ex16));
# theorem sweeps (pairs up to conjugacy of the first element suffice: the statement is conjugation-invariant)
cnt := 0;; for n in [1..32] do for G in AllSmallGroups(n) do
  if ForAny(List(ConjugacyClasses(G), Representative), x -> ForAny(G, y -> GComm(x,y)*x = x*GComm(x,y) and GComm(x,y)*y = y*GComm(x,y) and not
       (ForAll([-3..3], m -> ForAll([-3..3], k -> GComm(x^m,y^k) = GComm(x,y)^(m*k))) and ForAll([-4..4], k -> (x*y)^k = x^k*y^k*GComm(y,x)^(k*(k-1)/2))))) then cnt := cnt+1; fi; od; od;
P("grp.solvable.central-commutator-powers / grp.solvable.power-of-product-with-central-commutator: failures over orders 1..32, exponents -3..3 / -4..4: ", cnt);
# --- added: unswept theorems and unlined exercises of lesson 01
cnt := [0,0];; for n in [1..24] do for G in AllSmallGroups(n) do
  if not ForAll(G, a -> ForAll(G, b -> a*b = GComm(a,b)*b*a and ((GComm(a,b) = One(G)) = (a*b = b*a)))) then cnt[1] := cnt[1]+1; fi;
  if IsAbelian(G) <> ForAll(G, a -> ForAll(G, b -> IsOne(GComm(a,b)))) then cnt[2] := cnt[2]+1; fi; od; od;
P("grp.solvable.commutator-trivial-iff-commute: groups of order 1..24, all pairs: ab = [a,b]ba and ([a,b]=e iff ab=ba) failures ", cnt[1], ", abelian iff all commutators e failures ", cnt[2]);
CSub := function(H, K) return Subgroup(Parent(H), Concatenation([One(H)], List(Cartesian(AsList(H), AsList(K)), p -> GComm(p[1], p[2])))); end;;
cnt := [0,0,0,0,0,0];; tot := 0;; for n in [1..16] do for G in AllSmallGroups(n) do subs := AllSubgroups(G); ZG := Centre(G);
  for H in subs do for K in subs do tot := tot+1; HK := CSub(H, K);
    if HK <> CSub(K, H) then cnt[1] := cnt[1]+1; fi;
    if (Size(HK) = 1) <> ForAll(H, h -> ForAll(K, k -> h*k = k*h)) then cnt[2] := cnt[2]+1; fi;
    if ForAll(H, h -> ForAll(GeneratorsOfGroup(K), k -> h*k*h^-1 in K)) <> IsSubgroup(K, HK) then cnt[3] := cnt[3]+1; fi;
    if not (ForAll(GeneratorsOfGroup(H), h -> ForAll(GeneratorsOfGroup(HK), c -> h*c*h^-1 in HK)) and ForAll(GeneratorsOfGroup(K), k -> ForAll(GeneratorsOfGroup(HK), c -> k*c*k^-1 in HK))) then cnt[4] := cnt[4]+1; fi;
    if IsNormal(G, H) and IsNormal(G, K) and not (IsNormal(G, HK) and IsSubgroup(Intersection(H, K), HK)) then cnt[5] := cnt[5]+1; fi; od;
    if IsSubgroup(ZG, H) <> (Size(CSub(H, G)) = 1) then cnt[6] := cnt[6]+1; fi; od; od; od;
P("grp.solvable.commutator-subgroup-criteria: all ordered pairs (H,K) of subgroups of groups of order 1..16 (", tot, " pairs): failures of (a)..(f) ", cnt);
cnt := 0;; for n in [1..32] do for G in AllSmallGroups(n) do cs := Set(List(Cartesian(AsList(G), AsList(G)), p -> GComm(p[1], p[2])));
  for N in NormalSubgroups(G) do if Intersection(cs, AsList(N)) = [One(G)] and not IsSubgroup(Centre(G), N) then cnt := cnt+1; fi; od; od; od;
P("grp.solvable.normal-subgroup-without-commutators-central: groups of order 1..32, normal N meeting the commutators only in e but not central: ", cnt);
TM("end-01");
P("\n===== 02-derived-subgroup.md");
S3 := SymmetricGroup(3);; Q8 := QuaternionGroup(8);;
NormAb := G -> Filtered(NormalSubgroups(G), N -> IsAbelian(G/N));
CommSet := G -> Set(List(Cartesian(List(ConjugacyClasses(G), Representative), AsList(G)), p -> GComm(p[1],p[2])))^G;
CommSetFull := function(G) local s; s := Set(List(Cartesian(List(ConjugacyClasses(G), Representative), AsList(G)), p -> GComm(p[1],p[2])));
  return Union(List(s, c -> AsList(ConjugacyClass(G, c)))); end;
P("grp.solvable.pair-abelian-quotients-of-s3-and-q8: S3 normal subgroup orders ", List(NormalSubgroups(S3), Size),
  " with abelian quotient ", List(NormAb(S3), Size), " (1,2)(1,3)=", LP([(1,2),(1,3)]), " (1,3)(1,2)=", LP([(1,3),(1,2)]),
  " (1,3)(1,2)(1,3)=", LP([(1,3),(1,2),(1,3)]), " [(1,2),(1,3)]=", LComm((1,2),(1,3)), " [(1,3),(1,2)]=", LComm((1,3),(1,2)),
  " commutator set = A3 ", Set(List(Cartesian(S3,S3), p -> LComm(p[1],p[2]))) = AsSortedList(AlternatingGroup(3)));
P("  Q8: #subgroups ", Length(AllSubgroups(Q8)), " all normal ", Length(NormalSubgroups(Q8)) = Length(AllSubgroups(Q8)),
  " orders with abelian quotient ", List(NormAb(Q8), Size), " Q8/Z ", SD(Q8/Centre(Q8)), " commutator set ", Set(List(Cartesian(Q8,Q8), p -> Order(GComm(p[1],p[2])))),
  " = Z(Q8) ", Set(List(Cartesian(Q8,Q8), p -> GComm(p[1],p[2]))) = AsSortedList(Centre(Q8)),
  "; smallest abelian kernel contained in all: S3 ", ForAll(NormAb(S3), N -> IsSubgroup(N, DerivedSubgroup(S3))), " Q8 ", ForAll(NormAb(Q8), N -> IsSubgroup(N, DerivedSubgroup(Q8))));
P("grp.solvable.eg-derived-subgroup-of-symmetric-groups: S_n' = A_n for n=1..7: ", List([1..7], n -> DerivedSubgroup(SymmetricGroup(n)) = AlternatingGroup(n)),
  " [(a,b),(a,c)]=(a,b,c) for all distinct a,b,c in 1..5: ", ForAll(Arrangements([1..5],3), t -> LComm((t[1],t[2]),(t[1],t[3])) = (t[1],t[2],t[3])));
V4 := Group((1,2)(3,4),(1,3)(2,4));; A4 := AlternatingGroup(4);; S4 := SymmetricGroup(4);;
P("  A3'=", Size(DerivedSubgroup(AlternatingGroup(3))), " A4'=V4 ", DerivedSubgroup(A4) = V4, " [(1,2,3),(1,2,4)]=", LComm((1,2,3),(1,2,4)),
  " conj by (1,2,3): ", LP([(1,2,3),(1,2)(3,4),(1,2,3)^-1]), " by (1,3,2): ", LP([(1,3,2),(1,2)(3,4),(1,3,2)^-1]), " A4^ab ", SD(A4/V4));
for n in [1..12] do
  Dn := DihedralGroup(IsPermGroup, 2*n);; # n=1,2 handled by GAP as order 2,4 groups
  if n >= 3 then rr := PermList(Concatenation([2..n],[1]));; ss := PermList(List([1..n], i -> ((2-i-1) mod n)+1));; Dn := Group(rr,ss);;
    P("grp.solvable.eg-derived-subgroup-of-dihedral-groups: n=", n, " |D_n'|=", Size(DerivedSubgroup(Dn)), " =<r^2> ", DerivedSubgroup(Dn) = Group(rr^2),
      " index ", Index(Dn, DerivedSubgroup(Dn)), " ab ", SD(Dn/DerivedSubgroup(Dn)), " [r,s]=r^2 ", LComm(rr,ss) = rr^2);
  else P("grp.solvable.eg-derived-subgroup-of-dihedral-groups: n=", n, " |D_n|=", Size(Dn), " abelian ", IsAbelian(Dn)); fi;
od;
P("grp.solvable.eg-derived-subgroup-of-q8: Q8'=Z ", DerivedSubgroup(Q8) = Centre(Q8), " |Q8'|=", Size(DerivedSubgroup(Q8)), " ab ", SD(Q8/DerivedSubgroup(Q8)));
NH := function(G, m) return Length(AllHomomorphisms(G, CyclicGroup(m))); end;
ok := true;;
for m in [1..12] do
  for n in [2..5] do if NH(SymmetricGroup(n), m) <> Gcd(2,m) then ok := false; P("  FAIL S", n, " m=", m); fi; od;
  for n in [3..8] do if NH(DihedralGroup(2*n), m) <> Gcd(2,m)^(1 + (1 - n mod 2)) then ok := false; P("  FAIL D", n, " m=", m); fi; od;
  if NH(Q8, m) <> Gcd(2,m)^2 then ok := false; fi; if NH(A4, m) <> Gcd(3,m) then ok := false; fi;
  for k in [1..12] do if NH(CyclicGroup(k), m) <> Gcd(k,m) then ok := false; fi; od;
  if NH(ElementaryAbelianGroup(4), m) <> Gcd(2,m)^2 then ok := false; fi;
od;
P("grp.solvable.eg-counting-homomorphisms-to-abelian-groups: formulas for m=1..12 (S_n n<=5, D_n n<=8, Q8, A4, C_k k<=12, V4): ", ok,
  " D4->C2 ", NH(DihedralGroup(8),2), " Q8->C2 ", NH(Q8,2), " D5->C2 ", NH(DihedralGroup(10),2), " S5->C2 ", NH(SymmetricGroup(5),2),
  " A4 onto C2: ", Number(AllHomomorphisms(A4, CyclicGroup(2)), f -> Size(Image(f)) = 2));
# false-derived-subgroup-is-set-of-commutators: the model on V x W
for p in [2,3] do
  F := GF(p);; Vs := List(Tuples([0..p-1],4), t -> t*One(F));;
  Wedge := function(u,v) return TransposedMat([u])*[v] - TransposedMat([v])*[u]; end;
  wedges := Set(List(Cartesian(Vs,Vs), uv -> Wedge(uv[1],uv[2])));;
  Om := Wedge(Vs[1]*0 + [1,0,0,0]*One(F), [0,1,0,0]*One(F)) + Wedge([0,0,1,0]*One(F), [0,0,0,1]*One(F));;
  P("grp.solvable.false-derived-subgroup-is-set-of-commutators: p=", p, " #distinct u^v (commutators in G') = ", Length(wedges), " of p^6=", p^6,
    " Omega a wedge? ", Om in wedges, " rank Omega ", RankMat(Om), " max rank of a wedge ", Maximum(List(wedges, RankMat)));
od;
# model group check for p=2: associativity on all triples of a sample, commutator formula
p := 2;; F := GF(p);; Vs := List(Tuples([0,1],4), t -> t*One(F));;
Beta := function(u,v) return List([1..4], i -> List([1..4], j -> 
   (function() if i < j then return u[i]*v[j]; elif i > j then return -u[j]*v[i]; else return Zero(F); fi; end)())); end;
Wedge := function(u,v) return TransposedMat([u])*[v] - TransposedMat([v])*[u]; end;
Mul := function(x,y) return [x[1]+y[1], x[2]+y[2]+Beta(x[1],y[1])]; end;
Inv := x -> [-x[1], -x[2] + Beta(x[1],x[1])];
Z0 := NullMat(4,4,F);;
els := List([1..60], i -> [Random(Vs), Random(List(Tuples([0,1],6), t -> (function() local A; A := NullMat(4,4,F);
   A[1][2]:=t[1]*One(F);A[1][3]:=t[2]*One(F);A[1][4]:=t[3]*One(F);A[2][3]:=t[4]*One(F);A[2][4]:=t[5]*One(F);A[3][4]:=t[6]*One(F); return A - TransposedMat(A); end)()))]);;
P("  model p=2 on 60 random elements: associative ", ForAll(els, x -> ForAll(els{[1..15]}, y -> ForAll(els{[1..15]}, z -> Mul(Mul(x,y),z) = Mul(x,Mul(y,z))))),
  " inverse ", ForAll(els, x -> Mul(x, Inv(x)) = [0*x[1], Z0]), " [x,y]=(0,u^v) ", ForAll(els, x -> ForAll(els, y -> Mul(Mul(Mul(x,y),Inv(x)),Inv(y)) = [0*x[1], Wedge(x[1],y[1])])));
P("grp.solvable.false-derived-subgroup-of-subgroup-is-intersection: A3'=", Size(DerivedSubgroup(AlternatingGroup(3))), " |A3 cap S3'|=", Size(Intersection(AlternatingGroup(3), DerivedSubgroup(S3))),
  " A4'=V4 ", DerivedSubgroup(A4) = V4, " A4 cap S4' = A4 ", Intersection(A4, DerivedSubgroup(S4)) = A4);
HasAbSub := G -> ForAny(ConjugacyClassesSubgroups(G), C -> IdGroup(Representative(C)) = IdGroup(G/DerivedSubgroup(G)));
first := [];; for n in [1..16] do for G in AllSmallGroups(n) do if not HasAbSub(G) then Add(first, [n, SD(G)]); fi; od; od;
D4 := Group((1,2,3,4),(2,4));;
P("grp.solvable.false-abelianisation-is-a-subgroup: Q8 #elements of order 2 ", Number(Q8, g -> Order(g)=2), " Q8^ab ", SD(Q8/DerivedSubgroup(Q8)),
  "; groups of order <=16 with no subgroup isomorphic to G^ab: ", first,
  "; D4 subgroups of order 4 containing r^2: ", ForAll(Filtered(AllSubgroups(D4), H -> Size(H)=4), H -> (1,3)(2,4) in H),
  " {e,s,r^2,r^2s} is a V4 subgroup: ", SD(Group((2,4),(1,3)(2,4))));
P("grp.solvable.false-every-homomorphism-factors-through-abelianisation: (1,2,3) in S3' ", (1,2,3) in DerivedSubgroup(S3));
P("x.grp.solvable.derived-subgroup.01: ", List(AllSmallGroups(8), G -> [SD(G), Size(DerivedSubgroup(G)), Size(Centre(G)), SD(G/DerivedSubgroup(G)),
   DerivedSubgroup(G) = Centre(G), IsSubgroup(Centre(G), DerivedSubgroup(G)), Number(G, g -> Order(g)=2)]));
cnt := [0,0];; for n in [1..64] do for G in AllSmallGroups(n) do
  if Size(DerivedSubgroup(G)) = 2 then cnt[1] := cnt[1]+1; if not IsSubgroup(Centre(G), DerivedSubgroup(G)) then cnt[2] := cnt[2]+1; fi; fi; od; od;
P("x.grp.solvable.derived-subgroup.03: (b) S3/A3: A3 abelian ", IsAbelian(AlternatingGroup(3)), " S3 abelian ", IsAbelian(S3),
  "; (c) groups of order <=64 with |G'|=2: ", cnt[1], ", G' not central: ", cnt[2]);
cnt := 0;; for n in [1..48] do for G in AllSmallGroups(n) do
  if not ForAll(NormalSubgroups(G), N -> IsNormal(G, DerivedSubgroup(N))) then cnt := cnt+1; fi; od; od;
P("  (d) N normal => N' normal in G, failures over orders 1..48: ", cnt);
P("x.grp.solvable.derived-subgroup.04: (a) S4->C6 ", NH(S4,6), " (b) D6->C4 ", NH(DihedralGroup(12),4), " (c) A4->C6 ", NH(A4,6),
  " (d) Q8xC3->C6 ", NH(DirectProduct(Q8, CyclicGroup(3)), 6));
a := (1,2,3);; b := (1,2)(4,5,6,7);; G := Group(a,b);;
P("x.grp.solvable.derived-subgroup.05: |G|=", Size(G), " G'=", SD(DerivedSubgroup(G)), " = <a> ", DerivedSubgroup(G) = Group(a), " G^ab ", SD(G/DerivedSubgroup(G)),
  " bab^-1=a^-1 ", LP([b,a,b^-1]) = a^-1, " b^2=", b^2, " b^3=", LP([b,b,b]), " [b,a]=a ", LComm(b,a) = a, " IdGroup ", IdGroup(G), " ", SD(G),
  "; groups of order <=12 with G'=C3 and G^ab=C4: ", List(Filtered(Concatenation(List([1..12], AllSmallGroups)), H -> IdGroup(DerivedSubgroup(H)) = [3,1] and IdGroup(H/DerivedSubgroup(H)) = [4,1]), IdGroup),
  "; order-12 groups: ", List(AllSmallGroups(12), H -> [SD(H), SD(DerivedSubgroup(H)), SD(H/DerivedSubgroup(H))]));
a := (1,2);; b := (1,3);;
P("x.grp.solvable.derived-subgroup.06: [a,b][c,d]=", LP([LComm(a,b),LComm(a,b)]), " [ac,bd]=", LComm(LP([a,a]),LP([b,b])));
P("x.grp.solvable.derived-subgroup.10: A_n perfect n=5..8: ", List([5..8], n -> DerivedSubgroup(AlternatingGroup(n)) = AlternatingGroup(n)),
  " [(a,b,d),(a,c,f)]=(a,b,c) for all 5-tuples of distinct points in 1..6: ", ForAll(Arrangements([1..6],5), t -> LComm((t[1],t[2],t[4]),(t[1],t[3],t[5])) = (t[1],t[2],t[3])),
  " A3'=", Size(DerivedSubgroup(AlternatingGroup(3))), " A4'=V4 ", DerivedSubgroup(A4)=V4, " 3-cycles in A4' ", (1,2,3) in DerivedSubgroup(A4));
P("x.grp.solvable.derived-subgroup.11: (b) S3: H=A3, H'=", Size(DerivedSubgroup(AlternatingGroup(3))), " G'=", Size(DerivedSubgroup(S3)),
  "; (c) homs A5->S4: ", Length(AllHomomorphisms(AlternatingGroup(5), S4)), " SL(2,5)->S4: ", Length(AllHomomorphisms(SL(2,5), S4)),
  " derived series S4: ", DS(S4));
cnt := 0;; for n in [1..32] do for G in AllSmallGroups(n) do
  for H in List(ConjugacyClassesSubgroups(G), Representative) do if not IsSubgroup(H, Intersection(H, DerivedSubgroup(G))) or
     (Size(Intersection(H, DerivedSubgroup(G))) = 1 and not IsAbelian(H)) then cnt := cnt+1; fi; od; od; od;
P("  (a) H cap G' = 1 => H abelian, failures over orders 1..32 (subgroup classes): ", cnt);
G := GL(2,3);; t := [[1,1],[0,1]]*One(GF(3));; u := [[1,0],[1,1]]*One(GF(3));; d := [[2,0],[0,1]]*One(GF(3));;
P("x.grp.solvable.derived-subgroup.12: |GL(2,3)|=", Size(G), " G'=SL(2,3) ", DerivedSubgroup(G) = SL(2,3), " |G'|=", Size(DerivedSubgroup(G)),
  " G^ab ", SD(G/DerivedSubgroup(G)), " dtd^-1=t^-1 ", d*t*d^-1 = t^-1, " [d,t]=t ", GComm(d,t) = t, " [d,u]=u ", GComm(d,u) = u,
  " <t,u>=SL ", Group(t,u) = SL(2,3), "; GL(2,2): ", SD(GL(2,2)), " |GL(2,2)'|=", Size(DerivedSubgroup(GL(2,2))), " SL(2,2)=GL(2,2) ", SL(2,2) = GL(2,2));
# Ex 13 / 15 sweeps: groups with G' <= Z(G)
c13 := [0,0];; c15 := [0,0];;
for n in [1..64] do for G in AllSmallGroups(n) do
  if IsSubgroup(Centre(G), DerivedSubgroup(G)) then
    d := Length(MinimalGeneratingSet(G));
    if d <= 3 then
      cs := CommSetFull(G);
      if d <= 2 then c13[1] := c13[1]+1;
        gens := MinimalGeneratingSet(G); if Length(gens) < 2 then gens := Concatenation(gens, [One(G), One(G)]); fi;
        if Size(DerivedSubgroup(G)) <> Length(cs) or DerivedSubgroup(G) <> Group(GComm(gens[1],gens[2]), One(G)) then c13[2] := c13[2]+1; fi;
      else c15[1] := c15[1]+1; if Size(DerivedSubgroup(G)) <> Length(cs) then c15[2] := c15[2]+1; fi; fi;
    fi; fi; od; od;
P("x.grp.solvable.derived-subgroup.13: 2-generated groups of order <=64 with G'<=Z(G): ", c13[1], ", failures (G'=<[x,y]> for a minimal generating pair, every element of G' a commutator): ", c13[2]);
P("x.grp.solvable.derived-subgroup.15: 3-generated (not 2-generated) groups of order <=64 with G'<=Z(G): ", c15[1], ", with an element of G' not a commutator: ", c15[2]);
# Ex 14
IsDedekind := G -> ForAll(G, x -> ForAll(GeneratorsOfGroup(G), g -> x^g in Group(x)));  # every cyclic subgroup normal
P("x.grp.solvable.derived-subgroup.14: (c) Dedekind groups of order <=8: ", List(Filtered(Concatenation(List([1..8], AllSmallGroups)), IsDedekind), SD));
cnt := [0,0];; for n in [1..64] do for G in AllSmallGroups(n) do if not IsAbelian(G) and IsDedekind(G) then cnt[1] := cnt[1]+1;
  if not ForAny(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = 8 and IdGroup(Representative(C)) = [8,4]) then cnt[2] := cnt[2]+1; fi; fi; od; od;
a := (1,2,3);; b := (1,2)(4,5,6,7);;
P("  conjecture sweep orders 1..64: non-abelian Dedekind groups ", cnt[1], ", without a Q8 subgroup ", cnt[2],
  "; candidates D5,D6,A4,Dic3,D7 Dedekind? ", List([DihedralGroup(10), DihedralGroup(12), A4, SmallGroup(12,1), DihedralGroup(14)], IsDedekind),
  " aba^-1=", LP([a,b,a^-1]), " A4: (1,2,3)(1,2)(3,4)(1,2,3)^-1=", LP([(1,2,3),(1,2)(3,4),(1,2,3)^-1]),
  "; Q8xC4 Dedekind ", IsDedekind(DirectProduct(Q8, CyclicGroup(4))), " Q8xC2 ", IsDedekind(DirectProduct(Q8, CyclicGroup(2))), " Q8xC3 ", IsDedekind(DirectProduct(Q8, CyclicGroup(3))));
cnt := 0;; for n in [1..64] do for G in AllSmallGroups(n) do
  if IsAbelian(G/Centre(G)) and Exponent(G/Centre(G)) mod Exponent(DerivedSubgroup(G)) <> 0 then cnt := cnt+1; fi; od; od;
P("x.grp.solvable.derived-subgroup.09: (b) G/Z abelian => exp(G') | exp(G/Z), failures over orders 1..64: ", cnt);
cnt := 0;; for n in [1..48] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  if Size(Intersection(N, DerivedSubgroup(G))) = 1 then hom := NaturalHomomorphismByNormalSubgroup(G, N);
    if not IsSubgroup(Centre(G), N) or PreImage(hom, Centre(Image(hom))) <> Centre(G) then cnt := cnt+1; fi; fi; od; od; od;
P("x.grp.solvable.derived-subgroup.08: N normal, N cap G' = 1 => N <= Z(G) and Z(G/N)=Z(G)/N, failures over orders 1..48: ", cnt,
  "; D4: Z(D4/Z(D4)) order ", Size(Centre(D4/Centre(D4))));
# --- added: lesson 02
S4 := SymmetricGroup(4);;
P("x.grp.solvable.derived-subgroup.02: [g,h]h = ghg^-1 for all g,h in S4 (lesson product): ", ForAll(S4, g -> ForAll(S4, h -> LP([LComm(g,h), h]) = LP([g, h, g^-1]))));
P("x.grp.solvable.derived-subgroup.07: line F: [b,a] = [a,b]^-1 for all a,b in S4 ", ForAll(S4, a -> ForAll(S4, b -> LComm(b,a) = LComm(a,b)^-1)),
  "; pairs with [b,a] <> [a,b]: ", Number(Cartesian(AsList(S4), AsList(S4)), p -> LComm(p[2],p[1]) <> LComm(p[1],p[2])), " of 576; e.g. [(1,2),(1,2,3)]=", LComm((1,2),(1,2,3)), " [(1,2,3),(1,2)]=", LComm((1,2,3),(1,2)));
cnt := [0,0,0,0];; for n in [1..32] do for G in AllSmallGroups(n) do D := DerivedSubgroup(G);
  if not IsNormal(G, D) then cnt[1] := cnt[1]+1; fi;
  for N in NormalSubgroups(G) do if IsAbelian(G/N) <> IsSubgroup(N, D) then cnt[2] := cnt[2]+1; fi;
    hom := NaturalHomomorphismByNormalSubgroup(G, N); if Image(hom, D) <> DerivedSubgroup(Image(hom)) then cnt[4] := cnt[4]+1; fi; od;
  for C in ConjugacyClassesSubgroups(G) do H := Representative(C); if IsSubgroup(H, D) and not (IsNormal(G, H) and IsAbelian(G/H)) then cnt[3] := cnt[3]+1; fi;
    if not IsSubgroup(D, DerivedSubgroup(H)) then cnt[4] := cnt[4]+1; fi; od; od; od;
P("grp.solvable.abelian-quotient-criterion / grp.solvable.derived-subgroup-functorial: groups of order 1..32: G' not normal ", cnt[1], ", (G/N abelian iff G' <= N) failures ", cnt[2],
  ", H >= G' not normal or G/H not abelian ", cnt[3], ", (G/N)' <> image of G' or H' not in G' ", cnt[4]);
cnt := 0;; for n in [1..8] do for m in [1..8] do for G in AllSmallGroups(n) do for H in AllSmallGroups(m) do
  GH := DirectProduct(G, H); if Size(DerivedSubgroup(GH)) <> Size(DerivedSubgroup(G))*Size(DerivedSubgroup(H)) or
    Image(Embedding(GH,1), DerivedSubgroup(G)) <> Intersection(DerivedSubgroup(GH), Image(Embedding(GH,1))) then cnt := cnt+1; fi; od; od; od; od;
P("  part 4: (G x H)' = G' x H' for all G, H of order <= 8, failures ", cnt);
TM("end-02");
P("\n===== 03-derived-series.md");
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; V4 := Group((1,2)(3,4),(1,3)(2,4));;
DL := function(G) local s; s := DerivedSeriesOfGroup(G); if Size(s[Length(s)]) <> 1 then return "none"; fi; return Length(s)-1; end;
P("grp.solvable.pair-derived-series-of-s4-and-triangular-matrices: S4 derived series orders ", DS(S4), " terms A4,V4 ", DerivedSeriesOfGroup(S4){[2,3]} = [A4, V4],
  " factors ", List([1..3], i -> SD(DerivedSeriesOfGroup(S4)[i]/DerivedSeriesOfGroup(S4)[i+1])), " S4/V4 ", SD(S4/V4), " abelian ", IsAbelian(S4/V4));
Bor := function(F, n) return Group(Filtered(Elements(GL(n, F)), m -> ForAll([1..n], i -> ForAll([1..i-1], j -> IsZero(m[i][j]))))); end;
Bor2 := function(q) local F; F := GF(q); return Group(Concatenation(List(Filtered(Elements(F), x -> not IsZero(x)), a -> [[a,0],[0,1]]*One(F)),
   [[[1,1],[0,1]]*One(F), [[1,0],[0,PrimitiveRoot(F)]]*One(F)])); end;
B := Bor2(5);; F := GF(5);; U := Group([[1,1],[0,1]]*One(F));; h := [[2,0],[0,1]]*One(F);;
P("  B over F5: |B|=", Size(B), " B'=U ", DerivedSubgroup(B) = U, " |U|=", Size(U), " derived series orders ", DS(B),
  " [diag(2,1),u_x]=u_x for all x ", ForAll([0..4], x -> GComm(h, [[1,x],[0,1]]*One(F)) = [[1,x],[0,1]]*One(F)), " |B/U|=", Index(B,U), " ", SD(B/U));
t := (1,2,3);;
P("grp.solvable.eg-derived-series-of-s4: series ", DS(S4), " derived length ", DL(S4), " 3-cycles all commutators ", ForAll(Arrangements([1..4],3), x -> LComm((x[1],x[2]),(x[1],x[3])) = (x[1],x[2],x[3])),
  " [(1,2,3),(1,2,4)]=", LComm((1,2,3),(1,2,4)), " t(1,2)(3,4)t^-1=", LP([t,(1,2)(3,4),t^-1]), " t(1,4)(2,3)t^-1=", LP([t,(1,4)(2,3),t^-1]));
P("grp.solvable.eg-derived-series-of-dihedral-groups: derived lengths of D_n n=1..12: ", List([1..12], n -> DL(DihedralGroup(2*n))));
for q in [3,4,5,7,8,9] do F := GF(q);; B := Bor2(q);; U := Group(List(Elements(F), x -> [[1,x],[0,1]]*One(F)));;
  P("grp.solvable.eg-triangular-matrices-2x2: q=", q, " |B|=", Size(B), " B'=U ", DerivedSubgroup(B) = U, " U abelian ", IsAbelian(U), " DL(B)=", DL(B),
    " every u in U a commutator ", ForAll(U, u -> ForAny(B, x -> ForAny(B, y -> GComm(x,y) = u)))); od;
B := Bor2(2);; P("  q=2: |B|=", Size(B), " DL ", DL(B), " B'=", Size(DerivedSubgroup(B)));
G := GL(2,3);; F := GF(3);; o := One(F);;
tr0 := Filtered(Elements(SL(2,3)), m -> IsZero(TraceMat(m)));;
i := [[0,1],[-1,0]]*o;; j := [[1,1],[1,-1]]*o;; I2 := IdentityMat(2,F);;
Q := Group(i, j);; h := [[-1,0],[0,1]]*o;; u := [[1,1],[0,1]]*o;;
P("grp.solvable.eg-derived-series-of-gl2-f3: series orders ", DS(G), " DL ", DL(G), " terms: SL ", DerivedSeriesOfGroup(G)[2] = SL(2,3), " Q ", DerivedSeriesOfGroup(G)[3] = Q,
  " {±I} ", AsSortedList(DerivedSeriesOfGroup(G)[4]) = Set([-I2, I2]), " #trace0 in SL ", Length(tr0), " Q = tr0 u {±I} ", AsSortedList(Q) = Set(Concatenation(tr0, [I2, -I2])),
  " i^2=j^2=(ij)^2=-I ", [i^2, j^2, (i*j)^2] = [-I2,-I2,-I2], " ji=-ij ", j*i = -i*j, " Q ", SD(Q), " normal in G ", IsNormal(G, Q),
  " #order 2,4 in Q ", [Number(Q, x -> Order(x)=2), Number(Q, x -> Order(x)=4)], " [h,u]=u ", GComm(h,u) = u, " trace [u,i] ", TraceMat(GComm(u,i)),
  " order-4 elements of SL form the class of i ", Set(Filtered(Elements(SL(2,3)), x -> Order(x)=4)) = AsSortedList(ConjugacyClass(SL(2,3), i)), " [i,j]=-I ", GComm(i,j) = -I2);
P("grp.solvable.false-every-normal-series-has-abelian-factors: V4 normal in S4 ", IsNormal(S4,V4), " S4/V4 ", SD(S4/V4), " (1,2,3) in V4 ", (1,2,3) in V4);
P("grp.solvable.false-derived-series-below-every-series: |S3'|=", Size(DerivedSubgroup(SymmetricGroup(3))), " S4' in V4 ", IsSubgroup(V4, DerivedSubgroup(S4)));
P("x.grp.solvable.derived-series.01: DL of C6,S3,D4,Q8,A4,S4: ", List([CyclicGroup(6), SymmetricGroup(3), DihedralGroup(8), QuaternionGroup(8), A4, S4], DL));
P("x.grp.solvable.derived-series.02: (b) S3 DL ", DL(SymmetricGroup(3)), " (c) A5 derived series orders ", DS(AlternatingGroup(5)));
res := [];; for p in [2,3,5,7] do Add(res, [p, List(AllSmallGroups(p^3), DL)]); od;
UT3 := p -> Group([[1,1,0],[0,1,0],[0,0,1]]*Z(p)^0, [[1,0,0],[0,1,1],[0,0,1]]*Z(p)^0);
G27 := Group(List([[1,1],[4,0]], uv -> PermList(List([0..8], z -> ((uv[1]*z+uv[2]) mod 9)+1))));;
P("x.grp.solvable.derived-series.03: derived lengths of all groups of order p^3: ", res, " UT3(p) p=2,3,5: ", List([2,3,5], p -> [Size(UT3(p)), DL(UT3(p))]),
  " UT3(2)=D4 ", IdGroup(UT3(2)) = IdGroup(DihedralGroup(8)), " Z/9 affine group: order ", Size(G27), " DL ", DL(G27), " max order ", Maximum(List(G27, Order)));
Aff := function(p, u, v) return PermList(List([0..p-1], z -> ((u*z+v) mod p)+1)); end;
g := Aff(7,2,0);; t := Aff(7,1,1);; G21 := Group(g, t);; T := Group(t);;
P("x.grp.solvable.derived-series.04: |G|=", Size(G21), " series ", DS(G21), " G'=T ", DerivedSubgroup(G21) = T, " g^-1=f_{4,0} ", g^-1 = Aff(7,4,0), " [g,t]=t ", LComm(g,t) = t, " DL ", DL(G21));
r := (1,2,3,4);; s := (2,4);; D4 := Group(r,s);;
P("x.grp.solvable.derived-series.05: (b) D4 > <r> > 1 abelian series: <r> normal ", IsNormal(D4, Group(r)), " D4/<r> abelian ", IsAbelian(D4/Group(r)), " D4'=<r^2> ", DerivedSubgroup(D4) = Group(r^2), " DL ", DL(D4));
K := Group(r^2, s);;
P("x.grp.solvable.derived-series.06: K=", AsSortedList(K), " |K|=", Size(K), " <s> normal in K ", IsNormal(K, Group(s)), " <s> normal in D4 ", IsNormal(D4, Group(s)), " rsr^-1=", LP([r,s,r^-1]), " (r^2 s=", LP([r^2,s]), ")");
first := 0;; for n in [1..16] do for G in AllSmallGroups(n) do if first = 0 and IsSolvable(G) and ForAny(List(ConjugacyClassesSubgroups(G), Representative), H -> IsSubnormal(G,H) and not IsNormal(G,H)) then first := [n, SD(G)]; fi; od; od;
P("  smallest solvable group with a subnormal non-normal subgroup (sweep 1..16): ", first, " S3: (1,2,3)(1,2)(1,2,3)^-1=", LP([(1,2,3),(1,2),(1,2,3)^-1]));
cnt := 0;; for n in [1..48] do for G in AllSmallGroups(n) do if IsAbelian(G) then continue; fi; N := DerivedSubgroup(G);
  if ForAny(NormalSubgroups(G), M -> IsAbelian(M) and IsSubgroup(M, N)) and DL(G) > 2 then cnt := cnt+1; fi; od; od;
P("x.grp.solvable.derived-series.07: groups of order <=48 with an abelian normal N, G/N abelian, not metabelian: ", cnt);
P("x.grp.solvable.derived-series.08: (G) D4/<r> ", Index(D4, Group(r)), " D4/D4' ", Index(D4, DerivedSubgroup(D4)), " |<r>| ", Size(Group(r)), " |D4'/D4''| ", Size(DerivedSubgroup(D4)));
res := List([[S4, DihedralGroup(8)], [SymmetricGroup(3), CyclicGroup(5)], [GL(2,3), A4], [S4, SL(2,3)]], p -> [DL(DirectProduct(p[1],p[2])), Maximum(DL(p[1]), DL(p[2]))]);;
P("x.grp.solvable.derived-series.10: DL(GxH) vs max for S4xD4, S3xC5, GL(2,3)xA4, S4xSL(2,3): ", res, " A5xC2 solvable ", IsSolvable(DirectProduct(AlternatingGroup(5), CyclicGroup(2))));
cnt := 0;; for n in [1..64] do for G in AllSmallGroups(n) do N := DerivedSubgroup(G);
  if IsCyclic(N) and not ForAll(AllSubgroups(N), K -> IsNormal(G, K)) then cnt := cnt+1; fi; od; od;
P("x.grp.solvable.derived-series.11: G' cyclic => subgroups of G' normal, failures over orders 1..64: ", cnt, " A4: <(1,2)(3,4)> normal ", IsNormal(A4, Group((1,2)(3,4))));
ok := true;; for q in [3,4,5,7] do F := GF(q);; for tt in Filtered(Elements(F), x -> not IsZero(x) and not IsOne(x)) do hh := [[tt,0],[0,1]]*One(F);;
  for x in Elements(F) do if hh*[[1,x],[0,1]]*One(F)*hh^-1 <> [[1,tt*x],[0,1]]*One(F) or GComm(hh,[[1,x],[0,1]]*One(F)) <> [[1,(tt-1)*x],[0,1]]*One(F) then ok := false; fi; od; od; od;
P("x.grp.solvable.derived-series.14: h u_x h^-1 = u_{tx} and [h,u_x]=u_{(t-1)x} for all t<>0,1, x in GF(q), q=3,4,5,7: ", ok);
UTn := function(n, F) return Group(List(Filtered(Cartesian([1..n],[1..n]), p -> p[1] < p[2]), p -> IdentityMat(n,F) + (function() local m; m := NullMat(n,n,F); m[p[1]][p[2]] := One(F); return m; end)())); end;
BTn := function(n, F) return Group(Concatenation(GeneratorsOfGroup(UTn(n,F)), List([1..n], i -> (function() local m; m := IdentityMat(n,F); m[i][i] := PrimitiveRoot(F); return m; end)()))); end;
P("x.grp.solvable.derived-series.15: (a) DL B_n over GF(3), n=2..5: ", List([2..5], n -> DL(BTn(n, GF(3)))), " over GF(4) n=2..4: ", List([2..4], n -> DL(BTn(n, GF(4)))),
  " U_n over GF(3) n=2..6: ", List([2..6], n -> DL(UTn(n, GF(3)))), " ceil(log2 n): ", List([2..6], n -> LogInt(2*n-1, 2)),
  "; (d) U_n over GF(2) n=2..8: ", List([2..8], n -> DL(UTn(n, GF(2)))), " ceil(log2 n) ", List([2..8], n -> LogInt(2*n-1,2)),
  "; nilpotency class of U_n(GF(3)) n=2..5: ", List([2..5], n -> NilpotencyClassOfGroup(UTn(n, GF(3)))));
cnt := 0;; for n in Concatenation([1..63], [120]) do for G in AllSmallGroups(n) do
  cs := CompositionSeries(G);;
  if IsSolvable(G) <> ForAll([1..Length(cs)-1], k -> IsPrimeInt(Index(cs[k], cs[k+1]))) then cnt := cnt+1; fi; od; od;
P("grp.solvable.solvable-equivalent-definitions: (a) <=> (c) (one composition series from GAP), disagreements over orders 1..63 and 120: ", cnt);
# --- added: lesson 03
cnt := [0,0,0,0];; for n in [1..24] do for G in AllSmallGroups(n) do ds := DerivedSeriesOfGroup(G);
  for N in NormalSubgroups(G) do hom := NaturalHomomorphismByNormalSubgroup(G, N); dq := DerivedSeriesOfGroup(Image(hom));
    if not ForAll([1..Length(ds)], i -> Image(hom, ds[i]) = dq[Minimum(i, Length(dq))]) then cnt[1] := cnt[1]+1; fi; od;
  for C in ConjugacyClassesSubgroups(G) do H := Representative(C); dh := DerivedSeriesOfGroup(H);
    if not ForAll([1..Length(dh)], i -> IsSubgroup(ds[Minimum(i, Length(ds))], dh[i])) then cnt[2] := cnt[2]+1; fi; od;
  if IsSolvable(G) then for ser in [ChiefSeries(G), CompositionSeries(G), LowerCentralSeriesOfGroup(G)] do
    if ForAll([1..Length(ser)-1], i -> IsAbelian(ser[i]/ser[i+1])) and not ForAll([1..Length(ser)], i -> i > Length(ds) or IsSubgroup(ser[i], ds[i])) then cnt[3] := cnt[3]+1; fi; od; fi; od; od;
P("grp.solvable.derived-series-functorial / grp.solvable.derived-series-descends-fastest: groups of order 1..24: f(G^(i)) <> f(G)^(i) for quotient maps ", cnt[1],
  ", H^(i) not in G^(i) (subgroup classes) ", cnt[2], ", a chief, composition or abelian-factor lower central series with G^(i) not in G_i (solvable G) ", cnt[3]);
res := [];; for n in Concatenation([2..120], [168]) do for G in AllSmallGroups(n, IsSimpleGroup, true) do Add(res, [n, IsSolvable(G), IsPrimeInt(n), IsPerfect(G) or IsAbelian(G)]); od; od;
P("grp.solvable.solvable-simple-is-prime-order: simple groups of order 2..120 and 168 [n, solvable, n prime, perfect or abelian] with solvable <> n prime: ",
  Filtered(res, r -> r[2] <> r[3]), "; non-abelian ones ", Filtered(res, r -> not r[3]), "; all perfect or abelian ", ForAll(res, r -> r[4]));
TM("end-03");
P("\n===== 04-closure-properties.md");
DL := function(G) local s; s := DerivedSeriesOfGroup(G); if Size(s[Length(s)]) <> 1 then return "none"; fi; return Length(s)-1; end;
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; V4 := Group((1,2)(3,4),(1,3)(2,4));; S3 := SymmetricGroup(3);;
D4b := Group((1,2,3,4),(1,3));; hom := NaturalHomomorphismByNormalSubgroup(S4, V4);;
P("grp.solvable.pair-series-inside-s4-and-f20: D4=", AsSortedList(D4b), " cap A4 = V4 ", Intersection(D4b, A4) = V4,
  " cut series orders ", List([S4, A4, V4, Group(())], H -> Size(Intersection(D4b, H))), " images in S4/V4 orders ", List([S4, A4, V4, Group(())], H -> Size(Image(hom, H))));
Aff := function(p, u, v) return PermList(List([0..p-1], z -> ((u*z+v) mod p)+1)); end;
F20 := Group(Aff(5,2,0), Aff(5,1,1));; T := Group(Aff(5,1,1));; M := Group(Aff(5,4,0), Aff(5,1,1));;
P("  F20: |G|=", Size(F20), " T normal ", IsNormal(F20,T), " G/T ", SD(F20/T), " |M|=", Size(M), " M = {x->±x+b} ", AsSortedList(M) = Set(Concatenation(List([0..4], b -> [Aff(5,1,b), Aff(5,4,b)]))),
  " chain orders ", [Size(F20), Size(M), Size(T), 1], " powers of 2 mod 5: ", List([1..4], k -> 2^k mod 5), " composition f_{a,b}(f_{c,d}) = f_{ac,ad+b} ",
  ForAll(Cartesian([1..4],[0..4],[1..4],[0..4]), q -> LP([Aff(5,q[1],q[2]), Aff(5,q[3],q[4])]) = Aff(5, q[1]*q[3] mod 5, (q[1]*q[4]+q[2]) mod 5)));
splits := [[[1,2],[3,4]], [[1,3],[2,4]], [[1,4],[2,3]]];;
OnSplit := function(sp, g) return Set(List(sp, pr -> Set(OnSets(pr, g)))); end;
sps := List(splits, sp -> Set(List(sp, Set)));;
phi := ActionHomomorphism(S4, sps, OnSplit);;
P("grp.solvable.eg-s4-from-v4-and-s3: image of S4 on splittings ", SD(Image(phi)), " kernel = V4 ", Kernel(phi) = V4, " (1,2) on splittings ", Image(phi, (1,2)),
  " (2,3,4) ", Image(phi, (2,3,4)), " dl(S3)=", DL(S3), " dl(S4)=", DL(S4), " [(1,2),(1,3)]=", LComm((1,2),(1,3)), " [(1,2,3),(1,2)(3,4)]=", LComm((1,2,3),(1,2)(3,4)));
P("grp.solvable.eg-affine-group-f20: [m_a,t_b]=t_{(a-1)b} for all a,b: ", ForAll(Cartesian([1..4],[0..4]), q -> LComm(Aff(5,q[1],0), Aff(5,1,q[2])) = Aff(5,1,((q[1]-1)*q[2]) mod 5)),
  " G'=T ", DerivedSubgroup(F20) = T, " dl ", DL(F20), " ", SD(F20));
G := SL(2,3);; o := One(GF(3));; i := [[0,-1],[1,0]]*o;; j := [[1,1],[1,-1]]*o;; c := [[1,1],[0,1]]*o;; I2 := IdentityMat(2, GF(3));;
Pq := Group(i, j);;
P("grp.solvable.eg-sl2-f3-from-q8-and-c3: |SL|=", Size(G), " element orders ", Collected(List(G, Order)), " #Sylow2 ", Size(ConjugacyClassSubgroups(G, SylowSubgroup(G,2))) , " P=<i,j> is the Sylow 2 ", Pq = SylowSubgroup(G,2),
  " i^2=j^2=-I ", i^2 = -I2 and j^2 = -I2, " ji=-ij ", j*i = -i*j, " ", SD(Pq), " ord c ", Order(c), " ord [c,i] ", Order(GComm(c,i)), " G'=P ", DerivedSubgroup(G) = Pq,
  " series ", DS(G), " dl ", DL(G));
P("grp.solvable.false-extension-of-abelian-is-abelian: (1,2)(1,3)=", LP([(1,2),(1,3)]), " (1,3)(1,2)=", LP([(1,3),(1,2)]), " non-abelian groups of order <6: ",
  Number(Concatenation(List([1..5], AllSmallGroups)), G -> not IsAbelian(G)));
wit := [];; for n in [1..4] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  if DL(G) <> DL(N) + DL(G/N) then Add(wit, [n, SD(G), Size(N)]); fi; od; od; od;
P("grp.solvable.false-derived-length-is-additive: witnesses (G, |N|) of order <=4: ", wit, " C4: dl ", DL(CyclicGroup(4)));
A5 := AlternatingGroup(5);; H := Group((1,2,3));; K := Group((1,2,3,4,5));;
P("grp.solvable.false-join-of-solvable-subgroups-is-solvable: <H,K>=A5 ", Group((1,2,3),(1,2,3,4,5)) = A5, " |HK| as a set ", Size(Set(List(Cartesian(H,K), p -> p[1]*p[2]))),
  " subgroups of order 15 in A5: ", Number(ConjugacyClassesSubgroups(A5), C -> Size(Representative(C)) = 15));
# P_n iterated wreath products
Pn := function(n) local G, m, t, gens; G := Group((1,2)); m := 2;
  for k in [2..n] do gens := GeneratorsOfGroup(G); t := Product(List([1..m], i -> (i, i+m)));
    G := Group(Concatenation(gens, List(gens, g -> g^MappingPermListList([1..2*m], Concatenation([m+1..2*m],[1..m]))), [t])); m := 2*m; od; return G; end;
Qn := function(p, n) local G, m, t, gens, sh; G := Group(CycleFromList([1..p])); m := p;
  for k in [2..n] do gens := GeneratorsOfGroup(G); t := PermList(List([1..p*m], i -> ((i - 1 + m) mod (p*m)) + 1));
    G := Group(Concatenation(gens, [t])); m := p*m; od; return G; end;
res := List([1..5], n -> [n, Size(Pn(n)), Log(Size(Pn(n)),2), DL(Pn(n)), 2^n - 1, Sum([1..n], k -> Int(2^n/2^k))]);;
P("grp.solvable.false-infinite-product-of-solvable-is-solvable / x.grp.solvable.closure-properties.13: [n, |P_n|, log2, dl, 2^n-1, nu_2((2^n)!)]: ", res,
  " P2=D4 ", IdGroup(Pn(2)) = IdGroup(DihedralGroup(8)), " P_n Sylow in S_{2^n} n=1..4 ", List([1..4], n -> Size(Pn(n)) = Size(SylowSubgroup(SymmetricGroup(2^n), 2))),
  "; (d) p=3: Q_n order, dl, p-part of (p^n)!: ", List([1..3], n -> [Size(Qn(3,n)), DL(Qn(3,n)), 3^((3^n-1)/2)]));
r := (1,2,3,4);; s := (2,4);; D4 := Group(r,s);;
P("x.grp.solvable.closure-properties.01: dl D4 ", DL(D4), " dl <r> ", DL(Group(r)), " D4/<r^2> ", SD(D4/Group(r^2)), " dl ", DL(D4/Group(r^2)));
P("x.grp.solvable.closure-properties.02: (c) S4/V4 dl ", DL(S4/V4), " (d) dl A4 ", DL(A4), " dl S4 ", DL(S4));
cnt := [0,0];; for n in [6,12..48] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  if Index(G,N) = 6 and IsCyclic(N) and not IsAbelian(G/N) then cnt[1] := cnt[1]+1; if DL(G) <> 2 then cnt[2] := cnt[2]+1; fi; fi; od; od; od;
GL23 := GL(2,3);; Q8n := DerivedSeriesOfGroup(GL23)[3];;
P("x.grp.solvable.closure-properties.04: pairs (G,N) with N cyclic normal, G/N=S3, |G|<=48: ", cnt[1], ", with dl(G)<>2: ", cnt[2],
  "; S4: Aut(V4) ", SD(AutomorphismGroup(V4)), " C_S4(V4)=V4 ", Centralizer(S4, V4) = V4, "; GL(2,3)/Q8 ", SD(GL23/Q8n), " dl GL(2,3) ", DL(GL23), " Q8 normal ", IsNormal(GL23, Q8n),
  "; S3xC2 dl ", DL(DirectProduct(S3, CyclicGroup(2))));
Resid := G -> DerivedSeriesOfGroup(G)[Length(DerivedSeriesOfGroup(G))];
S5 := SymmetricGroup(5);; G := DirectProduct(S4, A5);; e1 := Embedding(G,1);; e2 := Embedding(G,2);;
P("x.grp.solvable.closure-properties.05: R(S5) ", Size(SolvableRadical(S5)), " S5^(inf)=A5 ", Resid(S5) = A5, " R(S4xA5)=S4x1 ", SolvableRadical(G) = Image(e1),
  " (S4xA5)^(inf)=1xA5 ", Resid(G) = Image(e2), " derived series orders S4xA5 ", DS(G));
P("x.grp.solvable.closure-properties.08: step (1) K=<(1,2,3,4,5)> normal in L=<H,K>: ", IsNormal(Group((1,2,3),(1,2,3,4,5)), K),
  " L = A5 ", Group((1,2,3),(1,2,3,4,5)) = A5, " HK a subgroup (|HK| = |<H,K>|) ", Size(Set(List(Cartesian(H,K), p -> p[1]*p[2]))) = Size(Group((1,2,3),(1,2,3,4,5))),
  " L solvable ", IsSolvable(Group((1,2,3),(1,2,3,4,5))));
# nonsolvable groups of order <= 240
NS := [];; for n in [60,120,168,180,240] do Append(NS, AllSmallGroups(n, IsSolvableGroup, false)); od;
MinSolvIndex := G -> Minimum(List(Filtered(List(ConjugacyClassesSubgroups(G), Representative), IsSolvable), H -> Index(G,H)));
P("x.grp.solvable.closure-properties.10: nonsolvable groups of order 60,120,168,180,240: ", Length(NS), "; smallest index of a solvable subgroup in each: ", Collected(List(NS, MinSolvIndex)),
  "; (b) A4 index in A5 ", Index(A5, Stabilizer(A5, 5)), " A4 solvable ", IsSolvable(Stabilizer(A5,5)));
cnt := 0;; for G in NS do RG := SolvableRadical(G); for N in NormalSubgroups(G) do if SolvableRadical(N) <> Intersection(RG, N) then cnt := cnt+1; fi; od;
  if Size(SolvableRadical(G/RG)) <> 1 then cnt := cnt + 1000; fi; od;
P("x.grp.solvable.closure-properties.11 / grp.solvable.solvable-radical: R(N)=R(G) cap N and R(G/R(G))=1 failures over the nonsolvable groups above: ", cnt,
  "; <(1,2)(3,4)> normal in V4 ", IsNormal(V4, Group((1,2)(3,4))), " in S4 ", IsNormal(S4, Group((1,2)(3,4))));
HasAbNormal := Q -> ForAny(NormalSubgroups(Q), N -> Size(N) > 1 and IsAbelian(N));
cnt := 0;; for G in NS do if ForAll(Filtered(NormalSubgroups(G), N -> N <> G), N -> HasAbNormal(G/N)) then cnt := cnt+1; fi; od;
C2A5 := DirectProduct(CyclicGroup(IsPermGroup,2), A5);;
P("x.grp.solvable.closure-properties.12: nonsolvable groups above in which every proper quotient has an abelian normal subgroup: ", cnt,
  "; C2xA5 has one ", HasAbNormal(C2A5), " solvable ", IsSolvable(C2A5), " A5 has one ", HasAbNormal(A5));
cnt := [0,0];; for m in [1,3..119] do for G in AllSmallGroups(2*m) do cnt[1] := cnt[1]+1; if not IsSolvable(G) then cnt[2] := cnt[2]+1; fi; od; od;
SignLeft := function(G, t) local L; L := List(AsList(G), x -> Position(AsList(G), t*x)); return [SignPerm(PermList(L)), Length(Filtered(Cycles(PermList(L), [1..Size(G)]), c -> Length(c) = 2))]; end;
P("x.grp.solvable.closure-properties.14: groups of order 2m, m odd, 2m<=238: ", cnt[1], ", not solvable: ", cnt[2], "; reflection by left multiplication [sign, #2-cycles]: D5 ",
  SignLeft(DihedralGroup(IsPermGroup,10), (2,5)(3,4)), " D15 ", SignLeft(DihedralGroup(IsPermGroup,30), First(DihedralGroup(IsPermGroup,30), g -> Order(g)=2)));
cnt := 0;; for G in NS do if not ForAny(List(ConjugacyClassesSubgroups(G), Representative), H -> Size(H) > 1 and IsPerfect(H)) then cnt := cnt+1; fi; od;
cnt2 := 0;; for n in [1..48] do for G in AllSmallGroups(n) do if ForAny(List(ConjugacyClassesSubgroups(G), Representative), H -> Size(H) > 1 and IsPerfect(H)) then cnt2 := cnt2+1; fi; od; od;
P("x.grp.solvable.closure-properties.15: nonsolvable groups above without a non-trivial perfect subgroup: ", cnt, "; groups of order <=48 (all solvable) with one: ", cnt2);
cnt := 0;; for n in [1..32] do for G in AllSmallGroups(n) do dG := DL(G);
  for H in List(ConjugacyClassesSubgroups(G), Representative) do if DL(H) > dG then cnt := cnt+1; fi; od;
  for N in NormalSubgroups(G) do if DL(G/N) > dG or dG > DL(N) + DL(G/N) or dG < Maximum(DL(N), DL(G/N)) then cnt := cnt+1; fi; od; od; od;
P("grp.solvable.closure-properties: dl bounds for subgroups, quotients, extensions, failures over orders 1..32: ", cnt);
# --- added: lesson 04
cnt := [0,0,0];; for n in [1..8] do for m in [1..8] do for G in AllSmallGroups(n) do for H in AllSmallGroups(m) do
  if DL(DirectProduct(G, H)) <> Maximum(DL(G), DL(H)) then cnt[1] := cnt[1]+1; fi; od; od; od; od;
for n in [1..20] do for G in AllSmallGroups(n) do ns := NormalSubgroups(G); for C in ConjugacyClassesSubgroups(G) do H := Representative(C);
  for K in ns do HK := ClosureGroup(H, K); if Size(HK) * Size(Intersection(H, K)) <> Size(H) * Size(K) or DL(HK) > DL(H) + DL(K) then cnt[2] := cnt[2]+1; fi; od; od; od; od;
CompPrime := function(G) local cs; cs := CompositionSeries(G); return ForAll([1..Length(cs)-1], i -> IsPrimeInt(Index(cs[i], cs[i+1]))); end;;
NSG := [];; for n in [60, 120] do Append(NSG, AllSmallGroups(n, IsSolvableGroup, false)); od;
for G in Concatenation(Concatenation(List([1..24], n -> AllSmallGroups(n))), NSG) do R := DerivedSeriesOfGroup(G); R := R[Length(R)];
  if not (IsPerfect(R) and ForAll(NormalSubgroups(G), N -> IsSolvable(G/N) = IsSubgroup(N, R)) and (IsSolvable(G) = (Size(R) = 1))
     and ForAll(ConjugacyClassesSubgroups(G), C -> not IsPerfect(Representative(C)) or IsSubgroup(R, Representative(C)))
     and IsSolvable(G) = CompPrime(G)) then cnt[3] := cnt[3]+1; fi; od;
P("grp.solvable.products-of-solvable-groups / grp.solvable.solvable-residual / grp.solvable.nonsolvable-section-criterion: dl(G x H) <> max for |G|,|H| <= 8: ", cnt[1],
  "; HK not a subgroup of the right order or dl(HK) > dl(H)+dl(K) (H subgroup class, K normal, |G| <= 20): ", cnt[2],
  "; groups of order <= 24 and non-solvable groups of order 60, 120 where G^(inf) is not perfect, not the least normal N with G/N solvable, misses a perfect subgroup, or (solvable iff composition factors of prime order) fails: ", cnt[3]);
TM("end-04");
P("\n===== 05-orders-and-symmetric-groups.md");
DL := function(G) local s; s := DerivedSeriesOfGroup(G); if Size(s[Length(s)]) <> 1 then return "none"; fi; return Length(s)-1; end;
NSyl := function(G, p) return Size(ConjugacyClassSubgroups(G, SylowSubgroup(G, p))); end;
Aff := function(p, u, v) return PermList(List([0..p-1], z -> ((u*z+v) mod p)+1)); end;
F20 := Group(Aff(5,2,0), Aff(5,1,1));; AG42 := Group(Aff(7,3,0), Aff(7,1,1));;
P("grp.solvable.pair-groups-of-order-20-and-42: n_5 over all groups of order 20: ", List(AllSmallGroups(20), G -> NSyl(G,5)), " all solvable ", ForAll(AllSmallGroups(20), IsSolvable),
  "; F20: elements of order 5 = nonidentity translations ", Set(Filtered(F20, g -> Order(g) = 5)) = Set(List([1..4], b -> Aff(5,1,b))), " orders of the maps with a<>1 ", Set(List(Filtered(F20, g -> not g in Group(Aff(5,1,1))), Order)),
  " G/T ", SD(F20/Group(Aff(5,1,1))));
P("  order 42: n_7 ", List(AllSmallGroups(42), G -> NSyl(G,7)), " all solvable ", ForAll(AllSmallGroups(42), IsSolvable), " series orders G>M>P>1 exist (n_3 of G/P = 1) ",
  ForAll(AllSmallGroups(42), G -> NSyl(G/SylowSubgroup(G,7), 3) = 1), "; affine F7: |G|=", Size(AG42), " order-7 elements = translations ", Set(Filtered(AG42, g -> Order(g) = 7)) = Set(List([1..6], b -> Aff(7,1,b))),
  " G/T ", SD(AG42/Group(Aff(7,1,1))), " powers of 3 mod 7 ", List([1..6], k -> 3^k mod 7), "; A5: n_5 ", NSyl(AlternatingGroup(5), 5));
res := [];; for n in [1..59] do if ForAny(AllSmallGroups(n), G -> not IsSolvable(G)) then Add(res, n); fi; od;
P("grp.solvable.order-below-60-solvable: orders in 1..59 with a non-solvable group: ", res);
P("grp.solvable.smallest-nonsolvable-group: non-solvable groups of order 60: ", List(AllSmallGroups(60, IsSolvableGroup, false), SD),
  "; orders n<200 with a non-solvable group (library filter): ", Filtered([1..199], n -> Length(AllSmallGroups(n, IsSolvableGroup, false)) > 0));
cnt := 0;; for n in [1..200] do f := Collected(Factors(n)); if Length(f) <= 2 or (Length(f) = 3 and ForAll(f, x -> x[2] = 1)) then
  if ForAny(AllSmallGroups(n, IsSolvableGroup, false), G -> true) then cnt := cnt+1; fi; fi; od;
P("grp.solvable.p-groups-solvable / grp.solvable.orders-pq-p2q-pqr-solvable / grp.solvable.burnside-paqb: orders n<=200 with at most two prime divisors or square-free with three, having a non-solvable group: ", cnt);
ok := ForAll(Arrangements([1..7],5), t -> LComm((t[1],t[2],t[4]),(t[1],t[3],t[5])) = (t[1],t[2],t[3]));;
P("grp.solvable.an-perfect: (a b c) = [(a b d),(a c e)] for all 5-tuples of distinct points in 1..7: ", ok, " A_n perfect n=5..9 ", List([5..9], n -> IsPerfect(AlternatingGroup(n))),
  " S_n'=A_n n=5..9 ", List([5..9], n -> DerivedSubgroup(SymmetricGroup(n)) = AlternatingGroup(n)));
P("grp.solvable.sn-not-solvable: dl S_n n=1..8: ", List([1..8], n -> DL(SymmetricGroup(n))), " A_n n=1..8 solvable: ", List([1..8], n -> IsSolvable(AlternatingGroup(n))),
  "; SL(2,2)', SL(2,3)' orders: ", Size(DerivedSubgroup(SL(2,2))), " ", Size(DerivedSubgroup(SL(2,3))), " SL(2,q) perfect q=4,5,7,8,9: ", List([4,5,7,8,9], q -> IsPerfect(SL(2,q))));
S5 := SymmetricGroup(5);; A5 := AlternatingGroup(5);;
P("grp.solvable.eg-derived-series-of-s5: orders ", List(DerivedSeriesOfGroup(S5), Size), " [(1,2,4),(1,3,5)]=", LComm((1,2,4),(1,3,5)), " #3-cycles in one class ", Size(ConjugacyClass(S5, (1,2,3))));
shapes := List([1..59], function(n) local f; f := Collected(Factors(n)); if n = 1 then return "1"; fi;
  if Length(f) = 1 then return "p^n"; elif Length(f) = 2 and f[1][2] = 1 and f[2][2] = 1 then return "pq";
  elif Length(f) = 2 and Set([f[1][2], f[2][2]]) = [1,2] then return "p^2q"; elif Length(f) = 3 and ForAll(f, x -> x[2] = 1) then return "pqr"; else return "other"; fi; end);;
P("grp.solvable.eg-orders-below-60-by-shape: ", List(["p^n","pq","p^2q","pqr","other"], s -> [s, Number(shapes, x -> x = s), Filtered([1..59], n -> shapes[n] = s)]),
  " orders <60 with 3 distinct primes ", Filtered([1..59], n -> Length(Set(Factors(n))) = 3), " first n>=1 not p^aq^b nor pqr: ", First([2..100], n -> shapes{[1..59]} <> [] and
   (function(f) return not (Length(f) <= 2 or (Length(f) = 3 and ForAll(f, x -> x[2] = 1))); end)(Collected(Factors(n)))));
P("grp.solvable.false-three-primes-always-solvable: A5 class sizes ", SortedList(List(ConjugacyClasses(A5), Size)), " dl A5 ", DL(A5));
V4 := Group((1,2)(3,4),(1,3)(2,4));; A4 := AlternatingGroup(4);; c3 := Filtered(A4, g -> Order(g) = 3);;
P("grp.solvable.false-three-cycle-argument-with-four-points: #3-cycles in A4 ", Length(c3), " commutators of pairs of 3-cycles ", Collected(List(Cartesian(c3,c3), p -> LComm(p[1],p[2]) in V4)),
  " set = V4 ", Set(List(Cartesian(c3,c3), p -> LComm(p[1],p[2]))) = AsSortedList(V4), " [(1,2,4),(1,3,4)]=", LComm((1,2,4),(1,3,4)));
P("grp.solvable.false-solvable-proper-subgroups-imply-solvable: #subgroups of A5 ", Length(AllSubgroups(A5)), " orders ", Set(List(AllSubgroups(A5), Size)),
  " proper all solvable ", ForAll(Filtered(AllSubgroups(A5), H -> Size(H) < 60), IsSolvable));
G := GL(3,2);;
P("grp.solvable.false-nonsolvable-contains-a5: |GL(3,2)|=", Size(G), " class sizes ", SortedList(List(ConjugacyClasses(G), Size)), " simple ", IsSimple(G),
  " normal closures all G ", ForAll(List(ConjugacyClasses(G), Representative), g -> IsOne(g) or NormalClosure(G, Group(g)) = G), " perfect ", IsPerfect(G), " 168 mod 5 = ", 168 mod 5);
divs := DivisorsInt(60);;
P("grp.solvable.false-reduction-without-divisor-closure: divisors of 60 mod 13: ", List(divs, d -> d mod 13), " n_13 over all groups of order 780: ", Set(List(AllSmallGroups(780), G -> NSyl(G,13))),
  " #groups of order 780: ", NumberSmallGroups(780), " non-solvable ones: ", List(AllSmallGroups(780, IsSolvableGroup, false), SD), " simple ones: ", Number(AllSmallGroups(780), IsSimple));
P("grp.solvable.false-every-simple-group-has-even-order: C3 simple ", IsSimple(CyclicGroup(3)), "; odd orders <= 2000 (library) with a non-solvable group: none checked here (see Ex 11 sweep)");
P("x.grp.solvable.orders-and-symmetric-groups.01: ", List([1..6], n -> [n, List(DerivedSeriesOfGroup(SymmetricGroup(n)), Size), DL(SymmetricGroup(n))]));
P("x.grp.solvable.orders-and-symmetric-groups.03: non-solvable groups of order 100, 120, 180, 1000: ", List([100,120,180,1000], n -> Length(AllSmallGroups(n, IsSolvableGroup, false))),
  " n_5 values order 100, 1000: ", Set(List(AllSmallGroups(100), G -> NSyl(G,5))), " ", Set(List(AllSmallGroups(1000), G -> NSyl(G,5))), " A5xC3 solvable ", IsSolvable(DirectProduct(A5, CyclicGroup(3))));
P("x.grp.solvable.orders-and-symmetric-groups.04: [(1,2,3),(1,2,4)]=", LComm((1,2,3),(1,2,4)), " [(1,2,3),(1,5)(2,4)]=", LComm((1,2,3),(1,5)(2,4)),
  " every element of A5 a commutator of A5: ", ForAll(ConjugacyClasses(A5), c -> ForAny(A5, a -> ForAny(A5, b -> LComm(a,b) = Representative(c)))));
S4 := SymmetricGroup(4);;
P("x.grp.solvable.orders-and-symmetric-groups.05: S4 n_2 ", NSyl(S4,2), " n_3 ", NSyl(S4,3), " Sylow 2 ", SD(SylowSubgroup(S4,2)));
P("x.grp.solvable.orders-and-symmetric-groups.06: n_5 order 40 ", Set(List(AllSmallGroups(40), G -> NSyl(G,5))), " n_3 order 54 ", Set(List(AllSmallGroups(54), G -> NSyl(G,3))),
  " order 56: every group has a normal Sylow 7 or a normal Sylow 2: ", ForAll(AllSmallGroups(56), G -> NSyl(G,7) = 1 or NSyl(G,2) = 1), " n_7 values ", Set(List(AllSmallGroups(56), G -> NSyl(G,7))));
res := [];; for n in [24,36,48] do p := 2; if n = 36 then p := 3; fi; for G in AllSmallGroups(n) do
  syl := List(ConjugacyClassSubgroups(G, SylowSubgroup(G,p)));; K := Intersection(List(syl, Q -> Normalizer(G,Q)));;
  Add(res, [n, NSyl(G,p), IsPGroup(K) or Size(K) = 1, Size(G/K) <= 24]); od; od;
C3A4 := DirectProduct(CyclicGroup(IsPermGroup,3), A4);;
P("x.grp.solvable.orders-and-symmetric-groups.07: n_p sets: 24 ", Set(List(AllSmallGroups(24), G -> NSyl(G,2))), " 36 ", Set(List(AllSmallGroups(36), G -> NSyl(G,3))), " 48 ", Set(List(AllSmallGroups(48), G -> NSyl(G,2))),
  " groups with n_p>1: ", Number(res, x -> x[2] > 1), ", kernel of the action on the Sylow p-subgroups a p-group in each: ", ForAll(Filtered(res, x -> x[2] > 1), x -> x[3]), " S4 kernel = V4 ", Intersection(List(ConjugacyClassSubgroups(S4, SylowSubgroup(S4,2)), Q -> Normalizer(S4,Q))) = V4,
  " C3xA4: n_3 ", NSyl(C3A4, 3), " kernel order ", Size(Intersection(List(ConjugacyClassSubgroups(C3A4, SylowSubgroup(C3A4,3)), Q -> Normalizer(C3A4,Q)))));
cnt := 0;; for pq in [[2,5],[2,7],[3,5],[2,11],[3,7]] do n := pq[1]^2*pq[2]^2; for G in AllSmallGroups(n) do if NSyl(G, pq[2]) <> 1 then cnt := cnt+1; fi; od; od;
P("x.grp.solvable.orders-and-symmetric-groups.08: groups of order p^2q^2 for (p,q) in (2,5),(2,7),(3,5),(2,11),(3,7) with n_q<>1: ", cnt, "; order 100 n_2 values ", Set(List(AllSmallGroups(100), G -> NSyl(G,2))),
  "; order 36 n_3 values ", Set(List(AllSmallGroups(36), G -> NSyl(G,3))));
G := DirectProduct(A5, CyclicGroup(IsPermGroup,2));;
P("x.grp.solvable.orders-and-symmetric-groups.10: A5xC2 centre ", Size(Centre(G)), " Z(S5) ", Size(Centre(S5)), " #involutions A5xC2 ", Number(G, g -> Order(g)=2),
  " SL(2,5): centre ", Size(Centre(SL(2,5))), " #involutions ", Number(SL(2,5), g -> Order(g)=2), " non-solvable groups of order 120 in the library: ", List(AllSmallGroups(120, IsSolvableGroup, false), SD));
cnt := [0,0];; for m in [1,3..199] do for G in AllSmallGroups(2*m) do cnt[1] := cnt[1]+1; if not ForAny(NormalSubgroups(G), N -> Index(G,N) = 2) then cnt[2] := cnt[2]+1; fi; od; od;
P("x.grp.solvable.orders-and-symmetric-groups.11: groups of order 2m, m odd, 2m<=398: ", cnt[1], ", without a normal subgroup of index 2: ", cnt[2],
  "; non-solvable groups of order 210: ", Length(AllSmallGroups(210, IsSolvableGroup, false)), " of odd order <= 999 (library filter): ", Number([1,3..999], n -> Length(AllSmallGroups(n, IsSolvableGroup, false)) > 0));
S6 := SymmetricGroup(6);; sub5 := List(ConjugacyClassesSubgroups(S5), Representative);;
P("x.grp.solvable.orders-and-symmetric-groups.12: (a) ", ForAll(Filtered(AllSubgroups(A5), H -> Size(H) < 60), IsSolvable), " (b) A5 solvable ", IsSolvable(A5),
  " (c) #subgroups of S5 ", Sum(ConjugacyClassesSubgroups(S5), Size), " orders >24: ", List(Filtered(sub5, H -> Size(H) > 24), Size), " max order of a solvable subgroup of S5 ", Maximum(List(Filtered(sub5, IsSolvable), Size)),
  " (d) S4xS2 in S6 order ", Size(Stabilizer(S6, [1,2,3,4], OnSets)), " solvable ", IsSolvable(Stabilizer(S6, [1,2,3,4], OnSets)), " max solvable subgroup order in S6 ", Maximum(List(Filtered(List(ConjugacyClassesSubgroups(S6), Representative), IsSolvable), Size)));
G := SL(2,5);; ZZ := Centre(G);;
P("x.grp.solvable.orders-and-symmetric-groups.13: |SL(2,5)|=", Size(G), " Z={±I} ", AsSortedList(ZZ) = Set([IdentityMat(2,GF(5)), -IdentityMat(2,GF(5))]), " perfect ", IsPerfect(G),
  " proper subgroups solvable ", ForAll(List(ConjugacyClassesSubgroups(G), Representative), H -> H = G or IsSolvable(H)), " radical = Z ", SolvableRadical(G) = ZZ, " G/Z = A5 ", IdGroup(G/ZZ) = IdGroup(A5));
P("x.grp.solvable.orders-and-symmetric-groups.15: see smallest-nonsolvable line; GL(3,2) order 168 simple ", IsSimple(GL(3,2)), " non-abelian simple orders <= 200 ",
  Filtered([1..200], n -> ForAny(AllSmallGroups(n, IsSolvableGroup, false), IsSimple)));
P("x.grp.solvable.orders-and-symmetric-groups.16: simple groups of order 120: ", Number(AllSmallGroups(120), IsSimple), " orders of the composition factors of the non-solvable groups of order 120: ",
  List(AllSmallGroups(120, IsSolvableGroup, false), G -> List([1..Length(CompositionSeries(G))-1], k -> Index(CompositionSeries(G)[k], CompositionSeries(G)[k+1]))), " A6 index of a subgroup of order 120 ",
  List(Filtered(List(ConjugacyClassesSubgroups(AlternatingGroup(6)), Representative), H -> Size(H) = 120), H -> Index(AlternatingGroup(6), H)));
P("x.grp.solvable.orders-and-symmetric-groups.17: non-solvable groups of order 63,66,88,96,150,156,165,168: ", List([63,66,88,96,150,156,165,168], n -> Length(AllSmallGroups(n, IsSolvableGroup, false))),
  " n_11 order 88 ", Set(List(AllSmallGroups(88), G -> NSyl(G,11))), " n_13 order 156 ", Set(List(AllSmallGroups(156), G -> NSyl(G,13))), " n_2 order 96 ", Set(List(AllSmallGroups(96), G -> NSyl(G,2))),
  " n_7 order 168 ", Set(List(AllSmallGroups(168), G -> NSyl(G,7))));
Z2 := Centre(SylowSubgroup(S4,2));;
P("x.grp.solvable.orders-and-symmetric-groups.18: S4 class of (1,2,3) ", Size(ConjugacyClass(S4,(1,2,3))), " Sylow2 = <(1,2,3,4),(1,3)> centre ", Centre(Group((1,2,3,4),(1,3))), " class of (1,3)(2,4) ", Size(ConjugacyClass(S4,(1,3)(2,4))),
  " A5 class sizes ", SortedList(List(ConjugacyClasses(A5), Size)));
cnt := 0;; for n in [1..200] do f := Set(Factors(n)); if n > 1 and Length(f) = 2 then for G in AllSmallGroups(n) do for q in f do
  z := Centre(SylowSubgroup(G, q));; if not ForAny(Filtered(AsList(z), x -> not IsOne(x)), x -> Length(Set(Factors(Size(ConjugacyClass(G,x))))) <= 1 and (Size(ConjugacyClass(G,x)) = 1 or Set(Factors(Size(ConjugacyClass(G,x)))) = Difference(f,[q]))) then cnt := cnt+1; fi; od; od; fi; od;
P("  (a) sweep orders <=200 with two prime divisors, both choices of q: failures ", cnt);
# --- added: lesson 05
NS := [];; NAS := [];; for n in [1..200] do L := AllSmallGroups(n, IsSolvableGroup, false); if L <> [] then Add(NS, n); fi;
  if ForAny(L, IsSimpleGroup) then Add(NAS, n); fi; od;
P("grp.solvable.solvable-orders-reduce-to-simple: n <= 200 with a non-solvable group ", NS, ", with a non-abelian simple group ", NAS,
  "; S = divisors of N, N <= 200: (1) <> (2) for ", Number([1..200], N -> ForAny(DivisorsInt(N), d -> d in NS) <> ForAny(DivisorsInt(N), d -> d in NAS)), " N",
  "; S = {1..m}, m <= 200: (1) <> (2) for ", Number([1..200], m -> ForAny([1..m], d -> d in NS) <> ForAny([1..m], d -> d in NAS)), " m");
odd := Filtered([1,3..999], n -> n mod 729 <> 0);;
P("grp.solvable.feit-thompson / grp.solvable.odd-order-equivalent-forms: odd orders <= 999 (except 729) with a non-solvable group: ", Filtered(odd, n -> AllSmallGroups(n, IsSolvableGroup, false) <> []),
  "; non-abelian simple groups of order <= 200: even order and an involution ", List(Filtered(NAS, n -> true), n -> List(Filtered(AllSmallGroups(n, IsSolvableGroup, false), IsSimpleGroup), G -> [n, IsEvenInt(n), ForAny(G, g -> Order(g) = 2)])));
TM("end-05");
P("\n===== 06-minimal-normal-and-maximal-subgroups.md");
Aff := function(p, u, v) return PermList(List([0..p-1], z -> ((u*z+v) mod p)+1)); end;
AffG := p -> Group(Aff(p, PrimitiveRootMod(p), 0), Aff(p, 1, 1));
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; V4 := Group((1,2)(3,4),(1,3)(2,4));; S5 := SymmetricGroup(5);; A5 := AlternatingGroup(5);;
u := (1,2)(3,4);; v := (1,3)(2,4);; w := (1,4)(2,3);;
MaxSubs := G -> Concatenation(List(ConjugacyClassesMaximalSubgroups(G), AsList));
P("grp.solvable.pair-v4-in-s4-and-c7-in-affine-group: minimal normal subgroups of S4 ", List(MinimalNormalSubgroups(S4), Size), " (1,3)u(1,3)^-1=", LP([(1,3),u,(1,3)]), " (1,2)v(1,2)^-1=", LP([(1,2),v,(1,2)]),
  " uv=", LP([u,v]), " S3=Stab(4) maximal ", ForAny(MaxSubs(S4), M -> M = Stabilizer(S4,4)), " S3 cap V4 ", Size(Intersection(Stabilizer(S4,4), V4)), " subgroups of order 12: ", Number(AllSubgroups(S4), H -> Size(H) = 12));
G := AffG(7);; T := Group(Aff(7,1,1));; G0 := Stabilizer(G, 1);;
P("  F7: |G|=", Size(G), " T minimal normal ", T in MinimalNormalSubgroups(G), " conj (ax+b) t_c (ax+b)^-1 = t_{ac} ", ForAll(Cartesian([1..6],[0..6],[0..6]), q -> LP([Aff(7,q[1],q[2]), Aff(7,1,q[3]), Aff(7,q[1],q[2])^-1]) = Aff(7,1,(q[1]*q[3]) mod 7)),
  " |G_0|=", Size(G0), " cyclic gen m_3 ", G0 = Group(Aff(7,3,0)), " G_0 cap T ", Size(Intersection(G0,T)), " 7 point stabilisers distinct, pairwise trivial intersection ",
  Length(Set(List([1..7], c -> Stabilizer(G,c)))) = 7 and ForAll(Combinations([1..7],2), c -> Size(Intersection(Stabilizer(G,c[1]), Stabilizer(G,c[2]))) = 1));
cnt := 0;; for n in [1..48] do for G in AllSmallGroups(n, IsSolvableGroup, true) do for N in MinimalNormalSubgroups(G) do
  if not (IsElementaryAbelian(N) and IsPGroup(N)) then cnt := cnt+1; fi; od; od; od;
P("grp.solvable.minimal-normal-elementary-abelian / grp.solvable.abelian-minimal-normal-prime-exponent: minimal normal subgroups not elementary abelian, solvable groups of order <=48: ", cnt);
cnt := [0,0,0];; for n in [1..32] do for G in AllSmallGroups(n) do
  for M in List(ConjugacyClassesMaximalSubgroups(G), Representative) do
    if not IsPrimePowerInt(Index(G,M)) then cnt[1] := cnt[1]+1; fi;
    K := Core(G, M); Q := G/K; hh := NaturalHomomorphismByNormalSubgroup(G, K);
    if ForAny(MinimalNormalSubgroups(Image(hh)), N -> Size(N) <> Index(G,M)) then cnt[2] := cnt[2]+1; fi;
    for N in MinimalNormalSubgroups(G) do if not IsSubgroup(M, N) and (Size(Intersection(M,N)) <> 1 or Index(G,M) <> Size(N)) then cnt[3] := cnt[3]+1; fi; od;
  od; od; od;
P("grp.solvable.maximal-subgroup-prime-power-index / grp.solvable.maximal-subgroup-complements-minimal-normal: over all maximal subgroups (one per class) of groups of order <=32: non-prime-power index ", cnt[1],
  ", a minimal normal subgroup of G/core(M) of order <> [G:M] ", cnt[2], ", M missing a minimal normal N but M cap N <> 1 or [G:M] <> |N| ", cnt[3]);
cnt := 0;; for n in [2..48] do for G in AllSmallGroups(n, IsSolvableGroup, true) do cs := ChiefSeries(G);
  if not ForAll([1..Length(cs)-1], k -> IsElementaryAbelian(cs[k]/cs[k+1]) and IsPGroup(cs[k]/cs[k+1])) then cnt := cnt+1; fi;
  if not ForAny(NormalSubgroups(G), N -> IsPrimeInt(Index(G,N))) then cnt := cnt+1000; fi; od; od;
P("grp.solvable.chief-factors-elementary-abelian / grp.solvable.maximal-normal-prime-index: failures over solvable groups of orders 2..48 (one chief series each; normal subgroup of prime index): ", cnt,
  " A5: chief factors ", List([1..Length(ChiefSeries(S5))-1], k -> Index(ChiefSeries(S5)[k], ChiefSeries(S5)[k+1])));
P("grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4: normal subgroup orders A4 ", List(NormalSubgroups(A4), Size), " S4 ", List(NormalSubgroups(S4), Size), " (1,2,3)u(1,2,3)^-1=", LP([(1,2,3),u,(1,2,3)^-1]),
  " (1,2,3)w(1,2,3)^-1=", LP([(1,2,3),w,(1,2,3)^-1]), " (1,2,3)v(1,2,3)^-1=", LP([(1,2,3),v,(1,2,3)^-1]), " C_S4(V4)=V4 ", Centralizer(S4,V4) = V4, " C_A4(V4)=V4 ", Centralizer(A4,V4) = V4,
  " image S4 -> Aut(V4) ", Size(Image(ActionHomomorphism(S4, [u,v,w], OnPoints))), " image A4 ", Size(Image(ActionHomomorphism(A4, [u,v,w], OnPoints))), " A4 subgroups of order 6 ", Number(AllSubgroups(A4), H -> Size(H) = 6),
  " n_2(S4) ", Size(ConjugacyClassSubgroups(S4, SylowSubgroup(S4,2))));
P("grp.solvable.eg-maximal-subgroups-of-s4: #subgroups ", Length(AllSubgroups(S4)), " maximal: ", Collected(List(MaxSubs(S4), M -> [Index(S4,M), SD(M)])),
  " those missing V4: ", Collected(List(Filtered(MaxSubs(S4), M -> not IsSubgroup(M, V4)), M -> Index(S4,M))), " subgroups of order 12: ", Number(AllSubgroups(S4), H -> Size(H)=12),
  " orders-4 subgroups each in a D4 ", ForAll(Filtered(AllSubgroups(S4), H -> Size(H) = 4), H -> ForAny(Filtered(MaxSubs(S4), M -> Size(M) = 8), M -> IsSubgroup(M,H))));
G := AffG(7);;
P("grp.solvable.eg-maximal-subgroups-of-affine-group-of-order-42: maximal: ", Collected(List(MaxSubs(G), M -> [Index(G,M), IsNormal(G,M), SD(M)])),
  " index-7 ones = point stabilisers ", Set(Filtered(MaxSubs(G), M -> Index(G,M) = 7)) = Set(List([1..7], c -> Stabilizer(G,c))),
  " normal series with cyclic factors G > G21 > T > 1: orders ", List(Filtered(NormalSubgroups(G), N -> Size(N) in [42,21,7,1]), Size));
P("grp.solvable.eg-maximal-subgroups-of-a5: #subgroups ", Length(AllSubgroups(A5)), " #maximal ", Length(MaxSubs(A5)), " classes [index, size of class, structure]: ",
  List(ConjugacyClassesMaximalSubgroups(A5), C -> [Index(A5, Representative(C)), Size(C), SD(Representative(C))]),
  " order-6 ones are setwise stabilisers of pairs ", Set(Filtered(MaxSubs(A5), M -> Size(M) = 6)) = Set(List(Combinations([1..5],2), pr -> Stabilizer(A5, pr, OnSets))));
first := 0;; for n in [1..12] do for G in AllSmallGroups(n) do if first = 0 and IsSolvable(G) and ForAny(MinimalNormalSubgroups(G), N -> not IsPrimeInt(Size(N))) then first := [n, SD(G)]; fi; od; od;
cnt := 0;; for n in [1..48] do for G in AllSmallGroups(n) do if ForAny(MinimalNormalSubgroups(G), N -> Size(N) = 4) and n mod 12 <> 0 then cnt := cnt+1; fi; od; od;
P("grp.solvable.false-minimal-normal-subgroup-is-cyclic: A4 minimal normal ", List(MinimalNormalSubgroups(A4), SD), " smallest solvable group with a minimal normal subgroup of non-prime order (sweep 1..12): ", first,
  "; groups of order <=48 with a minimal normal subgroup of order 4 and 12 not dividing |G|: ", cnt);
first := 0;; for n in [1..60] do for G in AllSmallGroups(n) do if first = 0 and ForAny(MinimalNormalSubgroups(G), N -> not IsAbelian(N)) then first := [n, SD(G)]; fi; od; od;
P("grp.solvable.false-minimal-normal-subgroup-is-abelian: S5 normal subgroup orders ", List(NormalSubgroups(S5), Size), " Z(S5) ", Size(Centre(S5)), " least order with a non-abelian minimal normal subgroup (sweep 1..60): ", first);
first := 0;; for n in [1..12] do for G in AllSmallGroups(n) do if first = 0 and IsSolvable(G) and ForAny(MaxSubs(G), M -> not IsPrimeInt(Index(G,M))) then first := [n, SD(G)]; fi; od; od;
P("grp.solvable.false-maximal-subgroup-has-prime-index: A4 maximal [index, structure] ", Collected(List(MaxSubs(A4), M -> [Index(A4,M), SD(M)])), " smallest solvable group with a maximal subgroup of non-prime index (sweep 1..12): ", first);
G := GL(3,2);; vecs := Filtered(Elements(GF(2)^3), x -> not IsZero(x));;
P("grp.solvable.false-prime-power-indices-imply-solvable: |GL(3,2)|=", Size(G), " faithful on 7 vectors ", Size(Image(ActionHomomorphism(G, vecs, OnRight))) = 168,
  " #subgroups ", Sum(ConjugacyClassesSubgroups(G), Size), " maximal classes [index, number, solvable] ", List(ConjugacyClassesMaximalSubgroups(G), C -> [Index(G, Representative(C)), Size(C), IsSolvable(Representative(C))]),
  " normal subgroups ", List(NormalSubgroups(G), Size), " perfect ", IsPerfect(G), " n_7 ", Size(ConjugacyClassSubgroups(G, SylowSubgroup(G,7))));
M := Stabilizer(S5, 5);;
P("grp.solvable.false-complement-theorem-without-abelian: M cap A5 = A4 ", Intersection(M, A5) = Stabilizer(A5,5), " |M A5| ", Size(ClosureGroup(M, A5)), " index ", Index(S5,M),
  " (1,2,3,4,5) A4 (1,2,3,4,5)^-1 = Stab(1) ", Group(List(GeneratorsOfGroup(Stabilizer(A5,5)), x -> LP([(1,2,3,4,5), x, (1,2,3,4,5)^-1]))) = Stabilizer(A5,1));
first := 0;; for n in [1..24] do for G in AllSmallGroups(n) do if first = 0 and n > 1 and IsSolvable(G) and
  not ForAny(Set(Factors(n)), p -> IsNormal(G, SylowSubgroup(G,p))) then first := [n, SD(G)]; fi; od; od;
P("grp.solvable.false-solvable-has-normal-sylow-subgroup: S4 n_2, n_3 ", Size(ConjugacyClassSubgroups(S4, SylowSubgroup(S4,2))), " ", Size(ConjugacyClassSubgroups(S4, SylowSubgroup(S4,3))),
  " smallest solvable group without a normal Sylow subgroup (sweep 2..24): ", first);
r := (1,2,3,4,5,6);; s := (2,6)(3,5);; D6 := Group(r,s);;
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.01: minimal normal subgroups D4 ", List(MinimalNormalSubgroups(DihedralGroup(8)), Size), " Q8 ", List(MinimalNormalSubgroups(QuaternionGroup(8)), Size),
  " C6 ", List(MinimalNormalSubgroups(CyclicGroup(6)), Size), " D6 ", List(MinimalNormalSubgroups(D6), N -> [Size(N), N = Group(r^3) or N = Group(r^2)]), " Z(D6)=<r^3> ", Centre(D6) = Group(r^3));
D5 := Group((1,2,3,4,5),(2,5)(3,4));;
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.02: D5 maximal [index,size] ", Collected(List(MaxSubs(D5), M -> Index(D5,M))), " D6 maximal ", Collected(List(MaxSubs(D6), M -> [Index(D6,M), SD(M)])),
  " D6 index-2 ones are <r>,<r^2,s>,<r^2,rs> ", Set(Filtered(MaxSubs(D6), M -> Index(D6,M) = 2)) = Set([Group(r), Group(r^2,s), Group(r^2,LP([r,s]))]),
  " index-3 ones {e,r^3,r^i s,r^{i+3} s} ", Set(Filtered(MaxSubs(D6), M -> Index(D6,M) = 3)) = Set(List([0,1,2], i -> Group(r^3, LP([r^i,s])))));
cnt := [0,0,0];; for n in [1..48] do for G in AllSmallGroups(n, IsAbelian, true) do
  if ForAny(MinimalNormalSubgroups(G), N -> not IsPrimeInt(Size(N))) then cnt[1] := cnt[1]+1; fi; od; od;
for n in [2..32] do for G in AllSmallGroups(n) do
  if n > 1 and IsSolvable(G) and not ForAny(NormalSubgroups(G), N -> Size(N) > 1 and IsAbelian(N)) then cnt[2] := cnt[2]+1; fi; od; od;
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.03: (a) abelian groups <=48 with a minimal normal subgroup of non-prime order ", cnt[1], " (b) C6 minimal normal orders ",
  List(MinimalNormalSubgroups(CyclicGroup(6)), Size), " (c) Z(S3) ", Size(Centre(SymmetricGroup(3))), " (d) solvable groups 2..32 without a non-trivial abelian normal subgroup ", cnt[2]);
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.04: (c) orders in A5 of (1,2)(3,4),(1,2,3),(1,2,3,4,5): ", [Order((1,2)(3,4)), Order((1,2,3)), Order((1,2,3,4,5))], " (1,2)(3,4)(2,3)(4,5)=", LP([(1,2)(3,4),(2,3)(4,5)]),
  " A5 minimal normal in S5 ", AlternatingGroup(5) in MinimalNormalSubgroups(S5));
cnt := 0;; for n in [2..48] do p := Factors(n)[1]; for G in AllSmallGroups(n) do
  for N in Filtered(NormalSubgroups(G), N -> Size(N) = p) do if not IsSubgroup(Centre(G), N) then cnt := cnt+1; fi; od; od; od;
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.05: normal subgroups of order p (p smallest prime of |G|) not central, orders 2..48: ", cnt, " S3: A3 central ", IsSubgroup(Centre(SymmetricGroup(3)), AlternatingGroup(3)));
M := Stabilizer(S4, 4);;
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.09: S4, M=Stab(4): core ", Size(Core(S4, M)), " MV4=S4 ", Size(ClosureGroup(M,V4)) = 24, " M cap V4 ", Size(Intersection(M,V4)), " C(V4)=V4 ", Centralizer(S4,V4) = V4,
  " #minimal normal ", Length(MinimalNormalSubgroups(S4)), "; AGL(1,7) with G_0: core ", Size(Core(AffG(7), Stabilizer(AffG(7),1))), " C(T)=T ", Centralizer(AffG(7), Group(Aff(7,1,1))) = Group(Aff(7,1,1)), " #minimal normal ", Length(MinimalNormalSubgroups(AffG(7))));
cnt := 0;; for n in [2..32] do for G in AllSmallGroups(n) do for M in MaxSubs(G) do if Size(Core(G,M)) = 1 then mn := MinimalNormalSubgroups(G);
  if Length(mn) <> 1 or Centralizer(G, mn[1]) <> mn[1] or Size(Intersection(M, mn[1])) <> 1 then cnt := cnt+1; fi; fi; od; od; od;
P("  sweep: core-free maximal M in groups of order <=32, failures of (a)-(c): ", cnt);
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.10: S6, A6 2-transitive ", IsTransitive(SymmetricGroup(6), [1..6]) and Transitivity(SymmetricGroup(6), [1..6]) >= 2, " ", Transitivity(AlternatingGroup(6), [1..6]) >= 2,
  " primitive ", IsPrimitive(SymmetricGroup(6), [1..6]), " ", IsPrimitive(AlternatingGroup(6), [1..6]), " AGL(1,5) primitive on 5 points ", IsPrimitive(AffG(5), [1..5]), " solvable ", IsSolvable(AffG(5)),
  "; solvable primitive groups of degree 2..30 of non-prime-power degree: ", Number(Filtered([2..30], d -> not IsPrimePowerInt(d)), d -> ForAny([1..NrPrimitiveGroups(d)], k -> IsSolvable(PrimitiveGroup(d,k)))));
F := GF(2);; C := [[0,0,1],[1,0,1],[0,1,0]]*One(F);; # columns: C e1 = e2, C e2 = e3, C e3 = e1+e2
e1 := [1,0,0]*One(F);; e2 := [0,1,0]*One(F);; e3 := [0,0,1]*One(F);;
orb := List([0..6], k -> C^k*e1);;
AffMat := function(M, b) local A; A := IdentityMat(4, F); A{[1..3]}{[1..3]} := M; A{[1..3]}[4] := b; return A; end;
G56 := Group(AffMat(C, 0*e1), AffMat(IdentityMat(3,F), e1));; T8 := Group(List([e1,e2,e3], b -> AffMat(IdentityMat(3,F), b)));;
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.11: C e1,e2,e3 = ", [C*e1 = e2, C*e2 = e3, C*e3 = e1+e2], " orbit of e1 under C has ", Length(Set(orb)), " vectors, C^7=I ", IsOne(C^7),
  " C(e1+e2+e3)=e1+e3 ", C*(e1+e2+e3) = e1+e3, " |G|=", Size(G56), " solvable ", IsSolvable(G56), " T normal ", IsNormal(G56, T8), " minimal normal subgroups ", List(MinimalNormalSubgroups(G56), Size),
  " T among them ", T8 in MinimalNormalSubgroups(G56));
ChiefSeriesAll := function(G) local ns, chains, ext;
  ns := NormalSubgroups(G);
  ext := function(c) local top, cands, res, N;
    top := c[Length(c)]; if Size(top) = 1 then return [c]; fi;
    cands := Filtered(ns, N -> Size(N) < Size(top) and IsSubgroup(top, N) and not ForAny(ns, L -> Size(L) > Size(N) and Size(L) < Size(top) and IsSubgroup(top, L) and IsSubgroup(L, N)));
    res := []; for N in cands do Append(res, ext(Concatenation(c, [N]))); od; return res; end;
  return ext([G]); end;
FactorList := cs -> List([1..Length(cs)-1], k -> SD(cs[k]/cs[k+1]));
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.12: S4 ", List(ChiefSeriesAll(S4), cs -> [List(cs, Size), FactorList(cs)]), " AGL(1,7) ", List(ChiefSeriesAll(AffG(7)), cs -> [List(cs, Size), FactorList(cs)]),
  " SL(2,3) ", List(ChiefSeriesAll(SL(2,3)), cs -> [List(cs, Size), FactorList(cs)]), " c i c^-1 = ", [[1,1],[0,1]]*One(GF(3)) * [[0,-1],[1,0]]*One(GF(3)) * ([[1,1],[0,1]]*One(GF(3)))^-1 = [[1,1],[1,-1]]*One(GF(3)));
cnt := [0,0,0,0];; for n in [1..32] do for G in AllSmallGroups(n) do ms := MaxSubs(G);
  for M in ms do if IsNormal(G,M) and not IsPrimeInt(Index(G,M)) then cnt[1] := cnt[1]+1; fi;
    if IsPrimePowerInt(Index(G,M)) then pp := Factors(Index(G,M))[1]; if not ForAll(Difference(Set(Factors(n)), [pp]), q -> Size(SylowSubgroup(M,q)) = Size(SylowSubgroup(G,q))) then cnt[2] := cnt[2]+1; fi; fi;
    if IsNormal(G,M) <> IsSubgroup(M, DerivedSubgroup(G)) then cnt[4] := cnt[4]+1; fi; od;
  for M1 in ms do for M2 in ms do if Gcd(Index(G,M1), Index(G,M2)) = 1 and Size(M1)*Size(M2)/Size(Intersection(M1,M2)) <> n then cnt[3] := cnt[3]+1; fi; od; od; od; od;
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.13: sweep groups of order <=32: (a) normal maximal of non-prime index ", cnt[1], " (c) failures ", cnt[2], " (d) failures ", cnt[3], " (e') M normal <=> G' <= M failures ", cnt[4],
  "; (b) S3 <(1,2)> normal ", IsNormal(SymmetricGroup(3), Group((1,2))), " (1,3)(1,2)(1,3)=", LP([(1,3),(1,2),(1,3)]), " (e) Stab(4) contains S4' ", IsSubgroup(Stabilizer(S4,4), DerivedSubgroup(S4)));
res := List([3,5,7,11,13], p -> [p, Collected(List(MaxSubs(AffG(p)), M -> Index(AffG(p), M))), Length(MaxSubs(AffG(p))), p + Length(Set(Factors(p-1)))]);;
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.14: [p, indices of maximal subgroups, count, p+omega(p-1)]: ", res, " p=2: |G_2|=", Size(Group(Aff(2,1,1))), " #maximal ", Length(MaxSubs(Group(Aff(2,1,1)))));
G := SL(2,3);;
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.16: SL(2,3) maximal [index, structure] ", Collected(List(MaxSubs(G), M -> [Index(G,M), SD(M)])), " element orders ", Collected(List(G, Order)),
  " minimal normal ", List(MinimalNormalSubgroups(G), Size), " subgroups of order 12 ", Number(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = 12), " SL/Z maximal indices ", Collected(List(MaxSubs(G/Centre(G)), M -> Index(G/Centre(G), M))));
cnt := 0;; for n in [2..48] do for G in AllSmallGroups(n) do for N in MinimalNormalSubgroups(G) do if IsPGroup(N) and Size(N) > PrimePGroup(N) and IsPrimePowerInt(Index(G, Centralizer(G,N))) and Index(G, Centralizer(G,N)) mod PrimePGroup(N) = 0 or (IsPGroup(N) and Size(N) > PrimePGroup(N) and Index(G, Centralizer(G,N)) = 1) then cnt := cnt+1; fi; od; od; od;
cnt2 := 0;; for n in [2..48] do if IsPrimePowerInt(n) then for G in AllSmallGroups(n) do if ForAny(MinimalNormalSubgroups(G), N -> not IsPrimeInt(Size(N)) or not IsSubgroup(Centre(G), N)) then cnt2 := cnt2+1; fi; od; fi; od;
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.17: (c) minimal normal N of order >= p^2 with [G:C_G(N)] a power of p (incl. 1), orders 2..48: ", cnt, " (b) p-groups <=64 with a minimal normal subgroup not of order p or not central: ", cnt2,
  " A4: [A4:C(V4)] ", Index(A4, Centralizer(A4, V4)));
cnt := 0;; for n in [2..32] do for G in AllSmallGroups(n) do ms := MaxSubs(G); for N in MinimalNormalSubgroups(G) do
  inall := ForAll(ms, M -> IsSubgroup(M, N)); hascompl := ForAny(List(ConjugacyClassesSubgroups(G), Representative), H -> Size(H)*Size(N) = n and Size(Intersection(H,N)) = 1);
  if inall = hascompl then cnt := cnt+1; fi; od; od; od;
Q8 := QuaternionGroup(8);;
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.18: groups 2..32, minimal normal N: 'in every maximal' and 'has a complement' both or neither: ", cnt,
  "; Q8: {±1} in every maximal ", ForAll(MaxSubs(Q8), M -> IsSubgroup(M, Centre(Q8))), "; S4: V4 not in Stab(4) ", not IsSubgroup(Stabilizer(S4,4), V4));
# --- added: lesson 06
S5 := SymmetricGroup(5);; A5 := AlternatingGroup(5);; S4p := Stabilizer(S5, 5);;
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.06: A5 minimal normal in S5 ", A5 in MinimalNormalSubgroups(S5), " M = Stab(5) maximal ", ForAny(MaximalSubgroups(S5), U -> U = S4p),
  " M cap A5 = A4 ", Intersection(S4p, A5) = AlternatingGroup(4), " normal in A5 ", IsNormal(A5, Intersection(S4p, A5)), " [G:M] ", Index(S5, S4p), " |N| ", Size(A5));
C6 := CyclicGroup(IsPermGroup, 6);;
P("x.grp.solvable.minimal-normal-and-maximal-subgroups.07: line D: C6' order ", Size(DerivedSubgroup(C6)), " maximal normal subgroup orders of C6 ",
  List(Filtered(NormalSubgroups(C6), N -> Size(N) < 6 and ForAll(NormalSubgroups(C6), M -> not (Size(M) > Size(N) and Size(M) < 6 and IsSubgroup(M, N)))), Size));
cnt := [0,0];; for n in [2..32] do for G in AllSmallGroups(n, IsSolvableGroup, true) do dsG := DerivedSeriesOfGroup(G); A := dsG[Length(dsG)-1];
  if not (Size(A) > 1 and IsAbelian(A) and IsNormal(G, A)) then cnt[1] := cnt[1]+1; fi;
  for N in Filtered(NormalSubgroups(G), N -> Size(N) > 1 and IsElementaryAbelian(N)) do p := PrimePGroup(N); pc := Pcgs(N);
    mats := List(GeneratorsOfGroup(G), g -> List(pc, b -> ExponentsOfPcElement(pc, b^(g^-1)) * One(GF(p))));
    if Length(mats) = 0 then mats := [IdentityMat(Length(pc), GF(p))]; fi;
    if MTX.IsIrreducible(GModuleByMats(mats, GF(p))) <> (N in MinimalNormalSubgroups(G)) then cnt[2] := cnt[2]+1; fi; od; od; od;
P("grp.solvable.nontrivial-normal-p-subgroup / grp.solvable.minimal-normal-irreducible-action: solvable groups of order 2..32: G^(dl-1) not non-trivial abelian normal ", cnt[1],
  "; elementary abelian normal N with (G acts irreducibly on N) <> (N minimal normal) ", cnt[2]);
TM("end-06");
P("\n===== 07-schur-zassenhaus.md");
Aff := function(p, u, v) return PermList(List([0..p-1], z -> ((u*z+v) mod p)+1)); end;
AffG := p -> Group(Aff(p, PrimitiveRootMod(p), 0), Aff(p, 1, 1));
Comps := function(G, N) return Filtered(AllSubgroups(G), H -> Size(H)*Size(N) = Size(G) and Size(Intersection(H, N)) = 1); end;
CompClasses := function(G, N) return Number(ConjugacyClassesSubgroups(G), C -> Size(Representative(C))*Size(N) = Size(G) and Size(Intersection(Representative(C), N)) = 1); end;
IsHall := function(G, H) return Gcd(Size(H), Index(G, H)) = 1; end;
PiPart := function(n, pi) return Product(Filtered(Factors(n), q -> q in pi)); end;
r := (1,2,3,4,5);; s := (2,5)(3,4);; D5 := Group(r, s);; N := Group(r);;
cs := Comps(D5, N);;
P("grp.solvable.pair-complements-in-d5-and-a4: D5: #complements ", Length(cs), " = <r^i s> ", Set(cs) = Set(List([0..4], i -> Group(LP([r^i, s])))), " r(r^i s)r^-1 = r^{i+2}s ", ForAll([0..4], i -> LP([r, r^i, s, r^-1]) = LP([r^(i+2), s])),
  " classes ", CompClasses(D5, N), " elements of N fixing <s>: ", Number(AsList(N), n -> Group(LP([n, s, n^-1])) = Group(s)));
A4 := AlternatingGroup(4);; V := Group((1,2)(3,4),(1,3)(2,4));;
cs := Comps(A4, V);;
P("  A4: #complements ", Length(cs), " = point stabilisers ", Set(cs) = Set(List([1..4], i -> Stabilizer(A4, i))), " Stab(4)=<(1,2,3)> ", Stabilizer(A4,4) = Group((1,2,3)), " Stab(3)=<(1,2,4)> ", Stabilizer(A4,3) = Group((1,2,4)),
  " Stab(2)=<(1,3,4)> ", Stabilizer(A4,2) = Group((1,3,4)), " Stab(1)=<(2,3,4)> ", Stabilizer(A4,1) = Group((2,3,4)), " images of 4 under V ", List([(), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3)], v -> 4^v),
  " C_V(H)=1 ", Size(Intersection(V, Centralizer(A4, Stabilizer(A4,4)))), " C_N(H) in D5 ", Size(Intersection(N, Centralizer(D5, Group(s)))));
cnt := [0,0,0,0,0];; tot := 0;;
for n in [2..48] do if not IsPrimePowerInt(n) then for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  if Size(N) > 1 and Size(N) < n and IsHall(G, N) then tot := tot+1;
    cr := ComplementClassesRepresentatives(G, N);
    if Length(cr) <> 1 then cnt[1] := cnt[1]+1; else H := cr[1];
      if Index(G, Normalizer(G, H)) <> Index(N, Intersection(N, Centralizer(G, H))) then cnt[2] := cnt[2]+1; fi;
      if Size(N) mod Index(G, Normalizer(G, H)) <> 0 then cnt[3] := cnt[3]+1; fi;
      if Normalizer(G, H) <> ClosureGroup(H, Intersection(N, Centralizer(G,H))) then cnt[5] := cnt[5]+1; fi; fi;
    if Number(NormalSubgroups(G), M -> Size(M) = Size(N)) > 1 or ForAny(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = Size(N) and Size(C) > 1) then cnt[4] := cnt[4]+1; fi;
  fi; od; od; fi; od;
P("grp.solvable.schur-zassenhaus / grp.solvable.schur-zassenhaus-conjugacy / grp.solvable.normal-hall-subgroup-unique / x.grp.solvable.schur-zassenhaus.06: groups of non-prime-power order 2..48, ", tot, " proper non-trivial normal Hall subgroups; not exactly one class of complements ", cnt[1],
  ", #complements <> [N:C_N(H)] ", cnt[2], ", #complements not dividing |N| ", cnt[3], ", another subgroup of the same order ", cnt[4], ", N_G(H) <> H C_N(H) ", cnt[5]);
cnt := 0;; for n in [2..40] do if not IsPrimePowerInt(n) then for G in AllSmallGroups(n) do ns := NormalSubgroups(G);
  for H in List(ConjugacyClassesSubgroups(G), Representative) do if Size(H) > 1 and IsHall(G, H) then pi := Set(Factors(Size(H))); for K in ns do
    if Size(Intersection(H, K)) <> PiPart(Size(K), pi) or Size(ClosureGroup(H, K))/Size(K) <> PiPart(n/Size(K), pi) then cnt := cnt+1; fi;
    od; fi; od; od; fi; od;
P("grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients: failures (Hall H, normal K: H cap K Hall in K, HK/K Hall in G/K), groups of order <=40: ", cnt);
S3 := SymmetricGroup(3);; S4 := SymmetricGroup(4);;
NormHall := G -> List(Filtered(NormalSubgroups(G), N -> Size(N) > 1 and Size(N) < Size(G) and IsHall(G, N)), N -> [Size(N), Length(Comps(G, N)), CompClasses(G, N)]);
P("grp.solvable.eg-normal-hall-subgroups-of-small-groups: [|N|, #complements, #classes] S3 ", NormHall(S3), " A4 ", NormHall(A4), " S4 ", NormHall(S4), " S4: complements of V4 ", Length(Comps(S4, V)), " of A4 ", Length(Comps(S4, A4)));
for n in [3..15] do Dn := DihedralGroup(IsPermGroup, 2*n); rr := First(AsList(Dn), x -> Order(x) = n);
  pred := Filtered(DivisorsInt(n), k -> k > 1 and IsOddInt(k) and Gcd(k, n/k) = 1);
  got := Filtered(NormHall(Dn), t -> t[1] < 2*n);
  P("  D", n, ": [k, #complements, #classes] computed ", got, " predicted k ", pred, " rotation subgroups ", ForAll(got, t -> IsSubgroup(Group(rr), First(NormalSubgroups(Dn), N -> Size(N) = t[1]))));
od;
# eg-averaging in A4
a := (1,2,3);; Q := [0,1,2];; cos := g -> First(Q, k -> LP([a^-k, g]) in V);;
sx := [(), (1,2,3), (1,2,4)];; # s(1), s(x), s(x^2)
f := function(i, j) return LP([sx[i+1], sx[j+1], sx[((i+j) mod 3)+1]^-1]); end;;
act := function(i, nn) return LP([sx[i+1], nn, sx[i+1]^-1]); end;;
d := List(Q, i -> Product(List(Q, z -> f(i, z))));;
P("grp.solvable.eg-averaging-a-section-in-a4: aV ", Set(List(AsList(V), v -> LP([a, v]))), " a^2V ", Set(List(AsList(V), v -> LP([a^2, v]))), " cos of s(x),s(x^2) ", [cos(sx[2]), cos(sx[3])], " s(x)^2=", LP([sx[2], sx[2]]),
  " f(x,x),f(x,x2),f(x2,x),f(x2,x2) = ", [f(1,1), f(1,2), f(2,1), f(2,2)], " d = ", d, " x.u(x) = ", act(1, d[2]),
  " (*) all x,y,z ", ForAll(Cartesian(Q,Q,Q), t -> LP([f(t[1],t[2]), f((t[1]+t[2]) mod 3, t[3])]) = LP([act(t[1], f(t[2],t[3])), f(t[1], (t[2]+t[3]) mod 3)])),
  " Step 4 ", ForAll(Cartesian(Q,Q), t -> f(t[1],t[2])^3 = LP([act(t[1], d[t[2]+1]), d[t[1]+1], d[((t[1]+t[2]) mod 3)+1]^-1])),
  " Step 5 ", ForAll(Cartesian(Q,Q), t -> f(t[1],t[2]) = LP([act(t[1], d[t[2]+1]), d[t[1]+1], d[((t[1]+t[2]) mod 3)+1]^-1])));
t := List(Q, i -> LP([d[i+1]^-1, sx[i+1]]));;
P("  corrected section t = ", t, " t(x)^2=t(x^2) ", LP([t[2],t[2]]) = t[3], " t(x)t(x^2)=e ", IsOne(LP([t[2], t[3]])), " image = Stab(1) ", Group(t) = Stabilizer(A4, 1));
hx := [(), (2,4,3), (2,3,4)];; kx := [(), (1,2,3), (1,3,2)];;
c := List(Q, i -> LP([kx[i+1], hx[i+1]^-1]));; w := Product(c);;
P("  c = ", c, " w = ", w, " v H v^-1 = K ", Group(List(hx, h -> LP([w, h, w^-1]))) = Group((1,2,3)), " cosets of h,k agree ", List(Q, i -> [cos(hx[i+1]), cos(kx[i+1])]));
cl := List(Q, i -> Filtered(AsList(A4), g -> cos(g) = i));;
trans := Cartesian(cl);; delta := function(S, R) return Product(List(Q, i -> LP([S[i+1], R[i+1]^-1]))); end;;
classes := []; for S in trans do pos := PositionProperty(classes, C -> IsOne(delta(S, C[1]))); if pos = fail then Add(classes, [S]); else Add(classes[pos], S); fi; od;
gS := function(g, S) local R, i; R := []; for i in Q do R[cos(LP([g, S[i+1]]))+1] := LP([g, S[i+1]]); od; return R; end;;
stabs := List(classes, C -> Group(Filtered(AsList(A4), g -> IsOne(delta(gS(g, C[1]), C[1])))));;
P("  Proof B: #transversals ", Length(trans), " class sizes ", List(classes, Length), " stabilisers ", List(stabs, Size), " = the 4 subgroups of order 3 ", Set(stabs) = Set(Filtered(AllSubgroups(A4), H -> Size(H) = 3)),
  " delta(nS,S)=n^3 ", ForAll(AsList(V), nn -> ForAll(trans, S -> delta(gS(nn, S), S) = nn^3)));
F := GF(3);; ii := [[0,-1],[1,0]]*One(F);; jj := [[1,1],[1,-1]]*One(F);; uu := [[1,1],[0,1]]*One(F);; G := SL(2,3);; QQ := Group(ii, jj);;
P("grp.solvable.eg-sl2-f3-complement-of-q8: i^2=j^2=-I ", ii^2 = -One(ii) and jj^2 = -One(ii), " ij=-ji ", ii*jj = -jj*ii, " |Q|=", Size(QQ), " ", SD(QQ), " Q = {±I} + trace-0 ", Set(AsList(QQ)) = Set(Filtered(AsList(G), g -> IsZero(TraceMat(g)) or g = One(g) or g = -One(g))),
  " #subgroups of order 8 ", Number(AllSubgroups(G), H -> Size(H) = 8), " u^3=I ", IsOne(uu^3), " #elements of order 3 ", Number(AsList(G), g -> Order(g) = 3), " #complements ", Length(Comps(G, QQ)), " classes ", CompClasses(G, QQ),
  " Z(G)={±I} ", Size(Centre(G)) = 2 and -One(ii) in Centre(G), " G/Z ", SD(G/Centre(G)), " Q/Z ", SD(QQ/Centre(G)), " |<u>Z| ", Size(ClosureGroup(Group(uu), Centre(G))), " cyclic ", IsCyclic(ClosureGroup(Group(uu), Centre(G))),
  " order of -u ", Order(-uu), " C_Q(<u>) ", Size(Intersection(QQ, Centralizer(G, uu))), " u permutes {±i},{±j},{±k} ", List([ii, jj, ii*jj], x -> Position([ii, jj, ii*jj], uu*x*uu^-1) <> fail or Position([ii,jj,ii*jj], -uu*x*uu^-1) <> fail),
  " <u> normal ", IsNormal(G, Group(uu)));
tab := List(AllSmallGroups(42), G -> [SD(G), Size(Centre(G)), Number(AsList(G), g -> Order(g) = 2)]);;
P("grp.solvable.eg-groups-of-order-42-are-semidirect: number of groups of order 42 ", NrSmallGroups(42), " [structure, |Z|, #involutions] ", tab, " every one has a normal Sylow 7 with a complement ",
  ForAll(AllSmallGroups(42), G -> IsNormal(G, SylowSubgroup(G,7)) and Length(ComplementClassesRepresentatives(G, SylowSubgroup(G,7))) = 1));
C4 := CyclicGroup(IsPermGroup, 4);; Q8 := QuaternionGroup(IsPermGroup, 8);;
first := 0;; for n in [1..8] do for G in AllSmallGroups(n) do if first = 0 and ForAny(NormalSubgroups(G), N -> Length(ComplementClassesRepresentatives(G, N)) = 0) then first := [n, SD(G)]; fi; od; od;
P("grp.solvable.false-normal-subgroup-has-complement: C4, N of order 2: complements ", Length(Comps(C4, Group(C4.1^2))), " Q8, N=Z: complements ", Length(Comps(Q8, Centre(Q8))), " smallest group with an uncomplemented normal subgroup ", first,
  " V4: every subgroup of order 2 complemented ", ForAll(Filtered(AllSubgroups(SmallGroup(4,2)), H -> Size(H) = 2), H -> Length(Comps(Parent(H), H)) > 0));
V4 := SmallGroup(4,2);; Nv := Group(V4.1);;
D4 := Group((1,2,3,4), (2,4));; rot := Group((1,2,3,4));;
first := 0;; for n in [1..8] do for G in AllSmallGroups(n) do if first = 0 and ForAny(NormalSubgroups(G), N -> Length(ComplementClassesRepresentatives(G, N)) > 1) then first := [n, SD(G)]; fi; od; od;
P("grp.solvable.false-complements-conjugate-without-coprimality: V4, N=<a>: complements ", Length(Comps(V4, Nv)), " classes ", CompClasses(V4, Nv), " D4, <r>: complements ", Length(Comps(D4, rot)), " classes ", CompClasses(D4, rot), " smallest group with non-conjugate complements ", first);
P3 := SylowSubgroup(S4, 3);;
first := 0;; for n in [1..6] do for G in AllSmallGroups(n) do if first = 0 and ForAny(List(ConjugacyClassesSubgroups(G), Representative), H -> IsHall(G, H) and not ForAny(NormalSubgroups(G), K -> Size(K)*Size(H) = n and Size(Intersection(H,K)) = 1)) then first := [n, SD(G)]; fi; od; od;
P("grp.solvable.false-hall-subgroup-has-normal-complement: S4 P3 index ", Index(S4, P3), " normal subgroup orders ", List(NormalSubgroups(S4), Size), " complements of P3 ", Collected(List(Comps(S4, P3), K -> [Size(K), IsNormal(S4, K)])),
  " S3, A3: normal subgroups of order 2 ", Number(NormalSubgroups(S3), N -> Size(N) = 2), " smallest witness ", first, " N_S4(P3) ", SD(Normalizer(S4, P3)), " P3 central in it ", IsSubgroup(Centre(Normalizer(S4,P3)), P3));
first := 0;; for n in [1..6] do for G in AllSmallGroups(n) do if first = 0 and ForAny(NormalSubgroups(G), N -> IsHall(G, N) and ForAny(Comps(G, N), H -> not IsNormal(G, H))) then first := [n, SD(G)]; fi; od; od;
P("grp.solvable.false-complement-of-normal-hall-subgroup-is-normal: (1,3)(1,2)(1,3)^-1=", LP([(1,3),(1,2),(1,3)^-1]), " smallest witness ", first);
A5 := AlternatingGroup(5);;
first := 0;; for n in [1..60] do for G in AllSmallGroups(n) do if first = 0 and ForAny(List(ConjugacyClassesSubgroups(G), Representative), H -> IsHall(G, H) and Length(Comps(G, H)) = 0) then first := [n, SD(G)]; fi; od; od;
P("grp.solvable.false-hall-subgroup-has-complement: A5 subgroup orders ", Set(List(ConjugacyClassesSubgroups(A5), C -> Size(Representative(C)))), " complements of Sylow 3, 2, 5: ", List([3,2,5], p -> Length(Comps(A5, SylowSubgroup(A5, p)))),
  " smallest group with a Hall subgroup without complement (sweep 1..60): ", first);
G := CyclicGroup(IsPermGroup, 12);; Ga := DirectProduct(S3, CyclicGroup(IsPermGroup, 3));; Na := Image(Embedding(Ga,1), AlternatingGroup(3));; Na := ClosureGroup(Na, Image(Embedding(Ga,2)));;
F5 := AffG(5);; T5 := Group(Aff(5,1,1));;
P("x.grp.solvable.schur-zassenhaus.01: (a) C12, N order 4: Hall ", IsHall(G, Group(G.1^3)), " complements ", Length(Comps(G, Group(G.1^3))), " classes ", CompClasses(G, Group(G.1^3)),
  " (b) S3xC3, A3xC3: Hall ", IsHall(Ga, Na), " normal ", IsNormal(Ga, Na), " complements ", Length(Comps(Ga, Na)), " classes ", CompClasses(Ga, Na),
  " (c) D4, <r>: Hall ", IsHall(D4, rot), " complements ", Length(Comps(D4, rot)), " classes ", CompClasses(D4, rot), " class sizes ", List(Filtered(ConjugacyClassesSubgroups(D4), C -> Size(Representative(C)) = 2 and Size(Intersection(Representative(C), rot)) = 1), C -> Set(List(AsList(C), H -> First(AsList(H), x -> not IsOne(x))))),
  " (d) AGL(1,5): |G|=", Size(F5), " Hall ", IsHall(F5, T5), " complements ", Length(Comps(F5, T5)), " classes ", CompClasses(F5, T5), " = point stabilisers ", Set(Comps(F5, T5)) = Set(List([1..5], c -> Stabilizer(F5, c))));
cnt := 0;; for n in [1..48] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do if not IsHall(G, N) and Number(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = Size(N)) = 1 and Size(ConjugacyClassSubgroups(G, N)) = 1 then cnt := cnt+1; fi; od; od; od;
P("x.grp.solvable.schur-zassenhaus.02: C4 subgroups of order 2 ", Number(AllSubgroups(C4), H -> Size(H) = 2), " Q8 ", Number(AllSubgroups(Q8), H -> Size(H) = 2), " (statement false) normal subgroups unique of their order but not Hall, groups <=48: ", cnt);
P("x.grp.solvable.schur-zassenhaus.03: V4 complements of <a> isomorphic, not conjugate ", List(Comps(V4, Nv), SD), " classes ", CompClasses(V4, Nv));
G42 := AllSmallGroups(42);;
P("x.grp.solvable.schur-zassenhaus.04: [structure, #complements of P7] ", List(G42, G -> [SD(G), Length(Comps(G, SylowSubgroup(G,7)))]), " AGL(1,7) ", Length(Comps(AffG(7), Group(Aff(7,1,1)))));
G12 := Filtered(AllSmallGroups(12), G -> ForAny(NormalSubgroups(G), N -> Size(N) = 3));;
P("x.grp.solvable.schur-zassenhaus.05: groups of order 12 with a normal subgroup of order 3: ", List(G12, G -> [SD(G), Collected(List(AsList(G), Order)), Length(Comps(G, First(NormalSubgroups(G), N -> Size(N) = 3)))]),
  " A4 has one ", ForAny(NormalSubgroups(A4), N -> Size(N) = 3));
P("x.grp.solvable.schur-zassenhaus.08: groups of order 255: ", NrSmallGroups(255), " cyclic ", IsCyclic(SmallGroup(255,1)), "; 17 mod: divisors of 15 that are 1 mod 17 ", Filtered(DivisorsInt(15), k -> k mod 17 = 1));
P("x.grp.solvable.schur-zassenhaus.09: S3, H=<(1,2)> Hall ", IsHall(S3, Group((1,2))), " K=<(1,3)>: |H cap K| ", Size(Intersection(Group((1,2)), Group((1,3)))), " vs 2-part of |K| ", PiPart(2, [2]), " |HK| ", Size(Group((1,2)))*Size(Group((1,3)))/Size(Intersection(Group((1,2)),Group((1,3)))));
C4g := CyclicGroup(4);;
P("x.grp.solvable.schur-zassenhaus.11: abelian normal subgroups without complement exist (C4) ", Length(ComplementClassesRepresentatives(C4, Group(C4.1^2))) = 0, "; n -> n^m bijective on N iff gcd: ",
  ForAll([1..30], nn -> ForAll([1..12], m -> (Length(Set(List([0..nn-1], z -> (m*z) mod nn))) = nn) = (Gcd(m, nn) = 1))));
first := 0;; for n in [1..24] do for G in AllSmallGroups(n) do if first = 0 and ForAny(NormalSubgroups(G), N -> IsHall(G, N) and not IsAbelian(N) and ForAll(ComplementClassesRepresentatives(G, N), H -> not IsNormal(G, H))) then first := [n, IdGroup(G), SD(G)]; fi; od; od;
w24 := Filtered(AllSmallGroups(24), G -> ForAny(NormalSubgroups(G), N -> IsHall(G, N) and not IsAbelian(N) and ForAll(ComplementClassesRepresentatives(G, N), H -> not IsNormal(G, H))));;
P("x.grp.solvable.schur-zassenhaus.14: smallest witness (sweep 1..24) ", first, " all witnesses of order 24 ", List(w24, SD), " |Aut(D8)| ", Size(AutomorphismGroup(DihedralGroup(8))), " Aut(Q8) has order-3 elements ", 3 in List(AsList(AutomorphismGroup(Q8)), Order));
ns := Filtered(NormalSubgroups(D4), N -> Size(N) in [2,4]);; E8 := ElementaryAbelianGroup(IsPermGroup, 8);;
P("x.grp.solvable.schur-zassenhaus.15: (a) D4 [|N|, contains r, #complements, #classes] ", List(ns, N -> [Size(N), (1,2,3,4) in N, Length(Comps(D4, N)), CompClasses(D4, N)]), " r(rs)r^-1 = r^3 s ", LP([(1,2,3,4), (1,2,3,4), (2,4), (1,2,3,4)^-1]) = LP([(1,2,3,4)^3, (2,4)]),
  " (b) E8, N of order 2: complements ", Length(Comps(E8, Group(E8.1))), " Hom(E8/N, N) ", 2^2);
H := Group(Image(Embedding(Ga,1), (1,2)));;
P("x.grp.solvable.schur-zassenhaus.17: S3xC3, H=<((1,2),0)>: normal ", IsNormal(Ga, H), " |N_G(H)| ", Size(Normalizer(Ga, H)), " N_G(H) = H x C3 ", Normalizer(Ga, H) = ClosureGroup(H, Image(Embedding(Ga,2))));
# --- added: lesson 07
G7 := DirectProduct(CyclicGroup(IsPermGroup, 7), SymmetricGroup(3), CyclicGroup(IsPermGroup, 5));;
N7 := First(NormalSubgroups(G7), N -> Size(N) = 42);; P7 := SylowSubgroup(N7, 7);;
P("x.grp.solvable.schur-zassenhaus.10: line Y: G = C7 x S3 x C5, |N| ", Size(N7), " N = C7 x S3 ", StructureDescription(N7), " index ", Index(G7, N7), " P normal in G ", IsNormal(G7, P7),
  " Z(P) = P ", Centre(P7) = P7, " N/Z ", StructureDescription(N7/P7), " abelian ", IsAbelian(N7/P7));
cnt := [0,0,0];; tot := 0;; for n in [2..36] do if not IsPrimePowerInt(n) then for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  if Size(N) > 1 and Size(N) < n and Gcd(Size(N), n/Size(N)) = 1 then m := n/Size(N);
    for C in ConjugacyClassesSubgroups(G) do H := Representative(C); if Size(H) = m and not (Size(Intersection(H, N)) = 1 and Size(ClosureGroup(N, H)) = n) then cnt[1] := cnt[1]+1; fi; od;
    if IsAbelian(N) then tot := tot+1; cc := ComplementClassesRepresentatives(G, N);
      if Length(cc) <> 1 then cnt[2] := cnt[2]+1; elif Size(ConjugacyClassSubgroups(G, cc[1])) <> Index(N, Normalizer(N, cc[1])) then cnt[3] := cnt[3]+1; fi; fi; fi; od; od; fi; od;
P("grp.solvable.complement-of-normal-hall-subgroup-by-order / grp.solvable.schur-zassenhaus-abelian-case: groups of non-prime-power order 2..36: subgroups of order m that are not complements ", cnt[1],
  "; abelian normal Hall N (", tot, "): not exactly one class of complements ", cnt[2], ", complements not all N-conjugate ", cnt[3]);
TM("end-07");
P("\n===== 08-hall-theorems.md");
Aff := function(p, u, v) return PermList(List([0..p-1], z -> ((u*z+v) mod p)+1)); end;
AffG := p -> Group(Aff(p, PrimitiveRootMod(p), 0), Aff(p, 1, 1));
PiPart := function(n, pi) return Product(Filtered(Factors(n), q -> q in pi)); end;
Subsets := G -> Combinations(Set(Factors(Size(G))));
HallClasses := function(G, pi) local d; d := PiPart(Size(G), pi); return Filtered(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = d); end;
HallCount := function(G, pi) return [Sum(HallClasses(G, pi), Size), Length(HallClasses(G, pi))]; end;
HallTable := G -> List(Subsets(G), pi -> [pi, PiPart(Size(G), pi), HallCount(G, pi)]);
D15 := DihedralGroup(IsPermGroup, 30);; r := First(AsList(D15), x -> Order(x) = 15);; s := First(AsList(D15), x -> Order(x) = 2);;
A4 := AlternatingGroup(4);; A4C5 := DirectProduct(A4, CyclicGroup(IsPermGroup, 5));; A5 := AlternatingGroup(5);;
Hi := i -> Group(r^5, LP([r^i, s]));;
P("grp.solvable.pair-hall-subgroups-of-d15-and-a4xc5: d coprime to 30/d: ", Filtered(DivisorsInt(30), d -> Gcd(d, 30/d) = 1), " D15 [pi, order, [number, classes]] ", HallTable(D15),
  " order-6 ones are H_i ", Set(Concatenation(List(HallClasses(D15, [2,3]), AsList))) = Set(List([0..4], Hi)), " r H_i r^-1 = H_{i+2} ", ForAll([0..4], i -> Group(List(GeneratorsOfGroup(Hi(i)), x -> LP([r, x, r^-1]))) = Hi(i+2)));
P("  A4xC5: d coprime to 60/d: ", Filtered(DivisorsInt(60), d -> Gcd(d, 60/d) = 1), " [pi, order, [number, classes]] ", HallTable(A4C5), "; A5 ", HallTable(A5));
G := AffG(7);; T := Group(Aff(7,1,1));;
P("grp.solvable.eg-hall-subgroups-of-affine-group-of-order-42: powers of 3 mod 7 ", List([1..6], k -> 3^k mod 7), " [pi, order, [number, classes]] ", HallTable(G),
  " order 6 = point stabilisers ", Set(Concatenation(List(HallClasses(G, [2,3]), AsList))) = Set(List([1..7], c -> Stabilizer(G, c))), " self-normalising ", Normalizer(G, Stabilizer(G,1)) = Stabilizer(G,1),
  " order 2 generated by x->-x+b ", ForAll(Concatenation(List(HallClasses(G, [2]), AsList)), H -> ForAny([0..6], b -> H = Group(Aff(7,6,b)))),
  " order 3 elements have a in {2,4}: ", Set(List(Filtered(Cartesian([1..6],[0..6]), q -> Order(Aff(7,q[1],q[2])) = 3), q -> q[1])),
  " order 14 = {±x+b} ", Concatenation(List(HallClasses(G, [2,7]), AsList))[1] = Group(Aff(7,6,0), Aff(7,1,1)), " order 21 = {a in 1,2,4} ", Concatenation(List(HallClasses(G, [3,7]), AsList))[1] = Group(Aff(7,2,0), Aff(7,1,1)),
  " fixed point c=b(1-a)^-1 ", ForAll(Cartesian([2..6],[0..6]), q -> Filtered([0..6], z -> (q[1]*z+q[2]) mod 7 = z) = [(q[2]*((1-q[1])^-1 mod 7)) mod 7]),
  " P2P3 = G_0 ", Size(ClosureGroup(Group(Aff(7,6,0)), Group(Aff(7,2,0)))) = 6 and ClosureGroup(Group(Aff(7,6,0)), Group(Aff(7,2,0))) = Stabilizer(G, 1), " |P2P7| ", Size(ClosureGroup(Group(Aff(7,6,0)), T)), " |P3P7| ", Size(ClosureGroup(Group(Aff(7,2,0)), T)));
P("grp.solvable.eg-hall-subgroups-of-a5: element orders ", Collected(List(AsList(A5), Order)), " order-12 subgroups = point stabilisers ", Set(Concatenation(List(HallClasses(A5, [2,3]), AsList))) = Set(List([1..5], i -> Stabilizer(A5, i))),
  " subgroups of order 15, 20: ", [HallCount(A5, [3,5]), HallCount(A5, [2,5])], " |N(P5)| ", Size(Normalizer(A5, SylowSubgroup(A5,5))), " Sylow counts 2,3,5: ", List([[2],[3],[5]], pi -> HallCount(A5, pi)));
S2 := Group(s);; S3 := Group(r^5);; S5 := Group(r^3);;
SylowSystems := function(G) local ps, fams, res;
  ps := Set(Factors(Size(G)));
  fams := List(ps, p -> AsList(ConjugacyClassSubgroups(G, SylowSubgroup(G, p))));
  res := Filtered(Cartesian(fams), sys -> ForAll(Combinations([1..Length(ps)], 2), c -> Size(ClosureGroup(sys[c[1]], sys[c[2]])) = Size(sys[c[1]])*Size(sys[c[2]])));
  return res; end;
SysStab := function(G, sy) return Intersection(List(sy, S -> Normalizer(G, S))); end;
P("grp.solvable.eg-sylow-system-of-d15: |S2S3|,|S2S5|,|S3S5| ", [Size(ClosureGroup(S2,S3)), Size(ClosureGroup(S2,S5)), Size(ClosureGroup(S3,S5))], " S3S5 = <r> ", ClosureGroup(S3,S5) = Group(r),
  " H3 cap H5 = S2 ", Intersection(ClosureGroup(S2,S5), ClosureGroup(S2,S3)) = S2, " H2 cap H5 = S3 ", Intersection(ClosureGroup(S3,S5), ClosureGroup(S2,S3)) = S3, " H2 cap H3 = S5 ", Intersection(ClosureGroup(S3,S5), ClosureGroup(S2,S5)) = S5,
  " #Sylow systems ", Length(SylowSystems(D15)), " stabiliser of [S2,S3,S5] ", SysStab(D15, [S2,S3,S5]) = S2);
first := 0;; for n in [1..60] do for G in AllSmallGroups(n) do if first = 0 and ForAny(Subsets(G), pi -> Length(HallClasses(G, pi)) = 0) then first := [n, SD(G)]; fi; od; od;
P("grp.solvable.false-hall-subgroups-exist-in-every-group: least order with a missing Hall subgroup (sweep 1..60) ", first);
GL32 := GL(3,2);; F := GF(2);; vecs := Filtered(Elements(F^3), x -> not IsZero(x));;
planes := Set(List(Combinations(vecs, 2), c -> Set(Concatenation([0*c[1]], [c[1], c[2], c[1]+c[2]]))));;
hc := HallClasses(GL32, [2,3]);;
vstab := v -> Group(Filtered(AsList(GL32), A -> A*v = v));; # column action: A v (v as column) 
pstab := W -> Group(Filtered(AsList(GL32), A -> Set(List(W, w -> A*w)) = W));;
VS := Set(List(vecs, vstab));; PS := Set(List(planes, pstab));;
P("grp.solvable.false-hall-subgroups-conjugate-in-every-group: |GL(3,2)| ", Size(GL32), " #planes ", Length(planes), " Hall {2,3} classes sizes ", List(hc, Size), " 7 vector stabilisers distinct ", Length(VS), " 7 plane stabilisers distinct ", Length(PS),
  " all order-24 subgroups are these 14 ", Set(Concatenation(List(hc, AsList))) = Union(VS, PS), " the two classes are vectors / planes ", Set(List(hc, C -> Set(AsList(C)))) = Set([VS, PS]),
  " orbit sizes of G_v on planes ", Collected(List(Orbits(vstab(vecs[1]), planes, function(W, A) return Set(List(W, w -> A*w)); end), Length)));
x := (1,2,3);; y := (1,2)(4,5);; K := Group(x, y);;
P("grp.solvable.false-pi-subgroup-lies-in-hall-subgroup-in-every-group: y x y^-1 = x^-1 ", LP([y, x, y^-1]) = x^-1, " |K| ", Size(K), " fixed points of K ", Filtered([1..5], i -> ForAll(GeneratorsOfGroup(K), g -> i^g = i)),
  " K in some point stabiliser ", ForAny([1..5], i -> IsSubgroup(Stabilizer(A5, i), K)), " A4 subgroups of order 6 ", Number(AllSubgroups(A4), H -> Size(H) = 6), " K maximal among {2,3}-subgroups ", ForAll(AllSubgroups(A5), L -> not (IsSubgroup(L, K) and Size(L) > 6 and Size(L) in [12, 24])));
first := 0;; for n in [1..12] do for G in AllSmallGroups(n) do if first = 0 and IsSolvable(G) and ForAny(DivisorsInt(n), d -> not ForAny(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = d)) then first := [n, SD(G)]; fi; od; od;
P("grp.solvable.false-solvable-has-subgroup-of-every-order: A4 subgroup orders ", Set(List(AllSubgroups(A4), Size)), " smallest solvable witness (1..12) ", first);
P("grp.solvable.false-one-p-complement-implies-solvable: A5 p-complements for p=2,3,5: ", List([2,3,5], p -> HallCount(A5, Difference([2,3,5], [p]))[1]), " GL(3,2) for p=2,3,7: ", List([2,3,7], p -> HallCount(GL32, Difference([2,3,7], [p]))), " solvable ", IsSolvable(GL32));
S3g := SymmetricGroup(3);;
P("grp.solvable.false-intersection-with-subgroup-is-hall: |<(1,2)> cap <(1,3)>| ", Size(Intersection(Group((1,2)), Group((1,3)))), " |HK| as a set ", Length(Set(Concatenation(List(AsList(Group((1,2))), a -> List(AsList(Group((1,3))), b -> LP([a,b])))))));
# order-336 group: diag(A, A^-T) and the swap, in GL(6,2); column-vector convention: A e1 = e1 means first column = e1
Emb := A -> DirectSumMat(A, TransposedMat(A)^-1);;
sw := NullMat(6,6,F);; for i in [1..3] do sw[i][i+3] := One(F); sw[i+3][i] := One(F); od;
NN := Group(List(GeneratorsOfGroup(GL32), Emb));; G336 := ClosureGroup(NN, sw);;
e1 := [1,0,0]*One(F);;
HH := Group(List(Filtered(AsList(GL32), A -> A*e1 = e1), Emb));;
P("grp.solvable.false-hall-frattini-without-solvability: |G| ", Size(G336), " N normal ", IsNormal(G336, NN), " |H| ", Size(HH), " t (A,0) t^-1 = (tau A,0) ", ForAll(GeneratorsOfGroup(GL32), A -> sw*Emb(A)*sw^-1 = Emb(TransposedMat(A)^-1)),
  " N_G(H) = H ", Normalizer(G336, HH) = HH, " |N N_G(H)| ", Size(ClosureGroup(NN, Normalizer(G336, HH))), " tHt^-1 conjugate to H in N ", IsConjugate(NN, HH, HH^sw),
  " tHt^-1 = {Y : first row (1,0,0)} ", Set(List(AsList(HH^sw), M -> M{[1..3]}{[1..3]})) = Set(Filtered(AsList(GL32), Y -> Y[1] = e1)));
S4 := SymmetricGroup(4);;
P("x.grp.solvable.hall-theorems.01: S4 [pi, order, [number, classes]] ", HallTable(S4), " Hall subgroups among orders 4,6,12: ", Filtered([4,6,12], d -> Gcd(d, 24/d) = 1));
P("x.grp.solvable.hall-theorems.02: D15 ", List(HallTable(D15), t -> [t[1], t[2], t[3][1]]), " A4xC5 ", List(HallTable(A4C5), t -> [t[1], t[2], t[3][1]]), " A5 ", List(HallTable(A5), t -> [t[1], t[2], t[3][1]]),
  " number divides index whenever one class: ", ForAll([D15, A4C5, A5], G -> ForAll(Subsets(G), pi -> Length(HallClasses(G, pi)) <> 1 or (Size(G)/PiPart(Size(G), pi)) mod HallCount(G, pi)[1] = 0)));
cnt := [0,0,0,0];; for n in [1..48] do for G in AllSmallGroups(n) do cl := List(ConjugacyClassesSubgroups(G), Representative);
  for pi in Subsets(G) do for H in Filtered(cl, H -> Size(H) = PiPart(n, pi)) do for K in cl do
    if IsSubgroup(K, H) and Size(K) / Size(H) <> Size(K)/PiPart(Size(K), pi) then cnt[1] := cnt[1]+1; fi;
    if IsSolvable(G) and not ForAny(RightTransversal(G, Normalizer(G, H)), g -> Size(Intersection(H^g, K)) = PiPart(Size(K), pi)) then cnt[2] := cnt[2]+1; fi;
    if Gcd(Size(K), n/Size(K)) = 1 then sig := Set(Factors(Size(K))); for L in Filtered(cl, L -> IsSubgroup(K, L) and Size(L) = PiPart(Size(K), pi)) do if Gcd(Size(L), n/Size(L)) <> 1 then cnt[3] := cnt[3]+1; fi; od; fi;
  od; od; od; od; od;
x1 := Group((1,2)(3,4),(1,3)(2,4));; x2 := Group((1,2),(3,4));;
P("x.grp.solvable.hall-theorems.03: sweep groups <=48, Hall H: (b) failures ", cnt[1], " (d) failures in solvable groups (K up to conjugacy) ", cnt[2], " (c) failures (K Hall, L Hall pi-subgroup of K up to G-conjugacy) ", cnt[3],
  " (e) V4, <(1,2),(3,4)> conjugate in S4 ", IsConjugate(S4, x1, x2), " (f) D15 Hall orders 6,10,15 exist ", List([6,10,15], d -> ForAny(ConjugacyClassesSubgroups(D15), C -> Size(Representative(C)) = d)));
S2a := Group((1,2),(3,4),(1,3)(2,4));; S3a := Group((1,2,3));;
P("x.grp.solvable.hall-theorems.07: #Sylow systems S4 ", Length(SylowSystems(S4)), " A4 ", Length(SylowSystems(A4)), " D15 ", Length(SylowSystems(D15)),
  " S4 S2 as listed ", Set(AsList(S2a)) = Set([(), (1,2), (3,4), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3), (1,3,2,4), (1,4,2,3)]), " |S2a| ", Size(S2a), " stab of (S2a,S3a) ", SysStab(S4, [S2a, S3a]), " N(S3a) = Stab(4) ", Normalizer(S4, S3a) = Stabilizer(S4,4),
  " A4 stab of (V4,<(1,2,3)>) ", SysStab(A4, [x1, S3a]) = S3a, " systems = index of stabiliser for all three groups ", ForAll([S4, A4, D15], G -> ForAll(SylowSystems(G), sys -> Index(G, SysStab(G, sys)) = Length(SylowSystems(G)))));
P("x.grp.solvable.hall-theorems.08: groups of order 30: [structure, #subgroups of order 10] ", List(AllSmallGroups(30), G -> [SD(G), Sum(Filtered(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = 10), Size)]));
P("x.grp.solvable.hall-theorems.09: groups of order 60 not A5: [structure, has element of order 15, has subgroup of order 20] ", List(Filtered(AllSmallGroups(60), G -> IsSolvable(G)), G -> [IdGroup(G)[2], 15 in List(AsList(G), Order) and ForAny(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = 20)]),
  " A5: ", [15 in List(AsList(A5), Order), ForAny(ConjugacyClassesSubgroups(A5), C -> Size(Representative(C)) = 20)]);
P("x.grp.solvable.hall-theorems.10: GL(3,2) #subgroups of order 7 ", HallCount(GL32, [7])[1], " |N(P7)| ", Size(Normalizer(GL32, SylowSubgroup(GL32, 7))), " p-complements [number, classes] p=2: ", HallCount(GL32, [3,7]), " p=3: ", HallCount(GL32, [2,7]), " p=7: ", HallCount(GL32, [2,3]));
S3s := SymmetricGroup(3);;
P("x.grp.solvable.hall-theorems.11: S3, M=A3 only minimal normal ", List(MinimalNormalSubgroups(S3s), Size), " H=<(1,2)>, K=<(1,3)>: HM=KM=S3 ", Size(ClosureGroup(Group((1,2)), AlternatingGroup(3))) = 6 and Size(ClosureGroup(Group((1,3)), AlternatingGroup(3))) = 6, " H<>K ", Group((1,2)) <> Group((1,3)));
P("x.grp.solvable.hall-theorems.12: S4 n_2, n_3 ", HallCount(S4,[2])[1], " ", HallCount(S4,[3])[1], "; groups of order p^a q^b (a,b>=1) up to 200 without a normal Sylow subgroup: ",
  Number(Filtered([2..200], n -> Length(Set(Factors(n))) = 2), n -> ForAny(AllSmallGroups(n), G -> not ForAny(Set(Factors(n)), p -> IsNormal(G, SylowSubgroup(G, p))))) > 0);
for n in [15, 21, 45, 4, 6, 8, 10, 12, 18, 20, 30] do Dn := DihedralGroup(IsPermGroup, 2*n);
  tbl := List(Subsets(Dn), pi -> [pi, HallCount(Dn, pi)[1], HallCount(Dn, pi)[2], Number(Factors(n), q -> false) + (function() if 2 in pi then return n/PiPart(n, pi); else return 1; fi; end)()]);
  P("x.grp.solvable.hall-theorems.16: D", n, " [pi, number, classes, formula] ", tbl, " all match ", ForAll(tbl, t -> t[2] = t[4]), " self-normalising when 2 in pi ", ForAll(Filtered(Subsets(Dn), pi -> 2 in pi), pi -> ForAll(HallClasses(Dn, pi), C -> Normalizer(Dn, Representative(C)) = Representative(C))));
od;
cnt := 0;; tot := 0;; for n in [60, 120] do for G in AllSmallGroups(n, IsSolvableGroup, false) do for N in Filtered(NormalSubgroups(G), N -> IsSolvable(N)) do
  hom := NaturalHomomorphismByNormalSubgroup(G, N); Q := Image(hom);
  for pi in Combinations(Set(Factors(n))) do if Size(Q) = 1 or ForAny(ConjugacyClassesSubgroups(Q), C -> Size(Representative(C)) = PiPart(Size(Q), pi)) then tot := tot+1;
    if not ForAny(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = PiPart(n, pi)) then cnt := cnt+1; fi; fi; od; od; od; od;
P("x.grp.solvable.hall-theorems.18: non-solvable groups of order 60 and 120, solvable N normal, G/N has a Hall pi-subgroup but G has none: ", cnt, " of ", tot, " cases; A5, pi={3,5}: ", HallCount(A5, [3,5]));
cnt := [0,0,0,0];; for n in [2..48] do for G in AllSmallGroups(n, IsSolvableGroup, true) do cl := List(ConjugacyClassesSubgroups(G), Representative);
  for pi in Subsets(G) do hc := Filtered(cl, H -> Size(H) = PiPart(n, pi)); if Length(hc) <> 1 then cnt[1] := cnt[1]+1; fi;
    if Length(hc) = 1 then H := hc[1]; for K in Filtered(cl, K -> Set(Factors(Size(K))) = Intersection(Set(Factors(Size(K))), pi) or Size(K) = 1) do if not ForAny(RightTransversal(G, Normalizer(G, H)), g -> IsSubgroup(H^g, K)) then cnt[2] := cnt[2]+1; fi; od; fi; od;
  sys := SylowSystems(G); if Length(sys) = 0 or ForAny(sys, ss -> Index(G, SysStab(G, ss)) <> Length(sys)) then cnt[3] := cnt[3]+1; fi;
od; od;
P("grp.solvable.hall-existence / grp.solvable.hall-containment / grp.solvable.sylow-systems-exist: solvable groups of order 2..48: Hall pi-subgroups not exactly one class ", cnt[1], ", pi-subgroup in no Hall pi-subgroup ", cnt[2], ", Sylow systems missing or not one orbit ", cnt[3]);
cnt := 0;; for n in [2..36] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do cln := List(ConjugacyClassesSubgroups(N), Representative);
  for pi in Combinations(Set(Factors(Size(N)))) do for H in Filtered(cln, H -> Size(H) = PiPart(Size(N), pi)) do if Size(ClosureGroup(N, Normalizer(G, H))) <> n then cnt := cnt+1; fi; od; od; od; od; od;
P("grp.solvable.hall-frattini-argument: failures G = N N_G(H), groups of order <=36 (all solvable): ", cnt);
res := [];; for n in [60, 120, 168, 180] do for G in AllSmallGroups(n, IsSolvableGroup, false) do Add(res, [n, IdGroup(G)[2], Filtered(Set(Factors(n)), p -> HallCount(G, Difference(Set(Factors(n)), [p]))[1] = 0)]); od; od;
cnt := 0;; for n in [1..60] do for G in AllSmallGroups(n, IsSolvableGroup, true) do if ForAny(Set(Factors(n)), p -> HallCount(G, Difference(Set(Factors(n)), [p]))[1] = 0) then cnt := cnt+1; fi; od; od;
P("grp.solvable.hall-converse / grp.solvable.hall-subgroups-from-p-complements: non-solvable groups of order 60,120,168,180 with the primes lacking a p-complement: ", res, "; solvable groups <=60 lacking some p-complement: ", cnt);
# --- added: lesson 08
cnt := 0;; tot := 0;; for n in [2..48] do ps := Set(Factors(n)); if Length(ps) >= 2 then for G in AllSmallGroups(n, IsSolvableGroup, true) do
  for p in ps do for q in Filtered(ps, q -> q > p) do Hp := HallSubgroup(G, Difference(ps, [p])); Hq := HallSubgroup(G, Difference(ps, [q])); tot := tot+1;
    if Index(G, Intersection(Hp, Hq)) <> PiPart(n, [p]) * PiPart(n, [q]) then cnt := cnt+1; fi; od; od; od; fi; od;
P("x.grp.solvable.hall-theorems.05: solvable groups of order 2..48, pairs p<q: [G : H_p cap H_q] <> n_p n_q in ", cnt, " of ", tot);
S4 := SymmetricGroup(4);;
P("x.grp.solvable.hall-theorems.06: line B: N = A4, H = <(1,2,3)> Hall {3}-subgroup of N ", Size(AlternatingGroup(4)) / Size(Group((1,2,3))) = 4, " normal in S4 ", IsNormal(S4, Group((1,2,3))),
  " G = N N_G(H) ", Size(ClosureGroup(AlternatingGroup(4), Normalizer(S4, Group((1,2,3))))) = 24);
TM("end-08");
P("\n===== 09-supersolvable-groups.md");
Aff := function(p, u, v) return PermList(List([0..p-1], z -> ((u*z+v) mod p)+1)); end;
SS := IsSupersolvableGroup;;
ChiefSeriesAll := function(G) local ns, ext;
  ns := NormalSubgroups(G);
  ext := function(c) local top, cands, res, N;
    top := c[Length(c)]; if Size(top) = 1 then return [c]; fi;
    cands := Filtered(ns, N -> Size(N) < Size(top) and IsSubgroup(top, N) and not ForAny(ns, L -> Size(L) > Size(N) and Size(L) < Size(top) and IsSubgroup(top, L) and IsSubgroup(L, N)));
    res := []; for N in cands do Append(res, ext(Concatenation(c, [N]))); od; return res; end;
  return ext([G]); end;
BottomUp := cs -> Reversed(List([1..Length(cs)-1], k -> Index(cs[k], cs[k+1])));
MaxSubs := G -> List(ConjugacyClassesMaximalSubgroups(G), Representative);
r := (1,2,3,4,5,6);; s := (2,6)(3,5);; D6 := Group(r, s);;
G21 := Group(Aff(7,2,0), Aff(7,1,1));; T := Group(Aff(7,1,1));; A4 := AlternatingGroup(4);; S4 := SymmetricGroup(4);;
P("grp.solvable.pair-normal-chains-in-d6-and-c7-c3: D6: <r^2>,<r>,<r^3> normal ", List([Group(r^2), Group(r), Group(r^3)], H -> IsNormal(D6, H)), " Z(D6)=<r^3> ", Centre(D6) = Group(r^3),
  " chief series bottom-up factor orders ", List(ChiefSeriesAll(D6), BottomUp), " r<s,r^3>r^-1 = <r^2 s,r^3> ", Group(LP([r,s,r^-1]), r^3) = Group(LP([r^2,s]), r^3), " <s,r^3> Sylow 2 normal ", IsNormal(D6, Group(s, r^3)));
P("  order 21: |G| ", Size(G21), " normal subgroup orders ", List(NormalSubgroups(G21), Size), " #subgroups of order 3 ", Number(AllSubgroups(G21), H -> Size(H) = 3), " = point stabilisers ", Set(Filtered(AllSubgroups(G21), H -> Size(H) = 3)) = Set(List([1..7], c -> Stabilizer(G21, c))),
  " chief series ", List(ChiefSeriesAll(G21), BottomUp), "; A4 chief series ", List(ChiefSeriesAll(A4), BottomUp));
cnt := [0,0,0,0,0,0,0,0];; tot := 0;;
for n in [2..48] do for G in AllSmallGroups(n, IsSolvableGroup, true) do
  ss := SS(G); cs := ChiefSeries(G); primef := ForAll([1..Length(cs)-1], k -> IsPrimeInt(Index(cs[k], cs[k+1])));
  if ss <> primef then cnt[1] := cnt[1]+1; fi;
  if ss <> ForAll(MaxSubs(G), M -> IsPrimeInt(Index(G, M))) then cnt[2] := cnt[2]+1; fi;
  if ss then tot := tot+1; ps := Reversed(Set(Factors(n)));
    if not IsNormal(G, SylowSubgroup(G, ps[1])) then cnt[3] := cnt[3]+1; fi;
    if not ForAll([1..Length(ps)], j -> ForAny(NormalSubgroups(G), N -> Size(N) = Product(List(ps{[1..j]}, p -> p^Number(Factors(n), q -> q = p))))) then cnt[4] := cnt[4]+1; fi;
    if not ForAny(NormalSubgroups(G), N -> Index(G, N) = ps[Length(ps)]) then cnt[5] := cnt[5]+1; fi;
    if not ForAll(DivisorsInt(n), d -> ForAny(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = d)) then cnt[6] := cnt[6]+1; fi;
    if not IsNilpotentGroup(DerivedSubgroup(G)) then cnt[7] := cnt[7]+1; fi;
    if ForAny(NormalSubgroups(G), N -> Size(N) > 1 and not IsSubgroup(N, DerivedSubgroup(G)) and false) then cnt[8] := cnt[8]+1; fi;
  fi;
  if IsPrimePowerInt(n) and not ss then cnt[8] := cnt[8]+1; fi;
od; od;
P("grp.solvable.supersolvable-chief-factors / grp.solvable.supersolvable-maximal-subgroups-prime-index / grp.solvable.huppert-converse / grp.solvable.supersolvable-sylow-tower / grp.solvable.supersolvable-subgroups-of-every-order / grp.solvable.supersolvable-derived-subgroup / grp.solvable.p-groups-supersolvable: solvable groups of order 2..48 (", tot, " supersolvable): SS <> prime chief factors ", cnt[1],
  ", SS <> all maximal of prime index ", cnt[2], ", largest-prime Sylow not normal ", cnt[3], ", tower normal subgroups missing ", cnt[4], ", no normal subgroup of index smallest prime ", cnt[5], ", a divisor without subgroup ", cnt[6], ", G' not nilpotent ", cnt[7], ", non-SS p-group ", cnt[8]);
cnt := [0,0,0];; for n in [2..32] do for G in AllSmallGroups(n, IsSupersolvableGroup, true) do
  for H in List(ConjugacyClassesSubgroups(G), Representative) do if not SS(H) then cnt[1] := cnt[1]+1; fi; od;
  for N in NormalSubgroups(G) do if not SS(G/N) then cnt[2] := cnt[2]+1; fi; od;
  for cs in [ChiefSeries(G)] do for k in [1..Length(cs)-1] do C := Filtered(AsList(G), g -> ForAll(GeneratorsOfGroup(cs[k]), h -> GComm(g, h) in cs[k+1]));
    if not IsSubgroup(Group(C), DerivedSubgroup(G)) or (Index(cs[k], cs[k+1]) - 1) mod (n / Length(C)) <> 0 then cnt[3] := cnt[3]+1; fi; od; od;
od; od;
P("grp.solvable.supersolvable-closure / grp.solvable.supersolvable-derived-subgroup: supersolvable groups 2..32: non-SS subgroup ", cnt[1], ", non-SS quotient ", cnt[2], ", G' not in chief-factor centraliser or [G:C] not dividing p-1 ", cnt[3]);
cnt := 0;; for n in [2..48] do for G in AllSmallGroups(n) do for N in Filtered(NormalSubgroups(G), N -> IsCyclic(N)) do if SS(G/N) and not SS(G) then cnt := cnt+1; fi; od; od; od;
P("  closure part 4: cyclic normal N with G/N SS but G not SS, groups 2..48: ", cnt);
P("grp.solvable.eg-dihedral-groups-supersolvable: D_n SS for n=3..30 ", ForAll([3..30], n -> SS(DihedralGroup(2*n))), " largest-prime Sylow normal ", ForAll([3..30], function(n) local D; D := DihedralGroup(2*n); return IsNormal(D, SylowSubgroup(D, Maximum(Factors(2*n)))); end),
  " S3 #Sylow 2 ", Number(AllSubgroups(SymmetricGroup(3)), H -> Size(H) = 2));
Dr := function(n) local G, rr; G := DihedralGroup(IsPermGroup, 2*n); rr := First(AsList(G), x -> Order(x) = n and n > 2); return ForAll(AllSubgroups(Group(rr)), H -> IsNormal(G, H)); end;;
P("  every subgroup of R is normal in D_n, n=3..20: ", ForAll([3..20], Dr));
first := 0;; for n in [1..23] do for G in AllSmallGroups(n) do if first = 0 and not SS(G) then first := [n, SD(G)]; fi; od; od;
P("grp.solvable.eg-a4-not-supersolvable: SS ", SS(A4), " solvable ", IsSolvable(A4), " normal subgroups ", List(NormalSubgroups(A4), Size), " subgroups of order 6 ", Number(AllSubgroups(A4), H -> Size(H) = 6),
  " maximal [index, size] ", Collected(List(Concatenation(List(ConjugacyClassesMaximalSubgroups(A4), AsList)), M -> [Index(A4, M), Size(M)])), " n_3 ", Number(AllSubgroups(A4), H -> Size(H) = 3), " smallest non-SS group ", first);
P("grp.solvable.eg-s4-has-subgroups-of-every-order: divisors with a subgroup ", Filtered(DivisorsInt(24), d -> ForAny(AllSubgroups(S4), H -> Size(H) = d)), " Stab(4) order ", Size(Stabilizer(S4,4)), " <(1,2,3,4),(1,3)> ", SD(Group((1,2,3,4),(1,3))),
  " #subgroups ", Length(AllSubgroups(S4)), " chief series ", List(ChiefSeriesAll(S4), BottomUp), " SS ", SS(S4));
V := Group((1,2)(3,4),(1,3)(2,4));;
P("grp.solvable.false-supersolvable-closed-under-extensions: V4 SS ", SS(V), " A4/V4 cyclic ", IsCyclic(A4/V), " A4 SS ", SS(A4), " (1,2,3)<(1,2)(3,4)>(1,2,3)^-1 = ", LP([(1,2,3), (1,2)(3,4), (1,2,3)^-1]));
first := 0;; for n in [1..30] do for G in AllSmallGroups(n) do if first = 0 and ForAny(NormalSubgroups(G), N -> SS(N) and SS(G/N)) and not SS(G) then first := [n, SD(G)]; fi; od; od;
P("  smallest G with SS normal N, SS G/N, G not SS (1..30): ", first);
P("grp.solvable.false-cyclic-subnormal-series-is-supersolvable: <(1,2)(3,4)> normal in V4 ", IsNormal(V, Group((1,2)(3,4))), " in A4 ", IsNormal(A4, Group((1,2)(3,4))));
C2A4 := DirectProduct(CyclicGroup(IsPermGroup, 2), A4);;
first := 0;; for n in [1..24] do for G in AllSmallGroups(n) do if first = 0 and not SS(G) and ForAll(DivisorsInt(n), d -> ForAny(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = d)) then first := [n, SD(G)]; fi; od; od;
P("grp.solvable.false-subgroups-of-every-order-implies-supersolvable: C2xA4 divisors with a subgroup ", Filtered(DivisorsInt(24), d -> ForAny(ConjugacyClassesSubgroups(C2A4), C -> Size(Representative(C)) = d)), " SS ", SS(C2A4), " smallest witness (1..24) ", first,
  " all witnesses of order 24 ", List(Filtered(AllSmallGroups(24), G -> not SS(G) and ForAll(DivisorsInt(24), d -> ForAny(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = d))), SD));
first := 0;; for n in [1..6] do for G in AllSmallGroups(n) do if first = 0 and SS(G) and n > 1 and not IsNormal(G, SylowSubgroup(G, Minimum(Factors(n)))) then first := [n, SD(G)]; fi; od; od;
P("grp.solvable.false-sylow-for-smallest-prime-is-normal: S3 SS ", SS(SymmetricGroup(3)), " smallest witness ", first);
G := SL(2,3);;
first := 0;; for n in [1..24] do for G2 in AllSmallGroups(n) do if first = 0 and not SS(G2) and ForAll(MinimalNormalSubgroups(G2), N -> IsPrimeInt(Size(N))) then first := [n, SD(G2)]; fi; od; od;
P("grp.solvable.false-minimal-normal-prime-order-implies-supersolvable: SL(2,3) normal subgroup orders ", List(NormalSubgroups(G), Size), " minimal normal ", List(MinimalNormalSubgroups(G), Size), " chief series ", List(ChiefSeriesAll(G), BottomUp), " SS ", SS(G), " smallest witness (1..24) ", first);
first := 0;; for n in [1..6] do for G2 in AllSmallGroups(n) do if first = 0 and SS(G2) and not ForAll(DivisorsInt(n), d -> ForAny(NormalSubgroups(G2), N -> Size(N) = d)) then first := [n, SD(G2)]; fi; od; od;
P("grp.solvable.false-supersolvable-has-normal-subgroup-of-every-order: S3 normal orders ", List(NormalSubgroups(SymmetricGroup(3)), Size), " smallest witness ", first);
cnt := 0;; for cs in ChiefSeriesAll(A4) do for k in [1..Length(cs)-1] do if not ForAll(AsList(DerivedSubgroup(A4)), g -> ForAll(AsList(cs[k]), h -> LComm(g, h) in cs[k+1])) then cnt := cnt+1; fi; od; od;
first := 0;; for n in [1..12] do for G2 in AllSmallGroups(n) do if first = 0 and not SS(G2) then ok := true; for cs in [ChiefSeries(G2)] do for k in [1..Length(cs)-1] do if not ForAll(AsList(DerivedSubgroup(G2)), g -> ForAll(AsList(cs[k]), h -> GComm(g, h) in cs[k+1])) then ok := false; fi; od; od; if ok then first := [n, SD(G2)]; fi; fi; od; od;
P("grp.solvable.false-converse-of-derived-subgroup-theorem: A4' = V4 ", DerivedSubgroup(A4) = V, " chief factors not centralised by A4' ", cnt, " smallest witness ", first, " (1,2,3) permutes involutions of V4 cyclically ", List([(1,2)(3,4),(1,3)(2,4),(1,4)(2,3)], u -> LP([(1,2,3), u, (1,2,3)^-1])));
first := 0;; for n in [2..12] do for G2 in AllSmallGroups(n) do if first = 0 and IsSolvable(G2) and not IsNormal(G2, SylowSubgroup(G2, Maximum(Factors(n)))) then first := [n, SD(G2)]; fi; od; od;
P("grp.solvable.false-largest-prime-sylow-normal-in-solvable-group: n_3(A4), n_3(S4) ", [Number(AllSubgroups(A4), H -> Size(H) = 3), Number(AllSubgroups(S4), H -> Size(H) = 3)], " smallest witness ", first, " |Aut(V4)| ", Size(AutomorphismGroup(V)));
Q8 := QuaternionGroup(IsPermGroup, 8);; S3C3 := DirectProduct(SymmetricGroup(3), CyclicGroup(IsPermGroup, 3));;
P("x.grp.solvable.supersolvable-groups.01: SS of Q8, S3xC3, C2xA4: ", [SS(Q8), SS(S3C3), SS(C2A4)], " chief factor orders Q8 ", List(ChiefSeriesAll(Q8), BottomUp), " S3xC3 ", Set(List(ChiefSeriesAll(S3C3), BottomUp)), " C2xA4 ", Set(List(ChiefSeriesAll(C2A4), BottomUp)));
cnt := [0,0,0];; for p in Primes{[1..6]} do for q in Primes{[1..6]} do
  for G2 in AllSmallGroups(p*q) do if not SS(G2) then cnt[1] := cnt[1]+1; fi; od;
  if p <> q and p^2*q <= 2000 then for G2 in AllSmallGroups(p^2*q) do
    if ForAny([p, q], t -> IsNormal(G2, SylowSubgroup(G2, t)) and IsCyclic(SylowSubgroup(G2, t))) and not SS(G2) then cnt[2] := cnt[2]+1; fi;
    if not SS(G2) then cnt[3] := cnt[3]+1; fi; od; fi; od; od;
P("x.grp.solvable.supersolvable-groups.03: primes up to 13: (a) non-SS groups of order pq ", cnt[1], " (b) failures ", cnt[2], " (c) non-SS groups of order p^2 q (exist) ", cnt[3], " A4 V4 normal ", IsNormal(A4, V));
cs4 := ChiefSeriesAll(D6);;
P("x.grp.solvable.supersolvable-groups.04: D6 #chief series ", Length(cs4), " [orders of terms, bottom-up factors] ", List(cs4, cs -> [List(cs, Size), BottomUp(cs)]), " non-increasing bottom-up ", Number(cs4, cs -> IsSortedList(Reversed(BottomUp(cs)))),
  " classes ", List(ConjugacyClasses(D6), Size));
first := 0;; for n in [1..12] do for G2 in AllSmallGroups(n) do if first = 0 and not SS(G2) and ForAll(List(ConjugacyClassesSubgroups(G2), Representative), H -> Size(H) = n or SS(H)) then first := [n, SD(G2)]; fi; od; od;
P("x.grp.solvable.supersolvable-groups.06: smallest minimal non-SS group ", first, " A4 subgroup counts by order ", Collected(List(AllSubgroups(A4), Size)));
P("x.grp.solvable.supersolvable-groups.07 (claim used in eg-a4): order 12: [structure, SS, Sylow 3 normal, has subgroup of order 6] ", List(AllSmallGroups(12), G2 -> [SD(G2), SS(G2), IsNormal(G2, SylowSubgroup(G2,3)), ForAny(ConjugacyClassesSubgroups(G2), C -> Size(Representative(C)) = 6)]));
F := GF(3);; M := function(e, a, b, c) return [[1,a,c],[0,e,b],[0,0,1]]*One(F); end;;
Xm := M(1,1,0,0);; Ym := M(1,0,1,0);; Zm := M(1,0,0,1);; Dm := M(-1,0,0,0);;
G54 := Group(Xm, Ym, Dm);; U := Group(Xm, Ym);;
P("x.grp.solvable.supersolvable-groups.11: |G| ", Size(G54), " SS ", SS(G54), " G' = U ", DerivedSubgroup(G54) = U, " |U| ", Size(U), " U abelian ", IsAbelian(U), " DXD^-1 = Xm^-1 ", Dm*Xm*Dm^-1 = Xm^-1, " [Xm,D] = Xm^2 ", GComm(Xm, Dm) = Xm^2,
  " XY entries (a,b,c) ", [(Xm*Ym)[1][2], (Xm*Ym)[2][3], (Xm*Ym)[1][3]], " YX ", [(Ym*Xm)[1][2], (Ym*Xm)[2][3], (Ym*Xm)[1][3]], " [Xm,Ym]=Zm ", GComm(Xm, Ym) = Zm, " Zm central ", Zm in Centre(G54), " <Xm,Zm> normal ", IsNormal(G54, Group(Xm, Zm)), " YXY^-1 = XZ^-1 ", Ym*Xm*Ym^-1 = Xm*Zm^-1,
  " Xm^a Ym^b entries (a,b,ab) ", ForAll(Cartesian([0..2],[0..2]), t -> (Xm^t[1]*Ym^t[2])[1][3] = (t[1]*t[2])*One(F)));
AGL1 := function(q) local F, gen, els; F := GF(q); gen := PrimitiveRoot(F); els := Elements(F);
  return Group(PermList(List(els, x -> Position(els, gen*x))), PermList(List(els, x -> Position(els, x + One(F))))); end;;
P("x.grp.solvable.supersolvable-groups.12: [q, |AGL1|, SS] ", List([2,3,4,5,7,8,9,11,13,16,25,27], q -> [q, Size(AGL1(q)), SS(AGL1(q))]), " AGL1(4) = A4 ", SD(AGL1(4)), " even ", ForAll(GeneratorsOfGroup(AGL1(4)), g -> SignPerm(g) = 1));
HasL := G -> ForAll(DivisorsInt(Size(G)), d -> ForAny(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = d));;
cnt := [0,0];; for n in [1..60] do for G2 in AllSmallGroups(n) do
  if IsSupersolvableGroup(G2) and not HasL(G2) then cnt[1] := cnt[1]+1; fi;
  if HasL(G2) and not IsSolvable(G2) then cnt[2] := cnt[2]+1; fi; od; od;
P("x.grp.solvable.supersolvable-groups.13: S4 (L), (S): ", [HasL(SymmetricGroup(4)), IsSupersolvableGroup(SymmetricGroup(4))],
  " A4 (R), (L): ", [IsSolvable(AlternatingGroup(4)), HasL(AlternatingGroup(4))], " A4 subgroups of order 6: ",
  Number(AllSubgroups(AlternatingGroup(4)), U -> Size(U) = 6), "; groups of order <=60: (S) without (L) ", cnt[1], ", (L) without (R) ", cnt[2]);
F5 := GF(5);; ii := [[2,0],[0,3]]*One(F5);; jj := [[0,1],[4,0]]*One(F5);;
AffM := function(Mx, w) local A; A := IdentityMat(3, F5); A{[1..2]}{[1..2]} := Mx; A{[1..2]}[3] := w; return A; end;;
Tr := List([[1,0],[0,1]], w -> AffM(IdentityMat(2,F5), w*One(F5)));;
G200 := Group(Concatenation([AffM(ii, [0,0]*One(F5)), AffM(jj, [0,0]*One(F5))], Tr));; Aa := Group(Concatenation([AffM(ii, [0,0]*One(F5))], Tr));; Bb := Group(Concatenation([AffM(jj, [0,0]*One(F5))], Tr));;
P("x.grp.solvable.supersolvable-groups.16: i^2=j^2=-I ", ii^2 = -One(ii) and jj^2 = -One(ii), " ij ", ii*jj = [[0,2],[2,0]]*One(F5), " ji=-ij ", jj*ii = -ii*jj, " <i,j> ", SD(Group(ii,jj)), " |G| ", Size(G200), " |A|,|B| ", [Size(Aa), Size(Bb)], " normal ", [IsNormal(G200, Aa), IsNormal(G200, Bb)],
  " |A cap B| ", Size(Intersection(Aa, Bb)), " SS A,B,G ", [SS(Aa), SS(Bb), SS(G200)], " minimal normal orders of G ", List(MinimalNormalSubgroups(G200), Size), " j(1,2)=2(1,2) ", jj*[1,2]*One(F5) = 2*[1,2]*One(F5));
hits := [];; for n in [2..100] do for G2 in AllSmallGroups(n, IsSupersolvableGroup, false) do for N1 in NormalSubgroups(G2) do for N2 in NormalSubgroups(G2) do
  if Size(N1) < n and Size(N2) < n and SS(N1) and SS(N2) and Size(ClosureGroup(N1, N2)) = n then Add(hits, [n, IdGroup(G2), Size(N1), Size(N2)]); fi; od; od; od; od;
P("  groups of order 2..100: [n, IdGroup, |A|, |B|] for ordered pairs (A,B) of proper normal SS subgroups with non-SS G = AB: ", hits, " (the lesson does not claim that its example of order 200 is the smallest)");
P("x.grp.solvable.supersolvable-groups.17: SS subgroups of S4: ", Number(AllSubgroups(S4), SS), " of ", Length(AllSubgroups(S4)), " counts by order ", Collected(List(AllSubgroups(S4), Size)));
R := [[0,-1],[1,0]]*One(F);; AffM3 := function(Mx, w) local A; A := IdentityMat(3, F); A{[1..2]}{[1..2]} := Mx; A{[1..2]}[3] := w; return A; end;;
G36 := Group(AffM3(R, [0,0]*One(F)), AffM3(IdentityMat(2,F), [1,0]*One(F)), AffM3(IdentityMat(2,F), [0,1]*One(F)));;
P("x.grp.solvable.supersolvable-groups.18: (a) S3xS3 SS ", SS(DirectProduct(SymmetricGroup(3), SymmetricGroup(3))), " (b) |G36| ", Size(G36), " SS ", SS(G36), " Sylow 3 normal ", IsNormal(G36, SylowSubgroup(G36, 3)), " minimal normal ", List(MinimalNormalSubgroups(G36), Size),
  " (c) order-36 groups with normal cyclic Sylow 3 all SS ", ForAll(AllSmallGroups(36), G2 -> not (IsNormal(G2, SylowSubgroup(G2,3)) and IsCyclic(SylowSubgroup(G2,3))) or SS(G2)),
  " order-36 groups with normal Sylow 3 not SS ", List(Filtered(AllSmallGroups(36), G2 -> IsNormal(G2, SylowSubgroup(G2,3)) and not SS(G2)), SD));
P("x.grp.solvable.supersolvable-groups.19: groups of order 30 all SS ", ForAll(AllSmallGroups(30), SS));
P("x.grp.solvable.supersolvable-groups.20: non-SS groups of order <24: ", List(Filtered(Concatenation(List([1..23], AllSmallGroups)), G2 -> not SS(G2)), G2 -> [IdGroup(G2), ForAny(ConjugacyClassesSubgroups(G2), C -> Size(Representative(C)) = 6), List(MinimalNormalSubgroups(G2), Size)]));
# --- added: lesson 09
A4 := AlternatingGroup(4);; V4 := Group((1,2)(3,4),(1,3)(2,4));;
P("x.grp.solvable.supersolvable-groups.08: subgroups of order 2 of V4 normal in A4: ", Number(Filtered(AllSubgroups(V4), U -> Size(U) = 2), U -> IsNormal(A4, U)), " of 3; <(1,2)(3,4)> normal in V4 ", IsNormal(V4, Group((1,2)(3,4))), " A4 SS ", IsSupersolvableGroup(A4));
S3 := SymmetricGroup(3);;
P("x.grp.solvable.supersolvable-groups.09: S3: <(1,2)> maximal ", ForAny(MaximalSubgroups(S3), U -> U = Group((1,2))), " normal ", IsNormal(S3, Group((1,2))), " contains A3 ", IsSubgroup(Group((1,2)), AlternatingGroup(3)));
TM("end-09");
P("\n===== 10-mixed-sheet.md");
DL := function(G) local s; s := DerivedSeriesOfGroup(G); if Size(s[Length(s)]) <> 1 then return "none"; fi; return Length(s)-1; end;
SS := IsSupersolvableGroup;;
Bn := function(n, q) local F, gens, i, j, M; F := GF(q); gens := [];
  for i in [1..n] do M := IdentityMat(n, F); M[i][i] := PrimitiveRoot(F); Add(gens, M); od;
  for i in [1..n] do for j in [i+1..n] do M := IdentityMat(n, F); M[i][j] := One(F); Add(gens, M); od; od;
  if Length(gens) = 0 then return Group(IdentityMat(n, F)); fi; return Group(gens); end;
cnt := [0,0];; for n in [1..48] do for G in AllSmallGroups(n, IsSolvableGroup, true) do for N in NormalSubgroups(G) do if Size(N) > 1 then
  ds := DerivedSeriesOfGroup(N); A := ds[Length(ds)-1]; if not (Size(A) > 1 and IsAbelian(A) and IsNormal(G, A)) then cnt[1] := cnt[1]+1; fi; fi; od; od; od;
P("grp.solvable.abelian-normal-subgroup-inside-normal: solvable groups <=48, non-trivial normal N whose last non-trivial derived term is not (non-trivial, abelian, normal in G): ", cnt[1]);
res := List([[1,2],[2,2],[3,2],[4,2],[1,3],[2,3],[3,3],[4,3],[2,4],[3,4],[2,5],[3,5]], t -> [t[2], t[1], Size(Bn(t[1], t[2])), DL(Bn(t[1], t[2])), 1 + Log(2*t[1]-1, 2)]);;
P("grp.solvable.triangular-matrices-solvable: [q, n, |B_n|, derived length, 1+ceil(log2 n)] ", res);
S4 := SymmetricGroup(4);; SL23 := SL(2,3);; Q := SylowSubgroup(SL23, 2);;
P("grp.solvable.eg-solvable-not-supersolvable-of-order-24: derived series orders S4 ", List(DerivedSeriesOfGroup(S4), Size), " SL(2,3) ", List(DerivedSeriesOfGroup(SL23), Size), " Sylow 2: S4 n_2 ", Number(AllSubgroups(S4), H -> Size(H) = 8), " SL n_2 ", Number(AllSubgroups(SL23), H -> Size(H) = 8),
  " Q = elements of order 1,2,4 ", Set(AsList(Q)) = Set(Filtered(AsList(SL23), g -> Order(g) in [1,2,4])), " involutions D8, Q8 ", [Number(AsList(DihedralGroup(8)), g -> Order(g) = 2), Number(AsList(Q), g -> Order(g) = 2)],
  " subgroups of order 12 in SL ", Number(AllSubgroups(SL23), H -> Size(H) = 12), " #order 3 / order 6 elements ", [Number(AsList(SL23), g -> Order(g) = 3), Number(AsList(SL23), g -> Order(g) = 6)], " normal SL ", List(NormalSubgroups(SL23), Size),
  " SS ", [SS(S4), SS(SL23)], " Q/Z ", SD(Q/Centre(SL23)), " centres ", [Size(Centre(S4)), Size(Centre(SL23))], " maximal indices ", [Set(List(ConjugacyClassesMaximalSubgroups(S4), C -> Index(S4, Representative(C)))), Set(List(ConjugacyClassesMaximalSubgroups(SL23), C -> Index(SL23, Representative(C))))]);
A5 := AlternatingGroup(5);; A4 := AlternatingGroup(4);; V := Group((1,2)(3,4),(1,3)(2,4));;
P("grp.solvable.false-abelian-normal-subgroup-without-solvability: A5 normal subgroups ", List(NormalSubgroups(A5), Size), " perfect ", IsPerfect(A5));
P("grp.solvable.false-cyclic-normal-subgroup-inside-normal: A4 non-trivial normal subgroups in V4 that are cyclic: ", Number(NormalSubgroups(A4), N -> Size(N) > 1 and IsSubgroup(V, N) and IsCyclic(N)), " (1,2,3)-conjugates of double transpositions ", List([(1,2)(3,4),(1,3)(2,4),(1,4)(2,3)], u -> LP([(1,2,3), u, (1,2,3)^-1])));
cnt := 0;; for n in [1..48] do for G in AllSmallGroups(n, IsSupersolvableGroup, true) do for N in NormalSubgroups(G) do if Size(N) > 1 and not ForAny(NormalSubgroups(G), C -> Size(C) > 1 and IsSubgroup(N, C) and IsCyclic(C)) then cnt := cnt+1; fi; od; od; od;
P("  supersolvable groups <=48: non-trivial normal N without non-trivial cyclic normal subgroup of G inside: ", cnt);
UL := function(q) local F; F := GF(q); return Group(Concatenation(List(Elements(F), z -> [[1,z],[0,1]]*One(F)), List(Elements(F), z -> [[1,0],[z,1]]*One(F)))); end;;
P("grp.solvable.false-upper-and-lower-unitriangular-generate-solvable: [q, |<U,L>|, = SL(2,q), perfect, solvable] ", List([2,3,4,5], q -> [q, Size(UL(q)), UL(q) = SL(2,q), IsPerfect(UL(q)), IsSolvable(UL(q))]),
  " x^z over F5 ", ForAll([0..4], z -> ([[1,1],[0,1]]*One(GF(5)))^z = [[1,z],[0,1]]*One(GF(5))), " w swaps ", ([[0,1],[1,0]]*One(GF(5))) * ([[1,1],[0,1]]*One(GF(5))) * ([[0,1],[1,0]]*One(GF(5)))^-1 = [[1,0],[1,1]]*One(GF(5)));
S5 := SymmetricGroup(5);; GL23 := GL(2,3);;
cnt := [0,0];; for n in [2..48] do for G in AllSmallGroups(n) do
  if IsSolvable(G/Centre(G)) <> IsSolvable(G) then cnt[1] := cnt[1]+1; fi;
  if ForAny(List(ConjugacyClassesSubgroups(G), Representative), H -> Index(G, H) = 2 and IsSolvable(H)) and not IsSolvable(G) then cnt[2] := cnt[2]+1; fi; od; od;
P("x.grp.solvable.mixed-sheet.01: (a) failures <=48 ", cnt[2], " (b) Stab_S5(5) solvable ", IsSolvable(Stabilizer(S5,5)), " S5 solvable ", IsSolvable(S5), " S5' = A5 ", DerivedSubgroup(S5) = A5, " (c) failures <=48 ", cnt[1],
  " (d) A5 proper subgroup orders ", Set(List(ConjugacyClassesSubgroups(A5), C -> Size(Representative(C)))), " all proper solvable ", ForAll(ConjugacyClassesSubgroups(A5), C -> Size(Representative(C)) = 60 or IsSolvable(Representative(C))),
  " (e) GL(2,3) solvable ", IsSolvable(GL23), " derived series ", List(DerivedSeriesOfGroup(GL23), Size));
F := GF(5);; Hm := function(a, b, z) return [[1,a,z],[0,1,b],[0,0,1]]*One(F); end;;
x := Hm(1,0,0);; y := Hm(0,1,0);; c := GComm(x, y);;
P("x.grp.solvable.mixed-sheet.02: c = (0,0,1) ", c = Hm(0,0,1), " central ", x*c = c*x and y*c = c*y, " order ", Order(c), " [x^4,y^9] = c^", First([0..4], r -> GComm(x^4, y^9) = c^r), " [x^-1,y^2] = c^", First([0..4], r -> GComm(x^-1, y^2) = c^r),
  " (xy)^4 y^-4 x^-4 = c^", First([0..4], r -> (x*y)^4*y^-4*x^-4 = c^r), " xy=(1,1,1) ", x*y = Hm(1,1,1), " (xy)^4 = (4,4,0) ", (x*y)^4 = Hm(4,4,0), " x^4y^4 = (4,4,1) ", x^4*y^4 = Hm(4,4,1));
AffP := function(p) local u; u := PrimitiveRootMod(p); return Group(PermList(List([0..p-1], z -> ((u*z) mod p)+1)), PermList(List([0..p-1], z -> ((z+1) mod p)+1))); end;;
P("x.grp.solvable.mixed-sheet.03: derived series orders Aff(F_p), p=3,5,7: ", List([3,5,7], p -> List(DerivedSeriesOfGroup(AffP(p)), Size)), " Aff(F_4), Aff(F_8), Aff(F_9) derived lengths ", List([4,8,9], q -> DL(Bn(2,q))),
  " [(s,0),(1,b)] = (1,(s-1)b) over F_7 (maps composed as functions) ", ForAll(Cartesian([2..6],[0..6]), t -> LComm(PermList(List([0..6], z -> ((t[1]*z) mod 7)+1)), PermList(List([0..6], z -> ((z+t[2]) mod 7)+1))) = PermList(List([0..6], z -> ((z+(t[1]-1)*t[2]) mod 7)+1))));
C3S3 := DirectProduct(CyclicGroup(IsPermGroup, 3), SymmetricGroup(3));; C2A4 := DirectProduct(CyclicGroup(IsPermGroup, 2), A4);;
P("x.grp.solvable.mixed-sheet.04: minimal normal orders SL(2,3) ", List(MinimalNormalSubgroups(SL23), Size), " C3xS3 ", List(MinimalNormalSubgroups(C3S3), Size), " C2xA4 ", List(MinimalNormalSubgroups(C2A4), Size),
  " C3xS3 subgroups of order 3 in Sylow 3: ", Number(AllSubgroups(SylowSubgroup(C3S3, 3)), H -> Size(H) = 3), " of which normal ", Number(AllSubgroups(SylowSubgroup(C3S3, 3)), H -> Size(H) = 3 and IsNormal(C3S3, H)), " C2xA4 O_2 elementary abelian of order ", Size(PCore(C2A4, 2)), " ", IsElementaryAbelian(PCore(C2A4, 2)));
P("x.grp.solvable.mixed-sheet.05: groups of order 72: ", NrSmallGroups(72), " all solvable ", ForAll(AllSmallGroups(72), IsSolvable), " n_3 values ", Set(List(AllSmallGroups(72), G -> Number(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = 9) * 0 + Size(ConjugacyClassSubgroups(G, SylowSubgroup(G, 3))))),
  " kernel orders of action on Sylow 3s when n_3=4 ", Set(List(Filtered(AllSmallGroups(72), G -> Size(ConjugacyClassSubgroups(G, SylowSubgroup(G,3))) = 4), G -> Size(Kernel(ActionHomomorphism(G, AsList(ConjugacyClassSubgroups(G, SylowSubgroup(G,3))), OnPoints))))));
xx := (1,2,3);; yy := (1,2);; cc := LComm(xx, yy);;
first := 0;; for n in [1..6] do for G in AllSmallGroups(n) do if first = 0 and ForAny(Cartesian(AsList(G), AsList(G)), t -> GComm(t[1],t[2])*t[1] = t[1]*GComm(t[1],t[2]) and GComm(t[1],t[2])*t[2] <> t[2]*GComm(t[1],t[2])) then first := [n, SD(G)]; fi; od; od;
cnt := 0;; for g in AsList(S4) do for h in AsList(S4) do cg := LComm(g, h); if LP([cg, g]) = LP([g, cg]) and not ForAll([1..6], n -> LComm(g^n, h) = cg^n) then cnt := cnt+1; fi; od; od;
P("x.grp.solvable.mixed-sheet.06: S3 c = ", cc, " = x^2 ", cc = xx^2, " commutes with x ", LP([cc,xx]) = LP([xx,cc]), " y c y^-1 = c^-1 ", LP([yy, cc, yy^-1]) = cc^-1, " smallest example ", first, " [x^2,y] = c^2 = x ", LComm(xx^2, yy) = cc^2 and cc^2 = xx,
  "; in S4, pairs with c commuting with x but [x^n,y] <> c^n for some n<=6: ", cnt);
Hom6 := G -> Length(AllHomomorphismClasses(G, CyclicGroup(IsPermGroup, 6)));;
D6 := DihedralGroup(IsPermGroup, 12);; Q8 := QuaternionGroup(IsPermGroup, 8);;
NHom := function(G, H) local gens, imgs; gens := GeneratorsOfGroup(G); return Number(Tuples(AsList(H), Length(gens)), t -> GroupHomomorphismByImages(G, H, gens, t) <> fail); end;;
P("x.grp.solvable.mixed-sheet.07: #homs to C6 (brute force on generator images): SL(2,3), S4, GL(2,3), D6, Q8: ", List([Image(IsomorphismPermGroup(SL23)), S4, Image(IsomorphismPermGroup(GL23)), D6, Q8], G -> NHom(G, CyclicGroup(IsPermGroup, 6))),
  " abelianisations ", List([SL23, S4, GL23, D6, Q8], G -> AbelianInvariants(G)));
G := DirectProduct(SymmetricGroup(3), DihedralGroup(IsPermGroup, 10));;
PiPart := function(n, pi) return Product(Filtered(Factors(n), q -> q in pi)); end;;
P("x.grp.solvable.mixed-sheet.09: S3xD5 [pi, order, number, classes] ", List(Combinations([2,3,5]), pi -> [pi, PiPart(60, pi), Sum(Filtered(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = PiPart(60, pi)), Size), Number(ConjugacyClassesSubgroups(G), C -> Size(Representative(C)) = PiPart(60, pi))]));
P("x.grp.solvable.mixed-sheet.10: groups of order 108: ", NrSmallGroups(108), " all solvable ", ForAll(AllSmallGroups(108), IsSolvable), " divisors of 27 that are 1 mod 2 ", Filtered(DivisorsInt(27), d -> d mod 2 = 1), " n_3 values ", Set(List(AllSmallGroups(108), G -> Size(ConjugacyClassSubgroups(G, SylowSubgroup(G, 3))))),
  " gcd(108,24) ", Gcd(108,24));
B33 := Bn(3,3);; B32 := Bn(3,2);;
P("x.grp.solvable.mixed-sheet.11: B3(F3) derived series ", List(DerivedSeriesOfGroup(B33), Size), " B3(F2) ", List(DerivedSeriesOfGroup(B32), Size), " ", SD(B32), " involutions ", Number(AsList(B32), g -> Order(g) = 2));
Dic3 := SmallGroup(12,1);;
P("x.grp.solvable.mixed-sheet.12: SS of S3xS3, Dic3 (", SD(Dic3), "), C2xA4, SL(2,3): ", [SS(DirectProduct(SymmetricGroup(3), SymmetricGroup(3))), SS(Dic3), SS(C2A4), SS(SL23)], " all solvable ", ForAll([Dic3, C2A4, SL23], IsSolvable));
Comps := function(G, N) return Filtered(AllSubgroups(G), H -> Size(H)*Size(N) = Size(G) and Size(Intersection(H, N)) = 1); end;;
CompCl := function(G, N) return Number(ConjugacyClassesSubgroups(G), C -> Size(Representative(C))*Size(N) = Size(G) and Size(Intersection(Representative(C), N)) = 1); end;;
C2C4 := AbelianGroup(IsPermGroup, [2,4]);; a := C2C4.1;; b := C2C4.2;;
P("x.grp.solvable.mixed-sheet.13: [#complements, #classes] (a) ", [Length(Comps(S4, V)), CompCl(S4, V)], " (b) ", [Length(Comps(S4, A4)), CompCl(S4, A4)], " (c) ", [Length(Comps(SL23, Q)), CompCl(SL23, Q)], " (d) ", [Length(Comps(SL23, Centre(SL23))), CompCl(SL23, Centre(SL23))],
  " (e) ", [Length(Comps(C2C4, Group(a))), CompCl(C2C4, Group(a))], " (f) ", [Length(Comps(C2C4, Group(b^2))), CompCl(C2C4, Group(b^2))], " orders a,b ", [Order(a), Order(b)]);
P("x.grp.solvable.mixed-sheet.14: groups of order 90: ", NrSmallGroups(90), "; sign of regular image of an involution is -1 and index-2 subgroup exists for all ", ForAll(AllSmallGroups(90), G -> SignPerm(Image(RegularActionHomomorphism(G), First(AsList(G), g -> Order(g) = 2))) = -1 and ForAny(ConjugacyClassesSubgroups(G), C -> Index(G, Representative(C)) = 2)),
  " regular image of involution has 45 2-cycles ", ForAll(AllSmallGroups(90), G -> CycleStructurePerm(Image(RegularActionHomomorphism(G), First(AsList(G), g -> Order(g) = 2))) = [45]));
cnt := 0;; for n in [2..24] do for G in AllSmallGroups(n) do ns := NormalSubgroups(G); for M in ns do for N in ns do hM := NaturalHomomorphismByNormalSubgroup(G, M); hN := NaturalHomomorphismByNormalSubgroup(G, N);
  if IsSolvable(Image(hM)) and IsSolvable(Image(hN)) then I := Intersection(M, N); if DL(G/I) > Maximum(DL(Image(hM)), DL(Image(hN))) then cnt := cnt+1; fi; fi; od; od; od; od;
P("x.grp.solvable.mixed-sheet.15: dl(G/(M cap N)) > max(dl(G/M), dl(G/N)), groups <=24: ", cnt);
ms := List(ConjugacyClassesMaximalSubgroups(SL23), C -> [Index(SL23, Representative(C)), Size(C), SD(Representative(C)), Size(Core(SL23, Representative(C))), List(MinimalNormalSubgroups(SL23/Core(SL23, Representative(C))), Size)]);;
P("x.grp.solvable.mixed-sheet.16: SL(2,3) maximal [index, #class, structure, |core|, minimal normal orders of quotient] ", ms, " subgroup orders ", Set(List(ConjugacyClassesSubgroups(SL23), C -> Size(Representative(C)))));
P("x.grp.solvable.mixed-sheet.17: all solvable: order 105 ", ForAll(AllSmallGroups(105), IsSolvable), " 132 ", ForAll(AllSmallGroups(132), IsSolvable), " 200 ", ForAll(AllSmallGroups(200), IsSolvable), " 210 ", ForAll(AllSmallGroups(210), IsSolvable), " A5 order ", Collected(Factors(60)),
  "; order 200: n_5 = 1 in all ", ForAll(AllSmallGroups(200), G -> IsNormal(G, SylowSubgroup(G, 5))), " order 132: some Sylow normal in all ", ForAll(AllSmallGroups(132), G -> ForAny([2,3,11], p -> IsNormal(G, SylowSubgroup(G, p)))),
  " order 105: Sylow 5 or 7 normal in all ", ForAll(AllSmallGroups(105), G -> ForAny([5,7], p -> IsNormal(G, SylowSubgroup(G, p)))));
P("x.grp.solvable.mixed-sheet.18: V4 SS ", SS(V), " A4 SS ", SS(A4), " (1,2,3)(1,2)(3,4)(1,2,3)^-1 = ", LP([(1,2,3),(1,2)(3,4),(1,2,3)^-1]));
S3 := SymmetricGroup(3);;
homs := function(G, H) local gens; gens := GeneratorsOfGroup(G); return Filtered(List(Tuples(AsList(H), Length(gens)), t -> GroupHomomorphismByImages(G, H, gens, t)), f -> f <> fail); end;;
hS4 := homs(S4, S3);; hSL := homs(Image(IsomorphismPermGroup(SL23)), S3);;
P("x.grp.solvable.mixed-sheet.19: S4 -> S3: ", Length(hS4), " by kernel order ", Collected(List(hS4, f -> Size(Kernel(f)))), "; SL(2,3) -> S3: ", Length(hSL), " by kernel order ", Collected(List(hSL, f -> Size(Kernel(f)))));
cnt := 0;; for n in [2..48] do for G in AllSmallGroups(n, IsSolvableGroup, true) do for N in NormalSubgroups(G) do if Size(N) > 1 then ds := DerivedSeriesOfGroup(N); A := ds[Length(ds)-1]; pp := Factors(Size(A))[1];
  Eel := Subgroup(A, Filtered(AsList(A), g -> IsOne(g^pp))); if not (Size(Eel) > 1 and IsElementaryAbelian(Eel) and IsPGroup(Eel) and IsNormal(G, Eel)) then cnt := cnt+1; fi; fi; od; od; od;
V4g := SmallGroup(4,2);;
P("x.grp.solvable.mixed-sheet.20: (a) solvable groups <=48, non-trivial normal N where the construction E = {a in A : a^p = e} (A last non-trivial derived term of N) fails to give a non-trivial elementary abelian p-group normal in G: ", cnt, " (b) V4: characteristic subgroups of order 2: ", Number(CharacteristicSubgroups(V4g), E -> Size(E) = 2));
MaxAbNormal := G -> Filtered(Filtered(NormalSubgroups(G), IsAbelian), A -> not ForAny(NormalSubgroups(G), B -> IsAbelian(B) and Size(B) > Size(A) and IsSubgroup(B, A)));;
cnt := [0,0];; first := 0;;
for n in [1..48] do for G in AllSmallGroups(n, IsSolvableGroup, true) do for A in MaxAbNormal(G) do if Centralizer(G, A) <> A then
  if SS(G) then cnt[1] := cnt[1]+1; fi; if first = 0 then first := [n, IdGroup(G), SD(G)]; fi; fi; od; od; od;
P("x.grp.solvable.mixed-sheet.21: (a) SL(2,3) maximal abelian normal ", List(MaxAbNormal(SL23), Size), " C(A) order ", List(MaxAbNormal(SL23), A -> Size(Centralizer(SL23, A))), " SL/Z ", SD(SL23/Centre(SL23)), " smallest solvable example ", first, "; (b) supersolvable counterexamples <=48: ", cnt[1]);
cnt := [0,0];; for n in [2..32] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  if IsAbelian(N) and IsAbelian(G/N) and not IsAbelian(G) then cnt[1] := cnt[1] + 1; fi;
  if IsSubgroup(Centre(G), N) and IsCyclic(G/N) and not IsAbelian(G) then cnt[2] := cnt[2]+1; fi; od; od; od;
P("x.grp.solvable.mixed-sheet.22: S3 extension of abelian not abelian ", not IsAbelian(SymmetricGroup(3)), " (b) central N, cyclic G/N, G non-abelian, groups <=32: ", cnt[2], " Q8/Z ", SD(Q8/Centre(Q8)));
B24 := Bn(2,4);;
P("x.grp.solvable.mixed-sheet.23: [n, q, SS] ", List([[1,4],[2,2],[2,3],[2,4],[2,5],[3,2],[3,3],[4,2],[2,8],[2,9],[3,4]], t -> [t[1], t[2], SS(Bn(t[1], t[2]))]), " |B2(F4)| ", Size(B24), " normal subgroup orders ", SortedList(List(NormalSubgroups(B24), Size)));
TM("end-10");
QUIT;
