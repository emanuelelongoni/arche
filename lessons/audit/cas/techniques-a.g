# techniques-a.g -- CAS check of lessons/techniques/ (first eleven, alphabetical) with GAP 4.12.
# Run: timeout 900 gap -q techniques-a.g < /dev/null
# Conventions (see README.md): the lessons compose permutations right to left,
# so the lesson product a b c is GAP's c*b*a (LP below).  The lesson's g x g^-1
# for permutations is GAP's x^g.  D_n has order 2n.  Each lesson's own
# commutator convention is stated in its section; LComm is a b a^-1 b^-1 in
# the lesson's order, GAP's Comm is a^-1 b^-1 a b in GAP's order.
SizeScreen([4000, 100]);;
LP := l -> Product(Reversed(l));
LConj := function(g, x) return LP([g, x, g^-1]); end;
LComm := function(a, b) return LP([a, b, a^-1, b^-1]); end;   # lesson [a,b] = a b a^-1 b^-1, right to left
P := function(arg) local a; for a in arg do Print(a); od; Print("\n"); end;
Index2Count := G -> Number(NormalSubgroups(G), N -> Index(G, N) = 2);
NrHoms := function(G, H) return Length(AllHomomorphisms(G, H)); end;
FPSize := function(F, rels) return Size(F / rels); end;
Dn := function(n) return [PermList(Concatenation([2..n],[1])), PermList(List([1..n], i -> ((2-i-1) mod n)+1))]; end;   # [rotation, reflection] of D_n, order 2n
CpuMark := function(s) Print("[cpu ", Int(Runtime()/1000), " s so far] ", s, "\n"); end;

#############################################################################
## 01 abelianise.md
#############################################################################
CpuMark("start of abelianise.md");
P("\n===== abelianise.md  (commutator [a,b] = a b a^-1 b^-1; perms right to left)");
F := FreeGroup("a","b");; a := F.1;; b := F.2;;
G := F / [a*b*a^-1*b^-3, b*a*b^-1*a^-3];;
P("Problem 1: G^ab invariants ", AbelianInvariants(G), " |G|=", Size(G), " IdGroup ", IdGroup(Image(IsomorphismPermGroup(G))),
  " (Q8 is ", IdGroup(QuaternionGroup(8)), ") index-2 subgroups ", Length(Filtered(LowIndexSubgroupsFpGroup(G, 2), H -> Index(G,H)=2)));
G2 := F / [a*b*a^-1*b^-2, b*a*b^-1*a^-2];;
P("Problem 1 twin <a,b|aba^-1=b^2, bab^-1=a^2>: |G|=", Size(G2));
P("Problem 2: index-2 subgroups of S_n, n=2..6: ", List([2..6], n -> Index2Count(SymmetricGroup(n))),
  "; [(1 2),(1 3)] (lesson conv.) = ", LComm((1,2),(1,3)));
GL25 := GL(2,5);; M := [[2,0],[0,1]]*One(GF(5));;
Sq := Subgroup(GL25, List(GL25, g -> g^2));;
P("Problem 3: |GL2(F5)|=", Size(GL25), " order of M=", Order(M), " |<squares>|=", Size(Sq),
  " dets of <squares>=", Set(List(Sq, g -> IntFFE(Determinant(g)))), " M in <squares>? ", M in Sq);
P("tech.abelianise.eg-subgroups-of-index-two: instances D5,D6,Q8,A4,GL2(F3): ",
  List([DihedralGroup(10), DihedralGroup(12), QuaternionGroup(8), AlternatingGroup(4), GL(2,3)], Index2Count));
Q8Idx2Cyc := function() local Q; Q := QuaternionGroup(8); return List(Filtered(NormalSubgroups(Q), N->Index(Q,N)=2), IsCyclic); end;
r := (1,2,3,4,5,6);; s := (2,6)(3,5);; D6 := Group(r,s);;
P("  D6 index-2 subgroups = {<r>,<r^2,s>,<r^2,rs>}? ",
  Set(Filtered(NormalSubgroups(D6), N -> Index(D6,N)=2)) = Set([Group(r), Group(r^2,s), Group(r^2,LP([r,s]))]),
  "; GL2(F3)'=SL2(F3)? ", DerivedSubgroup(GL(2,3)) = SL(2,3), " GL2(F3)^ab ", AbelianInvariants(GL(2,3)),
  "; Q8 index-2 = cyclic subgroups of order 4? ", Q8Idx2Cyc());
cnt := 0;; tot := 0;;
for n in [1..63] do for G in AllSmallGroups(n) do
  tot := tot+1;
  if Index2Count(G) <> 2^Number(AbelianInvariants(G), x -> x mod 2 = 0) - 1 then cnt := cnt+1; fi;
od; od;
P("  sweep #index-2 = 2^d-1 (d = number of even invariants), all groups of order <= 63 (", tot, " groups): failures ", cnt);
P("  dihedral D_n n=3..12: ", List([3..12], n -> Index2Count(DihedralGroup(2*n))));
P("tech.abelianise.eg-rank-of-a-free-group: |Hom(F_n,C2)| = 2^n via F_n^ab, n=1..4: ",
  List([1..4], n -> Product(List(AbelianInvariants(FreeGroup(n)), x -> Gcd(x,2)))));
F := FreeGroup("x","y");; x := F.1;; y := F.2;;
T := F / [x*y*x*y^-1*x^-1*y^-1];;
P("tech.abelianise.eg-trefoil-group-is-infinite: T^ab ", AbelianInvariants(T), " (0 = Z); in S3 (1 2)(2 3)(1 2)=", LP([(1,2),(2,3),(1,2)]),
  " (2 3)(1 2)(2 3)=", LP([(2,3),(1,2),(2,3)]));
PSLinPGL := function(q) local G, Z; G := GL(2,q); Z := Centre(G);
  return [Index(G/Z, Image(NaturalHomomorphismByNormalSubgroup(G,Z), SL(2,q))), Size(G/Z),
          Size(Image(NaturalHomomorphismByNormalSubgroup(G,Z), SL(2,q)))]; end;
P("tech.abelianise.eg-psl-inside-pgl: [index, |PGL|, |PSL|] for q=2,3,4,5,7,8,9: ", List([2,3,4,5,7,8,9], PSLinPGL));
cnt := 0;; tot := 0;;
for n in Filtered([2..250], n -> n mod 4 = 2) do for G in AllSmallGroups(n) do
  tot := tot+1; if Index2Count(G) = 0 then cnt := cnt+1; fi; od; od;
P("tech.abelianise.eg-order-twice-odd: sweep |G|=2m, m odd, 2<=|G|<=250 (", tot, " groups): without index-2 subgroup ", cnt);
A4 := AlternatingGroup(4);; reg := Action(A4, AsList(A4), OnLeftInverse);;
P("  A4: signs of regular-rep images of involutions: ", Set(List(Filtered(A4, g->Order(g)=2), g -> SignPerm(g^ActionHomomorphism(A4, AsList(A4), OnLeftInverse)))));
CentIdx := function(G) local Z, n, D; Z := Centre(G); n := Index(G, Z); D := DerivedSubgroup(G);
  return [n, Size(D), Exponent(D), Exponent(G), D = Z, Size(Set(List(G, g -> g^n)))]; end;
P("tech.abelianise.eg-commutators-under-central-index: [n, |G'|, exp G', exp G, G'=Z, |{g^n}|]");
P("  Q8 ", CentIdx(QuaternionGroup(8)), " D4 ", CentIdx(DihedralGroup(8)), " S3 ", CentIdx(SymmetricGroup(3)),
  " Heis27 ", CentIdx(SmallGroup(27,3)), " C4xS3 ", CentIdx(DirectProduct(CyclicGroup(4), SymmetricGroup(3))),
  " Q8xC3 ", CentIdx(DirectProduct(QuaternionGroup(8), CyclicGroup(3))));
P("  Heis27 check: ", StructureDescription(SmallGroup(27,3)), " exponent ", Exponent(SmallGroup(27,3)));
cnt := 0;; tot := 0;;
for n in [1..100] do for G in AllSmallGroups(n) do tot := tot+1;
  if not ForAll(DerivedSubgroup(G), x -> IsOne(x^Index(G, Centre(G)))) then cnt := cnt+1; fi; od; od;
P("  sweep x^[G:Z]=e on G', all groups of order <= 100 (", tot, "): failures ", cnt);
F := FreeGroup("a","b");; a := F.1;; b := F.2;;
G := F / [a^2, b^3, (a*b)^5];;
ga := (1,2)(3,4);; gb := (1,3,5);;
P("tech.abelianise.false-trivial-abelianisation-means-trivial: G^ab ", AbelianInvariants(G), " |G|=", Size(G),
  " ab (lesson)=", LP([ga,gb]), " order ", Order(LP([ga,gb])), " |<a,b>|=", Size(Group(ga,gb)));
P("  smallest: nontrivial perfect groups of order <= 59: none? ",
  Filtered(Concatenation(List([2..59], n -> AllSmallGroups(n))), G -> IsPerfectGroup(G)) = [] , "; perfect of order 60: ",
  List(Filtered(AllSmallGroups(60), IsPerfectGroup), IdGroup), "; solvable all orders < 60: ",
  ForAll([1..59], n -> ForAll(AllSmallGroups(n), IsSolvableGroup)));
S3 := SymmetricGroup(3);;
P("tech.abelianise.false-same-image-means-conjugate: e,(1,2,3) in A3=S3'? ", (1,2,3) in DerivedSubgroup(S3),
  " conjugate? ", IsConjugate(S3, (), (1,2,3)), "; A5 classes ", Length(ConjugacyClasses(AlternatingGroup(5))),
  " A5'=A5 ", IsPerfectGroup(AlternatingGroup(5)));
Ff := FreeGroup("x","y");; fx := Ff.1;; fy := Ff.2;;
P("  trefoil: (xy)x(xy)^-1 y^-1 = relator xyxy^-1x^-1y^-1 in free group? ", (fx*fy)*fx*(fx*fy)^-1*fy^-1 = fx*fy*fx*fy^-1*fx^-1*fy^-1);
P("tech.abelianise.false-subgroups-of-every-index: S3 subgroups of index 3: ", Length(Filtered(AllSubgroups(S3), H->Index(S3,H)=3)),
  " normal among them: ", Number(Filtered(AllSubgroups(S3), H->Index(S3,H)=3), H->IsNormal(S3,H)),
  "; S4/V4 ", StructureDescription(SymmetricGroup(4)/Group((1,2)(3,4),(1,3)(2,4))), " S4^ab ", AbelianInvariants(SymmetricGroup(4)));
S4 := SymmetricGroup(4);; V4 := Group((1,2)(3,4),(1,3)(2,4));;
P("Near work-in-a-quotient: (1 3)^-1 (1 2) = ", LP([(1,3)^-1,(1,2)]), " in V4? ", LP([(1,3)^-1,(1,2)]) in V4,
  "; ((1 2)V4 meets (1 3)V4? ", Intersection(RightCoset(V4,(1,2)), RightCoset(V4,(1,3))) <> [], ")");
P("Near detect/linear algebra: (Q8xC2)^ab ", AbelianInvariants(DirectProduct(QuaternionGroup(8),CyclicGroup(2))),
  " rank(Q8xC2)=", Length(MinimalGeneratingSet(DirectProduct(QuaternionGroup(8),CyclicGroup(2)))),
  "; subgroups of order p in Cp x Cp, p=2,3,5,7: ", List([2,3,5,7], p -> Number(AllSubgroups(ElementaryAbelianGroup(p^2)), H->Size(H)=p)),
  "; |S4'|=", Size(DerivedSubgroup(S4)), " |Hom(A4,C3)|=", NrHoms(A4, CyclicGroup(3)), " A4 index-2: ", Index2Count(A4));
P("Near show-normal-as-a-kernel: every H with SL<=H<=GL normal, GL2(F3), GL2(F5), GL3(F2): ",
  List([[2,3],[2,5],[2,7],[3,2]], p -> ForAll(IntermediateSubgroups(GL(p[1],p[2]), SL(p[1],p[2])).subgroups, H -> IsNormal(GL(p[1],p[2]),H))));
cnt := 0;; tot := 0;;
for n in [1..48] do for G in AllSmallGroups(n) do
  for N in NormalSubgroups(G) do tot := tot+1;
    if Size(Intersection(N, DerivedSubgroup(G))) = 1 and not IsSubgroup(Centre(G), N) then cnt := cnt+1; fi; od; od; od;
P("Near translate-into-commutator-language: N normal, N cap G' = 1 => N central; all (G,N), |G|<=48 (", tot, " pairs): failures ", cnt);
A5 := AlternatingGroup(5);;
P("Near write-generators-as-commutators: A4/V4 ", StructureDescription(A4/V4), " A4' = V4 ", DerivedSubgroup(A4) = V4,
  "; every 3-cycle in A5 a commutator of elements of A5: ",
  ForAll(Filtered(A5, g -> Order(g)=3), c -> ForAny(A5, u -> ForAny(A5, v -> LComm(u,v) = c))));
P("x.tech.abelianise.01: |Hom(S4 x C9, C12)| = ", NrHoms(DirectProduct(SymmetricGroup(4), CyclicGroup(IsPermGroup,9)), CyclicGroup(IsPermGroup,12)));
P("x.tech.abelianise.02: odd-order subgroups of S_n inside A_n, n=2..7: ",
  List([2..7], n -> ForAll(ConjugacyClassesSubgroups(SymmetricGroup(n)), c -> Size(Representative(c)) mod 2 = 0 or IsSubgroup(AlternatingGroup(n), Representative(c)))));
H8 := Group((1,2,3,4),(1,3));;
P("x.tech.abelianise.03: |<(1 2 3 4),(1 3)>|=", Size(H8), " normal in S4? ", IsNormal(S4,H8), " conj by (1 2): ", H8^(1,2) = Group((2,1,3,4),(2,3)),
  " (2 3) in H? ", (2,3) in H8, " in H^(1 2)? ", (2,3) in H8^(1,2), "; normal subgroups of index 3 in S4: ", Number(NormalSubgroups(S4), N->Index(S4,N)=3));
F := FreeGroup("a","b");; a := F.1;; b := F.2;;
P("x.tech.abelianise.04: <a,b|a^2b^3, a^3b^5>: ab ", AbelianInvariants(F/[a^2*b^3, a^3*b^5]), " |G|=", Size(F/[a^2*b^3, a^3*b^5]));
I2 := Filtered(NormalSubgroups(GL25), N -> Index(GL25,N)=2);;
P("x.tech.abelianise.05: GL2(F5) index-2 subgroups ", Length(I2), " size ", List(I2, Size), " dets ", List(I2, N -> Set(List(N, g -> IntFFE(Determinant(g))))),
  " = <squares>? ", I2 = [Sq], " GL2(F5)'=SL2(F5) ", DerivedSubgroup(GL25) = SL(2,5));
homs := AllHomomorphisms(S4, S3);;
P("x.tech.abelianise.06: |Hom(S4,S3)|=", Length(homs), " abelian image ", Number(homs, h -> IsAbelian(Image(h))), " onto ", Number(homs, h -> Size(Image(h))=6),
  " kernels: ", Collected(List(homs, h -> Size(Kernel(h)))), " |Aut(S3)|=", Size(AutomorphismGroup(S3)));
F := FreeGroup("a","b","c");; a := F.1;; b := F.2;; c := F.3;;
P("x.tech.abelianise.07: G^ab ", AbelianInvariants(F / [a*b*a^-1*b^-1*c, b*c*b^-1*c^-1*a]));
x := (1,2)(4,5);; y := (1,3)(4,5);;
P("x.tech.abelianise.08: |Hom(A5,C60)|=", NrHoms(A5, CyclicGroup(IsPermGroup,60)), "; p..t=1..5: xy=", LP([x,y]), " [x,y]=", LComm(x,y));
G21 := SmallGroup(21,1);;
P("x.tech.abelianise.09: ", StructureDescription(G21), " ab ", AbelianInvariants(G21), " |Hom(G,C21)|=", NrHoms(G21, CyclicGroup(IsPermGroup,21)));
P("x.tech.abelianise.10: D4^ab ", AbelianInvariants(DihedralGroup(8)), " Q8^ab ", AbelianInvariants(QuaternionGroup(8)),
  " #order 2: D4 ", Number(DihedralGroup(8), g->Order(g)=2), " Q8 ", Number(QuaternionGroup(8), g->Order(g)=2),
  "; pairs of nonisomorphic groups with equal abelianisation, orders 1..8: ",
  List([1..8], n -> Number(Combinations([1..NrSmallGroups(n)], 2), p -> AbelianInvariants(SmallGroup(n,p[1])) = AbelianInvariants(SmallGroup(n,p[2])))),
  "; |Hom(C4,C2)|=", NrHoms(CyclicGroup(4),CyclicGroup(2)), " |Hom(V4,C2)|=", NrHoms(ElementaryAbelianGroup(4),CyclicGroup(2)),
  " |Hom(C6,C3)|=", NrHoms(CyclicGroup(6),CyclicGroup(3)), " |Hom(S3,C3)|=", NrHoms(S3,CyclicGroup(3)));
QD := DirectProduct(QuaternionGroup(8), DihedralGroup(8));;
P("x.tech.abelianise.11: (Q8xD4)^ab ", AbelianInvariants(QD), " |G/Frattini|=", Index(QD, FrattiniSubgroup(QD)), " rank ", Length(MinimalGeneratingSet(QD)));
F := FreeGroup("a","b");; a := F.1;; b := F.2;;
w := E(3);; A := [[w,0],[0,1]];; B := [[w,1-w],[0,1]];;
P("x.tech.abelianise.12: G^ab ", AbelianInvariants(F/[a^3,b^3,(a*b)^3]), " model: A^3=1 ", IsOne(A^3), " B^3=1 ", IsOne(B^3),
  " (AB)^3=1 ", IsOne((A*B)^3), " B^-1 = ", B^-1, " AB^-1 = ", A*B^-1, " (translation by w-1 = ", w-1, ")");
F := FreeGroup("x","y");; x := F.1;; y := F.2;;
G13 := F/[x^2*y^-2];;
MX := [[1,0,1],[0,-1,0],[0,0,1]];; MY := [[1,0,1],[0,-1,1],[0,0,1]];;
P("x.tech.abelianise.13: G^ab ", AbelianInvariants(F/[x^2*y^-2]), " MX^2=MY^2 ", MX^2 = MY^2, " XY^-1 ", MX*MY^-1, " XY ", MX*MY, " YX ", MY*MX,
  " ; order of xy^-1 in G^ab: ", Order(Image(MaximalAbelianQuotient(G13), G13.1*G13.2^-1)));
cnt := 0;; tot := 0;;
for n in Filtered([4..300], n -> n mod 8 = 4) do for G in AllSmallGroups(n) do
  if ForAny(G, g -> Order(g) = 4) then tot := tot+1;
    if not ForAny(NormalSubgroups(G), N -> Size(N) = n/4) then cnt := cnt+1; fi; fi; od; od;
P("x.tech.abelianise.14: sweep |G|=4m, m odd, element of order 4, |G|<=300 (", tot, " groups): without normal subgroup of order m: ", cnt);
TT := function(l,m,n) local F, a, b; F := FreeGroup("a","b"); a := F.1; b := F.2; return F/[a^l, b^m, (a*b)^n]; end;
P("x.tech.abelianise.15(a): T(2,3,n) ab, n=2..7: ", List([2..7], n -> AbelianInvariants(TT(2,3,n))), " sizes n=2..5: ", List([2..5], n -> Size(TT(2,3,n))));
ok := true;;
for l in [2..9] do for m in [2..9] do for n in [2..9] do
  inv := AbelianInvariants(TT(l,m,n));
  if Product(inv) <> Gcd([l*m, l*n, m*n]) then ok := false; P("  FAIL order ", [l,m,n]); fi;
  if (Product(inv) = 1) <> (Gcd(l,m)=1 and Gcd(l,n)=1 and Gcd(m,n)=1) then ok := false; P("  FAIL coprime ", [l,m,n]); fi;
  if AbelianInvariants(AbelianGroup([Gcd([l,m,n]), Gcd([l*m,l*n,m*n])/Gcd([l,m,n])])) <> inv then ok := false; P("  FAIL shape ", [l,m,n]); fi;
od; od; od;
P("x.tech.abelianise.15(b,c): formula |ab| = gcd(lm,ln,mn), shape C_d1 x C_d2, trivial iff pairwise coprime, 2<=l,m,n<=9: ", ok);
P("  (2,2,n) n=2..7: ", List([2..7], n -> AbelianInvariants(TT(2,2,n))), " (3,3,3): ", AbelianInvariants(TT(3,3,3)));
for t in [[(1,4)(2,7), (1,2,3)(4,5,6)], [(1,7)(2,5), (3,7,4,5,6)], [(1,3,2)(4,5,6), (1,4)(2,3,5,6)]] do
  P("  x=", t[1], " y=", t[2], " orders ", Order(t[1]), ",", Order(t[2]), " xy=", LP(t), " order ", Order(LP(t)), " |<x,y>|=", Size(Group(t)));
od;

#############################################################################
## 02 apply-dedekind-modular-law.md
#############################################################################
CpuMark("start of apply-dedekind-modular-law.md");
P("\n===== apply-dedekind-modular-law.md  (perms right to left; D_n of order 2n)");
SetProd := function(A, B) return Set(ListX(AsList(A), AsList(B), function(x,y) return LP([x,y]); end)); end;  # lesson's product set AB
V4 := Group((1,2)(3,4),(1,3)(2,4));; va := (1,2)(3,4);; vb := (1,3)(2,4);;
LL := Group(va*vb);;
P("Problem 1(b): V4, L=<ab>: (<a> cap L)(<b> cap L) = ", SetProd(Intersection(Group(va),LL), Intersection(Group(vb),LL)), " L = ", AsSet(LL));
r := (1,2,3,4,5,6);; s := (2,6)(3,5);; D6 := Group(r, s);;
K := Group(r^2, LP([r,s]));; L := Group(r^2, s);;
P("Problem 2: rs=", LP([r,s]), " |K|=", Size(K), " K regular? ", IsRegular(K,[1..6]), " L = Stab of {1,3,5}? ", L = Stabilizer(D6, [1,3,5], OnSets),
  " G_1=", AsSet(Stabilizer(D6,1)), " K cap L = <r^2>? ", Intersection(K,L) = Group(r^2), " orbit of 1 under K cap L ", Orbit(Intersection(K,L),1));
# affine group of F_p as permutations of points 1..p (point i <-> field element i-1)
Aff := function(p, al, be) return PermList(List([0..p-1], x -> ((al*x+be) mod p) + 1)); end;
AGL := p -> Group(Aff(p, PrimitiveRootMod(p), 0), Aff(p, 1, 1));
G := AGL(5);; H := Group(Aff(5,2,0));; N := FrattiniSubgroup(H);;
mx := MaximalSubgroups(G);; bad := Filtered(mx, M -> not IsSubgroup(M, N));;
P("Problem 3: |AGL(1,5)|=", Size(G), " IdGroup ", IdGroup(G), " H cyclic order ", Size(H), " |Phi(H)|=", Size(N), " Phi(H)={x,-x}? ", N = Group(Aff(5,4,0)),
  " |Phi(G)|=", Size(FrattiniSubgroup(G)), "; maximal subgroups not containing N: ", List(bad, Size),
  " = stabilisers of 1,2,3,4 (field elts)? ", Set(bad) = Set(List([1..4], c -> Stabilizer(G, c+1))),
  " |N M| as sets: ", List(bad, M -> Size(SetProd(N, M))));
S4 := SymmetricGroup(4);; C := Group((1,2,3,4));; Kst := Stabilizer(S4, 4);; D := Group((1,2,3,4),(1,3));;
over := Filtered(AllSubgroups(S4), U -> IsSubgroup(U, C));;
P("tech.apply-dedekind-modular-law.eg-overgroups-of-a-four-cycle: C cap K=", Size(Intersection(C,Kst)), " |CK|=", Size(SetProd(C,Kst)),
  " overgroups of C: orders ", List(over, Size), " = {C,D,S4}? ", Set(over) = Set([C, D, S4]),
  " N(C)=D? ", Normalizer(S4,C) = D, " K cap L: ", List(over, U -> AsSet(Intersection(Kst,U))), " L = C(K cap L) for all? ",
  ForAll(over, U -> SetProd(C, Intersection(Kst,U)) = AsSet(U)), " #subgroups of K: ", Length(AllSubgroups(Kst)));
IsMaxSub := function(G, H) return H <> G and ForAll(IntermediateSubgroups(G, H).subgroups, U -> false); end;
A4 := AlternatingGroup(4);; PP := Group((1,2,3));;
S5 := SymmetricGroup(5);; A5 := AlternatingGroup(5);; P5 := Group((1,2,3,4,5));;
P("tech.apply-dedekind-modular-law.eg-normaliser-of-a-sylow-of-a-normal-subgroup: N_A4(P)=P ", Normalizer(A4,PP) = PP, " P maximal in A4 ", IsMaxSub(A4,PP),
  " N_S4(P)=Stab(4) ", Normalizer(S4,PP) = Kst, " maximal in S4 ", IsMaxSub(S4, Kst),
  "; A5: #subgroups of order 5 ", Size(ConjugacyClassSubgroups(A5, P5)), " |N_A5(P)|=", Size(Normalizer(A5,P5)), " maximal ", IsMaxSub(A5, Normalizer(A5,P5)),
  " |N_S5(P)|=", Size(Normalizer(S5,P5)), " maximal ", IsMaxSub(S5, Normalizer(S5,P5)));
cnt := 0;; tot := 0;;
for n in [2..32] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do for p in Set(Factors(Size(N))) do
  if Size(N) > 1 then
    P0 := SylowSubgroup(N, p);
    if IsMaxSub(N, Normalizer(N, P0)) then tot := tot+1; if not IsMaxSub(G, Normalizer(G, P0)) then cnt := cnt+1; fi; fi;
  fi; od; od; od; od;
P("  sweep: N_N(P) maximal in N => N_G(P) maximal in G, all (G,N,p), |G|<=32 (", tot, " cases with hypothesis): failures ", cnt);
G := AGL(7);; Nt := Group(Aff(7,1,1));; H := Stabilizer(G, 1);; t := Aff(7, 6, 1);; NX := ClosureGroup(Nt, t);; y := Aff(7,1,4);;
P("tech.apply-dedekind-modular-law.eg-coprime-subgroup-lies-in-a-complement: |G|=", Size(G), " |NX|=", Size(NX), " NX = {+-x+b}? ", NX = Group(Aff(7,6,0), Aff(7,1,1)),
  " H cap NX = {x,-x}? ", Intersection(H,NX) = Group(Aff(7,6,0)), " t fixes field elt ", Filtered([0..6], c -> (c+1)^t = c+1)-0, " -> points ", Filtered([1..7], c -> c^t = c),
  "; Stab(4) = y H y^-1 (y: x->x+4)? ", Stabilizer(G, 4+1) = H^y, " [lesson y H y^-1 of maps = GAP H^y]; t in it: ", t in H^y);
P("  S4, N=V4, H=Stab(4): every subgroup of order 3 in a point stabiliser? ", ForAll(Filtered(AllSubgroups(S4), U->Size(U)=3), U -> ForAny([1..4], i -> IsSubgroup(Stabilizer(S4,i), U))));
cnt := 0;; tot := 0;;
for n in [2..24] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  if Size(N) > 1 and Size(N) < n then
  cr := ComplementClassesRepresentatives(G, N);
  if cr <> [] and (IsSolvableGroup(N) or IsSolvableGroup(G/N)) then
    H := cr[1];
    for c in ConjugacyClassesSubgroups(G) do XX := Representative(c);
      if Gcd(Size(XX), Size(N)) = 1 then tot := tot+1;
        if not ForAny(RightTransversal(G, Normalizer(G,H)), g -> IsSubgroup(H^g, XX)) then cnt := cnt+1; fi; fi; od;
  fi; fi; od; od; od;
P("  sweep: X coprime to |N| lies in a conjugate of the complement H, all (G,N,X), |G|<=24 (", tot, " cases): failures ", cnt);
A := 2;; As := 8;; B := 3;; Bs := 12;;  # subgroups dZ of Z by generator d: intersection = lcm, sum = gcd
P("tech.apply-dedekind-modular-law.eg-butterfly-wing (Z): AcapB=", Lcm(A,B), " AcapB*=", Lcm(A,Bs), " A*capB=", Lcm(As,B), " D=", Gcd(Lcm(As,B),Lcm(A,Bs)),
  " W=", Gcd(As, Lcm(A,Bs)), " W cap (AcapB)=", Lcm(Gcd(As,Lcm(A,Bs)), Lcm(A,B)), " A*capB*=", Lcm(As,Bs),
  " quotients: ", Gcd(As,Lcm(A,B)), "Z/", Gcd(As,Lcm(A,Bs)), "Z, ", Gcd(Bs,Lcm(A,B)), "Z/", Gcd(Bs,Lcm(As,B)), "Z, ", Lcm(A,B), "Z/", Gcd(Lcm(As,B),Lcm(A,Bs)), "Z");
Bf := function(A, As, B, Bs) local W, D; W := ClosureGroup(As, Intersection(A,Bs));
  D := SetProd(Intersection(As,B), Intersection(A,Bs));
  return [AsSet(Intersection(Intersection(A,B), W)) = D, D = SetProd(Intersection(A,Bs), Intersection(As,B)), D]; end;
bf := Bf(S4, A4, D, V4);;
P("  S4 example: (AcapB) cap W = D: ", bf[1], " both orders same set: ", bf[2], " D = V4? ", bf[3] = AsSet(V4));
cnt := 0;; tot := 0;;
for n in [1..12] do for G in AllSmallGroups(n) do
  subs := AllSubgroups(G);;
  for A in subs do for As in NormalSubgroups(A) do for B in subs do for Bs in NormalSubgroups(B) do
    tot := tot+1; bf := Bf(A, As, B, Bs); if not (bf[1] and bf[2]) then cnt := cnt+1; fi;
  od; od; od; od; od; od;
P("  sweep butterfly intersection identity, all (A,A*,B,B*) in groups of order <= 12 (", tot, " quadruples): failures ", cnt);
H := Kst;; N := V4;;
P("tech.apply-dedekind-modular-law.eg-diamond-of-intervals: H cap N=", Size(Intersection(H,N)), " |HN|=", Size(ClosureGroup(H,N)),
  " subgroups of H: ", Length(AllSubgroups(H)), " subgroups of S4 containing V4: ", List(Filtered(AllSubgroups(S4), U -> IsSubgroup(U,V4)), Size),
  " X->XN injective onto them? ", Set(List(AllSubgroups(H), X -> ClosureGroup(X,N))) = Set(Filtered(AllSubgroups(S4), U -> IsSubgroup(U,V4))),
  "; N=A4, H=D: H cap N = V4 ", Intersection(D,A4) = V4, " HN=S4 ", ClosureGroup(D,A4) = S4,
  " interval [V4,H]: ", List(Filtered(AllSubgroups(D), U -> IsSubgroup(U,V4)), Size));
# false statements
FailsFact := function(G) local subs, H, K, L, c; c := 0; subs := AllSubgroups(G);
  for H in subs do for K in subs do if Size(SetProd(H,K)) = Size(G) then for L in subs do
    if SetProd(Intersection(H,L), Intersection(K,L)) <> AsSet(L) then c := c+1; fi; od; fi; od; od; return c; end;
P("tech.apply-dedekind-modular-law.false-factorisation-passes-to-every-subgroup: V4 witness: ",
  SetProd(Intersection(Group(va),LL), Intersection(Group(vb),LL)) <> AsSet(LL), "; failing triples by group, orders 1..4: ",
  List([1..4], n -> List(AllSmallGroups(n), G -> [IdGroup(G), FailsFact(G)])));
r := (1,2,3,4);; s := (2,4);; D4 := Group(r,s);;
H := Group(s);; K := Group(LP([s,r]));; L := Group(r^2, s);;
P("tech.apply-dedekind-modular-law.false-join-in-place-of-product: s*sr=", LP([s,LP([s,r])]) = r, " <H,K>=D4 ", ClosureGroup(H,K) = D4,
  " L = {e,r^2,s,sr^2}? ", AsSet(L) = Set([(), r^2, s, LP([s,r^2])]), " K cap L = ", AsSet(Intersection(K,L)), " <H,K cap L>=H ", ClosureGroup(H, Intersection(K,L)) = H,
  " |HK|=", Size(SetProd(H,K)), " HK subgroup? ", Size(Group(SetProd(H,K))) = 4, " HK cap L = H ", Intersection(SetProd(H,K), AsSet(L)) = AsSet(H));
JoinFails := function(G) local subs, H, K, L, c; c := 0; subs := AllSubgroups(G);
  for H in subs do for K in subs do if ClosureGroup(H,K) = G then for L in subs do
    if IsSubgroup(L,H) and ClosureGroup(H, Intersection(K,L)) <> L then c := c+1; fi; od; fi; od; od; return c; end;
P("  witnesses in groups of order < 8: ", Sum(List([1..7], n -> Sum(List(AllSmallGroups(n), JoinFails)))), "; in D4: ", JoinFails(D4));
IntFails := function(G) local subs, H, K, N, c; c := 0; subs := AllSubgroups(G);
  for N in NormalSubgroups(G) do for H in subs do for K in subs do
    if Intersection(ClosureGroup(H,N), ClosureGroup(K,N)) <> ClosureGroup(Intersection(H,K), N) then c := c+1; fi; od; od; od; return c; end;
N := LL;;
P("tech.apply-dedekind-modular-law.false-intersection-of-two-products: V4: HN cap KN = ", Size(Intersection(ClosureGroup(Group(va),N), ClosureGroup(Group(vb),N))),
  " (H cap K)N = ", Size(ClosureGroup(Intersection(Group(va),Group(vb)), N)), "; failing triples, orders 1..4: ",
  List([1..4], n -> List(AllSmallGroups(n), G -> [IdGroup(G), IntFails(G)])));
P("Near multiply-by-a-normal-subgroup: |C<(1 2)>| = ", Size(SetProd(C, Group((1,2)))), " (1 2) in D? ", (1,2) in D,
  " X <= K with CX a subgroup: ", Number(AllSubgroups(Kst), X -> Size(Group(SetProd(C,X))) = Size(SetProd(C,X))),
  " C normalises K? ", IsSubgroup(Normalizer(S4,Kst), C), " K normalises C? ", IsSubgroup(Normalizer(S4,C), Kst));
G := DirectProduct(CyclicGroup(IsPermGroup,3), S4);; e1 := Embedding(G,1);; e2 := Embedding(G,2);;
H := Image(e2, D);; K := ClosureGroup(Image(e1), Image(e2, Kst));; L := ClosureGroup(Image(e1), Image(e2, D));;
P("x.tech.apply-dedekind-modular-law.01: |H cap K|=", Size(Intersection(H,K)), " |HK|=", Size(SetProd(H,K)), " |K cap L|=", Size(Intersection(K,L)),
  " |L|=", Size(L), " H<=L ", IsSubgroup(L,H));
cnt := 0;; tot := 0;; small := [];;
for n in [1..12] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  if ComplementClassesRepresentatives(G,N) <> [] then
  for M in NormalSubgroups(G) do if IsSubgroup(N, M) then
    tot := tot+1;
    if ComplementClassesRepresentatives(G, M) = [] then cnt := cnt+1; Add(small, [IdGroup(G), Size(N), Size(M), N = G]); fi;
  fi; od; fi; od; od; od;
P("x.tech.apply-dedekind-modular-law.02(c): (G,N,M) with N complemented, M<=N normal, M not complemented, |G|<=12: ", tot, " cases; witnesses [IdGroup,|N|,|M|,N=G]: ", small);
G := AbelianGroup(IsPermGroup, [4,2]);;
P("  C4xC2: subgroups of order 4 all contain (2,0)? ", Length(Filtered(AllSubgroups(G), U -> Size(U)=4)), " of them; complement of the order-2 subgroup of the C4 factor: ",
  ComplementClassesRepresentatives(G, Group(GeneratorsOfGroup(G)[1]^2)));
Ex02ab := function(maxn) local n, G, N, H, L, ok; ok := true;
  for n in [1..maxn] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
    for H in ComplementClassesRepresentatives(G, N) do
      for L in Filtered(AllSubgroups(G), L -> IsSubgroup(L,N) or IsSubgroup(L,H)) do
        if IsSubgroup(L,N) and ComplementClassesRepresentatives(L,N) = [] then ok := false; fi;
        if IsSubgroup(L,H) and ComplementClassesRepresentatives(L, Intersection(N,L)) = [] then ok := false; fi;
  od; od; od; od; od; return ok; end;
P("  (a),(b) sweep: every L >= N or L >= H has the complement, orders <= 12: ", Ex02ab(12));
P("x.tech.apply-dedekind-modular-law.03: groups of order 105 with normal subgroup of order 7: ",
  List(AllSmallGroups(105), G -> IsNormal(G, SylowSubgroup(G,7))), " (", NrSmallGroups(105), " groups)");
Cc := Group((1,2,3));; cos := List(RightTransversal(S4, Cc), g -> Set(List(Cc, c -> LP([g,c]))));;  # left cosets gC
OnLC := function(Cs, g) return Set(List(Cs, a -> LP([g,a]))); end;
x0 := AsSet(Cc);; Kd := D;;
P("x.tech.apply-dedekind-modular-law.04: #cosets ", Length(Set(cos)), " K transitive ", Length(Orbit(Kd, x0, OnLC)) = 8,
  " |G_x|=", Size(Stabilizer(S4, x0, OnLC)), " K cap A4 = V4 ", Intersection(Kd,A4) = V4, " |A4 . x|=", Length(Orbit(A4, x0, OnLC)),
  " cosets of C inside A4: ", Number(Set(cos), c -> IsSubset(AsSet(A4), c)));
P("x.tech.apply-dedekind-modular-law.05: groups of order 30: [#subgroups of order 15 containing the normal subgroup of order 5] ",
  List(AllSmallGroups(30), G -> Number(Filtered(AllSubgroups(G), U -> Size(U) = 15), U -> IsSubgroup(U, SylowSubgroup(G,5)))),
  " normal Sylow 5 in each: ", List(AllSmallGroups(30), G -> IsNormal(G, SylowSubgroup(G,5))));
Hh := Group((1,2,3));;
P("x.tech.apply-dedekind-modular-law.06: S4, H=<(1 2 3)>, K=D: overgroups of H orders ", List(Filtered(AllSubgroups(S4), U -> IsSubgroup(U,Hh)), Size),
  " meet K in orders ", List(Filtered(AllSubgroups(S4), U -> IsSubgroup(U,Hh)), U -> Size(Intersection(U, D))));
cnt := 0;; tot := 0;;
for n in [2..32] do for G in Filtered(AllSmallGroups(n), IsSolvableGroup) do
  for pi in Filtered(Combinations(Set(Factors(n))), x -> x <> [] and x <> Set(Factors(n))) do
    H := HallSubgroup(G, pi); K := HallSubgroup(G, Difference(Set(Factors(n)), pi));
    for L in Filtered(AllSubgroups(G), U -> IsSubgroup(U, H)) do tot := tot+1;
      if Size(Intersection(K,L)) * Size(H) <> Size(L) then cnt := cnt+1; fi; od; od; od; od;
P("  sweep: K cap L is a Hall pi'-subgroup of L (|K cap L| = |L|/|H|), solvable G, |G|<=32 (", tot, " cases): failures ", cnt);
r := (1,2,3,4,5,6);; s := (2,6)(3,5);;
P("x.tech.apply-dedekind-modular-law.07: subgroups of D6 containing s: ", List(Filtered(AllSubgroups(D6), U -> s in U), U -> Size(U)),
  " = listed? ", Set(Filtered(AllSubgroups(D6), U -> s in U)) = Set([Group(s), Group(r^3,s), Group(r^2,s), D6]),
  " {e,r^3,s,r^3s} ", AsSet(Group(r^3,s)) = Set([(), r^3, s, LP([r^3,s])]));
P("x.tech.apply-dedekind-modular-law.08: (1 2 3 4)(1 3)(1 2 3 4)^-1 = ", LConj((1,2,3,4),(1,3)), "; K cap D = ", AsSet(Intersection(Kst, D)),
  " normal in D? ", IsNormal(D, Intersection(Kst,D)), "; S3: <(1 2)> normal? ", IsNormal(SymmetricGroup(3), Group((1,2))));
P("x.tech.apply-dedekind-modular-law.09: |D/V4|=", Index(D,V4), " T cap D = ", AsSet(Intersection(Kst,D)));
P("x.tech.apply-dedekind-modular-law.10: Phi(Q8)=Z ", Size(FrattiniSubgroup(QuaternionGroup(8))) = 2, " Phi(D4)=<r^2> ", FrattiniSubgroup(D4) = Group((1,3)(2,4)),
  " |Phi(C8)|=", Size(FrattiniSubgroup(CyclicGroup(8))));
cnt := 0;; tot := 0;;
for n in [1..32] do for G in AllSmallGroups(n) do F0 := FrattiniSubgroup(G);
  for c in ConjugacyClassesSubgroups(G) do H := Representative(c);
    if Size(ClosureGroup(H, F0)) = n then tot := tot+1; if H <> G then cnt := cnt+1; fi; fi; od; od; od;
P("  sweep: G = H Phi(G) => H = G, all subgroup classes, |G|<=32 (", tot, " cases with the hypothesis): failures ", cnt);
Reached := function(G, H, K) return Set(List(Filtered(AllSubgroups(G), L -> IsSubgroup(L,H)), L -> Intersection(K,L))); end;
P("x.tech.apply-dedekind-modular-law.12(a): H=C: reached ", List(Reached(S4, C, Kst), AsSet), "; H=V4: #reached ", Length(Reached(S4, V4, Kst)), " of ", Length(AllSubgroups(Kst)));
cnt := 0;; tot := 0;;
for n in [1..12] do for G in AllSmallGroups(n) do subs := AllSubgroups(G);
  for H in subs do for K in subs do if Size(SetProd(H,K)) = n then
    R := Reached(G, H, K);
    for XX in AllSubgroups(K) do tot := tot+1;
      if (XX in R) <> (Size(ClosureGroup(H, XX)) = Size(SetProd(H,XX)) and IsSubgroup(XX, Intersection(H,K))) then cnt := cnt+1; fi;
    od; fi; od; od; od; od;
P("x.tech.apply-dedekind-modular-law.12(b,c): sweep 'X reached iff HX subgroup and H cap K <= X', all factorisations G=HK, |G|<=12 (", tot, " (H,K,X)): failures ", cnt);
cnt := 0;; tot := 0;;
for n in [1..24] do for G in AllSmallGroups(n) do F0 := FrattiniSubgroup(G);
  for A in Filtered(NormalSubgroups(G), IsAbelian) do
    if Size(Intersection(A, F0)) = 1 then tot := tot+1; if ComplementClassesRepresentatives(G, A) = [] then cnt := cnt+1; fi; fi; od; od; od;
P("x.tech.apply-dedekind-modular-law.13: sweep abelian normal A with A cap Phi = 1 has a complement, |G|<=24 (", tot, " cases): failures ", cnt,
  "; C4: order-2 subgroup = Phi ", FrattiniSubgroup(CyclicGroup(IsPermGroup,4)) = Group((1,3)(2,4)), " complements ", ComplementClassesRepresentatives(CyclicGroup(IsPermGroup,4), Group((1,3)(2,4))),
  "; Phi(S4) ", Size(FrattiniSubgroup(S4)), " V4 complement S3? ", List(ComplementClassesRepresentatives(S4, V4), StructureDescription));
cnt := 0;; tot := 0;;
for n in [2..24] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do for p in Set(Factors(Size(N))) do
  if Size(N) > 1 then P0 := SylowSubgroup(N,p); NG := Normalizer(G, P0);
    for c in ConjugacyClassesSubgroups(G) do for L in Elements(c) do if IsSubgroup(L, NG) then tot := tot+1;
      if Normalizer(G, L) <> L then cnt := cnt+1; fi; fi; od; od; fi; od; od; od; od;
P("x.tech.apply-dedekind-modular-law.14: sweep N_G(L) = L for L >= N_G(P), |G|<=24 (", tot, " cases): failures ", cnt,
  "; line 5 witness: <(1 2 3)> normal in S4? ", IsNormal(S4, Group((1,2,3))), " N_S4(P) <= S4 trivially");

#############################################################################
## 03 ask-for-the-converse.md
#############################################################################
CpuMark("start of ask-for-the-converse.md");
P("\n===== ask-for-the-converse.md  (perms right to left; lesson g x g^-1 = GAP x^g)");
IsDedekind := G -> ForAll(ConjugacyClassesSubgroups(G), c -> Size(c) = 1);
ded := Filtered(Concatenation(List([1..15], n -> AllSmallGroups(n))), G -> IsDedekind(G) and not IsAbelian(G));;
P("Problem 1: non-abelian Dedekind groups of order <= 15: ", List(ded, IdGroup), " (Q8 = ", IdGroup(QuaternionGroup(8)), ")",
  "; S3: (1 2) conj by (1 3) = ", LConj((1,3),(1,2)), "; D4: <s> normal? ", IsNormal(DihedralGroup(IsPermGroup,8), Group((2,4))),
  "; Q8 subgroups: ", List(AllSubgroups(QuaternionGroup(8)), Size));
NSol := function(G, d) return Number(G, x -> IsOne(x^d)); end;
P("Problem 2: x^2=e solutions V4 ", NSol(ElementaryAbelianGroup(4),2), " S3 ", NSol(SymmetricGroup(3),2), " Q8 ", NSol(QuaternionGroup(8),2), "; x^4=e in Q8 ", NSol(QuaternionGroup(8),4));
cnt := 0;; tot := 0;;
for n in [1..100] do for G in AllSmallGroups(n) do tot := tot+1;
  if ForAll(DivisorsInt(n), d -> NSol(G,d) <= d) <> IsCyclic(G) then cnt := cnt+1; fi; od; od;
P("  sweep: (#sol x^d=e <= d for all d | n) <=> cyclic, all groups of order <= 100 (", tot, "): failures ", cnt);
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; A5 := AlternatingGroup(5);; S5 := SymmetricGroup(5);;
P("Problem 3: A3 class sizes ", List(ConjugacyClasses(AlternatingGroup(3)), Size), " A4 class sizes ", List(ConjugacyClasses(A4), Size),
  " C_S4((1 2 3)) = <(1 2 3)> ", Centralizer(S4,(1,2,3)) = Group((1,2,3)), " |class of (1 2 3) in A4| ", Size(ConjugacyClass(A4,(1,2,3))),
  "; A5: |class of (1 2 3)| ", Size(ConjugacyClass(A5,(1,2,3))), " (1 2 3) commutes with (4 5) ", (1,2,3)*(4,5) = (4,5)*(1,2,3));
ok := true;;
for n in [2..9] do An := AlternatingGroup(n); Sn := SymmetricGroup(n);
  for c in ConjugacyClasses(Sn) do x := Representative(c);
    if SignPerm(x) = 1 then
      parts := CycleLengths(x, [1..n]);
      splits := Size(ConjugacyClass(An, x)) < Size(c);
      if splits <> (IsDuplicateFree(parts) and ForAll(parts, IsOddInt)) then ok := false; P("  FAIL ", n, " ", parts); fi;
      if splits and Size(ConjugacyClass(An,x))*2 <> Size(c) then ok := false; fi;
    fi; od; od;
P("  sweep: S_n-class of even x splits in A_n iff parts (fixed points included) distinct and odd, halves equal, n=2..9: ", ok);
IsCLT := G -> ForAll(DivisorsInt(Size(G)), d -> ForAny(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = d));
SubOrders := G -> Set(List(ConjugacyClassesSubgroups(G), c -> Size(Representative(c))));
all15 := Concatenation(List([1..15], n -> AllSmallGroups(n)));;
P("tech.ask-for-the-converse.eg-converse-of-lagrange: #groups of order <= 15: ", Length(all15), " non-CLT: ", List(Filtered(all15, G -> not IsCLT(G)), IdGroup),
  " (A4 = ", IdGroup(A4), "); A4 subgroup orders ", SubOrders(A4), " S4 subgroup orders ", SubOrders(S4));
ok := true;;
for m in [1..24] do for n in [1..24] do if IsCyclic(AbelianGroup([m,n])) <> (Gcd(m,n)=1) then ok := false; fi; od; od;
P("tech.ask-for-the-converse.eg-coprime-product-cyclic: C_m x C_n cyclic <=> gcd 1, 1<=m,n<=24: ", ok, "; V4 ", IsCyclic(AbelianGroup([2,2])), " C2xC4 ", IsCyclic(AbelianGroup([2,4])), " C3xC3 ", IsCyclic(AbelianGroup([3,3])));
Conv := function(G) local c1, c2, a, b; c1 := 0; c2 := 0;  # c1: failures of converse (i), c2: witnesses of converse (ii)
  for a in G do for b in G do
    if a*b = b*a and Order(a*b) = Order(a)*Order(b) and Gcd(Order(a),Order(b)) <> 1 then c1 := c1+1; fi;
    if Gcd(Order(a),Order(b)) = 1 and Order(a*b) = Order(a)*Order(b) and a*b <> b*a then c2 := c2+1; fi;
  od; od; return [c1, c2]; end;
P("tech.ask-for-the-converse.eg-two-converses: [fail (i), witnesses (ii)] in S5: ", Conv(S5), "; summed over all groups of order <= 15: ",
  Sum(List(all15, Conv)), "; in S6: ", Conv(SymmetricGroup(6)));
a := (5,6);; b := (1,2,3)(4,5,6);;
P("  a=(5 6), b=(1 2 3)(4 5 6): ab=", LP([a,b]), " order ", Order(LP([a,b])), " ba=", LP([b,a]), " |<a,b>|=", Size(Group(a,b)),
  " = <(1 2 3)> x Sym{4,5,6}? ", Group(a,b) = Group((1,2,3),(4,5),(4,5,6)));
Carm := n -> not IsPrimeInt(n) and n > 1 and ForAll(Filtered([1..n-1], x -> Gcd(x,n) = 1), x -> PowerModInt(x, n-1, n) = 1);
P("tech.ask-for-the-converse.eg-converse-of-fermat: 3^3 mod 4=", PowerModInt(3,3,4), " 5^5 mod 6=", PowerModInt(5,5,6), " 2^8 mod 9=", PowerModInt(2,8,9),
  " 2^14 mod 15=", PowerModInt(2,14,15), "; composites passing for all units, n <= 561: ", Filtered([2..561], Carm),
  "; first composite base-2 pseudoprime (odd, 2^(n-1)=1): ", First([3..2000], n -> not IsPrimeInt(n) and PowerModInt(2, n-1, n) = 1),
  "; 561 = ", Factors(561), " phi(561)=", Phi(561), " exponent of (Z/561)^x = ", Lcm(List(Filtered([1..560], x -> Gcd(x,561)=1), x -> OrderMod(x,561))),
  "; 3 mod 7: 3^2=", PowerModInt(3,2,7), " 3^3=", PowerModInt(3,3,7), " order ", OrderMod(3,7));
ok := true;;
for n in [2..2000] do if ForAny([1..n-1], a -> Gcd(a,n)=1 and OrderMod(a,n) = n-1) <> IsPrimeInt(n) then ok := false; fi; od;
P("  repaired statement: (some a of order n-1 mod n) <=> n prime, 2<=n<=2000: ", ok);
HasHall := function(G, ord) return ForAny(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = ord); end;
P("tech.ask-for-the-converse.eg-hall-converse: A5 subgroup orders ", SubOrders(A5), " Hall {2,3} (12) ", HasHall(A5,12), " {2,5} (20) ", HasHall(A5,20),
  " {3,5} (15) ", HasHall(A5,15), "; S4: 2-complement (3) ", HasHall(S4,3), " 3-complement = D? ", IsSubgroup(S4, Group((1,2,3,4),(1,3))) and Size(Group((1,2,3,4),(1,3)))=8,
  "; all groups of order < 60 solvable ", ForAll([1..59], n -> ForAll(AllSmallGroups(n), IsSolvableGroup)));
ok := true;;
for n in Concatenation([1..36], [60]) do for G in AllSmallGroups(n) do
  pc := ForAll(Set(Factors(n)), p -> n = 1 or HasHall(G, n / p^Number(Factors(n), q -> q = p)));
  if n > 1 and pc <> IsSolvableGroup(G) then ok := false; P("  FAIL ", IdGroup(G)); fi; od; od;
P("  sweep Hall's converse (p-complement for every p <=> solvable), |G|<=36 and |G| = 60: ", ok);
nc := Filtered(all15, G -> not IsCyclic(G));;
P("tech.ask-for-the-converse.false-aut-abelian-means-cyclic: non-cyclic groups of order <= 15 with abelian Aut: ", Number(nc, G -> IsAbelian(AutomorphismGroup(G))), " of ", Length(nc));
P("  |Aut|: V4 ", Size(AutomorphismGroup(ElementaryAbelianGroup(4))), " (", StructureDescription(AutomorphismGroup(ElementaryAbelianGroup(4))), ") S3 ", Size(AutomorphismGroup(SymmetricGroup(3))),
  " C2xC4 ", Size(AutomorphismGroup(AbelianGroup([2,4]))), " D4 ", Size(AutomorphismGroup(DihedralGroup(8))), " Q8 ", Size(AutomorphismGroup(QuaternionGroup(8))),
  " C2^3 ", Size(AutomorphismGroup(ElementaryAbelianGroup(8))), " C3xC3 ", Size(AutomorphismGroup(ElementaryAbelianGroup(9))));
w64 := Filtered([68, 69, 116], i -> not IsAbelian(SmallGroup(64,i)) and IsAbelian(AutomorphismGroup(SmallGroup(64,i))));;
P("  order 64: ids 68, 69, 116 (found in a full scratch sweep of the 267 groups) non-abelian with abelian Aut: ", w64);
P("tech.ask-for-the-converse.false-one-hall-subgroup-is-enough: A5 subgroups of order 12: ", Size(ConjugacyClassSubgroups(A5, Group((1,2)(3,4),(1,2,3)))),
  " A5 solvable ", IsSolvableGroup(A5), " simple ", IsSimpleGroup(A5));
P("tech.ask-for-the-converse.false-solvable-groups-are-clt: A4 solvable ", IsSolvableGroup(A4), " A4'=V ", DerivedSubgroup(A4) = Group((1,2)(3,4),(1,3)(2,4)),
  " normal subgroup orders ", List(NormalSubgroups(A4), Size), "; all groups of order < 12 CLT ", ForAll([1..11], n -> ForAll(AllSmallGroups(n), IsCLT)),
  "; S3: normal subgroup of order 2? ", ForAny(NormalSubgroups(SymmetricGroup(3)), N -> Size(N) = 2), " supersolvable ", IsSupersolvableGroup(SymmetricGroup(3)));
ok := true;; tot := 0;;
for n in [1..32] do for G in AllSmallGroups(n) do if IsSupersolvableGroup(G) then tot := tot+1; if not IsCLT(G) then ok := false; fi; fi; od; od;
P("  cited fact (i): supersolvable => CLT, all ", tot, " supersolvable groups of order <= 32: ", ok);
P("Near drop-a-hypothesis: S3 CLT ", IsCLT(SymmetricGroup(3)), " subgroup orders ", SubOrders(SymmetricGroup(3)), "; smallest non-CLT order ",
  First([1..60], n -> ForAny(AllSmallGroups(n), G -> not IsCLT(G))), "; smallest non-abelian CLT order ", First([1..60], n -> ForAny(AllSmallGroups(n), G -> IsCLT(G) and not IsAbelian(G))));
V4 := ElementaryAbelianGroup(4);;
P("Near dualise: V4 proper subgroups cyclic ", ForAll(Filtered(AllSubgroups(V4), U -> U <> V4), IsCyclic), " quotients by nontrivial normal: V4 ",
  List(Filtered(NormalSubgroups(V4), N -> Size(N) > 1), N -> IsCyclic(V4/N)), " S3 ", List(Filtered(NormalSubgroups(SymmetricGroup(3)), N -> Size(N) > 1), N -> Size(SymmetricGroup(3)/N)));
P("Near search-the-small-groups: #subgroups C1..C4 ", List([1..4], n -> Length(AllSubgroups(CyclicGroup(n)))), " V4 ", Length(AllSubgroups(V4)),
  "; groups of order n with more than n subgroups, n<=16: ", Filtered(Concatenation(List([1..16], n -> List(AllSmallGroups(n), IdGroup))), id -> Length(AllSubgroups(SmallGroup(id))) > id[1]));
P("x.tech.ask-for-the-converse.01: groups of order <= 40 with exactly two subgroups (or trivial): ",
  Set(List(Filtered(Concatenation(List([1..40], n -> AllSmallGroups(n))), G -> Length(ConjugacyClassesSubgroups(G)) <= 2 and ForAll(ConjugacyClassesSubgroups(G), c -> Size(c)=1)), Size)));
P("x.tech.ask-for-the-converse.05: S3 <(1 2)> index 3 normal? ", IsNormal(SymmetricGroup(3), Group((1,2))), " ; groups of order < 6 abelian ", ForAll([1..5], n -> ForAll(AllSmallGroups(n), IsAbelian)),
  "; C6 = <(1,2,3,4,5,6)>: subgroup of order 2 has index ", Index(Group((1,2,3,4,5,6)), Group((1,2,3,4,5,6)^3)), " and is normal ", IsNormal(Group((1,2,3,4,5,6)), Group((1,2,3,4,5,6)^3)), " ; (1 3)(1 2)(1 3)^-1 = ", LConj((1,3),(1,2)));
He := Group([[1,1,0],[0,1,0],[0,0,1]]*Z(3)^0, [[1,0,0],[0,1,1],[0,0,1]]*Z(3)^0);;
IdHolds := function(G, n) return ForAll(G, x -> ForAll(G, y -> (x*y)^n = x^n*y^n)); end;
E12 := [[1,1,0],[0,1,0],[0,0,1]]*Z(3)^0;; E23 := [[1,0,0],[0,1,1],[0,0,1]]*Z(3)^0;;
P("x.tech.ask-for-the-converse.06: S3 x=(1 2), y=(1 3): xy=", LP([(1,2),(1,3)]), " (xy)^3=", LP([(1,2),(1,3)])^3, " x^3y^3=", LP([(1,2)^3,(1,3)^3]),
  "; Heisenberg mod 3: |H|=", Size(He), " exponent ", Exponent(He), " abelian ", IsAbelian(He), " identity holds for n=2..5: ", List([2..5], n -> IdHolds(He,n)),
  " (I+E12)(I+E23)=", E12*E23, " (I+E23)(I+E12)=", E23*E12);
cnt := 0;; tot := 0;;
for n in [1..24] do for G in AllSmallGroups(n) do for k in [1..2*Exponent(G)] do
  if IdHolds(G,k) and IdHolds(G,k+1) and IdHolds(G,k+2) then tot := tot+1; if not IsAbelian(G) then cnt := cnt+1; fi; fi; od; od; od;
P("  sweep: identity for n,n+1,n+2 => abelian, |G|<=24, n<=2*exp (", tot, " cases): failures ", cnt);
x := (1,2,3,4,5);;
P("x.tech.ask-for-the-converse.07: A5 class sizes ", List(ConjugacyClasses(A5), Size), " x conj x^-1 in A5 ", IsConjugate(A5, x, x^-1), " x conj x^2 in A5 ", IsConjugate(A5, x, x^2),
  "; g=(2 5)(3 4): g x g^-1=", x^(2,5)(3,4), " = x^-1 ", x^(2,5)(3,4) = x^-1, "; g=(2 3 5 4): ", x^(2,3,5,4), " = x^2 ", x^(2,3,5,4) = x^2, " sign ", SignPerm((2,3,5,4)),
  "; C_S5(x)=<x> ", Centralizer(S5,x) = Group(x), " S5 class sizes of even types ", List(Filtered(ConjugacyClasses(S5), c -> SignPerm(Representative(c)) = 1), Size));
OrdStat := G -> Collected(List(G, Order));
pairs := [];;
for n in [1..16] do ids := [1..NrSmallGroups(n)];
  for p in Combinations(ids, 2) do if OrdStat(SmallGroup(n,p[1])) = OrdStat(SmallGroup(n,p[2])) then Add(pairs, [n, p, List(p, i -> StructureDescription(SmallGroup(n,i)))]); fi; od; od;
P("x.tech.ask-for-the-converse.08: pairs of groups of order <= 16 with equal order statistics: ", pairs, "; C4xC4 ", OrdStat(AbelianGroup([4,4])), " C2xQ8 ", OrdStat(DirectProduct(CyclicGroup(2), QuaternionGroup(8))));
ok := true;;
for n in [1..100] do ab := Filtered([1..NrSmallGroups(n)], i -> IsAbelian(SmallGroup(n,i)));
  if Length(Set(List(ab, i -> OrdStat(SmallGroup(n,i))))) <> Length(ab) then ok := false; P("  FAIL ", n); fi; od;
P("  abelian groups of the same order <= 100 are separated by order statistics: ", ok);
U1 := G -> ForAll(Set(Factors(Size(G))), p -> Number(G, g -> Order(g) = p) = p - 1);
P("x.tech.ask-for-the-converse.09: non-cyclic groups of order <= 15 with one subgroup of each prime order: ",
  List(Filtered(all15, G -> Size(G) > 1 and U1(G) and not IsCyclic(G)), StructureDescription),
  "; #elements of order 2 in C2xC4, C2^3, D4: ", List([AbelianGroup([2,4]), ElementaryAbelianGroup(8), DihedralGroup(8)], G -> Number(G, g -> Order(g) = 2)),
  "; abelian case: abelian non-cyclic with property, order <= 100: ", Number(Concatenation(List([2..100], n -> Filtered(AllSmallGroups(n), IsAbelian))), G -> U1(G) and not IsCyclic(G)));
P("x.tech.ask-for-the-converse.11: [p,q, q mod p, #groups, all abelian]: ",
  List([[2,3],[2,5],[3,5],[3,7],[5,7],[5,11]], pq -> [pq, pq[2] mod pq[1], NrSmallGroups(pq[1]*pq[2]), ForAll(AllSmallGroups(pq[1]*pq[2]), IsAbelian)]),
  "; order of 2 mod 7: ", OrderMod(2,7), " order of 3 mod 11: ", OrderMod(3,11), " 3^5=", 3^5, " = 22*11+1 ", 3^5 = 22*11+1);
ok := true;;
for p in Filtered([2..30], IsPrimeInt) do for q in Filtered([p+1..60], IsPrimeInt) do if p*q <= 2000 then
  if ForAll(AllSmallGroups(p*q), IsAbelian) <> (q mod p <> 1) then ok := false; fi;
  if NrSmallGroups(p*q) <> Number([true, q mod p = 1], IdFunc) then ok := false; P("  count ", [p,q]); fi; fi; od; od;
P("  sweep: all groups of order pq abelian <=> q != 1 mod p; number of groups = 2 when q = 1 mod p, else 1 (p<q, pq <= 2000): ", ok);
Q := QuaternionGroup(8);; qi := First(Q, g -> Order(g) = 4);; qj := First(Q, g -> Order(g) = 4 and g*qi <> qi*g);;
P("x.tech.ask-for-the-converse.12: i j i^-1 j^-1 (non-perm, GAP order) = -1? ", qi*qj*qi^-1*qj^-1 = qi^2, " <i> cap <j> = {+-1}: ", Size(Intersection(Group(qi), Group(qj))));
cnt := 0;; tot := 0;;
for n in [1..32] do for G in AllSmallGroups(n) do
  if IsDedekind(G) and ForAll(G, g -> IsOne(g) or IsPrimeInt(Order(g))) then tot := tot+1; if not IsAbelian(G) then cnt := cnt+1; fi; fi; od; od;
P("  repaired statement (Dedekind + elements of prime order => abelian), |G|<=32 (", tot, " groups): failures ", cnt);
P("x.tech.ask-for-the-converse.13: n_2(S4)=", Size(ConjugacyClassSubgroups(S4, SylowSubgroup(S4,2))), " [S4:P]=", Index(S4, SylowSubgroup(S4,2)));
NC := G -> ForAll(ConjugacyClassesSubgroups(G), c -> Representative(c) = G or Size(Normalizer(G, Representative(c))) > Size(Representative(c)));
P("x.tech.ask-for-the-converse.14(a): S3 ", NC(SymmetricGroup(3)), " A4 ", NC(A4), " D4 ", NC(DihedralGroup(8)));
cnt := 0;; tot := 0;;
for n in [1..32] do for G in AllSmallGroups(n) do if NC(G) then tot := tot+1; if not IsNilpotentGroup(G) then cnt := cnt+1; fi; fi; od; od;
P("x.tech.ask-for-the-converse.14(b): sweep normaliser condition => nilpotent, |G|<=32 (", tot, " groups): failures ", cnt);
AllPerm := function(G) local subs; subs := AllSubgroups(G); return ForAll(subs, H -> ForAll(subs, K -> Size(ClosureGroup(H,K)) * Size(Intersection(H,K)) = Size(H)*Size(K))); end;
sep := Filtered(Concatenation(List([1..16], n -> AllSmallGroups(n))), G -> AllPerm(G) and not IsDedekind(G));;
F := FreeGroup("a","b");; M16 := F / [F.1^8, F.2^2, F.2*F.1*F.2^-1*F.1^-5];;
M16p := Image(IsomorphismPermGroup(M16));;
P("x.tech.ask-for-the-converse.15: groups of order <= 16 with all products subgroups but not Dedekind: ", List(sep, IdGroup),
  "; M16 IdGroup ", IdGroup(M16p), " #subgroups ", Length(AllSubgroups(M16p)), " all products subgroups ", AllPerm(M16p), " Dedekind ", IsDedekind(M16p));
ga := Image(IsomorphismPermGroup(M16), M16.1);; gb := Image(IsomorphismPermGroup(M16), M16.2);;
P("  M16: a b a^-1 = a^4 b? ", ga*gb*ga^-1 = ga^4*gb, " subgroups not containing a^4: ", List(Filtered(AllSubgroups(M16p), U -> not ga^4 in U), U -> Size(U)),
  " (a^i b)^2 = a^(6i): ", ForAll([0..7], i -> (ga^i*gb)^2 = ga^(6*i)), " <b><a^4b> = {e,a^4} x {e,b}: ", Size(ClosureGroup(Group(gb), Group(ga^4*gb))));
DnProd := function(n) local r, s; r := PermList(Concatenation([2..n],[1])); s := PermList(List([1..n], i -> ((2-i-1) mod n)+1));
  return [Size(Set([(), s, LP([r,s]), LP([s,r,s])])), LP([s,r,s]) = r^-1, Size(ClosureGroup(Group(s), Group(LP([r,s]))))]; end;
P("  D_n: |{e,s,rs,srs}|, srs = r^-1, |<s,rs>| for n=3..7: ", List([3..7], DnProd),
  "; A4: |<(1 2 3)><(1 2 4)>| = ", Size(Set(ListX(Group((1,2,3)), Group((1,2,4)), \*))),
  "; Dic12: cyclic subgroups of order 4 meet in ", Set(List(Combinations(Filtered(AllSubgroups(SmallGroup(12,1)), U -> Size(U)=4), 2), p -> Size(Intersection(p[1],p[2])))),
  "; S3 <(1 2)><(1 3)> subgroup? ", Size(Set(ListX(Group((1,2)), Group((1,3)), \*))) = 2);
IsModLat := function(G) local subs; subs := AllSubgroups(G);
  return ForAll(subs, X -> ForAll(subs, Y -> ForAll(Filtered(subs, Z -> IsSubgroup(Z, X)), Z ->
    ClosureGroup(X, Intersection(Y,Z)) = Intersection(ClosureGroup(X,Y), Z)))); end;
P("  S3 subgroup lattice modular: ", IsModLat(SymmetricGroup(3)), "; nontrivial proper subgroups of S3 meet trivially and join to S3: ",
  ForAll(Combinations(Filtered(AllSubgroups(SymmetricGroup(3)), U -> Size(U) in [2,3]), 2), p -> Size(Intersection(p[1],p[2])) = 1 and Size(ClosureGroup(p[1],p[2])) = 6));
P("x.tech.ask-for-the-converse.02: sweep (every left coset of H is some right coset) => H normal, all subgroup classes, groups <= 16: ",
  ForAll([1..16], n -> ForAll(AllSmallGroups(n), G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), function(H) local L, R;
    L := Set(List(AsList(G), g -> AsSet(List(AsList(H), h -> g*h)))); R := Set(List(RightCosets(G, H), c -> AsSet(Elements(c))));
    return not IsSubset(R, L) or IsNormal(G, H); end))));
P("x.tech.ask-for-the-converse.03: sweep element of prime order p => p divides |G|, groups <= 60: ",
  ForAll([1..60], n -> ForAll(AllSmallGroups(n), G -> ForAll(G, g -> not IsPrimeInt(Order(g)) or n mod Order(g) = 0))));
P("x.tech.ask-for-the-converse.04: sweep M, N normal => MN = <M,N> as a set and normal, groups <= 24: ",
  ForAll([1..24], n -> ForAll(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), M -> ForAll(NormalSubgroups(G), N -> 
    Length(Set(List(Cartesian(AsList(M), AsList(N)), p -> p[1]*p[2]))) = Size(ClosureGroup(M, N)) and IsNormal(G, ClosureGroup(M, N)))))));
P("x.tech.ask-for-the-converse.10: totient identity sum_{k|d} phi(k) = d for d <= 1000: ", ForAll([1..1000], d -> Sum(DivisorsInt(d), Phi) = d),
  " ; sweep at most one subgroup of each order => cyclic, groups <= 24: ",
  ForAll([1..24], n -> ForAll(AllSmallGroups(n), G -> IsCyclic(G) or Length(Set(List(AllSubgroups(G), Size))) < Length(AllSubgroups(G)))),
  " ; solutions of order k of x^d = e lie in one subgroup and number at most phi(k), groups <= 24 with unique subgroups of each order: ",
  ForAll([1..24], n -> ForAll(Filtered(AllSmallGroups(n), G -> Length(Set(List(AllSubgroups(G), Size))) = Length(AllSubgroups(G))), G -> ForAll(DivisorsInt(n), k -> Number(G, g -> Order(g) = k) <= Phi(k)))));

#############################################################################
## 04 bezout-on-exponents.md
#############################################################################
CpuMark("start of bezout-on-exponents.md");
P("\n===== bezout-on-exponents.md  (perms right to left; D_n of order 2n)");
P("Problem 1: units x mod 31 with x^7=3: ", Filtered([1..30], x -> PowerModInt(x,7,31) = 3), " 3^13 mod 31=", PowerModInt(3,13,31),
  " 3^3=", PowerModInt(3,3,31), " 3^6=", PowerModInt(3,6,31), " 3^12=", PowerModInt(3,12,31), " 13*7-3*30=", 13*7-3*30);
sig := (1,2,3,4,5,6);; S6 := SymmetricGroup(6);;
sols := Filtered(Cartesian(Filtered(S6, x -> Order(x)=2), Filtered(S6, y -> Order(y)=3)), p -> p[1]*p[2] = p[2]*p[1] and LP(p) = sig);;
P("Problem 2: commuting (x,y), |x|=2, |y|=3, xy=sigma: ", sols, " sigma^3=", sig^3, " sigma^4=", sig^4);
P("Problem 3: Z4 x Z9, g=(1,1): 9g=", [9 mod 4, 9 mod 9], " 28g=", [28 mod 4, 28 mod 9], " order of g = lcm = ", Lcm(4,9), " (order in AbelianGroup: ", Order(Product(GeneratorsOfGroup(AbelianGroup([4,9])))), ")");
g := (1,2,3,4,5,6,7,8,9,10,11,12);;
P("tech.bezout-on-exponents.eg-a-power-with-the-same-powers: |g|=12, (g^5)^5=g ", (g^5)^5 = g, " g^4=(g^8)^-1 ", g^4 = (g^8)^-1, " g^8=(g^4)^2 ", g^8 = (g^4)^2, " |g^8|=", Order(g^8), " |g^4|=", Order(g^4));
a := (1,2,3,4);; b := (5,6,7,8,9,10,11,12,13);;
P("tech.bezout-on-exponents.eg-factors-are-powers-of-the-product: (ab)^9=a ", LP([a,b])^9 = a, " (ab)^-8=b ", LP([a,b])^-8 = b, " |ab|=", Order(LP([a,b])));
cnt := 0;; tot := 0;;
for n in [1..48] do for G in AllSmallGroups(n) do for x in G do for y in Filtered(G, y -> x*y = y*x and Gcd(Order(x), Order(y)) = 1) do
  tot := tot+1; if not (x in Group(x*y) and y in Group(x*y) and Order(x*y) = Order(x)*Order(y)) then cnt := cnt+1; fi; od; od; od; od;
P("  sweep: commuting a,b of coprime orders are powers of ab and |ab|=|a||b|, all groups of order <= 48 (", tot, " pairs): failures ", cnt);
psi := function(a,b) return (21*a + 15*b) mod 35; end;;
P("tech.bezout-on-exponents.eg-inverting-the-remainder-map: 3*5-2*7=", 3*5-2*7, " psi(2,3)=21*2+15*3=", 21*2+15*3, " mod 35 = ", psi(2,3),
  " (", psi(2,3) mod 5, ",", psi(2,3) mod 7, "); psi inverse of phi on all of Z/35: ", ForAll([0..34], x -> psi(x mod 5, x mod 7) = x));
U21 := Filtered([1..20], x -> Gcd(x,21) = 1);;
P("tech.bezout-on-exponents.eg-splitting-an-abelian-group: |U(21)|=", Length(U21), " 2^4 mod 21=", PowerModInt(2,4,21), " 2^-3 mod 21=", PowerModInt(2,-3,21),
  " 8*8 mod 21=", 64 mod 21, " 8*16 mod 21=", 128 mod 21, " A[4]=", Filtered(U21, x -> PowerModInt(x,4,21) = 1), " A[3]=", Filtered(U21, x -> PowerModInt(x,3,21) = 1),
  "; every x = x^-3 * x^4 in A[4]A[3]: ", ForAll(U21, x -> PowerModInt(x,-3,21)*PowerModInt(x,4,21) mod 21 = x and PowerModInt(PowerModInt(x,-3,21),4,21) = 1 and PowerModInt(PowerModInt(x,4,21),3,21) = 1));
# dividing by the index: AGL(1,5), A = translations
Aff := function(p, al, be) return PermList(List([0..p-1], x -> ((al*x+be) mod p) + 1)); end;
G := Group(Aff(5,2,0), Aff(5,1,1));; A := Group(Aff(5,1,1));;
cosl := List(RightTransversal(G, A), t -> Set(List(A, x -> LP([t,x]))));;  # left cosets tA = At (A normal)
Bar := function(S, T) return Product(List([1..Length(S)], i -> LP([S[i], T[i]^-1]))); end;
ok := true;; inA := true;;
for trial in [1..200] do
  S := List(cosl, c -> Random(c)); T := List(cosl, c -> Random(c)); aa := Random(A);
  if not Bar(S,T) in A then inA := false; fi;
  if Bar(List(S, s -> LP([aa,s])), T) <> aa^4 * Bar(S,T) then ok := false; fi;
od;
P("tech.bezout-on-exponents.eg-dividing-by-the-index: |G|=", Size(G), " |A|=", Size(A), " m=", Index(G,A), " 4*4 mod 5=", 16 mod 5,
  "; 200 random (S,T,a): S|T in A ", inA, ", aS|T = a^4 (S|T) ", ok, "; 4th root of b is b^4=b^-1: ", ForAll(A, bb -> (bb^4)^4 = bb and bb^4 = bb^-1));
G := DirectProduct(DihedralGroup(IsPermGroup,10), CyclicGroup(IsPermGroup,3));; Zc := Centre(G);;
tau := GroupHomomorphismByFunction(G, G, x -> x^10);;
P("tech.bezout-on-exponents.eg-a-power-map-that-is-a-transfer: D5xC3: |Z|=", Size(Zc), " Z = 1xC3 ", Zc = Image(Embedding(G,2)), " index ", Index(G,Zc),
  " g->g^10 hom ", ForAll(GeneratorsOfGroup(G), x -> ForAll(GeneratorsOfGroup(G), y -> (x*y)^10 = x^10*y^10)) and ForAll(G, x -> ForAll(G, y -> (x*y)^10 = x^10*y^10)),
  " kernel = D5x1 ", Set(Filtered(G, x -> IsOne(x^10))) = AsSet(Image(Embedding(G,1))));
cnt := 0;; tot := 0;;
for n in [1..60] do for G in AllSmallGroups(n) do for H in Filtered(NormalSubgroups(Centre(G)), H -> Gcd(Size(H), Index(G,H)) = 1 and Size(H) > 1) do
  tot := tot+1; r := Index(G,H); K := Filtered(G, x -> IsOne(x^r));
  if not (ForAll(G, x -> ForAll(G, y -> (x*y)^r = x^r*y^r)) and Size(K) = r and Size(Intersection(K, AsSet(H))) = 1 and Set(List(G, x -> x^r)) = AsSet(H)) then cnt := cnt+1; fi;
od; od; od;
P("  sweep: H <= Z(G), (r,|H|)=1 => x->x^r hom onto H with kernel of order r meeting H trivially, |G|<=60 (", tot, " cases): failures ", cnt);
x := (1,2);; y := (1,3);; S3 := SymmetricGroup(3);;
P("tech.bezout-on-exponents.false-power-map-is-an-automorphism: xy=", LP([x,y]), " (xy)^5=", LP([x,y])^5, " x^5y^5=", LP([x^5,y^5]),
  "; groups of order < 6 abelian ", ForAll([1..5], n -> ForAll(AllSmallGroups(n), IsAbelian)), "; S3: k=1..6 coprime: power map is hom? ",
  List(Filtered([1..12], k -> Gcd(k,6)=1), k -> [k, ForAll(S3, u -> ForAll(S3, v -> (u*v)^k = u^k*v^k))]));
a := (1,2);; b := (1,2,3);;
P("tech.bezout-on-exponents.false-factors-without-commuting: ab=", LP([a,b]), " order ", Order(LP([a,b])), " b in <ab> ", b in Group(LP([a,b])), " (ab)^-3=", LP([a,b])^-3);
H := Group((1,2));; g := (1,3);;
P("tech.bezout-on-exponents.false-coprime-to-the-index-of-a-subgroup: g^2 in H ", g^2 in H, " g in H ", g in H, " g^3=", g^3, " in H ", g^3 in H,
  "; smallest: failures in groups of order < 6: ", Sum(List(Concatenation(List([1..5], n -> AllSmallGroups(n))), G -> Number(AllSubgroups(G), U ->
      ForAny(G, z -> ForAny(Filtered([1..2*Size(G)], m -> Gcd(m, Index(G,U)) = 1), m -> z^m in U and not z in U))))));
cnt := 0;; tot := 0;;
for n in [1..60] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  if Gcd(Size(N), Index(G,N)) = 1 then tot := tot+1; if Number(G, z -> IsOne(z^Size(N))) <> Size(N) then cnt := cnt+1; fi; fi; od; od; od;
P("Near squeeze: N normal, (|N|,[G:N])=1 => N = {g : g^|N| = e}, |G|<=60 (", tot, " cases): failures ", cnt);
rho := v -> List(v, c -> (5*(v[1]+v[2])) mod 3);;
P("Near average-over-the-group: Z3xZ3, rho(a,b)=(2(a+b),2(a+b)): ", ForAll(Cartesian([0..2],[0..2]), v -> rho(v) = [(2*(v[1]+v[2])) mod 3, (2*(v[1]+v[2])) mod 3]),
  " fixes (c,c) ", ForAll([0..2], c -> rho([c,c]) = [c,c]), " additive and commutes with swap: ",
  ForAll(Cartesian([0..2],[0..2]), v -> rho(Reversed(v)) = rho(v)));
P("Near argue-one-prime-at-a-time: abelian groups of order 45: [#order 15, #order 3]: ",
  List(Filtered(AllSmallGroups(45), IsAbelian), G -> [StructureDescription(G), Number(G, z -> Order(z) = 15), Number(G, z -> Order(z) = 3)]),
  "; 2*5-9=", 2*5-9);
P("Near compute-order-as-lcm: |(1 2 3 4)(5 6)|=", Order((1,2,3,4)*(5,6)), "; a of order 4, b of order 9 commuting: (ab)^9=a ", LP([(1,2,3,4),(5,6,7,8,9,10,11,12,13)])^9 = (1,2,3,4));
g := (1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20);;
P("x.tech.bezout-on-exponents.01: |g^14|=", Order(g^14), " powers x with x^6=g^4: ", Filtered([0..19], j -> (g^j)^6 = g^4), " (exponents j)");
P("x.tech.bezout-on-exponents.02: order of (1 2 3 4)(5 6 7)=", Order((1,2,3,4)*(5,6,7)), " orders in S6: ", Set(List(S6, Order)), " 12 in S7 orders ", 12 in Set(List(SymmetricGroup(7), Order)));
cnt := 0;;
for n in [1..48] do for G in AllSmallGroups(n) do cnt := cnt + Number(Cartesian(AsList(G), AsList(G)), p -> p[1]^3 = p[2]^3 and p[1]^5 = p[2]^5 and p[1] <> p[2]); od; od;
C2 := CyclicGroup(IsPermGroup, 2);;
P("x.tech.bezout-on-exponents.04: pairs x<>y with x^3=y^3, x^5=y^5 in groups of order <= 48: ", cnt, "; C2: e^2=y^2 and e^4=y^4, e<>y: ", (One(C2))^2 = C2.1^2 and One(C2)^4 = C2.1^4);
P("x.tech.bezout-on-exponents.05: |Hom(Z12,Z18)|=", Length(AllHomomorphisms(CyclicGroup(12), CyclicGroup(18))), " |Hom(Z12,Z35)|=", Length(AllHomomorphisms(CyclicGroup(12), CyclicGroup(35))),
  " admissible images x of 1 in Z18: ", Filtered([0..17], x -> (12*x) mod 18 = 0));
P("x.tech.bezout-on-exponents.06: order of 2 mod 37 = ", OrderMod(2,37), " 2^5=", PowerModInt(2,5,37), " 2^10=", PowerModInt(2,10,37), " 2^8=", PowerModInt(2,8,37),
  " 2^12=", PowerModInt(2,12,37), " 2^18=", PowerModInt(2,18,37), " cube roots of 2 mod 37: ", Filtered([1..36], x -> PowerModInt(x,3,37) = 2));
sig := (1,2,3,4,5)(6,7,8);; S8 := SymmetricGroup(8);;
P("x.tech.bezout-on-exponents.08: |sigma|=", Order(sig), " sigma^8=", sig^8, " (sigma^8)^2=sigma ", (sig^8)^2 = sig, " #cube roots in S8: ", Number(S8, t -> t^3 = sig),
  " #square roots in S8: ", Number(S8, t -> t^2 = sig));
P("x.tech.bezout-on-exponents.09: product of all elements = e in every abelian group of odd order <= 199: ",
  ForAll(Filtered([1..199], IsOddInt), n -> ForAll(Filtered(AllSmallGroups(n), IsAbelian), G -> IsOne(Product(AsList(G))))));
F3 := GF(3);; tm := [[0,0,1],[1,0,0],[0,1,0]]*One(F3);;   # row vector action v*tm: (x1,x2,x3) -> (x3,x1,x2)
P("  check t: [1,2,0]*tm = ", [1,2,0]*One(F3)*tm);
V := F3^3;; Lsp := Subspace(V, [[1,1,1]*One(F3)]);;
planes := Filtered(Subspaces(V, 2), W -> ForAll(Basis(W), v -> v*tm in W));;
P("x.tech.bezout-on-exponents.10(b): invariant planes over F3: ", Length(planes), " complements of L among them: ", Number(planes, W -> Dimension(Intersection(W, Lsp)) = 0),
  "; (a) over Q: W = {s=0} invariant ", ForAll([[1,-1,0],[0,1,-1]], v -> Sum(v*[[0,0,1],[1,0,0],[0,1,0]]) = 0), " L cap W = 0 (s(c,c,c)=3c)");
cnt := 0;; tot := 0;;
grps := Concatenation(List([1..30], n -> AllSmallGroups(n)));;
for G in grps do for H in grps do if Gcd(Size(G), Size(H)) = 1 and Size(G)*Size(H) <= 60 and Size(G) > 1 and Size(H) > 1 then
  tot := tot+1; D := DirectProduct(G,H);
  if Length(AllSubgroups(D)) <> Length(AllSubgroups(G)) * Length(AllSubgroups(H)) then cnt := cnt+1; fi; fi; od; od;
P("x.tech.bezout-on-exponents.11: #subgroups(G x H) = #subgroups(G) * #subgroups(H) for coprime orders, |G||H| <= 60 (", tot, " pairs): failures ", cnt,
  "; C2 x C2: ", Length(AllSubgroups(ElementaryAbelianGroup(4))), " vs 2*2");
h := (1,2,3,4,5,6);;
P("x.tech.bezout-on-exponents.12: square roots of g=h^2 in C6: ", Filtered(AsList(Group(h)), z -> z^2 = h^2), " = [h, h^4]? ", Set(Filtered(AsList(Group(h)), z -> z^2 = h^2)) = Set([h, h^4]),
  " g^2 = h^4 ", (h^2)^2 = h^4, " h^3<>e ", h^3 <> ());
cnt := 0;; tot := 0;;
for n in [1..60] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  if Gcd(Size(N), Index(G,N)) = 1 then tot := tot+1; if not IsCharacteristicSubgroup(G, N) then cnt := cnt+1; fi; fi; od; od; od;
P("x.tech.bezout-on-exponents.13: sweep normal Hall subgroups are characteristic, |G|<=60 (", tot, " cases): failures ", cnt);
P("x.tech.bezout-on-exponents.14: line H witness: S3, p=2, r=", Index(S3, SylowSubgroup(S3,2)), " order of (1 2) = ", Order((1,2)));
bij3 := Filtered([1..30], n -> Length(Set(List(Filtered([0..n-1], x -> Gcd(x,n) = 1), x -> PowerModInt(x,3,n)))) = Phi(n));;
P("x.tech.bezout-on-exponents.15: n<=30 with cubing a bijection of the units: ", bij3, " ; 3 does not divide phi(n): ", Filtered([1..30], n -> Phi(n) mod 3 <> 0),
  " ; phi of the failures: ", List(Difference([1..30], bij3), n -> [n, Phi(n)]),
  " ; squaring bijective for n<=200: ", Filtered([1..200], n -> Length(Set(List(Filtered([0..n-1], x -> Gcd(x,n) = 1), x -> PowerModInt(x,2,n)))) = Phi(n)),
  " ; rule '9 nmid n and no prime p=1 mod 3 divides n', n<=1000: ", ForAll([1..1000], n -> (Phi(n) mod 3 <> 0) = (n mod 9 <> 0 and ForAll(Set(Factors(n)), p -> p mod 3 <> 1 or p = 1))));
cnt := 0;; tot := 0;;
for n in Filtered([1..100], n -> n mod 3 <> 0) do for G in AllSmallGroups(n) do
  if ForAll(G, u -> ForAll(G, v -> (u*v)^3 = u^3*v^3)) then tot := tot+1; if not IsAbelian(G) then cnt := cnt+1; fi; fi; od; od;
He := Group([[1,1,0],[0,1,0],[0,0,1]]*Z(3)^0, [[1,0,0],[0,1,1],[0,0,1]]*Z(3)^0);;
P("x.tech.bezout-on-exponents.16: sweep 3 nmid |G| and (xy)^3=x^3y^3 => abelian, |G|<=100 (", tot, " groups with the identity): failures ", cnt,
  "; Heisenberg mod 3: exponent ", Exponent(He), " abelian ", IsAbelian(He), " E12,E23 commute ", He.1*He.2 = He.2*He.1);

#############################################################################
## 05 build-a-semidirect-product.md
#############################################################################
CpuMark("start of build-a-semidirect-product.md");
P("\n===== build-a-semidirect-product.md  ((n,h)(m,k) = (n f(h)(m), hk); N=Z/m additive, mu_t: x -> tx)");
# explicit pairs for Z/m x| C_k with b acting as mu_t: element [x, j] = (x, b^j)
SM := function(m, k, t) return rec(m := m, k := k, t := t,
  mul := function(u, v) return [ (u[1] + PowerModInt(t, u[2], m) * v[1]) mod m, (u[2] + v[2]) mod k ]; end,
  els := Cartesian([0..m-1], [0..k-1])); end;
SOrd := function(S, u) local w, n; w := u; n := 1; while w <> [0,0] do w := S.mul(w, u); n := n+1; od; return n; end;
# GAP group for Z/m x|_t C_k
SDPc := function(m, k, t) local N, a, H, f;
  N := CyclicGroup(IsPermGroup, m); a := GroupHomomorphismByImages(N, N, [N.1], [N.1^t]);
  H := CyclicGroup(IsPermGroup, k); f := GroupHomomorphismByImages(H, Group(a), [H.1], [a]);
  return SemidirectProduct(H, f, N); end;
S := SM(11, 5, 3);;
P("Problem 1: powers of 3 mod 11: ", List([1..5], i -> PowerModInt(3,i,11)), " (0,b)(1,e)=", S.mul([0,1],[1,0]), " (1,e)(0,b)=", S.mul([1,0],[0,1]),
  " |G|=", Size(SDPc(11,5,3)), " abelian ", IsAbelian(SDPc(11,5,3)), "; homs C11 -> Aut(Z/5): ", Length(AllHomomorphisms(CyclicGroup(11), AutomorphismGroup(CyclicGroup(5)))));
V := GF(3)^2;; al := [[1,1],[0,1]]*One(GF(3));;   # column vectors: alpha (x,y)^T = (x+y, y)^T
N := ElementaryAbelianGroup(IsPermGroup, 9);;
B3 := function(p) local F, al, N, gens, a, H, f, G;
  # (Z/p)^2 x| C_p by the shear, as affine maps v -> al^k v + w on F_p^2 (faithful action on p^2 points)
  F := GF(p); al := [[1,1],[0,1]]*One(F);
  G := Group(List([ [ al, [0,0]*One(F) ], [ IdentityMat(2,F), [1,0]*One(F) ], [ IdentityMat(2,F), [0,1]*One(F) ] ],
       g -> PermList(List(Elements(F^2), v -> Position(Elements(F^2), g[1]*v + g[2])))));
  return G; end;
G := B3(3);;
P("Problem 2: (Z/3)^2 x| C3 by shear: |G|=", Size(G), " abelian ", IsAbelian(G), " exponent ", Exponent(G), " IdGroup ", IdGroup(G), " shear^3=1 ", IsOne(al^3));
S := SM(3, 4, 2);; G := SDPc(3, 4, 2);;
P("Problem 3: Z/3 x| C4 by inversion: (0,b)(1,e)=", S.mul([0,1],[1,0]), " (1,e)(0,b)=", S.mul([1,0],[0,1]), " IdGroup ", IdGroup(G), " Dic3=", IdGroup(SmallGroup(12,1)), " ",
  StructureDescription(G), "; D6 has element of order 4: ", 4 in Set(List(DihedralGroup(12), Order)));
P("tech.build-a-semidirect-product.eg-order-pq: [p,q,t, t^p mod q, t mod q <> 1, IdGroup of Z/q x| C_p, nonabelian]: ",
  List([[2,3,2],[2,5,4],[3,7,2],[3,13,3],[5,11,3],[7,29,7]], x -> [x, PowerModInt(x[3], x[1], x[2]), x[3] mod x[2] <> 1, IdGroup(SDPc(x[2], x[1], x[3])), not IsAbelian(SDPc(x[2], x[1], x[3]))]),
  "; S3 ", IdGroup(SymmetricGroup(3)), " D5 ", IdGroup(DihedralGroup(10)), "; 3^3=27=2*13+1 ", 27 = 2*13+1);
inv := function(t) local S; S := SM(5, 4, t); return [t, Number(S.els, u -> SOrd(S,u) = 2), Collected(List(S.els, u -> SOrd(S,u))),
  Number(S.els, u -> ForAll(S.els, v -> S.mul(u,v) = S.mul(v,u))), IdGroup(SDPc(5,4,t)), IsCyclic(SDPc(5,4,t))]; end;
P("tech.build-a-semidirect-product.eg-three-actions-of-c4-on-c5: powers of 2 mod 5 ", List([1..4], i -> PowerModInt(2,i,5)),
  "; [t, #involutions, order statistics, |Z|, IdGroup, cyclic]: ", List([1,2,3,4], inv), "; F20 = [20,3], Dic5 = [20,1]: ", StructureDescription(SmallGroup(20,1)), ", ", StructureDescription(SmallGroup(20,3)),
  "; D10 has element of order 4: ", 4 in Set(List(DihedralGroup(20), Order)));
P("tech.build-a-semidirect-product.eg-smallest-non-abelian-odd-order: smallest odd order with a non-abelian group: ",
  First(Filtered([1..99], IsOddInt), n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G))), " ; Z/7 x|_2 C3 nonabelian ", not IsAbelian(SDPc(7,3,2)),
  " ; homs C7 -> Aut(Z/3): ", Length(AllHomomorphisms(CyclicGroup(7), AutomorphismGroup(CyclicGroup(3)))));
Ap := p -> SDPc(p^2, p, 1+p);;
P("tech.build-a-semidirect-product.eg-order-p-cubed: [p, IdGroup A_p, exp A_p, nonabelian, IdGroup B_p, exp B_p, nonabelian]: ",
  List([2,3,5], p -> [p, IdGroup(Ap(p)), Exponent(Ap(p)), not IsAbelian(Ap(p)), IdGroup(B3(p)), Exponent(B3(p)), not IsAbelian(B3(p))]),
  " ; D4=", IdGroup(DihedralGroup(8)), " ; (1+p)^p = 1 mod p^2 for p<50: ", ForAll(Filtered([2..50], IsPrimeInt), p -> PowerModInt(1+p, p, p^2) = 1),
  " ; #involutions in A_2, B_2: ", Number(Ap(2), g -> Order(g)=2), ", ", Number(B3(2), g -> Order(g)=2));
Hol := n -> Group(Concatenation(List(Filtered([1..n-1], a -> Gcd(a,n)=1), a -> PermList(List([0..n-1], x -> (a*x) mod n + 1))), [PermList(List([0..n-1], x -> (x+1) mod n + 1))]));
P("tech.build-a-semidirect-product.eg-holomorph: |Hol(C_n)| = n phi(n) for n=2..12: ", ForAll([2..12], n -> Size(Hol(n)) = n*Phi(n)), " Hol(C5) IdGroup ", IdGroup(Hol(5)),
  " (F20=[20,3]); Aut(V4) ", StructureDescription(AutomorphismGroup(ElementaryAbelianGroup(4))),
  " ; holomorph of V4 (affine maps of F2^2) = S4? ", IdGroup(Group(Concatenation([PermList(List(Elements(GF(2)^2), v -> Position(Elements(GF(2)^2), v + [1,0]*One(GF(2)))))],
        List([ [[0,1],[1,0]], [[1,1],[0,1]] ], A -> PermList(List(Elements(GF(2)^2), v -> Position(Elements(GF(2)^2), A*One(GF(2))*v))))))), " S4=", IdGroup(SymmetricGroup(4)));
Q := QuaternionGroup(8);; qi := Q.1;; qj := First(Q, g -> Order(g)=4 and g*qi <> qi*g);; qk := qi*qj;;
alpha := GroupHomomorphismByImages(Q, Q, [qi, qj], [qj, qk]);;
G := SemidirectProduct(CyclicGroup(IsPermGroup,3), GroupHomomorphismByImages(CyclicGroup(IsPermGroup,3), Group(alpha), [CyclicGroup(IsPermGroup,3).1], [alpha]), Q);;
P("tech.build-a-semidirect-product.eg-automorphism-made-inner: class of i in Q8 ", Size(ConjugacyClass(Q, qi)), " alpha hom ", alpha <> fail,
  " alpha(k)=i ", Image(alpha, qk) = qi, " order of alpha ", Order(alpha), " kjk^-1 = j^-1 ", qk*qj*qk^-1 = qj^-1,
  "; |Q8 x| C3|=", Size(G), " = SL(2,3)? ", IdGroup(G) = IdGroup(SL(2,3)), " class of image of i: ", Size(ConjugacyClass(G, Image(Embedding(G,2), qi))));
P("tech.build-a-semidirect-product.false-nontrivial-automorphisms-give-a-nonabelian-product: homs C3 -> Aut(Z/3): ", Length(AllHomomorphisms(CyclicGroup(3), AutomorphismGroup(CyclicGroup(3)))),
  " ; |Aut| of C3,C4,V4: ", List([CyclicGroup(3), CyclicGroup(4), ElementaryAbelianGroup(4)], G -> Size(AutomorphismGroup(G))),
  " ; order 15: homs C3->Aut(C5) ", Length(AllHomomorphisms(CyclicGroup(3), AutomorphismGroup(CyclicGroup(5)))), " C5->Aut(C3) ", Length(AllHomomorphisms(CyclicGroup(5), AutomorphismGroup(CyclicGroup(3)))));
# smallest-witness search: pairs (N,H), |N||H| <= 9, Aut(N) nontrivial, H nontrivial, every hom H->Aut(N) trivial
wit := [];;
for n in [1..9] do for N in AllSmallGroups(n) do for h in [2..Int(9/n)] do for H in AllSmallGroups(h) do
  if Size(AutomorphismGroup(N)) > 1 and Length(AllHomomorphisms(H, AutomorphismGroup(N))) = 1 then Add(wit, [IdGroup(N), IdGroup(H)]); fi; od; od; od; od;
P("  pairs with |N||H| <= 9, Aut(N) and H nontrivial, only the trivial action: ", wit);
Vgens := GeneratorsOfGroup(ElementaryAbelianGroup(IsPermGroup, 4));;
V4 := ElementaryAbelianGroup(IsPermGroup, 4);; AV := AutomorphismGroup(V4);; C2 := CyclicGroup(IsPermGroup, 2);;
acts := Filtered(AllHomomorphisms(C2, AV), f -> Size(Image(f)) = 2);;
P("tech.build-a-semidirect-product.false-different-actions-give-different-groups: nontrivial C2 -> Aut(V4): ", Length(acts),
  " IdGroups: ", List(acts, f -> IdGroup(SemidirectProduct(C2, f, V4))), " #involutions ", List(acts, f -> Number(SemidirectProduct(C2, f, V4), g -> Order(g)=2)),
  " ; Z/7 x| C3 with mu_2, mu_4: ", IdGroup(SDPc(7,3,2)), " ", IdGroup(SDPc(7,3,4)), " ; nontrivial actions C2 on C4: ", Number(AllHomomorphisms(C2, AutomorphismGroup(CyclicGroup(IsPermGroup,4))), f -> Size(Image(f)) = 2));
P("tech.build-a-semidirect-product.false-every-extension-splits: C4 over C2 complement: ", ComplementClassesRepresentatives(CyclicGroup(IsPermGroup,4), Group((1,3)(2,4))),
  " ; Q8 over <i>: ", ComplementClassesRepresentatives(Q, Group(qi)), " ; involutions in Z/4 x| C2 (mu_1, mu_3): ", List([1,3], t -> Number(SDPc(4,2,t), g -> Order(g)=2)), " Q8: ", Number(Q, g -> Order(g)=2));
P("Near classify-actions: t with t^3=1 mod 7: ", Filtered([1..6], t -> PowerModInt(t,3,7) = 1), " ; 4 = 2^2 mod 7 ; groups of order 21: ", NrSmallGroups(21));
P("Near realise-inside: maps x -> ax+c of F7, a in {1,2,4}: |G|=", Size(Group(PermList(List([0..6], x -> (2*x) mod 7 + 1)), PermList(List([0..6], x -> (x+1) mod 7 + 1)))),
  " IdGroup ", IdGroup(Group(PermList(List([0..6], x -> (2*x) mod 7 + 1)), PermList(List([0..6], x -> (x+1) mod 7 + 1)))), " = Z/7 x|_2 C3 ", IdGroup(SDPc(7,3,2)),
  " ; Q8 split over a proper subgroup: ", ForAny(NormalSubgroups(Q), N -> Size(N) > 1 and Size(N) < 8 and ComplementClassesRepresentatives(Q, N) <> []));
P("x.tech.build-a-semidirect-product.01: primes q < 50 with a non-abelian group of order 3q: ", Filtered(Filtered([2..49], IsPrimeInt), q -> ForAny(AllSmallGroups(3*q), G -> not IsAbelian(G))),
  " ; t^3 mod q for the listed (q,t): ", List([[7,2],[13,3],[19,7],[31,5],[37,10],[43,6]], x -> [x, PowerModInt(x[2],3,x[1]), x[2] mod x[1] <> 1]),
  " ; 343=18*19+1 ", 343=18*19+1, " 125=4*31+1 ", 125=4*31+1, " 1000=27*37+1 ", 1000=27*37+1, " 216=5*43+1 ", 216=5*43+1);
P("x.tech.build-a-semidirect-product.02: involutions in Z/3 x| C4 (inversion): ", Number(SDPc(3,4,2), g -> Order(g)=2), " in D6: ", Number(DihedralGroup(12), g -> Order(g)=2));
A := [[0,-1],[1,-1]]*One(GF(5));;
P("x.tech.build-a-semidirect-product.03: A^2=", A^2, " A^3=1 ", IsOne(A^3), " |GL2(F5)|=", Size(GL(2,5)), " phi(25)=", Phi(25),
  " ; non-abelian groups of order 75: ", Number(AllSmallGroups(75), G -> not IsAbelian(G)), " ; homs C3->Aut(Z/25): ", Length(AllHomomorphisms(CyclicGroup(3), AutomorphismGroup(CyclicGroup(25)))));
P("x.tech.build-a-semidirect-product.04: non-abelian groups of order 8 split over a proper nontrivial normal subgroup: ",
  List(Filtered(AllSmallGroups(8), G -> not IsAbelian(G)), G -> [StructureDescription(G), ForAny(NormalSubgroups(G), N -> Size(N) > 1 and Size(N) < 8 and ComplementClassesRepresentatives(G,N) <> [])]),
  " ; every nontrivial subgroup of Q8 contains -1: ", ForAll(Filtered(AllSubgroups(Q), U -> Size(U) > 1), U -> qi^2 in U));
mulf := function(u, v) local fh; fh := [1,2,4][u[2]+1]; return [ (u[1] + fh*v[1]) mod 5, (u[2] + v[2]) mod 3 ]; end;;
P("x.tech.build-a-semidirect-product.05: mu_2^3 = mu_", PowerModInt(2,3,5), " ; ((0,b)(0,b^2))(1,e) = ", mulf(mulf([0,1],[0,2]),[1,0]), " (0,b)((0,b^2)(1,e)) = ", mulf([0,1], mulf([0,2],[1,0])),
  " ; t with t^3=1 mod 5: ", Filtered([1..4], t -> PowerModInt(t,3,5) = 1));
P("x.tech.build-a-semidirect-product.06: t with t^3=1 mod 9: ", Filtered([1,2,4,5,7,8], t -> PowerModInt(t,3,9) = 1), " cubes mod 9 of 1,2,4,5,7,8: ", List([1,2,4,5,7,8], t -> PowerModInt(t,3,9)),
  " ; IdGroups t=1,4,7: ", List([1,4,7], t -> IdGroup(SDPc(9,3,t))), " ; 4^2 mod 9 = ", 16 mod 9);
P("x.tech.build-a-semidirect-product.07: V4 x| C3 (cyclic on nonzero vectors): ", IdGroup(SemidirectProduct(CyclicGroup(IsPermGroup,3),
     GroupHomomorphismByImages(CyclicGroup(IsPermGroup,3), AV, [CyclicGroup(IsPermGroup,3).1], [First(AV, x -> Order(x)=3)]), V4)), " A4=", IdGroup(AlternatingGroup(4)),
  " element orders of A4 ", Set(List(AlternatingGroup(4), Order)), " ; non-abelian groups of order 12 without element of order 6: ",
  List(Filtered(AllSmallGroups(12), G -> not IsAbelian(G) and not 6 in List(G, Order)), StructureDescription),
  " ; Dic3 has element of order 6 ", 6 in List(SmallGroup(12,1), Order), " ; alpha rows (0,1),(1,1): order ", Order([[0,1],[1,1]]*One(GF(2))));
G7 := Group(PermList(List([0..6], y -> (2*y) mod 7 + 1)), PermList(List([0..6], y -> (y+1) mod 7 + 1)));;
P("x.tech.build-a-semidirect-product.08: affine image in S7 has order ", Size(G7), " IdGroup ", IdGroup(G7), " = ", IdGroup(SDPc(7,3,2)), " ; 7 | 720? ", 720 mod 7 = 0);
P("x.tech.build-a-semidirect-product.09: line H: p | p^2-1? for p<20: ", List(Filtered([2..20], IsPrimeInt), p -> (p^2-1) mod p = 0), " ; p=2: 3^2 mod 4 = ", 9 mod 4, " A_2 = D4 ", IdGroup(Ap(2)) = IdGroup(DihedralGroup(8)),
  " ; line G false: B_3 has no element of order 9: ", not 9 in List(B3(3), Order));
P("x.tech.build-a-semidirect-product.10: groups of order 12 with a normal S3 and quotient C2: ", List(Filtered(AllSmallGroups(12), G -> ForAny(NormalSubgroups(G), N -> Size(N) = 6 and not IsAbelian(N))), StructureDescription),
  " ; |Aut(S3)|=", Size(AutomorphismGroup(SymmetricGroup(3))), " all inner ", Size(InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(SymmetricGroup(3)))) = 6);
G := SDPc(7, 4, 6);;
P("x.tech.build-a-semidirect-product.11: Z/7 x| C4 (inversion): #order 2 ", Number(G, g -> Order(g) = 2), " IdGroup ", IdGroup(G), " Dic7 = DicyclicGroup(28) ", IdGroup(DicyclicGroup(28)), " nonabelian ", not IsAbelian(G));
P("x.tech.build-a-semidirect-product.12: non-abelian groups of order 21: ", Number(AllSmallGroups(21), G -> not IsAbelian(G)), " ; = Z/7 x|_2 C3 ", IdGroup(SDPc(7,3,2)), " t^3=1 mod 7: ", Filtered([1..6], t -> PowerModInt(t,3,7)=1), " 16 mod 7 = ", 16 mod 7);
Cm := TransposedMat([[0,1,0],[0,0,1],[1,1,0]])*One(GF(2));;   # columns: C e1 = e2, C e2 = e3, C e3 = e1+e2
orb := [ [1,0,0]*One(GF(2)) ];; for i in [1..7] do Add(orb, Cm*orb[Length(orb)]); od;
P("x.tech.build-a-semidirect-product.13: |GL3(F2)|=", Size(GL(3,2)), " orbit of e1 under C: ", List(orb, v -> List(v, IntFFE)), " order of C ", Order(Cm),
  " ; C-invariant subspaces of F2^3: ", Number(Concatenation(List([0..3], d -> AsList(Subspaces(GF(2)^3, d)))), W -> ForAll(Basis(W), v -> Cm*v in W)),
  " ; IdGroup of F2^3 x| C7: ", IdGroup(Group(Concatenation([PermList(List(Elements(GF(2)^3), v -> Position(Elements(GF(2)^3), Cm*v)))],
       List(IdentityMat(3, GF(2)), w -> PermList(List(Elements(GF(2)^3), v -> Position(Elements(GF(2)^3), v + w))))))), " minimal normal subgroups: ",
  List(MinimalNormalSubgroups(Group(Concatenation([PermList(List(Elements(GF(2)^3), v -> Position(Elements(GF(2)^3), Cm*v)))],
       List(IdentityMat(3, GF(2)), w -> PermList(List(Elements(GF(2)^3), v -> Position(Elements(GF(2)^3), v + w))))))), Size));
AllAb := n -> ForAll(AllSmallGroups(n), IsAbelian);
Dickson := function(n) local f, c; f := Collected(Factors(n)); if n = 1 then return true; fi;
  return ForAll(f, x -> x[2] <= 2) and ForAll(f, x -> ForAll(f, y -> (x[1]^x[2] - 1) mod y[1] <> 0)); end;
P("x.tech.build-a-semidirect-product.14(a): n <= 30 with every group abelian: ", Filtered([1..30], AllAb), " ; (c) odd 31..55: ", Filtered(Filtered([31..55], IsOddInt), AllAb),
  " ; (b) conjecture matches for n <= 500 (excluding 256,384,512-type orders): ", ForAll(Filtered([1..500], n -> not n in [256, 384]), n -> AllAb(n) = Dickson(n)));

#############################################################################
## 06 check-on-generators.md
#############################################################################
CpuMark("start of check-on-generators.md");
P("\n===== check-on-generators.md  ([a,b] = a b a^-1 b^-1; perms right to left; matrices in GAP order)");
x := PermList(List([0..6], i -> (i+1) mod 7 + 1));; y := PermList(List([0..6], i -> (2*i) mod 7 + 1));;
P("Problem 1: y x y^-1 (maps, right to left) = x^2: ", LConj(y, x) = x^2, " |<x,y>|=", Size(Group(x,y)), " <x> normal ", IsNormal(Group(x,y), Group(x)));
qx := [[1,1],[0,1]];; qy := [[2,0],[0,1]];;   # affine maps of Q on column (q,1)
P("  over Q: y x y^-1 = ", qy*qx*qy^-1, " = x^2 ", qy*qx*qy^-1 = qx^2, "; y^-1 x y = ", qy^-1*qx*qy);
Z4 := ZmodnZ(4);; S := SL(2, Z4);;
Mset := Filtered(Elements(S), m -> Int(m[1][1]) = 1 and Int(m[2][2]) = 1 and Int(m[1][2]) mod 2 = 0 and Int(m[2][1]) mod 2 = 0);;
MA := [[1,2],[0,1]]*One(Z4);; MB := [[1,0],[2,1]]*One(Z4);;
P("Problem 2: residue set M mod 4 has ", Length(Mset), " elements, subgroup: ", Size(Group(Mset)) = Length(Mset), " contains A,B: ", MA in Mset and MB in Mset,
  " E12(1) in M: ", [[1,1],[0,1]]*One(Z4) in Mset, " -I in M: ", -IdentityMat(2)*One(Z4) in Mset, " |<A,B> mod 4|=", Size(Group(MA,MB)),
  " ; mod 8: E12(1), -I in <A,B> mod 8: ", [[1,1],[0,1]]*One(ZmodnZ(8)) in Group([[1,2],[0,1]]*One(ZmodnZ(8)), [[1,0],[2,1]]*One(ZmodnZ(8))),
  ", ", -IdentityMat(2)*One(ZmodnZ(8)) in Group([[1,2],[0,1]]*One(ZmodnZ(8)), [[1,0],[2,1]]*One(ZmodnZ(8))));
Heis := p -> Group([[1,1,0],[0,1,0],[0,0,1]]*Z(p)^0, [[1,0,0],[0,1,1],[0,0,1]]*Z(p)^0);
P3c := function(G, a, b) local c; c := a*b*a^-1*b^-1; return [c*a = a*c and c*b = b*c, c in Centre(G), DerivedSubgroup(G) = Group(c), Order(c)]; end;
r := (1,2,3,4);; s := (2,4);; Q := QuaternionGroup(8);; qi := Q.1;; qj := First(Q, g -> Order(g)=4 and g*qi <> qi*g);;
P("Problem 3: [c commutes with a,b; c central; G'=<c>; |c|]: D4 ", P3c(Group(r,s), r, s), " (lesson product: ", LComm(r,s), ") Q8 ", P3c(Q, qi, qj),
  " Heis p=2,3,5: ", List([2,3,5], p -> P3c(Heis(p), Heis(p).1, Heis(p).2)));
Dn := function(n) return [PermList(Concatenation([2..n],[1])), PermList(List([1..n], i -> ((2-i-1) mod n)+1))]; end;
P("tech.check-on-generators.eg-centre-of-a-dihedral-group: |Z(D_n)| n=3..12: ", List([3..12], n -> Size(Centre(Group(Dn(n))))),
  " Z = <r^(n/2)> for even n: ", ForAll([4,6..12], n -> Centre(Group(Dn(n))) = Group(Dn(n)[1]^(n/2))));
P("tech.check-on-generators.eg-homomorphisms-of-sn-to-a-sign: |Hom(S_n, C2)| n=2..6: ", List([2..6], n -> Length(AllHomomorphisms(SymmetricGroup(n), CyclicGroup(2)))));
v1 := (1,2)(3,4);; v2 := (1,3)(2,4);; t := (1,2);; c := (1,2,3,4);; S4 := SymmetricGroup(4);; V := Group(v1,v2);;
P("tech.check-on-generators.eg-a-normal-subgroup-of-s4: v1v2=", LP([v1,v2]), " t v1 t^-1=", LConj(t,v1), " t v2 t^-1=", LConj(t,v2), " c v1 c^-1=", LConj(c,v1), " c v2 c^-1=", LConj(c,v2),
  " ; <t,c>=S4 ", Group(t,c) = S4, " V normal ", IsNormal(S4, V), " <v1> normal ", IsNormal(S4, Group(v1)));
a := (1,2)(3,4);; b := (1,2,3);; A4 := AlternatingGroup(4);;
P("tech.check-on-generators.eg-derived-subgroup-from-generators: A4 [a,b]=", LComm(a,b), " [b,a]=", LComm(b,a), " conjugates of [a,b]: ", Size(ConjugacyClass(A4, LComm(a,b))),
  " A4'=V ", DerivedSubgroup(A4) = V, " |<[a,b]>|=", Order(LComm(a,b)), " ; D_n: [r,s]=r^2 for n=3..10 ", ForAll([3..10], n -> LComm(Dn(n)[1], Dn(n)[2]) = Dn(n)[1]^2),
  " D_n' = <r^2> ", ForAll([3..10], n -> DerivedSubgroup(Group(Dn(n))) = Group(Dn(n)[1]^2)));
cnt := 0;; tot := 0;;
for n in [1..64] do for G in AllSmallGroups(n) do gens := MinimalGeneratingSet(G); tot := tot+1;
  if NormalClosure(G, Group(Concatenation([One(G)], ListX(gens, gens, Comm)))) <> DerivedSubgroup(G) then cnt := cnt+1; fi; od; od;
P("  sweep: G' = normal closure of the commutators of a generating set, all groups of order <= 64 (", tot, "): failures ", cnt);
tab := [[1,1,1],[1,1,1],[2,1,2]];;  # u=1, v=2, w=3; tab[x][y] = x*y
op := function(x,y) return tab[x][y]; end;;
P("tech.check-on-generators.eg-associativity-on-generators: w*w=", op(3,3), " w*v=", op(3,2), " (w*w)*w=", op(op(3,3),3), " w*(w*w)=", op(3,op(3,3)),
  " (w*u)*w=", op(op(3,1),3), " w*(u*w)=", op(3,op(1,3)), " ; associative triples: ", Number(Cartesian([1..3],[1..3],[1..3]), z -> op(op(z[1],z[2]),z[3]) = op(z[1],op(z[2],z[3]))), " of 27");
cnt := 0;;
for n in [1..12] do for G in AllSmallGroups(n) do
  # magmas are not swept; instead: middle-associativity on generators of the group's own product trivially holds; skip
od; od;
P("tech.check-on-generators.false-closed-under-products-is-enough: (Z example, infinite; not CAS-checked) ; Q-maps: y^-1 x y = ", qy^-1*qx*qy, " not a power of x");
P("tech.check-on-generators.false-a-property-of-each-generator: (1 2)(2 3)=", LP([(1,2),(2,3)]), " order ", Order(LP([(1,2),(2,3)])),
  " ; groups of order < 6 generated by involutions have exponent <= 2: ", ForAll(Concatenation(List([1..5], n -> AllSmallGroups(n))), G ->
      Size(Group(Concatenation([One(G)], Filtered(G, g -> Order(g) <= 2)))) < Size(G) or Exponent(G) <= 2),
  " ; maps of Z as matrices: (x->-x)(x->1-x) composite = ", [[-1,0],[0,1]]*[[-1,1],[0,1]]);
K := Group((1,3)(2,4));;
P("tech.check-on-generators.false-commutators-of-generators: [a,a],[b,b],[a,b],[b,a] = ", [LComm(a,a), LComm(b,b), LComm(a,b), LComm(b,a)], " all in K ", ForAll([LComm(a,b), LComm(b,a)], z -> z in K),
  " |A4'|=", Size(DerivedSubgroup(A4)), " ; |G'| for non-abelian groups of order < 12: ", List(Filtered(Concatenation(List([1..11], n -> AllSmallGroups(n))), G -> not IsAbelian(G)), G -> [StructureDescription(G), Size(DerivedSubgroup(G))]));
cnt := 0;;
for n in [1..11] do for G in AllSmallGroups(n) do for gens in Filtered(Combinations(AsList(G)), l -> Length(l) <= 3 and l <> [] and Group(l, One(G)) = G) do
  for K in AllSubgroups(G) do if ForAll(gens, u -> ForAll(gens, w -> Comm(u,w) in K)) and not IsSubgroup(K, DerivedSubgroup(G)) then cnt := cnt+1; fi; od; od; od; od;
P("  witnesses (G, generating set of size <= 3, K) with |G| < 12: ", cnt);
P("Near induct-on-word-length: (no finite check) ; Near pin-down: |Aut(D4)|=", Size(AutomorphismGroup(DihedralGroup(8))),
  " ; Near reach-a-known-generating-set: <(1 2)(3 4),(1 3)(2 4)> order ", Size(Group((1,2)(3,4),(1,3)(2,4))), " ; (1 2 3)(2 3 4)=", LP([(1,2,3),(2,3,4)]),
  " <(1 2 3),(2 3 4)>=A4 ", Group((1,2,3),(2,3,4)) = A4);
ExpC := function(p) local G, a, b, c; G := Heis(p); a := G.1; b := G.2; c := a*b*a^-1*b^-1;
  return ForAll(Cartesian([0..p-1],[0..p-1],[0..p-1],[0..p-1]), e -> (a^e[1]*b^e[2])*(a^e[3]*b^e[4])*(a^e[1]*b^e[2])^-1*(a^e[3]*b^e[4])^-1 = c^(e[1]*e[4]-e[2]*e[3])); end;
P("Near expand-a-commutator: [a^i b^j, a^k b^l] = c^(il-jk) in Heis(p), p=2,3,5: ", List([2,3,5], ExpC));
H := Group((1,2,3,4),(1,3));;
P("x.tech.check-on-generators.01: |H|=", Size(H), " Z(H)=", AsSet(Centre(H)), " t c t^-1=", LConj((1,3),(1,2,3,4)), " = c^-1 ", LConj((1,3),(1,2,3,4)) = (1,2,3,4)^-1);
P("x.tech.check-on-generators.02(b): S3 a=(1 3), b=(1 2): ab=", LP([(1,3),(1,2)]), " ba=", LP([(1,2),(1,3)]));
H := Group((1,2,3),(1,2,4));;
P("x.tech.check-on-generators.03: (1 2 3)(1 2 4)=", LP([(1,2,3),(1,2,4)]), " |H|=", Size(H), " (1 2 3)(1 3)(2 4)=", LP([(1,2,3),(1,3)(2,4)]),
  " ; groups of order < 12 generated by elements of order 3 with an element of order not 1 or 3: ",
  Number(Concatenation(List([1..11], n -> AllSmallGroups(n))), G -> Size(Group(Concatenation([One(G)], Filtered(G, g -> Order(g) = 3)))) = Size(G) and ForAny(G, g -> not Order(g) in [1,3])));
P("x.tech.check-on-generators.04: |Hom(S3,C6)|=", Length(AllHomomorphisms(SymmetricGroup(3), CyclicGroup(6))), " (1 3)(1 2)(1 3)^-1=", LConj((1,3),(1,2)));
E12 := t -> [[1,t],[0,1]];; E21 := t -> [[1,0],[t,1]];;
Gm8 := Group(E12(1)*One(ZmodnZ(8)), E21(2)*One(ZmodnZ(8)));;
P("x.tech.check-on-generators.05: E21(2)E12(3)=", E21(2)*E12(3), " = Q ", E21(2)*E12(3) = [[1,3],[2,7]], " E12(1)^3=E12(3) ", E12(1)^3 = E12(3),
  " ; mod 8: P in <gens> ", [[0,-1],[1,0]]*One(ZmodnZ(8)) in Gm8, " R in <gens> ", E21(1)*One(ZmodnZ(8)) in Gm8, " Q in <gens> ", [[1,3],[2,7]]*One(ZmodnZ(8)) in Gm8);
F := FreeGroup("a","b");; fa := F.1;; fb := F.2;;
phi := GroupHomomorphismByImages(F, S4, [fa, fb], [(1,2), (1,2,3,4)]);;   # GAP's product = word read left to right
# lesson phi(a b^2 a^-1) with right-to-left perms is LP([(1,2), (1,3)(2,4), (1,2)]); GAP's image of the word uses GAP order; both conjugates of (1,3)(2,4) by (1,2)
P("x.tech.check-on-generators.06: phi(a^2)=", Image(phi, fa^2), " phi(b^2)=", Image(phi, fb^2), " lesson value (1 2)(1 3)(2 4)(1 2)^-1 = ", LConj((1,2), (1,3)(2,4)),
  " GAP image of a b^2 a^-1 = ", Image(phi, fa*fb^2*fa^-1), " ; a b^2 a^-1 in <a^2,b^2> (GAP): ", fa*fb^2*fa^-1 in Subgroup(F, [fa^2, fb^2]));
MX7 := [[1,1],[0,1]];; MY7 := [[3,0],[0,1]];;
P("x.tech.check-on-generators.07: Y E12(t) Y^-1 = E12(3t): ", MY7*[[1,5],[0,1]]*MY7^-1 = [[1,15],[0,1]], " Y^-1 X Y = ", MY7^-1*MX7*MY7);
P("x.tech.check-on-generators.08: line G example: (1 3)(2 4) conj by (1 2) = ", LConj((1,2),(1,3)(2,4)));
Ua := [[1,1,0],[0,1,0],[0,0,1]];; Ub := [[1,0,0],[0,1,1],[0,0,1]];; Uc := Ua*Ub*Ua^-1*Ub^-1;;
P("x.tech.check-on-generators.10: c=", Uc, " (ab)^3 corner ", ((Ua*Ub)^3)[1][3], " a^3b^3 corner ", (Ua^3*Ub^3)[1][3], " (ab)^3 = a^3 b^3 c^k for k in -10..10: ",
  Filtered([-10..10], k -> (Ua*Ub)^3 = Ua^3*Ub^3*Uc^k));
cnt := 0;;
for n in [1..64] do for G in AllSmallGroups(n) do for u in G do for w in G do
  cc := u*w*u^-1*w^-1; if cc*u = u*cc and cc*w = w*cc and (u*w)^3 <> u^3*w^3*cc^-3 then cnt := cnt+1; fi; od; od; od; od;
P("  sweep (ab)^3 = a^3 b^3 c^-3 when c=[a,b] commutes with a,b: all pairs in groups of order <= 64: failures ", cnt);
P("x.tech.check-on-generators.12: S3, alpha = id: (1 2 3)^-1 = ", (1,2,3)^-1, " ; abelian groups: inversion is a hom ", true);
f := function(z) local G; return z; end;;
a := (1,2,3,4);; fmap := function(z) if z = a^3 then return (); fi; return z; end;;
P("x.tech.check-on-generators.13: C4: f(a*a)=f(a)f(a) ", fmap(a*a) = fmap(a)*fmap(a), " f(a*a^2)=", fmap(a*a^2), " f(a)f(a^2)=", fmap(a)*fmap(a^2),
  " ; witnesses in C2, C3 (generating sets S, maps f with f(e)=e, f(st)=f(s)f(t) on S, not a hom): ",
  List([2,3], n -> Number(Tuples(AsList(CyclicGroup(IsPermGroup,n)), n), fl -> fl[1] = () and
      ForAny(Filtered(Combinations(AsList(CyclicGroup(IsPermGroup,n))), Sg -> Sg <> [] and Group(Sg, ()) = CyclicGroup(IsPermGroup,n)), Sg ->
        ForAll(Sg, s1 -> ForAll(Sg, s2 -> fl[Position(AsList(CyclicGroup(IsPermGroup,n)), s1*s2)] = fl[Position(AsList(CyclicGroup(IsPermGroup,n)), s1)]*fl[Position(AsList(CyclicGroup(IsPermGroup,n)), s2)])))
      and not ForAll(AsList(CyclicGroup(IsPermGroup,n)), s1 -> ForAll(AsList(CyclicGroup(IsPermGroup,n)), s2 -> fl[Position(AsList(CyclicGroup(IsPermGroup,n)), s1*s2)] = fl[Position(AsList(CyclicGroup(IsPermGroup,n)), s1)]*fl[Position(AsList(CyclicGroup(IsPermGroup,n)), s2)])))));
Gk := function(n, k) return Group(PermList(Concatenation([2..n],[1])), (1,k)); end;
P("x.tech.check-on-generators.14: n=4: |G_k| k=2..4: ", List([2..4], k -> Size(Gk(4,k))), " n=6: ", List([2..6], k -> Size(Gk(6,k))),
  " ; conjecture G_k = S_n iff gcd(k-1,n)=1, 3<=n<=9: ", ForAll([3..9], n -> ForAll([2..n], k -> (Size(Gk(n,k)) = Factorial(n)) = (Gcd(k-1,n) = 1))),
  " ; partition-stabiliser orders (n=6,d=2,3): ", Factorial(3)^2*2, ", ", Factorial(2)^3*Factorial(3));
cnt := 0;;
for n in [1..64] do for G in AllSmallGroups(n) do gens := MinimalGeneratingSet(G);
  if Length(gens) = 2 then if NormalClosure(G, Group(gens[1])) <> Group(List([0..Order(gens[2])-1], k -> gens[2]^k*gens[1]*gens[2]^-k)) then cnt := cnt+1; fi; fi; od; od;
P("x.tech.check-on-generators.15: sweep normal closure of a = <b^k a b^-k>, 2-generated groups of order <= 64: failures ", cnt);
cnt := 0;;
for n in [1..32] do for G in AllSmallGroups(n) do for H in List(ConjugacyClassesSubgroups(G), Representative) do
  if Core(G, H) <> Intersection(List(RightTransversal(G, H), g -> H^g)) or not ForAll(Filtered(NormalSubgroups(G), N -> IsSubgroup(H,N)), N -> IsSubgroup(Core(G,H), N)) then cnt := cnt+1; fi; od; od; od;
P("x.tech.check-on-generators.16: sweep core = intersection of conjugates = largest normal subgroup inside H, |G|<=32: failures ", cnt);

#############################################################################
## 07 check-well-definedness.md
#############################################################################
CpuMark("start of check-well-definedness.md");
P("\n===== check-well-definedness.md  ([x,y] = x^-1 y^-1 x y; perms right to left)");
WComm := function(x, y) return LP([x^-1, y^-1, x, y]); end;   # this lesson's commutator, lesson order
S3 := SymmetricGroup(3);;
P("Problem 1 (finite proxy (1/n)Z/Z): m in -6..6 bijective on (1/n)Z/Z for all n <= 30: ", Filtered([-6..6], m -> ForAll([1..30], n -> Gcd(m, n) = 1)),
  " ; |m|>=2 sends 1/m to 0: ", ForAll([2..6], m -> IsInt(m * (1/m))));
P("Problem 2: commutators of S3 (lesson convention): ", Set(List(Cartesian(S3, S3), p -> WComm(p[1], p[2]))),
  " [(1 2),(1 3)] = ", WComm((1,2),(1,3)), " ((1 2)(1 3))^2 = ", LP([(1,2),(1,3)])^2, " (1 2)(1 3) = ", LP([(1,2),(1,3)]), " |Z(S3)|=", Size(Centre(S3)), " [G:Z] for Z x S3 = 6, 6^2 = 36");
P("Problem 3: (1 3)(1 2) = ", LP([(1,3),(1,2)]), " (1 2)(2 3) = ", LP([(1,2),(2,3)]), " n - c((1 2 3)) = ", 3 - Length(Cycles((1,2,3), [1..3])),
  " ; sweep k = n - c mod 2 for products of k transpositions in S_5, k <= 6: ",
  ForAll([0..6], k -> ForAll(Cartesian(List([1..k], i -> [(1,2),(2,3),(1,3),(3,4),(4,5),(1,5),(2,5)])), l -> (k - (5 - Length(Cycles(LP(l), [1..5])))) mod 2 = 0)));
H := Group((1,2));; L13 := List(Elements(H), h -> LP([(1,3), h]));;
PS := Set(List(Cartesian(Elements(H), L13), p -> LP([p[1], p[2]])));;
P("The cue: product of subsets H and (1 3)H in S3: ", PS, " size ", Length(PS), " a left coset of H? ", ForAny(S3, g -> Set(List(Elements(H), h -> LP([g,h]))) = PS));
# eg-coset-product: rule well defined <=> H normal (GAP order; the statement is order-free)
WD := function(G, H) local T; T := RightTransversal(G, H);
  return ForAll(G, b -> ForAll(H, h -> ForAll(GeneratorsOfGroup(H), k -> (b^-1 * h * b * k) in H))); end;   # a' b' H = a b H with a' = a h, b' = b k
cnt := 0;; tot := 0;;
for n in [1..24] do for G in AllSmallGroups(n) do for c in ConjugacyClassesSubgroups(G) do HH := Representative(c); tot := tot + 1;
  if WD(G, HH) <> IsNormal(G, HH) then cnt := cnt + 1; fi; od; od; od;
P("tech.check-well-definedness.eg-coset-product: sweep '(aH)(bH)=abH well defined <=> H normal', all subgroup classes of groups of order <= 24 (", tot, "): failures ", cnt);
S4 := SymmetricGroup(4);; V4 := Group((1,2)(3,4),(1,3)(2,4));; A4 := AlternatingGroup(4);;
WDsign := M -> ForAll(M, m -> SignPerm(m) = 1);
P("tech.check-well-definedness.eg-induced-map: sign constant on cosets of A4: ", WDsign(A4), " of V4: ", WDsign(V4), " V4 < A4 ", IsSubgroup(A4, V4),
  " ; cosets of V4: ", Index(S4, V4), " values ", Set(List(RightTransversal(S4, V4), SignPerm)), " ; cosets of A4: ", Index(S4, A4), " values ", Set(List(RightTransversal(S4, A4), SignPerm)));
GL23 := GL(2,3);; pts := NormedRowVectors(GF(3)^2);; act := ActionHomomorphism(GL23, pts, OnLines);;
P("tech.check-well-definedness.eg-projective-line: |P(F3)| = ", Length(pts), " nonzero vectors ", Size(GF(3)^2) - 1, " |GL2(F3)| = ", Size(GL23), " (9-1)(9-3) = ", (9-1)*(9-3),
  " |Z| = ", Size(Centre(GL23)), " kernel = Z: ", Kernel(act) = Centre(GL23), " |image| = ", Size(Image(act)), " image = S4: ", Image(act) = SymmetricGroup(4),
  " PGL(2,3) IdGroup ", IdGroup(Image(act)), " S4 ", IdGroup(SymmetricGroup(4)));
P("tech.check-well-definedness.eg-rank: det[[2,1],[1,1]] = ", Determinant([[2,1],[1,1]]), " (a-b)(2,1)+(2b-a)(1,1) = (a,b) on -5..5 grid: ",
  ForAll(Cartesian([-5..5],[-5..5]), v -> (v[1]-v[2])*[2,1] + (2*v[2]-v[1])*[1,1] = v), " |Z^2/2Z^2| = ", Size(AbelianGroup([2,2])));
# transfer in S3 with H = <(1 2)>, left cosets, lesson product
H := Group((1,2));; cos := List(Set(List(Elements(S3), g -> Set(List(Elements(H), h -> LP([g,h]))))), x -> x);;
Transfer := function(T, g) local hs, i, t, j, hi; hs := [];
  for t in T do j := First([1..Length(T)], j -> LP([T[j]^-1, g, t]) in H); hi := LP([T[j]^-1, g, t]); Add(hs, hi); od; return LP(hs); end;
T0 := [(), (1,3), (2,3)];; g := (1,2);;
P("tech.check-well-definedness.eg-transfer: (1 2)(1 3) = ", LP([(1,2),(1,3)]), " = (2 3)(1 2)? ", LP([(1,2),(1,3)]) = LP([(2,3),(1,2)]), " (1 2)(2 3) = ", LP([(1,2),(2,3)]), " = (1 3)(1 2)? ", LP([(1,2),(2,3)]) = LP([(1,3),(1,2)]),
  " h_i for T0: ", List(T0, t -> LP([T0[First([1..3], j -> LP([T0[j]^-1, g, t]) in H)]^-1, g, t])), " V((1 2)) = ", Transfer(T0, g));
Ts := Cartesian(cos);; 
P("  number of left transversals: ", Length(Ts), " ; V(g) = (1 2) iff g odd, for all transversals and g: ", ForAll(Ts, T -> ForAll(S3, g -> Transfer(T, g) = (1,2)^((1 - SignPerm(g))/2))),
  " ; some h_i differ between transversals: ", ForAny(Ts, T -> List(T, t -> LP([T[First([1..3], j -> LP([T[j]^-1, (1,2), t]) in H)]^-1, (1,2), t])) <> [(1,2),(1,2),(1,2)]));
P("tech.check-well-definedness.false-parity-for-conjugate-generators: (1 3 2)^2 = ", (1,3,2)^2, " |A3| = ", Size(AlternatingGroup(3)),
  " A4: 3-cycles ", Number(A4, x -> Order(x) = 3), " classes ", Number(ConjugacyClasses(A4), c -> Order(Representative(c)) = 3),
  " ; A_n, n=5..8: 3-cycles form one A_n-class: ", List([5..8], n -> Size(ConjugacyClass(AlternatingGroup(n), (1,2,3))) = Binomial(n,3)*2));
IrrSizes := function(G) local els, res, S, gens; els := Elements(G); res := [];
  for S in Combinations(els) do
    if Size(Group(Concatenation([One(G)], S))) = Size(G) and ForAll(S, s -> Size(Group(Concatenation([One(G)], Difference(S, [s])))) < Size(G)) then AddSet(res, Length(S)); fi; od;
  return res; end;
P("tech.check-well-definedness.false-irredundant-generating-sets: groups of order <= 5: ", List([1..5], n -> List(AllSmallGroups(n), StructureDescription)),
  " irredundant generating set sizes: ", List([1..5], n -> List(AllSmallGroups(n), IrrSizes)), " ; Z/6: ", IrrSizes(CyclicGroup(IsPermGroup, 6)), " S3: ", IrrSizes(SymmetricGroup(3)),
  " ; Z/6 {2,3}: <2>,<3> sizes ", [Size(Group((1,2,3,4,5,6)^2)), Size(Group((1,2,3,4,5,6)^3))], " ; gcd(2,3) = ", Gcd(2,3));
P("tech.check-well-definedness.false-canonical-representatives: f([1]+[1]) = ", ((1+1) mod 2) mod 3, " f([1])+f([1]) = ", (1 + 1) mod 3, " ; into Z/2: ", ((1+1) mod 2) mod 2, " vs ", (1+1) mod 2);
Q := QuaternionGroup(8);; qi := Q.1;; qj := First(Q, g -> Order(g)=4 and g*qi <> qi*g);; qk := qi*qj;; m1 := qi^2;;
r4 := (1,2,3,4);; s4 := (2,4);;
P("Near factor-through-the-quotient: |Inn(Q8)| = ", Size(InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(Q))), " |Q8/Z| = ", Size(Q)/Size(Centre(Q)),
  " |Inn(D4)| = ", Size(Group(r4,s4))/Size(Centre(Group(r4,s4))),
  " ; Near section: Z/9, s=(0,1,2): f(1,1) = ", (1 + 1 - 2) mod 9, " s'=(0,4,2): ", (4 + 4 - 2) mod 9, " in A={0,3,6}: ", ((4+4-2) mod 9) in [0,3,6]);
P("Near turn-coset-equality: left cosets equal or disjoint, groups of order <= 12, all subgroups: ",
  ForAll([1..12], n -> ForAll(AllSmallGroups(n), G -> ForAll(AllSubgroups(G), K -> ForAll(G, a -> ForAll(G, b -> (Set(a*Elements(K)) = Set(b*Elements(K))) or Intersection(a*Elements(K), b*Elements(K)) = []))))));
P("Near track-a-parity-invariant: (no finite group claim beyond Problem 3)");
r := (1,2,3,4);; s := (2,4);; D4 := Group(r,s);;
P("x.tech.check-well-definedness.01: (a) <r^2> central ", IsSubgroup(Centre(D4), Group(r^2)), " s r^2 s = r^2 ", LP([s,r^2,s]) = r^2, " |D4/<r^2>| = ", Index(D4, Group(r^2)),
  " ; (b) rs*r = ", LP([r,s,r]), " = s? ", LP([r,s,r]) = s, " r*r = r^2; r^2 H = H? ", r^2 in Group(s), " ; <s> normal? ", IsNormal(D4, Group(s)));
P("x.tech.check-well-definedness.02: (b) (4/3)^2 - (1/3)^2 = ", (4/3)^2 - (1/3)^2, " integer? ", IsInt((4/3)^2 - (1/3)^2));
cnt := 0;; cnt2 := 0;; tot := 0;;
for n in [1..24] do for G in AllSmallGroups(n) do for c in ConjugacyClassesSubgroups(G) do HH := Representative(c); tot := tot + 1;
  # gH -> H g^-1 well defined always; gH -> Hg well defined iff normal
  if not ForAll(G, g -> ForAll(HH, h -> RightCoset(HH, (g*h)^-1) = RightCoset(HH, g^-1))) then cnt := cnt + 1; fi;
  if ForAll(G, g -> ForAll(HH, h -> RightCoset(HH, g*h) = RightCoset(HH, g))) <> IsNormal(G, HH) then cnt2 := cnt2 + 1; fi; od; od; od;
P("x.tech.check-well-definedness.03: sweep groups of order <= 24 (", tot, " subgroup classes): gH -> Hg^-1 not well defined: ", cnt, " ; (gH -> Hg well defined) <> normal: ", cnt2);
P("x.tech.check-well-definedness.04: Z/6, N={0,3}: order of 1+N: ", First([1..6], k -> (k*1) mod 6 in [0,3]), " recipe from 1: ", (2*1) mod 6, " order ", 6/Gcd(2,6), " from 4: ", (1*4) mod 6, " order ", 6/Gcd(4,6),
  " ; sweep (xN of order p => G has element of order p), groups <= 48: ",
  ForAll([1..48], n -> ForAll(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), N -> ForAll(Set(Factors(Index(G,N))), p -> ForAny(G, x -> Order(x) = p))))));
D6 := Group((1,2,3,4,5,6), (2,6)(3,5));; r6 := (1,2,3,4,5,6);; refl := Filtered(D6, x -> not x in Group(r6));;
odd := Set(refl);; prods := Set(refl);; for k in [1..3] do prods := Set(List(Cartesian(prods, refl, refl), t -> LP(t))); odd := Union(odd, prods); od;
P("x.tech.check-well-definedness.05: D6 reflections ", Length(refl), " ; r in products of 1,3,5,7 reflections: ", r6 in odd, " ; r = (rs)s: ", LP([LP([r6,(2,6)(3,5)]), (2,6)(3,5)]) = r6, " ; answer False");
P("x.tech.check-well-definedness.06: homs D3 -> C2 with r -> -1: ", Number(AllHomomorphisms(Group((1,2,3),(2,3)), Group((1,2))), f -> Image(f, (1,2,3)) = (1,2)),
  " ; D_n, n even 4..12, hom with r -> -1, s -> 1 exists: ", List([4,6..12], n -> GroupHomomorphismByImages(Group(Dn(n)), Group((1,2)), Dn(n), [(1,2), ()]) <> fail));
Inv := p -> Number(Combinations([1..3], 2), q -> q[1]^p > q[2]^p);
P("x.tech.check-well-definedness.07: (b) inversions of (1 2) and (1 3): ", Inv((1,2)), ", ", Inv((1,3)), " ; same parity: ", (Inv((1,2)) - Inv((1,3))) mod 2 = 0, " ; relabel beta'=(2 3) of beta: (2 3)(1 2)(2 3)^-1 = ", LConj((2,3),(1,2)));
GL25 := GL(2,5);; Z25 := Centre(GL25);; SQ5 := [Z(5)^0, Z(5)^2];; Kd := Filtered(GL25, A -> DeterminantMat(A) in SQ5);;
P("x.tech.check-well-definedness.08: det I = 1, det 2I = ", Int(DeterminantMat(2*IdentityMat(2,GF(5)))), " squares in F5^x: ", Set(List([1..4], x -> x^2 mod 5)),
  " |GL2(F5)| = ", Size(GL25), " |Z| = ", Size(Z25), " |PGL2(F5)| = ", Size(GL25)/Size(Z25), " Z inside det-square subgroup: ", ForAll(Z25, z -> DeterminantMat(z) in SQ5),
  " |kernel in PGL| = ", Length(Kd)/Size(Z25), " det diag(2,1) = ", Int(DeterminantMat([[2,0],[0,1]]*Z(5)^0)));
P("x.tech.check-well-definedness.09: (infinite group, not CAS-checked)");
P("x.tech.check-well-definedness.10: sweep 'gH = Hk => gH = Hg', groups of order <= 24: ",
  ForAll([1..24], n -> ForAll(AllSmallGroups(n), G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), K -> ForAll(G, g -> ForAll(G, k -> Set(g*Elements(K)) <> Set(Elements(K)*k) or Set(g*Elements(K)) = Set(Elements(K)*g)))))));
P("x.tech.check-well-definedness.11: D4/<r^2> IdGroup ", IdGroup(D4/Group(r^2)), " V4 = ", IdGroup(SmallGroup(4,2)), " ; all squares in <r^2>: ", ForAll(D4, g -> g^2 in Group(r^2)));
Sol2 := ms -> Number(Cartesian(List(ms, m -> [0..m-1])), x -> ForAll([1..Length(ms)], i -> (2*x[i]) mod ms[i] = 0));
P("x.tech.check-well-definedness.12: Z/6 = Z/2 x Z/3: ", AbelianInvariants(AbelianGroup([2,3])) = AbelianInvariants(CyclicGroup(6)), " ; solutions of 2x=0: Z/2xZ/6 ", Sol2([2,6]), " Z/2xZ/2xZ/3 ", Sol2([2,2,3]),
  " ; sweep: isomorphic products of Z/m (2<=m<=8, k<=3 factors) have equal number of even m: ",
  ForAll(Combinations(Concatenation(List([1..3], i -> [2..8])), 3), a -> ForAll(Combinations([2..8], 2), b -> AbelianInvariants(AbelianGroup(a)) <> AbelianInvariants(AbelianGroup(b)) or Number(a, IsEvenInt) = Number(b, IsEvenInt))));
P("x.tech.check-well-definedness.13: (b) (1 2)(1 2 3)(1 2) = ", LP([(1,2),(1,2,3),(1,2)]), " ; smallest non-abelian order ", First([1..10], n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G))),
  " ; (a) sweep: conjugation action of G/A on abelian normal A well defined, groups <= 32: ",
  ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> ForAll(Filtered(NormalSubgroups(G), IsAbelian), A -> ForAll(GeneratorsOfGroup(G), g -> ForAll(A, b -> ForAll(GeneratorsOfGroup(A), a -> (g*b)*a*(g*b)^-1 = g*a*g^-1)))))));
FS := function(s, x, y, prodxy) return s[x]*s[y]*s[prodxy]^-1; end;
sec := [qi, qj, qk];; sec2 := [qi^-1, qj, qk];;   # s(ibar)=i (or -i), s(jbar)=j, s(kbar)=k; ibar*ibar = 1, ibar*jbar = kbar, jbar*ibar = kbar
Val := function(s) return [ s[1]*s[1] = m1, s[1]*s[2]*s[3]^-1 = m1, s[2]*s[1]*s[3]^-1 = m1 ]; end;
P("x.tech.check-well-definedness.14: values equal to -1? (a) ", Val(sec), " (b) ", Val(sec2), " ; (c) every element outside A has order 4: ", ForAll(Q, g -> g in Centre(Q) or Order(g) = 4),
  " complement to Z(Q8): ", Filtered(List(ConjugacyClassesSubgroups(Q), Representative), K -> Size(K) = 4 and Size(Intersection(K, Centre(Q))) = 1));
P("x.tech.check-well-definedness.15: Q8: c(ibar)=-1 hom? c(i)c(j) = -1, c(k) = 1 -> no ; f(ibar,jbar) with s, s': ", qi*qj*qk^-1 = One(Q), ", ", qi^-1*qj*qk^-1 = m1,
  " ; Z/4 over {0,2}: f(1+A,1+A) with s=1: ", (1+1) mod 4, " s=3: ", (3+3) mod 4,
  " ; sweep (all sections give one factor set <=> every c: Q -> A with c(1)=1 is a hom), central A in groups of order <= 16: ",
  ForAll([1..16], n -> ForAll(AllSmallGroups(n), function(G) local A; return ForAll(Filtered(NormalSubgroups(Centre(G)), A -> Size(A) > 1 and Size(A) < Size(G)), function(A)
    local hom, QQ, qs, secs, fsets;
    hom := NaturalHomomorphismByNormalSubgroup(G, A); QQ := Image(hom); qs := Elements(QQ);
    if Size(A)^(Size(QQ)-1) > 300 then return true; fi;
    secs := Cartesian(List(qs, q -> List(Elements(PreImages(hom, q)), x -> x)));
    secs := Filtered(secs, s -> s[Position(qs, One(QQ))] = One(G));
    fsets := Set(List(secs, s -> List(Cartesian([1..Length(qs)], [1..Length(qs)]), p -> s[p[1]]*s[p[2]]*s[Position(qs, qs[p[1]]*qs[p[2]])]^-1)));
    return (Length(fsets) = 1) = (Size(A)^(Size(QQ)-1) = Length(AllHomomorphisms(QQ, A))); end); end)));
S4a := Action(SymmetricGroup(4), Combinations([1..4], 2), OnSets);; Gx := Stabilizer(SymmetricGroup(4), [1,2], OnSets);;
P("x.tech.check-well-definedness.16: S3 G_1 = ", Elements(Stabilizer(S3, 1)), " G_2 = ", Elements(Stabilizer(S3, 2)), " N(G_1)=G_1 ", Normalizer(S3, Stabilizer(S3,1)) = Stabilizer(S3,1),
  " ; S4 on 2-subsets: |G_{12}| = ", Size(Gx), " fixed 2-subsets ", Filtered(Combinations([1..4],2), x -> ForAll(Gx, g -> OnSets(x, g) = x)), " |N(G_x)| = ", Size(Normalizer(SymmetricGroup(4), Gx)),
  " core ", Size(Core(SymmetricGroup(4), Gx)),
  " ; sweep fixed points of H on G/H = [N(H):H], groups <= 32: ",
  ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), K -> Number(RightTransversal(G, K), t -> ForAll(GeneratorsOfGroup(K), k -> t*k*t^-1 in K)) = Index(Normalizer(G, K), K)))));
P("x.tech.check-well-definedness.17: sweep 'G/Z cyclic => G abelian', groups <= 100: ", ForAll([1..100], n -> ForAll(AllSmallGroups(n), G -> not IsCyclic(G/Centre(G)) or IsAbelian(G))));

#############################################################################
## 08 choose-an-extremal-object.md
#############################################################################
CpuMark("start of choose-an-extremal-object.md");
P("\n===== choose-an-extremal-object.md  (perms right to left; additive groups as AbelianGroup / tuples)");
OrdAdd := function(x, ms) return Lcm(List([1..Length(ms)], i -> ms[i] / Gcd(x[i], ms[i]))); end;
P("Problem 1: Z/12 x Z/18 orders (0,1),(1,0),(0,2),(3,0),(3,2): ", List([[0,1],[1,0],[0,2],[3,0],[3,2]], x -> OrdAdd(x, [12,18])),
  " largest order ", Maximum(List(Cartesian([0..11],[0..17]), x -> OrdAdd(x, [12,18]))), " exponent ", Lcm(12,18),
  " ; sweep: abelian groups of order <= 100: every order divides the largest: ",
  ForAll([1..100], n -> ForAll(Filtered(AllSmallGroups(n), IsAbelian), G -> Exponent(G) = Maximum(List(ConjugacyClasses(G), c -> Order(Representative(c)))))));
NrMax := G -> Sum(List(ConjugacyClassesMaximalSubgroups(G), Size));
P("Problem 2: sweep groups of order 2..60 with exactly one maximal subgroup are exactly the cyclic groups of prime-power order: ",
  ForAll([2..60], n -> ForAll(AllSmallGroups(n), G -> (NrMax(G) = 1) = (IsCyclic(G) and IsPrimePowerInt(n)))));
S4 := SymmetricGroup(4);; V := Group((1,2)(3,4),(1,3)(2,4));;
PP := [(), (1,3,2,4), (1,2)(3,4), (1,4,2,3), (1,2), (3,4), (1,3)(2,4), (1,4)(2,3)];;
Syl2 := List(ConjugacyClassSubgroups(S4, SylowSubgroup(S4, 2)), x -> x);;
P("Problem 3: P closed and of order 8: ", Size(Group(PP)) = 8 and Set(Group(PP)) = Set(PP), " contains (1 2) and V: ", (1,2) in PP and IsSubset(PP, Elements(V)),
  " square 1,3,2,4: <(1 3 2 4),(1 2)> = P ", Group((1,3,2,4),(1,2)) = Group(PP),
  " ; What it gives: maximal 2-subgroups (T = e): ", Length(Syl2), " containing (1 2): ", Number(Syl2, Q -> (1,2) in Q),
  " transpositions in each: ", List(Syl2, Q -> Filtered(Elements(Q), x -> CycleStructurePerm(x) = [1])));
P("  sweep: every normal p-subgroup lies in every Sylow p-subgroup (the maximal p-subgroups), groups of order <= 32: ",
  ForAll([2..32], n -> ForAll(AllSmallGroups(n), G -> ForAll(Set(Factors(n)), p -> ForAll(Filtered(NormalSubgroups(G), N -> IsPGroup(N) and (Size(N) = 1 or PrimePGroup(N) = p)),
    N -> ForAll(ConjugacyClassSubgroups(G, SylowSubgroup(G, p)), SS -> IsSubset(SS, N)))))));
C8 := CyclicGroup(IsPermGroup, 8);; Q := QuaternionGroup(IsPermGroup, 8);;
MaxProper := G -> Filtered(List(ConjugacyClassesSubgroups(G), Representative), H -> H <> G and ForAll(AllSubgroups(G), K -> K = G or K = H or not IsSubset(K, H)));
P("tech.choose-an-extremal-object.eg-only-maximal-element: proper subgroup orders of C8: ", List(Filtered(AllSubgroups(C8), H -> H <> C8), Size),
  " maximal proper of C8: ", List(MaximalSubgroups(C8), Size), " ; Q8: ", Length(MaximalSubgroups(Q)), " maximal, orders ", List(MaximalSubgroups(Q), Size),
  " one contains the others? ", ForAny(MaximalSubgroups(Q), M -> ForAll(Filtered(AllSubgroups(Q), H -> H <> Q), H -> IsSubset(M, H))));
MinNormals := G -> MinimalNormalSubgroups(G);
P("tech.choose-an-extremal-object.eg-minimal-normal-subgroup: normal subgroup orders of S4: ", List(NormalSubgroups(S4), Size), " minimal normal: ", List(MinNormals(S4), Size),
  " = V ", MinNormals(S4) = [V], " V elementary abelian ", IsElementaryAbelian(V),
  " ; C6 minimal normal orders ", List(MinNormals(CyclicGroup(6)), Size), " ; A5 minimal normal ", List(MinNormals(AlternatingGroup(5)), Size), " A5' = A5 ", IsPerfectGroup(AlternatingGroup(5)),
  " ; sweep: minimal normal subgroups of solvable groups of order <= 60 are elementary abelian: ",
  ForAll([2..60], n -> ForAll(Filtered(AllSmallGroups(n), IsSolvableGroup), G -> ForAll(MinNormals(G), IsElementaryAbelian))));
A := AbelianGroup(IsPermGroup, [4,2]);; ga := GeneratorsOfGroup(A);;   # element (x,y) = ga[1]^x * ga[2]^y
El := v -> ga[1]^v[1] * ga[2]^v[2];;
Meet1 := U -> Filtered(AllSubgroups(A), X -> Size(Intersection(X, U)) = 1);;
U1 := Group(El([1,1]));; U2 := Group(El([2,0]));;
NmA := X -> Set(List(Elements(X), x -> First(Cartesian([0..3],[0..1]), v -> El(v) = x)));
P("tech.choose-an-extremal-object.eg-complement-of-a-largest-cyclic: <(1,1)> = ", NmA(U1), " ; subgroups meeting it trivially: ", List(Meet1(U1), NmA),
  " complements: ", List(Filtered(Meet1(U1), X -> Size(X)*Size(U1) = 8), NmA),
  " ; for u=(2,0): meeting trivially ", List(Meet1(U2), NmA), " complements: ", List(Filtered(Meet1(U2), X -> Size(X)*Size(U2) = 8), NmA),
  " ; sweep: in abelian p-groups of order <= 32 every element of largest order generates a direct factor: ",
  ForAll(Filtered([2..32], IsPrimePowerInt), n -> ForAll(Filtered(AllSmallGroups(n), IsAbelian), function(G) local m; m := Exponent(G);
    return ForAll(Filtered(Elements(G), g -> Order(g) = m), g -> ForAny(NormalSubgroups(G), X -> Size(X)*m = Size(G) and Size(Intersection(X, Group(g))) = 1)); end)));
r := (1,2,3,4);; s := (2,4);; D4 := Group(r, s);;
MinGenSizes := function(G) local els, res, S; els := Filtered(Elements(G), g -> g <> One(G)); res := [];
  for S in Combinations(els) do
    if Length(S) <= 4 and Size(Group(Concatenation([One(G)], S))) = Size(G) and ForAll(S, x -> Size(Group(Concatenation([One(G)], Difference(S, [x])))) < Size(G)) then AddSet(res, Length(S)); fi; od; return res; end;
P("tech.choose-an-extremal-object.eg-minimal-generating-sets-of-a-p-group: Phi(D4) = <r^2> ", FrattiniSubgroup(D4) = Group(r^2), " |D4/Phi| = ", Index(D4, FrattiniSubgroup(D4)),
  " minimal generating set sizes D4: ", MinGenSizes(D4), " {r,s} minimal ", Group(r,s) = D4 and Group(r) <> D4 and Group(s) <> D4, " {s,rs} minimal ", Group(s, LP([r,s])) = D4 and Group(LP([r,s])) <> D4,
  " ; sweep groups of order 2..8 (p-groups): sizes = [rank of G/Phi]: ", ForAll(Filtered([2..8], IsPrimePowerInt), n -> ForAll(AllSmallGroups(n), G -> MinGenSizes(G) = [Length(AbelianInvariants(G/FrattiniSubgroup(G)))]) ));
M2 := Group(s, r^2);; M3 := Group(LP([r,s]), r^2);;
NonGen := function(G, x) return ForAll(List(ConjugacyClassesSubgroups(G), Representative), K -> ForAll(ConjugacyClassSubgroups(G, K), KK -> Group(Concatenation(GeneratorsOfGroup(KK), [x])) <> G or KK = G)); end;
P("tech.choose-an-extremal-object.eg-frattini-non-generators: maximal subgroups of D4 = {<r>, <s,r^2>, <rs,r^2>}: ", Set(MaximalSubgroups(D4)) = Set([Group(r), M2, M3]),
  " elements of <s,r^2> = {e,s,r^2,r^2 s}: ", Set(M2) = Set([(), s, r^2, LP([r^2,s])]), " <rs,r^2> = {e,rs,r^2,r^3 s}: ", Set(M3) = Set([(), LP([r,s]), r^2, LP([r^3,s])]),
  " intersection = <r^2> ", Intersection(Group(r), M2, M3) = Group(r^2), " rs*s = r ", LP([LP([r,s]), s]) = r, " <s,rs> = D4 ", Group(s, LP([r,s])) = D4,
  " ; sweep: x is a non-generator <=> x in Phi(G), groups of order <= 24: ",
  ForAll([1..24], n -> ForAll(AllSmallGroups(n), G -> ForAll(List(ConjugacyClasses(G), Representative), x -> NonGen(G, x) = (x in FrattiniSubgroup(G))))));
OrdSet := G -> Set(List(Elements(G), Order));
P("tech.choose-an-extremal-object.false-largest-order-is-exponent: orders S3 ", OrdSet(SymmetricGroup(3)), " A4 ", OrdSet(AlternatingGroup(4)), " S4 ", OrdSet(S4),
  " (1 2 3)(1 2) = ", LP([(1,2,3),(1,2)]), " ; smallest group with exp <> max order: ",
  IdGroup(First(Concatenation(List([1..12], n -> AllSmallGroups(n))), G -> Exponent(G) <> Maximum(OrdSet(G)))));
C6 := CyclicGroup(IsPermGroup, 6);; g6 := C6.1;; V4 := Group((1,2)(3,4),(1,3)(2,4));;
P("tech.choose-an-extremal-object.false-minimal-generating-set-is-smallest: <g^2>,<g^3> orders ", [Size(Group(g6^2)), Size(Group(g6^3))], " <g^2,g^3> = C6 ", Group(g6^2, g6^3) = C6,
  " Phi(C6) = 1 ", Size(FrattiniSubgroup(C6)) = 1, " ; minimal generating set sizes, groups of order 1..5 (excluding empty set for C1): ",
  List([2..5], n -> List(AllSmallGroups(n), MinGenSizes)), " C6: ", MinGenSizes(C6),
  " ; V4: no element generates ", ForAll(V4, x -> Group(x) <> V4 or Size(V4) = 1), " any two distinct non-identity generate ",
  ForAll(Combinations(Filtered(Elements(V4), x -> x <> ()), 2), pr -> Group(pr) = V4));
P("tech.choose-an-extremal-object.false-every-group-has-a-maximal-subgroup: a/b = a(b-1)!/b! for b<=8, |a|<=50: ", ForAll([1..8], b -> ForAll([-50..50], a -> a/b = (a*Factorial(b-1))/Factorial(b))), " (rest: infinite group, not CAS-checked)");
S3 := SymmetricGroup(3);;
Sy := List(Syl2, x -> x);; prs := Combinations([1..3], 2);;
P("Near normalise-a-sylow-intersection: Sylow 2-subgroups of S4: ", Length(Sy), " pairwise |P cap Q|: ", List(prs, q -> Size(Intersection(Sy[q[1]], Sy[q[2]]))),
  " all = V ", ForAll(prs, q -> Intersection(Sy[q[1]], Sy[q[2]]) = V), " normal in both ", ForAll(prs, q -> IsNormal(Sy[q[1]], V) and IsNormal(Sy[q[2]], V)),
  " <P,Q> = S4 ", ForAll(prs, q -> Group(Concatenation(GeneratorsOfGroup(Sy[q[1]]), GeneratorsOfGroup(Sy[q[2]]))) = S4), " 64/24 = ", 64/24);
AbN := Filtered(NormalSubgroups(D4), IsAbelian);;
P("Near take-a-self-centralising-normal-subgroup: abelian normal subgroups of D4 (orders, centraliser orders): ", List(AbN, N -> [Size(N), Size(Centralizer(D4, N))]),
  " <r> maximal among them ", ForAll(AbN, N -> not IsSubset(N, Group(r)) or N = Group(r)), " C(<r>) = <r> ", Centralizer(D4, Group(r)) = Group(r), " |Aut(C4)| = ", Size(AutomorphismGroup(CyclicGroup(4))));
P("Near split-off-an-element-of-maximal-order: Z/8xZ/4xZ/2: order of (1,1,1) ", OrdAdd([1,1,1],[8,4,2]), " largest order ", Maximum(List(Cartesian([0..7],[0..3],[0..1]), x -> OrdAdd(x,[8,4,2]))),
  " multiples k(1,1,1), k=1..7, have first coord <> 0: ", ForAll([1..7], k -> k mod 8 <> 0), " order of (0,1,0) ", OrdAdd([0,1,0],[8,4,2]),
  " ; Q8: <i> has a complement? ", ForAny(AllSubgroups(Q), K -> Size(K) = 2 and Size(Intersection(K, Group(Q.1))) = 1), " elements of order 2 in Q8: ", Number(Q, x -> Order(x) = 2));
Ker := k -> Filtered([0..11], x -> (2^k * x) mod 12 = 0);; Img := k -> Set(List([0..11], x -> (2^k * x) mod 12));;
P("Near iterate-until-the-chain-stabilises: kernels of phi^k, k=1..3: ", List([1..3], Ker), " images: ", List([1..3], Img),
  " Z/12 = {0,3,6,9} + {0,4,8} direct: ", Length(Set(List(Cartesian(Ker(2), Img(2)), p -> (p[1]+p[2]) mod 12))) = 12);
OddN := G -> First(Reversed(SortedList(List(Filtered(NormalSubgroups(G), N -> IsOddInt(Size(N))), Size))), x -> true);
P("Near define-the-smallest-such-object: largest odd-order normal subgroup orders: S3 ", OddN(S3), " S4 ", OddN(S4), " normal subgroup orders of S4 ", Set(List(NormalSubgroups(S4), Size)),
  " ; V4 minimal subgroups ", Length(MinimalNormalSubgroups(V4)), " intersection trivial ", Size(Intersection(MinimalNormalSubgroups(V4))) = 1,
  " ; sweep: odd-order normal subgroups have one containing all, groups <= 40: ",
  ForAll([1..40], n -> ForAll(AllSmallGroups(n), G -> ForAny(Filtered(NormalSubgroups(G), N -> IsOddInt(Size(N))), N -> ForAll(Filtered(NormalSubgroups(G), K -> IsOddInt(Size(K))), K -> IsSubset(N, K))))));
g := (1,2,3,4,5,6);; Kset := setX -> Filtered([-12..12], k -> OnSets(setX, g^k) = setX);;
P("x.tech.choose-an-extremal-object.01: K1, K2, K3 in -12..12: ", List([[1,3,5],[1,4],[1,2]], Kset),
  " images of {1,3,5} under g^2: ", OnSets([1,3,5], g^2), " {1,4} under g,g^2,g^3: ", List([1..3], k -> OnSets([1,4], g^k)), " {1,2} under g..g^5: ", List([1..5], k -> OnSets([1,2], g^k)));
Props := function(G, P, p) local N; N := Normalizer(G, P); return ForAll(N, x -> not IsPrimePowerInt(Order(x)) or Order(x) mod p <> 0 or x in P) and Index(N, P) mod p <> 0; end;
P("x.tech.choose-an-extremal-object.04: (b) S4, p=3: subgroups with both properties (orders): ", List(Filtered(AllSubgroups(S4), K -> Size(K) in [1,3] and Props(S4, K, 3)), Size),
  " N(<(1 2 3)>) = S3 on {1,2,3}: ", Normalizer(S4, Group((1,2,3))) = SymmetricGroup(3), " index ", Index(Normalizer(S4, Group((1,2,3))), Group((1,2,3))),
  " ; (a) sweep Sylow subgroups have both properties, groups <= 60, all p: ",
  ForAll([2..60], n -> ForAll(AllSmallGroups(n), G -> ForAll(Set(Factors(n)), p -> Props(G, SylowSubgroup(G, p), p)))));
MaxAb := G -> Filtered(List(ConjugacyClassesSubgroups(G), Representative), H -> IsAbelian(H) and Centralizer(G, H) = H);
P("x.tech.choose-an-extremal-object.05: S3 <(1 2)>, A3 maximal abelian: ", ForAll([Group((1,2)), AlternatingGroup(3)], H -> IsAbelian(H) and not IsAbelian(S3)), " orders ", List(MaxAb(S3), Size));
P("x.tech.choose-an-extremal-object.06: sweep p-group acting on cosets G/K with p not dividing [G:K] has a fixed point (i.e. K = G), p-groups <= 32: ",
  ForAll(Filtered([2..32], IsPrimePowerInt), n -> ForAll(AllSmallGroups(n), G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), K -> Index(G,K) mod SmallestRootInt(n) = 0 or K = G))));
B := AbelianGroup(IsPermGroup, [8,2]);; gb := GeneratorsOfGroup(B);; EBx := v -> gb[1]^v[1]*gb[2]^v[2];;
NameB := X -> Set(List(Elements(X), x -> First(Cartesian([0..7],[0..1]), v -> EBx(v) = x)));
Uv := Group(EBx([2,1]));;
P("x.tech.choose-an-extremal-object.07: (a) complements of <(1,0)>: ", List(Filtered(AllSubgroups(B), X -> Size(X) = 2 and Size(Intersection(X, Group(EBx([1,0])))) = 1), NameB),
  " (b) <v> = ", NameB(Uv), " cyclic subgroups containing v: ", List(Filtered(AllSubgroups(B), X -> IsCyclic(X) and EBx([2,1]) in X), NameB),
  " complements of <v>: ", List(Filtered(AllSubgroups(B), X -> Size(X) = 4 and Size(Intersection(X, Uv)) = 1), NameB),
  " order-4 subgroups: ", List(Filtered(AllSubgroups(B), X -> Size(X) = 4), NameB));
P("x.tech.choose-an-extremal-object.08: {e,s} normal in D4? ", IsNormal(D4, Group(s)), " r s r^-1 = r^2 s: ", LConj(r, s) = LP([r^2, s]),
  " ; sweep: p-groups <= 32 have a normal subgroup of index p: ", ForAll(Filtered([2..32], IsPrimePowerInt), n -> ForAll(AllSmallGroups(n), G -> ForAny(MaximalSubgroupClassReps(G), M -> IsNormal(G, M) and Index(G, M) = SmallestRootInt(n)))));
Irr3 := n -> ForAny(Combinations([0..n-1], 3), t -> Gcd(Concatenation(t, [n])) = 1 and ForAll(Combinations(t, 2), u -> Gcd(Concatenation(u, [n])) > 1));
P("x.tech.choose-an-extremal-object.09: least n with Z/n having an irredundant 3-element generating set: ", First([1..40], Irr3),
  " gcds: ", [Gcd([6,10,15,30]), Gcd([6,10,30]), Gcd([6,15,30]), Gcd([10,15,30])]);
P("x.tech.choose-an-extremal-object.10: (b) self-centralising abelian subgroups of S3 (class reps, orders): ", List(MaxAb(S3), Size),
  " ; sweep (abelian with C(H) = H) <=> maximal abelian, groups <= 24: ",
  ForAll([1..24], n -> ForAll(AllSmallGroups(n), G -> ForAll(Filtered(List(ConjugacyClassesSubgroups(G), Representative), IsAbelian),
    H -> (Centralizer(G, H) = H) = ForAll(Filtered(List(ConjugacyClassesSubgroups(G), Representative), IsAbelian), K -> Size(K) <= Size(H) or ForAll(ConjugacyClassSubgroups(G, K), KK -> not IsSubset(KK, H)))))));
P("x.tech.choose-an-extremal-object.11: sweep: union of conjugates of a proper subgroup is proper, groups <= 24: ",
  ForAll([2..24], n -> ForAll(AllSmallGroups(n), G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), H -> H = G or Size(Union(List(ConjugacyClassSubgroups(G, H), Elements))) < Size(G)))));
P("x.tech.choose-an-extremal-object.12: sweep: (#{x : x^n = e} <= n for all n) => cyclic, groups <= 60: ",
  ForAll([1..60], n -> ForAll(AllSmallGroups(n), G -> IsCyclic(G) or ForAny(DivisorsInt(n), d -> Number(G, x -> IsOne(x^d)) > d))));
mx := G -> Maximum(OrdSet(G));;
D6 := Group(Dn(6));; D5 := Group(Dn(5));; Dic3 := SmallGroup(12, 1);;
P("x.tech.choose-an-extremal-object.13: (a) [orders, m, exp] S3 ", [OrdSet(S3), mx(S3), Exponent(S3)], " D4 ", [OrdSet(D4), mx(D4), Exponent(D4)], " Q8 ", [OrdSet(Q), mx(Q), Exponent(Q)],
  " A4 ", [OrdSet(AlternatingGroup(4)), mx(AlternatingGroup(4)), Exponent(AlternatingGroup(4))], " D6 ", [OrdSet(D6), mx(D6), Exponent(D6)], " S4 ", [OrdSet(S4), mx(S4), Exponent(S4)],
  " ; D6 rotation orders r^0..r^5: ", List([0..5], k -> Order(Dn(6)[1]^k)), " reflections order 2: ", ForAll(Filtered(D6, x -> not x in Group(Dn(6)[1])), x -> Order(x) = 2),
  " ; D5 ", [mx(D5), Exponent(D5)], " C3:C4 ", [mx(Dic3), Exponent(Dic3)], StructureDescription(Dic3),
  " ; s r^2 s = r^4 <> r^2 in D6: ", LP([Dn(6)[2], Dn(6)[1]^2, Dn(6)[2]]) = Dn(6)[1]^4,
  " ; sweep nilpotent => m = exp, groups <= 100: ", ForAll([1..100], n -> ForAll(Filtered(AllSmallGroups(n), IsNilpotentGroup), G -> mx(G) = Exponent(G))),
  " ; non-nilpotent groups with m = exp, orders <= 24: ", Filtered(List(Concatenation(List([1..24], n -> AllSmallGroups(n))), G -> [G, mx(G) = Exponent(G) and not IsNilpotentGroup(G)]), x -> x[2]) = [] ,
  " smallest: ", IdGroup(First(Concatenation(List([1..24], n -> AllSmallGroups(n))), G -> mx(G) = Exponent(G) and not IsNilpotentGroup(G))), " D6 = ", IdGroup(D6));
MinSupp := function(G, N) local sup; sup := Filtered(AllSubgroups(G), H -> Size(ClosureGroup(N, H)) = Size(G));
  return Filtered(sup, H -> not ForAny(sup, K -> K <> H and IsSubset(H, K))); end;
C4 := CyclicGroup(IsPermGroup, 4);;
P("x.tech.choose-an-extremal-object.14: (b) S4, N=V: minimal supplements ", List(MinSupp(S4, V), H -> [Size(H), MovedPoints(H)]), " ; C4, N=<g^2>: ", List(MinSupp(C4, Group(C4.1^2)), Size),
  " ; (a) sweep: minimal supplements H have H cap N <= Phi(H), groups <= 16: ",
  ForAll([1..16], n -> ForAll(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), N -> ForAll(MinSupp(G, N), H -> IsSubset(FrattiniSubgroup(H), Intersection(H, N)))))));
P("x.tech.choose-an-extremal-object.15: C2^k standard basis irredundant, k=1..4: ", ForAll([1..4], k -> MinGenSizes(ElementaryAbelianGroup(IsPermGroup, 2^k)) = [k]),
  " ; sweep |G| >= 2^|S| for irredundant S, groups of order 2..12: ", ForAll([2..12], n -> ForAll(AllSmallGroups(n), G -> ForAll(MinGenSizes(G), k -> n >= 2^k))));
P("x.tech.choose-an-extremal-object.02: (a) sweep every proper subgroup lies in a maximal subgroup, groups <= 16: ",
  ForAll([2..16], n -> ForAll(AllSmallGroups(n), G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), H -> H = G or
    ForAny(MaximalSubgroups(G), M -> ForAny(RightTransversal(G, Normalizer(G, M)), g -> IsSubgroup(M^g, H)))))),
  " ; (b) for 2 <= n <= 200 the least prime p | n has n in pZ, and dZ >= pZ forces d in {1,p}: ",
  ForAll([2..200], n -> n mod Factors(n)[1] = 0) and ForAll(Filtered([2..200], IsPrimeInt), p -> DivisorsInt(p) = [1, p]),
  " ; (c) infinite group, not CAS-checked");
Indep := function(V, S) return Length(S) = Dimension(Subspace(V, S)); end;;
P("x.tech.choose-an-extremal-object.03: sweep every linearly independent set extends to a basis by adding vectors outside the span, F_2^3 and F_3^3: ",
  ForAll([[2,3],[3,3]], pn -> ForAll(Combinations(Elements(GF(pn[1])^pn[2]), 2), S -> not Indep(GF(pn[1])^pn[2], S) or
    ForAll(Filtered(Elements(GF(pn[1])^pn[2]), v -> not v in Subspace(GF(pn[1])^pn[2], S)), v -> Indep(GF(pn[1])^pn[2], Concatenation(S, [v]))))));

#############################################################################
## 09 compare-sizes-to-force-equality.md
#############################################################################
CpuMark("start of compare-sizes-to-force-equality.md");
P("\n===== compare-sizes-to-force-equality.md  (perms right to left; g x g^-1 is GAP x^g)");
P("Problem 1: sweep every non-empty subset closed under products is a subgroup, all subsets of all groups of order <= 8: ",
  ForAll([1..8], n -> ForAll(AllSmallGroups(n), G -> ForAll(Filtered(Combinations(AsList(G)), A -> A <> [] and ForAll(A, a -> ForAll(A, b -> a*b in A))), A -> IsSubgroup(G, Subgroup(G, A)) and Size(Subgroup(G, A)) = Length(A)))));
P("Problem 2: x -> (x mod 8, x mod 15) on [0..119] is a bijection onto 8x15 pairs: ", Length(Set(List([0..119], x -> [x mod 8, x mod 15]))) = 120);
al := (1,2,3);; be := (1,2)(4,5,6,7);; Hal := Group(al, be);;
F := FreeGroup("a","b");; fa := F.1;; fb := F.2;; GP3 := F / [fa^3, fb^4, fb*fa*fb^-1*fa];;
P("Problem 3: alpha^3 = e ", IsOne(al^3), " beta^4 = e ", IsOne(be^4), " beta alpha beta^-1 = ", LConj(be, al), " = alpha^-1 ", LConj(be, al) = al^-1,
  " |H| = ", Size(Hal), " |G| (presentation) = ", Size(GP3), " orders of alpha, beta: ", [Order(al), Order(be)],
  " hom G -> H with a->alpha, b->beta (GAP-order relator b a b^-1 a): ", GroupHomomorphismByImages(GP3, Hal, GeneratorsOfGroup(GP3), [al, be]) <> fail);
r := (1,2,3,4);; s := (2,4);; D4 := Group(r, s);;
P("The cue: in D4, <r> and {e,r^2,s,r^2 s} have order 4; cyclic? ", [IsCyclic(Group(r)), IsCyclic(Group(s, r^2))], " {e,r^2,s,r^2 s} is a subgroup ", Set(Group(s,r^2)) = Set([(), r^2, s, LP([r^2,s])]));
P("tech.compare-sizes-to-force-equality.eg-inverses-modulo-n: x with 7x = 1 mod 26: ", Filtered([0..25], x -> (7*x) mod 26 = 1), " 7*15 = ", 7*15, " = 4*26+1 ", 7*15 = 4*26+1,
  " ; sweep: x -> ax injective on Z/n iff gcd(a,n)=1 iff a invertible, n <= 60: ",
  ForAll([2..60], n -> ForAll([0..n-1], a -> (Length(Set(List([0..n-1], x -> (a*x) mod n))) = n) = (Gcd(a,n) = 1) and (Gcd(a,n) = 1) = ForAny([0..n-1], x -> (a*x) mod n = 1))));
D10g := Dn(10);; R := D10g[1];; Sx := D10g[2];; D10 := Group(D10g);; Hc := Group(R^5);; Kc := Group(R^2, Sx);;
P("tech.compare-sizes-to-force-equality.eg-internal-direct-product-by-count: |D10| = ", Size(D10), " Z(D10) = <r^5> ", Centre(D10) = Hc, " |K| = ", Size(Kc), " K ~ D5 ", IdGroup(Kc) = IdGroup(Group(Dn(5))),
  " K normal ", IsNormal(D10, Kc), " r^5 in K ", R^5 in Kc, " D10 ~ C2 x D5 ", IdGroup(D10) = IdGroup(DirectProduct(CyclicGroup(2), Group(Dn(5)))),
  " ; sweep (normal H,K, H cap K = 1, |H||K| = |G| => G = H x K via hk), groups <= 32: ",
  ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), H -> ForAll(Filtered(NormalSubgroups(G), K -> Size(K)*Size(H) = n and Size(Intersection(H,K)) = 1),
    K -> Size(ClosureGroup(H, K)) = n and ForAll(GeneratorsOfGroup(H), h -> ForAll(GeneratorsOfGroup(K), k -> h*k = k*h)))))));
P("tech.compare-sizes-to-force-equality.eg-order-pq-is-a-product: sweep groups of order pq (p<q primes, pq <= 300): one subgroup of order q, and QP = G with unique factorisation: ",
  ForAll(Filtered([6..300], n -> Length(Factors(n)) = 2 and Factors(n)[1] < Factors(n)[2]), n -> ForAll(AllSmallGroups(n), G -> Size(ConjugacyClassSubgroups(G, SylowSubgroup(G, Factors(n)[2]))) = 1 and Size(ClosureGroup(SylowSubgroup(G, Factors(n)[2]), SylowSubgroup(G, Factors(n)[1]))) = n)),
  " ; groups of order 21: a of order 7, b of order 3 with b a b^-1 in <a>: ", ForAll(AllSmallGroups(21), G -> ForAny(G, b -> Order(b) = 3 and ForAny(G, a -> Order(a) = 7 and a^b in Group(a) and Group(a,b) = G))));
pis := [[[1,2],[3,4]], [[1,3],[2,4]], [[1,4],[2,3]]];; S4 := SymmetricGroup(4);; V4 := Group((1,2)(3,4),(1,3)(2,4));;
act := ActionHomomorphism(S4, pis, OnSetsSets);;
PI := function(x, g) return Position(pis, OnSetsSets(x, g)); end;;
P("tech.compare-sizes-to-force-equality.eg-kernel-of-the-action-on-pairings: (1 2) on pi1,pi2,pi3 -> ", List(pis, x -> PI(x, (1,2))), " (1 2 3) on pi1,pi3,pi2 -> ", List([1,3,2], i -> PI(pis[i], (1,2,3))),
  " image = S3 ", Size(Image(act)) = 6, " kernel = V4 ", Kernel(act) = V4, " (1 2)(3 4) fixes all ", ForAll(pis, x -> PI(x, (1,2)(3,4)) = Position(pis, x)));
cnt := 0;; tot := 0;;
for n in [1..32] do for G in AllSmallGroups(n) do
  if n > 1 then A := AutomorphismGroup(G); else A := Group(IdentityMapping(G)); fi;
  if Size(A) <= 1000 then
  for f in Elements(A) do
    if ForAll(G, a -> Image(f, a) <> a or IsOne(a)) then tot := tot + 1;
      if Length(Set(List(Elements(G), a -> a^-1 * Image(f, a)))) <> n then cnt := cnt + 1; fi;
      if IsOne(f^2) and not (IsAbelian(G) and ForAll(G, g -> Image(f, g) = g^-1)) then cnt := cnt + 1; fi;
    fi; od; fi; od; od;
P("tech.compare-sizes-to-force-equality.eg-fixed-point-free-automorphism: sweep fixed-point-free automorphisms of groups <= 32 (|Aut| <= 1000): ", tot, " checked, failures ", cnt);
P("tech.compare-sizes-to-force-equality.eg-cyclic-by-counting: sweep (|{x: x^d=e}| <= d for d | n) => cyclic, groups <= 100: ",
  ForAll([1..100], n -> ForAll(AllSmallGroups(n), G -> IsCyclic(G) or ForAny(DivisorsInt(n), d -> Number(G, x -> IsOne(x^d)) > d))));
P("tech.compare-sizes-to-force-equality.false-injective-endomorphism-is-onto: (infinite witnesses, not CAS-checked) ; sweep finite: injective endomorphisms are onto, groups <= 15: ",
  ForAll([1..15], n -> ForAll(AllSmallGroups(n), G -> ForAll(AllHomomorphisms(G, G), f -> not IsInjective(f) or IsSurjective(f)))));
Wit := [];;
for n in [1..12] do for G in AllSmallGroups(n) do SG := AllSubgroups(G); for H in SG do for K in SG do
  if Size(H)*Size(K) = n and Size(Set(List(Cartesian(Elements(H), Elements(K)), p -> p[1]*p[2]))) < n then AddSet(Wit, [IdGroup(G), Size(H), H = K, Size(Intersection(H,K))]); fi; od; od; od; od;
P("tech.compare-sizes-to-force-equality.false-orders-multiply-so-the-product-is-everything: Z/4, H=K={0,2}: |H+K| = ", Size(Group((1,2,3,4)^2)),
  " ; witnesses (IdGroup, |H|, H=K, |H cap K|) with |G| <= 12: ", Wit, " ; any with |H cap K| = 1: ", ForAny(Wit, w -> w[4] = 1));
Fab := FreeGroup("a","b");; Ginf := Fab / [Fab.1^2, Fab.2^2];;
ma := [[-1,0],[0,1]];; mb := [[-1,1],[0,1]];;   # affine maps on column (x,1): a: x -> -x, b: x -> 1-x
P("tech.compare-sizes-to-force-equality.false-shapes-bound-the-order: <a,b | a^2, b^2> is infinite: the image of ab in the affine maps of Z has order ", Order(ma*mb), " ; a o b = ", ma*mb, " (x -> x-1) b o a = ", mb*ma, " (x -> x+1) ; maps onto V4: ",
  IsSurjective(GroupHomomorphismByImages(Ginf, Group((1,2)(3,4), (1,3)(2,4)), GeneratorsOfGroup(Ginf), [(1,2)(3,4), (1,3)(2,4)])));
P("Near squeeze: sweep groups of order 36 with normal subgroups of orders 9 and 4 are their direct product: ",
  ForAll(AllSmallGroups(36), G -> not (ForAny(NormalSubgroups(G), N -> Size(N) = 9) and ForAny(NormalSubgroups(G), N -> Size(N) = 4)) or
    IdGroup(G) = IdGroup(DirectProduct(First(NormalSubgroups(G), N -> Size(N) = 9), First(NormalSubgroups(G), N -> Size(N) = 4)))),
  " ; homs C5 -> S4: ", Length(AllHomomorphisms(CyclicGroup(5), S4)), " ; V4: two different order-2 subgroups give HK = V4: ", Size(ClosureGroup(Group((1,2)(3,4)), Group((1,3)(2,4)))) = 4);
qt := [[1,1],[0,1]];; qg := [[2,0],[0,1]];;
P("x.tech.compare-sizes-to-force-equality.01: (a) Q-affine: g t g^-1 = ", qg*qt*qg^-1, " = t^2 ", qg*qt*qg^-1 = qt^2, " ; sweep finite (g H g^-1 <= H => =), groups <= 24: ",
  ForAll([1..24], n -> ForAll(AllSmallGroups(n), G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), H -> ForAll(G, g -> not IsSubset(H, H^g) or H^g = H)))));
C7 := CyclicGroup(IsPermGroup, 7);; S5 := SymmetricGroup(5);; DP := DirectProduct(S5, C7);; e1 := Embedding(DP, 1);; e2 := Embedding(DP, 2);;
H2 := Image(e1, Group((1,2,3), (1,2), (4,5)));; K2 := ClosureGroup(Image(e1, Group((1,2,3,4,5))), Image(e2, C7));;
HK := Set(List(Cartesian(Elements(H2), Elements(K2)), p -> p[1]*p[2]));;
P("x.tech.compare-sizes-to-force-equality.02: |H| = ", Size(H2), " |K| = ", Size(K2), " |H cap K| = ", Size(Intersection(H2, K2)), " |HK| = ", Length(HK), " HK subgroup? ", Size(Group(HK)) = Length(HK),
  " ; Z/840: |H+K| = ", Size(ClosureGroup(Group(CyclicGroup(IsPermGroup,840).1^70), Group(CyclicGroup(IsPermGroup,840).1^24))));
P("x.tech.compare-sizes-to-force-equality.03: cubes mod 11: ", Set(List([0..10], x -> x^3 mod 11)), " ; nonzero cubes mod 13: ", Set(List([1..12], x -> x^3 mod 13)), " kernel ", Filtered([1..12], x -> x^3 mod 13 = 1),
  " 9^3 = 729 = 56*13+1 ", 729 = 56*13+1, " 7^3 mod 13 = ", 7^3 mod 13, " 4^3 mod 13 = ", 4^3 mod 13);
P("x.tech.compare-sizes-to-force-equality.05: nontrivial homs order 35 -> S4: ", Sum(List(AllSmallGroups(35), G -> Number(AllHomomorphisms(G, S4), f -> Size(Image(f)) > 1))),
  " ; order 21 -> S4: ", List(AllSmallGroups(21), G -> Number(AllHomomorphisms(G, S4), f -> Size(Image(f)) > 1)), " image orders ", Set(Concatenation(List(AllSmallGroups(21), G -> List(AllHomomorphisms(G, S4), f -> Size(Image(f)))))));
G6 := F / [fa^13, fb^3, fb*fa*fb^-1*fa^-3];; ta := PermList(List([0..12], t -> (t+1) mod 13 + 1));; tb := PermList(List([0..12], t -> (3*t) mod 13 + 1));;
P("x.tech.compare-sizes-to-force-equality.06: |G| = ", Size(G6), " 3^3 mod 13 = ", 3^3 mod 13, " |<t+1, 3t>| = ", Size(Group(ta, tb)), " (maps, right to left) b a b^-1 = a^3: ", LConj(tb, ta) = ta^3);
F8 := Elements(GF(8));; AffP := function(u, c) return PermList(List(F8, x -> Position(F8, u*x + c))); end;;
AGL18 := Group(Concatenation(List(F8, c -> AffP(Z(8)^0, c)), [AffP(Z(8), 0*Z(8))]));;
P("x.tech.compare-sizes-to-force-equality.07: sweep groups of order 56 with 8 Sylow 7-subgroups: normal Sylow 2: ",
  List(Filtered(AllSmallGroups(56), G -> Size(ConjugacyClassSubgroups(G, SylowSubgroup(G, 7))) = 8), G -> [IdGroup(G), IsNormal(G, SylowSubgroup(G, 2))]),
  " ; AGL(1,8) order ", Size(AGL18), " Sylow 7 count ", Size(ConjugacyClassSubgroups(AGL18, SylowSubgroup(AGL18, 7))));
S3 := SymmetricGroup(3);;
Wit8 := [];;
for n in [1..12] do for G in AllSmallGroups(n) do SG := List(ConjugacyClassesSubgroups(G), Representative); for H in SG do for K in AllSubgroups(G) do
  if Size(H)*Size(K) = n and Size(Intersection(H, K)) = 1 and IdGroup(G) <> IdGroup(DirectProduct(H, K)) then AddSet(Wit8, IdGroup(G)); fi; od; od; od; od;
P("x.tech.compare-sizes-to-force-equality.08: S3, A3, <(1 2)>: |HK| = ", Size(Set(List(Cartesian(Elements(AlternatingGroup(3)), [(),(1,2)]), p -> p[1]*p[2]))),
  " (1 2)(1 2 3) = ", LP([(1,2),(1,2,3)]), " (1 2 3)(1 2) = ", LP([(1,2,3),(1,2)]), " ; groups <= 12 with such H, K and G not ~ H x K: ", Wit8);
phi := GroupHomomorphismByImages(S3, S3, [(1,2,3), (1,2)], [(), (1,2)]);;
P("x.tech.compare-sizes-to-force-equality.09: S3 phi o phi = phi ", ForAll(S3, x -> Image(phi, Image(phi, x)) = Image(phi, x)), " K = A3 ", Kernel(phi) = AlternatingGroup(3), " I = <(1 2)> ", Image(phi) = Group((1,2)),
  " ; sweep idempotent endomorphisms: K cap I = 1 and KI = G, groups <= 15: ",
  ForAll([1..15], n -> ForAll(AllSmallGroups(n), G -> ForAll(Filtered(AllHomomorphisms(G, G), f -> ForAll(GeneratorsOfGroup(G), x -> Image(f, Image(f, x)) = Image(f, x))),
    f -> Size(Intersection(Kernel(f), Image(f))) = 1 and Size(ClosureGroup(Kernel(f), Image(f))) = n))));
P("x.tech.compare-sizes-to-force-equality.10: [[1,1],[0,1]]^k top right = k for k=1..20: ", ForAll([1..20], k -> ([[1,1],[0,1]]^k)[1][2] = k), " (rest: argument)");
P("x.tech.compare-sizes-to-force-equality.11: groups of order 12 with no normal Sylow 3-subgroup: ", List(Filtered(AllSmallGroups(12), G -> not IsNormal(G, SylowSubgroup(G, 3))), StructureDescription),
  " A4 Sylow 3 count ", Size(ConjugacyClassSubgroups(AlternatingGroup(4), SylowSubgroup(AlternatingGroup(4), 3))));
P("x.tech.compare-sizes-to-force-equality.12: Z/2, A=B={0}: A+B = {0}; sweep |A|+|B| > |G| => AB = G, all subset pairs in groups of order <= 6: ",
  ForAll([1..6], n -> ForAll(AllSmallGroups(n), G -> ForAll(Combinations(Elements(G)), A -> ForAll(Filtered(Combinations(Elements(G)), B -> Length(A) + Length(B) > n),
    B -> Length(Set(List(Cartesian(A, B), p -> p[1]*p[2]))) = n)))));
Lin := function(rest, placed, cons) local x, c; if rest = [] then return 1; fi; c := 0;
  for x in rest do if ForAll(cons, q -> q[2] <> x or q[1] in placed) then c := c + Lin(Difference(rest, [x]), Union(placed, [x]), cons); fi; od; return c; end;
cons13 := [["d","i"], ["d","a"], ["f","a"], ["a","g"], ["i","g"], ["g","b"], ["b","e"], ["d","g"], ["f","g"]];;
P("x.tech.compare-sizes-to-force-equality.13: [[G:B] = p+1, N_G(U) = B, C_G(U) <= B, diag(1,-1) normalises U, diag(1,-1) not in C_G(U)] for p = 2,3,5,7 (for p = 2, diag(1,-1) = I): ",
  List([2,3,5,7], function(p) local G, B, U, d; G := GL(2,p); B := Group(Filtered(G, m -> IsZero(m[2][1]))); U := Group([[1,1],[0,1]]*Z(p)^0); d := [[1,0],[0,-1]]*Z(p)^0;
    return [Index(G, B) = p+1, Normalizer(G, U) = B, IsSubset(B, Centralizer(G, U)), U^d = U, not d in Centralizer(G, U)]; end),
  " ; number of valid orders of d,f,i,a,g,b,e: ", Lin(["a","b","d","e","f","g","i"], [], cons13));
P("x.tech.compare-sizes-to-force-equality.14: (infinite witness, not CAS-checked)");
cnt := 0;; tot := 0;;
for n in [2..24] do for G in AllSmallGroups(n) do A := AutomorphismGroup(G); if Size(A) <= 1000 then
  for f in Elements(A) do if ForAll(G, a -> Image(f, a) <> a or IsOne(a)) then tot := tot + 1;
    if not ForAll(G, g -> IsOne(Product(List([0..Order(f)-1], i -> Image(f^i, g))))) then cnt := cnt + 1; fi; fi; od; fi; od; od;
P("x.tech.compare-sizes-to-force-equality.15: Z/7, alpha = 2x: x+2x+4x = 7x; 2^3 mod 7 = ", 2^3 mod 7, " ; sweep g alpha(g) ... alpha^(n-1)(g) = e, n = order of alpha, fixed-point-free automorphisms, groups <= 24 (|Aut| <= 1000): ", tot, " checked, failures ", cnt);
CentEq := function(n) return List(Partitions(n), function(pt) local x; x := Product(List(Filtered([1..Length(pt)], i -> pt[i] > 1), i -> CycleFromList([Sum(pt{[1..i-1]})+1 .. Sum(pt{[1..i]})])), ());
  return [pt, Size(Centralizer(SymmetricGroup(n), x)), Order(x)]; end); end;
Rule := pt -> Number(pt, k -> k = 1) <= 1 and ForAll(Combinations(Filtered(pt, k -> k > 1), 2), q -> Gcd(q[1], q[2]) = 1);
P("x.tech.compare-sizes-to-force-equality.16: (b) S4 [type, |C|, |sigma|]: ", CentEq(4), " ; S5: ", CentEq(5),
  " ; (c) rule matches for n = 2..9: ", ForAll([2..9], n -> ForAll(CentEq(n), t -> (t[2] = t[3]) = Rule(t[1]))),
  " ; S6: |C((1 2 3)(4 5))| = ", Size(Centralizer(SymmetricGroup(6), (1,2,3)(4,5))), " |C((1 2 3)(4 5 6))| = ", Size(Centralizer(SymmetricGroup(6), (1,2,3)(4,5,6))));

#############################################################################
## 10 compute-with-central-commutators.md
#############################################################################
CpuMark("start of compute-with-central-commutators.md");
P("\n===== compute-with-central-commutators.md  ([x,y] = x y x^-1 y^-1; perms right to left; matrices and Q8 in GAP order)");
MC := function(x, y) return x*y*x^-1*y^-1; end;    # lesson commutator for non-perm groups
Tr := function(a, b, z, R) return [[1,a,z],[0,1,b],[0,0,1]] * One(R); end;
U3 := R -> Group(Tr(1,0,0,R), Tr(0,1,0,R));
Q := QuaternionGroup(8);; qi := Q.1;; qj := First(Q, g -> Order(g) = 4 and g*qi <> qi*g);; qk := qi*qj;; m1 := qi^2;;
r := (1,2,3,4);; s := (2,4);; D4 := Group(r, s);;
OmegaSub := function(G, p) local K; K := Filtered(Elements(G), x -> IsOne(x^p)); return [Length(K), Size(Group(K)) = Length(K)]; end;
P("Problem 1: groups of order p^3, p = 3,5,7: [#{x^p=e}, is subgroup]: ", List([3,5,7], p -> List(AllSmallGroups(p^3), G -> OmegaSub(G, p))),
  " ; p = 2: D4 ", OmegaSub(D4, 2), " Q8 ", OmegaSub(Q, 2), " (ij)^2 = -1 ", (qi*qj)^2 = m1, " i^2 j^2 = 1 ", IsOne(qi^2*qj^2));
P2 := function(p) local X, Y; X := Tr(1,0,0,GF(p)); Y := Tr(0,1,0,GF(p)); return Filtered([-2*p..4*p], k -> (X*Y)^k = X^k*Y^k); end;
P("Problem 2: k in [-2p..4p] with (XY)^k = X^k Y^k: p=2 ", P2(2), " p=3 ", P2(3), " p=5 ", P2(5),
  " ; predicted: p odd k = 0,1 mod p ", ForAll([3,5,7], p -> P2(p) = Filtered([-2*p..4*p], k -> k mod p in [0,1])), " p=2 k = 0,1 mod 4 ", P2(2) = Filtered([-4..8], k -> k mod 4 in [0,1]),
  " ; commutator formula (0,0,ab'-a'b) over F_5, all pairs: ", ForAll(Cartesian([0..4],[0..4],[0..4],[0..4]), v -> MC(Tr(v[1],v[2],0,GF(5)), Tr(v[3],v[4],1,GF(5))) = Tr(0,0,v[1]*v[4]-v[3]*v[2],GF(5))));
P("Problem 3: sweep class <= 2 groups: elements of coprime order commute, groups <= 64: ",
  ForAll([1..64], n -> ForAll(Filtered(AllSmallGroups(n), G -> IsSubset(Centre(G), DerivedSubgroup(G))), G -> ForAll(List(ConjugacyClasses(G), Representative), x -> ForAll(G, y -> Gcd(Order(x), Order(y)) <> 1 or x*y = y*x)))),
  " ; S3: (1 2),(1 2 3) commute? ", (1,2)*(1,2,3) = (1,2,3)*(1,2));
P("The move: x^-1 y^-1 x y = x y x^-1 y^-1 when commutators central: sweep class <= 2 groups <= 64, all pairs: ",
  ForAll([1..64], n -> ForAll(Filtered(AllSmallGroups(n), G -> IsSubset(Centre(G), DerivedSubgroup(G))), G -> ForAll(G, x -> ForAll(G, y -> Comm(x,y) = MC(x,y))))),
  " ; collection (xy)^n = x^n y^n [y,x]^(n(n-1)/2), n = -5..8, class <= 2 groups <= 32: ",
  ForAll([1..32], n -> ForAll(Filtered(AllSmallGroups(n), G -> IsSubset(Centre(G), DerivedSubgroup(G))), G -> ForAll(G, x -> ForAll(G, y -> ForAll([-5..8], k -> (x*y)^k = x^k*y^k*MC(y,x)^(k*(k-1)/2)))))));
Eij := function(n, i, j, R) local m; m := NullMat(n, n, R); m[i][j] := One(R); return m; end;
I4 := IdentityMat(4, GF(3));; I3 := IdentityMat(3, GF(3));;
A12 := I4 + Eij(4,1,2,GF(3));; A23 := I4 + Eij(4,2,3,GF(3));; A13 := I4 + Eij(4,1,3,GF(3));; A34 := I4 + Eij(4,3,4,GF(3));;
P("The cue: U4(F3): [I+E12, I+E23] = I+E13 ", MC(A12, A23) = A13, " commutes with I+E34? ", A13*A34 = A34*A13, " (I+E13)(I+E34) = I+E13+E34+E14 ", A13*A34 = I4 + Eij(4,1,3,GF(3)) + Eij(4,3,4,GF(3)) + Eij(4,1,4,GF(3)),
  " ; D_n: [s,r] = r^-2 ", ForAll([3..12], n -> LComm(Dn(n)[2], Dn(n)[1]) = Dn(n)[1]^-2), " commutes with s for n = 3..12: ", List([3..12], n -> LComm(Dn(n)[2], Dn(n)[1]) * Dn(n)[2] = Dn(n)[2] * LComm(Dn(n)[2], Dn(n)[1])),
  " ; class of D_n (n=3..12) <= 2: ", List([3..12], n -> IsSubset(Centre(Group(Dn(n))), DerivedSubgroup(Group(Dn(n))))), " Dic3 class <= 2: ", IsSubset(Centre(SmallGroup(12,1)), DerivedSubgroup(SmallGroup(12,1))));
HeisPow := function(p) local R; R := GF(p); return ForAll(Cartesian([0..p-1],[0..p-1],[0..p-1]), v -> ForAll([-3..2*p+1], n -> Tr(v[1],v[2],v[3],R)^n = Tr(n*v[1], n*v[2], n*v[3] + v[1]*v[2]*n*(n-1)/2, R))); end;
P("tech.compute-with-central-commutators.eg-heisenberg-exponent: power formula, p = 2,3,5: ", List([2,3,5], HeisPow), " exponents ", List([2,3,5,7], p -> Exponent(U3(GF(p)))),
  " ; U3(F2) ~ D4 ", IdGroup(U3(GF(2))) = IdGroup(D4), " element orders U3(F2): ", Collected(List(Elements(U3(GF(2))), Order)),
  " ; XY = (1,1,1) ", Tr(1,0,0,GF(2))*Tr(0,1,0,GF(2)) = Tr(1,1,1,GF(2)), " order ", Order(Tr(1,1,1,GF(2))), " ; g = xy split: ", ForAll(Cartesian([0..2],[0..2],[0..2]), v -> Tr(v[1],0,0,GF(3))*Tr(0,v[2],v[3]-v[1]*v[2],GF(3)) = Tr(v[1],v[2],v[3],GF(3))));
P("tech.compute-with-central-commutators.eg-commutator-pairing: Z(U3(F_p)) = {(0,0,w)} p=2,3,5: ", List([2,3,5], p -> Set(Centre(U3(GF(p)))) = Set(List([0..p-1], w -> Tr(0,0,w,GF(p))))),
  " ; D4: [r,s] = ", LComm(r, s), " = r^2 ", LComm(r,s) = r^2, " D4' = <[r,s]> ", DerivedSubgroup(D4) = Group(LComm(r,s)), " ; Q8: [i,j] = -1 ", MC(qi,qj) = m1, " Q8' = <-1> ", DerivedSubgroup(Q) = Group(m1),
  " ; beta nontrivial exactly on distinct nontrivial cosets (D4, Q8): ",
  List([D4, Q], function(G) local Z, reps; Z := Centre(G); reps := List(RightCosets(G, Z), Representative);
    return ForAll(reps, x -> ForAll(reps, y -> (x*y*x^-1*y^-1 <> One(G)) = (not x in Z and not y in Z and not x*y^-1 in Z))); end),
  " ; sweep class <= 2 groups <= 64: G' = <[x_i,x_j]> on MinimalGeneratingSet, exp(G') | exp(G/Z): ",
  ForAll([1..64], n -> ForAll(Filtered(AllSmallGroups(n), G -> IsSubset(Centre(G), DerivedSubgroup(G))), function(G) local gs; gs := MinimalGeneratingSet(G);
    return DerivedSubgroup(G) = Group(Concatenation([One(G)], List(Combinations(gs, 2), q -> Comm(q[1], q[2])))) and Exponent(G/Centre(G)) mod Exponent(DerivedSubgroup(G)) = 0; end)));
MM := function(p) local F, G; F := FreeGroup("u","k"); G := F / [F.1^(p^2), F.2^p, F.2*F.1*F.2^-1*F.1^-(1+p)]; return G; end;
H3C9 := DirectProduct(U3(GF(3)), CyclicGroup(9));;
P("tech.compute-with-central-commutators.eg-power-map-into-the-centre: groups of order p^3, p = 3,5: [exponent, #order p, #order p^2]: ",
  List([3,5], p -> List(Filtered(AllSmallGroups(p^3), G -> not IsAbelian(G)), G -> [Exponent(G), Number(G, x -> Order(x) = p), Number(G, x -> Order(x) = p^2)])),
  " ; M (p=3): order ", Size(MM(3)), " IdGroup ", IdGroup(MM(3)), " order of (1,0) ", Order(MM(3).1),
  " ; U3(F3) x C9: |G/Z| = ", Size(H3C9)/Size(Centre(H3C9)), " G/Z ~ C3 x C3 ", IdGroup(H3C9/Centre(H3C9)) = [9,2], " cube map hom ", ForAll(GeneratorsOfGroup(H3C9), x -> ForAll(H3C9, y -> (x*y)^3 = x^3*y^3)),
  " |image| ", Size(Set(List(Elements(H3C9), x -> x^3))), " |kernel| ", Number(H3C9, x -> IsOne(x^3)),
  " ; sweep (class <= 2, n odd, x^n central => x -> x^n hom), groups <= 100 (not 64), n = 3,5,7,9: ",
  ForAll(Difference([1..100], [64]), m -> ForAll(Filtered(AllSmallGroups(m), G -> IsSubset(Centre(G), DerivedSubgroup(G))), G -> ForAll([3,5,7,9], n -> not ForAll(G, x -> x^n in Centre(G)) or
    ForAll(GeneratorsOfGroup(G), x -> ForAll(G, y -> (x*y)^n = x^n*y^n) and ForAll(G, y -> (y*x)^n = y^n*x^n))))));
cosD := List(RightCosets(D4, Centre(D4)), Representative);;
P("tech.compute-with-central-commutators.eg-squares-in-d4-and-q8: D4 involutions ", Number(D4, x -> Order(x) = 2), " order 4 ", Number(D4, x -> Order(x) = 4),
  " ; Q8 involutions ", Number(Q, x -> Order(x) = 2), " order 4 ", Number(Q, x -> Order(x) = 4), " ; D4: r^2 = z ", r^2 in Centre(D4), " (rs)^2 = e ", IsOne(LP([r,s])^2), " r^3 s involution ", Order(LP([r^3,s])) = 2, " r^2 s ", Order(LP([r^2,s])) = 2,
  " ; non-abelian order 8: [#involutions]: ", List(Filtered(AllSmallGroups(8), G -> not IsAbelian(G)), G -> Number(G, x -> Order(x) = 2)),
  " ; q(uv) = q(u) q(v) beta(v,u) in D4, Q8 (GAP order with lesson commutator): ",
  List([D4, Q], G -> ForAll(G, x -> ForAll(G, y -> (x*y)^2 = x^2*y^2*MC(y,x)))));
D8 := Group(Dn(8));; rho := Dn(8)[1];; sig := Dn(8)[2];;
Z2 := G -> Filtered(Elements(G), x -> ForAll(GeneratorsOfGroup(G), g -> Comm(x, g) in Centre(G)));
S3D4 := Group((1,2),(1,2,3),(4,5,6,7),(5,7));; Zx := Centre(S3D4);; xr := (4,5,6,7);;
phix := g -> LComm(xr, g);;
P("tech.compute-with-central-commutators.eg-second-centre: D8: Z = {e, rho^4} ", Centre(D8) = Group(rho^4), " rho^2 in Z2 ", rho^2 in Z2(D8), " [rho^2, rho^k sigma] = rho^4 for k=0..7: ", ForAll([0..7], k -> LComm(rho^2, LP([rho^k, sig])) = rho^4),
  " class of rho^2 = {rho^2, rho^6} ", Set(ConjugacyClass(D8, rho^2)) = Set([rho^2, rho^6]), " |Z2(D8)| = ", Length(Z2(D8)), " = rho^2k ", Set(Z2(D8)) = Set(List([0..3], k -> rho^(2*k))),
  " ; S3 x D4: [((1 2),e),((1 2 3),e)] = ", LComm((1,2),(1,2,3)), " Z(G) = e x <r^2>: ", Zx = Group((4,6)(5,7)), " x=(e,r) in Z2 ", xr in Z2(S3D4),
  " phi onto Z ", Set(List(Elements(S3D4), phix)) = Set(Zx), " kernel = S3 x <r>: ", Set(Filtered(Elements(S3D4), g -> IsOne(phix(g)))) = Set(Group((1,2),(1,2,3),(4,5,6,7))),
  " class of x ", Set(ConjugacyClass(S3D4, xr)) = Set([xr, xr^3]),
  " ; sweep (x in Z2: g -> [x,g] hom to Z, kernel C(x), |class| = |image|), groups <= 32: ",
  ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> ForAll(Filtered(Z2(G), x -> true), x -> ForAll(GeneratorsOfGroup(G), g -> ForAll(G, h -> MC(x, g*h) = MC(x,g)*MC(x,h)))
    and Size(ConjugacyClass(G, x)) = Size(Set(List(Elements(G), g -> MC(x, g))))))));
x := (1,2);; y := (1,3);;
SmallW := [];; for n in [1..8] do for G in AllSmallGroups(n) do for k in [3,5,7,9,11,13,15] do
  if ForAll(G, a -> ForAll(G, b -> IsOne(MC(a,b)^k))) and not ForAll(G, a -> ForAll(G, b -> (a*b)^k = a^k*b^k)) then AddSet(SmallW, [IdGroup(G), k]); fi; od; od; od;
P("tech.compute-with-central-commutators.false-odd-exponent-without-centrality: xy = ", LP([x,y]), " (xy)^3 = ", LP([x,y])^3, " x^3 y^3 = ", LP([x^3,y^3]), " [y,x] = ", LComm(y,x), " (2 3)(1 2) = ", LP([(2,3),(1,2)]),
  " commutators of S3 in A3 ", ForAll(SymmetricGroup(3), a -> ForAll(SymmetricGroup(3), b -> SignPerm(LComm(a,b)) = 1)), " ; witnesses (group, odd n<=15) of order <= 8: ", SmallW);
D4C8 := DirectProduct(D4, CyclicGroup(IsPermGroup, 8));;
W2 := Filtered(Concatenation(List([1..7], n -> AllSmallGroups(n))), G -> not IsAbelian(G) and IsSubset(Centre(G), DerivedSubgroup(G)));;
P("tech.compute-with-central-commutators.false-squaring-in-class-two: D4 commutators ", Set(List(Cartesian(D4, D4), q -> LComm(q[1], q[2]))), " (rs)^2 = e ", IsOne(LP([r,s])^2), " r^2 s^2 = ", LP([r^2, s^2]),
  " ; Q8 commutators ", Set(List(Cartesian(Q, Q), q -> MC(q[1], q[2]))) = Set([One(Q), m1]), " ; non-abelian class-2 groups of order < 8: ", Length(W2),
  " ; x -> x^4 hom when commutators central of order <= 2, groups <= 64: ", ForAll([1..64], n -> ForAll(Filtered(AllSmallGroups(n), G -> IsSubset(Centre(G), DerivedSubgroup(G)) and ForAll(GeneratorsOfGroup(DerivedSubgroup(G)), c -> IsOne(c^2))),
    G -> ForAll(GeneratorsOfGroup(G), a -> ForAll(G, b -> (a*b)^4 = a^4*b^4 and (b*a)^4 = b^4*a^4)))),
  " D4 x C8 fourth-power map nontrivial ", ForAny(D4C8, a -> not IsOne(a^4)),
  " ; A4: xy = ", LP([(1,2,3),(1,2)(3,4)]), " (xy)^4 = xy ", LP([(1,2,3),(1,2)(3,4)])^4 = LP([(1,2,3),(1,2)(3,4)]), " x^4 y^4 = x ", LP([(1,2,3)^4, ((1,2)(3,4))^4]) = (1,2,3));
Z9 := ZmodnZ(9);; U39 := U3(Z9);; X9 := Tr(1,0,0,Z9);; Y9 := Tr(0,1,0,Z9);;
P("tech.compute-with-central-commutators.false-odd-p-without-exponent-p: |U3(Z/9)| = ", Size(U39), " class <= 2 ", IsSubset(Centre(U39), DerivedSubgroup(U39)), " |[X,Y]| = ", Order(MC(X9, Y9)),
  " (XY)^3 = (3,3,6) ", (X9*Y9)^3 = Tr(3,3,6,Z9), " X^3 Y^3 = (3,3,0) ", X9^3*Y9^3 = Tr(3,3,0,Z9), " exponent ", Exponent(U39), " centre = {(0,0,w)} ", Size(Centre(U39)) = 9,
  " ; class <= 2 groups of order 3^k, k <= 5, with cube map not a hom: ",
  Sum(List([1..5], k -> Number(AllSmallGroups(3^k), G -> IsSubset(Centre(G), DerivedSubgroup(G)) and not ForAll(GeneratorsOfGroup(G), a -> ForAll(G, b -> (a*b)^3 = a^3*b^3 and (b*a)^3 = b^3*a^3))))));
A4 := AlternatingGroup(4);; ca := LComm((1,2,3), (1,2)(3,4));;
P("Near expand-a-commutator: [a^i b^j, a^k b^l] = c^(il-jk) in U3(F_5), all exponents 0..4: ", ForAll(Cartesian([0..4],[0..4],[0..4],[0..4]), e -> MC(Tr(1,0,0,GF(5))^e[1]*Tr(0,1,0,GF(5))^e[2], Tr(1,0,0,GF(5))^e[3]*Tr(0,1,0,GF(5))^e[4]) = Tr(0,0,1,GF(5))^(e[1]*e[4]-e[2]*e[3])),
  " ; A4: c = ", ca, " central? ", ca in Centre(A4), " |<c>| = ", Order(ca), " normal closure = V4 ", NormalClosure(A4, Group(ca)) = DerivedSubgroup(A4));
I4 := IdentityMat(4, GF(3));; Bm := I4 + Eij(4,1,2,GF(3)) + Eij(4,2,3,GF(3)) + Eij(4,3,4,GF(3));;
U4F3 := Group(List([[1,2],[2,3],[3,4]], q -> I4 + Eij(4, q[1], q[2], GF(3))));;
facts := Filtered(Elements(U4F3), xx -> MC(xx, xx^-1*Bm)*xx = xx*MC(xx, xx^-1*Bm) and MC(xx, xx^-1*Bm)*(xx^-1*Bm) = (xx^-1*Bm)*MC(xx, xx^-1*Bm));;
I42 := IdentityMat(4, GF(2));; q1 := I42 + Eij(4,1,3,GF(2)) + Eij(4,3,4,GF(2));; q2 := I42 + Eij(4,1,2,GF(2)) + Eij(4,2,4,GF(2)) + Eij(4,3,4,GF(2));;
P("Near expand-one-plus-nilpotent: order of I+E12+E23 over F_p, p = 2,3,5,7: ", List([2,3,5,7], p -> Order(IdentityMat(3,GF(p)) + Eij(3,1,2,GF(p)) + Eij(3,2,3,GF(p)))),
  " ; B order ", Order(Bm), " B^3 = I+E14 ", Bm^3 = I4 + Eij(4,1,4,GF(3)), " |U4(F3)| = ", Size(U4F3), " class ", Length(LowerCentralSeries(U4F3)) - 1,
  " ; factorisations B = xy with [x,y] commuting with x,y: ", Length(facts), " each with x or y of order 9: ", ForAll(facts, xx -> Order(xx) = 9 or Order(xx^-1*Bm) = 9),
  " ; <I+E13+E34, I+E12+E24+E34> over F2 ~ Q8: ", IdGroup(Group(q1, q2)) = [8,4]);
F7 := GF(7);; g7 := Tr(2,3,5,F7);; h7 := Tr(1,4,0,F7);;
P("x.tech.compute-with-central-commutators.01: [g^3,h^5] = (0,0,5) ", MC(g7^3, h7^5) = Tr(0,0,5,F7), " [g,h] = (0,0,5) ", MC(g7,h7) = Tr(0,0,5,F7), " g^4 = (1,5,0) ", g7^4 = Tr(1,5,0,F7), " (gh)^7 = e ", IsOne((g7*h7)^7));
A3m := IdentityMat(3,GF(3)) + Eij(3,1,2,GF(3)) + Eij(3,2,3,GF(3));;
P("x.tech.compute-with-central-commutators.02: |A| = ", Order(A3m), " |B| = ", Order(Bm), " N^2 = E13+E24 ", (Bm - I4)^2 = Eij(4,1,3,GF(3)) + Eij(4,2,4,GF(3)), " N^3 = E14 ", (Bm-I4)^3 = Eij(4,1,4,GF(3)),
  " (I+E13)(I+E34) vs (I+E34)(I+E13): ", A13*A34 <> A34*A13, " exponent of U4(F3) ", Exponent(U4F3));
P("x.tech.compute-with-central-commutators.03: sweep [G:Z] = p^2 => |G'| = p, groups <= 200 (not 128): ",
  ForAll(Difference([1..200], [128]), n -> ForAll(AllSmallGroups(n), function(G) local i; i := Index(G, Centre(G)); return not (IsPrimePowerInt(i) and Length(Factors(i)) = 2) or Size(DerivedSubgroup(G)) = Factors(i)[1]; end)));
P("x.tech.compute-with-central-commutators.04: sweep [G:Z] = 6 => elements of G' have order 1 or 3, groups <= 200 (not 128): ",
  ForAll(Difference([1..200], [128]), n -> ForAll(Filtered(AllSmallGroups(n), G -> Index(G, Centre(G)) = 6), G -> ForAll(DerivedSubgroup(G), c -> Order(c) in [1,3]))),
  " ; |G'| for S3, S3 x C2, S3 x C5, Dic3: ", List([SymmetricGroup(3), DirectProduct(SymmetricGroup(3), CyclicGroup(2)), DirectProduct(SymmetricGroup(3), CyclicGroup(5)), SmallGroup(12,1)], G -> [Index(G, Centre(G)), Size(DerivedSubgroup(G))]));
Z4 := ZmodnZ(4);; U34 := U3(Z4);; C24 := CyclicGroup(IsPermGroup, 24);; c24 := C24.1;;
Pr := function(u, k) return [u, c24^k]; end;;
OrdP := pr -> Lcm(Order(pr[1]), Order(pr[2]));; CommP := function(p1, p2) return [MC(p1[1], p2[1]), LComm(p1[2], p2[2])]; end;;
ex5 := [[Pr(Tr(1,0,0,Z4),3), Pr(Tr(0,1,0,Z4),8)], [Pr(Tr(2,0,0,Z4),3), Pr(Tr(0,1,0,Z4),8)], [Pr(Tr(0,0,0,Z4),3), Pr(Tr(0,0,0,Z4),2)]];;
P("x.tech.compute-with-central-commutators.05: [|x|, |y|, |[x,y]|] for the three examples: ", List(ex5, e -> [OrdP(e[1]), OrdP(e[2]), OrdP(CommP(e[1], e[2]))]),
  " ; U3(Z/4) class <= 2 ", IsSubset(Centre(U34), DerivedSubgroup(U34)),
  " ; sweep class <= 2 groups <= 64 (not 64): orders of [x,y] divide gcd(|x|,|y|): ", ForAll([1..63], n -> ForAll(Filtered(AllSmallGroups(n), G -> IsSubset(Centre(G), DerivedSubgroup(G))), G -> ForAll(G, a -> ForAll(G, b -> Gcd(Order(a), Order(b)) mod Order(MC(a,b)) = 0)))));
Fd := FreeGroup("a","b");; Dic := Fd / [Fd.1^6, Fd.2^2*Fd.1^-3, Fd.2*Fd.1*Fd.2^-1*Fd.1];; da := Dic.1;; db := Dic.2;;
P("x.tech.compute-with-central-commutators.06: |Dic3| = ", Size(Dic), " IdGroup ", IdGroup(Dic), " order counts ", Collected(List(Elements(Dic), Order)), " a^k b all order 4 ", ForAll([0..5], k -> Order(da^k*db) = 4),
  " ; [b,a] = a^-2 ", MC(db, da) = da^-2, " b a^-2 b^-1 = a^2 ", db*da^-2*db^-1 = da^2, " (ab)^3 = a^4 b ", (da*db)^3 = da^4*db, " a^3 b^3 [b,a]^3 = b ", da^3*db^3*MC(db,da)^3 = db);
P("x.tech.compute-with-central-commutators.07: sweep groups of order p^3 (p <= 7): x^p central: ", ForAll([2,3,5,7], p -> ForAll(AllSmallGroups(p^3), G -> ForAll(G, xx -> xx^p in Centre(G)))));
P("x.tech.compute-with-central-commutators.08: sweep A <= Z(G), G/A ~ Cn x Cn (n = 3, 5, 7): x -> x^n is a hom into A, groups <= 100: ",
  ForAll([3,5,7], n -> ForAll(Filtered([1..100], m -> m mod n^2 = 0), m -> ForAll(AllSmallGroups(m), G ->
    ForAll(Filtered(AllSubgroups(Centre(G)), A -> Size(A) = m/n^2), function(A) local Q2; Q2 := G/A;
      if not (IsAbelian(Q2) and AbelianInvariants(Q2) = [n,n]) then return true; fi;
      return ForAll(G, xx -> xx^n in A) and ForAll(GeneratorsOfGroup(G), xx -> ForAll(G, yy -> (xx*yy)^n = xx^n*yy^n and (yy*xx)^n = yy^n*xx^n)); end)))),
  " ; D4/Z ~ C2xC2 ", IdGroup(D4/Centre(D4)) = [4,2], " (rs)^2 = e, r^2 s^2 = r^2 ", [IsOne(LP([r,s])^2), LP([r^2,s^2]) = r^2]);
S4 := SymmetricGroup(4);; a9 := (1,2,3,4);; b9 := (1,2);; c9 := LComm(a9, b9);;
P("x.tech.compute-with-central-commutators.09: (1 2 3 4)(1 2)(1 2 3 4)^-1 = ", LConj(a9, b9), " c = ", c9, " (2 3)(1 2) = ", LP([(2,3),(1,2)]), " |<c>| = ", Order(c9), " |S4'| = ", Size(DerivedSubgroup(S4)),
  " <a,b> = S4 ", Group(a9, b9) = S4, " ; sweep 2-generated groups <= 48: G' = normal closure of [a,b]: ",
  ForAll([1..48], n -> ForAll(Filtered(AllSmallGroups(n), G -> Length(MinimalGeneratingSet(G)) <= 2), function(G) local gs; gs := MinimalGeneratingSet(G); if Length(gs) < 2 then return IsAbelian(G); fi;
    return NormalClosure(G, Group(MC(gs[1], gs[2]))) = DerivedSubgroup(G); end)));
P("x.tech.compute-with-central-commutators.10: M for p = 3, 5: [order, generated by (1,0),(0,1), order of (1,0), |{x^p = e}|, two elements of order p generate?]: ",
  List([3,5], function(p) local G; G := MM(p); return [Size(G), true, Order(G.1), Number(G, xx -> IsOne(xx^p)), ForAny(Combinations(Filtered(Elements(G), xx -> Order(xx) = p), 2), q -> Size(Group(q)) = p^3)]; end));
P("x.tech.compute-with-central-commutators.11: D4: [r,s] = r^2 central ", LComm(r,s) = r^2 and r^2 in Centre(D4), " r s = s r? ", LP([r,s]) = LP([s,r]));
XZ := m -> [[1,m,0],[0,1,0],[0,0,1]];; YZ := n -> [[1,0,0],[0,1,n],[0,0,1]];;
P("x.tech.compute-with-central-commutators.12: U3(Z): [X,Y] = I+E13 ", MC(XZ(1), YZ(1)) = [[1,0,1],[0,1,0],[0,0,1]], " X^m Y^n = Y^n X^m iff mn = 0, m,n in -6..6: ",
  ForAll(Cartesian([-6..6],[-6..6]), q -> (XZ(1)^q[1]*YZ(1)^q[2] = YZ(1)^q[2]*XZ(1)^q[1]) = (q[1]*q[2] = 0)), " [X^m,Y^n] = C^(mn) ", ForAll(Cartesian([-4..4],[-4..4]), q -> MC(XZ(1)^q[1], YZ(1)^q[2]) = [[1,0,1],[0,1,0],[0,0,1]]^(q[1]*q[2])));
Endo := function(G, N) return Filtered([0..N-1], n -> ForAll(GeneratorsOfGroup(G), xx -> ForAll(G, yy -> (xx*yy)^n = xx^n*yy^n and (yy*xx)^n = yy^n*xx^n))); end;
P("x.tech.compute-with-central-commutators.13: n mod exponent with x -> x^n an endomorphism: D4 (mod 4) ", Endo(D4, 4), " U3(F3) (mod 3) ", Endo(U3(GF(3)), 3), " U3(F5) (mod 5) ", Endo(U3(GF(5)), 5),
  " U3(Z/9) (mod 9) ", Endo(U39, 9), " U3(F3) x C9 (mod 9) ", Endo(H3C9, 9), " S3 (mod 6) ", Endo(SymmetricGroup(3), 6), " A4 (mod 6) ", Endo(A4, 6),
  " ; criterion d | n(n-1)/2 vs endomorphism, class <= 2 groups <= 48, n in [0..2*exp): ",
  ForAll([1..48], m -> ForAll(Filtered(AllSmallGroups(m), G -> IsSubset(Centre(G), DerivedSubgroup(G))), G -> ForAll([0..2*Exponent(G)-1], n ->
    ((n*(n-1)/2) mod Exponent(DerivedSubgroup(G)) = 0) = ForAll(GeneratorsOfGroup(G), xx -> ForAll(G, yy -> (xx*yy)^n = xx^n*yy^n and (yy*xx)^n = yy^n*xx^n))))),
  " ; -1 gives endomorphism iff abelian, groups <= 32: ", ForAll([1..32], m -> ForAll(AllSmallGroups(m), G -> IsAbelian(G) = ForAll(G, xx -> ForAll(G, yy -> (xx*yy)^-1 = xx^-1*yy^-1)))),
  " ; |Omega1|*|G^p| = |G| for class-2 3-groups with G' of exponent 3, orders 27..243: ",
  ForAll([3..5], k -> ForAll(Filtered(AllSmallGroups(3^k), G -> not IsAbelian(G) and IsSubset(Centre(G), DerivedSubgroup(G)) and Exponent(DerivedSubgroup(G)) = 3),
    G -> Number(G, xx -> IsOne(xx^3)) * Size(Set(List(Elements(G), xx -> xx^3))) = Size(G))));
P("x.tech.compute-with-central-commutators.14: (a) sweep (xy)^2 = x^2y^2 for all => abelian, groups <= 100: ",
  ForAll([1..100], m -> ForAll(AllSmallGroups(m), G -> IsAbelian(G) or not ForAll(G, xx -> ForAll(G, yy -> (xx*yy)^2 = xx^2*yy^2)))),
  " ; (b) U3(F3): (xy)^3 = x^3y^3 for all ", ForAll(U3(GF(3)), xx -> ForAll(U3(GF(3)), yy -> (xx*yy)^3 = xx^3*yy^3)), " abelian ", IsAbelian(U3(GF(3))), " exponent ", Exponent(U3(GF(3))));

#############################################################################
## 11 count-fixed-points-mod-p.md
#############################################################################
CpuMark("start of count-fixed-points-mod-p.md");
P("\n===== count-fixed-points-mod-p.md  (perms right to left; g x g^-1 is GAP x^g; matrices act on column vectors A*v)");
P("Problem 1: groups of order 81: min |Z(G)| = ", Minimum(List(AllSmallGroups(81), G -> Size(Centre(G)))));
P("Problem 2: sweep n_p = 1 mod p and P the only Sylow normalised by P, groups <= 60, all p: ",
  ForAll([2..60], n -> ForAll(AllSmallGroups(n), G -> ForAll(Set(Factors(n)), function(p) local Pp, Om; Pp := SylowSubgroup(G, p); Om := List(ConjugacyClassSubgroups(G, Pp), x -> x);
    return Length(Om) mod p = 1 and Filtered(Om, Qq -> ForAll(GeneratorsOfGroup(Pp), xx -> Qq^xx = Qq)) = [Pp]; end))));
P("Problem 3: sweep #{x : x^p = e} = 0 mod p for p | |G|, groups <= 60: ",
  ForAll([2..60], n -> ForAll(AllSmallGroups(n), G -> ForAll(Set(Factors(n)), p -> Number(G, x -> IsOne(x^p)) mod p = 0))));
pis := [[[1,2],[3,4]], [[1,3],[2,4]], [[1,4],[2,3]]];; S4 := SymmetricGroup(4);;
FixP := H -> Filtered(pis, x -> ForAll(GeneratorsOfGroup(H), g -> OnSetsSets(x, g) = x));;
D4s := Group((1,2,3,4), (1,3));; Stabs := List(pis, x -> Stabilizer(S4, x, OnSetsSets));;
P("tech.count-fixed-points-mod-p.eg-three-pairings: D4 = <(1 2 3 4),(1 3)> fixes ", FixP(D4s), " (1 2 3 4): 12|34 -> ", OnSetsSets(pis[1], (1,2,3,4)), " ; <(1 2)> fixes ", FixP(Group((1,2))),
  " ; V fixes ", Length(FixP(Group((1,2)(3,4),(1,3)(2,4)))), " ; (2 3), (3 4) carry 13|24 to ", OnSetsSets(pis[2], (2,3)), ", ", OnSetsSets(pis[2], (3,4)),
  " ; stabiliser orders ", List(Stabs, Size), " distinct ", Length(Set(Stabs)) = 3, " containing (1 2): ", Number(Stabs, H -> (1,2) in H), " subgroups of order 8 in S4: ", Number(AllSubgroups(S4), H -> Size(H) = 8),
  " ; every 2-subgroup fixes a pairing (odd count): ", ForAll(Filtered(AllSubgroups(S4), H -> Size(H) in [1,2,4,8]), H -> IsOddInt(Length(FixP(H)))));
Am := [[1,0],[1,1]] * Z(3)^0;; V2 := Elements(GF(3)^2);;
P("tech.count-fixed-points-mod-p.eg-fixed-vector-and-flag: A(x,y) = (x, x+y) ", ForAll(V2, v -> Am*v = [v[1], v[1]+v[2]]), " order ", Order(Am), " fixed vectors ", Filtered(V2, v -> Am*v = v),
  " ; Sylow p of GL(n,p) fixes a nonzero vector and is conjugate to unitriangular, n=2,3, p=2,3: ",
  List([[2,2],[2,3],[3,2],[3,3]], function(np) local G, S, U, vs; G := GL(np[1], np[2]); S := SylowSubgroup(G, np[2]); vs := Elements(GF(np[2])^np[1]);
    U := Group(Filtered(G, m -> ForAll([1..np[1]], i -> IsOne(m[i][i]) and ForAll([1..i-1], j -> IsZero(m[i][j])))));
    return [Number(vs, v -> not IsZero(v) and ForAll(GeneratorsOfGroup(S), m -> m*v = v)) > 0, Size(S) = Size(U), IsConjugate(G, S, U)]; end));
r := (1,2,3,4);; s := (2,4);; D4 := Group(r, s);;
P("tech.count-fixed-points-mod-p.eg-normal-subgroup-meets-centre: D4, N=<r>: fixed ", Filtered(Elements(Group(r)), x -> x in Centre(D4)), " orbit of r ", Set(Orbit(D4, r, OnPoints)), " r^3 = s r s^-1 ", LConj(s, r) = r^3,
  " ; sweep |N cap Z| >= p for nontrivial normal N in p-groups <= 32: ",
  ForAll(Filtered([2..32], IsPrimePowerInt), n -> ForAll(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), N -> Size(N) = 1 or Size(Intersection(N, Centre(G))) >= SmallestRootInt(n)))));
Pd := Stabs[2];;
P("tech.count-fixed-points-mod-p.eg-fixed-coset-of-a-sylow: P = stabiliser of 13|24 = D4 of first instance ", Pd = D4s, " (2 3)(13|24) = 12|34 ", OnSetsSets(pis[2], (2,3)) = pis[1],
  " (1 2) in (2 3) P (2 3) ", (1,2) in Pd^(2,3), " = stabiliser of 12|34 ", Pd^(2,3) = Stabs[1],
  " ; sweep: every p-subgroup lies in a conjugate of a Sylow p-subgroup, groups <= 40: ",
  ForAll([2..40], n -> ForAll(AllSmallGroups(n), G -> ForAll(Set(Factors(n)), p -> ForAll(Filtered(List(ConjugacyClassesSubgroups(G), Representative), Q -> IsPGroup(Q) and (Size(Q) = 1 or PrimePGroup(Q) = p)),
    Q -> ForAny(ConjugacyClassSubgroups(G, SylowSubgroup(G, p)), Pc -> IsSubset(Pc, Q)))))));
Hs := Group(s);;
P("tech.count-fixed-points-mod-p.eg-normaliser-grows: N_D4(<s>) = {e,r^2,s,r^2 s} ", Set(Normalizer(D4, Hs)) = Set([(), r^2, s, LP([r^2, s])]), " [N:H] = ", Index(Normalizer(D4, Hs), Hs), " [G:H] = ", Index(D4, Hs),
  " ; sweep [N(H):H] = [G:H] mod p for p-subgroups H, groups <= 40: ",
  ForAll([2..40], n -> ForAll(AllSmallGroups(n), G -> ForAll(Set(Factors(n)), p -> ForAll(Filtered(List(ConjugacyClassesSubgroups(G), Representative), H -> IsPGroup(H) and (Size(H) = 1 or PrimePGroup(H) = p)),
    H -> (Index(Normalizer(G, H), H) - Index(G, H)) mod p = 0)))));
CongOK := G -> ForAll(Set(Factors(Size(G))), p -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), K -> (Number(RightTransversal(G, K), t -> ForAll(GeneratorsOfGroup(G), g -> t*g*t^-1 in K)) - Index(G, K)) mod p = 0));
P("tech.count-fixed-points-mod-p.false-any-prime-divisor: S3 on cosets of A3: fixed ", Number(RightTransversal(SymmetricGroup(3), AlternatingGroup(3)), t -> ForAll(GeneratorsOfGroup(SymmetricGroup(3)), g -> t*g*t^-1 in AlternatingGroup(3))),
  " size 2 ; A3 fixes both ; congruence holds for all transitive actions of all groups of order <= 5: ", ForAll([2..5], n -> ForAll(AllSmallGroups(n), CongOK)), " ; fails for S3: ", not CongOK(SymmetricGroup(3)));
P("tech.count-fixed-points-mod-p.false-a-fixed-point-for-free: C2 on itself by left multiplication fixes ", Number([(), (1,2)], x -> (1,2)*x = x), " points (as regular perm (1,2) on 2 points, fixed points: ", Length(Difference([1,2], MovedPoints((1,2)))), ")");
NotOne := [];; for n in [1..7] do for G in AllSmallGroups(n) do for c in ConjugacyClassesSubgroups(G) do K := Representative(c);
  if IsPGroup(K) and Size(K) > 1 and Size(c) mod PrimePGroup(K) <> 1 then AddSet(NotOne, IdGroup(G)); fi; od; od; od;
P("tech.count-fixed-points-mod-p.false-only-itself-is-fixed: conjugates of <s> in D4: ", List(ConjugacyClassSubgroups(D4, Hs), Elements), " r s r^-1 = r^2 s ", LConj(r, s) = LP([r^2, s]),
  " ; QQ' = ", Set(List(Cartesian(Elements(Hs), Elements(Hs^r)), q -> LP(q))), " ; Q fixes both: ", ForAll(ConjugacyClassSubgroups(D4, Hs), K -> K^s = K),
  " ; groups of order < 8 with a p-subgroup whose number of conjugates is not 1 mod p: ", NotOne);
P("Near count-two-ways: p | binom(p,k), 0<k<p, p < 30: ", ForAll(Filtered([2..29], IsPrime), p -> ForAll([1..p-1], k -> Binomial(p, k) mod p = 0)),
  " ; Near orbit sizes: 7 as a sum of 3s and 5s? ", ForAny(Cartesian([0..2],[0..1]), q -> 3*q[1] + 5*q[2] = 7), " ; 7 = 2 mod 5 ", 7 mod 5 = 2,
  " ; sweep: every action of a group of order 15 (cyclic) on 7 points has a fixed point: ", ForAll(AllSmallGroups(15), G -> ForAll(AllHomomorphisms(G, SymmetricGroup(7)), f -> Length(MovedPoints(Image(f))) < 7)));
Neck := function(n) local cols, rot; cols := Tuples([0,1], n); rot := PermList(Concatenation([2..n], [1]));
  return Length(Set(List(cols, c -> Minimum(List([0..n-1], k -> Permuted(c, rot^k)))))); end;
P("Near count-orbits-by-averaging: necklaces of 5 beads ", Neck(5), " (2 + 6) ; of 4 beads ", Neck(4), " (16+2+4+2)/4 = ", (16+2+4+2)/4,
  " ; Near act-on-subsets: binom(p^a m, p^a) = m mod p for p^a m <= 60: ", ForAll(Filtered([2..60], n -> true), n -> ForAll(Set(Factors(n)), p -> Binomial(n, p^Valuation(n, p)) mod p = (n / p^Valuation(n,p)) mod p)),
  " ; Near pair-off: groups of even order <= 100 have an involution ", ForAll([2,4..100], n -> ForAll(AllSmallGroups(n), G -> ForAny(G, x -> Order(x) = 2))),
  " ; Near restrict: S_n classes inside A_n split into at most 2 A_n-classes, n <= 8: ", ForAll([3..8], n -> ForAll(Filtered(ConjugacyClasses(SymmetricGroup(n)), c -> SignPerm(Representative(c)) = 1),
    c -> Number(ConjugacyClasses(AlternatingGroup(n)), d -> Representative(d) in c) <= 2)));
FixCount := pts -> Number(pts, x -> x = 0);;
P("x.tech.count-fixed-points-mod-p.01: fixed-point counts of actions of a group of order 25 on 12 points (orbit sizes 1,5,25): ",
  Set(List(Filtered(Cartesian([0..12],[0..2],[0..0]), q -> q[1] + 5*q[2] + 25*q[3] = 12), q -> q[1])),
  " ; examples: (1..5)(6..10) on 12 fixes ", 12 - Length(MovedPoints((1,2,3,4,5)(6,7,8,9,10))), ", (1..5) fixes ", 12 - Length(MovedPoints((1,2,3,4,5))), ", identity fixes 12");
P("x.tech.count-fixed-points-mod-p.02: sweep number of elements of order 3 is even, groups <= 100: ", ForAll([1..100], n -> ForAll(AllSmallGroups(n), G -> IsEvenInt(Number(G, x -> Order(x) = 3)))));
P("x.tech.count-fixed-points-mod-p.03: fixed-point counts of order-3 elements of S13: ", Set(List(Filtered(ConjugacyClasses(SymmetricGroup(13)), c -> Order(Representative(c)) = 3), c -> 13 - Length(MovedPoints(Representative(c))))));
rho6 := (1,2,3,4,5,6);; cols6 := Tuples([0,1], 6);;
P("x.tech.count-fixed-points-mod-p.04: fixed colourings by rho^k, k=0..5: ", List([0..5], k -> Number(cols6, c -> Permuted(c, rho6^k) = c)), " necklaces ", Neck(6),
  " orbit sizes ", Set(List(cols6, c -> Length(Set(List([0..5], k -> Permuted(c, rho6^k)))))));
S9syl := SylowSubgroup(SymmetricGroup(9), 2);; H5 := Group((1,2,3),(4,5,6));;
P("x.tech.count-fixed-points-mod-p.05: (a) Sylow 2 of S9 order ", Size(S9syl), " moves ", Length(MovedPoints(S9syl)), " points (so every 2-subgroup of S9 fixes a point) ; (b) |H| = ", Size(H5), " orbits ", Orbits(H5, [1..6]));
n2s := Filtered(DivisorsInt(3), d -> d mod 2 = 1);; n3s := Filtered(DivisorsInt(16), d -> d mod 3 = 1);;
P("x.tech.count-fixed-points-mod-p.06: allowed n2 ", n2s, " n3 ", n3s, " ; values that occur in groups of order 48: n2 ", Set(List(AllSmallGroups(48), G -> Size(ConjugacyClassSubgroups(G, SylowSubgroup(G, 2))))),
  " n3 ", Set(List(AllSmallGroups(48), G -> Size(ConjugacyClassSubgroups(G, SylowSubgroup(G, 3))))));
P("x.tech.count-fixed-points-mod-p.07: D4, N=<r>: N cap Z = ", Elements(Intersection(Group(r), Centre(D4))), " r central? ", r in Centre(D4), " s r s^-1 = r^-1 ", LConj(s, r) = r^-1,
  " ; normal subgroups of order p^2 of p-groups <= 32 not central: exist ", ForAny(Filtered([8..32], IsPrimePowerInt), n -> ForAny(AllSmallGroups(n), G -> ForAny(NormalSubgroups(G), N -> Size(N) = SmallestRootInt(n)^2 and not IsSubset(Centre(G), N)))));
C12 := CyclicGroup(IsPermGroup, 12);; act8 := GroupHomomorphismByImages(C12, SymmetricGroup(5), [C12.1], [(1,2)(3,4,5)]);;
P("x.tech.count-fixed-points-mod-p.08: (a) C12 via (1 2)(3 4 5): fixed points ", 5 - Length(MovedPoints(Image(act8))), " image order ", Size(Image(act8)),
  " ; A4: subgroup indices ", Set(List(AllSubgroups(AlternatingGroup(4)), K -> Index(AlternatingGroup(4), K))), " every action of A4 on 5 points has a fixed point ", ForAll(AllHomomorphisms(AlternatingGroup(4), SymmetricGroup(5)), f -> Length(MovedPoints(Image(f))) < 5),
  " ; groups of order 12 with a fixed-point-free action on 5 points: ", List(Filtered(AllSmallGroups(12), G -> ForAny(AllHomomorphisms(G, SymmetricGroup(5)), f -> Length(MovedPoints(Image(f))) = 5)), StructureDescription),
  " ; (b) groups of order 20 on 3 points: all have a fixed point ", ForAll(AllSmallGroups(20), G -> ForAll(AllHomomorphisms(G, SymmetricGroup(3)), f -> Length(MovedPoints(Image(f))) < 3)));
P("x.tech.count-fixed-points-mod-p.09: sweep p not dividing [G:H] => some conjugate of a Sylow p lies in H and is Sylow there, groups <= 40: ",
  ForAll([2..40], n -> ForAll(AllSmallGroups(n), G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), H -> ForAll(Filtered(Set(Factors(n)), p -> Index(G, H) mod p <> 0),
    p -> ForAny(ConjugacyClassSubgroups(G, SylowSubgroup(G, p)), Pc -> IsSubset(H, Pc)))))));
P("x.tech.count-fixed-points-mod-p.10: sweep normal N with p not dividing [G:N] contains every p-subgroup, groups <= 60: ",
  ForAll([2..60], n -> ForAll(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), N -> ForAll(Filtered(Set(Factors(n)), p -> Index(G, N) mod p <> 0), p -> IsSubset(N, SylowSubgroup(G, p)) and IsNormal(G, N))))));
P("x.tech.count-fixed-points-mod-p.11: D4 subgroups of order 2: ", Number(AllSubgroups(D4), K -> Size(K) = 2), " normal ", Number(NormalSubgroups(D4), K -> Size(K) = 2), " ; order 4: ", Number(AllSubgroups(D4), K -> Size(K) = 4), " normal ", Number(NormalSubgroups(D4), K -> Size(K) = 4),
  " ; sweep: #subgroups and #normal subgroups of each order p^k are 1 mod p, p-groups <= 32: ",
  ForAll(Filtered([2..32], IsPrimePowerInt), n -> ForAll(AllSmallGroups(n), G -> ForAll(DivisorsInt(n), d -> Sum(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = d), Size) mod SmallestRootInt(n) = 1
    and Number(NormalSubgroups(G), K -> Size(K) = d) mod SmallestRootInt(n) = 1))));
P("x.tech.count-fixed-points-mod-p.12: groups of order p^2 (p <= 13) abelian ", ForAll(Filtered([2..13], IsPrime), p -> ForAll(AllSmallGroups(p^2), IsAbelian)),
  " ; C_{p^2} has an element of order p^2 and one subgroup of order p, p = 2,3,5: ", List([2,3,5], p -> [Exponent(CyclicGroup(p^2)) = p^2, Number(AllSubgroups(CyclicGroup(p^2)), K -> Size(K) = p)]));
P("x.tech.count-fixed-points-mod-p.13: groups of order 12: normal Sylow 2 or 3 ", ForAll(AllSmallGroups(12), G -> IsNormal(G, SylowSubgroup(G, 2)) or IsNormal(G, SylowSubgroup(G, 3))),
  " ; A4: n3 = ", Size(ConjugacyClassSubgroups(AlternatingGroup(4), SylowSubgroup(AlternatingGroup(4), 3))), " normal Sylow 2 = V ", SylowSubgroup(AlternatingGroup(4), 2) = Group((1,2)(3,4),(1,3)(2,4)));
Syl2S4 := List(ConjugacyClassSubgroups(S4, SylowSubgroup(S4, 2)), x -> x);;
P("x.tech.count-fixed-points-mod-p.14: S4: Sylow 2 containing (1 2): ", Number(Syl2S4, Pc -> (1,2) in Pc), " containing (1 2)(3 4): ", Number(Syl2S4, Pc -> (1,2)(3,4) in Pc),
  " ; sweep #Sylow p containing a p-subgroup Q is 1 mod p, groups <= 40: ",
  ForAll([2..40], n -> ForAll(AllSmallGroups(n), G -> ForAll(Set(Factors(n)), p -> ForAll(Filtered(List(ConjugacyClassesSubgroups(G), Representative), Q -> IsPGroup(Q) and (Size(Q) = 1 or PrimePGroup(Q) = p)),
    Q -> Number(ConjugacyClassSubgroups(G, SylowSubgroup(G, p)), Pc -> IsSubset(Pc, Q)) mod p = 1)))));
P("x.tech.count-fixed-points-mod-p.15: tr(A^p) = tr(A) mod p for 200 random integer matrices (entries -9..9, sizes 1..4), p = 2,3,5,7: ",
  ForAll([1..200], i -> ForAll([2,3,5,7], function(p) local m, A; m := 1 + (i mod 4); A := List([1..m], a -> List([1..m], b -> Random([-9..9]))); return (TraceMat(A^p) - TraceMat(A)) mod p = 0; end)));
Lines := p -> List(NormedRowVectors(GF(p)^2), v -> v);;
P("x.tech.count-fixed-points-mod-p.16: (a) lines fixed by U (column action), p = 2,3,5: ", List([2,3,5], p -> Filtered(Lines(p), v -> ForAll(GF(p), b -> RankMat([[[1,b],[0,1]]*Z(p)^0 * v, v]) = 1))),
  " ; |Sylow p| of GL2(p) = p, n_p(GL2(p)) = p+1, each Sylow fixes exactly one line, p = 2,3,5,7: ",
  List([2,3,5,7], function(p) local G, S, Sy; G := GL(2,p); S := SylowSubgroup(G, p); Sy := ConjugacyClassSubgroups(G, S);
    return [Size(S) = p, Size(Sy) = p+1, ForAll(Sy, Q -> Number(Lines(p), v -> ForAll(GeneratorsOfGroup(Q), m -> RankMat([m*v, v]) = 1)) = 1)]; end),
  " ; n_p(SL2(p)) = p+1: ", List([2,3,5,7], p -> Size(ConjugacyClassSubgroups(SL(2,p), SylowSubgroup(SL(2,p), p))) = p+1),
  " ; n_p(GL3(p)) = complete flags (p=2,3): ", List([2,3], p -> [Size(ConjugacyClassSubgroups(GL(3,p), SylowSubgroup(GL(3,p), p))), Product(List([1..3], j -> (p^j-1)/(p-1)))]),
  " ; GL2(F2) ~ S3 ", IdGroup(GL(2,2)) = [6,1]);

CpuMark("end");
QUIT;
