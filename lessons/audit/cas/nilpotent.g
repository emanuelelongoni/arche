# nilpotent.g -- GAP 4.12 checks of the concrete claims in lessons/groups/nilpotent/*.md
# Run: timeout 900 gap -q nilpotent.g < /dev/null
# Each line prints a unit id (or a short tag) and the value GAP computed.
# The values were compared with the lesson text by hand (see nilpotent-findings.md).
# Conventions (README.md):
#  - lesson D_n has order 2n; built as permutations on n points, r = (1,...,n), s a reflection.
#  - lessons compose permutations right to left: lesson xy is GAP y*x, written LP(x,y).
#  - lessons define [x,y] = x^-1 y^-1 x y (checked in each lesson's conventions paragraph).
#    For permutations this is LComm(x,y) = LP(x^-1,y^-1,x,y); for matrices and pc groups
#    it is GAP's Comm(x,y). Iterated commutators are left-normed: [x,y,z] = [[x,y],z].
#  - subgroup-level objects ([H,K], series, centres) do not depend on the order of composition.
SizeScreen([4000, 40]);
P := function(arg) CallFuncList(Print, arg); Print("\n"); end;
LP := function(arg) return Product(Reversed(arg)); end;
LComm := function(x, y) return LP(x^-1, y^-1, x, y); end;
T0 := Runtime();
TT := function(tag) P("#time ", tag, " ", Runtime() - T0); end;
Dn := function(n) local r, s;
  if n = 1 then return rec(G := Group((1,2)), r := (), s := (1,2)); fi;
  if n = 2 then return rec(G := Group((1,2),(3,4)), r := (1,2), s := (3,4)); fi;
  r := PermList(Concatenation([2..n], [1]));
  s := PermList(List([1..n], i -> ((1 - i) mod n) + 1));
  return rec(G := Group(r, s), r := r, s := s); end;
# Z_0..Z_n and gamma_1..gamma_n
Zs := function(G, n) local L, Z, h, i;
  L := [TrivialSubgroup(G)]; Z := L[1];
  for i in [1..n] do
    h := NaturalHomomorphismByNormalSubgroup(G, Z);
    Z := PreImage(h, Centre(Image(h))); Add(L, Z);
  od; return L; end;
Gams := function(G, n) local L, i;
  L := [G]; for i in [2..n] do Add(L, CommutatorSubgroup(L[i-1], G)); od; return L; end;
Zi := function(G, i) return Zs(G, i)[i+1]; end;     # Z_i
Gi := function(G, i) return Gams(G, i)[i]; end;     # gamma_i
UpSizes := function(G, n) return List(Zs(G, n), Size); end;
LoSizes := function(G, n) return List(Gams(G, n), Size); end;
Cls := function(G) if IsNilpotentGroup(G) then return NilpotencyClassOfGroup(G); fi; return "not nilpotent"; end;
SD := StructureDescription;
IsCentralChain := function(G, L)  # L = [G_0=1, ..., G_n=G]
  return ForAll([1..Length(L)-1], i -> IsSubgroup(L[i], CommutatorSubgroup(L[i+1], G))); end;
Heis := function(p) local F, gens;  # (a,b,z) = [[1,a,z],[0,1,b],[0,0,1]]
  F := GF(p);
  return function(a, b, z) return [[1,a,z],[0,1,b],[0,0,1]] * One(F); end; end;
PermOf := function(H) return Image(IsomorphismPermGroup(H), H); end; PermImg := PermOf;  # Image(iso) without H gives the GL image for SL(n,q) in GAP 4.12
# fp-group helpers: returns rec(G := perm image, a := image of first gen, x := image of second gen)
FP2 := function(rels) local F, Q, iso; F := FreeGroup("a","x"); Q := F / rels(F.1, F.2);
  iso := IsomorphismPermGroup(Q);
  return rec(G := Image(iso), a := Image(iso, Q.1), x := Image(iso, Q.2)); end;
Dic := n -> FP2(function(a,x) return [a^(2*n), x^2*a^-n, x^-1*a*x*a]; end);
SemiD := m -> FP2(function(a,x) return [a^(2^(m-1)), x^2, x*a*x*a^-(2^(m-2)-1)]; end);
GQ := m -> FP2(function(a,x) return [a^(2^(m-1)), x^2*a^-(2^(m-2)), x^-1*a*x*a]; end); # Q_{2^m}
NInv := G -> Number(Elements(G), g -> Order(g) = 2);
DerLen := function(G) return Length(DerivedSeriesOfGroup(G)) - 1; end;
NSyl := function(G, p) return Size(ConjugacyClassSubgroups(G, SylowSubgroup(G, p))); end;
# unitriangular group U_n(F_q) and its filtration U^(k)
UT := function(n, q) local F, gens, i, j, M;
  F := GF(q); gens := [];
  for i in [1..n-1] do for j in [i+1..n] do for M in [Z(q)^0] do
    M := IdentityMat(n, F); M[i][j] := One(F); Add(gens, M); od; od; od;
  return Group(gens); end;
UFilt := function(U, n, k) return Subgroup(U, Filtered(Elements(U), g -> ForAll([1..n], i -> ForAll([i..n], j -> j - i >= k or i = j or IsZero(g[i][j]))))); end;
NCls := G -> Length(ConjugacyClasses(G));
LX := function(x, y) return LP(y^-1, x, y); end;           # lesson x^y = y^-1 x y, permutations
LC3 := function(x, y, z) return LComm(LComm(x, y), z); end;  # lesson [x,y,z], permutations
HW := function(x, y, z) return [LX(LC3(x, y^-1, z), y), LX(LC3(y, z^-1, x), z), LX(LC3(z, x^-1, y), x)]; end;
C3a := function(x, y, z) return Comm(Comm(x, y), z); end;    # [x,y,z] for non-permutation groups
SubCommSet := function(H, K) return Set(List(Cartesian(Elements(H), Elements(K)), p -> LComm(p[1], p[2]))); end;
CS := CommutatorSubgroup;
P("==== 01-central-series ====");
# conventions C1-C4 on S4 with the lesson product
S4 := SymmetricGroup(4);; ELS := Elements(S4);;
P("conventions (C1)-(C4) on S4 (lesson product): ",
  ForAll(ELS, x -> ForAll(ELS, y -> LComm(x,y)^-1 = LComm(y,x) and LP(y^-1,x,y) = LP(x, LComm(x,y)))),
  " ", ForAll(ELS, x -> ForAll(ELS, g -> ForAll(ELS, h ->
     LComm(x, LP(g,h)) = LP(LComm(x,h), LP(h^-1, LComm(x,g), h)) and
     LComm(LP(x,g), h) = LP(LP(g^-1, LComm(x,h), g), LComm(g,h))))));
D4 := Dn(4);; r := D4.r;; s := D4.s;; G := D4.G;;
P("grp.nilpotent.pair-d4-and-s3 D4: Z sizes ", UpSizes(G,3), " Z1=<r^2>? ", Zi(G,1) = Group(r^2),
  " gamma sizes ", LoSizes(G,4), " gamma2=<r^2>? ", Gi(G,2) = Group(r^2), " [r,s]=r^2? ", LComm(r,s) = r^2);
S3 := SymmetricGroup(3);;
P("grp.nilpotent.pair-d4-and-s3 S3: Z sizes ", UpSizes(S3,3), " gamma sizes ", LoSizes(S3,4),
  " [(123),(12)] = ", LComm((1,2,3),(1,2)), " (12)(123)(12)^-1 = ", LP((1,2),(1,2,3),(1,2)));
# eg-series-of-small-p-groups
Q8 := QuaternionGroup(IsPermGroup, 8);;
P("grp.nilpotent.eg-series-of-small-p-groups Q8: Z sizes ", UpSizes(Q8,3), " gamma sizes ", LoSizes(Q8,3),
  " Z1=gamma2? ", Zi(Q8,1) = Gi(Q8,2));
D8 := Dn(8);; r8 := D8.r;; s8 := D8.s;;
P("grp.nilpotent.eg-series-of-small-p-groups D8(16): Z sizes ", UpSizes(D8.G,4),
  " Z1=<r^4> ", Zi(D8.G,1) = Group(r8^4), " Z2=<r^2> ", Zi(D8.G,2) = Group(r8^2),
  " gamma sizes ", LoSizes(D8.G,4), " gamma2=<r^2> ", Gi(D8.G,2)=Group(r8^2), " gamma3=<r^4> ", Gi(D8.G,3) = Group(r8^4),
  " [r^k,r^j s]=r^-2k all j,k: ", ForAll([0..7], k -> ForAll([0..7], j -> LComm(r8^k, LP(r8^j, s8)) = r8^(-2*k))),
  " [r^-1,s]=r^2: ", LComm(r8^-1, s8) = r8^2, " [r^j s, r]=r^2 all j: ", ForAll([0..7], j -> LComm(LP(r8^j,s8), r8) = r8^2));
for p in [2,3,5,7] do
  M := Heis(p);; H := Group(M(1,0,0), M(0,1,0));;
  ok := ForAll(GF(p), a -> ForAll(GF(p), b -> ForAll(GF(p), a2 -> ForAll(GF(p), b2 ->
        Comm(M(a,b,0), M(a2,b2,One(GF(p)))) = M(0,0,a*b2-a2*b) and
        M(a,b,0)*M(a2,b2,One(GF(p))) = M(a+a2, b+b2, One(GF(p)) + a*b2)))));
  P("grp.nilpotent.eg-series-of-small-p-groups H(", p, "): order ", Size(H), " product and commutator formula ", ok,
    " Z sizes ", UpSizes(H,3), " gamma sizes ", LoSizes(H,3), " Z1=gamma2 ", Zi(H,1)=Gi(H,2));
od;
# eg-where-the-series-stall
A4 := AlternatingGroup(4);; V4 := Group((1,2)(3,4),(1,3)(2,4));;
P("grp.nilpotent.eg-where-the-series-stall A4: Z sizes ", UpSizes(A4,3), " gamma ", LoSizes(A4,4),
  " gamma2=V4 ", Gi(A4,2)=V4, " [(12)(34),(123)]=", LComm((1,2)(3,4),(1,2,3)));
P("grp.nilpotent.eg-where-the-series-stall S4: Z sizes ", UpSizes(S4,3), " gamma ", LoSizes(S4,4), " gamma2=A4 ", Gi(S4,2)=A4);
D6 := Dn(6);; r6 := D6.r;; s6 := D6.s;;
P("grp.nilpotent.eg-where-the-series-stall D6: Z sizes ", UpSizes(D6.G,3), " Z1=<r^3> ", Zi(D6.G,1)=Group(r6^3),
  " gamma ", LoSizes(D6.G,4), " gamma2=<r^2> ", Gi(D6.G,2)=Group(r6^2), " [r,s]=r^-2 ", LComm(r6,s6)=r6^-2,
  " [r^2,s]=r^2 ", LComm(r6^2,s6)=r6^2, " D6/<r^3> ", SD(D6.G/Group(r6^3)));
# eg-abelian-factors-not-central
A3 := AlternatingGroup(3);;
P("grp.nilpotent.eg-abelian-factors-not-central [A3,S3]=A3 ", CommutatorSubgroup(A3,S3)=A3, " [V4,A4]=V4 ", CommutatorSubgroup(V4,A4)=V4,
  " chains central? ", IsCentralChain(S3,[TrivialSubgroup(S3),A3,S3]), IsCentralChain(A4,[TrivialSubgroup(A4),V4,A4]));
P("grp.nilpotent.eg-image-of-the-upper-series D4/<r^2>: ", SD(G/Group(r^2)), " abelian ", IsAbelian(G/Group(r^2)));
# eg-series-that-never-stop: finite shadow D_{2^k}
P("grp.nilpotent.eg-series-that-never-stop D_{2^k} k=1..5: Z_i sizes ", List([1..5], k -> UpSizes(Dn(2^k).G, k+1)));
# false-upper-equals-lower
C2D4 := DirectProduct(CyclicGroup(IsPermGroup,2), G);;
P("grp.nilpotent.false-upper-equals-lower C2xD4: Z sizes ", UpSizes(C2D4,3), " gamma ", LoSizes(C2D4,3));
SameSeries := function(G) local c, Zl, L; c := NilpotencyClassOfGroup(G);
  Zl := Zs(G, c); L := Gams(G, c+1); return ForAll([0..c], i -> Zl[i+1] = L[c+1-i]); end;
w := [];
for n in [1..16] do for H in AllSmallGroups(n) do
  if IsNilpotentGroup(H) and not SameSeries(H) then Add(w, IdGroup(H)); fi; od; od;
P("grp.nilpotent.false-upper-equals-lower nilpotent groups of order <=16 with Z_i <> gamma_{c+1-i}: ", w,
  " C2xD4 = ", IdGroup(C2D4));
# false-upper-series-reaches-1-or-g
P("grp.nilpotent.false-upper-series-reaches-1-or-g D6: Z sizes ", UpSizes(D6.G,3), " D6 ~ C2xS3: ",
  IdGroup(D6.G) = IdGroup(DirectProduct(CyclicGroup(2), SymmetricGroup(3))), " C3:C4 (12,1) Z sizes ", UpSizes(SmallGroup(12,1),3));
UpEnd := function(G) local Zl, i; Zl := Zs(G, 1+Length(Factors(Size(G)))); return Size(Zl[Length(Zl)]); end;
w := [];
for n in [1..12] do for H in AllSmallGroups(n) do
  if not UpEnd(H) in [1, n] then Add(w, IdGroup(H)); fi; od; od;
P("grp.nilpotent.false-upper-series-reaches-1-or-g groups of order <=12 whose upper series ends strictly between: ", w);
LowEnd := function(G) local L; L := Gams(G, 2+Length(Factors(Size(G)))); return Size(L[Length(L)]); end;
w := [];
for n in [1..6] do for H in AllSmallGroups(n) do
  if not LowEnd(H) in [1, n] then Add(w, IdGroup(H)); fi; od; od;
P("grp.nilpotent.false-lower-series-reaches-g-or-1 groups of order <=6 whose lower series ends strictly between: ", w, " S3 gamma ", LoSizes(S3,3));
# false-perfect-has-trivial-centre
SL25 := SL(2,5);; F5 := GF(5);; o := One(F5);;
t := b -> [[1,b],[0,1]]*o;; u := b -> [[1,0],[b,1]]*o;; d := [[2,0],[0,3]]*o;;
P("grp.nilpotent.false-perfect-has-trivial-centre SL(2,5): order ", Size(SL25), " perfect ", IsPerfectGroup(SL25),
  " |Z| ", Size(Centre(SL25)), " |GL(2,5)| ", Size(GL(2,5)),
  " [d,t_b]=t_2b ", ForAll(F5, b -> Comm(d, t(b)) = t(2*b)), " [d^-1,u_b]=u_2b ", ForAll(F5, b -> Comm(d^-1, u(b)) = u(2*b)),
  " centraliser of t1,u1 in GL2 = scalars: ", Size(Centraliser(GL(2,5), Group(t(o), u(o)))));
w := [];
for n in [2..119] do for H in AllSmallGroups(n) do
  if IsPerfectGroup(H) and Size(Centre(H)) > 1 then Add(w, IdGroup(H)); fi; od; od;
P("grp.nilpotent.false-perfect-has-trivial-centre perfect groups of order 2..119 with non-trivial centre: ", w);
TT("01a");
# false-centre-is-fully-invariant: C2 x S3, phi(z^a, sigma) = (e, t^a)
C2S3 := DirectProduct(Group((7,8)), S3);; e1 := Embedding(C2S3,1);; e2 := Embedding(C2S3,2);; p1 := Projection(C2S3,1);;
phi := GroupHomomorphismByImages(C2S3, C2S3, GeneratorsOfGroup(C2S3),
  List(GeneratorsOfGroup(C2S3), x -> Image(e2, (1,2)^(Position([(), (7,8)], Image(p1, x)) - 1))));
P("grp.nilpotent.false-centre-is-fully-invariant phi is hom: ", phi <> fail, " Z(C2xS3)=C2x1 ", Centre(C2S3) = Image(e1),
  " phi(Z) in Z? ", IsSubgroup(Centre(C2S3), Image(phi, Centre(C2S3))), " image ", Size(Image(phi)));
# false-grun-without-perfect
P("grp.nilpotent.false-grun-without-perfect D4 Z sizes ", UpSizes(G,2),
  " kernel of g->[r,g] = <r>: ", Filtered(Elements(G), g -> LComm(r,g) = ()) = Elements(Group(r)));
# Ex 1
a := (1,2,3);; b := (2,3)(4,5,6,7);; G1 := Group(a,b);;
P("x.grp.nilpotent.central-series.01 b^-1 a b = a^-1: ", LP(b^-1,a,b) = a^-1, " b^-1=", b^-1, " |G|=", Size(G1),
  " Z_i ", List(Zs(G1,4), Elements), " gamma ", List(Gams(G1,4), Size), " gamma2=<a> ", Gi(G1,2)=Group(a),
  " [a,b]=a ", LComm(a,b)=a, " b^2=", b^2, " id ", IdGroup(G1));
# Ex 2
Z1 := TrivialSubgroup(G);;
Q8g := QuaternionGroup(8);; # pc group: i,j generators
gq := GeneratorsOfGroup(Q8g);; m1 := Centre(Q8g);;
P("x.grp.nilpotent.central-series.02 (a) ", IsCentralChain(G, [Z1, Group(r), G]),
  " (b) ", IsCentralChain(G, [Z1, Group(r^2), Group(r^2,s), G]),
  " (c) ", IsCentralChain(G, [Z1, Group(s), Group(r^2,s), G]),
  " (d) ", IsCentralChain(Q8g, [TrivialSubgroup(Q8g), Subgroup(Q8g,[gq[1]]), Q8g]),
  " (e) ", IsCentralChain(Q8g, [TrivialSubgroup(Q8g), m1, Subgroup(Q8g,[gq[1]]), Q8g]),
  " (f) ", IsCentralChain(S4, [TrivialSubgroup(S4), V4, A4, S4]));
P("x.grp.nilpotent.central-series.03 (d) S3: |Z|=", Size(Centre(S3)), " |S3'|=", Size(DerivedSubgroup(S3)));
# Ex 4
Ex4 := function(G, needCentral) local N, h; for N in NormalSubgroups(G) do
  if needCentral and not IsSubgroup(Centre(G), N) then continue; fi;
  h := NaturalHomomorphismByNormalSubgroup(G, N);
  if Size(Image(h, Centre(G))) < Size(Centre(Image(h))) then return true; fi; od; return false; end;
w := [];
for n in [1..8] do for H in AllSmallGroups(n) do if Ex4(H, true) then Add(w, IdGroup(H)); fi; od; od;
P("x.grp.nilpotent.central-series.04 (a) S3/A3 works: ", Ex4(S3,false), " (b) groups of order <=8 with N<=Z(G) and strict: ", w, " D4=", IdGroup(G));
# Ex 7
w := [];
for n in [1..8] do for H in AllSmallGroups(n) do if not IsAbelian(Zi(H,2)) then Add(w, IdGroup(H)); fi; od; od;
P("x.grp.nilpotent.central-series.07 groups of order <=8 with Z2 non-abelian: ", w,
  " D8: Z2/Z1 cyclic ", IsCyclic(Zi(D8.G,2)/Zi(D8.G,1)), " Z2(D8) abelian ", IsAbelian(Zi(D8.G,2)));
# Ex 10
w := 0; cnt := 0;
for n in [1..100] do for H in AllSmallGroups(n) do
  if IsNilpotentGroup(H) then c := NilpotencyClassOfGroup(H);
    if c >= 2 then cnt := cnt + 1; if IsCyclic(H/Zi(H,c-1)) then w := w + 1; fi; fi; fi; od; od;
P("x.grp.nilpotent.central-series.10 (a) D8 Z2/Z1 order ", Size(Zi(D8.G,2))/Size(Zi(D8.G,1)),
  " (c) nilpotent groups of class>=2, order<=100: ", cnt, " with G/Z_{c-1} cyclic: ", w, "; C2 class 1 cyclic ok");
TT("01b");
# Ex 12: D_n series for n <= 40
bad := [];
for n in [1..40] do
  R := Dn(n);; a2 := 0; m := n; while m mod 2 = 0 do m := m/2; a2 := a2+1; od;
  L := Gams(R.G, 8);;
  okL := ForAll([1..7], i -> L[i+1] = Group(R.r^(2^i))) and ForAll([1..7], i -> Size(L[i+1]) = n/Gcd(n,2^i));
  Zl := Zs(R.G, 7);;
  if n <= 2 then okU := Zl[2] = R.G;
  elif m >= 3 then okU := ForAll([0..7], i -> Zl[i+1] = Group(R.r^(n/2^Minimum(i,a2))) );
  else okU := ForAll([0..a2-1], i -> Zl[i+1] = Group(R.r^(2^(a2-i)))) and Zl[a2+1] = R.G and (a2 = 0 or Zl[a2] <> R.G);
  fi;
  reach := ForAny(Zl, X -> X = R.G);
  if not (okL and okU and reach = (n = 2^a2)) then Add(bad, n); fi;
od;
P("x.grp.nilpotent.central-series.12 n=1..40: n where the stated series fail: ", bad);
P("x.grp.nilpotent.central-series.12 (spot) D12: Z sizes ", UpSizes(Dn(12).G,4), " gamma sizes ", LoSizes(Dn(12).G,5),
  " D16 Z sizes ", UpSizes(Dn(16).G,5));
# Ex 13
SL23 := SL(2,3);;
P("x.grp.nilpotent.central-series.13 SL(2,3): |G/G'|=", Index(SL23, DerivedSubgroup(SL23)), " |Z|=", Size(Centre(SL23)),
  " Z sizes ", UpSizes(SL23,3));
w := 0; cnt := 0;
for n in [1..100] do for H in AllSmallGroups(n) do
  if Gcd(Index(H, DerivedSubgroup(H)), Size(Centre(H))) = 1 then cnt := cnt+1; if Zi(H,2) <> Zi(H,1) then w := w+1; fi; fi; od; od;
P("x.grp.nilpotent.central-series.13 (d) groups of order <=100 with gcd(|G/G'|,|Z|)=1: ", cnt, " with Z2<>Z1: ", w);
# Ex 14
Ex14 := function(H) local Zl; Zl := Zs(H,3); return Size(Zl[2])>1 and Zl[2]<>Zl[3] and Zl[3]=Zl[4] and Zl[3]<>H; end;
w := [];
for n in [1..24] do for H in AllSmallGroups(n) do if Ex14(H) then Add(w, [IdGroup(H), SD(H)]); fi; od; od;
P("x.grp.nilpotent.central-series.14 groups of order <=24 with 1<Z1<Z2=Z3<>G: ", w);
Dic6 := SmallGroup(24,4);;
P("x.grp.nilpotent.central-series.14 D12 ", Ex14(Dn(12).G), " ", IdGroup(Dn(12).G), " Dic6 (24,4) ", SD(SmallGroup(24,4)),
  " D12: Z1=<r^6> ", Zi(Dn(12).G,1) = Group(Dn(12).r^6), " Z2=<r^3> ", Zi(Dn(12).G,2) = Group(Dn(12).r^3));
# C3 : D4 with r inverting, r^2 and s fixing
F := FreeGroup("c","r","s");; cc := F.1;; rr := F.2;; ss := F.3;;
C3D4 := F / [cc^3, rr^4, ss^2, (ss*rr)^2, rr^-1*cc*rr*cc, ss^-1*cc^-1*ss*cc];;
P("x.grp.nilpotent.central-series.14 C3:D4 order ", Size(C3D4), " id ", IdGroup(C3D4), " Ex14 property ", Ex14(PermImg(C3D4)));
# Ex 17
SetProp := function(H) local Zl, L, k; k := 2 + Length(Factors(Size(H)));
  Zl := Set(Zs(H, k)); L := Set(Gams(H, k)); return Zl = L; end;
D4D4 := DirectProduct(G, G);; D4D8 := DirectProduct(G, D8.G);;
P("x.grp.nilpotent.central-series.17 (a) S3 ", SetProp(S3), " D4 ", SetProp(G), " Q8 ", SetProp(Q8), " D8 ", SetProp(D8.G),
  " C2xD4 ", SetProp(C2D4), " D4xD4 ", SetProp(D4D4), " |Z1(D4xD4)| ", Size(Centre(D4D4)));
P("x.grp.nilpotent.central-series.17 (c) D4xD8: ", SetProp(D4D8), " |Z1| ", Size(Centre(D4D8)), " |gamma3| ", Size(Gi(D4D8,3)));
P("x.grp.nilpotent.central-series.17 order p^3 non-abelian, p=2,3,5,7: ",
  List([2,3,5,7], p -> List(Filtered(AllSmallGroups(p^3), H -> not IsAbelian(H)), SetProp)),
  " D_{2^a} a=1..5: ", List([1..5], a -> SetProp(Dn(2^a).G)));
w := [];
for n in [1..64] do for H in AllSmallGroups(n) do if IsNilpotentGroup(H) and SetProp(H) <> (SameSeries(H)) then Add(w, IdGroup(H)); fi;
  if not IsNilpotentGroup(H) and SetProp(H) then Add(w, IdGroup(H)); fi; od; od;
P("x.grp.nilpotent.central-series.17 (b) claim swept over order <=64, failures: ", w);
TT("01c");
# theorem sweeps
f1 := 0; f2 := 0; f3 := 0; f4 := 0; cnt := 0;
for n in [1..100] do for H in AllSmallGroups(n) do
  cnt := cnt + 1; k := 1 + Length(Factors(n));
  Zl := Zs(H, k); L := Gams(H, k+1);
  if ForAny([0..k], c -> (Zl[c+1] = H) <> (Size(L[c+1]) = 1)) then f1 := f1 + 1; fi;
  if ForAny([1..k], i -> not IsTrivial(CommutatorSubgroup(L[i], Zl[i+1]))) then f2 := f2 + 1; fi;
  if ForAny([1..k], j -> ForAny([1..j], i -> not IsSubgroup(Zl[j-i+1], CommutatorSubgroup(L[i], Zl[j+1])))) then f3 := f3 + 1; fi;
  if IsPerfectGroup(H) and Zl[3] <> Zl[2] then f4 := f4 + 1; fi;
od; od;
P("grp.nilpotent.central-series (2) Z_c=G iff gamma_{c+1}=1, ", cnt, " groups of order <=100: failures ", f1);
P("grp.nilpotent.lower-centralises-upper [gamma_i,Z_i]=1 and [gamma_i,Z_j]<=Z_{j-i}: failures ", f2, " ", f3);
P("grp.nilpotent.grun-lemma perfect => Z2=Z1: failures ", f4, " (SL(2,5): ", Zi(SL25,2)=Zi(SL25,1), ")");
TT("01d");
P("==== 02-nilpotent-groups ====");
P("grp.nilpotent.pair-q8-and-s3 Q8: Z sizes ", UpSizes(Q8,3), " gamma ", LoSizes(Q8,3), " Q8/Z ", SD(Q8/Centre(Q8)),
  " S3: Z ", UpSizes(S3,3), " gamma ", LoSizes(S3,4), " [(12),(123)]=", LComm((1,2),(1,2,3)), " [(123),(12)]=", LComm((1,2,3),(1,2)));
# eg-groups-of-order-8-and-16
P("grp.nilpotent.eg-groups-of-order-8-and-16 D4 class ", Cls(G), " Z(D4) ", Elements(Centre(G)) = Elements(Group(r^2)), " D8 class ", Cls(D8.G));
ok := ForAll([0..7], a -> ForAll(Elements(D8.G), g -> false or
       (g in Group(r8) and LComm(r8^a, g) = ()) or (not g in Group(r8) and LComm(r8^a, g) = r8^(-2*a))));
P("grp.nilpotent.eg-groups-of-order-8-and-16 D8 [r^a,g] = r^-2a or e: ", ok,
  " [y,r]=r^2 for y outside <r>: ", ForAll(Difference(Elements(D8.G), Elements(Group(r8))), y -> LComm(y, r8) = r8^2));
SD16 := SemiD(4);; Q16 := GQ(4);;
for Xr in [[SD16, 3, "SD16"], [Q16, -1, "Q16"]] do
  R := Xr[1];; A := Group(R.a);; u := Xr[2];;
  ok := ForAll([0..7], m -> ForAll(Elements(R.G), g -> (g in A and Comm(R.a^m, g) = One(g)) or (not g in A and Comm(R.a^m, g) = R.a^((u-1)*m))));
  ok2 := ForAll(Difference(Elements(R.G), Elements(A)), y -> Comm(y, R.a) = R.a^(1-u));
  P("grp.nilpotent.eg-groups-of-order-8-and-16 ", Xr[3], ": order ", Size(R.G), " |a|=", Order(R.a), " conj formula ", ok, " [y,a]=a^(1-u) ", ok2,
    " Z sizes ", UpSizes(R.G,3), " gamma ", LoSizes(R.G,4), " Z1=<a^4> ", Centre(R.G) = Group(R.a^4), " gamma2=<a^2> ", Gi(R.G,2) = Group(R.a^2), " class ", Cls(R.G));
od;
P("grp.nilpotent.eg-groups-of-order-8-and-16 involutions D8, SD16, Q16: ", NInv(D8.G), " ", NInv(SD16.G), " ", NInv(Q16.G),
  " ids ", IdGroup(D8.G), IdGroup(SD16.G), IdGroup(Q16.G));
# eg-s3-a4-s4-three-ways
P("grp.nilpotent.eg-s3-a4-s4-three-ways derived series sizes ", List([S3,A4,S4], Y -> List(DerivedSeriesOfGroup(Y), Size)),
  " centres ", List([S3,A4,S4], Y -> Size(Centre(Y))), " gamma ", List([S3,A4,S4], Y -> LoSizes(Y,4)),
  " [(123),(12)(34)]=", LComm((1,2,3),(1,2)(3,4)), " [(12)(34),(123)]=", LComm((1,2)(3,4),(1,2,3)),
  " #Syl: S3 p=2 ", NSyl(S3,2), " A4 p=3 ", NSyl(A4,3), " S4 p=2 ", NSyl(S4,2), " S4 p=3 ", NSyl(S4,3));
Xp := DirectProduct(G, Q8, CyclicGroup(IsPermGroup,5));;
P("grp.nilpotent.eg-product-of-classes D4xQ8xC5: order ", Size(Xp), " class ", Cls(Xp), " gamma sizes ", LoSizes(Xp,3));
it := List([1..6], k -> List([0..k], j -> Iterated(Concatenation([Dn(2^k).r], List([1..j], i -> Dn(2^k).s)), LComm) = Dn(2^k).r^((-2)^j)));
P("grp.nilpotent.eg-direct-sum-of-dihedral-2-groups iterated [r,s,...,s] = r^((-2)^j): ", ForAll(Flat(it), x -> x),
  " classes of D_{2^k}, k=1..6: ", List([1..6], k -> Cls(Dn(2^k).G)), " derived lengths ", List([1..6], k -> DerLen(Dn(2^k).G)));
P("grp.nilpotent.false-extension-closed S3 nilpotent ", IsNilpotentGroup(S3), " A3, S3/A3 abelian ", IsAbelian(A3), IsAbelian(S3/A3));
w := [];
for n in [1..6] do for H in AllSmallGroups(n) do if not IsNilpotentGroup(H) then Add(w, IdGroup(H)); fi; od; od;
P("grp.nilpotent.false-solvable-implies-nilpotent non-nilpotent groups of order <=6: ", w, " S3 solvable ", IsSolvableGroup(S3));
P("grp.nilpotent.false-proper-subgroups-nilpotent S3 subgroup orders ", List(ConjugacyClassesSubgroups(S3), c -> Size(Representative(c))),
  " normal subgroup orders ", List(NormalSubgroups(S3), Size));
SL23 := SL(2,3);;
NS := NormalSubgroups(SL23);; Qn := First(NS, N -> Size(N) = 8);;
P("grp.nilpotent.false-normal-meets-centre-converse SL(2,3): order ", Size(SL23), " |Z| ", Size(Centre(SL23)), " -I central ", -One(SL23) in Centre(SL23),
  " normal subgroup orders ", List(NS, Size), " all non-trivial contain -I ", ForAll(NS, N -> Size(N) = 1 or -One(SL23) in N),
  " Q ~ Q8 ", IdGroup(Qn) = IdGroup(Q8), " Q = elements of order 1,2,4 ", Set(Qn) = Filtered(Elements(SL23), g -> Order(g) in [1,2,4]),
  " Z(G/Z) ", Size(Centre(SL23/Centre(SL23))), " gamma ", LoSizes(SL23,4), " gamma2=gamma3=Q ", Gi(SL23,2) = Qn and Gi(SL23,3) = Qn);
MeetsProp := H -> ForAll(NormalSubgroups(H), N -> IsTrivial(N) or not IsTrivial(Intersection(N, Centre(H))));
w := [];
for n in [1..24] do for H in AllSmallGroups(n) do if not IsNilpotentGroup(H) and MeetsProp(H) then Add(w, IdGroup(H)); fi; od; od;
P("grp.nilpotent.false-normal-meets-centre-converse / x.grp.nilpotent.nilpotent-groups.16 non-nilpotent groups of order <=24 with every normal subgroup meeting Z: ", w, " SL(2,3) = ", IdGroup(SL23));
w := [];
for n in [2..100] do for H in AllSmallGroups(n) do if IsNilpotentGroup(H) and NilpotencyClassOfGroup(H) <= 2 and DerLen(H) <> NilpotencyClassOfGroup(H) then Add(w, IdGroup(H)); fi; od; od;
P("grp.nilpotent.false-class-equals-derived-length D8: class ", Cls(D8.G), " derived length ", DerLen(D8.G),
  "; non-trivial groups of order <=100 with class <=2 and derived length <> class: ", w);
P("grp.nilpotent.false-generated-by-nilpotent-subgroups S3 = <(12),(123)> ", Group((1,2),(1,2,3)) = S3);
P("grp.nilpotent.false-every-subgroup-meets-centre D4: <s> meet Z = ", Intersection(Group(s), Centre(G)), " [s,r]=", LComm(s,r) = r^2, " r^2 in <s>? ", r^2 in Group(s));
# Ex 1
C := n -> CyclicGroup(IsPermGroup, n);;
P("x.grp.nilpotent.nilpotent-groups.01 (a) ", Cls(DirectProduct(C(2),C(6))), " (b) ", Cls(DirectProduct(G,C(3))), " (c) ", Cls(DirectProduct(Q8,C(2))),
  " (d) ", Cls(D6.G), " (e) ", Cls(DirectProduct(C(2),D8.G)), " (f) ", Cls(DirectProduct(C(3),S3)),
  " <r^2,s> in D6 ~ ", SD(Group(r6^2, s6)));
# Ex 2
C2D8 := DirectProduct(C(2), D8.G);; C3D8 := DirectProduct(C(3), D8.G);;
P("x.grp.nilpotent.nilpotent-groups.02 (a) C2xD8 class ", Cls(C2D8), " sub ", Cls(Image(Embedding(C2D8,2))), " quotient ", Cls(C2D8/Image(Embedding(C2D8,1))),
  "; C3xD8 ", Cls(C3D8), " ", Cls(C3D8/Image(Embedding(C3D8,1))));
P("x.grp.nilpotent.nilpotent-groups.02 (b) D8 max class of proper subgroups ", Maximum(List(Filtered(ConjugacyClassesSubgroups(D8.G), c -> Size(Representative(c)) < 16), c -> Cls(Representative(c)))),
  " of proper quotients by non-trivial N ", Maximum(List(Filtered(NormalSubgroups(D8.G), N -> Size(N) > 1), N -> Cls(D8.G/N))));
Nab := Filtered(NormalSubgroups(D8.G), N -> N <> D8.G and IsAbelian(D8.G/N));;
P("x.grp.nilpotent.nilpotent-groups.02 (c) normal N <> D8 with abelian quotient: ", Length(Nab), " equal to <r^2>,<r>,<r^2,s>,<r^2,rs>: ",
  Set(Nab) = Set([Group(r8^2), Group(r8), Group(r8^2,s8), Group(r8^2, LP(r8,s8))]));
# Ex 4
P("x.grp.nilpotent.nilpotent-groups.04 (a) C2xD8 vs D8: ", Cls(C2D8), " ", Cls(D8.G), " (b) finite shadow D4^3 class ", Cls(DirectProduct(G,G,G)));
w := [];
for n in [1..100] do for H in AllSmallGroups(n) do if IsNilpotentGroup(H) and NilpotencyClassOfGroup(H) = 2 and not IsAbelian(DerivedSubgroup(H)) then Add(w, IdGroup(H)); fi; od; od;
P("x.grp.nilpotent.nilpotent-groups.04 (d) class-2 groups of order <=100 with non-abelian G': ", w);
P("x.grp.nilpotent.nilpotent-groups.05 (d) S3 sign kernel = A3, Z(S3) trivial: ", Size(Centre(S3)), " kernel of sign = A3: ", Filtered(Elements(S3), x -> SignPerm(x) = 1) = Elements(A3));
TT("02a");
# Ex 6
w := [];
for n in [1..12] do for H in AllSmallGroups(n) do if not IsNilpotentGroup(H) then Add(w, [IdGroup(H), SD(H), Size(Centre(H))]); fi; od; od;
Dic3 := Dic(3);;
P("x.grp.nilpotent.nilpotent-groups.06 non-nilpotent groups of order <=12 with |Z|: ", w, " Dic3 id ", IdGroup(Dic3.G),
  " Dic3 proper subgroups all cyclic ", ForAll(ConjugacyClassesSubgroups(Dic3.G), c -> Size(Representative(c)) = 12 or IsCyclic(Representative(c))),
  " Dic3/Z ", SD(Dic3.G/Centre(Dic3.G)), " Z(Dic3)=<a^3> ", Centre(Dic3.G) = Group(Dic3.a^3));
# Ex 7
w := [];
for H in AllSmallGroups(16) do if IdGroup(H/Centre(H)) = [8,3] then Add(w, [IdGroup(H), SD(H), Cls(H)]); fi; od;
P("x.grp.nilpotent.nilpotent-groups.07 (a) groups of order 16 with G/Z ~ D4: ", w, " D8, SD16, Q16 ids ", IdGroup(D8.G), IdGroup(SD16.G), IdGroup(Q16.G));
w := 0;
for n in [1..100] do for H in AllSmallGroups(n) do if not IsAbelian(H) and IsCyclic(H/Centre(H)) then w := w+1; fi; od; od;
P("x.grp.nilpotent.nilpotent-groups.07 (b) groups of order <=100 with G/Z(G) non-trivial cyclic: ", w);
w := [];
for n in [16,24,32,40,48,56,64,72,80,88,96] do for H in AllSmallGroups(n) do
  if Size(Centre(H)) = n/8 and IdGroup(H/Centre(H)) = [8,4] then Add(w, IdGroup(H)); fi; od; od;
P("x.grp.nilpotent.nilpotent-groups.07 (c) groups of order 8k<=96 with G/Z ~ Q8: ", w);
w := [];
for n in [32,48,64,80,96] do for H in AllSmallGroups(n) do
  if Size(Centre(H)) = n/16 and IdGroup(H/Centre(H)) = IdGroup(Q16.G) then Add(w, IdGroup(H)); fi; od; od;
P("x.grp.nilpotent.nilpotent-groups.07 (c) remark: groups of order 16k<=96 with G/Z ~ Q16: ", w, " V4 capable (D4/Z) ", IdGroup(G/Centre(G)));
TT("02b");
# Ex 8, 15
w := []; w2 := [];
for n in [1..200] do for H in AllSmallGroups(n) do
  if IsNilpotentGroup(H) then
    if IsCyclic(H/DerivedSubgroup(H)) and not IsCyclic(H) then Add(w, IdGroup(H)); fi;
    if ForAll(Collected(Factors(n)), x -> x[2] = 1) and not IsCyclic(H) then Add(w2, IdGroup(H)); fi;
  fi; od; od;
P("x.grp.nilpotent.nilpotent-groups.08 nilpotent groups of order <=200 with cyclic G/G' and G not cyclic: ", w, " S3/S3' ", SD(S3/DerivedSubgroup(S3)));
P("x.grp.nilpotent.nilpotent-groups.15 nilpotent groups of square-free order <=200 that are not cyclic: ", w2);
TT("02c");
# Ex 13
cl := function(X) if IsNilpotentGroup(X) then return NilpotencyClassOfGroup(X); fi; return "no"; end;
P("x.grp.nilpotent.nilpotent-groups.13 classes of D_n, n=1..8,12,16: ", List([1,2,3,4,5,6,7,8,12,16], n -> cl(Dn(n).G)));
P("x.grp.nilpotent.nilpotent-groups.13 classes of Dic_n, n=1..8,12,16: ", List([1,2,3,4,5,6,7,8,12,16], n -> cl(Dic(n).G)),
  " Dic orders ", List([1,2,4], n -> Size(Dic(n).G)), " Dic1,2,4 ids ", List([1,2,4], n -> SD(Dic(n).G)));
P("x.grp.nilpotent.nilpotent-groups.13 classes of SD16, SD32, SD64: ", List([4,5,6], m -> cl(SemiD(m).G)), " orders ", List([4,5,6], m -> Size(SemiD(m).G)));
M16 := FP2(function(a,x) return [a^8, x^2, x^-1*a*x*a^-5]; end);;
C12C2 := FP2(function(a,x) return [a^12, x^2, x^-1*a*x*a^-7]; end);;
P("x.grp.nilpotent.nilpotent-groups.13 modular group of order 16 (u=5): order ", Size(M16.G), " class ", cl(M16.G), " ; C12:C2 u=7: order ", Size(C12C2.G), " class ", cl(C12C2.G));
# rule gamma_i = <a^((u-1)^(i-1))> on the families
ok := true;
for R in Concatenation(List([3..16], n -> rec(R := Dic(n), u := -1)), List([4..7], m -> rec(R := SemiD(m), u := 2^(m-2)-1)), [rec(R := M16, u := 5), rec(R := C12C2, u := 7)]) do
  for i in [2..6] do if Gi(R.R.G, i) <> Group(R.R.a^((R.u-1)^(i-1))) then ok := false; fi; od; od;
P("x.grp.nilpotent.nilpotent-groups.13 (d) rule gamma_i = <a^((u-1)^(i-1))>, i=2..6, Dic_3..16, SD16..128, M16, C12:C2: ", ok);
TT("02d");
# theorem sweeps (orders <= 100)
f := [0,0,0,0,0]; cnt := 0;
for n in [1..63] do for H in AllSmallGroups(n) do
  cnt := cnt + 1;
  if IsNilpotentGroup(H) then c := NilpotencyClassOfGroup(H);
    if c >= 1 and NilpotencyClassOfGroup(H/Centre(H)) <> c - 1 then f[1] := f[1] + 1; fi;
    if ForAny(NormalSubgroups(H), N -> not IsTrivial(N) and IsTrivial(Intersection(N, Centre(H)))) then f[2] := f[2] + 1; fi;
    if ForAny(NormalSubgroups(H), N -> NilpotencyClassOfGroup(H/N) > c) then f[3] := f[3] + 1; fi;
  fi;
  DS := DerivedSeriesOfGroup(H); L := Gams(H, Length(DS));
  if ForAny([1..Length(DS)], i -> not IsSubgroup(L[i], DS[i])) then f[4] := f[4] + 1; fi;
  if IsNilpotentGroup(H) <> IsNilpotentGroup(H/Centre(H)) then f[5] := f[5] + 1; fi;
od; od;
P("grp.nilpotent.central-quotient-criterion class(G/Z)=c-1, ", cnt, " groups of order <=63: failures ", f[1], "; G nilpotent iff G/Z: failures ", f[5]);
P("grp.nilpotent.normal-meets-centre failures ", f[2], "; grp.nilpotent.closure-properties (quotients) failures ", f[3]);
P("grp.nilpotent.nilpotent-implies-solvable G^(i) <= gamma_{i+1}: failures ", f[4]);
TT("02e");
# ---- reset of the shared small groups before the next lesson ----
S4 := SymmetricGroup(4);; S3 := SymmetricGroup(3);; A4 := AlternatingGroup(4);; A3 := AlternatingGroup(3);; V4 := Group((1,2)(3,4),(1,3)(2,4));;
D4 := Dn(4);; r := D4.r;; s := D4.s;; G := D4.G;; Q8 := QuaternionGroup(IsPermGroup, 8);;
D8 := Dn(8);; r8 := D8.r;; s8 := D8.s;; D6 := Dn(6);; r6 := D6.r;; s6 := D6.s;;
C2D4 := DirectProduct(CyclicGroup(IsPermGroup,2), G);; C := n -> CyclicGroup(IsPermGroup, n);;
SD16 := SemiD(4);; Q16 := GQ(4);; SL23 := SL(2,3);;
ELS4 := Elements(S4);;
P("==== 03-p-groups-nilpotent ====");
P("grp.nilpotent.pair-d8-and-c2-x-d4 D8: Z ", UpSizes(D8.G,4), " gamma ", LoSizes(D8.G,4), " [r,s]=r^-2 ", LComm(r8,s8) = r8^-2,
  "; C2xD4: Z ", UpSizes(C2D4,3), " gamma ", LoSizes(C2D4,3), " Z = C2 x <r^2> ", Centre(C2D4) = ClosureGroup(Image(Embedding(C2D4,1)), Image(Embedding(C2D4,2), r^2)));
for Xr in [[SD16, 3, "SD16"], [Q16, -1, "Q16"]] do
  R := Xr[1];;
  P("grp.nilpotent.eg-two-groups-of-maximal-class ", Xr[3], ": [a,x]=a^(u-1) ", Comm(R.a, R.x) = R.a^(Xr[2]-1), " x^2 ", Order(R.x^2),
    " gamma = <a^2>,<a^4>,1: ", [Gi(R.G,2) = Group(R.a^2), Gi(R.G,3) = Group(R.a^4), Size(Gi(R.G,4))], " Z1,Z2 ", [Zi(R.G,1) = Group(R.a^4), Zi(R.G,2) = Group(R.a^2)],
    " [G:G'] ", Index(R.G, DerivedSubgroup(R.G)));
od;
NSD8 := NormalSubgroups(D8.G);;
P("grp.nilpotent.eg-two-groups-of-maximal-class D8 normal subgroups: ", Length(NSD8), " orders ", SortedList(List(NSD8, Size)),
  " index-2: ", Set(Filtered(NSD8, N -> Size(N) = 8)) = Set([Group(r8), Group(r8^2, s8), Group(r8^2, LP(r8, s8))]),
  " index>=4 are gamma_2..4: ", Set(Filtered(NSD8, N -> Size(N) <= 4)) = Set([Gi(D8.G,2), Gi(D8.G,3), Gi(D8.G,4)]));
P("grp.nilpotent.eg-two-groups-of-maximal-class order 32: D16 ", Cls(Dn(16).G), " SD32 ", Cls(SemiD(5).G), " Q32 ", Cls(GQ(5).G));
for p in [2,3,5,7] do
  L := AllSmallGroups(p^3);;
  P("grp.nilpotent.eg-order-p-cubed p=", p, ": classes ", List(L, Cls), " non-abelian: |Z| ", List(Filtered(L, H -> not IsAbelian(H)), H -> Size(Centre(H))),
    " G'=Z ", List(Filtered(L, H -> not IsAbelian(H)), H -> DerivedSubgroup(H) = Centre(H)));
od;
for p in [3,5,7] do
  Hp := UT(3, p);;
  Aff := Group(List([[1,1],[1+p,0]], ub -> PermList(List([0..p^2-1], x -> (ub[1]*x + ub[2]) mod p^2 + 1))));;
  P("grp.nilpotent.eg-order-p-cubed p=", p, ": exponent of U3(Fp) ", Exponent(Hp), " affine x->(1+kp)x+b: order ", Size(Aff), " ", SD(Aff),
    " exponent ", Exponent(Aff), " non-abelian ", not IsAbelian(Aff), " ids U3,Aff ", IdGroup(Hp), IdGroup(Aff));
od;
L16 := AllSmallGroups(16);;
P("grp.nilpotent.eg-order-sixteen-by-class classes: ", List(L16, Cls), " counts 1,2,3: ", List([1,2,3], c -> Number(L16, H -> Cls(H) = c)));
P("grp.nilpotent.eg-order-sixteen-by-class class 3 <=> |Z|=2 <=> |G'|=4: ", ForAll(L16, H -> (Cls(H) = 3) = (Size(Centre(H)) = 2) and (Cls(H) = 3) = (Size(DerivedSubgroup(H)) = 4)),
  " class 2 => |Z|=4, |G'|=2: ", ForAll(Filtered(L16, H -> Cls(H) = 2), H -> Size(Centre(H)) = 4 and Size(DerivedSubgroup(H)) = 2),
  " class-3 ids ", List(Filtered(L16, H -> Cls(H) = 3), IdGroup));
# the named class-2 groups of order 16
AffZ8 := us -> Group(Concatenation([PermList(List([0..7], x -> (x+1) mod 8 + 1))], List(us, u -> PermList(List([0..7], x -> (u*x) mod 8 + 1)))));;
M16a := AffZ8([5]);; SD16a := AffZ8([3]);;
C4C4 := FP2(function(a,b) return [a^4, b^4, b^-1*a*b*a]; end);;
# (v,j) with v in F2^2, j in Z/4; (v,j)(w,l) = (v + sigma^j w, j+l): as permutations of the 16 elements
els := Cartesian([0,1],[0,1],[0..3]);;
sig := {j, w} -> List([1..2], i -> w[((i - 1 + j) mod 2) + 1]);;   # sigma^j swaps coords when j odd
mul := function(g, h) local v; v := sig(g[3], [h[1],h[2]]); return [(g[1]+v[1]) mod 2, (g[2]+v[2]) mod 2, (g[3]+h[3]) mod 4]; end;;
LeftReg := g -> PermList(List(els, h -> Position(els, mul(g, h))));;
SG := Group(List(els, LeftReg));;
iI := [[E(4),0],[0,E(4)]];; Xm := [[0,1],[1,0]];; Zm := [[1,0],[0,-1]];;
C4D4m := Group(Xm, Zm, iI);;
P("grp.nilpotent.eg-order-sixteen-by-class named class-2 groups (order, class, |Z|, |G'|, id): ",
  List([C2D4, DirectProduct(C(2), Q8), M16a, C4C4.G, SG, C4D4m], H -> [Size(H), Cls(H), Size(Centre(H)), Size(DerivedSubgroup(H)), IdGroup(H)]));
for q in [2,3] do
  U3 := UT(3,q);; U4 := UT(4,q);;
  P("grp.nilpotent.eg-unitriangular-small p=", q, ": U3 order ", Size(U3), " gamma2=U(2)=Z ", Gi(U3,2) = UFilt(U3,3,2) and Centre(U3) = UFilt(U3,3,2), " class ", Cls(U3),
    "; U4 order ", Size(U4), " gamma sizes ", LoSizes(U4,4), " gamma_k = U(k): ", List([2,3], k -> Gi(U4,k) = UFilt(U4,4,k)),
    " Z_k = U(4-k): ", List([1,2], k -> Zi(U4,k) = UFilt(U4,4,4-k)), " Z sizes ", UpSizes(U4,3), " class ", Cls(U4));
od;
TT("03a");
P("grp.nilpotent.false-non-abelian-p-group-has-maximal-class C2xD4: |Z| ", Size(Centre(C2D4)), " class ", Cls(C2D4));
P("grp.nilpotent.false-upper-terms-have-order-p-to-the-i Q8 Z sizes ", UpSizes(Q8,2), " C3xC3 |Z1| ", Size(Centre(AbelianGroup([3,3]))));
A5 := AlternatingGroup(5);;
P("grp.nilpotent.false-prime-power-element-orders S3 orders ", Set(List(Elements(S3), Order)), " nilpotent ", IsNilpotentGroup(S3),
  "; A5 orders ", Set(List(Elements(A5), Order)), " nilpotent ", IsNilpotentGroup(A5));
P("grp.nilpotent.false-all-dihedral-nilpotent D3 |Z| ", Size(Centre(Dn(3).G)), " D6 Z ", UpSizes(D6.G,3), " gamma ", LoSizes(D6.G,3), " gamma2=<r^2> ", Gi(D6.G,2) = Group(r6^2));
# Ex 1
P("x.grp.nilpotent.p-groups-nilpotent.01 (a) order 8 [SD, |Z|, Z sizes, class]: ", List(AllSmallGroups(8), H -> [SD(H), Size(Centre(H)), UpSizes(H, Cls(H)), Cls(H)]));
P("x.grp.nilpotent.p-groups-nilpotent.01 (b) p=3,5,7 class counts [class1, class2]: ", List([3,5,7], p -> [Number(AllSmallGroups(p^3), H -> Cls(H) = 1), Number(AllSmallGroups(p^3), H -> Cls(H) = 2)]));
# Ex 2
Q16b := GQ(4);;
r16 := PermList(List([0..7], x -> (x+1) mod 8 + 1));; s16 := PermList(List([0..7], x -> (5*x) mod 8 + 1));;
P("x.grp.nilpotent.p-groups-nilpotent.02 (|Z|, |G'|, class): M16 ", [Size(Centre(M16a)), Size(DerivedSubgroup(M16a)), Cls(M16a)],
  " C4:C4 ", [Size(Centre(C4C4.G)), Size(DerivedSubgroup(C4C4.G)), Cls(C4C4.G)],
  " Q8xC2 ", [Size(Centre(DirectProduct(Q8,C(2)))), Size(DerivedSubgroup(DirectProduct(Q8,C(2)))), Cls(DirectProduct(Q8,C(2)))],
  " SD16 ", [Size(Centre(SD16a)), Size(DerivedSubgroup(SD16a)), Cls(SD16a)], " Q16 ", [Size(Centre(Q16b.G)), Size(DerivedSubgroup(Q16b.G)), Cls(Q16b.G)],
  " matrices ", [Size(Centre(C4D4m)), Size(DerivedSubgroup(C4D4m)), Cls(C4D4m)], " |matrix group| ", Size(C4D4m),
  "; M16: s^-1 r s = r^5 (maps composed right to left): ", LP(s16^-1, r16, s16) = r16^5, " Z(M16)=<r^2> ", Centre(M16a) = Group(r16^2),
  " SD16a is SD16: ", IdGroup(SD16a) = IdGroup(SD16.G), " C4:C4 Z = <a^2,b^2> ", Centre(C4C4.G) = Group(C4C4.a^2, C4C4.x^2),
  " [X,Z] = -I ", Comm(Xm,Zm) = -Xm^0);
# Ex 3
L32 := AllSmallGroups(32);;
P("x.grp.nilpotent.p-groups-nilpotent.03 (a) max class order 32: ", Maximum(List(L32, Cls)), " (b) classes of groups of order 32 with |Z|=2: ", Collected(List(Filtered(L32, H -> Size(Centre(H)) = 2), Cls)));
KX := KroneckerProduct;; I2 := IdentityMat(2);;
Em := Group(KX(Xm,I2), KX(Zm,I2), KX(I2,Xm), KX(I2,Zm));;
P("x.grp.nilpotent.p-groups-nilpotent.03 (b) E = <X(x)I, Z(x)I, I(x)X, I(x)Z>: order ", Size(Em), " |Z| ", Size(Centre(Em)), " class ", Cls(Em),
  " E' = {+-I} ", Size(DerivedSubgroup(Em)), " id ", IdGroup(Em), " ~ D4oD4 (32,49): ", IdGroup(Em) = [32,49]);
# Ex 5
els64 := Cartesian(Tuples([0,1],3), Tuples([0,1],3));;
beta := {x, y} -> [x[1]*y[2], x[1]*y[3], x[2]*y[3]];;
mul64 := {g, h} -> [List([1..3], i -> (g[1][i]+h[1][i]) mod 2), List([1..3], i -> (g[2][i]+h[2][i]+beta(g[1],h[1])[i]) mod 2)];;
G64 := Group(List(els64, g -> PermList(List(els64, h -> Position(els64, mul64(g, h))))));;
P("x.grp.nilpotent.p-groups-nilpotent.05 order-64 group: order ", Size(G64), " |Z| ", Size(Centre(G64)), " class ", Cls(G64), " ; D8 index of Z ", Index(D8.G, Centre(D8.G)), " class ", Cls(D8.G));
w := [];
for n in [8,16,27,32,64,81,125,243] do for H in AllSmallGroups(n) do
  k := Index(H, Centre(H)); p := Factors(n)[1];
  if (k = p^2 and Cls(H) <> 2) or (k = p^3 and not Cls(H) in [2,3]) then Add(w, IdGroup(H)); fi; od; od;
P("x.grp.nilpotent.p-groups-nilpotent.05 sweep over p-groups of order 8..243 (not 128): failures ", w);
TT("03b");
# Ex 6
P("x.grp.nilpotent.p-groups-nilpotent.06 C2xS3: |Z| ", Size(Centre(DirectProduct(C(2),S3))), " nilpotent ", IsNilpotentGroup(DirectProduct(C(2),S3)));
# Ex 9
U32 := UT(3,2);; o2 := Z(2)^0;;
xm := [[1,1,0],[0,1,1],[0,0,1]]*o2;; ym := [[1,1,0],[0,1,0],[0,0,1]]*o2;;
pairs := Filtered(Cartesian(Elements(U32), Elements(U32)), pr -> Order(pr[1]) = 4 and Order(pr[2]) = 2 and pr[2]*pr[1]*pr[2] = pr[1]^-1 and Group(pr[1],pr[2]) = U32);;
P("x.grp.nilpotent.p-groups-nilpotent.09 U3(F2): ", SD(U32), " pairs ", Length(pairs), " given x,y ok ", [xm, ym] in pairs, " x^2 = 1+e13 ", xm^2 = [[1,0,1],[0,1,0],[0,0,1]]*o2,
  " elements of order 8: ", Number(Elements(U32), g -> Order(g) = 8), " involutions ", NInv(U32), " Q8 subgroup ", ForAny(ConjugacyClassesSubgroups(U32), c -> IdGroup(Representative(c)) = [8,4]));
# Ex 10
P("x.grp.nilpotent.p-groups-nilpotent.10 (a) #classes of non-abelian p^3, p=2,3,5,7: ", List([2,3,5,7], p -> List(Filtered(AllSmallGroups(p^3), H -> not IsAbelian(H)), NCls)), " formula ", List([2,3,5,7], p -> p^2+p-1));
P("x.grp.nilpotent.p-groups-nilpotent.10 (b) #classes of maximal-class p^4, p=2,3,5: ", List([2,3,5], p -> List(Filtered(AllSmallGroups(p^4), H -> Cls(H) = 3), NCls)), " formula ", List([2,3,5], p -> 2*p^2-1));
# Ex 13
for p in [2,3,5] do
  Pp := SylowSubgroup(SymmetricGroup(p^2), p);;
  P("x.grp.nilpotent.p-groups-nilpotent.13 (b) Sylow p of S_{p^2}, p=", p, ": order ", Size(Pp), " = p^(p+1) ", Size(Pp) = p^(p+1), " class ", Cls(Pp));
od;
MaxClsAbMax := function(n) local m, H; m := 0;
  for H in AllSmallGroups(n) do
    if ForAny(MaximalSubgroupClassReps(H), M -> IsAbelian(M)) then m := Maximum(m, Cls(H)); fi; od; return m; end;
P("x.grp.nilpotent.p-groups-nilpotent.13 (c) largest class with an abelian subgroup of index p: p=2, n=2..6: ", List([2..6], n -> MaxClsAbMax(2^n)),
  " p=3, n=2..5: ", List([2..5], n -> MaxClsAbMax(3^n)), " p=5, n=2..4: ", List([2..4], n -> MaxClsAbMax(5^n)));
# the construction G_k = O/pi^k O : <x>, O = Z[omega]
OMul := function(a, b) return [a[1]*b[1] - a[2]*b[2], a[1]*b[2] + a[2]*b[1] - a[2]*b[2]]; end;;
Gk := function(k) local pk, F, A, B, X, rels, M;
  pk := [1,0]; for M in [1..k] do pk := OMul(pk, [-1,1]); od;  # pi^k
  F := FreeGroup("a","b","x"); A := F.1; B := F.2; X := F.3;
  rels := [Comm(A,B), X^3, X^-1*A*X*B^-1, X^-1*B*X*(A*B), A^pk[1]*B^pk[2]];
  M := OMul(pk, [0,1]); Add(rels, A^M[1]*B^M[2]);
  return F / rels; end;;
P("x.grp.nilpotent.p-groups-nilpotent.13 (c) G_k (p=3), k=1..5: orders ", List([1..5], k -> Size(Gk(k))), " classes ", List([1..5], k -> Cls(Image(IsomorphismPcGroup(Gk(k))))));
for p in [3,5] do
  Pp := SylowSubgroup(SymmetricGroup(p^2), p);; gam := Gams(Pp, p+2);;
  P("x.grp.nilpotent.p-groups-nilpotent.13 (c) P/gamma_n(P), p=", p, ", n=2..p+1: orders ", List([2..p+1], n -> Index(Pp, gam[n])),
    " classes ", List([2..p+1], n -> Cls(Pp/gam[n])), " has abelian max subgroup ", List([2..p+1], n -> ForAny(MaximalSubgroupClassReps(Pp/gam[n]), IsAbelian)));
od;
TT("03c");
# Ex 14
P("x.grp.nilpotent.p-groups-nilpotent.14 groups of order p^4 with |Z|=p, classes, p=2,3,5 (2401 not in library): ", List([2,3,5], p -> Collected(List(Filtered(AllSmallGroups(p^4), H -> Size(Centre(H)) = p), Cls))));
# Ex 15
for nq in [[3,2],[4,2],[4,3],[5,2]] do
  U := UT(nq[1], nq[2]);; n := nq[1];;
  P("x.grp.nilpotent.p-groups-nilpotent.15 U_", n, "(F_", nq[2], "): Z_k = U^(n-k), k=0..n-1: ", List([0..n-1], k -> Zi(U,k) = UFilt(U,n,n-k)),
    " gamma_k = U^(k): ", List([1..n], k -> Gi(U,k) = UFilt(U,n,k)), " class ", Cls(U));
od;
TT("03d");
# theorem sweeps over p-groups
f := [0,0,0,0,0]; cnt := 0; cntm := 0;
for n in [4,8,9,16,25,27,32,49,64,81,121,125,243] do for H in AllSmallGroups(n) do
  cnt := cnt + 1; p := Factors(n)[1]; e := Length(Factors(n)); c := NilpotencyClassOfGroup(H);
  Zl := Zs(H, c);
  if ForAny([0..c-1], i -> Size(Zl[i+1]) < p^i or Zl[i+1] = Zl[i+2]) then f[1] := f[1] + 1; fi;
  if c >= 1 and (Index(H, Zl[c]) < p^2 and e >= 2 or c > e - 1) then f[2] := f[2] + 1; fi;
  if e >= 3 and c = e - 1 then cntm := cntm + 1; L := Gams(H, e+1);
    if not (ForAll([0..e-2], i -> Size(Zl[i+1]) = p^i) and ForAll([2..e], i -> Size(L[i]) = p^(e-i)) and ForAll([2..e], i -> L[i] = Zl[e-i+1])
       and ForAll(NormalSubgroups(H), N -> Index(H, N) < p^2 or N in L{[2..e]})) then f[3] := f[3] + 1; fi; fi;
od; od;
P("grp.nilpotent.p-groups-nilpotent |Z_i| >= p^i and strict increase, ", cnt, " p-groups of orders 4..243 (not 128): failures ", f[1]);
P("grp.nilpotent.class-bound-for-p-groups [G:Z_{c-1}] >= p^2 and c <= n-1: failures ", f[2]);
P("grp.nilpotent.maximal-class-series statements 1-4 on ", cntm, " groups of maximal class: failures ", f[3]);
f := 0; cnt := 0;
for n in [1..100] do for H in AllSmallGroups(n) do
  cnt := cnt + 1; ChS := ChiefSeries(H);
  allc := ForAll([1..Length(ChS)-1], i -> IsSubgroup(ChS[i+1], CommutatorSubgroup(ChS[i], H)));
  if allc <> IsNilpotentGroup(H) then f := f + 1; fi;
  if IsNilpotentGroup(H) and ForAny([1..Length(ChS)-1], i -> not IsPrimeInt(Index(ChS[i], ChS[i+1]))) then f := f + 1; fi;
od; od;
P("grp.nilpotent.chief-factors-central nilpotent <=> chief series central, factors prime, ", cnt, " groups of order <=100: failures ", f);
TT("03e");
# ---- reset of the shared small groups before the next lesson ----
S4 := SymmetricGroup(4);; S3 := SymmetricGroup(3);; A4 := AlternatingGroup(4);; A3 := AlternatingGroup(3);; V4 := Group((1,2)(3,4),(1,3)(2,4));;
D4 := Dn(4);; r := D4.r;; s := D4.s;; G := D4.G;; Q8 := QuaternionGroup(IsPermGroup, 8);;
D8 := Dn(8);; r8 := D8.r;; s8 := D8.s;; D6 := Dn(6);; r6 := D6.r;; s6 := D6.s;;
C2D4 := DirectProduct(CyclicGroup(IsPermGroup,2), G);; C := n -> CyclicGroup(IsPermGroup, n);;
SD16 := SemiD(4);; Q16 := GQ(4);; SL23 := SL(2,3);;
ELS4 := Elements(S4);;
P("==== 04-commutator-calculus ====");
# conventions C1-C6 on S4 with the lesson product and lesson conjugation
ok := ForAll(ELS4, x -> ForAll(ELS4, y -> LComm(x,y)^-1 = LComm(y,x) and LX(x,y) = LP(x, LComm(x,y))
   and LComm(x^-1, y) = LX(LComm(x,y), x^-1)^-1 and LComm(x, y^-1) = LX(LComm(x,y), y^-1)^-1));
ok2 := ForAll(ELS4, x -> ForAll(ELS4, y -> ForAll(ELS4, z -> LComm(LP(x,y), z) = LP(LX(LComm(x,z), y), LComm(y,z))
   and LComm(x, LP(y,z)) = LP(LComm(x,z), LX(LComm(x,y), z)) and LX(LComm(x,y), z) = LComm(LX(x,z), LX(y,z)))));
P("conventions (C1)-(C6) on S4, lesson product: ", ok, " ", ok2);
# pair
P("grp.nilpotent.pair-d8-and-unitriangular-five D8: [r^k,s]=r^-2k ", ForAll([0..7], k -> LComm(r8^k, s8) = r8^(-2*k)),
  " gamma sizes ", LoSizes(D8.G, 5), " [g1,g2]=g3 ", CS(Gi(D8.G,1), Gi(D8.G,2)) = Gi(D8.G,3), " [g1,g3] ", Size(CS(D8.G, Gi(D8.G,3))),
  " [g2,g2] ", Size(CS(Gi(D8.G,2), Gi(D8.G,2))), " [g2,g3] ", Size(CS(Gi(D8.G,2), Gi(D8.G,3))));
U5 := UT(5,2);; gU := Gams(U5, 6);;
eij := function(n, i, j, F) local M; M := NullMat(n, n, F); M[i][j] := One(F); return M; end;;
I5 := IdentityMat(5, GF(2));;
P("grp.nilpotent.pair-d8-and-unitriangular-five U5(F2): order ", Size(U5), " gamma sizes ", List(gU, Size), " gamma_k = depth>=k: ", List([1..5], k -> gU[k] = UFilt(U5,5,k)),
  " [1+e13,1+e35] = 1+e15 ", Comm(I5 + eij(5,1,3,GF(2)), I5 + eij(5,3,5,GF(2))) = I5 + eij(5,1,5,GF(2)),
  " [g2,g2]=g4 ", CS(gU[2], gU[2]) = gU[4], " [g1,g2]=g3 ", CS(gU[1],gU[2]) = gU[3], " [g1,g3]=g4 ", CS(gU[1],gU[3]) = gU[4], " [g2,g3] ", Size(CS(gU[2], gU[3])));
D16 := Dn(16);; gD := Gams(D16.G, 5);;
P("grp.nilpotent.pair-d8-and-unitriangular-five D16: gamma sizes ", List(gD, Size), " gamma2 cyclic ", IsCyclic(gD[2]), " |[g2,g2]| ", Size(CS(gD[2],gD[2])), " |gamma4| ", Size(gD[4]));
# Hall-Witt: sweep in groups (GAP product, any group) and S4 with lesson product
HWg := function(x, y, z) return (C3a(x, y^-1, z))^(y) * (C3a(y, z^-1, x))^(z) * (C3a(z, x^-1, y))^(x); end;
ok := ForAll(ELS4, x -> ForAll(ELS4, y -> ForAll(ELS4, z -> CallFuncList(LP, HW(x,y,z)) = ())));
okg := ForAll([SmallGroup(16,7), SmallGroup(27,3), SmallGroup(24,3)], H -> ForAll(Elements(H), x -> ForAll(Elements(H), y -> ForAll(Elements(H), z -> HWg(x,y,z) = One(H)))));
P("grp.nilpotent.hall-witt all triples of S4 (lesson product) ", ok, "; all triples of D8, H(3), SL(2,3) (GAP product, ^ is y^-1 x y) ", okg);
# eg-hall-witt-in-s4
x := (1,2);; y := (1,3);; z := (1,4);;
P("grp.nilpotent.eg-hall-witt-in-s4 [x,y]=", LComm(x,y), " [x,y^-1,z]=", LC3(x,y^-1,z), " factors ", HW(x,y,z), " product ", LP(HW(x,y,z)[1], HW(x,y,z)[2], HW(x,y,z)[3]),
  " [y,z]=", LComm(y,z), " [y,z,x]=", LC3(y,z,x), " [z,x]=", LComm(z,x), " [z,x,y]=", LC3(z,x,y));
u := LP(x,z,x^-1,y,x);; v := LP(y,x,y^-1,z,y);; w := LP(z,y,z^-1,x,z);;
P("grp.nilpotent.eg-hall-witt-in-s4 u,v,w = ", [u,v,w], " u^-1v, v^-1w, w^-1u = factors: ", [LP(u^-1,v), LP(v^-1,w), LP(w^-1,u)] = HW(x,y,z),
  " unconjugated ", [LC3(x,y^-1,z), LC3(y,z^-1,x), LC3(z,x^-1,y)], " product ", LP(LC3(x,y^-1,z), LC3(y,z^-1,x), LC3(z,x^-1,y)),
  " (13)(24)? ", LP(LC3(x,y^-1,z), LC3(y,z^-1,x), LC3(z,x^-1,y)) = (1,3)(2,4));
# eg-jacobi-in-class-three: sweep groups with gamma4 = 1 (GAP product)
JacOK := H -> ForAll(Elements(H), a -> ForAll(Elements(H), b -> ForAll(Elements(H), c -> C3a(a,b,c)*C3a(b,c,a)*C3a(c,a,b) = One(H))));
cnt := 0; f := 0;
for n in [1..32] do for H in AllSmallGroups(n) do if IsTrivial(Gi(H,4)) then cnt := cnt + 1; if not JacOK(H) then f := f + 1; fi; fi; od; od;
P("grp.nilpotent.eg-jacobi-in-class-three (*) on all ", cnt, " groups of order <=32 with gamma4=1: failures ", f,
  "; D8 instance [r,s,s]=", LC3(r8,s8,s8) = r8^4, " [s,s,r]=", LC3(s8,s8,r8), " [s,r,s]=", LC3(s8,r8,s8) = r8^4);
TT("04a");
# eg-second-term-of-unitriangular-five over F2 and F3
for q in [2,3] do
  U5q := UT(5,q);; F := GF(q);; I5q := IdentityMat(5, F);;
  okc := ForAll(F, t -> Comm(I5q + t*eij(5,1,3,F), I5q + eij(5,3,5,F)) = I5q + t*eij(5,1,5,F));
  P("grp.nilpotent.eg-second-term-of-unitriangular-five q=", q, ": class ", Cls(U5q), " derived series sizes ", List(DerivedSeriesOfGroup(U5q), Size),
    " U''=gamma4 ", DerivedSubgroup(DerivedSubgroup(U5q)) = Gi(U5q,4), " [1+te13,1+e35]=1+te15 ", okc);
od;
P("grp.nilpotent.eg-second-term-of-unitriangular-five D16 derived length ", DerLen(D16.G), " class ", Cls(D16.G));
# eg-factors-of-unitriangular-four over Z (rational matrices)
I4 := IdentityMat(4);; e := function(i,j) local M; M := NullMat(4,4); M[i][j] := 1; return M; end;;
x1 := I4 + e(1,2);; x2 := I4 + e(2,3);; x3 := I4 + e(3,4);; y1 := Comm(x1,x2);; y2 := Comm(x2,x3);; wz := Comm(y1,x3);;
P("grp.nilpotent.eg-factors-of-unitriangular-four [x1,x2]=1+e13 ", y1 = I4 + e(1,3), " [x2,x3]=1+e24 ", y2 = I4 + e(2,4), " [x1,x3]=e ", Comm(x1,x3) = I4,
  " w=1+e14 ", wz = I4 + e(1,4), " [y2,x1]=w^-1 ", Comm(y2,x1) = wz^-1, " others e ", [Comm(y1,x1), Comm(y1,x2), Comm(y2,x2), Comm(y2,x3)] = List([1..4], i -> I4),
  " [x1,x2,x3],[x2,x3,x1],[x3,x1,x2] = w, w^-1, e: ", [C3a(x1,x2,x3) = wz, C3a(x2,x3,x1) = wz^-1, C3a(x3,x1,x2) = I4],
  " [1+a e12, 1+b e23] = 1+ab e13 (a,b in -3..3): ", ForAll([-3..3], a -> ForAll([-3..3], b -> Comm(I4 + a*e(1,2), I4 + b*e(2,3)) = I4 + a*b*e(1,3))));
# false-commutators-form-a-subgroup
H := Group((1,2));; K := Group((1,3));;
P("grp.nilpotent.false-commutators-form-a-subgroup S3: commutator set ", SubCommSet(H,K), " [H,K]=A3 ", CS(H,K) = A3,
  " [(13),(12)]=", LComm((1,3),(1,2)));
H := Group((1,2)(3,4));; K := Group((1,2,3));;
P("grp.nilpotent.false-commutators-form-a-subgroup S4: commutator set ", SubCommSet(H,K), " [H,K]=V4 ", CS(H,K) = V4);
w := [];
for n in [1..5] do for Hh in AllSmallGroups(n) do if not IsAbelian(Hh) then Add(w, n); fi; od; od;
P("grp.nilpotent.false-commutators-form-a-subgroup non-abelian groups of order <6: ", w);
# false-commutator-of-product-without-normality
H := Group((1,4)(2,3));; K := Group((1,4));; L := Group((1,2));; HK := ClosureGroup(H,K);;
prodset := Set(List(Cartesian(Elements(CS(H,L)), Elements(CS(K,L))), p -> p[1]*p[2]));;
P("grp.nilpotent.false-commutator-of-product-without-normality HK ", Elements(HK), " |HK|=|H||K| ", Size(HK) = 4,
  " [H,L]=", Elements(CS(H,L)), " [K,L]=<(124)> ", CS(K,L) = Group((1,2,4)), " |[H,L][K,L]| set ", Length(prodset), " subgroup? ", Size(Group(prodset)) = Length(prodset),
  " (123) in set? ", (1,2,3) in prodset, " [(23),(12)]=", LComm((2,3),(1,2)), " [HK,L]=A4 ", CS(HK,L) = A4, " conj of (12)(34) by (14): ", LX((1,2)(3,4),(1,4)));
SubsS3 := Concatenation(List(ConjugacyClassesSubgroups(S3), c -> List(c)));;
w := 0;
for H in SubsS3 do for K in SubsS3 do for L in SubsS3 do
  if Size(ClosureGroup(H,K)) = Size(H)*Size(K)/Size(Intersection(H,K)) then
    if CS(ClosureGroup(H,K), L) <> ClosureGroup(CS(H,L), CS(K,L)) or Size(ClosureGroup(CS(H,L), CS(K,L))) <> Size(CS(H,L))*Size(CS(K,L))/Size(Intersection(CS(H,L),CS(K,L))) then w := w + 1; fi; fi;
od; od; od;
P("grp.nilpotent.false-commutator-of-product-without-normality triples of subgroups of S3 with HK a subgroup and [HK,L] <> [H,L][K,L] (as sets): ", w,
  "; [<(12)>,<(13)>] = A3 ", CS(Group((1,2)), Group((1,3))) = A3);
# false-commutator-of-subgroups-associative
T1 := Group((1,2));;
P("grp.nilpotent.false-commutator-of-subgroups-associative [[T1,T1],S3] ", Size(CS(CS(T1,T1),S3)), " [T1,[T1,S3]] ", Size(CS(T1, CS(T1,S3))),
  " normal: [[S3,S3],A3] ", Size(CS(CS(S3,S3),A3)), " [S3,[S3,A3]] ", Size(CS(S3,CS(S3,A3))),
  " elements [[x,x],z]=", LComm(LComm((1,2),(1,2)),(1,3)), " [x,[y,z]]=", LComm((1,2), LComm((1,2),(1,3))), " [y,z]=", LComm((1,2),(1,3)));
# false-three-subgroups-without-normality
H := Group((1,2));; K := Group((1,4)(2,3));; L := Group((2,3));; N := K;;
P("grp.nilpotent.false-three-subgroups-without-normality [(12),(14)(23)]=", LComm((1,2),(1,4)(2,3)), " [(12)(34),(23)]=", LComm((1,2)(3,4),(2,3)),
  " [H,K,L]=N ", CS(CS(H,K),L) = N, " [K,L,H] ", Size(CS(CS(K,L),H)), " [(23),(12)]=", LComm((2,3),(1,2)), " [L,H]=<(123)> ", CS(L,H) = Group((1,2,3)),
  " [(123),(14)(23)]=", LComm((1,2,3),(1,4)(2,3)), " [(132),(14)(23)]=", LComm((1,3,2),(1,4)(2,3)), " [L,H,K]=V4 ", CS(CS(L,H),K) = V4,
  " N^(12) = <(13)(24)> ", Group(LX((1,4)(2,3),(1,2))) = Group((1,3)(2,4)));
TSWit := function(Gg) local subs, H, K, L, N, A, B, Cc;
  subs := Concatenation(List(ConjugacyClassesSubgroups(Gg), c -> List(c)));
  for H in subs do for K in subs do for L in subs do
    A := CS(CS(H,K),L); B := CS(CS(K,L),H); Cc := CS(CS(L,H),K);
    for N in subs do if IsSubgroup(N, A) and IsSubgroup(N, B) and not IsSubgroup(N, Cc) then return true; fi; od;
  od; od; od; return false; end;;
P("grp.nilpotent.false-three-subgroups-without-normality witness exists in S3, D4, Q8, D5, D6, A4: ",
  List([S3, G, Q8, Dn(5).G, D6.G, A4], TSWit), " S4: ", TSWit(S4));
TT("04b");
# false-jacobi-without-conjugates
LJ := function(x, y, z) return LP(LC3(x,y,z), LC3(y,z,x), LC3(z,x,y)); end;;
x := (1,2,3,4);; z := (1,4);;
P("grp.nilpotent.false-jacobi-without-conjugates S4: [x,x,z]=", LC3(x,x,z), " [x,z,x]=", LC3(x,z,x), " [z,x,x]=", LC3(z,x,x), " product ", LJ(x,x,z),
  "; transpositions: ", LJ((1,2),(1,3),(1,4)));
x := (1,3);; z := (1,3,2);;
NoInv := function(x, y, z) return LP(LX(LC3(x,y,z), y), LX(LC3(y,z,x), z), LX(LC3(z,x,y), x)); end;;
P("grp.nilpotent.false-jacobi-without-conjugates S3 inverses dropped: [y,z]=", LComm(x,z), " [y,z,x]=", LC3(x,z,x), " [z,x]=", LComm(z,x), " [z,x,y]=", LC3(z,x,x),
  " 3rd factor ", LX(LC3(z,x,x), x), " product ", NoInv(x,x,z));
JacFails := H -> ForAny(Elements(H), a -> ForAny(Elements(H), b -> ForAny(Elements(H), c -> C3a(a,b,c)*C3a(b,c,a)*C3a(c,a,b) <> One(H))));
NoInvFails := H -> ForAny(Elements(H), a -> ForAny(Elements(H), b -> ForAny(Elements(H), c -> C3a(a,b,c)^b*C3a(b,c,a)^c*C3a(c,a,b)^a <> One(H))));
w := []; w2 := [];
for n in [1..24] do for H in AllSmallGroups(n) do if JacFails(H) then Add(w, IdGroup(H)); fi; od; od;
for n in [1..6] do for H in AllSmallGroups(n) do if NoInvFails(H) then Add(w2, IdGroup(H)); fi; od; od;
P("grp.nilpotent.false-jacobi-without-conjugates / x.grp.nilpotent.commutator-calculus.11 groups of order <=24 where [x,y,z][y,z,x][z,x,y] <> e for some triple: ", w,
  "; groups of order <=6 where the variant without inverses fails: ", w2);
P("grp.nilpotent.false-jacobi-without-conjugates gamma4 meet G'' in S4: ", Size(Intersection(Gi(S4,4), DerivedSubgroup(DerivedSubgroup(S4)))));
TT("04c");
P("grp.nilpotent.false-series-commutator-equality S3: gamma4 ", Size(Gi(S3,4)), " [g2,g2] ", Size(CS(A3,A3)), "; D16: [g2,g2] ", Size(CS(gD[2],gD[2])), " gamma4 ", Size(gD[4]), "; D8 gamma4 ", Size(Gi(D8.G,4)));
P("grp.nilpotent.false-derived-length-equals-log-class D16 gamma sizes ", List(gD, Size), " class ", Cls(D16.G), " derived length ", DerLen(D16.G),
  "; D_{2^c} c=2..6 class/derived length ", List([2..6], c -> [Cls(Dn(2^c).G), DerLen(Dn(2^c).G)]));
# Ex 1
x := (1,2);; y := (2,3);; z := (1,2,3,4);;
P("x.grp.nilpotent.commutator-calculus.01 (a) factors ", HW(x,y,z), " product ", LP(HW(x,y,z)[1], HW(x,y,z)[2], HW(x,y,z)[3]),
  " z^-1=", z^-1, " [x,y]=", LComm(x,y), " [y,z^-1]=", LComm(y,z^-1), " [z,x]=", LComm(z,x));
I3 := IdentityMat(3);; e3 := function(i,j) local M; M := NullMat(3,3); M[i][j] := 1; return M; end;;
xm := I3 + e3(1,2);; ym := I3 + e3(2,3);;
zs := [I3, I3 + e3(1,2) - 2*e3(2,3) + 5*e3(1,3), I3 + 3*e3(1,2) + e3(2,3) - e3(1,3), I3 - 4*e3(2,3)];;
P("x.grp.nilpotent.commutator-calculus.01 (b) for sample z: all three factors identity ", ForAll(zs, zz -> HWg(xm,ym,zz) = I3 and
   ForAll([C3a(xm,ym^-1,zz)^ym, C3a(ym,zz^-1,xm)^zz, C3a(zz,xm^-1,ym)^xm], f -> f = I3)));
# Ex 3
Pc := {a, b} -> LP(a, b, a^-1, b^-1);; LG := {g, a} -> LP(g, a, g^-1);;
P3 := {a,b,c} -> Pc(Pc(a,b),c);;
Ex3 := {x,y,z} -> LP(LG(y, P3(y^-1,x,z)), LG(z, P3(z^-1,y,x)), LG(x, P3(x^-1,z,y)));;
P("x.grp.nilpotent.commutator-calculus.03 identity on all triples of S4 (lesson product): ", ForAll(ELS4, a -> ForAll(ELS4, b -> ForAll(ELS4, c -> Ex3(a,b,c) = ()))),
  " and of SL(2,3) (matrix product): ", ForAll(Elements(SL23), a -> ForAll(Elements(SL23), b -> ForAll(Elements(SL23), c ->
     (y -> y)(0) = 0 and
     (function() local pc, lg; pc := {p,q} -> p*q*p^-1*q^-1; lg := {g,h} -> g*h*g^-1;
        return lg(b, pc(pc(b^-1,a),c)) * lg(c, pc(pc(c^-1,b),a)) * lg(a, pc(pc(a^-1,c),b)) = One(SL23); end)()))));
TT("04d");
# Ex 4
P("x.grp.nilpotent.commutator-calculus.04 (a) S3 [g2,g2] ", Size(CS(A3,A3)), " gamma4 ", Size(Gi(S3,4)), " (c) [V4,<(12)>] = <(12)(34)> ", CS(V4, Group((1,2))) = Group((1,2)(3,4)),
  " normal in S4 ", IsNormal(S4, CS(V4, Group((1,2)))), " conj by (123): ", LX((1,2)(3,4), (1,2,3)));
f := [0,0]; cnt := 0;
for n in [1..100] do for H in AllSmallGroups(n) do cnt := cnt + 1;
  if not IsTrivial(CS(Zi(H,2), DerivedSubgroup(H))) then f[1] := f[1] + 1; fi;
  if IsTrivial(Gi(H,4)) and not IsAbelian(DerivedSubgroup(H)) then f[2] := f[2] + 1; fi; od; od;
P("x.grp.nilpotent.commutator-calculus.04 (b) [Z2,G']=1 and (d) gamma4=1 => G' abelian, ", cnt, " groups of order <=100: failures ", f);
# Ex 6
P("x.grp.nilpotent.commutator-calculus.06 u=(1423), v=(1234) commute? ", LP(u,v) = LP(v,u), " u=", u, " v=", v);
# Ex 7
P("x.grp.nilpotent.commutator-calculus.07 S3 commutator set of <(12)>,<(13)>: ", SubCommSet(Group((1,2)), Group((1,3))),
  "; S4 set for <(12)(34)>,<(123)>: ", SubCommSet(Group((1,2)(3,4)), Group((1,2,3))));
# Ex 9 (c)
vv := (1,2)(3,4);; alpha := g -> LP(vv, g, vv^-1);;
P("x.grp.nilpotent.commutator-calculus.09 (c) alpha fixes V4 ", ForAll(Elements(V4), n -> alpha(n) = n), " g^-1 alpha(g) in V4 for all g ", ForAll(ELS4, g -> LP(g^-1, alpha(g)) in V4),
  " alpha((123)) = ", alpha((1,2,3)), " [V4,S4]=V4 ", CS(V4,S4) = V4, " (123)^-1 (142) in V4 ", LP((1,2,3)^-1, (1,4,2)) in V4);
# Ex 9 (a),(b) sweep: for small G and N normal, A = {automorphisms fixing N pointwise with g^-1 a(g) in N}
f := [0,0]; cnt := 0;
for n in [2..16] do for H in AllSmallGroups(n) do
  Hp := PermImg(H); AutH := AutomorphismGroup(Hp);
  for N in NormalSubgroups(Hp) do
    Aset := Filtered(Elements(AutH), a -> ForAll(GeneratorsOfGroup(N), m -> Image(a, m) = m) and ForAll(Elements(Hp), g -> g^-1 * Image(a, g) in N));
    cnt := cnt + 1;
    if not IsAbelian(Group(Concatenation(Aset, [One(AutH)]))) then f[1] := f[1] + 1; fi;
    if ForAny(Aset, a -> ForAny(Elements(DerivedSubgroup(Hp)), g -> not g^-1 * Image(a, g) in CS(N, Hp))) then f[2] := f[2] + 1; fi;
  od; od; od;
P("x.grp.nilpotent.commutator-calculus.09 (a) A abelian, (b) g^-1 a(g) in [N,G] for g in G': ", cnt, " pairs (G,N), |G|<=16: failures ", f);
TT("04e");
# Ex 12
P("x.grp.nilpotent.commutator-calculus.12 (a) |gamma_i/gamma_{i+1}| for D_{2^k}, k=2..5: ", List([2..5], k -> List([1..k+1], i -> Index(Gi(Dn(2^k).G,i), Gi(Dn(2^k).G,i+1)))),
  " [r,s,...,s] (i-1 s) = r^((-2)^(i-1)) generating: ", ForAll([2..5], k -> ForAll([2..k], i ->
     Iterated(Concatenation([Dn(2^k).r], List([1..i-1], j -> Dn(2^k).s)), LComm) = Dn(2^k).r^((-2)^(i-1)) and
     not Dn(2^k).r^((-2)^(i-1)) in Gi(Dn(2^k).G, i+1))));
P("x.grp.nilpotent.commutator-calculus.12 (b) Heisenberg over Z: [x,y]=1+e13 ", Comm(xm,ym) = I3 + e3(1,3),
  " x^a y^b w^(c-ab) = 1+a e12+b e23+c e13 (a,b,c in -2..2): ", ForAll(Tuples([-2..2],3), t -> xm^t[1]*ym^t[2]*(I3+e3(1,3))^(t[3]-t[1]*t[2]) = I3 + t[1]*e3(1,2) + t[2]*e3(2,3) + t[3]*e3(1,3)));
# Ex 13 (b) sweep, (c) S3
w := 0; cnt := 0;
for n in [1..100] do for H in AllSmallGroups(n) do if IsCyclic(H/DerivedSubgroup(H)) then cnt := cnt + 1; if Gi(H,3) <> DerivedSubgroup(H) then w := w+1; fi; fi; od; od;
P("x.grp.nilpotent.commutator-calculus.13 (b) groups of order <=100 with cyclic G/G': ", cnt, " with gamma3 <> G': ", w, "; S3 gamma ", LoSizes(S3,4));
# Ex 14 (a) sweep: nilpotent G, primes of |G| divide |G/G'|
w := 0;
for n in [1..200] do for H in AllSmallGroups(n) do if IsNilpotentGroup(H) and not ForAll(Set(Factors(n)), p -> Index(H, DerivedSubgroup(H)) mod p = 0) then w := w+1; fi; od; od;
P("x.grp.nilpotent.commutator-calculus.14 (a) nilpotent groups of order 2..200 with a prime of |G| not dividing |G/G'|: ", w);
TT("04f");
# Ex 15
I4 := IdentityMat(4);;
xq := I4 + e(1,2) + e(3,4);; yq := I4 + e(2,3);;
P("x.grp.nilpotent.commutator-calculus.15 [x,y] = 1+e13+e14-e24: ", Comm(xq,yq) = I4 + e(1,3) + e(1,4) - e(2,4), " [x,y,x] = 1+2e14: ", C3a(xq,yq,xq) = I4 + 2*e(1,4),
  " [x^n,y] = [x,y]^n [x,y,x]^(n(n-1)/2), n=1..8: ", ForAll([1..8], n -> Comm(xq^n, yq) = Comm(xq,yq)^n * C3a(xq,yq,xq)^(n*(n-1)/2)),
  " [x,y^n] = [x,y]^n [x,y,y]^(n(n-1)/2): ", ForAll([1..8], n -> Comm(xq, yq^n) = Comm(xq,yq)^n * C3a(xq,yq,yq)^(n*(n-1)/2)));
f := [0,0,0];
for n in [1..32] do for H in AllSmallGroups(n) do
  if IsTrivial(Gi(H,3)) and ForAny(Elements(H), a -> ForAny(Elements(H), b -> Comm(a^3,b) <> Comm(a,b)^3)) then f[1] := f[1] + 1; fi;
  if IsTrivial(Gi(H,4)) and ForAny(Elements(H), a -> ForAny(Elements(H), b -> ForAny([1..5], m -> Comm(a^m,b) <> Comm(a,b)^m * C3a(a,b,a)^(m*(m-1)/2) or Comm(a,b^m) <> Comm(a,b)^m * C3a(a,b,b)^(m*(m-1)/2)))) then f[2] := f[2] + 1; fi;
od; od;
P("x.grp.nilpotent.commutator-calculus.15 sweep order <=32: (a) failures ", f[1], " (c) formulas n=1..5 failures ", f[2],
  "; (b) D8: [s^2,r]=", LComm(s8^2, r8), " [s,r]^2=", LComm(s8,r8)^2, " r^4 ", r8^4);
TT("04g");
# Ex 16
SubsS3 := Concatenation(List(ConjugacyClassesSubgroups(S3), c -> List(c)));;
P("x.grp.nilpotent.commutator-calculus.16 (a) #subgroups ", Length(SubsS3), " pairs with [H,K]=1: ", Number(Cartesian(SubsS3,SubsS3), p -> IsTrivial(CS(p[1],p[2]))),
  " with [H,K]=A3: ", Number(Cartesian(SubsS3,SubsS3), p -> CS(p[1],p[2]) = A3));
P("x.grp.nilpotent.commutator-calculus.16 (b) triples with [[H,K],L] <> [H,[K,L]]: ", Number(Cartesian(SubsS3,SubsS3,SubsS3), t -> CS(CS(t[1],t[2]),t[3]) <> CS(t[1],CS(t[2],t[3]))));
NS4 := NormalSubgroups(S4);;
P("x.grp.nilpotent.commutator-calculus.16 (c) S4 normal triples: ", Length(Cartesian(NS4,NS4,NS4)), " inclusion holds for all: ",
  ForAll(Cartesian(NS4,NS4,NS4), t -> IsSubgroup(ClosureGroup(CS(CS(t[2],t[3]),t[1]), CS(CS(t[3],t[1]),t[2])), CS(CS(t[1],t[2]),t[3]))),
  " (S4,S4,A4): ", [Size(CS(CS(S4,S4),A4)), Size(CS(CS(S4,A4),S4)), Size(CS(CS(A4,S4),S4))]);
H := Group((2,3));; K := Group((1,2));; L := Group((1,4)(2,3));;
P("x.grp.nilpotent.commutator-calculus.16 (d) [H,K,L]=V4 ", CS(CS(H,K),L) = V4, " [K,L,H] = <(14)(23)> ", CS(CS(K,L),H) = Group((1,4)(2,3)), " [L,H,K] ", Size(CS(CS(L,H),K)));
# Ex 17
P("x.grp.nilpotent.commutator-calculus.17 (a) U_{c+1}(F2), c=1..6: [class, derived length, floor(log2 c)+1] ", List([1..6], c -> [Cls(UT(c+1,2)), DerLen(UT(c+1,2)), LogInt(c,2)+1]));
P("x.grp.nilpotent.commutator-calculus.17 (b) D_{2^c} and D_{2^c} x C2, c=2..5: [class, derived length] ", List([2..5], c -> [Cls(Dn(2^c).G), DerLen(Dn(2^c).G), Cls(DirectProduct(Dn(2^c).G, C(2))), DerLen(DirectProduct(Dn(2^c).G, C(2)))]));
# theorem sweeps
f := [0,0,0,0]; cnt := 0;
for n in [1..64] do for H in AllSmallGroups(n) do cnt := cnt + 1;
  L := Gams(H, 7); Zl := Zs(H, 6);
  if ForAny([1..3], i -> ForAny([1..3], j -> not IsSubgroup(L[i+j], CS(L[i], L[j])))) then f[1] := f[1] + 1; fi;
  if ForAny([1..5], i -> ForAny([0..5], j -> not IsSubgroup(Zl[Maximum(j-i,0)+1], CS(L[i], Zl[j+1])))) then f[2] := f[2] + 1; fi;
  DS := DerivedSeriesOfGroup(H);
  if ForAny([0..Minimum(2, Length(DS)-1)], k -> not IsSubgroup(L[2^k], DS[k+1])) then f[3] := f[3] + 1; fi;
  if IsNilpotentGroup(H) and n > 1 and DerLen(H) > LogInt(NilpotencyClassOfGroup(H), 2) + 1 then f[4] := f[4] + 1; fi;
od; od;
P("grp.nilpotent.commutators-of-series-terms [g_i,g_j]<=g_{i+j}, i,j<=3, ", cnt, " groups of order <=64: failures ", f[1]);
P("grp.nilpotent.lower-against-upper [g_i,Z_j]<=Z_{j-i}: failures ", f[2], "; grp.nilpotent.derived-length-bound G^(k)<=g_{2^k}, k<=2: failures ", f[3], " derived length bound: failures ", f[4]);
f := 0;
for H in [S3, A4, G, Q8, D6.G] do
  subs := Concatenation(List(ConjugacyClassesSubgroups(H), c -> List(c)));
  for t in Cartesian(subs, subs, subs) do
    A := CS(CS(t[1],t[2]),t[3]); B := CS(CS(t[2],t[3]),t[1]); Cc := CS(CS(t[3],t[1]),t[2]);
    for N in NormalSubgroups(H) do if IsSubgroup(N, A) and IsSubgroup(N, B) and not IsSubgroup(N, Cc) then f := f + 1; fi; od;
  od; od;
P("grp.nilpotent.three-subgroups-lemma all triples of subgroups and normal N in S3, A4, D4, Q8, D6: failures ", f);
TT("04h");
# ---- reset of the shared small groups before the next lesson ----
S4 := SymmetricGroup(4);; S3 := SymmetricGroup(3);; A4 := AlternatingGroup(4);; A3 := AlternatingGroup(3);; V4 := Group((1,2)(3,4),(1,3)(2,4));;
D4 := Dn(4);; r := D4.r;; s := D4.s;; G := D4.G;; Q8 := QuaternionGroup(IsPermGroup, 8);;
D8 := Dn(8);; r8 := D8.r;; s8 := D8.s;; D6 := Dn(6);; r6 := D6.r;; s6 := D6.s;;
C2D4 := DirectProduct(CyclicGroup(IsPermGroup,2), G);; C := n -> CyclicGroup(IsPermGroup, n);;
SD16 := SemiD(4);; Q16 := GQ(4);; SL23 := SL(2,3);;
ELS4 := Elements(S4);;
Print("==== 05-normaliser-condition ====\n"); T0 := Runtime();;
AllSubs := H -> Concatenation(List(ConjugacyClassesSubgroups(H), c -> List(c)));;
Tower := function(G, H) local t, N; t := [Size(H)]; N := H;   # orders of the tower of normalisers; ends with "stuck" if it stalls
  while N <> G do if Normalizer(G, N) = N then Add(t, "stuck"); return t; fi; N := Normalizer(G, N); Add(t, Size(N)); od; return t; end;;
Defect := function(G, H) local K, L, d;   # length of the normal closure series; -1 if not subnormal
  if H = G then return 0; fi; K := G; d := 0;
  while K <> H do L := NormalClosure(K, H); if L = K then return -1; fi; K := L; d := d + 1; od; return d; end;;
MaxAbNormal := G -> Filtered(Filtered(NormalSubgroups(G), IsAbelian), A -> not ForAny(Filtered(NormalSubgroups(G), IsAbelian), B -> Size(B) > Size(A) and IsSubgroup(B, A)));;
D8p := Dn(8);; r8p := D8p.r;; s8q := D8p.s;; D8g := D8p.G;;
D4p := Dn(4);; r4 := D4p.r;; s4p := D4p.s;; D4g := D4p.G;;
# pair
H := Group(s8q);; N1 := Normalizer(D8g, H);; N2 := Normalizer(D8g, N1);;
P("grp.nilpotent.pair-d8-and-s3-normalisers D8: tower ", Tower(D8g, H), " N1 = <s,r^4> ", N1 = Group(s8q, r8p^4), " N2 = <s,r^2> ", N2 = Group(s8q, r8p^2), " Z1 = <r^4> ", Zi(D8g,1) = Group(r8p^4), " Z2 = <r^2> ", Zi(D8g,2) = Group(r8p^2),
  " N_i = H Z_i (i=1,2,3): ", [N1 = ClosureGroup(H, Zi(D8g,1)), N2 = ClosureGroup(H, Zi(D8g,2)), ClosureGroup(H, Zi(D8g,3)) = D8g], " [s,r^2] = r^4 ", LComm(s8q, r8p^2) = r8p^4,
  " s^(r^j) = r^-2j s, s^(r^j s) = r^2j s (j=0..7): ", ForAll([0..7], j -> LX(s8q, r8p^j) = LP(r8p^(-2*j), s8q) and LX(s8q, LP(r8p^j, s8q)) = LP(r8p^(2*j), s8q)), " class ", Cls(D8g),
  "; S3: N(<(12)>) = <(12)> ", Normalizer(S3, Group((1,2))) = Group((1,2)), " |Z(S3)| ", Size(Centre(S3)));
# eg-normaliser-towers-in-d4
SD4 := AllSubs(D4g);;
P("grp.nilpotent.eg-normaliser-towers-in-d4 #subgroups ", Length(SD4), " #normal ", Number(SD4, K -> IsNormal(D4g, K)), " non-normal: [tower, defect, N(H) = H Z] ",
  List(Filtered(SD4, K -> not IsNormal(D4g, K)), K -> [Tower(D4g, K), Defect(D4g, K), Normalizer(D4g, K) = ClosureGroup(K, Centre(D4g))]), " s^r = r^2 s ", LX(s4p, r4) = LP(r4^2, s4p), " class ", Cls(D4g));
# eg-maximal-subgroups-of-order-eight
P("grp.nilpotent.eg-maximal-subgroups-of-order-eight [id, #maximal, all index 2 and normal and contain G']: ", List(AllSmallGroups(8), G -> [IdGroup(G), Length(MaximalSubgroups(G)),
   ForAll(MaximalSubgroups(G), M -> Index(G, M) = 2 and IsNormal(G, M) and IsSubgroup(M, DerivedSubgroup(G)))]),
  " D4 maximal = <r>,<r^2,s>,<r^2,rs>: ", Set(MaximalSubgroups(D4g)) = Set([Group(r4), Group(r4^2, s4p), Group(r4^2, LP(r4, s4p))]));
# eg-maximal-abelian-normal-in-d4-and-q8 / heisenberg
Q8g := GQ(3);;
P("grp.nilpotent.eg-maximal-abelian-normal-in-d4-and-q8 D4: abelian normal orders ", SortedList(List(Filtered(NormalSubgroups(D4g), IsAbelian), Size)), " maximal: ", List(MaxAbNormal(D4g), Size), " self-centralising ", ForAll(MaxAbNormal(D4g), A -> Centralizer(D4g, A) = A),
  "; Q8 maximal: ", List(MaxAbNormal(Q8g.G), Size), " self-centralising ", ForAll(MaxAbNormal(Q8g.G), A -> Centralizer(Q8g.G, A) = A));
P("grp.nilpotent.eg-maximal-abelian-normal-in-heisenberg U3(F_p), p=2,3,5,7: [#maximal abelian normal, orders, self-centralising] ",
  List([2,3,5,7], p -> [Length(MaxAbNormal(UT(3,p))), Set(List(MaxAbNormal(UT(3,p)), Size)), ForAll(MaxAbNormal(UT(3,p)), A -> Centralizer(UT(3,p), A) = A)]), " U3(F2) = D4 ", IdGroup(UT(3,2)));
P("grp.nilpotent.eg-self-normalising-sylow-subgroups S3 N(P2)=P2 ", Normalizer(S3, SylowSubgroup(S3,2)) = SylowSubgroup(S3,2), " A4 N(P3) = P3 ", Normalizer(A4, Group((1,2,3))) = Group((1,2,3)), " n3(A4) ", NSyl(A4,3), " V4 normal ", IsNormal(A4, V4));
T := Stabilizer(S4, 4);;
P("grp.nilpotent.eg-s4-maximal-subgroup-of-index-four subgroups of order 12 ", List(Filtered(AllSubs(S4), K -> Size(K) = 12), K -> K = A4), " T maximal ", ForAny(MaximalSubgroups(S4), M -> M = T), " normal ", IsNormal(S4, T), " N(T)=T ", Normalizer(S4, T) = T,
  " index ", Index(S4, T), " S4' = A4 ", DerivedSubgroup(S4) = A4, " [(12),(13)] = ", LComm((1,2),(1,3)), " T^(34) = Stab(3) ", ConjugateGroup(T, (3,4)) = Stabilizer(S4, 3), " (14) in T ", (1,4) in T,
  "; S3 <(12)> maximal of index 3, normal ", IsNormal(S3, Group((1,2))));
# false statements
P("grp.nilpotent.false-subgroups-of-nilpotent-normal <s> normal in D4 ", IsNormal(D4g, Group(s4p)), " <s> normal in <s,r^2> ", IsNormal(Group(s4p, r4^2), Group(s4p)), " <s,r^2> normal ", IsNormal(D4g, Group(s4p, r4^2)));
P("grp.nilpotent.false-normaliser-condition-in-solvable S3 solvable ", IsSolvableGroup(S3), " gamma ", LoSizes(S3, 3));
o8 := List(AllSmallGroups(8), G -> ForAll(AllSubs(G), K -> Normalizer(G, Normalizer(G, K)) = G));;
P("grp.nilpotent.false-defect-at-most-two D8 <s>: N(N(H)) = <s,r^2> ", N2 = Group(s8q, r8p^2), " <> D8 ", N2 <> D8g, " defect ", Defect(D8g, H), " closure series ", [NormalClosure(D8g, H) = Group(s8q, r8p^2), NormalClosure(Group(s8q, r8p^2), H) = Group(s8q, r8p^4)],
  "; groups of order 8 with N(N(H)) = G for all H: ", o8);
A := Group(s8q, r8p^4);;
MaxAbSubs := G -> Filtered(AllSubs(G), K -> IsAbelian(K) and Centralizer(G, K) = K);;
P("grp.nilpotent.false-maximal-abelian-subgroup-normal D8 <s,r^4>: abelian ", IsAbelian(A), " C(A) = A ", Centralizer(D8g, A) = A, " normal ", IsNormal(D8g, A), " s^r = r^6 s ", LX(s8q, r8p) = LP(r8p^6, s8q),
  "; order <=8 groups with a non-normal maximal abelian subgroup: ", List(Filtered(Concatenation(List([1..8], AllSmallGroups)), G -> ForAny(MaxAbSubs(G), K -> not IsNormal(G, K))), IdGroup));
P("grp.nilpotent.false-supplement-of-derived-without-nilpotent S3: |<(12)> A3| ", Size(ClosureGroup(Group((1,2)), A3)), " normal closure of <(12)> ", Size(NormalClosure(S3, Group((1,2)))), " gamma3 = A3 ", Gi(S3,3) = A3);
P("grp.nilpotent.false-powers-without-subnormality (13)^3 in <(12)> ", (1,3)^3 in Group((1,2)), " core of <(12)> ", Size(Core(S3, Group((1,2)))));
SLp := PermImg(SL(2,3));;
P("grp.nilpotent.false-maximal-abelian-normal-self-centralising-in-any-group A5 normal subgroups ", List(NormalSubgroups(AlternatingGroup(5)), Size), "; SL(2,3) normal subgroup ids ", List(NormalSubgroups(SLp), IdGroup),
  " maximal abelian normal ", List(MaxAbNormal(SLp), A -> [Size(A), A = Centre(SLp), Size(Centralizer(SLp, A))]), " SL/Z = A4 ", IdGroup(SLp/Centre(SLp)));
TT("05a");
# Ex 1
P("x.grp.nilpotent.normaliser-condition.01 (a) Q8: all subgroups normal ", ForAll(AllSubs(Q8g.G), K -> IsNormal(Q8g.G, K)), " #subgroups ", Length(AllSubs(Q8g.G)),
  " (b) A4: <(12)(34)> tower ", Tower(A4, Group((1,2)(3,4))), " defect ", Defect(A4, Group((1,2)(3,4))), " <(123)> tower ", Tower(A4, Group((1,2,3))), " subnormal ", IsSubnormal(A4, Group((1,2,3))),
  " (123) z (123)^-1 = ", LP((1,2,3), (1,2)(3,4), (1,2,3)^-1));
# Ex 2
SD8 := AllSubs(D8g);;
P("x.grp.nilpotent.normaliser-condition.02 #subgroups ", Length(SD8), " [order, tower, defect] counts ", Collected(List(SD8, K -> [Size(K), Tower(D8g, K), Defect(D8g, K)])),
  " defect = tower steps for all ", ForAll(SD8, K -> Defect(D8g, K) = Length(Tower(D8g, K)) - 1), " max defect ", Maximum(List(SD8, K -> Defect(D8g, K))));
# Ex 3
P("x.grp.nilpotent.normaliser-condition.03 (b) S3 (13)^3 in <(12)>: ", (1,3)^3 in Group((1,2)), " (d) A4 (124)^4 in <(123)>: ", (1,2,4)^4 in Group((1,2,3)), " index ", Index(A4, Group((1,2,3))));
f := 0; cnt := 0;
for n in [1..32] do for G in AllSmallGroups(n) do if IsNilpotentGroup(G) then for K in AllSubs(G) do m := Index(G, K); cnt := cnt + 1;
  if not ForAll(GeneratorsOfGroup(G), x -> x^m in K) or not ForAll(Elements(G), x -> x^m in K) then f := f + 1; fi; od; fi; od; od;
P("x.grp.nilpotent.normaliser-condition.03 (c) / grp.nilpotent.powers-land-in-subgroups-of-finite-index: ", cnt, " pairs (G nilpotent of order <=32, H): failures ", f);
TT("05b");
# Ex 5
P("x.grp.nilpotent.normaliser-condition.05 D8: N(Z1) ", Size(Normalizer(D8g, Zi(D8g,1))), " |Z2| ", Size(Zi(D8g,2)), " <s,r^4> contains Z1 and is not normal ", IsSubgroup(A, Zi(D8g,1)) and not IsNormal(D8g, A));
# Ex 6
P("x.grp.nilpotent.normaliser-condition.06 D8: <s,r^4> contains Z(D8) ", IsSubgroup(A, Centre(D8g)), " N = <s,r^2> ", Normalizer(D8g, A) = Group(s8q, r8p^2));
# Ex 7
cls := [Group(r8p^2), RightCoset(Group(r8p^2), r8p), RightCoset(Group(r8p^2), s8q), RightCoset(Group(r8p^2), LP(r8p, s8q))];;
clsOf := g -> PositionProperty(cls, c -> g in c);;
rule := {x, y} -> clsOf(x) <> clsOf(y) and clsOf(x) <> 1 and clsOf(y) <> 1;;
els := Elements(D8g);;
U4 := UT(4,2);;
sup := g -> [g[1][2], g[2][3], g[3][4]];;
P("x.grp.nilpotent.normaliser-condition.07 (a) rule agrees on all 256 pairs: ", ForAll(els, x -> ForAll(els, y -> (Group(x, y) = D8g) = rule(x, y))), " D8' = <r^2> ", DerivedSubgroup(D8g) = Group(r8p^2),
  " (b) U4 rank ", Length(MinimalGeneratingSet(U4)), " |U'| ", Size(DerivedSubgroup(U4)), " triples generate iff superdiagonals independent: ",
  ForAll(Combinations(Elements(U4), 3), t -> (Group(t) = U4) = (RankMat(List(t, sup)) = 3)));
TT("05c");
# Ex 9
P("x.grp.nilpotent.normaliser-condition.09 (a) D8: <s,r^4> max abelian order 4, <r> abelian order 8: ", [A in MaxAbSubs(D8g), Size(A), IsAbelian(Group(r8p))],
  " groups of order <=8 with maximal abelian subgroups of two orders: ", List(Filtered(Concatenation(List([1..8], AllSmallGroups)), G -> Length(Set(List(MaxAbSubs(G), Size))) > 1), IdGroup),
  " (b) order 8: [id, #abelian subgroups of largest abelian order] ", List(AllSmallGroups(8), G -> [IdGroup(G), (function() local ab, m; ab := Filtered(AllSubs(G), IsAbelian); m := Maximum(List(ab, Size)); return Number(ab, K -> Size(K) = m); end)()]),
  " D8 max abelian subgroups: ", SortedList(List(MaxAbSubs(D8g), Size)));
# Ex 10 sweep: p-groups, maximal abelian normal A of order p^a: n <= a(a+1)/2
f := 0; cnt := 0;
for n in [2..81] do if IsPrimePowerInt(n) and n <> 64 then for G in AllSmallGroups(n) do for Ab in MaxAbNormal(G) do cnt := cnt + 1;
  a := Length(Factors(Size(Ab))); if Length(Factors(n)) > a*(a+1)/2 or Centralizer(G, Ab) <> Ab then f := f + 1; fi; od; od; fi; od;
P("x.grp.nilpotent.normaliser-condition.10 least a with a(a+1)/2 >= n for n = 6, 10, 11: ", List([6,10,11], n -> First([1..20], a -> a*(a+1)/2 >= n)),
  "; grp.nilpotent.abelian-normal-self-centralising sweep: ", cnt, " maximal abelian normal subgroups of p-groups of order <=81: failures (bound or self-centralising) ", f,
  " (order 64 left out); (a) groups of order 64 with no abelian normal subgroup of order >= 8: ", Number(AllSmallGroups(64), G -> not ForAny(NormalSubgroups(G), N -> Size(N) >= 8 and IsAbelian(N))));
TT("05d");
# Ex 14
P("x.grp.nilpotent.normaliser-condition.14 D_{2^k}, k=1..5: [#conjugates of <s>, tower, defect, class] ",
  List([1..5], k -> (function() local R; R := Dn(2^k); return [Size(ConjugacyClassSubgroups(R.G, Group(R.s))), Tower(R.G, Group(R.s)), Defect(R.G, Group(R.s)), Cls(R.G)]; end)()),
  " tower term j = <s, r^(2^(k-j))> (k=4): ", (function() local R, N, j, ok; R := Dn(16); N := Group(R.s); ok := true;
     for j in [1..4] do N := Normalizer(R.G, N); ok := ok and N = Group(R.s, R.r^(2^(4-j))); od; return ok; end)());
# Ex 16
Ee := function(i, j) local M; M := IdentityMat(4, GF(2)); M[i][j] := Z(2)^0; return M; end;;
xU := Ee(1,2) + Ee(2,3) - IdentityMat(4, GF(2));; wU := Ee(1,2);;
cycs := Set(List(Elements(U4), g -> Group(g)));;
P("x.grp.nilpotent.normaliser-condition.16 class ", Cls(U4), " Z1 = gamma3 = <1+E14> ", Zi(U4,1) = Gi(U4,3) and Zi(U4,1) = Group(Ee(1,4)), " Z2 = gamma2 ", Zi(U4,2) = Gi(U4,2), " |Z2| ", Size(Zi(U4,2)),
  " x: order ", Order(xU), " tower ", Tower(U4, Group(xU)), " defect ", Defect(U4, Group(xU)), " |K1| ", Size(NormalClosure(U4, Group(xU))), " |K2| ", Size(NormalClosure(NormalClosure(U4, Group(xU)), Group(xU))),
  " K2 abelian ", IsAbelian(NormalClosure(NormalClosure(U4, Group(xU)), Group(xU))), " N(<x>) = {a24=a34=0} ", Set(Elements(Normalizer(U4, Group(xU)))) = Filtered(Elements(U4), g -> IsZero(g[2][4]) and IsZero(g[3][4])),
  "; w: tower ", Tower(U4, Group(wU)), " defect ", Defect(U4, Group(wU)), " |normal closure| ", Size(NormalClosure(U4, Group(wU))), " #conjugates ", Size(ConjugacyClass(U4, wU)));
P("x.grp.nilpotent.normaliser-condition.16 (d) #cyclic subgroups ", Length(cycs), " [order, central, defect, tower steps] counts ", Collected(List(cycs, K -> [Size(K), IsSubgroup(Centre(U4), K), Defect(U4, K), Length(Tower(U4, K)) - 1])),
  " defect-3 superdiagonals ", Set(List(Filtered(cycs, K -> Defect(U4, K) = 3), K -> sup(First(Elements(K), g -> Order(g) = 4)))),
  " tower>defect superdiagonals ", Set(List(Filtered(cycs, K -> Length(Tower(U4, K)) - 1 > Defect(U4, K)), K -> [Size(K), sup(First(Elements(K), g -> Order(g) = Size(K)))])));
# Ex 17 (c)
P("x.grp.nilpotent.normaliser-condition.17 (c) core of <(12)> in S3: ", Size(Core(S3, Group((1,2)))), " conjugates ", Size(ConjugacyClassSubgroups(S3, Group((1,2)))));
TT("05e");
# theorem sweeps
f := [0,0,0,0,0,0,0]; cnt := 0;
for n in [1..32] do for G in AllSmallGroups(n) do if IsNilpotentGroup(G) then cnt := cnt + 1; c := NilpotencyClassOfGroup(G); subs := AllSubs(G);
  for K in subs do if K <> G then
    if Normalizer(G, K) = K then f[1] := f[1] + 1; fi;
    if Defect(G, K) < 0 or Defect(G, K) > c then f[2] := f[2] + 1; fi;
    if Length(Tower(G, K)) - 1 > c or "stuck" in Tower(G, K) then f[3] := f[3] + 1; fi;
    if ClosureGroup(K, DerivedSubgroup(G)) = G then f[5] := f[5] + 1; fi;
    if not ForAll([1..c], i -> IsSubgroup(Normalizer(G, ClosureGroup(K, Zi(G, i-1))), ClosureGroup(K, Zi(G, i)))) then f[6] := f[6] + 1; fi;
  fi; od;
  if not ForAll(MaximalSubgroups(G), M -> IsNormal(G, M) and IsPrimeInt(Index(G, M)) and IsSubgroup(M, DerivedSubgroup(G))) then f[4] := f[4] + 1; fi;
  if ForAny(MaxAbNormal(G), Ab -> Centralizer(G, Ab) <> Ab) then f[7] := f[7] + 1; fi;
fi; od; od;
P("grp.nilpotent.normaliser-condition / subgroups-subnormal / maximal-subgroups-normal / no-proper-supplement-of-derived / abelian-normal-self-centralising: ", cnt,
  " nilpotent groups of order <=32: failures [N(H)=H, defect>c or not subnormal, tower>c steps, maximal not normal of prime index containing G', HG'=G with H proper, HZ_i not normal in HZ_(i+1), max abelian normal not self-centralising] ", f);
TT("05f");
# remark after the proof on maximal abelian normal subgroups (priority (d))
C33 := Group((1,2,3),(4,5,6));;
P("grp.nilpotent.abelian-normal-self-centralising.proof-central-element-of-the-quotient remark: automorphisms of C3xC3 mapping <(1,2,3)> to itself: ",
  Number(Elements(AutomorphismGroup(C33)), a -> Image(a, Group((1,2,3))) = Group((1,2,3))), " invertible upper triangular 2x2 over F3: ", Number(Elements(GL(2,3)), g -> IsZero(g[2][1])));
# ---- reset of the shared small groups before the next lesson ----
S4 := SymmetricGroup(4);; S3 := SymmetricGroup(3);; A4 := AlternatingGroup(4);; A3 := AlternatingGroup(3);; V4 := Group((1,2)(3,4),(1,3)(2,4));;
D4 := Dn(4);; r := D4.r;; s := D4.s;; G := D4.G;; Q8 := QuaternionGroup(IsPermGroup, 8);;
D8 := Dn(8);; r8 := D8.r;; s8 := D8.s;; D6 := Dn(6);; r6 := D6.r;; s6 := D6.s;;
C2D4 := DirectProduct(CyclicGroup(IsPermGroup,2), G);; C := n -> CyclicGroup(IsPermGroup, n);;
SD16 := SemiD(4);; Q16 := GQ(4);; SL23 := SL(2,3);;
ELS4 := Elements(S4);;
Print("==== 06-finite-characterisation ====\n"); T0 := Runtime();;
IsPPow := function(n, p) while n mod p = 0 do n := n / p; od; return n = 1; end;;
PElts := function(H, p) return Filtered(Elements(H), g -> IsPPow(Order(g), p)); end;;
PpElts := function(H, p) return Filtered(Elements(H), g -> Order(g) mod p <> 0); end;;
IsSubSet := function(S) return Size(Group(S)) = Length(S); end;;
OrdCount := H -> Collected(List(Elements(H), Order));;
AllSubs := H -> Concatenation(List(ConjugacyClassesSubgroups(H), c -> List(c)));;
SelfNorm := function(H, K) return Normalizer(H, K) = K; end;;
CoprimeCommute := H -> ForAll(Elements(H), x -> ForAll(Elements(H), y -> Gcd(Order(x), Order(y)) <> 1 or x*y = y*x));;
cc := (5,6,7);; rr := (1,2,3,4);; ss := (2,4);;
C3D4p := Group(cc, rr, ss);; D4p := Group(rr, ss);;
# pair
P("grp.nilpotent.pair-c3-x-d4-and-s4 C3xD4 order counts ", OrdCount(C3D4p), " n2,n3 ", [NSyl(C3D4p,2), NSyl(C3D4p,3)],
  " 2-elements form subgroup of order ", Size(Group(PElts(C3D4p,2))), " #2-elements ", Length(PElts(C3D4p,2)), " #3-elements ", Length(PElts(C3D4p,3)), " nilpotent ", IsNilpotentGroup(C3D4p));
tt := (1,2)(3,4);; uu := (1,2,3);;
P("grp.nilpotent.pair-c3-x-d4-and-s4 S4: n2,n3 ", [NSyl(S4,2), NSyl(S4,3)], " #2-power elements ", Length(PElts(S4,2)), " |Z| ", Size(Centre(S4)),
  " tu=", LP(tt,uu), " ut=", LP(uu,tt), " (13)=r^2 s: ", LP(rr^2, ss) = (1,3), " <(1234),(13)> = <r,s>: ", Group((1,2,3,4),(1,3)) = D4p,
  " Sylow 3 cyclic of order 3: ", IsCyclic(SylowSubgroup(S4,3)) and Size(SylowSubgroup(S4,3)) = 3);
SLp := PermImg(SL(2,3));;
P("grp.nilpotent.pair-c3-x-d4-and-s4 SL(2,3): #2-elements ", Length(PElts(SLp,2)), " subgroup ", IsSubSet(PElts(SLp,2)), " id ", IdGroup(Group(PElts(SLp,2))), " (Q8=[8,4]) nilpotent ", IsNilpotentGroup(SLp));
# eg-four-nilpotent-groups-split
Q8p := PermImg(QuaternionGroup(8));;
grps := [C3D4p, DirectProduct(C(5), Q8p), C(15), DirectProduct(C(4), C(9))];;
P("grp.nilpotent.eg-four-nilpotent-groups-split [#subgroups, #normal]: ", List(grps, H -> [Length(AllSubs(H)), Length(NormalSubgroups(H))]),
  " cyclic: ", List(grps, IsCyclic), " factors D4,Q8,C2xC2: ", List([D4p, Q8p, DirectProduct(C(2),C(2))], H -> [Length(AllSubs(H)), Length(NormalSubgroups(H))]),
  " D4 subgroups by order ", Collected(List(AllSubs(D4p), Size)));
P("grp.nilpotent.eg-four-nilpotent-groups-split every subgroup of C3xD4 is (K meet C3)(K meet D4): ", ForAll(AllSubs(C3D4p), K -> Size(K) = Size(Intersection(K, Group(cc))) * Size(Intersection(K, D4p))));
# eg-four-groups-against-seven-conditions
D6p := Dn(6);; r6p := D6p.r;; s6p := D6p.s;;
T := Stabilizer(S4, 4);;
wit := [[S3, Group((1,2)), 2, [(1,2),(1,2,3)]], [A4, Group((1,2,3)), 3, [(1,2)(3,4),(1,2,3)]], [D6p.G, Group(r6p^3, s6p), 2, [s6p, r6p^2]], [S4, T, 2, [(1,2)(3,4),(1,2,3)]], [S4, SylowSubgroup(S4,2), 2, [(1,2)(3,4),(1,2,3)]]];;
for w in wit do
  P("grp.nilpotent.eg-four-groups-against-seven-conditions |G|=", Size(w[1]), " H order ", Size(w[2]), ": self-normalising ", SelfNorm(w[1], w[2]),
    " maximal ", w[2] in MaximalSubgroups(w[1]) or ForAny(MaximalSubgroups(w[1]), M -> M = w[2]), " index ", Index(w[1], w[2]), " subnormal ", IsSubnormal(w[1], w[2]),
    " [n2,n3] ", [NSyl(w[1],2), NSyl(w[1],3)], " pair commutes ", w[4][1]*w[4][2] = w[4][2]*w[4][1], " orders ", List(w[4], Order));
od;
P("grp.nilpotent.eg-four-groups-against-seven-conditions products (12)(123)=", LP((1,2),(1,2,3)), " (123)(12)=", LP((1,2,3),(1,2)), " s r^2 s^-1 = r^-2: ", LP(s6p, r6p^2, s6p^-1) = r6p^-2,
  "; normal Sylow subgroups of A4, D6: ", List([A4, D6p.G], H -> List([2,3], p -> IsNormal(H, SylowSubgroup(H,p)))), " normal Sylow 3 of D6 = <r^2>: ", SylowSubgroup(D6p.G,3) = Group(r6p^2),
  "; each of S3, A4, D6, S4 satisfies none of: all Sylow normal / coprime commute / all maximal normal: ",
  List([S3, A4, D6p.G, S4], H -> [ForAll(Set(Factors(Size(H))), p -> IsNormal(H, SylowSubgroup(H,p))), CoprimeCommute(H), ForAll(MaximalSubgroups(H), M -> IsNormal(H, M))]));
# eg-p-elements
P("grp.nilpotent.eg-p-elements-in-a4-and-s4 [|G_p|, subgroup?, |G_p'|, subgroup?] for p=2,3: ",
  List([A4, S4, C3D4p], H -> List([2,3], p -> [Length(PElts(H,p)), IsSubSet(PElts(H,p)), Length(PpElts(H,p)), IsSubSet(PpElts(H,p))])), " A4 G_2 = V4 ", Group(PElts(A4,2)) = V4);
# eg-normal-subgroups-of-order-72
c9 := (5,6,7,8,9,10,11,12,13);; C9D4 := Group(c9, rr, ss);;
prods := List(Cartesian([Group(()), Group(c9^3), Group(c9)], [Group(()), Group(rr^2), Group(rr), D4p]), p -> ClosureGroup(p[1], p[2]));;
P("grp.nilpotent.eg-normal-subgroups-of-order-72 orders of the 12 products ", SortedList(List(prods, Size)), " all normal ", ForAll(prods, K -> IsNormal(C9D4, K)),
  " divisors of 72 ", DivisorsInt(72), " <c^3> x <r> order ", Size(Group(c9^3, rr)), " cyclic ", IsCyclic(Group(c9^3, rr)));
P("grp.nilpotent.eg-a4-has-no-subgroup-of-order-6 subgroup orders of A4 ", Set(List(AllSubs(A4), Size)), " #3-cycles ", Number(Elements(A4), g -> Order(g) = 3));
# false statements
P("grp.nilpotent.false-one-normal-sylow S3 n3,n2 ", [NSyl(S3,3), NSyl(S3,2)], " 2'-elements ", PpElts(S3,2), " subgroup ", IsSubSet(PpElts(S3,2)), " [(12),(123)] = ", LComm((1,2),(1,2,3)), " |Z| ", Size(Centre(S3)));
P("grp.nilpotent.false-converse-of-lagrange-implies-nilpotent subgroup orders S3 ", Set(List(AllSubs(S3), Size)), " S4 ", Set(List(AllSubs(S4), Size)), " divisors 24 ", DivisorsInt(24), " |T| ", Size(T));
P("grp.nilpotent.false-prime-index-maximal-subgroups S3 maximal subgroups [index, normal]: ", List(MaximalSubgroupClassReps(S3), M -> [Index(S3,M), IsNormal(S3,M), Size(ConjugacyClassSubgroups(S3,M))]));
P("grp.nilpotent.false-subgroup-of-product-is-product C2xC2 #subgroups ", Length(AllSubs(Group((1,2),(3,4)))), " diagonal meets factors trivially ", IsTrivial(Intersection(Group((1,2)(3,4)), Group((1,2)))) and IsTrivial(Intersection(Group((1,2)(3,4)), Group((3,4)))));
P("grp.nilpotent.false-cyclic-sylows-nilpotent S3 Sylows cyclic ", ForAll([2,3], p -> IsCyclic(SylowSubgroup(S3,p))), "; A4 Sylows abelian ", ForAll([2,3], p -> IsAbelian(SylowSubgroup(A4,p))), " ids ", [IdGroup(SylowSubgroup(A4,2)), IdGroup(SylowSubgroup(A4,3))], " nilpotent ", [IsNilpotentGroup(S3), IsNilpotentGroup(A4)]);
S3C5 := Group((1,2),(1,2,3),(4,5,6,7,8));;
ordp := {H, p} -> Filtered(Elements(H), g -> Order(g) = p);;
P("grp.nilpotent.false-commuting-for-one-pair-of-primes S3xC5 order-5 elements central ", ForAll(ordp(S3C5,5), g -> g in Centre(S3C5)), " count ", Length(ordp(S3C5,5)),
  " all order-2 commute with order-3: ", ForAll(ordp(S3C5,2), x -> ForAll(ordp(S3C5,3), y -> x*y = y*x)), " nilpotent ", IsNilpotentGroup(S3C5));
TT("06a");
# Ex 1
D3r := Dic(3);; Dic3 := D3r.G;; Dic5 := Dic(5).G;;
F20 := Group(PermList([1,3,5,2,4]), PermList([2,3,4,5,1]));;  # x->2x and x->x+1 on Z/5 (point i <-> residue i-1)
g12 := [C(12), DirectProduct(C(2),C(6)), A4, D6p.G, Dic3];; g20 := [C(20), DirectProduct(C(2),C(10)), Dn(10).G, Dic5, F20];;
P("x.grp.nilpotent.finite-characterisation.01 ids order 12 ", List(g12, IdGroup), " nilpotent ", List(g12, IsNilpotentGroup), "; order 20 ids ", List(g20, IdGroup), " nilpotent ", List(g20, IsNilpotentGroup));
P("x.grp.nilpotent.finite-characterisation.01 Sylow 2 of C12, C2xC6, C20, C2xC10: ", List([g12[1], g12[2], g20[1], g20[2]], H -> IdGroup(SylowSubgroup(H,2))),
  " Dic3 b,a orders ", [Order(D3r.x), Order(D3r.a^2)], " commute ", D3r.x * D3r.a^2 = D3r.a^2 * D3r.x, " F20 maps: 2*(x+1) = 2x+2 and 2x+1 differ: ", List([0..4], x -> (2*(x+1)) mod 5) <> List([0..4], x -> (2*x+1) mod 5), " 2 has order 4 mod 5 ", OrderMod(2,5));
# Ex 2
P("x.grp.nilpotent.finite-characterisation.02 C3xD4 ", OrdCount(C3D4p), " C5xQ8 ", OrdCount(DirectProduct(C(5), Q8p)), " C9xD4 ", OrdCount(C9D4));
# Ex 3
f := 0; cnt := 0;
for n in [2..100] do for H in AllSmallGroups(n) do
  ps := Set(Factors(n)); bad := Filtered(ps, p -> not IsNormal(H, SylowSubgroup(H,p)));
  if Length(bad) = 1 then cnt := cnt + 1; q := bad[1];
    N := Group(Concatenation(List(Difference(ps,[q]), p -> GeneratorsOfGroup(SylowSubgroup(H,p)))), One(H)); Qs := SylowSubgroup(H,q);
    if not (IsNormal(H,N) and IsNilpotentGroup(N) and IsTrivial(Intersection(N,Qs)) and Size(N)*Size(Qs) = n) then f := f + 1; fi; fi; od; od;
P("x.grp.nilpotent.finite-characterisation.03 (a) S3 n3,n2 ", [NSyl(S3,3), NSyl(S3,2)], " A4 n2,n3 ", [NSyl(A4,2), NSyl(A4,3)], "; (b) groups of order <=100 with exactly one non-normal Sylow prime: ", cnt, " failures of G=NQ: ", f);
# Ex 4
f := [0,0];
for n in [2..64] do for H in AllSmallGroups(n) do if IsNilpotentGroup(H) then
  for x in Elements(H) do for y in Elements(H) do if Gcd(Order(x),Order(y)) = 1 then
    if Order(x*y) <> Order(x)*Order(y) then f[1] := f[1]+1; fi; if not IsCyclic(Group(x,y)) then f[2] := f[2]+1; fi; fi; od; od; fi; od; od;
P("x.grp.nilpotent.finite-characterisation.04 (b) S3 |(12)(123)| = ", Order(LP((1,2),(1,2,3))), "; (a),(c) nilpotent groups of order <=64: failures ", f);
TT("06b");
# Ex 5
hunt := H -> not IsNilpotentGroup(H) and ForAll(Elements(H), x -> ForAll(Elements(H), y -> not (IsPrimeInt(Order(x)) and IsPrimeInt(Order(y)) and Order(x) <> Order(y)) or x*y = y*x));;
P("x.grp.nilpotent.finite-characterisation.05 groups of order <=24 with the property: ", List(Filtered(Concatenation(List([1..24], AllSmallGroups)), hunt), IdGroup), " Dic3 id ", IdGroup(Dic3), " Dic3 has it ", hunt(Dic3),
  " Dic3 order counts ", OrdCount(Dic3), " non-nilpotent groups of order <12: ", List(Filtered(Concatenation(List([1..11], AllSmallGroups)), H -> not IsNilpotentGroup(H)), IdGroup));
# Ex 8
Zc := Centre(C3D4p);;
P("x.grp.nilpotent.finite-characterisation.08 |Z| ", Size(Zc), " |G'| ", Size(DerivedSubgroup(C3D4p)), " |Phi| ", Size(FrattiniSubgroup(C3D4p)), " |Aut| ", Size(AutomorphismGroup(C3D4p)),
  " Z = C3 x <r^2> ", Zc = Group(cc, rr^2), " G' = Phi = <r^2> ", DerivedSubgroup(C3D4p) = Group(rr^2) and FrattiniSubgroup(C3D4p) = Group(rr^2), " [r,s] = r^-2 ", LComm(rr,ss) = rr^-2,
  " maximal subgroups (index): ", SortedList(List(MaximalSubgroups(C3D4p), M -> Index(C3D4p, M))), " |Aut D4| ", Size(AutomorphismGroup(D4p)));
# Ex 9
Qg := GQ(3);;
P("x.grp.nilpotent.finite-characterisation.09 Q8: [i,j] = i^2 ", LComm(Qg.a, Qg.x) = Qg.a^2, " i^2 central involution ", Order(Qg.a^2) = 2 and Qg.a^2 in Centre(Qg.G), " <i> meet <j> order ", Size(Intersection(Group(Qg.a), Group(Qg.x))),
  " both normal ", IsNormal(Qg.G, Group(Qg.a)) and IsNormal(Qg.G, Group(Qg.x)), "; S3 (12),(123) commute ", (1,2)*(1,2,3) = (1,2,3)*(1,2));
# Ex 11
x12 := Filtered(Elements(C3D4p), g -> Order(g) = 12);;
P("x.grp.nilpotent.finite-characterisation.11 #elements of order 12 ", Length(x12), " residues u mod 12 with x^u = D4-component for all x: ",
  Filtered([0..11], u -> ForAll(x12, x -> x^u = RestrictedPerm(x, [1..4]))));
# Ex 14
f := [0,0];
for n in [2..200] do for H in AllSmallGroups(n) do if IsNilpotentGroup(H) then
  if ForAll(Set(Factors(n)), p -> IsCyclic(SylowSubgroup(H,p))) and not IsCyclic(H) then f[1] := f[1]+1; fi;
  if ForAll(Set(Factors(n)), p -> IsAbelian(SylowSubgroup(H,p))) and not IsAbelian(H) then f[2] := f[2]+1; fi; fi; od; od;
P("x.grp.nilpotent.finite-characterisation.14 (a),(b) nilpotent groups of order <=200: failures ", f, " (c) S3 Sylows cyclic, abelian? ", ForAll([2,3], p -> IsCyclic(SylowSubgroup(S3,p))), " ", IsAbelian(S3));
# Ex 15
G15 := DirectProduct(Dn(8).G, PermImg(UT(3,3)));;
P("x.grp.nilpotent.finite-characterisation.15 gamma sizes ", LoSizes(G15, 5), " class ", Cls(G15), " derived length ", DerLen(G15), " |UT(3,3)| ", Size(UT(3,3)));
TT("06c");
# Ex 16
MinNN := H -> not IsNilpotentGroup(H) and ForAll(MaximalSubgroups(H), IsNilpotentGroup);;
mins := Filtered(Concatenation(List([1..24], AllSmallGroups)), MinNN);;
P("x.grp.nilpotent.finite-characterisation.16 minimal non-nilpotent groups of order <=24: ", Length(mins), " ", List(mins, H -> [IdGroup(H), StructureDescription(H)]));
for H in mins do
  ps := Set(Factors(Size(H)));
  P("x.grp.nilpotent.finite-characterisation.16 ", IdGroup(H), " ", StructureDescription(H), " [p, normal, Sylow, n_p, cyclic]: ",
    List(ps, p -> [p, IsNormal(H, SylowSubgroup(H,p)), StructureDescription(SylowSubgroup(H,p)), NSyl(H,p), IsCyclic(SylowSubgroup(H,p))]),
    " index-q subgroup of non-normal Sylow central: ", List(Filtered(ps, p -> not IsNormal(H, SylowSubgroup(H,p))), p -> ForAll(MaximalSubgroups(SylowSubgroup(H,p)), M -> IsSubgroup(Centre(H), M))),
    " proper quotients nilpotent or min: ", ForAll(Filtered(NormalSubgroups(H), N -> not IsTrivial(N)), N -> IsNilpotentGroup(H/N) or MinNN(H/N)));
od;
P("x.grp.nilpotent.finite-characterisation.16 D6, D9, C3xS3, D10, F20, S4, C2xA4 minimal? ", List([D6p.G, Dn(9).G, DirectProduct(C(3),S3), Dn(10).G, F20, S4, DirectProduct(C(2),A4)], MinNN));
f := 0; cnt := 0;
for n in [2..200] do for H in AllSmallGroups(n) do if MinNN(H) then cnt := cnt + 1; ps := Set(Factors(n));
  if not (Length(ps) = 2 and Number(ps, p -> IsNormal(H, SylowSubgroup(H,p))) = 1 and ForAll(ps, p -> IsNormal(H, SylowSubgroup(H,p)) or IsCyclic(SylowSubgroup(H,p)))) then f := f + 1; fi; fi; od; od;
P("x.grp.nilpotent.finite-characterisation.16 (c) conjecture tested on minimal non-nilpotent groups of order <=200: ", cnt, " groups, failures ", f);
TT("06d");
# Ex 18
P("x.grp.nilpotent.finite-characterisation.18 nilpotent groups of orders 24, 72, 200, 500: ", List([24,72,200,500], n -> Number(AllSmallGroups(n), IsNilpotentGroup)),
  " order 72: ", SortedList(List(Filtered(AllSmallGroups(72), IsNilpotentGroup), H -> [IdGroup(SylowSubgroup(H,2)), IdGroup(SylowSubgroup(H,3))])));
# Ex 19
SLm := SL(2,3);; GLm := GL(2,3);; one := One(GF(3));;
P("x.grp.nilpotent.finite-characterisation.19 |GL(2,3)| ", Size(GLm), " |SL(2,3)| ", Size(SLm), " subgroups of order 12: ", Number(AllSubs(SLm), K -> Size(K) = 12),
  " #order 3 ", Number(Elements(SLm), g -> Order(g) = 3), " n3 ", NSyl(SLm,3), " w^2 = -I ", [[0,-1],[1,0]]*one * [[0,-1],[1,0]]*one = -One(SLm),
  " u,v order 3 ", [Order([[1,1],[0,1]]*one), Order([[1,0],[1,1]]*one)], "; groups of order 24 with no subgroup of order 12: ", List(Filtered(AllSmallGroups(24), H -> not ForAny(AllSubs(H), K -> Size(K) = 12)), IdGroup), " SL(2,3) id ", IdGroup(SLm));
# theorem sweeps
f := [0,0,0,0,0,0]; cnt := 0;
for n in Difference([2..100], [64]) do for H in AllSmallGroups(n) do cnt := cnt + 1; ps := Set(Factors(n));
  nil := IsNilpotentGroup(H); Hp := PermImg(H);
  if nil <> ForAll(ps, p -> IsNormal(H, SylowSubgroup(H,p))) then f[1] := f[1] + 1; fi;
  if n <= 64 and nil <> CoprimeCommute(Hp) then f[2] := f[2] + 1; fi;
  if nil <> ForAll(MaximalSubgroups(H), M -> IsNormal(H, M)) then f[3] := f[3] + 1; fi;
  if nil <> ForAll(ps, p -> IsSubSet(PElts(Hp,p))) then f[4] := f[4] + 1; fi;
  if nil and not IsSubset(Set(List(NormalSubgroups(H), Size)), DivisorsInt(n)) then f[5] := f[5] + 1; fi;
  if nil <> ForAll(ps, p -> IsSubSet(PpElts(Hp,p))) then f[6] := f[6] + 1; fi;
od; od;
P("grp.nilpotent.finite-characterisation sweep, ", cnt, " groups of order 2..100 except 64: nilpotent<>[all Sylow normal, coprime commute (order <=63), maximal normal, G_p subgroups, (nilpotent => normal subgroup of each divisor order), G_p' subgroups] failures ", f);
TT("06e");
# ---- reset of the shared small groups before the next lesson ----
S4 := SymmetricGroup(4);; S3 := SymmetricGroup(3);; A4 := AlternatingGroup(4);; A3 := AlternatingGroup(3);; V4 := Group((1,2)(3,4),(1,3)(2,4));;
D4 := Dn(4);; r := D4.r;; s := D4.s;; G := D4.G;; Q8 := QuaternionGroup(IsPermGroup, 8);;
D8 := Dn(8);; r8 := D8.r;; s8 := D8.s;; D6 := Dn(6);; r6 := D6.r;; s6 := D6.s;;
C2D4 := DirectProduct(CyclicGroup(IsPermGroup,2), G);; C := n -> CyclicGroup(IsPermGroup, n);;
SD16 := SemiD(4);; Q16 := GQ(4);; SL23 := SL(2,3);;
ELS4 := Elements(S4);;
Print("==== 07-class-two ====\n"); T0 := Runtime();;
# generalised Heisenberg group A x W over F_p, product (a,w)(a',w') = (a+a', w+w'+beta(a,a')), as right regular permutation group
GH := function(p, dA, dW, beta) local elts, mul, perm, gens, i, v;
  elts := Cartesian(List([1..dA+dW], i -> [0..p-1]));
  mul := function(x, y) local a, b; a := x{[1..dA]}; b := y{[1..dA]};
    return Concatenation(List(a + b, t -> t mod p), List(x{[dA+1..dA+dW]} + y{[dA+1..dA+dW]} + beta(a, b), t -> t mod p)); end;
  perm := x -> PermList(List(elts, h -> PositionSorted(elts, mul(h, x))));
  gens := [];
  for i in [1..dA+dW] do v := List([1..dA+dW], j -> 0); v[i] := 1; Add(gens, perm(v)); od;
  return rec(G := Group(gens), perm := perm); end;;
Expo := H -> Lcm(List(Elements(H), Order));;
EndoN := function(H, n) local els; els := Elements(H); return ForAll(els, x -> ForAll(els, y -> (x*y)^n = x^n * y^n)); end;;
MaxAbelian := H -> Filtered(AllSubs(H), A -> IsAbelian(A) and Centralizer(H, A) = A);;
# pair
D4p := Dn(4);; r4 := D4p.r;; s4p := D4p.s;;
cD := LComm(s4p, r4);;
P("grp.nilpotent.pair-d4-and-order-27 D4: c=[s,r]=r^2 ", cD = r4^2, " correction factors n=1..4 = c^(n(n-1)/2): ",
  List([1..4], n -> LP(LP(r4^n, s4p^n)^-1, LP(r4,s4p)^n)), " ", ForAll([1..4], n -> LP(LP(r4^n, s4p^n)^-1, LP(r4,s4p)^n) = cD^(n*(n-1)/2)));
Mp := function(p) local q; q := p^2;  # maps z -> uz+b of Z/p^2, u = 1 mod p; point i <-> residue i-1
  return rec(x := PermList(List([0..q-1], z -> ((z+1) mod q) + 1)), y := PermList(List([0..q-1], z -> ((1+p)*z mod q) + 1))); end;;
M27 := Mp(3);; xM := M27.x;; yM := M27.y;; GM27 := Group(xM, yM);;
cM := LComm(yM, xM);;
P("grp.nilpotent.pair-d4-and-order-27 M27: |G| ", Size(GM27), " |x|,|y| ", [Order(xM), Order(yM)], " c = translation by 3: ", cM = xM^3, " central ", cM in Centre(GM27),
  " xy = z->4z+1: ", LP(xM, yM) = PermList(List([0..8], z -> ((4*z+1) mod 9) + 1)), " (xy)^2 = 7z+5: ", LP(xM,yM)^2 = PermList(List([0..8], z -> ((7*z+5) mod 9) + 1)),
  " factors n=1..6 as powers of c: ", List([1..6], n -> First([0..2], k -> LP(LP(xM^n, yM^n)^-1, LP(xM,yM)^n) = cM^k)), " class ", Cls(GM27));
# eg-pairing-in-small-groups
H3 := UT(3,3);; Q8g := GQ(3);;
for H in [D4p.G, Q8g.G, H3, GM27] do
  P("grp.nilpotent.eg-pairing-in-small-groups |G|=", Size(H), " Z=G' ", Centre(H) = DerivedSubgroup(H), " |Z| ", Size(Centre(H)), " G/Z ", AbelianInvariants(H/Centre(H)),
    " #{x^2=e} ", Number(Elements(H), x -> x^2 = One(H)), " #squares ", Size(Set(List(Elements(H), x -> x^2))), " #cubes ", Size(Set(List(Elements(H), x -> x^3))),
    " #{x^3=e} ", Number(Elements(H), x -> x^3 = One(H)), " squaring endo ", EndoN(H, 2), " cubing endo ", EndoN(H, 3), " exponent ", Expo(H));
od;
P("grp.nilpotent.eg-pairing-in-small-groups Q8: (ij)^2 = -1, i^2 j^2 = 1: ", (Q8g.a*Q8g.x)^2 = Q8g.a^2, " ", Q8g.a^2*Q8g.x^2 = One(Q8g.G), " M27 cube image = Z: ", Set(List(Elements(GM27), x -> x^3)) = Set(Elements(Centre(GM27))));
# eg-heisenberg-over-rings: power formula over Z/n and Z
HM := function(a, b, c) return [[1,a,c],[0,1,b],[0,0,1]]; end;;
P("grp.nilpotent.eg-heisenberg-over-rings (a,b,c)^n = (na, nb, nc + n(n-1)/2 ab) over Z, a,b,c in -2..2, n in -4..5: ",
  ForAll(Tuples([-2..2],3), t -> ForAll([-4..5], n -> HM(t[1],t[2],t[3])^n = HM(n*t[1], n*t[2], n*t[3] + n*(n-1)/2*t[1]*t[2]))),
  "; H(F2): 5 involutions, (1,1,0)^2=(0,0,1), id ", IdGroup(UT(3,2)), " #inv ", NInv(UT(3,2)), " ", (HM(1,1,0)*One(GF(2)))^2 = HM(0,0,1)*One(GF(2)),
  "; H(F_p) exponent p for p=3,5,7: ", List([3,5,7], p -> Expo(UT(3,p))));
HZn := n -> Group(HM(1,0,0)*ZmodnZObj(1,n), HM(0,1,0)*ZmodnZObj(1,n));;
P("grp.nilpotent.eg-heisenberg-over-rings H(Z/n), n=2..8: [|G|, |Z|, |G'|, G' cyclic, G/Z invariants]: ",
  List([2..8], n -> [Size(HZn(n)), Size(Centre(HZn(n))), Size(DerivedSubgroup(HZn(n))), IsCyclic(DerivedSubgroup(HZn(n))), AbelianInvariants(HZn(n)/Centre(HZn(n)))]));
# eg-extraspecial-from-a-dot-product
ESp := function(p, n) return GH(p, 2*n, 1, function(a, b) return [Sum([1..n], i -> a[i]*b[n+i])]; end).G; end;;
for pn in [[2,1],[3,1],[2,2],[3,2],[5,1]] do
  H := ESp(pn[1], pn[2]);
  P("grp.nilpotent.eg-extraspecial-from-a-dot-product p=", pn[1], " n=", pn[2], ": |G| ", Size(H), " |Z| ", Size(Centre(H)), " Z=G'=Phi ", Centre(H) = DerivedSubgroup(H) and Centre(H) = FrattiniSubgroup(H),
    " class ", Cls(H), " G/Z elementary ", AbelianInvariants(H/Centre(H)), " exponent ", Expo(H), " largest abelian subgroup (Ex 15) ", Maximum(List(MaxAbelian(H), Size)), " #classes (Ex 17) ", NrConjugacyClasses(H), " formula ", pn[1]^(2*pn[2]) + pn[1] - 1);
od;
TT("07a");
# eg-centre-larger-than-derived
C4C4 := FP2(function(a, b) return [a^4, b^4, b^-1*a*b*a]; end);; M16 := FP2(function(a, b) return [a^8, b^2, b*a*b*a^-5]; end);;
for R in [C4C4, M16] do
  P("grp.nilpotent.eg-centre-larger-than-derived id ", IdGroup(R.G), " |Z| ", Size(Centre(R.G)), " |G'| ", Size(DerivedSubgroup(R.G)), " G/Z ", AbelianInvariants(R.G/Centre(R.G)), " [a,b] ", Comm(R.a, R.x) = R.a^2 or Comm(R.a,R.x) = R.a^4,
    " Z = <a^2,b^2> / <a^2>: ", [Centre(R.G) = Group(R.a^2, R.x^2), Centre(R.G) = Group(R.a^2)], " G'=<a^2>/<a^4> ", [DerivedSubgroup(R.G) = Group(R.a^2), DerivedSubgroup(R.G) = Group(R.a^4)]);
od;
# eg-d8-not-bilinear
D8p := Dn(8);; r8p := D8p.r;; s8q := D8p.s;;
P("grp.nilpotent.eg-d8-not-bilinear [r,s]=r^-2 ", LComm(r8p,s8q) = r8p^-2, " central ", LComm(r8p,s8q) in Centre(D8p.G), " [rs,s]=r^2 ", LComm(LP(r8p,s8q), s8q) = r8p^2, " [r,s][s,s]=r^-2 ", LP(LComm(r8p,s8q), LComm(s8q,s8q)) = r8p^-2,
  " r^2<>r^-2 ", r8p^2 <> r8p^-2, " (rs)^2=e ", LP(r8p,s8q)^2 = (), " r^2 s^2 [s,r] = r^4: ", LP(r8p^2, s8q^2, LComm(s8q,r8p)) = r8p^4, " [r,s]^s = r^2: ", LX(LComm(r8p,s8q), s8q) = r8p^2, " class ", Cls(D8p.G));
# false statements
P("grp.nilpotent.false-power-of-product-in-class-two D4: (rs)^2 ", LP(r4,s4p)^2, " r^2 s^2 ", LP(r4^2, s4p^2), " = r^2 ", LP(r4^2, s4p^2) = r4^2);
f := [];
for n in [1..81] do if IsPrimePowerInt(n) and n > 1 then p := SmallestRootInt(n); p := Factors(n)[1];
  for H in AllSmallGroups(n) do if not IsSubSet(Filtered(Elements(H), x -> x^p = One(H))) then Add(f, [IdGroup(H), Cls(H)]); fi; od; fi; od;
P("grp.nilpotent.false-elements-of-order-p-form-subgroup p-groups of order <=81 where {x^p=e} is not a subgroup: ", f);
W3 := WreathProduct(C(3), C(3));; W5 := WreathProduct(C(5), C(5));;
P("grp.nilpotent.false-elements-of-order-p-form-subgroup C3 wr C3: |G| ", Size(W3), " #{x^3=e} ", Number(Elements(W3), x -> x^3 = ()), " class ", Cls(W3), " exponent of G' ", Expo(DerivedSubgroup(W3)), " id ", IdGroup(W3),
  "; C5 wr C5: |G| ", Size(W5), " #{x^5=e} ", Number(Elements(W5), x -> x^5 = ()), " formula ", 5^5 + 4*5^4, "; D4: s, rs order 2, s.rs order ", Order(LP(s4p, LP(r4,s4p))));
f := [];
for n in [1..16] do for H in AllSmallGroups(n) do if Cls(H) = 2 and Centre(H) <> DerivedSubgroup(H) then Add(f, IdGroup(H)); fi; od; od;
P("grp.nilpotent.false-derived-equals-centre-in-class-two class-2 groups of order <=16 with G'<>Z: ", f, " ids C2xD4, C4:C4, M16: ", [IdGroup(DirectProduct(C(2), D4p.G)), IdGroup(C4C4.G), IdGroup(M16.G)]);
f := [];
for n in [1..32] do for H in AllSmallGroups(n) do if Cls(H) = 2 and not IsSquareInt(Index(H, Centre(H))) then Add(f, [IdGroup(H), Index(H, Centre(H)), AbelianInvariants(DerivedSubgroup(H))]); fi; od; od;
P("grp.nilpotent.false-centre-index-square-in-class-two class-2 groups of order <=32 with non-square [G:Z] (id, index, G' invariants): ", f);
CIW := p -> GH(p, 3, 2, function(a, b) return [a[1]*b[2], a[1]*b[3]]; end).G;;  # A = U x V, beta((u,v),(u',v')) = u v'
for p in [2,3] do H := CIW(p);
  P("grp.nilpotent.false-centre-index-square-in-class-two witness p=", p, ": |G| ", Size(H), " |Z| ", Size(Centre(H)), " [G:Z] ", Index(H, Centre(H)), " G'=Z ", DerivedSubgroup(H) = Centre(H), " G' invariants ", AbelianInvariants(DerivedSubgroup(H)), " class ", Cls(H), " id ", IdGroup(H));
od;
P("grp.nilpotent.false-centre-index-square-in-class-two S3: G' cyclic ", IsCyclic(DerivedSubgroup(S3)), " |Z| ", Size(Centre(S3)));
TT("07b");
PfR := GH(2, 4, 6, function(a, b) return [a[1]*b[2], a[1]*b[3], a[1]*b[4], a[2]*b[3], a[2]*b[4], a[3]*b[4]]; end);;  # W coords 12,13,14,23,24,34
PfG := PfR.G;;
reps := List(Tuples([0,1], 4), a -> PfR.perm(Concatenation(a, [0,0,0,0,0,0])));;
commset := Set(List(Cartesian(reps, reps), t -> Comm(t[1], t[2])));;
target := PfR.perm([0,0,0,0, 1,0,0,0,0,1]);;
P("grp.nilpotent.false-derived-elements-are-commutators-in-class-two F2: |G| ", Size(PfG), " class ", Cls(PfG), " |G'| ", Size(DerivedSubgroup(PfG)), " |Z| ", Size(Centre(PfG)), " G/Z ", AbelianInvariants(PfG/Centre(PfG)),
  " #commutators ", Length(commset), " (0,e12+e34) in G' ", target in DerivedSubgroup(PfG), " is a commutator ", target in commset,
  " = [e1,e2][e3,e4] ", target = Comm(reps[PositionSorted(Tuples([0,1],4),[1,0,0,0])], reps[PositionSorted(Tuples([0,1],4),[0,1,0,0])]) * Comm(reps[PositionSorted(Tuples([0,1],4),[0,0,1,0])], reps[PositionSorted(Tuples([0,1],4),[0,0,0,1])]));
# Ex 1
ii := Q8g.a;; jj := Q8g.x;; m1 := ii^2;;
P("x.grp.nilpotent.class-two.01 [i,j]=-1 ", Comm(ii,jj) = m1, " [i^3,j]=-1 ", Comm(ii^3,jj) = m1, " (ij)^2=-1 ", (ii*jj)^2 = m1, " i^2j^2=1 ", ii^2*jj^2 = One(Q8g.G), " n in 1..8 with (ij)^n=i^n j^n: ", Filtered([1..8], n -> (ii*jj)^n = ii^n*jj^n));
# Ex 2
P("x.grp.nilpotent.class-two.02 [x,y]=(0,0,1) ", Comm(HM(1,0,0),HM(0,1,0)) = HM(0,0,1), " [y,x]=(0,0,-1) ", Comm(HM(0,1,0),HM(1,0,0)) = HM(0,0,-1),
  " x^n y^n = (n,n,n^2), (xy)^n = (n,n,n(n+1)/2), n=-6..6: ", ForAll([-6..6], n -> HM(1,0,0)^n * HM(0,1,0)^n = HM(n,n,n^2) and (HM(1,0,0)*HM(0,1,0))^n = HM(n,n,n*(n+1)/2)));
# Ex 3
for p in [3,5,7] do Mr := Mp(p); GMp := Group(Mr.x, Mr.y); Hp := UT(3,p);
  P("x.grp.nilpotent.class-two.03 p=", p, ": H(F_p) [|image|, |kernel|] ", [Size(Set(List(Elements(Hp), x -> x^p))), Number(Elements(Hp), x -> x^p = One(Hp))],
    " M_{p^3} (|G|=", Size(GMp), ") ", [Size(Set(List(Elements(GMp), x -> x^p))), Number(Elements(GMp), x -> x^p = ())], " image = Z = translations by multiples of p: ",
    Set(List(Elements(GMp), x -> x^p)) = Set(Elements(Centre(GMp))) and Centre(GMp) = Group(Mr.x^p));
od;
# Ex 4
f := 0;
for n in [1..200] do for H in AllSmallGroups(n) do if Cls(H) <= 2 then for p in Filtered([3,5,7], q -> n mod q = 0) do
  K := Subgroup(H, Filtered(Elements(H), x -> x^p = One(H))); if ForAny(Elements(K), x -> x^p <> One(H)) then f := f + 1; fi; od; fi; od; od;
P("x.grp.nilpotent.class-two.04 (a) class<=2 groups of order <=200, p in 3,5,7: subgroup generated by {x^p=e} with an element of order not dividing p: ", f,
  "; (b) D4 = <s, rs> ", Group(s4p, LP(r4,s4p)) = D4p.G, " orders ", [Order(s4p), Order(LP(r4,s4p)), Order(r4)]);
# Ex 5
HZ4 := HZn(4);;
f := [];
for n in Filtered([16..100], m -> m mod 16 = 0) do for H in AllSmallGroups(n) do if AbelianInvariants(H/Centre(H)) = [4,4] and IsAbelian(H/Centre(H)) then Add(f, [IdGroup(H), Size(DerivedSubgroup(H))]); fi; od; od;
P("x.grp.nilpotent.class-two.05 H(Z/4): |G| ", Size(HZ4), " G/Z ", AbelianInvariants(HZ4/Centre(HZ4)), " |G'| ", Size(DerivedSubgroup(HZ4)), "; groups of order <=100 with G/Z = C4xC4 [id, |G'|]: ", f);
TT("07c");
# Ex 11
for pd in [[2,2],[2,3],[3,2],[3,3],[2,4]] do p := pd[1]; d := pd[2]; prs := Combinations([1..d], 2);
  H := GH(p, d, Length(prs), function(a, b) return List(prs, ij -> a[ij[1]]*b[ij[2]]); end).G;
  P("x.grp.nilpotent.class-two.11 p=", p, " d=", d, ": |G'| ", Size(DerivedSubgroup(H)), " = p^(d(d-1)/2) ", Size(DerivedSubgroup(H)) = p^(d*(d-1)/2), " G/Z ", AbelianInvariants(H/Centre(H)), " Z=G' ", Centre(H) = DerivedSubgroup(H), " class ", Cls(H));
od;
f := 0; cnt := 0;
for n in [1..100] do for H in AllSmallGroups(n) do if Cls(H) = 2 then Q := H/Centre(H); ai := AbelianInvariants(Q);
  if Length(Set(ai)) = 1 and IsPrimeInt(ai[1]) then cnt := cnt + 1; d := Length(ai); if Size(DerivedSubgroup(H)) > ai[1]^(d*(d-1)/2) then f := f + 1; fi; fi; fi; od; od;
P("x.grp.nilpotent.class-two.11 bound |G'| <= p^(d(d-1)/2): class-2 groups of order <=100 with G/Z elementary abelian: ", cnt, " failures ", f);
# Ex 12 (a) sweep: class 2, G/Z generated by 3 cosets => every element of G' is a commutator; (b) Pfaffian group above
f := 0; cnt := 0;
for n in [1..64] do for H in AllSmallGroups(n) do if Cls(H) = 2 and Length(MinimalGeneratingSet(H/Centre(H))) <= 3 then cnt := cnt + 1;
  if Size(Set(List(Cartesian(Elements(H), Elements(H)), t -> Comm(t[1], t[2])))) <> Size(DerivedSubgroup(H)) then f := f + 1; fi; fi; od; od;
P("x.grp.nilpotent.class-two.12 (a) class-2 groups of order <=64 with d(G/Z)<=3: ", cnt, " with a non-commutator in G': ", f);
# Ex 13
Q8C := n -> DirectProduct(Q8g.G, C(n));;
IsDed := H -> ForAll(Elements(H), x -> IsNormal(H, Group(x)));;  # every cyclic subgroup normal <=> Dedekind
QC4 := Q8C(4);; e1 := Embedding(QC4, 1);; e2 := Embedding(QC4, 2);; xi := Image(e1, ii) * Image(e2, (1,2,3,4));;
P("x.grp.nilpotent.class-two.13 every subgroup normal: Q8xC2 ", IsDed(Q8C(2)), " Q8xC3 ", IsDed(Q8C(3)), " Q8xC4 ", IsDed(QC4), " <(i,c)> normal ", IsNormal(QC4, Group(xi)), " (i,c)^(j,e) = (-i,c) ", xi^Image(e1, jj) = Image(e1, ii^-1) * Image(e2, (1,2,3,4)));
f := []; g := 0;
for n in [1..100] do for H in AllSmallGroups(n) do if not IsAbelian(H) and IsDed(H) then Add(f, IdGroup(H)); if Cls(H) > 2 then g := g + 1; fi; fi; od; od;
P("grp.nilpotent.dedekind-groups non-abelian Dedekind groups of order <=100: ", f, " structure ", List(f, t -> StructureDescription(SmallGroup(t))), " with class > 2: ", g, "; D4 <s> normal ", IsNormal(D4p.G, Group(s4p)));
TT("07d");
# Ex 14
P("x.grp.nilpotent.class-two.14 n in 0..9 with x->x^n an endomorphism: D4 ", Filtered([0..9], n -> EndoN(D4p.G, n)), " Q8 ", Filtered([0..9], n -> EndoN(Q8g.G, n)),
  " H(F3) ", Filtered([0..9], n -> EndoN(H3, n)), " M27 ", Filtered([0..9], n -> EndoN(GM27, n)), "; S3, n in 0..6: ", Filtered([0..6], n -> EndoN(S3, n)),
  "; M27 n=3,6 maps trivial? ", [ForAll(Elements(GM27), x -> x^3 = ()), ForAll(Elements(GM27), x -> x^6 = ())]);
# Ex 16
for p in [3,5] do
  P("x.grp.nilpotent.class-two.16 p=", p, " |Aut(H(F_p))| ", Size(AutomorphismGroup(UT(3,p))), " formula p^3(p-1)^2(p+1) ", p^3*(p-1)^2*(p+1));
od;
# theorem sweeps
f := [0,0,0,0,0]; cnt := 0;
for n in [1..32] do for H in AllSmallGroups(n) do if Cls(H) <= 2 then cnt := cnt + 1; els := Elements(H);
  if ForAny(els, x -> ForAny(els, y -> ForAny(els, z -> Comm(x*y,z) <> Comm(x,z)*Comm(y,z) or Comm(x,y*z) <> Comm(x,y)*Comm(x,z)))) then f[1] := f[1] + 1; fi;
  if ForAny(els, x -> ForAny(els, y -> ForAny([-3..6], m -> Comm(x^m,y) <> Comm(x,y)^m or Comm(x,y^m) <> Comm(x,y)^m or (x*y)^m <> x^m*y^m*Comm(y,x)^(m*(m-1)/2)))) then f[2] := f[2] + 1; fi;
  e := Expo(DerivedSubgroup(H));
  if ForAny([0..12], m -> EndoN(H, m) <> ((m*(m-1)/2) mod e = 0)) then f[3] := f[3] + 1; fi;
  if ForAny([1..12], m -> ForAll(els, x -> x^m in Centre(H)) <> ForAll(Elements(DerivedSubgroup(H)), g -> g^m = One(H))) then f[4] := f[4] + 1; fi;
fi; od; od;
P("grp.nilpotent.class-two-identities / power-map-in-class-two / class-two-commutator-pairing(5): class<=2 groups of order <=32: ", cnt, " failures [identity 1, identities 2-3 (n=-3..6), power map n=0..12, part 5 n=1..12] ", f{[1..4]});
f := [0,0,0]; cnt := 0;
for n in [1..100] do for H in AllSmallGroups(n) do if Cls(H) = 2 and IsCyclic(DerivedSubgroup(H)) then cnt := cnt + 1;
  ai := Collected(Concatenation(List(AbelianInvariants(H/Centre(H)), q -> List(Collected(Factors(q)), t -> t[1]^t[2]))));
  if not IsSquareInt(Index(H, Centre(H))) then f[1] := f[1] + 1; fi;
  if ForAny(ai, t -> t[2] mod 2 = 1) then f[2] := f[2] + 1; fi;
  if n <= 32 and ForAny(MaxAbelian(H), M -> not IsSubgroup(M, Centre(H)) or Index(H, Centre(H)) <> Index(M, Centre(H))^2) then f[3] := f[3] + 1; fi;
fi; od; od;
P("grp.nilpotent.centre-index-square class-2 groups with G' cyclic, order <=100: ", cnt, " failures [square index, even multiplicities, (order<=32) max abelian M >= Z with [G:Z]=[M:Z]^2] ", f);
TT("07e");
# ---- reset of the shared small groups before the next lesson ----
S4 := SymmetricGroup(4);; S3 := SymmetricGroup(3);; A4 := AlternatingGroup(4);; A3 := AlternatingGroup(3);; V4 := Group((1,2)(3,4),(1,3)(2,4));;
D4 := Dn(4);; r := D4.r;; s := D4.s;; G := D4.G;; Q8 := QuaternionGroup(IsPermGroup, 8);;
D8 := Dn(8);; r8 := D8.r;; s8 := D8.s;; D6 := Dn(6);; r6 := D6.r;; s6 := D6.s;;
C2D4 := DirectProduct(CyclicGroup(IsPermGroup,2), G);; C := n -> CyclicGroup(IsPermGroup, n);;
SD16 := SemiD(4);; Q16 := GQ(4);; SL23 := SL(2,3);;
ELS4 := Elements(S4);;
Print("==== 08-stability-groups ====\n"); T0 := Runtime();;
StabG := function(G, chain) local A;   # automorphisms with x^-1 a(x) in chain[i+1] for all x in chain[i]
  A := AutomorphismGroup(G);
  return Filtered(Elements(A), a -> ForAll([1..Length(chain)-1], i -> ForAll(Elements(chain[i]), x -> x^-1 * Image(a, x) in chain[i+1]))); end;;
StabSub := function(G, chain) local S; S := StabG(G, chain); return Group(Concatenation(S, [IdentityMapping(G)])); end;;
AutC := G -> Filtered(Elements(AutomorphismGroup(G)), a -> ForAll(GeneratorsOfGroup(G), x -> x^-1 * Image(a, x) in Centre(G)));;
InnSet := G -> Set(List(Elements(G), g -> ConjugatorAutomorphism(G, g)));;
NHom := function(A, B) local a, b; a := AbelianInvariants(A); b := AbelianInvariants(B); return Product(List(a, x -> Product(List(b, y -> Gcd(x, y))))); end;;
# simpler, explicit: g stabilises W_0 > ... with W_i = <e_1..e_{m_i}> iff for e_j in W_i \ W_{i+1}: g e_j - e_j in W_{i+1}
FlagStab := function(n, p, ms) local F, I;
  F := GF(p); I := IdentityMat(n, F);
  return Filtered(Elements(GL(n, p)), g -> ForAll([1..Length(ms)-1], i -> ForAll([ms[i+1]+1..ms[i]], j -> ForAll([ms[i+1]+1..n], r -> IsZero((g*I[j] - I[j])[r]))))); end;;
# pair, case 1 and eg-stability-group-of-a-flag
for np in [[2,2],[3,2],[4,2],[2,3],[3,3]] do n := np[1]; p := np[2];
  S := FlagStab(n, p, Reversed([0..n]));
  P("grp.nilpotent.eg-stability-group-of-a-flag / pair n=", n, " p=", p, ": |St| ", Length(S), " = p^(n(n-1)/2) ", Length(S) = p^(n*(n-1)/2), " = upper unitriangular ", Set(S) = Set(Elements(UT(n,p))) or n = 1, " class ", Cls(Group(S)));
od;
TT("08a");
D4p := Dn(4);; r4 := D4p.r;; s4p := D4p.s;; D4g := D4p.G;; Zd := Centre(D4g);;
St2 := StabG(D4g, [D4g, Zd, TrivialSubgroup(D4g)]);;
P("grp.nilpotent.pair-unitriangular-and-inner-d4 D4 > Z > 1: |St| ", Length(St2), " = Inn(D4) ", Set(St2) = InnSet(D4g), " abelian ", IsAbelian(Group(St2)), " images of (r,s): ", Set(List(St2, a -> [Image(a, r4) = r4, Image(a, s4p) = s4p])),
  " c_r(s) = r^2 s ", LP(r4, s4p, r4^-1) = LP(r4^2, s4p), " Inn(D4) id ", IdGroup(Group(St2)));
# eg-two-step-stability-groups
CrossedCount := function(G, N) local reps, maps, act, cnt, d, ok, i, j, k, idx;
  reps := List(RightCosets(G, N), Representative);
  idx := g -> PositionProperty(reps, x -> g * x^-1 in N);   # right coset N g
  cnt := 0;
  for d in Tuples(Elements(Centre(N)), Length(reps)) do
    ok := ForAll([1..Length(reps)], i -> ForAll([1..Length(reps)], j -> d[idx(reps[i]*reps[j])] = d[i] * (reps[i] * d[j] * reps[i]^-1)));
    if ok then cnt := cnt + 1; fi; od;
  return cnt; end;;
StA4 := StabG(A4, [A4, V4, TrivialSubgroup(A4)]);;
P("grp.nilpotent.eg-two-step-stability-groups D4>Z>1: |St| ", Length(St2), " |Hom(D4/Z,Z)| ", NHom(D4g/Zd, Zd), "; A4>V4>1: |St| ", Length(StA4), " = inner by V4 ", Set(StA4) = Set(List(Elements(V4), v -> ConjugatorAutomorphism(A4, v))),
  " #maps ", Size(V4)^3, " #crossed homs ", CrossedCount(A4, V4), " |Hom(C3,V4)| ", NHom(CyclicGroup(3), V4));
# eg-central-automorphisms-of-small-groups
Q8g := GQ(3);;
P("grp.nilpotent.eg-central-automorphisms-of-small-groups |Aut_c|, = Inn, |Hom(G/G',Z)|: D4 ", [Length(AutC(D4g)), Set(AutC(D4g)) = InnSet(D4g), NHom(D4g/DerivedSubgroup(D4g), Centre(D4g))],
  " Q8 ", [Length(AutC(Q8g.G)), Set(AutC(Q8g.G)) = InnSet(Q8g.G), NHom(Q8g.G/DerivedSubgroup(Q8g.G), Centre(Q8g.G))],
  "; C2xC2, C3xC3: |Aut_c| ", [Length(AutC(Group((1,2),(3,4)))), Length(AutC(Group((1,2,3),(4,5,6))))], " |Hom(G,G)| ", [NHom(Group((1,2),(3,4)), Group((1,2),(3,4))), NHom(Group((1,2,3),(4,5,6)), Group((1,2,3),(4,5,6)))],
  " #f in M2(Fp) with 1+f invertible ", List([2,3], p -> Number(Elements(FullMatrixAlgebra(GF(p), 2)), f -> not IsZero(Determinant(f + One(f))))),
  "; S3: |Aut| ", Size(AutomorphismGroup(S3)), " all inner ", Size(InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(S3))), " |Aut_c| ", Length(AutC(S3)));
# eg-q8-on-its-frattini-quotient
Qa := Q8g.a;; Qx := Q8g.x;; QG := Q8g.G;;
tau := GroupHomomorphismByImages(QG, QG, [Qa, Qx], [Qx, Qa*Qx]);;
AQ := AutomorphismGroup(QG);; PhiQ := FrattiniSubgroup(QG);;
KQ := Filtered(Elements(AQ), a -> ForAll([Qa, Qx], x -> x^-1 * Image(a, x) in PhiQ));;
P("grp.nilpotent.eg-q8-on-its-frattini-quotient Phi = Z ", PhiQ = Centre(QG), " tau bijective ", IsBijective(tau), " order ", Order(tau), " tau(k)=i ", Image(tau, Qa*Qx) = Qa, " tau(-1)=-1 ", Image(tau, Qa^2) = Qa^2,
  " |Aut| ", Size(AQ), " |K| ", Length(KQ), " K = Inn ", Set(KQ) = InnSet(QG), " image order ", Size(AQ) / Length(KQ), " swap i<->j automorphism ", IsBijective(GroupHomomorphismByImages(QG, QG, [Qa, Qx], [Qx, Qa])));
# eg-aut-of-c2-x-c4 (additive model on Z/4 x Z/2)
C42 := Group((1,2,3,4), (5,6));; xg := (1,2,3,4);; yg := (5,6);;
A42 := AutomorphismGroup(C42);; Om := Group(xg^2, yg);; Ph := FrattiniSubgroup(C42);;
P("grp.nilpotent.eg-aut-of-c2-x-c4 |Aut| ", Size(A42), " abelian ", IsAbelian(A42), " class ", Cls(PermImg(A42)), " Omega,Phi orders ", [Size(Om), Size(Ph)], " Phi = <2x> ", Ph = Group(xg^2),
  " all automorphisms stabilise G>Omega>Phi>1: ", Length(StabG(C42, [C42, Om, Ph, TrivialSubgroup(C42)])) = Size(A42),
  " ab(x)=x+y, ba(x)=3x+y: ", [ (function() local a, b; a := GroupHomomorphismByImages(C42, C42, [xg, yg], [xg*yg, yg]); b := GroupHomomorphismByImages(C42, C42, [xg, yg], [xg, yg*xg^2]);
     return [Image(b*a, xg) = xg*yg, Image(a*b, xg) = xg^3*yg]; end)() ]);   # GAP b*a = apply b then a = lesson ab
TT("08b");
# false statements
C4g := Group((1,2,3,4));; inv4 := GroupHomomorphismByImages(C4g, C4g, [(1,2,3,4)], [(1,4,3,2)]);;
V2 := Group((1,2),(3,4));; tr := GroupHomomorphismByImages(V2, V2, [(1,2),(3,4)], [(1,2),(1,2)(3,4)]);;   # (u,v) -> (u+v, v), u=(1,2), v=(3,4)
P("grp.nilpotent.false-trivial-on-n-and-quotient-is-trivial C4 inversion: fixes x^2 ", Image(inv4, (1,3)(2,4)) = (1,3)(2,4), " in St(C4>C2>1) ", inv4 in StabG(C4g, [C4g, Group((1,3)(2,4)), TrivialSubgroup(C4g)]),
  "; C2xC2 map in St(G > C2x0 > 0) ", tr in StabG(V2, [V2, Group((1,2)), TrivialSubgroup(V2)]), " not identity ", Image(tr, (3,4)) <> (3,4), " bijective ", IsBijective(tr));
P("grp.nilpotent.false-trivial-on-centre-coprime tau fixes Z(Q8) elementwise ", ForAll(Elements(Centre(QG)), z -> Image(tau, z) = z), " order ", Order(tau), " stabilises Q8>Z>1 ", tau in StabG(QG, [QG, Centre(QG), TrivialSubgroup(QG)]));
E3 := Group((1,2),(3,4),(5,6));; e1v := (1,2);;
Bp := Filtered(Elements(AutomorphismGroup(E3)), a -> Image(a, e1v) = e1v);;
P("grp.nilpotent.false-series-preserving-is-nilpotent Aut(C2xC2) ", IdGroup(AutomorphismGroup(V2)), " nilpotent ", IsNilpotentGroup(AutomorphismGroup(V2)), "; C2^3 > <e1> > 0 preserving: order ", Length(Bp), " nilpotent ", IsNilpotentGroup(Group(Bp)), " id ", IdGroup(Group(Bp)));
U32 := UT(3,2);;
P("grp.nilpotent.false-stability-group-abelian U3(F2): order ", Size(U32), " abelian ", IsAbelian(U32), " #order4 ", Number(Elements(U32), g -> Order(g) = 4), " #order2 ", NInv(U32), " id ", IdGroup(U32), " (D4 = [8,3]) A2 = 1+cE13 = G' ",
  DerivedSubgroup(U32) = Group(IdentityMat(3, GF(2)) + [[0,0,1],[0,0,0],[0,0,0]]*Z(2)^0));
P("grp.nilpotent.false-trivial-on-frattini-quotient C4 inversion in K: ", ForAll([(1,2,3,4)], x -> x^-1 * Image(inv4, x) in FrattiniSubgroup(C4g)), "; inner automorphisms of D4 in K: ",
  ForAll(InnSet(D4g), a -> ForAll([r4, s4p], x -> x^-1 * Image(a, x) in FrattiniSubgroup(D4g))));
StS3 := StabG(S3, [S3, A3, TrivialSubgroup(S3)]);;
P("grp.nilpotent.false-two-steps-are-homomorphisms S3>A3>1: |St| ", Length(StS3), " = inner by A3 ", Set(StS3) = Set(List(Elements(A3), v -> ConjugatorAutomorphism(S3, v))), " |Hom(C2,C3)| ", NHom(CyclicGroup(2), CyclicGroup(3)), " #crossed homs ", CrossedCount(S3, A3));
P("grp.nilpotent.false-central-automorphisms-homomorphic-to-hom C3: inversion central, f_a(g) = g^-1 a(g) = g: ", ForAll([0..2], g -> ((-g) - g) mod 3 = g mod 3));
# Ex 1
C2C2 := Group((1,2),(3,4));;
ex1 := [[C4g, [C4g, Group((1,3)(2,4)), TrivialSubgroup(C4g)]], [C2C2, [C2C2, Group((1,2)), TrivialSubgroup(C2C2)]], [C42, [C42, Om, TrivialSubgroup(C42)]],
        [D4g, [D4g, Group(r4), Zd, TrivialSubgroup(D4g)]], [QG, [QG, Centre(QG), TrivialSubgroup(QG)]]];;
P("x.grp.nilpotent.stability-groups.01 (a)-(e) [order, id]: ", List(ex1, t -> [Length(StabG(t[1], t[2])), IdGroup(StabSub(t[1], t[2]))]), " (d) St = Aut(D4) ", Length(StabG(D4g, ex1[4][2])) = Size(AutomorphismGroup(D4g)));
# Ex 2
H3 := PermImg(UT(3,3));;
St3 := StabG(H3, [H3, DerivedSubgroup(H3), TrivialSubgroup(H3)]);;
P("x.grp.nilpotent.stability-groups.02 |St(H>H'>1)| ", Length(St3), " inner ", Number(St3, a -> IsInnerAutomorphism(a)), " |Inn| ", Size(H3)/Size(Centre(H3)), " H' = Z ", DerivedSubgroup(H3) = Centre(H3));
# Ex 3
C11 := CyclicGroup(IsPermGroup, 11);; g11 := GeneratorsOfGroup(C11)[1];;
P("x.grp.nilpotent.stability-groups.03 (b) x->x^3 on C11 has order ", Order(GroupHomomorphismByImages(C11, C11, [g11], [g11^3])), " OrderMod(3,11) ", OrderMod(3,11), " (d) Aut(C2xC2) abelian ", IsAbelian(AutomorphismGroup(C2C2)));
TT("08c");
# Ex 4
StD4N := StabG(D4g, [D4g, Group(r4), TrivialSubgroup(D4g)]);;
P("x.grp.nilpotent.stability-groups.04 |St(D4>N>1)| ", Length(StD4N), " images of s are r^k s: ", Set(List(StD4N, a -> First([0..3], k -> Image(a, s4p) = LP(r4^k, s4p)))), " fix r ", ForAll(StD4N, a -> Image(a, r4) = r4),
  " cyclic ", IsCyclic(Group(StD4N)), " |Hom(C2,C4)| ", NHom(CyclicGroup(2), CyclicGroup(4)), " #crossed ", CrossedCount(D4g, Group(r4)));
# Ex 6
CentNotInner := G -> ForAny(AutC(G), a -> not IsInnerAutomorphism(a));;
f := [];
for n in [1..16] do for H in AllSmallGroups(n) do if not IsAbelian(H) and CentNotInner(PermImg(H)) then Add(f, IdGroup(H)); fi; od; od;
D6p := Dn(6);; r6p := D6p.r;; s6p := D6p.s;;
beta := GroupHomomorphismByImages(D6p.G, D6p.G, [r6p, s6p], [r6p, LP(r6p^3, s6p)]);;
D3r := Dic(3);; tdic := GroupHomomorphismByImages(D3r.G, D3r.G, [D3r.a^2, D3r.x], [D3r.a^2, D3r.x^-1]);;
P("x.grp.nilpotent.stability-groups.06 non-abelian groups of order <=16 with a central non-inner automorphism: ", f, "; D6 beta: bijective ", IsBijective(beta), " central ", beta in AutC(D6p.G), " inner ", IsInnerAutomorphism(beta),
  "; Dic3 c->c, t->t^-1: bijective ", tdic <> fail and IsBijective(tdic), " central ", tdic in AutC(D3r.G), " inner ", IsInnerAutomorphism(tdic), " |Z(A4)| ", Size(Centre(A4)));
# Ex 7
ex7 := [C(8), DirectProduct(C(4), C(2)), Group((1,2),(3,4),(5,6)), D4g, QG, DirectProduct(C(8), C(2))];;
P("x.grp.nilpotent.stability-groups.07 [d, |Aut|, bound, |K|, |image|]: ", List(ex7, function(Pg) local n, d, Au, K, Ph;
    n := Length(Factors(Size(Pg))); Ph := FrattiniSubgroup(Pg); d := Length(Factors(Index(Pg, Ph))); Au := AutomorphismGroup(Pg);
    K := Filtered(Elements(Au), a -> ForAll(GeneratorsOfGroup(Pg), x -> x^-1 * Image(a, x) in Ph));
    return [d, Size(Au), 2^(d*(n-d)) * Size(GL(d,2)), Length(K), Size(Au)/Length(K)]; end));
# Ex 9 (b): block unitriangular order p^(sum_{k<i} d_k d_i), chains of coordinate subspaces in F_p^m
for t in [[2, [3,1,0]], [2, [3,2,0]], [2, [4,2,0]], [2, [4,3,1,0]], [3, [3,1,0]], [2, [4,2,1,0]]] do p := t[1]; ms := t[2]; m := ms[1];
  ds := List([1..Length(ms)-1], i -> ms[i] - ms[i+1]);
  P("x.grp.nilpotent.stability-groups.09 p=", p, " dims ", ms, ": |St| ", Length(FlagStab(m, p, ms)), " formula ", p^Sum(Combinations([1..Length(ds)], 2), c -> ds[c[1]]*ds[c[2]]));
od;
TT("08d");
# Ex 11 (c)
G21 := FP2(function(x, y) return [x^7, y^3, y*x*y^-1*x^-2]; end);;
al := GroupHomomorphismByImages(G21.G, G21.G, [G21.a, G21.x], [G21.a^-1, G21.x]);;
P("x.grp.nilpotent.stability-groups.11 (c) |G| ", Size(G21.G), " id ", IdGroup(G21.G), " [x,y] = x^3 ", Comm(G21.a, G21.x) = G21.a^3, " G' = <x> ", DerivedSubgroup(G21.G) = Group(G21.a), " alpha automorphism ", al <> fail and IsBijective(al),
  " order ", Order(al), " identity on G/G' ", ForAll(GeneratorsOfGroup(G21.G), g -> g^-1 * Image(al, g) in DerivedSubgroup(G21.G)), " gamma3 = gamma2 ", Gi(G21.G, 3) = Gi(G21.G, 2));
# sweeps: theorems on stability groups, coprime theorem, Ex 11(b), central automorphisms
f := [0,0,0,0,0,0]; cnt := 0;
for n in [2..32] do for H in AllSmallGroups(n) do Hp := PermImg(H); Au := AutomorphismGroup(Hp);
  if Size(Au) <= 400 then cnt := cnt + 1; LC := Gams(Hp, 7); m := PositionProperty(LC, IsTrivial);
    if m <> fail then ch := LC{[1..m]}; S := StabG(Hp, ch); SG := Group(Concatenation(S, [IdentityMapping(Hp)]));
      if Size(SG) <> Length(S) then f[1] := f[1] + 1; fi;                                         # St is a subgroup
      if not IsNilpotentGroup(SG) or (m > 1 and Length(S) > 1 and NilpotencyClassOfGroup(SG) > m - 2) then f[2] := f[2] + 1; fi;   # class <= n-1, n = m-1 steps
      if not ForAll(Set(Factors(Length(S))), p -> Length(S) = 1 or n mod p = 0) then f[3] := f[3] + 1; fi;
      if ForAny(Elements(Au), b -> ForAny(S, a -> not b^-1 * a * b in S)) then f[4] := f[4] + 1; fi;     # normal in Aut (lower central terms are characteristic)
      K11 := Filtered(Elements(Au), a -> ForAll(GeneratorsOfGroup(Hp), x -> x^-1 * Image(a, x) in DerivedSubgroup(Hp)));
      if ForAny(K11, a -> ForAny(Set(Factors(Order(a))), p -> Order(a) > 1 and n mod p <> 0)) then f[5] := f[5] + 1; fi;
    fi;
    Ac := AutC(Hp);
    if Set(Ac) <> Set(Filtered(Elements(Au), a -> ForAll(InnSet(Hp), c -> a*c = c*a))) or Length(Ac) > NHom(Hp/DerivedSubgroup(Hp), Centre(Hp)) then f[6] := f[6] + 1; fi;
  fi; od; od;
P("grp.nilpotent.stability-group-nilpotent / stability-group-coprime / central-automorphisms sweep over the nilpotent groups (and the others for Aut_c) of order <=32 with |Aut| <= 400 (", cnt, " groups), chain = lower central series: failures [subgroup, class <= steps-1, primes of |St| divide |G|, normal in Aut, Ex 11(b), Aut_c = C(Inn) and |Aut_c| <= |Hom(G/G',Z)|] ", f);
# Ex 13: Sylow p-subgroups of GL(n,p)
P("x.grp.nilpotent.stability-groups.13 Sylow p of GL(n,p), (n,p) in (2,2),(3,2),(4,2),(2,3),(3,3),(2,5): [order, p^(n(n-1)/2), class] ",
  List([[2,2],[3,2],[4,2],[2,3],[3,3],[2,5]], t -> [Size(SylowSubgroup(GL(t[1],t[2]), t[2])), t[2]^(t[1]*(t[1]-1)/2), Cls(SylowSubgroup(GL(t[1],t[2]), t[2]))]));
# Ex 14
P("x.grp.nilpotent.stability-groups.14 |Aut(C_2^a x C_2^b)| for (a,b) = (1,2),(1,3),(2,3),(1,4),(2,4): ", List([[1,2],[1,3],[2,3],[1,4],[2,4]], t -> Size(AutomorphismGroup(AbelianGroup([2^t[1], 2^t[2]])))),
  " 2-groups: ", List([[1,2],[1,3],[2,3],[1,4],[2,4]], t -> IsPrimePowerInt(Size(AutomorphismGroup(AbelianGroup([2^t[1], 2^t[2]]))))), "; a=b=1,2,3: [|Aut|, 3 divides] ",
  List([1,2,3], a -> [Size(AutomorphismGroup(AbelianGroup([2^a, 2^a]))), Size(AutomorphismGroup(AbelianGroup([2^a, 2^a]))) mod 3 = 0]),
  " matrix [[0,-1],[1,-1]] order mod 2^a (a=1..4): ", List([1..4], a -> Order([[0,-1],[1,-1]] * ZmodnZObj(1, 2^a))));
# Ex 15
P("x.grp.nilpotent.stability-groups.15 (c) -I and diag(1,-1) are = I mod 2 with order 2: ", [Order(-IdentityMat(2)), Order([[1,0],[0,-1]])], " |GL(2,3)| ", Size(GL(2,3)));
# comparison after Proof B of the coprime theorem (priority (d)): U4(F3), a = 1 + N with N e_j = e_(j-1)
Nm := NullMat(4, 4, GF(3));; for j in [2..4] do Nm[j-1][j] := One(GF(3)); od;
am := IdentityMat(4, GF(3)) + Nm;; e4v := [0,0,0,1]*One(GF(3));;
P("grp.nilpotent.stability-group-coprime.proof-fixed-points-in-each-coset comparison: z = a(e4) - e4 = e3 ", am*e4v - e4v = [0,0,1,0]*One(GF(3)), " a^2(e4) = e4 + 2e3 + e2 ", am^2*e4v = [0,1,2,1]*One(GF(3)), " <> e4 + 2e3 ", am^2*e4v <> [0,0,2,1]*One(GF(3)));
TT("08e");
