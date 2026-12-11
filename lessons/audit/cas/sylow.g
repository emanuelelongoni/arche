SizeScreen([4000, 40]);
# sylow.g -- GAP 4.12 checks of the concrete claims in lessons/groups/sylow/*.md
# Run: timeout 900 gap -q sylow.g < /dev/null
# Each line prints a unit id (or a short tag) and the value GAP computed.
# The values are compared with the lesson text by hand (see sylow-findings.md).
# Conventions (README.md): lesson D_n has order 2n = DihedralGroup(2*n);
# lesson products of permutations compose right to left, so the lesson's xy is GAP y*x (LP);
# the lesson's g x g^-1 is computed as LP(LP(g,x),g^-1) (LConj).

P := function(arg) CallFuncList(Print, arg); Print("\n"); end;
LP := function(x, y) return y * x; end;            # lesson product x y (apply y first)
# lesson g x g^-1 = LP(LP(g,x),g^-1) = GAP g^-1*x*g = x^g. (For permutations the reversal of
# composition and GAP's x^g = g^-1 x g combine; the abstract dihedral relations are symmetric
# under reversal, so LP is used for all products.)
LConj := function(g, x) return LP(LP(g, x), g^-1); end;
T0 := Runtime();

# number of Sylow p-subgroups (p not dividing |G| gives 1)
np := function(G, p) return Index(G, Normalizer(G, SylowSubgroup(G, p))); end;
SylAll := function(G, p) return AsList(ConjugacyClassSubgroups(G, SylowSubgroup(G, p))); end;
IsPGrp := function(H, p) return Size(H) = 1 or (IsPrimePowerInt(Size(H)) and SmallestRootInt(Size(H)) = p); end;
IsPElt := function(x, p) return Order(x) = 1 or (IsPrimePowerInt(Order(x)) and SmallestRootInt(Order(x)) = p); end;
# maximal p-subgroups by inclusion, from the full subgroup lattice (independent of Sylow's theorems)
MaxPSubs := function(G, p) local L;
  L := Filtered(AllSubgroups(G), H -> IsPGrp(H, p));
  return Filtered(L, H -> not ForAny(L, K -> Size(K) > Size(H) and IsSubgroup(K, H))); end;
PrimesOf := n -> Set(Factors(n));
AllNp := G -> List(PrimesOf(Size(G)), p -> [p, np(G, p)]);
OrdersOfMaxP := function(G, p) return Collected(List(MaxPSubs(G, p), Size)); end;
Dih := k -> DihedralGroup(IsPermGroup, 2*k);   # lesson D_k, order 2k
# r and s in Dih(k): r = rotation of order k, s a reflection
DihRS := function(D) local k, r, s; k := Size(D)/2;
  r := First(AsList(D), x -> Order(x) = k and (k > 2 or not IsCentral(D, Subgroup(D,[x]))));
  if k = 2 then r := GeneratorsOfGroup(D)[1]; fi;
  s := First(AsList(D), x -> Order(x) = 2 and not x in Subgroup(D, [r]));
  return [r, s]; end;

P("==== 01-sylow-subgroups ====");
S3 := SymmetricGroup(3); A4 := AlternatingGroup(4); S4 := SymmetricGroup(4); S5 := SymmetricGroup(5);
P("pair-s3-and-a4 S3 p=2 maximal 2-subgroups [order,count]: ", OrdersOfMaxP(S3, 2), " normal? ", List(MaxPSubs(S3,2), H -> IsNormal(S3,H)));
P("pair-s3-and-a4 S3 p=3: ", OrdersOfMaxP(S3, 3), " normal? ", List(MaxPSubs(S3,3), H -> IsNormal(S3,H)));
P("pair-s3-and-a4 A4 p=2: ", OrdersOfMaxP(A4, 2), " normal? ", List(MaxPSubs(A4,2), H -> IsNormal(A4,H)));
P("pair-s3-and-a4 A4 p=3: ", OrdersOfMaxP(A4, 3), " normal? ", List(MaxPSubs(A4,3), H -> IsNormal(A4,H)));
P("pair-s3-and-a4 A4 element orders: ", Collected(List(A4, Order)));
P("pair (13)(12)(13)^-1 = ", LConj((1,3), (1,2)), " (claim (2,3))");
P("eg-s3-and-a4 O2(S3), O3(S3), O2(A4), O3(A4) sizes: ", [Size(PCore(S3,2)), Size(PCore(S3,3)), Size(PCore(A4,2)), Size(PCore(A4,3))], " (claim 1,3,4,1)");
H := Group((1,2)); a := (1,3);
P("false-p-elements-generate: <(12),(13)> size ", Size(Group((1,2),(1,3))), "; (12)(13) lesson product = ", LP((1,2),(1,3)), " (claim (1,3,2)); H<a> = ", Set(List(Cartesian(AsList(H), AsList(Group(a))), x -> LP(x[1], x[2]))), " size ", Size(Set(List(Cartesian(AsList(H), AsList(Group(a))), x -> LP(x[1], x[2])))));
# smallest witness: G with p-subgroup H and p-element a such that <H,a> not a p-group
GenWitness := function(G, p) local Hs, E;
  Hs := Filtered(AllSubgroups(G), K -> IsPGrp(K, p));
  E := Filtered(AsList(G), x -> IsPElt(x, p));
  return ForAny(Hs, K -> ForAny(E, x -> not IsPGrp(ClosureGroup(K, x), p))); end;
for pp in [2, 3] do
  res := [];
  for n in [1..12] do for i in [1..NrSmallGroups(n)] do
    if GenWitness(SmallGroup(n,i), pp) then Add(res, [n, i, StructureDescription(SmallGroup(n,i))]); fi; od; od;
  P("false-p-elements-generate / Ex 8: p=", pp, " groups of order <=12 with a witness: ", res);
od;
C4 := CyclicGroup(IsPermGroup,4); g := C4.1; N := Subgroup(C4,[g^2]);
P("false-normal-p-subgroup: C4, N=<g^2>: g in N? ", g in N, " index ", Index(C4, N), " N normal ", IsNormal(C4,N));
ab := Filtered(AllSubgroups(S3), IsAbelian);
P("false-maximal-means-largest: maximal abelian subgroups of S3, orders: ", Collected(List(Filtered(ab, H -> not ForAny(ab, K -> Size(K) > Size(H) and IsSubgroup(K,H))), Size)));
C12 := CyclicGroup(IsPermGroup, 12);
P("Ex 1 C12: p-subgroup orders p=2 ", List(Filtered(AllSubgroups(C12), H -> IsPGrp(H,2)), Size), " p=3 ", List(Filtered(AllSubgroups(C12), H -> IsPGrp(H,3)), Size), " p=5 ", List(Filtered(AllSubgroups(C12), H -> IsPGrp(H,5)), Size), "; n_2,n_3,n_5 = ", [np(C12,2), np(C12,3), np(C12,5)]);
P("Ex 2 n3(S4), n3(S5), n5(S5) = ", [np(S4,3), np(S5,3), np(S5,5)], " (claim 4,10,6); #3-cycles S4,S5 ", [Number(S4, x -> Order(x)=3), Number(S5, x -> Order(x)=3)], " #5-cycles ", Number(S5, x -> Order(x)=5));
P("Ex 2 maximal 3-subgroups of S4 (lattice) ", OrdersOfMaxP(S4,3), "; of S5 p=3 ", OrdersOfMaxP(S5,3), " p=5 ", OrdersOfMaxP(S5,5));
Q8 := QuaternionGroup(8);
P("Ex 3(b) Q8 abelian? ", IsAbelian(Q8), " n_p: ", AllNp(Q8), "; D4 n_p ", AllNp(Dih(4)));
res := [];
for n in [1..8] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  if not IsAbelian(G) and ForAll(PrimesOf(Maximum(n,2)), p -> np(G,p) = 1) then Add(res, [n,i,StructureDescription(G)]); fi; od; od;
P("Ex 3(b) non-abelian groups of order <=8 with all n_p=1: ", res, " (claim smallest order 8)");
res := [];
for n in [1..8] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  if 4 mod Exponent(G) = 0 and 4 mod n <> 0 then Add(res, [n,i,StructureDescription(G)]); fi; od; od;
P("Ex 4(b) groups of order <=8 with exponent | 4 and order not | 4: ", res);
D6 := Dih(6); rs := DihRS(D6); r := rs[1]; s := rs[2];
P("Ex 5 D6: n2, n3 = ", [np(D6,2), np(D6,3)], "; Sylow 2 sizes ", List(SylAll(D6,2), Size), " each contains r^3? ", List(SylAll(D6,2), K -> r^3 in K), "; Syl3 = <r^2>? ", SylowSubgroup(D6,3) = Subgroup(D6,[r^2]), "; elements of order 4: ", Number(D6, x -> Order(x)=4), "; maximal 2-subgroups (lattice) ", OrdersOfMaxP(D6,2), "; intersection of Syl2 = <r^3>? ", Intersection(SylAll(D6,2)) = Subgroup(D6,[r^3]));
res := [];
for n in [1..8] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for p in PrimesOf(Maximum(n,2)) do
    if np(G,p) = 1 and ForAny(AllSubgroups(G), K -> IsPGrp(K,p) and not IsNormal(G,K)) then Add(res, [n,i,p,StructureDescription(G)]); fi; od; od; od;
P("Ex 6 groups of order <=8 with n_p=1 and a non-normal p-subgroup: ", res, " (claim smallest 8, D4)");
D4 := Dih(4); rs := DihRS(D4);
P("Ex 6 D4: r s r^-1 = r^2 s? ", LConj(rs[1], rs[2]) = LP(rs[1]^2, rs[2]), "; <s> normal? ", IsNormal(D4, Subgroup(D4,[rs[2]])));
P("Ex 7(a) Syl2(A3) = {e}, maximal 2-subgroups of S3 orders ", OrdersOfMaxP(S3,2));
P("Ex 8 A4: <(123),(124)> = A4? ", Group((1,2,3),(1,2,4)) = A4);
P("Ex 11 (13)(12) = ", LP((1,3),(1,2)), " (claim (1,2,3)); (123)(123) = ", LP((1,2,3),(1,2,3)), " (claim (1,3,2)); (13)P = ", Set([(1,3), LP((1,3),(1,2))]));
P("Ex 12 (123)(12)(34)(123)^-1 = ", LConj((1,2,3), (1,2)(3,4)), " (claim (2,3)(1,4)); <(12)(34)> normal in A4? ", IsNormal(A4, Group((1,2)(3,4))));
P("Ex 14 Syl3(A4) = Syl3(S4)? ", Set(SylAll(A4,3)) = Set(SylAll(S4,3)));
P("Ex 15 S3 2-elements: ", Number(S3, x -> IsPElt(x,2)));
res := [];
for k in [2..60] do
  a2 := 0; m := k; while m mod 2 = 0 do m := m/2; a2 := a2+1; od;
  D := Dih(k); O := PCore(D, 2);
  if m = 1 then ok := Size(O) = 2*k; else ok := Size(O) = 2^a2 and IsSubgroup(Subgroup(D,[DihRS(D)[1]]), O); fi;
  oddok := ForAll(Filtered(PrimesOf(2*k), p -> p > 2), p -> np(D,p) = 1);
  if not (ok and oddok) then Add(res, k); fi;
od;
P("Ex 17 O2(D_k) formula and n_p(D_k)=1 for odd p, k=2..60: failures ", res);
P("Ex 17 O2(D3),O2(D4),O2(D5),O2(D6) sizes ", List([3,4,5,6], k -> Size(PCore(Dih(k),2))), " (claim 1,8,1,2)");
res := 0; cnt := 0;
for n in [1..40] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for p in PrimesOf(Maximum(n,2)) do
    if Size(PCore(G/PCore(G,p), p)) <> 1 then res := res+1; fi;
    for N in NormalSubgroups(G) do cnt := cnt+1;
      if PCore(N,p) <> Intersection(PCore(G,p), N) then res := res+1; fi; od; od; od; od;
P("Ex 18 sweep orders 1..40: O_p(N)=O_p(G)/\\N and O_p(G/O_p(G))=1, ", cnt, " (G,N,p) cases, failures ", res);
res := 0;
for n in [1..100] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  if ForAll(PrimesOf(Maximum(n,2)), p -> np(G,p) = 1) <> IsNilpotentGroup(G) then res := res+1; fi; od; od;
P("Ex 19 sweep orders 1..100: (all n_p=1) <=> nilpotent (= direct product of Sylows), failures ", res);

P("==== 02-existence ====");
# lesson left translation g.S = {g s}; with lesson products g s = GAP s*g, this is GAP's
# right multiplication of a set, a right action, so GAP's Orbits can be used.
LTrans := function(S, g) return Set(List(S, s -> LP(g, s))); end;
OrbitSizesOnSubsets := function(G, k) local O;
  O := Orbits(G, Combinations(AsSSortedList(G), k), LTrans);
  return Collected(List(O, Length)); end;
StabOrdersOnSubsets := function(G, k) local O;
  O := Orbits(G, Combinations(AsSSortedList(G), k), LTrans);
  return Collected(List(O, o -> [Length(o), Size(Stabilizer(G, o[1], LTrans))])); end;
C6 := CyclicGroup(IsPermGroup, 6);
P("pair-subsets: S3 size 3 [orbit size, stabiliser order]: ", StabOrdersOnSubsets(S3, 3), " (claim 2 + 6+6+6, stab A3 on the 2-orbit); C6 size 2: ", StabOrdersOnSubsets(C6, 2), " (claim 3 + 6+6)");
P("pair-subsets: stabiliser of A3 in S3 = A3? ", Stabilizer(S3, AsSSortedList(AlternatingGroup(3)), LTrans) = AlternatingGroup(3), "; C(20 mod 3, 15 mod 2) = ", [Binomial(6,3) mod 3, Binomial(6,2) mod 2]);
res := [];
for p in [2,3,5,7] do for n in [0..4] do for m in [1..25] do for k in [0..n] do
  if (Binomial(p^n*m, p^k) - p^(n-k)*m) mod p^(n-k+1) <> 0 then Add(res, [p,n,m,k]); fi;
  if m mod p <> 0 and Binomial(p^n*m, p^k) mod p^(n-k) <> 0 then Add(res, ["exact",p,n,m,k]); fi;
  if m mod p <> 0 and Binomial(p^n*m, p^k) mod p^(n-k+1) = 0 then Add(res, ["exact",p,n,m,k]); fi;
od; od; od; od;
P("binomial-congruence p in {2,3,5,7}, n<=4, m<=25, k<=n: failures ", res);
P("eg-subsets-of-s4: C(24,3) = ", Binomial(24,3), " mod 3 = ", Binomial(24,3) mod 3, "; orbit sizes ", OrbitSizesOnSubsets(S4, 3), " (claim [8,4],[24,83])");
O := Filtered(Orbits(S4, Combinations(AsSSortedList(S4), 3), LTrans), o -> Length(o) = 8);
Hs := Group((1,2,3));
# lesson right coset H s = {h s} = GAP {s*h}
RC := List(AsList(S4), s -> Set(List(AsList(Hs), h -> LP(h, s))));
RC := Set(RC);
P("eg-subsets-of-s4: #right cosets of <(123)> = ", Length(RC), "; how many lie in each 8-orbit: ", List(O, o -> Number(RC, c -> c in o)), " (claim 2 each)");
cls := ConjugacyClasses(A4);
P("eg-class-equation A4 class sizes ", List(cls, Size), "; C_A4((12)(34)) size ", Size(Centralizer(A4,(1,2)(3,4))), " = V4? ", Centralizer(A4,(1,2)(3,4)) = Group((1,2)(3,4),(1,3)(2,4)), "; C_A4((123)) = <(123)>? ", Centralizer(A4,(1,2,3)) = Group((1,2,3)));
G := Group((1,2,3,4),(1,3),(5,6,7));
P("eg-class-equation D4xC3: |G| ", Size(G), " |Z| ", Size(Centre(G)), " Z = <r^2,c>? ", Centre(G) = Group((1,3)(2,4),(5,6,7)), " class sizes ", Collected(List(ConjugacyClasses(G), Size)), "; G/<z> abelian? ", IsAbelian(G/Group((1,3)(2,4))), " order ", Size(G/Group((1,3)(2,4))));
hom := NaturalHomomorphismByNormalSubgroup(G, Group((1,3)(2,4))); Qz := Image(hom);
E4 := Filtered(AsList(Qz), x -> 4 mod Order(x) = 0);
P("eg-class-equation: elements of G/<z> of order | 4: ", Length(E4), " subgroup? ", Size(Group(E4)) = 4, "; preimage = D4? ", PreImage(hom, Group(E4)) = Group((1,2,3,4),(1,3)));
Pd := Group((1,2,3,4),(1,3)); Hd := Group((1,2),(3,4));
P("eg-descent-in-s4: |P| ", Size(Pd), " elements ", AsSSortedList(Pd), "; |H cap P| ", Size(Intersection(Hd,Pd)), " = <(12)(34)>? ", Intersection(Hd,Pd) = Group((1,2)(3,4)));
# lesson left coset gP = {g p} = GAP RightCoset(P, g) = P*g; h.(gP) = (hg)P = P*(g*h)
cos := RightCosets(S4, Pd);
orbs := Orbits(Hd, cos, OnRight);
P("eg-descent-in-s4: orbit sizes of H on the 3 cosets ", List(orbs, Length), "; fixed coset = (23)P? ", First(orbs, o -> Length(o) = 1)[1] = RightCoset(Pd, (2,3)));
Pc := Group(List(GeneratorsOfGroup(Pd), x -> LConj((2,3), x)));
P("eg-descent-in-s4: (23)P(23) = <(1324),(12)>? ", Pc = Group((1,3,2,4),(1,2)), " contains H? ", IsSubgroup(Pc, Hd), "; intersections of H with the conjugates for the 2-orbit cosets: ", List(First(orbs, o -> Length(o) = 2), c -> Size(Intersection(Hd, Pd^Representative(c)))));
res := [];
for n in [1..12] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for p in PrimesOf(Maximum(n,2)) do
    pn := p^Number(Factors(n), q -> q = p);
    if pn > p and not ForAny(AsList(G), x -> Order(x) = pn) then Add(res, [n,i,p,StructureDescription(G)]); fi; od; od; od;
P("false-element-of-full-p-power-order: groups of order <=12 with no element of order p^n (p^n>p): ", res);
P("false-element: element orders V4 ", Set(List(ElementaryAbelianGroup(IsPermGroup,4), Order)), " A4 ", Set(List(A4, Order)), " D6 ", Set(List(Dih(6), Order)));
S := Set([(1,3), LP((1,2),(1,3))]);
P("false-stabilised-subset: S = ", S, " (claim {(13),(132)}); Stab = ", Stabilizer(S3, S, LTrans), "; orbit of S = left cosets of <(2,3)>? ", Set(Orbit(S3, S, LTrans)) = Set(List(AsList(S3), g -> Set(List([(), (2,3)], k -> LP(g, k))))), "; (13)^-1(12)(13) = ", LConj((1,3)^-1, (1,2)));
res := [];
for n in [1..6] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for p in PrimesOf(Maximum(n,2)) do pn := p^Number(Factors(n), q -> q = p);
    c := Number(Orbits(G, Combinations(AsSSortedList(G), pn), LTrans), o -> Length(o) mod p <> 0);
    if c <> 1 then Add(res, [n,i,p,c]); fi;
    if pn > 1 and ForAny(AllSubgroups(G), K -> Size(K) = p and not IsNormal(G,K)) then Add(res, ["nonnormal", n,i,p]); fi;
  od; od; od;
P("false-one-orbit / false-normal-subgroup-of-each-p-power-order: groups of order <=6 [n,i,p,#orbits prime to p] with #<>1 or a non-normal subgroup of order p: ", res);
P("false-normal-subgroup: S3 subgroups of order 2 normal? ", List(Filtered(AllSubgroups(S3), K -> Size(K)=2), K -> IsNormal(S3,K)), "; (13)<(12)>(13) = ", Group(LConj((1,3),(1,2))));
P("false-binomial: C(12,6) = ", Binomial(12,6), " mod 6 = ", Binomial(12,6) mod 6, "; C(8,4) mod 4 = ", Binomial(8,4) mod 4, "; C(16,8) = ", Binomial(16,8), " mod 8 = ", Binomial(16,8) mod 8, "; C(6,2) = ", Binomial(6,2), "; C(4,2) = ", Binomial(4,2));
res := [];
for d in [4,6,8,9,10,12] do for n in [0..3] do for m in [1..40] do
  if d^n*m < 12 and (Binomial(d^n*m, d^n) - m) mod d <> 0 then Add(res, ["small", d,n,m]); fi;
  if d = 4 and d^n*m <= 4000 and (Binomial(d^n*m, d^n) - m) mod 4 <> 0 then Add(res, ["d=4", n,m]); fi;
od; od; od;
P("false-binomial: non-prime d with d^n m < 12 failing, and d=4 failures (d^n m <= 4000): ", res);
P("false-binomial: C12 subsets of size 6 [orbit, stabiliser]: ", StabOrdersOnSubsets(CyclicGroup(IsPermGroup,12), 6));
P("Ex 1: ", [Binomial(12,4) mod 2, Binomial(18,9) mod 3, Binomial(20,5) mod 5, Binomial(24,8) mod 2, Binomial(12,2) mod 2], " (claim 1,2,4,1,0)");
P("Ex 2 S3 size 2 [orbit, stab]: ", StabOrdersOnSubsets(S3, 2), " (claim 3x[3,2], 1x[6,1])");
P("Ex 3 S3: P=<(12)>, H=<(13)>: |H cap P| = ", Size(Intersection(Group((1,2)),Group((1,3)))), "; (23)(12)(23) = ", LConj((2,3),(1,2)));
res := 0;
for n in [1..40] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for p in PrimesOf(Maximum(n,2)) do Pp := SylowSubgroup(G,p);
    for K in List(ConjugacyClassesSubgroups(G), Representative) do
      pa := p^Number(Factors(Size(K)), q -> q = p); if Size(K) = 1 then pa := 1; fi;
      if not ForAny(RightTransversal(G, Pp), g -> Size(Intersection(K, Pp^g)) = pa) then res := res+1; fi; od; od; od; od;
P("Ex 3(b),(d) / descent theorem sweep orders 1..40 (subgroup classes): failures ", res);
res := List([2,3,4,5,8,9,25], d -> [d, ForAll([1..NrSmallGroups(360)], i -> ForAny(AsList(SmallGroup(360,i)), x -> Order(x) = d))]);
P("Ex 4(b) order 360: [d, every group has an element of order d]: ", res, " (claim only 2,3,5)");
P("Ex 4(a) order 360: every group has subgroups of order 2,4,8,3,9,5 (searched inside its Sylow subgroups)? ", ForAll([1..NrSmallGroups(360)], i -> ForAll([[2,[2,4,8]],[3,[3,9]],[5,[5]]], x -> ForAll(x[2], d -> ForAny(AllSubgroups(SylowSubgroup(SmallGroup(360,i), x[1])), K -> Size(K) = d)))));
cnt := List(Orbits(A4, Combinations(AsSSortedList(A4), 4), LTrans), Length);
P("Ex 6 A4 size-4 subsets: ", Binomial(12,4), " orbit sizes ", Collected(cnt), " (claim [3,1],[6,6],[12,38])");
# Ex 10: M_sigma e_i = e_sigma(i); matrix entry (row j, col i) = 1 iff j = sigma(i)
Msig := function(sg) local M, i; M := NullMat(3, 3, GF(2));
  for i in [1..3] do M[i^sg][i] := One(GF(2)); od; return M; end;
GL32 := GL(3, 2);
U := Group(List([[1,2],[1,3],[2,3]], ij -> IdentityMat(3, GF(2)) + List([1..3], r -> List([1..3], c -> Zero(GF(2)) + (One(GF(2)) * Number([ij], x -> x = [r,c]))))));
IsUni := M -> ForAll([1..3], i -> M[i][i] = One(GF(2))) and ForAll([1..3], i -> ForAll([1..i-1], j -> M[i][j] = Zero(GF(2))));
P("Ex 10 |GL3(F2)| = ", Size(GL32), ", |U| = ", Size(U), " all upper unitriangular? ", ForAll(U, IsUni), "; homomorphism M_s M_t = M_(st)? ", ForAll(S3, x -> ForAll(S3, y -> Msig(x)*Msig(y) = Msig(LP(x,y)))));
P("Ex 10(b) sigma with M_sigma in U: ", Filtered(AsList(S3), x -> IsUni(Msig(x))));
gm := TransposedMat(Z(2)^0 * [[1,1,0],[0,0,1],[1,0,0]]);   # columns e1+e2, e3, e1
P("Ex 10(c) g = ", gm, " g^-1 M_(12) g = ", gm^-1 * Msig((1,2)) * gm, " (claim [[1,0,1],[0,1,0],[0,0,1]]); sigma with M in gUg^-1: ", Filtered(AsList(S3), x -> IsUni(gm^-1 * Msig(x) * gm)));
# S3 acting on left cosets xU of U in GL3(2) by left multiplication (matrices compose as written)
LCosU := Set(List(AsList(GL32), x -> Set(List(AsList(U), u -> x*u))));
LMul := function(C, sg) return Set(List(C, y -> Msig(sg^-1) * y)); end;   # right action: sg acts by M_(sg^-1)
P("Ex 10 remark: #left cosets of U ", Length(LCosU), "; orbit sizes of S3 ", Collected(List(Orbits(S3, LCosU, LMul), Length)), " (claim 5 of size 3, 1 of size 6)");
G200 := List([1..NrSmallGroups(200)], i -> SmallGroup(200, i));
P("Ex 11 order 200 (", Length(G200), " groups): (a) all have subgroup of order 8: ", ForAll(G200, G -> Size(SylowSubgroup(G,2)) = 8), "; (b) all have element of order 25: ", ForAll(G200, G -> ForAny(AsList(G), x -> Order(x) = 25)), "; (c) all have normal subgroup of order 25: ", ForAll(G200, G -> np(G,5) = 1), "; (d) all have normal subgroup of order 8: ", ForAll(G200, G -> np(G,2) = 1));
C855 := DirectProduct(CyclicGroup(8), CyclicGroup(5), CyclicGroup(5));
P("Ex 11(b) C8xC5xC5 exponent ", Exponent(C855), "; (d) D_100: n_2 = ", np(Dih(100),2));
D := Dih(100); rs := DihRS(D); r := rs[1]; s := rs[2]; Pq := Subgroup(D, [r^25, s]);
P("Ex 11(d) |<r^25,s>| = ", Size(Pq), " r s r^-1 = r^2 s? ", LConj(r,s) = LP(r^2,s), " r^2 s in P? ", LP(r^2,s) in Pq);
res := [];
for i in [1..5] do G := SmallGroup(12,i); L := Filtered(AllSubgroups(G), K -> Size(K) = 4);
  Add(res, [StructureDescription(G), Length(L), List(L, IsCyclic), List(L, K -> IsNormal(G,K))]); od;
P("Ex 12 groups of order 12 [name, #subgroups of order 4, cyclic?, normal?]: ", res);
res := [];
for n in [1..60] do if n <> 64 then for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  cs := List(ConjugacyClassesSubgroups(G), c -> [Size(Representative(c)), Size(c)]);
  for d in Set(List(cs, x -> x[1])) do
    if d > 1 and IsPrimePowerInt(d) then c := Sum(Filtered(cs, x -> x[1] = d), x -> x[2]);
      if c mod SmallestRootInt(d) <> 1 then Add(res, [n,i,d,c]); fi; fi; od; od; fi; od;
P("Ex 19 / Ex 20(b),(d) sweep orders 1..60: number of subgroups of order p^k = 1 mod p; failures ", res);
NSub := function(G, d) return Sum(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = d), Size); end;
P("Ex 20: #order-4 subgroups C2^3, S4: ", [NSub(ElementaryAbelianGroup(8),4), NSub(S4,4)], " (claim 7,7); #order-3 subgroups A4, S4: ", [NSub(A4,3), NSub(S4,3)], " (claim 4,4)");
res := [];
for XG in [[S3,2],[S3,3],[C6,2],[C6,3],[A4,2],[A4,3],[S4,3]] do
  G := XG[1]; p := XG[2]; pn := p^Number(Factors(Size(G)), q -> q = p);
  Add(res, [Size(G), p, Number(Orbits(G, Combinations(AsSSortedList(G), pn), LTrans), o -> Length(o) mod p <> 0), NSub(G, pn)]); od;
P("Ex 18(a),(b) [|G|, p, #orbits prime to p, #subgroups of order p^n]: ", res, " (claim S3:3,1; C6:1,1; A4:1,4; S4:4)");
P("Ex 18 A4 size-3 subsets orbit sizes ", OrbitSizesOnSubsets(A4, 3), " (claim 4 of size 4, 17 of size 12); C6 size 3: ", OrbitSizesOnSubsets(C6, 3));

# ---------- helpers shared by lessons 03 to 10 ----------
# lesson conjugation action of a subgroup on a list of subgroups: T acts by t.R = t R t^-1
LConjSub := function(R, t) return Group(List(GeneratorsOfGroup(R), x -> LConj(t, x))); end;
OrbSizesConj := function(T, L)
  # orbits of T on the list L of subgroups under lesson conjugation; build as permutation action
  local seen, res, R, orb, new, t, X;
  seen := []; res := [];
  for R in L do if not R in seen then
    orb := [R]; new := [R];
    while new <> [] do X := new; new := [];
      for R in X do for t in GeneratorsOfGroup(T) do
        if not LConjSub(R, t) in orb then Add(orb, LConjSub(R, t)); Add(new, LConjSub(R, t)); fi; od; od; od;
    Append(seen, orb); Add(res, Length(orb)); fi; od;
  Sort(res); return res; end;
A := Group((1,2)); B := Group((1,3)); C := Group((2,3));
Da := Group((1,2,3,4),(1,3)); Db := Group((1,2,4,3),(1,4)); Dc := Group((1,3,2,4),(1,2)); V := Group((1,2)(3,4),(1,3)(2,4));

P("==== 03-conjugacy-and-counting ====");
S3 := SymmetricGroup(3); A4 := AlternatingGroup(4); S4 := SymmetricGroup(4); S5 := SymmetricGroup(5); A5 := AlternatingGroup(5);
# lesson conjugation action of a subgroup on a list of subgroups: T acts by t.R = t R t^-1
LConjSub := function(R, t) return Group(List(GeneratorsOfGroup(R), x -> LConj(t, x))); end;
OrbSizesConj := function(T, L)
  # orbits of T on the list L of subgroups under lesson conjugation; build as permutation action
  local seen, res, R, orb, new, t, X;
  seen := []; res := [];
  for R in L do if not R in seen then
    orb := [R]; new := [R];
    while new <> [] do X := new; new := [];
      for R in X do for t in GeneratorsOfGroup(T) do
        if not LConjSub(R, t) in orb then Add(orb, LConjSub(R, t)); Add(new, LConjSub(R, t)); fi; od; od; od;
    Append(seen, orb); Add(res, Length(orb)); fi; od;
  Sort(res); return res; end;
A := Group((1,2)); B := Group((1,3)); C := Group((2,3));
P("pair-one-sylow: (12) conjugates (12),(13),(23) to ", List([(1,2),(1,3),(2,3)], x -> LConj((1,2), x)), "; orbits of A on {A,B,C}: ", OrbSizesConj(A, [A,B,C]));
Pi := List([1..4], i -> Group(Filtered(AsList(A4), x -> Order(x) = 3 and i^x = i)));
P("pair-one-sylow: P_i = 3-cycles fixing i; g=(123): g P_i g^-1 = P_g(i)? ", ForAll([1..4], i -> LConjSub(Pi[i], (1,2,3)) = Pi[i^(1,2,3)]), "; orbits of P_4 on Syl3(A4): ", OrbSizesConj(Pi[4], SylAll(A4,3)));
Da := Group((1,2,3,4),(1,3)); Db := Group((1,2,4,3),(1,4)); Dc := Group((1,3,2,4),(1,2));
V := Group((1,2)(3,4),(1,3)(2,4));
P("eg-sylow-subgroups-of-s4: Syl2(S4) = {Da,Db,Dc}? ", Set([Da,Db,Dc]) = Set(SylAll(S4,2)), " sizes ", List([Da,Db,Dc], Size), "; elements of Db ", AsSSortedList(Db), "; Dc ", AsSSortedList(Dc));
P("eg-s4: N(Da) = Da? ", Normalizer(S4,Da) = Da, "; pairwise intersections = V? ", ForAll([[Da,Db],[Da,Dc],[Db,Dc]], x -> Intersection(x[1],x[2]) = V), "; Da orbits on Syl2: ", OrbSizesConj(Da, SylAll(S4,2)));
P("eg-s4: n3 = ", np(S4,3), " |N(Q4)| = ", Size(Normalizer(S4,Group((1,2,3)))), " = Stab(4)? ", Normalizer(S4,Group((1,2,3))) = Stabilizer(S4,4), "; Q4 orbits on Syl3: ", OrbSizesConj(Group((1,2,3)), SylAll(S4,3)));
P("eg-s4: Da orbits on Syl3: ", OrbSizesConj(Da, SylAll(S4,3)), "; Q4 orbits on Syl2: ", OrbSizesConj(Group((1,2,3)), SylAll(S4,2)));
P("eg-s4 fixed-coset table [H, #Sylow 2 containing H]: ", List([Group((1,2)), Group((1,2,3,4)), Group((1,2)(3,4)), V, Da], H -> [H, Number([Da,Db,Dc], D -> IsSubgroup(D,H)), Filtered([1..3], i -> IsSubgroup([Da,Db,Dc][i], H))]), " (claim Dc only; Da only; all; all; Da only)");
F20 := SmallGroup(20,3); D10 := Dih(10);
P("eg-order-twenty: n5 for all 5 groups of order 20: ", List(AllSmallGroups(20), G -> np(G,5)), "; n2: C20 ", np(CyclicGroup(20),2), " D10 ", np(D10,2), " F20 (", StructureDescription(F20), ") ", np(F20,2));
S := SylowSubgroup(D10,2);
P("eg-order-twenty: D10 Syl2 pairwise intersections ", Set(List(Combinations(SylAll(D10,2),2), x -> Size(Intersection(x[1],x[2])))), " = centre? ", ForAll(Combinations(SylAll(D10,2),2), x -> Intersection(x[1],x[2]) = Centre(D10)), "; orbits of one on all five ", OrbSizesConj(S, SylAll(D10,2)));
S := SylowSubgroup(F20,2);
P("eg-order-twenty: F20 Syl2 cyclic? ", IsCyclic(S), " pairwise intersections ", Set(List(Combinations(SylAll(F20,2),2), x -> Size(Intersection(x[1],x[2])))), " orbits ", OrbSizesConj(S, SylAll(F20,2)));
L := SylAll(A5,2);
P("eg-higher-power A5 p=2: n2 = ", Length(L), " pairwise intersections ", Set(List(Combinations(L,2), x -> Size(Intersection(x[1],x[2])))));
A6 := AlternatingGroup(6); L := SylAll(A6,3);
P("eg-higher-power A6 p=3: <(123),(456)> Sylow? ", Size(Group((1,2,3),(4,5,6))) = Size(SylowSubgroup(A6,3)), " n3 = ", Length(L), " pairwise intersections ", Set(List(Combinations(L,2), x -> Size(Intersection(x[1],x[2])))), " n3 mod 9 = ", Length(L) mod 9);
V4 := ElementaryAbelianGroup(IsPermGroup, 4); W := Group((1,2),(3,4));
P("false-same-order-means-conjugate: V4 subgroups of order 2 classes ", List(Filtered(ConjugacyClassesSubgroups(V4), c -> Size(Representative(c)) = 2), Size), "; S4: #conj of V ", Size(ConjugacyClassSubgroups(S4,V)), " #conj of W ", Size(ConjugacyClassSubgroups(S4,W)), " V among W's conjugates? ", V in AsList(ConjugacyClassSubgroups(S4,W)), " W iso V4? ", IdGroup(W) = IdGroup(V));
D4 := Dih(4); rs := DihRS(D4);
P("false-conjugate-count: D4 #conjugates of <s> = ", Size(ConjugacyClassSubgroups(D4, Subgroup(D4,[rs[2]]))));
res := [];
for n in [1..7] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for c in ConjugacyClassesSubgroups(G) do H := Representative(c);
    if Size(H) > 1 and IsPrimePowerInt(Size(H)) and Size(c) mod SmallestRootInt(Size(H)) <> 1 then Add(res, [n,i,Size(H),Size(c)]); fi; od; od; od;
P("false-conjugate-count: groups of order <=7 with a p-subgroup whose #conjugates is not 1 mod p: ", res);
P("false-normalising: V4, R=<a>, T=<b>: [N(R):R] = ", Index(Normalizer(V4, Subgroup(V4,[V4.1])), Subgroup(V4,[V4.1])), " RT = V4? ", Size(ClosureGroup(Subgroup(V4,[V4.1]), V4.2)) = 4);
res := 0;
for n in [1..60] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for p in PrimesOf(Maximum(n,2)) do for c in ConjugacyClassesSubgroups(G) do H := Representative(c);
    if IsPGrp(H,p) then
      if (Index(Normalizer(G,H),H) mod p = 0) = (Size(H) = Size(SylowSubgroup(G,p))) then res := res+1; fi;
      if (Index(Normalizer(G,H),H) - Index(G,H)) mod p <> 0 then res := res+1; fi; fi; od; od; od; od;
P("Ex 14 sweep orders 1..60: [N(H):H] = [G:H] mod p and (p | [N(H):H] <=> H not Sylow), failures ", res);
# false-converse-of-higher-power: witnesses with n_p = 1 mod p^2, n_p>1 and two Sylows meeting with index p
res := [];
for n in [1..100] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for p in PrimesOf(Maximum(n,2)) do k := np(G,p);
    if k > 1 and k mod p^2 = 1 then L := SylAll(G,p); S := L[1];
      if ForAny(L{[2..Length(L)]}, R -> Index(S, Intersection(S,R)) = p) then Add(res, [n,i,p,Size(S)]); fi; fi; od; od; od;
P("false-converse-of-higher-power: witnesses of order <=100 [n,i,p,|S|]: ", res);
for j in [2..5] do q := 2^j+1; k := 2^(j-1)*q; D := Dih(k); L := SylAll(D,2);
  P("false-converse j=", j, ": D_", k, " order ", 2*k, " n2 = ", Length(L), " n2 mod 2^j = ", Length(L) mod 2^j, " pairwise intersection indices ", Set(List(Combinations(L,2), x -> Index(x[1], Intersection(x[1],x[2]))))); od;
# false-every-allowed-count-occurs
res := [];
for n in [2..29] do for p in PrimesOf(n) do pn := p^Number(Factors(n), q -> q = p); m := n/pn;
  allowed := Filtered(DivisorsInt(m), d -> d mod p = 1 and d > 1);
  occ := Set(List(AllSmallGroups(n), G -> np(G,p)));
  for d in allowed do if not d in occ then Add(res, [n,p,d]); fi; od; od; od;
P("false-every-allowed-count: allowed values >1 that do not occur, orders <30: ", res);
P("false-every-allowed-count: orders <30 with an allowed value >1: ", Filtered([2..29], n -> ForAny(PrimesOf(n), p -> ForAny(DivisorsInt(n/p^Number(Factors(n), q -> q = p)), d -> d > 1 and d mod p = 1))));
P("false-every-allowed-count: order 30 (n2,n3,n5): ", List(AllSmallGroups(30), G -> [np(G,2), np(G,3), np(G,5)]));
D4b := Dih(4);
P("false-prime-power d=4: D4 subgroups of order 4: ", List(Filtered(AllSubgroups(D4b), K -> Size(K) = 4), K -> [IsCyclic(K), IsNormal(D4b,K)]), "; A4 has subgroup of order 6? ", ForAny(AllSubgroups(A4), K -> Size(K) = 6));
D6 := Dih(6); rs := DihRS(D6); r := rs[1]; s := rs[2];
Si := List([0,1,2], i -> Subgroup(D6, [r^3, LP(s, r^i)]));
P("Ex 1 D6: n2 = ", np(D6,2), " Syl2 = {<r^3, s r^i>}? ", Set(Si) = Set(SylAll(D6,2)), " N(S_i) = S_i? ", List(Si, K -> Normalizer(D6,K) = K), " n3 = ", np(D6,3), " Syl3 = <r^2>? ", SylowSubgroup(D6,3) = Subgroup(D6,[r^2]), " n2 mod 4 = ", np(D6,2) mod 4);
P("Ex 2 A5 element orders ", Collected(List(A5, Order)), "; n5,n3,n2 = ", [np(A5,5), np(A5,3), np(A5,2)], " normaliser orders ", List([5,3,2], p -> Size(Normalizer(A5, SylowSubgroup(A5,p)))));
P5 := Group((1,2,3,4,5)); V5 := Group((1,2)(3,4),(1,3)(2,4));
P("Ex 2(b) P5 orbits on Syl5, Syl3, Syl2: ", List([5,3,2], p -> OrbSizesConj(P5, SylAll(A5,p))), " (claim [1,5],[5,5],[5])");
P("Ex 2(c) V (fixing 5) orbits on Syl2, Syl3: ", List([2,3], p -> OrbSizesConj(V5, SylAll(A5,p))), " (claim [1,4],[2,2,2,4])");
Allowed := function(n, p) local pn; pn := p^Number(Factors(n), q -> q = p); return Filtered(DivisorsInt(n/pn), d -> d mod p = 1); end;
P("Ex 3 allowed lists: 40 ", List(PrimesOf(40), p -> [p, Allowed(40,p)]), " 56 ", List(PrimesOf(56), p -> [p, Allowed(56,p)]), " 105 ", List(PrimesOf(105), p -> [p, Allowed(105,p)]));
P("Ex 3 orders where some list is {1}: ", Filtered([40,56,105], n -> ForAny(PrimesOf(n), p -> Allowed(n,p) = [1])));
res := 0;
for n in [1..60] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for p in PrimesOf(Maximum(n,2)) do L := SylAll(G,p);
    if Length(Set(List(L, IdGroup))) <> 1 then res := res+1; fi;
    for c in ConjugacyClassesSubgroups(G) do H := Representative(c);
      if IsSubgroup(H, L[1]) and np(H,p) > Length(L) then res := res+1; fi; od; od; od; od;
P("Ex 4(a),(b) sweep orders 1..60: Sylows isomorphic, n_p(H) <= n_p(G) for H containing a Sylow: failures ", res);
res := [];
for n in [1..12] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for p in PrimesOf(Maximum(n,2)) do if n mod p^2 = 0 and np(G,p) mod p^2 <> 1 then Add(res, [n,i,p,np(G,p),StructureDescription(G)]); fi; od; od; od;
P("Ex 4(c) witnesses of order <=12: ", res);
P("Ex 4(d) groups of order 99 abelian: ", List(AllSmallGroups(99), IsAbelian), "; (e) Q8 all n_p = 1 ", AllNp(QuaternionGroup(8)), " S3 n2 ", np(S3,2));
G21 := SmallGroup(21,1);
P("Ex 8 (a) n3(A4) = ", np(A4,3), " (b) n2(D7) = ", np(Dih(7),2), " (c) n3(", StructureDescription(G21), ") = ", np(G21,3));
P("Ex 8 (d) n5 over all groups of order 100: ", Set(List(AllSmallGroups(100), G -> np(G,5))), "; (f) n5 over order 20: ", Set(List(AllSmallGroups(20), G -> np(G,5))));
res := [];
for n in [1..200] do if n <> 128 then for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  if ForAny(PrimesOf(Maximum(n,2)), p -> np(G,p) = 2) then Add(res, [n,i]); fi; od; fi; od;
P("Ex 8(e) groups of order <=200 (128 skipped: a 2-group, n_2 = 1) with some n_p = 2: ", res);
# Ex 8(c): the 21 maps x -> ax+b mod 7, a in {1,2,4}
Aff := function(a, b, q) return PermList(List([0..q-1], x -> (a*x + b) mod q + 1)); end;
G7 := Group(Aff(2,0,7), Aff(1,1,7));
P("Ex 8(c) affine group mod 7 with a in {1,2,4}: order ", Size(G7), " n3 = ", np(G7,3), " iso SmallGroup(21,1)? ", IdGroup(G7) = [21,1]);
x := (1,3)(2,4); y := (1,2)(3,4);
P("Ex 15(c) S4, Da: x,y in Da ", [x in Da, y in Da], " conjugate in S4 ", IsConjugate(S4, x, y), " conjugate in N(Da) ", IsConjugate(Normalizer(S4,Da), x, y), " x central in Da ", x in Centre(Da), " x = (1234)^2 ", (1,2,3,4)^2 = x);
res := 0; cnt := 0;
for n in [1..60] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for p in PrimesOf(Maximum(n,2)) do S := SylowSubgroup(G,p);
    if IsAbelian(S) then cnt := cnt+1; N := Normalizer(G,S);
      if ForAny(Combinations(AsList(S), 2), xy -> IsConjugate(G, xy[1], xy[2]) and not IsConjugate(N, xy[1], xy[2])) then res := res+1; fi; fi; od; od; od;
P("Ex 15(b) (Burnside) sweep orders 1..60, ", cnt, " abelian Sylows: failures ", res);
res := List(Filtered(AllSmallGroups(36), G -> np(G,3) = 4), G -> ForAny(NormalSubgroups(G), N -> Size(N) = 3));
P("Ex 16(b) groups of order 36 with n3 = 4: ", Length(res), " each has normal subgroup of order 3: ", res);
res := 0;
for n in [1..100] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for p in PrimesOf(Maximum(n,2)) do k := np(G,p);
    if k mod p^2 <> 1 then L := SylAll(G,p); S := L[1];
      if not ForAny(L{[2..Length(L)]}, R -> Index(S, Intersection(S,R)) = p and IsNormal(S, Intersection(S,R)) and IsNormal(R, Intersection(S,R)) and IsSubgroup(Normalizer(G, Intersection(S,R)), ClosureGroup(S,R))) then res := res+1; fi; fi; od; od; od;
P("Ex 16(a) sweep orders 1..100: failures ", res);
G := Stabilizer(SymmetricGroup(6), [1,2,3], OnSets); S := Group((1,2),(4,5));
P("Ex 17 |G| = ", Size(G), " n2 = ", np(G,2), " Syl2 = {<a,b>}? ", Set(SylAll(G,2)) = Set(List(Cartesian([(1,2),(1,3),(2,3)],[(4,5),(4,6),(5,6)]), ab -> Group(ab))), " S orbits ", OrbSizesConj(S, SylAll(G,2)), " (claim 1,2,2,4); n2 mod 4 = ", np(G,2) mod 4);
P("Ex 18(a) n2(D_k) = k for odd k <= 41: ", ForAll([3,5..41], k -> np(Dih(k),2) = k));
G13 := SmallGroup(39,1); G19 := SmallGroup(57,1); G75 := SmallGroup(75,2);
P("Ex 18(b),(d) n3: A4 ", np(A4,3), " G7 ", np(G21,3), " A5 ", np(A5,3), " G13 ", np(G13,3), " A4xA4 ", np(DirectProduct(A4,A4),3), " G19 ", np(G19,3), " order 75 (", StructureDescription(G75), ") ", np(G75,3), " A4xG7 ", np(DirectProduct(A4,G21),3));
P("Ex 18(d) all n3 values for groups of order 66: ", Set(List(AllSmallGroups(66), G -> np(G,3))));
res := 0;
for n in [1..24] do for i in [1..NrSmallGroups(n)] do for m in [1..12] do for j in [1..NrSmallGroups(m)] do
  G := SmallGroup(n,i); H := SmallGroup(m,j); GH := DirectProduct(G,H);
  for p in PrimesOf(Maximum(n*m,2)) do if np(GH,p) <> np(G,p)*np(H,p) then res := res+1; fi; od; od; od; od; od;
P("Ex 18(c) n_p(GxH) = n_p(G) n_p(H), |G|<=24, |H|<=12: failures ", res);
# Ex 18(d) scan: which n3 values = 1 mod 3 up to 28 occur among groups of order <= 200 (n3 must be < order)
occ := [];
for n in [1..200] do if n mod 3 = 0 and n <> 192 then for i in [1..NrSmallGroups(n)] do AddSet(occ, np(SmallGroup(n,i),3)); od; fi; od;
P("Ex 18(d) n3 values <= 28 occurring among groups of order <= 200 divisible by 3 (192 skipped): ", Filtered(occ, x -> x <= 28));
P("time so far ", Runtime() - T0);

P("==== 04-normalisers-and-inheritance ====");
P3 := Group((1,2,3));
P("pair-frattini: N_S4(<(123)>) = ", AsSSortedList(Normalizer(S4,P3)), " = Stab(4)? ", Normalizer(S4,P3) = Stabilizer(S4,4), "; N_A4(P) = P? ", Normalizer(A4,P3) = P3, "; |A4 N| = ", Size(ClosureGroup(A4, Normalizer(S4,P3))), "; (34)P(34) = <(124)>? ", LConjSub(P3,(3,4)) = Group((1,2,4)), "; S4-conjugates of P = Syl3(A4)? ", Set(AsList(ConjugacyClassSubgroups(S4,P3))) = Set(SylAll(A4,3)));
D6 := Dih(6); rs := DihRS(D6); r := rs[1]; s := rs[2]; N := Subgroup(D6,[r]);
P("pair-frattini D6: n3(<r>) = ", np(N,3), " N_D6(<r^2>) = D6? ", Normalizer(D6, Subgroup(D6,[r^2])) = D6);
# sweeps of the theorems of lesson 04
res := rec(frat := 0, selfn := 0, selfsyl := 0, normsub := 0, quot := 0, sub := 0, nsn := 0, gen := 0, ex19 := 0, ex20 := 0, ex18 := 0, ex15 := 0);
cnt := 0;
for n in [2..36] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  NS := NormalSubgroups(G); SC := List(ConjugacyClassesSubgroups(G), Representative);
  if G <> Subgroup(G, Concatenation(List(PrimesOf(n), p -> GeneratorsOfGroup(SylowSubgroup(G,p))))) then res.gen := res.gen+1; fi;
  for p in PrimesOf(n) do S := SylowSubgroup(G,p); M := Normalizer(G,S); L := SylAll(G,p);
    for H in SC do if IsSubgroup(H, M) and Normalizer(G,H) <> H then res.selfn := res.selfn+1; fi;
      # sylow-of-subgroup (a),(b),(c)
      if np(H,p) > Length(L) then res.sub := res.sub+1; fi;
      if not ForAny(RightTransversal(G,S), g -> Size(Intersection(H, S^g)) = Size(SylowSubgroup(H,p))) then res.sub := res.sub+1; fi;
      Q := SylowSubgroup(H,p); if ForAny(Filtered(L, P2 -> IsSubgroup(P2,Q)), P2 -> Intersection(H,P2) <> Q) then res.sub := res.sub+1; fi;
    od;
    if (M = S) <> (Length(L) = Index(G,S)) then res.selfsyl := res.selfsyl+1; fi;
    for N in NS do cnt := cnt+1;
      PN := SylowSubgroup(N,p);
      # Frattini (a),(b),(c)
      if ClosureGroup(N, Normalizer(G,PN)) <> G or np(N,p) <> Index(G, Normalizer(G,PN)) or Index(G,N) <> Index(Normalizer(G,PN), Intersection(N, Normalizer(G,PN))) then res.frat := res.frat+1; fi;
      if Set(AsList(ConjugacyClassSubgroups(G,PN))) <> Set(SylAll(N,p)) then res.frat := res.frat+1; fi;
      # sylow-of-normal-subgroup (a),(b),(c)
      if Size(Intersection(S,N)) <> Size(PN) then res.normsub := res.normsub+1; fi;
      if Length(L) <> np(N,p) * Index(Normalizer(G, Intersection(S,N)), M) then res.normsub := res.normsub+1; fi;
      # quotient (a)-(d)
      hom := NaturalHomomorphismByNormalSubgroup(G,N); Qt := Image(hom);
      if Size(Image(hom,S)) <> Size(SylowSubgroup(Qt,p)) then res.quot := res.quot+1; fi;
      nq := np(Qt,p);
      if nq <> Index(G, Normalizer(G, ClosureGroup(S,N))) or Length(L) mod nq <> 0 then res.quot := res.quot+1; fi;
      if nq <> Size(Set(List(L, P2 -> Image(hom,P2)))) then res.quot := res.quot+1; fi;
      if (IsSubgroup(N,S)) <> (Index(G,N) mod p <> 0) then res.quot := res.quot+1; fi;
      if nq <> Index(G, ClosureGroup(N, M)) then res.ex15 := res.ex15+1; fi;
      # normal Sylow of normal subgroup is normal
      if np(N,p) = 1 and not IsNormal(G, PN) then res.nsn := res.nsn+1; fi;
      # Ex 19: n_p(N) n_p(G/N) | n_p(G), with the exact formula
      if Length(L) <> nq * np(N,p) * Index(Normalizer(N, Intersection(S,N)), Intersection(N, M)) then res.ex19 := res.ex19+1; fi;
      # Ex 18: p-subgroups P with P/\N Sylow in N and PN/N Sylow in G/N are Sylow
      for H in SC do if IsPGrp(H,p) and Size(Intersection(H,N)) = Size(PN) and Size(Image(hom,H)) = Size(SylowSubgroup(Qt,p)) and Size(H) <> Size(S) then res.ex18 := res.ex18+1; fi; od;
    od;
    # Ex 20: O(G,p) = smallest normal subgroup of index prime to p
    O := Subgroup(G, Concatenation(List(L, GeneratorsOfGroup)));
    if O <> Intersection(Filtered(NS, K -> Index(G,K) mod p <> 0)) then res.ex20 := res.ex20+1; fi;
  od; od; od;
P("lesson 04 theorem sweep, orders 2..36 (", cnt, " (G,N,p) cases): failures ", List(RecNames(res), x -> [x, res.(x)]));
Dg := Group((1,2,3,4),(1,3));
P("eg-inheritance-in-s4: Da contains V4 ", IsSubgroup(Dg, V));
for N in [A4, V] do for p in [2,3] do
  hom := NaturalHomomorphismByNormalSubgroup(S4,N); S := [Dg, P3][p-1];
  P("eg-inheritance row N=", Size(N), " p=", p, ": |P/\\N| ", Size(Intersection(S,N)), " |PN/N| ", Size(Image(hom,S)), " n_p(N) ", np(N,p), " n_p(G/N) ", np(Image(hom),p), " n_p(G) ", np(S4,p)); od; od;
P("eg-self-normalising: [|S|, |N(S)|, n2, [G:S]] for S3, A4, S4, A5: ", List([S3, A4, S4, A5], G -> [Size(SylowSubgroup(G,2)), Size(Normalizer(G,SylowSubgroup(G,2))), np(G,2), Index(G,SylowSubgroup(G,2))]));
P("eg-self-normalising A5: N(V fixing 5) = A4 on 1..4? ", Normalizer(A5, V) = AlternatingGroup(4), " N(A4) = A4? ", Normalizer(A5, AlternatingGroup(4)) = AlternatingGroup(4), " #conjugates of A4 ", Size(ConjugacyClassSubgroups(A5, AlternatingGroup(4))));
P("false-intersection: S3 <(12)> /\\ <(13)> size ", Size(Intersection(Group((1,2)),Group((1,3)))), " |PH| ", Size(Set(List(Cartesian([(),(1,2)],[(),(1,3)]), x -> LP(x[1],x[2])))), "; (23)<(12)>(23) = <(13)>? ", LConjSub(Group((1,2)),(2,3)) = Group((1,3)));
H6 := Group((1,2,3),(1,2)(4,5));
P("false-sylow-count-divides: n3(A4) = ", np(A4,3), " n3(A5) = ", np(A5,3), "; |<(123),(12)(45)>| = ", Size(H6), " n2 = ", np(H6,2), " n2(A5) = ", np(A5,2));
res := [];
for n in [1..60] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for p in PrimesOf(Maximum(n,2)) do k := np(G,p);
    for H in List(ConjugacyClassesSubgroups(G), Representative) do if k mod np(H,p) <> 0 then Add(res, [n,i,p,Size(H),np(H,p),k]); break; fi; od; od; od; od;
P("false-sylow-count-divides: groups of order <=60 with n_p(H) not dividing n_p(G) [n,i,p,|H|,n_p(H),n_p(G)]: ", res);
Q2 := Group((1,2)(3,4));
P("false-frattini-for-any: (123)(12)(34)(123)^-1 = ", LConj((1,2,3),(1,2)(3,4)), " N_A4(Q) = V? ", Normalizer(A4,Q2) = V, " V N(Q) = A4? ", ClosureGroup(V, Normalizer(A4,Q2)) = A4, "; number of V-classes of order-2 subgroups of V / size of the A4-class of Q: ", Length(Filtered(ConjugacyClassesSubgroups(V), c -> Size(Representative(c)) = 2)), " / ", Size(ConjugacyClassSubgroups(A4, Q2)));
P("false-frattini-without-normality: N_S3(<(12)>) = <(12)>? ", Normalizer(S3, Group((1,2))) = Group((1,2)), "; (13)(12)(13) = ", LConj((1,3),(1,2)));
D4p := Group((1,2,3,4),(2,4)); N4 := Group((1,3)(2,4),(1,3)); K := Group((2,4));
P("false-normal-in-normal: |D4| ", Size(D4p), " N normal in D4 ", IsNormal(D4p,N4), " K normal in N ", IsNormal(N4,K), " K normal in D4 ", IsNormal(D4p,K), " r s r^-1 = ", LConj((1,2,3,4),(2,4)), " (claim (3,1))");
hom := NaturalHomomorphismByNormalSubgroup(S4, V);
P("false-one-half: S4, V, P=<(12)>: |PV/V| = ", Size(Image(hom, Group((1,2)))), " |S4/V| = 6, |P/\\V| = ", Size(Intersection(Group((1,2)),V)));
# Exercises
Zc := Subgroup(D6, [r^3]); hom := NaturalHomomorphismByNormalSubgroup(D6, Zc); Qt := Image(hom);
P2 := Subgroup(D6, [r^3, s]);
P("Ex 1 D6, Z=<r^3>: P2=<r^3,s> Sylow? ", Size(P2) = 4, " |P2/\\Z| ", Size(Intersection(P2,Zc)), " |P2Z/Z| ", Size(Image(hom,P2)), " n2(D6), n2(Z), n2(D6/Z) = ", [np(D6,2), np(Zc,2), np(Qt,2)], "; p=3: |P/\\Z| ", Size(Intersection(Subgroup(D6,[r^2]),Zc)), " |PZ/Z| ", Size(Image(hom,Subgroup(D6,[r^2]))), " n3s ", [np(D6,3), np(Zc,3), np(Qt,3)]);
H4 := Stabilizer(S4, 4);
P("Ex 3: Da/\\H, Db/\\H, Dc/\\H = ", List([Da,Db,Dc], T -> Intersection(T,H4)), " n2(H) = ", np(H4,2), " bijection? ", Set(List([Da,Db,Dc], T -> Intersection(T,H4))) = Set(SylAll(H4,2)));
P("Ex 4: self-normalising primes for D_n, n=3..40: exceptions to 'exactly p=2': ", Filtered([3..40], n -> List(PrimesOf(2*n), p -> Normalizer(Dih(n), SylowSubgroup(Dih(n),p)) = SylowSubgroup(Dih(n),p)) <> List(PrimesOf(2*n), p -> p = 2)));
res := 0;
for n in [35, 70, 105, 140, 175] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for N in Filtered(NormalSubgroups(G), N -> Size(N) = 35) do
    if not ForAll(AllSubgroups(N), K -> IsNormal(G,K)) then res := res+1; fi; od; od; od;
P("Ex 6 groups of order 35,70,105,140,175 with a normal subgroup of order 35: failures ", res);
P("Ex 8 S3, A3: n2(S3) = ", np(S3,2), " n2(S3/A3) = ", np(S3/AlternatingGroup(3),2));
P("Ex 9 S4: H=Stab(4), <(123)> normal in H ", IsNormal(H4,P3), " normal in S4 ", IsNormal(S4,P3));
S33 := DirectProduct(S3, S3); e1 := Embedding(S33,1); e2 := Embedding(S33,2);
DeltaS := Group(Image(e1,(1,2))*Image(e2,(1,2)));
P("Ex 10 S3xS3: DeltaS a product A x B? ", ForAny(AllSubgroups(S3), A -> ForAny(AllSubgroups(S3), B -> ClosureGroup(Image(e1,A), Image(e2,B)) = DeltaS)), "; in <(12)>x<(12)> ", IsSubgroup(ClosureGroup(Image(e1,Group((1,2))),Image(e2,Group((1,2)))), DeltaS), " n2, n3 = ", [np(S33,2), np(S33,3)]);
P("Ex 17 number of groups of order 45: ", NrSmallGroups(45), " ", List(AllSmallGroups(45), StructureDescription));
P("Ex 19 table (n_p(N), n_p(G/N), n_p(G)): ", List([[S4,A4],[S4,V],[D6,Zc],[S3,AlternatingGroup(3)]], x -> List([2,3], p -> [np(x[2],p), np(x[1]/x[2],p), np(x[1],p)])));
OGp := function(G,p) return Subgroup(G, Concatenation(List(SylAll(G,p), GeneratorsOfGroup))); end;
P("Ex 20 sizes of O(G,p): S3 ", [Size(OGp(S3,2)), Size(OGp(S3,3))], " A4 ", [Size(OGp(A4,2)), Size(OGp(A4,3))], " S4 ", [Size(OGp(S4,2)), Size(OGp(S4,3))], " A5 ", [Size(OGp(A5,2)), Size(OGp(A5,3))], " D5 ", [Size(OGp(Dih(5),2)), Size(OGp(Dih(5),5))], " (claim 6,3; 4,12; 24,12; 60,60; 10,5)");
P("time so far ", Runtime() - T0);

P("==== 05-sylow-in-concrete-groups ====");
Splits := [[[1,2],[3,4]], [[1,3],[2,4]], [[1,4],[2,3]]];
PPi := List(Splits, Pi -> Stabilizer(S4, Set(List(Pi, Set)), OnSetsSets));
P("pair-squares-and-lines: P_Pi orders ", List(PPi, Size), " = Syl2(S4)? ", Set(PPi) = Set(SylAll(S4,2)), " P_13|24 = square symmetries <(1234),(13)>? ", PPi[2] = Da, " N(P)=P? ", List(PPi, K -> Normalizer(S4,K) = K), "; (13) keeps only 13|24? ", List(PPi, K -> (1,3) in K));
F3 := GF(3); G := GL(2,3); one := One(F3);
U := Group([[one, one],[0*one, one]]); B := Group(Filtered(AsList(G), g -> g[2][1] = 0*one));
P("pair/eg-gl2-f3: |GL2(F3)| = ", Size(G), " |U| = ", Size(U), " n3 = ", np(G,3), " N(U) = B (upper triangular)? ", Normalizer(G,U) = B, " |B| = ", Size(B));
lines := [[1,0],[0,1],[1,1],[1,-1]]*one;
LineOf := v -> First([1..4], i -> RankMat([v, lines[i]]) = 1);
ActLines := g -> PermList(List([1..4], i -> LineOf(g*lines[i])));   # column action g v
lam := GroupHomomorphismByImages(G, SymmetricGroup(4), GeneratorsOfGroup(G), List(GeneratorsOfGroup(G), ActLines));
P("eg-gl2-f3: action on lines is a homomorphism? ", lam <> fail, " kernel = {+-I}? ", lam <> fail and Kernel(lam) = Group(-One(G)), " image size ", Size(Image(lam)));
Mono := Filtered(AsList(G), g -> ForAll(Flat(g), x -> x <> 0*one) = false and Number(Flat(g), x -> x <> 0*one) = 2);
w := [[1,1],[1,-1]]*one; Sg := Group(Concatenation(Mono, [w]));
x := [[1,1],[-1,1]]*one; h := [[1,0],[0,-1]]*one;
P("eg-gl2-f3: n2 = ", np(G,2), " S = <monomial +-1, w>: order ", Size(Sg), " Sylow? ", Size(Sg) = 16, " self-normalising ", Normalizer(G,Sg) = Sg, " x in S ", x in Sg, " order x ", Order(x), " h x h^-1 = x^3? ", h*x*h^-1 = x^3, " S = <x,h> ", Group(x,h) = Sg, " Z(S) = +-I ", Centre(Sg) = Group(-One(G)), " #order 2 ", Number(Sg, y -> Order(y) = 2), " abelian ", IsAbelian(Sg), " IdGroup ", IdGroup(Sg), " (SD16 = [16,8], D16 = [16,7]); #order-2 in D16 ", Number(DihedralGroup(16), y -> Order(y) = 2));
P("eg-gl2-f3: Sylow 2 inside B? ", ForAny(SylAll(G,2), K -> IsSubgroup(B,K)), "; |GL2(F2)| ", Size(GL(2,2)), " |GL1(F3)| ", Size(GL(1,3)));
c := (1,2,3,4,5); A4f := AlternatingGroup(4);
P("eg-a5: N(V) = A4 on {1..4}? ", Normalizer(A5,V) = A4f, " c (12)(34) c^-1 = ", LConj(c,(1,2)(3,4)), " (claim (2,3)(4,5)); N(<(123)>) = <(123),(12)(45)>? ", Normalizer(A5,Group((1,2,3))) = Group((1,2,3),(1,2)(4,5)), " (12)(45)(123)(12)(45) = ", LConj((1,2)(4,5),(1,2,3)), "; N(<c>) = <c,(25)(34)>? ", Normalizer(A5,Group(c)) = Group(c,(2,5)(3,4)), " conj c = ", LConj((2,5)(3,4),c));
allSyl := Concatenation(List([2,3,5], p -> SylAll(A5,p)));
P("eg-a5: every non-identity element in exactly one Sylow subgroup? ", ForAll(AsList(A5), y -> y = () or Number(allSyl, K -> y in K) = 1), " n2,n3,n5 ", [np(A5,2),np(A5,3),np(A5,5)]);
Vp := function(n, p) local e, q; e := 0; q := p; while q <= n do e := e + Int(n/q); q := q*p; od; return e; end;
res := [];
for p in [2,3,5,7,11] do for n in [1..300] do
  if Vp(n,p) <> (n - Sum(CoefficientsQadic(n,p)))/(p-1) or (n <= 400 and p^Vp(n,p) <> p^PValuation(Factorial(n),p)) then Add(res,[n,p]); fi; od; od;
P("sylow-of-sn part 1 (Legendre) p<=11, n<=300: failures ", res);
# W_k: triangular maps on points 0..p^k-1 (GAP points 1..p^k)
Tri := function(p, k, j, a, val)   # f_j = val at digit-prefix a (list of length j-1), 0 elsewhere; others 0
  return PermList(List([0..p^k-1], function(x) local d; d := Reversed(CoefficientsQadic(x, p)); while Length(d) < k do d := Concatenation([0], d); od;
    if d{[1..j-1]} = a then d[j] := (d[j] + val) mod p; fi;
    return Sum([1..k], t -> d[t]*p^(k-t)) + 1; end)); end;
Wk := function(p, k) return Group(Concatenation(List([1..k], j -> List(Tuples([0..p-1], j-1), a -> Tri(p,k,j,a,1))))); end;
P("sylow-of-sn part 2: |W_k| vs p^(1+p+..+p^(k-1)) vs Sylow of S_{p^k}: ", List([[2,1],[2,2],[2,3],[2,4],[3,1],[3,2],[3,3],[5,2]], pk -> [pk, Size(Wk(pk[1],pk[2])), pk[1]^Sum([0..pk[2]-1], i -> pk[1]^i), Size(SylowSubgroup(SymmetricGroup(pk[1]^pk[2]), pk[1]))]));
W2 := Wk(2,2);
P("sylow-of-sn: W_2 (p=2) on 4 points is dihedral of order 8? ", IdGroup(W2) = IdGroup(DihedralGroup(8)));
res := [];
for p in [2,3,5] do for n in [1..20] do
  pts := 0; gens := [];
  for j in Reversed([0..Length(CoefficientsQadic(n,p))-1]) do
    for t in [1..CoefficientsQadic(n,p)[j+1]] do
      if j >= 1 then Append(gens, List(GeneratorsOfGroup(Wk(p,j)), g -> PermList(Concatenation([1..pts], List([1..p^j], y -> (y^g) + pts))))); fi;
      pts := pts + p^j; od; od;
  if Size(Group(Concatenation(gens, [()]))) <> p^Vp(n,p) then Add(res, [n,p]); fi; od; od;
P("sylow-of-sn part 4: block construction has order p^e, p in {2,3,5}, n<=20: failures ", res);
res := [];
for p in [3,5,7,11] do Spp := SymmetricGroup(p); Pp := Group(PermList(Concatenation([2..p],[1])));
  Aff := Group(Concatenation(GeneratorsOfGroup(Pp), [PermList(List([0..p-1], y -> (PrimitiveRootMod(p)*y) mod p + 1))]));
  Add(res, [p, np(Spp,p) = Factorial(p-2), Number(Spp, y -> Order(y) = p) = Factorial(p-1), Centralizer(Spp, Pp.1) = Pp, Normalizer(Spp, Pp) = Aff, Size(Aff) = p*(p-1)]); od;
P("sylow-of-sp parts 1-3, p=3,5,7,11: ", res);
P("sylow-of-sp Wilson for primes < 200: failures ", Filtered(Primes{[1..46]}, p -> (Factorial(p-1) + 1) mod p <> 0));
Flags := function(n, q) return Product([1..n], i -> (q^i - 1)/(q - 1)); end;
res := [];
for nq in [[1,2],[2,2],[2,3],[2,4],[2,5],[2,7],[3,2],[3,3],[4,2]] do n := nq[1]; q := nq[2]; G := GL(n,q); F := GF(q);
  Um := Group(Filtered(AsList(G), g -> ForAll([1..n], i -> g[i][i] = One(F) and ForAll([1..i-1], j -> g[i][j] = Zero(F)))) );
  Bm := Filtered(AsList(G), g -> ForAll([1..n], i -> ForAll([1..i-1], j -> g[i][j] = Zero(F))));
  pp := SmallestRootInt(q);
  Add(res, [nq, Size(G) = q^(n*(n-1)/2)*Product([1..n], i -> q^i-1), Size(Um) = q^(n*(n-1)/2), Size(Um) = Size(SylowSubgroup(G,pp)), Set(AsList(Normalizer(G,Um))) = Set(Bm), np(G,pp) = Flags(n,q)]); od;
P("sylow-of-gl [n,q], |G| formula, |U|, U Sylow, N(U)=B, n_p = #flags: ", res);
res := [];
for n in [3..60] do D := Dih(n); rs := DihRS(D); r := rs[1]; s := rs[2]; a := PValuation(n,2); k := n/2^a;
  ok := np(D,2) = k;
  for j in [0..k-1] do Hj := Subgroup(D, [r^k, LP(s, r^j)]);
    ok := ok and Size(Hj) = 2^(a+1) and Hj in SylAll(D,2);
    if a = 0 then ok := ok and IsCyclic(Hj); elif a = 1 then ok := ok and IdGroup(Hj) = [4,2]; else ok := ok and IdGroup(Hj) = IdGroup(DihedralGroup(2^(a+1))); fi; od;
  for p in Filtered(PrimesOf(n), p -> p > 2) do b := PValuation(n,p);
    ok := ok and np(D,p) = 1 and SylowSubgroup(D,p) = Subgroup(D,[r^(n/p^b)]); od;
  ok := ok and (ForAll(PrimesOf(2*n), p -> IsCyclic(SylowSubgroup(D,p))) = IsOddInt(n));
  if not ok then Add(res, n); fi; od;
P("sylow-of-dihedral parts 1-3, n=3..60: failures ", res);
P("false-unitriangular: |GL2(F3)| Sylow 2 order ", Size(SylowSubgroup(GL(2,3),2)));
res := [];
for n in [4..10] do Sy := SylowSubgroup(SymmetricGroup(n),2); Add(res, [n, Size(Sy), IdGroup(Sy) = IdGroup(DihedralGroup(Size(Sy)))]); od;
Sy6 := SylowSubgroup(SymmetricGroup(6),2);
P("false-sylow-2-of-sn-is-dihedral [n, |Syl2|, dihedral?]: ", res, "; S6 Syl2 iso D4xC2? ", IdGroup(Sy6) = IdGroup(DirectProduct(DihedralGroup(8),CyclicGroup(2))), " |Z| ", Size(Centre(Sy6)), " max element order of S8 ", Maximum(List(ConjugacyClasses(SymmetricGroup(8)), cl -> Order(Representative(cl)))));
P("false-disjoint-cycles: |<(12),(34)>| = ", Size(Group((1,2),(3,4))), "; p^p vs p+1 for p=2,3,5: ", List([2,3,5], p -> [p^p, Vp(p^2,p)]));
P("false-n-cycle-count: n=4: #subgroups gen by 4-cycles ", Size(Set(List(Filtered(S4, y -> Order(y) = 4), y -> Group(y)))), "; (n-1)!/phi(n) mod n for n=2..8: ", List([2..8], n -> [n, Factorial(n-1)/Phi(n), (Factorial(n-1)/Phi(n)) mod n]));
P("Ex 1: v_p(10!) p=2,3,5,7: ", List([2,3,5,7], p -> Vp(10,p)), " (claim 8,4,2,1); v2, v3 of 100!: ", [Vp(100,2), Vp(100,3)], " (claim 97,48)");
P("Ex 2 S5: n2,n3,n5 ", [np(S5,2),np(S5,3),np(S5,5)], " normaliser orders ", List([2,3,5], p -> Size(Normalizer(S5,SylowSubgroup(S5,p)))), " (claim 15,10,6; 8,12,20)");
S7 := SymmetricGroup(7);
P("Ex 3: n7(S7) = ", np(S7,7), " normaliser ", Size(Normalizer(S7,SylowSubgroup(S7,7))), " 6! mod 7 = ", Factorial(6) mod 7);
G := GL(3,2);
P("Ex 4 GL3(F2): ", [Size(G), Size(SylowSubgroup(G,2)), np(G,2), Size(Normalizer(G,SylowSubgroup(G,2)))], " (claim 168,8,21,8)");
P("Ex 5 (b) D12: n2 = ", np(Dih(12),2));
res := [];
for n in [2..30] do for p in PrimesOf(Factorial(n)) do Sy := SylowSubgroup(SymmetricGroup(n),p);
  if IsCyclic(Sy) and Size(Sy) >= p^2 then Add(res, [n,p]); fi; od; od;
P("Ex 6 n<=30: S_n with cyclic Sylow of order >= p^2: ", res);
G := GL(2,3);
P("Ex 8 GL2(F3): #elements of order 3 = ", Number(G, y -> Order(y) = 3), " of which in U: ", Number(U, y -> Order(y) = 3));
P("Ex 10 element orders: A5 ", Set(List(A5, Order)), " S6 has order 6 element (12)(345): ", Order((1,2)(3,4,5)), " GL2(F3) orders ", Set(List(G, Order)), " order of -u ", Order(-[[1,1],[0,1]]*one));
Q := Group((1,2)(3,4),(1,3)(2,4),(1,2)(5,6),(1,3,2,4)(5,6)); A6 := AlternatingGroup(6);
P("Ex 13 Q: size ", Size(Q), " elements ", AsSSortedList(Q), " in A6 ", IsSubgroup(A6,Q), " iso D4 ", IdGroup(Q) = [8,3], " n2(A6) = ", np(A6,2));
SL23 := SL(2,3); i2 := [[0,-1],[1,0]]*one; j2 := [[1,1],[1,-1]]*one; k2 := i2*j2;
Q8m := Group(i2, j2);
P("Ex 14: det i, det j ", [DeterminantMat(i2), DeterminantMat(j2)], " k = ", k2, " i^2=j^2=k^2=-I ", [i2^2, j2^2, k2^2] = List([1..3], t -> -One(G)), " ji = -k ", j2*i2 = -k2, " <i,j> iso Q8 ", IdGroup(Q8m) = [8,4], " normal in SL2(3) ", IsNormal(SL23, Q8m), " n2(SL2(3)) = ", np(SL23,2));
res := [];
for p in [2,3,5] do W2 := Wk(p,2); Add(res, [p, Collected(List(W2, Order)), (p-1)^2*p^(p-1), p^p - 1 + (p-1)*p^(p-1)]); od;
P("Ex 16 W_2 element orders [p, collected, claim #order p^2, claim #order p]: ", res);
P("Ex 17(a) n2(S_n), odd part of n!, n=2..6: ", List([2..6], n -> [np(SymmetricGroup(n),2), Factorial(n)/2^Vp(n,2)]));
P("Ex 17(b) Sylow 2 of S_n self-normalising, n=2..10: ", List([2..10], n -> Normalizer(SymmetricGroup(n), SylowSubgroup(SymmetricGroup(n),2)) = SylowSubgroup(SymmetricGroup(n),2)));
P("Ex 17(c) odd p, p<=n<=10: Sylow p of S_n self-normalising in some case? ", ForAny([3,5,7], p -> ForAny([p..10], n -> Normalizer(SymmetricGroup(n), SylowSubgroup(SymmetricGroup(n),p)) = SylowSubgroup(SymmetricGroup(n),p))));
S6 := SymmetricGroup(6);
P("Ex 18(c) m with Stab({1..m}) containing a Sylow 2 of S6: ", Filtered([1..5], m -> Size(Stabilizer(S6,[1..m],OnSets)) mod 16 = 0), "; C(6,m) ", List([1..5], m -> Binomial(6,m)));
res := [];
for pn in [[2,2],[2,3],[3,2],[3,3],[5,2],[2,4]] do p := pn[1]; n := pn[2]; G := GL(n,p); S := SylowSubgroup(G,p);
  Add(res, [pn, Normalizer(G,S) = S, Flags(n,p) mod p]); od;
P("Ex 19 (a),(b) [p,n], self-normalising?, #flags mod p: ", res);
P("Ex 19(c) GL2(F_p), p=2,3,5,7: pairwise intersections of Sylow p: ", List([2,3,5,7], p -> Set(List(Combinations(SylAll(GL(2,p),p),2), x -> Size(Intersection(x[1],x[2]))))));
P("time so far ", Runtime() - T0);

P("==== 06-order-pq ====");
GMNT := function(m, n, t) local F, a, b; F := FreeGroup("a","b"); a := F.1; b := F.2;
  return F / [a^m, b^n, b*a*b^-1*a^-t]; end;
AffPQ := function(p, q) local u; u := First([2..q-1], x -> PowerMod(x, p, q) = 1);
  return Group(PermList(List([0..q-1], x -> (x+1) mod q + 1)), PermList(List([0..q-1], x -> (u*x) mod q + 1))); end;
P("pair: groups of order 15: ", List(AllSmallGroups(15), StructureDescription), "; Aff_3(7): order ", Size(AffPQ(3,7)), " element orders ", Collected(List(AffPQ(3,7), Order)), " n3 ", np(AffPQ(3,7),3), " n7 ", np(AffPQ(3,7),7), "; c with c^3=1 mod 5: ", Filtered([1..4], c -> PowerMod(c,3,5) = 1), " mod 7: ", Filtered([1..6], c -> PowerMod(c,3,7) = 1));
Semi := function(pq) return Filtered(AllSmallGroups(pq), G -> not IsAbelian(G)); end;
res := [];
for pq in Filtered([6..200], n -> Length(Factors(n)) = 2 and Factors(n)[1] < Factors(n)[2]) do
  p := Factors(pq)[1]; q := Factors(pq)[2]; L := AllSmallGroups(pq); div := (q-1) mod p = 0;
  if Length(L) <> 1 + Number([div], x -> x) then Add(res, ["count", pq]); fi;
  for G in L do Qs := SylowSubgroup(G,q);
    if np(G,q) <> 1 or not ForAll(G, x -> Order(x) <> q or x in Qs) then Add(res, ["part1", pq]); fi;
    if not (np(G,p) in [1,q]) or (np(G,p) = 1) <> IsCyclic(G) or IsCyclic(G) <> IsAbelian(G) then Add(res, ["part3", pq]); fi;
    if np(G,p) = q and not ForAll(G, x -> x in Qs or Order(x) = p) then Add(res, ["part3b", pq]); fi;
    if np(G,p) = q and not div then Add(res, ["part4", pq]); fi;
    if not IsAbelian(G) then
      if Size(Centre(G)) <> 1 or Length(ConjugacyClasses(G)) <> p + (q-1)/p or DerivedSubgroup(G) <> Qs then Add(res, ["Ex12", pq]); fi;
      if IdGroup(G) <> IdGroup(AffPQ(p,q)) then Add(res, ["affine", pq]); fi;
      ts := Filtered([2..q-1], t -> PowerMod(t,p,q) = 1);
      if pq <= 100 and Length(Set(List(ts, t -> IdGroup(GMNT(q,p,t))))) <> 1 then Add(res, ["presentation", pq]); fi;
      if pq <= 100 and Size(AutomorphismGroup(G)) <> q*(q-1) then Add(res, ["Ex16", pq]); fi;
    fi; od;
  if div and q <= 31 then Aq := Group(PermList(List([0..q-1], x -> (x+1) mod q + 1)), PermList(List([0..q-1], x -> (PrimitiveRootMod(q)*x) mod q + 1)));
    Lpq := Filtered(List(ConjugacyClassesSubgroups(Aq), c -> [Representative(c), Size(c)]), x -> Size(x[1]) = pq);
    if Length(Lpq) <> 1 or Lpq[1][2] <> 1 then Add(res, ["Ex15", pq]); fi; fi;
od;
P("order-pq theorems sweep over all orders pq <= 200 (p<q): number of groups, parts 1,3,4 of the structure theorem, Ex 12 (centre, classes, commutators), non-abelian = Aff_p(q), presentations G_t all isomorphic (pq<=100), |Aut| = q(q-1) (pq<=100), Ex 15 (q<=31): failures ", res);
res := [];
for p in [2,3,5,7] do for q in Filtered([2..60], IsPrimeInt) do
  R := Filtered([1..q-1], t -> PowerMod(t,p,q) = 1);
  if (q-1) mod p = 0 then if Length(R) <> p or not ForAll(Difference(R,[1]), u -> Set(List([0..p-1], k -> PowerMod(u,k,q))) = R) then Add(res,[p,q]); fi;
  elif R <> [1] then Add(res,[p,q]); fi; od; od;
P("roots-of-one-mod-q p in {2,3,5,7}, q<=60: failures ", res);
A37 := AffPQ(3,7); A511 := AffPQ(5,11);
P("eg-affine-maps: Aff_3(7) order ", Size(A37), " element orders ", Collected(List(A37, Order)), "; R mod 11 for p=5: ", Filtered([1..10], t -> PowerMod(t,5,11) = 1), " powers of 3 mod 11: ", List([1..5], k -> PowerMod(3,k,11)), "; Aff_5(11) order ", Size(A511), " element orders ", Collected(List(A511, Order)), " n5 ", np(A511,5), "; groups of order 33: ", NrSmallGroups(33));
P("eg-affine-maps: beta alpha beta^-1 = alpha^2 (lesson composition)? ", LConj(PermList(List([0..6], x -> (2*x) mod 7 + 1)), PermList(List([0..6], x -> (x+1) mod 7 + 1))) = PermList(List([0..6], x -> (x+2) mod 7 + 1)));
A23 := AffPQ(2,3);
P("eg-order-2q-dihedral: Aff_2(q) = D_q for q=3,5,7,11,13? ", List([3,5,7,11,13], q -> IdGroup(AffPQ(2,q)) = IdGroup(Dih(q))), " Aff_2(3) = S3 ", A23 = SymmetricGroup(3));
L1 := Filtered([2..100], n -> Length(Factors(n)) = 2 and Factors(n)[1] < Factors(n)[2] and NrSmallGroups(n) = 1);
L2 := Filtered([2..60], n -> Length(Factors(n)) = 2 and Factors(n)[1] < Factors(n)[2] and NrSmallGroups(n) = 2);
P("eg-orders-with-one-group: pq<=100 with one group ", L1, "; pq<=60 with two ", L2, " odd ones ", Filtered(L2, IsOddInt), "; groups of order 85: ", NrSmallGroups(85));
P("false-presentation-with-any-t: |G(5,2,2)| = ", Size(GMNT(5,2,2)), " |G(7,3,3)| = ", Size(GMNT(7,3,3)), "; order 6: t^2 mod 3 for t=1,2 ", List([1,2], t -> t^2 mod 3));
res := [];
for p in [2,3,5] do for q in Filtered([3..23], IsPrimeInt) do if p < q then for t in [1..q-1] do
  if PowerMod(t,p,q) <> 1 and Size(GMNT(q,p,t)) <> p then Add(res, [p,q,t]); fi; od; fi; od; od;
P("false-presentation: t^p <> 1 mod q gives order p, p in {2,3,5}, q<=23: failures ", res);
P("false-different-t: G(7,3,2) iso G(7,3,4)? ", IdGroup(GMNT(7,3,2)) = IdGroup(GMNT(7,3,4)), " IdGroup ", IdGroup(GMNT(7,3,2)));
P("false-composite-exponent: |G(5,4,t)| t=1..4: ", List([1..4], t -> Size(GMNT(5,4,t))), " centre orders t=4,2,3: ", List([4,2,3], t -> Size(Centre(Image(IsomorphismPermGroup(GMNT(5,4,t)))))), " G(5,4,2) iso G(5,4,3) iso F20 (SmallGroup(20,3))? ", [IdGroup(GMNT(5,4,2)), IdGroup(GMNT(5,4,3))]);
P("false-composite-exponent: least qn: admissible t<>1 with t^n=1 mod q (q prime, n composite), qn<20: ", List(Filtered(Cartesian(Filtered([2..19],IsPrimeInt), [4,6,8,9]), x -> x[1]*x[2] < 20), x -> [x, Filtered([2..x[1]-1], t -> PowerMod(t,x[2],x[1]) = 1)]));
P("false-composite-modulus: |G(8,2,t)| and #order-2 elements for t=3,5,7: ", List([3,5,7], t -> [t, Size(GMNT(8,2,t)), Number(Image(IsomorphismPermGroup(GMNT(8,2,t))), x -> Order(x) = 2)]), " (claim 9 for t=7, 5 for t=3, 3 for t=5); m<8 with >=2 t<>1, t^2=1: ", Filtered([2..7], m -> Number([2..m-1], t -> t^2 mod m = 1) >= 2));
P("false-order-p-squared: V4 cyclic? ", IsCyclic(ElementaryAbelianGroup(4)), "; false-divisibility: C6 n2 = ", np(CyclicGroup(6),2));
P("Ex 1 numbers of groups: ", List([15,21,22,33,35,39,55,77,85,91,93], n -> [n, NrSmallGroups(n)]));
P("Ex 2(a) t^3=1 mod 13: ", Filtered([1..12], t -> PowerMod(t,3,13) = 1), " t^5=1 mod 11: ", Filtered([1..10], t -> PowerMod(t,5,11) = 1), " t^5=1 mod 31: ", Filtered([1..30], t -> PowerMod(t,5,31) = 1));
P("Ex 2(b) |G(13,3,3)|, |G(11,5,3)|, |G(31,5,2)| and abelian?: ", List([[13,3,3],[11,5,3],[31,5,2]], x -> [Size(GMNT(x[1],x[2],x[3])), IsAbelian(GMNT(x[1],x[2],x[3]))]));
G55 := First(AllSmallGroups(55), G -> not IsAbelian(G));
P("Ex 3 non-abelian 55: element orders ", Collected(List(G55, Order)), " subgroups by order ", Collected(List(AllSubgroups(G55), Size)), " total ", Length(AllSubgroups(G55)));
res := [];
for q in Filtered([3..61], IsPrimeInt) do for G in AllSmallGroups(2*q) do k := Number(G, x -> Order(x) = 2); if k > 1 and k <> q then Add(res, [q, k]); fi; od; od;
P("Ex 4 (a) 85 abelian: ", List(AllSmallGroups(85), IsAbelian), " (b) C21 abelian with 3 | 6 ", IsAbelian(CyclicGroup(21)), " (c) order 2q, q<=61, >1 involution but not q: ", res, " (d) non-abelian 39: ", Number(AllSmallGroups(39), G -> not IsAbelian(G)), " (e) order 21 with normal subgroup of order 3: cyclic? ", List(Filtered(AllSmallGroups(21), G -> ForAny(NormalSubgroups(G), N -> Size(N) = 3)), IsCyclic));
P("Ex 5 (a) A5 subgroup of order 15? ", ForAny(List(ConjugacyClassesSubgroups(A5), Representative), K -> Size(K) = 15), " (c) order of (123)(45678) = ", Order((1,2,3)(4,5,6,7,8)));
res := List(Filtered([1..49], IsOddInt), n -> [n, ForAny(AllSmallGroups(n), G -> not IsAbelian(G))]);
P("Ex 6 odd n <= 49 with a non-abelian group: ", List(Filtered(res, x -> x[2]), x -> x[1]));
P("Ex 8: conjugation by d^2 sends c to c^(4^2 mod 7) = c^", PowerMod(4,2,7));
P("Ex 10: 3*26 - 11*7 = ", 3*26 - 11*7, "; -4*26 + 15*7 = ", -4*26 + 15*7);
P("Ex 11: k in 0..4 with 3^k = 5 mod 11: ", Filtered([0..4], k -> PowerMod(3,k,11) = 5));
F := GMNT(11,5,3); G3 := Image(IsomorphismPermGroup(F)); iso := IsomorphismPermGroup(F); a := Image(iso, F.1); b := Image(iso, F.2);
P("Ex 11 (checked in G3): k with b^k a b^-k = a^5: ", Filtered([0..4], k -> b^k*a*b^-k = a^5), " (GAP products as written; G3 is an abstract group)");
res := [];
for pq in [[2,3],[2,5],[3,7],[2,7],[3,5],[2,11],[3,13]] do p := pq[1]; q := pq[2];
  cyc := First([1..p+q], n -> ForAny(Partitions(n), pa -> Lcm(pa) = p*q));
  nonab := fail; if (q-1) mod p = 0 then nonab := [First([1..q], n -> ForAny(Partitions(n), pa -> q in pa)), NrMovedPoints(AffPQ(p,q))]; fi;
  Add(res, [p*q, cyc, nonab]); od;
P("Ex 13 [pq, least n with element of order pq in S_n, least n with non-abelian subgroup of order pq]: ", res, " (claim p+q, q; third entry = [least n with an element of order q, degree of Aff_p(q)])");
res := [];
for m in [1..16] do for n in [1..5] do for t in [0..m-1] do
  if m*n <= 80 and Size(GMNT(m,n,t)) <> n*Gcd(m, t^n - 1) then Add(res, [m,n,t]); fi; od; od; od;
P("Ex 14(a): ", List([[7,3,2],[7,3,3],[9,2,4],[15,2,4],[12,2,5],[10,4,3]], x -> Size(GMNT(x[1],x[2],x[3]))), " (claim 21,3,6,30,24,40); formula n*gcd(m,t^n-1) sweep m<=16, n<=5, mn<=80: failures ", res);
P("time so far ", Runtime() - T0);

P("==== 07-forcing-a-normal-sylow ====");
Forced := function(n, p) local m; m := n/p^PValuation(n,p); return Filtered(DivisorsInt(m), d -> d mod p = 1) = [1]; end;
ForcedAt := n -> Filtered(PrimesOf(n), p -> Forced(n,p));
P("pair: 15 forced at ", ForcedAt(15), "; 12 forced at ", ForcedAt(12), "; n3(A4) ", np(A4,3), " n2(D6) ", np(Dih(6),2));
res := [];
for n in [2..200] do if not n in [128] then for p in ForcedAt(n) do
  if not ForAll([1..NrSmallGroups(n)], i -> np(SmallGroup(n,i),p) = 1) then Add(res, [n,p]); fi; od; fi; od;
P("forced-means-normal sweep n<=200 (128 skipped), all groups: failures ", res);
res := [];
for n in [2..200] do if not n in [128] then for p in PrimesOf(n) do a := PValuation(n,p); m := n/p^a;
  if m < p and not ForAll([1..NrSmallGroups(n)], i -> np(SmallGroup(n,i),p) = 1) then Add(res, ["index-below-p", n, p]); fi;
  if Length(PrimesOf(n)) = 2 and p = Maximum(PrimesOf(n)) and PValuation(n, Minimum(PrimesOf(n))) = 1 and not ForAll([1..NrSmallGroups(n)], i -> np(SmallGroup(n,i),p) = 1) then Add(res, ["pq^k", n]); fi;
od; fi; od;
P("index-below-p and order-p-times-q-power sweep n<=200 (128 skipped): failures ", res);
res := 0; cnt := 0;
for n in [2..100] do if n <> 64 then for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for p in PrimesOf(n) do a := PValuation(n,p); m := n/p^a; e := PValuation(Factorial(m),p); S := SylowSubgroup(G,p); K := Core(G,S); cnt := cnt+1;
    if Size(K) < p^(a-e) then res := res+1; fi;
    k := np(G,p); if k > 1 then Kn := Intersection(List(SylAll(G,p), Q -> Normalizer(G,Q)));
      if Kn = G or (Factorial(k) mod n <> 0 and Size(Kn) = 1) then res := res+1; fi; fi;
  od; od; fi; od;
P("normal-core-of-a-sylow and sylow-count-factorial sweep n<=100 (64 skipped), ", cnt, " (G,p): failures ", res);
P("eg-order-75: 75 forced at ", ForcedAt(75), " n3 over groups of order 75: ", List(AllSmallGroups(75), G -> np(G,3)), "; eg-order-85: forced at ", ForcedAt(85), " groups ", List(AllSmallGroups(85), StructureDescription));
P("eg-order-9982: 9982 = ", Factors(9982), " divisors of 1426 mod 7: ", List(DivisorsInt(1426), d -> [d, d mod 7]), " forced at ", ForcedAt(9982), "; 7 | 1426!? ", Factorial(1426) mod 7 = 0);
Unf := Filtered([2..10000], n -> not IsPrimePowerInt(n) and ForcedAt(n) = []);
P("eg-unforced-orders: first 12 ", Unf{[1..12]}, " number <=100 ", Number(Unf, n -> n <= 100), " smallest odd ", First(Unf, IsOddInt), " count <=10000 ", Length(Unf), " count <10000 ", Number(Unf, n -> n < 10000), " 10000 unforced ", 10000 in Unf);
P("eg-order-561: forced at ", ForcedAt(561), " divisors mod p: ", List([17,11,3], p -> [p, List(DivisorsInt(561/p), d -> d mod p)]), " groups of order 561 ", List(AllSmallGroups(561), StructureDescription));
P("false-unforced: 30 forced at ", ForcedAt(30), "; (n2,n3,n5) for groups of order 30 with names: ", List(AllSmallGroups(30), G -> [StructureDescription(G), np(G,2), np(G,3), np(G,5)]));
res := [];
for n in [2..12] do for p in PrimesOf(n) do a := PValuation(n,p); m := n/p^a;
  if m > 1 and ForAll(PrimesOf(m), q -> q < p) and ForAny(AllSmallGroups(n), G -> np(G,p) > 1) then Add(res, [n,p]); fi; od; od;
P("false-prime-factors-below-p: orders <=12 with witness [n,p]: ", res, " (claim only [12,3])");
res := [];
for n in [2..12] do if Length(PrimesOf(n)) = 2 then q := Maximum(PrimesOf(n));
  if ForAny(AllSmallGroups(n), G -> np(G,q) > 1) then Add(res, n); fi; fi; od;
P("false-larger-prime-to-a-power: orders <=12 of shape p^j q^k with non-normal Sylow q: ", res);
P("false-index-a-prime: <(12)> normal in S3 ", IsNormal(S3, Group((1,2))), " core ", Size(Core(S3, Group((1,2)))), " (13)(12)(13) = ", LConj((1,3),(1,2)));
res := [];
for n in [1..6] do for i in [1..NrSmallGroups(n)] do G := SmallGroup(n,i);
  for H in AllSubgroups(G) do k := Index(G,H); if Factorial(k) mod n = 0 and Size(Core(G,H)) > 1 then Add(res, [n,i,Size(H)]); fi; od; od; od;
P("false-factorial-converse: groups of order <=6 with |G| | [G:H]! and non-trivial core [n,i,|H|]: ", res);
P("Ex 1 forced at: 45 ", ForcedAt(45), " 63 ", ForcedAt(63), " 100 ", ForcedAt(100), " 108 ", ForcedAt(108));
P("Ex 2(a) allowed n_p for 9982: ", List([2,23,31], p -> [p, Filtered(DivisorsInt(9982/p), d -> d mod p = 1)]));
res := [];
for n in [2..2000] do for p in ForcedAt(n) do
  for d in Filtered(DivisorsInt(n), d -> d mod p = 0) do if not Forced(d,p) then Add(res, [n,d,p]); fi; od; od; od;
P("Ex 4(a) sweep n<=2000: divisor divisible by p not forced: ", res, "; (b) 15 forced at 5 ", Forced(15,5), " 30 forced at 5 ", Forced(30,5));
P("Ex 5 n5 values over groups of order 80: ", Set(List(AllSmallGroups(80), G -> np(G,5))));
A := [[0,-1],[1,-1]]*One(GF(5));
# affine maps v -> A^i v + b as 3x3 matrices acting on column vectors (v,1)
Aff3 := function(M, b) return [[M[1][1],M[1][2],b[1]],[M[2][1],M[2][2],b[2]],[0,0,1]]*One(GF(5)); end;
G75 := Group(Aff3(A,[0,0]), Aff3(A^0,[1,0]), Aff3(A^0,[0,1]));
P("Ex 6: A^3 = I? ", A^3 = A^0, " A <> I ", A <> A^0, " |G| = ", Size(G75), " n3 = ", np(G75,3));
P("Ex 7: groups of order 75 with cyclic Sylow 5: cyclic? ", List(Filtered(AllSmallGroups(75), G -> IsCyclic(SylowSubgroup(G,5))), IsCyclic), "; Ex 8: groups of order 45 abelian ", List(AllSmallGroups(45), IsAbelian));
P("Ex 9: groups of order 36 with non-normal Sylow 3: ", List(Filtered(AllSmallGroups(36), G -> np(G,3) > 1), G -> [StructureDescription(G), np(G,3), Size(Core(G, SylowSubgroup(G,3)))]));
G33A4 := DirectProduct(CyclicGroup(3),CyclicGroup(3),A4);
P("Ex 11: core orders of Sylow 3 over groups of order 108: ", Set(List(AllSmallGroups(108), G -> Size(Core(G, SylowSubgroup(G,3))))), "; C3xC3xA4: ", Size(Core(G33A4, SylowSubgroup(G33A4,3))));
res := [];
for G in AllSmallGroups(48) do
  if not ForAny(NormalSubgroups(G), N -> Size(N) = 16) then
    Add(res, ForAny(NormalSubgroups(G), N -> Size(N) = 8 and IdGroup(G/N) = [6,1])); else Add(res, "n16"); fi; od;
P("Ex 12 groups of order 48: normal 16, else normal 8 with quotient S3: ", Collected(res));
P("Ex 13: groups of order 561 cyclic: ", List(AllSmallGroups(561), IsCyclic));
P("Ex 14 (a) allowed n_p for p^k(4p+1), p<=13, k=1: ", List([2,3,5,7,11,13], p -> [p, Filtered(DivisorsInt(4*p+1), d -> d mod p = 1)]), " (b) n2 over order 18: ", Set(List(AllSmallGroups(18), G -> np(G,2))), " (c) n3 over 39: ", Set(List(AllSmallGroups(39), G -> np(G,3))), " (d) n5 over 105: ", Set(List(AllSmallGroups(105), G -> np(G,5))));
P("Ex 15 (a) ", First([2..100], n -> not IsPrimePowerInt(n) and ForcedAt(n) = []), " (b) smallest order with a group having no normal Sylow subgroup: ", First([2..60], n -> ForAny(AllSmallGroups(n), G -> ForAll(PrimesOf(n), p -> np(G,p) > 1))), " groups of order 24 with that: ", List(Filtered(AllSmallGroups(24), G -> ForAll([2,3], p -> np(G,p) > 1)), StructureDescription));
res := [];
for n in [2..300] do if Length(PrimesOf(n)) = 2 and not n in [128, 192, 256] then for p in PrimesOf(n) do
  if Forced(n,p) <> ForAll([1..NrSmallGroups(n)], i -> np(SmallGroup(n,i),p) = 1) then Add(res, [n,p]); fi; od; fi; od;
P("Ex 16 sweep p^a q^b <= 300 (192, 256 skipped): normal Sylow p in every group <=> forced at p: failures ", res, "; order 351 groups with n13 = 27: ", Number(AllSmallGroups(351), G -> np(G,13) = 27), "; A4 n3 ", np(A4,3), " S3xC3 n2 ", np(DirectProduct(S3,CyclicGroup(3)),2), " C3:C4 n2 ", np(SmallGroup(12,1),2));
P("time so far ", Runtime() - T0);

P("==== 08-counting-elements ====");
# affine group x -> a x + b of GF(q) with a in the subgroup of order d of GF(q)^*, as a permutation group on GF(q)
AffGrp := function(q, d) local F, els, gens, b;
  F := GF(q); els := AsList(F);
  gens := [PermList(List(els, x -> Position(els, Z(q)^((q-1)/d) * x)))];
  for b in Basis(F) do Add(gens, PermList(List(els, x -> Position(els, x + b)))); od;
  return Group(gens); end;
Census := G -> Collected(List(ConjugacyClasses(G), c -> [Order(Representative(c)), Size(c)])) ;
OrdCensus := function(G) local c, res, o; res := [];
  for c in ConjugacyClasses(G) do o := Order(Representative(c));
    if IsBound(res[o]) then res[o] := res[o] + Size(c); else res[o] := Size(c); fi; od;
  return List(PositionsBound(res), o -> [o, res[o]]); end;
NrPPowerNontriv := function(G, p) return Sum(Filtered(ConjugacyClasses(G), c -> Order(Representative(c)) > 1 and IsPrimePowerInt(Order(Representative(c))) and Order(Representative(c)) mod p = 0), Size); end;
NrOrd := function(G, d) return Sum(Filtered(ConjugacyClasses(G), c -> Order(Representative(c)) = d), Size); end;
AGL8 := AffGrp(8, 7);
P("pair 56: C56 (n2,n7) ", [np(CyclicGroup(56),2), np(CyclicGroup(56),7)], " AGL1(8) size ", Size(AGL8), " (n2,n7) ", [np(AGL8,2), np(AGL8,7)],
  " pairs over all groups of order 56: ", Set(List(AllSmallGroups(56), G -> [np(G,2), np(G,7)])));
P("pair 30: (n3,n5) over all groups of order 30: ", Set(List(AllSmallGroups(30), G -> [np(G,3), np(G,5)])), " 6*4+10*2 = ", 6*4+10*2);
# theorem elements-of-order-p and the no-room lemma, sweep
res := [];
for n in [2..100] do if not n in [64, 96] then for G in AllSmallGroups(n) do for p in PrimesOf(n) do
  if NrOrd(G,p) <> (p-1)*Length(Set(List(Filtered(ConjugacyClasses(G), c -> Order(Representative(c)) = p), c -> 0))) * 0 + NrOrd(G,p) then Add(res, [n,p]); fi;
  # no-room lemma
  if Size(G) - 1 - NrPPowerNontriv(G,p) >= Size(G) - p^PValuation(n,p) and np(G,p) <> 1 then Add(res, ["noroom", n, p]); fi;
  if PValuation(n,p) = 1 and NrOrd(G,p) <> np(G,p)*(p-1) then Add(res, ["part3", n, p]); fi;
od; od; fi; od;
P("elements-of-order-p part 3 and no-room lemma sweep n<=100 (64, 96 skipped): failures ", res);
res := [];
for n in [2..60] do for G in AllSmallGroups(n) do for p in PrimesOf(n) do
  if NrOrd(G,p) <> (p-1)*Number(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = p, c -> 1) then fi;
  if NrOrd(G,p) <> (p-1)*Sum(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = p), Size) then Add(res, [n,p]); fi;
od; od; od;
P("elements-of-order-p part 2 sweep n<=60: failures ", res);
# order p^2 q
res := []; ords := [];
for n in [2..500] do
  f := Collected(Factors(n));
  if Length(f) = 2 and SortedList(List(f, x -> x[2])) = [1,2] then
    p := First(f, x -> x[2] = 2)[1]; q := First(f, x -> x[2] = 1)[1]; Add(ords, n);
    for G in AllSmallGroups(n) do
      if p > q and np(G,p) <> 1 then Add(res, ["a", n]); fi;
      if p < q and not (np(G,q) = 1 or (np(G,q) = p^2 and np(G,p) = 1)) then Add(res, ["b", n]); fi;
      if p < q and np(G,q) <> 1 and n <> 12 then Add(res, ["second-alt-not-12", n]); fi;
    od; fi; od;
P("order-p2q sweep over ", Length(ords), " orders p^2 q <= 500: failures ", res, "; groups of order 12 with n3 = 4: ", List(Filtered(AllSmallGroups(12), G -> np(G,3) = 4), IdGroup), " D10 n2 ", np(Dih(10),2));
P("mersenne: k with 2^k-1 prime, k<=13: ", Filtered([2..13], k -> IsPrime(2^k-1)), " orders ", List(Filtered([2..7], k -> IsPrime(2^k-1)), k -> 2^k*(2^k-1)),
  "; composite k with 2^k-1 prime up to 60: ", Filtered([2..60], k -> IsPrime(2^k-1) and not IsPrime(k)));
res := [];
for n in [12, 56] do for G in AllSmallGroups(n) do q := Filtered(PrimesOf(n), x -> x > 2)[1];
  if not np(G,q) in [1, n/q] then Add(res, [n, "nq"]); fi; if np(G,q) = n/q and np(G,2) <> 1 then Add(res, [n, "n2"]); fi; od; od;
A32 := AffGrp(32, 31); A4aff := AffGrp(4, 3);
P("mersenne check on all groups of orders 12, 56: failures ", res, "; AGL1(32) size ", Size(A32), " n31 ", np(A32,31), " n2 ", np(A32,2), "; AGL1(4) is A4: ", IdGroup(A4aff) = IdGroup(A4), " n3 ", np(A4aff,3));
# order pqr
res := []; ords := [];
for n in [2..1000] do f := Factors(n);
  if Length(f) = 3 and Length(Set(f)) = 3 then Add(ords, n); p := f[1]; q := f[2]; r := f[3];
    for G in AllSmallGroups(n) do
      if np(G,r) <> 1 then Add(res, ["nr", n]); fi;
      R := SylowSubgroup(G, r);
      if not ForAll(SylAll(G,q), Q -> IsNormal(G, ClosureGroup(Q,R)) and Size(ClosureGroup(Q,R)) = q*r) then Add(res, ["QR", n]); fi;
      if n <= 300 then
        if Number(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = q*r, c -> 1) <> 0 and Sum(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = q*r), Size) <> 1 then Add(res, ["ex16a", n]); fi;
        # Ex 6 (a)-(c)
        if np(G,r) = 1 and not ForAny(NormalSubgroups(G), N -> Size(N) = q*r) then Add(res, ["ex6a", n]); fi;
        if np(G,q) = 1 and not ForAny(NormalSubgroups(G), N -> Size(N) = q*r) then Add(res, ["ex6b", n]); fi;
        if np(G,p) = 1 and not ForAny(NormalSubgroups(G), N -> Size(N) = p*r) then Add(res, ["ex6c", n]); fi;
      fi;
    od; fi; od;
P("order-pqr sweep over ", Length(ords), " orders pqr <= 1000 (Ex 16(a) and Ex 6 checks to 300): failures ", res, "; first three: ", ords{[1..3]});
P("order-pqr proof A: (3,5,7) weaker count 1+(49-1)+(25-1)+(9-1) = ", 1+48+24+8);
# order 30
res := [];
for G in AllSmallGroups(30) do H := ClosureGroup(SylowSubgroup(G,3), SylowSubgroup(G,5));
  if not (np(G,3) = 1 and np(G,5) = 1 and IsCyclic(H) and IsNormal(G,H) and Size(H) = 15 and ForAll(Filtered(AsList(G), x -> Order(x) mod 2 = 1), x -> x in H)) then Add(res, IdGroup(G)); fi; od;
P("order-30: failures ", res, " n2 values ", Set(List(AllSmallGroups(30), G -> np(G,2))));
# order 12
res := [];
for G in AllSmallGroups(12) do
  if np(G,2) <> 1 and np(G,3) <> 1 then Add(res, ["both", IdGroup(G)]); fi;
  if np(G,3) <> 1 then
    Pp := SylAll(G,3); hom := ActionHomomorphism(G, Pp, OnPoints);
    if not (np(G,3) = 4 and ForAll(Pp, S -> Normalizer(G,S) = S) and IsInjective(hom) and Image(hom) = AlternatingGroup(4) and IdGroup(G) = IdGroup(A4)) then Add(res, ["part2", IdGroup(G)]); fi; fi; od;
P("order-12: failures ", res);
# eg-order-56
P("eg-order-56: AGL1(8) element orders ", OrdCensus(AGL8), "; translations normal of order 8, exponent 2: ", Size(SylowSubgroup(AGL8,2)), " ", Exponent(SylowSubgroup(AGL8,2)),
  "; non-translation maps fix exactly one point: ", Set(List(Filtered(AsList(AGL8), x -> Order(x) = 7), x -> 8 - NrMovedPoints(x))),
  "; D28 n7 ", np(Dih(28),7), " n2 ", np(Dih(28),2), " Sylow 2 of D28 ", IdGroup(SylowSubgroup(Dih(28),2)), " = D4 ", IdGroup(Dih(4)));
# t^3+t+1 irreducible over GF(2)
x := Indeterminate(GF(2), "t");
P("t^3+t+1 irreducible over F2: ", IsIrreducibleRingElement(PolynomialRing(GF(2)), x^3+x+1));
# Sylow numbers table orders 12 and 30
Dic3 := SmallGroup(12,1);
P("table 12: ", List([CyclicGroup(12), DirectProduct(CyclicGroup(2),CyclicGroup(6)), A4, Dih(6), Dic3], G -> [StructureDescription(G), np(G,2), np(G,3)]),
  "; Dic3 = SmallGroup(12,1) via rule: ");
# Dic3 by the lesson's rule (i,j)(i',j') = (i + (-1)^j i', j + j')
els := Cartesian([0..2],[0..3]); mult := function(a,b) return [(a[1] + (-1)^a[2]*b[1]) mod 3, (a[2]+b[2]) mod 4]; end;
DicP := Group(List(els, a -> PermList(List(els, b -> Position(els, mult(a,b))))));
P("  lesson's Dic3 rule gives group of order ", Size(DicP), " IdGroup ", IdGroup(DicP), " n2 ", np(DicP,2), " n3 ", np(DicP,3));
C3 := CyclicGroup(IsPermGroup,3); C5 := CyclicGroup(IsPermGroup,5); C2 := CyclicGroup(IsPermGroup,2); C7 := CyclicGroup(IsPermGroup,7);
S3C5 := DirectProduct(S3, C5); D5C3 := DirectProduct(Dih(5), C3); D15 := Dih(15);
P("table 30: ", List([CyclicGroup(30), D15, S3C5, D5C3], G -> [StructureDescription(G), np(G,2), np(G,3), np(G,5)]));
# false-sylow-subgroups-meet-trivially
SylS4 := SylAll(S4,2);
P("false-meet: S4 n2 ", Length(SylS4), " 2-power nontrivial ", NrPPowerNontriv(S4,2), " (ord2 ", NrOrd(S4,2), " ord4 ", NrOrd(S4,4), ") pairwise meets ",
  Set(List(Combinations(SylS4,2), c -> Intersection(c[1],c[2]))) = [Group((1,2)(3,4),(1,3)(2,4))]);
P("  D6, Dic3: ", List([Dih(6), Dic3], G -> [np(G,2), NrPPowerNontriv(G,2), Length(Set(List(Combinations(SylAll(G,2),2), c -> Intersection(c[1],c[2])))), Set(List(Combinations(SylAll(G,2),2), c -> Size(Intersection(c[1],c[2]))))]));
res := [];
for n in [2..40] do for G in AllSmallGroups(n) do for p in PrimesOf(n) do
  if NrPPowerNontriv(G,p) <> np(G,p)*(p^PValuation(n,p)-1) then Add(res, [n, IdGroup(G)[2], p]); fi; od; od; od;
P("  witnesses of the false formula, orders <= 40, first few: ", res{[1..Minimum(6,Length(res))]}, " smallest order ", Minimum(List(res, x -> x[1])), " witnesses at 12: ", Filtered(res, x -> x[1] = 12));
# AGL1(7) explicit maps
Map7 := function(a,b) return PermList(List([0..6], x -> (a*x+b) mod 7 + 1)); end;
AGL7 := Group(Map7(3,0), Map7(1,1));
P("false-pqr: AGL1(7) size ", Size(AGL7), " n3 ", np(AGL7,3), " n2 ", np(AGL7,2), " element orders ", OrdCensus(AGL7),
  "; maps of order 3 are a in {2,4}: ", Set(Filtered(Cartesian([1..6],[0..6]), ab -> Order(Map7(ab[1],ab[2])) = 3), ab -> ab[1]),
  "; elements of prime order ", NrOrd(AGL7,2)+NrOrd(AGL7,3)+NrOrd(AGL7,7), "; n3 over groups of order 30: ", Set(List(AllSmallGroups(30), G -> np(G,3))), " order 42 n3: ", Set(List(AllSmallGroups(42), G -> np(G,3))));
# false-normal-subgroup-for-any-two-primes
NOrd := G -> Set(List(NormalSubgroups(G), Size));
SOrd := G -> Set(List(ConjugacyClassesSubgroups(G), c -> Size(Representative(c))));
P("false-two-primes: D15 normal orders ", NOrd(D15), " subgroup orders ", SOrd(D15), " ; S3xC5 normal ", NOrd(S3C5), " ; D5xC3 normal ", NOrd(D5C3),
  "; D15/C5 = S3: ", IdGroup(D15/First(NormalSubgroups(D15), N -> Size(N) = 5)) = [6,1]);
# false-four-sylow-3-means-s4
SL23 := SL(2,3); A4C2 := DirectProduct(A4, C2);
res := [];
for G in [S4, SL23, A4C2] do Pp := SylAll(G,3); hom := ActionHomomorphism(G, Pp, OnPoints); K := Kernel(hom);
  Add(res, [Size(G), np(G,3), OrdCensus(G), Size(Normalizer(G, Pp[1])), Size(K), IsSubset(Centre(G), K), IdGroup(Image(hom))]); od;
P("false-four-sylow3: [size, n3, census, |N(P)|, |kernel|, kernel central, image id]: ", res, " ; SL23 and A4C2 iso? ", IdGroup(SL23) = IdGroup(A4C2));
P("  groups of order 24 with n3 = 4: ", List(Filtered(AllSmallGroups(24), G -> np(G,3) = 4), StructureDescription));
# Exercises
S5 := SymmetricGroup(5);
P("Ex 1: S5 order 5: ", NrOrd(S5,5), " n5 ", np(S5,5), "; order 3: ", NrOrd(S5,3), " n3 ", np(S5,3), "; nontrivial 2-power ", NrPPowerNontriv(S5,2), " n2 ", np(S5,2), " Sylow 2 order ", Size(SylowSubgroup(S5,2)));
F21 := Group(Map7(2,0), Map7(1,1)); F21C3 := DirectProduct(F21, C3);
P("Ex 2: (a) abelian over order 63 ", List(AllSmallGroups(63), IsAbelian), " n7 values ", Set(List(AllSmallGroups(63), G -> np(G,7))), " F21 size ", Size(F21), " F21xC3 abelian ", IsAbelian(F21C3), " n3 ", np(F21C3,3),
  "; compositions (x+1)o(2x) = ", ListPerm(LP(Map7(1,1), Map7(2,0)), 7) = ListPerm(Map7(2,1),7), " (2x)o(x+1) = 2x+2 ", LP(Map7(2,0), Map7(1,1)) = Map7(2,2));
P("  (b) normal Sylow 2 in all groups of order 20: ", ForAll(AllSmallGroups(20), G -> np(G,2) = 1), " D10 n2 ", np(Dih(10),2),
  "; (c) all groups of order 28 n7 = 1: ", ForAll(AllSmallGroups(28), G -> np(G,7) = 1), "; (d) groups of order 12 with n2 = 1 abelian? ", List(Filtered(AllSmallGroups(12), G -> np(G,2) = 1), G -> [StructureDescription(G), IsAbelian(G)]),
  "; (123)(12)(34) ", LP((1,2,3),(1,2)(3,4)), " (12)(34)(123) ", LP((1,2)(3,4),(1,2,3)));
P("Ex 3: groups of order 30 with 15 involutions: ", List(Filtered(AllSmallGroups(30), G -> NrOrd(G,2) = 15), G -> [StructureDescription(G), OrdCensus(G)]));
res := [];
for G in Filtered(AllSmallGroups(56), G -> np(G,7) = 8) do V2 := SylowSubgroup(G,2); x := First(AsList(G), y -> Order(y) = 7);
  Add(res, [IdGroup(G), np(G,2), Exponent(V2), Size(Normalizer(G, Group(x))), List(Orbits(Group(x), Difference(AsList(V2), [One(G)]), OnPoints), Length)]); od;
P("Ex 4: groups of order 56 with n7 = 8: [id, n2, exp V, |N(P)|, orbit sizes of x on V-e]: ", res, "; simple groups of order 56: ", Number(AllSmallGroups(56), IsSimple));
P("Ex 5: residues of divisors of 66 mod 13 ", List(DivisorsInt(66), d -> d mod 13), " of 78 mod 11 ", List(DivisorsInt(78), d -> d mod 11), " 66*12, 78*10, sum ", [66*12, 78*10, 66*12+78*10],
  "; groups of order 858: ", NrSmallGroups(858), " all with n11 = n13 = 1 and a cyclic normal subgroup of order 143: ",
  ForAll(AllSmallGroups(858), G -> np(G,11) = 1 and np(G,13) = 1 and IsCyclic(ClosureGroup(SylowSubgroup(G,11), SylowSubgroup(G,13)))));
F21C2 := DirectProduct(F21, C2);
P("Ex 6(c): F21xC2 n2 ", np(F21C2,2), " normal subgroups of order 6: ", Number(NormalSubgroups(F21C2), N -> Size(N) = 6), " normal of order 14: ", Number(NormalSubgroups(F21C2), N -> Size(N) = 14), " n3 ", np(F21C2,3),
  "; groups of order 42 with n2 = 1 and no normal subgroup of order 6: ", List(Filtered(AllSmallGroups(42), G -> np(G,2) = 1 and not ForAny(NormalSubgroups(G), N -> Size(N) = 6)), StructureDescription));
P("Ex 7: A4 subgroups of order 3 normal? ", IsNormal(A4, SylowSubgroup(A4,3)), " index ", 12/3);
P("Ex 8: k in 2..60 where some 1<=j<=k-1 has 2^j = 1 mod 2^k-1: ", Filtered([2..60], k -> ForAny([1..k-1], j -> 2^j mod (2^k-1) = 1)), "; 2^k mod (2^k-1) = 1 for all: ", ForAll([2..60], k -> 2^k mod (2^k-1) = 1));
SylS4union := Union(List(SylS4, AsList));
P("Ex 9: S4 n2 ", np(S4,2), " n3 ", np(S4,3), " union of Sylow 2s size ", Length(SylS4union), " 3*8-3*4+4 = ", 3*8-3*4+4, " Sylow 2 of S4 is D4: ", IdGroup(SylS4[1]) = IdGroup(Dih(4)));
C7S3 := DirectProduct(C7, S3); C3D7 := DirectProduct(C3, Dih(7));
P("Ex 10: AGL1(7) n3 ", np(AGL7,3), "; F21xC2 n3 ", np(F21C2,3), "; n2: C42 ", np(CyclicGroup(42),2), " F21xC2 ", np(F21C2,2), " C7xS3 ", np(C7S3,2), " C3xD7 ", np(C3D7,2), " AGL1(7) ", np(AGL7,2), " D21 ", np(Dih(21),2),
  "; n2 values over order 42: ", Set(List(AllSmallGroups(42), G -> np(G,2))), " n7 values ", Set(List(AllSmallGroups(42), G -> np(G,7))), " allowed n2 ", Filtered(DivisorsInt(21), d -> d mod 2 = 1));
P("Ex 11: A4 subgroup orders ", SOrd(A4), " 3-cycles ", NrOrd(A4,3));
F27 := AffGrp(27, 13); F39 := Group(PermList(List([0..12], x -> (3*x) mod 13 + 1)), PermList(List([0..12], x -> (x+1) mod 13 + 1))); F39C9 := DirectProduct(F39, CyclicGroup(IsPermGroup,9));
y := Indeterminate(GF(3), "t");
P("Ex 12: groups of order 351 ", NrSmallGroups(351), " normal Sylow 13 in all? ", ForAll(AllSmallGroups(351), G -> np(G,13) = 1), " normal Sylow 3 in all? ", ForAll(AllSmallGroups(351), G -> np(G,3) = 1),
  " some normal Sylow in all? ", ForAll(AllSmallGroups(351), G -> np(G,3) = 1 or np(G,13) = 1),
  "; affine group over F27 with a of order 13: size ", Size(F27), " n13 ", np(F27,13), "; t^3-t+1 values at 0,1,2: ", List([0,1,2], v -> Value(y^3-y+1, v*One(GF(3)))),
  "; F39 size ", Size(F39), " n3 ", np(F39,3), " 3^3, 9^3 mod 13: ", [3^3 mod 13, 9^3 mod 13], " F39xC9 n3 ", np(F39C9,3), " residues of 1,3,9,27 mod 13 ", List([1,3,9,27], d -> d mod 13), " 27*12 ", 27*12);
P("Ex 13: groups of order 132 ", NrSmallGroups(132), " simple: ", Number(AllSmallGroups(132), IsSimple), " allowed n11 ", Filtered(DivisorsInt(12), d -> d mod 11 = 1), " allowed n3 ", Filtered(DivisorsInt(44), d -> d mod 3 = 1),
  " (n2,n3,n11) values ", Set(List(AllSmallGroups(132), G -> [np(G,2), np(G,3), np(G,11)])));
res := [];
for n in [2..500] do f := Collected(Factors(n));
  if Length(f) = 2 and SortedList(List(f, x -> x[2])) = [1,2] then p := First(f, x -> x[2] = 2)[1]; q := First(f, x -> x[2] = 1)[1];
    if p < q and (q-1) mod p <> 0 and not ForAll(AllSmallGroups(n), IsAbelian) then Add(res, n); fi; fi; od;
P("Ex 14: all abelian at 45, 63, 99, 175: ", List([45,63,99,175], n -> ForAll(AllSmallGroups(n), IsAbelian)), "; sweep p^2 q <= 500 with p<q, p not | q-1, non-abelian group found at: ", res);
# Ex 15
dOf := function(p,q) return OrderMod(p,q); end;
res := []; res2 := [];
for n in [2..500] do f := Collected(Factors(n));
  if Length(f) = 2 and not n in [128*3, 256] then
    for pr in [[f[1],f[2]],[f[2],f[1]]] do if pr[2][2] = 1 then p := pr[1][1]; a := pr[1][2]; q := pr[2][1]; d := dOf(p,q);
      if Filtered(DivisorsInt(p^a), x -> x mod q = 1) <> List(Filtered([0..a], j -> j mod d = 0), j -> p^j) then Add(res, ["15a", n]); fi;
      if d >= a and not ForAll(AllSmallGroups(n), G -> np(G,p) = 1 or np(G,q) = 1) then Add(res, ["15b", n]); fi;
      if d < a and q mod p = 1 then Add(res2, [n, ForAll(AllSmallGroups(n), G -> np(G,p) = 1 or np(G,q) = 1)]); fi;
    fi; od; fi; od;
P("Ex 15 sweep p^a q <= 500 (384 skipped): failures ", res, "; orders with d<a and q = 1 mod p: [n, every group has a normal Sylow] ", res2);
S4C2 := DirectProduct(S4, C2); AGL8C2 := DirectProduct(AGL8, C2); D28C2 := DirectProduct(Dih(28), C2);
P("  (c) 24: d ", dOf(2,3), " n3 allowed ", Filtered(DivisorsInt(8), x -> x mod 3 = 1), " S4 (n2,n3) ", [np(S4,2), np(S4,3)], "; 48: allowed ", Filtered(DivisorsInt(16), x -> x mod 3 = 1), " S4xC2 ", [np(S4C2,2), np(S4C2,3)],
  "; 18: d(3 mod 2) ", dOf(3,2), " n2 allowed ", Filtered(DivisorsInt(9), x -> x mod 2 = 1), " n3 over order 18 ", Set(List(AllSmallGroups(18), G -> np(G,3))));
P("  d = a at 12, 56, 992, 80, 351: ", List([[2,2,3],[2,3,7],[2,5,31],[2,4,5],[3,3,13]], t -> dOf(t[1],t[3]) = t[2]));
P("  (e) 112: d ", dOf(2,7), " residues of 1,2,4,8,16 mod 7 ", List([1,2,4,8,16], x -> x mod 7), " every group has normal Sylow ", ForAll(AllSmallGroups(112), G -> np(G,2) = 1 or np(G,7) = 1),
  " AGL1(8)xC2 (n2,n7) ", [np(AGL8C2,2), np(AGL8C2,7)], " D28xC2 ", [np(D28C2,2), np(D28C2,7)]);
S7 := SymmetricGroup(7);
P("  step 4: S7 n7 ", np(S7,7), " |N| ", Size(Normalizer(S7, SylowSubgroup(S7,7))), " 7-cycles ", NrOrd(S7,7), " A7 2-part ", 2^PValuation(2520,2),
  "; transitive groups of degree 7 of order 7*2^i: ", List(Filtered([1..NrTransitiveGroups(7)], i -> Size(TransitiveGroup(7,i)) in [7,14,28,56,112]), i -> [Size(TransitiveGroup(7,i)), Size(PCore(TransitiveGroup(7,i),2))]));
P("Ex 17: allowed n7 ", Filtered(DivisorsInt(30), x -> x mod 7 = 1), " n5 ", Filtered(DivisorsInt(42), x -> x mod 5 = 1), " n3 ", Filtered(DivisorsInt(70), x -> x mod 3 = 1), " n2 ", Filtered(DivisorsInt(105), x -> x mod 2 = 1),
  " count ", 15*6+6*4+7*2+3*1, "; all groups of order 210 have a normal subgroup of order 7: ", ForAll(AllSmallGroups(210), G -> np(G,7) = 1), " 105 forced at 7? ", Filtered(DivisorsInt(15), x -> x mod 7 = 1));
res := [];
for G in Filtered(AllSmallGroups(12), G -> np(G,2) = 3) do Syl := SylAll(G,2); Ks := Set(List(Combinations(Syl,2), c -> Intersection(c[1],c[2])));
  Add(res, [StructureDescription(G), 1 + NrPPowerNontriv(G,2), List(Ks, Size), IsNormal(G, Ks[1]) and IsSubset(Centre(G), Ks[1]), OrdCensus(G)]); od;
P("Ex 18: [group, 2-power elements, meets, normal and central, census]: ", res);
P("time so far ", Runtime() - T0);

P("==== 09-no-simple-below-60 ====");
Forced := function(n, p) local m; m := n/p^PValuation(n,p); return Filtered(DivisorsInt(m), d -> d mod p = 1) = [1]; end;
ForcedAt := n -> Filtered(PrimesOf(n), p -> Forced(n,p));
Allowed := function(n, p) return Filtered(DivisorsInt(n/p^PValuation(n,p)), d -> d mod p = 1); end;
FactFailsHalf := function(n, p) return ForAll(Filtered(Allowed(n,p), k -> k > 1), k -> (Factorial(k)/2) mod n <> 0); end;
FactFailsFull := function(n, p) return ForAll(Filtered(Allowed(n,p), k -> k > 1), k -> Factorial(k) mod n <> 0); end;
PPSilent := function(n, p) local a, m; a := PValuation(n,p); m := n/p^a; return m > 1 and Factorial(m-1) mod p^a = 0; end;
PassesAt := function(n, p) return ForAny(Filtered(Allowed(n,p), k -> k > 1), k -> (Factorial(k)/2) mod n = 0) and PPSilent(n,p); end;
# pair
Pp := SylAll(S4,2); hom := ActionHomomorphism(S4, Pp, OnPoints);
P("pair 24: allowed n2 ", Allowed(24,2), " n3 ", Allowed(24,3), "; S4 Syl2 = {Da,Db,Dc} ", Set(Pp) = Set([Da,Db,Dc]), " pairwise meet V ", ForAll(Combinations(Pp,2), c -> Intersection(c[1],c[2]) = V), " index ", Index(Da,V),
  " self-normalising ", ForAll(Pp, D -> Normalizer(S4,D) = D), " kernel = V ", Kernel(hom) = V, " image size ", Size(Image(hom)));
c := (5,6,7); A4C3 := Group((1,2,3),(2,3,4),c);
ts := List([1..4], i -> First(Filtered(AsList(A4), x -> Order(x) = 3), x -> i^x = i));
Pi := List(ts, t -> Group(t, c)); Pp := SylAll(A4C3,3); hom := ActionHomomorphism(A4C3, Pp, OnPoints);
P("pair 36: allowed n3 ", Allowed(36,3), " n2 ", Allowed(36,2), "; A4xC3 size ", Size(A4C3), " P_i = Syl3 ", Set(Pi) = Set(Pp), " n3 ", Length(Pp), " self-normalising ", ForAll(Pp, D -> Normalizer(A4C3,D) = D),
  " pairwise meet <c> ", ForAll(Combinations(Pp,2), x -> Intersection(x[1],x[2]) = Group(c)), " kernel <c> ", Kernel(hom) = Group(c), " central ", IsSubset(Centre(A4C3), Group(c)), " image = A4 on 4 points ", Image(hom) = AlternatingGroup(4));
# simple-embeds-in-alternating sweep over small non-abelian simple groups
res := [];
for G in [A5, PSL(2,7), AlternatingGroup(6), PSL(2,8), PSL(2,11)] do
  if not IsPermGroup(G) then G := Image(IsomorphismPermGroup(G)); fi;
  for cl in ConjugacyClassesSubgroups(G) do H := Representative(cl);
    if Index(G,H) > 1 then hom := FactorCosetAction(G, H);
      if not (IsInjective(hom) and ForAll(GeneratorsOfGroup(G), g -> SignPerm(Image(hom,g)) = 1)) then Add(res, [Size(G), Size(H)]); fi; fi; od;
  for p in PrimesOf(Size(G)) do hom := ActionHomomorphism(G, SylAll(G,p), OnPoints);
    if not (IsInjective(hom) and ForAll(GeneratorsOfGroup(G), g -> SignPerm(Image(hom,g)) = 1)) then Add(res, [Size(G), "syl", p]); fi; od; od;
P("simple-embeds-in-alternating: A5, PSL(2,7), A6, PSL(2,8), PSL(2,11), every subgroup class and every prime: failures ", res);
# prime-power test, sweep: if p^k does not divide (m-1)! then the core of a Sylow p-subgroup is non-trivial (so G not simple)
res := [];
for n in [2..100] do if not n in [64, 96] then for p in PrimesOf(n) do
  if n/p^PValuation(n,p) > 1 and not PPSilent(n,p) then for G in AllSmallGroups(n) do
    if Size(Core(G, SylowSubgroup(G,p))) = 1 then Add(res, [n, p]); fi; od; fi; od; fi; od;
P("prime-power-factorial-test sweep n<=100 (64, 96 skipped): failures ", res);
# twice-odd-order
res := [];
for k in [1,3..99] do for G in AllSmallGroups(2*k) do
  nhom := Number(LowIndexSubgroups(G, 2), H -> Index(G,H) = 2);
  odd := Filtered(AsList(G), x -> Order(x) mod 2 = 1);
  if nhom <> 1 or Length(odd) <> k or not IsSubgroup(G, Subgroup(G, odd)) or Size(Subgroup(G, odd)) <> k then Add(res, [2*k, IdGroup(G)]); fi; od; od;
P("twice-odd-order sweep 2k <= 198: failures ", res);
# sylow-intersection-normaliser
res := []; cnt := 0;
for n in [2..60] do if not IsPrimePowerInt(n) then for G in AllSmallGroups(n) do for p in PrimesOf(n) do
  Syl := SylAll(G,p); a := PValuation(n,p); m := n/p^a; found := false;
  for pr in Combinations(Syl, 2) do D := Intersection(pr[1], pr[2]);
    if Index(pr[1], D) = p then found := true; cnt := cnt + 1; M := Normalizer(G, D);
      if not (Index(pr[2], D) = p and IsNormal(pr[1], D) and IsNormal(pr[2], D) and IsSubgroup(M, pr[1]) and IsSubgroup(M, pr[2]) and np(M,p) >= p+1 and m mod Index(M, pr[1]) = 0 and Index(M, pr[1]) mod np(M,p) = 0 and Size(M) >= (p+1)*p^a) then Add(res, [n, p]); fi; fi; od;
  if Length(Syl) mod p^2 <> 1 and not found then Add(res, ["part3", n, p]); fi;
od; od; fi; od;
P("sylow-intersection-normaliser sweep n<=60: ", cnt, " pairs checked, failures ", res);
# normaliser-inside-normaliser
res := []; cnt := 0;
for n in [2..100] do if not IsPrimePowerInt(n) then for G in AllSmallGroups(n) do for p in PrimesOf(n) do
  N := Normalizer(G, SylowSubgroup(G,p));
  for q in Difference(PrimesOf(n), [p]) do
    if Size(N) mod q^PValuation(n,q) = 0 and np(N,q) = 1 then cnt := cnt + 1; Q := SylowSubgroup(N,q);
      if not (Size(Q) = q^PValuation(n,q) and IsSubgroup(Normalizer(G,Q), N) and np(G,p) mod np(G,q) = 0) then Add(res, [n,p,q]); fi; fi; od; od; od; fi; od;
P("normaliser-inside-normaliser sweep n<=100: ", cnt, " cases, failures ", res);
P("no-simple-below-60: orders < 60 with a simple group: ", Filtered([2..59], n -> ForAny(AllSmallGroups(n), IsSimple)), " = primes below 60: ", Filtered([2..59], n -> ForAny(AllSmallGroups(n), IsSimple)) = Filtered([2..59], IsPrime));
# table below 60
FamB := function(n) local f, e; f := Collected(Factors(n)); e := List(f, x -> x[2]);
  if Length(f) = 1 and e[1] = 1 then return "prime"; fi;
  if Length(f) = 1 then return "p-group"; fi;
  if Length(f) = 2 and e = [1,1] then return "pq"; fi;
  if Length(f) = 2 and SortedList(e) = [1,2] then return "p2q"; fi;
  if Length(f) = 3 and e = [1,1,1] then return "pqr"; fi;
  if n mod 2 = 0 and (n/2) mod 2 = 1 and n > 2 then return "twice odd"; fi;
  if ForAny(f, x -> n/x[1]^x[2] > 1 and n/x[1]^x[2] < x[1]) then return "m<p"; fi;
  return "none"; end;
RowA := function(n) local fa, ff;
  if IsPrime(n) then return "prime"; fi;
  if IsPrimePowerInt(n) then return "p-group"; fi;
  fa := ForcedAt(n); if fa <> [] then return Concatenation("forced at ", String(Maximum(fa))); fi;
  ff := Filtered(PrimesOf(n), p -> FactFailsFull(n,p));
  if ff <> [] then return Concatenation("fact ", String(List(ff, p -> [p, Filtered(Allowed(n,p), k -> k > 1)]))); fi;
  return "counting"; end;
P("table-below-60 rows [n, Proof A, first family]: ", List([2..59], n -> [n, RowA(n), FamB(n)]));
P("  orders in no family: ", Filtered([2..59], n -> FamB(n) = "none"), "; orders whose first family is twice odd or m<p: ", Filtered([2..59], n -> FamB(n) in ["twice odd", "m<p"]),
  " 54 is m<p too: ", 27 > 2, "; unforced non-prime-power below 60: ", Filtered([2..59], n -> not IsPrimePowerInt(n) and ForcedAt(n) = []));
P("  intersection rows: 24 n2 allowed ", Allowed(24,2), " 3 mod 4 ", 3 mod 4, "; 36 n3 ", Allowed(36,3), " 4 mod 9 ", 4 mod 9, "; 48 n2 ", Allowed(48,2), " 3 mod 4 ", 3 mod 4,
  "; 40 n5 ", Allowed(40,5), "; counting 30: n3,n5 ", [Allowed(30,3), Allowed(30,5)], " 56: ", [Allowed(56,2), Allowed(56,7)]);
P("  groups of orders 24, 48 with n2 = 3: D order ", Set(Concatenation(List([24,48], n -> List(Filtered(AllSmallGroups(n), G -> np(G,2) = 3), G -> [n, Size(Core(G, SylowSubgroup(G,2)))])))),
  "; order 36 with n3 = 4: core of Sylow 3 ", Set(List(Filtered(AllSmallGroups(36), G -> np(G,3) = 4), G -> Size(Core(G, SylowSubgroup(G,3))))));
# eg-orders-324-3393-4095
P("eg-324: n3 ", Allowed(324,3), " n2 ", Allowed(324,2), " gcd ", Gcd(324,24), " 324/12 ", 324/12, " 81 | 3! ", 6 mod 81 = 0, "; groups of order 324 simple: ", Number(AllSmallGroups(324), IsSimple),
  " min core of Sylow 3 when n3 = 4: ", Set(List(Filtered(AllSmallGroups(324), G -> np(G,3) = 4), G -> Size(Core(G, SylowSubgroup(G,3))))));
P("eg-3393: ", Factors(3393), " n3 ", Allowed(3393,3), " n13 ", Allowed(3393,13), " n29 ", Allowed(3393,29), " counts ", [261*12, 117*28, 261*12+117*28], " 3393 | 13! ", Factorial(13) mod 3393 = 0, " 9 | 376! ", Factorial(376) mod 9 = 0,
  " PP silent at all primes ", List(PrimesOf(3393), p -> PPSilent(3393,p)), "; group check at 3393 not run: no SmallGroups library for this order");
P("eg-4095: n3 ", Allowed(4095,3), " n5 ", Allowed(4095,5), " n7 ", Allowed(4095,7), " n13 ", Allowed(4095,13),
  " values k>1 with 4095 | k!/2: ", List(PrimesOf(4095), p -> [p, Filtered(Allowed(4095,p), k -> k > 1 and (Factorial(k)/2) mod 4095 = 0)]), " 13 | 7! ", Factorial(7) mod 13 = 0,
  " PP silent ", List(PrimesOf(4095), p -> PPSilent(4095,p)), " count ", [105*12, 15*6, 91*4, 91*8, 1+105*12+15*6+91*4+91*8], " 4095/15 ", 4095/15, " divisors of 21 mod 13 ", List(DivisorsInt(21), d -> d mod 13), " 4095/105 ", 4095/105, "; (no SmallGroups library at 4095: group check not run)");
# false statements
P("false-not-simple-normal-sylow: S4 normal orders ", Set(List(NormalSubgroups(S4), Size)), " n2 n3 ", [np(S4,2), np(S4,3)],
  "; non-trivial groups of order < 24 with no normal Sylow p for any p: ", Filtered([2..23], n -> ForAny(AllSmallGroups(n), G -> ForAll(PrimesOf(n), p -> np(G,p) > 1))),
  "; at 24: ", List(Filtered(AllSmallGroups(24), G -> ForAll([2,3], p -> np(G,p) > 1)), StructureDescription), " unforced non-pp below 24 ", Filtered([2..23], n -> not IsPrimePowerInt(n) and ForcedAt(n) = []));
P("false-factorial-without-m>1: C_p simple and p does not divide 0! for p <= 13: ", ForAll(Filtered([2..13], IsPrime), p -> IsSimple(CyclicGroup(p)) and 1 mod p <> 0));
P("false-abelian-simple: C2 regular action sign ", SignPerm(Permutation((1,2), AsList(Group((1,2))), function(x,h) return h*x; end)),
  "; C_p regular action, sign of a generator for p = 3..13: ", List(Filtered([3..13], IsPrime), p -> [p, SignPerm(Permutation(CycleFromList([1..p]), AsList(Group(CycleFromList([1..p]))), function(x,h) return h*x; end))]));
P("false-even-order-index-two: A4 subgroups of index 2: ", Number(LowIndexSubgroups(A4,2), H -> Index(A4,H) = 2), "; even orders < 12 with a group lacking index 2: ", Filtered([2,4..10], n -> ForAny(AllSmallGroups(n), G -> not ForAny(LowIndexSubgroups(G,2), H -> Index(G,H) = 2))),
  "; smallest order with such a group: ", First([2,4..100], n -> ForAny(AllSmallGroups(n), G -> not ForAny(LowIndexSubgroups(G,2), H -> Index(G,H) = 2))),
  "; sign of left mult by (12)(34) on A4: ", SignPerm(Permutation((1,2)(3,4), AsList(A4), function(x,g) return g*x; end)), " all elements even on A4: ", ForAll(AsList(A4), g -> SignPerm(Permutation(g, AsList(A4), function(x,h) return h*x; end)) = 1));
S5 := SymmetricGroup(5);
P("false-sylow-intersection-normal: S5 n2 ", np(S5,2), " Da, Db Sylow in S5 ", Size(Da) = 8 and Da in SylAll(S5,2) and Db in SylAll(S5,2), " meet ", Intersection(Da,Db) = V, " V normal in S5 ", IsNormal(S5,V),
  " N(V) = Stab(5) ", Normalizer(S5,V) = Stabilizer(S5,5), " index ", Index(S5, Normalizer(S5,V)), " [M:P] ", Index(Normalizer(S5,V), Da));
PassAll := n -> ForAll(PrimesOf(n), p -> PassesAt(n,p));
P("false-every-test-passed: orders < 100, not prime powers, passing every factorial test: ", Filtered([2..99], n -> not IsPrimePowerInt(n) and PassAll(n)),
  " ; 30 details: ", List(PrimesOf(30), p -> [p, Filtered(Allowed(30,p), k -> k > 1 and (Factorial(k)/2) mod 30 = 0), PPSilent(30,p)]), " ; 5!/2, 6!/2: ", [Factorial(5)/2, Factorial(6)/2],
  " ; orders < 100 with a simple non-abelian group: ", Filtered([2..99], n -> not IsPrime(n) and ForAny(AllSmallGroups(n), IsSimple)));
# Exercises
P("Ex 1: 72 n2 ", Allowed(72,2), " n3 ", Allowed(72,3), " gcd(72,24) ", Gcd(72,24), "; simple groups of order 72: ", Number(AllSmallGroups(72), IsSimple), " min core size when n3=4: ", Set(List(Filtered(AllSmallGroups(72), G -> np(G,3) = 4), G -> Size(Core(G, SylowSubgroup(G,3))))));
LSign := function(G, g) return SignPerm(Permutation(g, AsList(G), function(x,h) return h*x; end)); end;
D45 := Dih(45); C90 := CyclicGroup(IsPermGroup, 90); D5C9 := DirectProduct(Dih(5), CyclicGroup(IsPermGroup,9));
P("Ex 2: 90 n2 ", Allowed(90,2), " n3 ", Allowed(90,3), " n5 ", Allowed(90,5), " passes every factorial test ", PassAll(90), "; even translations = odd-order elements in D45, C90, D5xC9: ",
  List([D45, C90, D5C9], G -> Set(Filtered(AsList(G), g -> LSign(G,g) = 1)) = Set(Filtered(AsList(G), g -> Order(g) mod 2 = 1)) and Number(AsList(G), g -> Order(g) mod 2 = 1) = 45),
  " all groups of order 90 have normal subgroup of order 45: ", ForAll(AllSmallGroups(90), G -> ForAny(NormalSubgroups(G), N -> Size(N) = 45)));
H := Group((1,2)); hom := FactorCosetAction(S3, H);
P("Ex 3: S3 on cosets of <(12)>: faithful ", IsInjective(hom), " sign of (12) ", SignPerm(Image(hom,(1,2))), " kernel of sign = A3 ", Set(Filtered(AsList(S3), g -> SignPerm(Image(hom,g)) = 1)) = Set(AsList(AlternatingGroup(3))));
GL32 := GL(3,2);
P("Ex 4: allowed n7 ", Allowed(168,7), " n3 ", Allowed(168,3), " n2 ", Allowed(168,2), " surviving k: ", List([2,3,7], p -> [p, Filtered(Allowed(168,p), k -> k > 1 and (Factorial(k)/2) mod 168 = 0)]), " 8!/2 ", Factorial(8)/2, " 7!/2/168 ", Factorial(7)/2/168,
  "; GL(3,2) order ", Size(GL32), " simple ", IsSimple(GL32), " n7 n3 n2 ", [np(GL32,7), np(GL32,3), np(GL32,2)]);
P("Ex 5: groups of order 48 with n2 = 3: N(D) = G for some pair with |D| = 8: ", ForAll(Filtered(AllSmallGroups(48), G -> np(G,2) = 3), G -> ForAny(Combinations(SylAll(G,2),2), c -> Size(Intersection(c[1],c[2])) = 8 and IsNormal(G, Intersection(c[1],c[2])))));
P("Ex 6: A5 p=5: m ", 60/5, " n5 ", np(A5,5));
SylA5 := SylAll(A5,2);
P("Ex 7: A5 n3 ", np(A5,3), " |N(P3)| ", Size(Normalizer(A5, SylowSubgroup(A5,3))), " n2 ", np(A5,2), " pairwise Sylow 2 meets trivial ", ForAll(Combinations(SylA5,2), c -> Size(Intersection(c[1],c[2])) = 1), " 5 mod 4 ", 5 mod 4, " 15 mod 4 ", 15 mod 4,
  " allowed n3 ", Allowed(60,3), " n2 ", Allowed(60,2));
P("Ex 8: 132 n11 ", Allowed(132,11), " n3 ", Allowed(132,3), " residues of divisors of 44 mod 3 ", List(DivisorsInt(44), d -> d mod 3), " 120+44 ", 120+44);
P("Ex 9: 112 n2 ", Allowed(112,2), " n7 ", Allowed(112,7), " 2520 = 22*112 + 56 ", 2520 = 22*112+56, " 7! = 45*112 ", Factorial(7) = 45*112, " 112 | 8!/2 ", (Factorial(8)/2) mod 112 = 0, " A6 has subgroup of order 16: ", 16 in List(ConjugacyClassesSubgroups(AlternatingGroup(6)), c -> Size(Representative(c))),
  " simple groups of order 112 ", Number(AllSmallGroups(112), IsSimple));
P("Ex 10: 144 n3 ", Allowed(144,3), " n2 ", Allowed(144,2), " 16 mod 9 ", 16 mod 9, " factorial fails at k: ", List([2,3], p -> [p, Filtered(Allowed(144,p), k -> k > 1 and (Factorial(k)/2) mod 144 <> 0)]), " PP silent ", List([2,3], p -> PPSilent(144,p)), " forced at ", ForcedAt(144),
  " simple groups of order 144: ", Number(AllSmallGroups(144), IsSimple));
P("Ex 11: 180 n5 ", Allowed(180,5), " n3 ", Allowed(180,3), " 10 mod 9 ", 10 mod 9, " 144+80 ", 144+80, " simple groups of order 180: ", Number(AllSmallGroups(180), IsSimple));
P("Ex 12: 315 n3 ", Allowed(315,3), " n5 ", Allowed(315,5), " n7 ", Allowed(315,7), " groups: ", NrSmallGroups(315), " all with n3=1 or n5=1: ", ForAll(AllSmallGroups(315), G -> np(G,3) = 1 or np(G,5) = 1),
  " allowed n5 in groups of order 45: ", Allowed(45,5), " counts ", [15*6, 21*4, 90+84, 315-174], " factorials ", [Factorial(7)/2 mod 315, (Factorial(15)/2) mod 315, (Factorial(21)/2) mod 315], " PP silent ", List([3,5,7], p -> PPSilent(315,p)));
P("Ex 13: 120 n5 ", Allowed(120,5), " S5 n5 n3 n2 ", [np(S5,5), np(S5,3), np(S5,2)], " simple groups of order 120: ", Number(AllSmallGroups(120), IsSimple));
res := []; wit := [];
for n in [2..2999] do for p in PrimesOf(n) do a := PValuation(n,p); m := n/p^a; if m > 1 then
  ks := Allowed(n,p);
  if not PPSilent(n,p) and ForAny(ks, k -> Factorial(k) mod n = 0) then Add(res, [n,p]); fi;
  if Filtered(ks, k -> k > 1) <> [] and ForAll(Filtered(ks, k -> k > 1), k -> Factorial(k) mod n <> 0) and PPSilent(n,p) then Add(wit, [n,p]); fi; fi; od; od;
P("Ex 14 (a) sweep n<3000: failures ", res, "; (b) witnesses, first: ", wit{[1..Minimum(3, Length(wit))]}, " 7! = 9*560 ", Factorial(7) = 9*560);
res := [];
for n in [2,4..150] do if not n in [64, 128] then for G in AllSmallGroups(n) do
  if IsCyclic(SylowSubgroup(G,2)) and not ForAny(LowIndexSubgroups(G,2), H -> Index(G,H) = 2) then Add(res, IdGroup(G)); fi;
  if IsCyclic(SylowSubgroup(G,2)) and IsSimple(G) and n <> 2 then Add(res, ["simple", IdGroup(G)]); fi; od; fi; od;
P("Ex 15 sweep even orders <= 150 (64, 128 skipped): failures ", res, "; odd translation in C5:C4 (both), Dic3, C12, C7:C4: ",
  List([SmallGroup(20,1), SmallGroup(20,3), SmallGroup(12,1), CyclicGroup(12), SmallGroup(28,1)], G -> [StructureDescription(G), IsCyclic(SylowSubgroup(G,2)), LSign(G, MinimalGeneratingSet(SylowSubgroup(G,2))[1])]));
P("Ex 16 (c): 2-power in (m-1)! for m = 3,5,7,9: ", List([3,5,7,9], m -> PValuation(Factorial(m-1),2)), " least k: ", List([3,5,7,9], m -> PValuation(Factorial(m-1),2)+1), " bound m-1 ", [2,4,6,8],
  "; (a) Legendre sweep N<=200, p<=13: ", ForAll([1..200], N -> ForAll([2,3,5,7,11,13], p -> PValuation(Factorial(N),p) = Sum([1..10], i -> Int(N/p^i)) and PValuation(Factorial(N),p) < N/(p-1))));
Survives := function(n) local p;
  if IsPrimePowerInt(n) or ForcedAt(n) <> [] or (n mod 4 = 2 and n > 2) then return false; fi;
  for p in PrimesOf(n) do if FactFailsHalf(n,p) or not PPSilent(n,p) then return false; fi; od; return true; end;
surv := Filtered([2..199], n -> not IsPrime(n) and Survives(n));
P("Ex 17: survivors ", surv, "; with (v) dropped: ", Filtered([2..199], n -> not IsPrime(n) and not (IsPrimePowerInt(n) or ForcedAt(n) <> [] or (n mod 4 = 2)) and ForAll(PrimesOf(n), p -> not FactFailsHalf(n,p))),
  "; orders of simple groups among them: ", Filtered(surv, n -> ForAny(AllSmallGroups(n), IsSimple)), "; GL(3,2) = PSL(3,2): ", Size(GL32) = Size(PSL(3,2)));
P("Ex 18: n!/2 for n = 2,3,4,5: ", List([2..5], n -> Factorial(n)/2));
P("time so far ", Runtime() - T0);

P("==== 10-order-60-and-168 ====");
# Case 1
Vi := List([1..5], i -> Group(Filtered(AsList(A5), x -> Order(x) = 2 and i^x = i)));
P("pair case 1: V_i are Syl2(A5): ", Set(Vi) = Set(SylAll(A5,2)), " V5 = lesson's V ", Vi[5] = V, " g V_i g^-1 = V_g(i) for all g,i (lesson conj = GAP ^g): ",
  ForAll(AsList(A5), g -> ForAll([1..5], i -> Vi[i]^g = Vi[i^g])), " N(V5) = A4 on 1..4 ", Normalizer(A5, Vi[5]) = AlternatingGroup(4), " order ", Size(Normalizer(A5,Vi[5])));
# Case 2
WordOf := function(Pg) local x, a, b, c; x := First(AsList(Pg), y -> 1^y = 2); a := 2^x; b := a^x; c := b^x; return [a,b,c]; end;
words := [[3,4,5],[3,5,4],[4,3,5],[4,5,3],[5,3,4],[5,4,3]];
Syl5 := SylAll(A5,5);
Num := List(words, w -> First(Syl5, Q -> WordOf(Q) = w));
P("pair case 2: every Sylow 5 has a word, all six words occur: ", Set(List(Syl5, WordOf)) = Set(words));
Act := g -> PermList(List([1..6], i -> Position(Num, Num[i]^g)));
P("  (12345) -> ", Act((1,2,3,4,5)), " (claim (2,4,6,5,3)); (123) -> ", Act((1,2,3)), " (claim (1,3,4)(2,5,6)); (12)(34) -> ", Act((1,2)(3,4)), " (claim (1,5)(3,6)); s sends 1 to ", 1^Act((1,2)(3,4)), " (1,2,3,4,5)^s = ", (1,2,3,4,5)^((1,2)(3,4)), " inverse ", ((1,2,3,4,5)^((1,2)(3,4)))^-1);
imgs := List(AsList(A5), Act);
P("  60 images distinct ", Length(Set(imgs)) = 60, " all even ", ForAll(imgs, x -> SignPerm(x) = 1), " homomorphism (right-to-left) ", ForAll(Combinations(AsList(A5),2), gh -> Act(LP(gh[1],gh[2])) = LP(Act(gh[1]), Act(gh[2]))),
  "; cycle types by element order: ", Set(List(AsList(A5), g -> [Order(g), CycleLengths(Act(g), [1..6])])) , "; image moves every point ", ForAll([1..6], i -> ForAny(imgs, x -> i^x <> i)), " contains a 3-cycle ", ForAny(imgs, x -> NrMovedPoints(x) = 3));
# Theorems on order 60
res := [];
for G in AllSmallGroups(60) do
  if np(G,5) > 1 and not (np(G,5) = 6 and IsSimple(G)) then Add(res, ["several", IdGroup(G)]); fi;
  if IsSimple(G) and IdGroup(G) <> IdGroup(A5) then Add(res, ["simple", IdGroup(G)]); fi; od;
P("order-60 theorems over all ", NrSmallGroups(60), " groups: failures ", res, "; A5 n5 n3 n2 ", [np(A5,5), np(A5,3), np(A5,2)], " normaliser orders ", List([5,3,2], p -> Size(Normalizer(A5, SylowSubgroup(A5,p)))),
  " subgroup indices present ", Set(List(ConjugacyClassesSubgroups(A5), c -> Index(A5, Representative(c)))), " C60 ", List([5,3,2], p -> np(CyclicGroup(60),p)), " D30 n2 ", np(Dih(30),2));
P("  proof step 3: groups of orders 30, 20, 15, 10 with n5 > 1: ", Number(Concatenation(List([30,20,15,10], AllSmallGroups)), G -> np(G,5) > 1),
  "; A5 classes ", List(ConjugacyClasses(A5), Size), " (12345) group contains (12354)? ", (1,2,3,5,4) in Group((1,2,3,4,5)));
# 168
Num7 := v -> IntFFE(v[1]) + 2*IntFFE(v[2]) + 4*IntFFE(v[3]);
vecs := List([1..7], k -> [k mod 2, Int(k/2) mod 2, Int(k/4) mod 2]*Z(2)^0);
PermOfMat := M -> PermList(List([1..7], k -> Num7(M*vecs[k])));   # M acting on column vectors
Am := [[0,0,1],[1,0,1],[0,1,0]]*Z(2)^0; Bm := [[1,0,0],[0,0,1],[0,1,1]]*Z(2)^0;
Ap := PermOfMat(Am); Bp := PermOfMat(Bm);
allM := Filtered(Tuples(Tuples([0,1],3),3), M -> DeterminantMat(M*Z(2)^0) <> 0*Z(2));
allM := List(allM, M -> M*Z(2)^0);
GLp := Group(List(allM, PermOfMat));
P("eg-gl3-f2: number of matrices ", Length(allM), " 7*6*4 ", 7*6*4, " perm group size ", Size(GLp), " product = composite (right to left): ", ForAll(Tuples(allM{[1..30]},2), MN -> PermOfMat(MN[1]*MN[2]) = LP(PermOfMat(MN[1]), PermOfMat(MN[2]))),
  " only identity fixes all ", Number(allM, M -> PermOfMat(M) = ()), " dets ", Set(List(allM, DeterminantMat)), " simple ", IsSimple(GLp), " every non-identity element has normal closure G: ", ForAll(Filtered(AsList(GLp), x -> x <> ()), x -> Size(NormalClosure(GLp, Group(x))) = 168));
NA := Normalizer(GLp, Group(Ap));
P("  A = ", Ap, " (claim (1,2,4,3,6,7,5)) B = ", Bp, " (claim (2,4,6)(3,5,7)); n7 ", np(GLp,7), " |N(<A>)| ", Size(NA), " N = <A,B> ", NA = Group(Ap,Bp), " BAB^-1 (lesson) = ", LConj(Bp, Ap), " A^2 ", LP(Ap,Ap), " equal ", LConj(Bp,Ap) = Ap^2, " <A,B> abelian ", IsAbelian(Group(Ap,Bp)));
N7s := List(SylAll(GLp,7), Q -> Normalizer(GLp,Q));
U := Group(List(Filtered(allM, M -> M[2][1] = 0*Z(2) and M[3][1] = 0*Z(2) and M[3][2] = 0*Z(2) and ForAll([1..3], i -> M[i][i] = Z(2)^0)), PermOfMat));
P("  n3 ", np(GLp,3), " |N(P3)| ", Size(Normalizer(GLp, SylowSubgroup(GLp,3))), " number of N(P7) containing each Sylow 3: ", Collected(List(SylAll(GLp,3), T -> Number(N7s, N -> IsSubgroup(N,T)))),
  "; U order ", Size(U), " self-normalising ", Normalizer(GLp,U) = U, " n2 ", np(GLp,2), " U abelian ", IsAbelian(U), " involutions ", NrOrd(U,2), " order 4 ", NrOrd(U,4), " U = D4 ", IdGroup(U) = IdGroup(Dih(4)),
  "; census ", OrdCensus(GLp), " stabiliser of a vector ", Size(Stabilizer(GLp,1)));
P("simple-168-first-facts on GL(3,2): subgroup indices < 7 other than 1: ", Filtered(Set(List(ConjugacyClassesSubgroups(GLp), c -> Index(GLp, Representative(c)))), k -> k > 1 and k < 7),
  " 48 elements of order 7 ", NrOrd(GLp,7), " C(P) = P ", Centralizer(GLp, SylowSubgroup(GLp,7)) = SylowSubgroup(GLp,7), " N(P) = non-abelian 21 ", IdGroup(NA) = [21,1],
  " S8 element orders include 21? ", 21 in Set(List(ConjugacyClasses(SymmetricGroup(8)), c -> Order(Representative(c)))), " allowed n7 ", Filtered(DivisorsInt(24), d -> d mod 7 = 1), " residues ", List(DivisorsInt(24), d -> d mod 7),
  " allowed n3 ", Filtered(DivisorsInt(56), d -> d mod 3 = 1), " n2 ", Filtered(DivisorsInt(21), d -> d mod 2 = 1));
# false statements
A4C5 := DirectProduct(A4, CyclicGroup(IsPermGroup,5)); D30 := Dih(30); C60 := CyclicGroup(IsPermGroup,60);
P("false-order-60-means-a5: n5 C60, A4xC5, D30: ", List([C60, A4C5, D30], G -> np(G,5)), " element orders ", List([C60, A4C5, D30, A5], G -> Set(List(AsList(G), Order))), " C60 elements of order 60 ", NrOrd(C60,60));
Map11 := function(a,b) return PermList(List([0..10], x -> (a*x+b) mod 11 + 1)); end;
G55 := Group(Map11(3,0), Map11(1,1));
P("false-several-sylow-5: squares mod 11 ", Set(List([1..10], x -> x^2 mod 11)), " group order ", Size(G55), " n5 ", np(G55,5), " translations normal ", IsNormal(G55, Group(Map11(1,1))), " maps a<>1 fix one point ", Set(List(Filtered(AsList(G55), x -> Order(x) = 5), x -> 11 - NrMovedPoints(x))),
  "; S5 n5 ", np(SymmetricGroup(5),5), "; orders < 55 divisible by 5 with a group having n5 > 1: ", Filtered([5,10..50], n -> ForAny(AllSmallGroups(n), G -> np(G,5) > 1)), " orders with an allowed n5 > 1 below 55: ", Filtered([5,10..50], n -> Allowed(n,5) <> [1]));
SL25 := SL(2,5); A5C2 := DirectProduct(A5, CyclicGroup(IsPermGroup,2)); S5 := SymmetricGroup(5);
res := [];
for G in [S5, SL25, A5C2] do hom := ActionHomomorphism(G, SylAll(G,5), OnPoints);
  Add(res, [np(G,5), NrOrd(G,2), Size(Centre(G)), Size(Kernel(hom)), ForAll(GeneratorsOfGroup(G), g -> SignPerm(Image(hom,g)) = 1), IdGroup(G)]); od;
up := [[1,1],[0,1]]*Z(5)^0; lo := [[1,0],[1,1]]*Z(5)^0;
nz := Filtered(Tuples(GF(5),2), v -> v <> [0,0]*Z(5));
SL25p := Action(SL25, nz, OnRight);
P("false-six-sylow-5-in-120: [n5, involutions, |Z|, |kernel|, image even, id] for S5, SL(2,5), A5xC2: ", res, " upper/lower subgroups differ ", Group(up) <> Group(lo), " |SL(2,5)| ", Size(SL25),
  " on 24 vectors: size ", Size(SL25p), " degree ", Length(nz), " kernel of SL25 action = {+-I} ", Kernel(ActionHomomorphism(SL25, SylAll(SL25,5), OnPoints)) = Group(-One(SL25)));
P("  groups of order 120 with n5 = 6: ", List(Filtered(AllSmallGroups(120), G -> np(G,5) = 6), G -> [StructureDescription(G), Size(Kernel(ActionHomomorphism(G, SylAll(G,5), OnPoints)))]));
# Exercises
P("Ex 1: A5 order 5 ", NrOrd(A5,5), " order 3 ", NrOrd(A5,3), " rest ", 60 - NrOrd(A5,5) - NrOrd(A5,3), " Sylow 2 union ", Length(Union(List(SylAll(A5,2), AsList))), " pairwise trivial ", ForAll(Combinations(SylAll(A5,2),2), c -> Size(Intersection(c[1],c[2])) = 1),
  " orders 6,10,15 present ", Filtered([6,10,15], d -> NrOrd(A5,d) > 0), " 15*3 ", 15*3);
gs := AllSmallGroups(60);
P("Ex 2: (a) non-simple with normal subgroup of order 5: ", ForAll(Filtered(gs, G -> not IsSimple(G)), G -> np(G,5) = 1), " (b) all: ", ForAll(gs, G -> np(G,5) = 1),
  " (c) normal order 3 => n5 = 1: ", ForAll(Filtered(gs, G -> np(G,3) = 1), G -> np(G,5) = 1), " (d) n5 = 1 and non-abelian exist: ", List(Filtered(gs, G -> np(G,5) = 1 and not IsAbelian(G)), StructureDescription){[1..3]},
  " D30 n5 ", np(D30,5), " abelian ", IsAbelian(D30), " A4xC5 n5 ", np(A4C5,5));
c5 := (1,2,3,4,5); r := (2,5)(3,4); NP := Normalizer(A5, Group(c5));
P("Ex 3: N(<c>) = <c,r> ", NP = Group(c5,r), " order ", Size(NP), " r c r^-1 = c^-1 ", LConj(r,c5) = c5^-1, " involutions in N ", NrOrd(NP,2), " pairs (s,Q) ", Sum(Syl5, Q -> NrOrd(Normalizer(A5,Q),2)), " involution classes ", Number(ConjugacyClasses(A5), cl -> Order(Representative(cl)) = 2));
S3C10 := DirectProduct(S3, CyclicGroup(IsPermGroup,10));
P("Ex 4: D30 n2 ", np(D30,2), " S3xC10 n2 ", np(S3C10,2), " n2 over order 60 ", Set(List(gs, G -> np(G,2))));
P("Ex 5: groups of order 60 with n3 = 10: ", List(Filtered(gs, G -> np(G,3) = 10), StructureDescription), " n3 values ", Set(List(gs, G -> np(G,3))), " C60 ", np(C60,3), " A4xC5 ", np(A4C5,3), " n5 = 6 groups: ", List(Filtered(gs, G -> np(G,5) = 6), StructureDescription));
P("Ex 6: A5 subgroup orders ", Set(List(ConjugacyClassesSubgroups(A5), c -> Size(Representative(c)))), " element orders ", Set(List(AsList(A5), Order)));
P("Ex 7: SL(2,5) n5 ", np(SL25,5), " kernel order ", Size(Kernel(ActionHomomorphism(SL25, SylAll(SL25,5), OnPoints))), "; V normal in S4 ", IsNormal(S4,V), " inside Da ", IsSubgroup(Da,V));
P("Ex 8: C21 abelian ", IsAbelian(CyclicGroup(21)), " groups of order 21 ", List(AllSmallGroups(21), IsAbelian));
P("Ex 9: 45+24+1 ", 45+24+1);
H12 := Filtered(List(ConjugacyClassesSubgroups(A5), c -> c), c -> Size(Representative(c)) = 12);
P("Ex 10: A5 classes of subgroups of order 12 ", Length(H12), " class size ", List(H12, Size), " A4? ", List(H12, c -> IdGroup(Representative(c)) = IdGroup(A4)));
A6 := AlternatingGroup(6);
P("Ex 11: allowed n5 for 360 ", Allowed(360,5), " A6 n5 ", np(A6,5), " 5-cycles ", NrOrd(A6,5), "; simple groups of order 360: ", List(Filtered(AllSmallGroups(360), IsSimple), StructureDescription));
P("Ex 12: groups of order 120 with n5 = 6, kernel 1 => S5: ", ForAll(Filtered(AllSmallGroups(120), G -> np(G,5) = 6 and Size(Kernel(ActionHomomorphism(G, SylAll(G,5), OnPoints))) = 1), G -> IdGroup(G) = IdGroup(S5)),
  "; kernel 2 => G/K = A5 and K central: ", ForAll(Filtered(AllSmallGroups(120), G -> np(G,5) = 6 and Size(Kernel(ActionHomomorphism(G, SylAll(G,5), OnPoints))) = 2), G -> IdGroup(G/Kernel(ActionHomomorphism(G, SylAll(G,5), OnPoints))) = IdGroup(A5) and IsSubset(Centre(G), Kernel(ActionHomomorphism(G, SylAll(G,5), OnPoints)))));
P("Ex 13: A ", Ap, " B ", Bp, " BAB^-1 ", LConj(Bp,Ap), " A^2 ", LP(Ap,Ap), " |<A,B>| ", Size(Group(Ap,Bp)), " abelian ", IsAbelian(Group(Ap,Bp)));
P("Ex 14: GL(3,2) element of order 14 ", NrOrd(GLp,14), " subgroup orders ", Set(List(ConjugacyClassesSubgroups(GLp), c -> Size(Representative(c)))), " 48 of order 7 ", NrOrd(GLp,7));
F21p := Group((1,2,3,4,5,6,7), (2,3,5)(4,7,6));
P("Ex 15: non-abelian 21 subgroups of order 3: ", Size(F21p), " ", Number(Filtered(AsList(F21p), x -> Order(x) = 3))/2, " 8*7 ", 8*7, " 28*2 ", 28*2);
# Ex 16
Kimg := Group(List(GeneratorsOfGroup(A5), Act));
sub60 := Filtered(ConjugacyClassesSubgroups(A6), c -> Size(Representative(c)) = 60);
all60 := Concatenation(List(sub60, AsList));
H6 := Stabilizer(A6, 6);
PhiS5 := g -> PermList(List([1..6], i -> Position(Num, Num[i]^g)));
tau := PhiS5((1,2));
P("Ex 16: K moves every point ", ForAll([1..6], i -> ForAny(GeneratorsOfGroup(Kimg), x -> i^x <> i)), " K conj to H6 in A6? ", IsConjugate(A6, Kimg, H6), " classes of order-60 subgroups ", Length(sub60), " sizes ", List(sub60, Size), " total ", Length(all60),
  " all A5 and self-normalising ", ForAll(all60, J -> IdGroup(J) = IdGroup(A5) and Normalizer(A6,J) = J), " each conj to H6 or K ", ForAll(all60, J -> IsConjugate(A6,J,H6) or IsConjugate(A6,J,Kimg)),
  " tau ", tau, " (claim (1,6)(2,4)(3,5)) odd ", SignPerm(tau) = -1, " normalises K ", Kimg^tau = Kimg, "; (12) sends word abc to cba: ", ForAll([1..6], i -> WordOf(Num[i]^(1,2)) = Reversed(words[i])));
hom := FactorCosetAction(A5, Representative(H12[1]));
P("Ex 17: points ", NrMovedPoints(Image(hom)), " kernel ", Size(Kernel(hom)), " image = A5 ", Image(hom) = AlternatingGroup(5));
P5 := SylowSubgroup(A5,5);
P("Ex 18: |N(P)| ", Size(Normalizer(A5,P5)), " P normalises a subgroup of order 3, 4 or 6: ", ForAny(Filtered(Concatenation(List(ConjugacyClassesSubgroups(A5), AsList)), L -> Size(L) in [3,4,6]), L -> IsSubgroup(Normalizer(A5,L), P5)),
  " normal subgroups of the n5=6 groups of order 60: ", List(Filtered(gs, G -> np(G,5) = 6), G -> List(NormalSubgroups(G), Size)));
P("time so far ", Runtime() - T0);


P("==== extra: find-flaw / fill-step / order-lines / true-false exercises with a computation ====");
# 02 Ex 5: binom(p^n m, p^n) = m mod p
bad := [];
for pp in [2,3,5,7] do for nn in [0..4] do for mm in [1..60] do
  if Binomial(pp^nn*mm, pp^nn) mod pp <> mm mod pp then Add(bad, [pp,nn,mm]); fi; od; od; od;
P("x.grp.sylow.existence.05 binom(p^n m,p^n) mod p <> m mod p, p<=7, n<=4, m<=60 (all m, not only p prime to m): ", bad);
# 02 Ex 7: S3, X = <(1 2)>, left coset (1 3)X and two products
XS := AsList(Group((1,2)));
P("x.grp.sylow.existence.07 (1 3)X = ", Set(List(XS, x -> LP((1,3), x))), " (claim {(1,3),(1,2,3)}); (1 3)(1 3) = ", LP((1,3),(1,3)), "; (1 2 3)(1 3) = ", LP((1,2,3),(1,3)), " (claim (2,3)) in X? ", LP((1,2,3),(1,3)) in XS);
# 02 Ex 13: S = {(1 3),(1 3 2)} in S3, stabiliser under left translation
SS := Set([(1,3),(1,3,2)]);
P("x.grp.sylow.existence.13 stabiliser of S: ", Filtered(AsList(S3), h -> Set(List(SS, s -> LP(h, s))) = SS), " (claim [(),(1,2)]); (1 2)(1 3) = ", LP((1,2),(1,3)), " (claim (1,3,2)); (1 2)(1 3 2) = ", LP((1,2),(1,3,2)), " (claim (1,3))");
# 03 Ex 7: V4, subgroups of order 2: N(R) = V4, not conjugate
V4x := Group((1,2)(3,4),(1,3)(2,4)); o2 := Filtered(AllSubgroups(V4x), H -> Size(H)=2);
P("x.grp.sylow.conjugacy-and-counting.07 V4: #subgroups of order 2 ", Length(o2), ", |N(R)| ", List(o2, R -> Size(Normalizer(V4x,R))), ", conjugacy classes of them ", Length(Filtered(ConjugacyClassesSubgroups(V4x), c -> Size(Representative(c))=2)));
# 04 Ex 2: answer False; witness S4, N = A4, p = 3
QQ := S4 / AlternatingGroup(4);
P("x.grp.sylow.normalisers-and-inheritance.02 <(1,2,3)> in A4 and Sylow in S4: ", Size(Group((1,2,3))) = 3^PValuation(24,3) and (1,2,3) in AlternatingGroup(4), "; |S4/A4| = ", Size(QQ), ", n3(S4/A4) = ", np(QQ,3), " (Sylow 3 of quotient exists, trivial)");
# 04 Ex 7: answer True. Sweep: N(P) normal => P normal
bad := [];
for n in Filtered([2..200], n -> not n in [64,128,192]) do for i in [1..NrSmallGroups(n)] do
  G := SmallGroup(n,i);
  for pp in PrimesOf(n) do
    Pp := SylowSubgroup(G,pp); M := Normalizer(G,Pp);
    if IsNormal(G,M) and not IsNormal(G,Pp) then Add(bad,[n,i,pp]); fi;
  od; od; od;
P("x.grp.sylow.normalisers-and-inheritance.07 groups of order 2..200 (skip 64,128,192) with N(P) normal but P not normal: ", bad, " (claim none)");
# 04 Ex 11: S3, P=<(1 2)>, H=<(1 3)>: |PH| = 4
PH := Set(List(Cartesian(AsList(Group((1,2))), AsList(Group((1,3)))), x -> LP(x[1],x[2])));
P("x.grp.sylow.normalisers-and-inheritance.11 |PH| = ", Size(PH), " (claim 4), |P cap H| = ", Size(Intersection(Group((1,2)),Group((1,3)))));
# 05 Ex 7: n_p(S_p) = (p-2)!, |N(P)| = p(p-1), number of p-cycles = (p-1)!
res := [];
for pp in [2,3,5,7] do
  G := SymmetricGroup(pp);
  Add(res, [pp, np(G,pp), Factorial(pp-2), Size(Normalizer(G, SylowSubgroup(G,pp))), pp*(pp-1),
    Number(ConjugacyClasses(G), c -> Order(Representative(c)) = pp and pp > 1) , Sum(Filtered(ConjugacyClasses(G), c -> Order(Representative(c)) = pp), Size), Factorial(pp-1), Factorial(pp-1) mod pp]);
od;
P("x.grp.sylow.sylow-in-concrete-groups.07 [p, n_p(S_p), (p-2)!, |N(P)|, p(p-1), #classes order p, #elements order p, (p-1)!, (p-1)! mod p]: ", res);
# 05 Ex 9: Legendre identity sum floor(n/p^i) = (n - s_p(n))/(p-1)
bad := [];
for pp in [2,3,5,7,11] do for n in [1..3000] do
  if Sum([1..LogInt(n,pp)], i -> QuoInt(n, pp^i)) * (pp-1) <> n - Sum(CoefficientsQadic(n,pp)) then Add(bad,[pp,n]); fi; od; od;
P("x.grp.sylow.sylow-in-concrete-groups.09 Legendre identity failures, p<=11, n<=3000: ", bad);
# 07 Ex 3: p<q primes, p not 1 mod q
P("x.grp.sylow.forcing-a-normal-sylow.03 pairs p<q<200 with p = 1 mod q: ", Filtered(Cartesian(Filtered([2..200],IsPrime),Filtered([2..200],IsPrime)), x -> x[1] < x[2] and x[1] mod x[2] = 1));
# 07 Ex 10: line C false for m=4, p=7; line H checked on examples (|G/K| vs n_p)
P("x.grp.sylow.forcing-a-normal-sylow.10 line C: 4 divides 6? ", IsInt(6/4), " (claim no)");

P("total time ", Runtime() - T0, " ms");
QUIT;
