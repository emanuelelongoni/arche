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
P("time so far ", Runtime() - T0);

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
for X in [[S3,2],[S3,3],[C6,2],[C6,3],[A4,2],[A4,3],[S4,3]] do
  G := X[1]; p := X[2]; pn := p^Number(Factors(Size(G)), q -> q = p);
  Add(res, [Size(G), p, Number(Orbits(G, Combinations(AsSSortedList(G), pn), LTrans), o -> Length(o) mod p <> 0), NSub(G, pn)]); od;
P("Ex 18(a),(b) [|G|, p, #orbits prime to p, #subgroups of order p^n]: ", res, " (claim S3:3,1; C6:1,1; A4:1,4; S4:4)");
P("Ex 18 A4 size-3 subsets orbit sizes ", OrbitSizesOnSubsets(A4, 3), " (claim 4 of size 4, 17 of size 12); C6 size 3: ", OrbitSizesOnSubsets(C6, 3));
P("time so far ", Runtime() - T0);
