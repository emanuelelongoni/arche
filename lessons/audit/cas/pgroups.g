# pgroups.g -- GAP 4.12 checks for the lessons in lessons/groups/pgroups/
# Run: timeout 900 gap -q pgroups.g < /dev/null
# Each line prints a unit id (short form) and the value GAP computed; compare with the lesson text
# (the comparison is recorded in pgroups-findings.md).
# Conventions (see README.md): D_n of order 2n is DihedralGroup(2n); GAP's x^g is g^-1 x g.
# The lesson's g x g^-1 is GAP's x^g for permutations (lessons compose right to left) and
# g*x*g^-1 for pc, fp and matrix groups. GAP's Comm(a,b) is a^-1 b^-1 a b; the lessons'
# commutator [x,y] = x y x^-1 y^-1 is computed by LC where it matters.

Pr := function(label, val) Print(label, " : ", val, "\n"); end;
CS := G -> SortedList(List(ConjugacyClasses(G), Size));
E1n := function(n,p) local m; m := NullMat(n,n,GF(p)); m[1][n] := One(GF(p)); return m; end;
UT := function(n,p) local gens, i, m;
  gens := [];
  for i in [1..n-1] do m := IdentityMat(n, GF(p)); m[i][i+1] := One(GF(p)); Add(gens, m); od;
  return Group(gens);
end;
Heis := p -> UT(3,p);
MinFaithDeg := MinimalFaithfulPermutationDegree;
# all groups of prime-power order used in sweeps; ORDERS is the list of orders swept
PPOrders := function(maxexp2, maxexp3, maxexp5, maxexp7)
  return Concatenation(List([1..maxexp2], i->2^i), List([1..maxexp3], i->3^i),
                       List([1..maxexp5], i->5^i), List([1..maxexp7], i->7^i), [11,121,1331,13,169,2197]);
end;
# Two settings. Default (BIG unbound or false): sweeps over p-groups of order 2^1..2^5, 3^1..3^4,
# 5^1..5^3, 7^1..7^3, 11, 121, 1331, 13, 169, 2197 (128 groups) and the shorter non-p-group ranges;
# about 3.5 minutes of CPU (222 s in the last run), 4 to 7.5 minutes of wall time depending on load.
# BIG := true (run: echo 'BIG := true; Read("pgroups.g");' | gap -q) adds 2^6 (395 groups in all)
# and the longer ranges recorded in pgroups-findings.md; about 25 minutes of CPU.
if not IsBound(BIG) then BIG := false; fi;
UpTo := function(big, small) if BIG then return big; else return small; fi; end;
if BIG then SWEEP := PPOrders(6, 4, 3, 3); else SWEEP := PPOrders(5, 4, 3, 3); fi;
PGroups := Concatenation(List(SWEEP, AllSmallGroups));;
Print("sweep orders: ", SWEEP, "  number of groups: ", Length(PGroups), "\n");
PrimeOf := G -> SmallestRootInt(Size(G));
Expo := G -> LogInt(Size(G), PrimeOf(G));
Sweep := function(label, pred)
  local bad;
  bad := Filtered(PGroups, G -> Size(G) > 1 and not pred(G));
  Print(label, " : counterexamples among the ", Length(PGroups), " swept p-groups: ",
        List(bad, IdGroup), "\n");
end;
OrdStat := G -> Collected(List(Elements(G), Order));
NrSubOfOrder := function(G, k) return Number(AllSubgroups(G), H -> Size(H) = k); end;
# ===================== 01-centre.md =====================
Print("\n##### 01-centre.md\n");
D4 := DihedralGroup(8);; Q8 := QuaternionGroup(8);;
Pr("pair-dihedral-and-heisenberg D4 class sizes", CS(D4));
Pr("pair-dihedral-and-heisenberg D4 |Z|", Size(Centre(D4)));
H3 := Heis(3);;
Pr("pair-dihedral-and-heisenberg |H3|, H3 class sizes", [Size(H3), CS(H3)]);
for p in [2,3,5,7] do
  H := Heis(p);
  Pr(Concatenation("eg-heisenberg-class-equation p=",String(p)," [|Z|, k, p^2+p-1, [G:Z]]"),
     [Size(Centre(H)), NrConjugacyClasses(H), p^2+p-1, Size(H)/Size(Centre(H))]);
od;
C2D4 := DirectProduct(CyclicGroup(2), D4);;
Pr("eg-c2-times-d4 class sizes", CS(C2D4));
Pr("eg-c2-times-d4 |Z|, Z cyclic?, k, bound 8+4-2", [Size(Centre(C2D4)), IsCyclic(Centre(C2D4)), NrConjugacyClasses(C2D4), 10]);
for p in [2,3,5] do for n in [2..5] do
  if p^(n*(n-1)/2) <= 5^6 then
    U := UT(n,p);
    Pr(Concatenation("eg-unitriangular-centre n=",String(n)," p=",String(p)," [|U|, p^(n(n-1)/2), |Z|]"),
      [Size(U), p^(n*(n-1)/2), Size(Centre(U))]);
    # centre is I + a E_1n
    Pr("   centre = {I + a E_1n}?", AsSet(Centre(U)) = AsSet(List(GF(p), a -> IdentityMat(n,GF(p)) + a*E1n(n,p))));
  fi;
od; od;
Pr("eg-two-primes-centreless S3, A4 class sizes", [CS(SymmetricGroup(3)), CS(AlternatingGroup(4))]);
# finite analogue of the wreath witness: C_p wr A with A finite has centre = constant functions (order p)
Pr("false-infinite-p-group-has-centre finite analogue |Z(C2 wr C2^2)|, |Z(C3 wr C3)|",
   [Size(Centre(WreathProduct(CyclicGroup(IsPermGroup,2), Group((1,2)(3,4),(1,3)(2,4))))), Size(Centre(WreathProduct(CyclicGroup(IsPermGroup,3), CyclicGroup(IsPermGroup,3))))]);
Pr("false-prime-power-class-sizes S3 class sizes, |Z|", [CS(SymmetricGroup(3)), Size(Centre(SymmetricGroup(3)))]);
Pr("false-centre-of-order-p |Z(C2xD4)|, |Z(C3xH3)|, |C3xH3|", [Size(Centre(C2D4)), Size(Centre(DirectProduct(CyclicGroup(3),H3))), 81]);
Pr("false-centre-of-order-p: nonabelian groups of order p^3 (p=2,3,5) with |Z|<>p",
   Filtered(Concatenation(List([8,27,125], AllSmallGroups)), G -> not IsAbelian(G) and Size(Centre(G)) <> RootInt(Size(G),3)));
Pr("false-central-quotient-centreless D4/Z(D4) id (V4=[4,2])", IdGroup(D4/Centre(D4)));
Pr("x.centre.01 (a) Q8 class sizes, |Z|", [CS(Q8), Size(Centre(Q8))]);
D8 := DihedralGroup(16);;
Pr("x.centre.01 (b) D8 (order 16) class sizes, |Z|", [CS(D8), Size(Centre(D8))]);
lists := [[9,[1,2,3,3]],[16,[1,1,2,4,8]],[27,[1,1,1,3,3,9,9]],[8,[1,1,2,2,2]],[25,[1,1,1,1,1,5,5,5,5]],[16,[1,1,1,1,2,2,2,2,2,2]]];
Pr("x.centre.02 realised by some group of that order? (a..f)",
   List(lists, l -> Filtered(List(AllSmallGroups(l[1]), IdGroup), id -> CS(SmallGroup(id)) = SortedList(l[2]))));
Pr("x.centre.03 (a) Z(V4) cyclic?, Z(C2xD4) cyclic?", [IsCyclic(Centre(ElementaryAbelianGroup(4))), IsCyclic(Centre(C2D4))]);
Pr("x.centre.03 (b) C3xD4 order, class sizes", [Size(DirectProduct(CyclicGroup(3),D4)), Set(CS(DirectProduct(CyclicGroup(3),D4)))]);
for q in [16, 81, 625] do
  Pr(Concatenation("x.centre.13 orders of centres among groups of order ", String(q)), Set(List(AllSmallGroups(q), G -> Size(Centre(G)))));
od;
Pr("x.centre.13 |Z(D8)|", Size(Centre(D8)));
for p in [2,3,5] do
  J := [[1,1,0],[0,1,1],[0,0,1]]*One(GF(p));
  V := Filtered(Elements(GF(p)^3), v->true);
  # semidirect product F_p^3 x| <J>, built as affine matrix group of degree 4
  gens := [ [[1,1,0,0],[0,1,1,0],[0,0,1,0],[0,0,0,1]]*One(GF(p)) ];
  for i in [1..3] do m := IdentityMat(4,GF(p)); m[i][4] := One(GF(p)); Add(gens, m); od;
  G := Group(gens);
  Pr(Concatenation("x.centre.13 m=1 construction p=",String(p)," [order J, |G|, |Z(G)|]"), [Order(J), Size(G), Size(Centre(G))]);
od;
for q in [8,27,125] do
  Pr(Concatenation("x.centre.14 nonabelian order ",String(q)," [|Z|, set of noncentral class sizes, k]"),
    List(Filtered(AllSmallGroups(q), G->not IsAbelian(G)), G -> [Size(Centre(G)), Set(Filtered(CS(G), x->x>1)), NrConjugacyClasses(G)]));
od;
Pr("x.centre.10 S3 noncentral class sizes (step 4 flaw)", Filtered(CS(SymmetricGroup(3)), x->x>1));
# Ex 16: minimal faithful degree of C_p x C_p
for p in [2,3] do
  Ecpp := ElementaryAbelianGroup(p^2);
  Pr(Concatenation("x.centre.16 p=",String(p)," min degree of faithful perm rep of CpxCp, 2p"), [MinFaithDeg(Ecpp), 2*p]);
od;
Pr("x.centre.17 (a) cp for D4,Q8,D8,C2xD4,H3,S3", List([D4,Q8,D8,C2D4,H3,SymmetricGroup(3)], G->NrConjugacyClasses(G)/Size(G)));

Print("#runtime (ms of CPU) after L01: ", Runtime(), "\n");
Sweep("SWEEP centre-nontrivial: p divides |Z(G)|", G -> Size(Centre(G)) mod PrimeOf(G) = 0);
Sweep("SWEEP class-sizes-powers-of-p: noncentral class sizes p^k, 1<=k<=n-2",
  G -> ForAll(Filtered(CS(G), x->x>1), x -> IsPrimePowerInt(x) and x mod PrimeOf(G)=0 and x <= Size(G)/PrimeOf(G)^2));
Sweep("SWEEP centre-index-at-least-p-squared: nonabelian => [G:Z]>=p^2",
  G -> IsAbelian(G) or Index(G, Centre(G)) >= PrimeOf(G)^2);
Sweep("SWEEP class-number-congruence (1): k(G) = 1 mod p-1",
  G -> PrimeOf(G)=2 or NrConjugacyClasses(G) mod (PrimeOf(G)-1) = 1);
Sweep("SWEEP class-number-congruence (2): nonabelian => k <= p^(n-1)+p^(n-2)-p^(n-3), equality iff [G:Z]=p^2",
  function(G) local p,n,b; if IsAbelian(G) then return true; fi; p:=PrimeOf(G); n:=Expo(G);
    b := p^(n-1)+p^(n-2)-p^(n-3);
    return n>=3 and NrConjugacyClasses(G) <= b and ((NrConjugacyClasses(G)=b) = (Index(G,Centre(G))=p^2)); end);
Sweep("SWEEP x.centre.15(a): #central elements of order p = -1 mod p",
  G -> Number(Centre(G), z -> Order(z)=PrimeOf(G)) mod PrimeOf(G) = PrimeOf(G)-1);
Print("x.centre.15(b) sweep all groups of order 2..", UpTo(200,100), ", each prime p | |G|: #elements of order p = -1 mod p : counterexamples ",
  Filtered(Concatenation(List([2..UpTo(200,100)], n -> List(AllSmallGroups(n), IdGroup))),
    id -> ForAny(PrimeDivisors(id[1]), p -> Number(SmallGroup(id), x->Order(x)=p) mod p <> p-1)), "\n");
Print("x.centre.17(d): max cp over nonabelian groups of order <=", UpTo(200,100), ": ",
  Maximum(List(Filtered(Concatenation(List([1..UpTo(200,100)], AllSmallGroups)), G->not IsAbelian(G)), G->NrConjugacyClasses(G)/Size(G))),"\n");
Print( "; over nonabelian odd order <=", UpTo(999,300), " : ",
  Maximum(List(Filtered(Concatenation(List(Filtered([1..UpTo(999,300)], IsOddInt), AllSmallGroups)), G->not IsAbelian(G)), G->NrConjugacyClasses(G)/Size(G))), "\n");

# Added: sweeps for theorems of this lesson that had no check of their own
Pr(Concatenation("p-group-iff-prime-power-order: groups of order <= ", String(UpTo(100,60)), " where 'every element order is a power of one and the same prime' <> '|G| is a prime power'"),
  Filtered(Concatenation(List([2..UpTo(100,60)], n -> List(AllSmallGroups(n), G -> [G, n]))), Gn ->
    (Length(Set(Concatenation(List(AsList(Gn[1]), x -> PrimeDivisors(Order(x)))))) = 1) <> IsPrimePowerInt(Gn[2])));
Print("#runtime (ms of CPU) after S01: ", Runtime(), "\n");
# ===================== 02-order-p-squared.md =====================
Print("\n##### 02-order-p-squared.md\n");
Pr("pair-c9-and-c3-by-c3 C9, C3xC3 element orders", [OrdStat(CyclicGroup(9)), OrdStat(ElementaryAbelianGroup(9))]);
Pr("pair-c9-and-c3-by-c3 #subgroups order 3 in C9, C3xC3", [NrSubOfOrder(CyclicGroup(9),3), NrSubOfOrder(ElementaryAbelianGroup(9),3)]);
Pr("pair: #elements of order 2 in C4, V4", [Number(CyclicGroup(4), x->Order(x)=2), Number(ElementaryAbelianGroup(4), x->Order(x)=2)]);
Pr("order-p-squared + classification: groups of order p^2 (p<=13): [p^2, NrSmallGroups, all abelian?]",
  List([2,3,5,7,11,13], p -> [p^2, NrSmallGroups(p^2), ForAll(AllSmallGroups(p^2), IsAbelian)]));
Pr("order-p-squared-classification: per group of order p^2, [cyclic?, #elements of order p]",
  List([2,3,5,7], p -> List(AllSmallGroups(p^2), G -> [IsCyclic(G), Number(G, x->Order(x)=p)])));
Pr("subgroups-of-order-p-squared-group: [p, #subgroups C_{p^2}, #subgroups CpxCp, p+3, #order-p subgroups CpxCp]",
  List([2,3,5,7], p -> [p, Length(AllSubgroups(CyclicGroup(p^2))), Length(AllSubgroups(ElementaryAbelianGroup(p^2))), p+3,
                        NrSubOfOrder(ElementaryAbelianGroup(p^2), p)]));
for q in [4,9,25] do
  for G in AllSmallGroups(q) do
    Pr(Concatenation("eg-order-p-squared-small-orders ", StructureDescription(G), " [element orders, #subgroups of order p]"),
       [OrdStat(G), NrSubOfOrder(G, RootInt(q))]);
  od;
od;
Pr("eg-order-p-squared-d4-central-quotient [D4/Z id, |C(s)|]", [IdGroup(D4/Centre(D4)), List(Filtered(Elements(D4), x->Order(x)=2 and not x in Centre(D4)), x->Size(Centralizer(D4,x)))]);
Pr("false-order-p-cubed-abelian: H3 [abelian?, |Z|, exponent]", [IsAbelian(H3), Size(Centre(H3)), Exponent(H3)]);
Pr("false-abelian-central-quotient D4: [D4/Z abelian?, D4 abelian?]", [IsAbelian(D4/Centre(D4)), IsAbelian(D4)]);
Pr("false-order-two-primes-abelian S3 abelian?", IsAbelian(SymmetricGroup(3)));
Pr("false-square-order-abelian: least square order with a nonabelian group", First([1..20], k -> ForAny(AllSmallGroups(k^2), G->not IsAbelian(G)))^2);
Pr("false-square-order-abelian: |Z(D8)|, |Z(S3xS3)|, D8/Z(D8) id (D4=[8,3])",
   [Size(Centre(D8)), Size(Centre(DirectProduct(SymmetricGroup(3),SymmetricGroup(3)))), IdGroup(D8/Centre(D8))]);
Pr("x.order-p-squared.01 element orders C9, C3^2, C25, C5^2",
   List([CyclicGroup(9), ElementaryAbelianGroup(9), CyclicGroup(25), ElementaryAbelianGroup(25)], OrdStat));
Pr("x.order-p-squared.01 NrSmallGroups(9), (25)", [NrSmallGroups(9), NrSmallGroups(25)]);
Pr("x.order-p-squared.04 (a) V4 has element of order 4?", ForAny(ElementaryAbelianGroup(4), x->Order(x)=4));
Pr("x.order-p-squared.04 (b) #nontrivial proper subgroups of C4", Length(AllSubgroups(CyclicGroup(4)))-2);
Pr("x.order-p-squared.04 (d) minimal faithful degree of C9, C4, V4", List([CyclicGroup(9),CyclicGroup(4),ElementaryAbelianGroup(4)], MinFaithDeg));
Pr("x.order-p-squared.06 #subgroups C9, C3^2, C25, C5^2", List([CyclicGroup(9), ElementaryAbelianGroup(9), CyclicGroup(25), ElementaryAbelianGroup(25)], G->Length(AllSubgroups(G))));
NrHoms := function(G,H) return Length(AllHomomorphisms(G,H)); end;
C9 := CyclicGroup(9);; E9 := ElementaryAbelianGroup(9);; C3 := CyclicGroup(3);;
Pr("x.order-p-squared.08 #Hom (a) C3^2->C3 (b) C9->C3^2 (c) C3^2->C9 (d) C9->C9", [NrHoms(E9,C3), NrHoms(C9,E9), NrHoms(E9,C9), NrHoms(C9,C9)]);
Pr("x.order-p-squared.08 #injective in (b), #surjective in (c)",
   [Number(AllHomomorphisms(C9,E9), IsInjective), Number(AllHomomorphisms(E9,C9), IsSurjective)]);
C4 := CyclicGroup(4);; V4 := ElementaryAbelianGroup(4);; C2 := CyclicGroup(2);;
Pr("x.order-p-squared.08 p=2: #Hom V4->C2, C4->V4, V4->C4, C4->C4; inj in (b); surj in (c)",
   [NrHoms(V4,C2), NrHoms(C4,V4), NrHoms(V4,C4), NrHoms(C4,C4), Number(AllHomomorphisms(C4,V4), IsInjective), Number(AllHomomorphisms(V4,C4), IsSurjective)]);
CQ := G -> IdGroup(G/Centre(G));
Pr(Concatenation("x.order-p-squared.09 central quotients occurring for |G|<=", String(UpTo(200,100)), " that are C5, C4 (expect none)"),
   Filtered(Concatenation(List([1..UpTo(200,100)], n->List(AllSmallGroups(n), IdGroup))), id -> CQ(SmallGroup(id)) in [[5,1],[4,1]]));
Pr("x.order-p-squared.09 (b) D4/Z, Q8/Z; (c) H3/Z (C3^2=[9,2]); (e) |C2xD4|, |Z|", [CQ(D4), CQ(Q8), CQ(H3), Size(C2D4), Size(Centre(C2D4))]);
Pr("x.order-p-squared.11 (c) D8: |C(s)| for reflections s", Set(List(Filtered(Elements(D8), x->Order(x)=2 and not x in Centre(D8)), x->Size(Centralizer(D8,x)))));
Pr("x.order-p-squared.11 (c) groups of order 16,81 with a noncentral centraliser of order <> p^3 (IdGroup)",
   List(Filtered(Concatenation(AllSmallGroups(16), AllSmallGroups(81)), G -> ForAny(ConjugacyClasses(G), c -> Size(c)>1 and Size(Centralizer(G,Representative(c))) <> Size(G)/PrimeOf(G))), IdGroup));
Sweep("SWEEP x.order-p-squared.11 (d): |G|=p^4, |Z|=p^2 => noncentral centralisers of order p^3",
  G -> not (Expo(G)=4 and Size(Centre(G))=PrimeOf(G)^2) or ForAll(ConjugacyClasses(G), c -> Size(c)=1 or Size(Centralizer(G, Representative(c))) = PrimeOf(G)^3));
Sweep("SWEEP centraliser-sandwich (order p^3 part): nonabelian |G|=p^3 => |Z|=p, noncentral |C(x)|=p^2",
  G -> not (Expo(G)=3 and not IsAbelian(G)) or (Size(Centre(G))=PrimeOf(G) and ForAll(ConjugacyClasses(G), c -> Size(c)=1 or Size(Centralizer(G,Representative(c)))=PrimeOf(G)^2)));
Pr("x.order-p-squared.13 orders of centres for groups of order 16 and the examples C16, C2xD4, D8", [Set(List(AllSmallGroups(16), G->Size(Centre(G)))), Size(Centre(CyclicGroup(16))), Size(Centre(C2D4)), Size(Centre(D8))]);
Pr("x.order-p-squared.14 min faithful degree [C3^2, C9, C5^2, C25]", List([E9, C9, ElementaryAbelianGroup(25), CyclicGroup(25)], MinFaithDeg));
Pr("x.order-p-squared.15 |Aut(V4)|, |Aut(C3^2)|, |Aut(C4)|, |Aut(C9)|, |Aut(C25)|, orbits of Aut(C9) on C9\\{e}",
   [Size(AutomorphismGroup(V4)), Size(AutomorphismGroup(E9)), Size(AutomorphismGroup(C4)), Size(AutomorphismGroup(C9)), Size(AutomorphismGroup(CyclicGroup(25))),
    Length(Orbits(AutomorphismGroup(C9), Difference(Elements(C9),[One(C9)])))]);
Pr("x.order-p-squared.16 (a) n<=30 with every group abelian", Filtered([1..30], n -> ForAll(AllSmallGroups(n), IsAbelian)));
NrAb := n -> Product(List(Collected(Factors(n)), pe -> NrPartitions(pe[2])));
RuleAb := function(n) local c, ps; if n=1 then return true; fi; c := Collected(Factors(n));
  if ForAny(c, pe -> pe[2] >= 3) then return false; fi; ps := List(c, pe->pe[1]);
  return not ForAny(c, pe -> ForAny(ps, q -> (pe[1]^pe[2]-1) mod q = 0)); end;
Pr("x.order-p-squared.16 (c) n=45, 75 all abelian?", [NrSmallGroups(45)=NrAb(45), NrSmallGroups(75)=NrAb(75)]);
Pr("x.order-p-squared.16 corrected rule vs truth, n<=2000 with the library available: mismatches",
   Filtered(Filtered([1..2000], SmallGroupsAvailable), n -> RuleAb(n) <> (NrSmallGroups(n) = NrAb(n))));
Pr("x.order-p-squared.17 D4: k, #subgroups of order 4", [NrConjugacyClasses(D4), NrSubOfOrder(D4,4)]);
Sweep("SWEEP x.order-p-squared.17: nonabelian p^3: p+1 subgroups of order p^2, all abelian normal containing Z",
  function(G) local p, S; if Expo(G)<>3 or IsAbelian(G) then return true; fi; p := PrimeOf(G);
    S := Filtered(AllSubgroups(G), H->Size(H)=p^2);
    return Length(S)=p+1 and ForAll(S, H -> IsAbelian(H) and IsNormal(G,H) and IsSubgroup(H, Centre(G))); end);

Print("#runtime (ms of CPU) after L02: ", Runtime(), "\n");
# ===================== 03-normal-meets-centre.md =====================
Print("\n##### 03-normal-meets-centre.md\n");
NS := G -> NormalSubgroups(G);
Pr("pair D4: #normal subgroups, their orders, all nontrivial contain Z?", [Length(NS(D4)), SortedList(List(NS(D4),Size)), ForAll(NS(D4), N->Size(N)=1 or IsSubgroup(N,Centre(D4)))]);
Pr("pair D4: #subgroups of order 2, #normal ones", [NrSubOfOrder(D4,2), Number(NS(D4), N->Size(N)=2)]);
Pr("pair H3: class sizes, exponent", [CS(H3), Exponent(H3)]);
Pr("pair H3: #subgroups of order 3, #normal, #order 9, #normal order 9 containing Z",
   [NrSubOfOrder(H3,3), Number(NS(H3), N->Size(N)=3), NrSubOfOrder(H3,9), Number(NS(H3), N->Size(N)=9 and IsSubgroup(N,Centre(H3)))]);
Pr("eg-normal-subgroups-of-q8-and-d8 Q8: #subgroups, #normal, all nontrivial contain -1?",
   [Length(AllSubgroups(Q8)), Length(NS(Q8)), ForAll(AllSubgroups(Q8), H->Size(H)=1 or IsSubgroup(H,Centre(Q8)))]);
Pr("eg-normal-subgroups-of-q8-and-d8 D8: class sizes, normal subgroup orders, #normal of order 4, all nontrivial normal contain Z",
   [CS(D8), SortedList(List(NS(D8),Size)), Number(NS(D8),N->Size(N)=4), ForAll(NS(D8), N->Size(N)=1 or IsSubgroup(N,Centre(D8)))]);
MNA := G -> Filtered(NS(G), A -> IsAbelian(A) and not ForAny(NS(G), B -> IsAbelian(B) and Size(B)>Size(A) and IsSubgroup(B,A)));
Pr("eg-maximal-normal-abelian-subgroups-of-d4: [id, self-centralising?] for each MNA", List(MNA(D4), A->[IdGroup(A), Centralizer(D4,A)=A]));
Pr("eg-maximal-normal-abelian-subgroups-of-d4: |Aut(C4)|, |Aut(V4)|", [Size(AutomorphismGroup(C4)), Size(AutomorphismGroup(V4))]);
# D8 generators: r of order 8, s reflection
r8 := First(Elements(D8), x->Order(x)=8);; s8 := First(Elements(D8), x->Order(x)=2 and not x in Centre(D8));;
A := Subgroup(D8, [s8, r8^4]);;
Pr("eg-self-centralising-not-normal-in-d8: A=<s,r^4>: [id, C(A)=A, normal?, index of C(A)]", [IdGroup(A), Centralizer(D8,A)=A, IsNormal(D8,A), Index(D8, Centralizer(D8,A))]);
s4 := First(Elements(D4), x->Order(x)=2 and not x in Centre(D4));;
Pr("false-every-subgroup-meets-centre: |<s> cap Z(D4)|", Size(Intersection(Subgroup(D4,[s4]), Centre(D4))));
# C2 x D4 : N = 1 x <r>
emb2 := Embedding(C2D4, 2);; r4 := First(Elements(D4), x->Order(x)=4);;
N := Image(emb2, Subgroup(D4,[r4]));;
Pr("false-normal-comparable-with-centre C2xD4, N=1x<r>: [normal, |N cap Z|, N<=Z, Z<=N]", [IsNormal(C2D4,N), Size(Intersection(N,Centre(C2D4))), IsSubgroup(Centre(C2D4),N), IsSubgroup(N,Centre(C2D4))]);
C3H3 := DirectProduct(CyclicGroup(3), H3);;
N := Image(Embedding(C3H3,2), Subgroup(H3, [ [[1,0,0],[0,1,1],[0,0,1]]*Z(3)^0, [[1,0,1],[0,1,0],[0,0,1]]*Z(3)^0 ]));;
Pr("false-normal-comparable-with-centre C3xH3, N=1x{(0,b,c)}: [normal, |N cap Z|, N<=Z, Z<=N]", [IsNormal(C3H3,N), Size(Intersection(N,Centre(C3H3))), IsSubgroup(Centre(C3H3),N), IsSubgroup(N,Centre(C3H3))]);
Pr("false-normal-comparable-with-centre: groups of order p^k<=p^3 (p<=5) with a normal N neither <=Z nor >=Z",
   List(Filtered(Concatenation(List([2,4,8,3,9,27,5,25,125], AllSmallGroups)), G -> ForAny(NS(G), N -> not IsSubgroup(Centre(G),N) and not IsSubgroup(N,Centre(G)))), IdGroup));
Pr("false-normal-of-order-p-squared-central D4,<r>: [normal, central?, index of C]", [IsNormal(D4,Subgroup(D4,[r4])), IsSubgroup(Centre(D4),Subgroup(D4,[r4])), Index(D4,Centralizer(D4,Subgroup(D4,[r4])))]);
S3C2 := DirectProduct(SymmetricGroup(3), CyclicGroup(2));;
N := Image(Embedding(S3C2,1), AlternatingGroup(3));;
Pr("false-normal-meets-centre-in-general S3xC2: [|Z|, normal A3x1, |A3x1 cap Z|]", [Size(Centre(S3C2)), IsNormal(S3C2,N), Size(Intersection(N,Centre(S3C2)))]);
Pr("false-normal-meets-centre-in-general: smallest order of a group with Z<>1 and a normal N<>1 with N cap Z=1",
   First([1..12], n -> ForAny(AllSmallGroups(n), G -> Size(Centre(G))>1 and ForAny(NS(G), N->Size(N)>1 and Size(Intersection(N,Centre(G)))=1))));
Pr("false-normal-of-prime-order-central S3: [|Z|, A3 normal]", [Size(Centre(SymmetricGroup(3))), IsNormal(SymmetricGroup(3), AlternatingGroup(3))]);
A4 := AlternatingGroup(4);; V4p := Group((1,2)(3,4),(1,3)(2,4));;
Pr("false-centraliser-index-in-general A4,V4: index of C(V4)", Index(A4, Centralizer(A4,V4p)));
SL23 := SL(2,3);;
Pr("false-maximal-normal-abelian-...-in-general SL(2,3): normal subgroup ids, MNA ids, |C(MNA)|", [List(NS(SL23), IdGroup), List(MNA(SL23), IdGroup), List(MNA(SL23), A->Size(Centralizer(SL23,A)))]);
Pr("false-normal-meets-centre-infinite finite analogue C2 wr C2^2, C3 wr C3: base group meets centre?",
   List([WreathProduct(CyclicGroup(IsPermGroup,2), Group((1,2)(3,4),(1,3)(2,4))), WreathProduct(CyclicGroup(IsPermGroup,3), CyclicGroup(IsPermGroup,3))],
        W -> Size(Intersection(Image(Embedding(W,1)) , Centre(W))) ));
Pr("x.normal-meets-centre.01 C2xD4: #minimal normal subgroups", Length(Filtered(MinimalNormalSubgroups(C2D4), x->true)));
Pr("x.normal-meets-centre.02 (a) V4, N=C2x1 contains Z? (d) D4 <r>: |N|,|N cap Z|", [IsSubgroup(Subgroup(V4,[V4.1]), V4), [4, Size(Intersection(Subgroup(D4,[r4]),Centre(D4)))]]);
for p in [2,3,5] do
  H := Heis(p);
  Pr(Concatenation("x.normal-meets-centre.04 H_",String(p),": [#normal, p+4, orders, all nontrivial contain Z]"),
     [Length(NS(H)), p+4, Collected(List(NS(H),Size)), ForAll(NS(H), N->Size(N)=1 or IsSubgroup(N,Centre(H)))]);
od;
Pr("x.normal-meets-centre.07 D8, N=<r^2>,<r>,<r^2,s>,<r^2,rs>: [C(N) order, induced Aut order, |Aut N|]",
   List([Subgroup(D8,[r8^2]), Subgroup(D8,[r8]), Subgroup(D8,[r8^2,s8]), Subgroup(D8,[r8^2,r8*s8])],
        N -> [Size(Centralizer(D8,N)), Index(D8,Centralizer(D8,N)), Size(AutomorphismGroup(N)), IdGroup(N)]));
Pr("x.normal-meets-centre.10 (a)(b)(c) C2xD4 N=1x<s,r^2>: [id, normal, central, index C]; D8 N=<r^2>: same",
   [ (function() local N; N := Image(emb2, Subgroup(D4,[s4, r4^2])); return [IdGroup(N), IsNormal(C2D4,N), IsSubgroup(Centre(C2D4),N), Index(C2D4,Centralizer(C2D4,N))]; end)(),
     [IdGroup(Subgroup(D8,[r8^2])), IsNormal(D8,Subgroup(D8,[r8^2])), IsSubgroup(Centre(D8),Subgroup(D8,[r8^2])), Index(D8,Centralizer(D8,Subgroup(D8,[r8^2])))] ]);
Pr("x.normal-meets-centre.10 (d) groups of order 16 with a normal N of order 4, |C(N)|=4",
   List(Filtered(AllSmallGroups(16), G -> ForAny(NS(G), N->Size(N)=4 and Size(Centralizer(G,N))=4)), IdGroup));
Sweep("SWEEP normal-of-order-p-squared: normal N of order p^2 => abelian, [G:C(N)] in {1,p}, =1 iff N<=Z",
  G -> ForAll(Filtered(NS(G), N->Size(N)=PrimeOf(G)^2), N -> IsAbelian(N) and Index(G,Centralizer(G,N)) in [1,PrimeOf(G)] and ((Index(G,Centralizer(G,N))=1) = IsSubgroup(Centre(G),N))));
Pr("x.normal-meets-centre.12 groups of order p^4 (p=2,3,5) with normal A of order p^2, C(A)=A (bound p^3 says none)",
   List(Filtered(Concatenation(List([16,81,625],AllSmallGroups)), G -> ForAny(NS(G), A->Size(A)=PrimeOf(G)^2 and Centralizer(G,A)=A)), IdGroup));
for p in [2,3,5] do H := Heis(p);
  Pr(Concatenation("x.normal-meets-centre.12 H_",String(p)," A={(0,b,c)}: [|A|, normal, C(A)=A]"),
    (function() local A; A := Subgroup(H, [IdentityMat(3,GF(p))+ (function() local m; m:=NullMat(3,3,GF(p)); m[2][3]:=One(GF(p)); return m; end)(), IdentityMat(3,GF(p))+E1n(3,p)]);
      return [Size(A), IsNormal(H,A), Centralizer(H,A)=A]; end)());
od;
Pr("x.normal-meets-centre.13 (c) S4: normal subgroup orders, |Z|", [List(NS(SymmetricGroup(4)),Size), Size(Centre(SymmetricGroup(4)))]);
Pr(Concatenation("x.normal-meets-centre.13 (d) sweep groups of order <=", String(UpTo(100,60)), ": normal subgroups of order q (q smallest prime) that are not central"),
   Filtered(Concatenation(List([2..UpTo(100,60)], n->List(AllSmallGroups(n),IdGroup))), id -> (function(G) local q; q := SmallestRootInt(1)*Minimum(PrimeDivisors(Size(G)));
        return ForAny(NS(G), N -> Size(N)=q and not IsSubgroup(Centre(G),N)); end)(SmallGroup(id))));
Sweep("SWEEP x.normal-meets-centre.13 (b): exactly one minimal normal subgroup => Z cyclic",
  G -> Length(MinimalNormalSubgroups(G)) <> 1 or IsCyclic(Centre(G)));
MaxAb := G -> Filtered(AllSubgroups(G), A -> IsAbelian(A) and Centralizer(G,A)=A);   # maximal abelian <=> self-centralising
Q16 := QuaternionGroup(16);;
Pr("x.normal-meets-centre.16 (a) order 8 nonabelian: all maximal abelian normal?", List(Filtered(AllSmallGroups(8), G->not IsAbelian(G)), G -> ForAll(MaxAb(G), A->IsNormal(G,A))));
Pr("x.normal-meets-centre.16 (b) Q16: non-normal maximal abelian subgroups (ids)", List(Filtered(MaxAb(Q16), A->not IsNormal(Q16,A)), IdGroup));
Pr("x.normal-meets-centre.16 groups of order 16 with a non-normal maximal abelian subgroup [id, |Z|]", List(Filtered(AllSmallGroups(16), G->ForAny(MaxAb(G),A->not IsNormal(G,A))), G->[IdGroup(G), Size(Centre(G))]));
Pr("x.normal-meets-centre.16 #elements of order 2 in D8, Q16", [Number(D8, x->Order(x)=2), Number(Q16, x->Order(x)=2)]);
for p in [2,3] do U := UT(4,p);
  A := Subgroup(U, Filtered(GeneratorsOfGroup(Group(List([1..3], i -> (function() local m; m := IdentityMat(4,GF(p)); m[i][4] := One(GF(p)); return m; end)()))), x->true));
  Pr(Concatenation("x.normal-meets-centre.18 UT4(",String(p),") A=last column: [|U|, |A|, normal, abelian, C(A)=A]"), [Size(U), Size(A), IsNormal(U,A), IsAbelian(A), Centralizer(U,A)=A]);
od;
Pr("x.normal-meets-centre.18 |Aut| of C8, C4xC2, C2^3; C27, C9xC3, C3^3",
   List([[8,1],[8,2],[8,5],[27,1],[27,2],[27,5]], id -> Size(AutomorphismGroup(SmallGroup(id)))));
# order 128 sweep for x.normal-meets-centre.18 dropped: NormalSubgroups over the 2328 groups did not finish in 10 minutes.
if BIG then Pr("x.normal-meets-centre.18 groups of order 64 with a normal self-centralising subgroup of order 8 (count)",
   Number(AllSmallGroups(64), G -> ForAny(NormalSubgroups(G), A->Size(A)=8 and Centralizer(G,A)=A))); fi;
Pr("x.normal-meets-centre.08 (c) #minimal normal subgroups: C2^3, C3^3, C4xC2, C9xC3", List([[8,5],[27,5],[8,2],[27,2]], id->Length(MinimalNormalSubgroups(SmallGroup(id)))));
Pr("x.normal-meets-centre.15 (c) min faithful degree Q8, D4", [MinFaithDeg(Q8), MinFaithDeg(D4)]);
kGN := function(G,N) return Number(ConjugacyClasses(G), c -> Representative(c) in N); end;
Pr("x.normal-meets-centre.17 (a) H3: k_G(N) by |N|; D4: k_G(N) by |N|", [Collected(List(NS(H3), N->[Size(N),kGN(H3,N)])), Collected(List(NS(D4), N->[Size(N),kGN(D4,N)]))]);
Pr("x.normal-meets-centre.17 (b) H5: k_G(N) by |N|", Collected(List(NS(Heis(5)), N->[Size(N),kGN(Heis(5),N)])));
Sweep("SWEEP x.normal-meets-centre.17 (b),(c): k_G(N)=1 mod p-1; k_G(N) <= |N cap Z| + (|N|-|N cap Z|)/p",
  G -> ForAll(NS(G), N -> (PrimeOf(G)=2 or kGN(G,N) mod (PrimeOf(G)-1) = 1) and kGN(G,N) <= Size(Intersection(N,Centre(G))) + (Size(N)-Size(Intersection(N,Centre(G))))/PrimeOf(G)));
Sweep("SWEEP normal-meets-centre: p divides |N cap Z| for normal N<>1",
  G -> ForAll(NS(G), N -> Size(N)=1 or Size(Intersection(N,Centre(G))) mod PrimeOf(G) = 0));
Sweep("SWEEP minimal-normal-order-p: minimal normal subgroups = subgroups of order p of Z",
  G -> Set(MinimalNormalSubgroups(G)) = Set(Filtered(AllSubgroups(Centre(G)), H->Size(H)=PrimeOf(G))));
Sweep("SWEEP maximal-normal-abelian-self-centralising: each MNA A has C(A)=A; and normal A with C(A)=A is MNA",
  G -> ForAll(MNA(G), A -> Centralizer(G,A)=A) and ForAll(NS(G), A -> Centralizer(G,A)<>A or A in MNA(G)));

# Added: sweeps for theorems of this lesson that had no check of their own
Sweep("SWEEP normal-of-order-p-central: every normal subgroup of order p lies in Z(G)",
  G -> ForAll(Filtered(NormalSubgroups(G), N -> Size(N) = PrimeOf(G)), N -> IsSubset(Centre(G), N)));
Print("#runtime (ms of CPU) after L03: ", Runtime(), "\n");
# ===================== 04-subgroups-of-every-order.md =====================
Print("\n##### 04-subgroups-of-every-order.md\n");
NSByOrder := G -> Collected(List(NormalSubgroups(G), Size));
SubOrders := G -> Set(List(ConjugacyClassesSubgroups(G), c -> Size(Representative(c))));
Pr("pair D4: normal subgroups by order; Q8: all subgroups normal?", [NSByOrder(D4), ForAll(AllSubgroups(Q8), H->IsNormal(Q8,H))]);
Pr("pair A4: |Z|, subgroup orders, normal subgroup orders", [Size(Centre(A4)), SubOrders(A4), List(NormalSubgroups(A4),Size)]);
Pr("pair D4/<r^2> id (V4=[4,2])", IdGroup(D4/Centre(D4)));
Pr("eg-chains-in-three-groups D8: <r^d> normal for d=4,2,1; Z(D8)=<r^4>", [List([4,2,1], d->IsNormal(D8, Subgroup(D8,[r8^d]))), Centre(D8)=Subgroup(D8,[r8^4])]);
U42 := UT(4,2);;
Pr("eg-chains-in-three-groups UT4(2): |U|, |Z|", [Size(U42), Size(Centre(U42))]);
EntrySub := function(U, n, p, cond)  # subgroup of matrices of U satisfying cond
  return Subgroup(U, Filtered(Elements(U), cond)); end;
chain := [ x -> x = x^0,
           x -> ForAll([[1,2],[2,3],[3,4],[1,3],[2,4]], ij -> IsZero(x[ij[1]][ij[2]])),
           x -> ForAll([[1,2],[2,3],[3,4],[2,4]], ij -> IsZero(x[ij[1]][ij[2]])),
           x -> ForAll([[1,2],[2,3],[3,4]], ij -> IsZero(x[ij[1]][ij[2]])),
           x -> ForAll([[2,3],[3,4]], ij -> IsZero(x[ij[1]][ij[2]])),
           x -> IsZero(x[3][4]),
           x -> true ];
chainS := List(chain, c -> Subgroup(U42, Filtered(Elements(U42), c)));;
Pr("eg-chains-in-three-groups UT4(2) chain: orders, all normal, C = centre", [List(chainS, Size), ForAll(chainS, S->IsNormal(U42,S)), chainS[2]=Centre(U42)]);
IsCentralChain := function(G, ch) local i; for i in [1..Length(ch)-1] do
   if not IsSubgroup(ch[i], CommutatorSubgroup(ch[i+1], G)) then return false; fi; od; return true; end;
Pr("eg-chains-in-three-groups UT4(2) chain is central (each [G_{i+1},G] <= G_i)", IsCentralChain(U42, chainS));
Pr("eg-proof-b-in-c2-x-d4: normal subgroups by order; #normal of order 8 containing Z; C2xD4/Z id",
   [NSByOrder(C2D4), Number(NormalSubgroups(C2D4), N->Size(N)=8 and IsSubgroup(N,Centre(C2D4))), IdGroup(C2D4/Centre(C2D4))]);
S4 := SymmetricGroup(4);;
Pr("eg-s4-has-every-order: subgroup orders of S4, normal subgroup orders", [SubOrders(S4), List(NormalSubgroups(S4),Size)]);
Pr("eg-s4: <(1,2,3,4),(1,3)> id (D4=[8,3])", IdGroup(Group((1,2,3,4),(1,3))));
Pr("eg-chain-not-normal-in-d4 / false-every-subgroup-normal: <s> normal in D4?", IsNormal(D4, Subgroup(D4,[s4])));
Pr("false-converse-of-lagrange A4 has subgroup of order 6?", 6 in SubOrders(A4));
Pr("false-unique-subgroup-of-each-order: V4 #subgroups order 2; D4 #normal order 4", [NrSubOfOrder(V4,2), Number(NormalSubgroups(D4), N->Size(N)=4)]);
D4D4 := DirectProduct(D4, D4);; s1 := Image(Embedding(D4D4,1), s4);; s2 := Image(Embedding(D4D4,2), s4);;
H := Subgroup(D4D4, [s1, s2]);;
Pr("false-normal-subgroup-inside-any-subgroup D4xD4, H=<s>x<s>: [|H|, |H cap Z|, #normal subgroups of order 2 of G inside H]",
   [Size(H), Size(Intersection(H, Centre(D4D4))), Number(Filtered(AllSubgroups(H), K->Size(K)=2), K->IsNormal(D4D4,K))]);
CharSubs := G -> Filtered(AllSubgroups(G), H -> IsCharacteristicSubgroup(G,H));
Pr("false-characteristic-subgroup-of-every-order: orders of characteristic subgroups of V4, Q8", [List(CharSubs(V4),Size), List(CharSubs(Q8),Size)]);
Pr("x.subgroups-of-every-order.01 normal subgroups by order: C4xC2, D4, Q8", List([SmallGroup(8,2), D4, Q8], NSByOrder));
Pr("x.subgroups-of-every-order.02 H3: |Z|, #normal of order 3, B={(a,0,c)} normal?",
   [Size(Centre(H3)), Number(NormalSubgroups(H3),N->Size(N)=3),
    IsNormal(H3, Subgroup(H3, Filtered(Elements(H3), x->IsZero(x[2][3]))))]);
Pr("x.subgroups-of-every-order.04 (b) all groups of order 32 have normal subgroup of order 16?", ForAll(AllSmallGroups(32), G->ForAny(NormalSubgroups(G),N->Size(N)=16)));
Pr("x.subgroups-of-every-order.04 (c) groups of order 48 whose Sylow 2-subgroup (order 16) has no subgroup of order 8", Filtered([1..NrSmallGroups(48)], i -> not 8 in SubOrders(SylowSubgroup(SmallGroup(48,i), 2))));
Pr("x.subgroups-of-every-order.04 (e) C6: normal subgroup orders", List(NormalSubgroups(CyclicGroup(6)),Size));
Pr("x.subgroups-of-every-order.05 missing subgroup orders S3, A4, S4, D6, A5",
   List([SymmetricGroup(3), A4, S4, DihedralGroup(12), AlternatingGroup(5)], G -> Difference(DivisorsInt(Size(G)), SubOrders(G))));
Pr("x.subgroups-of-every-order.06 #normal subgroups of order 2 occurring among groups of order 16", Collected(List(AllSmallGroups(16), G->Number(NormalSubgroups(G),N->Size(N)=2))));
Pr("x.subgroups-of-every-order.06 #normal order 2: D8, C16, C4xC4, C2xD4", List([D8, CyclicGroup(16), SmallGroup(16,2), C2D4], G->Number(NormalSubgroups(G),N->Size(N)=2)));
Pr("x.subgroups-of-every-order.07 A4: #normal subgroups of order 2", Number(NormalSubgroups(A4),N->Size(N)=2));
# Ex 11: least order p-group with H of order p^k < |G| not in a normal subgroup of order p^{k+1}
Ex11Bad := G -> ForAny(List(ConjugacyClassesSubgroups(G), Representative), H -> Size(H) < Size(G) and
    not ForAny(NormalSubgroups(G), N -> Size(N) = Size(H)*PrimeOf(G) and IsSubgroup(N,H)));
Pr("x.subgroups-of-every-order.11 p-groups of order <=16 (and 27) that are witnesses",
   List(Filtered(Concatenation(List([2,3,4,5,7,8,9,11,13,16,27], AllSmallGroups)), Ex11Bad), IdGroup));
Pr("x.subgroups-of-every-order.11 D8 is a witness with <s>?", not ForAny(NormalSubgroups(D8), N->Size(N)=4 and s8 in N));
Pr("x.subgroups-of-every-order.16 C2xD4: |Z|, #normal order 8 containing Z, #normal order 8, (1xD4) normal & not containing Z, #order 8 not containing Z",
   [Size(Centre(C2D4)), Number(NormalSubgroups(C2D4), N->Size(N)=8 and IsSubgroup(N,Centre(C2D4))), Number(NormalSubgroups(C2D4), N->Size(N)=8),
    (function() local N; N := Image(Embedding(C2D4,2)); return IsNormal(C2D4,N) and not IsSubgroup(N,Centre(C2D4)); end)(),
    Number(NormalSubgroups(C2D4), N->Size(N)=8 and not IsSubgroup(N,Centre(C2D4)))]);
Pr("x.subgroups-of-every-order.13 (a) normal subgroups by order for groups of order 8 [id, counts]", List(AllSmallGroups(8), G->[IdGroup(G), NSByOrder(G)]));
Pr("x.subgroups-of-every-order.13 (b) groups of order 27 [id, structure, counts]", List(AllSmallGroups(27), G->[IdGroup(G), StructureDescription(G), NSByOrder(G)]));
Sweep("SWEEP x.subgroups-of-every-order.13 conjecture: #normal subgroups of order p^k = 1 mod p for each k",
  G -> ForAll(NSByOrder(G), c -> c[2] mod PrimeOf(G) = 1));
Sweep("SWEEP subgroups-of-every-order / x.14: a normal subgroup of each order p^k; exactly n+1 normal subgroups iff cyclic",
  G -> Set(List(NormalSubgroups(G),Size)) = List([0..Expo(G)], k->PrimeOf(G)^k) and ((Length(NormalSubgroups(G)) = Expo(G)+1) = IsCyclic(G)));
Sweep("SWEEP quotients-of-every-order (2) and x.15: d(G) <= n; d(G) <= n-1 unless elementary abelian",
  G -> Length(MinimalGeneratingSet(G)) <= Expo(G) and (IsElementaryAbelian(G) or Length(MinimalGeneratingSet(G)) <= Expo(G)-1));
Sweep("SWEEP x.subgroups-of-every-order.10: nonabelian p^3: 1 normal subgroup of order p, p+1 of order p^2, every subgroup of order p^2 normal",
  G -> Expo(G)<>3 or IsAbelian(G) or (Number(NormalSubgroups(G),N->Size(N)=PrimeOf(G))=1 and Number(NormalSubgroups(G),N->Size(N)=PrimeOf(G)^2)=PrimeOf(G)+1
        and ForAll(Filtered(AllSubgroups(G), H->Size(H)=PrimeOf(G)^2), H->IsNormal(G,H))));

# Added: sweeps for theorems of this lesson that had no check of their own
Sweep("SWEEP abelian-subgroups-of-every-order (abelian swept groups only; others pass trivially): subgroups of every order p^m",
  G -> not IsAbelian(G) or Set(List(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)))) = DivisorsInt(Size(G)));
Sweep("SWEEP central-chain: ChiefSeries has |G_i| = p^i and [G_{i+1}, G] <= G_i",
  function(G) local s, i, n; s := Reversed(ChiefSeries(G)); n := Length(s) - 1;
    return Size(G) = PrimeOf(G)^n and ForAll([0..n], i -> Size(s[i+1]) = PrimeOf(G)^i)
      and ForAll([1..n], i -> IsSubset(s[i], CommutatorSubgroup(s[i+1], G))); end);
Sweep("SWEEP normal-subgroups-around-a-normal-subgroup (3): for every normal N, a chain as in central-chain passing through N",
  function(G) local N, s, n, i;
    for N in NormalSubgroups(G) do
      s := Reversed(ChiefSeriesThrough(G, [N])); n := Length(s) - 1;
      if not (N in s and ForAll([0..n], i -> Size(s[i+1]) = PrimeOf(G)^i)
              and ForAll([1..n], i -> IsSubset(s[i], CommutatorSubgroup(s[i+1], G)))) then return false; fi;
    od; return true; end);
Print("#runtime (ms of CPU) after L04: ", Runtime(), "\n");
# ===================== 05-normalisers-grow.md =====================
Print("\n##### 05-normalisers-grow.md\n");
NChain := function(G, H) local ch; ch := [H];
  while Normalizer(G, ch[Length(ch)]) <> ch[Length(ch)] do Add(ch, Normalizer(G, ch[Length(ch)])); od;
  return List(ch, Size); end;
Pr("pair D4: normaliser chain of <s>", NChain(D4, Subgroup(D4,[s4])));
Pr("pair D8: normaliser chain of <s>; N(<s>) normal in D8?", [NChain(D8, Subgroup(D8,[s8])), IsNormal(D8, Normalizer(D8, Subgroup(D8,[s8])))]);
Pr("pair D8: N(<s>) = <s,r^4>, N(<s,r^4>) = <s,r^2>", [Normalizer(D8,Subgroup(D8,[s8]))=Subgroup(D8,[s8,r8^4]), Normalizer(D8,Subgroup(D8,[s8,r8^4]))=Subgroup(D8,[s8,r8^2])]);
S3 := SymmetricGroup(3);;
Pr("pair S3: |N(<(1,2)>)|", Size(Normalizer(S3, Group((1,2)))));
x100 := [[1,1,0],[0,1,0],[0,0,1]]*Z(3)^0;;
Pr("eg-normaliser-chain-in-heisenberg: chain of <(1,0,0)>; N = {(a,0,c)}?", [NChain(H3, Subgroup(H3,[x100])), Normalizer(H3, Subgroup(H3,[x100])) = Subgroup(H3, Filtered(Elements(H3), x->IsZero(x[2][3])))]);
Pr("eg-maximal-subgroups-of-small-groups: #maximal subgroups of groups of order 8 [id, #]", List(AllSmallGroups(8), G->[IdGroup(G), Length(MaximalSubgroups(G))]));
K := Stabilizer(S4, 4);;
Pr("eg-s3-in-s4: K=Stab(4): [maximal?, |N(K)|, index]", [ForAll(MaximalSubgroups(S4), M -> M <> K) = false, Size(Normalizer(S4,K)), Index(S4,K)]);
Pr("false-normalisers-grow-in-general / false-maximal-subgroups-normal-in-general: <(1,2)> maximal in S3, normal?", [Group((1,2)) in MaximalSubgroups(S3), IsNormal(S3, Group((1,2)))]);
Pr("false-maximal-subgroups-prime-index: <(1,2,3)> maximal in A4? index", [ForAny(MaximalSubgroups(A4), M -> M = Group((1,2,3))), Index(A4, Group((1,2,3)))]);
Pr("false-maximal-subgroups-prime-index: groups of order <12 with a maximal subgroup of non-prime index; number of such groups checked",
   [List(Filtered(Concatenation(List([1..11], AllSmallGroups)), G -> ForAny(MaximalSubgroups(G), M -> not IsPrimeInt(Index(G,M)))), IdGroup), Sum([1..11], NrSmallGroups)]);
Pr("false-index-p-squared-normal: <s> in D4 index, normal", [Index(D4, Subgroup(D4,[s4])), IsNormal(D4, Subgroup(D4,[s4]))]);
NonTransitive := G -> ForAny(NormalSubgroups(G), N -> ForAny(NormalSubgroups(N), K -> not IsNormal(G,K)));
Pr("false-normality-transitive: groups of order <8 with K<|N<|G, K not normal; #groups checked; D4 is witness?",
   [List(Filtered(Concatenation(List([1..7], AllSmallGroups)), NonTransitive), IdGroup), Sum([1..7], NrSmallGroups), NonTransitive(D4)]);
D4C2 := DirectProduct(D4, CyclicGroup(2));; sE := Image(Embedding(D4C2,1), s4);;
Pr("false-normaliser-grows-by-p D4xC2, H=<(s,e)>: [|N(H)|, [N(H):H], normal?]", [Size(Normalizer(D4C2, Subgroup(D4C2,[sE]))), Index(Normalizer(D4C2,Subgroup(D4C2,[sE])), Subgroup(D4C2,[sE])), IsNormal(D4C2, Subgroup(D4C2,[sE]))]);
Pr("x.normalisers-grow.01 D4: Collected [|H|, |N(H)|] over all subgroups; Q8: all normal",
   [Collected(List(AllSubgroups(D4), H->[Size(H), Size(Normalizer(D4,H))])), ForAll(AllSubgroups(Q8), H->IsNormal(Q8,H)), Length(AllSubgroups(D4))]);
Pr("x.normalisers-grow.02 (b) D4: N(<s>) = N(<r^2 s>)?", Normalizer(D4, Subgroup(D4,[s4])) = Normalizer(D4, Subgroup(D4,[s4*r4^2])));
Pr("x.normalisers-grow.02 (c) D8: N(<s>) normal?", IsNormal(D8, Normalizer(D8, Subgroup(D8,[s8]))));
Pr(Concatenation("x.normalisers-grow.02 (d) sweep groups of order <=", String(UpTo(100,60)), ": p-subgroup H with p | [G:H] and N(H)=H"),
   Filtered(Concatenation(List([2..UpTo(100,60)], n->List(AllSmallGroups(n),IdGroup))), id -> (function(G) return ForAny(List(ConjugacyClassesSubgroups(G),Representative),
      H -> Size(H)>1 and IsPrimePowerInt(Size(H)) and Index(G,H) mod SmallestRootInt(Size(H)) = 0 and Normalizer(G,H)=H); end)(SmallGroup(id))));
Pr("x.normalisers-grow.03 #maximal subgroups C4xC2, C2^3, H3; H3 maximal contain Z?", [Length(MaximalSubgroups(SmallGroup(8,2))), Length(MaximalSubgroups(SmallGroup(8,5))), Length(MaximalSubgroups(H3)), ForAll(MaximalSubgroups(H3), M->IsSubgroup(M,Centre(H3)))]);
D16 := DihedralGroup(32);; r16 := First(Elements(D16), x->Order(x)=16);; s16 := First(Elements(D16), x->Order(x)=2 and not x in Group(r16));;
Pr("x.normalisers-grow.06 (a) D16 (order 32): chain of <s>; (b) D4xC2: chain of <(s,e)>", [NChain(D16, Subgroup(D16,[s16])), NChain(D4C2, Subgroup(D4C2,[sE]))]);
Pr("x.normalisers-grow.07 (b) groups of order 8 with every subgroup of order 2 normal", List(Filtered(AllSmallGroups(8), G -> ForAll(Filtered(AllSubgroups(G), H->Size(H)=2), H->IsNormal(G,H))), G->StructureDescription(G)));
Pr("x.normalisers-grow.08 S4, K=Stab(4): orbit lengths of K on cosets of K", SortedList(List(Orbits(K, RightCosets(S4,K), function(c,g) return c*g; end), Length)));
SD16 := SmallGroup(16,8);;
Pr("x.normalisers-grow.10 SD16 check: StructureDescription(SmallGroup(16,8))", StructureDescription(SD16));
MaxSteps := G -> Maximum(List(List(ConjugacyClassesSubgroups(G), Representative), H -> Length(NChain(G,H))-1));
Pr("x.normalisers-grow.10 (a)(b) groups of order 16 with max normaliser-chain length [id, structure, steps]", List(Filtered(AllSmallGroups(16), G->MaxSteps(G)>=3), G->[IdGroup(G), StructureDescription(G), MaxSteps(G)]));
xs := First(Elements(SD16), x->Order(x)=8);; ys := First(Elements(SD16), y -> Order(y)=2 and y*xs*y^-1 = xs^3);;
Pr("x.normalisers-grow.10 (a) SD16 chain of <y> (y of order 2 with y x y^-1 = x^3)", NChain(SD16, Subgroup(SD16,[ys])));
Pr("x.normalisers-grow.14 (c) S4: subgroup generated by normal 2-subgroups (order)", Size(PCore(S4,2)));
Pr("x.normalisers-grow.15 (c) D4: #non-normal subgroups of order 2", Number(Filtered(AllSubgroups(D4), H->Size(H)=2), H->not IsNormal(D4,H)));
Pr("x.normalisers-grow.16 (a)(b) chain of <s> in D_n (order 2n), n=4,8,16,3,6,12,10: [n, orders]",
   List([4,8,16,3,6,12,10], n -> (function(G) local s; s := First(Elements(G), x -> Order(x)=2 and not x in DerivedSubgroup(G) and not x in Centre(G));
        return [n, NChain(G, Subgroup(G,[s]))]; end)(DihedralGroup(2*n))));
C6 := CyclicGroup(6);; Pr("x.normalisers-grow.17 (c) C6: every maximal subgroup normal", ForAll(MaximalSubgroups(C6), M->IsNormal(C6,M)));
Sweep("SWEEP normalisers-grow: H<G => H<N(H)",
  G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), H -> H=G or Size(Normalizer(G,H))>Size(H)));
Sweep("SWEEP maximal-subgroups / homomorphism-onto-c-p: maximal <=> index p, maximal subgroups normal",
  G -> ForAll(MaximalSubgroups(G), M -> Index(G,M)=PrimeOf(G) and IsNormal(G,M)));
Sweep("SWEEP x.normalisers-grow.12(b): union of conjugates of a proper subgroup has <= |G|/p elements",
  G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), H -> H=G or Size(Union(List(ConjugateSubgroups(G,H), AsSet))) <= Size(G)/PrimeOf(G)));
Sweep("SWEEP x.normalisers-grow.13: two distinct maximal subgroups meet in a normal subgroup with quotient CpxCp",
  G -> ForAll(Combinations(MaximalSubgroups(G),2), MM -> (function(I) return IsNormal(G,I) and Index(G,I)=PrimeOf(G)^2 and IsElementaryAbelian(G/I); end)(Intersection(MM[1],MM[2]))));
Sweep("SWEEP x.normalisers-grow.15(b): #non-normal subgroups of each order divisible by p",
  G -> ForAll(Collected(List(Filtered(List(ConjugacyClassesSubgroups(G), c->[Representative(c), Size(c)]), c->c[2]>1), c->[Size(c[1]), c[2]])), x->true)
       and ForAll(Set(List(ConjugacyClassesSubgroups(G), c->Size(Representative(c)))), k -> Sum(Filtered(ConjugacyClassesSubgroups(G), c->Size(Representative(c))=k and Size(c)>1), Size) mod PrimeOf(G) = 0));

# Added: sweeps for theorems of this lesson that had no check of their own
Sweep("SWEEP subgroups-subnormal: every subgroup (class representatives) is subnormal",
  G -> ForAll(ConjugacyClassesSubgroups(G), c -> IsSubnormal(G, Representative(c))));
Print("#runtime (ms of CPU) after L05: ", Runtime(), "\n");
# ===================== 06-elementary-abelian.md =====================
Print("\n##### 06-elementary-abelian.md\n");
EA := function(p,n) return ElementaryAbelianGroup(p^n); end;
SubCountByOrder := G -> Collected(List(AllSubgroups(G), Size));
GaussB := function(n,k,p) return Product([0..k-1], i -> (p^(n-i)-1)/(p^(k-i)-1)); end;
Pr("pair V4: |Aut|, #subgroups of order 2, Aut acts on the 3 lines as S3?", [Size(AutomorphismGroup(V4)), NrSubOfOrder(V4,2),
   Size(Image(ActionHomomorphism(AutomorphismGroup(V4), Filtered(AllSubgroups(V4), H->Size(H)=2), function(H,a) return Image(a,H); end)))]);
Pr("pair C3^2: |Aut|, #lines, image of Aut on lines (order), kernel order", (function() local A, hom; A := AutomorphismGroup(E9);
   hom := ActionHomomorphism(A, Filtered(AllSubgroups(E9), H->Size(H)=3), function(H,a) return Image(a,H); end);
   return [Size(A), NrSubOfOrder(E9,3), Size(Image(hom)), Size(Kernel(hom))]; end)());
Pr("elementary-abelian-automorphisms: |GL(n,p)| = prod(p^n-p^i) for n<=4,p<=5 (and |Aut(C_p^n)| for p^n<=81)",
   [ForAll([1..4], n -> ForAll([2,3,5], p -> Size(GL(n,p)) = Product([0..n-1], i->p^n-p^i))),
    List([[2,2],[2,3],[2,4],[3,2],[3,3],[3,4],[5,2]], pn -> [pn, Size(AutomorphismGroup(EA(pn[1],pn[2]))) = Size(GL(pn[2],pn[1]))])]);
Pr("elementary-abelian-subgroup-count: subgroup counts of C_p^n match Gaussian binomials, and =1 mod p (p^n<=3^4, 2^5, 5^3, 7^2)",
   List([[2,2],[2,3],[2,4],[2,5],[3,2],[3,3],[3,4],[5,2],[5,3],[7,2]], pn -> [pn, List([0..pn[2]], k -> Number(AllSubgroups(EA(pn[1],pn[2])), H->Size(H)=pn[1]^k)) = List([0..pn[2]], k->GaussB(pn[2],k,pn[1])),
     ForAll([0..pn[2]], k -> GaussB(pn[2],k,pn[1]) mod pn[1] = 1)]));
Pr("elementary-abelian-complements (2): characteristic subgroups of C_p^n are trivial and whole (orders), for C2^3, C3^2, C2^4",
   List([EA(2,3), EA(3,2), EA(2,4)], G -> List(CharSubs(G), Size)));
Sweep("SWEEP omega-and-p-th-powers on abelian swept groups: |Omega1|*|A^p| = |A|, Omega1 = p^d, Omega1 elementary abelian",
  G -> not IsAbelian(G) or (function() local p, O, P; p := PrimeOf(G); O := Subgroup(G, Filtered(Elements(G), x->x^p=One(G)));
     P := Subgroup(G, List(Elements(G), x->x^p)); return Size(O)*Size(P)=Size(G) and Size(O)=p^Length(AbelianInvariants(G)) and IsElementaryAbelian(O); end)());
Pr("eg-small-elementary-abelian-counts V4, C3^2, C2^3", List([V4, E9, EA(2,3)], SubCountByOrder));
Pr("eg-gl-over-f2: Aut(V4) id (S3=[6,1]); |Aut(C2^3)|", [IdGroup(AutomorphismGroup(V4)), Size(AutomorphismGroup(EA(2,3)))]);
C4C2 := SmallGroup(8,2);;
Pr("eg-c4-times-c2-not-elementary: |Aut|, #characteristic subgroups and orders; #subgroups of order 4",
   [Size(AutomorphismGroup(C4C2)), List(CharSubs(C4C2), Size), NrSubOfOrder(C4C2,4)]);
Compls := function(G,W) return Filtered(AllSubgroups(G), U -> Size(Intersection(U,W))=1 and Size(U)*Size(W)=Size(G)); end;
Pr("eg-c4-times-c2-not-elementary: #complements of each subgroup of order 2 [in 2A?, #complements]",
   List(Filtered(AllSubgroups(C4C2), H->Size(H)=2), W -> [IsSubgroup(Subgroup(C4C2, List(Elements(C4C2), x->x^2)), W), Length(Compls(C4C2,W))]));
OmP := function(G,p) local O, P; O := Subgroup(G, Filtered(Elements(G), x->x^p=One(G))); P := Subgroup(G, List(Elements(G), x->x^p)); return [Size(O), Size(P), Size(G)/Size(P)]; end;
Pr("eg-omega-and-p-th-powers [|Omega1|, |A^p|, |A/A^p|]: C4xC2, C9xC3, C8", [OmP(C4C2,2), OmP(AbelianGroup([9,3]),3), OmP(CyclicGroup(8),2)]);
# Hamming codes
Bin := function(k, r) return List([1..r], i -> (QuoInt(k, 2^(r-i)) mod 2) * Z(2)); end;
CheckM := r -> TransposedMat(List([1..2^r-1], k -> Bin(k,r)));
Syn := function(v, r) return CheckM(r) * v; end;
Hcode := r -> Filtered(Elements(GF(2)^(2^r-1)), v -> IsZero(Syn(v,r)));
W := v -> Number(v, x -> not IsZero(x));
Word := s -> List(s, c -> Z(2)^0 * (Int([c]) ));
Str := v -> Concatenation(List(v, x -> String(IntFFE(x))));
for r in [2,3,4] do
  Pr(Concatenation("hamming-code r=",String(r)," [n, #codewords, 2^(n-r), min nonzero weight]"), (function() local C; C := Hcode(r); return [2^r-1, Length(C), 2^(2^r-1-r), Minimum(List(Filtered(C, c->not IsZero(c)), W))]; end)());
od;
Pr("hamming-code r=5: #codewords by rank of check matrix = 2^(31-rank), rank", [2^(31-RankMat(CheckM(5))), 2^26, RankMat(CheckM(5))]);
Pr("hamming-code (3) single errors in H3 all decoded: syndrome of e_i is i in binary", ForAll([1..7], i -> Syn(IdentityMat(7, GF(2))[i], 3) = Bin(i,3)));
Pr("eg-hamming-code-h3: encode 1011 -> c, c in code?, syndrome of 0110111", [Str(First(Hcode(3), c -> Str(c){[3,5,6,7]} = "1011")), IsZero(Syn(Word("0110011"),3)), Syn(Word("0110111"),3)]);
Pr("false-exponent-p-abelian: H3 exponent, abelian; smallest order of a nonabelian group of exponent p (p=2,3)",
   [Exponent(H3), IsAbelian(H3), First([1..64], n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G) and Exponent(G)=2)), First([1..81], n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G) and Exponent(G)=3))]);
Pr("false-automorphisms-preserve-factors: #diagonal (factor-preserving) automorphisms of C_p^2 vs |Aut|, p=2,3",
   List([2,3], p -> [Number(GL(2,p), m -> IsDiagonalMat(m)), Size(GL(2,p))]));
Pr("false-subgroups-of-product-are-products: #subgroups of C_p^2 that are products, total, p=2,3,5",
   List([2,3,5], p -> (function() local G, f1, f2; G := DirectProduct(CyclicGroup(p),CyclicGroup(p)); f1 := Image(Embedding(G,1)); f2 := Image(Embedding(G,2));
        return [Number(AllSubgroups(G), H -> Size(H) = Size(Intersection(H,f1))*Size(Intersection(H,f2))), Length(AllSubgroups(G))]; end)()));
Pr("false-hamming-corrects-two-errors: 1100000 syndrome, decoded word; all 2-error patterns decode wrongly?",
   [Syn(Word("1100000"),3), Str(Word("1110000")), IsZero(Syn(Word("1110000"),3)),
    ForAll(Combinations([1..7],2), ij -> (function() local v, s, k; v := Sum(ij, j -> IdentityMat(7, GF(2))[j]); s := Syn(v,3);
        k := Sum(List([1..3], i -> IntFFE(s[i])*2^(3-i))); return not IsZero(s) and not k in ij; end)())]);
Pr("x.elementary-abelian.01 subgroup counts C2^3, C2^4, C3^2, C3^3; totals C2^4, C3^3",
   [List([EA(2,3), EA(2,4), E9, EA(3,3)], SubCountByOrder), Length(AllSubgroups(EA(2,4))), Length(AllSubgroups(EA(3,3)))]);
Pr("x.elementary-abelian.02 |GL2(p)| p=2,3,5; |GL3(2)|; GL2(2) id; |Z(GL(n,p))| for (2,2),(3,2),(3,3),(5,2); GL(2,p) abelian?",
   [List([2,3,5], p->Size(GL(2,p))), Size(GL(3,2)), IdGroup(GL(2,2)), List([[2,2],[2,3],[3,3],[2,5]], np->Size(Centre(GL(np[1],np[2])))), List([2,3], p->IsAbelian(GL(2,p)))]);
Pr("x.elementary-abelian.03 [|Omega1|, |pA|, |A/pA|]: C8xC2xC2, C4xC4, C9xC9xC3; C4xC4 Omega1 = 2A?",
   [OmP(AbelianGroup([8,2,2]),2), OmP(AbelianGroup([4,4]),2), OmP(AbelianGroup([9,9,3]),3),
    (function() local G; G := AbelianGroup([4,4]); return Subgroup(G, Filtered(Elements(G), x->x^2=One(G))) = Subgroup(G, List(Elements(G), x->x^2)); end)()]);
Pr("x.elementary-abelian.06 (b) C4xC2 has a subgroup without complement?; (d) C4: N=<2>, N, G/N elementary, G not", [ForAny(AllSubgroups(C4C2), W -> Compls(C4C2,W)=[]), IsElementaryAbelian(C4)]);
Pr("x.elementary-abelian.08 #complements: line in C_p^2, line in C_p^3, plane in C_p^3 for p=2,3 (formula p^(k(n-k)))",
   List([2,3], p -> List([[1,2],[1,3],[2,3]], kn -> (function() local A; A := EA(p,kn[2]);
     return [Length(Compls(A, First(AllSubgroups(A), H->Size(H)=p^kn[1]))), p^(kn[1]*(kn[2]-kn[1]))]; end)())));
E24 := EA(2,4);; Pr("x.elementary-abelian.08 C2^4, plane: #complements vs 2^4", [Length(Compls(E24, First(AllSubgroups(E24), H->Size(H)=4))), 2^4]);
C9C3 := AbelianGroup([9,3]);;
Pr("x.elementary-abelian.09 (a) C4xC2, C9xC3: characteristic subgroups of order p; |Aut(C9xC3)|", [Number(CharSubs(C4C2), H->Size(H)=2), Number(CharSubs(C9C3), H->Size(H)=3), Size(AutomorphismGroup(C9C3))]);
Pr("x.elementary-abelian.09 (b) characteristic subgroups of order p in C4xC4, C9xC9, C8xC8", List([[AbelianGroup([4,4]),2],[AbelianGroup([9,9]),3],[AbelianGroup([8,8]),2]], gp -> Number(CharSubs(gp[1]), H->Size(H)=gp[2])));
Pr("x.elementary-abelian.10 p=2 (m,n)=(3,2),(2,3): [#hom, #onto, #1-1]", List([[3,2],[2,3]], mn -> (function() local hs; hs := AllHomomorphisms(EA(2,mn[1]), EA(2,mn[2]));
     return [Length(hs), Number(hs, IsSurjective), Number(hs, IsInjective)]; end)()));
Pr("x.elementary-abelian.11 flawed count for p=2,3, true count p=2,3", [List([2,3], p->(p^3-1)*(p^3-p)/2), List([2,3], p->NrSubOfOrder(EA(p,3),p^2)), (3^3-1)*(3^3-3)/2 mod 3]);
Pr(Concatenation("x.elementary-abelian.12 sweep abelian groups of order <=", String(UpTo(100,60)), " except 64: every subgroup a direct factor <=> product of elementary abelian (squarefree exponent)"),
   Filtered(Concatenation(List(Difference([1..UpTo(100,60)],[64]), n->Filtered(AllSmallGroups(n), IsAbelian))), A ->
     ForAll(AllSubgroups(A), W -> ForAny(AllSubgroups(A), U -> Size(Intersection(U,W))=1 and Size(U)*Size(W)=Size(A))) <> (Exponent(A) = Product(Set(Factors(Exponent(A)))) )));
Pr(Concatenation("x.elementary-abelian.13 sweep groups of order <=", String(UpTo(63,40)), ": Aut transitive on nonidentity <=> elementary abelian"),
   Filtered(Concatenation(List([2..UpTo(63,40)], AllSmallGroups)), G -> (Length(Orbits(AutomorphismGroup(G), Difference(Elements(G),[One(G)]))) = 1) <> IsElementaryAbelian(G)));
Pr("x.elementary-abelian.14 (b) V in A4 minimal normal?", V4p in MinimalNormalSubgroups(A4));
for s in ["1011011","0101100","1101001"] do
  Pr(Concatenation("x.elementary-abelian.15 ", s, " [syndrome, corrected, message]"), (function() local v, sy, k, c; v := Word(s); sy := Syn(v,3);
     k := Sum(List([1..3], i -> IntFFE(sy[i])*2^(3-i))); c := ShallowCopy(v); if k>0 then c[k] := c[k]+Z(2); fi; return [Str(sy), Str(c), Str(c){[3,5,6,7]}]; end)());
od;
Pr("x.elementary-abelian.16 H3 weight distribution; weight-3 supports", [Collected(List(Hcode(3), W)), SortedList(List(Filtered(Hcode(3), c->W(c)=3), c->Filtered([1..7], i->not IsZero(c[i]))))]);
Pr("x.elementary-abelian.16 H3 codewords of weight 3 and 4 as strings", [SortedList(List(Filtered(Hcode(3), c->W(c)=3), Str)), SortedList(List(Filtered(Hcode(3), c->W(c)=4), Str))]);
Pr("x.elementary-abelian.17 perfect: |H_r| * (n+1) = 2^n for r=2,3,4", List([2,3,4], r -> Length(Hcode(r))*2^r = 2^(2^r-1)));
Pr("x.elementary-abelian.18 (d) 1110000 in H3?; (e) extended H3 min distance", [IsZero(Syn(Word("1110000"),3)),
   Minimum(List(Filtered(Hcode(3), c->not IsZero(c)), c -> W(c) + (W(c) mod 2)))]);
Spn := function(p,n) return Sum([0..n], k -> GaussB(n,k,p)); end;
Pr("x.elementary-abelian.19 S(2,0..6), S(3,0..4), S(5,0..3)", [List([0..6], n->Spn(2,n)), List([0..4], n->Spn(3,n)), List([0..3], n->Spn(5,n))]);
Pr("x.elementary-abelian.19 S(p,n) from AllSubgroups for C2^4, C3^3", [Length(AllSubgroups(EA(2,4))), Length(AllSubgroups(EA(3,3)))]);
Pr("x.elementary-abelian.19 conjecture 'odd iff n=0 or (p=2, n even)' counterexamples p<=13, n<=12",
   Filtered(Cartesian([2,3,5,7,11,13],[0..12]), pn -> IsOddInt(Spn(pn[1],pn[2])) <> (pn[2]=0 or (pn[1]=2 and IsEvenInt(pn[2])))));
Pr("x.elementary-abelian.19 recursion S(p,n+1)=2S(p,n)+(p^n-1)S(p,n-1) failures p<=7, n<=8",
   Filtered(Cartesian([2,3,5,7],[1..8]), pn -> Spn(pn[1],pn[2]+1) <> 2*Spn(pn[1],pn[2]) + (pn[1]^pn[2]-1)*Spn(pn[1],pn[2]-1)));

# Added: sweeps for theorems of this lesson that had no check of their own
Sweep("SWEEP elementary-abelian-classification: elementary abelian swept groups are C_p^n (IdGroup) with n = log_p |E|",
  G -> not (IsElementaryAbelian(G)) or IdGroup(G) = IdGroup(ElementaryAbelianGroup(Size(G))));
LCMinDist := function(C) local w, d, a, b;
  w := Minimum(List(Filtered(AsList(C), c -> not IsZero(c)), c -> Number(c, x -> not IsZero(x))));
  d := Minimum(Concatenation(List(AsList(C), a -> List(Filtered(AsList(C), b -> b <> a), b -> Number(a - b, x -> not IsZero(x))))));
  return [w, d]; end;
Pr("linear-code-distance-is-weight: subspaces C of GF(2)^5 and GF(3)^3 of dim >= 1 with min weight <> min distance",
  [Number(Filtered(Subspaces(GF(2)^5), C -> Dimension(C) >= 1), C -> LCMinDist(C)[1] <> LCMinDist(C)[2]),
   Number(Filtered(Subspaces(GF(3)^3), C -> Dimension(C) >= 1), C -> LCMinDist(C)[1] <> LCMinDist(C)[2])]);
Print("#runtime (ms of CPU) after L06: ", Runtime(), "\n");
# ===================== 07-frattini-and-burnside-basis.md =====================
Print("\n##### 07-frattini-and-burnside-basis.md\n");
dG := G -> LogInt(Index(G, FrattiniSubgroup(G)), PrimeOf(G));
NrGenTuples := function(G, k) return Number(Tuples(Elements(G), k), t -> Size(Subgroup(G, t)) = Size(G)); end;
Pr("pair D4, C4xC2: [|Phi|, Phi = <r^2>, G/Phi id, #maximal, #ordered generating pairs]",
   List([D4, C4C2], G -> [Size(FrattiniSubgroup(G)), FrattiniSubgroup(G) = Subgroup(G, List(Elements(G), x->x^2)), IdGroup(G/FrattiniSubgroup(G)), Length(MaximalSubgroups(G)), NrGenTuples(G,2)]));
Pr("pair D4: set of commutators", Set(List(Cartesian(Elements(D4),Elements(D4)), xy -> Comm(xy[1],xy[2]))) = AsSet(Centre(D4)));
Sweep("SWEEP frattini-of-p-group (1)-(3): Phi = G^p G', G/Phi elementary abelian, and N normal: G/N elem. ab. <=> Phi<=N",
  G -> FrattiniSubgroup(G) = ClosureGroup(DerivedSubgroup(G), List(Elements(G), x->x^PrimeOf(G))) and IsElementaryAbelian(G/FrattiniSubgroup(G))
       and ForAll(NormalSubgroups(G), N -> IsElementaryAbelian(G/N) = IsSubgroup(N, FrattiniSubgroup(G))));
Sweep("SWEEP maximal-subgroup-count: #maximal = (p^d-1)/(p-1); cyclic-iff-one-maximal: cyclic <=> <=1 maximal <=> G/G' cyclic <=> d<=1",
  G -> Length(MaximalSubgroups(G)) = (PrimeOf(G)^dG(G)-1)/(PrimeOf(G)-1) and
       Length(Set([IsCyclic(G), Length(MaximalSubgroups(G))<=1, IsCyclic(G/DerivedSubgroup(G)), dG(G)<=1, IsCyclic(G/FrattiniSubgroup(G))]))=1);
Sweep("SWEEP burnside-basis (2): minimal generating set size (MinimalGeneratingSet) = d",
  G -> Length(MinimalGeneratingSet(G)) = dG(G));
Sweep("SWEEP frattini-of-subgroups-and-quotients (2): Phi(H) <= Phi(G) for all subgroups H (class reps)",
  G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), H -> IsSubgroup(FrattiniSubgroup(G), FrattiniSubgroup(H))));
Sweep("SWEEP frattini-of-subgroups-and-quotients (1): Phi(G/N) = Phi(G)N/N for normal N",
  G -> ForAll(NormalSubgroups(G), N -> (function() local hom; hom := NaturalHomomorphismByNormalSubgroup(G,N);
        return FrattiniSubgroup(Image(hom)) = Image(hom, FrattiniSubgroup(G)); end)()));
Sweep("SWEEP frattini-of-subgroups-and-quotients (3): p=2 => Phi = <squares>",
  G -> PrimeOf(G)<>2 or FrattiniSubgroup(G) = Subgroup(G, List(Elements(G), x->x^2)));
Q16 := QuaternionGroup(16);;
Pr("eg-frattini-of-small-p-groups [name, |Phi|, d, #maximal]: C8, C4xC2, C2^3, D4, Q8, D8, Q16, H3",
   List([["C8",CyclicGroup(8)],["C4xC2",C4C2],["C2^3",EA(2,3)],["D4",D4],["Q8",Q8],["D8",D8],["Q16",Q16],["H3",H3]], ng ->
     [ng[1], Size(FrattiniSubgroup(ng[2])), dG(ng[2]), Length(MaximalSubgroups(ng[2]))]));
Pr("eg-frattini-of-small-p-groups: H3 Phi = Z = G'; Q16: two maximal subgroups are Q8", [FrattiniSubgroup(H3)=Centre(H3) and Centre(H3)=DerivedSubgroup(H3), Collected(List(MaximalSubgroups(Q16), IdGroup))]);
Pr("eg-generating-pairs-of-d4: #ordered generating pairs, #elements in some minimal generating set",
   [NrGenTuples(D4,2), Number(Elements(D4), x -> ForAny(Elements(D4), y -> Size(Subgroup(D4,[x,y]))=8 and Size(Subgroup(D4,[y]))<8 and Size(Subgroup(D4,[x]))<8))]);
MinGenSets := function(G) local all, gens; gens := Filtered(Combinations(Elements(G)), S -> Length(S) <= 3 and Length(S) >= 1 and Size(Subgroup(G, Concatenation(S,[One(G)]))) = Size(G));
  return Filtered(gens, S -> ForAll(S, x -> Size(Subgroup(G, Concatenation(Difference(S,[x]),[One(G)]))) < Size(G))); end;
Pr("eg-minimal-generating-sets-of-s3: [|Phi(S3)|, sizes of minimal generating sets with <=3 elements, count]", [Size(FrattiniSubgroup(S3)), Collected(List(MinGenSets(S3), Length))]);
Pr("false-minimal-generating-sets-same-size: C6 minimal generating sets (as residues), Phi(C6)",
   (function() local G, g; G := CyclicGroup(6); g := MinimalGeneratingSet(G)[1];
      return [List(MinGenSets(G), S -> SortedList(List(S, x -> First([0..5], i -> g^i = x)))), Size(FrattiniSubgroup(G))]; end)());
Pr("false-frattini-of-subgroup-in-general: |Phi(S4)|, |Phi(D)| for D=<(1,2,3,4),(1,3)>, Phi(D) = <(1,3)(2,4)>?; F20: |Phi(F20)|, |Phi(C4)|",
   [Size(FrattiniSubgroup(S4)), Size(FrattiniSubgroup(Group((1,2,3,4),(1,3)))), FrattiniSubgroup(Group((1,2,3,4),(1,3))) = Group((1,3)(2,4)),
    Size(FrattiniSubgroup(SmallGroup(20,3))), StructureDescription(SmallGroup(20,3)), Size(FrattiniSubgroup(CyclicGroup(4)))]);
Fr := FreeGroup("a","b","c");; aa := Fr.1;; bb := Fr.2;; cc := Fr.3;;
GR := Fr / [aa^4, bb^2, cc^2, Comm(aa,bb), Comm(bb,cc), cc*aa*cc^-1*(aa*bb)^-1];;
GRp := Image(IsomorphismPcGroup(GR));;
Pr("false-rank-monotone: witness G [order, IdGroup, d(G), |Phi|]", [Size(GR), IdGroup(GRp), dG(GRp), Size(FrattiniSubgroup(GRp))]);
Hw := Subgroup(GR, [GR.1^2, GR.2, GR.3]);;
Pr("false-rank-monotone: H=<a^2,b,c> [order, elementary abelian, d(H)]", [Size(Hw), IsElementaryAbelian(Image(IsomorphismPcGroup(Hw))), Length(MinimalGeneratingSet(Image(IsomorphismPcGroup(Hw))))]);
RankViol := G -> ForAny(List(ConjugacyClassesSubgroups(G), Representative), H -> Size(H)>1 and dG(H) > dG(G));
Pr("false-rank-monotone: groups of order 8 with d(H)>d(G); groups of order 16 that are witnesses",
   [List(Filtered(AllSmallGroups(8), RankViol), IdGroup), List(Filtered(AllSmallGroups(16), RankViol), IdGroup)]);
Pr("false-frattini-is-p-th-powers H3: [exponent, |Phi|]", [Exponent(H3), Size(FrattiniSubgroup(H3))]);
Pr("false-frattini-inside-centre: D8 [|Phi|, |Z|, Phi<=Z]; groups of order p^3 or less (p<=5) with Phi not in Z",
   [[Size(FrattiniSubgroup(D8)), Size(Centre(D8)), IsSubgroup(Centre(D8), FrattiniSubgroup(D8))],
    List(Filtered(Concatenation(List([2,4,8,3,9,27,5,25,125], AllSmallGroups)), G -> not IsSubgroup(Centre(G), FrattiniSubgroup(G))), IdGroup)]);
Pr("false-cyclic-iff-one-maximal-in-general: #maximal subgroups of C6; S3/S3' cyclic?", [Length(MaximalSubgroups(CyclicGroup(6))), IsCyclic(S3/DerivedSubgroup(S3))]);
Pr("x.frattini-and-burnside-basis.01 [|Phi|, d, #maximal]: C4xC4, C8xC2, C9xC3, C2xD4",
   List([AbelianGroup([4,4]), AbelianGroup([8,2]), AbelianGroup([9,3]), C2D4], G -> [Size(FrattiniSubgroup(G)), dG(G), Length(MaximalSubgroups(G))]));
GenTupleFormula := G -> Size(FrattiniSubgroup(G))^dG(G) * Size(GL(dG(G), PrimeOf(G)));
Pr("x.frattini-and-burnside-basis.02 generating pairs Q8, C3^2, H3 (brute force) and triples C2xD4 (formula and brute force)",
   [NrGenTuples(Q8,2), NrGenTuples(E9,2), NrGenTuples(H3,2), GenTupleFormula(C2D4), NrGenTuples(C2D4,3)]);
Pr("x.frattini-and-burnside-basis.03 proportions of generating pairs: V4, C4xC2, D4, Q8; C3^2, C9xC3, H3",
   List([V4, C4C2, D4, Q8, E9, C9C3, H3], G -> NrGenTuples(G,2)/Size(G)^2));
Sweep("SWEEP x.frattini-and-burnside-basis.04 (a),(c): d(G/N) <= d(G); d(G/G') = d(G)",
  G -> ForAll(NormalSubgroups(G), N -> Size(N)=Size(G) or dG(G/N) <= dG(G)) and (IsAbelian(G) or dG(G/DerivedSubgroup(G)) = dG(G)) );
Pr("x.frattini-and-burnside-basis.04 (b) C2xD4: Z<=Phi?; (d) C4: trivial subgroup contains Phi?", [IsSubgroup(FrattiniSubgroup(C2D4), Centre(C2D4)), Size(FrattiniSubgroup(C4))=1]);
Sweep("SWEEP x.frattini-and-burnside-basis.06: nonabelian order p^3 => Phi = Z = G' of order p, d = 2",
  G -> Expo(G)<>3 or IsAbelian(G) or (FrattiniSubgroup(G)=Centre(G) and Centre(G)=DerivedSubgroup(G) and Size(Centre(G))=PrimeOf(G) and dG(G)=2));
Pr("x.frattini-and-burnside-basis.07 (a) Q16: Phi<=Z?, |Phi|, |Z|; (b) C2xD4 Z<=Phi?; least orders of p-groups (p=2) with Phi not<=Z and nonabelian with Z not<=Phi",
   [IsSubgroup(Centre(Q16), FrattiniSubgroup(Q16)), Size(FrattiniSubgroup(Q16)), Size(Centre(Q16)), IsSubgroup(FrattiniSubgroup(C2D4), Centre(C2D4)),
    First([2,4,8,16,32], n -> ForAny(AllSmallGroups(n), G -> not IsSubgroup(Centre(G), FrattiniSubgroup(G)))),
    First([2,4,8,16,32], n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G) and not IsSubgroup(FrattiniSubgroup(G), Centre(G))))]);
C6b := CyclicGroup(6);; Pr("x.frattini-and-burnside-basis.10 C6, p=2: |2A|, |<3>|", [Size(Subgroup(C6b, List(Elements(C6b), x->x^2))), Size(Subgroup(C6b, [MinimalGeneratingSet(C6b)[1]^3]))]);
Sweep("SWEEP x.frattini-and-burnside-basis.11: d=2 => p+1 maximal, pairwise meeting in Phi, union = G",
  G -> dG(G)<>2 or (Length(MaximalSubgroups(G))=PrimeOf(G)+1 and ForAll(Combinations(MaximalSubgroups(G),2), MM -> Intersection(MM[1],MM[2]) = FrattiniSubgroup(G))
        and Size(Union(List(MaximalSubgroups(G), AsSet))) = Size(G)));
Ex14Res := List(Filtered(Concatenation(List([4,8,16,32,9,27,81], AllSmallGroups)), G -> Size(FrattiniSubgroup(G))>1), G -> (function() local Au, F, A;
      F := FrattiniSubgroup(G); Au := AutomorphismGroup(G);
      if Size(Au) > 50000 then return "skipped"; fi;
      A := Filtered(Elements(Au), a -> ForAll(GeneratorsOfGroup(G), x -> x^-1*Image(a,x) in F));
      return [IdGroup(G), (Size(F)^dG(G)) mod Length(A) = 0]; end)());;
Pr("x.frattini-and-burnside-basis.14 groups of order 4..32, 9..81 with Phi<>1 and |Aut|<=50000: [#checked, #skipped (|Aut| too big), failures of |A| divides |Phi|^d]",
   [Number(Ex14Res, x -> not IsString(x)), Number(Ex14Res, IsString), Filtered(Ex14Res, x -> not IsString(x) and not x[2])]);
Sweep("SWEEP x.frattini-and-burnside-basis.15: all maximal subgroups cyclic <=> cyclic, CpxCp or Q8",
  G -> ForAll(MaximalSubgroups(G), IsCyclic) = (IsCyclic(G) or (IsElementaryAbelian(G) and Size(G)=PrimeOf(G)^2) or IdGroup(G)=[8,4]));
Pr("x.frattini-and-burnside-basis.16 (b) C2xD4: <(0,r),(0,s)> order; (c) S3: <(1,2)> order", [Size(Image(Embedding(C2D4,2))), Size(Group((1,2)))]);
Sweep("SWEEP x.frattini-and-burnside-basis.16 (a): elements generating G/G' generate G (checked via G' <= Phi)",
  G -> IsSubgroup(FrattiniSubgroup(G), DerivedSubgroup(G)));

Print("#runtime (ms of CPU) after L07: ", Runtime(), "\n");
# ===================== 08-counting-subgroups.md =====================
Print("\n##### 08-counting-subgroups.md\n");
SK := function(G) local cc, p, n; cc := ConjugacyClassesSubgroups(G); p := PrimeOf(G); n := Expo(G);
  return List([0..n], k -> Sum(Filtered(cc, c -> Size(Representative(c)) = p^k), Size)); end;
NuK := function(G) local p, n; p := PrimeOf(G); n := Expo(G); return List([0..n], k -> Number(NormalSubgroups(G), N -> Size(N) = p^k)); end;
Pr("pair D4, Q8: s_k and nu_k", [SK(D4), NuK(D4), SK(Q8), NuK(Q8)]);
Sweep("SWEEP counting-subgroups and counting-normal-subgroups: s_k = nu_k = 1 mod p for all k",
  G -> ForAll(SK(G), x -> x mod PrimeOf(G) = 1) and ForAll(NuK(G), x -> x mod PrimeOf(G) = 1));
Sweep("SWEEP counting-subgroups-containing: for each subgroup H (class reps) and k, #subgroups of order p^k containing H = 1 mod p",
  G -> (function() local subs, p; subs := AllSubgroups(G); p := PrimeOf(G);
     return ForAll(List(ConjugacyClassesSubgroups(G), Representative), H -> ForAll(Set(List(Filtered(subs, K->IsSubgroup(K,H)), Size)), k ->
        Number(subs, K -> Size(K)=k and IsSubgroup(K,H)) mod p = 1)); end)());
Sweep("SWEEP maximal-subgroups-containing-a-subgroup: H<G lies in (p^(d-w)-1)/(p-1) maximal subgroups, w = log|HPhi/Phi|",
  G -> (function() local p, F, d; p := PrimeOf(G); F := FrattiniSubgroup(G); d := dG(G);
     return ForAll(List(ConjugacyClassesSubgroups(G), Representative), H -> H = G or
       Number(MaximalSubgroups(G), M -> IsSubgroup(M,H)) = (p^(d - LogInt(Size(ClosureGroup(H,F))/Size(F), p)) - 1)/(p-1)); end)());
Pr("eg-subgroup-counts-of-order-8 [structure, s_k, nu_k]", List(AllSmallGroups(8), G -> [StructureDescription(G), SK(G), NuK(G)]));
Pr("eg-double-count-in-d4: sum over maximal M of s_1(M); sum over H of #maximal containing H",
   [Sum(MaximalSubgroups(D4), M -> NrSubOfOrder(M,2)), Sum(Filtered(AllSubgroups(D4), H->Size(H)=2), H -> Number(MaximalSubgroups(D4), M->IsSubgroup(M,H)))]);
Pr("eg-gaussian-binomial-congruence: s_k of C2^4, C3^4, C5^3 (Gaussian binomials)", [List([0..4], k->GaussB(4,k,2)), List([0..4], k->GaussB(4,k,3)), List([0..3], k->GaussB(3,k,5)), SK(EA(2,4))]);
SubCount := function(G, k) return Sum(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c))=k), Size); end;
Pr("eg-orders-that-are-not-prime-powers: S4 subgroups of orders 6,2,4,8,3; A4 of orders 6,2,4,3", [List([6,2,4,8,3], k->SubCount(S4,k)), List([6,2,4,3], k->SubCount(A4,k))]);
Pr("eg-orders-that-are-not-prime-powers: S3 s_1 (p=2), nu_1", [SubCount(S3,2), Number(NormalSubgroups(S3), N->Size(N)=2)]);
Pr("false-count-mod-p-squared: s_1(V4) mod 4; s_1(C_p^2) mod p^2 for p=3,5", [SubCount(V4,2) mod 4, SubCount(E9,3) mod 9, SubCount(ElementaryAbelianGroup(25),5) mod 25]);
CycSub := function(G,k) return Sum(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c))=k and IsCyclic(Representative(c))), Size); end;
Pr("false-cyclic-subgroup-count: C4xC2 #cyclic subgroups of order 4; counts over its 3 maximal subgroups", [CycSub(C4C2,4), List(MaximalSubgroups(C4C2), M->CycSub(M,4))]);
Pr("false-subgroups-of-given-type-count: D4 #subgroups iso V4, iso C4", [Number(AllSubgroups(D4), H->IdGroup(H)=[4,2]), Number(AllSubgroups(D4), H->IdGroup(H)=[4,1])]);
Pr("false-unique-subgroup-of-order-p-cyclic: Q8 s_1, cyclic?", [SubCount(Q8,2), IsCyclic(Q8)]);
Pr("x.counting-subgroups.01 s_k: D8, Q16, C4xC4, He3", [SK(D8), SK(Q16), SK(AbelianGroup([4,4])), SK(H3)]);
Sols := function(G,p) return Number(G, x -> x^p = One(G)); end;
Pr("x.counting-subgroups.02 #x^2=e in D_n (order 2n) n=3..10: [n, count]", List([3..10], n -> [n, Sols(DihedralGroup(2*n),2)]));
Pr("x.counting-subgroups.02 #x^2=e in Q8, S4; #x^3=e in A4, S4; #subgroups of order 2 in S4, of order 3 in A4,S4", [Sols(Q8,2), Sols(S4,2), Sols(A4,3), Sols(S4,3), SubCount(S4,2), SubCount(A4,3), SubCount(S4,3)]);
Pr(Concatenation("x.counting-subgroups.02 sweep all groups of order <=", String(UpTo(200,100)), ", p | |G|: #solutions of x^p=e divisible by p; #subgroups of order p = 1 mod p (failures)"),
   Filtered(Concatenation(List([2..UpTo(200,100)], n -> List(AllSmallGroups(n), G -> G))), G -> ForAny(PrimeDivisors(Size(G)), p -> Sols(G,p) mod p <> 0 or ((Sols(G,p)-1)/(p-1)) mod p <> 1)));
Pr("x.counting-subgroups.03 set of s_1 values over all swept p-groups, by prime (looking for 2 or, for odd p, 3)",
   List([2,3,5,7], p -> [p, Set(List(Filtered(PGroups, G -> Size(G)>1 and PrimeOf(G)=p), G -> SubCount(G,p)))]));
Pr("x.counting-subgroups.03 s_1: C_p^2 (p=2,3,5), Q8, V4, C4xC2", [List([2,3,5], p->SubCount(ElementaryAbelianGroup(p^2),p)), SubCount(Q8,2), SubCount(V4,2), SubCount(C4C2,2)]);
Sweep("SWEEP x.counting-subgroups.04: total number of subgroups = n+1 mod p", G -> Sum(SK(G)) mod PrimeOf(G) = (Expo(G)+1) mod PrimeOf(G));
Pr("x.counting-subgroups.04 total subgroups D4, Q8, He3", [Sum(SK(D4)), Sum(SK(Q8)), Sum(SK(H3))]);
for p in [3,5] do
  Fm := FreeGroup("x","y");; xm := Fm.1;; ym := Fm.2;;
  Mp := Fm / [xm^(p^2), ym^p, ym*xm*ym^-1*xm^-(1+p)];;
  Pr(Concatenation("x.counting-subgroups.06 p=",String(p)," M_{p^3}: [order, #elements of order p, #subgroups order p]; He_p: same"),
     [Size(Mp), Number(Mp, g->Order(g)=p), SubCount(Mp,p), Number(Heis(p), g->Order(g)=p), SubCount(Heis(p),p)]);
od;
Fm := FreeGroup("x","y");; xm := Fm.1;; ym := Fm.2;;
M8 := Fm / [xm^4, ym^2, ym*xm*ym^-1*xm^-3];;
Pr("x.counting-subgroups.06 (c) p=2: M_8 id, He_2 id, #elements of order 2 in D4, s_1(D4)", [IdGroup(M8), IdGroup(Heis(2)), Number(D4, g->Order(g)=2), SubCount(D4,2)]);
Pr("x.counting-subgroups.09 D4: formula value (p-1)/(p^(d-1)-1) * sum s_1(M) vs s_1", [Sum(MaximalSubgroups(D4), M -> NrSubOfOrder(M,2)), SubCount(D4,2)]);
AbSub := function(G,k) return Sum(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c))=k and IsAbelian(Representative(c))), Size); end;
DD := DirectProduct(D4,D4);; zz := Image(Embedding(DD,1), r4^2) * Image(Embedding(DD,2), r4^2);;
G32 := DD / Subgroup(DD, [zz]);;
Pr("x.counting-subgroups.10 (a) D4: abelian subgroups of order 8; (D4xD4)/<(r^2,r^2)>: [order, |Z|, #abelian subgroups of order 16, IdGroup]",
   [AbSub(D4,8), [Size(G32), Size(Centre(G32)), AbSub(G32,16), IdGroup(G32)]]);
Pr("x.counting-subgroups.10 groups of order 16: #abelian subgroups of order 8 (all odd?)", List(AllSmallGroups(16), G -> AbSub(G,8)));
Pr("x.counting-subgroups.10 groups of order <=64 (2-groups) and 27,81 with an even number of abelian subgroups of order p^k, k<n: least order",
   First([4,8,16,32,64], n -> ForAny(AllSmallGroups(n), G -> ForAny([1..Expo(G)-1], k -> AbSub(G,2^k) mod 2 = 0))));
Sweep("SWEEP x.counting-subgroups.10 (b): exactly one subgroup of index p => cyclic", G -> Length(MaximalSubgroups(G)) <> 1 or IsCyclic(G));
Sweep("SWEEP x.counting-subgroups.11: noncyclic => >= p+1 maximal; >= p+1 subgroups of order p unless generalised quaternion",
  G -> IsCyclic(G) or (Length(MaximalSubgroups(G)) >= PrimeOf(G)+1 and (SubCount(G,PrimeOf(G)) >= PrimeOf(G)+1 or (PrimeOf(G)=2 and IsGeneralisedQuaternionGroup(G)))));
Pr("x.counting-subgroups.12 (b) C4xC4 c_2 (#cyclic subgroups of order 4); C4xC2 c_2", [CycSub(AbelianGroup([4,4]),4), CycSub(C4C2,4)]);
Pr(Concatenation("x.counting-subgroups.12 (a) sweep groups of order <=", String(UpTo(100,60)), ": #elements of order p^k = (p^k-p^(k-1)) c_k (failures)"),
   Filtered(Concatenation(List([2..UpTo(100,60)], AllSmallGroups)), G -> ForAny(Filtered(DivisorsInt(Size(G)), q -> q>1 and IsPrimePowerInt(q)), q ->
     Number(G, x->Order(x)=q) <> (q - q/SmallestRootInt(q)) * Number(Set(List(Filtered(Elements(G), x->Order(x)=q), x->Subgroup(G,[x]))), H->true))));
C3wrC3 := WreathProduct(CyclicGroup(IsPermGroup,3), CyclicGroup(IsPermGroup,3));;
Pr("x.counting-subgroups.16 (a) s_k for C9xC3, C3^3, He3, C9:C3 (=[27,4]), C3^4, C9xC9, He3xC3, C3wrC3 (IdGroup)",
   List([C9C3, EA(3,3), H3, SmallGroup(27,4), EA(3,4), AbelianGroup([9,9]), DirectProduct(H3,CyclicGroup(3)), C3wrC3], G -> [IdGroup(G), SK(G){[2..Expo(G)]}]));
Pr("x.counting-subgroups.16 SmallGroup(27,4) is C9:C3 with x->x^4?", (function() local G, x, y; G := SmallGroup(27,4); return ForAny(Elements(G), x -> Order(x)=9 and ForAny(Elements(G), y -> Order(y)=3 and not y in Subgroup(G,[x]) and y*x*y^-1 = x^4)); end)());
Pr(Concatenation("x.counting-subgroups.16 (b) Kulakoff-type sweep: noncyclic p-groups, p odd, orders ", String(UpTo([9,27,81,243,25,125,625,49,343],[9,27,81,25,125,49,343])), ": s_k = 1+p mod p^2 for 0<k<n (failures)"),
   List(Filtered(Concatenation(List(UpTo([9,27,81,243,25,125,625,49,343],[9,27,81,25,125,49,343]), AllSmallGroups)), G -> not IsCyclic(G) and ForAny([2..Expo(G)], k -> SK(G)[k] mod PrimeOf(G)^2 <> 1+PrimeOf(G))), IdGroup));
Pr("x.counting-subgroups.16 (d) s_1 mod 4 for D4, Q8", [SubCount(D4,2) mod 4, SubCount(Q8,2) mod 4]);
Sweep("SWEEP x.counting-subgroups.17: exactly one subgroup of order p^k for some 1<k<n => cyclic",
  G -> IsCyclic(G) or not ForAny([2..Expo(G)-1], k -> SK(G)[k+1] = 1));
Pr(Concatenation("x.counting-subgroups.18 Frobenius sweep: groups of order <=", String(UpTo(100,60)), ", every prime power q | |G|: #subgroups of order q = 1 mod p (failures)"),
   Filtered(Concatenation(List([2..UpTo(100,60)], AllSmallGroups)), G -> ForAny(Filtered(DivisorsInt(Size(G)), q -> q>1 and IsPrimePowerInt(q)), q -> SubCount(G,q) mod SmallestRootInt(q) <> 1)));

# Added: sweeps for theorems of this lesson that had no check of their own
Pr(Concatenation("counting-elements-of-order-p: groups of order <= ", String(UpTo(100,60)), " and primes p | |G| failing #{x^p=e} = 0, #order p = -1, #subgroups of order p = 1 (mod p)"),
  Filtered(Concatenation(List([2..UpTo(100,60)], n -> List(AllSmallGroups(n), G -> [G, n]))), function(Gn) local G, p, s;
    G := Gn[1];
    for p in PrimeDivisors(Gn[2]) do
      s := Number(G, x -> IsOne(x^p));
      if s mod p <> 0 or (s - 1) mod p <> p - 1 or ((s - 1) / (p - 1)) mod p <> 1 then return true; fi;
    od; return false; end));
Print("#runtime (ms of CPU) after L08: ", Runtime(), "\n");
# ===================== 09-class-two-and-order-p-cubed.md =====================
Print("\n##### 09-class-two-and-order-p-cubed.md\n");
LC := function(x,y) return x*y*x^-1*y^-1; end;   # the lesson's [x,y] = x y x^-1 y^-1
NrPairsComm := function(G, c) return Number(Cartesian(Elements(G),Elements(G)), xy -> LC(xy[1],xy[2]) = c); end;
for G in [D4, Q8] do
  Pr(Concatenation("pair ", StructureDescription(G), ": [G'=Z, |Z|, G/Z id, class sizes, #pairs with [x,y]<>e, squares (collected), (xy)^2 = x^2 y^2 [y,x] for all]"),
    [DerivedSubgroup(G)=Centre(G), Size(Centre(G)), IdGroup(G/Centre(G)), CS(G), Number(Cartesian(Elements(G),Elements(G)), xy -> LC(xy[1],xy[2]) <> One(G)),
     Collected(List(Elements(G), x -> x^2 = One(G))), ForAll(Cartesian(Elements(G),Elements(G)), xy -> (xy[1]*xy[2])^2 = xy[1]^2*xy[2]^2*LC(xy[2],xy[1]))]);
od;
Sweep("SWEEP class-two-identities (all 4 parts, m=-3..5) on p-groups of class <= 2 with |G|<=64 or 81",
  G -> Size(G) > 81 or not IsSubgroup(Centre(G), DerivedSubgroup(G)) or ForAll(Cartesian(Elements(G),Elements(G)), xy -> (function(x,y)
     return LC(y,x) = LC(x,y)^-1 and x*y = LC(x,y)*y*x and x*y = y*x*LC(x,y) and ForAll([-3..5], m -> LC(x^m,y) = LC(x,y)^m and LC(x,y^m)=LC(x,y)^m and (x*y)^m = x^m*y^m*LC(y,x)^(m*(m-1)/2))
       and ForAll(GeneratorsOfGroup(G), z -> LC(x*y,z) = LC(x,z)*LC(y,z)); end)(xy[1],xy[2])));
Sweep("SWEEP class-two-commutator-pairing (3): class<=2 => [x,y]=e for all y iff x in Z (trivially true: checks G'<=Z groups have well-defined pairing on G/Z)",
  G -> not IsSubgroup(Centre(G), DerivedSubgroup(G)) or Size(G) > 64 or ForAll(Elements(G), x -> ForAll(Elements(Centre(G)), z -> ForAll(GeneratorsOfGroup(G), y -> LC(x*z,y) = LC(x,y)))));
Sweep("SWEEP non-abelian-order-p-cubed-shape: Z=G'=Phi order p, G/Z elementary of order p^2, p+1 maximal (abelian, normal, contain Z), C(x)=<x>Z, k=p^2+p-1",
  G -> Expo(G)<>3 or IsAbelian(G) or (function() local p, Z; p := PrimeOf(G); Z := Centre(G);
     return Z = DerivedSubgroup(G) and Z = FrattiniSubgroup(G) and Size(Z)=p and IsElementaryAbelian(G/Z) and Length(MaximalSubgroups(G))=p+1
       and ForAll(MaximalSubgroups(G), M -> IsAbelian(M) and IsNormal(G,M) and IsSubgroup(M,Z))
       and ForAll(Difference(Elements(G), Elements(Z)), x -> Centralizer(G,x) = ClosureGroup(Z,x)) and NrConjugacyClasses(G) = p^2+p-1; end)());
Sweep("SWEEP p-th-power-map-class-two (2),(3): p odd, G'<=Z, exp(G')|p => x->x^p homomorphism; for nonabelian p^3 the kernel has order p^2 or p^3",
  G -> PrimeOf(G)=2 or not IsSubgroup(Centre(G), DerivedSubgroup(G)) or not (IsTrivial(DerivedSubgroup(G)) or Exponent(DerivedSubgroup(G))=PrimeOf(G)) or Size(G)>243 or
       (function() local p; p := PrimeOf(G); return ForAll(Cartesian(Elements(G), GeneratorsOfGroup(G)), xy -> (xy[1]*xy[2])^p = xy[1]^p*xy[2]^p)
          and (Expo(G)<>3 or IsAbelian(G) or Number(G, x->x^p=One(G)) in [p^2,p^3]); end)());
Pr("central-quotient-of-order-p-squared: [G:Z], |G'|, every element of G' a commutator, noncentral class = xG': C2xD4, D4xC3, H3xC3",
   List([C2D4, DirectProduct(D4,CyclicGroup(3)), DirectProduct(H3,CyclicGroup(3))], G -> [Index(G,Centre(G)), Size(DerivedSubgroup(G)),
     Set(List(Cartesian(Elements(G),Elements(G)), xy->LC(xy[1],xy[2]))) = AsSet(DerivedSubgroup(G)),
     ForAll(ConjugacyClasses(G), c -> Size(c)=1 or AsSet(c) = AsSet(List(DerivedSubgroup(G), d -> d*Representative(c))))]));
Pr(Concatenation("central-quotient-of-order-p-squared sweep: groups of order <=", String(UpTo(100,60)), " (all, not only p-groups) with [G:Z]=p^2: failures of G/Z=CpxCp, |G'|=p, classes = xG'"),
   List(Filtered(Concatenation(List([1..UpTo(100,60)], AllSmallGroups)), G -> (function() local i; i := Index(G,Centre(G));
     if not (IsPrimePowerInt(i) and i>1 and LogInt(i,SmallestRootInt(i))=2 and SmallestRootInt(i)^2=i) then return false; fi;
     return not (IsElementaryAbelian(G/Centre(G)) and Size(DerivedSubgroup(G))=SmallestRootInt(i) and ForAll(ConjugacyClasses(G), c -> Size(c)=1 or Size(c)=SmallestRootInt(i))); end)()), IdGroup));
# pairing in D4 and H_p
x4 := r4;; y4 := s4;;
Pr("eg-commutator-pairing-in-d4-and-heisenberg D4: [r^a s^b, r^c s^d] = r^(2(ad-bc))", ForAll(Tuples([0,1],4), t -> LC(x4^t[1]*y4^t[2], x4^t[3]*y4^t[4]) = x4^(2*(t[1]*t[4]-t[2]*t[3]))));
Tr := function(p,a,b,c) local m; m := IdentityMat(3,GF(p)); m[1][2] := a*One(GF(p)); m[2][3] := b*One(GF(p)); m[1][3] := c*One(GF(p)); return m; end;
Pr("eg-commutator-pairing H_3, H_5: [(a,b,c),(a',b',c')] = (0,0,ab'-a'b)", List([3,5], p -> ForAll(Tuples([0..p-1],5), t -> LC(Tr(p,t[1],t[2],t[5]), Tr(p,t[3],t[4],0)) = Tr(p,0,0,t[1]*t[4]-t[3]*t[2]))));
Pr("eg-heisenberg-27: class equation, k, #maximal, all maximal C3xC3 containing Z, class of (a,b,c) = {(a,b,t)}",
   [CS(H3), NrConjugacyClasses(H3), Length(MaximalSubgroups(H3)), ForAll(MaximalSubgroups(H3), M->IdGroup(M)=[9,2] and IsSubgroup(M,Centre(H3))),
    ForAll(ConjugacyClasses(H3), c -> AsSet(c) = AsSet(List([0..2], t -> Tr(3, IntFFE(Representative(c)[1][2]), IntFFE(Representative(c)[2][3]), t))) or Size(c)=1)]);
Pr("eg-d8-commutators-not-central: [r,s], central?, |Z(D8)|, |D8'|, (sr)^2, s^2 r^2 [r,s]",
   [LC(r8,s8) = r8^2, r8^2 in Centre(D8), Size(Centre(D8)), Size(DerivedSubgroup(D8)), (s8*r8)^2 = One(D8), s8^2*r8^2*LC(r8,s8) = r8^4]);
C9sC3 := SmallGroup(27,4);;
Pr("eg-cubing-maps-of-order-27: H3 all cubes trivial; C9:C3: image of cubing = Z?, #solutions of g^3=e, #elements of order 9",
   [ForAll(H3, g->g^3=One(H3)), Set(List(C9sC3, g->g^3)) = AsSet(Centre(C9sC3)), Number(C9sC3, g->g^3=One(C9sC3)), Number(C9sC3, g->Order(g)=9)]);
Pr("false-p-th-power-map-homomorphism D4: s^2, (sr)^2, (s*sr)^2=r^2; Q8 (ij)^2 vs i^2 j^2", [s4^2=One(D4), (s4*r4)^2=One(D4), (s4*s4*r4)^2 = r4^2,
   (function() local i, j; i := Q8.1; j := First(Elements(Q8), y -> Order(y)=4 and LC(i,y)<>One(Q8)); return [(i*j)^2 <> One(Q8), i^2*j^2 = One(Q8)]; end)()]);
OmegaNotSub := G -> (function() local S, p; p := PrimeOf(G); S := Filtered(Elements(G), x->x^p=One(G)); return Size(Subgroup(G,S)) <> Length(S); end)();
Pr("false-elements-of-order-p-form-subgroup: groups of order 8 failing; least 3-group order with a failure; failing groups of order 81",
   [List(Filtered(AllSmallGroups(8), OmegaNotSub), IdGroup), First([3,9,27,81], n -> ForAny(AllSmallGroups(n), OmegaNotSub)), List(Filtered(AllSmallGroups(81), OmegaNotSub), IdGroup), IdGroup(C3wrC3)]);
W33 := C3wrC3;; tW := First(Elements(W33), w -> Order(w)=3 and not w in Image(Embedding(W33,1)) and ForAny(Image(Embedding(W33,1)), e -> Order(e)=3 and Order(w*e)=9));;
Pr("false-elements-of-order-p-form-subgroup / false-p-th-power-map-without-central-commutators: C3wrC3 [|G'|, G'<=Z, exp(G'), |Z|, exists t (top) and e in base of order 3 with (te) of order 9]",
   [Size(DerivedSubgroup(W33)), IsSubgroup(Centre(W33), DerivedSubgroup(W33)), Exponent(DerivedSubgroup(W33)), Size(Centre(W33)), tW <> fail]);
Pr("false-commutator-multiplicative D8: [ss, r] vs [s,r][s,r]; GAP-convention Comm(s,r)^2", [LC(s8*s8, r8) = One(D8), LC(s8,r8)*LC(s8,r8) = r8^4, Comm(s8,r8)^2 = r8^4]);
Pr("false-shape-determines-group: #elements of order 2 in D4, Q8; exponents of H_p and the other nonabelian p^3 (p=3,5)",
   [Number(D4, x->Order(x)=2), Number(Q8, x->Order(x)=2), List(Filtered(Concatenation(AllSmallGroups(27), AllSmallGroups(125)), G -> not IsAbelian(G)), Exponent)]);
# Heisenberg group over Z/9
HZ9 := Group([ [[1,1,0],[0,1,0],[0,0,1]], [[1,0,0],[0,1,1],[0,0,1]] ] * ZmodnZObj(1,9));;
xz := HZ9.1;; yz := HZ9.2;;
Pr("false-p-th-power-map-without-exponent-p: HZ9 [order, G'<=Z, order of [x,y], (xy)^3 = x^3 y^3?, (xy)^3 entries, x^3y^3 entries]",
   [Size(HZ9), IsSubgroup(Centre(HZ9), DerivedSubgroup(HZ9)), Order(LC(xz,yz)), (xz*yz)^3 = xz^3*yz^3, List((xz*yz)^3, r -> List(r, Int)), List(xz^3*yz^3, r -> List(r, Int))]);
Pr("x.class-two-and-order-p-cubed.01 Q8: #pairs with [x,y]=-1, Q8' order", [NrPairsComm(Q8, First(Elements(Centre(Q8)), z->z<>One(Q8))), Size(DerivedSubgroup(Q8))]);
H5 := Heis(5);; x5 := Tr(5,1,0,0);; y5 := Tr(5,0,1,0);; c5 := LC(x5,y5);;
Expr := function(g) local t; t := First(Tuples([0..4],3), t -> x5^t[1]*y5^t[2]*c5^t[3] = g); return t; end;
Pr("x.class-two-and-order-p-cubed.03 H5 (a)..(f) as [a,b,k] in x^a y^b c^k",
   [Expr(LC(x5^2*y5, y5^3)), Expr(LC(x5*y5^2, x5^3*y5)), Expr(y5*x5), Expr((x5^2*y5)^3), Expr((x5*y5)^5), Expr(y5^2*x5^3)]);
Pr("x.class-two-and-order-p-cubed.04 (a) nonabelian p^3 (p=2,3,5): every element of G' a commutator; (b) H3: cubes = {e}; (c) C2xD4 |G'|, |Z|",
   [ForAll(Filtered(Concatenation(List([8,27,125], AllSmallGroups)), G->not IsAbelian(G)), G -> Set(List(Cartesian(Elements(G),Elements(G)), xy->LC(xy[1],xy[2]))) = AsSet(DerivedSubgroup(G))),
    Set(List(H3, g->g^3)) = [One(H3)], Size(DerivedSubgroup(C2D4)), Size(Centre(C2D4))]);
IsPowHom := function(G,n) return ForAll(Cartesian(Elements(G), GeneratorsOfGroup(G)), xy -> (xy[1]*xy[2])^n = xy[1]^n*xy[2]^n) and ForAll(Cartesian(GeneratorsOfGroup(G),Elements(G)), xy -> (xy[1]*xy[2])^n = xy[1]^n*xy[2]^n); end;
IsPowHomFull := function(G,n) return ForAll(Cartesian(Elements(G), Elements(G)), xy -> (xy[1]*xy[2])^n = xy[1]^n*xy[2]^n); end;
Pr("x.class-two-and-order-p-cubed.05 (a) groups of order 8 where squaring is a hom; (b) all groups of order 27 cubing hom?",
   [List(Filtered(AllSmallGroups(8), G->IsPowHomFull(G,2)), IdGroup), ForAll(AllSmallGroups(27), G->IsPowHomFull(G,3))]);
Pr("x.class-two-and-order-p-cubed.07 nonabelian p^3: #pairs with [g,h]=z^w for w=0 and w<>0 (all w): p=2, 3 ; formula p^5+p^4-p^3, p^5-p^3",
   List([2,3], p -> [p, List(Filtered(AllSmallGroups(p^3), G->not IsAbelian(G)), G -> Collected(List(Cartesian(Elements(G),Elements(G)), xy -> LC(xy[1],xy[2])))), [p^5+p^4-p^3, p^5-p^3]]));
Pr("x.class-two-and-order-p-cubed.08 groups of order 16: [id, nonabelian, G'<=Z]", List(AllSmallGroups(16), G -> [IdGroup(G), StructureDescription(G), not IsAbelian(G), IsSubgroup(Centre(G), DerivedSubgroup(G))]));
Pr("x.class-two-and-order-p-cubed.09 D4: solutions of x^2=e count, form a subgroup?", [Number(D4, x->x^2=One(D4)), not OmegaNotSub(D4)]);
DD4 := DirectProduct(D4,D4);; zz2 := Image(Embedding(DD4,1), r4^2)*Image(Embedding(DD4,2), r4^2);; G32b := DD4/Subgroup(DD4,[zz2]);;
Pr("x.class-two-and-order-p-cubed.12 (b),(c) (D4xD4)/N: [order, |G'|, |Z|, [G:Z]]", [Size(G32b), Size(DerivedSubgroup(G32b)), Size(Centre(G32b)), Index(G32b, Centre(G32b))]);
Sweep("SWEEP x.class-two-and-order-p-cubed.12(a)/16: |G'|=p => [G:Z] an even power of p (>=p^2)",
  G -> Size(DerivedSubgroup(G)) <> PrimeOf(G) or (function() local e; e := LogInt(Index(G,Centre(G)), PrimeOf(G)); return e >= 2 and IsEvenInt(e); end)());
Pr("x.class-two-and-order-p-cubed.16 groups of order 16 with |G'|=|Z|=2", List(Filtered(AllSmallGroups(16), G -> Size(DerivedSubgroup(G))=2 and Size(Centre(G))=2), IdGroup));
Pr("x.class-two-and-order-p-cubed.13 nonabelian p^3, p=2,3,5: set of n mod p^2 (0<=n<p^2) with x->x^n a hom",
   List(Filtered(Concatenation(List([8,27,125], AllSmallGroups)), G->not IsAbelian(G)), G -> [IdGroup(G), Filtered([0..PrimeOf(G)^2-1], n -> IsPowHom(G,n))]));
Pr("x.class-two-and-order-p-cubed.13 D4: (s*sr)^3 = r^3 and s^3 (sr)^3 = r", [(s4*s4*r4)^3 = r4^3, s4^3*(s4*r4)^3 = r4]);
Grt := function(r,t) local F, a, b; F := FreeGroup("a","b"); a := F.1; b := F.2; return F / [a^8, b^2*a^-t, b*a*b^-1*a^-r]; end;
Pr("x.class-two-and-order-p-cubed.14 G_{r,t} for (1,0),(3,0),(5,0),(7,0),(7,4): [order, structure, |G'|, G'<=Z, n in 0..7 with x->x^n hom]",
   List([[1,0],[3,0],[5,0],[7,0],[7,4]], rt -> (function() local G; G := Image(IsomorphismPcGroup(Grt(rt[1],rt[2])));
     return [Size(G), StructureDescription(G), Size(DerivedSubgroup(G)), IsSubgroup(Centre(G),DerivedSubgroup(G)), Filtered([0..7], n -> IsPowHom(G,n))]; end)()));
Pr("x.class-two-and-order-p-cubed.14 (c) M16: image and kernel of x->x^4 [|image|, image=G', #kernel]",
   (function() local G, im; G := Image(IsomorphismPcGroup(Grt(5,0))); im := Set(List(G, x->x^4)); return [Length(im), im = AsSet(DerivedSubgroup(G)), Number(G, x->x^4=One(G))]; end)());
Sweep("SWEEP x.class-two-and-order-p-cubed.17 (b): nonabelian p^3 has p^2 inner automorphisms",
  G -> Expo(G)<>3 or IsAbelian(G) or Index(G, Centre(G)) = PrimeOf(G)^2);
Pr("x.class-two-and-order-p-cubed.17 (c) nonabelian p^3 (p=2,3): every automorphism acting trivially on G/Z is inner (failures)",
   List(Filtered(Concatenation(AllSmallGroups(8), AllSmallGroups(27)), G -> not IsAbelian(G) and (function() local A; A := AutomorphismGroup(G);
     return Number(A, a -> ForAll(GeneratorsOfGroup(G), x -> x^-1*Image(a,x) in Centre(G))) <> Index(G,Centre(G)); end)()), IdGroup));

Print("#runtime (ms of CPU) after L09: ", Runtime(), "\n");
############ 10-order-p-cubed.md ############
Print("\n### 10-order-p-cubed\n");
# Lesson model: (a,b,c) <-> [[1,a,c],[0,1,b],[0,0,1]] over F_p; product (a+a',b+b',c+c'+ab').
HM := function(a,b,c,p) return [[1,a,c],[0,1,b],[0,0,1]]*One(GF(p)); end;
HT := m -> [IntFFE(m[1][2]), IntFFE(m[2][3]), IntFFE(m[1][3])];
# pair: products in H_3
Pr("pair (1,0,0)(0,1,0) over F3", HT(HM(1,0,0,3)*HM(0,1,0,3)));
Pr("pair (0,1,0)(1,0,0) over F3", HT(HM(0,1,0,3)*HM(1,0,0,3)));
Pr("pair H3 element orders", OrdStat(Heis(3)));
Pr("pair H2 element orders", OrdStat(Heis(2)));
Pr("pair H2 elements of order 4 (a,b,c)", List(Filtered(Elements(Heis(2)), m -> Order(m)=4), HT));
Pr("pair (1,1,0)^2 over F2", HT(HM(1,1,0,2)^2));
Pr("pair v*u (v=(1,0,0),u=(1,1,0))", HT(HM(1,0,0,2)*HM(1,1,0,2)));
Pr("pair (0,1,1)*v", HT(HM(0,1,1,2)*HM(1,0,0,2)));
Pr("pair v u v^-1 = u^-1", HM(1,0,0,2)*HM(1,1,0,2)*HM(1,0,0,2)^-1 = HM(1,1,0,2)^-1);
Pr("pair IdGroup(H2) (D4=[8,3])", IdGroup(Heis(2)));
Pr("pair centre of H_p = {(0,0,c)}, p=2,3,5", List([2,3,5], p -> Set(List(Elements(Centre(Heis(p))), HT)) = Set(List([0..p-1], c -> [0,0,c]))));
Pr("pair non-abelian order 8 with exponent 2", Filtered(AllSmallGroups(8), G -> not IsAbelian(G) and Exponent(G)=2));
# models: X^a Y^b Z^c = (a,b,ab+c), [X,Y]=XYX^-1Y^-1 = Z
LC := function(x,y) return x*y*x^-1*y^-1; end;
Pr("order-p-cubed-models X^aY^bZ^c=(a,b,ab+c) for all a,b,c, p=3,5", ForAll([3,5], p -> ForAll(Tuples([0..p-1],3), t ->
  HT(HM(1,0,0,p)^t[1]*HM(0,1,0,p)^t[2]*HM(0,0,1,p)^t[3]) = [t[1], t[2], (t[1]*t[2]+t[3]) mod p])));
Pr("order-p-cubed-models [X,Y] p=3", HT(LC(HM(1,0,0,3), HM(0,1,0,3))));
Pr("order-p-cubed-models XYX^-1 p=3", HT(HM(1,0,0,3)*HM(0,1,0,3)*HM(1,0,0,3)^-1));
# semidirect C_{p^2} x| C_p: (a,b)(c,d) = (a + r^b c, b+d), r = 1+p
SDP := function(p, r) local F, x, y; F := FreeGroup("x","y"); x := F.1; y := F.2;
  return Image(IsomorphismPcGroup(F / [x^(p^2), y^p, y*x*y^-1*(x^r)^-1])); end;
Pr("order-p-cubed-models (1+p)^p mod p^2, p=2,3,5,7", List([2,3,5,7], p -> PowerMod(1+p, p, p^2)));
Pr("order-p-cubed-models IdGroup(C_{p^2}x|C_p) p=2,3,5", List([2,3,5], p -> IdGroup(SDP(p, 1+p))));
Pr("order-p-cubed-models IdGroup(H_p) p=2,3,5", List([2,3,5], p -> IdGroup(Heis(p))));
# theorem order-p-cubed: five groups for each p
Pr("order-p-cubed: NrSmallGroups(p^3) p=2,3,5,7,11", List([2,3,5,7,11], p -> NrSmallGroups(p^3)));
Pr("order-p-cubed, abelian-order-p-cubed: abelian / non-abelian counts p=2,3,5,7", List([2,3,5,7], p -> [Number(AllSmallGroups(p^3), IsAbelian), Number(AllSmallGroups(p^3), G -> not IsAbelian(G))]));
Pr("order-p-cubed, non-abelian-order-p-cubed-odd: exponents of nonabelian p=3,5,7 (H_p, semidirect)", List([3,5,7], p -> [Exponent(Heis(p)), Exponent(SDP(p,1+p))]));
Pr("order-p-cubed: D4, Q8 exponent and #involutions", [Exponent(D4), Number(D4, x->Order(x)=2), Exponent(Q8), Number(Q8, x->Order(x)=2)]);
# heisenberg-recognition: product rule z^{c+c'-a'b} in H_p with x=X, y=Y, z=[X,Y]; p=2,3,5
HRule := function(p) local X, Y, Zc, w; X := HM(1,0,0,p); Y := HM(0,1,0,p); Zc := LC(X,Y);
  w := t -> X^t[1]*Y^t[2]*Zc^t[3];
  return ForAll(Tuples([0..p-1],6), t -> w(t{[1..3]})*w(t{[4..6]}) = X^(t[1]+t[4])*Y^(t[2]+t[5])*Zc^(t[3]+t[6]-t[4]*t[2])); end;
Pr("heisenberg-recognition product rule p=2,3,5", List([2,3,5], HRule));
Pr("heisenberg-recognition normal form unique p=2,3", List([2,3], p -> Size(Set(Tuples([0..p-1],3), t -> HM(1,0,0,p)^t[1]*HM(0,1,0,p)^t[2]*LC(HM(1,0,0,p),HM(0,1,0,p))^t[3])) = p^3));
# omega-of-order-p-cubed: K = {g^p=e}; sizes, structure, for nonabelian p^3, p=3,5,7
OmegaInfo := function(G) local p, K; p := PrimeOf(G); K := Filtered(Elements(G), g -> g^p = One(G));
  return [IdGroup(G), Length(K), Size(Subgroup(G,K)) = Length(K), Exponent(G), IsSubset(K, Elements(Centre(G))), IdGroup(Subgroup(G,K))]; end;
Pr("omega-of-order-p-cubed p=3,5,7 [id, |K|, K subgroup, exp, Z<=K, Id K]", List(Filtered(Concatenation(List([3,5,7], p -> AllSmallGroups(p^3))), G -> not IsAbelian(G)), OmegaInfo));
Pr("omega-of-order-p-cubed D4: #{g^2=e}, generate", [Number(D4, g -> g^2=One(D4)), Size(Subgroup(D4, Filtered(Elements(D4), g->g^2=One(D4))))]);
# invariants table for odd p: [exp, |Z|, #ord p, #ord p^2, #sub p, #sub p^2] in order C_{p^3}, C_{p^2}xC_p, C_p^3, H_p, semidirect
Inv := function(G) local p; p := PrimeOf(G);
  return [Exponent(G), Size(Centre(G)), Number(G, x->Order(x)=p), Number(G, x->Order(x)=p^2), SubCount(G,p), SubCount(G,p^2)]; end;
Models := p -> [CyclicGroup(p^3), AbelianGroup([p^2,p]), ElementaryAbelianGroup(p^3), Heis(p), SDP(p,1+p)];
TableOdd := p -> [[p^3,p^3,p-1,p^2-p,1,1],[p^2,p^3,p^2-1,p^3-p^2,p+1,p+1],[p,p^3,p^3-1,0,p^2+p+1,p^2+p+1],
                  [p,p,p^3-1,0,p^2+p+1,p+1],[p^2,p,p^2-1,p^3-p^2,p+1,p+1]];
for p in [3,5,7] do Pr(Concatenation("order-p-cubed-invariants p=", String(p), " computed"), List(Models(p), Inv));
  Pr(Concatenation("order-p-cubed-invariants p=", String(p), " equals table"), List(Models(p), Inv) = TableOdd(p)); od;
Pr("order-p-cubed-invariants: C_{p^3} elements of order p^3, p=3,5", List([3,5], p -> Number(CyclicGroup(p^3), x->Order(x)=p^3)));
# p = 2 table: [#ord2, #ord4, #ord8, #sub2, #sub4]
Inv2 := G -> [Number(G, x->Order(x)=2), Number(G, x->Order(x)=4), Number(G, x->Order(x)=8), SubCount(G,2), SubCount(G,4), Exponent(G), Size(Centre(G))];
M8 := [CyclicGroup(8), AbelianGroup([4,2]), ElementaryAbelianGroup(8), D4, Q8];;
Pr("order-p-cubed-invariants p=2 / eg-groups-of-order-8 [ord2,ord4,ord8,sub2,sub4,exp,|Z|]", List(M8, Inv2));
Pr("eg-groups-of-order-8: order statistics pairwise distinct", Size(Set(M8, OrdStat)) = 5);
# example order 27 (and classes, cyclic subgroups of order 9)
Inv27 := G -> [Exponent(G), Size(Centre(G)), Number(G,x->Order(x)=3), Number(G,x->Order(x)=9), Number(G,x->Order(x)=27),
               SubCount(G,3), SubCount(G,9), CycSub(G,9), NrConjugacyClasses(G)];
Pr("eg-groups-of-order-27 computed", List(Models(3), Inv27));
Pr("eg-groups-of-order-27 equals table", List(Models(3), Inv27) = [[27,27,2,6,18,1,1,1,27],[9,27,8,18,0,4,4,3,27],[3,27,26,0,0,13,13,0,27],[3,3,26,0,0,13,4,0,11],[9,3,8,18,0,4,4,3,11]]);
Pr("eg-groups-of-order-27: models are the 5 SmallGroups", Set(List(Models(3), IdGroup)) = Set(List(AllSmallGroups(27), IdGroup)));
Pr("eg-groups-of-order-8: models are the 5 SmallGroups", Set(List(M8, IdGroup)) = Set(List(AllSmallGroups(8), IdGroup)));
# eg-recipes-coincide: H2 = D4 and C4 x| C2 (x->x^3) = D4
Pr("eg-recipes-coincide-at-p-equals-2: IdGroup H2, C4x|C2", [IdGroup(Heis(2)), IdGroup(SDP(2,3))]);
Pr("eg-recipes-coincide-at-p-equals-2: 1+p mod 4 at p=2", (1+2) mod 4);
# false-heisenberg-exponent-p: H2 exponent
Pr("false-heisenberg-exponent-p-for-all-p: Exponent(H_p) p=2,3,5,7", List([2,3,5,7], p -> Exponent(Heis(p))));
# false-order-statistics: same OrdStat for H3/C3^3 and semidirect/C9xC3; for p=5,7 too
Pr("false-order-statistics-determine-p-cubed: OrdStat equal pairs p=3,5,7", List([3,5,7], p -> [OrdStat(Heis(p)) = OrdStat(ElementaryAbelianGroup(p^3)), OrdStat(SDP(p,1+p)) = OrdStat(AbelianGroup([p^2,p]))]));
Pr("false-order-statistics-determine-p-cubed: M16 vs C8xC2 OrdStat equal", OrdStat(SmallGroup(16,6)) = OrdStat(AbelianGroup([8,2])));
# false-q8-is-split: complements in Q8
Pr("false-q8-is-split: subgroups of Q8 with a complement (orders)", List(Filtered(AllSubgroups(Q8), N -> Length(Compls(Q8, N)) > 0), Size));
Pr("false-q8-is-split: subgroups of order 4 cyclic", List(Filtered(AllSubgroups(Q8), H -> Size(H)=4), IsCyclic));
# false-odd-analogue-of-q8: complements in H_p and semidirect, p=3,5
Pr("false-odd-analogue-of-q8: nonabelian p^3 with nontrivial normal complemented subgroup, p=3,5", List([3,5], p -> List(Filtered(AllSmallGroups(p^3), G -> not IsAbelian(G)),
   G -> ForAny(NormalSubgroups(G), N -> Size(N) > 1 and Size(N) < Size(G) and Length(Compls(G,N)) > 0))));
Pr("false-odd-analogue-of-q8: N={(0,b,c)} meets <X> trivially, p=3", Size(Intersection(Subgroup(Heis(3), [HM(0,1,0,3), HM(0,0,1,3)]), Group(HM(1,0,0,3)))));
# false-p-minus-1-modular: k=1..p-1 give isomorphic groups
Pr("false-p-minus-1-modular-groups: 49 mod 9", 49 mod 9);
Pr("false-p-minus-1-modular-groups: IdGroup of G_k, p=3,5,7", List([3,5,7], p -> List([1..p-1], k -> IdGroup(SDP(p, 1+k*p)))));
# false-omega-beyond-p^3: C3 wr C3 permutations s, t
s := (1,2,3);; t := (1,4,7)(2,5,8)(3,6,9);;
W33 := Group(s, t);;
Pr("false-omega-subgroup-beyond-order-p-cubed: |<s,t>|, IdGroup", [Size(W33), IdGroup(W33)]);
Pr("false-omega-subgroup-beyond-order-p-cubed: IdGroup(C3 wr C3)", IdGroup(WreathProduct(CyclicGroup(IsPermGroup,3), CyclicGroup(IsPermGroup,3))));
Pr("false-omega-subgroup-beyond-order-p-cubed: lesson's st (t first) = GAP t*s, order", [t*s, Order(t*s), Order(s*t)]);
Pr("false-omega-subgroup-beyond-order-p-cubed: images of 1 under successive t*s", List([0..9], k -> 1^((t*s)^k)));
Pr("false-omega-subgroup-beyond-order-p-cubed: nilpotency class of C3 wr C3", NilpotencyClassOfGroup(W33));
Pr("false-omega-subgroup-beyond-order-p-cubed: odd p-groups of order <81 where {g^p=e} not a subgroup",
   Filtered(Concatenation(List([3,9,27,5,25,7,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79], AllSmallGroups)),
     G -> Size(Subgroup(G, Filtered(Elements(G), g -> g^PrimeOf(G)=One(G)))) <> Number(G, g -> g^PrimeOf(G)=One(G))));
Pr("false-omega-subgroup-beyond-order-p-cubed: groups of order 81 where {g^3=e} not a subgroup", List(Filtered(AllSmallGroups(81),
     G -> Size(Subgroup(G, Filtered(Elements(G), g -> g^3=One(G)))) <> Number(G, g -> g^3=One(G))), IdGroup));
# c-p-squared-by-c-p-recognition: in SDP(p,1+p), x^a y^b (0<=a<p^2, 0<=b<p) are pairwise distinct
Pr("c-p-squared-by-c-p-recognition: [|x|, |y|, yxy^-1=x^(1+p), y not in <x>, normal form x^a y^b unique], p=2,3,5", List([2,3,5], function(p) local G, x, y; G := SDP(p,1+p);
   x := First(Elements(G), g -> Order(g)=p^2); y := First(Elements(G), g -> Order(g)=p and g*x*g^-1 = x^(1+p));
   return [Order(x), Order(y), y*x*y^-1 = x^(1+p), not y in Group(x), Size(Set(Cartesian([0..p^2-1],[0..p-1]), t -> x^t[1]*y^t[2])) = p^3]; end));
# Ex1
Pr("x.order-p-cubed.01 counts of orders 1,2,4,8", List(M8, G -> List([1,2,4,8], d -> Number(G, x -> Order(x)=d))));
# Ex2: order 125
Pr("x.order-p-cubed.02 order 125 [exp,|Z|,o5,o25,o125,s5,s25,classes]", List(Models(5), G -> [Exponent(G), Size(Centre(G)), Number(G,x->Order(x)=5),
   Number(G,x->Order(x)=25), Number(G,x->Order(x)=125), SubCount(G,5), SubCount(G,25), NrConjugacyClasses(G)]));
Pr("x.order-p-cubed.02 models are the 5 SmallGroups of 125", Set(List(Models(5), IdGroup)) = Set(List(AllSmallGroups(125), IdGroup)));
# Ex3(b) H2 element orders listed
Pr("x.order-p-cubed.03b orders in H2 by (a,b,c)", List(Elements(Heis(2)), m -> [HT(m), Order(m)]));
# Ex4
Pr("x.order-p-cubed.04a groups of order p^3 not a nontrivial semidirect product, p=2,3,5", List([2,3,5], p -> List(Filtered(AllSmallGroups(p^3),
   G -> not ForAny(NormalSubgroups(G), N -> Size(N) > 1 and Size(N) < Size(G) and Length(Compls(G,N)) > 0)), IdGroup)));
Pr("x.order-p-cubed.04b every group of order p^3 has abelian subgroup of index p, p=2,3,5,7", List([2,3,5,7], p -> ForAll(AllSmallGroups(p^3),
   G -> ForAny(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = p^2 and IsAbelian(Representative(c))))));
# Ex5
Pr("x.order-p-cubed.05 OrdStat C_{p^2}xC_p = semidirect, abelian?, p=3,5,7", List([3,5,7], p -> [OrdStat(SDP(p,1+p)) = OrdStat(AbelianGroup([p^2,p])), IsAbelian(SDP(p,1+p))]));
# Ex6: automorphisms of order p of C_{p^2}
Pr("x.order-p-cubed.06 units of order p mod p^2 = {1+kp}, p=3,5,7", List([3,5,7], p -> Set(Filtered([1..p^2-1], r -> Gcd(r,p)=1 and OrderMod(r,p^2)=p)) = Set(List([1..p-1], k -> 1+k*p))));
# Ex7: affine group A_p
AffA := function(p) local m, R; R := ZmodnZ(p^2);
  m := [[ (1+p)*One(R), Zero(R)], [Zero(R), One(R)]];
  return Group(m, [[One(R), One(R)], [Zero(R), One(R)]]); end;
Pr("x.order-p-cubed.07 |A_p|, IdGroup, Id(C_{p^2}x|C_p), p=2,3,5", List([2,3,5], p -> [Size(AffA(p)), IdGroup(AffA(p)), IdGroup(SDP(p,1+p))]));
AffFull := function(p) local R, gens; R := ZmodnZ(p^2);
  gens := List(Filtered([1..p^2-1], a -> Gcd(a,p)=1), a -> [[a*One(R), Zero(R)], [Zero(R), One(R)]]);
  Add(gens, [[One(R), One(R)], [Zero(R), One(R)]]); return Group(gens); end;
Pr("x.order-p-cubed.07c |Aff(Z/p^2)|, p^3(p-1), Sylow id, p=2,3,5", List([2,3,5], p -> [Size(AffFull(p)), p^3*(p-1), IdGroup(SylowSubgroup(AffFull(p), p))]));
Pr("x.order-p-cubed.07c Sylow of GL3(p) id vs H_p, p=2,3,5", List([2,3,5], p -> [IdGroup(SylowSubgroup(GL(3,p), p)), IdGroup(Heis(p))]));
Pr("x.order-p-cubed.07c |GL3(p)| = p^3(p^3-1)(p^2-1)(p-1), p=2,3,5", List([2,3,5], p -> Size(GL(3,p)) = p^3*(p^3-1)*(p^2-1)*(p-1)));
# Ex8: in D4, s and sr square to e, product order 4; K in Q8
Pr("x.order-p-cubed.08 D4: s, s*r involutions and their product has order 4", [Order(s4), Order(s4*r4), Order(s4*(s4*r4))]);
Pr("x.order-p-cubed.08 Q8: {x^2=e} size", Number(Q8, x -> x^2 = One(Q8)));
# Ex9 line H false for odd p: elements of order p^2 in C_{p^2}: count p^2-p
Pr("x.order-p-cubed.09 #generators of C_{p^2} p=2,3,5", List([2,3,5], p -> Number(CyclicGroup(p^2), x -> Order(x)=p^2)));
Pr("x.order-p-cubed.09 line I false: semidirect has elements of order p outside N=<x>, p=3,5", List([3,5], function(p) local G, x; G := SDP(p,1+p);
   x := G.1; return Number(G, g -> Order(g)=p and not g in Group(x)); end));
# Ex10
Pr("x.order-p-cubed.10 [#sub p, #sub p^2] for H_p, semidirect p=3,5,7; D4; Q8", [List([3,5,7], p -> [SubCount(Heis(p),p), SubCount(Heis(p),p^2), SubCount(SDP(p,1+p),p), SubCount(SDP(p,1+p),p^2)]),
   [SubCount(D4,2), SubCount(D4,4)], [SubCount(Q8,2), SubCount(Q8,4)]]);
# Ex11: groups of order p^3 with an element of order p^2 and >1 subgroup of order p
Pr("x.order-p-cubed.11 #sub of order p in such groups, p=2,3,5", List([2,3,5], p -> List(Filtered(AllSmallGroups(p^3), G -> ForAny(G, x -> Order(x)=p^2) and SubCount(G,p) > 1), G -> [IdGroup(G), SubCount(G,p)])));
# Ex12: least order of two non-isomorphic odd p-groups with same OrdStat
SameStatPairs := n -> Filtered(Combinations(List(AllSmallGroups(n), G -> [IdGroup(G), OrdStat(G)]), 2), c -> c[1][2] = c[2][2]);
Pr("x.order-p-cubed.12 odd prime-power orders <= 27 with a same-statistics pair", Filtered([3,5,7,9,11,13,17,19,23,25,27], n -> Length(SameStatPairs(n)) > 0));
Pr("x.order-p-cubed.12 pairs at 27", List(SameStatPairs(27), c -> [c[1][1], c[2][1]]));
# Ex13: Aut orders
Pr("x.order-p-cubed.13 |Aut| C_{p^3}, C_{p^2}xC_p, C_p^3 vs formulas, p=2,3,5", List([2,3,5], p -> [
   [Size(AutomorphismGroup(CyclicGroup(p^3))), p^2*(p-1)],
   [Size(AutomorphismGroup(AbelianGroup([p^2,p]))), p^3*(p-1)^2],
   [Size(AutomorphismGroup(ElementaryAbelianGroup(p^3))), (p^3-1)*(p^3-p)*(p^3-p^2)]]));
Pr("x.order-p-cubed.13 Aut(C4xC2) id (D4=[8,3])", IdGroup(AutomorphismGroup(AbelianGroup([4,2]))));
# Ex14: shear action of X on N={(0,b,c)}: X (0,b,c) X^-1
Pr("x.order-p-cubed.14 X(0,b,c)X^-1 for p=3 (b,c)->", List(Tuples([0..2],2), bc -> [bc, HT(HM(1,0,0,3)*HM(0,bc[1],bc[2],3)*HM(1,0,0,3)^-1)]));
Pr("x.order-p-cubed.14 N iso C_p x C_p, p=2,3", List([2,3], p -> IdGroup(Subgroup(Heis(p), [HM(0,1,0,p), HM(0,0,1,p)]))));
# Ex15(c): 1+r for p=2; sum 1+r+..+r^{p-1} mod p^2 for odd p
Pr("x.order-p-cubed.15c 1+r for p=2 mod 4; sum mod p^2 p=3,5,7", [ (1+3) mod 4, List([3,5,7], p -> Sum([0..p-1], i -> (1+p)^i) mod p^2)]);
# Ex16(a): order of subgroup generated by elements of order p; (c) generated by two elements of order p
GenOrdP := G -> Size(Subgroup(G, Filtered(Elements(G), x -> Order(x)=PrimeOf(G))));
Pr("x.order-p-cubed.16a p=3,5: |<order-p elements>| in the 5 models", List([3,5], p -> List(Models(p), GenOrdP)));
Pr("x.order-p-cubed.16a p=2", List(M8, GenOrdP));
Pr("x.order-p-cubed.16b all proper subgroups abelian, p^3, p=2,3,5", List([2,3,5], p -> ForAll(AllSmallGroups(p^3), G -> ForAll(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = Size(G) or IsAbelian(Representative(c))))));
TwoOrdP := function(G) local p, E; p := PrimeOf(G); E := Filtered(Elements(G), x -> Order(x)=p);
  return ForAny(E, u -> ForAny(E, v -> Size(Subgroup(G,[u,v])) = Size(G))); end;
Pr("x.order-p-cubed.16c groups of order p^3 generated by two elements of order p, p=2,3,5", List([2,3,5], p -> List(Filtered(AllSmallGroups(p^3), TwoOrdP), IdGroup)));
Pr("x.order-p-cubed.16d M16 three subgroups of order 8 abelian; C_pxH_p has nonabelian proper subgroup",
   [List(Filtered(AllSubgroups(SmallGroup(16,6)), H -> Size(H)=8), IsAbelian), IdGroup(SmallGroup(16,6))]);
# Ex17: |Aut(H_p)|
Pr("x.order-p-cubed.17 |Aut(H_p)| vs p^2(p^2-1)(p^2-p), p=2,3,5", List([2,3,5], p -> [Size(AutomorphismGroup(Heis(p))), p^2*(p^2-1)*(p^2-p)]));
Pr("x.order-p-cubed.17 non-commuting ordered pairs in H_p, p=2,3", List([2,3], p -> Number(Tuples(Elements(Heis(p)),2), t -> t[1]*t[2] <> t[2]*t[1])));
Pr("x.order-p-cubed.17 D4: pairs (u,v) both of order 2 with uv of order 4", Number(Tuples(Elements(D4),2), t -> Order(t[1])=2 and Order(t[2])=2 and Order(t[1]*t[2])=4));
# Ex18: in D4 and Q8, b^2 in {e, a^2} for b outside <a>
Pr("x.order-p-cubed.18 b^2 for b outside <a> in D4, Q8", List([D4,Q8], G -> (function() local a; a := First(Elements(G), x->Order(x)=4);
   return Set(List(Filtered(Elements(G), b -> not b in Group(a)), b -> Position([One(G), a, a^2, a^3], b^2))); end)()));

Print("#runtime (ms of CPU) after L10: ", Runtime(), "\n");
