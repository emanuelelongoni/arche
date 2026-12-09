# classification.g -- GAP 4.12 checks of the concrete claims in lessons/groups/classification/*.md
# Run from lessons/audit/cas:  timeout 900 gap -q classification.g < /dev/null   (about 2-3 minutes)
# Each line prints a unit id (shortened: "Ex n" = x.grp.classification.<lesson-slug>.n, other ids drop
# the prefix grp.classification.) and the value GAP computed. Compare the values with the lesson text;
# classification-findings.md records the comparison.
# Conventions (README.md): lesson D_n has order 2n = DihedralGroup(2*n); Dic_n has order 4n =
# DicyclicGroup(4*n). Permutations: the lesson composes right to left, GAP left to right, so the
# lesson's b a b^-1 is GAP's a^b. In fp and pc groups the lesson's product xy is GAP's x*y.
# Affine maps x -> u x + c of Z/q are permutations of the points 1..q (lesson point x = GAP point x+1).
# Sweeps over AllSmallGroups are evidence, not proof; each prints its range.
SizeScreen([4000, 40]);
P := function(arg) CallFuncList(Print, arg); Print("\n"); end;
OS := G -> Collected(List(AsList(G), Order));           # order statistics
NSub := function(G, n) return Sum(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = n), Size); end;
NCycSub := function(G, n) return Sum(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = n and IsCyclic(Representative(c))), Size); end;
NElt := function(G, d) return Number(AsList(G), x -> Order(x) = d); end;
CycCount := G -> Sum(Filtered(ConjugacyClassesSubgroups(G), c -> IsCyclic(Representative(c))), Size);
SD := StructureDescription;
Id := IdGroup;
C := CyclicGroup; D := n -> DihedralGroup(2*n); Q8 := QuaternionGroup(8); V4 := ElementaryAbelianGroup(4);
DP := function(arg) return CallFuncList(DirectProduct, arg); end;
Dic := n -> DicyclicGroup(4*n);
A4 := AlternatingGroup(4); S3 := SymmetricGroup(3); S4 := SymmetricGroup(4);
FPG := function(gens, rels) local F, f; F := FreeGroup(gens); f := GeneratorsOfGroup(F);
  return F / List(rels, r -> r(f)); end;
ClassEq := G -> SortedList(List(ConjugacyClasses(G), Size));
Pairs := L -> List(Combinations([1..Length(L)], 2), p -> [L[p[1]], L[p[2]]]);
IfE := function(c, x, y) if c then return x; fi; return y; end;
P("\n### 01-what-classifying-means.md");
G := C(6); H := DP(C(2), C(3)); P("pair case1: C6 vs C2xC3 IdGroups ", Id(G), " ", Id(H));
P("pair case2: #{x^2=e} C4 ", Number(AsList(C(4)), x -> x^2 = One(x)), " V4 ", Number(AsList(V4), x -> x^2 = One(x)));
P("pair details: #{x^2=e} C9 ", Number(AsList(C(9)), x->x^2=One(x)), " C3xC3 ", Number(AsList(DP(C(3),C(3))), x->x^2=One(x)), "; max elt order C9 ", Maximum(List(AsList(C(9)),Order)), " C3xC3 ", Maximum(List(AsList(DP(C(3),C(3))),Order)));
for pr in [["C6", C(6)], ["S3", S3], ["C4xC2", DP(C(4),C(2))], ["D4", D(4)]] do
  G := pr[2];
  P("eg-invariant-table ", pr[1], ": order ", Size(G), " abelian ", IsAbelian(G), " eltorders ", OS(G),
    " subgroups of order 2,3,4: ", List([2,3,4], n -> NSub(G,n)), " cyclic subgroups of order 4: ", NCycSub(G,4), " |Z| ", Size(Centre(G)));
od;
G := D(6);
P("eg-a4-not-d6: D6 subgroups of order 6 ", NSub(G,6), " of which cyclic ", NCycSub(G,6), "; A4 subgroups of order 6 ", NSub(A4,6),
  "; elts of order 6 in D6 ", NElt(G,6), " in A4 ", NElt(A4,6), "; |Z(D6)| ", Size(Centre(G)), " |Z(A4)| ", Size(Centre(A4)));
P("eg-a4-not-d6 Proof A: #{g^2 : g in A4} ", Size(Set(List(AsList(A4), g -> g^2))));
P("false-same-order-isomorphic: NrSmallGroups 1..4 ", List([1..4], NrSmallGroups), "; C4 has elt of order 4 ", NElt(C(4),4)>0, " V4 ", NElt(V4,4)>0);
P("false-agreeing-invariants: D4 |Z| ", Size(Centre(D(4))), " invol ", NElt(D(4),2), "; Q8 |Z| ", Size(Centre(Q8)), " invol ", NElt(Q8,2));
# smallest order of two non-isomorphic non-abelian groups with equal |Z|
P("false-agreeing-invariants sweep: orders n<=8 with two nonabelian groups having the same |Z|: ",
  Filtered([1..8], n -> ForAny(Pairs(Filtered(AllSmallGroups(n), g -> not IsAbelian(g))), p -> Size(Centre(p[1])) = Size(Centre(p[2])))));
L8 := [["C8",C(8)],["C4xC2",DP(C(4),C(2))],["C2^3",ElementaryAbelianGroup(8)],["D4",D(4)],["Q8",Q8]];
P("false-involutions-complete-on-order-8: #elts of order 2: ", List(L8, p -> [p[1], NElt(p[2],2)]),
  "; order-4 elements C8 ", NElt(C(8),4), " Q8 ", NElt(Q8,4));
P("false-involutions: IdGroups of the five ", List(L8, p -> Id(p[2])), " NrSmallGroups(8) ", NrSmallGroups(8));
G := DP(C(4),C(4)); H := DP(C(2),Q8);
P("false-order-statistics-complete: C4xC4 ", OS(G), " C2xQ8 ", OS(H), " abelian ", IsAbelian(G), IsAbelian(H));
P("false-order-statistics-complete sweep: orders n<=15 where two groups share order statistics: ",
  Filtered([1..15], n -> Length(Set(List(AllSmallGroups(n), OS))) < NrSmallGroups(n)));
P("eg-census-of-small-groups: NrSmallGroups(1..49) ", List([1..49], NrSmallGroups));
P("eg-census: sum n<=15 ", Sum([1..15], NrSmallGroups), " sum n<=31 ", Sum([1..31], NrSmallGroups));
P("eg-census: orders <=49 divisible by 16 ", Filtered([1..49], n -> n mod 16 = 0), " with counts ", List(Filtered([1..49], n -> n mod 16 = 0), NrSmallGroups));
P("eg-census: NrSmallGroups(1024) in this GAP ", NrSmallGroups(1024), " (library-reported number; GAP 4.12 SmallGrp carries the corrected count)");
P("eg-census arithmetic: 49910529484-49487365422 = ", 49910529484-49487365422, "; 49910531351-49487367289 = ", 49910531351-49487367289,
  "; 49487367289-49487365422 = ", 49487367289-49487365422, "; 49910531351-49910529484 = ", 49910531351-49910529484,
  "; share of 1024: ", Float(49487367289/49910531351), " / ", Float(49487365422/49910529484));
P("eg-census: orders <=2000 whose groups this GAP's SmallGrp cannot count: 512, 768 and many above 1000 (not checked)");
P("Ex 1: C4xC4 ", OS(DP(C(4),C(4))), " C2xC8 ", OS(DP(C(2),C(8))), " C16 ", OS(C(16)), " IdGroups ", List([DP(C(4),C(4)),DP(C(2),C(8)),C(16)], Id));
G := DP(S3, C(2));
P("Ex 4: S3xC2 |Z| ", Size(Centre(G)), " #sub order 6 ", NSub(G,6), " #elts order 6 ", NElt(G,6), "; A4 |Z| ", Size(Centre(A4)), " #sub6 ", NSub(A4,6), " #elt6 ", NElt(A4,6));
P("Ex 5/8: S3xC2 IdGroup ", Id(G), " D6 IdGroup ", Id(D(6)), "; invol S3xC2 ", NElt(G,2), " D6 ", NElt(D(6),2), "; |Z(D6)| ", Size(Centre(D(6))));
P("Ex 3(e): #homs to C2 (= 1 + #subgroups of index 2): C4 ", 1+NSub(C(4),2), " V4 ", 1+NSub(V4,2));
G := C(6); P("Ex 3(b): Z/6 generated by {2,3}: ", Size(Subgroup(G, [G.1^2, G.1^3])) = 6);
# Ex 11: smallest order with two non-iso groups, same #involutions, same |Z|
P("Ex 11 sweep n<=9: orders with a pair of non-iso groups with equal #invol and |Z|: ",
  Filtered([1..9], n -> ForAny(Pairs(AllSmallGroups(n)), p -> NElt(p[1],2) = NElt(p[2],2) and Size(Centre(p[1])) = Size(Centre(p[2])))));
P("Ex 11: C8 vs Q8 |Z| ", Size(Centre(C(8))), " ", Size(Centre(Q8)));
P("Ex 11 where-else sweep n<=16: orders with a pair with equal order statistics and equal |Z|: ",
  Filtered([1..16], n -> ForAny(Pairs(AllSmallGroups(n)), p -> OS(p[1]) = OS(p[2]) and Size(Centre(p[1])) = Size(Centre(p[2])))));
C4C4 := FPG(["a","b"], [f -> f[1]^4, f -> f[2]^4, f -> f[2]*f[1]*f[2]^-1*f[1]]);
Mod16 := FPG(["a","b"], [f -> f[1]^8, f -> f[2]^2, f -> f[2]*f[1]*f[2]^-1*f[1]^-5]);
P("Ex 11/12: |Z(C2xQ8)| ", Size(Centre(DP(C(2),Q8))), " |Z(C4xC4)| 16; C4:C4 (fp) IdGroup ", Id(C4C4), " |Z| ", Size(Centre(C4C4)), " OS ", OS(C4C4));
P("Ex 12: modular group (fp) IdGroup ", Id(Mod16), " OS ", OS(Mod16), " C8xC2 OS ", OS(DP(C(8),C(2))));
cls := List(Set(List(AllSmallGroups(16), OS)), o -> Filtered(AllSmallGroups(16), g -> OS(g) = o));
P("Ex 12: classes of order-16 groups with >=2 members sharing order statistics: ",
  List(Filtered(cls, c -> Length(c) > 1), c -> [OS(c[1]), List(c, g -> [Id(g)[2], SD(g)])]));
P("Ex 12: number of pairs ", Sum(cls, c -> Binomial(Length(c), 2)));
pauli := Group([[0,1],[1,0]]*One(Rationals), [[0,-E(4)],[E(4),0]], [[1,0],[0,-1]]);
P("Ex 12: Pauli group order ", Size(pauli), " IdGroup ", Id(pauli), " OS ", OS(pauli));
P("Ex 12: subgroups of order 8: C2xQ8 ", NSub(DP(C(2),Q8),8), " C4:C4 ", NSub(C4C4,8));
P("Ex 13(a) sweep: abelian groups of order <=100, any two of the same order with equal order statistics? ",
  ForAny([1..100], n -> Length(Set(List(Filtered(AllSmallGroups(n), IsAbelian), OS))) < Number(AllSmallGroups(n), IsAbelian)));
ab16 := [C(16), DP(C(8),C(2)), DP(C(4),C(4)), DP(C(4),C(2),C(2)), ElementaryAbelianGroup(16)];
P("Ex 13: (N2,N4) for C16, C8xC2, C4xC4, C4xC2xC2, C2^4: ", List(ab16, g -> [Number(AsList(g), x -> x^2 = One(x)), Number(AsList(g), x -> x^4 = One(x))]));
P("Ex 16(a): c(C_n), n=1..12: ", List([1..12], n -> CycCount(C(n))));
P("Ex 16(b): c on C8, C4xC2, C2^3, D4, Q8: ", List(L8, p -> CycCount(p[2])));
L12 := [["C12",C(12)],["C6xC2",DP(C(6),C(2))],["A4",A4],["D6",D(6)],["Dic3",Dic(3)]];
P("Ex 16(d): c on C12, C6xC2, A4, D6, Dic3: ", List(L12, p -> CycCount(p[2])), "; OS C6xC2 ", OS(L12[2][2]), " A4 ", OS(A4), " Dic3 ", OS(Dic(3)));
P("Ex 16(c) sweep n<=60: c(G) = sum N_d/phi(d) for all groups: ", ForAll([1..60], n -> ForAll(AllSmallGroups(n), g -> CycCount(g) = Sum(OS(g), x -> x[2]/Phi(x[1])))));
G := FPG(["a","b","c"], [f->f[1]^2, f->f[2]^2, f->Comm(f[1],f[2]), f->f[3]^4, f->f[3]*f[1]*f[3]^-1*f[2]^-1, f->f[3]*f[2]*f[3]^-1*f[1]^-1]);
P("Ex 12: (C2xC2):C4, generator swapping the two C2 generators: order ", Size(G), " IdGroup ", Id(G), " OS ", OS(G));
P("\n### 02-orders-up-to-7.md");
P("pair-c6-and-s3: element orders C6 ", OS(C(6)), " S3 ", OS(S3), "; lesson (12)(123)(12) = GAP (1,2,3)^(1,2) = ", (1,2,3)^(1,2),
  "; same for (13),(23): ", List([(1,3),(2,3)], s -> (1,2,3)^s));
# largest-order dichotomy sweeps
ok3 := true; ok2 := true; first := fail;
for n in [2..100] do for g in AllSmallGroups(n) do
  m := Maximum(List(AsList(g), Order));
  if m = 2 and not (IsAbelian(g) and IsPrimePowerInt(n) and n mod 2 = 0) then ok2 := false; fi;
  for a in Filtered(AsList(g), x -> Order(x) = n/2) do
    A := Subgroup(g, [a]);
    if not IsNormal(g, A) or not ForAll(Difference(AsList(g), AsList(A)), b -> b^2 in A and ForAny([0..n/2-1], t -> b*a*b^-1 = a^t and (t^2 - 1) mod (n/2) = 0)) then ok3 := false; fi;
  od;
  if first = fail and m <> n and m <> 2 and n <> 2*m then first := [n, IdGroup(g), SD(g)]; fi;
od; od;
P("largest-order-dichotomy sweep orders 2..100: part 2 holds ", ok2, "; part 3 holds for every element of order |G|/2 ", ok3, "; smallest group where no part applies ", first);
P("largest-order-dichotomy: m for A4 ", Maximum(List(AsList(A4), Order)), "; m for the five groups of order 8 ", List(AllSmallGroups(8), g -> Maximum(List(AsList(g), Order))));
P("order-4/order-6/order-up-to-7: NrSmallGroups(1..7) ", List([1..7], NrSmallGroups), " SD ", List([1..7], n -> List(AllSmallGroups(n), SD)));
P("order-6: nonabelian group of order 6: for a of order 3, b outside: b^2=e and bab^-1=a^-1 for all such pairs: ",
  ForAll(Filtered(AsList(S3), x -> Order(x) = 3), a -> ForAll(Difference(AsList(S3), AsList(Subgroup(S3,[a]))), b -> b^2 = One(b) and b*a*b^-1 = a^-1)));
nine := [TrivialGroup(), C(2), C(3), C(4), V4, C(5), C(6), S3, C(7)];
P("eg-nine-groups-table: element orders ", List(nine, OS), "; centre orders ", List(nine, g -> Size(Centre(g))));
U := n -> Units(ZmodnZ(n));
P("eg-nine-groups-table units: (Z/n)^x for n=2,3,5,8,7: ", List([2,3,5,8,7], n -> [n, Size(U(n)), IdGroup(Group(GeneratorsOfGroup(U(n))))]));
P("eg-nine-groups-table perms: <(1,2)(3,4,5)> order ", Order((1,2)(3,4,5)), "; V4 perms subgroup ", IdGroup(Group((1,2)(3,4),(1,3)(2,4))),
  "; S4 has an element of order 6: ", ForAny(AsList(S4), x -> Order(x) = 6), "; S5 has one: ", ForAny(AsList(SymmetricGroup(5)), x -> Order(x) = 6));
P("eg-nine-groups-table: phi(n) in {3,5,7} for some n<=10000? ", ForAny([1..10000], n -> Phi(n) in [3,5,7]), "; phi(n)=1 exactly for n in ", Filtered([1..10000], n -> Phi(n) = 1));
P("false-proper-subgroups-cyclic: V4 proper subgroups all cyclic ", ForAll(Filtered(AllSubgroups(V4), H -> Size(H) < 4), IsCyclic), " V4 cyclic ", IsCyclic(V4),
  "; S3 same ", ForAll(Filtered(AllSubgroups(S3), H -> Size(H) < 6), IsCyclic), IsCyclic(S3));
P("false-proper-subgroups-abelian: smallest nonabelian group with all proper subgroups abelian, sweep n<=12 (IdGroup): ", IdGroup(
  First(Concatenation(List([1..12], AllSmallGroups)), g -> not IsAbelian(g) and ForAll(Filtered(AllSubgroups(g), H -> Size(H) < Size(g)), IsAbelian))));
x := (1,2); y := (1,2,3);
P("false-coprime-orders-commute: lesson xy = GAP y*x = ", y*x, " order ", Order(y*x), "; lesson yx = GAP x*y = ", x*y);
P("false-order-pq-cyclic: S3 cyclic ", IsCyclic(S3), "; groups of order 15: ", NrSmallGroups(15));
G := DP(C(4), C(2));
P("false-index-two-cyclic-means-dihedral: C4xC2 max order ", Maximum(List(AsList(G), Order)), " IdGroup ", Id(G), " vs D4 ", Id(D(4)), "; Q8 max order ", Maximum(List(AsList(Q8), Order)), " invol Q8 ", NElt(Q8,2), " D4 ", NElt(D(4),2));
G := Q8; i := G.1; j := G.2;
P("false-index-two: in Q8 with a,b of order 4 generating: bab^-1 = a^-1 ", j*i*j^-1 = i^-1, " b^2 = a^2 ", j^2 = i^2, " Order(i),Order(j) ", Order(i), Order(j));
GL22 := GL(2, 2);
P("Ex 1: units mod 5,7,8,9,12: ", List([5,7,8,9,12], n -> [n, IdGroup(Group(GeneratorsOfGroup(U(n))))]), "; GL(2,2) ", IdGroup(GL22),
  "  [C4=[4,1], V4=[4,2], C6=[6,2], S3=[6,1]]");
P("Ex 2: element-order multisets in groups of order 4: ", List(AllSmallGroups(4), g -> SortedList(List(AsList(g), Order))));
P("Ex 3(b),(c): # subgroups of order 3 and 2 in groups of order 6 ", List(AllSmallGroups(6), g -> [SD(g), NSub(g,3), NSub(g,2)]));
P("Ex 3(a): noncyclic groups of order <8: ", List(Filtered(Concatenation(List([1..7], AllSmallGroups)), g -> not IsCyclic(g)), SD));
P("Ex 3(d) sweep n<=100: every nonabelian group has an element of order >2 outside the centre: ",
  ForAll([1..100], n -> ForAll(Filtered(AllSmallGroups(n), g -> not IsAbelian(g)), g -> ForAny(AsList(g), x -> Order(x) > 2 and not x in Centre(g)))));
# Ex 7: table, elements e,a,b,c,d,f = 1..6
T := [[1,2,3,4,5,6],[2,3,1,5,6,4],[3,1,2,6,4,5],[4,6,5,1,3,2],[5,4,6,2,1,3],[6,5,4,3,2,1]];
assoc := ForAll([1..6], x -> ForAll([1..6], y -> ForAll([1..6], z -> T[T[x][y]][z] = T[x][T[y][z]])));
Greg := Group(List([1..6], x -> PermList(List([1..6], y -> T[y][x]))));   # right regular representation
P("Ex 7: table associative ", assoc, " latin ", ForAll(T, r -> Set(r) = [1..6]) and ForAll([1..6], c -> Set(List(T, r -> r[c])) = [1..6]),
  "; given entries aa=b ", T[2][2] = 3, " cc=e ", T[4][4] = 1, " ac=d ", T[2][4] = 5, " ca=f ", T[4][2] = 6, "; group IdGroup ", IdGroup(Greg), " (S3 = [6,1])");
# uniqueness of the completion: all group tables on 6 symbols with these entries
P("Ex 8: involutions in groups of order 6 ", List(AllSmallGroups(6), g -> [SD(g), NElt(g,2)]));
P("Ex 11: number of subgroups, groups of order <=7: ", List([1..7], n -> List(AllSmallGroups(n), g -> [SD(g), Length(AllSubgroups(g))])));
P("Ex 13(a): orders n<=7 with a group generated by two involutions: ", Filtered([1..7], n -> ForAny(AllSmallGroups(n), g ->
  ForAny(Filtered(AsList(g), x -> Order(x) = 2), s -> ForAny(Filtered(AsList(g), x -> Order(x) = 2), t -> Size(Subgroup(g, [s,t])) = n)))));
P("Ex 13(b): S3, lesson st = (12)(23) = GAP (2,3)*(1,2) = ", (2,3)*(1,2), " order ", Order((2,3)*(1,2)));
ok := true;
for n in [2..60] do for g in AllSmallGroups(n) do
  inv := Filtered(AsList(g), x -> Order(x) = 2);
  for s in inv do for t in inv do if s <> t and Size(Subgroup(g,[s,t])) = n then
    k := Order(s*t); if n <> 2*k or (k > 2 and IdGroup(g) <> IdGroup(D(k))) or (k = 2 and IdGroup(g) <> [4,2]) then ok := false; fi; fi; od; od;
od; od;
P("Ex 13(c) sweep orders 2..60: group generated by two distinct involutions s,t has order 2|st| and is dihedral: ", ok);
P("Ex 14: sum (n-1)!/|Aut G| for n=4,5,6: ", List([4,5,6], n -> Sum(AllSmallGroups(n), g -> Factorial(n-1)/Size(AutomorphismGroup(g)))),
  "; |Aut| C4,V4,C5,C6,S3 ", List([C(4),V4,C(5),C(6),S3], g -> Size(AutomorphismGroup(g))), "; without fixing e, n=4: ", Sum(AllSmallGroups(4), g -> Factorial(4)/Size(AutomorphismGroup(g))));
P("\n### 03-order-8.md");
r := (1,2,3,4); s := (2,4); D4p := Group(r, s);
P("pair-d4-and-q8: |<r,s>| ", Size(D4p), "; lesson s r s^-1 = GAP r^s = ", r^s, " = r^3 ", r^s = r^3, "; squares of r^i s (lesson product = GAP s*r^i): ", List([0..3], i -> (s*r^i)^2));
G := Q8; ims := Filtered(AsList(G), x -> Order(x) = 4);
P("pair: Q8 elements outside <i> all square to i^2: ", ForAll(Difference(AsList(G), AsList(Subgroup(G,[G.1]))), b -> b^2 = G.1^2), " jij^-1=i^-1 ", G.2*G.1*G.2^-1 = G.1^-1);
P("order-8: NrSmallGroups(8) ", NrSmallGroups(8), " SD ", List(AllSmallGroups(8), SD), " abelian ", List(AllSmallGroups(8), IsAbelian));
ok := true;
for g in Filtered(AllSmallGroups(8), x -> not IsAbelian(x)) do
  for a in Filtered(AsList(g), x -> Order(x) = 4) do A := Subgroup(g,[a]); out := Difference(AsList(g), AsList(A));
    if not (IsNormal(g,A) and ForAll(out, b -> b*a*b^-1 = a^-1) and Length(Set(List(out, b -> b^2))) = 1 and out[1]^2 in [One(a), a^2]) then ok := false; fi;
    sq := out[1]^2; if (sq = One(a) and IdGroup(g) <> [8,3]) or (sq = a^2 and IdGroup(g) <> [8,4]) then ok := false; fi;
  od; od;
P("nonabelian-order-8 parts 1-3, both nonabelian groups, every a of order 4: ", ok);
P("eg-order-8-case-tree: largest element order m for the five groups ", List(AllSmallGroups(8), g -> [SD(g), Maximum(List(AsList(g), Order))]));
G := AbelianGroup([4,2]); a := G.1; b := G.2;
P("eg-order-8-case-tree: C4xC2, a=(1,0), squares of a^i b, i=0..3: ", List([0..3], i -> (a^i*b)^2 = a^2), " (true = a^2, false = e)");
L8 := [C(8), DP(C(4),C(2)), ElementaryAbelianGroup(8), D(4), Q8];
for g in L8 do
  P("eg-order-8-invariant-table ", SD(g), ": abelian ", IsAbelian(g), " exponent ", Exponent(g), " #ord2,4,8 ", List([2,4,8], d -> NElt(g,d)),
    " |Z| ", Size(Centre(g)), " #classes ", Length(ConjugacyClasses(g)), " class eq ", ClassEq(g), " #sub2 ", NSub(g,2),
    " #sub4 cyclic,V4 ", [NCycSub(g,4), NSub(g,4) - NCycSub(g,4)], " #all subgroups ", Length(AllSubgroups(g)), " #normal ", Length(NormalSubgroups(g)));
od;
P("eg-order-8-in-nature: units mod 16 ", IdGroup(Group(GeneratorsOfGroup(Units(ZmodnZ(16))))), "; powers of 3 mod 16 ", List([1..4], k -> 3^k mod 16));
Xm := [[0,1],[2,0]]*Z(3)^0; Ym := [[1,1],[1,2]]*Z(3)^0;
Hq := Group(Xm, Ym);
P("eg-order-8-in-nature: Xm,Ym in SL2(F3): det ", [DeterminantMat(Xm), DeterminantMat(Ym)], " Xm^2=Ym^2=-1 ", Xm^2 = -One(Xm) and Ym^2 = -One(Xm), " YXY^-1=Xm^-1 ", Ym*Xm*Ym^-1 = Xm^-1,
  " XY = [[1,2],[2,2]] ", Xm*Ym = [[1,2],[2,2]]*Z(3)^0, " |<Xm,Ym>| ", Size(Hq), " IdGroup ", IdGroup(Hq), "; elements of 2-power order in SL(2,3): ", Number(AsList(SL(2,3)), x -> IsPrimePowerInt(Order(x)) and Order(x) mod 2 = 0) + 1);
P("false-normal-subgroups-force-abelian: Q8 all subgroups normal ", Length(AllSubgroups(Q8)) = Length(NormalSubgroups(Q8)), " #subgroups ", Length(AllSubgroups(Q8)),
  "; smallest nonabelian Dedekind group, sweep n<=16 (IdGroup): ", IdGroup(First(Concatenation(List([1..16], AllSmallGroups)), g -> not IsAbelian(g) and Length(AllSubgroups(g)) = Length(NormalSubgroups(g)))));
P("false-normal-subgroups: nonabelian Dedekind groups of order 16: ", List(Filtered(AllSmallGroups(16), g -> not IsAbelian(g) and Length(AllSubgroups(g)) = Length(NormalSubgroups(g))), g -> [IdGroup(g), SD(g)]));
P("false-unique-involution-cyclic: groups of order 8 with one involution ", List(Filtered(AllSmallGroups(8), g -> NElt(g,2) = 1), SD));
HasCompl4 := g -> ForAny(Filtered(AllSubgroups(g), H -> Size(H) = 4), N -> ForAny(Filtered(AllSubgroups(g), H -> Size(H) = 2), H -> Size(Intersection(N,H)) = 1));
Dd := D(4); P("false-order-8-split: Q8 has a subgroup of order 4 with a complement of order 2: ", HasCompl4(Q8), "; D4 has one: ", HasCompl4(Dd));
G := FPG(["a","b"], [f -> f[1]^4, f -> f[2]*f[1]*f[2]^-1*f[1]^-3, f -> f[2]^2*f[1]^-1]);
P("false-b-squared-is-a: <a,b | a^4, bab^-1=a^3, b^2=a> has order ", Size(G), " IdGroup ", IdGroup(G));
G := FPG(["a","b"], [f -> f[1]^4, f -> f[2]*f[1]*f[2]^-1*f[1]^-3, f -> f[2]^2*f[1]^-3]);
P("false-b-squared-is-a: with b^2=a^3: order ", Size(G));
# the rule a^i b^j * a^k b^l = a^(i+(-1)^j k + j l) b^((j+l) mod 2) on pairs (i,j)
mul := function(x, y) return [(x[1] + (-1)^x[2]*y[1] + x[2]*y[2]) mod 4, (x[2]+y[2]) mod 2]; end;
bb := [0,1];
P("false-b-squared-is-a: rule gives (bb)b = ", mul(mul(bb,bb),bb), " b(bb) = ", mul(bb,mul(bb,bb)), " (as [i,j] for a^i b^j)");
P("false-every-order-4-element-inverted: C4xC2 abelian ", IsAbelian(DP(C(4),C(2))), "; C2^3 elements of order 4 ", NElt(ElementaryAbelianGroup(8),4));
U := n -> Group(GeneratorsOfGroup(Units(ZmodnZ(n))));
F9 := GF(9);
P("Ex 1: units mod 15,20,24 ", List([15,20,24], n -> IdGroup(U(n))), "; <(1,2,3,4),(1,3)> order ", Size(Group((1,2,3,4),(1,3))), " IdGroup ", IdGroup(Group((1,2,3,4),(1,3))),
  "; UT(3,2) ", IdGroup(Group([[1,1,0],[0,1,0],[0,0,1]]*Z(2), [[1,0,0],[0,1,1],[0,0,1]]*Z(2))), "; F9^* cyclic ", IsCyclic(Group(PrimitiveRoot(F9))), " order ", Size(F9)-1,
  "   [C8=[8,1], C4xC2=[8,2], D4=[8,3], Q8=[8,4], C2^3=[8,5]]");
P("Ex 2(a) #ord4 C4xC2 ", NElt(DP(C(4),C(2)),4), " D4 ", NElt(D(4),4), "; (b) invol D4 ", NElt(D(4),2), " C2^3 ", NElt(ElementaryAbelianGroup(8),2),
  "; (c) groups of order 8 that are nontrivial direct products ", List(Filtered(AllSmallGroups(8), g -> Length(DirectFactorsOfGroup(g)) > 1), SD),
  "; (d) has normal C4 ", List(AllSmallGroups(8), g -> [SD(g), ForAny(NormalSubgroups(g), N -> Size(N) = 4 and IsCyclic(N))]),
  "; (e) has normal subgroup of order 4 ", ForAll(AllSmallGroups(8), g -> ForAny(NormalSubgroups(g), N -> Size(N) = 4)));
P("Ex 3: involution counts -> groups of order 8 ", List(AllSmallGroups(8), g -> [NElt(g,2), SD(g), IsAbelian(g)]));
Dd := D(4); P("Ex 6: generated by involutions D4 ", Size(Subgroup(Dd, Filtered(AsList(Dd), x -> Order(x)=2))) = 8, " Q8 ", Size(Subgroup(Q8, Filtered(AsList(Q8), x -> Order(x)=2))),
  "; G/Z(G) D4 ", IdGroup(Dd/Centre(Dd)), " Q8 ", IdGroup(Q8/Centre(Q8)), "; set of squares = centre: D4 ", Set(List(AsList(Dd), x->x^2)) = AsSSortedList(Centre(Dd)),
  " Q8 ", Set(List(AsList(Q8), x->x^2)) = AsSSortedList(Centre(Q8)), "; D4 embeds in S4 ", ForAny(ConjugacyClassesSubgroups(S4), c -> Size(Representative(c)) = 8 and IdGroup(Representative(c)) = [8,3]),
  " Q8 embeds in S4 ", ForAny(ConjugacyClassesSubgroups(S4), c -> Size(Representative(c)) = 8 and IdGroup(Representative(c)) = [8,4]));
P("Ex 7: (a) ", IdGroup(Group((1,2,3,4)(5,6,7,8), (1,5,3,7)(2,8,4,6))), " (b) ", IdGroup(Group((1,2,3,4)(5,6,7,8), (1,5)(2,8)(3,7)(4,6))),
  " (c) ", IdGroup(Group((1,2,3,4)(5,6), (5,6)(7,8))), " (d) ", IdGroup(Group((1,2)(3,4), (1,3)(2,4), (5,6))), "   [D4=[8,3], Q8=[8,4]]");
P("Ex 8: Q8: any normal N, subgroup H with N cap H = 1, NH = G, 1<N<G: ", ForAny(NormalSubgroups(Q8), N -> Size(N) > 1 and Size(N) < 8 and ForAny(AllSubgroups(Q8), H -> Size(Intersection(N,H)) = 1 and Size(N)*Size(H) = 8)));
P("Ex 9: |Aut(Q8)| ", Size(AutomorphismGroup(Q8)), " |Aut(D4)| ", Size(AutomorphismGroup(D(4))));
P("Ex 10: smallest n with Q8 in S_n: ", First([1..8], n -> ForAny(ConjugacyClassesSubgroups(SymmetricGroup(n)), c -> Size(Representative(c)) = 8 and IdGroup(Representative(c)) = [8,4])),
  "; every nontrivial subgroup of Q8 contains -1: ", ForAll(Filtered(AllSubgroups(Q8), H -> Size(H) > 1), H -> IsSubset(H, Centre(Q8))));
P("Ex 11(a): #sub2, #sub4, #cyclic sub4 for the five ", List(L8, g -> [NSub(g,2), NSub(g,4), NCycSub(g,4)]), "; #sub2 S3 ", NSub(S3,2), " S4 ", NSub(S4,2),
  "; d with |Hom(G,C2)|=2^d: ", List(L8, g -> Log(1 + NSub(g,4), 2)));
P("Ex 11(c) sweep: #subgroups of order 2 odd in every group of even order <=100: ", ForAll([2,4..100], n -> ForAll(AllSmallGroups(n), g -> IsOddInt(NElt(g,2)))));
G := DP(Q8, C(2));
P("Ex 12(a): Q8xC2 nonabelian ", not IsAbelian(G), " all subgroups normal ", Length(AllSubgroups(G)) = Length(NormalSubgroups(G)));
C4g := CyclicGroup(4); G := DirectProduct(Q8, C4g); e1 := Embedding(G,1); e2 := Embedding(G,2);
i := Image(e1, Q8.1); jj := Image(e1, Q8.2); c := Image(e2, First(AsList(C4g), x -> Order(x) = 4));
P("Ex 12(b) setup: orders of i, j, c: ", [Order(i), Order(jj), Order(c)], " i,j generate Q8 ", Size(Group(Q8.1,Q8.2)) = 8);
h := i*c; Hh := Subgroup(G, [h]);
P("Ex 12(b): Q8xC4: <(i,c)> order ", Size(Hh), " normal ", IsNormal(G, Hh), "; (j,e)(i,c)(j,e)^-1 in <(i,c)> ", jj*h*jj^-1 in Hh);
P("Ex 13: |Z| for the five groups of order 8 ", List(L8, g -> Size(Centre(g))), "; sweep groups of order p^3, p=2,3,5,7: |Z| values ", List([8,27,125,343], n -> Set(List(AllSmallGroups(n), g -> Size(Centre(g))))));
P("\n### 04-orders-2p-pq-and-p-squared.md");
# points 0..n-1 of the lesson are GAP points 1..n; lesson b a b^-1 for permutations = GAP a^b
a := (1,2,3); b := (1,2);
P("pair-order-6-and-order-15: S3 lesson bab^-1 = GAP a^b = ", a^b, " = a^2 ", a^b = a^2, "; t^2 mod 3 for t=1,2 ", List([1,2], t -> t^2 mod 3),
  "; cubes of 1..4 mod 5 ", List([1..4], t -> t^3 mod 5));
P("pair: groups of order 15 ", NrSmallGroups(15), " cyclic ", IsCyclic(SmallGroup(15,1)));
okc := ForAll(Filtered([2..200], IsPrime), q -> ForAll(Filtered([2..200], IsPrime), p ->
   Number([0..q-1], t -> PowerMod(t, p, q) = 1) = IfE((q-1) mod p = 0, p, 1)));
P("twist-congruence part 4 sweep, primes p,q < 200: #{t mod q : t^p = 1} = p if p | q-1 else 1: ", okc);
okpq := ForAll(Filtered([2..60], IsPrime), p -> ForAll(Filtered([p+1..100], IsPrime), q -> p*q > 2000 or
   NrSmallGroups(p*q) = IfE((q-1) mod p = 0, 2, 1)));
P("order pq sweep, primes p<q, p<=60, q<=100, pq<=2000: number of groups = 2 if p | q-1 else 1: ", okpq);
P("order-2p sweep: odd primes p<=97: groups of order 2p are exactly C_2p and D_p: ",
  ForAll(Filtered([3..97], IsPrime), p -> Set(List(AllSmallGroups(2*p), IdGroup)) = Set([IdGroup(C(2*p)), IdGroup(D(p))])));
# affine model A_U, as permutations of Z/q (points 1..q), map x -> u x + c
Aff := function(q, u, c) return PermList(List([0..q-1], x -> ((u*x + c) mod q) + 1)); end;
AU := function(p, q) local U; U := Filtered([1..q-1], u -> PowerMod(u, p, q) = 1);
  return Group(Concatenation([Aff(q,1,1)], List(U, u -> Aff(q,u,0)))); end;
P("eg-affine-model: |A_U| and IdGroup for (p,q)=(2,5),(2,7),(3,7),(3,13),(5,11): ", List([[2,5],[2,7],[3,7],[3,13],[5,11]], x -> [x, Size(AU(x[1],x[2])), IdGroup(AU(x[1],x[2])), IsAbelian(AU(x[1],x[2]))]),
  "; D5,D7 ids ", IdGroup(D(5)), IdGroup(D(7)), "; U for (3,7) ", Filtered([1..6], u -> PowerMod(u,3,7) = 1));
a := (1,2,3,4,5); b := (2,5)(3,4);
P("eg-order-10: squares of 1..4 mod 5 ", List([1..4], t -> t^2 mod 5), "; b is x->-x ", b = Aff(5,4,0), "; lesson bab^-1 = GAP a^b = ", a^b, " = a^4 ", a^b = a^4,
  "; OS C10 ", OS(C(10)), " D5 ", OS(D(5)), " NrSmallGroups(10) ", NrSmallGroups(10));
P("eg-order-14: squares of 1..6 mod 7 ", List([1..6], t -> t^2 mod 7), "; OS C14 ", OS(C(14)), " D7 ", OS(D(7)), " NrSmallGroups(14) ", NrSmallGroups(14));
P("eg-order-15: n_5, n_3 in the group of order 15: ", NSub(SmallGroup(15,1),5), " ", NSub(SmallGroup(15,1),3));
P("eg-order-9: NrSmallGroups(9) ", NrSmallGroups(9), " OS C9 ", OS(C(9)), " C3xC3 ", OS(DP(C(3),C(3))), "; sweep p<=13 NrSmallGroups(p^2) ", List([2,3,5,7,11,13], p -> NrSmallGroups(p^2)));
a := (1,2,3,4,5,6,7); b := (2,3,5)(4,7,6);
P("eg-order-21: cubes of 1..6 mod 7 ", List([1..6], t -> t^3 mod 7), "; 4^2 mod 7 ", 4^2 mod 7, "; b = x->2x ", b = Aff(7,2,0), "; lesson bab^-1 = GAP a^b = ", a^b, " = a^2 ", a^b = a^2,
  "; |<a,b>| ", Size(Group(a,b)), " IdGroup ", IdGroup(Group(a,b)), "; OS C21 ", OS(C(21)), " C7:C3 ", OS(SmallGroup(21,1)), " NrSmallGroups(21) ", NrSmallGroups(21));
P("eg-orders-22-25-26: ", List([22,25,26], n -> [n, List(AllSmallGroups(n), SD)]), "; OS C25 ", OS(C(25)), " C5xC5 ", OS(DP(C(5),C(5))));
P("false-pq-cyclic: NrSmallGroups for 15,33,35,51,21,39: ", List([15,33,35,51,21,39], n -> [n, NrSmallGroups(n)]));
G := AU(3,7); a := Aff(7,1,1); b := Aff(7,2,0);
P("false-each-twist-a-new-group: in A_U(3,7): lesson b a b^-1 for maps composed right to left = GAP a^b: ", a^b,
  " = a^? ", First([1..6], k -> a^b = a^k), "; with b^2: ", First([1..6], k -> a^(b^2) = a^k), "; <a,b^2> = A_U ", Size(Group(a, b^2)) = 21);
P("false-each-twist: smallest pq with p odd, p | q-1: ", Minimum(List(Filtered([3..13], IsPrime), p -> First(Filtered([p+1..1000], IsPrime), q -> (q-1) mod p = 0) * p)));
fp := t -> FPG(["a","b"], [f -> f[1]^7, f -> f[2]^3, f -> f[2]*f[1]*f[2]^-1*f[1]^-t]);
P("false-any-twist-allowed / Ex 7: |Gamma_t| for t=0..6: ", List([0..6], t -> Size(fp(t))), "; IdGroups ", List([0..6], t -> IdGroup(fp(t))), "; 27 mod 7 ", 27 mod 7);
P("false-p-squared-cyclic: V4 cyclic ", IsCyclic(V4), " C3xC3 cyclic ", IsCyclic(DP(C(3),C(3))));
a := (1,2); b := (1,2,3);
P("false-every-conjugate-is-a-power: S3 on 0,1,2: a=(0 1) is GAP (1,2), b=(0 1 2) is GAP (1,2,3); lesson bab^-1 = GAP a^b = ", a^b, " in <a>: ", a^b in Group(a));
G := V4; P("false-commuting-gives-order-2p: V4 element orders ", OS(G));
P("Ex 1: groups of order 22,26,33,35,39,55,57: ", List([22,26,33,35,39,55,57], n -> [n, List(AllSmallGroups(n), SD)]));
P("Ex 3: (a) every group of order pq (p<q, pq<=100) has a normal subgroup of order q: ", ForAll(Filtered([6..100], n -> Length(FactorsInt(n)) = 2 and Length(Set(FactorsInt(n))) = 2), n ->
   ForAll(AllSmallGroups(n), g -> ForAny(NormalSubgroups(g), N -> Size(N) = Maximum(FactorsInt(n))))), "; (b) S3 normal subgroup of order 2: ", ForAny(NormalSubgroups(S3), N -> Size(N) = 2),
   "; (c) witness t=-1 mod 3, n=2: 2^2 mod 3 = ", 2^2 mod 3);
a := Aff(13,1,1); b := Aff(13,3,0); G := Group(a, b);
P("Ex 4: t^3=1 mod 13: ", Filtered([0..12], t -> PowerMod(t,3,13) = 1), "; |<a,b>| ", Size(G), " nonabelian ", not IsAbelian(G), " lesson bab^-1 = GAP a^b = a^3 ", a^b = a^3,
  "; #{b' in G: lesson b'ab'^-1 = a^9} ", Number(AsList(G), x -> a^x = a^9), " all are x->9x+c ", ForAll(Filtered(AsList(G), x -> a^x = a^9), x -> ForAny([0..12], cc -> x = Aff(13,9,cc))));
G := SmallGroup(21,1);
P("Ex 5: C7:C3 OS ", OS(G), " #sub3 ", NSub(G,3), " #sub7 ", NSub(G,7));
P("Ex 6: smallest n with a subgroup of order 21 in S_n: ", First([1..7], n -> ForAny(ConjugacyClassesSubgroups(SymmetricGroup(n)), c -> Size(Representative(c)) = 21)),
  "; <(0..6),(1 2 4)(3 6 5)> = GAP <(1..7),(2,3,5)(4,7,6)> order ", Size(Group((1,2,3,4,5,6,7), (2,3,5)(4,7,6))), " cyclic ", IsCyclic(Group((1,2,3,4,5,6,7), (2,3,5)(4,7,6))));
P("Ex 7: 3 and 7 in Z/21 have orders ", [21/Gcd(21,3), 21/Gcd(21,7)], " 10 has order ", 21/Gcd(21,10), "; cubes of 0..6 mod 7 ", List([0..6], t -> t^3 mod 7));
P("Ex 8: powers of 2 and of 4 mod 7: ", Set(List([0..2], k -> 2^k mod 7)), Set(List([0..2], k -> 4^k mod 7)), "; 16 mod 7 = ", 16 mod 7);
P("Ex 9: groups of order 35: ", NrSmallGroups(35));
H := Group([[1,1,0],[0,1,0],[0,0,1]]*Z(3)^0, [[1,0,0],[0,1,1],[0,0,1]]*Z(3)^0);
P("Ex 10: UT(3,3) order ", Size(H), " |Z| ", Size(Centre(H)), " H/Z IdGroup ", IdGroup(H/Centre(H)), " (C3xC3 = [9,2])");
ok := true;
for n in Filtered([6..300], n -> Length(FactorsInt(n)) = 2 and Length(Set(FactorsInt(n))) = 2) do
  p := Minimum(FactorsInt(n)); q := Maximum(FactorsInt(n));
  for g in Filtered(AllSmallGroups(n), g -> not IsAbelian(g)) do
    if not (Size(Centre(g)) = 1 and NSub(g,p) = q and NElt(g,p) = q*(p-1) and Length(ConjugacyClasses(g)) = 1 + (q-1)/p + (p-1)
            and Size(AutomorphismGroup(g)) = q*(q-1)) then ok := false; Print(n, " fails\n"); fi;
  od; od;
P("Ex 11/14/16 sweep: nonabelian groups of order pq<=300: |Z|=1, n_p=q, #elts of order p = q(p-1), #classes = 1+(q-1)/p+(p-1), |Aut| = q(q-1): ", ok);
G := SmallGroup(21,1);
P("Ex 14: C7:C3 class sizes ", ClassEq(G), "; D_q #classes for q=3,5,7,11,13: ", List([3,5,7,11,13], q -> [Length(ConjugacyClasses(D(q))), (q+3)/2]));
P("Ex 16: |Aut(C7:C3)| ", Size(AutomorphismGroup(G)), " Aut IdGroup ", IdGroup(AutomorphismGroup(G)), " AGL(1,7) IdGroup ", IdGroup(Group(Aff(7,1,1), Aff(7,3,0))),
  "; |Aut(D_q)| for q=3,5,7,11 ", List([3,5,7,11], q -> [Size(AutomorphismGroup(D(q))), q*(q-1)]));
P("Ex 12: normaliser of <c> in S_q, q=5,7,11: orders ", List([5,7,11], q -> Size(Normalizer(SymmetricGroup(q), Group(PermList(Concatenation([2..q],[1])))))),
  "; equals the affine group: ", ForAll([5,7], q -> Normalizer(SymmetricGroup(q), Group(Aff(q,1,1))) = Group(Aff(q,1,1), Aff(q, PrimitiveRootMod(q), 0))));
sp := Filtered([1..60], n -> Length(FactorsInt(n)) = 2 and Length(Set(FactorsInt(n))) = 2);
P("Ex 13(a): ", sp, "; (b) only cyclic: ", Filtered(sp, n -> NrSmallGroups(n) = 1), "; (c) 65,77,91,93: ", List([65,77,91,93], n -> [n, NrSmallGroups(n)]));
P("Ex 13 what-else sweep n<=1000 (orders with SmallGroups available): NrSmallGroups(n)=1 iff gcd(n,phi(n))=1: ",
  ForAll(Filtered([1..1000], n -> not n in [512,768]), n -> (NrSmallGroups(n) = 1) = (Gcd(n, Phi(n)) = 1)));
P("Ex 15: (a) D_p has a normal subgroup of order 2 for p=3,5,7: ", List([3,5,7], p -> ForAny(NormalSubgroups(D(p)), N -> Size(N) = 2)),
  "; (b) groups of order 2p (p odd <=31) with a central involution are cyclic: ", ForAll(Filtered([3..31], IsPrime), p -> ForAll(AllSmallGroups(2*p), g -> not ForAny(AsList(Centre(g)), x -> Order(x) = 2) or IsCyclic(g))));
P("\n### 05-five-groups-of-order-12.md");
a := (1,2,3,4,5,6); b := (2,6)(3,5); G := Group(a,b);
P("pair-d6-and-dic3 case 1: lesson bab^-1 = GAP a^b = ", a^b, " = a^-1 ", a^b = a^-1, "; orders of a^0..a^5 ", List([0..5], i -> Order(a^i)), "; (a^i b)^2 (GAP (b*a^i)^2) ", Set(List([0..5], i -> (b*a^i)^2)),
  "; involutions ", NElt(G,2), " IdGroup ", IdGroup(G));
w := E(6); am := [[w,0],[0,w^-1]]; bm := [[0,-1],[1,0]]; G := Group(am, bm);
P("pair case 2: omega=E(6): omega = 1/2+sqrt(3)/2 i ", w = 1/2 + ER(3)/2*E(4), " omega^3 ", w^3, " order of a ", Order(am), " a^3=-I ", am^3 = -One(am), " b^2=-I ", bm^2 = -One(bm),
  " bab^-1 = a^-1 ", bm*am*bm^-1 = am^-1, " |G| ", Size(G), " IdGroup ", IdGroup(G), " involutions ", NElt(G,2), " orders of a^i b ", Set(List([0..5], i -> Order(am^i*bm))));
G1 := FPG(["a","b"], [f -> f[1]^6, f -> f[2]^2*f[1]^-3, f -> f[2]*f[1]*f[2]^-1*f[1]^-5]);
G2 := FPG(["x","y"], [f -> f[1]^3, f -> f[2]^4, f -> f[2]*f[1]*f[2]^-1*f[1]^-2]);
P("dic3-two-presentations: |G1| ", Size(G1), " |G2| ", Size(G2), " IdGroups ", IdGroup(G1), IdGroup(G2), " Dic3 ", IdGroup(Dic(3)));
hom := GroupHomomorphismByImages(G2, G1, GeneratorsOfGroup(G2), [G1.1^2, G1.2]);
P("dic3-two-presentations part 1: x->a^2, y->b is a homomorphism ", hom <> fail, " bijective ", hom <> fail and IsBijective(hom),
  "; psi(a)=x^2y^2, psi(b)=y inverse: ", hom <> fail and PreImagesRepresentative(hom, G1.1) = G2.1^2*G2.2^2 and PreImagesRepresentative(hom, G1.2) = G2.2);
P("dic3 part 2/3: orders of a,b in G1 ", Order(G1.1), " ", Order(G1.2), " abelian ", IsAbelian(G1), " involutions ", NElt(G1,2), " a^3=b^2 ", G1.1^3 = G1.2^2, " |Z| ", Size(Centre(G1)), " Z = <a^3> ", Centre(G1) = Subgroup(G1,[G1.1^3]));
L12 := [["C12",C(12)],["C6xC2",DP(C(6),C(2))],["A4",A4],["D6",D(6)],["Dic3",Dic(3)]];
for x in L12 do g := x[2];
  P("eg-five-groups-of-order-12 ", x[1], ": OS ", OS(g), " |Z| ", Size(Centre(g)), " Sylow2 ", IdGroup(SylowSubgroup(g,2)), " n3 ", NSub(g,3), " n2 ", NSub(g,4), " #sub6 ", NSub(g,6),
    " all subgroups of order 4 isomorphic ", Length(Set(List(Filtered(AllSubgroups(g), H -> Size(H) = 4), IdGroup))) = 1); od;
P("order-12-five-distinct: IdGroups ", List(L12, x -> IdGroup(x[2])), " distinct ", Length(Set(List(L12, x -> IdGroup(x[2])))) = 5, "; NrSmallGroups(12) ", NrSmallGroups(12));
P("eg-five: <(1,2,3)(4,5,6,7)> order ", Order((1,2,3)(4,5,6,7)), "; A4 = <u,v>, u=(1,2,3), v=(1,2)(3,4): lesson uv = GAP v*u order ", Order((1,2)(3,4)*(1,2,3)), " <u,v> = A4 ", Group((1,2,3),(1,2)(3,4)) = A4,
  "; fp <u,v|u^3,v^2,(uv)^3> order ", Size(FPG(["u","v"], [f->f[1]^3, f->f[2]^2, f->(f[1]*f[2])^3])), "; <(1,2,3),(1,2)(4,5,6,7)> IdGroup ", IdGroup(Group((1,2,3),(1,2)(4,5,6,7))));
g := G1; aa := g.1; bb := g.2;
P("eg-dic3-data: orders of a^i ", List([0..5], i -> Order(aa^i)), " (a^i b)^2 = a^3 ", ForAll([0..5], i -> (aa^i*bb)^2 = aa^3), " #subgroups ", Length(AllSubgroups(g)),
  " by order ", Collected(List(AllSubgroups(g), Size)), " #normal ", Length(NormalSubgroups(g)), " normal orders ", SortedList(List(NormalSubgroups(g), Size)),
  " (a^ib)^3 = a^(i+3)b ", ForAll([0..5], i -> (aa^i*bb)^3 = aa^(i+3)*bb), " a(a^ib)a^-1 = a^(i+2)b ", ForAll([0..5], i -> aa*(aa^i*bb)*aa^-1 = aa^(i+2)*bb), " G/Z ", IdGroup(g/Centre(g)), " (S3=[6,1])");
T := t -> FPG(["x","y"], [f -> f[1]^3, f -> f[2]^4, f -> f[2]*f[1]*f[2]^-1*f[1]^-t]);
P("eg-twist-3-4: |T_t| t=0,1,2 ", List([0,1,2], t -> Size(T(t))), " IdGroups ", List([0,1,2], t -> IdGroup(T(t))), "; t^4 mod 3 ", List([0,1,2], t -> t^4 mod 3),
  "; groups of order 12 with an element of order 4 ", List(Filtered(L12, x -> NElt(x[2],4) > 0), x -> x[1]));
H := FPG(["x","y"], [f -> f[1]^3, f -> f[2]*f[1]*f[2]^-1*f[1]^-2]);
P("examples intro: <x,y | x^3, yxy^-1=x^2> abelian invariants ", AbelianInvariants(H), " (0 = infinite cyclic factor)");
C2g := CyclicGroup(IsPermGroup, 2); G := DirectProduct(S3, C2g); e1 := Embedding(G,1); e2 := Embedding(G,2); z := Image(e2, C2g.1);
rho := Image(e1,(1,2,3))*z; sig := Image(e1,(1,2));
P("eg-s3-times-c2-is-d6: order rho ", Order(rho), " order sigma ", Order(sig), " sigma rho sigma^-1 = rho^-1 ", sig*rho*sig^-1 = rho^-1, " sigma in <rho> ", sig in Group(rho), " <rho,sigma>=G ", Size(Group(rho,sig)) = 12,
  " IdGroup ", IdGroup(G), " = D6 ", IdGroup(D(6)), "; OS S3xC2 ", OS(G));
P("false-inverted-cyclic-is-dihedral: Dic3 invol ", NElt(Dic(3),2), " D6 ", NElt(D(6),2), "; sweep n=2..30: groups of order 2n with cyclic normal <a> of order n and b outside inverting a, not dihedral: n in ",
  Filtered([2..30], n -> ForAny(AllSmallGroups(2*n), g -> IdGroup(g) <> IdGroup(D(n)) and ForAny(Filtered(AsList(g), x -> Order(x) = n), x ->
     IsNormal(g, Subgroup(g,[x])) and ForAny(Difference(AsList(g), AsList(Subgroup(g,[x]))), y -> y*x*y^-1 = x^-1)))));
P("false-twist-4-3: <x,y | x^4, y^3, yxy^-1=x^3> order ", Size(FPG(["x","y"], [f->f[1]^4, f->f[2]^3, f->f[2]*f[1]*f[2]^-1*f[1]^-3])), " IdGroup ", IdGroup(FPG(["x","y"], [f->f[1]^4, f->f[2]^3, f->f[2]*f[1]*f[2]^-1*f[1]^-3])), "; 3^3 mod 4 ", 3^3 mod 4);
QZ := g -> IdGroup(g/Centre(g));
P("false-quotient-by-centre-separates: D6/Z ", QZ(D(6)), " Dic3/Z ", QZ(G1), " D4/Z ", QZ(D(4)), " Q8/Z ", IdGroup(Q8/Centre(Q8)));
g := G2; x := g.1; y := g.2;
P("Ex 1: orders of x^i y^j (i=0..2, j=0..3) ", List([0..2], i -> List([0..3], j -> Order(x^i*y^j))));
P("Ex 2: y^2 central ", y^2 in Centre(g));
P("Ex 3: groups of order 12 with exactly one involution ", List(Filtered(AllSmallGroups(12), h -> NElt(h,2) = 1), h -> [SD(h), IsCyclic(h)]));
HasSub := function(h, id) return ForAny(ConjugacyClassesSubgroups(h), c -> Size(Representative(c)) = id[1] and IdGroup(Representative(c)) = id); end;
P("Ex 4: has C4, C6, V4, S3: ", List(L12, x -> [x[1], List([[4,1],[6,2],[4,2],[6,1]], id -> HasSub(x[2], id))]));
P("Ex 5: #classes, #involutions ", List(L12, x -> [x[1], Length(ConjugacyClasses(x[2])), NElt(x[2],2)]));
P("Ex 6: Sylow 2 of T cyclic ", IsCyclic(SylowSubgroup(T(2),2)), " A4 ", IsCyclic(SylowSubgroup(A4,2)), " D6 ", IsCyclic(SylowSubgroup(D(6),2)), "; |Z| T,A4,D6 ", [Size(Centre(T(2))), Size(Centre(A4)), Size(Centre(D(6)))]);
P("Ex 7: in Dic3 (a^i b)(a^k b) = a^(i-k+3): ", ForAll([0..5], i -> ForAll([0..5], k -> (aa^i*bb)*(aa^k*bb) = aa^(i-k+3))));
P("Ex 9: Dic3 a nontrivial direct product: ", Length(DirectFactorsOfGroup(Dic(3))) > 1);
P("Ex 10: |Aut(Dic3)| ", Size(AutomorphismGroup(Dic(3))), " |Inn| ", Size(Dic(3))/Size(Centre(Dic(3))));
C4g := CyclicGroup(4); S3C4 := DirectProduct(S3, C4g); p1 := Projection(S3C4,1); p2 := Projection(S3C4,2);
k := g4 -> First([0..3], kk -> C4g.1^kk = g4);
M := Subgroup(S3C4, Filtered(AsList(S3C4), g -> SignPerm(Image(p1,g)) = (-1)^k(Image(p2,g))));
P("Ex 11 / dic3 model: M = {(sigma,k): sgn sigma = (-1)^k} in S3xC4: |M| ", Size(M), " IdGroup ", IdGroup(M), " (Dic3=[12,1]); S3xC4 has D6 subgroup ", HasSub(S3C4,[12,4]), " Dic3 subgroup ", HasSub(S3C4,[12,1]));
x := (1,2,3); y := (1,2)(4,5,6,7);
P("Ex 12: smallest n with Dic3 in S_n ", First([1..7], n -> HasSub(SymmetricGroup(n), [12,1])), "; lesson yxy^-1 = GAP x^y = ", x^y, " = x^2 ", x^y = x^2, " y^2 = ", y^2, " <x,y> ", IdGroup(Group(x,y)));
P("Ex 13: groups of order 12 with all subgroups of order 4 cyclic, and n3: ", List(Filtered(AllSmallGroups(12), h -> ForAll(Filtered(AllSubgroups(h), K -> Size(K) = 4), IsCyclic)), h -> [SD(h), NSub(h,3)]));
P("Ex 14: derived subgroup order and G/G' ", List(L12, x -> [x[1], Size(DerivedSubgroup(x[2])), IdGroup(x[2]/DerivedSubgroup(x[2]))]));
c := (1,2,3); v := (1,2)(3,4);
P("Ex 14: A4 lesson cvc^-1 = GAP v^c = ", v^c, "; lesson (cvc^-1) v^-1 = GAP v^-1 * v^c = ", v^-1*v^c);
Ex15b := function(g, n) return ForAny(Filtered(NormalSubgroups(g), N -> Size(N) = n and IsCyclic(N)), N -> ForAny(Filtered(AsList(g), z -> Order(z) = 4), z -> Size(Intersection(N, Subgroup(g, [z]))) = 1)); end;
P("Ex 15: Dic_n (n=2..8): involutions ", List([2..8], n -> NElt(Dic(n),2)), "; Dic_2 = Q8 ", IdGroup(Dic(2)) = IdGroup(Q8),
  "; (b) cyclic normal N of order n and cyclic C of order 4 with N cap C = 1, n=2..8: ", List([2..8], n -> [n, Ex15b(Dic(n), n)]));
P("\n### 06-order-12-completeness.md");
V := Group((1,2)(3,4),(1,3)(2,4));
P("pair-a4-and-d6-sylow: A4 n3 ", NSub(A4,3), " n2 ", NSub(A4,4), " V is the Sylow 2 ", SylowSubgroup(A4,2) = V, "; conjugation by (1,2,3) (GAP v^c): ", List([(1,2)(3,4),(1,4)(2,3),(1,3)(2,4)], v -> v^(1,2,3)),
  "; (1,2,3) conj by (1,2)(3,4) = ", (1,2,3)^((1,2)(3,4)), "; no v<>e in V normalises a subgroup of order 3: ",
  ForAll(Filtered(AllSubgroups(A4), H -> Size(H) = 3), H -> ForAll(Filtered(AsList(V), v -> v <> ()), v -> H^v <> H)));
g := FPG(["r","s"], [f -> f[1]^6, f -> f[2]^2, f -> f[2]*f[1]*f[2]^-1*f[1]]); r := g.1; s := g.2;
P("pair: D6 (fp) n3 ", NSub(g,3), " n2 ", NSub(g,4), " P_i = {e,r^3,r^i s,r^(i+3) s} subgroups ", List([0..2], i -> Size(Group(r^3, r^i*s)) = 4 and Set(AsList(Group(r^3,r^i*s))) = Set([One(g), r^3, r^i*s, r^(i+3)*s])),
  " r P0 r^-1 = P2 ", Group(r^3, s)^(r^-1) = Group(r^3, r^2*s), " P_i normal ", List([0..2], i -> IsNormal(g, Group(r^3, r^i*s))), "; P0 on r^2: ", List([r^3, s, r^3*s], x -> x*r^2*x^-1 = r^2));
P("dihedral-from-inverting-involution: Dic3 c=xy^2 order ", Order(G2.1*G2.2^2), " y c y^-1 = c^-1 ", G2.2*(G2.1*G2.2^2)*G2.2^-1 = (G2.1*G2.2^2)^-1, " y order ", Order(G2.2),
  "; sweep n=3..30: group of order 2n with rho of order n, sigma involution inverting rho is D_n: ",
  ForAll([3..30], n -> ForAll(AllSmallGroups(2*n), h -> IdGroup(h) = IdGroup(D(n)) or not ForAny(Filtered(AsList(h), z -> Order(z) = n), z -> ForAny(Filtered(AsList(h), w -> Order(w) = 2), w -> w*z*w^-1 = z^-1)))));
P("s4-index-two-is-a4: subgroups of order 12 of S4: ", Number(AllSubgroups(S4), H -> Size(H) = 12), " = A4 ", ForAll(Filtered(AllSubgroups(S4), H -> Size(H) = 12), H -> H = A4));
P("order-12-normal-sylow: (n3, n2) over all groups of order 12: ", List(AllSmallGroups(12), h -> [SD(h), NSub(h,3), NSub(h,4)]), "; n3=4 => A4 ", ForAll(Filtered(AllSmallGroups(12), h -> NSub(h,3) = 4), h -> IdGroup(h) = [12,3]));
P("order-12 table: (n3, Sylow2 cyclic, abelian) -> group ", List(AllSmallGroups(12), h -> [NSub(h,3), IsCyclic(SylowSubgroup(h,2)), IsAbelian(h), SD(h)]));
# eg-order-12-case-tree: elements of the Sylow 2 that fix a (n3=1)
FixA := function(h) local a, P2; if NSub(h,3) <> 1 then return "n3=4"; fi; a := First(AsList(h), z -> Order(z) = 3); P2 := SylowSubgroup(h,2);
  return Number(AsList(P2), z -> z*a*z^-1 = a); end;
P("eg-order-12-case-tree: [group, n3, n2, Sylow2, #elements of Sylow2 fixing a] ", List(L12, x -> [x[1], NSub(x[2],3), NSub(x[2],4), IdGroup(SylowSubgroup(x[2],2)), FixA(x[2])]));
P("eg-order-12-case-tree: #homs C4 -> {+-1} ", Number(AsList(C(4)), z -> z^2 = One(z)), " #homs V4 -> {+-1} ", Number(AsList(V4), z -> z^2 = One(z)), " (= #elements of order dividing 2 in the group, as Hom(G,C2) ~ elements of G/G'G^2 dual)");
P("eg-three-kernels-one-group: in D6, P0 = {e,r^3,s,r^3 s} on a=r^2: fixes? ", List([r^3, s, r^3*s], x -> [x, x*r^2*x^-1 = r^2]), "; Aut(V4) acts on the 3 subgroups of order 2 as S3: ", Size(AutomorphismGroup(V4)) = 6);
v := (1,4)(2,3); h := (1,3,2);
P("eg-a4-as-v4-by-c3: lesson (1 4)(2 3)(1 3 2) = GAP (1,3,2)*(1,4)(2,3) = ", h*v, " = (1,2,4) ", h*v = (1,2,4), "; VH = A4 ", Size(ClosureGroup(V, (1,2,3))) = 12);
P("eg-a4-as-v4-by-c3 table: [group, Sylow3 normal, Sylow2 normal] ", List(L12, x -> [x[1], IsNormal(x[2], SylowSubgroup(x[2],3)), IsNormal(x[2], SylowSubgroup(x[2],2))]));
B := Group([[1,1],[0,1]]*Z(3)^0, [[2,0],[0,1]]*Z(3)^0, [[1,0],[0,2]]*Z(3)^0);
rho := [[2,2],[0,2]]*Z(3)^0; sg := [[2,0],[0,1]]*Z(3)^0; am := [[1,1],[0,1]]*Z(3)^0; zm := [[2,0],[0,2]]*Z(3)^0;
P("eg-upper-triangular-f3: |B| ", Size(B), " IdGroup ", IdGroup(B), " (D6=[12,4]); rho = a z ", rho = am*zm, " order ", Order(rho), " sigma order ", Order(sg), " sigma rho sigma^-1 = rho^-1 ", sg*rho*sg^-1 = rho^-1,
  "; diagonal matrices fixing a: ", Number(Filtered(AsList(B), m -> IsDiagonalMat(m)), m -> m*am*m^-1 = am));
P("false-order-12-normal-sylow-3: groups of order 12 with no normal subgroup of order 3: ", List(Filtered(AllSmallGroups(12), h -> not IsNormal(h, SylowSubgroup(h,3))), SD));
P("false-neither-sylow-normal: groups of order 12 with n3=4 and n2=3: ", Number(AllSmallGroups(12), h -> NSub(h,3) = 4 and NSub(h,4) = 3));
# V4 acting on C3 through the three nontrivial signs: build the semidirect products
Vg := ElementaryAbelianGroup(4); C3g := CyclicGroup(3); autC3 := AutomorphismGroup(C3g); inv := First(AsList(autC3), x -> Order(x) = 2);
sdp := List(Filtered(AllHomomorphisms(Vg, autC3), f -> Size(Image(f)) = 2), f -> IdGroup(SemidirectProduct(Vg, f, C3g)));
P("false-three-actions-three-groups: V4 acting on C3 by the nontrivial homs: ", Length(sdp), " homs, IdGroups ", sdp, " (D6=[12,4])");
K := Group((1,2,3), (1,2), (4,5));
P("false-order-12-in-s5-is-a4 / Ex 10: K order ", Size(K), " IdGroup ", IdGroup(K), " order of (1,2,3)(4,5) ", Order((1,2,3)*(4,5)), "; subgroups of order 12 of S5 up to conjugacy: ",
  List(Filtered(ConjugacyClassesSubgroups(SymmetricGroup(5)), c -> Size(Representative(c)) = 12), c -> IdGroup(Representative(c))));
# smallest witness of same parts / different group, sweep orders <= 6
SplitParts := function(h) local res, N, H; res := [];
  for N in NormalSubgroups(h) do if Size(N) > 1 and Size(N) < Size(h) then
    for H in Filtered(AllSubgroups(h), H -> Size(H)*Size(N) = Size(h) and Size(Intersection(H,N)) = 1) do AddSet(res, [IdGroup(N), IdGroup(H)]); od; fi; od; return res; end;
P("false-same-parts-same-group: smallest order with two non-isomorphic groups sharing a (normal part, complement) pair, sweep n<=12: ",
  First([1..12], n -> ForAny(Pairs(AllSmallGroups(n)), pr -> Intersection(SplitParts(pr[1]), SplitParts(pr[2])) <> [])),
  "; C12 and Dic3 share ", Intersection(SplitParts(C(12)), SplitParts(Dic(3))));
g := G2; x := g.1; y := g.2;
P("Ex 1: (a) x y x^-1 = x^2 y ", x*y*x^-1 = x^2*y, " (b) n2 ", NSub(g,4), " Sylow 2s = <y>,<xy>,<x^2 y> ", Set(Filtered(AllSubgroups(g), H -> Size(H) = 4)) = Set([Subgroup(g,[y]), Subgroup(g,[x*y]), Subgroup(g,[x^2*y])]),
  " <xy> = {e,xy,y^2,xy^3} ", Set(AsList(Subgroup(g,[x*y]))) = Set([One(g), x*y, y^2, x*y^3]), " (c) intersection ", Size(Intersection(Filtered(AllSubgroups(g), H -> Size(H) = 4))), " = <y^2> ", Intersection(Filtered(AllSubgroups(g), H -> Size(H) = 4)) = Subgroup(g,[y^2]));
P("Ex 3: groups of order 12 with both Sylows normal are abelian: ", ForAll(Filtered(AllSmallGroups(12), h -> IsNormal(h, SylowSubgroup(h,2)) and IsNormal(h, SylowSubgroup(h,3))), IsAbelian));
P("Ex 4: Dic3: a=x of order 3, g=y of order 4 with gag^-1=a^2: order of ag ", Order(x*y), "");
g12 := C(12); P("Ex 4(a) recheck in one C12: ", Order(g12.1^4*g12.1^3));
gD := FPG(["a","x","y"], [f->f[1]^3, f->f[2]^2, f->f[3]^2, f->Comm(f[2],f[3]), f->f[2]*f[1]*f[2]^-1*f[1]^-1, f->f[3]*f[1]*f[3]^-1*f[1]^-2]);
aa := gD.1; xx := gD.2; yy := gD.3; rho := aa*xx;
P("Ex 6: group <a,x,y> with x fixing a, y inverting a: order ", Size(gD), " IdGroup ", IdGroup(gD), " order rho=ax ", Order(rho),
  "; involutions inverting rho: ", Number(AsList(gD), z -> Order(z) = 2 and z*rho*z^-1 = rho^-1), " they are a^i y, a^i xy: ", Set(Filtered(AsList(gD), z -> Order(z) = 2 and z*rho*z^-1 = rho^-1)) = Set(Concatenation(List([0..2], i -> [aa^i*yy, aa^i*xx*yy]))));
gD5 := FPG(["a","x","y"], [f->f[1]^3, f->f[2]^2, f->f[3]^2, f->Comm(f[2],f[3]), f->f[2]*f[1]*f[2]^-1*f[1]^-2, f->f[3]*f[1]*f[3]^-1*f[1]^-2]);
P("Ex 5: group with x and y both inverting a: order ", Size(gD5), " IdGroup ", IdGroup(gD5));
P("Ex 8: Dic3: y commutes with y^2, y^2 with x, y not with x: ", [y*y^2 = y^2*y, y^2*x = x*y^2, y*x = x*y]);
U := n -> Group(GeneratorsOfGroup(Units(ZmodnZ(n))));
Am := [[2,0],[0,4]]*Z(7)^0; Bm := [[0,1],[-1,0]]*Z(7)^0;
Aff6 := Group(List([[1,1],[5,0]], uv -> PermList(List([0..5], z -> (uv[1]*z + uv[2]) mod 6 + 1))));
P("Ex 11: (a) units mod 13 ", IdGroup(U(13)), " powers of 2 mod 13 ", List([1..12], k -> 2^k mod 13), " (b) units mod 28 ", IdGroup(U(28)), " squares 13,15,27 mod 28 ", List([13,15,27], z -> z^2 mod 28),
  " (c) tetrahedron rotations = A4 (by the lesson's argument; S4 subgroups of order 12 checked above) (d) affine maps of Z/6 ", Size(Aff6), " ", IdGroup(Aff6),
  " (e) <A,B> in GL2(F7) ", IdGroup(Group(Am,Bm)), " BAB^-1 = A^2 ", Bm*Am*Bm^-1 = Am^2, " (f) PSL(2,3) ", IdGroup(PSL(2,3)), "   [C12=2, C6xC2=5, A4=3, D6=4, Dic3=1]");
P("Ex 12: (a) groups of order 12 without element of order 6: ", List(Filtered(AllSmallGroups(12), h -> NElt(h,6) = 0), SD), " (b) cyclic Sylow 2: ", List(Filtered(AllSmallGroups(12), h -> IsCyclic(SylowSubgroup(h,2))), SD),
  " (c) nonabelian, normal Sylow 3, >1 involution: ", List(Filtered(AllSmallGroups(12), h -> not IsAbelian(h) and IsNormal(h, SylowSubgroup(h,3)) and NElt(h,2) > 1), SD));
Q4 := C(4); autQ := AutomorphismGroup(Q4); autV := AutomorphismGroup(Vg); C3h := CyclicGroup(3);
P("Ex 13: (a) #homs C3 -> Aut(C4) ", Length(AllHomomorphisms(C3h, autQ)), " C3 -> Aut(V4) ", Length(AllHomomorphisms(C3h, autV)),
  " (b) IdGroups C4 : C3 ", List(AllHomomorphisms(C3h, autQ), f -> IdGroup(SemidirectProduct(C3h, f, Q4))), " V4 : C3 ", List(AllHomomorphisms(C3h, autV), f -> IdGroup(SemidirectProduct(C3h, f, Vg))),
  "; groups of order 12 with normal Sylow 2: ", List(Filtered(AllSmallGroups(12), h -> IsNormal(h, SylowSubgroup(h,2))), SD));
P("Ex 14: |Z| of the five ", List(L12, x -> Size(Centre(x[2]))), "; groups of order 12 with a normal subgroup of order 3 have |Z| even: ", ForAll(Filtered(AllSmallGroups(12), h -> IsNormal(h, SylowSubgroup(h,3))), h -> IsEvenInt(Size(Centre(h)))));
CentOf5 := h -> Size(Centralizer(h, First(AsList(h), z -> Order(z) = 5)));
P("Ex 15(a): order 20: groups [SD, #ord2, #ord4, has ord10] ", List(AllSmallGroups(20), h -> [SD(h), NElt(h,2), NElt(h,4), NElt(h,10) > 0]), "; powers of 2 mod 5 ", List([1..4], k -> 2^k mod 5),
  "; F20 elements commuting with an element of order 5: ", CentOf5(SmallGroup(20,3)));
P("Ex 15(c): order 28: NrSmallGroups ", NrSmallGroups(28), " ", List(AllSmallGroups(28), SD), "; powers of 3 mod 7 ", List([1..6], k -> 3^k mod 7));
P("Ex 15(d) sweep primes 5<=p<=250: NrSmallGroups(4p) = 5 if p=1 mod 4 else 4: ", ForAll(Filtered([5..250], IsPrime), p -> NrSmallGroups(4*p) = IfE(p mod 4 = 1, 5, 4)), "; order 12: ", NrSmallGroups(12));
P("Ex 16: nonabelian groups of order 12 with a normal cyclic subgroup of order 4: ", Number(Filtered(AllSmallGroups(12), h -> not IsAbelian(h)), h -> ForAny(NormalSubgroups(h), N -> Size(N) = 4 and IsCyclic(N))));
P("\n### 07-list-up-to-15.md");
P("pair-two-identifications: involutions in groups of order 8 ", List(AllSmallGroups(8), h -> [SD(h), NElt(h,2), IsCyclic(h)]), "; groups of order 12 with class equation 1+3+4+4: ",
  List(Filtered(AllSmallGroups(12), h -> ClassEq(h) = [1,3,4,4]), SD));
P("pair: noncyclic groups of order 16 with one involution: ", List(Filtered(AllSmallGroups(16), h -> NElt(h,2) = 1 and not IsCyclic(h)), h -> [SD(h), OS(h)]),
  "; groups of order 16 with OS 2:3,4:12: ", List(Filtered(AllSmallGroups(16), h -> OS(h) = [[1,1],[2,3],[4,12]]), SD));
P("order-statistics: D4 OS ", OS(D(4)), " s_2(D4) ", Number(AsList(D(4)), z -> z^2 = One(z)), "; gnu(4), gnu(8) ", NrSmallGroups(4), " ", NrSmallGroups(8));
P("order-up-to-15: gnu(1..15) ", List([1..15], NrSmallGroups), " total ", Sum([1..15], NrSmallGroups), "; SD ", List([1..15], n -> List(AllSmallGroups(n), SD)));
P("solutions-of-x-to-the-d-in-abelian sweep: abelian groups of order <=100, s_d(G) divides |G| for d | exponent... all d<=|G|: ",
  ForAll([1..100], n -> ForAll(Filtered(AllSmallGroups(n), IsAbelian), h -> ForAll(DivisorsInt(n), d -> n mod Number(AsList(h), z -> z^d = One(z)) = 0))),
  "; S3 s_2 = ", Number(AsList(S3), z -> z^2 = One(z)));
P("order-statistics-complete-up-to-15: orders <=15 with two groups sharing OS: ", Filtered([1..15], n -> Length(Set(List(AllSmallGroups(n), OS))) < NrSmallGroups(n)));
for n in [1..15] do for h in AllSmallGroups(n) do
  P("eg-table-up-to-15: ", n, " ", SD(h), " OS ", Filtered(OS(h), z -> z[1] > 1), " |Z| ", Size(Centre(h)), " class eq ", IfE(IsAbelian(h), "abelian", ClassEq(h)));
od; od;
P("eg-table: D_n class counts n=3..7 ", List([3..7], n -> ClassEq(D(n))), "; Q8 ", ClassEq(Q8), " Dic3 ", ClassEq(Dic(3)));
P("eg-table presentations: |<r,s|r^n,s^2,srs^-1=r^-1>| n=3..7: ", List([3..7], n -> Size(FPG(["r","s"], [f->f[1]^n, f->f[2]^2, f->f[2]*f[1]*f[2]^-1*f[1]]))),
  " Q8 ", Size(FPG(["a","b"], [f->f[1]^4, f->f[2]^2*f[1]^-2, f->f[2]*f[1]*f[2]^-1*f[1]])), " Dic3 ", Size(G1), " A4 pres ", IdGroup(FPG(["x","y"], [f->f[1]^2, f->f[2]^3, f->(f[1]*f[2])^3])));
P("eg-recognise-from-order-statistics: groups of order 12 with 8 elements of order 3 ", List(Filtered(AllSmallGroups(12), h -> NElt(h,3) = 8), SD), "; with 3 involutions ", List(Filtered(AllSmallGroups(12), h -> NElt(h,2) = 3), SD));
P("eg-recognise-from-class-equation: order 10 with 1+2+2+5 ", List(Filtered(AllSmallGroups(10), h -> ClassEq(h) = [1,2,2,5]), SD), "; order 12 with 1+1+2+2+3+3 ",
  List(Filtered(AllSmallGroups(12), h -> ClassEq(h) = [1,1,2,2,3,3]), h -> [SD(h), List(Filtered(ConjugacyClasses(h), c -> Size(c) = 3), c -> Order(Representative(c)))]),
  "; groups of order 12 with a subgroup of index 2 ", List(Filtered(AllSmallGroups(12), h -> NSub(h,6) > 0), SD));
P("eg-recognise-from-class-equation: sums of sub-multisets of {3,4,4} plus 1: ", Set(List(Combinations([3,4,4]), c -> 1 + Sum(c))));
P("eg-recognise-from-presentation: <a,b|a^2,b^2,(ab)^5> IdGroup ", IdGroup(FPG(["a","b"], [f->f[1]^2, f->f[2]^2, f->(f[1]*f[2])^5])), " (D5=[10,1]); lesson (12)(34)(123) = GAP (1,2,3)*(1,2)(3,4) = ", (1,2,3)*(1,2)(3,4));
P("false-class-equation-complete: C4,V4 ", [ClassEq(C(4)), ClassEq(V4)], " D4,Q8 ", [ClassEq(D(4)), ClassEq(Q8)], " D6,Dic3 ", [ClassEq(D(6)), ClassEq(Dic(3))], " involutions D4,Q8,D6,Dic3 ", List([D(4),Q8,D(6),Dic(3)], h -> NElt(h,2)));
M := C4C4;
Sq := h -> Size(Set(List(AsList(h), z -> z^2)));
P("false-statistics-and-class-equation-complete: M=C4:C4 OS ", OS(M), " class eq ", ClassEq(M), " |Z| ", Size(Centre(M)), "; C2xQ8 OS ", OS(DP(C(2),Q8)), " class eq ", ClassEq(DP(C(2),Q8)),
  "; #squares M ", Sq(M), " C2xQ8 ", Sq(DP(C(2),Q8)), " C4xC4 ", Sq(DP(C(4),C(4))));
P("false-more-elements-more-groups: n<=15 with gnu(n+1) < gnu(n): ", Filtered([1..14], n -> NrSmallGroups(n+1) < NrSmallGroups(n)));
Ginf := FPG(["a","b"], [f->f[1]^2, f->f[2]^2]);
P("false-relations-hold-so-isomorphic: <a,b|a^2,b^2> maps onto D_n for n=3..12 (so infinite): ", List([3..12], n -> Length(GQuotients(Ginf, D(n))) > 0));
P("Ex 1: (a) order 10, 5 involutions ", List(Filtered(AllSmallGroups(10), h -> NElt(h,2) = 5), SD), " (b) order 8, 5 involutions ", List(Filtered(AllSmallGroups(8), h -> NElt(h,2) = 5), SD),
  " (c) order 12, 1 involution, no elt of order 12 ", List(Filtered(AllSmallGroups(12), h -> NElt(h,2) = 1 and NElt(h,12) = 0), SD), " (d) order 14, trivial centre ", List(Filtered(AllSmallGroups(14), h -> Size(Centre(h)) = 1), SD));
all15 := Concatenation(List([1..15], AllSmallGroups));
P("Ex 2: of the ", Length(all15), " groups: cyclic ", Number(all15, IsCyclic), " abelian ", Number(all15, IsAbelian), " nonabelian ", Number(all15, h -> not IsAbelian(h)));
Ex3 := function(h) local L, a, b, c; L := AsList(h);
  for a in L do for b in L do c := a*a; if a <> b and b*b = c and c <> One(h) and c*c = One(h) and Length(Set([One(h), a, b, c, a*b, b*a])) = 6 then return true; fi; od; od; return false; end;
P("Ex 3: groups of order 8 admitting the table fragment (a^2=b^2=c, c^2=e, e,a,b,c,ab,ba distinct): ", List(Filtered(AllSmallGroups(8), Ex3), SD));
g := Dic(3);
P("Ex 4: s_4(Dic3) ", Number(AsList(g), z -> z^4 = One(z)), " s_3(A4) ", Number(AsList(A4), z -> z^3 = One(z)), "; s_d of the abelian groups of order 12 divide 12: ", ForAll(Filtered(AllSmallGroups(12), IsAbelian), h -> ForAll([1..12], d -> 12 mod Number(AsList(h), z -> z^d = One(z)) = 0)));
P("Ex 5: groups of order <=15 with 4 classes ", List(Filtered(all15, h -> Length(ConjugacyClasses(h)) = 4), SD), "; with 5 classes ", List(Filtered(all15, h -> Length(ConjugacyClasses(h)) = 5), SD));
P("Ex 6: (a) <x,y|x^4, x^2=y^2=(xy)^2> ", IdGroup(FPG(["x","y"], [f->f[1]^4, f->f[1]^2*f[2]^-2, f->f[1]^2*((f[1]*f[2])^2)^-1])), " (b) <a,b|a^2,b^2,(ab)^6> ", IdGroup(FPG(["a","b"], [f->f[1]^2, f->f[2]^2, f->(f[1]*f[2])^6])), " [Q8=[8,4], D6=[12,4]]");
P("Ex 7: Aut(V4) ", IdGroup(AutomorphismGroup(V4)), " Aut(C15) ", IdGroup(AutomorphismGroup(C(15))), " Inn(Q8) ", IdGroup(Q8/Centre(Q8)), " Inn(D6) ", QZ(D(6)), "  [S3=[6,1], C4xC2=[8,2], V4=[4,2]]");
P("Ex 8: Aut(S3) ", IdGroup(AutomorphismGroup(S3)), " Aut(D4) ", IdGroup(AutomorphismGroup(D(4))));
P("Ex 9: (a) odd orders <=15 all abelian ", ForAll(Filtered(all15, h -> IsOddInt(Size(h))), IsAbelian), " (b) [G:Z] even for nonabelian ", ForAll(Filtered(all15, h -> not IsAbelian(h)), h -> IsEvenInt(Size(h)/Size(Centre(h)))),
  " (c) groups missing a subgroup of some order dividing |G| ", List(Filtered(all15, h -> ForAny(DivisorsInt(Size(h)), d -> NSub(h,d) = 0)), SD), " (d) one involution: ", List(Filtered(all15, h -> NElt(h,2) = 1), SD));
Splits := h -> ForAny(NormalSubgroups(h), N -> Size(N) > 1 and Size(N) < Size(h) and ForAny(AllSubgroups(h), H -> Size(H) > 1 and Size(Intersection(N,H)) = 1 and Size(N)*Size(H) = Size(h)));
P("Ex 10: (a) smallest nonabelian with trivial centre ", SD(First(all15, h -> not IsAbelian(h) and Size(Centre(h)) = 1)), " (b) smallest order nonabelian with nontrivial centre ",
  First([1..15], n -> ForAny(AllSmallGroups(n), h -> not IsAbelian(h) and Size(Centre(h)) > 1)), " groups ", List(Filtered(AllSmallGroups(8), h -> not IsAbelian(h) and Size(Centre(h)) > 1), SD),
  " (c) smallest noncyclic group with no nontrivial splitting ", SD(First(Concatenation(List([1..16], AllSmallGroups)), h -> not IsCyclic(h) and not Splits(h))),
  " (d) order <=15 with element of order 6 and trivial centre: ", Number(all15, h -> NElt(h,6) > 0 and Size(Centre(h)) = 1));
P("Ex 11: C6xC2 involutions ", NElt(DP(C(6),C(2)),2), "; groups of order 12 with 3 involutions ", List(Filtered(AllSmallGroups(12), h -> NElt(h,2) = 3), h -> [SD(h), NElt(h,6) > 0]));
P("Ex 13: nonabelian groups of order <=15 that are nontrivial direct products: ", List(Filtered(all15, h -> not IsAbelian(h) and Length(DirectFactorsOfGroup(h)) > 1), SD));
P("Ex 14: n<=15 all groups abelian ", Filtered([1..15], n -> ForAll(AllSmallGroups(n), IsAbelian)), " all cyclic ", Filtered([1..15], n -> ForAll(AllSmallGroups(n), IsCyclic)));
six := [["C2xC8", DP(C(2),C(8))], ["C2xC4xC2", DP(C(2),C(4),C(2))], ["C2^4", ElementaryAbelianGroup(16)], ["C2xD4", DP(C(2),D(4))], ["C2xQ8", DP(C(2),Q8)], ["C4xC4", DP(C(4),C(4))]];
P("Ex 15: (a) OS ", List(six, x -> [x[1], Filtered(OS(x[2]), z -> z[1] > 1)]), " (b) IdGroups ", List(six, x -> IdGroup(x[2])), " (c) M OS ", OS(M), " (d) #squares C4xC4, M, C2xQ8 ", [Sq(DP(C(4),C(4))), Sq(M), Sq(DP(C(2),Q8))],
  "; #subgroups of orders 2,4,8: C4xC4 ", List([2,4,8], k -> NSub(DP(C(4),C(4)),k)), " M ", List([2,4,8], k -> NSub(M,k)), " C2xQ8 ", List([2,4,8], k -> NSub(DP(C(2),Q8),k)));
P("Ex 16: n<=15 whose groups have pairwise different class equations: ", Filtered([1..15], n -> Length(Set(List(AllSmallGroups(n), ClassEq))) = NrSmallGroups(n)));
P("\n### 08-orders-4p-and-p-squared-q.md");
a := Aff(5,1,1); b := Aff(5,2,0); G := Group(Concatenation([Aff(5,1,1)], List([1..4], u -> Aff(5,u,0))));
P("pair-order-20-and-order-28: powers of 2 mod 5 ", List([1..4], k -> 2^k mod 5), "; lesson bab^-1 (maps, right to left) = GAP a^b: a^", First([1..4], k -> a^b = a^k),
  ", b^2: a^", First([1..4], k -> a^(b^2) = a^k), ", b^3: a^", First([1..4], k -> a^(b^3) = a^k), "; |affine group| ", Size(G), " |Z| ", Size(Centre(G)), "; fourth powers mod 7 ", List([1..6], t -> t^4 mod 7));
P("pair: groups of order 28 where an element b of order 4 has b^2 fixing an element a of order 7: ", ForAll(AllSmallGroups(28), h -> ForAll(Filtered(AsList(h), z -> Order(z) = 4), z -> ForAll(Filtered(AsList(h), w -> Order(w) = 7), w -> z^2*w = w*z^2))));
F4p := function(p) local i; i := First([2..p-1], u -> OrderMod(u, p) = 4); return Group(Aff(p,1,1), Aff(p,i,0)); end;
P("f4p: F_20, F_52 orders and IdGroups ", List([5,13], p -> [Size(F4p(p)), IdGroup(F4p(p))]), "; i^2 = -1 mod p for elements of order 4: ", ForAll([5,13,17,29], p -> ForAll(Filtered([2..p-1], u -> OrderMod(u,p) = 4), u -> u^2 mod p = p-1)),
  "; with i and -i same group (p=13): ", IdGroup(Group(Aff(13,1,1), Aff(13,5,0))) = IdGroup(Group(Aff(13,1,1), Aff(13,8,0))));
DihPP := p -> FPG(["a","c","b"], [f->f[1]^p, f->f[2]^p, f->Comm(f[1],f[2]), f->f[3]^2, f->f[3]*f[1]*f[3]^-1*f[1], f->f[3]*f[2]*f[3]^-1*f[2]]);
P("dih-cp-cp: |Dih(C3xC3)| ", Size(DihPP(3)), " IdGroup ", IdGroup(DihPP(3)), " |Dih(C5xC5)| ", Size(DihPP(5)));
ok := true; bad := [];
for n in Filtered([2..1000], n -> not n in [512,768]) do
  f := Collected(FactorsInt(n));
  if Length(f) = 2 and SortedList(List(f, x -> x[2])) = [1,2] then
    for h in AllSmallGroups(n) do
      if not ForAny(f, x -> IsNormal(h, SylowSubgroup(h, x[1]))) then ok := false; fi;
      if not IsNormal(h, SylowSubgroup(h, Maximum(List(f, x -> x[1])))) then Add(bad, [n, IdGroup(h)]); fi;
    od;
  fi;
od;
P("order-p-squared-q-scheme part 1 sweep, orders p^2 q <= 1000: some Sylow subgroup normal ", ok, "; false-larger-prime-normal: groups where the larger prime's Sylow is not normal: ", bad);
P("order-4p sweep, primes 5<=p<=250: gnu(4p) = 5 if p=1 mod 4 else 4, and n_p = 1: ", ForAll(Filtered([5..250], IsPrime), p -> NrSmallGroups(4*p) = IfE(p mod 4 = 1, 5, 4) and ForAll(AllSmallGroups(4*p), h -> IsNormal(h, SylowSubgroup(h,p)))));
Tab4p := function(p) local L; L := [["C4p", C(4*p)], ["C2pxC2", DP(C(2*p),C(2))], ["D2p", D(2*p)], ["Dicp", Dic(p)]]; if p mod 4 = 1 then Add(L, ["F4p", F4p(p)]); fi;
  return List(L, x -> [x[1], IsAbelian(x[2]), IdGroup(SylowSubgroup(x[2],2)), Size(Centre(x[2])), NElt(x[2],2), NElt(x[2],2*p)]); end;
P("order-4p-distinct table: p=3 ", Tab4p(3), "; p=5 ", Tab4p(5), "; p=7 ", Tab4p(7), "; p=13 ", Tab4p(13));
P("order-4p-distinct: the listed groups for p=5,13,17 are all groups of that order: ", List([5,13,17], p -> Set(List([C(4*p), DP(C(2*p),C(2)), D(2*p), Dic(p), F4p(p)], IdGroup)) = Set(List(AllSmallGroups(4*p), IdGroup))));
L18 := [["C18", C(18)], ["C6xC3", DP(C(6),C(3))], ["D9", D(9)], ["S3xC3", DP(S3,C(3))], ["Dih(C3xC3)", DihPP(3)]];
Act18 := function(h) local P3, inv; P3 := SylowSubgroup(h,3); inv := Filtered(AsList(h), z -> Order(z) = 2);
  return Set(List(inv, z -> [Number(AsList(P3), w -> z*w*z^-1 = w), Number(AsList(P3), w -> z*w*z^-1 = w^-1)])); end;
P("order-18 table: [group, Sylow3, |Z|, #invol, [#fixed, #inverted in P] per involution] ", List(L18, x -> [x[1], IdGroup(SylowSubgroup(x[2],3)), Size(Centre(x[2])), NElt(x[2],2), Act18(x[2])]),
  "; all groups of order 18: ", Set(List(L18, x -> IdGroup(x[2]))) = Set(List(AllSmallGroups(18), IdGroup)));
P("eg-order-20 table: ", List([["C20",C(20)],["C10xC2",DP(C(10),C(2))],["D10",D(10)],["Dic5",Dic(5)],["F20",F4p(5)]], x -> [x[1], Size(Centre(x[2])), List([1,2,4,5,10,20], d -> NElt(x[2],d))]));
g := (1,2,3,4,5); hh := (2,3,5,4);
P("eg-order-20: <(0 1 2 3 4),(1 2 4 3)> = GAP <(1,2,3,4,5),(2,3,5,4)> IdGroup ", IdGroup(Group(g,hh)), " = F20 ", IdGroup(F4p(5)), "; (2,3,5,4) is x->2x: ", hh = Aff(5,2,0), "; mu2 tau1 mu2^-1 = tau2 (GAP tau1^mu2) ", Aff(5,1,1)^Aff(5,2,0) = Aff(5,1,2));
P("eg-order-28: orders of 1..6 mod 7 ", List([1..6], u -> OrderMod(u,7)), "; table ", List([["C28",C(28)],["C14xC2",DP(C(14),C(2))],["D14",D(14)],["Dic7",Dic(7)]], x -> [x[1], Size(Centre(x[2])), List([1,2,4,7,14,28], d -> NElt(x[2],d))]),
  "; every group of order 28 has an element of order 14: ", ForAll(AllSmallGroups(28), h -> NElt(h,14) > 0));
P("eg-order-12-as-4p: 4 = 1 mod p only for p=3 among odd primes <1000: ", Filtered(Filtered([3..1000], IsPrime), p -> 4 mod p = 1), "; |Aut(C4)|, |Aut(V4)| ", Size(AutomorphismGroup(C(4))), " ", Size(AutomorphismGroup(V4)));
Mm := [[0,-1],[1,-1]]*Z(5)^0;
P("eg-order-45-and-75: gnu(45) ", NrSmallGroups(45), " ", List(AllSmallGroups(45), SD), "; |Aut(C9)| ", Size(AutomorphismGroup(C(9))), " |GL2(3)| ", Size(GL(2,3)), "; gnu(75) ", NrSmallGroups(75), " ", List(AllSmallGroups(75), SD),
  "; |Aut(C25)| ", Size(AutomorphismGroup(C(25))), " |GL2(5)| ", Size(GL(2,5)), " = ", Collected(FactorsInt(Size(GL(2,5)))), "; M^2 = ", Mm^2 = [[-1,1],[-1,0]]*Z(5)^0, " M^3 = I ", Mm^3 = One(Mm), " det(M-I) ", DeterminantMat(Mm - One(Mm)));
g75 := First(AllSmallGroups(75), h -> not IsAbelian(h));
P("eg-order-75 nonabelian group: OS ", OS(g75), " n3 ", NSub(g75,3), " |Z| ", Size(Centre(g75)), "; normal subgroups of order 5: ", Number(NormalSubgroups(g75), N -> Size(N) = 5), " of order 3: ", Number(NormalSubgroups(g75), N -> Size(N) = 3),
  "; lambda^2+lambda+1 mod 5 for lambda=0..4: ", List([0..4], l -> (l^2+l+1) mod 5));
P("false-4p-normal-sylow-p: A4 n3 ", NSub(A4,3), "; false-4p-count-constant: gnu(20), gnu(28) ", NrSmallGroups(20), " ", NrSmallGroups(28));
P("false-order-20-element-of-order-10: F20 element orders ", Set(List(AsList(F4p(5)), Order)), " subgroup of order 10 ", List(Filtered(AllSubgroups(F4p(5)), H -> Size(H) = 10), IdGroup), " (D5=[10,1])");
P("false-order-18-trivial-centre-dihedral: groups of order 18 with trivial centre ", List(Filtered(AllSmallGroups(18), h -> Size(Centre(h)) = 1), h -> [SD(h), NElt(h,2), Set(List(AsList(h), Order))]));
Dg := D(4); C2h := CyclicGroup(2); sD := First(AsList(Dg), z -> Order(z) = 2 and not z in Centre(Dg));
autD := AutomorphismGroup(Dg); conjs := ConjugatorAutomorphism(Dg, sD);
psi := GroupHomomorphismByImages(C2h, autD, [C2h.1], [conjs]);
P("false-inequivalent-actions-differ: D4 x| C2 with conjugation by a reflection: IdGroup ", IdGroup(SemidirectProduct(C2h, psi, Dg)), " D4xC2 ", IdGroup(DirectProduct(Dg, C2h)), " conj by s nontrivial ", conjs <> IdentityMapping(Dg));
P("Ex 1: order 44 ", List(AllSmallGroups(44), SD), " order 52 ", List(AllSmallGroups(52), SD), "; elements of order 4 mod 13 ", Filtered([1..12], u -> OrderMod(u,13) = 4), " solutions t^4=1 mod 11 ", Filtered([1..10], t -> PowerMod(t,4,11) = 1),
  "; F52 twist 5: IdGroup <x->x+1, x->5x> ", IdGroup(Group(Aff(13,1,1), Aff(13,5,0))) = IdGroup(F4p(13)));
P("Ex 2: (a) normal Sylow 7 in all groups of order 28 ", ForAll(AllSmallGroups(28), h -> IsNormal(h, SylowSubgroup(h,7))), " (b) normal subgroup of order 4 in all ", ForAll(AllSmallGroups(28), h -> ForAny(NormalSubgroups(h), N -> Size(N) = 4)),
  " (c) order 20 normal of order 10 in all ", ForAll(AllSmallGroups(20), h -> ForAny(NormalSubgroups(h), N -> Size(N) = 10)), " (d) order 18 normal of order 9 in all ", ForAll(AllSmallGroups(18), h -> ForAny(NormalSubgroups(h), N -> Size(N) = 9)),
  "; D14, Dic7 Sylow 2 normal: ", List([D(14), Dic(7)], h -> IsNormal(h, SylowSubgroup(h,2))));
Gt := function(t) local F, f; return FPG(["a","b"], [f->f[1]^17, f->f[2]^8, f->f[2]*f[1]*f[2]^-1*f[1]^-t]); end;
P("Ex 3: powers of 2 mod 17 ", List([1..8], k -> 2^k mod 17), "; |G_t| t=2,4,8,15 ", List([2,4,8,15], t -> Size(Gt(t))), " IdGroups ", List([2,4,8,15], t -> IdGroup(Gt(t))), " |Z| ", List([2,4,8,15], t -> Size(Centre(Gt(t)))));
N3 := [["D10",D(10)],["Dic5",Dic(5)],["F20",F4p(5)]];
P("Ex 4: (a) #classes D10, Dic5, F20 ", List(N3, x -> Length(ConjugacyClasses(x[2]))), " (b) |Z| ", List(N3, x -> Size(Centre(x[2]))), " Sylow2 cyclic ", List(N3, x -> IsCyclic(SylowSubgroup(x[2],2))),
  " (c) order 18 nonabelian: OS ", List(L18{[3,4,5]}, x -> [x[1], OS(x[2]), Size(Centre(x[2])), NElt(x[2],9) > 0]));
P("Ex 5: (a) units mod 25 ", IdGroup(U(25)), " 2^10 mod 25 ", PowerMod(2,10,25), " (b) ", IdGroup(Group((1,2,3,4,5)(6,7), (2,5)(3,4))), " (c) ", IdGroup(Group((1,2,3,4,5), (2,5)(3,4)(6,7,8,9))),
  "  [C20=[20,2], D10=[20,4], Dic5=[20,1], F20=[20,3], C10xC2=[20,5]]");
P("Ex 6: (a) groups of order 44 without element of order 22 ", Number(AllSmallGroups(44), h -> NElt(h,22) = 0), " (b) order 52 without order 26 ", List(Filtered(AllSmallGroups(52), h -> NElt(h,26) = 0), h -> [SD(h), Set(List(AsList(h), Order))]));
P("Ex 7: order 99 ", List(AllSmallGroups(99), SD), " order 175 ", List(AllSmallGroups(175), SD));
P("Ex 8: Dic_p/Z = D_p and no subgroup D_p, p=3,5,7,11: ", List([3,5,7,11], p -> [QZ(Dic(p)) = IdGroup(D(p)), ForAny(ConjugacyClassesSubgroups(Dic(p)), c -> Size(Representative(c)) = 2*p and IdGroup(Representative(c)) = IdGroup(D(p)))]));
P("Ex 9: groups of order 28: subgroups of order 14 cyclic? ", List(AllSmallGroups(28), h -> [SD(h), List(Filtered(AllSubgroups(h), H -> Size(H) = 14), IsCyclic)]));
P("Ex 11: groups of order 28 with cyclic Sylow 2: ", List(Filtered(AllSmallGroups(28), h -> IsCyclic(SylowSubgroup(h,2))), SD));
P("Ex 12: n2 for C20, C10xC2, D10, Dic5, F20: ", List([C(20), DP(C(10),C(2)), D(10), Dic(5), F4p(5)], h -> NSub(h,4)));
P("Ex 13: primes p<50 with a group of order 4p with trivial centre: ", Filtered(Filtered([3..50], IsPrime), p -> ForAny(AllSmallGroups(4*p), h -> Size(Centre(h)) = 1)));
P("Ex 14: (a) primes 5<=p<=100: #subgroups of index 2 = 1 if Sylow 2 cyclic else 3: ", ForAll(Filtered([5..100], IsPrime), p -> ForAll(AllSmallGroups(4*p), h -> NSub(h, 2*p) = IfE(IsCyclic(SylowSubgroup(h,2)), 1, 3))),
  " (b) groups of order 12 with no subgroup of index 2: ", List(Filtered(AllSmallGroups(12), h -> NSub(h,6) = 0), SD));
P("Ex 15: nonabelian groups of order 75: ", Number(AllSmallGroups(75), h -> not IsAbelian(h)));
Inv2 := p -> Number(ConjugacyClasses(GL(2,p)), c -> Representative(c)^2 = One(Representative(c)));
P("Ex 16: (a) classes of M^2=I in GL2(F_p), p=3,5,7: ", List([3,5,7], Inv2), " solutions t^2=1 mod p^2: ", List([3,5,7], p -> Number([0..p^2-1], t -> (t^2 - 1) mod p^2 = 0)),
  " (b) gnu(2p^2) for odd primes p<=22: ", List(Filtered([3..22], IsPrime), p -> [p, NrSmallGroups(2*p^2)]), "; |Z| of C2p2, C2pxCp, D_p2, D_pxC_p, Dih for p=5: ",
  List([C(50), DP(C(10),C(5)), D(25), DP(D(5),C(5)), DihPP(5)], h -> Size(Centre(h))), " all distinct groups: ", Length(Set(List([C(50), DP(C(10),C(5)), D(25), DP(D(5),C(5)), DihPP(5)], IdGroup))));
ok17b := true; ok17a := []; ok17c := [];
for n in Filtered([2..500], n -> not n in [512,768]) do
  f := Collected(FactorsInt(n));
  if Length(f) = 2 and SortedList(List(f, x -> x[2])) = [1,2] then
    p := First(f, x -> x[2] = 2)[1]; q := First(f, x -> x[2] = 1)[1];
    for h in AllSmallGroups(n) do
      if not ForAny(NormalSubgroups(h), N -> IsAbelian(N) and IsAbelian(h/N)) then ok17b := false; fi;
      if not ForAny(NormalSubgroups(h), N -> Size(N) = p or Size(N) = q) then Add(ok17a, [n, IdGroup(h)]); fi;
      if p > q and not ForAny(NormalSubgroups(h), N -> Size(N) = p) then Add(ok17c, [n, IdGroup(h)]); fi;
    od;
  fi;
od;
P("Ex 17 sweep orders p^2 q <= 500: (a) groups with no normal subgroup of order p or q ", ok17a, " (b) always N with N, G/N abelian ", ok17b, " (c) p>q without normal subgroup of order p ", ok17c, "; the order-75 group is ", IdGroup(g75));
P("\n### 09-order-30.md");
# Twist of a group of order 2m (m odd) with an element a of order m: b a b^-1 = a^t for an involution b outside <a>.
# For an involution b, b = b^-1, so GAP's b*a*b^-1 equals the lesson's b a b^-1 in permutation groups as well.
Twist := function(G) local m, a, A, b; m := Size(G)/2; a := First(AsList(G), x -> Order(x) = m);
  if a = fail then return fail; fi; A := Group(a); b := First(AsList(G), x -> Order(x) = 2 and not x in A);
  return First([0..m-1], t -> b*a*b^-1 = a^t); end;
Sols := m -> Filtered([0..m-1], t -> (t^2 - 1) mod m = 0);
NIdx2 := G -> Number(LowIndexSubgroups(G, 2), H -> Index(G, H) = 2);
OddSetIsSub := function(G) local L; L := Filtered(AsList(G), x -> IsOddInt(Order(x))); return Length(L) = Size(G)/2 and Size(Group(L)) = Size(G)/2; end;
InvClasses := G -> Number(ConjugacyClasses(G), c -> Order(Representative(c)) = 2);
G30 := [["C30", C(30)], ["D15", D(15)], ["C5xS3", DP(C(5), S3)], ["C3xD5", DP(C(3), D(5))]];
P("pair-d15-and-c5-times-s3: twists D15, C5xS3 ", [Twist(G30[2][2]), Twist(G30[3][2])], "; solutions of t^2=1 mod 15 ", Sols(15), "; 14^2 mod 15, 11^2 mod 15 ", [14^2 mod 15, 11^2 mod 15]);
# Case 2 directly: a = (x, rho), b = (e, sigma) in C5 x S3, with S3 as permutations of 6..8 and C5 on 1..5
a := (1,2,3,4,5)*(6,7,8); b := (6,7);
P("pair Case 2 as permutations: lesson b a b^-1 = GAP a^b = a^t for t = ", First([0..14], t -> a^b = a^t), "; |<a,b>| ", Size(Group(a,b)), " IdGroup ", IdGroup(Group(a,b)), " = C5xS3 ", IdGroup(G30[3][2]));
P("twisted groups: t=4 gives ", IdGroup(G30[4][2]), " twist ", Twist(G30[4][2]), "; t=1 gives C30 twist ", Twist(G30[1][2]));
# Sweep of the two general theorems, orders 2m with m odd, 6 <= 2m <= 400.
sweep := Filtered([3,5..199], m -> true);
res := [true, true, true, true, true, true];
for m in sweep do
  k := Length(Set(FactorsInt(m)));
  half := []; 
  for G in AllSmallGroups(2*m) do
    if NIdx2(G) <> 1 then res[1] := [2*m, IdGroup(G)]; fi;
    if not OddSetIsSub(G) then res[2] := [2*m, IdGroup(G)]; fi;
    if not ForAll(AsList(G), x -> IsOddInt(Order(x)) or IsEvenInt(Order(x))) then res[3] := false; fi;
    t := Twist(G);
    if t <> fail then
      Add(half, t);
      m1 := Gcd(t-1, m); m2 := Gcd(t+1, m);
      z := IfE(t = 1, 2*m, m1);
      if Size(Centre(G)) <> z or NElt(G, 2) <> m2 then res[4] := [2*m, IdGroup(G), t]; fi;
      if t <> 1 then H := DP(C(m1), D(m2)); if IdGroup(H) <> IdGroup(G) then res[5] := [2*m, IdGroup(G), t]; fi; fi;
    fi;
  od;
  if Length(half) <> 2^k or Set(half) <> Sols(m) then res[6] := [2*m, half, Sols(m)]; fi;
  if (Length(half) = NrSmallGroups(2*m)) <> (NrSmallGroups(m) = 1) then res[6] := [2*m, "completeness"]; fi;
od;
P("twice-odd-index-two / twice-odd-with-cyclic-half sweep 2m = 6..398, m odd: [unique index-2 subgroup, odd-order elements form it, -, centre m1 & involutions m2, type C_m1 x D_m2, 2^k groups with twists = solutions and list complete iff all groups of order m cyclic] ", res);
P("twice-odd-with-cyclic-half part 2: t -> (gcd(t-1,m), gcd(t+1,m)) bijective onto coprime ordered factorisations, odd m <= 999: ",
  ForAll([3,5..999], m -> Set(List(Sols(m), t -> [Gcd(t-1,m), Gcd(t+1,m)])) = Set(Filtered(List(DivisorsInt(m), d -> [d, m/d]), p -> Gcd(p[1],p[2]) = 1)) and Length(Sols(m)) = 2^Length(Set(FactorsInt(m)))));
P("order-30: NrSmallGroups(30) ", NrSmallGroups(30), " IdGroups of the four ", List(G30, x -> IdGroup(x[2])), "; each has one subgroup of order 15, cyclic and normal: ", List(AllSmallGroups(30), h -> [NSub(h,15), IsCyclic(First(NormalSubgroups(h), N -> Size(N) = 15))]),
  "; twists ", List(G30, x -> Twist(x[2])), " centres ", List(G30, x -> Size(Centre(x[2]))));
P("eg-four-groups-of-order-30: [t, |Z|, #invol, #classes, #ord6, #ord10, #ord30, #ord3, #ord5, #ord15] ",
  List(G30, x -> [x[1], Twist(x[2]), Size(Centre(x[2])), NElt(x[2],2), Length(ConjugacyClasses(x[2])), NElt(x[2],6), NElt(x[2],10), NElt(x[2],30), NElt(x[2],3), NElt(x[2],5), NElt(x[2],15)]));
G66 := [["C66", C(66)], ["C3xD11", DP(C(3), D(11))], ["C11xS3", DP(C(11), S3)], ["D33", D(33)]];
G70 := [["C70", C(70)], ["C5xD7", DP(C(5), D(7))], ["C7xD5", DP(C(7), D(5))], ["D35", D(35)]];
P("eg-orders-66-and-70: solutions mod 33 ", Sols(33), " mod 35 ", Sols(35), "; NrSmallGroups 66, 70: ", [NrSmallGroups(66), NrSmallGroups(70)],
  "; 66: [twist, |Z|, #invol] ", List(G66, x -> [x[1], Twist(x[2]), Size(Centre(x[2])), NElt(x[2],2)]), "; 70: ", List(G70, x -> [x[1], Twist(x[2]), Size(Centre(x[2])), NElt(x[2],2)]),
  "; groups of order 33 and 35 cyclic: ", [NrSmallGroups(33), NrSmallGroups(35)]);
H21 := SmallGroup(21,1); F42 := Group(Aff(7,1,1), Aff(7,3,0));
G42 := [["C42", C(42)], ["C7xS3", DP(C(7), S3)], ["C3xD7", DP(C(3), D(7))], ["D21", D(21)], ["C2xH", DP(C(2), H21)], ["F42", F42]];
P("eg-order-42-outline: solutions mod 21 ", Sols(21), " NrSmallGroups(42) ", NrSmallGroups(42), "; [twist, |Z|, #invol, IdGroup] ", List(G42, x -> [x[1], Twist(x[2]), Size(Centre(x[2])), NElt(x[2],2), IdGroup(x[2])]),
  "; six distinct: ", Length(Set(List(G42, x -> IdGroup(x[2])))), "; F42 involutions are x -> -x+v: ", Set(Filtered(AsList(F42), z -> Order(z) = 2)) = Set(List([0..6], v -> Aff(7,6,v))));
P("false-twice-odd-cyclic-half: groups of order 2m (m odd, 2m <= 30) with no element of order m: ", List(Filtered(Concatenation(List([3,5..15], m -> AllSmallGroups(2*m))), h -> NElt(h, Size(h)/2) = 0), h -> [Size(h), SD(h)]));
P("false-four-times-odd-index-two: groups of order 4m (m odd, 4m <= 60) with no subgroup of index 2: ", List(Filtered(Concatenation(List([1,3..15], m -> AllSmallGroups(4*m))), h -> NIdx2(h) = 0), h -> [Size(h), SD(h)]));
P("false-squarefree-cyclic: smallest non-cyclic group of squarefree order ", First(Filtered([1..30], n -> ForAll(Collected(FactorsInt(n)), x -> x[2] = 1)), n -> ForAny(AllSmallGroups(n), h -> not IsCyclic(h))), "; non-cyclic groups of order 15, 33, 35, 65: ", List([15,33,35,65], n -> NrSmallGroups(n) - 1), "; order 30 non-cyclic: ", Number(AllSmallGroups(30), h -> not IsCyclic(h)));
P("false-nonabelian-order-30-centreless: centres of nonabelian groups of order 30 ", List(Filtered(AllSmallGroups(30), h -> not IsAbelian(h)), h -> [SD(h), Size(Centre(h))]), "; centres of nonabelian groups of order 6,10,14,21: ", List([6,10,14,21], n -> List(Filtered(AllSmallGroups(n), h -> not IsAbelian(h)), h -> Size(Centre(h)))));
a := (1,2,3)(4,5,6,7,8); bs := [(2,3)(5,8)(6,7), (2,3), (5,8)(6,7)];
P("Ex 1: (a) lesson b a b^-1 = GAP a^b; t = ", List(bs, b -> First([0..14], t -> a^b = a^t)), " IdGroups ", List(bs, b -> IdGroup(Group(a, b))), " [D15, C5xS3, C3xD5] = ", List(G30{[2,3,4]}, x -> IdGroup(x[2])),
  "; a^b1 = (1,3,2)(4,8,7,6,5) ", a^bs[1] = (1,3,2)(4,8,7,6,5), " a^b2 ", a^bs[2] = (1,3,2)(4,5,6,7,8), " a^b3 ", a^bs[3] = (1,2,3)(4,8,7,6,5),
  " (b) S8 has an element of order 30: ", 30 in List(ConjugacyClasses(SymmetricGroup(8)), c -> Order(Representative(c))), "; involutions of S8 commuting with a: ", Number(AsList(Centralizer(SymmetricGroup(8), a)), z -> Order(z) = 2));
P("Ex 2: (a) groups of order 50 with no element of order 25 ", List(Filtered(AllSmallGroups(50), h -> NElt(h,25) = 0), SD), "; C5xC10 elements of order 25 ", NElt(DP(C(5),C(10)),25),
  " (b) groups of order 30 with an involution commuting with an element of order 5 ", List(Filtered(AllSmallGroups(30), h -> ForAny(AsList(h), x -> Order(x) = 2 and ForAny(AsList(Centralizer(h, x)), y -> Order(y) = 5))), SD),
  "; same as having an element of order 10, all groups of order <= 200 with 10 | |G|: ", ForAll(Concatenation(List([10,20..200], AllSmallGroups)), h -> (NElt(h,10) > 0) = ForAny(AsList(h), x -> Order(x) = 2 and ForAny(AsList(Centralizer(h, x)), y -> Order(y) = 5))),
  " (c) elements of order 35 in the groups of order 70 ", List(AllSmallGroups(70), h -> NElt(h,35)));
ex3 := [true, true, true];
for m in [1,3..99] do for G in AllSmallGroups(2*m) do
  K := First(LowIndexSubgroups(G, 2), H -> Index(G, H) = 2);
  out := Filtered(AsList(G), x -> not x in K);
  if not ForAll(out, x -> ForAll(out, y -> x*y in K)) then ex3[1] := [2*m, IdGroup(G)]; fi;
  if not ForAll(Filtered(AsList(G), x -> IsOddInt(Order(x))), x -> x in K) then ex3[2] := [2*m, IdGroup(G)]; fi;
od; od;
W := DP(C(2), H21); KW := First(LowIndexSubgroups(W, 2), H -> Index(W, H) = 2);
P("Ex 3: sweep 2m <= 198, m odd: (a) x,y outside K => xy in K: ", ex3[1], " (d) odd-order elements (so odd-order subgroups) lie in K: ", ex3[2],
  "; (b) smallest odd order with a nonabelian group ", First([1,3..99], n -> ForAny(AllSmallGroups(n), h -> not IsAbelian(h))), ", C2x(C7:C3) index-2 subgroups ", NIdx2(W), " abelian ", IsAbelian(KW),
  " (c) C6 element outside K of order ", Order(First(AsList(C(6)), x -> Order(x) = 6)));
P("Ex 4: order 30: (a) normal subgroups of order 3 and 5 in all ", ForAll(AllSmallGroups(30), h -> ForAny(NormalSubgroups(h), N -> Size(N) = 3) and ForAny(NormalSubgroups(h), N -> Size(N) = 5)),
  " (b) groups with a normal subgroup of order 2 ", List(Filtered(AllSmallGroups(30), h -> ForAny(NormalSubgroups(h), N -> Size(N) = 2)), SD), " |Z(D15)| ", Size(Centre(G30[2][2])),
  " (c) groups with a normal subgroup of order 10 ", List(Filtered(AllSmallGroups(30), h -> ForAny(NormalSubgroups(h), N -> Size(N) = 10)), SD));
P("Ex 5: n3 in the groups of order 30 ", List(AllSmallGroups(30), h -> NSub(h,3)), "; 10 subgroups of order 3 would hold 10*2+1 = ", 10*2+1, " elements");
G130 := List(AllSmallGroups(130), h -> [SD(h), Size(Centre(h))]);
P("Ex 6: (a) order 130: ", G130, " NrSmallGroups ", NrSmallGroups(130), "; C13xD5, C5xD13 centres ", [Size(Centre(DP(C(13),D(5)))), Size(Centre(DP(C(5),D(13))))],
  " (b) order 210 groups with an element of order 105: ", Number(AllSmallGroups(210), h -> NElt(h,105) > 0), " centres ", SortedList(List(Filtered(AllSmallGroups(210), h -> NElt(h,105) > 0), h -> Size(Centre(h)))));
T90 := [["C90", C(90)], ["C9xD5", DP(C(9), D(5))], ["C5xD9", DP(C(5), D(9))], ["D45", D(45)]];
T126 := [["C126", C(126)], ["C7xD9", DP(C(7), D(9))], ["C9xD7", DP(C(9), D(7))], ["D63", D(63)]];
P("Ex 7: (a) solutions mod 45 ", Sols(45), " mod 63 ", Sols(63), " (b) [name, twist] order 90 ", List(T90, x -> [x[1], Twist(x[2])]), " order 126 ", List(T126, x -> [x[1], Twist(x[2])]),
  "; groups of order 90 with an element of order 45: ", Number(AllSmallGroups(90), h -> NElt(h,45) > 0), " of order 126 with one of order 63: ", Number(AllSmallGroups(126), h -> NElt(h,63) > 0),
  "; listed ones match those: ", Set(List(T90, x -> IdGroup(x[2]))) = Set(List(Filtered(AllSmallGroups(90), h -> NElt(h,45) > 0), IdGroup)), " ", Set(List(T126, x -> IdGroup(x[2]))) = Set(List(Filtered(AllSmallGroups(126), h -> NElt(h,63) > 0), IdGroup)),
  " (c) C3xC30 has an element of order 45: ", NElt(DP(C(3),C(30)),45) > 0);
P("Ex 8: (a) C9xD5 ~ C3xD15 ", IdGroup(DP(C(9),D(5))) = IdGroup(DP(C(3),D(15))), " centres ", [Size(Centre(DP(C(9),D(5)))), Size(Centre(DP(C(3),D(15))))], " exponents ", [Exponent(DP(C(9),D(5))), Exponent(DP(C(3),D(15)))],
  " (b) S3xD5 ~ C2xD15 ", IdGroup(DP(S3,D(5))) = IdGroup(DP(C(2),D(15))), " centres ", [Size(Centre(DP(S3,D(5)))), Size(Centre(DP(C(2),D(15))))],
  " (c) C2xD15 ~ D30 ", IdGroup(DP(C(2),D(15))) = IdGroup(D(30)));
P("Ex 9: line A, lesson (x g3x)(x g2x)(x gx) right to left = GAP (1,2)*(1,3)*(1,4) = ", (1,2)*(1,3)*(1,4), " (the 4-cycle x->gx->g2x->g3x is (1,2,3,4)); sign -1: ", SignPerm((1,2,3,4)),
  "; sweep 4m <= 300, m odd, groups with an element of order 4 have a subgroup of index 2: ", ForAll(Concatenation(List([1,3..75], m -> AllSmallGroups(4*m))), h -> NElt(h,4) = 0 or NIdx2(h) > 0),
  "; line D false: lambda_g^2 = id for g of order 4? no, g^2 <> e; line G: <g> Sylow 2 when 4m, m odd: true");
ex11 := First([1,3..49], m -> ForAny(Pairs(AllSmallGroups(2*m)), pr -> NElt(pr[1],2) = NElt(pr[2],2) and Size(Centre(pr[1])) = Size(Centre(pr[2]))));
P("Ex 11: smallest 2m (m odd) with two groups agreeing in #involutions and |Z|: ", 2*ex11, "; such pairs: ", List(Filtered(Pairs(AllSmallGroups(2*ex11)), pr -> NElt(pr[1],2) = NElt(pr[2],2) and Size(Centre(pr[1])) = Size(Centre(pr[2]))), pr -> [SD(pr[1]), SD(pr[2]), NElt(pr[1],2), Size(Centre(pr[1]))]));
NNSub := function(G, n) return List(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = n), c -> [Size(c), Size(c) = 1]); end;
P("Ex 12: [group, subgroups of order 6 as [class size, normal], of order 10] ", List(G30, x -> [x[1], NNSub(x[2], 6), NNSub(x[2], 10)]));
AllOutInv := function(G) local K; K := First(LowIndexSubgroups(G, 2), H -> Index(G, H) = 2); return ForAll(AsList(G), x -> x in K or Order(x) = 2); end;
P("Ex 13(b): order 30 ", List(Filtered(AllSmallGroups(30), AllOutInv), SD), " order 18 ", List(Filtered(AllSmallGroups(18), AllOutInv), SD), "; #invol of order 18 groups ", List(AllSmallGroups(18), h -> [SD(h), NElt(h,2)]));
P("Ex 14: (a) D_m, C_2m involutions m=3,5,7,9,15 ", List([3,5,7,9,15], m -> [NElt(D(m),2), NElt(C(2*m),2)]), " order 18 [#invol, #classes of invol] ", List(L18, x -> [x[1], NElt(x[2],2), InvClasses(x[2])]), " order 30 ", List(G30, x -> [x[1], NElt(x[2],2), InvClasses(x[2])]),
  " (b,c) sweep 2m <= 398, m odd: one class of involutions, count odd and dividing m: ", ForAll(Concatenation(List([1,3..199], m -> AllSmallGroups(2*m))), h -> InvClasses(h) = 1 and IsOddInt(NElt(h,2)) and (Size(h)/2) mod NElt(h,2) = 0),
  " (d) V4, D6: #invol, #classes ", [[NElt(V4,2), InvClasses(V4)], [NElt(D(6),2), InvClasses(D(6))]], "; centraliser of involution in C5xS3 ", IdGroup(Centralizer(G30[3][2], First(AsList(G30[3][2]), z -> Order(z) = 2))));
P("Ex 15: NrSmallGroups(42) ", NrSmallGroups(42), " groups with nonabelian index-2 subgroup ", List(Filtered(AllSmallGroups(42), h -> not IsAbelian(First(LowIndexSubgroups(h,2), H -> Index(h,H) = 2))), h -> [IdGroup(h), Size(Centre(h)), NElt(h,2)]),
  " C2xH ", IdGroup(W), " F42 ", IdGroup(F42), "; in those groups a subgroup of order 6 is cyclic: ", List(Filtered(AllSmallGroups(42), h -> not IsAbelian(First(LowIndexSubgroups(h,2), H -> Index(h,H) = 2))), h -> List(Filtered(AllSubgroups(h), L -> Size(L) = 6), IsCyclic)));
P("\n### 10-orders-16-to-31-and-counting.md");
GnuOK := n -> not n in [512, 768] and n < 2000;
P("pair-order-15-and-order-16: cubes of 1..4 mod 5 ", List([1..4], t -> t^3 mod 5), "; abelian groups of order 16 ", Number(AllSmallGroups(16), IsAbelian), " partitions of 4 ", NrPartitions(4),
  "; involutions D8 (order 16), Q16 ", [NElt(D(8),2), NElt(Dic(4),2)], "; gcd(15,phi(15)), gcd(16,phi(16)) ", [Gcd(15,Phi(15)), Gcd(16,Phi(16))], " phi(5), phi(8), phi(9) ", [Phi(5), Phi(8), Phi(9)],
  "; gnu 15,16,17,18,32 ", List([15,16,17,18,32], NrSmallGroups), " abelian groups of order 32 ", Number(AllSmallGroups(32), IsAbelian));
Hm := function(a,b,c) return [[1,a,c],[0,1,b],[0,0,1]]*Z(3)^0; end;
H3 := Group(Hm(1,0,0), Hm(0,1,0));
C9C3 := FPG(["a","b"], [f->f[1]^9, f->f[2]^3, f->f[2]*f[1]*f[2]^-1*f[1]^-4]);
G27 := [["C27", C(27)], ["C9xC3", DP(C(9),C(3))], ["C3^3", ElementaryAbelianGroup(27)], ["H3", H3], ["C9:C3", C9C3]];
P("order-27: H3 product rule M(a,b,c)M(a',b',c') = M(a+a',b+b',c+c'+ab') for all triples: ", ForAll(Tuples([0,1,2],6), x -> Hm(x[1],x[2],x[3])*Hm(x[4],x[5],x[6]) = Hm(x[1]+x[4], x[2]+x[5], x[3]+x[6]+x[1]*x[5])),
  "; 4^3 mod 9 ", 4^3 mod 9, " solutions of t^3 = 1 mod 9 ", Filtered([0..8], t -> PowerMod(t,3,9) = 1), " 4+16+64 = 84 mod 9 ", 84 mod 9, "; NrSmallGroups(27) ", NrSmallGroups(27), " the five distinct and exhaustive ", Set(List(G27, x -> IdGroup(x[2]))) = Set(List(AllSmallGroups(27), IdGroup)),
  "; nonabelian: [exponent, |Z|, G/Z] ", List(G27{[4,5]}, x -> [x[1], Exponent(x[2]), Size(Centre(x[2])), QZ(x[2])]));
P("cyclic-orders: n <= 1999 (512, 768 and orders NrSmallGroups lacks skipped): gnu(n)=1 iff gcd(n,phi(n))=1: ", ForAll(Filtered([1..1999], n -> GnuOK(n) and SMALL_AVAILABLE(n) <> fail), n -> (NrSmallGroups(n) = 1) = (Gcd(n, Phi(n)) = 1)),
  "; conditions 2 and 3 agree for n <= 20000: ", ForAll([1..20000], n -> (Gcd(n, Phi(n)) = 1) = (ForAll(Collected(FactorsInt(n)), x -> x[2] = 1 or n = 1) and not ForAny(Filtered(Set(FactorsInt(n)), p -> p > 1), p -> ForAny(Set(FactorsInt(n)), q -> (q - 1) mod p = 0)))));
P("gnu-doubling: gnu(n) <= gnu(nm) for nm <= 1000 where available: ", ForAll(Filtered(Cartesian([1..500],[2..500]), x -> x[1]*x[2] <= 1000 and GnuOK(x[1]*x[2]) and SMALL_AVAILABLE(x[1]*x[2]) <> fail), x -> NrSmallGroups(x[1]) <= NrSmallGroups(x[1]*x[2])),
  "; G -> G x C_m injective on classes for n <= 32, m = 2, 3, 4 (n*m <= 100): ", ForAll(Filtered(Cartesian([1..32],[2,3,4]), x -> x[1]*x[2] <= 100 and x[1]*x[2] <> 64 or x[1]*x[2] = 64), x -> Length(Set(List(AllSmallGroups(x[1]), g -> IdGroup(DirectProduct(g, C(x[2])))))) = NrSmallGroups(x[1])));
P("orders-16-to-31: gnu(16..31) ", List([16..31], NrSmallGroups), " sum ", Sum([16..31], NrSmallGroups), " sum to 31 ", Sum([1..31], NrSmallGroups),
  "; proof-assemble: orders with written proofs sum ", Sum(Difference([17..31], [24]), NrSmallGroups), "; every group of order 2..59 has a normal subgroup of prime index: ", ForAll(Concatenation(List([2..59], AllSmallGroups)), g -> ForAny(NormalSubgroups(g), N -> IsPrimeInt(Index(g, N)))));
F20 := F4p(5); H21b := SmallGroup(21,1);
Named := [[18, [C(18), DP(C(6),C(3)), D(9), DP(S3,C(3)), DihPP(3)]], [20, [C(20), DP(C(10),C(2)), D(10), Dic(5), F20]], [21, [C(21), H21b]], [22, [C(22), D(11)]], [25, [C(25), DP(C(5),C(5))]], [26, [C(26), D(13)]],
  [27, List(G27, x -> x[2])], [28, [C(28), DP(C(14),C(2)), D(14), Dic(7)]], [30, [C(30), D(15), DP(C(5),S3), DP(C(3),D(5))]]];
P("eg-table-16-to-31: named lists distinct and exhaustive at 18,20,21,22,25,26,27,28,30: ", List(Named, x -> [x[1], Length(Set(List(x[2], IdGroup))) = NrSmallGroups(x[1]) and Length(x[2]) = NrSmallGroups(x[1])]),
  "; C7:C3 twist 2: ", IdGroup(FPG(["a","b"], [f->f[1]^7, f->f[2]^3, f->f[2]*f[1]*f[2]^-1*f[1]^-2])) = IdGroup(H21b));
SD16 := FPG(["a","b"], [f->f[1]^8, f->f[2]^2, f->f[2]*f[1]*f[2]^-1*f[1]^-3]);
M16 := FPG(["a","b"], [f->f[1]^8, f->f[2]^2, f->f[2]*f[1]*f[2]^-1*f[1]^-5]);
C4C4m := FPG(["a","b"], [f->f[1]^4, f->f[2]^4, f->f[2]*f[1]*f[2]^-1*f[1]]);
C4C2C2 := FPG(["a","c","d"], [f->f[1]^4, f->f[2]^2, f->f[3]^2, f->Comm(f[1],f[2]), f->Comm(f[3],f[2]), f->f[3]*f[1]*f[3]^-1*(f[1]*f[2])^-1]);
Xm := [[0,1],[1,0]]; Zm := [[1,0],[0,-1]]; iI := E(4)*[[1,0],[0,1]];
C4D4 := Group(Xm, Zm, iI); DXZ := Group(Xm, Zm); CI := Group(iI);
O16 := [["C16",C(16)],["C8xC2",DP(C(8),C(2))],["C4xC4",DP(C(4),C(4))],["C4xC2xC2",DP(C(4),C(2),C(2))],["C2^4",ElementaryAbelianGroup(16)],["C2xD4",DP(C(2),D(4))],["C2xQ8",DP(C(2),Q8)],
  ["D8",D(8)],["Q16",Dic(4)],["SD16",SD16],["M16",M16],["C4:C4",C4C4m],["(C4xC2):C2",C4C2C2],["C4oD4",C4D4]];
P("eg-order-16-families: orders ", List(O16, x -> Size(x[2])), " distinct and exhaustive ", Set(List(O16, x -> IdGroup(x[2]))) = Set(List(AllSmallGroups(16), IdGroup)),
  "; with element of order 8 ", List(Filtered(O16, x -> NElt(x[2],8) + NElt(x[2],16) > 0), x -> x[1]), "; families 3,4 indecomposable ", List(O16{[8..14]}, x -> Length(DirectFactorsOfGroup(x[2])) = 1),
  " nonabelian (families 2-4) ", ForAll(O16{[6..14]}, x -> not IsAbelian(x[2])), "; <X,Z> order and D4 ", [Size(DXZ), IdGroup(DXZ) = IdGroup(D(4))], " <iI> central order ", [Size(CI), IsSubset(Centre(C4D4), CI)], " meet ", Size(Intersection(DXZ, CI)),
  "; automorphism a->ac, c->c of C4xC2 has order 2 (C4C2C2 is order 16) ", Size(C4C2C2));
C3C8 := FPG(["a","b"], [f->f[1]^3, f->f[2]^8, f->f[2]*f[1]*f[2]^-1*f[1]]);
C3D4 := FPG(["a","r","s"], [f->f[1]^3, f->f[2]^4, f->f[3]^2, f->(f[3]*f[2])^2, f->f[2]*f[1]*f[2]^-1*f[1], f->Comm(f[3],f[1])]);
C3D4cyc := FPG(["a","r","s"], [f->f[1]^3, f->f[2]^4, f->f[3]^2, f->(f[3]*f[2])^2, f->Comm(f[2],f[1]), f->f[3]*f[1]*f[3]^-1*f[1]]);
O24 := [["C24",C(24)],["C12xC2",DP(C(12),C(2))],["C6xC2xC2",DP(C(6),C(2),C(2))],["C2xA4",DP(C(2),A4)],["C2xD6",DP(C(2),D(6))],["C2xDic3",DP(C(2),Dic(3))],["C3xD4",DP(C(3),D(4))],["C3xQ8",DP(C(3),Q8)],["C4xS3",DP(C(4),S3)],
  ["S4",S4],["SL23",SL(2,3)],["D12",D(12)],["Dic6",Dic(6)],["C3:C8",C3C8],["C3:D4",C3D4]];
P("eg-order-24-families: orders ", Set(List(O24, x -> Size(x[2]))), " distinct and exhaustive ", Set(List(O24, x -> IdGroup(x[2]))) = Set(List(AllSmallGroups(24), IdGroup)),
  "; families 2,3 nonabelian ", ForAll(O24{[4..15]}, x -> not IsAbelian(x[2])), " family 3 indecomposable ", List(O24{[10..15]}, x -> Length(DirectFactorsOfGroup(x[2])) = 1),
  "; C2xD6 = C2xC2xS3 ", IdGroup(DP(C(2),D(6))) = IdGroup(DP(C(2),C(2),S3)), "; C3:D4 with cyclic kernel = D12 ", IdGroup(C3D4cyc) = IdGroup(D(12)),
  "; kernel of the action in C3:D4 is V4: ", IdGroup(Centralizer(Image(IsomorphismPermGroup(C3D4)), Image(IsomorphismPermGroup(C3D4), C3D4.1)) / Group(Image(IsomorphismPermGroup(C3D4), C3D4.1))),
  "; order statistics of the 15 distinct: ", Length(Set(List(O24, x -> OS(x[2])))), " (all groups of order 24: ", Length(Set(List(AllSmallGroups(24), OS))), ")");
P("eg-order-27-invariants: [abelian, exponent, |Z|, #ord3, #subgroups of order 3, #ord9] ", List(G27, x -> [x[1], IsAbelian(x[2]), Exponent(x[2]), Size(Centre(x[2])), NElt(x[2],3), NSub(x[2],3), NElt(x[2],9)]));
P("eg-why-powers-of-two: sum gnu(1..50) ", Sum([1..50], NrSmallGroups), "; gnu(16)+gnu(32)+gnu(48) ", NrSmallGroups(16)+NrSmallGroups(32)+NrSmallGroups(48), "; orders divisible by 8 up to 50 ", List([8,16..48], NrSmallGroups), " sum ", Sum([8,16..48], NrSmallGroups),
  "; primes up to 50 ", Number([1..50], IsPrime), "; abelian groups of order 2^k k=1..5 ", List([1..5], NrPartitions), " gnu(2^k) ", List([1..5], k -> NrSmallGroups(2^k)));
P("false-one-group-iff-prime: composite n <= 50 with gnu 1 ", Filtered([4..50], n -> not IsPrime(n) and NrSmallGroups(n) = 1), "; orders n <= 14 with one group ", Filtered([1..14], n -> NrSmallGroups(n) = 1));
P("false-exponent-three-abelian: H3 exponent ", Exponent(H3), " abelian ", IsAbelian(H3), "; smallest nonabelian group of exponent 3: order ", First([1..81], n -> ForAny(AllSmallGroups(n), g -> Exponent(g) = 3 and not IsAbelian(g))));
N1 := Group(Hm(0,1,0), Hm(0,0,1)); K1 := Group(Hm(1,0,0)); A9 := Subgroup(C9C3, [C9C3.1]); B3 := Subgroup(C9C3, [C9C3.2]);
P("false-p-cubed-same-shape: H3: {(0,b,c)} normal ", IsNormal(H3, N1), " complement {(a,0,0)} ", [Size(Intersection(N1,K1)), Size(N1)*Size(K1)], "; C9:C3: <a> normal ", IsNormal(C9C3, A9), " <b> order ", Size(B3), " meet ", Size(Intersection(A9,B3)),
  "; subgroups of order 3 in H3, C9:C3 ", [NSub(H3,3), NSub(C9C3,3)], "; Q8 subgroups of order 2 ", NSub(Q8,2), " complement to a subgroup of order 4 in Q8 ", ForAny(AllSubgroups(Q8), H -> Size(H) = 2 and ForAny(AllSubgroups(Q8), K -> Size(K) = 4 and Size(Intersection(H,K)) = 1)),
  "; p-th power map a homomorphism in the nonabelian groups of order p^3, p=3,5,7: ", List([3,5,7], p -> List(Filtered(AllSmallGroups(p^3), g -> not IsAbelian(g)), g -> ForAll(AsList(g), x -> ForAll(AsList(g), y -> (x*y)^p = x^p*y^p)))));
P("false-all-abelian-means-cyclic: orders 4, 9, 45 all abelian ", List([4,9,45], n -> ForAll(AllSmallGroups(n), IsAbelian)), " but not all cyclic ", List([4,9,45], n -> NrSmallGroups(n) > 1), "; C15xC3 cyclic ", IsCyclic(DP(C(15),C(3))),
  "; squarefree n <= 500 with all groups abelian are all cyclic: ", ForAll(Filtered([1..500], n -> ForAll(Collected(FactorsInt(n)), x -> x[2] = 1)), n -> not ForAll(AllSmallGroups(n), IsAbelian) or NrSmallGroups(n) = 1));
A36 := Filtered(AllSmallGroups(36), IsAbelian);
P("Ex 1: abelian groups of orders 36,40,45,48,50 ", List([36,40,45,48,50], n -> Number(AllSmallGroups(n), IsAbelian)), "; order 36 abelian invariants ", List(A36, AbelianInvariants));
P("Ex 2: involutions S4, SL(2,3), C2xA4 ", [NElt(S4,2), NElt(SL(2,3),2), NElt(DP(C(2),A4),2)], " centres ", [Size(Centre(S4)), Size(Centre(SL(2,3))), Size(Centre(DP(C(2),A4)))]);
P("Ex 3: x^i y = phi^i(y) x^i for i=0..3 in a sample (D4 with M = <r>, x = s): ", ForAll(AsList(Group((1,2,3,4))), y -> ForAll([0..3], i -> (1,3)^i * y = ((1,3)^i * y * (1,3)^-i) * (1,3)^i)), " (identity holds by definition of phi)");
P("Ex 4: (a) 561 = ", FactorsInt(561), " phi ", Phi(561), " gcd ", Gcd(561, Phi(561)), " gnu ", NrSmallGroups(561), " (b) 2015 = ", FactorsInt(2015), " gnu ", NrSmallGroups(2015), "; order of 2 mod 31 ", OrderMod(2,31),
  "; C31:C5 nonabelian ", not IsAbelian(FPG(["a","b"], [f->f[1]^31, f->f[2]^5, f->f[2]*f[1]*f[2]^-1*f[1]^-2])), " order ", Size(FPG(["a","b"], [f->f[1]^31, f->f[2]^5, f->f[2]*f[1]*f[2]^-1*f[1]^-2])));
P("Ex 5: C2xQ8, C4:C4: OS ", [OS(DP(C(2),Q8)), OS(C4C4m)], " |Z| ", [Size(Centre(DP(C(2),Q8))), Size(Centre(C4C4m))], " #squares ", [Sq(DP(C(2),Q8)), Sq(Image(IsomorphismPermGroup(C4C4m)))],
  " not isomorphic ", IdGroup(DP(C(2),Q8)) <> IdGroup(C4C4m), "; all pairs of order 16 agreeing in OS and |Z|: ", List(Filtered(Pairs(AllSmallGroups(16)), pr -> OS(pr[1]) = OS(pr[2]) and Size(Centre(pr[1])) = Size(Centre(pr[2]))), pr -> [SD(pr[1]), SD(pr[2]), Sq(pr[1]), Sq(pr[2])]));
L6 := Filtered([1..50], n -> Gcd(n, Phi(n)) = 1);
P("Ex 6: n <= 50 with gcd(n,phi(n))=1 ", L6, " count ", Length(L6), " = {n : gnu(n)=1} ", L6 = Filtered([1..50], n -> NrSmallGroups(n) = 1), " even ones ", Filtered(L6, IsEvenInt));
P("Ex 7: gnu(21) ", NrSmallGroups(21), " 3 | 7-1 ", (7-1) mod 3 = 0, " phi(21) ", Phi(21));
S3GL := SylowSubgroup(GL(3,3), 3);
P("Ex 8: |GL3(F3)| ", Size(GL(3,3)), " Sylow 3 order ", Size(S3GL), " IdGroup ", IdGroup(S3GL), " = H3 ", IdGroup(H3), " exponent ", Exponent(S3GL));
P("Ex 9: gnu(15), gnu(30) ", [NrSmallGroups(15), NrSmallGroups(30)], "; odd n <= 499 with gnu(n)=1: gnu(2n)=2 exactly when n prime: ", ForAll(Filtered([3,5..499], n -> NrSmallGroups(n) = 1), n -> (NrSmallGroups(2*n) = 2) = IsPrime(n)),
  "; gnu(2p) for p=3,5,7,11,13 ", List([3,5,7,11,13], p -> NrSmallGroups(2*p)));
P("Ex 10: 85 mod 3 ", 85 mod 3, "; divisors of 15 that are 1 mod 17 ", Filtered(DivisorsInt(15), d -> d mod 17 = 1), " gcd(255,16) ", Gcd(255,16), " gnu(255) ", NrSmallGroups(255), " n_3 in groups of order 255 ", List(AllSmallGroups(255), g -> NSub(g,3)));
P("Ex 11: gnu(2n) >= gnu(n)+1 for odd 3 <= n <= 499: ", ForAll([3,5..499], n -> NrSmallGroups(2*n) >= NrSmallGroups(n) + 1), "; n=1: gnu(1), gnu(2) ", [NrSmallGroups(1), NrSmallGroups(2)]);
SD32 := FPG(["a","b"], [f->f[1]^16, f->f[2]^2, f->f[2]*f[1]*f[2]^-1*f[1]^-7]);
M32 := FPG(["a","b"], [f->f[1]^16, f->f[2]^2, f->f[2]*f[1]*f[2]^-1*f[1]^-9]);
O32 := [["C32",C(32)],["C16xC2",DP(C(16),C(2))],["D16",D(16)],["Q32",Dic(8)],["SD32",SD32],["M32",M32]];
P("Ex 12: groups of order 32 with an element of order 16: ", Number(AllSmallGroups(32), g -> NElt(g,16) + NElt(g,32) > 0), "; the six listed match them ", Set(List(O32, x -> IdGroup(x[2]))) = Set(List(Filtered(AllSmallGroups(32), g -> NElt(g,16) + NElt(g,32) > 0), IdGroup)),
  "; solutions t^2=1 mod 16 ", Sols(16), "; involutions D16, SD32, M32, Q32 ", List(O32{[3,5,6,4]}, x -> NElt(x[2],2)));
P("Ex 13: n <= 300 with gcd(n,phi(n)) > 1 have a non-cyclic group: ", ForAll(Filtered([1..300], n -> Gcd(n, Phi(n)) > 1), n -> NrSmallGroups(n) > 1));
GL25 := GL(2,5);
P("Ex 14: gnu at 33,34,35,38,39,44,46,50,51,52: ", List([33,34,35,38,39,44,46,50,51,52], NrSmallGroups), "; classes of A with A^2=I in GL2(F5) ", Number(ConjugacyClasses(GL25), c -> Representative(c)^2 = One(GL25)),
  " x^2=1 in (Z/25)^x ", Number([1..24], x -> Gcd(x,25) = 1 and x^2 mod 25 = 1), "; named five of order 50 ", Set(List([C(50), D(25), DP(C(5),C(5),C(2)), DihPP(5), DP(C(5),D(5))], IdGroup)) = Set(List(AllSmallGroups(50), IdGroup)));
Gbeta := function(r, s, B) local elts, mul, n, beta, gens;
  beta := function(v, w) local res, i, j; res := ListWithIdenticalEntries(s, 0); for i in [1..r] do for j in [1..r] do if v[i]*w[j] mod 2 = 1 then res := (res + B[(i-1)*r+j]) mod 2; fi; od; od; return res; end;
  elts := List(Tuples([0,1], r+s), x -> [x{[1..r]}, x{[r+1..r+s]}]);
  mul := function(x, y) return [(x[1]+y[1]) mod 2, (x[2]+y[2]+beta(x[1],y[1])) mod 2]; end;
  n := Length(elts);
  gens := List(elts, g -> PermList(List([1..n], i -> Position(elts, mul(elts[i], g)))));
  return Group(gens); end;
Betas := function(k) local res, r, s, B; res := [];
  for r in [0..k] do s := k - r; if r = 0 or s = 0 then Add(res, IdGroup(ElementaryAbelianGroup(2^k))); else
    for B in Tuples(Tuples([0,1], s), r*r) do Add(res, IdGroup(Gbeta(r, s, B))); od; fi; od; return Set(res); end;
b8 := Betas(3); b16 := Betas(4);
P("Ex 15: (b) order 8 groups G(beta) ", List(b8, x -> SD(SmallGroup(x))), "; order 16: ", Length(b16), " groups; equals those of exponent dividing 4: ", b16 = Set(List(Filtered(AllSmallGroups(16), g -> 4 mod Exponent(g) = 0), IdGroup)), " (count ", Number(AllSmallGroups(16), g -> 4 mod Exponent(g) = 0), ")",
  "; specific betas r=2,s=1: v1v1' ", SD(Gbeta(2,1,[[1],[0],[0],[0]])), " v1v2' ", SD(Gbeta(2,1,[[0],[1],[0],[0]])), " v1v1'+v1v2'+v2v2' ", SD(Gbeta(2,1,[[1],[1],[0],[1]])),
  " (c) max r^2 s at k=3..12 near r=2k/3: ", List([3..12], k -> [k, Maximum(List([0..k], r -> r^2*(k-r))), 4*k^3/27]));
P("\n### 11-simple-groups-up-to-200.md");
PPart := function(n, p) local a; a := 1; while n mod (a*p) = 0 do a := a*p; od; return a; end;
Allowed := function(n, p) return Filtered(DivisorsInt(n / PPart(n, p)), d -> d mod p = 1); end;
IsPrimePow := n -> n > 1 and Length(Set(FactorsInt(n))) = 1;
T2 := n -> n mod 4 = 2; T3 := n -> ForAny(Set(FactorsInt(n)), p -> Allowed(n, p) = [1]);
T4 := n -> ForAny(Set(FactorsInt(n)), p -> not ForAny(Allowed(n, p), d -> d > 1 and (Factorial(d)/2) mod n = 0));
Left := function(n) return List(Set(FactorsInt(n)), p -> [p, Filtered(Allowed(n, p), d -> d > 1 and (Factorial(d)/2) mod n = 0)]); end;
Sieve := function(lo, hi) local L, n, r; r := [[], [], [], [], [], []];
  for n in [lo..hi] do if n = 1 then Add(r[1], n); elif IsPrime(n) then Add(r[2], n); elif IsPrimePow(n) then Add(r[3], n); elif T2(n) then Add(r[4], n); elif T3(n) then Add(r[5], n); elif T4(n) then Add(r[6], n); fi; od; return r; end;
Pass := function(lo, hi) return Filtered([lo..hi], n -> n > 1 and not IsPrimePow(n) and not T2(n) and not T3(n) and not T4(n)); end;
NSyl := function(G, p) local S; S := SylowSubgroup(G, p); return Index(G, Normalizer(G, S)); end;
NSylAct := function(G, p) local S, act; S := SylowSubgroup(G, p); act := ActionHomomorphism(G, ConjugateSubgroups(G, S), OnPoints); return Size(Kernel(act)); end;
S4C3 := DP(S4, C(3));
P("pair-order-84-and-order-72: divisors of 12 mod 7 ", List(DivisorsInt(12), d -> d mod 7), "; n7 = 1 in all groups of order 84 ", ForAll(AllSmallGroups(84), g -> NSyl(g, 7) = 1), "; allowed n3 at 72 ", Allowed(72, 3),
  "; groups of order 72 with n3 = 4: ", Number(AllSmallGroups(72), g -> NSyl(g,3) = 4), " none simple ", not ForAny(AllSmallGroups(72), IsSimple), "; S4 x C3: n3 ", NSyl(S4C3, 3), " kernel of the action on Sylow 3 has order ", NSylAct(S4C3, 3));
P("simple-order-filters: sweep of all groups of order <= 1000 (512, 768 skipped; nonsolvable groups taken from the library, a nonabelian simple group being nonsolvable), nonabelian simple ones pass T1-T4 and n_p > 1 and n | n_p!/2: ",
  ForAll(Filtered([2..1000], n -> not n in [512, 768] and not IsPrimePow(n)), n -> ForAll(Filtered(AllSmallGroups(n, IsSolvable, false), g -> IsSimple(g) and not IsAbelian(g)), g -> not T2(n) and ForAll(Set(FactorsInt(n)), p -> NSyl(g,p) > 1 and (Factorial(NSyl(g,p))/2) mod n = 0))),
  "; nonabelian simple groups of order <= 1000 have orders ", Filtered(Filtered([2..1000], n -> not n in [512, 768] and not IsPrimePow(n) and not T2(n) and not T3(n)), n -> ForAny(AllSmallGroups(n, IsSolvable, false), IsSimple)));
sv := Sieve(1, 200);
P("eg-sieve-table: [1, primes, other prime powers, T2, T3, T4] counts ", List(sv, Length), " total composite non-prime-power ", Sum(List(sv{[4..6]}, Length)) + Length(Pass(1,200)), "; other prime powers ", sv[3], "; T3 list ", sv[5], "; T4 list ", sv[6], "; passes ", Pass(1, 200),
  "; T2 = all 4j+2 from 6 to 198 ", sv[4] = [6,10..198]);
P("eg-sieve-table values left: ", List(Filtered(Pass(1,200), n -> n >= 60), n -> [n, Left(n)]));
A5g := AlternatingGroup(5);
P("eg-sieve: A5 n2, n3, n5 ", List([2,3,5], p -> NSyl(A5g,p)), "; simple-up-to-200: nonabelian simple groups of order <= 200: ", List(Filtered(Concatenation(List(Filtered([60..200], n -> not IsPrimePow(n)), AllSmallGroups)), g -> IsSimple(g) and not IsAbelian(g)), IdGroup),
  " PSL(2,7) ", IdGroup(PSL(2,7)), " A5 ", IdGroup(A5g), "; primes <= 199: ", Number([1..199], IsPrime));
P("no-simple-of-order-120/180/105/132/144: groups of these orders that are simple: ", List([105,120,132,144,180], n -> Number(AllSmallGroups(n), IsSimple)), "; allowed n5 at 120 ", Allowed(120,5), " at 180 ", Allowed(180,5), " n3 at 180 ", Allowed(180,3),
  " n7, n5 at 105 ", [Allowed(105,7), Allowed(105,5)], " n11, n3 at 132 ", [Allowed(132,11), Allowed(132,3)], " 15*6+21*4 = ", 15*6+21*4, " 12*10+22*2 = ", 12*10+22*2);
A6g := AlternatingGroup(6);
P("order 120 proof B: 5-cycles in A6 ", NElt(A6g,5), " = 6*4! ", 6*Factorial(4), "; A6 subgroups of index 2, 3, 4: ", List([2,3,4], k -> NSub(A6g, 360/k)), "; order 180: odd-order elements of A6 ", Number(AsList(A6g), x -> IsOddInt(Order(x))), " = 1+40+40+144 ", [NElt(A6g,3)], " 3-cycles ", Number(AsList(A6g), x -> NrMovedPoints(x) = 3), ", products of two 3-cycles ", Number(AsList(A6g), x -> Order(x) = 3 and NrMovedPoints(x) = 6),
  "; multiples of 9 dividing 180 ", Filtered(DivisorsInt(180), d -> d mod 9 = 0), " and 144 ", Filtered(DivisorsInt(144), d -> d mod 9 = 0), "; 80+144+1 = ", 80+144+1);
P("eg-order-144: allowed n3 ", Allowed(144,3), " n2 ", Allowed(144,2), " left ", Left(144), "; (16-1) mod 9 ", 15 mod 9);
# PSL(2,7) on the projective line 0..6, infinity; points 1..7 = 0..6, 8 = infinity. x -> x+1, x -> 2x, x -> -1/x.
pt := x -> IfE(x = 8, "inf", x - 1);
inv := function(i) local x; if i = 8 then return 1; fi; x := i - 1; if x = 0 then return 8; fi; return ((-1 * ((x^-1) mod 7)) mod 7) + 1; end;
tP := PermList(Concatenation(List([1..7], i -> (i mod 7) + 1), [8])); mP := PermList(Concatenation(List([1..7], i -> ((2*(i-1)) mod 7) + 1), [8])); iP := PermList(List([1..8], inv));
PS := Group(tP, mP, iP);
P("eg-order-168-sylow-numbers: |<x+1, 2x, -1/x>| ", Size(PS), " IdGroup ", IdGroup(PS), " simple ", IsSimple(PS), "; n7, n3, n2 ", List([7,3,2], p -> NSyl(PS,p)), " element orders ", OS(PS),
  "; allowed n7 ", Allowed(168,7), " n3 ", Allowed(168,3), " n2 ", Allowed(168,2), " left ", Left(168), "; |N(P7)| ", Size(Normalizer(PS, SylowSubgroup(PS,7))),
  "; matrices det: [[1,1],[0,1]], [[4,0],[0,2]], [[0,-1],[1,0]] mod 7 ", List([[[1,1],[0,1]], [[4,0],[0,2]], [[0,-1],[1,0]]], m -> DeterminantMat(m) mod 7), " 4x/2 = 2x mod 7: ", ForAll([0..6], x -> (4*x*(2^-1 mod 7)) mod 7 = (2*x) mod 7), "; |SL2(7)| ", Size(SL(2,7)), " centre ", Size(Centre(SL(2,7))));
P("false-unforced-means-simple: smallest n > 1, not a prime power, not forced at any prime: ", First([2..100], n -> not IsPrimePow(n) and not T3(n)), " allowed n2, n3 at 12 ", [Allowed(12,2), Allowed(12,3)], " simple groups of order 12 ", Number(AllSmallGroups(12), IsSimple));
P("false-filters-suffice: 56: allowed n7, n2 ", [Allowed(56,7), Allowed(56,2)], " 8!/2 mod 56, 7!/2 mod 56 ", [(Factorial(8)/2) mod 56, (Factorial(7)/2) mod 56], " = ", [Factorial(8)/2, Factorial(7)/2], " simple groups of order 56 ", Number(AllSmallGroups(56), IsSimple), " smallest passing order ", First([2..200], n -> n in Pass(1,200)));
P("false-simple-order-divisible-by-5: PSL(2,7) order ", Size(PSL(2,7)), " 5 | 168 ", 168 mod 5 = 0, "; survivors in 60..200 not divisible by 5 ", Filtered(Pass(60,200), n -> n mod 5 <> 0));
P("false-simple-order-not-prime-power: C5 simple ", IsSimple(C(5)), " C2 simple ", IsSimple(C(2)));
P("Ex 1: forced primes ", List([88,126,140,156,175,200], n -> [n, Filtered(Set(FactorsInt(n)), p -> Allowed(n,p) = [1])]));
P("Ex 2: n2 in groups of order 56 ", List(AllSmallGroups(56), g -> NSyl(g,2)), "; groups of order 56 with n7 = 8: Sylow 2 subgroups meet nontrivially? ", List(Filtered(AllSmallGroups(56), g -> NSyl(g,7) = 8), g -> [NSyl(g,2), ForAny(Pairs(ConjugateSubgroups(g, SylowSubgroup(g,2))), pr -> Size(Intersection(pr[1],pr[2])) > 1)]),
  "; groups with n2 = 7: two Sylow 2 meet nontrivially ", List(Filtered(AllSmallGroups(56), g -> NSyl(g,2) = 7), g -> ForAny(Pairs(ConjugateSubgroups(g, SylowSubgroup(g,2))), pr -> Size(Intersection(pr[1],pr[2])) > 1)));
P("Ex 3: 144 - 128 = ", 144 - 128, " = |Sylow 2| ", PPart(144,2));
P("Ex 4: (b) A5 element orders ", Set(List(AsList(A5g), Order)), " (c) k!/2 for k=2..6 ", List([2..6], k -> Factorial(k)/2), " divisible by 168: ", List([2..6], k -> (Factorial(k)/2) mod 168 = 0), "; PSL(2,7) subgroups of index 2..6: ", List([2..6], k -> NSub(PS, 168/k)), " of index 8 ", NSub(PS, 21));
P("Ex 5: simple groups with a subgroup of index 5 (nonabelian, order <= 60): ", List(Filtered(Concatenation(List(DivisorsInt(60), AllSmallGroups)), g -> IsSimple(g) and not IsAbelian(g) and NSub(g, Size(g)/5) > 0), IdGroup));
P("Ex 6: 280 = ", FactorsInt(280), " allowed n7 ", Allowed(280,7), " n5 ", Allowed(280,5), " n2 ", Allowed(280,2), "; 8*6, 56*4, 280-48-224 ", [8*6, 56*4, 280-48-224], " 8!/2 mod 280 ", (Factorial(8)/2) mod 280, " (so H false: 280 divides 8!/2); simple groups of order 280 ", Number(AllSmallGroups(280), IsSimple));
GA := DP(A5g, C(3));
P("Ex 7: A5 x C3: n2, n3, n5 ", List([2,3,5], p -> NSyl(GA,p)), " kernel of action on Sylow 5 ", NSylAct(GA,5));
P("Ex 8: groups of order 105 with normal Sylow 7: ", ForAll(AllSmallGroups(105), g -> NSyl(g,7) = 1), " (", NrSmallGroups(105), " groups)");
P("Ex 9: groups of order 60 with n5 > 1: ", List(Filtered(AllSmallGroups(60), g -> NSyl(g,5) > 1), g -> [IdGroup(g), IsSimple(g)]));
P("Ex 10: subgroups of order 3 in PSL(2,7) ", NSub(PS, 3), "; each normalises how many Sylow 7: ", Set(List(Filtered(AllSubgroups(PS), H -> Size(H) = 3), H -> Number(ConjugateSubgroups(PS, SylowSubgroup(PS,7)), S -> IsSubset(Normalizer(PS, S), H)))));
# F8 affine maps: x -> a sigma^i(x) + b as permutations of the 8 field elements
F8 := AsList(GF(8)); idx := x -> Position(F8, x);
MapP := f -> PermList(List(F8, x -> idx(f(x))));
w := PrimitiveRoot(GF(8));
FA := Group(MapP(x -> x + One(GF(8))), MapP(x -> w*x));
Gam := Group(MapP(x -> x + One(GF(8))), MapP(x -> w*x), MapP(x -> x^2));
FC := DP(FA, C(3));
P("Ex 11: |F| ", Size(FA), " n7(F) ", NSyl(FA,7), "; F x C3 order ", Size(FC), " n7 ", NSyl(FC,7), " n3 ", NSyl(FC,3), " simple ", IsSimple(FC), "; Gamma order ", Size(Gam), " n7 ", NSyl(Gam,7), " n3 ", NSyl(Gam,3), " n2 ", NSyl(Gam,2), " simple ", IsSimple(Gam),
  " |C(sigma)| ", Size(Centralizer(Gam, MapP(x -> x^2))), " |N(<sigma>)| ", Size(Normalizer(Gam, Group(MapP(x -> x^2)))));
P("Ex 12: passing orders 201..260 ", Pass(201,260), " values left ", List(Pass(201,260), n -> [n, Left(n)]), "; 261..360 ", Pass(261,360), "; simple groups of orders 240, 252: ", List([240,252], n -> Number(AllSmallGroups(n), IsSimple)),
  "; 40*2+16*4 ", 40*2+16*4, " 36*6 ", 36*6, "; nonabelian simple groups of order < 1000 (computed in the sweep above, 512 and 768 skipped)");
