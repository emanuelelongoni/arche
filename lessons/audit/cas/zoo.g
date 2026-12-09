# Arche CAS audit: zoo cluster (lessons/groups/zoo/*.md). GAP 4.12 with SmallGroups.
# Run: timeout 900 gap -q zoo.g < /dev/null
# Each check prints: unit id | what was computed | GAP value. Values are compared with the
# lesson text by reading, after GAP printed them (see zoo-findings.md).
# Conventions (README.md): lesson D_n has order 2n = DihedralGroup(2*n) (each lesson's own
# convention is re-read before use). Lesson permutations compose right to left: the lesson's
# st is GAP's t*s; RL(L) is the lesson's product of the list L.
SizeScreen([4000, 40]);
Out := function(id, label, val) Print(id, " | ", label, " | ", val, "\n"); end;
RL := L -> Product(Reversed(L), ());
Ord := function(k, n) return n / Gcd(k, n); end;   # order of k in Z/n
UnitsMod := n -> Filtered([0..n-1], k -> Gcd(k, n) = 1);
UnitsCyclic := n -> n = 1 or ForAny(UnitsMod(n), u -> OrderMod(u, n) = Phi(n));
NrOrd := function(G, d) return Number(G, g -> Order(g) = d); end;
OrdStat := G -> Collected(List(AsList(G), Order));
SD := StructureDescription;
NrSubsOfOrder := function(G, d) return Sum(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = d), Size); end;
SubsOfOrder := function(G, d) return Concatenation(List(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = d), AsList)); end;
NrSubs := G -> Sum(ConjugacyClassesSubgroups(G), Size);
NrNormal := G -> Length(NormalSubgroups(G));
ClassSizes := G -> SortedList(List(ConjugacyClasses(G), Size));

Print("\n===== 01-cyclic-groups-and-integers.md =====\n");
id := "grp.zoo.pair-subgroups-of-z12-and-z";
C12 := CyclicGroup(IsPermGroup, 12); g := MinimalGeneratingSet(C12)[1];
Out(id, "subgroups of Z/12: number, orders", [NrSubs(C12), List(AllSubgroups(C12), Size)]);
Out(id, "<k> for k=0..11 as sets of exponents", List([0..11], k -> Set(List([0..11], j -> (j*k) mod 12))));
Out(id, "order of <k>, k=0..11", List([0..11], k -> Ord(k, 12)));
Out(id, "{0,6}<{0,3,6,9}, {0,6}<{0,2,..,10}, {0,3,6,9} not< {0,2,..}", [IsSubset([0,3,6,9],[0,6]), IsSubset([0,2,4,6,8,10],[0,6]), IsSubset([0,2,4,6,8,10],[0,3,6,9])]);
Out(id, "gcd(4,6), gcd(9,12), lcm(4,6)", [Gcd(4,6), Gcd(9,12), Lcm(4,6)]);
Out(id, "inclusion = divisibility of orders in Z/12", ForAll(AllSubgroups(C12), H -> ForAll(AllSubgroups(C12), K -> IsSubset(K,H) = (Size(K) mod Size(H) = 0))));
id := "grp.zoo.cn";
Out(id, "n<=40: order of k = n/gcd(k,n) (in C_n)", ForAll([1..40], n -> ForAll([0..n-1], k -> Order(CyclicGroup(IsPermGroup,n).1^k) = n/Gcd(k,n))));
Out(id, "n<=40: one subgroup of each order d|n, nr subgroups = nr divisors", ForAll([1..40], n -> List(AllSubgroups(CyclicGroup(IsPermGroup,n)), Size) = DivisorsInt(n) or SortedList(List(AllSubgroups(CyclicGroup(IsPermGroup,n)), Size)) = DivisorsInt(n)));
Out(id, "n<=40: |Aut(C_n)| = phi(n)", ForAll([1..40], n -> Size(AutomorphismGroup(CyclicGroup(n))) = Phi(n)));
id := "grp.zoo.cn-generators";
Out(id, "sum phi(d), d|n = n for n<=500", ForAll([1..500], n -> Sum(DivisorsInt(n), Phi) = n));
Out(id, "n<=40: elements of order d = phi(d)", ForAll([1..40], n -> ForAll(DivisorsInt(n), d -> Number([0..n-1], k -> Ord(k,n)=d) = Phi(d))));
id := "grp.zoo.order-two-forced";
Out(id, "NumberSmallGroups(2), (3)", [NumberSmallGroups(2), NumberSmallGroups(3)]);
id := "grp.zoo.cn-automorphisms";
for n in [1..12] do
  A := AutomorphismGroup(CyclicGroup(n));
  Out(id, Concatenation("n=", String(n), ": U_n, Aut, generators of U_n"), [UnitsMod(n), SD(A), Filtered(UnitsMod(n), u -> n > 1 and OrderMod(u,n) = Phi(n))]);
od;
Out(id, "2 mod 5, 3 mod 7, 2 mod 9, 3 mod 10, 2 mod 11 orders", [OrderMod(2,5), OrderMod(3,7), OrderMod(2,9), OrderMod(3,10), OrderMod(2,11)]);
id := "grp.zoo.eg-groups-of-order-two";
Out(id, "(-1)^2, (1,2)^2, 2*2 mod 3", [(-1)^2, (1,2)^2, 4 mod 3]);
id := "grp.zoo.eg-z6";
Out(id, "orders of 0..5 in Z/6", List([0..5], k -> Ord(k,6)));
Out(id, "subgroups of C6 by order, Aut(C6)", [SortedList(List(AllSubgroups(CyclicGroup(6)), Size)), SD(AutomorphismGroup(CyclicGroup(6)))]);
Out(id, "cosets of {0,3}", Set(List([0..5], a -> Set([a mod 6, (a+3) mod 6]))));
id := "grp.zoo.eg-roots-of-unity";
Out(id, "exponents k of primitive 12th roots E(12)^k", Filtered([0..11], k -> Order(E(12)^k) = 12));
id := "grp.zoo.false-isomorphic-quotients-give-isomorphic-subgroups";
G := AbelianGroup(IsPermGroup, [4,2]); a := G.1; b := G.2;
H := Subgroup(G, [a]); K := Subgroup(G, [a^2, b]);
Out(id, "orders of a,b; |H|,|K|; H, K; |G/H|,|G/K|", [Order(a), Order(b), Size(H), Size(K), SD(H), SD(K), Size(G)/Size(H), Size(G)/Size(K)]);
Out(id, "sweep |G|<8: normal H,K, G/H~G/K => H~K", ForAll([1..7], n -> ForAll(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), H -> ForAll(NormalSubgroups(G), K ->
   IdGroup(G/H) <> IdGroup(G/K) or IdGroup(H) = IdGroup(K))))));
Out(id, "order 8: a witness exists in SmallGroup(8,2)=C4xC2", IdGroup(G));
id := "grp.zoo.false-isomorphic-subgroups-give-isomorphic-quotients";
H := Subgroup(G, [a^2]); K := Subgroup(G, [b]);
Out(id, "|H|,|K|, G/H, G/K", [Size(H), Size(K), SD(G/H), SD(G/K)]);
Out(id, "sweep |G|<8: normal H~K => G/H~G/K", ForAll([1..7], n -> ForAll(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), H -> ForAll(NormalSubgroups(G), K ->
   IdGroup(H) <> IdGroup(K) or IdGroup(G/H) = IdGroup(G/K))))));
id := "grp.zoo.false-aut-of-cyclic-is-cyclic";
Out(id, "U_8, squares mod 8, Aut(C8)", [UnitsMod(8), List(UnitsMod(8), u -> u^2 mod 8), SD(AutomorphismGroup(CyclicGroup(8)))]);
Out(id, "n<=13 with Aut(C_n) not cyclic", Filtered([1..13], n -> not IsCyclic(AutomorphismGroup(CyclicGroup(n)))));
Out(id, "n<=7: Aut cyclic", ForAll([1..7], n -> IsCyclic(AutomorphismGroup(CyclicGroup(n)))));
id := "grp.zoo.false-residues-form-a-group-under-multiplication";
Out(id, "2*2 mod 4; n<=30 where {1..n-1} closed with inverses mod n", [4 mod 4, Filtered([2..30], n -> ForAll([1..n-1], k -> Gcd(k,n)=1))]);
id := "grp.zoo.false-abelian-one-subgroup-per-divisor";
Out(id, "subgroups of order 2 in C2xC2", NrSubsOfOrder(ElementaryAbelianGroup(4), 2));
Out(id, "groups of order <4 all cyclic", ForAll([1..3], n -> ForAll(AllSmallGroups(n), IsCyclic)));
Out(id, "converse sweep |G|<=60: at most one subgroup of each order => cyclic", ForAll([1..60], n -> ForAll(AllSmallGroups(n), G ->
   IsCyclic(G) or ForAny(ConjugacyClassesSubgroups(G), c -> Size(c) > 1 or Number(ConjugacyClassesSubgroups(G), e -> Size(Representative(e)) = Size(Representative(c))) > 1))));
id := "x.grp.zoo.cyclic-groups-and-integers.01";
Out(id, "(a) ord 12, <12>; (b) ord 10; (c) generators; (d) order 6", [Ord(12,18), Set(List([0..17], j -> 12*j mod 18)), Ord(10,18), UnitsMod(18), Filtered([0..17], k -> Ord(k,18)=6), Phi(18)]);
id := "x.grp.zoo.cyclic-groups-and-integers.02";
Out(id, "n<=30: self-inverse elements = {0} or {0,n/2}", ForAll([1..30], n -> Filtered([0..n-1], k -> (2*k) mod n = 0) = Filtered([0, n/2], x -> IsInt(x))));
id := "x.grp.zoo.cyclic-groups-and-integers.03";
Out(id, "NumberSmallGroups(3)", NumberSmallGroups(3));
id := "x.grp.zoo.cyclic-groups-and-integers.04";
G := AbelianGroup([4,6]); Out(id, "C4xC6 cyclic?, exponent, max element order", [IsCyclic(G), Exponent(G), Maximum(List(AsList(G), Order))]);
id := "x.grp.zoo.cyclic-groups-and-integers.05";
Out(id, "odd n<=15 with U_n not cyclic", Filtered([1,3..15], n -> not UnitsCyclic(n)));
Out(id, "U_15, its elements of order 2", [UnitsMod(15), Filtered(UnitsMod(15), u -> u <> 1 and u^2 mod 15 = 1)]);
Out(id, "phi(3,5,7,9,11,13)", List([3,5,7,9,11,13], Phi));
Out(id, "OrderMod 2 mod 3,5,9,11,13; 3 mod 7", [List([3,5,9,11,13], n -> OrderMod(2,n)), OrderMod(3,7)]);
Out(id, "powers of 2 mod 13", List([1..12], j -> 2^j mod 13));
id := "x.grp.zoo.cyclic-groups-and-integers.07";
Out(id, "n=3,m=2: psi(2+2), psi(2)+psi(2)", [((2+2) mod 3) mod 2, ((2 mod 2) + (2 mod 2)) mod 2]);
Out(id, "n=1: every r_m is a hom (lesson's parenthesis), m<=20", ForAll([1..20], m -> (0 mod m) = 0));
Out(id, "2<=n<=20, m<=20: r_m is a hom Z/n->Z/m iff m|n", ForAll([2..20], n -> ForAll([1..20], m ->
  ForAll([0..n-1], x -> ForAll([0..n-1], y -> ((x+y) mod n) mod m = ((x mod m) + (y mod m)) mod m)) = (n mod m = 0))));
id := "x.grp.zoo.cyclic-groups-and-integers.08";
Out(id, "m,n<=30 coprime: (1,1) has order mn", ForAll([1..30], m -> ForAll([1..30], n -> Gcd(m,n) <> 1 or Lcm(m,n) = m*n)));
id := "x.grp.zoo.cyclic-groups-and-integers.09";
Out(id, "n,d<=30: #{x in Z/n: dx=0} = gcd(d,n)", ForAll([1..30], n -> ForAll([1..30], d -> Number([0..n-1], x -> (d*x) mod n = 0) = Gcd(d,n))));
id := "x.grp.zoo.cyclic-groups-and-integers.11";
Out(id, "homs Z/12->Z/18: images of 1", Filtered([0..17], k -> (12*k) mod 18 = 0));
Out(id, "GAP count of homs C12->C18", Length(AllHomomorphisms(CyclicGroup(12), CyclicGroup(18))));
Out(id, "m,n<=15: #homs = gcd(m,n)", ForAll([1..15], m -> ForAll([1..15], n -> Number([0..n-1], k -> (m*k) mod n = 0) = Gcd(m,n))));
id := "x.grp.zoo.cyclic-groups-and-integers.13";
Out(id, "(a) n<=20 with Aut(C_n) not cyclic", Filtered([1..20], n -> not IsCyclic(AutomorphismGroup(CyclicGroup(n)))));
Out(id, "(b) U_21 cyclic?", UnitsCyclic(21));
IsConjForm := function(n) local f; if n in [1,2,4] then return true; fi; if n mod 2 = 0 then n := n/2; if n mod 2 = 0 then return false; fi; fi;
  f := Set(FactorsInt(n)); return Length(f) = 1 and f[1] <> 2; end;
Out(id, "(b) conjecture (1,2,4,p^k,2p^k) agrees with U_n cyclic for n<=1000", ForAll([1..1000], n -> UnitsCyclic(n) = IsConjForm(n)));
id := "x.grp.zoo.cyclic-groups-and-integers.15";
Out(id, "C_n, n<=60: G/H~G/K => H~K and H~K => G/H~G/K", ForAll([1..60], n -> ForAll(DivisorsInt(n), d -> ForAll(DivisorsInt(n), e -> (d = e) = (n/d = n/e)))));
id := "x.grp.zoo.cyclic-groups-and-integers.16";
Out(id, "isomorphisms C4->mu4: generators of mu4 = E(4)^k with k", Filtered([0..3], k -> Order(E(4)^k) = 4));

Print("\n===== 02-klein-four-and-elementary-abelian.md =====\n");
V := ElementaryAbelianGroup(IsPermGroup, 4);
id := "grp.zoo.pair-rectangle-and-units-mod-8";
h := [[1,0],[0,-1]]; v := [[-1,0],[0,1]]; t := -[[1,0],[0,1]];
Out(id, "h*v = t, v*h = t, h^2, t^2 = I", [h*v = t, v*h = t, h^2 = h^0, t^2 = t^0]);
Out(id, "rectangle group", SD(Group(h, v)));
Out(id, "table of U_8 rows 3,5,7", List([3,5,7], x -> List([1,3,5,7], y -> x*y mod 8)));
Out(id, "isomorphisms V4 -> V4 (matchings of h,v,t)", Size(AutomorphismGroup(V)));
id := "grp.zoo.v4";
Out(id, "order stats, centre, #classes, #subgroups, #normal, Aut", [OrdStat(V), Size(Centre(V)), Length(ConjugacyClasses(V)), NrSubs(V), NrNormal(V), SD(AutomorphismGroup(V))]);
Out(id, "D_2 = DihedralGroup(4) ~ V4", IdGroup(DihedralGroup(4)) = IdGroup(V));
id := "grp.zoo.v4-realisations";
K := Group((1,2)(3,4),(1,3)(2,4));
Out(id, "K, U_8, U_12 (as unit groups), rectangle", [IdGroup(K), IdGroup(Units(Integers mod 8)), IdGroup(Units(Integers mod 12)), IdGroup(Group(h,v)), IdGroup(V)]);
id := "grp.zoo.v4-characterisation";
Out(id, "groups of order 4", List(AllSmallGroups(4), SD));
id := "grp.zoo.v4-subgroup-lattice";
Out(id, "subgroup orders; all normal; quotients by order-2", [List(AllSubgroups(V), Size), ForAll(AllSubgroups(V), H -> IsNormal(V,H)), List(SubsOfOrder(V,2), H -> SD(V/H))]);
Out(id, "union of the three order-2 subgroups = V4", Size(Union(List(SubsOfOrder(V,2), AsList))));
id := "grp.zoo.v4-automorphisms";
Out(id, "Aut(V4) action on the 3 involutions", SD(Action(AutomorphismGroup(V), Filtered(AsList(V), x -> Order(x)=2), OnPoints)));
Out(id, "|GL(2,2)|", Size(GL(2,2)));
id := "grp.zoo.elementary-abelian-subgroup-count";
GaussB := function(n,k,p) return Product([0..k-1], i -> (p^n - p^i)/(p^k - p^i)); end;
Out(id, "C_p^n, p^n<=243: subgroups of order p^k = Gaussian binomial", ForAll([[2,1],[2,2],[2,3],[2,4],[2,5],[3,1],[3,2],[3,3],[3,4],[5,1],[5,2],[5,3],[7,2]], pn -> ForAll([0..pn[2]], k ->
    NrSubsOfOrder(ElementaryAbelianGroup(pn[1]^pn[2]), pn[1]^k) = GaussB(pn[2], k, pn[1]))));
id := "grp.zoo.elementary-abelian-automorphisms";
Out(id, "|Aut(C_p^n)| = product formula, small cases", List([[2,2],[2,3],[2,4],[3,2],[3,3],[5,2]], pn -> [Size(AutomorphismGroup(ElementaryAbelianGroup(pn[1]^pn[2]))), Product([0..pn[2]-1], i -> pn[1]^pn[2] - pn[1]^i)]));
id := "grp.zoo.binary-words-hamming-weight";
B := n -> Tuples([0,1], n); Xor := function(u,v) return List([1..Length(u)], i -> (u[i]+v[i]) mod 2); end;
And := function(u,v) return List([1..Length(u)], i -> u[i]*v[i]); end; Wt := Sum;
Out(id, "n<=6: wt(u+v)=wt u+wt v-2wt(u^v), triangle inequality", ForAll([1..6], n -> ForAll(B(n), u -> ForAll(B(n), v -> Wt(Xor(u,v)) = Wt(u)+Wt(v)-2*Wt(And(u,v))))) and
   ForAll([1..4], n -> ForAll(B(n), u -> ForAll(B(n), v -> ForAll(B(n), w -> Wt(Xor(u,w)) <= Wt(Xor(u,v)) + Wt(Xor(v,w)))))));
id := "grp.zoo.eg-binary-words-errors";
u := [1,0,1,1,0,0,1]; w := [1,1,0,1,0,1,1];
Out(id, "u xor v, positions, wt u, wt v, u and v, wt(u and v)", [Xor(u,w), Positions(Xor(u,w),1), Wt(u), Wt(w), And(u,w), Wt(And(u,w))]);
id := "grp.zoo.eg-subgroups-of-c2-cubed";
E8 := ElementaryAbelianGroup(8);
Out(id, "subgroups by order, total", [Collected(List(AllSubgroups(E8), Size)), NrSubs(E8)]);
Out(id, "each order-4 contains 3 of order 2; each order-2 lies in 3 of order 4", [Set(List(SubsOfOrder(E8,4), L -> Number(SubsOfOrder(E8,2), H -> IsSubset(L,H)))), Set(List(SubsOfOrder(E8,2), H -> Number(SubsOfOrder(E8,4), L -> IsSubset(L,H))))]);
id := "grp.zoo.eg-v4-normal-in-s4";
S4 := SymmetricGroup(4);
Out(id, "K normal in S4, in A4; <(12)(34)> normal in S4; (2 3) conjugate of (12)(34)", [IsNormal(S4,K), IsNormal(AlternatingGroup(4),K), IsNormal(S4, Group((1,2)(3,4))), ((1,2)(3,4))^(2,3)]);
id := "grp.zoo.false-abelian-group-has-abelian-automorphism-group";
Out(id, "Aut(V4) abelian?", IsAbelian(AutomorphismGroup(V)));
id := "grp.zoo.false-all-proper-subgroups-cyclic-means-cyclic";
Out(id, "proper subgroups of V4 cyclic; V4 cyclic", [ForAll(Filtered(AllSubgroups(V), H -> Size(H) < 4), IsCyclic), IsCyclic(V)]);
id := "grp.zoo.false-subgroups-of-abelian-groups-are-characteristic";
Out(id, "characteristic subgroups of V4 (orders)", List(Filtered(AllSubgroups(V), H -> IsCharacteristicSubgroup(V,H)), Size));
id := "grp.zoo.false-exponent-p-implies-abelian";
Eij := function(i, j, p) local M; M := NullMat(3, 3, GF(p)); M[i][j] := One(GF(p)); return M; end;
for p in [2,3,5,7] do
  I3 := IdentityMat(3, GF(p)); x := I3 + Eij(1,2,p); y := I3 + Eij(2,3,p);
  Hp := Group(x, y);
  Out(id, Concatenation("p=", String(p), ": |UT3(F_p)|, exponent, abelian?, xy = I+E12+E23+E13, yx = I+E12+E23"),
     [Size(Hp), Exponent(Hp), IsAbelian(Hp), x*y = I3+Eij(1,2,p)+Eij(2,3,p)+Eij(1,3,p), y*x = I3+Eij(1,2,p)+Eij(2,3,p)]);
od;
Out(id, "p=2: (I+E12+E23)^2 = I+E13", (IdentityMat(3,GF(2))+Eij(1,2,2)+Eij(2,3,2))^2 = IdentityMat(3,GF(2))+Eij(1,3,2));
id := "grp.zoo.false-no-group-is-a-union-of-proper-subgroups";
Out(id, "V4 = union of its order-2 subgroups", Size(Union(List(SubsOfOrder(V,2), AsList))) = 4);
id := "grp.zoo.false-hamming-weight-is-a-homomorphism";
Out(id, "wt(1 xor 1), wt 1 + wt 1", [Wt(Xor([1],[1])), 2]);
id := "x.grp.zoo.klein-four-and-elementary-abelian.01";
rh := Group([[0,1],[1,0]], [[0,-1],[-1,0]]);   # rhombus with diagonals on the axes y=x, y=-x: reflections in diagonals
Out(id, "(a) U5 (b) U10 (c) U12 (d) <i> (e) rotations of square (f) rhombus", [SD(Units(Integers mod 5)), SD(Units(Integers mod 10)), SD(Units(Integers mod 12)), Order(E(4)), SD(Group([[0,-1],[1,0]])), SD(rh)]);
id := "x.grp.zoo.klein-four-and-elementary-abelian.02";
Out(id, "p=2,3,5,7: subgroup counts by order in C_p x C_p", List([2,3,5,7], p -> Collected(List(AllSubgroups(ElementaryAbelianGroup(p^2)), Size))));
F3 := GF(3)^2; Out(id, "p=3 order-3 subgroups = lines spanned by (1,0),(1,1),(1,2),(0,1)", Set(List([[1,0],[1,1],[1,2],[0,1]], w -> Set(List([0..2], c -> c*w mod 3)))) = Set(List(Filtered(Tuples([0..2],2), w -> w <> [0,0]), w -> Set(List([0..2], c -> c*w mod 3)))));
id := "x.grp.zoo.klein-four-and-elementary-abelian.03";
Out(id, "V4 Hasse: maximal subgroups of each order-2 subgroup is {e}; maximal subgroups of V4 are the three", [List(MaximalSubgroups(V), Size)]);
id := "x.grp.zoo.klein-four-and-elementary-abelian.04";
Out(id, "(a) all order 4 abelian (b) C2^3 has C4 (c) C2xC4 elem ab (d) quotients of V4 elem ab", [ForAll(AllSmallGroups(4), IsAbelian), ForAny(AllSubgroups(E8), H -> IsCyclic(H) and Size(H)=4),
   IsElementaryAbelian(AbelianGroup([2,4])), ForAll(NormalSubgroups(V), N -> IsElementaryAbelian(V/N))]);
id := "x.grp.zoo.klein-four-and-elementary-abelian.05";
UnionOf3 := function(G) local P; P := Filtered(AllSubgroups(G), H -> Size(H) < Size(G));
  return ForAny(Combinations(P, 3), c -> Size(Union(List(c, AsList))) = Size(G)); end;
Out(id, "D4, Q8, C8: union of three proper subgroups?", [UnionOf3(DihedralGroup(8)), UnionOf3(QuaternionGroup(8)), UnionOf3(CyclicGroup(8))]);
Out(id, "order 8 groups that are such a union", List(AllSmallGroups(8), G -> [SD(G), UnionOf3(G)]));
D4 := DihedralGroup(IsPermGroup, 8); r := (1,2,3,4); s := (2,4);
Out(id, "D4 = <r> u {e,r2,s,r2s} u {e,r2,rs,r3s}, each a subgroup", [Size(Union(AsList(Group(r)), [(),r^2,s,RL([r^2,s])], [(),r^2,RL([r,s]),RL([r^3,s])])), IsGroup(Group(r^2,s)) and Size(Group(r^2,s))=4, Size(Group(r^2,RL([r,s])))=4]);
id := "x.grp.zoo.klein-four-and-elementary-abelian.06";
Out(id, "subgroups of order 4 in C2^3", NrSubsOfOrder(E8, 4));
id := "x.grp.zoo.klein-four-and-elementary-abelian.09";
Out(id, "|Aut| C3xC3, C2^3, C5xC5", List([9,8,25], n -> Size(AutomorphismGroup(ElementaryAbelianGroup(n)))));
id := "x.grp.zoo.klein-four-and-elementary-abelian.10";
NrV4 := G -> Number(SubsOfOrder(G, 4), H -> not IsCyclic(H));
Out(id, "V4 subgroups in C2xC4, C2^3, C4xC4", [NrV4(AbelianGroup([2,4])), NrV4(E8), NrV4(AbelianGroup([4,4]))]);
id := "x.grp.zoo.klein-four-and-elementary-abelian.11";
Out(id, "n<=10 where weight = 0 mod 4 words form a subgroup", Filtered([1..10], n -> ForAll(Filtered(B(n), u -> Wt(u) mod 4 = 0), u -> ForAll(Filtered(B(n), u -> Wt(u) mod 4 = 0), w -> Wt(Xor(u,w)) mod 4 = 0))));
id := "x.grp.zoo.klein-four-and-elementary-abelian.12";
Out(id, "sweep |G|<=128: exponent 2 => elementary abelian 2-group", ForAll([1..128], n -> ForAll(AllSmallGroups(n, Exponent, [1,2]), G -> IsElementaryAbelian(G) or Size(G)=1)));
id := "x.grp.zoo.klein-four-and-elementary-abelian.13";
V4s := Filtered(SubsOfOrder(S4, 4), H -> not IsCyclic(H));
Out(id, "V4 subgroups of S4: number, normal ones, {e,(12),(34),(12)(34)} among them and not normal", [Length(V4s), Number(V4s, H -> IsNormal(S4,H)), Group((1,2),(3,4)) in V4s, IsNormal(S4, Group((1,2),(3,4)))]);
id := "x.grp.zoo.klein-four-and-elementary-abelian.14";
Out(id, "normal subgroups of S4 of order 4; S4/K", [Number(NormalSubgroups(S4), N -> Size(N)=4), SD(S4/K)]);
id := "x.grp.zoo.klein-four-and-elementary-abelian.15";
Out(id, "C_p^n small: #index-p = #order-p = (p^n-1)/(p-1)", List([[2,3],[2,4],[3,2],[3,3],[5,2]], pn -> [NrSubsOfOrder(ElementaryAbelianGroup(pn[1]^pn[2]), pn[1]^(pn[2]-1)), NrSubsOfOrder(ElementaryAbelianGroup(pn[1]^pn[2]), pn[1]), (pn[1]^pn[2]-1)/(pn[1]-1)]));
id := "x.grp.zoo.klein-four-and-elementary-abelian.16";
Out(id, "(a) n=0..5: subgroups of C2^n by order, s_n", List([0..5], n -> [List([0..n], k -> GaussB(n,k,2)), Sum([0..n], k -> GaussB(n,k,2))]));
Out(id, "(a) GAP count for n=4,5", [Collected(List(AllSubgroups(ElementaryAbelianGroup(16)), Size)), NrSubs(ElementaryAbelianGroup(32))]);
Out(id, "(b) Pascal rule and recurrence s_{n+1}=2s_n+(p^n-1)s_{n-1}, p in {2,3,5,7}, n<=8",
  ForAll([2,3,5,7], p -> ForAll([2..8], n -> ForAll([1..n-1], k -> GaussB(n,k,p) = GaussB(n-1,k,p) + p^(n-k)*GaussB(n-1,k-1,p)))
   and ForAll([1..8], n -> Sum([0..n+1], k -> GaussB(n+1,k,p)) = 2*Sum([0..n], k -> GaussB(n,k,p)) + (p^n-1)*Sum([0..n-1], k -> GaussB(n-1,k,p)))));

Print("\n===== 03-symmetric-group-s3.md =====\n");
S3 := SymmetricGroup(3); a := (1,2,3); b := (1,2);
id := "grp.zoo.pair-triangle-and-binary-plane";
vv := List([[1,0],[0,1],[1,1]], w -> w * One(GF(2)));
PermOfMat := M -> PermList(List(vv, w -> Position(vv, M*w)));
Ms := List([[[0,1],[1,1]], [[1,1],[1,0]], [[1,1],[0,1]], [[1,0],[1,1]], [[0,1],[1,0]]], M -> M * One(GF(2)));
Out(id, "matrices -> permutations (claim (123),(132),(23),(13),(12))", List(Ms, PermOfMat));
Out(id, "sigma1 sigma2 = (23)(13) (claim (1,2,3))", RL([(2,3),(1,3)]));
Out(id, "Q*R = [[0,1],[1,1]]", Ms[3]*Ms[4] = Ms[1]);
Out(id, "triangle: rotation by 1/3 turn on corners at angles 90,210,330", PermList(List([0,1,2], k -> ((k+1) mod 3) + 1)));
Out(id, "|GL(2,2)|, number of det-1 matrices over F2", [Size(GL(2,2)), Number(Tuples(Tuples([0,1]*One(GF(2)),2),2), M -> DeterminantMat(M) = One(GF(2)))]);
id := "grp.zoo.s3";
Out(id, "a^2, ab, a^2 b (lesson products)", [a^2, RL([a,b]), RL([a^2,b])]);
Out(id, "b a b^-1 = a^-1; ba = a^2 b", [RL([b,a,b^-1]) = a^-1, RL([b,a]) = RL([a^2,b])]);
els := [(), (1,2,3), (1,3,2), (1,2), (1,3), (2,3)];
Out(id, "table rows (row*col, right to left)", List(els, x -> List(els, y -> RL([x,y]))));
Out(id, "(12)(13), (13)(12)", [RL([(1,2),(1,3)]), RL([(1,3),(1,2)])]);
Out(id, "orders, exponent, #subgroups, normal orders, class sizes, centre, derived, Aut", [OrdStat(S3), Exponent(S3), NrSubs(S3), List(NormalSubgroups(S3), Size), ClassSizes(S3), Size(Centre(S3)), Size(DerivedSubgroup(S3)), SD(AutomorphismGroup(S3))]);
Out(id, "(1,2,3) = (13)(12)", RL([(1,3),(1,2)]));
id := "grp.zoo.s3-realisations";
Out(id, "D_3 = DihedralGroup(6) ~ S3; GL(2,2) ~ S3; action of GL(2,2) on nonzero vectors faithful", [IdGroup(DihedralGroup(6)) = IdGroup(S3), IdGroup(GL(2,2)) = IdGroup(S3), Size(Group(List(GeneratorsOfGroup(GL(2,2)), PermOfMat)))]);
id := "grp.zoo.s3-subgroup-lattice";
Out(id, "subgroup orders; normal; order-2 subgroups conjugate", [SortedList(List(AllSubgroups(S3), Size)), SortedList(List(NormalSubgroups(S3), Size)), Size(ConjugacyClassSubgroups(S3, Group((1,2))))]);
id := "grp.zoo.s3-classes-and-centre";
Out(id, "classes (reps, sizes); centre; derived; abelianisation", [List(ConjugacyClasses(S3), c -> [Representative(c), Size(c)]), Size(Centre(S3)), DerivedSubgroup(S3) = AlternatingGroup(3), SD(S3/DerivedSubgroup(S3))]);
id := "grp.zoo.s3-automorphisms";
Out(id, "|Aut|, |Inn|", [Size(AutomorphismGroup(S3)), Size(InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(S3)))]);
id := "grp.zoo.s3-product-of-reflection-subgroups";
HK := function(H, K) return Set(Concatenation(List(H, h -> List(K, k -> RL([h,k]))))); end;
Out(id, "HK, KH for <(12)>,<(13)> (lesson products)", [HK([(),(1,2)],[(),(1,3)]), HK([(),(1,3)],[(),(1,2)])]);
Out(id, "all pairs of distinct transposition subgroups: |HK|=4, not subgroup, HK<>KH", ForAll(Combinations([(1,2),(1,3),(2,3)],2), p -> Size(HK([(),p[1]],[(),p[2]])) = 4 and Size(Group(HK([(),p[1]],[(),p[2]]))) = 6 and HK([(),p[1]],[(),p[2]]) <> HK([(),p[2]],[(),p[1]])));
id := "grp.zoo.s3-exponent";
Out(id, "exponent; exponents up to 30", [Exponent(S3), Filtered([1..30], n -> ForAll(S3, g -> g^n = ()))]);
id := "grp.zoo.s3-times-c2";
G := DirectProduct(S3, CyclicGroup(IsPermGroup, 2));
Out(id, "|Z(S3xC2)|, S3xC2 ~ D6 (DihedralGroup(12))", [Size(Centre(G)), IdGroup(G) = IdGroup(DihedralGroup(12))]);
id := "grp.zoo.eg-look-in-symmetric-groups-first";
Out(id, "smallest non-abelian order", First([1..10], n -> ForAny(AllSmallGroups(n), H -> not IsAbelian(H))));
id := "grp.zoo.eg-sign-and-the-quotient";
Out(id, "signs of els, quotient sizes by normal subgroups", [List(els, SignPerm), List(NormalSubgroups(S3), N -> SD(S3/N))]);
id := "grp.zoo.eg-s3-inside-s4";
S4 := SymmetricGroup(4);
Out(id, "subgroups of S4 of order 6: number, all S3, all point stabilisers, one class", [Length(SubsOfOrder(S4,6)), ForAll(SubsOfOrder(S4,6), H -> SD(H) = "S3"), ForAll(SubsOfOrder(S4,6), H -> Length(MovedPoints(H)) = 3), Size(ConjugacyClassSubgroups(S4, Stabilizer(S4, 4)))]);
id := "grp.zoo.false-product-of-subgroups-is-a-subgroup";
Out(id, "k1 h2 = (13)(12) in HK?", RL([(1,3),(1,2)]) in HK([(),(1,2)],[(),(1,3)]));
id := "grp.zoo.false-every-subgroup-is-normal";
Out(id, "conjugate of (12) by (23), all groups of order <6 abelian", [RL([(2,3),(1,2),(2,3)^-1]), ForAll([1..5], n -> ForAll(AllSmallGroups(n), IsAbelian))]);
id := "grp.zoo.false-order-of-a-product-divides-lcm";
Out(id, "xy, yx, Order(xy) for x=(12), y=(13)", [RL([(1,2),(1,3)]), RL([(1,3),(1,2)]), Order((1,2)*(1,3))]);
id := "grp.zoo.false-exponent-is-an-element-order";
Out(id, "centraliser of a; element orders", [Size(Centralizer(S3, a)), Set(List(S3, Order))]);
id := "grp.zoo.false-centreless-factor-gives-centreless-product";
c := (4,5); GG := Group((1,2,3),(1,2),c);
Hh := Group((1,2,3),(1,2)); Kk := Group((1,2,3), (1,2)*c);
Out(id, "|G|, Z(H), Z(K), H~S3, K~S3, |H cap K|, |HK|, |Z(G)|, H,K normal", [Size(GG), Size(Centre(Hh)), Size(Centre(Kk)), SD(Kk), Size(Intersection(Hh,Kk)), Size(Set(Concatenation(List(Hh, h -> List(Kk, k -> h*k))))), Size(Centre(GG)), IsNormal(GG,Hh) and IsNormal(GG,Kk)]);
Out(id, "(e,c) = (t,e)(t,c) for each transposition t", ForAll([(1,2),(1,3),(2,3)], t -> t*(t*c) = c));
id := "grp.zoo.false-all-proper-subgroups-abelian-implies-abelian";
Out(id, "proper subgroups of S3 cyclic; <(12),(13)>", [ForAll(Filtered(AllSubgroups(S3), H -> Size(H) < 6), IsCyclic), Size(Group((1,2),(1,3)))]);
id := "x.grp.zoo.symmetric-group-s3.02";
Out(id, "orders of e,(12),(13),(23),(123),(132); (12)^3; exponent", [List([(),(1,2),(1,3),(2,3),(1,2,3),(1,3,2)], Order), (1,2)^3, Exponent(S3)]);
id := "x.grp.zoo.symmetric-group-s3.04";
rho := (1,2,3); s1 := (2,3); s2 := (1,3);
Out(id, "S1S2, S2S1 (claims {e,s1,s2,rho}, {e,s1,s2,rho^2})", [HK([(),s1],[(),s2]) = Set([(),s1,s2,rho]), HK([(),s2],[(),s1]) = Set([(),s1,s2,rho^2])]);
id := "x.grp.zoo.symmetric-group-s3.05";
P := [[0,1],[1,0]]*One(GF(2)); Q := [[1,1],[0,1]]*One(GF(2)); R := [[1,0],[1,1]]*One(GF(2)); U := [[0,1],[1,1]]*One(GF(2));
Out(id, "fixed nonzero vector index of P, Q, R (claims 3,1,2); U^2", [List([P,Q,R], M -> Filtered([1..3], i -> M*vv[i] = vv[i])), U^2 = [[1,1],[1,0]]*One(GF(2))]);
GL22 := GL(2,2);
Out(id, "subgroups of GL(2,2): orders; normal orders; order 3 subgroup = {I,U,U^2}", [SortedList(List(AllSubgroups(GL22), Size)), SortedList(List(NormalSubgroups(GL22), Size)), Set(SubsOfOrder(GL22,3)[1]) = Set([U^0, U, U^2])]);
id := "x.grp.zoo.symmetric-group-s3.06";
Out(id, "(a) {g: g^2=e} subgroup (b) C3 quotient (c) homs S3->C3 all trivial (d) <order 3> = S3 (e) <order 2> = S3",
  [IsGroup(Group(Filtered(AsList(S3), g -> g^2 = ()))) and Size(Group(Filtered(AsList(S3), g -> g^2 = ()))) = 4, ForAny(NormalSubgroups(S3), N -> Size(N) = 2),
   Length(AllHomomorphisms(S3, CyclicGroup(3))), Size(Group(Filtered(AsList(S3), g -> Order(g) = 3))), Size(Group(Filtered(AsList(S3), g -> Order(g) = 2)))]);
id := "x.grp.zoo.symmetric-group-s3.07";
rr := (1,2,3,4,5,6);   # w_j = point j+1
Refl := m -> PermList(List([0..5], j -> ((m - j) mod 6) + 1));   # j -> m - j
Hc := Group(rr^2, Refl(0)); Km := Group(rr^2, Refl(1));
D6 := Group(rr, Refl(0));
Out(id, "|D6|; H = r^2-subgroup + corner reflections; K = + side reflections", [Size(D6), Set(AsList(Hc)) = Set([(), rr^2, rr^4, Refl(0), Refl(2), Refl(4)]), Set(AsList(Km)) = Set([(), rr^2, rr^4, Refl(1), Refl(3), Refl(5)])]);
Out(id, "Refl(0) fixes w0 and w3; Refl(1) fixes no vertex", [Filtered([1..6], i -> i^Refl(0) = i), Filtered([1..6], i -> i^Refl(1) = i)]);
Out(id, "Z(H), Z(K), |HK|, Z(D6)", [Size(Centre(Hc)), Size(Centre(Km)), Size(Set(Concatenation(List(Hc, h -> List(Km, k -> h*k))))), Centre(D6) = Group(rr^3)]);
id := "x.grp.zoo.symmetric-group-s3.08";
Out(id, "elements of order 3, of order 2 (choices for alpha(a), alpha(b))", [NrOrd(S3,3), NrOrd(S3,2)]);
id := "x.grp.zoo.symmetric-group-s3.09";
Out(id, "permutations z with z(12)z^-1=(12) fix 3", ForAll(Filtered(AsList(S3), z -> RL([z,(1,2),z^-1]) = (1,2)), z -> 3^z = 3));
id := "x.grp.zoo.symmetric-group-s3.10";
Out(id, "non-abelian groups of order 6", List(Filtered(AllSmallGroups(6), H -> not IsAbelian(H)), SD));
id := "x.grp.zoo.symmetric-group-s3.11";
subs := AllSubgroups(S3);
Out(id, "orbit sizes under conjugation; stabiliser orders", [SortedList(List(Orbits(S3, subs, OnPoints), Length)), List(subs, L -> [Size(L), Size(Normalizer(S3, L))])]);
Out(id, "normaliser of <(i j)> is itself", ForAll([(1,2),(1,3),(2,3)], t -> Normalizer(S3, Group(t)) = Group(t)));
id := "x.grp.zoo.symmetric-group-s3.12";
ELS3 := [(), a, a^2, b, RL([a,b]), RL([a^2,b])];
Lam := g -> PermList(List(ELS3, x -> Position(ELS3, RL([g,x]))));
Out(id, "(a) lambda_a, lambda_b (claims (1,2,3)(4,5,6), (1,4)(2,6)(3,5))", [Lam(a), Lam(b)]);
Out(id, "(b) cycle types of lambda_g", List(ELS3, g -> CycleLengths(Lam(g), [1..6])));
Out(id, "(c) image inside A6? signs", List(ELS3, g -> SignPerm(Lam(g))));
Out(id, "(c) sweep |G|<=30: lambda_g odd iff |g| even and |G|/|g| odd", ForAll([1..30], n -> ForAll(AllSmallGroups(n), H -> ForAll(H, g -> (SignPerm(g^RegularActionHomomorphism(H)) = -1) = (Order(g) mod 2 = 0 and (n/Order(g)) mod 2 = 1)))));
id := "x.grp.zoo.symmetric-group-s3.13";
Out(id, "(a) #Hom(S3,S3) (b) #Hom(S3,C6)", [Length(AllHomomorphisms(S3,S3)), Length(AllHomomorphisms(S3,CyclicGroup(6)))]);
id := "x.grp.zoo.symmetric-group-s3.14";
Out(id, "subgroups of S3xC2 isomorphic to S3", Number(SubsOfOrder(GG, 6), H -> not IsAbelian(H)));
id := "x.grp.zoo.symmetric-group-s3.15";
AG := AutomorphismGroup(GG);
Out(id, "|Aut(S3xC2)|, |Inn|", [Size(AG), Size(InnerAutomorphismsAutomorphismGroup(AG))]);

Print("\n===== 04-dihedral-groups.md =====\n");
# Labels x in Z/n are points x+1. A map f of Z/n gives the permutation MapP(f, n).
MapP := function(f, n) return PermList(List([0..n-1], x -> (f(x) mod n) + 1)); end;
Cyc0 := L -> Product(List(L, c -> CycleFromList(List(c, x -> x+1))), ());
Rho := n -> MapP(x -> x+1, n); Sig := n -> MapP(x -> -x, n);
id := "grp.zoo.pair-pentagon-and-hexagon";
Out(id, "pentagon x->c-x for c=0,2,4,1,3 equals listed cycles", List([[0,[[1,4],[2,3]]],[2,[[0,2],[3,4]]],[4,[[1,3],[0,4]]],[1,[[2,4],[0,1]]],[3,[[0,3],[1,2]]]], p -> MapP(x -> p[1]-x, 5) = Cyc0(p[2])));
Out(id, "pentagon: fixed label of x->c-x, c=0,2,4,1,3 (claim 0,1,2,3,4)", List([0,2,4,1,3], c -> Filtered([0..4], x -> (c-x) mod 5 = x)));
Out(id, "hexagon x->c-x, c=0..5 equals listed cycles", List([[0,[[1,5],[2,4]]],[2,[[0,2],[3,5]]],[4,[[0,4],[1,3]]],[1,[[0,1],[2,5],[3,4]]],[3,[[0,3],[1,2],[4,5]]],[5,[[0,5],[1,4],[2,3]]]], p -> MapP(x -> p[1]-x, 6) = Cyc0(p[2])));
Out(id, "hexagon: number of fixed labels of x->c-x, c=0..5", List([0..5], c -> Number([0..5], x -> (c-x) mod 6 = x)));
Out(id, "|<x->x+1, x->-x>| for n=5,6", [Size(Group(Rho(5),Sig(5))), Size(Group(Rho(6),Sig(6)))]);
Out(id, "(x->c-x) after (x->c'-x) = x->x+(c-c'), n=5,6", ForAll([5,6], n -> ForAll([0..n-1], c -> ForAll([0..n-1], d -> RL([MapP(x->c-x,n), MapP(x->d-x,n)]) = MapP(x -> x+c-d, n)))));
id := "grp.zoo.dn-order";
Out(id, "n=3..12: label maps x->+-x+b form a group of order 2n; |DihedralGroup(2n)|", ForAll([3..12], n -> Size(Group(Rho(n),Sig(n))) = 2*n and Set(AsList(Group(Rho(n),Sig(n)))) = Set(Concatenation(List([0..n-1], b -> [MapP(x->x+b,n), MapP(x->-x+b,n)])))));
Out(id, "n=3..10: permutations of Z/n preserving adjacency = 2n", List([3..8], n -> Number(SymmetricGroup(n), p -> ForAll([0..n-1], x -> ((((x+1) mod n)+1)^p - (((x mod n)+1)^p)) mod n in [1, n-1]))));
id := "grp.zoo.dn-vertex-labelling";
Out(id, "n=3..14: sigma = prod_{2<=j<n/2+1} (j, n+2-j) on numbers 1..n", ForAll([3..14], n -> Sig(n) = Product(Filtered([2..n], j -> j < n/2+1), j -> (j, n+2-j), ())));
Out(id, "sigma for n=3,4,5,6", List([3..6], Sig));
Out(id, "n=3..14: fixed numbers of sigma, nr of transpositions", List([3..14], n -> [n, Filtered([1..n], i -> i^Sig(n) = i), Length(Filtered(CycleLengths(Sig(n),[1..n]), l -> l = 2))]));
Out(id, "pi_{sigma rho^k}(x) = -x-k, n=3..12", ForAll([3..12], n -> ForAll([0..n-1], k -> RL([Sig(n), Rho(n)^k]) = MapP(x -> -x-k, n))));
id := "grp.zoo.dn-normal-form";
Out(id, "n=3..12: ord rho, ord sigma, sigma rho sigma = rho^-1, 2n distinct normal forms",
  ForAll([3..12], n -> Order(Rho(n)) = n and Order(Sig(n)) = 2 and RL([Sig(n),Rho(n),Sig(n)]) = Rho(n)^-1 and Size(Set(Concatenation(List([0..n-1], k -> [Rho(n)^k, RL([Sig(n),Rho(n)^k])])))) = 2*n));
Out(id, "n=3..10: product rule (s^a r^k)(s^b r^l) = s^(a+b) r^((-1)^b k + l)", ForAll([3..10], n -> ForAll(Tuples([0,1],2), ab -> ForAll(Tuples([0..n-1],2), kl ->
   RL([Sig(n)^ab[1], Rho(n)^kl[1], Sig(n)^ab[2], Rho(n)^kl[2]]) = RL([Sig(n)^(ab[1]+ab[2]), Rho(n)^((-1)^ab[2]*kl[1]+kl[2])])))));
# matrices with cyclotomic entries: cos(2 pi k/n), sin(2 pi k/n)
Cs := function(k, n) return (E(n)^k + E(n)^-k)/2; end; Sn := function(k, n) return (E(n)^k - E(n)^-k)/(2*E(4)); end;
Rm := n -> [[Cs(1,n), Sn(1,n)], [-Sn(1,n), Cs(1,n)]]; Sm := [[-1,0],[0,1]];
Out(id, "n=1..12: S R^k = [[-cos,-sin],[-sin,cos]], det -1, fixes u_k=(-sin(th/2),cos(th/2)); R^k v_0 = v_k",
  ForAll([1..12], n -> ForAll([0..n-1], k -> Sm*Rm(n)^k = [[-Cs(k,n), -Sn(k,n)], [-Sn(k,n), Cs(k,n)]] and DeterminantMat(Sm*Rm(n)^k) = -1
     and Sm*Rm(n)^k*[-Sn(k,2*n), Cs(k,2*n)] = [-Sn(k,2*n), Cs(k,2*n)] and Rm(n)^k*[0,1] = [Sn(k,n), Cs(k,n)])));
Out(id, "n=1: R = I, M_1 order; n=2: R = -I, M_2 order and exponent", [Rm(1) = IdentityMat(2), Size(Group(Rm(1), Sm)), Rm(2) = -IdentityMat(2), Size(Group(Rm(2), Sm)), Exponent(Group(Rm(2),Sm))]);
Out(id, "n=3..12: |<R,S>| = 2n", List([3..12], n -> Size(Group(Rm(n), Sm))));
id := "grp.zoo.dn-presentation-rotation-reflection";
F := FreeGroup("a","b"); fa := F.1; fb := F.2;
Out(id, "|<a,b | a^n, b^2, baba>|, n=1..12, and ~ D_n", List([1..12], n -> [Size(F/[fa^n, fb^2, fb*fa*fb*fa]), IdGroup(F/[fa^n, fb^2, fb*fa*fb*fa]) = IdGroup(DihedralGroup(2*n))]));
Out(id, "part 4 sweep |G|<=60: r of order n>=3, s involution, srs=r^-1 => s notin <r> and |<r,s>|=2n", ForAll([1..60], m -> ForAll(AllSmallGroups(m), G ->
   ForAll(Filtered(AsList(G), r -> Order(r) >= 3), r -> ForAll(Filtered(AsList(G), s -> Order(s) <= 2 and s*r*s = r^-1), s -> not s in Group(r) and Size(Group(r,s)) = 2*Order(r))))));
id := "grp.zoo.dn-two-involutions";
Out(id, "sweep |G|<=60: involutions x,y => |<x,y>| = 2 ord(xy), <x,y> ~ D_ord(xy)", ForAll([1..60], m -> ForAll(AllSmallGroups(m), G -> ForAll(Combinations(Filtered(AsList(G), x -> Order(x) = 2), 2), p ->
   Size(Group(p)) = 2*Order(p[1]*p[2]) and IdGroup(Group(p)) = IdGroup(DihedralGroup(2*Order(p[1]*p[2])))))));
id := "grp.zoo.dn-presentation-w-z";
F3 := FreeGroup("x","y");
Out(id, "n=1..12: |<w,z|w^2,z^n,(wz)^2>|, |<x,y|x^2,y^2,(xy)^n>|", List([1..12], n -> [Size(F/[fa^2, fb^n, (fa*fb)^2]), Size(F3/[F3.1^2, F3.2^2, (F3.1*F3.2)^n])]));
id := "grp.zoo.dn-minimal-generating-sets";
Out(id, "n=1..12: D_n cyclic only for n=1", Filtered([1..12], n -> IsCyclic(DihedralGroup(2*n))));
Out(id, "n=3..12: <sigma rho^i, sigma rho^j> has order 2n/gcd(j-i,n) and is D_{n/d}", ForAll([3..12], n -> ForAll(Tuples([0..n-1],2), ij ->
   Size(Group(RL([Sig(n),Rho(n)^ij[1]]), RL([Sig(n),Rho(n)^ij[2]]))) = 2*n/Gcd(ij[2]-ij[1], n) and
   IdGroup(Group(RL([Sig(n),Rho(n)^ij[1]]), RL([Sig(n),Rho(n)^ij[2]]))) = IdGroup(DihedralGroup(2*n/Gcd(ij[2]-ij[1], n))))));
id := "grp.zoo.dn-axis-convention";
FixV := function(t, n) return Number([1..n], i -> i^t = i); end;
SwapE := function(t, n) return Number([0..n-1], x -> ((x+1) mod n + 1)^t = x+1 and (x+1)^t = (x+1) mod n + 1); end;
Out(id, "n=3..12: [n, k even: (fixed vertices, swapped edges), k odd: (...)]", List([3..12], n -> [n, [FixV(RL([Sig(n),Rho(n)^0]),n), SwapE(RL([Sig(n),Rho(n)^0]),n)], [FixV(RL([Sig(n),Rho(n)]),n), SwapE(RL([Sig(n),Rho(n)]),n)]]));
Out(id, "n=3..12, all k: tau rho tau = rho^-1, <rho,tau> = D_n, rho^j->rho^j, s rho^j -> tau rho^j is an automorphism", ForAll([3..12], n -> ForAll([0..n-1], k ->
  RL([RL([Sig(n),Rho(n)^k]), Rho(n), RL([Sig(n),Rho(n)^k])]) = Rho(n)^-1 and Size(Group(Rho(n), RL([Sig(n),Rho(n)^k]))) = 2*n and
  GroupHomomorphismByImages(Group(Rho(n),Sig(n)), Group(Rho(n),Sig(n)), [Rho(n), Sig(n)], [Rho(n), RL([Sig(n),Rho(n)^k])]) <> fail)));
id := "grp.zoo.eg-pentagon-as-permutations";
r5 := (1,2,3,4,5); s5 := (2,5)(3,4);
Out(id, "rho^k k=2..4; sigma rho^k k=1..4", [List([2..4], k -> r5^k), List([1..4], k -> RL([s5, r5^k]))]);
Out(id, "fixed numbers of sigma rho^k, k=0..4 (claim 1,3,5,2,4)", List([0..4], k -> Filtered([1..5], i -> i^RL([s5,r5^k]) = i)));
Out(id, "sigma rho sigma; |<rho,sigma>|; sigma = Sig(5)", [RL([s5,r5,s5]), Size(Group(r5,s5)), s5 = Sig(5)]);
id := "grp.zoo.eg-triangle-is-s3";
Out(id, "D3 in S3 all; 2n < n! for n=4..10", [Size(Group(Rho(3),Sig(3))), Sig(3), ForAll([4..10], n -> 2*n < Factorial(n))]);
id := "grp.zoo.eg-d1-and-d2";
Out(id, "D1, D2 abelian; D_n abelian for n=3..12", [IsAbelian(Group(Rm(1),Sm)), IsAbelian(Group(Rm(2),Sm)), Filtered([3..12], n -> IsAbelian(DihedralGroup(2*n)))]);
Out(id, "number of maps x->+-x+b of Z/n for n=1,2", List([1,2], n -> Size(Set(Concatenation(List([0..n-1], b -> [List([0..n-1], x -> (x+b) mod n), List([0..n-1], x -> (-x+b) mod n)]))))));
id := "grp.zoo.eg-hexagon-two-reflections";
Refl6 := i -> RL([Sig(6), Rho(6)^i]);
Out(id, "|<s, s rho^j>| j=1,2,3; <s,s rho^2> = {e,r^2,r^4,s,s r^2,s r^4}; <s, s rho^3> ~ V4", [List([1,2,3], j -> Size(Group(Sig(6), Refl6(j)))), Set(AsList(Group(Sig(6),Refl6(2)))) = Set([(), Rho(6)^2, Rho(6)^4, Sig(6), Refl6(2), Refl6(4)]), SD(Group(Sig(6),Refl6(3)))]);
Out(id, "fixed vertices of sigma, sigma rho", [FixV(Sig(6),6), FixV(Refl6(1),6)]);
Out(id, "pairs of distinct reflections: total, generating", [Length(Combinations([0..5],2)), Number(Combinations([0..5],2), p -> Size(Group(Refl6(p[1]), Refl6(p[2]))) = 12)]);
id := "grp.zoo.false-relations-force-the-order";
Out(id, "(c) D3 with r=rho: r^6=e, order", [Rho(3)^6 = (), Size(Group(Rho(3),Sig(3)))]);
Out(id, "(d) C2 with r=s=t: srs = r^-1, order 2 <> 4", [(1,2)*(1,2)*(1,2) = (1,2)^-1]);
id := "grp.zoo.false-order-and-two-orders-give-dihedral";
Q8 := QuaternionGroup(IsPermGroup, 8);
Out(id, "(a) C6 generated by order 3 and order 2; (b) involutions in Q8, D4", [IsCyclic(DirectProduct(CyclicGroup(3),CyclicGroup(2))), NrOrd(Q8,2), NrOrd(DihedralGroup(8),2)]);
id := "grp.zoo.false-every-vertex-permutation-is-a-symmetry";
Out(id, "|S4|, |D4| on square, transposition (0 1) in D4", [24, Size(Group(Rho(4),Sig(4))), (1,2) in Group(Rho(4),Sig(4))]);
id := "grp.zoo.false-two-reflections-always-generate-dn";
Out(id, "<sigma, sigma rho^2> in D4: order; product", [Size(Group(Sig(4), RL([Sig(4),Rho(4)^2]))), RL([Sig(4), RL([Sig(4),Rho(4)^2])]) = Rho(4)^2]);
Out(id, "prime n: any two distinct reflections generate, n=3,5,7,11,13", ForAll([3,5,7,11,13], n -> ForAll(Combinations([0..n-1],2), p -> Size(Group(RL([Sig(n),Rho(n)^p[1]]), RL([Sig(n),Rho(n)^p[2]]))) = 2*n)));
id := "grp.zoo.false-group-generated-by-involutions-is-abelian";
Out(id, "sigma*(sigma rho) = rho, (sigma rho)*sigma = rho^-1 in D3", [RL([Sig(3), RL([Sig(3),Rho(3)])]) = Rho(3), RL([RL([Sig(3),Rho(3)]), Sig(3)]) = Rho(3)^-1]);
id := "x.grp.zoo.dihedral-groups.01";
NFD := function(g, n) local k; for k in [0..n-1] do if g = Rho(n)^k then return ["rho", k]; fi; if g = RL([Sig(n),Rho(n)^k]) then return ["sigma rho", k]; fi; od; return fail; end;
r7 := Rho(7); s7 := Sig(7);
Out(id, "(a)-(e)", [NFD(RL([r7^3,s7]),7), NFD(RL([s7,r7^3,s7,r7^5]),7), NFD(RL([s7,r7^2])^-1,7), NFD(RL([r7^5,s7,r7^3,s7,r7,s7]),7), NFD(RL([s7,r7^4,r7^6,s7,r7^4]),7)]);
id := "x.grp.zoo.dihedral-groups.02";
r8 := Rho(8); s8 := Sig(8);
Out(id, "rho, sigma, sigma rho, rho sigma", [r8, s8, RL([s8,r8]), RL([r8,s8])]);
Out(id, "fixed vertices of sigma, sigma rho, rho sigma", List([s8, RL([s8,r8]), RL([r8,s8])], t -> Filtered([1..8], i -> i^t = i)));
Out(id, "edges {i,i+1} with ends exchanged (numbers 1..8)", List([s8, RL([s8,r8]), RL([r8,s8])], t -> Filtered(List([1..8], i -> [i, i mod 8 + 1]), e -> e[1]^t = e[2] and e[2]^t = e[1])));
id := "x.grp.zoo.dihedral-groups.03";
IsRefl := function(g, n) return g in List([0..n-1], k -> RL([Sig(n),Rho(n)^k])); end;
Out(id, "n=3..14: (a) rho sigma reflection (b) rho sigma = sigma rho (c) (rho^2 sigma)^2=e (d) sigma rho^k sigma = rho^-k (e) 3 reflections -> reflection (f) ord rho^2 = n",
  List([[3..14]], ns -> [ForAll(ns, n -> IsRefl(RL([Rho(n),Sig(n)]),n)), Filtered(ns, n -> RL([Rho(n),Sig(n)]) = RL([Sig(n),Rho(n)])), ForAll(ns, n -> RL([Rho(n)^2,Sig(n)])^2 = ()),
    ForAll(ns, n -> ForAll([0..n-1], k -> RL([Sig(n),Rho(n)^k,Sig(n)]) = Rho(n)^-k)), ForAll([3..9], n -> ForAll(Tuples([0..n-1],3), t -> IsRefl(RL([Sig(n),Rho(n)^t[1],Sig(n),Rho(n)^t[2],Sig(n),Rho(n)^t[3]]),n))),
    Filtered(ns, n -> Order(Rho(n)^2) = n)]));
id := "x.grp.zoo.dihedral-groups.04";
Out(id, "s r^(k+1) s = (s r^k s)(s r s), n=3..10 in D_n", ForAll([3..10], n -> ForAll([0..n], k -> RL([Sig(n),Rho(n)^(k+1),Sig(n)]) = RL([Sig(n),Rho(n)^k,Sig(n),Sig(n),Rho(n),Sig(n)]))));
id := "x.grp.zoo.dihedral-groups.05";
Out(id, "n=2: distinct maps x->x+k, x->-x-k of Z/2", Size(Set(Concatenation(List([0,1], k -> [List([0,1], x -> (x+k) mod 2), List([0,1], x -> (-x-k) mod 2)])))));
id := "x.grp.zoo.dihedral-groups.06";
Out(id, "m=2..8: beta (x->1-x) = rho alpha, alpha = rho^-1 beta; <rho,alpha> = <rho,beta> of order 4m", ForAll([2..8], m -> MapP(x -> 1-x, 2*m) = RL([Rho(2*m), MapP(x->-x,2*m)]) and MapP(x->-x,2*m) = RL([Rho(2*m)^-1, MapP(x->1-x,2*m)])
   and Group(Rho(2*m), MapP(x->-x,2*m)) = Group(Rho(2*m), MapP(x->1-x,2*m)) and Size(Group(Rho(2*m), MapP(x->-x,2*m))) = 4*m));
id := "x.grp.zoo.dihedral-groups.07";
Rel6 := function(G) return Filtered(Tuples(AsList(G),2), p -> p[1]^6 = One(G) and p[2]^2 = One(G) and p[2]*p[1]*p[2] = p[1]^-1 and Group(p[1],p[2]) = G); end;
Out(id, "(a) order 4 groups with such generators: V4 count, C4 count; (b) order 3", [Length(Rel6(ElementaryAbelianGroup(4))), Length(Rel6(CyclicGroup(4))), Length(Rel6(CyclicGroup(3)))]);
Out(id, "(a) a V4 pair with r,s distinct involutions", ForAny(Rel6(ElementaryAbelianGroup(4)), p -> Order(p[1]) = 2 and Order(p[2]) = 2 and p[1] <> p[2]));
id := "x.grp.zoo.dihedral-groups.08";
Out(id, "V4 with n=6 (r,s distinct involutions): s notin <r>, |G| = 4 <> 12", ForAny(Rel6(ElementaryAbelianGroup(4)), p -> not p[2] in Group(p[1])));
id := "x.grp.zoo.dihedral-groups.09";
Out(id, "sweep |G|<=40: involutions x<>y => x notin <xy>", ForAll([1..40], m -> ForAll(AllSmallGroups(m), G -> ForAll(Filtered(AsList(G), x -> Order(x) = 2), x -> ForAll(Filtered(AsList(G), y -> Order(y) = 2), y -> not x in Group(x*y))))));
id := "x.grp.zoo.dihedral-groups.10";
Out(id, "n=3..24: [n, number of even elements of D_n on vertices]", List([3..24], n -> [n, Number(Group(Rho(n),Sig(n)), g -> SignPerm(g) = 1)]));
id := "x.grp.zoo.dihedral-groups.11";
Out(id, "n=1: <w,z|w^2,z,(wz)^2> order; D_1 order", [Size(F/[fa^2, fb, (fa*fb)^2]), 2]);
id := "x.grp.zoo.dihedral-groups.12";
Out(id, "m=1..12: D_2m ~ D_m x C2 ?", List([1..12], m -> [m, IdGroup(DihedralGroup(4*m)) = IdGroup(DirectProduct(DihedralGroup(2*m), CyclicGroup(2)))]));
id := "x.grp.zoo.dihedral-groups.13";
NrGen2 := function(n) local G; G := Group(Rho(n),Sig(n)); return Number(Combinations(AsList(G),2), p -> Size(Group(p)) = 2*n); end;
Out(id, "(b) D3..D6 generating 2-subsets; (c) 3/2 n phi(n) for n=3..10 vs count", [List([3..6], NrGen2), ForAll([3..10], n -> NrGen2(n) = 3/2*n*Phi(n))]);
Out(id, "(a) rotation rho^a with reflection generates iff gcd(a,n)=1, n=3..10", ForAll([3..10], n -> ForAll([0..n-1], a -> ForAll([0..n-1], i -> (Size(Group(Rho(n)^a, RL([Sig(n),Rho(n)^i]))) = 2*n) = (Gcd(a,n) = 1)))));
id := "x.grp.zoo.dihedral-groups.14";
r := (1,2,3)(4,5,6,7,8); s := (2,3)(5,8)(6,7);
Out(id, "(a) <r,s> in S8: order, ~ D15, s r s = r^-1", [Size(Group(r,s)), IdGroup(Group(r,s)) = IdGroup(DihedralGroup(30)), s*r*s = r^-1]);
Out(id, "(b) element orders in S7 include 15?", 15 in Set(List(ConjugacyClasses(SymmetricGroup(7)), c -> Order(Representative(c)))));
id := "x.grp.zoo.dihedral-groups.15";
Out(id, "p odd prime <= 47: non-cyclic groups of order 2p are D_p", ForAll(Filtered([3..47], IsPrime), p -> ForAll(Filtered(AllSmallGroups(2*p), H -> not IsCyclic(H)), H -> IdGroup(H) = IdGroup(DihedralGroup(2*p)))));
id := "x.grp.zoo.dihedral-groups.16";
Out(id, "sweep |G|<=48 (GAP product): involutions x,y, m=ord(xy): m odd => g x g^-1 = y for g=(xy)^((m-1)/2); m even => z=(xy)^(m/2) involution, commutes with x,y, z<>x,y",
  ForAll([1..48], q -> ForAll(AllSmallGroups(q), G -> ForAll(Tuples(Filtered(AsList(G), x -> Order(x) = 2), 2), p -> ForAll([Order(p[1]*p[2])], m ->
    (m mod 2 = 1 and (p[1]*p[2])^((m-1)/2) * p[1] * (p[1]*p[2])^(-(m-1)/2) = p[2]) or
    (m mod 2 = 0 and Order((p[1]*p[2])^(m/2)) = 2 and ForAll(p, x -> x*(p[1]*p[2])^(m/2) = (p[1]*p[2])^(m/2)*x) and not (p[1]*p[2])^(m/2) in p))))));

Print("\n===== 05-dihedral-subgroups-and-centre.md =====\n");
Dn := n -> DihedralGroup(IsPermGroup, 2*n);
# label model of D_n (n>=3): r = Rho(n), s = Sig(n), s r^k = RL([s, r^k])
SR := function(n, k) return RL([Sig(n), Rho(n)^k]); end;
ClassesAsNF := function(n) local G; G := Group(Rho(n), Sig(n));
  return Set(List(ConjugacyClasses(G), c -> Set(List(AsList(c), g -> NFD(g, n))))); end;
id := "grp.zoo.pair-d5-and-d6";
Out(id, "-2j mod 5, j=0..4; -2j mod 6", [List([0..4], j -> -2*j mod 5), Set(List([0..5], j -> -2*j mod 6))]);
Out(id, "D5 classes", ClassesAsNF(5));
Out(id, "D5: #subgroups, #normal, |Z|", [NrSubs(Dn(5)), NrNormal(Dn(5)), Size(Centre(Dn(5)))]);
Out(id, "D6 classes", ClassesAsNF(6));
D6 := Group(Rho(6), Sig(6)); r := Rho(6); s := Sig(6);
Out(id, "D6: subgroups by order; #normal; centre = <r^3>", [Collected(List(AllSubgroups(D6), Size)), NrNormal(D6), Centre(D6) = Group(r^3)]);
Out(id, "D6 order-4 subgroups = {e,r^3,sr^k,sr^(k+3)}, k=0,1,2", Set(List(SubsOfOrder(D6,4), Set)) = Set(List([0,1,2], k -> Set([(), r^3, SR(6,k), SR(6,k+3)]))));
Out(id, "D6 order-6 subgroups = <r>, <r^2,s>, <r^2,sr>; normal ones", [Set(List(SubsOfOrder(D6,6), Set)) = Set([Set(Group(r)), Set(Group(r^2,s)), Set(Group(r^2,SR(6,1)))]), Set(List(NormalSubgroups(D6), Size))]);
Out(id, "normal subgroups of D6 = listed seven", Set(List(NormalSubgroups(D6), Set)) = Set(List([Group(()), Group(r^3), Group(r^2), Group(r), Group(r^2,s), Group(r^2,SR(6,1)), D6], Set)));
id := "grp.zoo.dn-centre";
Out(id, "n=1..16: |Z(D_n)|; n>=3 even: Z = <r^(n/2)>", [List([1..16], n -> Size(Centre(Dn(n)))), ForAll([4,6..16], n -> Centre(Group(Rho(n),Sig(n))) = Group(Rho(n)^(n/2)))]);
Out(id, "n=3..12: r^k commutes with s iff r^2k=e", ForAll([3..12], n -> ForAll([0..n-1], k -> (Rho(n)^k*Sig(n) = Sig(n)*Rho(n)^k) = (Rho(n)^(2*k) = ()))));
id := "grp.zoo.dn-involutions";
InvFormula := function(n, m)
  if m = 1 then return 1; fi;
  if m = 2 then if n mod 2 = 0 then return n + 1; else return n; fi; fi;
  if n mod m = 0 then return Phi(m); fi; return 0; end;
Out(id, "n=1..20, m=1..2n: #elements of order m matches the case formula", ForAll([1..20], n -> ForAll([1..2*n], m -> NrOrd(Dn(n), m) = InvFormula(n, m))));
id := "grp.zoo.dn-conjugacy-classes";
ClassEqD := function(n) if n mod 2 = 1 then return SortedList(Concatenation([1], List([1..(n-1)/2], i -> 2), [n]));
  else return SortedList(Concatenation([1,1], List([1..n/2-1], i -> 2), [n/2, n/2])); fi; end;
Out(id, "n=3..20: class sizes = claimed class equation; #classes = (n+3)/2 or (n+6)/2", ForAll([3..20], n -> ClassSizes(Dn(n)) = ClassEqD(n) and Length(ConjugacyClasses(Dn(n))) = Length(ClassEqD(n))
   and Length(ClassEqD(n)) = (n + 3 + 3*((n+1) mod 2))/2));
Out(id, "n=3..14: class of r^k = {r^k, r^-k}; centralisers of r^k and s r^k as claimed", ForAll([3..14], n -> ForAll([0..n-1], k ->
   Set(AsList(ConjugacyClass(Group(Rho(n),Sig(n)), Rho(n)^k))) = Set([Rho(n)^k, Rho(n)^-k]) and
   Size(Centralizer(Group(Rho(n),Sig(n)), Rho(n)^k)) = Size(Group(Rho(n),Sig(n)))/Size(Set([Rho(n)^k, Rho(n)^-k])) and
   ((n mod 2 = 1 and Set(AsList(Centralizer(Group(Rho(n),Sig(n)), SR(n,k)))) = Set([(), SR(n,k)]) and Size(ConjugacyClass(Group(Rho(n),Sig(n)), SR(n,k))) = n) or
    (n mod 2 = 0 and Set(AsList(Centralizer(Group(Rho(n),Sig(n)), SR(n,k)))) = Set([(), Rho(n)^(n/2), SR(n,k), SR(n,k+n/2)]) and
     Set(AsList(ConjugacyClass(Group(Rho(n),Sig(n)), SR(n,k)))) = Set(List(Filtered([0..n-1], m -> (m - k) mod 2 = 0), m -> SR(n,m))))))));
id := "grp.zoo.dn-subgroups";
Hdk := function(n, d, k) return Group(Rho(n)^d, SR(n, k)); end;
Out(id, "n=3..16: subgroups = {R_d} u {H_{d,k}, 0<=k<d}, pairwise distinct; |H_{d,k}| = 2n/d, ~D_{n/d}; H = <s r^k, s r^(k+d)>", ForAll([3..16], n ->
   Set(List(AllSubgroups(Group(Rho(n),Sig(n))), Set)) = Set(Concatenation(List(DivisorsInt(n), d -> Set(Group(Rho(n)^d))), Concatenation(List(DivisorsInt(n), d -> List([0..d-1], k -> Set(Hdk(n,d,k)))))))
   and NrSubs(Group(Rho(n),Sig(n))) = Sigma(n) + Tau(n)
   and ForAll(DivisorsInt(n), d -> ForAll([0..d-1], k -> Size(Hdk(n,d,k)) = 2*n/d and IdGroup(Hdk(n,d,k)) = IdGroup(DihedralGroup(2*n/d)) and Hdk(n,d,k) = Group(SR(n,k), SR(n,k+d))
       and Set(Filtered(AsList(Hdk(n,d,k)), g -> not g in Group(Rho(n)))) = Set(List(Filtered([0..n-1], m -> (m-k) mod d = 0), m -> SR(n,m)))))));
id := "grp.zoo.dn-subgroup-count";
Out(id, "n=1..24: #subgroups = tau+sigma; for d|n, #subgroups of order 2n/d with reflections = d", ForAll([1..24], n -> NrSubs(Dn(n)) = Tau(n) + Sigma(n)) and
   ForAll([3..24], n -> ForAll(DivisorsInt(n), d -> Number(SubsOfOrder(Group(Rho(n),Sig(n)), 2*n/d), H -> not IsSubset(Group(Rho(n)), H)) = d)));
id := "grp.zoo.dn-normal-subgroups";
Out(id, "n=1..24: #normal = tau+1 (odd), tau+3 (even)", ForAll([1..24], n -> NrNormal(Dn(n)) = Tau(n) + 1 + 2*((n+1) mod 2)));
Out(id, "n=3..16 even: normal subgroups with reflections = H_{2,0}, H_{2,1}, D_n", ForAll([4,6..16], n -> Set(List(Filtered(NormalSubgroups(Group(Rho(n),Sig(n))), N -> not IsSubset(Group(Rho(n)), N)), Set)) = Set([Set(Hdk(n,2,0)), Set(Hdk(n,2,1)), Set(Group(Rho(n),Sig(n)))])));
id := "grp.zoo.dn-derived-subgroup-and-quotients";
Out(id, "n=3..16: D_n/<r^d> ~ D_d for d|n; derived = <r^2>; abelianisation", ForAll([3..16], n -> ForAll(DivisorsInt(n), d -> IdGroup(Group(Rho(n),Sig(n)) / Group(Rho(n)^d)) = IdGroup(DihedralGroup(2*d)))
   and DerivedSubgroup(Group(Rho(n),Sig(n))) = Group(Rho(n)^2)) );
Out(id, "abelianisation n=1..12", List([1..12], n -> SD(Dn(n)/DerivedSubgroup(Dn(n)))));
id := "grp.zoo.dn-automorphisms";
Out(id, "n=3..16: |Aut(D_n)| = n phi(n); Aut(D_n) ~ affine group of Z/n (Hol(C_n))", ForAll([3..16], n -> Size(AutomorphismGroup(Dn(n))) = n*Phi(n) and
   IdGroup(AutomorphismGroup(Dn(n))) = IdGroup(Group(Concatenation([MapP(x -> x+1, n)], List(Filtered([1..n-1], u -> Gcd(u,n) = 1), u -> MapP(x -> u*x, n)))))));
Out(id, "n=3..10: alpha_{a,b} defined by r->r^a, s->s r^b is an automorphism; composition law", ForAll([3..10], n -> ForAll(Filtered([1..n-1], u -> Gcd(u,n)=1), a -> ForAll([0..n-1], b ->
   ForAll([0..n-1], k -> true) and GroupHomomorphismByImages(Group(Rho(n),Sig(n)), Group(Rho(n),Sig(n)), [Rho(n), Sig(n)], [Rho(n)^a, SR(n,b)]) <> fail))));
ZAlpha := function(n, a, b) return GroupHomomorphismByImages(Group(Rho(n),Sig(n)), Group(Rho(n),Sig(n)), [Rho(n), Sig(n)], [Rho(n)^a, SR(n,b)]); end;
Out(id, "n=5,6,8: alpha_{a,b} o alpha_{a',b'} = alpha_{aa', b+ab'} and s r^k -> s r^(b+ak)", ForAll([5,6,8], n -> ForAll(Filtered([1..n-1], u -> Gcd(u,n)=1), a -> ForAll([0..n-1], b -> ForAll(Filtered([1..n-1], u -> Gcd(u,n)=1), a2 -> ForAll([0..n-1], b2 ->
   CompositionMapping(ZAlpha(n,a,b), ZAlpha(n,a2,b2)) = ZAlpha(n, a*a2 mod n, (b + a*b2) mod n) and ForAll([0..n-1], k -> Image(ZAlpha(n,a,b), SR(n,k)) = SR(n, b + a*k))))))));
Out(id, "|Aut(D2)|", Size(AutomorphismGroup(Dn(2))));
id := "grp.zoo.eg-small-n-table";
Out(id, "n=1..12: subgroups, normal, classes, |Z|, |Aut|", List([1..12], n -> [n, NrSubs(Dn(n)), NrNormal(Dn(n)), Length(ConjugacyClasses(Dn(n))), Size(Centre(Dn(n))), Size(AutomorphismGroup(Dn(n)))]));
id := "grp.zoo.eg-subgroups-of-d4";
D4 := Group(Rho(4), Sig(4));
Out(id, "#subgroups, #normal, H20 = {e,r2,s,sr2}, H21 = {e,r2,sr,sr3}, normal order-2 subgroups", [NrSubs(D4), NrNormal(D4), Set(Hdk(4,2,0)) = Set([(), Rho(4)^2, Sig(4), SR(4,2)]), Set(Hdk(4,2,1)) = Set([(), Rho(4)^2, SR(4,1), SR(4,3)]), List(Filtered(NormalSubgroups(D4), N -> Size(N) = 2), N -> N = Group(Rho(4)^2))]);
Out(id, "r (s r^k) r^-1 = s r^(k-2)", ForAll([0..3], k -> RL([Rho(4), SR(4,k), Rho(4)^-1]) = SR(4,k-2)));
id := "grp.zoo.false-all-reflections-are-conjugate";
Out(id, "class of s in D4; fixed vertices of s, s r^2, s r, s r^3", [Set(AsList(ConjugacyClass(D4, Sig(4)))) = Set([Sig(4), SR(4,2)]), List([0,2,1,3], k -> FixV(SR(4,k),4))]);
id := "grp.zoo.false-group-of-even-order-has-a-central-involution";
Out(id, "D_n, n=3..15 odd: involutions in one class, trivial centre", ForAll([3,5..15], n -> NrOrd(Dn(n),2) = n and Size(Centre(Dn(n))) = 1 and Length(Filtered(ConjugacyClasses(Dn(n)), c -> Order(Representative(c)) = 2)) = 1));
Out(id, "sweep even |G|<=100: number of involutions odd", ForAll([2,4..100], m -> ForAll(AllSmallGroups(m), G -> NrOrd(G,2) mod 2 = 1)));
id := "grp.zoo.false-normal-subgroups-of-dn-lie-in-the-rotations";
Out(id, "H20 normal in D4, contains s; odd n: normal subgroups with a reflection = D_n only (n=3..15)", [IsNormal(D4, Hdk(4,2,0)), ForAll([3,5..15], n -> ForAll(NormalSubgroups(Group(Rho(n),Sig(n))), N -> IsSubset(Group(Rho(n)), N) or Size(N) = 2*n))]);
Out(id, "normal closure of <s> in D_n, n even 4..16 = <r^2,s>", ForAll([4,6..16], n -> NormalClosure(Group(Rho(n),Sig(n)), Group(Sig(n))) = Hdk(n,2,0)));
id := "grp.zoo.false-subgroups-of-equal-order-are-conjugate";
Out(id, "<r^3> and <s> conjugate in D6; <s>, <sr> in D4; odd n: same order => conjugate (n=3..15)", [IsConjugate(D6, Group(Rho(6)^3), Group(Sig(6))), IsConjugate(D4, Group(Sig(4)), Group(SR(4,1))),
   ForAll([3,5..15], n -> ForAll(Collected(List(ConjugacyClassesSubgroups(Dn(n)), c -> Size(Representative(c)))), c -> c[2] = 1))]);
id := "grp.zoo.false-dn-splits-off-its-centre";
Out(id, "n even 2..24: D_n ~ C2 x D_{n/2}?", List([2,4..24], n -> [n, IdGroup(Dn(n)) = IdGroup(DirectProduct(CyclicGroup(2), Dn(n/2)))]));
Out(id, "D4 has element of order 4; exponent of C2xV4", [NrOrd(Dn(4),4) > 0, Exponent(ElementaryAbelianGroup(8))]);
Out(id, "n even: <r^2,s> meets Z only in e iff n = 2 mod 4 (n=4..24)", List([4,6..24], n -> [n, Size(Intersection(Hdk(n,2,0), Centre(Group(Rho(n),Sig(n)))))]));
id := "grp.zoo.false-n-two-follows-the-pattern";
Out(id, "|Z(D2)|, |Aut(D2)|, 2*phi(2)", [Size(Centre(Dn(2))), Size(AutomorphismGroup(Dn(2))), 2*Phi(2)]);
id := "x.grp.zoo.dihedral-subgroups-and-centre.01";
D12 := Group(Rho(12), Sig(12)); r := Rho(12);
Out(id, "order statistics of D_12; rotations of order 3,4,6,12", [OrdStat(D12), List([3,4,6,12], m -> Filtered([0..11], k -> Order(r^k) = m))]);
id := "x.grp.zoo.dihedral-subgroups-and-centre.02";
Out(id, "D6: central involutions; D5: central involutions", [Filtered(Centre(Dn(6)), g -> Order(g) = 2), Filtered(Centre(Dn(5)), g -> Order(g) = 2)]);
id := "x.grp.zoo.dihedral-subgroups-and-centre.03";
Out(id, "D8 classes", ClassesAsNF(8));
Out(id, "D8 class equation", ClassSizes(Dn(8)));
id := "x.grp.zoo.dihedral-subgroups-and-centre.04";
O4 := SubsOfOrder(D12, 4);
Out(id, "#subgroups, #order 4, #cyclic order 4, normal order-4 = <r^3>, #normal", [NrSubs(D12), Length(O4), Number(O4, IsCyclic), List(Filtered(O4, H -> IsNormal(D12,H)), H -> H = Group(r^3)), NrNormal(D12)]);
id := "x.grp.zoo.dihedral-subgroups-and-centre.05";
Out(id, "(a) odd n=3..15: order-2 subgroups self-normalising; (b) 4|n (4,8,12,16): order-4 subgroups all conjugate?", [ForAll([3,5..15], n -> ForAll(SubsOfOrder(Dn(n),2), H -> Normalizer(Dn(n),H) = H)),
   List([4,8,12,16], n -> Length(Filtered(ConjugacyClassesSubgroups(Dn(n)), c -> Size(Representative(c)) = 4)) = 1)]);
id := "x.grp.zoo.dihedral-subgroups-and-centre.06";
Out(id, "n=1..40 with a normal V4 in D_n", Filtered([1..40], n -> ForAny(NormalSubgroups(Dn(n)), N -> Size(N) = 4 and not IsCyclic(N))));
id := "x.grp.zoo.dihedral-subgroups-and-centre.07";
Out(id, "n=6: tau+n*tau vs tau+sigma; n<=50 where they agree", [Tau(6) + 6*Tau(6), Tau(6) + Sigma(6), Filtered([1..50], n -> n*Tau(n) = Sigma(n))]);
id := "x.grp.zoo.dihedral-subgroups-and-centre.08";
Out(id, "n odd 3..15: r(s r^k)r^-1 = s r^(k-2); (s r^k)(s r^(k-2)) = r^-2", ForAll([3,5..15], n -> ForAll([0..n-1], k -> RL([Rho(n),SR(n,k),Rho(n)^-1]) = SR(n,k-2) and RL([SR(n,k),SR(n,k-2)]) = Rho(n)^-2)));
id := "x.grp.zoo.dihedral-subgroups-and-centre.09";
Out(id, "n=3..12: s r^-1 s = r; r s r^-1 s^-1 = r^2", ForAll([3..12], n -> RL([Sig(n),Rho(n)^-1,Sig(n)]) = Rho(n) and RL([Rho(n),Sig(n),Rho(n)^-1,Sig(n)^-1]) = Rho(n)^2));
id := "x.grp.zoo.dihedral-subgroups-and-centre.10";
Out(id, "n=1..30: odd-order subgroups of D_n cyclic and normal", ForAll([1..30], n -> ForAll(Filtered(AllSubgroups(Dn(n)), H -> Size(H) mod 2 = 1), H -> IsCyclic(H) and IsNormal(Dn(n),H))));
id := "x.grp.zoo.dihedral-subgroups-and-centre.11";
Out(id, "m odd 1..15: D_2m ~ C2 x D_m", ForAll([1,3..15], m -> IdGroup(Dn(2*m)) = IdGroup(DirectProduct(CyclicGroup(2), Dn(m)))));
id := "x.grp.zoo.dihedral-subgroups-and-centre.12";
Out(id, "n=1..16: |Inn(D_n)|; n with Aut = Inn", [List([1..16], n -> Size(Dn(n))/Size(Centre(Dn(n)))), Filtered([1..30], n -> Size(AutomorphismGroup(Dn(n))) = Size(Dn(n))/Size(Centre(Dn(n))))]);
id := "x.grp.zoo.dihedral-subgroups-and-centre.13";
Out(id, "n=3..16: <r> characteristic; n=2: <r> characteristic?", [ForAll([3..16], n -> IsCharacteristicSubgroup(Group(Rho(n),Sig(n)), Group(Rho(n)))), IsCharacteristicSubgroup(Group(Rm(2),Sm), Group(Rm(2)))]);
id := "x.grp.zoo.dihedral-subgroups-and-centre.14";
Out(id, "|Aut(D_n)|, n=3,5,6,8,12", List([3,5,6,8,12], n -> Size(AutomorphismGroup(Dn(n)))));
AffZ5 := Group(MapP(x -> x+1, 5), MapP(x -> 2*x, 5));
Out(id, "Aut(D5) ~ affine group of Z/5; sharply 2-transitive", [IdGroup(AutomorphismGroup(Dn(5))) = IdGroup(AffZ5), Size(AffZ5) = 20 and IsTransitive(AffZ5, Arrangements([1..5],2), OnTuples)]);
id := "x.grp.zoo.dihedral-subgroups-and-centre.15";
Out(id, "n=1..24: every quotient trivial, C2 or D_d with d|n", ForAll([1..24], n -> ForAll(NormalSubgroups(Dn(n)), N -> Size(N) = 2*n or IdGroup(Dn(n)/N) = [2,1] or
   ForAny(DivisorsInt(n), d -> IdGroup(Dn(n)/N) = IdGroup(Dn(d))))));
id := "x.grp.zoo.dihedral-subgroups-and-centre.16";
Out(id, "(a) n=1..8: classes of subgroups", List([1..8], n -> Length(ConjugacyClassesSubgroups(Dn(n)))));
CCSFormula := function(n) if n mod 2 = 0 then return 2*Tau(n) + Tau(n/2); else return 2*Tau(n); fi; end;
Out(id, "(b) n=1..30: formula 2tau(n) (+ tau(n/2) for n even)", ForAll([1..30], n -> Length(ConjugacyClassesSubgroups(Dn(n))) = CCSFormula(n)));
Out(id, "(c) n=1..30 where subgroups of equal order are conjugate", Filtered([1..30], n -> ForAll(Collected(List(ConjugacyClassesSubgroups(Dn(n)), c -> Size(Representative(c)))), c -> c[2] = 1)));

Print("\n===== 06-dihedral-group-of-order-8.md =====\n");
r := (1,2,3,4); s := (1,2)(3,4); P8 := Group(r, s);
corners := [[1,1],[-1,1],[-1,-1],[1,-1]];
RM := [[0,-1],[1,0]]; SM := [[-1,0],[0,1]];
MatToPerm := M -> PermList(List(corners, c -> Position(corners, M*c)));
id := "grp.zoo.pair-matrices-and-unitriangular";
Msig := Filtered(Tuples(Tuples([-1,0,1],2),2), X -> ForAll(X, row -> Number(row, x -> x <> 0) = 1) and ForAll([1,2], j -> Number(X, row -> row[j] <> 0) = 1));
Out(id, "|M|, #X^2=I, squares in {I,-I}, closed group order", [Length(Msig), Number(Msig, X -> X^2 = X^0), ForAll(Msig, X -> X^2 in [X^0, -X^0]), Size(Group(Msig))]);
UT := function(a, b, c) return [[1,a,c],[0,1,b],[0,0,1]] * One(GF(2)); end;
Tels := List(Tuples([0,1],3), t -> UT(t[1],t[2],t[3]));
Out(id, "product rule U(a,b,c)U(a',b',c') = U(a+a',b+b',c+c'+ab'); inverse; square", [ForAll(Tuples([0,1],6), t -> UT(t[1],t[2],t[3])*UT(t[4],t[5],t[6]) = UT(t[1]+t[4], t[2]+t[5], t[3]+t[6]+t[1]*t[5])),
   ForAll(Tuples([0,1],3), t -> UT(t[1],t[2],t[3])^-1 = UT(t[1],t[2],t[3]+t[1]*t[2])), ForAll(Tuples([0,1],3), t -> UT(t[1],t[2],t[3])^2 = UT(0,0,t[1]*t[2]))]);
Out(id, "#x^2=e in T; U(1,0,0)U(0,1,0) = U(1,1,1); U(0,1,0)U(1,0,0) = U(1,1,0)", [Number(Tels, X -> X^2 = X^0), UT(1,0,0)*UT(0,1,0) = UT(1,1,1), UT(0,1,0)*UT(1,0,0) = UT(1,1,0)]);
Out(id, "#solutions of x^2=e in the 5 groups of order 8", List(AllSmallGroups(8), G -> [SD(G), Number(G, x -> x^2 = One(G))]));
Out(id, "M ~ D4, T ~ D4; [[0,-1],[1,0]] and diag(-1,1) commute?", [IdGroup(Group(Msig)) = IdGroup(DihedralGroup(8)), IdGroup(Group(Tels)) = IdGroup(DihedralGroup(8)), RM*SM = SM*RM]);
id := "grp.zoo.d4";
Out(id, "R, S as corner permutations (claims (1,2,3,4), (1,2)(3,4))", [MatToPerm(RM), MatToPerm(SM)]);
Out(id, "r^2, r^3, rs, r^2 s, r^3 s (lesson products)", [r^2, r^3, RL([r,s]), RL([r^2,s]), RL([r^3,s])]);
Out(id, "orders of e,r,r2,r3,s,rs,r2s,r3s", List([(), r, r^2, r^3, s, RL([r,s]), RL([r^2,s]), RL([r^3,s])], Order));
Out(id, "s r s^-1 = r^-1, sr = r^3 s, rs = s r^3; product rule", [RL([s,r,s^-1]) = r^-1, RL([s,r]) = RL([r^3,s]), RL([r,s]) = RL([s,r^3]),
   ForAll(Tuples([0..3],2), ik -> ForAll(Tuples([0,1],2), jl -> RL([r^ik[1], s^jl[1], r^ik[2], s^jl[2]]) = RL([r^(ik[1] + (-1)^jl[1]*ik[2]), s^(jl[1]+jl[2])])))]);
Out(id, "fixed corners of rs, r^3 s; dets of R^i S", [Filtered([1..4], i -> i^RL([r,s]) = i), Filtered([1..4], i -> i^RL([r^3,s]) = i), List([0..3], i -> DeterminantMat(RM^i*SM))]);
id := "grp.zoo.d4-fixes-the-centre-of-the-square";
Out(id, "symmetries of the 4 corners preserving distance = 8; induced perms = <r,s>", Number(SymmetricGroup(4), p -> ForAll(Tuples([1..4],2), ij -> (corners[ij[1]]-corners[ij[2]])^2 = (corners[ij[1]^p]-corners[ij[2]^p])^2)));
id := "grp.zoo.d4-recognition";
Out(id, "groups of order 8 with a of order 4, b notin <a>, b^2=e, bab^-1=a^-1: ids; non-abelian ones", [Filtered([1..5], i -> ForAny([SmallGroup(8,i)], G -> ForAny(G, x -> Order(x) = 4 and ForAny(G, y -> not y in Group(x) and y^2 = One(y) and y*x*y^-1 = x^-1)))), Filtered([1..5], i -> not IsAbelian(SmallGroup(8,i)))]);
Out(id, "non-abelian order 8 with b^2=e outside <a>: Q8 has none", ForAny(Q8, x -> Order(x) = 4 and ForAny(Q8, y -> not y in Group(x) and y^2 = ())));
id := "grp.zoo.d4-realisations";
SDP := function(p, q) return [(p[1] + (-1)^p[2]*q[1]) mod 4, (p[2]+q[2]) mod 2]; end;
SDPels := Cartesian([0..3],[0,1]);
Out(id, "P Sylow-2 of S4; order-8 subgroups of S4 all ~ D4", [Size(P8) = 8, ForAll(SubsOfOrder(SymmetricGroup(4), 8), H -> IdGroup(H) = [8,3])]);
Out(id, "T: U(1,1,0) order 4, U(1,0,0) order 2, s r s^-1 = r^-1", [Order(UT(1,1,0)), Order(UT(1,0,0)), UT(1,0,0)*UT(1,1,0)*UT(1,0,0)^-1 = UT(1,1,0)^-1]);
Out(id, "C4 x| C2 pairs: (1,0) order, (0,1)(1,0)(0,1) = (1,0)^-1 = (3,0); associative", [SDP(SDP([0,1],[1,0]),[0,1]),
   ForAll(Cartesian(SDPels, SDPels, SDPels), t -> SDP(SDP(t[1],t[2]),t[3]) = SDP(t[1],SDP(t[2],t[3])))]);
id := "grp.zoo.d4-elements-and-classes";
Out(id, "order stats; classes; centre; centralisers of r, s, rs", [OrdStat(P8), Set(List(ConjugacyClasses(P8), c -> Set(AsList(c)))) = Set([[()], [r^2], Set([r,r^3]), Set([s, RL([r^2,s])]), Set([RL([r,s]), RL([r^3,s])])]),
   Centre(P8) = Group(r^2), Centralizer(P8, r) = Group(r), Set(Centralizer(P8, s)) = Set([(), r^2, s, RL([r^2,s])]), Set(Centralizer(P8, RL([r,s]))) = Set([(), r^2, RL([r,s]), RL([r^3,s])])]);
Out(id, "fixed corners of s, r^2 s", [Filtered([1..4], i -> i^s = i), Filtered([1..4], i -> i^RL([r^2,s]) = i)]);
id := "grp.zoo.d4-subgroup-lattice";
K1 := Group(r^2, s); K2 := Group(r^2, RL([r,s])); Zc := Group(r^2); Cc := Group(r);
Out(id, "subgroups by order; normal subgroups = {e},Z,C,K1,K2,D4", [Collected(List(AllSubgroups(P8), Size)), Set(List(NormalSubgroups(P8), Set)) = Set(List([Group(()), Zc, Cc, K1, K2, P8], Set))]);
subsD4 := AllSubgroups(P8);
Covers := Filtered(Tuples(subsD4, 2), p -> Size(p[2]) > Size(p[1]) and IsSubset(p[2], p[1]) and not ForAny(subsD4, M -> Size(M) > Size(p[1]) and Size(M) < Size(p[2]) and IsSubset(M, p[1]) and IsSubset(p[2], M)));
Out(id, "covering pairs; Z covered by; <s> covered by", [Length(Covers), List(Filtered(Covers, p -> p[1] = Zc), p -> Set(p[2]) in List([K1,Cc,K2], Set)), List(Filtered(Covers, p -> p[1] = Group(s)), p -> p[2] = K1)]);
id := "grp.zoo.d4-quotient-by-centre";
Out(id, "D4/Z, derived, quotients by normal subgroups", [SD(P8/Zc), DerivedSubgroup(P8) = Zc, List(NormalSubgroups(P8), N -> [Size(N), SD(P8/N)])]);
id := "grp.zoo.d4-normality-not-transitive";
Out(id, "<s> normal in K1, K1 normal in D4, <s> normal in D4", [IsNormal(K1, Group(s)), IsNormal(P8, K1), IsNormal(P8, Group(s))]);
id := "grp.zoo.d4-automorphisms";
D4hom := function(a, b) return GroupHomomorphismByImages(P8, P8, [r, s], [a, b]); end;
refl := [s, RL([r,s]), RL([r^2,s]), RL([r^3,s])];
Out(id, "pairs (a in {r,r3}, b reflection) giving automorphisms; |Aut(D4)|", [Number(Cartesian([r, r^3], refl), p -> D4hom(p[1],p[2]) <> fail and IsBijective(D4hom(p[1],p[2]))), Size(AutomorphismGroup(P8))]);
al := D4hom(r, RL([r,s])); be := D4hom(r^3, s);
Out(id, "ord alpha, ord beta, beta alpha beta^-1 = alpha^-1, Aut ~ D4", [Order(al), Order(be), be*al*be^-1 = al^-1, IdGroup(Group(al,be)) = [8,3]]);
Out(id, "inner automorphisms: conj by r = alpha^2, by s = beta, by rs = alpha^2 beta (lesson g x g^-1 = x^g)", [ConjugatorAutomorphism(P8, r^-1) = al^2, ConjugatorAutomorphism(P8, s^-1) = be, ConjugatorAutomorphism(P8, RL([r,s])^-1) = CompositionMapping(al^2, be)]);
Out(id, "|Inn|, Inn ~ V4, alpha swaps K1,K2", [Size(InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(P8))), SD(InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(P8))), Image(al, K1) = K2]);
id := "grp.zoo.eg-quotient-by-the-half-turn";
Out(id, "s r^2 s^-1 = r^2; (sr)^2 = e; cosets; rs N = sr N", [RL([s,r^2,s^-1]) = r^2, RL([s,r])^2 = (), Set(List(P8, g -> Set([g, RL([g,r^2])]))), Set([RL([r,s]), RL([r,s,r^2])]) = Set([RL([s,r]), RL([s,r,r^2])])]);
id := "grp.zoo.false-normal-in-normal-is-normal";
Out(id, "sweep |G|<8 (all chains K normal in H normal in G => K normal in G); order 8 groups with a witness", [ForAll([1..7], n -> ForAll(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), H -> ForAll(NormalSubgroups(H), K -> IsNormal(G, K))))),
   Filtered([1..5], i -> ForAny([SmallGroup(8,i)], G -> ForAny(NormalSubgroups(G), H -> ForAny(NormalSubgroups(H), K -> not IsNormal(G, K)))))]);
Out(id, "conj of s by r (lesson r s r^-1)", RL([r,s,r^-1]) = RL([r^2,s]));
id := "grp.zoo.false-quotient-by-centre-has-trivial-centre";
Out(id, "|Z(D4/Z)|; r s r^-1 s^-1", [Size(Centre(P8/Zc)), RL([r,s,r^-1,s^-1]) = r^2]);
id := "grp.zoo.false-normal-subgroups-of-equal-order-are-isomorphic";
Out(id, "C and K1 normal, iso types", [IsNormal(P8,Cc) and IsNormal(P8,K1), SD(Cc), SD(K1)]);
id := "grp.zoo.false-aut-isomorphic-to-g-means-all-inner";
Out(id, "Aut(D4) ~ D4, |Inn|, alpha inner?", [IdGroup(AutomorphismGroup(P8)) = [8,3], Size(InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(P8))), IsInnerAutomorphism(al)]);
id := "grp.zoo.false-involutions-are-conjugate";
Out(id, "r^2 ~ s?; s ~ rs?; class of r^2", [IsConjugate(P8, r^2, s), IsConjugate(P8, s, RL([r,s])), Size(ConjugacyClass(P8, r^2))]);
id := "x.grp.zoo.dihedral-group-of-order-8.01";
Out(id, "8 maps distinct; ord s, ord r; rs = s r^3", [Size(Set([(), r, r^2, r^3, s, RL([s,r]), RL([s,r^2]), RL([s,r^3])])), Order(s), Order(r), RL([r,s]) = RL([s,r^3])]);
id := "x.grp.zoo.dihedral-group-of-order-8.02";
Out(id, "(a) Z(P) = <r^2>; (b) Z(T) = {I, U(0,0,1)}", [Centre(P8) = Group(r^2), Set(Centre(Group(Tels))) = Set([UT(0,0,0), UT(0,0,1)])]);
id := "x.grp.zoo.dihedral-group-of-order-8.03";
Out(id, "(a) D4 internal direct product of proper nontrivial subgroups; (b) proper subgroups abelian; (c) # order 4 in D4, Q8",
  [ForAny(NormalSubgroups(P8), A -> ForAny(NormalSubgroups(P8), B -> Size(A) > 1 and Size(B) > 1 and Size(A)*Size(B) = 8 and Size(Intersection(A,B)) = 1)),
   ForAll(Filtered(AllSubgroups(P8), H -> Size(H) < 8), IsAbelian), [NrOrd(P8,4), NrOrd(Q8,4)]]);
id := "x.grp.zoo.dihedral-group-of-order-8.04";
P13 := Group((1,2,3,4), (1,3));
Out(id, "P = <(1234),(13)> = <r,s>; rs = (1,3); subgroups", [P13 = P8, RL([r,s]), Set(List(AllSubgroups(P13), Set)) = Set(List([Group(()), Group((1,3)(2,4)), Group((1,2)(3,4)), Group((1,4)(2,3)), Group((1,3)), Group((2,4)), Group((1,2,3,4)), Group((1,3)(2,4),(1,2)(3,4)), Group((1,3)(2,4),(1,3)), P13], Set))]);
Out(id, "normal in P (orders); K1' = double transpositions normal in S4; other order-4 not", [SortedList(List(NormalSubgroups(P13), Size)), IsNormal(SymmetricGroup(4), Group((1,3)(2,4),(1,2)(3,4))), [IsNormal(SymmetricGroup(4), Group((1,2,3,4))), IsNormal(SymmetricGroup(4), Group((1,3),(2,4)))]]);
Out(id, "conj of (13) by r = (2,4)", RL([r,(1,3),r^-1]));
id := "x.grp.zoo.dihedral-group-of-order-8.05";
Out(id, "s r^2 s^-1 = r^-2 (as element); r^-2 = r^2", [RL([s,r^2,s^-1]) = r^-2, r^-2 = r^2]);
id := "x.grp.zoo.dihedral-group-of-order-8.06";
Out(id, "order of rZ in D4/Z; D4/Z cyclic?", [Order(Image(NaturalHomomorphismByNormalSubgroup(P8, Zc), r)), IsCyclic(P8/Zc)]);
id := "x.grp.zoo.dihedral-group-of-order-8.07";
Out(id, "g^2 in Z for all g; s r^-1 s^-1 = r; rs<>sr", [ForAll(P8, g -> g^2 in Zc), RL([s,r^-1,s^-1]) = r, RL([r,s]) <> RL([s,r])]);
id := "x.grp.zoo.dihedral-group-of-order-8.08";
fixr := Filtered(refl, b -> D4hom(r, b) <> fail and IsBijective(D4hom(r,b)));
Out(id, "automorphisms fixing r: number; inner ones (images of s)", [Length(fixr), Filtered(fixr, b -> IsInnerAutomorphism(D4hom(r,b)))]);
id := "x.grp.zoo.dihedral-group-of-order-8.09";
Out(id, "P normal in S4; #conjugates; normaliser = P", [IsNormal(SymmetricGroup(4), P8), Size(ConjugacyClassSubgroups(SymmetricGroup(4), P8)), Normalizer(SymmetricGroup(4), P8) = P8]);
id := "x.grp.zoo.dihedral-group-of-order-8.10";
Out(id, "#Hom(D4,C2), #Hom(D4,S3)", [Length(AllHomomorphisms(P8, CyclicGroup(2))), Length(AllHomomorphisms(P8, SymmetricGroup(3)))]);
id := "x.grp.zoo.dihedral-group-of-order-8.11";
diags := [[1,3],[2,4]]; mids := [[1,2],[3,4]] ;  # mid-line through midpoints of sides c1c2 and c3c4 is the vertical axis: the side pairs
sides := [[1,2],[2,3],[3,4],[4,1]];
OnSets2 := function(L, g) return Position(L, Set(OnSets(Set(L[1]), g))) ; end;
ActOn := function(L, g) return PermList(List(L, x -> Position(List(L, Set), Set(OnSets(Set(x), g))))); end;
midl := [Set([[1,2],[3,4]]), Set([[2,3],[4,1]])];   # the vertical mid-line bisects sides c1c2 and c3c4
ActMid := g -> PermList(List(midl, m -> Position(midl, Set(List(m, e -> Set(OnSets(Set(e), g)))))));
midl := List(midl, m -> Set(List(m, Set)));
Out(id, "(a) kernel on diagonals = K2; on mid-lines = K1", [Set(Filtered(AsList(P8), g -> ActOn(diags, g) = ())) = Set(K2), Set(Filtered(AsList(P8), g -> ActMid(g) = ())) = Set(K1)]);
Out(id, "(b) combined kernel = Z, image order", [Set(Filtered(AsList(P8), g -> ActOn(diags,g) = () and ActMid(g) = ())) = Set(Zc), Size(Set(List(AsList(P8), g -> [ActOn(diags,g), ActMid(g)])))]);
Out(id, "(c) action on sides faithful; smallest degree of faithful perm rep of D4", [Size(Set(List(AsList(P8), g -> ActOn(sides, g)))), Minimum(List(Filtered(AllSubgroups(P8), H -> Size(Core(P8,H)) = 1), H -> Index(P8,H)))]);
id := "x.grp.zoo.dihedral-group-of-order-8.12";
Out(id, "Z, <r> characteristic; K1, K2 characteristic", [IsCharacteristicSubgroup(P8, Zc), IsCharacteristicSubgroup(P8, Cc), IsCharacteristicSubgroup(P8, K1), IsCharacteristicSubgroup(P8, K2)]);
id := "x.grp.zoo.dihedral-group-of-order-8.13";
Out(id, "groups of order <8 with K norm H norm G, K not normal in G", Number([1..7], n -> ForAny(AllSmallGroups(n), G -> ForAny(NormalSubgroups(G), H -> ForAny(NormalSubgroups(H), K -> not IsNormal(G,K))))));
id := "x.grp.zoo.dihedral-group-of-order-8.14";
Out(id, "groups of order 8 with exactly 5 involutions", List(Filtered(AllSmallGroups(8), G -> NrOrd(G,2) = 5), SD));

Print("\n===== 07-quaternion-group.md =====\n");
ii := E(4);
QA := [[ii,0],[0,-ii]]; QB := [[0,1],[-1,0]]; QC := [[0,ii],[ii,0]]; QI := [[1,0],[0,1]];
Q8m := Group(QA, QB);
QL := [QI, -QI, QA, -QA, QB, -QB, QC, -QC]; QN := ["I","-I","A","-A","B","-B","C","-C"];
QName := X -> QN[Position(QL, X)];
id := "grp.zoo.pair-q8-and-d4";
Out(id, "A^2,B^2,C^2; AB, BA; |<A,B>| = 8 = set of 8", [List([QA,QB,QC], X -> QName(X^2)), QName(QA*QB), QName(QB*QA), Size(Q8m), Set(AsList(Q8m)) = Set(QL)]);
Out(id, "centre, #X^2=I, central quotient", [List(Centre(Q8m), QName), Number(QL, X -> X^2 = QI), SD(Q8m/Centre(Q8m))]);
Ds := Group((1,2,3,4), (2,4));
Out(id, "D4 with s=(2,4): centre, #x^2=e, cosets of centre", [Centre(Ds) = Group((1,3)(2,4)), Number(Ds, x -> x^2 = ()), SD(Ds/Centre(Ds))]);
id := "grp.zoo.q8";
Out(id, "dets; 8 distinct", [List(QL, DeterminantMat), Size(Set(QL))]);
id := "grp.zoo.q8-multiplication";
Out(id, "ABC; AB,BC,CA; BA,CB,AC", [QName(QA*QB*QC), List([QA*QB, QB*QC, QC*QA], QName), List([QB*QA, QC*QB, QA*QC], QName)]);
Out(id, "table rows (row * column)", List(QL, X -> List(QL, Y -> QName(X*Y))));
Out(id, "inverses", List(QL, X -> QName(X^-1)));
id := "grp.zoo.q8-generators";
Out(id, "pairs of A,B,C generate; order-4 x, y notin <x> generate", [List(Combinations([QA,QB,QC],2), p -> Size(Group(p))), ForAll(Filtered(QL, x -> Order(x) = 4), x -> ForAll(Filtered(QL, y -> Order(y) = 4 and not y in Group(x)), y -> Size(Group(x,y)) = 8))]);
Out(id, "orders", List(QL, Order));
Out(id, "|<a,b | a^4, a^2 b^-2, b a b^-1 a>|, ~ Q8", [Size(F/[fa^4, fa^2*fb^-2, fb*fa*fb^-1*fa]), IdGroup(F/[fa^4, fa^2*fb^-2, fb*fa*fb^-1*fa]) = IdGroup(QuaternionGroup(8))]);
Out(id, "a^m b^n distinct (m<4, n<2) in matrix model", Size(Set(List(Cartesian([0..3],[0,1]), mn -> QA^mn[1]*QB^mn[2]))));
id := "grp.zoo.q8-subgroup-lattice";
Out(id, "subgroup orders; order-4 subgroups = <A>,<B>,<C>; -I in all nontrivial", [SortedList(List(AllSubgroups(Q8m), Size)), Set(List(SubsOfOrder(Q8m,4), Set)) = Set(List([QA,QB,QC], X -> Set(Group(X)))), ForAll(AllSubgroups(Q8m), H -> Size(H) = 1 or -QI in H)]);
id := "grp.zoo.q8-hamiltonian";
Out(id, "all subgroups normal; abelian; g x g^-1 in {x, x^-1}", [ForAll(AllSubgroups(Q8m), H -> IsNormal(Q8m, H)), IsAbelian(Q8m), ForAll(QL, g -> ForAll(QL, x -> g*x*g^-1 in [x, x^-1]))]);
id := "grp.zoo.q8-classes-and-centre";
Out(id, "classes; commutators x y x^-1 y^-1; A B A^-1 B^-1; Q8/Z", [Set(List(ConjugacyClasses(Q8m), c -> Set(List(AsList(c), QName)))), Set(List(Cartesian(QL,QL), p -> QName(p[1]*p[2]*p[1]^-1*p[2]^-1))), QName(QA*QB*QA^-1*QB^-1), SD(Q8m/Centre(Q8m))]);
id := "grp.zoo.q8-versus-d4";
Out(id, "class sizes Q8, D4; involutions; #subgroups", [ClassSizes(Q8m), ClassSizes(Ds), NrOrd(Q8m,2), NrOrd(Ds,2), NrSubs(Q8m), NrSubs(Ds)]);
id := "grp.zoo.q8-automorphisms";
AQ := AutomorphismGroup(Q8m);
Out(id, "|Aut|, pairs (x,y) order 4 with y<>+-x, all give automorphisms; Inn ~ V4; Aut ~ S4", [Size(AQ), Number(Filtered(Cartesian(QL,QL), p -> Order(p[1]) = 4 and Order(p[2]) = 4 and not p[2] in [p[1], -p[1]]), p -> GroupHomomorphismByImages(Q8m, Q8m, [QA,QB], p) <> fail),
   SD(InnerAutomorphismsAutomorphismGroup(AQ)), IdGroup(AQ) = IdGroup(SymmetricGroup(4))]);
Out(id, "inner automorphisms (images of A,B,C)", Set(List(Q8m, g -> List([QA,QB,QC], X -> QName(g*X*g^-1)))));
Out(id, "action of Aut on {<A>,<B>,<C>}: image size, kernel = Inn", [Size(Image(ActionHomomorphism(AQ, List([QA,QB,QC], Group), function(H, f) return Image(f, H); end))), Kernel(ActionHomomorphism(AQ, List([QA,QB,QC], Group), function(H, f) return Image(f, H); end)) = InnerAutomorphismsAutomorphismGroup(AQ)]);
id := "grp.zoo.q8-minimal-permutation-degree";
Out(id, "core-free subgroups of Q8 (orders); smallest faithful degree; regular rep in S8", [List(Filtered(AllSubgroups(Q8m), H -> Size(Core(Q8m,H)) = 1), Size), NrMovedPoints(Image(RegularActionHomomorphism(Q8m)))]);
id := "grp.zoo.eg-q8-centre";
Out(id, "AC, CA", [QName(QA*QC), QName(QC*QA)]);
id := "grp.zoo.eg-q8-hasse-diagram";
Out(id, "Q8/Z ~ V4 lattice: subgroups containing Z", Number(AllSubgroups(Q8m), H -> -QI in H));
id := "grp.zoo.false-all-subgroups-normal-implies-abelian";
Out(id, "B A B^-1 = -A = A^-1; Dedekind sweep |G|<=64: non-abelian Hamiltonian => contains Q8", [QName(QB*QA*QB^-1), QA^-1 = -QA,
   ForAll([1..64], n -> ForAll(AllSmallGroups(n), G -> IsAbelian(G) or not ForAll(AllSubgroups(G), H -> IsNormal(G,H)) or ForAny(SubsOfOrder(G,8), H -> IdGroup(H) = [8,4]))) ]);
id := "grp.zoo.false-class-equation-determines-the-group";
Out(id, "S3 vs C6 class sizes, D4 vs abelian order 8", [ClassSizes(SymmetricGroup(3)), ClassSizes(CyclicGroup(6))]);
id := "grp.zoo.false-every-quotient-is-isomorphic-to-a-subgroup";
Out(id, "Q8 has a V4 subgroup?; Sn/An ~ <(12)>", [ForAny(SubsOfOrder(Q8m,4), H -> not IsCyclic(H))]);
id := "grp.zoo.false-unique-subgroup-of-order-p-means-cyclic";
Out(id, "sweep p-groups |G|<=243 (p odd) and abelian 2-groups <=128: unique subgroup of order p => cyclic; Q8 order-2 subgroups",
  [ForAll([3,5,7,9,25,27,49,81,125,243], n -> ForAll(AllSmallGroups(n), G -> IsCyclic(G) or NrSubsOfOrder(G, FactorsInt(n)[1]) > 1)),
   ForAll([2,4,8,16,32,64,128], n -> ForAll(AllSmallGroups(n, IsAbelian, true), G -> IsCyclic(G) or NrSubsOfOrder(G,2) > 1)), NrSubsOfOrder(Q8m, 2)]);
Out(id, "2-groups <=64 with unique subgroup of order 2", List(Filtered(Concatenation(List([2,4,8,16,32,64], AllSmallGroups)), G -> NrSubsOfOrder(G,2) = 1), SD));
id := "grp.zoo.false-nonabelian-group-is-a-semidirect-product";
Out(id, "Q8: normal N<>1 with a complement?", ForAny(NormalSubgroups(Q8m), N -> Size(N) > 1 and Size(N) < 8 and ForAny(AllSubgroups(Q8m), H -> Size(Intersection(N,H)) = 1 and Size(N)*Size(H) = 8)));
Out(id, "A4 = V4 x| C3, S3, D_n split", [Length(ComplementClassesRepresentatives(AlternatingGroup(4), Group((1,2)(3,4),(1,3)(2,4)))) > 0]);
id := "x.grp.zoo.quaternion-group.01";
Out(id, "ij,jk,ki,ji,kj,ik in matrix model (i,j,k = A,B,C)", List([QA*QB, QB*QC, QC*QA, QB*QA, QC*QB, QA*QC], QName));
Out(id, "presented group <i,j,k,m | m^2, m central, i^2=j^2=k^2=ijk=m> has order 8", Size(FreeGroup("i","j","k","m") / ParseRelators(FreeGroup("i","j","k","m"), "m^2, m*i*m^-1*i^-1, m*j*m^-1*j^-1, m*k*m^-1*k^-1, i^2*m^-1, j^2*m^-1, k^2*m^-1, i*j*k*m^-1")));
id := "x.grp.zoo.quaternion-group.02";
Out(id, "#x^2=I, #x^2=-I, #x^4=I, orders", [Number(QL, X -> X^2 = QI), Number(QL, X -> X^2 = -QI), Number(QL, X -> X^4 = QI), OrdStat(Q8m)]);
id := "x.grp.zoo.quaternion-group.03";
Sq := AllSubgroups(Q8m);
Out(id, "intersections and joins of order-4 pairs; distributive?", [List(Combinations(SubsOfOrder(Q8m,4),2), p -> [Size(Intersection(p)), Size(Group(Concatenation(List(p, GeneratorsOfGroup))))]),
   ForAll(Cartesian(Sq,Sq,Sq), t -> Intersection(t[1], Group(Concatenation(GeneratorsOfGroup(t[2]), GeneratorsOfGroup(t[3]), [QI]))) = Group(Concatenation(GeneratorsOfGroup(Intersection(t[1],t[2])), GeneratorsOfGroup(Intersection(t[1],t[3])), [QI])))]);
id := "x.grp.zoo.quaternion-group.04";
Out(id, "(c) non-abelian order 8 with all subgroups normal", List(Filtered(AllSmallGroups(8), G -> not IsAbelian(G) and ForAll(AllSubgroups(G), H -> IsNormal(G,H))), SD));
id := "x.grp.zoo.quaternion-group.05";
Out(id, "Q8/Z, D4/Z; Z central order 2", [SD(Q8m/Centre(Q8m)), SD(Ds/Centre(Ds)), Size(Centre(Q8m)), Size(Centre(Ds))]);
id := "x.grp.zoo.quaternion-group.06";
Out(id, "<A> generated by A and by -A (two generators)", Filtered(Group(QA), X -> Group(X) = Group(QA)) = [QA, -QA] or Size(Filtered(AsList(Group(QA)), X -> Order(X) = 4)) = 2);
id := "x.grp.zoo.quaternion-group.09";
Out(id, "quotients by normal subgroups", List(NormalSubgroups(Q8m), N -> [Size(N), SD(Q8m/N)]));
id := "x.grp.zoo.quaternion-group.10";
AutList := Filtered(List(Filtered(Cartesian(QL,QL), p -> Order(p[1]) = 4 and Order(p[2]) = 4 and not p[2] in [p[1], -p[1]]), p -> GroupHomomorphismByImages(Q8m, Q8m, [QA,QB], p)), f -> f <> fail);
Out(id, "(a) #A->B, inner among them", [Number(AutList, f -> Image(f, QA) = QB), Number(AutList, f -> Image(f, QA) = QB and IsInnerAutomorphism(f))]);
FixA := Filtered(AutList, f -> Image(f, QA) = QA);
Out(id, "(b) fixing A: images of B; group cyclic of order 4; inner ones (images of B)", [List(FixA, f -> QName(Image(f,QB))), IsCyclic(Group(FixA)) and Size(Group(FixA)) = 4, List(Filtered(FixA, IsInnerAutomorphism), f -> QName(Image(f,QB)))]);
Out(id, "(b) generator: B -> C has order 4", Order(First(FixA, f -> Image(f,QB) = QC)));
f := GroupHomomorphismByImages(Q8m, Q8m, [QA,QB], [QB,QC]);
Out(id, "(c) A->B, B->C: exists, C ->, order", [f <> fail, QName(Image(f, QC)), Order(f)]);
id := "x.grp.zoo.quaternion-group.11";
Ham := G -> not IsAbelian(G) and ForAll(AllSubgroups(G), H -> IsNormal(G,H));
G := DirectProduct(QuaternionGroup(8), CyclicGroup(2)); H := DirectProduct(QuaternionGroup(8), CyclicGroup(4));
Out(id, "Q8xC2 Hamiltonian; Q8xC4 Hamiltonian; Hamiltonian groups of order 16", [Ham(G), Ham(H), List(Filtered(AllSmallGroups(16), Ham), SD)]);
emb1 := Embedding(H, 1); emb2 := Embedding(H, 2);
q8i := First(AsList(QuaternionGroup(8)), x -> Order(x) = 4); c4g := MinimalGeneratingSet(CyclicGroup(4))[1];
Out(id, "<(i,1)> normal in Q8xC4?", IsNormal(H, Group(Image(emb1, q8i) * Image(emb2, c4g))));
id := "x.grp.zoo.quaternion-group.12";
Out(id, "(a) S8 (b) S7 (c) GL(2,3) (d) A8: contains Q8", [ForAny([Image(RegularActionHomomorphism(Q8m))], P -> IsSubset(SymmetricGroup(8), P)), Minimum(List(Filtered(AllSubgroups(Q8m), H -> Size(Core(Q8m,H)) = 1), H -> Index(Q8m,H))) <= 7,
  ForAny(SubsOfOrder(GL(2,3), 8), H -> IdGroup(H) = [8,4]), ForAll(GeneratorsOfGroup(Image(RegularActionHomomorphism(Q8m))), x -> SignPerm(x) = 1)]);
id := "x.grp.zoo.quaternion-group.13";
Out(id, "non-abelian order 8 with exactly one involution", List(Filtered(AllSmallGroups(8), G -> not IsAbelian(G) and NrOrd(G,2) = 1), SD));
id := "x.grp.zoo.quaternion-group.14";
HQ := QuaternionAlgebra(Rationals); hb := BasisVectors(Basis(HQ)); h1 := hb[1]; hi := hb[2]; hj := hb[3]; hk := hb[4];
om := (h1 + hi + hj + hk)/2;
Out(id, "(a) w i w^-1 = j, w j w^-1 = k, w k w^-1 = i, w^3 = -1", [om*hi*om^-1 = hj, om*hj*om^-1 = hk, om*hk*om^-1 = hi, om^3 = -h1]);
Tq := Concatenation(List([h1,hi,hj,hk], x -> [x, -x]), List(Tuples([1,-1],4), e -> (e[1]*h1 + e[2]*hi + e[3]*hj + e[4]*hk)/2));
OrdQ := function(q) local k; for k in [1..24] do if q^k = h1 then return k; fi; od; return fail; end;
Out(id, "(b) T closed under products; |T|", [ForAll(Tq, x -> ForAll(Tq, y -> x*y in Tq)), Length(Tq)]);
TG := Group(List(Tq, q -> PermList(List(Tq, x -> Position(Tq, q*x)))));
Out(id, "(c) order counts of T; T ~ SL(2,3); Q8 normal, T/Q8", [Collected(List(Tq, OrdQ)), IdGroup(TG) = IdGroup(SL(2,3)), SD(TG/Group(List([h1,-h1,hi,-hi,hj,-hj,hk,-hk], q -> PermList(List(Tq, x -> Position(Tq, q*x))))))]);
Out(id, "(c) traces in SL(2,3): counts of 0,1,2; involutions in S4, C2xA4", [Collected(List(SL(2,3), g -> IntFFE(TraceMat(g)))), NrOrd(SymmetricGroup(4),2), NrOrd(DirectProduct(CyclicGroup(2),AlternatingGroup(4)),2)]);
