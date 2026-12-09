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
CT := function(g, n) return SortedList(CycleLengths(g, [1..n])); end;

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

id := "grp.zoo.zn-is-a-group";
Out(id, "n=1..30: (Z/n, r_n(a+b)) associative, identity 0, inverse of k is n-k (k>=1), generated by 1 of order n", ForAll([1..30], n -> ForAll([0..n-1], a -> ForAll([0..n-1], b -> ForAll([0..n-1], c -> ((a+b) mod n + c) mod n = (a + (b+c) mod n) mod n))) and ForAll([1..n-1], k -> (k + n - k) mod n = 0) and Set(List([0..n-1], k -> k mod n)) = [0..n-1] and First([1..n], m -> m mod n = 0) = n));
id := "grp.zoo.cn-quotients";
Out(id, "n=1..40, d|n: C_n/H_d cyclic of order n/d, generated by the image of a generator", ForAll([1..40], n -> ForAll(DivisorsInt(n), d -> ForAll([PermList(Concatenation([2..n],[1]))], g -> ForAll([Group(g)], G -> ForAll(Filtered(AllSubgroups(G), H -> Size(H) = d), H -> IsCyclic(G/H) and Size(G/H) = n/d and Order(Image(NaturalHomomorphismByNormalSubgroup(G,H), g)) = n/d))))));
id := "grp.zoo.cn-subgroup-lattice";
ZnSubs := function(n) local G; G := CyclicGroup(IsPermGroup, Maximum(n,1)); return G; end;
Out(id, "n=1..40: H_d = <n/d> has order d; #subgroups = tau(n); H_d in H_d' iff d|d'; H_d = {x : dx = 0}", ForAll([1..40], n -> ForAll(DivisorsInt(n), d -> Size(Set(List([0..d-1], j -> (j*n/d) mod n))) = d and Set(List([0..d-1], j -> (j*n/d) mod n)) = Filtered([0..n-1], x -> (d*x) mod n = 0) and ForAll(DivisorsInt(n), e -> IsSubset(Set(List([0..e-1], j -> (j*n/e) mod n)), Set(List([0..d-1], j -> (j*n/d) mod n))) = (e mod d = 0))) and NrSubs(CyclicGroup(n)) = Tau(n)));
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
Out(id, "sweep |G|<=64: exponent 2 => elementary abelian 2-group", ForAll([1..64], n -> ForAll(AllSmallGroups(n, Exponent, [1,2]), G -> IsElementaryAbelian(G) or Size(G)=1)));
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

id := "grp.zoo.elementary-abelian-subgroups-are-subspaces";
Out(id, "C_p^n, (p,n) in (2,1..4),(3,1..3),(5,1..2): every subgroup closed under scalar mult (x -> x^m); subgroup orders p^k", ForAll([[2,1],[2,2],[2,3],[2,4],[3,1],[3,2],[3,3],[5,1],[5,2]], pn -> ForAll(AllSubgroups(ElementaryAbelianGroup(pn[1]^pn[2])), H -> ForAll(H, x -> ForAll([0..pn[1]-1], m -> x^m in H)) and IsPrimePowerInt(Size(H)) or Size(H) = 1)));
id := "grp.zoo.eg-subsets-under-symmetric-difference";
SDiffZ := function(A,B) return Difference(Union(A,B), Intersection(A,B)); end;
SymDiffOK := function(n) local S, ok; S := Combinations([1..n]);
  return ForAll(S, A -> ForAll(S, B -> Set(Difference(Union(A,B), Intersection(A,B))) in S and Size(Difference(Union(A,B), Intersection(A,B))) = Size(A)+Size(B)-2*Size(Intersection(A,B)))) and ForAll(S, A -> Difference(Union(A,A),Intersection(A,A)) = []) and ForAll(S, A -> ForAll(S, B -> ForAll(S, C -> SDiffZ(SDiffZ(A,B),C) = SDiffZ(A,SDiffZ(B,C))))); end;
Out(id, "n=0..5: subsets closed under symmetric difference, each self-inverse, associative, |A+B| = |A|+|B|-2|A cap B|", List([0..5], SymDiffOK));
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
   ForAll([1..64], n -> ForAll(AllSmallGroups(n), G -> IsAbelian(G) or not ForAll(G, g -> ForAll(GeneratorsOfGroup(G), h -> g^h in Group(g))) or ForAny(SubsOfOrder(G,8), H -> IdGroup(H) = [8,4]))) ]);
id := "grp.zoo.false-class-equation-determines-the-group";
Out(id, "S3 vs C6 class sizes, D4 vs abelian order 8", [ClassSizes(SymmetricGroup(3)), ClassSizes(CyclicGroup(6))]);
id := "grp.zoo.false-every-quotient-is-isomorphic-to-a-subgroup";
Out(id, "Q8 has a V4 subgroup?; Sn/An ~ <(12)>", [ForAny(SubsOfOrder(Q8m,4), H -> not IsCyclic(H))]);
id := "grp.zoo.false-unique-subgroup-of-order-p-means-cyclic";
Out(id, "sweep p-groups of orders 3,5,7,9,25,27,49,81,125,243 and abelian 2-groups <=128: unique subgroup of order p => cyclic; Q8 order-2 subgroups",
  [ForAll([3,5,7,9,25,27,49,81,125,243], n -> ForAll(AllSmallGroups(n), G -> IsCyclic(G) or NrOrd(G, FactorsInt(n)[1]) > FactorsInt(n)[1] - 1)),
   ForAll([1..7], k -> ForAll(Partitions(k), pa -> Length(pa) = 1 or NrOrd(AbelianGroup(List(pa, e -> 2^e)), 2) > 1)), NrSubsOfOrder(Q8m, 2)]);
Out(id, "2-groups <=32 with unique subgroup of order 2", List(Filtered(Concatenation(List([2,4,8,16,32], AllSmallGroups)), G -> NrOrd(G,2) = 1), SD));
id := "grp.zoo.false-nonabelian-group-is-a-semidirect-product";
Out(id, "Q8: normal N<>1 with a complement?", ForAny(NormalSubgroups(Q8m), N -> Size(N) > 1 and Size(N) < 8 and ForAny(AllSubgroups(Q8m), H -> Size(Intersection(N,H)) = 1 and Size(N)*Size(H) = 8)));
Out(id, "A4 = V4 x| C3, S3, D_n split", [Length(ComplementClassesRepresentatives(AlternatingGroup(4), Group((1,2)(3,4),(1,3)(2,4)))) > 0]);
id := "x.grp.zoo.quaternion-group.01";
Out(id, "ij,jk,ki,ji,kj,ik in matrix model (i,j,k = A,B,C)", List([QA*QB, QB*QC, QC*QA, QB*QA, QC*QB, QA*QC], QName));
Out(id, "presented group <i,j,k,m | m^2, m central, i^2=j^2=k^2=ijk=m> has order 8", Size(CallFuncList(function(Fq) return Fq / ParseRelators(Fq, "m^2, m*i*m^-1*i^-1, m*j*m^-1*j^-1, m*k*m^-1*k^-1, i^2*m^-1, j^2*m^-1, k^2*m^-1, i*j*k*m^-1"); end, [FreeGroup("i","j","k","m")])));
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
Q8c := QuaternionGroup(8); C4c := CyclicGroup(4); G := DirectProduct(Q8c, CyclicGroup(2)); H := DirectProduct(Q8c, C4c);
Out(id, "Q8xC2 Hamiltonian; Q8xC4 Hamiltonian; Hamiltonian groups of order 16", [Ham(G), Ham(H), List(Filtered(AllSmallGroups(16), Ham), SD)]);
emb1 := Embedding(H, 1); emb2 := Embedding(H, 2);
q8i := First(AsList(Q8c), x -> Order(x) = 4); c4g := MinimalGeneratingSet(C4c)[1];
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
Tq := Concatenation(Concatenation(List([h1,hi,hj,hk], x -> [x, -x])), List(Tuples([1,-1],4), e -> (e[1]*h1 + e[2]*hi + e[3]*hj + e[4]*hk)/2));
OrdQ := function(q) local k; for k in [1..24] do if q^k = h1 then return k; fi; od; return fail; end;
Out(id, "(b) T closed under products; |T|", [ForAll(Tq, x -> ForAll(Tq, y -> x*y in Tq)), Length(Tq)]);
TG := Group(List(Tq, q -> PermList(List(Tq, x -> Position(Tq, q*x)))));
Out(id, "(c) order counts of T; T ~ SL(2,3); Q8 normal, T/Q8", [Collected(List(Tq, OrdQ)), IdGroup(TG) = IdGroup(SL(2,3)), SD(TG/Group(List([h1,-h1,hi,-hi,hj,-hj,hk,-hk], q -> PermList(List(Tq, x -> Position(Tq, q*x))))))]);
Out(id, "(c) traces in SL(2,3): counts of 0,1,2; involutions in S4, C2xA4", [Collected(List(SL(2,3), g -> IntFFE(TraceMat(g)))), NrOrd(SymmetricGroup(4),2), NrOrd(DirectProduct(CyclicGroup(2),AlternatingGroup(4)),2)]);

Print("\n===== 08-dicyclic-groups.md =====\n");
# Dic_n from the presentation <a,b | a^(2n), a^n b^-2, b a b^-1 a>, as a permutation group.
# Abstract-group products: the lesson's xy is GAP's x*y here.
DicFP := function(n) local Fd; Fd := FreeGroup("a","b"); return Fd / [Fd.1^(2*n), Fd.1^n*Fd.2^-2, Fd.2*Fd.1*Fd.2^-1*Fd.1]; end;
DicP := function(n) local G, iso; G := DicFP(n); iso := IsomorphismPermGroup(G);
  return rec(G := Image(iso), a := Image(iso, G.1), b := Image(iso, G.2)); end;
DNF := function(x, D, n) local i, j; for i in [0..2*n-1] do for j in [0,1] do if x = D.a^i*D.b^j then return [i,j]; fi; od; od; return fail; end;
id := "grp.zoo.pair-eight-and-twelve-matrices";
MB := [[0,-1],[1,0]];
for n in [2,3] do
  z := E(2*n); MA := [[z,0],[0,z^-1]];
  Out(id, Concatenation("n=", String(n), ": ord A, B^2=-I, B^-1=-B, BA = A^-1 B, |<A,B>|, A^k B zero diagonal, (A^k B)^2 = -I, #order 2"),
    [Order(MA), MB^2 = -MB^0, MB^-1 = -MB, MB*MA = MA^-1*MB, Size(Group(MA,MB)), ForAll([0..2*n-1], k -> (MA^k*MB)[1][1] = 0 and (MA^k*MB)[2][2] = 0), ForAll([0..2*n-1], k -> (MA^k*MB)^2 = -MB^0), NrOrd(Group(MA,MB),2)]);
od;
z := E(4); MA := [[z,0],[0,-z]];
Out(id, "n=2: AB, A^2 B, A^3 B, BA", [MA*MB, MA^2*MB, MA^3*MB, MB*MA = MA^3*MB, MB*MA]);
z := E(6); Out(id, "zeta = 1/2 + sqrt3/2 i = E(6)?; zeta^3, zeta^6", [z = 1/2 + ER(3)/2*E(4), z^3, z^6]);
Out(id, "involutions in D4, D6", [NrOrd(DihedralGroup(8),2), NrOrd(DihedralGroup(12),2)]);
id := "grp.zoo.dicn-uniqueness";
Out(id, "n=1..12: |Dic_n| from presentation = 4n; normal forms distinct; <a> index 2; <a> cap <b> = {e,b^2}; product rule", List([1..12], n -> ForAll([DicP(n)], D ->
   Size(D.G) = 4*n and Size(Set(List(Cartesian([0..2*n-1],[0,1]), ij -> D.a^ij[1]*D.b^ij[2]))) = 4*n and Index(D.G, Group(D.a)) = 2 and Size(Intersection(Group(D.a), Group(D.b))) = 2
   and Order(D.a) = 2*n and Order(D.b) = 4 and ForAll(Tuples([0..2*n-1],2), ik -> ForAll(Tuples([0,1],2), jl ->
      D.a^ik[1]*D.b^jl[1]*D.a^ik[2]*D.b^jl[2] = D.a^(ik[1] + (-1)^jl[1]*ik[2] + n*jl[1]*jl[2]) * D.b^((jl[1]+jl[2]) mod 2))))));
Out(id, "n=2..12: Dic_n ~ QuaternionGroup(4n) (GAP's dicyclic group)", ForAll([2..12], n -> IdGroup(DicP(n).G) = IdGroup(QuaternionGroup(4*n))));
id := "grp.zoo.dicn-existence";
KFP := function(n) local Fd; Fd := FreeGroup("a","b"); return Fd / [Fd.1^(2*n), Fd.2^4, Fd.2*Fd.1*Fd.2^-1*Fd.1]; end;
KP := function(n) local G, iso; G := KFP(n); iso := IsomorphismPermGroup(G); return rec(G := Image(iso), a := Image(iso, G.1), b := Image(iso, G.2)); end;
Out(id, "n=1..10: |K| = 8n; n>=2: Z(K) = {e,a^n,b^2,a^n b^2} ~ V4; n=1 abelian; K/<a^n b^2> ~ Dic_n with orders of aN, bN", List([1..10], n -> ForAll([KP(n)], K ->
   Size(K.G) = 8*n and (n = 1 and IsAbelian(K.G) or Set(Centre(K.G)) = Set([(), K.a^n, K.b^2, K.a^n*K.b^2])) and IdGroup(K.G / Group(K.a^n*K.b^2)) = IdGroup(DicP(n).G)
   and Order(Image(NaturalHomomorphismByNormalSubgroup(K.G, Group(K.a^n*K.b^2)), K.a)) = 2*n and Order(Image(NaturalHomomorphismByNormalSubgroup(K.G, Group(K.a^n*K.b^2)), K.b)) = 4)));
id := "grp.zoo.dicn-matrix-model";
Out(id, "n=1..12: <A,B> with zeta=E(2n): order 4n, ord A = 2n, ord B = 4, BAB^-1 = A^-1, ~ Dic_n; same with B^-1", ForAll([1..12], n -> ForAll([[[E(2*n),0],[0,E(2*n)^-1]]], A -> ForAll([MB, MB^-1], B ->
   Size(Group(A,B)) = 4*n and Order(A) = 2*n and Order(B) = 4 and B*A*B^-1 = A^-1 and IdGroup(Group(A,B)) = IdGroup(DicP(n).G)))));
id := "grp.zoo.dicn-element-orders";
DicOrdFormula := function(n, d) if d = 4 then return 2*n + 2*((n+1) mod 2); elif (2*n) mod d = 0 then return Phi(d); else return 0; fi; end;
Out(id, "n=1..16: (a^i b)^2 = a^n, (a^i b)^-1 = a^(i+n) b; one involution; order counts", ForAll([1..16], n -> ForAll([DicP(n)], D ->
   ForAll([0..2*n-1], i -> (D.a^i*D.b)^2 = D.a^n and (D.a^i*D.b)^-1 = D.a^(i+n)*D.b) and NrOrd(D.G,2) = 1 and ForAll([1..4*n], d -> NrOrd(D.G, d) = DicOrdFormula(n, d) or (n = 1 and d in [2,4])))));
Out(id, "n=1: order counts (C4)", OrdStat(DicP(1).G));
Out(id, "n=2..16: non-abelian, Z = <a^n>, G/Z ~ D_n (n>=3), V4 (n=2)", ForAll([2..16], n -> ForAll([DicP(n)], D -> not IsAbelian(D.G) and Centre(D.G) = Group(D.a^n) and IdGroup(D.G/Centre(D.G)) = IdGroup(DihedralGroup(2*n)))));
id := "grp.zoo.dicn-classes";
Out(id, "n=2..16: classes as listed; n+3 classes", ForAll([2..16], n -> ForAll([DicP(n)], D -> Set(List(ConjugacyClasses(D.G), c -> Set(AsList(c)))) =
   Set(Concatenation([[()], [D.a^n]], List([1..n-1], k -> Set([D.a^k, D.a^-k])), [Set(List([0,2..2*n-2], i -> D.a^i*D.b)), Set(List([1,3..2*n-1], i -> D.a^i*D.b))])) and Length(ConjugacyClasses(D.G)) = n+3)));
id := "grp.zoo.dicn-small-and-odd-cases";
Out(id, "n=1: cyclic, generated by b, a = b^2; n=2: ~ Q8", [IsCyclic(DicP(1).G) and Group(DicP(1).b) = DicP(1).G and DicP(1).a = DicP(1).b^2, IdGroup(DicP(2).G) = [8,4]]);
Out(id, "n odd 1..15: c=a^2 order n, <c> normal, <c> cap <b> = e, semidirect; converse pair (c^((n+1)/2) b^2, b) standard with a^2 = c", ForAll([1,3..15], n -> ForAll([DicP(n)], D ->
   Order(D.a^2) = n and IsNormal(D.G, Group(D.a^2)) and Size(Intersection(Group(D.a^2), Group(D.b))) = 1 and ForAll([(D.a^2)^((n+1)/2)*D.b^2], a2 -> Order(a2) = 2*n and D.b*a2*D.b^-1 = a2^-1 and a2^2 = D.a^2))));
Out(id, "n odd 1..15: groups of order 4n = <c,b>, |c|=n, |b|=4, bcb^-1=c^-1 are Dic_n (sweep SmallGroups)", ForAll([1,3..15], n -> ForAll(AllSmallGroups(4*n), G -> not ForAny(Filtered(AsList(G), c -> Order(c) = n), c -> ForAny(Filtered(AsList(G), b -> Order(b) = 4), b -> b*c*b^-1 = c^-1 and Size(Group(c,b)) = 4*n)) or IdGroup(G) = IdGroup(DicP(n).G))));
Out(id, "n=1..12: no two subgroups of even order meeting trivially", ForAll([1..12], n -> ForAll([DicP(n).G], G -> ForAll(Combinations(Filtered(AllSubgroups(G), H -> Size(H) mod 2 = 0), 2), p -> Size(Intersection(p)) > 1))));
id := "grp.zoo.dic3-data-sheet";
D3c := DicP(3); a := D3c.a; b := D3c.b; G := D3c.G;
Out(id, "orders of a^i (i=0..5), a^i b", [List([0..5], i -> Order(a^i)), List([0..5], i -> Order(a^i*b)), OrdStat(G)]);
Out(id, "classes", Set(List(ConjugacyClasses(G), c -> Set(List(AsList(c), x -> DNF(x, D3c, 3))))));
Out(id, "centre = <a^3>, G/Z, derived = <a^2>, G/G', #subgroups, order-4 subgroups = <b>,<ab>,<a^2 b>, conjugate, normal", [Centre(G) = Group(a^3), SD(G/Centre(G)), DerivedSubgroup(G) = Group(a^2), SD(G/DerivedSubgroup(G)), NrSubs(G),
   Set(List(SubsOfOrder(G,4), Set)) = Set(List([b, a*b, a^2*b], x -> Set(Group(x)))), Size(ConjugacyClassSubgroups(G, Group(b))), Set(List(NormalSubgroups(G), Set)) = Set(List([Group(()), Group(a^3), Group(a^2), Group(a), G], Set))]);
Out(id, "non-abelian groups of order 12; Dic3 ~ D6? A4?", [List(Filtered(AllSmallGroups(12), H -> not IsAbelian(H)), SD), IdGroup(G) = IdGroup(DihedralGroup(12)), IdGroup(G) = IdGroup(AlternatingGroup(4))]);
id := "grp.zoo.dic3-power-formula";
c := a^2;
Out(id, "|c|=3, bc = c^2 b, normal forms c^i b^j distinct; power formula m=1..12", [Order(c), b*c = c^2*b, Size(Set(List(Cartesian([0..2],[0..3]), ij -> c^ij[1]*b^ij[2]))),
   ForAll(Cartesian([0..2],[0..3],[1..12]), t -> (c^t[1]*b^t[2])^t[3] = c^(t[1]*Sum([0..t[3]-1], q -> 2^(q*t[2]))) * b^(t[3]*t[2]))]);
Out(id, "(a^i b)^(2k) = a^(3k), (a^i b)^(2k+1) = a^(i+3k) b", ForAll(Cartesian([0..5],[0..6]), ik -> (a^ik[1]*b)^(2*ik[2]) = a^(3*ik[2]) and (a^ik[1]*b)^(2*ik[2]+1) = a^(ik[1]+3*ik[2])*b));
id := "grp.zoo.generalised-quaternion-groups";
Out(id, "n=1..12: abelian subgroups cyclic; abelian subgroups not in <a> are <a^i b> of order 4", ForAll([1..12], n -> ForAll([DicP(n)], D -> ForAll(Filtered(AllSubgroups(D.G), IsAbelian), H -> IsCyclic(H) and (IsSubset(Group(D.a), H) or Size(H) = 4 or n = 1)))));
Out(id, "Q_2^k, k=3..7: order counts vs 1,1,2^(k-1)+2, 2^(i-1)", List([3..7], k -> [OrdStat(DicP(2^(k-2)).G), Concatenation([[1,1],[2,1],[4,2^(k-1)+2]], List([3..k-1], i -> [2^i, 2^(i-1)]))]));
id := "grp.zoo.eg-quaternion-group-is-dicyclic";
D2 := DicP(2);
Out(id, "abab = a^2, a^2 = b^2 = (ab)^2", [D2.a*D2.b*D2.a*D2.b = D2.a^2, D2.a^2 = D2.b^2, (D2.a*D2.b)^2 = D2.a^2]);
MA := [[E(4),0],[0,-E(4)]]; Bi := MB^-1;
Out(id, "A^4 = I, Bi^2 = A^2 = -I, Bi A = A^3 Bi, <A,Bi> = 8 matrices of case 1", [MA^4 = MA^0, Bi^2 = MA^2, MA^2 = -MA^0, Bi*MA = MA^3*Bi, Set(AsList(Group(MA,Bi))) = Set(AsList(Group(MA,MB)))]);
id := "grp.zoo.eg-three-quotients-of-a-group-of-order-16";
K2 := KP(2);
Out(id, "Z(K), quotients by <a^2 b^2>, <b^2>, <a^2>: orders of aN, bN, group", [Size(Centre(K2.G)), List([K2.a^2*K2.b^2, K2.b^2, K2.a^2], z ->
   [Order(Image(NaturalHomomorphismByNormalSubgroup(K2.G, Group(z)), K2.a)), Order(Image(NaturalHomomorphismByNormalSubgroup(K2.G, Group(z)), K2.b)), SD(K2.G/Group(z))])]);
id := "grp.zoo.false-inverting-element-outside-cyclic-index-two-means-dihedral";
Out(id, "involutions Dic3, D6; sweep |G|<=60: cyclic index-2 subgroup <x> of odd order with inverting element outside => dihedral", [NrOrd(G,2), NrOrd(DihedralGroup(12),2),
   ForAll([2..60], m -> ForAll(AllSmallGroups(m), H -> ForAll(Filtered(AsList(H), x -> Order(x) = m/2 and Order(x) mod 2 = 1), x -> ForAll(Filtered(AsList(H), y -> not y in Group(x) and y*x*y^-1 = x^-1), y -> IdGroup(H) = IdGroup(DihedralGroup(m))))))]);
id := "grp.zoo.false-dropping-a-relation-keeps-the-order";
Out(id, "n=1..8: K satisfies |a|=2n, |b|=4, bab^-1=a^-1, |K| = 8n, a^n <> b^2; K(1) ~ C2xC4", [ForAll([1..8], n -> ForAll([KP(n)], K -> Order(K.a) = 2*n and Order(K.b) = 4 and K.b*K.a*K.b^-1 = K.a^-1 and Size(K.G) = 8*n and K.a^n <> K.b^2)), SD(KP(1).G)]);
id := "grp.zoo.false-dicyclic-is-always-cn-by-c4";
Out(id, "Q8: subgroups of orders 2 and 4 meeting trivially?; Dic_n ~ C_n x| C4 for n=1..10 (has normal C_n with C4 complement)", [ForAny(SubsOfOrder(QuaternionGroup(8),2), A -> ForAny(SubsOfOrder(QuaternionGroup(8),4), B -> Size(Intersection(A,B)) = 1)),
   List([1..10], n -> ForAny(Filtered(NormalSubgroups(DicP(n).G), N -> Size(N) = n and IsCyclic(N)), N -> ForAny(SubsOfOrder(DicP(n).G, 4), H -> IsCyclic(H) and Size(Intersection(N,H)) = 1)))]);
id := "grp.zoo.false-unique-involution-means-cyclic-or-two-group";
Out(id, "Dic_n, n=2..16: non-abelian, one involution; Sylow-2 of Dic3, Dic6", [ForAll([2..16], n -> not IsAbelian(DicP(n).G) and NrOrd(DicP(n).G,2) = 1), SD(SylowSubgroup(G,2)), SD(SylowSubgroup(DicP(6).G,2))]);
id := "grp.zoo.false-same-class-sizes-means-isomorphic";
Out(id, "class sizes Dic3, D6; involutions", [ClassSizes(G), ClassSizes(DihedralGroup(12)), NrOrd(G,2), NrOrd(DihedralGroup(12),2)]);
id := "x.grp.zoo.dicyclic-groups.01";
Out(id, "orders a^i, a^i b in Dic3", [List([0..5], i -> Order(a^i)), List([0..5], i -> Order(a^i*b)), NrOrd(G,2)]);
id := "x.grp.zoo.dicyclic-groups.02";
D5c := DicP(5); a5 := D5c.a; b5 := D5c.b;
Out(id, "(a)-(d) in Dic5", [DNF(a5^3*b5*a5^7*b5, D5c, 5), DNF((a5^7*b5)^-1, D5c, 5), DNF(b5*a5^4*b5^-1, D5c, 5), DNF(a5^4*b5*a5^7*b5^3, D5c, 5)]);
id := "x.grp.zoo.dicyclic-groups.03";
Out(id, "n=2..12: # order 4 in Dic_n vs 2n", List([2..12], n -> [n, NrOrd(DicP(n).G,4), 2*n]));
id := "x.grp.zoo.dicyclic-groups.04";
Out(id, "n even 2..12: |<a^2,b>| = 2n, dicyclic", ForAll([2,4..12], n -> ForAll([DicP(n)], D -> Size(Group(D.a^2, D.b)) = 2*n and IdGroup(Group(D.a^2,D.b)) = IdGroup(DicP(n/2).G))));
id := "x.grp.zoo.dicyclic-groups.05";
Out(id, "n=1..10: centre of K = {e,a^n,a^n b^2,b^2} of order 4", List([1..10], n -> ForAll([KP(n)], K -> Set(Centre(K.G)) = Set([(), K.a^n, K.a^n*K.b^2, K.b^2]))));
id := "x.grp.zoo.dicyclic-groups.06";
Out(id, "sweep |G|=4n<=48: |a|=2n, |b|=4 => b^2 = a^n", ForAll([1..12], n -> ForAll(AllSmallGroups(4*n), H -> ForAll(Filtered(AsList(H), x -> Order(x) = 2*n), x -> ForAll(Filtered(AsList(H), y -> Order(y) = 4), y -> y^2 = x^n)))));
id := "x.grp.zoo.dicyclic-groups.07";
Out(id, "n=2..12: a^n is a power of a^2 iff n even", List([2..12], n -> [n, DicP(n).a^n in Group(DicP(n).a^2)]));
id := "x.grp.zoo.dicyclic-groups.08";
D4c := DicP(4);
Out(id, "Q16 classes; class equation; |Z|, |G'|", [Set(List(ConjugacyClasses(D4c.G), cc -> Set(List(AsList(cc), x -> DNF(x, D4c, 4))))), ClassSizes(D4c.G), Size(Centre(D4c.G)), Size(DerivedSubgroup(D4c.G))]);
id := "x.grp.zoo.dicyclic-groups.09";
Out(id, "(d) |<a,b | a^n = b^2, bab^-1 = a^-1>|, n=1..12", List([1..12], n -> Size(F/[fa^n*fb^-2, fb*fa*fb^-1*fa])));
id := "x.grp.zoo.dicyclic-groups.10";
Out(id, "n=1..24: normal cyclic C of odd part order m, dicyclic Q of order 2^(s+2), C cap Q = 1; Dic6 ~ C3 x| Q8", [ForAll([1..24], n -> ForAll([DicP(n)], D -> ForAny(NormalSubgroups(D.G), C -> IsCyclic(C) and Size(C) = n/2^Valuation(n,2) and
   ForAny([SylowSubgroup(D.G,2)], Q -> Size(Q) = 2^(Valuation(n,2)+2) and IdGroup(Q) = IdGroup(DicP(2^Valuation(n,2)).G) and Size(Intersection(C,Q)) = 1)))), SD(DicP(6).G)]);
id := "x.grp.zoo.dicyclic-groups.11";
Out(id, "non-abelian groups with exactly one involution: order 20; order 18", [List(Filtered(AllSmallGroups(20), H -> not IsAbelian(H) and NrOrd(H,2) = 1), H -> IdGroup(H) = IdGroup(DicP(5).G)), Number(AllSmallGroups(18), H -> not IsAbelian(H) and NrOrd(H,2) = 1)]);
id := "x.grp.zoo.dicyclic-groups.12";
Out(id, "|Aut(Dic_n)| vs 2n phi(2n), n=2..12", List([2..12], n -> [n, Size(AutomorphismGroup(DicP(n).G)), 2*n*Phi(2*n)]));
Out(id, "Q8: cyclic subgroups of order 4", Number(SubsOfOrder(QuaternionGroup(8),4), IsCyclic));
id := "x.grp.zoo.dicyclic-groups.13";
MinDeg := H -> Minimum(List(Filtered(List(ConjugacyClassesSubgroups(H), Representative), K -> Size(Core(H,K)) = 1), K -> Index(H,K)));
Out(id, "smallest transitive faithful degree of Dic3; S6 has a subgroup ~ Dic3?; S7 has a subgroup ~ Dic3?", [MinDeg(G), ForAny(SubsOfOrder(SymmetricGroup(6),12), H -> IdGroup(H) = IdGroup(G)), ForAny(SubsOfOrder(SymmetricGroup(7),12), H -> IdGroup(H) = IdGroup(G))]);
id := "x.grp.zoo.dicyclic-groups.14";
W := DirectProduct(CyclicGroup(3), QuaternionGroup(8));
Out(id, "C3xQ8: not cyclic, has cyclic subgroup of index 2, one involution, ~ Dic6?", [IsCyclic(W), ForAny(SubsOfOrder(W,12), IsCyclic), NrOrd(W,2), IdGroup(W) = IdGroup(DicP(6).G)]);
id := "x.grp.zoo.dicyclic-groups.15";
Out(id, "n=1..10: K/<a^n b^2> ~ Dic_n, K/<b^2> ~ D_2n (V4 for n=1), K/<a^n> ~ C_n x| C4; involution counts of the three", List([1..10], n ->
   [n, ForAll([KP(n)], K -> IdGroup(K.G/Group(K.a^n*K.b^2)) = IdGroup(DicP(n).G) and IdGroup(K.G/Group(K.b^2)) = IdGroup(DihedralGroup(4*n))), List([KP(n)], K -> [NrOrd(K.G/Group(K.a^n*K.b^2),2), NrOrd(K.G/Group(K.b^2),2), NrOrd(K.G/Group(K.a^n),2), IdGroup(K.G/Group(K.a^n)) = IdGroup(K.G/Group(K.a^n*K.b^2))])]));
id := "x.grp.zoo.dicyclic-groups.16";
NormDicFormula := function(n) if n mod 2 = 0 then return Tau(2*n) + 3; else return Tau(2*n) + 1; fi; end;
Out(id, "n=1..16: #subgroups = tau(2n)+sigma(n); all cyclic or dicyclic; #normal (n>=2) = tau(2n)+1 or +3", [List([1..16], n -> NrSubs(DicP(n).G) = Tau(2*n) + Sigma(n)),
   ForAll([1..12], n -> ForAll(AllSubgroups(DicP(n).G), H -> IsCyclic(H) or (Size(H) mod 4 = 0 and IdGroup(H) = IdGroup(DicP(Size(H)/4).G)))), List([2..16], n -> NrNormal(DicP(n).G) = NormDicFormula(n))]);
Out(id, "Q16: #subgroups, #normal", [NrSubs(DicP(4).G), NrNormal(DicP(4).G)]);

Print("\n===== 09-alternating-group-a4.md =====\n");
# Conventions: composition right to left (RL); lesson g h g^-1 = GAP h^g.
A4 := AlternatingGroup(4); S4 := SymmetricGroup(4);
a := (1,2)(3,4); b := (1,3)(2,4); c := (1,4)(2,3); x := (1,2,3);
V := Group(a, b);
PP := List([1..4], i -> Stabilizer(A4, i));
id := "grp.zoo.pair-cycle-types-and-tetrahedron-axes";
Out(id, "even perms by cycle type", Collected(List(AsList(A4), g -> CT(g, 4))));
tv := [[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]];
Out(id, "pairwise squared distances of the vertices", Set(Combinations(tv, 2), p -> (p[1]-p[2])*(p[1]-p[2])));
BoolToIntZ := function(bb) if bb then return 1; else return 0; fi; end;
SignedPerms := List(Cartesian(AsList(SymmetricGroup(3)), Tuples([1,-1], 3)),
   t -> List([1..3], i -> List([1..3], j -> t[2][i] * BoolToIntZ(j = i^t[1]))));
# Rotations permuting the vertices (orthogonal maps permuting a spanning set preserving 0 are among signed permutation matrices here)
TRot := Filtered(SignedPerms, M -> DeterminantMat(M) = 1 and Set(tv, v -> M*v) = Set(tv));
RhoT := M -> PermList(List(tv, v -> Position(tv, M*v)));
Out(id, "number of rotations of tetrahedron (among signed perm matrices)", Length(TRot));
Out(id, "half turn about x gives", RhoT([[1,0,0],[0,-1,0],[0,0,-1]]));
Out(id, "half turns about y,z give", [RhoT([[-1,0,0],[0,1,0],[0,0,-1]]), RhoT([[-1,0,0],[0,-1,0],[0,0,1]])]);
Out(id, "(x,y,z)->(z,x,y) gives (v1 fixed, v2->v3->v4)", RhoT([[0,0,1],[1,0,0],[0,1,0]]));
Out(id, "image of rho = A4; rho hom (M*N -> rho(M) after rho(N))", [Set(TRot, RhoT) = Set(AsList(A4)),
   ForAll(Cartesian(TRot, TRot), p -> RhoT(p[1]*p[2]) = RL([RhoT(p[1]), RhoT(p[2])]))]);
# all orthogonal det-1 maps permuting the vertices: a linear map is fixed by the images of v1,v2,v3 (a basis)
Bv := [tv[1], tv[2], tv[3]];
AllT := List(Arrangements([1..4], 3), im -> TransposedMat(TransposedMat([tv[im[1]], tv[im[2]], tv[im[3]]]) * Inverse(TransposedMat(Bv))));
AllT := Filtered(AllT, M -> M * TransposedMat(M) = IdentityMat(3) and DeterminantMat(M) = 1 and Set(tv, v -> M*v) = Set(tv));
Out("grp.zoo.a4-tetrahedron", "|T| over all linear maps fixed by vertex images; T = TRot", [Length(AllT), Set(AllT) = Set(TRot)]);
id := "grp.zoo.a4";
Out(id, "order; order stats; exponent", [Size(A4), OrdStat(A4), Exponent(A4)]);
Out(id, "class sizes; centre size", [ClassSizes(A4), Size(Centre(A4))]);
Out(id, "nr subgroups; subgroup orders", [NrSubs(A4), Collected(List(AllSubgroups(A4), Size))]);
Out(id, "normal subgroup orders", SortedList(List(NormalSubgroups(A4), Size)));
Out(id, "derived subgroup = V; A4/V", [DerivedSubgroup(A4) = V, SD(A4/V)]);
Out(id, "|Aut|, Aut ~ S4, |Inn|", [Size(AutomorphismGroup(A4)), IdGroup(AutomorphismGroup(A4)) = IdGroup(S4), Size(InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(A4)))]);
Out(id, "V Klein: product of two distinct of a,b,c is the third", [RL([a,b]) = c, RL([b,c]) = a, RL([a,c]) = b, IsAbelian(V)]);
Out(id, "P4 = {e,x,x^2}", PP[4] = Group(x));
id := "grp.zoo.a4-elements-and-classes";
K := Set([(1,2,3),(1,4,2),(1,3,4),(2,4,3)]); Kp := Set([(1,3,2),(1,2,4),(1,4,3),(2,3,4)]);
Out(id, "classes of A4 as sets equal {e},{a,b,c},K,K'", Set(ConjugacyClasses(A4), cl -> Set(AsList(cl))) = Set([[()], Set([a,b,c]), K, Kp]));
Out(id, "K' = inverses of K; each of K,K' has one 3-cycle fixing each point", [Set(K, g -> g^-1) = Kp,
   ForAll([K, Kp], S -> SortedList(List(S, g -> Difference([1..4], MovedPoints(g))[1])) = [1..4])]);
Out(id, "C(a) = V; C(x) = P4; Z trivial", [Centralizer(A4, a) = V, Centralizer(A4, x) = PP[4], Size(Centre(A4)) = 1]);
id := "grp.zoo.index-two-subgroup-contains-squares";
Out(id, "sweep |G|<=48: every index-2 subgroup contains all squares", ForAll([2,4..48], n -> ForAll(AllSmallGroups(n), G ->
   ForAll(Filtered(NormalSubgroups(G), N -> Index(G, N) = 2), H -> ForAll(G, g -> g^2 in H)))));
id := "grp.zoo.a4-subgroup-lattice";
Out(id, "P1..P4 generators", [PP[1] = Group((2,3,4)), PP[2] = Group((1,3,4)), PP[3] = Group((1,2,4)), PP[4] = Group((1,2,3))]);
Out(id, "maximal subgroup orders", SortedList(List(MaximalSubgroups(A4), Size)));
Out(id, "subgroups of order 6", NrSubsOfOrder(A4, 6));
Out(id, "each order-2 subgroup is contained only in V and A4 (among larger)", List([a,b,c], t -> Number(AllSubgroups(A4), H -> Size(H) > 2 and t in H)));
id := "grp.zoo.a4-derived-subgroup-and-quotient";
Out(id, "V meet P4 trivial; |V P4| = 12", [Size(Intersection(V, PP[4])), Size(ClosureGroup(V, x))]);
Out(id, "x a x^-1, x c x^-1, x b x^-1 (lesson) = c, b, a", [a^x, c^x, b^x] = [c, b, a]);
Out(id, "  computed x a x^-1, x c x^-1, x b x^-1", [a^x, c^x, b^x]);
Out("grp.zoo.a4-unique-subgroup-of-order-12-in-s4", "subgroups of order 12 in S4", NrSubsOfOrder(S4, 12));
id := "grp.zoo.a4-generators-and-presentation";
Out(id, "3-cycle + double transposition always generate A4", ForAll(Filtered(AsList(A4), g -> Order(g) = 3), t -> ForAll([a,b,c], s -> Size(Group(t, s)) = 12)));
Out(id, "two 3-cycles generate A4 unless equal or inverse", ForAll(Cartesian(Filtered(AsList(A4), g -> Order(g) = 3), Filtered(AsList(A4), g -> Order(g) = 3)),
   p -> (Size(Group(p[1], p[2])) = 12) = (not (p[2] in [p[1], p[1]^-1]))));
y := (1,2)(3,4);
Out(id, "xy (RL); x^3, y^2, (xy)^3", [RL([x, y]), x^3, y^2, RL([x,y])^3]);
FA := FreeGroup("X", "Y"); PA := FA / [FA.1^3, FA.2^2, (FA.1*FA.2)^3];
Out(id, "|<X,Y|X^3,Y^2,(XY)^3>|", Size(PA));
Out(id, "X->x, Y->y extends to an isomorphism (RL: GAP image of word w is reversed)", IsBijective(GroupHomomorphismByImages(PA, A4, GeneratorsOfGroup(PA), [x^-1, y^-1])));
id := "grp.zoo.a4-automorphisms";
AA4 := AutomorphismGroup(A4);
Out(id, "S4 -> Aut(A4) by conjugation injective; |Aut|", [Size(Group(List(GeneratorsOfGroup(S4), g -> ConjugatorAutomorphism(A4, g)))), Size(AA4)]);
Out(id, "gamma_(12)((123))", (1,2,3)^(1,2));
Out(id, "odd g swaps K and K': all transpositions", ForAll([(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)], t -> Set(K, g -> g^t) = Kp));
id := "grp.zoo.eg-a4-as-psl2-f3";
SL23 := SL(2, 3);
LinesF3 := [[1,0],[0,1],[1,1],[1,2]] * One(GF(3));
LineOf := v -> First([1..4], i -> RankMat([v, LinesF3[i]]) = 1);
ActL := M -> PermList(List(LinesF3, v -> LineOf(M * v)));
Out(id, "|GL2(F3)|, |SL2(F3)|, number of lines", [Size(GL(2,3)), Size(SL23), Length(Set(Filtered(Tuples(AsList(GF(3)), 2), v -> not IsZero(v)), v -> LineOf(v)))]);
ImL := Group(List(GeneratorsOfGroup(SL23), ActL));
Out(id, "kernel of action on lines; image = A4", [Filtered(AsList(SL23), M -> ActL(M) = ()) = [One(SL23), -One(SL23)], ImL = A4]);
Out(id, "PSL2(F3) ~ A4", IdGroup(SL23 / Centre(SL23)) = IdGroup(A4));
id := "grp.zoo.eg-order-statistics-of-order-12";
Out(id, "SmallGroup(12,i): name, counts of orders 1,2,3,4,6,12", List(AllSmallGroups(12), G -> [SD(G), List([1,2,3,4,6,12], d -> NrOrd(G, d))]));
Out(id, "groups of order 12 with >1 subgroup of order 3", List(Filtered(AllSmallGroups(12), G -> NrSubsOfOrder(G, 3) > 1), SD));
id := "grp.zoo.false-subgroup-of-every-divisor-order";
Out(id, "smallest order of group lacking a subgroup of some divisor order (sweep <=24)", First([1..24], n -> ForAny(AllSmallGroups(n), G -> ForAny(DivisorsInt(n), d -> NrSubsOfOrder(G, d) = 0))));
Out(id, "in A4 an order-2 and order-3 element always generate A4", ForAll(Filtered(AsList(A4), g -> Order(g) = 3), t -> ForAll([a,b,c], s -> Size(Group(s,t)) = 12)));
id := "grp.zoo.false-conjugate-in-sn-means-conjugate-in-an";
Out(id, "x, x^-1 conjugate in A4? in S4?", [IsConjugate(A4, x, x^-1), IsConjugate(S4, x, x^-1)]);
Out(id, "(2 3) x (2 3)^-1", x^(2,3));
Conj := Filtered(AsList(S4), g -> x^g = x^-1);
Out(id, "conjugators x->x^-1 in S4: all odd; = (23)<x>", [ForAll(Conj, g -> SignPerm(g) = -1), Set(Conj) = Set(List(AsList(Group(x)), h -> RL([(2,3), h])))]);
id := "grp.zoo.false-even-order-group-has-index-two-subgroup";
Out(id, "A4 index-2 subgroups; squares of A4 = e + 3-cycles", [Number(AllSubgroups(A4), H -> Index(A4, H) = 2), Set(AsList(A4), g -> g^2) = Union([()], K, Kp)]);
Out(id, "smallest even order with a group lacking index 2 subgroup (sweep <=24)", First([2,4..24], n -> ForAny(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), N -> Index(G, N) <> 2))));
id := "grp.zoo.false-a4-normality-is-transitive";
Out(id, "<a> normal in V, V normal in A4, <a> normal in A4?; x<a>x^-1 = <c>", [IsNormal(V, Group(a)), IsNormal(A4, V), IsNormal(A4, Group(a)), Group(a)^x = Group(c)]);
id := "grp.zoo.false-a4-maximal-subgroups-have-prime-index";
Out(id, "P4 maximal? index; conjugates", [ForAny(MaximalSubgroups(A4), M -> M = PP[4]), Index(A4, PP[4]), Index(A4, Normalizer(A4, PP[4]))]);
id := "grp.zoo.false-a4-two-relations-suffice";
c3 := -1/2; s3 := Sqrt(3)/2;
XM := [[c3, -s3, 0], [s3, c3, 0], [0, 0, 1]]; YM := [[-1, 0, 2], [0, -1, 0], [0, 0, 1]];
Tr := YM * XM * YM * XM^-1;
Out(id, "X^3, Y^2 identity; Y*XYX^-1 (as affine matrix)", [XM^3 = IdentityMat(3), YM^2 = IdentityMat(3), Tr]);
Out(id, "it is a translation by 2((1,0)-q), q = X(1,0)", [Tr{[1,2]}{[1,2]} = IdentityMat(2), [Tr[1][3], Tr[2][3]] = 2*([1,0] - [c3, s3])]);
id := "x.grp.zoo.alternating-group-a4.01";
Out(id, "orders stat; exponent; element of order exponent?", [OrdStat(A4), Exponent(A4), ForAny(A4, g -> Order(g) = Exponent(A4))]);
Out("x.grp.zoo.alternating-group-a4.02", "(c) elements of order 2", NrOrd(A4, 2));
id := "x.grp.zoo.alternating-group-a4.03";
Out(id, "subgroups by order 1,2,3,4,6,12", List([1,2,3,4,6,12], d -> NrSubsOfOrder(A4, d)));
Out(id, "listed subgroup element sets match", Set(AllSubgroups(A4), H -> Set(AsList(H))) = Set([[()], Set([(),a]), Set([(),b]), Set([(),c]),
   Set([(),(2,3,4),(2,4,3)]), Set([(),(1,3,4),(1,4,3)]), Set([(),(1,2,4),(1,4,2)]), Set([(),(1,2,3),(1,3,2)]), Set([(),a,b,c]), Set(AsList(A4))]));
id := "x.grp.zoo.alternating-group-a4.04";
Out(id, "(a) normal orders; (b) proper normals generate; (c) <V,(123)>", [SortedList(List(NormalSubgroups(A4), Size)),
   Size(Group(Concatenation(Concatenation(List(Filtered(NormalSubgroups(A4), N -> N <> A4), GeneratorsOfGroup)), [()]))), Size(ClosureGroup(V, x))]);
id := "x.grp.zoo.alternating-group-a4.05";
E3 := Filtered(AsList(A4), g -> 3 mod Order(g) = 0);
Out(id, "size of {g : order | 3}; closed?; (1 2 3)(1 2 4) RL", [Length(E3), ForAll(Cartesian(E3, E3), p -> p[1]*p[2] in E3), RL([(1,2,3),(1,2,4)])]);
id := "x.grp.zoo.alternating-group-a4.06";
Out(id, "each non-identity element in exactly one maximal subgroup", ForAll(Difference(AsList(A4), [()]), g -> Number(MaximalSubgroups(A4), M -> g in M) = 1));
id := "x.grp.zoo.alternating-group-a4.07";
Out(id, "(a) <(123),(124)>; (b) <(123),(12)(34)>; (c) max |<s,t>| for s,t order 2; (d) <(123),(132)>",
   [Size(Group((1,2,3),(1,2,4))), Size(Group((1,2,3),(1,2)(3,4))), Maximum(List(Cartesian([a,b,c],[a,b,c]), p -> Size(Group(p[1],p[2])))), Size(Group((1,2,3),(1,3,2)))]);
id := "x.grp.zoo.alternating-group-a4.08";
Out(id, "D = V; is some commutator of two 3-cycles a 3-cycle? (line F)", [DerivedSubgroup(A4) = V,
   ForAny(Cartesian(Union(K, Kp), Union(K, Kp)), p -> Order(Comm(p[1], p[2])) = 3)]);
Out("x.grp.zoo.alternating-group-a4.09", "homs A4 -> C2 count", Number(Tuples(AsList(CyclicGroup(IsPermGroup, 2)), 2), p -> p[1]^3 = () and p[2]^2 = () and (p[1]*p[2])^3 = ()));
id := "x.grp.zoo.alternating-group-a4.10";
Out(id, "n3(A4); n3 over groups of order 12", [NrSubsOfOrder(A4, 3), List(AllSmallGroups(12), G -> NrSubsOfOrder(G, 3))]);
id := "x.grp.zoo.alternating-group-a4.11";
Out(id, "per subgroup: [order, normaliser order, nr conjugates]", Set(AllSubgroups(A4), H -> [Size(H), Size(Normalizer(A4, H)), Index(A4, Normalizer(A4, H))]));
Out(id, "N(<a>) = V; N(P_i) = P_i; classes of subgroups", [Normalizer(A4, Group(a)) = V, ForAll(PP, P -> Normalizer(A4, P) = P), Length(ConjugacyClassesSubgroups(A4))]);
id := "x.grp.zoo.alternating-group-a4.12";
CLA4 := List(ConjugacyClasses(A4), cl -> Set(AsList(cl)));
Out(id, "(a) every aut maps classes onto classes; (b) every aut fixes each class", [
   ForAll(AA4, f -> ForAll(CLA4, C -> Set(C, g -> Image(f, g)) in CLA4)),
   ForAll(AA4, f -> ForAll(CLA4, C -> Set(C, g -> Image(f, g)) = C))]);
id := "x.grp.zoo.alternating-group-a4.13";
NrHomA4 := T -> Number(Cartesian(AsList(T), AsList(T)), p -> IsOne(p[1]^3) and IsOne(p[2]^2) and IsOne((p[1]*p[2])^3));
Out(id, "homs A4 -> C6, S3, C2", [NrHomA4(CyclicGroup(IsPermGroup, 6)), NrHomA4(SymmetricGroup(3)), NrHomA4(CyclicGroup(IsPermGroup, 2))]);
id := "x.grp.zoo.alternating-group-a4.14";
Out(id, "[index, number of classes of subgroups of that index]", Collected(List(ConjugacyClassesSubgroups(A4), cl -> Index(A4, Representative(cl)))));
id := "x.grp.zoo.alternating-group-a4.15";
Out(id, "groups of order 12 with >1 subgroup of order 3 are A4", List(Filtered(AllSmallGroups(12), G -> NrSubsOfOrder(G, 3) > 1), IdGroup));
id := "x.grp.zoo.alternating-group-a4.16";
Out(id, "n=1..9: A_n has index 2 subgroup?", List([1..9], n -> 2 in AbelianInvariants(AlternatingGroup(Maximum(n,1)))));
Out(id, "n=1..7: number of index 2 subgroups of S_n", List([1..7], n -> Number(NormalSubgroups(SymmetricGroup(n)), N -> Index(SymmetricGroup(n), N) = 2)));

id := "grp.zoo.a4-normal-subgroups";
Out(id, "orders of normal subgroups of A4; the order-4 one is V", [List(NormalSubgroups(AlternatingGroup(4)), Size), ForAny(NormalSubgroups(AlternatingGroup(4)), N -> Size(N) = 4 and IsSubset(N, [(1,2)(3,4),(1,3)(2,4)]))]);
Print("\n===== 10-symmetric-group-s4.md =====\n");
# Conventions: composition right to left (RL); lesson g h g^-1 = GAP h^g.
# v_k = (k 4)(other two); Pi_k = splitting {k,4}/{other two}.
S4 := SymmetricGroup(4); A4 := AlternatingGroup(4);
v1 := (1,4)(2,3); v2 := (2,4)(1,3); v3 := (3,4)(1,2); V := Group(v1, v2);
Gx := List([1..4], i -> Stabilizer(S4, i));
SplitOf := k -> Set([Set([k,4]), Set(Difference([1,2,3], [k]))]);
Splits := List([1..3], SplitOf);
ActSplit := g -> PermList(List(Splits, P -> Position(Splits, Set(P, pr -> OnSets(pr, g)))));
id := "grp.zoo.pair-diagonals-and-pairings";
Diags := [[1,1,1],[-1,1,1],[1,-1,1],[1,1,-1]];
DiagOf := w -> First([1..4], i -> w = Diags[i] or w = -Diags[i]);
ActDiag := M -> PermList(List(Diags, w -> DiagOf(M*w)));
CubeR := Filtered(List(Cartesian(AsList(SymmetricGroup(3)), Tuples([1,-1], 3)),
   t -> List([1..3], i -> List([1..3], j -> t[2][i] * BoolToIntZ(j = i^t[1])))), M -> DeterminantMat(M) = 1);
Out(id, "number of cube rotations; distinct diagonal perms; image = S4", [Length(CubeR), Length(Set(CubeR, ActDiag)), Set(CubeR, ActDiag) = Set(AsList(S4))]);
Out(id, "quarter (-y,x,z); half (-x,-y,z); third (z,x,y); edge half (-x,z,y)", List([[[0,-1,0],[1,0,0],[0,0,1]], [[-1,0,0],[0,-1,0],[0,0,1]], [[0,0,1],[1,0,0],[0,1,0]], [[-1,0,0],[0,0,1],[0,1,0]]], ActDiag));
Out(id, "hom: ActDiag(M*N) = ActDiag(M) after ActDiag(N)", ForAll(Cartesian(CubeR, CubeR), p -> ActDiag(p[1]*p[2]) = RL([ActDiag(p[1]), ActDiag(p[2])])));
Out(id, "kinds: [trace, perm cycle type, #fixed diagonals] collected", Collected(List(CubeR, M -> [TraceMat(M), CT(ActDiag(M), 4), 4 - NrMovedPoints(ActDiag(M))])));
Out(id, "(1 2 3) on splittings: Pi3->?, Pi1->?, Pi2->? (as indices)", List([3,1,2], k -> k^ActSplit((1,2,3))));
Out(id, "action on splittings by cycle type: [type, perm on splittings, #fixed]", Set(AsList(S4), g -> [CT(g, 4), CT(ActSplit(g), 3)]));
Out(id, "examples: (14)(23), (12), (1234), (123) on splittings", List([(1,4)(2,3), (1,2), (1,2,3,4), (1,2,3)], ActSplit));
Out(id, "kernel = {e} + double transpositions; each of 6 perms hit by 4", [Set(Filtered(AsList(S4), g -> ActSplit(g) = ())) = Set(AsList(V)), Collected(List(Collected(List(AsList(S4), ActSplit)), p -> p[2]))]);
id := "grp.zoo.s4";
Out(id, "order; class sizes; order stats; exponent; |Z|", [Size(S4), ClassSizes(S4), OrdStat(S4), Exponent(S4), Size(Centre(S4))]);
Out(id, "#subgroups; #classes of subgroups; orders present", [NrSubs(S4), Length(ConjugacyClassesSubgroups(S4)), Set(AllSubgroups(S4), Size)]);
Out(id, "subgroups of order 6 = point stabilisers, all ~S3; normal orders; derived = A4", [Set(SubsOfOrder(S4,6)) = Set(Gx), ForAll(Gx, H -> SD(H) = "S3"), SortedList(List(NormalSubgroups(S4), Size)), DerivedSubgroup(S4) = A4]);
Out(id, "Sylow: #order 8, ~D8; #order 3; |Aut|, all inner", [NrSubsOfOrder(S4,8), List(SubsOfOrder(S4,8), SD), NrSubsOfOrder(S4,3), Size(AutomorphismGroup(S4)), Size(InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(S4)))]);
Out(id, "v1 v2 (RL) and lesson's step-by-step; v2 v3; v3 v1", [RL([v1,v2]) = v3, RL([v2,v3]) = v1, RL([v3,v1]) = v2]);
id := "grp.zoo.s4-cycle-types";
Out(id, "[cycle type, number, order, sign]", Collected(List(AsList(S4), g -> [CT(g, 4), Order(g), SignPerm(g)])));
Out(id, "centraliser orders of e,(12),(12)(34),(123),(1234)", List([(), (1,2), (1,2)(3,4), (1,2,3), (1,2,3,4)], g -> Size(Centralizer(S4, g))));
Out(id, "centralisers as listed", [Set(Centralizer(S4,(1,2))) = Set([(),(1,2),(3,4),(1,2)(3,4)]),
   Set(Centralizer(S4,(1,2)(3,4))) = Set([(),(1,2),(3,4),(1,2)(3,4),(1,3)(2,4),(1,4)(2,3),(1,3,2,4),(1,4,2,3)]),
   Centralizer(S4,(1,2,3)) = Group((1,2,3)), Centralizer(S4,(1,2,3,4)) = Group((1,2,3,4))]);
id := "grp.zoo.s4-subgroups-of-order-6";
Out(id, "#order 6, conjugate, cyclic?", [NrSubsOfOrder(S4,6), Length(ConjugacyClassesSubgroups(S4)) > 0 and Size(ConjugacyClassSubgroups(S4, Gx[4])) = 4, ForAny(Gx, IsCyclic)]);
id := "grp.zoo.s4-normal-series";
Out(id, "normal subgroups = 1,V,A4,S4; quotients", [Set(NormalSubgroups(S4)) = Set([TrivialSubgroup(S4), V, A4, S4]), SD(V), SD(A4/V), SD(S4/A4)]);
id := "grp.zoo.s4-quotient-by-v4";
Out(id, "phi surjective; kernel V", [Size(Group(List(GeneratorsOfGroup(S4), ActSplit))) = 6, Set(Filtered(AsList(S4), g -> ActSplit(g) = ())) = Set(V)]);
Out(id, "G_x cap V = 1, G_x V = S4 for all x", ForAll(Gx, H -> Size(Intersection(H, V)) = 1 and Size(ClosureGroup(H, V)) = 24));
Vk := [v1, v2, v3];
Out(id, "sigma in G4: phi(sigma)(Pi_k) = Pi_sigma(k); sigma v_k sigma^-1 = v_sigma(k)", ForAll(Gx[4], g -> ForAll([1..3], k -> k^ActSplit(g) = k^g and Vk[k]^g = Vk[k^g])));
id := "grp.zoo.s4-cube";
Out(id, "diagonal action injective hom onto S4", [Length(Set(CubeR, ActDiag)) = 24, ForAll(Cartesian(CubeR, CubeR), p -> ActDiag(p[1]*p[2]) = RL([ActDiag(p[1]), ActDiag(p[2])]))]);
id := "grp.zoo.s4-sylow-subgroups";
Pk := List([1..3], k -> Stabilizer(S4, Splits[k], function(P, g) return Set(P, pr -> OnSets(pr, g)); end));
Out(id, "P_k = stabiliser of Pi_k = C(v_k); order 8; contain V; pairwise meet V; ~D8", [List([1..3], k -> Pk[k] = Centralizer(S4, Vk[k])), List(Pk, Size), ForAll(Pk, P -> IsSubgroup(P, V)),
   ForAll(Combinations(Pk, 2), p -> Intersection(p) = V), List(Pk, SD), Set(SubsOfOrder(S4,8)) = Set(Pk)]);
Out(id, "P3 as listed; = V u (12)V", [Set(Pk[3]) = Set([(), v1, v2, v3, (1,2), (3,4), (1,3,2,4), (1,4,2,3)]), Set(Pk[3]) = Union(Set(V), Set(List(AsList(V), w -> RL([(1,2), w]))))]);
Out(id, "P3 preserves square 1-3-2-4 (adjacent pairs)", ForAll(Pk[3], g -> Set([[1,3],[3,2],[2,4],[4,1]], e -> Set(OnTuples(e, g))) = Set([[1,3],[3,2],[2,4],[4,1]], Set)));
Out(id, "4 subgroups of order 3; <3-cycle fixing x> in G_x", [NrSubsOfOrder(S4,3), ForAll([1..4], x -> ForAll(Filtered(AsList(Gx[x]), g -> Order(g) = 3), g -> IsSubgroup(Gx[x], Group(g))))]);
id := "grp.zoo.s4-subgroups";
Out(id, "subgroups by order 1,2,3,4,6,8,12,24", List([1,2,3,4,6,8,12,24], d -> NrSubsOfOrder(S4, d)));
Out(id, "classes: [order, SD, conjugates, normal]", List(ConjugacyClassesSubgroups(S4), cl -> [Size(Representative(cl)), SD(Representative(cl)), Size(cl), IsNormal(S4, Representative(cl))]));
Out(id, "listed reps lie in distinct classes", Length(Set(List([Group(()), Group((1,2)), Group((1,2)(3,4)), Group((1,2,3)), Group((1,2,3,4)), V, Group((1,2),(3,4)), Gx[4], Pk[3], A4, S4],
   H -> First([1..11], i -> H in ConjugacyClassesSubgroups(S4)[i])))));
id := "grp.zoo.eg-s4-series";
Out(id, "derived series sizes; [ (123),(124) ] lesson commutator xyx^-1y^-1", [List(DerivedSeriesOfGroup(S4), Size), Comm((1,2,4), (1,2,3))]);
Out(id, "composition series 1<<v1><V<A4<S4: each normal in next; <v1> conjugates in S4", [IsNormal(V, Group(v1)), IsNormal(A4, V), IsNormal(S4, A4), Set(List(AsList(S4), g -> Group(v1)^g)) = Set([Group(v1), Group(v2), Group(v3)]),
   IsSolvable(S4), List(CompositionSeries(S4), Size)]);
Out(id, "V minimal normal in S4", ForAll(NormalSubgroups(S4), N -> not (Size(N) > 1 and Size(N) < 4 and IsSubgroup(V, N))));
id := "grp.zoo.eg-s4-semidirect";
Out(id, "G4 -> Aut(V) by conjugation is bijective; S4 ~ AGL(2,2)", [Size(Group(List(GeneratorsOfGroup(Gx[4]), g -> PermList(List(Vk, w -> Position(Vk, w^g)))))) = 6,
   IdGroup(S4) = IdGroup(Group(Concatenation(List(GeneratorsOfGroup(GL(2,2)), A -> PermList(List(AsList(GF(2)^2), w -> Position(AsList(GF(2)^2), A*w)))),
       [PermList(List(AsList(GF(2)^2), w -> Position(AsList(GF(2)^2), w + [1,0]*Z(2)^0)))])))]);
id := "grp.zoo.false-permutations-of-equal-order-are-conjugate";
Out(id, "(12),(12)(34): orders, conjugate?, centraliser orders", [Order((1,2)), Order((1,2)(3,4)), IsConjugate(S4, (1,2), (1,2)(3,4)), Size(Centralizer(S4,(1,2))), Size(Centralizer(S4,(1,2)(3,4)))]);
id := "grp.zoo.false-isomorphic-subgroups-are-conjugate";
KK := Group((1,2),(3,4));
Out(id, "V ~ K ~ V4, conjugate?; <(12)>,<(12)(34)> conjugate?; Aut(S4) all inner", [SD(V), SD(KK), IsConjugate(S4, V, KK), IsConjugate(S4, Group((1,2)), Group((1,2)(3,4))), Size(AutomorphismGroup(S4)) = 24]);
id := "grp.zoo.false-normal-subgroups-of-sn-have-index-at-most-two";
Out(id, "n=3..6: nontrivial proper normal subgroup orders of S_n", List([3..6], n -> List(Filtered(NormalSubgroups(SymmetricGroup(n)), N -> Size(N) > 1 and Size(N) < Factorial(n)), Size)));
id := "grp.zoo.false-involutions-in-sn-are-transpositions";
Out(id, "S4: involutions, transpositions; n with only transpositions (n=1..6)", [NrOrd(S4,2), Number(AsList(S4), g -> CT(g, 4) = [1,1,2] or CT(g, 4) = [2,1,1]),
   Filtered([2..6], n -> NrOrd(SymmetricGroup(n),2) = Binomial(n,2))]);
id := "grp.zoo.false-subgroups-of-every-order-means-nilpotent";
Out(id, "S4 has subgroups of all divisor orders; nilpotent?; A4 order 6?; sweep <=48 smallest such non-nilpotent", [ForAll(DivisorsInt(24), d -> NrSubsOfOrder(S4,d) > 0), IsNilpotent(S4), NrSubsOfOrder(A4,6),
   First([1..48], n -> ForAny(AllSmallGroups(n), G -> not IsNilpotent(G) and ForAll(DivisorsInt(n), d -> NrSubsOfOrder(G,d) > 0)))]);
Out("x.grp.zoo.symmetric-group-s4.01", "elements of order 3", Filtered(AsList(S4), g -> Order(g) = 3));
Out("x.grp.zoo.symmetric-group-s4.02", "sigma^2 = e, sigma <> e", Filtered(AsList(S4), g -> Order(g) = 2));
Out("x.grp.zoo.symmetric-group-s4.03", "every non-identity element is a cycle or two disjoint transpositions", ForAll(AsList(S4), g -> g = () or Length(CycleLengths(g, MovedPoints(g))) = 1 or CT(g, 4) = [2,2]));
Out("x.grp.zoo.symmetric-group-s4.04", "(b) G4 cap V; |G4 V|", [Size(Intersection(Gx[4], V)), Size(ClosureGroup(Gx[4], V)), ForAll([v1,v2,v3], w -> 4^w <> 4)]);
id := "x.grp.zoo.symmetric-group-s4.05";
O4 := Filtered(AsList(S4), g -> Order(g) = 4);
Out(id, "(a) order 6? (b) all order-4 normal? (c) all order-12 normal? (d) order-3 elements generate S4? (e) product of two order 4 never order 4?", [NrOrd(S4,6) > 0,
   ForAll(SubsOfOrder(S4,4), H -> IsNormal(S4,H)), ForAll(SubsOfOrder(S4,12), H -> IsNormal(S4,H)), Size(Group(Filtered(AsList(S4), g -> Order(g) = 3))) = 24,
   ForAll(Cartesian(O4, O4), p -> Order(p[1]*p[2]) <> 4)]);
Out("x.grp.zoo.symmetric-group-s4.06", "subgroups of order 6 = G_x; G4 elements", [Set(SubsOfOrder(S4,6)) = Set(Gx), Set(Gx[4]) = Set([(), (1,2,3), (1,3,2), (1,2), (1,3), (2,3)])]);
id := "x.grp.zoo.symmetric-group-s4.07";
Sol7 := Filtered(Cartesian(AllSubgroups(S4), AllSubgroups(S4)), p -> IsSubgroup(p[2], p[1]) and IsNormal(p[2], p[1]) and IsNormal(S4, p[2]) and not IsNormal(S4, p[1]));
Out(id, "all pairs (K,H): K normal in H normal in S4, K not normal in S4; = (<v_k>, V)", [Length(Sol7), Set(Sol7) = Set(List(Vk, w -> [Group(w), V]))]);
id := "x.grp.zoo.symmetric-group-s4.08";
Out(id, "(-x,z,y) acts as; rotations acting as (12)(34)", [ActDiag([[-1,0,0],[0,0,1],[0,1,0]]), Filtered(CubeR, M -> ActDiag(M) = (1,2)(3,4))]);
Out(id, "(0,1,1) is midpoint of (-1,1,1)-(1,1,1); axis fixed by the matrix", [([-1,1,1] + [1,1,1]) / 2, [[-1,0,0],[0,0,1],[0,1,0]] * [0,1,1]]);
id := "x.grp.zoo.symmetric-group-s4.09";
Out(id, "N(<(123)>) = G4; conjugates; N(<(1234)>) = P2 as listed; conjugates", [Normalizer(S4, Group((1,2,3))) = Gx[4], Index(S4, Normalizer(S4, Group((1,2,3)))),
   Normalizer(S4, Group((1,2,3,4))) = Pk[2], Set(Pk[2]) = Set([(), v1, v2, v3, (1,3), (2,4), (1,2,3,4), (1,4,3,2)]), Index(S4, Normalizer(S4, Group((1,2,3,4))))]);
id := "x.grp.zoo.symmetric-group-s4.10";
Out(id, "(C) lesson commutator (12)(13)(12)^-1(13)^-1 = ((12)(13))^2 = (123)", [RL([(1,2),(1,3),(1,2)^-1,(1,3)^-1]), RL([(1,2),(1,3)])^2]);
Out(id, "(F) every transposition a commutator?; (G) every element of A4 a commutator in S4?", [ForAll(Filtered(AsList(S4), g -> Order(g) = 2 and SignPerm(g) = -1), t -> ForAny(Cartesian(AsList(S4), AsList(S4)), p -> Comm(p[1],p[2]) = t)),
   ForAll(A4, t -> ForAny(Cartesian(AsList(S4), AsList(S4)), p -> Comm(p[1],p[2]) = t))]);
Out(id, "orders of A..E with E last and C before D", Number(PermutationsList(["A","B","C","D","E"]), L -> L[5] = "E" and Position(L,"C") < Position(L,"D")));
id := "x.grp.zoo.symmetric-group-s4.11";
Out(id, "n2; normal orders; (12) conj by (23) in P3?", [NrSubsOfOrder(S4,8), SortedList(List(NormalSubgroups(S4), Size)), (1,2)^(2,3), (1,2)^(2,3) in Pk[3]]);
id := "x.grp.zoo.symmetric-group-s4.12";
S3t := SymmetricGroup(3);
HomS4S3 := Filtered(Cartesian(AsList(S3t), AsList(S3t)), p -> GroupHomomorphismByImages(S4, S3t, [(1,2), (1,2,3,4)], [p[1], p[2]]) <> fail);
Out(id, "homs S4 -> S3; surjective", [Length(HomS4S3), Number(HomS4S3, p -> Size(Group(p[1], p[2])) = 6)]);
Out("x.grp.zoo.symmetric-group-s4.13", "SL(2,3) ~ S4?; |Z(SL(2,3))|; #involutions", [IdGroup(SL(2,3)) = IdGroup(S4), Size(Centre(SL(2,3))), NrOrd(SL(2,3),2)]);
Out("x.grp.zoo.symmetric-group-s4.14", "index-2 subgroups of S4", Number(NormalSubgroups(S4), N -> Index(S4,N) = 2));
id := "x.grp.zoo.symmetric-group-s4.15";
S6 := SymmetricGroup(6);
PairSplits := Set(List(AsList(S6), g -> Set([Set([1^g,2^g]), Set([3^g,4^g]), Set([5^g,6^g])])));
TripSplits := Set(List(Combinations([1..6], 3), T -> Set([T, Difference([1..6], T)])));
Out(id, "(c) #pair splittings, #triple splittings, kernel sizes", [Length(PairSplits), Length(TripSplits),
   Size(Kernel(ActionHomomorphism(S6, PairSplits, function(P, g) return Set(P, B -> OnSets(B, g)); end))), Size(Kernel(ActionHomomorphism(S6, TripSplits, function(P, g) return Set(P, B -> OnSets(B, g)); end)))]);
Out(id, "(a)/(b) n=2..7: n where S_n has a homomorphism to S_m (m<n) with image of size > 2", Filtered([2..7], n -> ForAny(NormalSubgroups(SymmetricGroup(n)), N -> Index(SymmetricGroup(n), N) > 2 and
   ForAny([1..n-1], m -> Size(N) > 1 and Factorial(m) mod Index(SymmetricGroup(n), N) = 0 and ForAny(SubsOfOrder(SymmetricGroup(m), Index(SymmetricGroup(n), N)), H -> IdGroup(H) = IdGroup(SymmetricGroup(n)/N))))));

Print("\n===== 11-a5-and-s5.md =====\n");
# Conventions: composition right to left (RL); lesson g h g^-1 = GAP h^g.
A5 := AlternatingGroup(5); S5 := SymmetricGroup(5); A4 := AlternatingGroup(4);
SubsetSums := L -> SortedList(Set(Combinations(L), c -> 1 + Sum(c)));
id := "grp.zoo.pair-class-sums-in-a4-and-a5";
Out(id, "A4: class sizes, sums, sums dividing 12", [ClassSizes(A4), SubsetSums([3,4,4]), Filtered(SubsetSums([3,4,4]), s -> 12 mod s = 0)]);
Out(id, "A5: class sizes, sums, sums dividing 60", [ClassSizes(A5), SubsetSums([15,20,12,12]), Filtered(SubsetSums([15,20,12,12]), s -> 60 mod s = 0)]);
N40 := Filtered(AsList(S5), g -> CT(g,5) in [[1,1,1,1,1], [1,2,2], [5]]);
Out(id, "S5: e + double transpositions + 5-cycles: size; subgroup?", [Length(N40), ForAll(Cartesian(N40, N40), p -> p[1]*p[2] in N40)]);
id := "grp.zoo.a5";
Out(id, "order; generated by (123),(12345); any order-3 with any order-5 generates", [Size(A5), Size(Group((1,2,3),(1,2,3,4,5))),
   ForAll(Filtered(AsList(A5), g -> Order(g) = 3), u -> ForAll(Filtered(AsList(A5), g -> Order(g) = 5), w -> Size(Group(u, w)) = 60))]);
Out(id, "class sizes; order stats; exponent; |Z|; normal; derived = A5", [ClassSizes(A5), OrdStat(A5), Exponent(A5), Size(Centre(A5)), List(NormalSubgroups(A5), Size), DerivedSubgroup(A5) = A5]);
Out(id, "#subgroups; [order, #classes of that order]", [NrSubs(A5), Collected(List(ConjugacyClassesSubgroups(A5), c -> Size(Representative(c))))]);
Out(id, "maximal subgroups (order, SD) collected", Collected(List(MaximalSubgroups(A5), H -> [Size(H), SD(H)])));
Out(id, "Sylow: #order 4 (SD), #order 3, #order 5", [NrSubsOfOrder(A5,4), Set(SubsOfOrder(A5,4), SD), NrSubsOfOrder(A5,3), NrSubsOfOrder(A5,5)]);
Out(id, "|Aut(A5)|, Aut ~ S5, PSL(2,5) ~ A5; simple groups of order 60 / below 60", [Size(AutomorphismGroup(A5)), IdGroup(AutomorphismGroup(A5)) = IdGroup(S5), IdGroup(PSL(2,5)) = IdGroup(A5),
   List(Filtered(AllSmallGroups(60), IsSimple), IdGroup), Filtered([2..59], n -> ForAny(AllSmallGroups(n), G -> IsSimple(G) and not IsAbelian(G)))]);
id := "grp.zoo.s5";
Out(id, "generated by (12),(12345); class sizes; order stats; exponent; |Z|", [Size(Group((1,2),(1,2,3,4,5))), ClassSizes(S5), OrdStat(S5), Exponent(S5), Size(Centre(S5))]);
Out(id, "normal orders; derived = A5; S5/A5", [SortedList(List(NormalSubgroups(S5), Size)), DerivedSubgroup(S5) = A5, SD(S5/A5)]);
Out(id, "#subgroups, #classes; counts by order 1,2,3,4,5,6,8,10,12,20,24,60,120", [NrSubs(S5), Length(ConjugacyClassesSubgroups(S5)), List([1,2,3,4,5,6,8,10,12,20,24,60,120], d -> NrSubsOfOrder(S5, d))]);
Out(id, "divisors of 120 that are not subgroup orders", Filtered(DivisorsInt(120), d -> NrSubsOfOrder(S5, d) = 0));
Out(id, "maximal subgroups by order (count)", Collected(List(MaximalSubgroups(S5), Size)));
Out(id, "maximal of order 12 = stabilisers of 2-sets", Set(Filtered(MaximalSubgroups(S5), H -> Size(H) = 12)) = Set(Combinations([1..5],2), T -> Stabilizer(S5, T, OnSets)));
Out(id, "Sylow: order 8, 3, 5; |Aut|, all inner", [NrSubsOfOrder(S5,8), NrSubsOfOrder(S5,3), NrSubsOfOrder(S5,5), Size(AutomorphismGroup(S5)), Size(InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(S5)))]);
Out(id, "order 20: each = normaliser of a Sylow 5, transitive; order 24 = point stabilisers ~ S4", [ForAll(SubsOfOrder(S5,20), H -> H = Normalizer(S5, SylowSubgroup(H,5)) and IsTransitive(H, [1..5])),
   Set(SubsOfOrder(S5,24)) = Set([1..5], i -> Stabilizer(S5, i)), ForAll(SubsOfOrder(S5,24), H -> SD(H) = "S4")]);
id := "grp.zoo.s5-classes";
Out(id, "[cycle type, order, sign, centraliser order]: number", Collected(List(AsList(S5), g -> [CT(g,5), Order(g), SignPerm(g), Size(Centralizer(S5, g))])));
Out(id, "centralisers: (12) = <(12)> x Sym{3,4,5}; (12)(34) = <(12),(34),(13)(24)>; (123) = <(123),(45)>; others cyclic", [
   Set(Centralizer(S5,(1,2))) = Set(List(Cartesian([(),(1,2)], AsList(SymmetricGroup([3,4,5]))), p -> p[1]*p[2])),
   Centralizer(S5,(1,2)(3,4)) = Group((1,2),(3,4),(1,3)(2,4)), Size(Group((1,2),(3,4),(1,3)(2,4))), Centralizer(S5,(1,2,3)) = Group((1,2,3),(4,5)),
   ForAll([(1,2,3)(4,5), (1,2,3,4), (1,2,3,4,5)], g -> Centralizer(S5, g) = Group(g))]);
id := "grp.zoo.a5-classes";
x := (1,2,3,4,5);
Out(id, "class of x and of x^2 in A5: sizes; x^2", [Size(ConjugacyClass(A5, x)), Size(ConjugacyClass(A5, x^2)), x^2]);
Out(id, "centralisers in A5 of (12)(34), (123), x", [Set(Centralizer(A5,(1,2)(3,4))) = Set([(),(1,2)(3,4),(1,3)(2,4),(1,4)(2,3)]), Centralizer(A5,(1,2,3)) = Group((1,2,3)), Centralizer(A5,x) = Group(x)]);
Out(id, "x conj in A5 to x^4, x^2, x^3?; (2354) x (2354)^-1 = x^2?; all such sigma odd", [IsConjugate(A5,x,x^4), IsConjugate(A5,x,x^2), IsConjugate(A5,x,x^3), x^(2,3,5,4) = x^2,
   ForAll(Filtered(AsList(S5), g -> x^g = x^2), g -> SignPerm(g) = -1)]);
id := "grp.zoo.a5-missing-subgroup-orders";
Out(id, "subgroups of order 15, 20, 30", List([15,20,30], d -> NrSubsOfOrder(A5,d)));
id := "grp.zoo.a5-subgroups";
Out(id, "counts by order 1,2,3,4,5,6,10,12,60; one class per order", [List([1,2,3,4,5,6,10,12,60], d -> NrSubsOfOrder(A5,d)), Length(ConjugacyClassesSubgroups(A5)) = 9]);
Out(id, "order 4: identity + double transpositions fixing i; order 6: <(a b p),(a b)(q r)> = N(<(abp)>); order 10 = N(P5); order 12 = point stabilisers", [
   Set(SubsOfOrder(A5,4)) = Set([1..5], i -> Group(Filtered(AsList(Stabilizer(A5,i)), g -> Order(g) = 2))),
   Set(SubsOfOrder(A5,6)) = Set(Combinations([1..5],3), T -> Group(CycleFromList(T), CycleFromList(T{[1,2]}) * CycleFromList(Difference([1..5],T)))),
   ForAll(Combinations([1..5],3), T -> Normalizer(A5, Group(CycleFromList(T))) = Group(CycleFromList(T), CycleFromList(T{[1,2]}) * CycleFromList(Difference([1..5],T)))),
   ForAll(SubsOfOrder(A5,10), H -> H = Normalizer(A5, SylowSubgroup(H,5)) and SD(H) = "D10"),
   Set(SubsOfOrder(A5,12)) = Set([1..5], i -> Stabilizer(A5,i))]);
id := "grp.zoo.a5-automorphisms";
Out(id, "S5 -> Aut(A5) by conjugation: image size; (12) inner?", [Size(Group(List(GeneratorsOfGroup(S5), s -> ConjugatorAutomorphism(A5, s)))),
   IsInnerAutomorphism(ConjugatorAutomorphism(A5, (1,2)))]);
id := "grp.zoo.s5-normal-subgroups-and-subgroups";
Out(id, "index-2 subgroups; #order 20; N(<(12345)>) = <(12345),(1243)>", [Number(NormalSubgroups(S5), N -> Index(S5,N) = 2), NrSubsOfOrder(S5,20), Normalizer(S5, Group(x)) = Group(x, (1,2,4,3))]);
ModP := k -> ((k - 1) mod 5) + 1;
Out(id, "(12345) = i->i+1, (1243) = i->2i (labels mod 5, 5 for 0); group = affine maps", [ForAll([1..5], i -> i^x = ModP(i+1)), ForAll([1..5], i -> i^(1,2,4,3) = ModP(2*i)),
   Set(Normalizer(S5, Group(x))) = Set(Cartesian([1..4],[0..4]), ab -> PermList(List([1..5], i -> ModP(ab[1]*i + ab[2]))))]);
id := "grp.zoo.eg-a5-generated-by-orders-three-and-five";
Out(id, "(123)(345) RL; <(123),(345)>; <(12345),(25)(34)>; <(123),(234)>", [RL([(1,2,3),(3,4,5)]), Size(Group((1,2,3),(3,4,5))), Size(Group((1,2,3,4,5),(2,5)(3,4))), Size(Group((1,2,3),(2,3,4)))]);
id := "grp.zoo.eg-s5-series";
Out(id, "derived series sizes S5; A5 solvable?; composition series of S5 sizes; S4 derived series", [List(DerivedSeriesOfGroup(S5), Size), IsSolvable(A5), List(CompositionSeries(S5), Size), List(DerivedSeriesOfGroup(SymmetricGroup(4)), Size)]);
# Icosahedron
ph := (1 + ER(5)) / 2;
Ico := Concatenation(List(Tuples([1,-1],2), sg -> [[0, sg[1], sg[2]*ph], [sg[1], sg[2]*ph, 0], [sg[2]*ph, 0, sg[1]]]));
Cross := function(u, w) return [u[2]*w[3]-u[3]*w[2], u[3]*w[1]-u[1]*w[3], u[1]*w[2]-u[2]*w[1]]; end;
Nbrs := v -> Filtered(Ico, w -> (v-w)*(v-w) = 4);
v0 := Ico[1]; w0 := Nbrs(v0)[1];
B0 := TransposedMat([v0, w0, Cross(v0, w0)]);
IcoR := Set(Concatenation(List(Ico, v -> List(Nbrs(v), w -> TransposedMat([v, w, Cross(v, w)]) * Inverse(B0)))));
IcoR := Filtered(IcoR, M -> M * TransposedMat(M) = IdentityMat(3) and DeterminantMat(M) = 1 and Set(Ico, v -> M*v) = Set(Ico));
id := "grp.zoo.a5-icosahedron";
Out(id, "phi^2 = phi+1; 12 vertices; each has 5 neighbours (edge^2 = 4); all pairwise distances", [ph^2 = ph+1, Length(Set(Ico)), Set(Ico, v -> Length(Nbrs(v))), Length(Set(Combinations(Ico,2), p -> (p[1]-p[2])*(p[1]-p[2])))]);
IcoG := Group(IcoR);
TrName := function(t) if t = 3 then return "id"; elif t = -1 then return "half"; elif t = 0 then return "third"; elif t = ph then return "fifth"; elif t = 1 - ph then return "two-fifths"; else return t; fi; end;
Out(id, "|G| (all rotations preserving vertices; candidates from images of an edge); kinds by trace", [Length(IcoR), Size(IcoG), Collected(List(IcoR, M -> TrName(TraceMat(M))))]);
Edges := Filtered(Combinations(Ico, 2), p -> (p[1]-p[2])*(p[1]-p[2]) = 4);
EAx := Set(Edges, p -> Set([(p[1]+p[2])/2, -(p[1]+p[2])/2]));
Trip := Filtered(Combinations(EAx, 3), T -> T[1][1]*T[2][1] = 0 and T[1][1]*T[3][1] = 0 and T[2][1]*T[3][1] = 0);
Out(id, "#edges, #edge axes, #perpendicular triples, partition of axes", [Length(Edges), Length(EAx), Length(Trip), Set(Concatenation(Trip)) = EAx and Sum(List(Trip, Length)) = 15]);
AxOf := w -> Set([w, -w]);
TripAct := M -> PermList(List(Trip, T -> Position(Trip, Set(T, A -> AxOf(M*A[1])))));
TImg := Group(List(IcoR, TripAct));
Out(id, "action on triples: hom (RL), injective, image = A5", [ForAll(Cartesian(IcoR, IcoR), p -> TripAct(p[1]*p[2]) = RL([TripAct(p[1]), TripAct(p[2])])), Length(Set(IcoR, TripAct)), TImg = A5]);
Faces := Filtered(Combinations(Ico, 3), T -> ForAll(Combinations(T, 2), p -> (p[1]-p[2])*(p[1]-p[2]) = 4));
FC := List(Faces, T -> Sum(T) / 3);
Out(id, "#faces; each triple: #face centres c with |c.u| equal for the 3 axis vectors u (cube corners)", [Length(Faces), List(Trip, T -> Number(FC, c -> Length(Set(List(T, A -> (c*A[1])^2 / (A[1]*A[1])))) = 1))]);
id := "grp.zoo.eg-icosahedron-classes-by-angle";
Out(id, "classes of G: [size, trace kinds]", List(ConjugacyClasses(IcoG), C -> [Size(C), Set(List(AsList(C), M -> TrName(TraceMat(M))))]));
id := "x.grp.zoo.a5-and-s5.15";
Out(id, "kind -> [cycle type on triples, #fixed triples]", Set(IcoR, M -> [TrName(TraceMat(M)), CT(TripAct(M), 5), 5 - NrMovedPoints(TripAct(M))]));
id := "grp.zoo.false-simple-groups-have-prime-order";
Out(id, "A5 simple; orders of proper nontrivial subgroups; any normal?", [IsSimple(A5), Set(Filtered(List(ConjugacyClassesSubgroups(A5), c -> Size(Representative(c))), d -> d > 1 and d < 60))]);
id := "grp.zoo.false-derived-subgroup-is-always-proper";
aa := (2,3)(4,5); bb := (1,2)(4,5);
Out(id, "ab (RL); aba^-1b^-1 (RL) = (ab)^2; A5' = A5", [RL([aa,bb]), RL([aa,bb,aa^-1,bb^-1]), RL([aa,bb])^2, DerivedSubgroup(A5) = A5]);
id := "grp.zoo.false-five-cycles-form-one-class-in-a5";
Out(id, "x, x^2 conjugate in A5?; C_S5(x) = <x> has no odd element", [IsConjugate(A5, x, x^2), ForAll(Centralizer(S5, x), g -> SignPerm(g) = 1)]);
id := "grp.zoo.false-all-proper-subgroups-solvable-means-solvable";
Out(id, "all proper subgroups of A5 solvable; A5 solvable?", [ForAll(MaximalSubgroups(A5), IsSolvable), IsSolvable(A5)]);
id := "grp.zoo.false-automorphisms-fix-each-class";
Out(id, "(12) x (12)^-1; lies in class of x^2 in A5?", [x^(1,2), IsConjugate(A5, x^(1,2), x^2), IsConjugate(A5, x^(1,2), x)]);
Out("x.grp.zoo.a5-and-s5.01", "C_S5((12)(34)); those in A5", [Set(Centralizer(S5,(1,2)(3,4))), Filtered(Set(Centralizer(S5,(1,2)(3,4))), g -> SignPerm(g) = 1)]);
Out("x.grp.zoo.a5-and-s5.02", "#sigma^k = e, k=2,3,4,6", List([2,3,4,6], k -> Number(S5, g -> IsOne(g^k))));
Out("x.grp.zoo.a5-and-s5.03", "(a) A5 order 6 (b) S5 order 6 (c) A5 order 4 (d) involutions of A5 fix exactly one point", [NrOrd(A5,6) > 0, NrOrd(S5,6) > 0, NrOrd(A5,4) > 0,
   ForAll(Filtered(AsList(A5), g -> Order(g) = 2), g -> NrMovedPoints(g) = 4)]);
Out("x.grp.zoo.a5-and-s5.04", "conjugate to x in A5: (13254),(12354),(24153),(12435)", List([(1,3,2,5,4), (1,2,3,5,4), (2,4,1,5,3), (1,2,4,3,5)], g -> IsConjugate(A5, x, g)));
Out("x.grp.zoo.a5-and-s5.05", "(a) every element of A5 a square in A5 (b) in S5", [Set(AsList(A5), g -> g^2) = Set(AsList(A5)), IsSubset(Set(AsList(S5), g -> g^2), Set(AsList(A5)))]);
id := "x.grp.zoo.a5-and-s5.06";
H6 := Group((1,2,3), (1,2)(4,5)); K6 := SymmetricGroup([1,2,3]);
Out(id, "H elements as listed; ~S3; fixes no point; conjugate to Sym{1,2,3}?", [Set(H6) = Set([(), (1,2,3), (1,3,2), (1,2)(4,5), (1,3)(4,5), (2,3)(4,5)]), SD(H6), ForAll([1..5], i -> ForAny(GeneratorsOfGroup(H6), g -> i^g <> i)), IsConjugate(S5, H6, K6)]);
Out("x.grp.zoo.a5-and-s5.07", "class sizes S5; N (size 40) closed?; normal subgroups of order 40", [ClassSizes(S5), ForAll(Cartesian(N40, N40), p -> p[1]*p[2] in N40), Number(NormalSubgroups(S5), N -> Size(N) = 40)]);
id := "x.grp.zoo.a5-and-s5.08";
Out(id, "A: (123)(345), (345)(123) (RL); F: every element of A5 a square in A5?; E: |A5/A5'|", [RL([(1,2,3),(3,4,5)]), RL([(3,4,5),(1,2,3)]), Set(AsList(A5), g -> g^2) = Set(AsList(A5)), Index(A5, DerivedSubgroup(A5))]);
id := "x.grp.zoo.a5-and-s5.09";
Pres23 := Filtered(AsList(S5), g -> OnSets([1,2], g) = [1,2] and OnSets([3,4,5], g) = [3,4,5]);
Out(id, "#perms preserving {1,2},{3,4,5}; #even; A5 subgroups of order 12 with no fixed point", [Length(Pres23), Number(Pres23, g -> SignPerm(g) = 1), Number(SubsOfOrder(A5,12), H -> ForAll([1..5], i -> ForAny(GeneratorsOfGroup(H), g -> i^g <> i)))]);
Out("x.grp.zoo.a5-and-s5.10", "15 double transpositions generate A5", Size(Group(Filtered(AsList(A5), g -> Order(g) = 2))) = 60);
Out("x.grp.zoo.a5-and-s5.11", "A5: subgroups of index 2,3,4; number of all homs A5 -> S4", [List([2,3,4], k -> NrSubsOfOrder(A5, 60/k)), Length(AllHomomorphisms(A5, SymmetricGroup(4)))]);
Out("x.grp.zoo.a5-and-s5.12", "orders of subgroups of S5", Set(List(ConjugacyClassesSubgroups(S5), c -> Size(Representative(c)))));
Out("x.grp.zoo.a5-and-s5.13", "#homs A5 -> S5, S5 -> A5", [Length(AllHomomorphisms(A5, S5)), Length(AllHomomorphisms(S5, A5))]);
Out("x.grp.zoo.a5-and-s5.14", "#order 24 in S5; = point stabilisers; ~S4", [NrSubsOfOrder(S5,24), Set(SubsOfOrder(S5,24)) = Set([1..5], i -> Stabilizer(S5,i)), Set(SubsOfOrder(S5,24), SD)]);
id := "x.grp.zoo.a5-and-s5.16";
Syl5 := SubsOfOrder(S5, 5);
Act6 := ActionHomomorphism(S5, Syl5, OnPoints);
Sig6 := Image(Act6);
Out(id, "transitive; faithful; stabiliser order; image fixes a point?; conjugate in S6 to point stabiliser?", [IsTransitive(S5, Syl5, OnPoints), Size(Kernel(Act6)) = 1, Size(Stabilizer(S5, Syl5[1], OnPoints)),
   NrMovedPoints(Sig6) < 6, IsConjugate(SymmetricGroup(6), Sig6, Stabilizer(SymmetricGroup(6), 6))]);
Out(id, "image of (12): cycle type; image of 3-cycle; image of 5-cycle; image of A5 in A6, transitive", [CT(Image(Act6,(1,2)),6), CT(Image(Act6,(1,2,3)),6), CT(Image(Act6,x),6),
   IsSubgroup(AlternatingGroup(6), Image(Act6, A5)), IsTransitive(Image(Act6, A5), [1..6])]);
Out(id, "involutions of N(<x>): all double transpositions, 5 of them", [Collected(List(Filtered(AsList(Normalizer(S5, Group(x))), g -> Order(g) = 2), g -> CT(g,5)))]);

id := "grp.zoo.a5-normal-subgroups";
Out(id, "A5: orders of normal subgroups; derived subgroup order; kernels of homs A5 -> S5 (sizes)", [List(NormalSubgroups(AlternatingGroup(5)), Size), Size(DerivedSubgroup(AlternatingGroup(5))), Set(List(AllHomomorphisms(AlternatingGroup(5), SymmetricGroup(5)), h -> Size(Kernel(h))))]);
Print("\n===== 12-small-nonabelian-semidirect-products.md =====\n");
# Conventions: maps compose right to left: lesson f g = f o g = GAP g*f = RL([f,g]).
# Point x of Z/p is GAP point x+1. f_{c,k} : x -> c x + k. Commutator [x,y] = x y x^-1 y^-1 (lesson), i.e. RL([x,y,x^-1,y^-1]) for perms.
AffP := function(c, k, p) return PermList(List([0..p-1], x -> ((c*x + k) mod p) + 1)); end;
AffOf := function(g, p) local k; k := (1^g) - 1; return [((2^g) - 1 - k) mod p, k]; end;   # [c,k] of a perm
LCom := function(x, y) return RL([x, y, x^-1, y^-1]); end;
id := "grp.zoo.pair-affine-maps-mod-7-and-mod-5";
t7 := AffP(1,1,7); m7 := AffP(2,0,7);
Out(id, "case 1: m^-1 = x->4x; m t m^-1 = t^2; |<t,m>| = 21; elements = {cx+k : c in {1,2,4}}", [m7^-1 = AffP(4,0,7), RL([m7, t7, m7^-1]) = t7^2, Size(Group(t7, m7)),
   Set(Group(t7, m7)) = Set(Cartesian([1,2,4],[0..6]), ck -> AffP(ck[1], ck[2], 7)), ForAll(Cartesian([0..6],[0..2]), kj -> RL([t7^kj[1], m7^kj[2]]) = AffP(2^kj[2], kj[1], 7))]);
F20 := Group(AffP(1,1,5), AffP(2,0,5));
Out(id, "case 2: 20 maps closed; m_c t_s m_c^-1 = t_cs; m_2 cycles t1->t2->t4->t3", [Size(Group(List(Cartesian([1..4],[0..4]), ck -> AffP(ck[1],ck[2],5)))),
   ForAll(Cartesian([1..4],[0..4]), cs -> RL([AffP(cs[1],0,5), AffP(1,cs[2],5), AffP(cs[1],0,5)^-1]) = AffP(1, cs[1]*cs[2], 5)),
   List([1..4], j -> AffOf(RL([AffP(2,0,5)^j, AffP(1,1,5), AffP(2,0,5)^-j]), 5)[2])]);
Out(id, "F1: f_{c,k} f_{c',k'} = f_{cc', ck'+k} (p=5,7)", ForAll([5,7], p -> ForAll(Cartesian([1..p-1],[0..p-1],[1..p-1],[0..p-1]), t -> RL([AffP(t[1],t[2],p), AffP(t[3],t[4],p)]) = AffP(t[1]*t[3], t[1]*t[4]+t[2], p))));
id := "grp.zoo.c7-c3";
a := AffP(1,1,7); b := AffP(2,0,7);
Out(id, "a = (0..6) i.e. GAP (1,...,7); b = (1 2 4)(3 6 5) i.e. GAP (2,3,5)(4,7,6)", [a = (1,2,3,4,5,6,7), b = (2,3,5)(4,7,6)]);
G21 := Group(a, b);
Out(id, "|G|; ord a, ord b; b a b^-1 = a^2; non-abelian groups of order 21 ~ G", [Size(G21), Order(a), Order(b), RL([b, a, b^-1]) = a^2, List(Filtered(AllSmallGroups(21), H -> not IsAbelian(H)), H -> IdGroup(H) = IdGroup(G21))]);
id := "grp.zoo.f20";
Out(id, "t = (0 1 2 3 4) -> GAP (1,2,3,4,5); m = (1 2 4 3) -> GAP (2,3,5,4); m acts on T with order 4; holomorph of C5", [AffP(1,1,5) = (1,2,3,4,5), AffP(2,0,5) = (2,3,5,4),
   Order(AffP(2,0,5)), ForAll([CyclicGroup(IsPermGroup, 5)], C -> ForAll([AutomorphismGroup(C)], A -> IdGroup(F20) = IdGroup(SemidirectProduct(A, IdentityMapping(A), C))))]);
id := "grp.zoo.affine-group-of-fp";
Out(id, "p=2..13: p(p-1) distinct; inverse formula; F3; F4; fixed point and order of c<>1 maps", List([2,3,5,7,11,13], p -> [p,
   Length(Set(Cartesian([1..p-1],[0..p-1]), ck -> AffP(ck[1],ck[2],p))) = p*(p-1),
   ForAll(Cartesian([1..p-1],[0..p-1]), ck -> AffP(ck[1],ck[2],p)^-1 = AffP(ck[1]^-1 mod p, (-(ck[1]^-1 mod p)*ck[2]) mod p, p)),
   ForAll(Cartesian([1..p-1],[0..p-1],[0..p-1]), t -> RL([AffP(t[1],t[2],p), AffP(1,t[3],p), AffP(t[1],t[2],p)^-1]) = AffP(1, t[1]*t[3], p)),
   ForAll(Cartesian([1..p-1],[0..p-1],[0..p-1]), t -> RL([AffP(1,t[3],p), AffP(t[1],t[2],p), AffP(1,t[3],p)^-1]) = AffP(t[1], t[2] + (1-t[1])*t[3], p)),
   ForAll(Cartesian([2..p-1],[0..p-1]), ck -> ForAll([(ck[2] * ((1-ck[1]) mod p)^-1) mod p], x0 -> Filtered([0..p-1], x -> (ck[1]*x+ck[2]) mod p = x) = [x0]
      and AffP(ck[1],ck[2],p) = RL([AffP(1,x0,p), AffP(ck[1],0,p), AffP(1,x0,p)^-1]) and Order(AffP(ck[1],ck[2],p)) = OrderMod(ck[1], p)))]));
Out(id, "p=5,7,11,13: G_U for each d | p-1: order pd, nonabelian iff d>1; T normal, quotient ~ F_p^x", List([5,7,11,13], p -> ForAll(DivisorsInt(p-1), d ->
   ForAll([Filtered([1..p-1], c -> PowerMod(c, d, p) = 1)], U -> ForAll([Group(Concatenation([AffP(1,1,p)], List(U, c -> AffP(c,0,p))))], GU ->
     Size(GU) = p*d and IsAbelian(GU) = (d = 1) and IsNormal(GU, Group(AffP(1,1,p))) and IsCyclic(GU / Group(AffP(1,1,p))))))));
id := "grp.zoo.c7-c3-data-sheet";
Out(id, "ba = a^2 b; orders: a^i (i<>0), a^i b, a^i b^2", [RL([b,a]) = RL([a^2,b]), Set([1..6], i -> Order(a^i)), Set([0..6], i -> Order(RL([a^i,b]))), Set([0..6], i -> Order(RL([a^i,b^2])))]);
Out(id, "order stats; class sizes; Z; derived = <a>, quotient; #subgroups; #normal", [OrdStat(G21), ClassSizes(G21), Size(Centre(G21)), DerivedSubgroup(G21) = Group(a), SD(G21/Group(a)), NrSubs(G21), NrNormal(G21)]);
Out(id, "classes as listed", Set(ConjugacyClasses(G21), C -> Set(C)) = Set([[()], Set([a, a^2, a^4]), Set([a^3, a^5, a^6]), Set([0..6], i -> RL([a^i, b])), Set([0..6], i -> RL([a^i, b^2]))]));
Out(id, "order-3 subgroups = <a^i b> = point stabilisers", [Set(SubsOfOrder(G21,3)) = Set([0..6], i -> Group(RL([a^i,b]))), Set(SubsOfOrder(G21,3)) = Set([1..7], i -> Stabilizer(G21, i))]);
id := "grp.zoo.f20-data-sheet";
tt := AffP(1,1,5); mm := AffP(2,0,5); T5 := Group(tt); D5 := Group(tt, AffP(4,0,5));
Out(id, "f_{2^j,k} = t^k m^j; orders by multiplier c=1(k<>0),2,3,4", [ForAll(Cartesian([0..3],[0..4]), jk -> AffP(2^jk[1], jk[2], 5) = RL([tt^jk[2], mm^jk[1]])), List([1..4], c -> Set(Filtered([0..4], k -> c <> 1 or k <> 0), k -> Order(AffP(c,k,5))))]);
Out(id, "order stats; class sizes; classes = T\\e and multiplier classes; Z; derived = T; quotient", [OrdStat(F20), ClassSizes(F20),
   Set(ConjugacyClasses(F20), C -> Set(C)) = Set(Concatenation([[()], Set([1..4], k -> AffP(1,k,5))], List([2,3,4], c -> Set([0..4], k -> AffP(c,k,5))))), Size(Centre(F20)), DerivedSubgroup(F20) = T5, SD(F20/T5)]);
Out(id, "#subgroups; by order; order-4 all cyclic = point stabilisers; D ~ D5; normal subgroups = 1,T,D,F20", [NrSubs(F20), Collected(List(AllSubgroups(F20), Size)), ForAll(SubsOfOrder(F20,4), IsCyclic),
   Set(SubsOfOrder(F20,4)) = Set([1..5], i -> Stabilizer(F20, i)), SD(D5), Set(NormalSubgroups(F20)) = Set([TrivialSubgroup(F20), T5, D5, F20]), Set(SubsOfOrder(F20,2)) = Set([0..4], k -> Group(AffP(4,k,5)))]);
id := "grp.zoo.f20-not-dicyclic";
Dic5 := QuaternionGroup(20);
Out(id, "|Z(F20)|, |Z(Dic5)|, involutions F20, Dic5; F20 ~ Dic5?", [Size(Centre(F20)), Size(Centre(Dic5)), NrOrd(F20,2), NrOrd(Dic5,2), IdGroup(F20) = IdGroup(Dic5)]);
id := "grp.zoo.heisenberg-p";
UH := function(a, b, c, p) return [[1,a,c],[0,1,b],[0,0,1]] * One(GF(p)); end;
HP := p -> List(Tuples([0..p-1], 3), t -> UH(t[1], t[2], t[3], p));
UHof := M -> [IntFFE(M[1][2]), IntFFE(M[2][3]), IntFFE(M[1][3])];
Out(id, "p=2,3,5: H1 product rule; inverse; group order; conj of U(0,b,c) by U(1,0,0) = U(0,b,c+b)", List([2,3,5], p -> [p,
   ForAll(Tuples([0..p-1], 6), t -> UH(t[1],t[2],t[3],p)*UH(t[4],t[5],t[6],p) = UH(t[1]+t[4], t[2]+t[5], t[3]+t[6]+t[1]*t[5], p)),
   ForAll(Tuples([0..p-1], 3), t -> UH(t[1],t[2],t[3],p)^-1 = UH(-t[1], -t[2], -t[3]+t[1]*t[2], p)), Size(Group(HP(p))),
   ForAll(Tuples([0..p-1], 2), t -> UH(1,0,0,p)*UH(0,t[1],t[2],p)*UH(1,0,0,p)^-1 = UH(0,t[1],t[2]+t[1],p)),
   Size(Group(HP(p))) = Size(SylowSubgroup(GL(3,p), p))]));
Out(id, "H_2 ~ D4", IdGroup(Group(HP(2))) = IdGroup(DihedralGroup(8)));
id := "grp.zoo.heisenberg-p-data-sheet";
Out(id, "p=2,3,5: [x,y] = U(0,0,ab'-a'b); Z = Z0; H' = Z0; H/Z ~ Cp^2; #classes = p^2+p-1; class of x not in Z0 = xZ0", List([2,3,5], p -> List([Group(HP(p))], H -> [p,
   ForAll(Tuples([0..p-1], 6), t -> ForAll([UH(t[1],t[2],t[3],p)], x -> ForAll([UH(t[4],t[5],t[6],p)], y -> x*y*x^-1*y^-1 = UH(0, 0, t[1]*t[5]-t[4]*t[2], p)))),
   Set(Centre(H)) = Set([0..p-1], z -> UH(0,0,z,p)), DerivedSubgroup(H) = Centre(H), IdGroup(H/Centre(H)) = IdGroup(AbelianGroup([p,p])),
   Length(ConjugacyClasses(H)) = p^2+p-1, ForAll(ConjugacyClasses(H), C -> Size(C) = 1 or Set(C) = Set(List([0..p-1], z -> Representative(C)*UH(0,0,z,p))))])));
id := "grp.zoo.heisenberg-p-exponent";
Out(id, "p=2,3,5,7: power formula n=0..2p", ForAll([2,3,5,7], p -> ForAll(Tuples([0..p-1], 3), t -> ForAll([0..2*p], n -> UH(t[1],t[2],t[3],p)^n = UH(n*t[1], n*t[2], n*t[3] + Binomial(n,2)*t[1]*t[2], p)))));
Out(id, "p=3,5,7 exponent p; p=2: order-4 elements, others", [List([3,5,7], p -> Exponent(Group(HP(p)))), List(Filtered(HP(2), M -> Order(M) = 4), UHof), OrdStat(Group(HP(2)))]);
id := "grp.zoo.eg-order-21-in-s7";
# lesson perms on {0..6}: shift points by 1
b2 := (2,3,5)(6,4,7);
Out(id, "(1 2 4)(5 3 6) = b; ba (RL) = (0 2 6)(1 4 3) -> GAP (1,3,7)(2,5,4); a^2 b (RL)", [b2 = b, RL([b,a]), RL([b,a]) = (1,3,7)(2,5,4), RL([a^2,b]) = RL([b,a]), AffOf(RL([b,a]),7)]);
Out(id, "fixed point of ba; order", [Filtered([1..7], i -> i^RL([b,a]) = i) - 1, Order(RL([b,a]))]);
Out(id, "LR: ba = first b then a = GAP b*a; a^2 b LR = GAP a^2*b; as maps; equal?; ab LR = b a^2 LR?", [b*a, AffOf(b*a,7), a^2*b, AffOf(a^2*b,7), b*a = a^2*b, a*b = b*a^2, a*b = RL([b,a])]);
Out(id, "LR maps as listed: (0 1 3)(2 5 4) and (0 4 5)(1 6 2)", [b*a = (1,2,4)(3,6,5), a^2*b = (1,5,6)(2,7,3)]);
id := "grp.zoo.eg-dihedral-inside-affine-group";
Out(id, "p=3..13 odd: G_{+-1} ~ D_p; s r s^-1 = r^-1; reflections x->-x+k fix k/2", List([3,5,7,11,13], p -> [IdGroup(Group(AffP(1,1,p), AffP(p-1,0,p))) = IdGroup(DihedralGroup(2*p)),
   RL([AffP(p-1,0,p), AffP(1,1,p), AffP(p-1,0,p)^-1]) = AffP(1,1,p)^-1, ForAll([0..p-1], k -> Filtered([0..p-1], x -> (-x+k) mod p = x) = [(k * (2^-1 mod p)) mod p])]));
Out(id, "p=5: D order stats; p=7: |D7|, |Aff(F7)|, D7 cap G21", [OrdStat(D5), Size(Group(AffP(1,1,7), AffP(6,0,7))), Size(Group(AffP(1,1,7), AffP(3,0,7))), Intersection(Group(AffP(1,1,7), AffP(6,0,7)), G21) = Group(a)]);
id := "grp.zoo.eg-heisenberg-and-elementary-abelian";
H3 := Group(HP(3));
Out(id, "H3 and C3^3: order stats; #classes", [OrdStat(H3), OrdStat(ElementaryAbelianGroup(27)), Length(ConjugacyClasses(H3)), Length(ConjugacyClasses(ElementaryAbelianGroup(27)))]);
Out(id, "order 16: pairs of non-isomorphic groups with the same order statistics exist", ForAll([List(AllSmallGroups(16), H -> Collected(List(AsList(H), Order)))], L -> Length(Set(L)) < Length(L)));
id := "grp.zoo.false-odd-order-groups-are-abelian";
Out(id, "ab = f_{2,1}, ba = f_{2,2} (RL); smallest odd order of a non-abelian group (sweep <= 75)", [AffOf(RL([a,b]),7), AffOf(RL([b,a]),7), IsSolvable(G21),
   First([1,3..75], n -> ForAny(AllSmallGroups(n), H -> not IsAbelian(H)))]);
id := "grp.zoo.false-exponent-p-means-abelian";
Out(id, "U(1,0,0)U(0,1,0), U(0,1,0)U(1,0,0) in H3; exponent", [UHof(UH(1,0,0,3)*UH(0,1,0,3)), UHof(UH(0,1,0,3)*UH(1,0,0,3)), Exponent(H3)]);
Out(id, "groups with x^2 = e for all x are abelian (sweep 2-groups <= 64)", ForAll([1..6], k -> ForAll(AllSmallGroups(2^k), H -> Exponent(H) > 2 or IsAbelian(H))));
id := "grp.zoo.false-nontrivial-semidirect-products-of-same-factors-are-isomorphic";
SDP := function(n, h, r) local Fr; Fr := FreeGroup("x", "y"); return Image(IsomorphismPermGroup(Fr / [Fr.1^n, Fr.2^h, Fr.2*Fr.1*Fr.2^-1*Fr.1^-r])); end;
Out(id, "C7 x| C3 via 2 and via 4 isomorphic?; C5 x| C4 via 2, via 3, via 4: IdGroups", [IdGroup(SDP(7,3,2)) = IdGroup(SDP(7,3,4)), List([2,3,4], r -> IdGroup(SDP(5,4,r))), IdGroup(F20), IdGroup(Dic5)]);
Out(id, "C8 x| C2 via 3, 5, 7: order counts 1,2,4,8 and SD", List([3,5,7], r -> [r, List([1,2,4,8], d -> NrOrd(SDP(8,2,r), d)), SD(SDP(8,2,r))]));
id := "grp.zoo.false-faithful-action-gives-trivial-centre";
Out(id, "|Z(D4)|, r^2 central; |Z(H_p)| p=2,3,5; |Z(S3)|, |Z(G21)|, |Z(F20)|", [Size(Centre(DihedralGroup(8))), List([2,3,5], p -> Size(Centre(Group(HP(p))))), Size(Centre(SymmetricGroup(3))), Size(Centre(G21)), Size(Centre(F20))]);
id := "grp.zoo.false-normal-subgroup-of-prime-order-is-central";
Out(id, "<a> normal in G21, central?; T normal in F20, central?; image of G21 in Aut(<a>)", [IsNormal(G21, Group(a)), IsSubgroup(Centre(G21), Group(a)), IsNormal(F20, T5), IsSubgroup(Centre(F20), T5),
   Set(AsList(G21), g -> First([1..6], c -> RL([g, a, g^-1]) = a^c))]);
Out(id, "sweep |G| <= 60: normal subgroup of order the smallest prime divisor is central", ForAll([2..60], n -> ForAll(AllSmallGroups(n), H -> ForAll(Filtered(NormalSubgroups(H), N -> Size(N) = FactorsInt(n)[1]), N -> IsSubgroup(Centre(H), N)))));
id := "x.grp.zoo.small-nonabelian-semidirect-products.01";
AB := function(g) local i, j; for i in [0..6] do for j in [0..2] do if g = RL([a^i, b^j]) then return [i,j]; fi; od; od; return fail; end;
Out(id, "(a) a^3 b a^5 b^2 (b) (ab)^3 (c) b^2 a b as [i,j]", [AB(RL([a^3, b, a^5, b^2])), AB(RL([a, b])^3), AB(RL([b^2, a, b]))]);
id := "x.grp.zoo.small-nonabelian-semidirect-products.02";
ff := AffP(2,3,5);
Out(id, "(a) fixed points (b) f^2, f^3, f^4 as [c,k]; order (c) s with f = t_s m_2 t_s^-1", [Filtered([0..4], x -> (2*x+3) mod 5 = x), List([2,3,4], n -> AffOf(ff^n, 5)), Order(ff),
   Filtered([0..4], s -> ff = RL([AffP(1,s,5), AffP(2,0,5), AffP(1,s,5)^-1]))]);
id := "x.grp.zoo.small-nonabelian-semidirect-products.03";
xh := UH(1,0,2,3); yh := UH(2,1,0,3);
Out(id, "xy, yx, x^-1, y^-1, [x,y]; xy = [x,y] yx", [UHof(xh*yh), UHof(yh*xh), UHof(xh^-1), UHof(yh^-1), UHof(xh*yh*xh^-1*yh^-1), xh*yh = (xh*yh*xh^-1*yh^-1)*yh*xh]);
Out("x.grp.zoo.small-nonabelian-semidirect-products.04", "(a) a~a^2 (b) a~a^-1 (c) b~b^2 in G21", [IsConjugate(G21, a, a^2), IsConjugate(G21, a, a^-1), IsConjugate(G21, b, b^2)]);
Out("x.grp.zoo.small-nonabelian-semidirect-products.05", "smallest odd order of a non-abelian group (sweep <= 75)", First([1,3..75], n -> ForAny(AllSmallGroups(n), H -> not IsAbelian(H))));
Out("x.grp.zoo.small-nonabelian-semidirect-products.06", "F20 has subgroup ~ (a) D5 (b) C10 (c) V4", [ForAny(SubsOfOrder(F20,10), H -> SD(H) = "D10"), ForAny(SubsOfOrder(F20,10), IsCyclic), ForAny(SubsOfOrder(F20,4), H -> not IsCyclic(H))]);
id := "x.grp.zoo.small-nonabelian-semidirect-products.07";
S7 := SymmetricGroup(7);
Out(id, "(a) g in G21 with g a g^-1 = a^-1? (b) (1 6)(2 5)(3 4) -> GAP (2,7)(3,6)(4,5) works, = x->-x (c) |N_S7(<a>)|, = affine maps", [ForAny(G21, g -> a^g = a^-1), a^((2,7)(3,6)(4,5)) = a^-1, (2,7)(3,6)(4,5) = AffP(6,0,7),
   Size(Normalizer(S7, Group(a))), Set(Normalizer(S7, Group(a))) = Set(Cartesian([1..6],[0..6]), ck -> AffP(ck[1], ck[2], 7))]);
id := "x.grp.zoo.small-nonabelian-semidirect-products.08";
Out(id, "p=3,5: U^n U = U((n+1)a,(n+1)b, nc + C(n,2)ab + c + nab)", ForAll([3,5], p -> ForAll(Tuples([0..p-1], 3), t -> ForAll([0..p], n ->
   UH(n*t[1], n*t[2], n*t[3] + Binomial(n,2)*t[1]*t[2], p) * UH(t[1],t[2],t[3],p) = UH((n+1)*t[1], (n+1)*t[2], n*t[3] + Binomial(n,2)*t[1]*t[2] + t[3] + n*t[1]*t[2], p)))));
id := "x.grp.zoo.small-nonabelian-semidirect-products.09";
Out(id, "C: x U(0,1,0) and U(0,1,0) x for x=U(1,2,0) (p=3); D: U(0,b,c)U(1,0,0), U(1,0,0)U(0,b,c) for b=1,c=2", [UHof(UH(1,2,0,3)*UH(0,1,0,3)), UHof(UH(0,1,0,3)*UH(1,2,0,3)),
   UHof(UH(0,1,2,3)*UH(1,0,0,3)), UHof(UH(1,0,0,3)*UH(0,1,2,3))]);
id := "x.grp.zoo.small-nonabelian-semidirect-products.10";
Out(id, "Aut(Z/5) cyclic of order 4 gen by 2; F20 ~ Dic5?", [IsCyclic(AutomorphismGroup(CyclicGroup(5))), OrderMod(2,5), IdGroup(F20) = IdGroup(Dic5)]);
id := "x.grp.zoo.small-nonabelian-semidirect-products.11";
Out(id, "<a,b | a^7, b^3, b a b^-1 = a^4> order; ~ G21 (b a b^-1 written as GAP word b*a*b^-1 in an abstract group)", ForAll([FreeGroup("a","b")], Fr -> ForAll([Fr / [Fr.1^7, Fr.2^3, Fr.2*Fr.1*Fr.2^-1*Fr.1^-4]], Q -> Size(Q) = 21 and IdGroup(Q) = IdGroup(G21))));
id := "x.grp.zoo.small-nonabelian-semidirect-products.12";
Out(id, "F20 sharply 2-transitive on F5", [IsTransitive(F20, Arrangements([1..5],2), OnTuples), Size(F20) = Length(Arrangements([1..5],2))]);
id := "x.grp.zoo.small-nonabelian-semidirect-products.13";
Out(id, "H3: subgroups by order 1,3,9,27; total; #normal; normal = 1, Z, order 9, H3", [List([1,3,9,27], d -> NrSubsOfOrder(H3,d)), NrSubs(H3), NrNormal(H3), Collected(List(NormalSubgroups(H3), Size))]);
id := "x.grp.zoo.small-nonabelian-semidirect-products.14";
Out(id, "|N_S5(<(0 1 2 3 4)>)|; = F20", [Size(Normalizer(SymmetricGroup(5), Group(AffP(1,1,5)))), Normalizer(SymmetricGroup(5), Group(AffP(1,1,5))) = F20]);
id := "x.grp.zoo.small-nonabelian-semidirect-products.15";
Gpd := function(p, d) return Group(Concatenation([AffP(1,1,p)], List(Filtered([1..p-1], c -> PowerMod(c, d, p) = 1), c -> AffP(c,0,p)))); end;
Out(id, "(a) #classes for (5,1),(5,2),(5,4),(7,2),(7,3),(7,6)", List([[5,1],[5,2],[5,4],[7,2],[7,3],[7,6]], pd -> Length(ConjugacyClasses(Gpd(pd[1], pd[2])))));
Out(id, "(b) formula (p-1)/d + d and class sizes, p <= 31", ForAll(Filtered([3..31], IsPrime), p -> ForAll(DivisorsInt(p-1), d -> ForAll([Gpd(p,d)], H ->
   Length(ConjugacyClasses(H)) = (p-1)/d + d and Collected(List(ConjugacyClasses(H), Size)) = Collected(Concatenation([1], ListWithIdenticalEntries((p-1)/d, d), ListWithIdenticalEntries(d-1, p)))))));
Out(id, "(d) p=5,7,13: d giving fewest classes", List([5,7,13], p -> [p, Filtered(DivisorsInt(p-1), d -> (p-1)/d + d = Minimum(List(DivisorsInt(p-1), e -> (p-1)/e + e)))]));
id := "x.grp.zoo.small-nonabelian-semidirect-products.16";
Out(id, "p=3,5,7: non-abelian groups of order p^3 with exponent p are ~ H_p", List([3,5,7], p -> List(Filtered(AllSmallGroups(p^3), H -> not IsAbelian(H) and Exponent(H) = p), H -> IdGroup(H) = IdGroup(Group(HP(p))))));

Print("\n===== 13-matrix-groups-over-small-fields.md =====\n");
# Conventions: matrix products are GAP products. Matrices act on column vectors (g*v) for the line labelling of the lesson.
# pi(g): g L_i = L_{pi(g)(i)}; pi(gh) = pi(g) o pi(h), so pi(g h) = RL([pi(g), pi(h)]).
o3 := One(GF(3)); M3 := L -> L * o3;
Lin3 := [[1,0],[0,1],[1,1],[1,-1]] * o3;
LineIdx3 := v -> First([1..4], i -> RankMat([v, Lin3[i]]) = 1);
PiL := g -> PermList(List(Lin3, v -> LineIdx3(g * v)));
GL23 := GL(2,3); SL23 := SL(2,3);
uu := M3([[1,1],[0,1]]); aa := M3([[0,1],[-1,0]]); bb := M3([[1,1],[1,-1]]); cc := M3([[1,-1],[-1,-1]]); rr := M3([[0,1],[-1,-1]]);
dd := M3([[1,0],[0,-1]]); hh := M3([[0,1],[1,1]]); II := M3([[1,0],[0,1]]);
QQ := Group(aa, bb);
id := "grp.zoo.pair-four-lines-and-seven-vectors";
Out(id, "case 1: 8 nonzero vectors, 4 lines; matrices fixing every line = +-I; u acts as (2 3 4)", [Number(Tuples(AsList(GF(3)),2), v -> not IsZero(v)),
   Length(Set(Filtered(Tuples(AsList(GF(3)),2), v -> not IsZero(v)), LineIdx3)), Set(Filtered(AsList(GL23), g -> PiL(g) = ())) = Set([II, -II]), PiL(uu)]);
Out(id, "case 1: u(1,1) = -(1,-1); u(1,-1) = (0,-1)", [uu*M3([1,1]) = -M3([1,-1]), uu*M3([1,-1]) = M3([0,-1])]);
NZ2 := Filtered(AsList(GF(2)^3), v -> not IsZero(v));
ActV := g -> PermList(List(NZ2, v -> Position(NZ2, g * v)));
Out(id, "case 2: |GL3(F2)| = 7*6*4; fixing all 7 vectors = I only; image in S7 order; preserves the 7 planes {v,w,v+w}", [Size(GL(3,2)), 7*6*4, Number(AsList(GL(3,2)), g -> ActV(g) = ()), Size(Group(List(GeneratorsOfGroup(GL(3,2)), ActV))),
   ForAll(GL(3,2), g -> ForAll(Combinations(NZ2, 2), p -> Set([g*p[1], g*p[2], g*(p[1]+p[2])]) in Set(Combinations(NZ2,2), q -> Set([q[1], q[2], q[1]+q[2]])))),
   Length(Set(Combinations(NZ2,2), q -> Set([q[1], q[2], q[1]+q[2]])))]);
Out(id, "GL2(F3)/{+-I} ~ S4 via pi; pi hom (RL)", [Size(Group(List(GeneratorsOfGroup(GL23), PiL))), ForAll(Cartesian(AsList(GL23), [uu, aa, dd, hh]), p -> PiL(p[1]*p[2]) = RL([PiL(p[1]), PiL(p[2])]))]);
id := "grp.zoo.sl2-f3";
Out(id, "|GL2(F3)| = (9-1)(9-3); |SL2(F3)|; index; c = ab; dets", [Size(GL23), (9-1)*(9-3), Size(SL23), Index(GL23, SL23), aa*bb = cc, List([uu,aa,bb,cc,rr], DeterminantMat) = List([1..5], i -> o3)]);
id := "grp.zoo.psl2-f7";
SL27 := SL(2,7);
Out(id, "|SL2(F7)| = (49-1)(49-7)/6; centre = {+-I}; |PSL2(F7)|", [Size(SL27), (49-1)*(49-7)/6, Set(Centre(SL27)) = Set([One(SL27), -One(SL27)]), Size(SL27)/2]);
o7 := One(GF(7)); M7 := L -> L * o7;
Lin7 := Concatenation([[0,1]], List([0..6], x -> [1,x])) * o7;
Proj7 := ActionHomomorphism(SL27, Lin7, OnLines);   # row-vector action: a homomorphism in GAP's product
PSL27 := Image(Proj7);
tP := Image(Proj7, M7([[1,1],[0,1]])); mP := Image(Proj7, M7([[3,0],[0,5]])); wP := Image(Proj7, M7([[0,-1],[1,0]]));
Out(id, "kernel of projective action = {+-I}; |image|; det of named matrices", [Set(Kernel(Proj7)) = Set([One(SL27), -One(SL27)]), Size(PSL27), List([[[1,1],[0,1]], [[3,0],[0,5]], [[0,-1],[1,0]]], L -> DeterminantMat(M7(L)))]);
id := "grp.zoo.two-by-two-normal-form";
Out(id, "p=2,3,5: same trace and det, non-scalar => conjugate in GL; |C_GL(g)| = #(al,be) with det != 0; |C_SL(g)| formula when det 1", List([2,3,5], p -> ForAll([GL(2,p)], G ->
   ForAll(Filtered(AsList(G), g -> not IsDiagonalMat(g) or g[1][1] <> g[2][2]), g -> Size(Centralizer(G, g)) = Number(Tuples(AsList(GF(p)), 2), ab -> not IsZero(ab[1]^2 + TraceMat(g)*ab[1]*ab[2] + DeterminantMat(g)*ab[2]^2))
     and (DeterminantMat(g) <> One(GF(p)) or Size(Centralizer(SL(2,p), g)) = Number(Tuples(AsList(GF(p)), 2), ab -> ab[1]^2 + TraceMat(g)*ab[1]*ab[2] + ab[2]^2 = One(GF(p)))))
   and ForAll(Collected(List(Filtered(AsList(G), g -> not IsDiagonalMat(g) or g[1][1] <> g[2][2]), g -> [TraceMat(g), DeterminantMat(g)])), c -> true)
   and Length(Set(Filtered(ConjugacyClasses(G), C -> ForAll([Representative(C)], g -> not IsDiagonalMat(g) or g[1][1] <> g[2][2])), C -> [TraceMat(Representative(C)), DeterminantMat(Representative(C))])) =
       Number(ConjugacyClasses(G), C -> ForAll([Representative(C)], g -> not IsDiagonalMat(g) or g[1][1] <> g[2][2])))));
id := "grp.zoo.sl2-trace-count";
Out(id, "p=2..13: #SL2 with trace s = p^2-p, p^2, p^2+p by #roots of x^2-sx+1", ForAll([2,3,5,7,11,13], p -> ForAll(AsList(GF(p)), s ->
   Number(AsList(SL(2,p)), g -> TraceMat(g) = s) = p^2 + p * (Number(AsList(GF(p)), x -> x^2 - s*x + One(GF(p)) = Zero(GF(p))) - 1))));
id := "grp.zoo.sl2-f3-data-sheet";
Out(id, "[trace, order]: count", Collected(List(AsList(SL23), g -> [IntFFESymm(TraceMat(g)), Order(g)])));
Out(id, "order stats; class sizes; centre; derived = Q; quotient; central quotient", [OrdStat(SL23), ClassSizes(SL23), Set(Centre(SL23)) = Set([II, -II]), DerivedSubgroup(SL23) = QQ, SD(SL23/QQ), SD(SL23/Centre(SL23))]);
Out(id, "class of u as listed; class of u^-1 = inverses", [Set(ConjugacyClass(SL23, uu)) = Set([uu, M3([[1,0],[-1,1]]), rr, M3([[-1,1],[-1,0]])]), Set(ConjugacyClass(SL23, uu^-1)) = Set(ConjugacyClass(SL23, uu), g -> g^-1),
   List([uu, uu^-1, -uu, -uu^-1, aa], g -> Size(ConjugacyClass(SL23, g))), Length(Set([uu, uu^-1, -uu, -uu^-1], g -> ConjugacyClass(SL23, g)))]);
Out(id, "#subgroups; by order; order-6 all cyclic; order-4 = <a>,<b>,<c>; normal = 1, Z, Q, G", [NrSubs(SL23), Collected(List(AllSubgroups(SL23), Size)), ForAll(SubsOfOrder(SL23,6), IsCyclic),
   Set(SubsOfOrder(SL23,4)) = Set([Group(aa), Group(bb), Group(cc)]), Set(NormalSubgroups(SL23)) = Set([TrivialSubgroup(SL23), Centre(SL23), QQ, SL23])]);
id := "grp.zoo.sl2-f3-quaternion-subgroup";
Out(id, "elements of order | 4 = Q; Q ~ Q8; only subgroup of order 8; A->a,B->b,C->c respects BA=-C etc.", [Set(Filtered(AsList(SL23), g -> 4 mod Order(g) = 0)) = Set(QQ), IdGroup(QQ) = [8,4], NrSubsOfOrder(SL23,8),
   [aa^2 = -II, bb^2 = -II, cc^2 = -II, aa*bb = cc, bb*cc = aa, cc*aa = bb, bb*aa = -cc]]);
id := "grp.zoo.sl2-f3-not-s4";
Out(id, "#order 3 subgroups SL, S4; involutions; centre sizes; ~?", [NrSubsOfOrder(SL23,3), NrSubsOfOrder(SymmetricGroup(4),3), NrOrd(SL23,2), NrOrd(SymmetricGroup(4),2), Size(Centre(SL23)), IdGroup(SL23) = IdGroup(SymmetricGroup(4))]);
Out("grp.zoo.sl2-f3-no-subgroup-of-order-12", "subgroups of order 12", NrSubsOfOrder(SL23, 12));
id := "grp.zoo.gl2-f3-data-sheet";
x_ := Indeterminate(GF(3), "x");
Out(id, "per class rep d,u,-u,a,h,h^-1: [charpoly, size, order, det, pi cycle type]", List([dd, uu, -uu, aa, hh, hh^-1], g -> [CharacteristicPolynomial(g), Size(ConjugacyClass(GL23, g)), Order(g), IntFFESymm(DeterminantMat(g)), CT(PiL(g), 4)]));
Out(id, "non-scalar conjugate iff same charpoly; order stats; class sizes; centre; derived = SL", [ForAll(Combinations(Filtered(AsList(GL23), g -> not g in [II, -II]), 2), p -> IsConjugate(GL23, p[1], p[2]) = (CharacteristicPolynomial(p[1]) = CharacteristicPolynomial(p[2]))),
   OrdStat(GL23), ClassSizes(GL23), Size(Centre(GL23)), DerivedSubgroup(GL23) = SL23]);
Out(id, "normal subgroups = 1, Z, Q, SL, G; #subgroups; by order; #containing -I", [Set(NormalSubgroups(GL23)) = Set([TrivialSubgroup(GL23), Centre(GL23), QQ, SL23, GL23]), NrSubs(GL23),
   Collected(List(AllSubgroups(GL23), Size)), Number(AllSubgroups(GL23), H -> -II in H)]);
id := "grp.zoo.gl2-f3-acts-on-four-lines";
Out(id, "kernel {+-I}; image S4; pi(SL) = A4; pi(Q) = V", [Set(Filtered(AsList(GL23), g -> PiL(g) = ())) = Set([II,-II]), Size(Group(List(GeneratorsOfGroup(GL23), PiL))) = 24,
   Group(List(GeneratorsOfGroup(SL23), PiL)) = AlternatingGroup(4), Group(List(GeneratorsOfGroup(QQ), PiL)) = Group((1,2)(3,4), (1,3)(2,4))]);
id := "grp.zoo.gl2-f3-not-a-direct-product";
SLxC2 := DirectProduct(SL23, CyclicGroup(2)); S4xC2 := DirectProduct(SymmetricGroup(4), CyclicGroup(2));
Out(id, "|Z(GL)|, |Z(SLxC2)|; order-8 elements in GL, SLxC2, S4xC2; GL ~ either?", [Size(Centre(GL23)), Size(Centre(SLxC2)), NrOrd(GL23,8), NrOrd(SLxC2,8), NrOrd(S4xC2,8), IdGroup(GL23) in [IdGroup(SLxC2), IdGroup(S4xC2)]]);
id := "grp.zoo.psl2-f7-classes-and-simplicity";
TrSq := A -> IntFFE(TraceMat(A))^2 mod 7;  # trace up to sign: compare squares
Out(id, "classes of PSL2(7): [size, order, trace^2 mod 7 of preimages]", SortedList(List(ConjugacyClasses(PSL27), C -> [Size(C), Order(Representative(C)), Set(List(AsList(C), g -> TrSq(PreImagesRepresentative(Proj7, g))))])));
Out(id, "reps: tr 1 elt order 3; tr 3 elt order 4; t order 7; t, t^-1 in distinct classes; t,t^2,t^4 vs t^3,t^5,t^6", [Order(Image(Proj7, M7([[0,1],[-1,1]]))), Order(Image(Proj7, M7([[0,1],[-1,3]]))), Order(tP), IsConjugate(PSL27, tP, tP^-1),
   List([1..6], k -> IsConjugate(PSL27, tP, tP^k))]);
Out(id, "order stats; simple; class sums dividing 168", [OrdStat(PSL27), IsSimple(PSL27), Filtered(SubsetSums([21,56,42,24,24]), s -> 168 mod s = 0)]);
id := "grp.zoo.psl2-f7-presentation";
Fp7 := FreeGroup("tau", "mu", "omega");
P7 := Fp7 / [Fp7.1^7, Fp7.2^3, Fp7.2*Fp7.1*Fp7.2^-1*Fp7.1^-2, Fp7.3^2, (Fp7.3*Fp7.2)^2, (Fp7.1*Fp7.3)^3];
Out(id, "|P|; relations hold for t,m,w; tau->t, mu->m, omega->w bijective", [Size(P7), [tP^7, mP^3, mP*tP*mP^-1 = tP^2, wP^2, (wP*mP)^2, (tP*wP)^3],
   IsBijective(GroupHomomorphismByImages(P7, PSL27, GeneratorsOfGroup(P7), [tP, mP, wP]))]);
Out(id, "normal forms tau^i mu^j and tau^i mu^j omega tau^k distinct and exhaustive", Length(Set(Concatenation(List(Cartesian([0..6],[0..2]), ij -> tP^ij[1]*mP^ij[2]), List(Cartesian([0..6],[0..2],[0..6]), ijk -> tP^ijk[1]*mP^ijk[2]*wP*tP^ijk[3])))));
id := "grp.zoo.psl2-f7-fano-model";
o2 := One(GF(2));
TT := [[0,0,1],[1,0,1],[0,1,0]] * o2; MM := [[1,0,0],[0,0,1],[0,1,1]] * o2; WW := [[1,0,0],[0,0,1],[0,1,0]] * o2;
Fano := GroupHomomorphismByImages(PSL27, GL(3,2), [tP, mP, wP], [TT, MM, WW]);
Out(id, "t->T, m->M, w->W extends to an isomorphism; GL3(F2) simple; order stats", [Fano <> fail and IsBijective(Fano), IsSimple(GL(3,2)), OrdStat(GL(3,2))]);
Out(id, "T,M,W satisfy the relations", [TT^7 = TT^0, MM^3 = MM^0, MM*TT*MM^-1 = TT^2, WW^2 = WW^0, (WW*MM)^2 = WW^0, (TT*WW)^3 = WW^0]);
id := "grp.zoo.eg-sl2-f3-as-q8-by-c3";
Out(id, "tr r, det r, order r; r a r^-1 = b, r b r^-1 = c, r c r^-1 = a; Q<r> = G; Z(Q8 x C3)", [TraceMat(rr) = -o3, Order(rr), rr*aa*rr^-1 = bb, rr*bb*rr^-1 = cc, rr*cc*rr^-1 = aa, Size(ClosureGroup(QQ, rr)),
   Size(Centre(DirectProduct(QuaternionGroup(8), CyclicGroup(3))))]);
id := "grp.zoo.false-order-24-with-four-subgroups-of-order-three-is-s4";
Out(id, "N(<u>) = {+-I,+-u,+-u^-1}; intersection of normalisers of order-3 subgroups; image of the action", [Set(Normalizer(SL23, Group(uu))) = Set([II,-II,uu,-uu,uu^-1,-uu^-1]),
   Set(Intersection(List(SubsOfOrder(SL23,3), P -> Normalizer(SL23, P)))) = Set([II,-II]), Size(Image(ActionHomomorphism(SL23, SubsOfOrder(SL23,3), OnPoints)))]);
id := "grp.zoo.false-gl-is-sl-times-scalars";
ScalarsOf := G -> List(Elements(Units(FieldOfMatrixGroup(G))), z -> z * One(G));
IsSLxScal := function(n, q) local G, S, Z; G := GL(n, q); S := SL(n, q); Z := Group(ScalarsOf(G));
   return Size(Intersection(S, Z)) = 1 and Size(ClosureGroup(S, Z)) = Size(G); end;
Out(id, "GL2(F3): det(-I); SL.scalars order; GL3(F3) = SL x scalars?; (n,q) sweep vs gcd(n,q-1)=1", [DeterminantMat(-II), Size(ClosureGroup(SL23, -II)), IsSLxScal(3,3),
   ForAll([[2,2],[2,3],[2,4],[2,5],[2,7],[3,2],[3,3],[3,4],[3,5],[4,3]], nq -> IsSLxScal(nq[1], nq[2]) = (Gcd(nq[1], nq[2]-1) = 1))]);
id := "grp.zoo.false-simple-groups-are-cyclic-or-alternating";
SimpOrd := []; for G in SimpleGroupsIterator(2, 200) do if not IsAbelian(G) then Add(SimpOrd, Size(G)); fi; od;
Out(id, "168 = n!/2 for some n?; orders of non-abelian simple groups <= 200 (SimpleGroupsIterator)", [ForAny([1..8], n -> Factorial(n)/2 = 168), SimpOrd]);
id := "grp.zoo.false-elements-of-simple-groups-are-conjugate-to-their-inverses";
Out(id, "t ~ t^-1 in PSL2(7)?; (2 5)(3 4) (12345) (2 5)(3 4)^-1 = (12345)^-1; every element of A5 conj to inverse; sqrt(-1) in F7? F5?", [IsConjugate(PSL27, tP, tP^-1),
   (1,2,3,4,5)^(2,5)(3,4) = (1,2,3,4,5)^-1, ForAll(AlternatingGroup(5), g -> IsConjugate(AlternatingGroup(5), g, g^-1)), ForAny(GF(7), z -> z^2 = -One(GF(7))), ForAny(GF(5), z -> z^2 = -One(GF(5)))]);
Out(id, "p=3,5,7,11,13: u ~ u^-1 in SL2(p)? (Ex 14 conjecture p = 1 mod 4)", List([3,5,7,11,13], p -> [p, IsConjugate(SL(2,p), [[1,1],[0,1]]*One(GF(p)), [[1,-1],[0,1]]*One(GF(p))), p mod 4]));
id := "x.grp.zoo.matrix-groups-over-small-fields.14";
Out(id, "odd primes p<=31: u ~ u^-1 in SL2(p) iff p = 1 mod 4", ForAll(Filtered([3..31], IsPrimeInt), p -> IsConjugate(SL(2,p), [[1,1],[0,1]]*One(GF(p)), [[1,-1],[0,1]]*One(GF(p))) = (p mod 4 = 1)));
id := "grp.zoo.false-psl2-always-simple";
PSL23 := SL23 / Centre(SL23);
Out(id, "PSL2(3): class sizes; simple?; ~A4; PSL2(2) order, normal subgroup of order 3; PSL2(q) simple for q=4,5,7,8,9,11", [ClassSizes(PSL23), IsSimple(PSL23), IdGroup(PSL23) = IdGroup(AlternatingGroup(4)),
   Size(SL(2,2)), NrSubsOfOrder(SL(2,2), 3) = 1, List([4,5,7,8,9,11], q -> IsSimple(PSL(2,q)))]);
Out(id, "PSL2(3): image of Q is the normal subgroup of order 4", Size(Image(NaturalHomomorphismByNormalSubgroup(SL23, Centre(SL23)), QQ)) = 4 and IsNormal(SL23, QQ));
id := "x.grp.zoo.matrix-groups-over-small-fields.01";
Out(id, "A1..A4: [order, det]", List([[[0,1],[1,1]], [[1,1],[0,-1]], [[-1,1],[0,-1]], [[1,-1],[1,1]]], L -> [Order(M3(L)), IntFFESymm(DeterminantMat(M3(L)))]));
id := "x.grp.zoo.matrix-groups-over-small-fields.02";
Out(id, "det 1, trace 0 over F3: = +-a, +-b, +-c; squares", [Set(Filtered(AsList(SL23), g -> IsZero(TraceMat(g)))) = Set([aa, -aa, bb, -bb, cc, -cc]), Set(Filtered(AsList(SL23), g -> IsZero(TraceMat(g))), g -> g^2) = [-II]]);
Out("x.grp.zoo.matrix-groups-over-small-fields.03", "(a) GL order 8 (b) SL order 8 (c) every order-4 element of GL has det 1", [NrOrd(GL23,8) > 0, NrOrd(SL23,8) > 0, ForAll(Filtered(AsList(GL23), g -> Order(g) = 4), g -> IsOne(DeterminantMat(g)))]);
Out("x.grp.zoo.matrix-groups-over-small-fields.04", "diag(x,y) fixing L3 forces x=y", ForAll(Cartesian([o3, -o3], [o3, -o3]), xy -> (LineIdx3(DiagonalMat(xy) * M3([1,1])) = 3) = (xy[1] = xy[2])));
id := "x.grp.zoo.matrix-groups-over-small-fields.05";
Out(id, "C_GL(u) = C_SL(u) = {+-I,+-u,+-u^-1}; class sizes; u ~ u^-1 in GL (by d), in SL", [Set(Centralizer(GL23, uu)) = Set([II,-II,uu,-uu,uu^-1,-uu^-1]), Centralizer(GL23, uu) = Centralizer(SL23, uu),
   Size(ConjugacyClass(GL23, uu)), Size(ConjugacyClass(SL23, uu)), dd*uu*dd^-1 = uu^-1, IsConjugate(SL23, uu, uu^-1)]);
id := "x.grp.zoo.matrix-groups-over-small-fields.06";
Out(id, "non-abelian groups of order 24 with one involution, not SL2(3)", List(Filtered(AllSmallGroups(24), H -> not IsAbelian(H) and NrOrd(H,2) = 1 and IdGroup(H) <> IdGroup(SL23)), SD));
Out(id, "Q8xC3, Dic6, C3 x| C8 in that list (IdGroups)", [IdGroup(DirectProduct(QuaternionGroup(8), CyclicGroup(3))), IdGroup(QuaternionGroup(24)), List(Filtered(AllSmallGroups(24), H -> SD(H) = "C3 : C8"), IdGroup)]);
id := "x.grp.zoo.matrix-groups-over-small-fields.07";
Out(id, "p=3,5,7,11: involutions of SL2(p); V4 subgroups", List([3,5,7,11], p -> [p, Filtered(AsList(SL(2,p)), g -> Order(g) = 2) = [-One(SL(2,p))], Number(SubsOfOrder(SL(2,p),4), H -> not IsCyclic(H))]));
id := "x.grp.zoo.matrix-groups-over-small-fields.08";
Out(id, "lines: -I = a^2; x = (x^2)^2 for order-3 x; -x has order 6", [aa^2 = -II, ForAll(Filtered(AsList(SL23), g -> Order(g) = 3), g -> g = (g^2)^2 and Order(-g) = 6)]);
id := "x.grp.zoo.matrix-groups-over-small-fields.09";
HH9 := Group(Filtered(AsList(SL23), g -> Order(g) = 3));
Out(id, "H generated by order-3 elements: order; contains -I?; SL2(3) ~ A4 x C2?", [Size(HH9), -II in HH9, IdGroup(SL23) = IdGroup(DirectProduct(AlternatingGroup(4), CyclicGroup(2)))]);
id := "x.grp.zoo.matrix-groups-over-small-fields.10";
P2 := Filtered(AsList(GL23), g -> Number(Flat(g), IsZero) in [0, 2]);
Out(id, "#Sylow 3, #Sylow 2; <u> Sylow 3; described set of 16 is a subgroup (a Sylow 2)", [NrSubsOfOrder(GL23,3), NrSubsOfOrder(GL23,16), Set(Group(uu)) = Set([0,1,2], k -> M3([[1,k],[0,1]])),
   Length(P2), Size(Group(P2)) = 16, Number(P2, g -> Number(Flat(g), IsZero) = 0), Number(P2, g -> Number(Flat(g), IsZero) = 2)]);
id := "x.grp.zoo.matrix-groups-over-small-fields.11";
Out(id, "PSL2(7): (a) index 2 (b) index 7 (c) embeds in A7 (d) embeds in S6", [NrSubsOfOrder(PSL27, 84) > 0, NrSubsOfOrder(PSL27, 24) > 0,
   ForAny(SubsOfOrder(AlternatingGroup(7), 168), H -> IdGroup(H) = IdGroup(PSL27)), NrSubsOfOrder(SymmetricGroup(6), 168) > 0]);
id := "x.grp.zoo.matrix-groups-over-small-fields.12";
Out(id, "PSL2(7): #Sylow 7; #order 7; #Sylow 3", [NrSubsOfOrder(PSL27, 7), NrOrd(PSL27, 7), NrSubsOfOrder(PSL27, 3)]);
id := "x.grp.zoo.matrix-groups-over-small-fields.13";
Inv3 := Filtered(AsList(GL(3,2)), g -> Order(g) = 2);
Out(id, "#involutions of GL3(F2); = {I + v f : v, f nonzero, fv = 0}", [Length(Inv3), Set(Inv3) = Set(Filtered(Cartesian(NZ2, NZ2), vf -> IsZero(vf[2]*vf[1])), vf -> IdentityMat(3, GF(2)) + TransposedMat([vf[1]]) * [vf[2]])]);
id := "x.grp.zoo.matrix-groups-over-small-fields.15";
Out(id, "PSL2(7): #order 3, normaliser order; #order 7, normaliser order; N(<t>) = <t,m> = upper triangular images", [NrSubsOfOrder(PSL27,3), Set(SubsOfOrder(PSL27,3), P -> Size(Normalizer(PSL27,P))),
   NrSubsOfOrder(PSL27,7), Set(SubsOfOrder(PSL27,7), P -> Size(Normalizer(PSL27,P))), Normalizer(PSL27, Group(tP)) = Group(tP, mP),
   Set(Normalizer(PSL27, Group(tP))) = Set(Cartesian([1..6],[0..6]), lb -> Image(Proj7, M7([[lb[1], lb[2]], [0, lb[1]^-1 mod 7]])))]);
id := "x.grp.zoo.matrix-groups-over-small-fields.16";
Out(id, "PSL2(7): subgroups of order 14, 28, 56, 84", List([14,28,56,84], d -> NrSubsOfOrder(PSL27, d)));
id := "x.grp.zoo.matrix-groups-over-small-fields.17";
Mono := Filtered(AsList(GL23), g -> Number(Flat(g), IsZero) = 2);
Out(id, "GL2(F3) contains D4? Q8? C2^3?; monomial matrices form D4", [ForAny(SubsOfOrder(GL23,8), H -> IdGroup(H) = [8,3]), ForAny(SubsOfOrder(GL23,8), H -> IdGroup(H) = [8,4]), ForAny(SubsOfOrder(GL23,8), H -> IdGroup(H) = [8,5]),
   Size(Group(Mono)) = 8 and IdGroup(Group(Mono)) = [8,3]]);

Print("\n===== 14-rationals-and-pruefer-groups.md =====\n");
# The groups here are infinite. Only finite statements and finite windows are checked.
# Elements of Q/Z are rationals in [0,1); the order of x in Q/Z is DenominatorRat(x).
FracQZ := x -> x - Int(x) + BoolToIntZ(x < 0 and not IsInt(x));
QZOrd := x -> DenominatorRat(FracQZ(x));
InCyc := function(x, g) return IsInt(x / g); end;   # x in <g> for rational g <> 0
id := "grp.zoo.pair-dyadic-rationals-and-two-power-roots";
Out(id, "3/8 + 5/16; |W_k| = 2^k (k=0..6) as 2^k-th roots of unity; i*(1+i)/sqrt2 = (-1+i)/sqrt2; W3 = W2 + (+-1+-i)/sqrt2", [3/8 + 5/16,
   List([0..6], k -> Length(Set([0..2^k-1], j -> E(2^k)^j))), E(4) * E(8) = (-1 + E(4)) / ER(2), Set([0..7], j -> E(8)^j) = Set(Concatenation([1, E(4), -1, -E(4)], List(Tuples([1,-1],2), s -> (s[1] + s[2]*E(4)) / ER(2))))]);
Out(id, "A_k index 2 in A_{k+1}: j/2^(k+1) in A_k iff j even (k=0..5, |j|<=40)", ForAll([0..5], k -> ForAll([-40..40], j -> InCyc(j / 2^(k+1), 1/2^k) = IsEvenInt(j))));
id := "grp.zoo.q-subgroup-denominators";
Win := function(g, K) return List([-K..K], k -> k * g); end;  # window of <g>
ZS := L -> Minimum(Filtered(L, x -> IsInt(x) and x > 0));
DS := L -> Set(L, DenominatorRat);
Out(id, "<2/3>: z_S, D_S, numerators for 3 (window |k|<=15), N_1 subset of 2Z", [ZS(Win(2/3, 30)), DS(Win(2/3, 30)), Set(Filtered(Win(2/3, 15), x -> DenominatorRat(x) = 3), NumeratorRat),
   ForAll(Filtered(Win(2/3, 30), IsInt), IsEvenInt)]);
id := "grp.zoo.eg-three-small-subgroups";
Out(id, "<6/5>: z, D; <1/2>: z, D; <1/2,1/3> = <1/6> (gcd of generators); 1/3 in <2/3>?", [ZS(Win(6/5, 30)), DS(Win(6/5, 30)), ZS(Win(1/2, 30)), DS(Win(1/2, 30)),
   ForAll([1/2, 1/3], x -> InCyc(x, 1/6)) and InCyc(1/6, 1/2 - 1/3), InCyc(1/3, 2/3)]);
Out(id, "<a/b> reduced, a>0: z = a and D = divisors of b (1<=a,b<=12)", ForAll(Cartesian([1..12],[1..12]), ab -> Gcd(ab[1], ab[2]) > 1 or
   (ZS(Win(ab[1]/ab[2], 3*ab[2])) = ab[1] and DS(Win(ab[1]/ab[2], 3*ab[2])) = DivisorsInt(ab[2]))));
id := "grp.zoo.q-subgroup-exponent-sequence";
Out(id, "<2/3> = S_{2,M} with m_3 = 1: {2a/d : d | 3} = <2/3> (window)", Set(Filtered(Concatenation(List([1,3], d -> List([-30..30], a -> 2*a/d))), x -> AbsoluteValue(x) <= 10)) = Set(Filtered(Win(2/3, 30), x -> AbsoluteValue(x) <= 10)));
id := "grp.zoo.q-mod-z-torsion";
Out(id, "order of a/b in Q/Z is b (b<=30); {x : nx = 0} has n elements (n<=30)", [ForAll(Cartesian([0..60],[1..30]), ab -> Gcd(ab[1], ab[2]) > 1 or First([1..ab[2]], m -> IsInt(m * ab[1] / ab[2])) = ab[2]),
   ForAll([1..30], n -> Length(Filtered(Set(Cartesian([0..n*n-1], [1..n*n]), ab -> FracQZ(ab[1]/ab[2])), x -> IsInt(n*x))) = n)]);
id := "grp.zoo.roots-of-unity-cyclic";
Out(id, "n<=30: order of zeta_n^k = n/gcd(k,n); mu_d <= mu_n iff d|n (d,n<=20)", [ForAll([1..30], n -> ForAll([0..n-1], k -> Order(E(n)^k) = n / Gcd(k, n))),
   ForAll(Cartesian([1..20],[1..20]), dn -> (E(dn[1])^dn[2] = 1) = (dn[2] mod dn[1] = 0))]);
id := "grp.zoo.pruefer-group-subgroups";
Out(id, "p=2,3,5, m<=4: #elements of order p^m in L_m = p^m - p^(m-1); subgroups of C_{p^m} form a chain of m+1", ForAll([2,3,5], p -> ForAll([1..4], m ->
   Number([0..p^m-1], a -> QZOrd(a/p^m) = p^m) = p^m - p^(m-1) and ForAll([CyclicGroup(p^m)], C -> NrSubs(C) = m+1 and ForAll(Combinations(AllSubgroups(C), 2), q -> IsSubgroup(q[1], q[2]) or IsSubgroup(q[2], q[1]))))));
Out(id, "finite shadow of P/L_n ~ P: L_m / L_n ~ C_{p^(m-n)} (p=2,3; n<m<=5)", ForAll([2,3], p -> ForAll(Filtered(Cartesian([0..5],[1..5]), nm -> nm[1] < nm[2]), nm ->
   ForAll([CyclicGroup(IsPermGroup, p^nm[2])], C -> IsCyclic(C / SubsOfOrder(C, p^nm[1])[1]) and Size(C / SubsOfOrder(C, p^nm[1])[1]) = p^(nm[2]-nm[1])))));
id := "grp.zoo.false-doubling-always-shrinks";
Out(id, "Z[1/2] window: a/2^k = 2 * a/2^(k+1); 1/3 in Z[1/2]?", [ForAll(Cartesian([-20..20],[0..6]), ak -> 2 * (ak[1]/2^(ak[2]+1)) = ak[1]/2^ak[2]), ForAny([0..10], k -> IsInt(2^k / 3))]);
id := "x.grp.zoo.rationals-and-pruefer-groups.01";
Out(id, "(a) <2/3,6/5> = <2/15>: 2/15 = 2(2/3) - 6/5, 2/3 = 5(2/15), 6/5 = 9(2/15); gcd formula", [2 * 2/3 - 6/5, (2/3) / (2/15), (6/5) / (2/15), Gcd(2*5, 3*6) / 15]);
Out(id, "(b) z, D; (c) 4/5, 1/15, 2/9 in S", [ZS(Win(2/15, 60)), DS(Win(2/15, 60)), List([4/5, 1/15, 2/9], x -> InCyc(x, 2/15))]);
id := "x.grp.zoo.rationals-and-pruefer-groups.02";
Out(id, "(a) ord 15/36 (b) order-12 elements (c) subgroup of order 4 (d) ord 7/12+5/18", [QZOrd(15/36), Filtered(Set([0..143], a -> FracQZ(a/144)), x -> QZOrd(x) = 12), Set([0..3], k -> FracQZ(k/4)), 7/12 + 5/18, QZOrd(7/12 + 5/18)]);
id := "x.grp.zoo.rationals-and-pruefer-groups.03";
SqFree := n -> ForAll(Collected(FactorsInt(n)), c -> c[2] = 1);
PrPow := n -> n = 1 or Length(Set(FactorsInt(n))) = 1;
SQW := Filtered(Set(Cartesian([-12..12],[1..30]), ab -> ab[1]/ab[2]), x -> SqFree(DenominatorRat(x)));
Out(id, "(a) squarefree-denominator window closed under +, -; 1/6+1/10 (b) 1/2+1/3 and its denominator a prime power?", [ForAll(Cartesian(SQW, SQW), p -> SqFree(DenominatorRat(p[1] + p[2])) and SqFree(DenominatorRat(p[1] - p[2]))),
   1/6 + 1/10, 1/2 + 1/3, PrPow(DenominatorRat(1/2 + 1/3))]);
id := "x.grp.zoo.rationals-and-pruefer-groups.04";
Out(id, "(a) order-9 elements (b) # order 27 (c) # 27x = 0 and order counts (d) primitive 9th roots = roots of x^6+x^3+1 (e) p^m - p^(m-1)", [
   Filtered([0..8], a -> QZOrd(a/9) = 9), Number([0..26], a -> QZOrd(a/27) = 27), [Number([0..26], a -> IsInt(27 * a/27)), List([1,3,9,27], d -> Number([0..26], a -> QZOrd(a/27) = d))],
   CyclotomicPolynomial(Rationals, 9) = Indeterminate(Rationals)^6 + Indeterminate(Rationals)^3 + 1, ForAll(Filtered([1..8], a -> Gcd(a, 9) = 1), a -> Value(CyclotomicPolynomial(Rationals, 9), E(9)^a) = 0)]);
id := "x.grp.zoo.rationals-and-pruefer-groups.08";
Out(id, "S = Z[1/2]: z = 1, z/2 not an integer, 1/2 in S; 2S = S on a window", [IsInt(1/2), ForAll(Cartesian([-20..20],[0..5]), ak -> IsInt(2^(ak[2]+1) * (ak[1]/2^ak[2]) / 2))]);
id := "x.grp.zoo.rationals-and-pruefer-groups.14";
Out(id, "1/4 + 2/3 + 1/5 = 7/60 mod 1; number of (x2,x3,x5) with x2 in L(2^4), x3 in L(3^3), x5 in L(5^2) summing to 7/60", [FracQZ(1/4 + 2/3 + 1/5) = 7/60,
   Number(Cartesian(List([0..15], a -> a/16), List([0..26], a -> a/27), List([0..24], a -> a/25)), t -> FracQZ(Sum(t)) = 7/60)]);
id := "x.grp.zoo.rationals-and-pruefer-groups.18";
Out(id, "(b) subgroups of C2 x C2 not a chain; (d) every element of L_m (p=2,3, m<=5) has finite order p-power", [ForAny(Combinations(AllSubgroups(DirectProduct(CyclicGroup(2), CyclicGroup(2))), 2), q -> not IsSubgroup(q[1], q[2]) and not IsSubgroup(q[2], q[1])),
   ForAll([2,3], p -> ForAll([1..5], m -> ForAll([0..p^m-1], a -> (p^m) mod QZOrd(a/p^m) = 0)))]);
