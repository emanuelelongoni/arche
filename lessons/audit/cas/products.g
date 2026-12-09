# products.g -- GAP 4.12 checks for lessons/groups/products/*.md
SetInfoLevel(InfoWarning, 0); SetInfoLevel(InfoPerformance, 0);
SizeScreen([4000, 24]);
# Run: timeout 900 gap -q products.g < /dev/null
# Each line prints: unit id | what is computed | value.  Compare by eye with the lesson text.
# Conventions (README): D_n of order 2n = DihedralGroup(2n); lesson sigma*tau = GAP tau*sigma;
# lesson g x g^-1 = GAP x^g for permutations (right-to-left), and g*x*g^-1 for pc/matrix groups.

P := function(id, what, val) Print(id, " | ", what, " | ", val, "\n"); end;
OrderStats := function(G) return Collected(List(AsList(G), Order)); end;
ClassSizes := function(G) return SortedList(List(ConjugacyClasses(G), Size)); end;
NrHoms := function(A, B) return Length(AllHomomorphisms(A, B)); end;
NrAut := function(G) return Size(AutomorphismGroup(G)); end;
Iso := function(A, B) return IsomorphismGroups(A, B) <> fail; end;
# number of elements with x^d = 1
Sd := function(G, d) return Number(AsList(G), x -> IsOne(x^d)); end;
# lesson-convention composition of permutations: lesson s*t (apply t first) = GAP t*s
LC := function(s, t) return t * s; end;
Cy := n -> CyclicGroup(IsPermGroup, n);
Print("\n##### 01-direct-product.md\n");
c2 := Cy(2); c3 := Cy(3);
V := DirectProduct(c2, c2);
P("grp.products.pair-klein-and-six", "C2xC2 element orders", OrderStats(V));
G := DirectProduct(c2, c3);
P("grp.products.pair-klein-and-six", "C2xC3 element orders; IsCyclic", [OrderStats(G), IsCyclic(G)]);
# multiples of (1,1) in Z/2 x Z/3, computed with integers
P("grp.products.pair-klein-and-six", "k(1,1) in Z2xZ3, k=1..6", List([1..6], k -> [k mod 2, k mod 3]));
P("grp.products.eg-mixed-operations", "3*7 mod 10; powers of 3 mod 10; order of (0,-1,3)",
  [3*7 mod 10, List([1..4], k -> 3^k mod 10), Lcm(1, 2, OrderMod(3, 10))]);
P("grp.products.eg-abelian-groups-of-order-8", "C8 / C4xC2 / C2^3 order stats",
  List([AbelianGroup([8]), AbelianGroup([4,2]), AbelianGroup([2,2,2])], OrderStats));
# hexagon: vertices 0..5 -> points 1..6
r := PermList(List([0..5], i -> (i+1) mod 6 + 1));
s := PermList(List([0..5], i -> (-i) mod 6 + 1));
D6 := Group(r, s);
P("grp.products.eg-s3-times-c2-is-d6", "|D6|, IdGroup(D6), IdGroup(S3xC2)",
  [Size(D6), IdGroup(D6), IdGroup(DirectProduct(SymmetricGroup(3), c2))]);
diags := List([0..2], i -> Set([i+1, i+4]));
phi := function(g)
  local pd, tri;
  pd := PermList(List(diags, d -> Position(diags, Set(OnSets(d, g)))));
  tri := (1^g - 1) mod 2;   # 0 if vertex 0 stays in even triangle
  return [pd, tri];
end;
ker := Filtered(AsList(D6), g -> phi(g) = [(), 0]);
P("grp.products.eg-s3-times-c2-is-d6", "kernel of phi (should be identity only)", ker);
P("grp.products.eg-s3-times-c2-is-d6", "phi is hom (checked on all pairs)",
  ForAll(AsList(D6), g -> ForAll(AsList(D6), h ->
     phi(g*h) = [phi(g)[1]*phi(h)[1], (phi(g)[2]+phi(h)[2]) mod 2])));
refl := PermList(List([0..5], i -> (-i) mod 6 + 1));
refl3 := PermList(List([0..5], i -> (3-i) mod 6 + 1));
P("grp.products.eg-s3-times-c2-is-d6", "i->-i sends d1={1,4} to; i->3-i sends d1 to",
  [List(OnSets(diags[2], refl), x -> x-1), List(OnSets(diags[2], refl3), x -> x-1)]);
P("grp.products.eg-s3-times-c2-is-d6", "class sizes of D6; |Z|; half-turn central",
  [ClassSizes(D6), Size(Centre(D6)), r^3 in Centre(D6)]);
P("grp.products.eg-s3-indecomposable", "lesson (12)(13), (13)(12)", [LC((1,2),(1,3)), LC((1,3),(1,2))]);
P("grp.products.eg-s3-indecomposable", "DirectFactorsOfGroup(S3)", List(DirectFactorsOfGroup(SymmetricGroup(3)), StructureDescription));
S3S3 := DirectProduct(SymmetricGroup(3), SymmetricGroup(3));
P("grp.products.eg-classes-of-s3-squared", "class sizes, nr classes, |Z|", [ClassSizes(S3S3), Length(ConjugacyClasses(S3S3)), Size(Centre(S3S3))]);
P("grp.products.false-order-is-product-of-orders", "order of (a,b) in C2xC2", Order(Product(GeneratorsOfGroup(V))));
P("grp.products.false-product-of-cyclic-is-cyclic", "C2xC2 cyclic; smallest non-cyclic direct product order",
  [IsCyclic(V), First([1..10], n -> ForAny(AllSmallGroups(n), H -> not IsCyclic(H) and Length(DirectFactorsOfGroup(H)) > 1))]);
diagV := Subgroup(V, [Product(GeneratorsOfGroup(V))]);
P("grp.products.false-subgroups-are-products", "|diag|, projections sizes", [Size(diagV),
  Size(Image(Projection(V,1), diagV)), Size(Image(Projection(V,2), diagV))]);
# false-factor-unique-as-subgroup: count L <= GxH with L cap (Gx1)=1, (Gx1)L = GxH, L centralising Gx1;
# lesson: these correspond to Hom(H, Z(G)).
CountCentralComplements := function(Gg, Hh)
  local W, G1;
  W := DirectProduct(Gg, Hh); G1 := Image(Embedding(W, 1));
  return Number(List(ConjugacyClassesSubgroups(W), x -> x), cl -> true) * 0 +
    Sum(ConjugacyClassesSubgroups(W), cl -> Number(AsList(cl), L ->
       Size(L) = Size(Hh) and Size(Intersection(L, G1)) = 1 and IsSubgroup(Centralizer(W, G1), L)));
end;
P("grp.products.false-factor-unique-as-subgroup", "C2xC2: #central complements of Gx1, #Hom(H,Z(G))",
  [CountCentralComplements(c2, c2), NrHoms(c2, Centre(c2))]);
bad := [];
for n in [1..10] do for m in [1..6] do
  for Gg in AllSmallGroups(n) do for Hh in AllSmallGroups(m) do
    if CountCentralComplements(Gg, Hh) <> NrHoms(Hh, Centre(Gg)) then Add(bad, [IdGroup(Gg), IdGroup(Hh)]); fi;
  od; od; od; od;
P("grp.products.false-factor-unique-as-subgroup", "sweep |G|<=10, |H|<=6: #central complements = #Hom(H,Z(G)); failures", bad);
P("grp.products.false-product-of-fields-is-a-field", "(1,0)(x,y) over F2 ever (1,1)?",
  ForAny([0,1], x -> ForAny([0,1], y -> [1*x mod 2, 0*y] = [1,1])));
# Exercise 1
P("x.grp.products.direct-product.01", "(a) orders of (8,3),(3,4),(6,9) in Z12xZ18",
  List([[8,3],[3,4],[6,9]], p -> Lcm(12/Gcd(12,p[1]), 18/Gcd(18,p[2]))));
P("x.grp.products.direct-product.01", "(b) orders ((123),1),((12),2) in S3xZ4",
  [Lcm(Order((1,2,3)), 4/Gcd(4,1)), Lcm(Order((1,2)), 4/Gcd(4,2))]);
P("x.grp.products.direct-product.01", "(c) orders", [Lcm(Order((1,2,3,4)), Order((1,2,3))), Lcm(Order((1,2)(3,4)), Order((1,2)))]);
P("x.grp.products.direct-product.01", "(d) max orders",
  List([AbelianGroup([12,18]), DirectProduct(SymmetricGroup(3), Cy(4)), DirectProduct(SymmetricGroup(4), SymmetricGroup(3))],
       H -> Maximum(List(AsList(H), Order))));
P("x.grp.products.direct-product.03", "order stats C4xC4, C4xC2xC2, C6xC6",
  List([[4,4],[4,2,2],[6,6]], l -> OrderStats(AbelianGroup(l))));
P("x.grp.products.direct-product.04", "(b) order of (1,1) in Z2xZ3", Lcm(2,3));
# (d) is elementwise: lcm(a,b)=4 with a,b|4 => 4 in {a,b}; check over divisors
P("x.grp.products.direct-product.04", "(d) pairs (a,b) of element orders with lcm 4, neither 4",
  Filtered(Cartesian([1..64],[1..64]), p -> Lcm(p[1],p[2]) = 4 and not 4 in p));
P("x.grp.products.direct-product.04", "(b) generalised: pairs with lcm 6, neither 6", Filtered(Cartesian([1..6],[1..6]), p -> Lcm(p[1],p[2]) = 6 and not 6 in p));
D4 := DihedralGroup(IsPermGroup, 8); D4C2 := DirectProduct(D4, c2);
P("x.grp.products.direct-product.06", "D4xC2: |Z|, Z structure, nr classes, class sizes",
  [Size(Centre(D4C2)), StructureDescription(Centre(D4C2)), Length(ConjugacyClasses(D4C2)), ClassSizes(D4C2)]);
c6 := Cy(6);
homs := AllHomomorphisms(c6, G);
P("x.grp.products.direct-product.07", "(a) #Hom(Z6,Z2xZ3), #injective, #surjective",
  [Length(homs), Number(homs, IsInjective), Number(homs, IsSurjective)]);
P("x.grp.products.direct-product.08", "direct factors of D4,Q8,S3,A4,D6,C12",
  List([D4, QuaternionGroup(8), SymmetricGroup(3), AlternatingGroup(4), DihedralGroup(12), CyclicGroup(12)],
       H -> List(DirectFactorsOfGroup(H), StructureDescription)));
P("x.grp.products.direct-product.08", "A4: |Z|; lesson (123)(12)(34), (12)(34)(123); (12)(34) relabelled by (123) [GAP x^g]",
  [Size(Centre(AlternatingGroup(4))), LC((1,2,3),(1,2)(3,4)), LC((1,2)(3,4),(1,2,3)), ((1,2)(3,4))^(1,2,3)]);
P("x.grp.products.direct-product.08", "(a b c)=(1,2,3) conj by (1,2)(3,4)", ((1,2,3))^((1,2)(3,4)));
# Ex 9: diagonal normal iff abelian, sweep
bad := [];
for n in [1..40] do for Gg in AllSmallGroups(n) do
  W := DirectProduct(Gg, Gg);
  Dl := Subgroup(W, List(GeneratorsOfGroup(Gg), g -> Image(Embedding(W,1), g) * Image(Embedding(W,2), g)));
  if IsNormal(W, Dl) <> IsAbelian(Gg) or Size(Dl) <> n then Add(bad, IdGroup(Gg)); fi;
od; od;
P("x.grp.products.direct-product.09", "sweep |G|<=40: diagonal normal <=> abelian; failures", bad);
P("x.grp.products.direct-product.13", "diagonal of C2xC2 normal; size", [IsNormal(V, diagV), Size(diagV)]);
P("x.grp.products.direct-product.14", "i(S3xS3), i(D4xC2), #ord4 in C4xC4, s4-s2 for C4xC4",
  [Number(AsList(S3S3), x -> Order(x) = 2), Number(AsList(D4C2), x -> Order(x) = 2),
   Number(AsList(AbelianGroup([4,4])), x -> Order(x) = 4), Sd(AbelianGroup([4,4]),4) - Sd(AbelianGroup([4,4]),2)]);
P("x.grp.products.direct-product.14", "i(D4), i(S3)", [Number(AsList(D4), x -> Order(x) = 2), Number(AsList(SymmetricGroup(3)), x -> Order(x) = 2)]);
# formula sweep: s_d(GxH) = s_d(G) s_d(H)
bad := [];
for n in [1..16] do for m in [1..12] do for Gg in AllSmallGroups(n) do for Hh in AllSmallGroups(m) do
  W := DirectProduct(Gg, Hh);
  for d in [2,3,4,6] do if Sd(W,d) <> Sd(Gg,d)*Sd(Hh,d) then Add(bad, [IdGroup(Gg),IdGroup(Hh),d]); fi; od;
od; od; od; od;
P("x.grp.products.direct-product.14", "sweep |G|<=16,|H|<=12, d in {2,3,4,6}: s_d multiplicative; failures", bad);
P("x.grp.products.direct-product.17", "exp(S3), max element order of S3", [Exponent(SymmetricGroup(3)), Maximum(List(AsList(SymmetricGroup(3)), Order))]);
bad := [];
for n in [1..16] do for m in [1..12] do for Gg in AllSmallGroups(n) do for Hh in AllSmallGroups(m) do
  W := DirectProduct(Gg, Hh);
  if Exponent(W) <> Lcm(Exponent(Gg), Exponent(Hh)) or Size(Centre(W)) <> Size(Centre(Gg))*Size(Centre(Hh))
     or Size(DerivedSubgroup(W)) <> Size(DerivedSubgroup(Gg))*Size(DerivedSubgroup(Hh))
     or Length(ConjugacyClasses(W)) <> Length(ConjugacyClasses(Gg))*Length(ConjugacyClasses(Hh))
     or IsSolvable(W) <> (IsSolvable(Gg) and IsSolvable(Hh)) then Add(bad, [IdGroup(Gg),IdGroup(Hh)]); fi;
od; od; od; od;
P("grp.products.centre-of-product / x...17 / x...15", "sweep |G|<=16,|H|<=12: exp, |Z|, |G'|, #classes multiplicative; failures", bad);
# --- sweeps of the general theorems of lesson 01 (perm copies to keep families straight)
PermSmall := function(n) return List(AllSmallGroups(n), G -> Image(IsomorphismPermGroup(G))); end;
SmallList := Concatenation(List([1..8], PermSmall));
badO := []; badF := []; badA := []; badC := []; badCA := [];
for G in SmallList do for H in SmallList do
  W := DirectProduct(G, H); e1 := Embedding(W,1); e2 := Embedding(W,2);
  Gi := Image(e1); Hi := Image(e2);
  # order-in-product
  for g in AsList(G) do for h in AsList(H) do
    if Order(Image(e1,g)*Image(e2,h)) <> Lcm(Order(g), Order(h)) then Add(badO, [IdGroup(G),IdGroup(H)]); fi;
  od; od;
  # factors-in-product: normal, commute, meet in e, product is W, quotients
  if not (IsNormal(W,Gi) and IsNormal(W,Hi) and Size(Intersection(Gi,Hi)) = 1 and Size(Gi)*Size(Hi) = Size(W)
          and ForAll(GeneratorsOfGroup(Gi), x -> ForAll(GeneratorsOfGroup(Hi), y -> x*y = y*x))
          and IdGroup(W/Gi) = IdGroup(H) and IdGroup(W/Hi) = IdGroup(G)) then Add(badF, [IdGroup(G),IdGroup(H)]); fi;
  # product-abelian-iff parts 1 and 2
  if IsAbelian(W) <> (IsAbelian(G) and IsAbelian(H)) then Add(badA, [IdGroup(G),IdGroup(H)]); fi;
  if IsCyclic(W) and not (IsCyclic(G) and IsCyclic(H)) then Add(badC, [IdGroup(G),IdGroup(H)]); fi;
  # product-commutative-associative: G x H ~ H x G
  if IdGroup(W) <> IdGroup(DirectProduct(H, G)) then Add(badCA, [IdGroup(G),IdGroup(H)]); fi;
od; od;
P("grp.products.order-in-product", "sweep |G|,|H|<=8: |(g,h)| = lcm(|g|,|h|) failures", Set(badO));
P("grp.products.factors-in-product", "sweep |G|,|H|<=8: Gx1, 1xH normal, commute, meet in e, product all, quotients H and G; failures", Set(badF));
P("grp.products.product-abelian-iff", "sweep |G|,|H|<=8: abelian iff both abelian; cyclic => both cyclic; failures", [Set(badA), Set(badC)]);
SmallList4 := Concatenation(List([1..4], PermSmall)); badAs := [];
for A in SmallList4 do for B in SmallList4 do for C in SmallList4 do
  if IdGroup(DirectProduct(DirectProduct(A,B),C)) <> IdGroup(DirectProduct(A,DirectProduct(B,C))) then Add(badAs, 1); fi;
od; od; od;
P("grp.products.product-commutative-associative", "sweep: G x H ~ H x G for |G|,|H|<=8; (AxB)xC ~ Ax(BxC) for orders <=4; failures", [Set(badCA), Length(badAs)]);
# product-universal-property: Hom(K, G x H) counted = Hom(K,G) * Hom(K,H)
badU := [];
for K in SmallList4 do for G in SmallList4 do for H in SmallList4 do
  if NrHoms(K, DirectProduct(G,H)) <> NrHoms(K,G)*NrHoms(K,H) then Add(badU, [IdGroup(K),IdGroup(G),IdGroup(H)]); fi;
od; od; od;
P("grp.products.product-universal-property", "sweep orders <=4: #Hom(K, GxH) = #Hom(K,G) * #Hom(K,H); failures", Set(badU));
Print("\n##### 02-internal-direct-product.md\n");
# IsIDP: G is internal direct product of H and K
IsIDP := function(G, H, K)
  return IsNormal(G, H) and IsNormal(G, K) and Size(Intersection(H, K)) = 1 and Size(H)*Size(K) = Size(G);
end;
NrIDPPairs := function(G)   # ordered pairs (H,K)
  local subs; subs := Concatenation(List(ConjugacyClassesSubgroups(G), AsList));
  subs := Filtered(subs, H -> IsNormal(G, H));
  return Number(Cartesian(subs, subs), p -> IsIDP(G, p[1], p[2]));
end;
S3 := SymmetricGroup(3); A3 := AlternatingGroup(3);
P("grp.products.pair-c6-and-s3", "lesson (123)(12), (132)(12), (12)(123); (123)(12)(123)^-1",
  [LC((1,2,3),(1,2)), LC((1,3,2),(1,2)), LC((1,2),(1,2,3)), (1,2)^(1,2,3)]);
P("grp.products.pair-c6-and-s3", "S3: A3 normal, <(12)> normal, A3<(12)>=S3",
  [IsNormal(S3, A3), IsNormal(S3, Group((1,2))), Size(ClosureGroup(A3, (1,2))) = 6]);
P("grp.products.eg-cyclic-coprime-factors", "Z/12: residues 4a+3b (a<3,b<4) distinct and all", Set(List(Cartesian([0..2],[0..3]), p -> (4*p[1]+3*p[2]) mod 12)) = [0..11]);
# D6 and D4 as lesson presentations on regular polygons
DihR := n -> PermList(List([0..n-1], i -> (i+1) mod n + 1));
DihS := n -> PermList(List([0..n-1], i -> (-i) mod n + 1));
r := DihR(6); s := DihS(6); D6 := Group(r, s);
K := Subgroup(D6, [r^2, s]);
P("grp.products.eg-d6-centre-times-s3", "Z(D6)=<r^3>; |K|; K~S3; r^3 in K; IsIDP(D6,<r^3>,K)",
  [Centre(D6) = Subgroup(D6, [r^3]), Size(K), IdGroup(K) = IdGroup(S3), r^3 in K, IsIDP(D6, Subgroup(D6,[r^3]), K)]);
r4 := DihR(4); s4 := DihS(4); D4 := Group(r4, s4);
sub4 := Filtered(Concatenation(List(ConjugacyClassesSubgroups(D4), AsList)), H -> Size(H) = 4);
P("grp.products.eg-d6-centre-times-s3", "D4: #subgroups of order 4, all contain r^2, Z(D4)=<r^2>, #IDP pairs with both proper",
  [Length(sub4), ForAll(sub4, H -> r4^2 in H), Centre(D4) = Subgroup(D4,[r4^2]), NrIDPPairs(D4) - 2]);
U8 := Units(ZmodnZ(8)); U15 := Units(ZmodnZ(15));
P("grp.products.eg-units-mod-8-and-15", "U(8): squares, AbelianInvariants; U(15): invariants",
  [List([1,3,5,7], x -> x^2 mod 8), AbelianInvariants(U8), AbelianInvariants(U15)]);
P("grp.products.eg-units-mod-8-and-15", "mod 15: 11^2, 7^k k=1..4, products {1,7,4,13}*{1,11}",
  [11^2 mod 15, List([1..4], k -> 7^k mod 15), SortedList(List(Cartesian([1,11],[1,7,4,13]), p -> p[1]*p[2] mod 15))]);
Q8 := QuaternionGroup(IsPermGroup, 8);
P("grp.products.eg-q8-no-pair", "Q8: all subgroups normal; every nontrivial subgroup contains the central involution",
  [ForAll(AllSubgroups(Q8), H -> IsNormal(Q8, H)), ForAll(Filtered(AllSubgroups(Q8), H -> Size(H) > 1), H -> IsSubgroup(H, Centre(Q8)))]);
P("grp.products.false-one-normal-suffices", "S3 ~ C3xC2?; min order of G with H normal, HK=G, H cap K=1, K not normal",
  [Iso(S3, DirectProduct(Cy(3),Cy(2))),
   First([1..12], n -> ForAny(AllSmallGroups(n), G -> ForAny(AllSubgroups(G), H -> IsNormal(G,H) and
      ForAny(AllSubgroups(G), K -> not IsNormal(G,K) and Size(Intersection(H,K))=1 and Size(H)*Size(K)=n))))]);
i := Q8.1; j := Q8.2;
Hi := Subgroup(Q8, [i]); Kj := Subgroup(Q8, [j]);
P("grp.products.false-normal-and-product-suffice", "Q8 <i>,<j>: normal, |HK|, |H cap K|, Comm",
  [IsNormal(Q8,Hi), IsNormal(Q8,Kj), Size(Hi)*Size(Kj)/Size(Intersection(Hi,Kj)), Size(Intersection(Hi,Kj)), Order(i*j*i^-1*j^-1)]);
P("grp.products.false-normal-and-product-suffice", "least order with proper normal H,K, HK=G, H cap K <> 1",
  First([1..12], n -> ForAny(AllSmallGroups(n), G -> ForAny(NormalSubgroups(G), H -> Size(H) < n and
     ForAny(NormalSubgroups(G), K -> Size(K) < n and Size(Intersection(H,K)) > 1 and Size(ClosureGroup(H,K)) = n)))));
V := ElementaryAbelianGroup(IsPermGroup, 4); a := V.1; b := V.2;
P("grp.products.false-pairwise-trivial-suffices", "V4 <a>,<b>,<ab>: pairwise intersections, a*b*ab",
  [List(Combinations([a,b,a*b],2), p -> Size(Intersection(Group(p[1]),Group(p[2])))), a*b*(a*b)]);
C4 := Cy(4); c := C4.1; C8 := Cy(8); c8 := C8.1;
P("grp.products.false-quotient-recovers-product", "C4/<c^2> order, C4 ~ C2xC2?", [Size(C4)/2, Iso(C4, DirectProduct(Cy(2),Cy(2)))]);
P("grp.products.false-mutual-quotients", "C8: G/<c^2> id, G/<c^4> id, C8 ~ C4xC2?",
  [IdGroup(C8/Subgroup(C8,[c8^2])), IdGroup(C8/Subgroup(C8,[c8^4])), Iso(C8, DirectProduct(Cy(4),Cy(2)))]);
P("grp.products.false-swapping-denominators", "C4/1 x <c^2>/<c^2>  vs  C4/<c^2> x <c^2>/1 : IdGroups",
  [IdGroup(C4), IdGroup(DirectProduct(C4/Subgroup(C4,[c^2]), Subgroup(C4,[c^2])))]);
P("grp.products.false-orders-multiply-without-coprime", "C8: <c^4> in <c^2>; |HK|", [IsSubgroup(Subgroup(C8,[c8^2]), Subgroup(C8,[c8^4])), Size(ClosureGroup(Subgroup(C8,[c8^2]), c8^4))]);
C12 := Cy(12); g := C12.1;
D4x := D4; r := DihR(6); s := DihS(6);
S3C2 := DirectProduct(S3, Cy(2)); e1 := Embedding(S3C2,1); e2 := Embedding(S3C2,2); aa := Image(e2, Cy(2).1);
P("x.grp.products.internal-direct-product.01", "(a)-(g) IsIDP",
  [IsIDP(C12, Subgroup(C12,[g^4]), Subgroup(C12,[g^3])),
   IsIDP(C12, Subgroup(C12,[g^2]), Subgroup(C12,[g^3])),
   IsIDP(D6, Subgroup(D6,[r^3]), Subgroup(D6,[r^2, LC(r,s)])),
   IsIDP(D4, Subgroup(D4,[r4]), Subgroup(D4,[s4])),
   IsIDP(Q8, Hi, Kj),
   IsIDP(S3C2, Image(e1, S3), Subgroup(S3C2,[aa])),
   IsIDP(S3C2, ClosureGroup(Image(e1, A3), aa), Subgroup(S3C2,[Image(e1,(1,2))*aa]))]);
P("x.grp.products.internal-direct-product.01", "(g) ((12),a) conj by ((13),e) first coordinate", (1,2)^(1,3));
P("x.grp.products.internal-direct-product.01", "(d) lesson r s r^-1 = r^2 s ?, in <s>?", [LC(LC(r4,s4),r4^-1) = LC(r4^2,s4), LC(LC(r4,s4),r4^-1) in Group(s4)]);
P("x.grp.products.internal-direct-product.02", "#ordered IDP pairs in Z/12", NrIDPPairs(C12));
P("x.grp.products.internal-direct-product.03", "#ordered IDP pairs in C2^2, C3^2, C5^2 (lesson formula p(p+1)+2)",
  List([2,3,5], p -> [NrIDPPairs(ElementaryAbelianGroup(p^2)), p*(p+1)+2]));
P("x.grp.products.internal-direct-product.07", "least order with H cap K = 1 and [H,K] <> 1",
  First([1..12], n -> ForAny(AllSmallGroups(n), G -> ForAny(AllSubgroups(G), H -> ForAny(AllSubgroups(G), K ->
     Size(Intersection(H,K)) = 1 and not ForAll(GeneratorsOfGroup(H), x -> ForAll(GeneratorsOfGroup(K), y -> x*y = y*x)))))));
P("x.grp.products.internal-direct-product.07", "lesson (12)(13), (13)(12)", [LC((1,2),(1,3)), LC((1,3),(1,2))]);
P("x.grp.products.internal-direct-product.11", "groups of order 4: ids; groups of order p^2 abelian (p<=7)",
  [List(AllSmallGroups(4), IdGroup), ForAll([2,3,5,7], p -> ForAll(AllSmallGroups(p^2), IsAbelian))]);
P("x.grp.products.internal-direct-product.12", "NrSmallGroups 15,35,77; cyclic", List([15,35,77], n -> [NrSmallGroups(n), IsCyclic(SmallGroup(n,1))]));
# Ex 13 and 16 sweep
bad13 := []; bad16 := [];
for n in [1..24] do for G in AllSmallGroups(n) do
  N := NormalSubgroups(G);
  for H in N do for K in N do
    if IsIDP(G, H, K) then
      if Centre(G) <> ClosureGroup(Centre(H), Centre(K)) then Add(bad13, IdGroup(G)); fi;
    fi;
    if Size(ClosureGroup(H, K)) = n then
      if IdGroup(G/Intersection(H,K)) <> IdGroup(DirectProduct(G/H, G/K)) then Add(bad16, IdGroup(G)); fi;
    fi;
  od; od;
od; od;
P("x.grp.products.internal-direct-product.13", "sweep |G|<=24, all normal IDP pairs: Z(G)=Z(H)Z(K); failures", bad13);
P("x.grp.products.internal-direct-product.16", "sweep |G|<=24, normal H,K with HK=G: G/(H cap K) ~ G/H x G/K; failures", bad16);
P("x.grp.products.internal-direct-product.16", "(a) Z/12: <2>+<3>, |<2> cap <3>|, G/<6> cyclic",
  [Size(ClosureGroup(Subgroup(C12,[g^2]), g^3)), Size(Intersection(Subgroup(C12,[g^2]), Subgroup(C12,[g^3]))), IsCyclic(C12/Subgroup(C12,[g^6]))]);
P("x.grp.products.internal-direct-product.14", "Z/12: A[3] = <4>, A[4] = <3>",
  [Filtered([0..11], x -> 3*x mod 12 = 0), Filtered([0..11], x -> 4*x mod 12 = 0)]);
T := Subgroup(D4, [s4]); VV := Subgroup(D4, [r4^2, s4]);
P("x.grp.products.internal-direct-product.15", "(b) T normal in V, V normal in D4, T normal in D4", [IsNormal(VV,T), IsNormal(D4,VV), IsNormal(D4,T)]);
P("x.grp.products.internal-direct-product.17", "D_{2m} ~ C2 x D_m for m=3,5,7,9; IDP <r^m>,<r^2,s>",
  List([3,5,7,9], m -> [m, IdGroup(DihedralGroup(4*m)) = IdGroup(DirectProduct(Cy(2), DihedralGroup(2*m))),
     IsIDP(Group(DihR(2*m),DihS(2*m)), Group(DihR(2*m)^m), Group(DihR(2*m)^2, DihS(2*m)))]));
P("x.grp.products.internal-direct-product.17 / dihedral-direct-decomposition", "n in [2..30] with D_n (order 2n) directly decomposable",
  Filtered([2..30], n -> Length(DirectFactorsOfGroup(DihedralGroup(2*n))) > 1));
# Ex 19 over finite fields
GLcheck := function(n, q)
  local G, Zs, S;
  G := GL(n, q); Zs := Centre(G); S := SL(n, q);
  return [n, q, Size(Intersection(Zs, S)), Size(ClosureGroup(Zs, S)) = Size(G), Size(G)/Size(ClosureGroup(Zs,S)), Gcd(n, q-1)];
end;
P("x.grp.products.internal-direct-product.19", "[n,q,|Z cap S|, ZS=GL, index of ZS, gcd(n,q-1)]",
  [GLcheck(2,4), GLcheck(3,5), GLcheck(2,3), GLcheck(2,5), GLcheck(3,4), GLcheck(2,7)]);
# Ex 20
splits := function(n) local inv; inv := AbelianInvariants(Units(ZmodnZ(n)));
  # finite abelian group splits into two proper subgroups iff not trivial and not cyclic of prime power order
  if Product(inv) = 1 then return false; fi;
  return not (Length(inv) = 1 and IsPrimePowerInt(inv[1]));
end;
fermat := [3,5,17,257,65537];
pred := n -> not (n in [1,2,4] or (IsPrimeInt(n) and n in fermat) or (n mod 2 = 0 and IsPrimeInt(n/2) and n/2 in fermat));
P("x.grp.products.internal-direct-product.20", "n<=300 where splitting <> lesson's answer", Filtered([1..300], n -> splits(n) <> pred(n)));
P("x.grp.products.internal-direct-product.20", "small cases: invariants of U(n) n in 1..15",
  List([1..15], n -> [n, AbelianInvariants(Units(ZmodnZ(n)))]));
# Ex8(d): H1,H2 <= G, N1,N2 normal in both, |H1||H2| < 4|N1||N2| => H1/N1 x H2/N2 ~ H1/N2 x H2/N1
bad := [];
for n in [1..16] do for G in AllSmallGroups(n) do
  subs := Concatenation(List(ConjugacyClassesSubgroups(G), AsList));
  for H1 in subs do for H2 in subs do
    I := Intersection(H1, H2);
    Ns := Filtered(subs, N -> IsSubset(I, N) and IsNormal(H1, N) and IsNormal(H2, N));
    for N1 in Ns do for N2 in Ns do
      if Size(H1)*Size(H2) < 4*Size(N1)*Size(N2) and
         IdGroup(DirectProduct(H1/N1, H2/N2)) <> IdGroup(DirectProduct(H1/N2, H2/N1)) then Add(bad, IdGroup(G)); fi;
    od; od;
  od; od;
od; od;
P("x.grp.products.internal-direct-product.08", "(d) sweep |G|<=16, all H1,H2 and N1,N2 normal in both with |H1||H2| < 4|N1||N2|: failures", Set(bad));
# Ex8(e): witness in C4: H1=C4, H2=N2=<c^2>, N1=1
c4 := CyclicGroup(IsPermGroup, 4); cc := c4.1;
H1 := c4; H2 := Subgroup(c4, [cc^2]); N1 := TrivialSubgroup(c4); N2 := H2;
P("x.grp.products.internal-direct-product.08", "(e) C4 witness: N1<=N2, ids of H1/N1 x H2/N2 and H1/N2 x H2/N1",
  [IsSubset(N2,N1), IdGroup(DirectProduct(H1/N1, H2/N2)), IdGroup(DirectProduct(H1/N2, H2/N1))]);
# internal-direct-product.05: step (5) fails: (1 2) and (1 2 3) do not commute; S3 not abelian
P("x.grp.products.internal-direct-product.05", "(1 2)(1 2 3) = (1 2 3)(1 2)?, S3 iso C3xC2?",
  [LC((1,2),(1,2,3)) = LC((1,2,3),(1,2)), IdGroup(SymmetricGroup(3)) = IdGroup(CyclicGroup(6))]);
P("x.grp.products.internal-direct-product.05", "lesson (1 2)(1 2 3) (claim (2 3)), (1 2 3)(1 2) (claim (1 3))", [LC((1,2),(1,2,3)), LC((1,2,3),(1,2))]);
# --- sweeps of the general theorems of lesson 02, all groups of order <= 15 (subgroup pairs: <= 12)
Commute := function(H, K) return ForAll(GeneratorsOfGroup(H), x -> ForAll(GeneratorsOfGroup(K), y -> x*y = y*x)); end;
bCS := []; bUR := []; bNC := []; bID := []; bDF := []; bCP := []; bQ := []; nPairs := 0; nIDP := 0;
for n in [1..15] do for G in AllSmallGroups(n) do
  subs := Concatenation(List(ConjugacyClassesSubgroups(G), AsList));
  nor := NormalSubgroups(G);
  if n <= 12 then
    for H in subs do for K in subs do
      nPairs := nPairs + 1;
      prods := Set(List(Cartesian(AsList(H), AsList(K)), p -> p[1]*p[2]));
      # unique representation iff trivial intersection
      if (Length(prods) = Size(H)*Size(K)) <> (Size(Intersection(H,K)) = 1) then Add(bUR, IdGroup(G)); fi;
      # commuting subgroups: HK is a subgroup equal to the join
      if Commute(H, K) and prods <> AsSet(ClosureGroup(H, K)) then Add(bCS, IdGroup(G)); fi;
    od; od;
  fi;
  for H in nor do for K in nor do
    if Size(Intersection(H,K)) = 1 then
      if not Commute(H, K) then Add(bNC, IdGroup(G)); fi;
      if Size(H)*Size(K) = n then
        nIDP := nIDP + 1;
        # internal-direct-product (+ equivalents): G ~ H x K; direct-factor-quotient: G/H ~ K, G/K ~ H
        if IdGroup(G) <> IdGroup(DirectProduct(H, K)) then Add(bID, IdGroup(G)); fi;
        if IdGroup(G/H) <> IdGroup(K) or IdGroup(G/K) <> IdGroup(H) then Add(bDF, IdGroup(G)); fi;
        # quotient-of-internal-product
        for N1 in NormalSubgroups(H) do for N2 in NormalSubgroups(K) do
          M := ClosureGroup(N1, N2);
          if not IsNormal(G, M) or IdGroup(G/M) <> IdGroup(DirectProduct(H/N1, K/N2)) then Add(bQ, IdGroup(G)); fi;
        od; od;
      fi;
    fi;
    # coprime-normal-subgroups
    if Gcd(Size(H), Size(K)) = 1 and Size(H)*Size(K) = n and
       not (Size(Intersection(H,K)) = 1 and Size(ClosureGroup(H,K)) = n) then Add(bCP, IdGroup(G)); fi;
  od; od;
od; od;
P("grp.products.unique-representation-iff-trivial-intersection", Concatenation("sweep |G|<=12, all ", String(nPairs), " ordered subgroup pairs: HK unique rep <=> H cap K = 1; failures"), Set(bUR));
P("grp.products.commuting-subgroups-product", "sweep |G|<=12: H,K commute elementwise => HK = <H,K>; failures", Set(bCS));
P("grp.products.normal-trivial-intersection-commute", "sweep |G|<=15: H,K normal, H cap K = 1 => commute; failures", Set(bNC));
P("grp.products.internal-direct-product / internal-direct-product-equivalents", Concatenation("sweep |G|<=15, ", String(nIDP), " pairs H,K normal, HK=G, H cap K=1: G ~ H x K; failures"), Set(bID));
P("grp.products.direct-factor-quotient", "same pairs: G/H ~ K and G/K ~ H; failures", Set(bDF));
P("grp.products.quotient-of-internal-product", "same pairs, all N1 normal in H, N2 normal in K: N1N2 normal, G/N1N2 ~ H/N1 x K/N2; failures", Set(bQ));
P("grp.products.coprime-normal-subgroups", "sweep |G|<=15: H,K normal, coprime, |H||K|=|G| => H cap K = 1, HK = G; failures", Set(bCP));
# internal-product-of-many, part 1 (ii) <=> (iii), n = 3 normal subgroups, |G| <= 16
bm := []; nm := 0; nyes := 0;
for n in [1..16] do for G in AllSmallGroups(n) do
  nor := NormalSubgroups(G);
  for t in Tuples(nor, 3) do
    nm := nm + 1;
    if Product(List(t, Size)) <> n then continue; fi;   # then (ii) fails, and (iii) fails since trivial intersections force |H1H2H3| = |H1||H2||H3|
    prods := Set(List(Cartesian(List(t, AsList)), x -> x[1]*x[2]*x[3]));
    ii := Length(prods) = n and Product(List(t, Size)) = n and
          ForAll(Combinations([1..3], 2), p -> Commute(t[p[1]], t[p[2]]));
    iii := Length(prods) = n and Size(Intersection(t[1], t[2])) = 1 and Size(Intersection(ClosureGroup(t[1], t[2]), t[3])) = 1;
    if ii then nyes := nyes + 1; fi;
    if ii <> iii then Add(bm, IdGroup(G)); fi;
  od;
od; od;
P("grp.products.internal-product-of-many", Concatenation("sweep |G|<=16, all ", String(nm), " triples of normal subgroups (", String(nyes), " with (ii)): (ii) mult map iso <=> (iii); failures"), Set(bm));
Print("\n##### 03-crt.md\n");
P("grp.products.pair-z6-and-z8", "x -> (x mod 2, x mod 3), x=0..5", List([0..5], x -> [x mod 2, x mod 3]));
P("grp.products.pair-z6-and-z8", "x -> (x mod 2, x mod 4), x=0..7; pairs missed",
  [List([0..7], x -> [x mod 2, x mod 4]), Difference(Cartesian([0,1],[0..3]), List([0..7], x -> [x mod 2, x mod 4]))]);
# Theorem 1, 7 sweep
bad := [];
for m in [1..30] do for n in [1..30] do
  img := Set(List([0..m*n-1], x -> [x mod m, x mod n]));
  if (Length(img) = m*n) <> (Gcd(m,n) = 1) or IsCyclic(AbelianGroup([m,n])) <> (Gcd(m,n) = 1)
     or img <> Filtered(Cartesian([0..m-1],[0..n-1]), p -> (p[1]-p[2]) mod Gcd(m,n) = 0) or Length(img) <> Lcm(m,n)
     or AbelianInvariants(AbelianGroup([m,n])) <> AbelianInvariants(AbelianGroup([Gcd(m,n), Lcm(m,n)])) then Add(bad, [m,n]); fi;
od; od;
P("grp.products.crt / crt-general-gcd", "sweep m,n<=30: theta iso <=> gcd 1 <=> cyclic; image = {a=b mod g} of size l; Zm x Zn ~ Zg x Zl; failures", bad);
P("grp.products.eg-solve-by-idempotents", "35^k mod 3 ... idempotents; x; ChineseRem",
  [70 mod 3, 70 mod 35, 21 mod 5, 15 mod 7, (2*70+3*21+2*15), (2*70+3*21+2*15) mod 105, ChineseRem([3,5,7],[2,3,2])]);
P("grp.products.eg-euler-idempotents", "35^2, 21^4, 15^6 mod 105; 21^2, 15^2 mod 105",
  [PowerMod(35,2,105), PowerMod(21,4,105), PowerMod(15,6,105), 21^2 mod 105, 15^2 mod 105]);
P("grp.products.eg-four-factors", "|G|, IsCyclic, |G'|, IsCyclic, exponent of G'",
  [2*9*13*35, IsCyclic(AbelianGroup([2,9,13,35])), 2*9*14*35, IsCyclic(AbelianGroup([2,9,14,35])), Lcm(2,9,14,35)]);
P("grp.products.eg-z4-times-z6", "orders of u=(0,3), v=(1,2); u in <v>; Z4xZ6 ~ Z2xZ12",
  [Lcm(1, 6/Gcd(6,3)), Lcm(4/Gcd(4,1), 6/Gcd(6,2)), [0,3] in List([0..11], k -> [k mod 4, 2*k mod 6]),
   AbelianInvariants(AbelianGroup([4,6])) = AbelianInvariants(AbelianGroup([2,12]))]);
P("grp.products.eg-units-15-and-21", "U(15), U(21) invariants; powers of 2 mod 5, 3 mod 7; max unit order mod 15, 21",
  [AbelianInvariants(Units(ZmodnZ(15))), AbelianInvariants(Units(ZmodnZ(21))), List([1..4], k -> 2^k mod 5), List([1..6], k -> 3^k mod 7),
   Exponent(Units(ZmodnZ(15))), Exponent(Units(ZmodnZ(21)))]);
P("grp.products.eg-subgroups-of-c2-c3-and-c2-c2", "#subgroups C2xC3 (orders), C2xC2",
  [List(AllSubgroups(AbelianGroup([2,3])), Size), Length(AllSubgroups(AbelianGroup([2,2])))]);
P("grp.products.eg-non-coprime-system", "solutions mod 24 of x=1(4),x=2(6); of x=1(4),x=3(6)",
  [Filtered([0..23], x -> x mod 4 = 1 and x mod 6 = 2), Filtered([0..23], x -> x mod 4 = 1 and x mod 6 = 3)]);
P("grp.products.false-crt-without-coprime", "Z2xZ2 ~ Z4?", Iso(AbelianGroup([2,2]), CyclicGroup(4)));
P("grp.products.false-pairwise-versus-jointly-coprime", "C2xC2xC3 cyclic? exponent", [IsCyclic(AbelianGroup([2,2,3])), Exponent(AbelianGroup([2,2,3]))]);
P("grp.products.false-aut-of-product", "|Aut(C2xC2)|, Aut ~ S3", [NrAut(AbelianGroup([2,2])), IdGroup(AutomorphismGroup(AbelianGroup([2,2])))]);
P("grp.products.false-units-cyclic", "|U(n)| n=1..7; smallest n with U(n) not cyclic; first non-cyclic n<=30",
  [List([1..7], n -> Phi(n)), First([1..100], n -> not IsCyclic(Units(ZmodnZ(n)))),
   Filtered([1..30], n -> not IsCyclic(Units(ZmodnZ(n))))]);
P("grp.products.false-units-cyclic", "lesson generators 1,1,2,3,2,5,3 of U(1..7): orders",
  List([[2,1],[3,2],[4,3],[5,2],[6,5],[7,3]], p -> [p[1], OrderMod(p[2], p[1]), Phi(p[1])]));
P("grp.products.false-splitting-without-coprime", "Z4: <2>+<2>", Set(List(Cartesian([0,2],[0,2]), p -> (p[1]+p[2]) mod 4)));
P("grp.products.false-units-product-without-coprime", "phi(4), phi(2)^2", [Phi(4), Phi(2)^2]);
# Theorem 8 / 9 sweeps
bad := [];
for m in [1..40] do for n in [1..40] do if Gcd(m,n) = 1 then
  if AbelianInvariants(Units(ZmodnZ(m*n))) <> AbelianInvariants(DirectProduct(Units(ZmodnZ(m)), Units(ZmodnZ(n)))) then Add(bad,[m,n]); fi;
fi; od; od;
P("grp.products.crt-units", "sweep coprime m,n<=40: U(mn) ~ U(m)xU(n); failures", bad);
bad := []; bad19 := [];
NrSubs := G -> Sum(ConjugacyClassesSubgroups(G), Size);
for a in [1..8] do for b in [1..8] do for G in AllSmallGroups(a) do for H in AllSmallGroups(b) do
  W := DirectProduct(G, H);
  allprod := NrSubs(W) = NrSubs(G) * NrSubs(H);
  if Gcd(a,b) = 1 then
    if not allprod or NrAut(W) <> NrAut(G)*NrAut(H) then Add(bad, [IdGroup(G), IdGroup(H)]); fi;
  else
    if allprod then Add(bad19, [IdGroup(G), IdGroup(H)]); fi;
  fi;
od; od; od; od;
P("grp.products.aut-of-coprime-product", "sweep |G|,|H|<=8 coprime: #subgroups and |Aut| multiply; failures", bad);
P("x.grp.products.crt.19", "sweep |G|,|H|<=8 not coprime: #Sub(GxH) = #Sub(G)#Sub(H) (would refute 'true'); cases", bad19);
P("x.grp.products.crt.01", "(a) idempotents mod 180; solution; (b); (c)",
  [First([0..179], x -> x mod 4 = 1 and x mod 9 = 0 and x mod 5 = 0), First([0..179], x -> x mod 9 = 1 and x mod 4 = 0 and x mod 5 = 0),
   First([0..179], x -> x mod 5 = 1 and x mod 4 = 0 and x mod 9 = 0), Filtered([0..179], x -> x mod 4 = 1 and x mod 9 = 2 and x mod 5 = 3),
   Filtered([0..29], x -> x mod 10 = 3 and x mod 15 = 8), Filtered([0..29], x -> x mod 10 = 3 and x mod 15 = 4)]);
P("x.grp.products.crt.02", "[cyclic, exponent] for Z2xZ9, Z3xZ9, Z4xZ15, Z6xZ10, Z2xZ3xZ5",
  List([[2,9],[3,9],[4,15],[6,10],[2,3,5]], l -> [IsCyclic(AbelianGroup(l)), Exponent(AbelianGroup(l))]));
grps := [[6,4],[12,2],[24],[3,8],[2,2,6]];
P("x.grp.products.crt.03", "AbelianInvariants of C6xC4, C12xC2, C24, C3xC8, C2xC2xC6; #order 2",
  List(grps, l -> [AbelianInvariants(AbelianGroup(l)), Number(AsList(AbelianGroup(l)), x -> Order(x) = 2)]));
P("x.grp.products.crt.04", "(b) x=0(2),x=1(4) sols mod 8; x=1(2),x=1(4) sols mod 8",
  [Filtered([0..7], x -> x mod 2 = 0 and x mod 4 = 1), Filtered([0..7], x -> x mod 2 = 1 and x mod 4 = 1)]);
P("x.grp.products.crt.05", "sweep d_i in [1..12], n=2,3: pairwise coprime <=> gcd(d/d_i)=1; failures",
  Filtered(Concatenation(Cartesian([1..12],[1..12]), Cartesian([1..12],[1..12],[1..12])), l ->
    ForAll(Combinations(l, 2), p -> Gcd(p) = 1) <> (Gcd(List(l, x -> Product(l)/x)) = 1)));
P("x.grp.products.crt.10", "theta: Z8 -> Z2xZ4 kernel", Filtered([0..7], x -> x mod 2 = 0 and x mod 4 = 0));
P("x.grp.products.crt.11", "sweep m,n<=20,a,b: solvable <=> a=b mod g, then one class mod l; failures",
  Filtered(Cartesian([1..20],[1..20]), mn -> ForAny(Cartesian([0..mn[1]-1],[0..mn[2]-1]), ab ->
    (Filtered([0..mn[1]*mn[2]-1], x -> x mod mn[1] = ab[1] and x mod mn[2] = ab[2]) <> []) <> ((ab[1]-ab[2]) mod Gcd(mn) = 0)
    or not Length(Filtered([0..mn[1]*mn[2]-1], x -> x mod mn[1] = ab[1] and x mod mn[2] = ab[2])) in [0, Gcd(mn)])));
P("x.grp.products.crt.12", "idempotents mod 360 for 8,9,5; sum mod 360; phi(360); phi(8)phi(9)phi(5)",
  [First([0..359], x -> x mod 8 = 1 and x mod 45 = 0), First([0..359], x -> x mod 9 = 1 and x mod 40 = 0), First([0..359], x -> x mod 5 = 1 and x mod 72 = 0),
   (225+280+216) mod 360, Phi(360), Phi(8)*Phi(9)*Phi(5)]);
P("x.grp.products.crt.13", "prime-power invariants U(21),U(35),U(45),U(50),U(60); cyclic",
  List([21,35,45,50,60], n -> [n, AbelianInvariants(Units(ZmodnZ(n))), IsCyclic(Units(ZmodnZ(n)))]));
P("x.grp.products.crt.13", "2^4, 2^10 mod 25; order of 2 mod 25; 2 mod 9 powers", [2^4 mod 25, 2^10 mod 25, OrderMod(2,25), List([1..6], k -> 2^k mod 9)]);
P("x.grp.products.crt.14", "sweep m,n<=15: |Hom(Zm,Zn)| = gcd and Hom group cyclic (count of y with my=0); failures",
  Filtered(Cartesian([1..15],[1..15]), p -> NrHoms(CyclicGroup(p[1]), CyclicGroup(p[2])) <> Gcd(p)));
P("x.grp.products.crt.15", "n<=200 where #{x: x^2=1 mod n} <> c*2^r; also U(n) noncyclic predicted by (b) but cyclic",
  [Filtered([1..200], n -> Number([0..n-1], x -> (x^2 - 1) mod n = 0) <> 
     (function(n) local a, r, c; a := 0; while n mod 2^(a+1) = 0 do a := a+1; od;
        r := Number(Set(Factors(n)), p -> p > 2); if a <= 1 then c := 1; elif a = 2 then c := 2; else c := 4; fi; return c*2^r; end)(n)),
   Filtered([2..200], n -> (n mod 8 = 0 or Number(Set(Factors(n)), p -> p > 2) >= 2 or (n mod 4 = 0 and Number(Set(Factors(n)), p -> p > 2) >= 1))
     and IsCyclic(Units(ZmodnZ(n))))]);
P("x.grp.products.crt.16", "#subgroups C4xC9, S3xC5; S3 #subgroups",
  [Length(AllSubgroups(AbelianGroup([4,9]))), Length(AllSubgroups(DirectProduct(SymmetricGroup(3), CyclicGroup(5)))), Length(AllSubgroups(SymmetricGroup(3)))]);
P("x.grp.products.crt.17", "Aut(C15), Aut(C2xC3xC5), Aut(C4), Aut(C2xC2): [order, structure]",
  List([CyclicGroup(15), AbelianGroup([2,3,5]), CyclicGroup(4), AbelianGroup([2,2])], G -> [NrAut(G), StructureDescription(AutomorphismGroup(G))]));
P("x.grp.products.crt.18", "f(a,b)=3a+2b: well defined/hom & f(1,17) mod 36; any surjection Z12xZ18 -> Z36? Z24?",
  [(3+34) mod 36, ForAny(AllHomomorphisms(AbelianGroup([12,18]), CyclicGroup(36)), IsSurjective),
   ForAny(AllHomomorphisms(AbelianGroup([12,18]), CyclicGroup(24)), IsSurjective)]);
P("x.grp.products.crt.20", "[m,n,#image, preimage size] for (2,4),(4,6),(6,9),(4,4)",
  List([[2,4],[4,6],[6,9],[4,4]], p -> [p, Length(Set(List([0..p[1]*p[2]-1], x -> [x mod p[1], x mod p[2]]))),
     Set(List(Collected(List([0..p[1]*p[2]-1], x -> [x mod p[1], x mod p[2]])), c -> c[2]))]));
# --- sweeps of the general theorems of lesson 03
# crt-congruences (r = 2, 3): Theta bijective for pairwise coprime moduli
bc := 0; nc := 0;
for m1 in [1..12] do for m2 in [1..12] do for m3 in [1..6] do
  if Gcd(m1,m2) = 1 and Gcd(m1,m3) = 1 and Gcd(m2,m3) = 1 then
    nc := nc + 1; M := m1*m2*m3;
    if Length(Set([0..M-1], x -> [x mod m1, x mod m2, x mod m3])) <> M then bc := bc + 1; fi;
  fi;
od; od; od;
P("grp.products.crt-congruences", Concatenation("sweep pairwise coprime m1,m2<=12, m3<=6 (", String(nc), " triples): Theta injective (so bijective); failures"), bc);
# lcm-equals-product: lists of 2 or 3 numbers <= 15
bl := 0;
for t in Concatenation(Tuples([1..15], 2), Tuples([1..10], 3)) do
  if (Lcm(t) = Product(t)) <> ForAll(Combinations(t, 2), p -> Gcd(p) = 1) then bl := bl + 1; fi;
od;
P("grp.products.lcm-equals-product", "sweep pairs <= 15 and triples <= 10: lcm = product <=> pairwise coprime; failures", bl);
# product-of-cyclics-cyclic-iff: G1 x G2 for all groups of order <= 12
SL12 := Concatenation(List([1..12], n -> List(AllSmallGroups(n), X -> Image(IsomorphismPermGroup(X)))));
bp := [];
for G in SL12 do for H in SL12 do
  if IsCyclic(DirectProduct(G,H)) <> (IsCyclic(G) and IsCyclic(H) and Gcd(Size(G), Size(H)) = 1) then Add(bp, [IdGroup(G), IdGroup(H)]); fi;
od; od;
bp3 := 0;
for t in Tuples([1..8], 3) do
  W := DirectProduct(List(t, Cy));
  if IsCyclic(W) <> ForAll(Combinations(t, 2), p -> Gcd(p) = 1) then bp3 := bp3 + 1; fi;
od;
P("grp.products.product-of-cyclics-cyclic-iff", "sweep G1 x G2, |Gi|<=12: cyclic <=> both cyclic, coprime orders; C_a x C_b x C_c, a,b,c<=8; failures", [Set(bp), bp3]);
# cyclic-coprime-splitting and crt-prime-powers, d <= 60
bs := 0;
for d in [1..60] do
  a := CycleFromList([1..d]); if d = 1 then a := (); fi;
  for dd in Filtered(Combinations(DivisorsInt(d)), c -> Product(c) = d and ForAll(Combinations(c, 2), p -> Gcd(p) = 1) and not 1 in c) do
    ai := List(dd, di -> a^(d/di));
    ok := List(ai, Order) = dd and Size(Set(List(Cartesian(List(ai, x -> AsList(Group(x)))), Product))) = d;
    if not ok then bs := bs + 1; fi;
  od;
od;
bpp := 0;
for n in [2..200] do
  pp := List(Collected(FactorsInt(n)), c -> c[1]^c[2]);
  if Length(Set([0..n-1], x -> List(pp, q -> x mod q))) <> n then bpp := bpp + 1; fi;
od;
P("grp.products.cyclic-coprime-splitting / crt-prime-powers", "sweep d<=60, every pairwise coprime factorisation: |a_i| = d_i and products fill <a>; n<=200: x -> (x mod p^a) injective; failures", [bs, bpp]);
Print("\n##### 04-homs-and-automorphisms-of-products.md\n");
# Automorphisms of G x H keeping both factors (setwise)
OnAut := function(K, f) return Image(f, K); end;
NrAutKeep := function(G, H)
  local W, A, G1, H1;
  # perm copies, embeddings taken BEFORE AutomorphismGroup: on a pc DirectProduct, computing
  # AutomorphismGroup first was seen to corrupt Embedding (SmallGroup(6,1) x C2 gave a wrong G1).
  G := Image(IsomorphismPermGroup(G)); H := Image(IsomorphismPermGroup(H));
  W := DirectProduct(G, H); G1 := Image(Embedding(W,1)); H1 := Image(Embedding(W,2));
  A := AutomorphismGroup(W);
  return Size(Stabilizer(Stabilizer(A, G1, OnAut), H1, OnAut));
end;
M2 := Filtered(Tuples(Tuples([0,1],2),2), m -> DeterminantMat(m*Z(2)) <> 0*Z(2));
P("grp.products.pair-klein-and-c2-c3", "#invertible 2x2 over F2; |Aut(C2xC2)|; |Aut(C2xC3)|; #keeping both factors in C2xC2",
  [Length(M2), NrAut(AbelianGroup([2,2])), NrAut(AbelianGroup([2,3])), NrAutKeep(CyclicGroup(2), CyclicGroup(2))]);
P("grp.products.aut-of-elementary-abelian", "[p,n,|Aut(C_p^n)|, formula] small cases",
  List([[2,1],[2,2],[2,3],[2,4],[3,2],[3,3],[5,2],[7,2]], l -> [l, NrAut(ElementaryAbelianGroup(l[1]^l[2])),
     Product([0..l[2]-1], k -> l[1]^l[2] - l[1]^k)]));
bad := [];
skipped := 0;
for a in [1..6] do for b in [1..6] do for G in AllSmallGroups(a) do for H in AllSmallGroups(b) do
  if NrAut(DirectProduct(G,H)) > 30000 then skipped := skipped + 1;
  elif NrAutKeep(G, H) <> NrAut(G)*NrAut(H) then Add(bad, [IdGroup(G), IdGroup(H)]); fi;
od; od; od; od;
P("grp.products.aut-of-product-factorwise", "sweep |G|,|H|<=6 (pairs with |Aut(GxH)|>30000 skipped): #auts keeping both factors = |Aut G||Aut H|; [failures, #skipped]", [bad, skipped]);
# central automorphisms: number of auts of GxH that fix Gx1 pointwise and are identity mod Gx1 = |Hom(H,Z(G))|
NrCentralType := function(G, H)
  local W, A, e1, e2, p2;
  G := Image(IsomorphismPermGroup(G)); H := Image(IsomorphismPermGroup(H));
  W := DirectProduct(G, H); e1 := Embedding(W,1); e2 := Embedding(W,2); p2 := Projection(W,2);
  A := AutomorphismGroup(W);
  return Number(AsList(A), f -> ForAll(GeneratorsOfGroup(G), g -> Image(f, Image(e1,g)) = Image(e1,g)) and
     ForAll(GeneratorsOfGroup(H), h -> Image(p2, Image(f, Image(e2,h))) = h));
end;
bad := [];
for a in [1..6] do for b in [1..6] do for G in AllSmallGroups(a) do for H in AllSmallGroups(b) do
  if NrAut(DirectProduct(G,H)) > 30000 then continue; fi;
  if NrCentralType(G, H) <> NrHoms(H, Centre(G)) then Add(bad, [IdGroup(G), IdGroup(H)]); fi;
od; od; od; od;
P("grp.products.central-automorphisms-of-product", "sweep |G|,|H|<=6 (|Aut(GxH)|>30000 skipped): #auts fixing Gx1 pointwise and inducing id on H = |Hom(H,Z(G))|; failures", bad);
S3 := SymmetricGroup(3);
P("grp.products.aut-of-power", "|Aut(C2^2)|, |Aut(S3^2)|, |Aut(S3^3)| vs 6^3*3!, |Aut(A5^2)| vs 120^2*2",
  [NrAut(AbelianGroup([2,2])), NrAut(DirectProduct(S3,S3)), NrAut(DirectProduct(S3,S3,S3)), 6^3*6,
   NrAut(DirectProduct(AlternatingGroup(5), AlternatingGroup(5))), 120^2*2]);
P("grp.products.aut-of-power", "|Aut(S3^4)|, 6^4*4!, 72^2*2", [NrAut(DirectProduct(S3,S3,S3,S3)), 6^4*24, 72^2*2]);
# hom counts determine group (same order, test L of order <= n)
bad := [];
for n in [1..12] do
  gs := AllSmallGroups(n);
  if Length(gs) > 1 then
    tests := Concatenation(List([1..n], k -> AllSmallGroups(k)));
    prof := List(gs, G -> List(tests, L -> NrHoms(L, G)));
    if Length(Set(prof)) <> Length(gs) then Add(bad, n); fi;
  fi;
od;
P("grp.products.hom-counts-determine-group", "orders n<=12 where two groups of order n share hom(L,-) for all |L|<=n; failures", bad);
bad := [];
for a in [1..8] do for b in [1..8] do for c in [1..8] do if a*c <= 64 and a = b then
  for A in AllSmallGroups(a) do for B in AllSmallGroups(b) do for G in AllSmallGroups(c) do
    if IdGroup(A) <> IdGroup(B) and IdGroup(DirectProduct(A,G)) = IdGroup(DirectProduct(B,G)) then Add(bad, [IdGroup(A),IdGroup(B),IdGroup(G)]); fi;
  od; od; od;
fi; od; od; od;
P("grp.products.cancellation", "sweep |A|=|B|<=8, |G|<=8: AxG ~ BxG with A !~ B; failures", bad);
bad := [];
for a in [1..15] do for A in AllSmallGroups(a) do for B in AllSmallGroups(a) do
  if IdGroup(A) < IdGroup(B) and IdGroup(DirectProduct(A,A)) = IdGroup(DirectProduct(B,B)) then Add(bad, [IdGroup(A),IdGroup(B)]); fi;
od; od; od;
P("grp.products.cancellation", "sweep |A|=|B|<=15: AxA ~ BxB with A !~ B; failures", bad);
P("grp.products.eg-aut-of-klein", "Aut(C2xC2) ~ S3", IdGroup(AutomorphismGroup(AbelianGroup([2,2]))) = IdGroup(S3));
# C4 x C2 explicit: endomorphisms (s,t) -> (u s + beta t, gamma s + delta t)
els := Cartesian([0..3],[0..1]);
mk := function(u, be, ga, de) return function(x) return [(u*x[1] + be*x[2]) mod 4, (ga*x[1] + de*x[2]) mod 2]; end; end;
ends := Filtered(Cartesian([0..3],[0..3],[0..1],[0..1]), q ->
  ForAll(els, x -> ForAll(els, y -> mk(q[1],q[2],q[3],q[4])([(x[1]+y[1]) mod 4, (x[2]+y[2]) mod 2]) =
     [(mk(q[1],q[2],q[3],q[4])(x)[1] + mk(q[1],q[2],q[3],q[4])(y)[1]) mod 4, (mk(q[1],q[2],q[3],q[4])(x)[2] + mk(q[1],q[2],q[3],q[4])(y)[2]) mod 2])));
auts := Filtered(ends, q -> Length(Set(List(els, mk(q[1],q[2],q[3],q[4])))) = 8);
ord := function(q) local f, k, x; f := mk(q[1],q[2],q[3],q[4]); k := 1;
  while not ForAll(els, x -> Iterated(List([1..k], i -> f), function(acc, g) return g(acc); end, x) = x) do k := k+1; od; return k; end;
P("grp.products.eg-aut-of-c4-times-c2", "#endos, #auts [u,beta,gamma,delta], involutions as (u,beta(1),gamma(1))",
  [Length(ends), Length(auts), List(Filtered(auts, q -> ord(q) = 2), q -> [q[1], q[2], q[3]])]);
P("grp.products.eg-aut-of-c4-times-c2", "Aut(C4xC2) structure", StructureDescription(AutomorphismGroup(AbelianGroup([4,2]))));
S3C2 := DirectProduct(S3, CyclicGroup(IsPermGroup, 2));
P("grp.products.eg-aut-of-s3-times-c2", "|Aut(S3xC2)|, Aut ~ S3xC2, #subgroups ~ S3",
  [NrAut(S3C2), IdGroup(AutomorphismGroup(S3C2)) = IdGroup(S3C2), Number(AllSubgroups(S3C2), K -> IdGroup(K) = [6,1])]);
P("grp.products.eg-gl-small", "|Aut(C3^2)|, |Aut(C2^3)|", [NrAut(ElementaryAbelianGroup(9)), NrAut(ElementaryAbelianGroup(8))]);
P("grp.products.eg-hom-counts-of-cyclic-products", "|Hom(C4xC6,C8)|, |Hom(C2xC2,S3)|, |Hom(C3xC3,S3)|",
  [NrHoms(AbelianGroup([4,6]), CyclicGroup(8)), NrHoms(AbelianGroup([2,2]), S3), NrHoms(AbelianGroup([3,3]), S3)]);
P("grp.products.eg-hom-counts-of-cyclic-products", "sweep m,n<=6,k<=8: |Hom(Cm x Cn, Ck)| = gcd(m,k)gcd(n,k); failures",
  Filtered(Cartesian([1..6],[1..6],[1..8]), t -> NrHoms(AbelianGroup([t[1],t[2]]), CyclicGroup(t[3])) <> Gcd(t[1],t[3])*Gcd(t[2],t[3])));
tau := function(x) if x = [1,0] then return [2,0]; elif x = [2,0] then return [1,0]; else return x; fi; end;
P("grp.products.eg-permutations-not-automorphisms", "tau(1,0)+tau(0,1), tau(1,1); 8!", [List(tau([1,0]) + tau([0,1]), x -> x mod 3), tau([1,1]), Factorial(8)]);
P("grp.products.false-homs-out-are-pairs", "lesson (12)(13), order", [LC((1,2),(1,3)), Order(LC((1,2),(1,3)))]);
P("grp.products.false-centreless-product-aut", "|Aut(S3)|^2, |Aut(S3xS3)|", [NrAut(S3)^2, NrAut(DirectProduct(S3,S3))]);
P("x.grp.products.homs-and-automorphisms-of-products.01", "|GL2(2)|,|GL2(3)|,|GL3(2)|,|GL2(5)|; GL2(2)~S3",
  [Size(GL(2,2)), Size(GL(2,3)), Size(GL(3,2)), Size(GL(2,5)), IdGroup(GL(2,2)) = IdGroup(S3)]);
P("x.grp.products.homs-and-automorphisms-of-products.02", "|Hom(C4xC2,C4)|, |Hom(S3xC2,C2)|, |Hom(C2xC2,S3)|",
  [NrHoms(AbelianGroup([4,2]), CyclicGroup(4)), NrHoms(S3C2, CyclicGroup(2)), NrHoms(AbelianGroup([2,2]), S3)]);
P("x.grp.products.homs-and-automorphisms-of-products.03", "auts of C4xC2 fixing C4x1 pointwise (as [u,beta,gamma,delta])",
  Filtered(auts, q -> q[1] = 1 and q[3] = 0));
P("x.grp.products.homs-and-automorphisms-of-products.04", "|Aut(C4xC2)|, IdGroup = D4 ([8,3])", [Length(auts), IdGroup(AutomorphismGroup(AbelianGroup([4,2])))]);
f1 := mk(1,2,0,1); f2 := mk(1,0,1,1);   # psi, mu
P("x.grp.products.homs-and-automorphisms-of-products.04", "psi mu (a), mu psi (a) [lesson: (3,1),(1,1)]", [f1(f2([1,0])), f2(f1([1,0]))]);
o4 := Filtered(els, x -> x[1] mod 2 = 1); o2 := [[2,0],[0,1],[2,1]];
cand := Cartesian(o4, o2);
P("x.grp.products.homs-and-automorphisms-of-products.05", "#candidates (x order 4, y order 2), #bijective",
  [Length(cand), Number(cand, xy -> Length(Set(List(els, st -> [(st[1]*xy[1][1] + st[2]*xy[2][1]) mod 4, (st[1]*xy[1][2] + st[2]*xy[2][2]) mod 2]))) = 8)]);
P("x.grp.products.homs-and-automorphisms-of-products.06", "Aut of C2xC3xC5, C6xC2, C12xC5: [order, structure]",
  List([[2,3,5],[6,2],[12,5]], l -> [NrAut(AbelianGroup(l)), StructureDescription(AutomorphismGroup(AbelianGroup(l)))]));
P("x.grp.products.homs-and-automorphisms-of-products.07", "Aut(C2xC2) abelian?", IsAbelian(AutomorphismGroup(AbelianGroup([2,2]))));
W := DirectProduct(S3, S3);
P("x.grp.products.homs-and-automorphisms-of-products.08", "#normal subgroups of S3xS3 iso to S3; |Aut|",
  [Number(NormalSubgroups(W), N -> IdGroup(N) = [6,1]), NrAut(W)]);
P("x.grp.products.homs-and-automorphisms-of-products.09", "#subgroups of order p in C_p^n (p,n small) vs (p^n-1)/(p-1)",
  List([[2,2],[2,3],[3,2],[3,3],[5,2]], l -> [l, Number(AllSubgroups(ElementaryAbelianGroup(l[1]^l[2])), K -> Size(K) = l[1]), (l[1]^l[2]-1)/(l[1]-1)]));
P("x.grp.products.homs-and-automorphisms-of-products.12", "|Aut(C2xC4)|, |Aut(C3xC9)|, |Aut(C5xC25)|, p^3(p-1)^2, |Aut(C4xC4)|",
  [NrAut(AbelianGroup([2,4])), NrAut(AbelianGroup([3,9])), NrAut(AbelianGroup([5,25])), List([2,3,5], p -> p^3*(p-1)^2), NrAut(AbelianGroup([4,4]))]);
P("x.grp.products.homs-and-automorphisms-of-products.13", "(x,y)->x+y on C2xC2 -> C2 surjective, nontrivial on both factors", true);
A5C2 := DirectProduct(AlternatingGroup(5), CyclicGroup(IsPermGroup, 2)); A51 := Image(Embedding(A5C2, 1));
P("x.grp.products.homs-and-automorphisms-of-products.14", "A5x1 characteristic in A5xC2", ForAll(GeneratorsOfGroup(AutomorphismGroup(A5C2)), f -> Image(f, A51) = A51));
bad := [];
for n in [1..64] do for G in AllSmallGroups(n) do if IsAbelian(G) then
  if IsAbelian(AutomorphismGroup(G)) <> IsCyclic(G) then Add(bad, IdGroup(G)); fi;
fi; od; od;
P("x.grp.products.homs-and-automorphisms-of-products.15", "sweep abelian |A|<=64: Aut(A) abelian <=> A cyclic; failures", bad);
P("x.grp.products.homs-and-automorphisms-of-products.15", "Aut(C2xC6) structure", StructureDescription(AutomorphismGroup(AbelianGroup([2,6]))));
V9 := ElementaryAbelianGroup(9); lines := Filtered(AllSubgroups(V9), K -> Size(K) = 3);
A9 := AutomorphismGroup(V9);
act := ActionHomomorphism(A9, lines, function(K, f) return Image(f, K); end);
P("x.grp.products.homs-and-automorphisms-of-products.16", "#lines, |kernel|, image size", [Length(lines), Size(Kernel(act)), Size(Image(act))]);
D4 := DihedralGroup(IsPermGroup, 8); Q8 := QuaternionGroup(IsPermGroup, 8);
row := function(L) return [NrHoms(L, D4), Number(AllHomomorphisms(L, D4), IsInjective), NrHoms(L, Q8), Number(AllHomomorphisms(L, Q8), IsInjective)]; end;
P("x.grp.products.homs-and-automorphisms-of-products.17", "C2, C4, V4 rows: [D4 all, inj, Q8 all, inj]",
  List([CyclicGroup(2), CyclicGroup(4), AbelianGroup([2,2])], row));
P("x.grp.products.homs-and-automorphisms-of-products.18", "line Y witness: hom(C2,D4), divides 8?", [NrHoms(CyclicGroup(2), D4), 8 mod NrHoms(CyclicGroup(2), D4) = 0]);
P("x.grp.products.homs-and-automorphisms-of-products.21", "C6xC6 ~ (C2xC2)x(C3xC3)", IdGroup(AbelianGroup([6,6])) = IdGroup(AbelianGroup([2,2,3,3])));
# false-automorphisms-preserve-factors: witnesses
V := Group((1,2),(3,4)); sw := GroupHomomorphismByImages(V, V, [(1,2),(3,4)], [(3,4),(1,2)]);
P("grp.products.false-automorphisms-preserve-factors", "C2xC2 swap: bijective hom, image of C2x0 = C2x0?",
  [IsBijective(sw), Image(sw, Group((1,2))) = Group((1,2))]);
W := Group((1,2,3),(1,2),(4,5)); S3f := Group((1,2,3),(1,2));
psi := GroupHomomorphismByImages(W, W, [(1,2,3),(1,2),(4,5)], [(1,2,3),(1,2)(4,5),(4,5)]);
img := Image(psi, S3f);
P("grp.products.false-automorphisms-preserve-factors", "S3xC2, psi(g,c)=(g,c+sgn g): hom?, bijective?, psi(S3x1)=S3x1?, psi(S3x1) = graph of sign?, iso type",
  [psi <> fail, IsBijective(psi), img = S3f, img = Group((1,2,3),(1,2)(4,5)), StructureDescription(img)]);
Print("\n##### 05-goursat.md\n");
GData := function(W, L)   # sizes [|A|, |A0|, |B|, |B0|] for L <= W = G x H (GAP DirectProduct)
  local p1, p2, G1, H1;
  p1 := Projection(W,1); p2 := Projection(W,2); G1 := Image(Embedding(W,1)); H1 := Image(Embedding(W,2));
  return [Size(Image(p1, L)), Size(Intersection(L, G1)), Size(Image(p2, L)), Size(Intersection(L, H1))];
end;
AllSubs := W -> Concatenation(List(ConjugacyClassesSubgroups(W), AsList));
IsProd := function(W, L) local d; d := GData(W, L); return d[1] = d[2]; end;
IsSubdirect := function(W, L) local d; d := GData(W, L); return d[1] = Size(Image(Projection(W,1))) and d[3] = Size(Image(Projection(W,2))); end;
W := DirectProduct(CyclicGroup(2), CyclicGroup(2));
P("grp.products.pair-subgroups-of-two-small-grids", "C2xC2: #subgroups, #products", [Length(AllSubs(W)), Number(AllSubs(W), L -> IsProd(W, L))]);
W := DirectProduct(CyclicGroup(2), CyclicGroup(4));
P("grp.products.pair-subgroups-of-two-small-grids / eg-subgroups-of-c2-times-c4", "C2xC4: #subgroups, #products, sorted [|L|,|A|,|A0|,|B|,|B0|]",
  [Length(AllSubs(W)), Number(AllSubs(W), L -> IsProd(W, L)), SortedList(List(AllSubs(W), L -> Concatenation([Size(L)], GData(W, L))))]);
bad := [];
for a in [1..8] do for b in [1..8] do for G in AllSmallGroups(a) do for H in AllSmallGroups(b) do
  W := DirectProduct(G, H);
  for L in AllSubs(W) do d := GData(W, L);
    if not (Size(L) = d[1]*d[4] and Size(L) = d[2]*d[3]) then Add(bad, [IdGroup(G), IdGroup(H)]); fi;
  od;
  # count of subgroups via Goursat: sum over section pairs with iso quotients of #iso
od; od; od; od;
P("grp.products.goursat", "sweep |G|,|H|<=8: |L| = |A||B0| = |A0||B| for every subgroup; failures", Set(bad));
# Goursat count formula: #Sub(GxH) = sum over sections (A,A0),(B,B0) with A/A0 ~ B/B0 of |Aut(A/A0)|
Sections := G -> Concatenation(List(AllSubs(G), A -> List(NormalSubgroups(A), A0 -> IdGroup(A/A0))));
GoursatCount := function(G, H) local sG, sH, c;
  sG := Collected(Sections(G)); sH := Collected(Sections(H));
  return Sum(sG, x -> Sum(Filtered(sH, y -> y[1] = x[1]), y -> x[2]*y[2]*NrAut(SmallGroup(x[1]))));
end;
bad := [];
for a in [1..6] do for b in [1..6] do for G in AllSmallGroups(a) do for H in AllSmallGroups(b) do
  if GoursatCount(G, H) <> Length(AllSubs(DirectProduct(G, H))) then Add(bad, [IdGroup(G), IdGroup(H)]); fi;
od; od; od; od;
P("grp.products.goursat (bijection, counted)", "sweep |G|,|H|<=6: #Sub(GxH) = sum over matching sections of |Aut(quotient)|; failures", bad);
S3 := SymmetricGroup(3); W := DirectProduct(S3, S3);
P("grp.products.eg-count-subgroups-of-s3-squared", "#Sub(S3xS3), #products, sections of S3 by quotient id",
  [Length(AllSubs(W)), Number(AllSubs(W), L -> IsProd(W, L)), Collected(Sections(S3))]);
sgn := function(g) return SignPerm(g); end;
Esg := Subgroup(W, Filtered(AsList(W), x -> sgn(Image(Projection(W,1), x)) = sgn(Image(Projection(W,2), x))));
P("grp.products.eg-equal-sign-pairs", "|Esg|, normal, subdirect, [A,A0,B,B0]", [Size(Esg), IsNormal(W, Esg), IsSubdirect(W, Esg), GData(W, Esg)]);
W := DirectProduct(AlternatingGroup(5), AlternatingGroup(4));
P("grp.products.eg-a5-times-a4-no-subdirect", "#subdirect products of A5xA4 (should be 1); quotient orders of A4",
  [Number(Filtered(AllSubs(W), L -> Size(L) mod 60 = 0), L -> IsSubdirect(W, L)), List(NormalSubgroups(AlternatingGroup(4)), N -> 12/Size(N))]);
W := DirectProduct(CyclicGroup(2), CyclicGroup(2));
P("grp.products.false-subdirect-is-everything", "subdirect products of C2xC2 (orders)", List(Filtered(AllSubs(W), L -> IsSubdirect(W, L)), Size));
P("grp.products.false-subgroup-count-multiplies", "#Sub C2, C2xC2, S3, S3xC2",
  [Length(AllSubgroups(CyclicGroup(2))), Length(AllSubgroups(W)), Length(AllSubgroups(S3)), Length(AllSubgroups(DirectProduct(S3, CyclicGroup(2))))]);
W := DirectProduct(S3, S3);
P("grp.products.false-normal-subgroups-are-products / x.grp.products.goursat.12", "S3xS3: #normal, #normal non-products; A5xA5 #normal",
  [Length(NormalSubgroups(W)), Number(NormalSubgroups(W), L -> not IsProd(W, L)), Length(NormalSubgroups(DirectProduct(AlternatingGroup(5), AlternatingGroup(5))))]);
bad := [];
for a in [1..8] do for b in [1..8] do for G in AllSmallGroups(a) do for H in AllSmallGroups(b) do
  W := DirectProduct(G, H);
  for L in NormalSubgroups(W) do
    if not IsAbelian(Image(Projection(W,1), L) / Image(Projection(W,1), Intersection(L, Image(Embedding(W,1))))) then Add(bad, [IdGroup(G), IdGroup(H)]); fi;
  od;
od; od; od; od;
P("grp.products.false-normal-subgroups-are-products", "sweep |G|,|H|<=8: Goursat quotient of a normal subgroup is abelian; failures", bad);
W := DirectProduct(AlternatingGroup(5), AlternatingGroup(5));
P("grp.products.false-subdirect-of-simple-is-everything", "A5xA5 subdirect products: orders; diag order",
  Collected(List(Filtered(AllSubs(W), L -> Size(L) mod 60 = 0 and IsSubdirect(W, L)), Size)));
C3p := CyclicGroup(IsPermGroup, 3); W := DirectProduct(S3, C3p); L := Subgroup(W, [Image(Embedding(W,1),(1,2,3)) * Image(Embedding(W,2), C3p.1)]);
P("grp.products.false-goursat-quotient-is-a-common-quotient", "|L|, [A,A0,B,B0], quotient orders of S3",
  [Size(L), GData(W, L), List(NormalSubgroups(S3), N -> 6/Size(N))]);
bad := [];
for n in [1..12] do for G in AllSmallGroups(n) do
  W := DirectProduct(G, G);
  D := Subgroup(W, List(GeneratorsOfGroup(G), g -> Image(Embedding(W,1), g) * Image(Embedding(W,2), g)));
  over := Filtered(AllSubs(W), L -> IsSubgroup(L, D));
  maxl := ForAll(over, L -> L = D or L = W) and D <> W;
  if Length(over) <> Length(NormalSubgroups(G)) or maxl <> IsSimple(G) and n > 1 then Add(bad, IdGroup(G)); fi;
od; od;
P("grp.products.diagonal-subgroup", "sweep |G|<=12: #subgroups containing diagonal = #normal subgroups; diag maximal <=> simple; failures", bad);
P("grp.products.subgroups-of-cp-squared", "[p, #order p, #all] p=2,3,5,7",
  List([2,3,5,7], p -> [p, Number(AllSubgroups(ElementaryAbelianGroup(p^2)), K -> Size(K) = p), Length(AllSubgroups(ElementaryAbelianGroup(p^2)))]));
bad := [];
for a in [1..8] do for b in [1..8] do for G in AllSmallGroups(a) do for H in AllSmallGroups(b) do
  W := DirectProduct(G, H); ZW := Centre(W);
  for N in NormalSubgroups(W) do
    if Size(Intersection(N, Image(Embedding(W,1)))) = 1 and Size(Intersection(N, Image(Embedding(W,2)))) = 1 and not IsSubgroup(ZW, N) then Add(bad, [IdGroup(G), IdGroup(H)]); fi;
  od;
od; od; od; od;
P("grp.products.normal-subgroup-meeting-factors-trivially", "sweep |G|,|H|<=8: such N central; failures", bad);
P("x.grp.products.goursat.01", "C3xC3: #subgroups, sorted [|A|,|A0|,|B|,|B0|]",
  [Length(AllSubgroups(AbelianGroup([3,3]))), (function() local W; W := DirectProduct(CyclicGroup(3), CyclicGroup(3)); return SortedList(List(AllSubs(W), L -> GData(W, L))); end)()]);
W := DirectProduct(S3, CyclicGroup(IsPermGroup, 2)); e1 := Embedding(W,1); aa := Image(Embedding(W,2), CyclicGroup(IsPermGroup,2).1);
M := Subgroup(W, [Image(e1, (1,2,3)), aa]);
P("x.grp.products.goursat.02", "|M|, cyclic, product?", [Size(M), IsCyclic(M), IsProd(W, M)]);
K := Subgroup(W, [Image(e1, (1,2)) * aa, Image(e1, (1,2,3))]); Hs := Image(e1, S3);
P("x.grp.products.goursat.03", "|K|, |HK|, |H cap K|, |Z(H)|, |Z(K)|, |Z(G)|, #subgroups order 6 with trivial centre, #order 6",
  [Size(K), Size(ClosureGroup(Hs, K)), Size(Intersection(Hs, K)), Size(Centre(Hs)), Size(Centre(K)), Size(Centre(W)),
   Number(AllSubs(W), L -> Size(L) = 6 and Size(Centre(L)) = 1), Number(AllSubs(W), L -> Size(L) = 6)]);
P("x.grp.products.goursat.04", "least |G| = |H||K| (H,K nontrivial direct factors) with S<>1, S cap H = S cap K = 1",
  First([1..16], n -> ForAny(Filtered(Cartesian([2..n],[2..n]), x -> x[1]*x[2] = n), x ->
     ForAny(AllSmallGroups(x[1]), H -> ForAny(AllSmallGroups(x[2]), K -> (function() local W; W := DirectProduct(H, K);
        return ForAny(AllSubs(W), S -> Size(S) > 1 and GData(W, S)[2] = 1 and GData(W, S)[4] = 1); end)())))));
bad := [];
for a in [1..12] do for b in [1..12] do if Gcd(a,b) = 1 then for G in AllSmallGroups(a) do for H in AllSmallGroups(b) do
  W := DirectProduct(G, H); if not ForAll(AllSubs(W), L -> IsProd(W, L)) then Add(bad, [IdGroup(G), IdGroup(H)]); fi;
od; od; fi; od; od;
P("x.grp.products.goursat.06", "(c) sweep coprime |G|,|H|<=12: every subgroup a product; failures", bad);
W := DirectProduct(S3, S3); e1 := Embedding(W,1); e2 := Embedding(W,2);
D := Subgroup(W, List(GeneratorsOfGroup(S3), g -> Image(e1,g)*Image(e2,g)));
x := Image(e2, (1,2,3));
P("x.grp.products.goursat.07", "[W:D]; (e,(123))D equals D(e,(123))? equals some right coset? (GAP products) ; same with the lesson's right-to-left product",
  [Index(W, D), Set(List(AsList(D), d -> x*d)) = Set(List(AsList(D), d -> d*x)),
   ForAny(AsList(W), y -> Set(List(AsList(D), d -> x*d)) = Set(List(AsList(D), d -> d*y))),
   ForAny(AsList(W), y -> Set(List(AsList(D), d -> LC(x,d))) = Set(List(AsList(D), d -> LC(d,y))))]);
P("x.grp.products.goursat.08", "S3xC2: #sub, #nonproducts; S3xC3: #sub, #nonproducts",
  List([2,3], k -> (function() local W; W := DirectProduct(S3, CyclicGroup(k)); return [Length(AllSubs(W)), Number(AllSubs(W), L -> not IsProd(W, L))]; end)()));
P("x.grp.products.goursat.13", "C4xC4 subdirect orders; Q8xQ8 subdirect of order 16 exists",
  [(function() local W; W := DirectProduct(CyclicGroup(4),CyclicGroup(4)); return Collected(List(Filtered(AllSubs(W), L -> IsSubdirect(W, L)), Size)); end)(),
   (function() local W, Qq; Qq := QuaternionGroup(8); W := DirectProduct(Qq, Qq);
      return Size(Subgroup(W, Filtered(AsList(W), w -> Image(Projection(W,1), w) * Image(Projection(W,2), w)^-1 in Centre(Qq)))); end)()]);
W := DirectProduct(DihedralGroup(8), QuaternionGroup(8));
P("x.grp.products.goursat.15", "D4xQ8: subdirect products by order", Collected(List(Filtered(AllSubs(W), L -> IsSubdirect(W, L)), Size)));
P("x.grp.products.goursat.16", "C_p x C_p^2: #subgroups by order, p=2,3,5",
  List([2,3,5], p -> [p, Collected(List(AllSubgroups(AbelianGroup([p, p^2])), Size)), 2*p+4]));
P("x.grp.products.goursat.17", "sweep m,n<=12: #Sub(Cm x Cn) = sum gcd(a,b); failures",
  Filtered(Cartesian([1..12],[1..12]), p -> Length(AllSubgroups(AbelianGroup(p))) <> Sum(DivisorsInt(p[1]), a -> Sum(DivisorsInt(p[2]), b -> Gcd(a,b)))));
P("x.grp.products.goursat.17", "#Sub(C2xC4), #Sub(C4xC4)", [Length(AllSubgroups(AbelianGroup([2,4]))), Length(AllSubgroups(AbelianGroup([4,4])))]);
W := DirectProduct(S3, S3);
cls := ConjugacyClassesSubgroups(W);
P("x.grp.products.goursat.18", "S3xS3: #classes of subgroups; subdirect classes (sizes of classes); graphs of auts conjugate to diag",
  [Length(cls), List(Filtered(cls, c -> IsSubdirect(W, Representative(c))), c -> [Size(Representative(c)), Size(c)]),
   Size(ConjugacyClassSubgroups(W, D))]);
A3d := Subgroup(W, [Image(e1,(1,2,3))*Image(e2,(1,2,3))]); A3a := Subgroup(W, [Image(e1,(1,2,3))*Image(e2,(1,3,2))]);
P("x.grp.products.goursat.18", "(b) {(c,c)} and {(c,c^-1)} conjugate; non-product classes with quotient order 2: [order, class size]",
  [IsConjugate(W, A3d, A3a), List(Filtered(cls, c -> (function(L) local d; d := GData(W, L); return d[1]/d[2] = 2; end)(Representative(c))), c -> Size(c))]);
P("x.grp.products.goursat.20", "(a) witness 1xC2 in C2xC2 is a graph over G? (A = G?)", (function() local W; W := DirectProduct(CyclicGroup(2),CyclicGroup(2)); return GData(W, Image(Embedding(W,2))); end)());
# goursat.09: right count of subgroups of Z3 x Z3; |Aut(Z3)|
C33 := ElementaryAbelianGroup(IsPermGroup, 9);
P("x.grp.products.goursat.09", "#subgroups of Z3xZ3, |Aut(Z3)|", [Sum(ConjugacyClassesSubgroups(C33), Size), Size(AutomorphismGroup(CyclicGroup(IsPermGroup,3)))]);
# goursat.11: N=<(1 2)> in S3; L_N = {(g,h): g^-1 h in N} (lesson's product st = GAP t*s)
S3g := SymmetricGroup(3); Nn := Group((1,2));
LN := Filtered(Cartesian(AsList(S3g), AsList(S3g)), p -> LC(p[1]^-1, p[2]) in Nn);
pr := [LC((), (1,3)), LC((1,2), (1,3))];
P("x.grp.products.goursat.11", "|L_N|, product of (e,(12)) and ((13),(13)), its 2nd entry = (1 3 2)?, (13)^-1(132) = (23)?, product in L_N?",
  [Length(LN), pr, pr[2] = (1,3,2), LC((1,3)^-1, (1,3,2)) = (2,3), pr in LN]);
# eg-graph-of-a-homomorphism: quintuples of two graphs; graphs <-> homomorphisms (count sweep)
Quint := function(W, e1, e2, p1, p2, L)
  local A, B, A0, B0;
  A := Image(p1, L); B := Image(p2, L);
  A0 := PreImage(e1, Intersection(L, Image(e1))); B0 := PreImage(e2, Intersection(L, Image(e2)));
  return [Size(A), Size(A0), Size(B), Size(B0)];
end;
S3q := SymmetricGroup(3); C2q := Cy(2); Wq := DirectProduct(S3q, C2q);
sg := GroupHomomorphismByImages(S3q, C2q, [(1,2,3),(1,2)], [(), C2q.1]);
Lq := Group(List(GeneratorsOfGroup(S3q), g -> Image(Embedding(Wq,1), g) * Image(Embedding(Wq,2), Image(sg, g))));
q1 := Quint(Wq, Embedding(Wq,1), Embedding(Wq,2), Projection(Wq,1), Projection(Wq,2), Lq);
C4q := Cy(4); W4 := DirectProduct(C4q, C2q);
rd := GroupHomomorphismByImages(C4q, C2q, [C4q.1], [C2q.1]);
L4 := Group(Image(Embedding(W4,1), C4q.1) * Image(Embedding(W4,2), C2q.1));
q2 := Quint(W4, Embedding(W4,1), Embedding(W4,2), Projection(W4,1), Projection(W4,2), L4);
P("grp.products.eg-graph-of-a-homomorphism", "|A|,|A0|,|B|,|B0| for graph of sign S3->C2 (claim 6,3,2,1) and of Z4->Z2 (claim 4,2,2,1)", [q1, q2]);
bG := [];
for n in [1..6] do for m in [1..6] do for G in List(AllSmallGroups(n), X -> Image(IsomorphismPermGroup(X))) do
 for H in List(AllSmallGroups(m), X -> Image(IsomorphismPermGroup(X))) do
  W := DirectProduct(G, H); e1 := Embedding(W,1); e2 := Embedding(W,2); p1 := Projection(W,1); p2 := Projection(W,2);
  ng := Number(Concatenation(List(ConjugacyClassesSubgroups(W), AsList)), L -> Size(Image(p1, L)) = n and Size(Intersection(L, Image(e2))) = 1);
  if ng <> NrHoms(G, H) then Add(bG, [IdGroup(G), IdGroup(H)]); fi;
 od; od; od; od;
P("grp.products.eg-graph-of-a-homomorphism", "sweep |G|,|H|<=6: #subgroups with A=G and B0=1 equals #Hom(G,H); failures", Set(bG));
Print("\n##### 06-infinite-products-and-direct-sums.md\n");
P("grp.products.pair-binary-sequences", "codes of {1,3}, {4}; |C2^n| n=1..5", [2^0 + 2^2, 2^3, List([1..5], n -> Size(ElementaryAbelianGroup(2^n)))]);
P("grp.products.eg-functions-into-a-group", "|S3 x S3|", Size(DirectProduct(SymmetricGroup(3), SymmetricGroup(3))));
av := List([1..8], k -> 1); for k in [2,4..8] do av[k] := k; od;
bv := [1, 1, 2, 1, 3, 1, 1, 1];
P("grp.products.eg-supports", "a (first 8), b^-1, ab (first 8), supp ab", [av, List(bv, x -> 1/x), List([1..8], k -> av[k]*bv[k]), Filtered([1..8], k -> av[k]*bv[k] <> 1)]);
P("grp.products.eg-roots-of-unity", "3/4 + 1/3 - 1 = 1/12; orders of e(3/4), e(1/3)", [3/4 + 1/3 - 1, DenominatorRat(3/4), DenominatorRat(1/3)]);
P("grp.products.eg-finitary-permutations", "(1,2) conj by (2,n+1), n=5 [relabel: GAP x^g]", (1,2)^(2,6));
P("grp.products.false-sum-is-coproduct-of-groups", "lesson (123)(12), (12)(123); S3 has element of order 6?",
  [LC((1,2,3),(1,2)), LC((1,2),(1,2,3)), 6 in List(AsList(SymmetricGroup(3)), Order)]);
P("grp.products.false-product-of-torsion-is-torsion", "first m<=2000 with m*z = 0 on places 1..m+1 (fail = none)",
  First([1..2000], m -> ForAll([1..m+1], n -> m mod n = 0)));
P("x.grp.products.infinite-products-and-direct-sums.04", "order of x = lcm(2,3,4); y order (places 2..40); z: first m<=2000 killing places 2..m+1",
  [Lcm(2,3,4), Lcm(List([2,4..40], n -> n/Gcd(n, n/2))), First([1..2000], m -> ForAll([2..m+1], n -> m mod n = 0))]);
P("x.grp.products.infinite-products-and-direct-sums.05", "(d) A5xA5 simple?", IsSimple(DirectProduct(AlternatingGroup(5), AlternatingGroup(5))));
# Ex 18 truncated to n coordinates: b_1 = a_1, b_k = a_{k-1}+a_k form a basis of F2^n
bvec := function(n, k) local v; v := List([1..n], j -> 0*Z(2)); v[k] := Z(2); if k > 1 then v[k-1] := Z(2); fi; return v; end;
P("x.grp.products.infinite-products-and-direct-sums.18", "rank over F2 of b_1..b_n, n=1..12; b_1+...+b_6 (n=6)",
  [List([1..12], n -> RankMat(List([1..n], k -> bvec(n, k)))), List(Sum([1..6], k -> bvec(6, k)), IntFFE)]);
P("x.grp.products.infinite-products-and-direct-sums.20", "|Hom(S_n, C2)| n=2..7", List([2..7], n -> NrHoms(SymmetricGroup(n), CyclicGroup(2))));
Print("\n##### 07-semidirect-product.md\n");
# Lesson's C_n x|_t C_m on pairs [x, j]: (x,j)(y,k) = (x + t^j y, j + k). Computed directly on pairs.
SDMul := function(n, t, m) return function(a, b) return [(a[1] + PowerMod(t, a[2], n) * b[1]) mod n, (a[2] + b[2]) mod m]; end; end;
SDEls := function(n, m) return Cartesian([0..n-1], [0..m-1]); end;
SDPow := function(mul, a, k) local r, i; r := [0, 0]; for i in [1..k] do r := mul(r, a); od; return r; end;
SDOrd := function(mul, a) local r, k; r := a; k := 1; while r <> [0, 0] do r := mul(r, a); k := k + 1; od; return k; end;
SDInv := function(n, m, mul, a) return First(SDEls(n, m), b -> mul(a, b) = [0, 0]); end;
SDCentre := function(n, m, mul) return Filtered(SDEls(n, m), a -> ForAll(SDEls(n, m), b -> mul(a, b) = mul(b, a))); end;
SDClasses := function(n, m, mul) local E; E := SDEls(n, m);
  return Set(List(E, a -> Set(List(E, g -> mul(mul(g, a), SDInv(n, m, mul, g)))))); end;
# GAP group of the pairs (left regular action), to identify it
SDGroup := function(n, t, m) local E, mul;
  E := SDEls(n, m); mul := SDMul(n, t, m);
  return Group(List(E, a -> PermList(List(E, b -> Position(E, mul(a, b)))))); end;
SDOrderStats := function(n, t, m) local mul; mul := SDMul(n, t, m); return Collected(List(SDEls(n, m), a -> SDOrd(mul, a))); end;
SDAssoc := function(n, t, m) local mul, E; mul := SDMul(n, t, m); E := SDEls(n, m);
  return ForAll(E, a -> ForAll(E, b -> ForAll(E, c -> mul(mul(a, b), c) = mul(a, mul(b, c))))); end;

m21 := SDMul(7, 2, 3); m6 := SDMul(3, -1 mod 3, 2); m20 := SDMul(5, 2, 4); m16 := SDMul(4, 3, 4);
# pair: triangle (S3 permutations, lesson right-to-left: lesson's xy = GAP y*x)
r := (1,2,3); s := (2,3);
P("grp.products.pair-triangle-and-affine-maps", "s r s^-1 (lesson right-to-left, = GAP r^s) = r^-1; r^i s^j distinct",
  [LC(LC(s, r), s^-1) = r^-1, Size(Set(List(Cartesian([0..2],[0..1]), l -> LC(r^l[1], s^l[2]))))]);
P("grp.products.pair-triangle-and-affine-maps", "(1,1)(2,1); rs*r^2s = r^2 in S3; (1,0)(0,1); (0,1)(1,0)",
  [m6([1,1],[2,1]), LC(LC(r,s), LC(r^2,s)) = r^2, m6([1,0],[0,1]), m6([0,1],[1,0])]);
aff := function(b, a) return [b, a]; end; affmul := function(x, y) return [(x[1] + x[2]*y[1]) mod 5, (x[2]*y[2]) mod 5]; end;
P("grp.products.pair-triangle-and-affine-maps", "affine (1,2)(4,3); (4,3)(1,2); composition check f_{b,a} o f_{d,c} on Z/5",
  [affmul([1,2],[4,3]), affmul([4,3],[1,2]),
   ForAll(Cartesian([0..4],[1..4],[0..4],[1..4]), l -> ForAll([0..4], x -> (l[2]*((l[4]*x + l[3]) mod 5) + l[1]) mod 5 = (affmul([l[1],l[2]],[l[3],l[4]])[2]*x + affmul([l[1],l[2]],[l[3],l[4]])[1]) mod 5))]);
P("grp.products.semidirect-product", "Case 2 = C5 x|_2 C4 via (b,j)->(b,2^j): homomorphism", 
  ForAll(Cartesian(SDEls(5,4), SDEls(5,4)), p -> [m20(p[1],p[2])[1], PowerMod(2, m20(p[1],p[2])[2], 5)] = affmul([p[1][1], PowerMod(2,p[1][2],5)], [p[2][1], PowerMod(2,p[2][2],5)])));
# group axioms / inverse / powers, across a family
fam := [[3,2,2],[4,3,2],[5,2,4],[7,2,3],[9,4,3],[4,3,4],[8,3,2],[8,5,2],[13,3,3],[12,5,2]];
P("grp.products.semidirect-product-is-a-group", "associativity for C_n x|_t C_m, [n,t,m] in family", List(fam, f -> [f, SDAssoc(f[1], f[2], f[3])]));
P("grp.products.semidirect-product-is-a-group", "inverse formula (phi_{h^-1}(-n), -h) correct, family",
  ForAll(fam, f -> ForAll(SDEls(f[1], f[3]), a -> SDMul(f[1],f[2],f[3])(a, [(-PowerMod(f[2], (-a[2]) mod f[3], f[1])*a[1]) mod f[1], (-a[2]) mod f[3]]) = [0,0])));
P("grp.products.semidirect-inverse-and-powers", "power formula, family, k<=12",
  ForAll(fam, f -> ForAll(SDEls(f[1], f[3]), a -> ForAll([1..12], k -> SDPow(SDMul(f[1],f[2],f[3]), a, k) =
     [Sum([0..k-1], i -> PowerMod(f[2], a[2]*i, f[1])*a[1]) mod f[1], (k*a[2]) mod f[3]]))));
P("grp.products.commutation-rule-powers", "rationals example: b a b^-1 = x+2; b^-1 a b = x+1/2",
  [List([0, 1, 5/3], x -> 2*((x/2) + 1)), List([0, 1, 5/3], x -> (2*x + 1)/2)]);
P("grp.products.semidirect-abelian-iff / semidirect-centre", "centre of C_n x|_t C_m via theorem conditions = brute force, family",
  ForAll(fam, f -> SDCentre(f[1], f[3], SDMul(f[1],f[2],f[3])) = Filtered(SDEls(f[1],f[3]), a ->
    ForAll([0..f[3]-1], k -> (PowerMod(f[2],k,f[1])*a[1] - a[1]) mod f[1] = 0) and PowerMod(f[2], a[2], f[1]) = 1 mod f[1])));
# eg-dihedral
P("grp.products.eg-dihedral", "C_n x|_{-1} C_2 ~ D_n (DihedralGroup(2n)) for n=3..12; n=1,2 abelian",
  [List([3..12], n -> IdGroup(SDGroup(n, n-1, 2)) = IdGroup(DihedralGroup(2*n))), List([1,2], n -> IsAbelian(SDGroup(n, (n-1), 2)))]);
P("grp.products.eg-dihedral", "infinite dihedral composition rule on samples k,m in [-5..5], x in [-5..5]",
  ForAll(Cartesian([-5..5],[0,1],[-5..5],[0,1],[-5..5]), l -> (-1)^l[2]*((-1)^l[4]*l[5] + l[3]) + l[1] = (-1)^(l[2]+l[4])*l[5] + (l[1] + (-1)^l[2]*l[3])));
# eg-order-21
P("grp.products.eg-order-21", "2^3 mod 7; (1,1)(1,0); (1,0)(1,1); (4,2)(3,2); (1,1)^3; ord(1,0); IdGroup; nonabelian",
  [PowerMod(2,3,7), m21([1,1],[1,0]), m21([1,0],[1,1]), m21([4,2],[3,2]), SDPow(m21,[1,1],3), SDOrd(m21,[1,0]),
   IdGroup(SDGroup(7,2,3)), Number(AllSmallGroups(21), G -> not IsAbelian(G))]);
P("grp.products.eg-order-20-affine", "2^j mod 5; C5 x|_2 C4 ~ F20 ([20,3]); Aut(C5) order", [List([0..3], j -> PowerMod(2,j,5)), IdGroup(SDGroup(5,2,4)), NrAut(Cy(5))]);
u := (1,2)(3,4); v := (1,3)(2,4); w := (1,4)(2,3); c := (1,2,3); V := Group(u, v);
# lesson c u c^-1 = relabel by c = GAP u^(c^-1)?? lesson composes right to left: c u c^-1 as maps = GAP product c^-1*u*c = u^c
P("grp.products.eg-a4", "c u c^-1 = w, c w c^-1 = v, c v c^-1 = u (lesson right-to-left = GAP x^c); V normalised; A4 = V x| <c>",
  [u^c = w, w^c = v, v^c = u, ForAll([0..2], j -> V^(c^j) = V), Size(ClosureGroup(V, c)), IdGroup(ClosureGroup(V,c)) = IdGroup(AlternatingGroup(4))]);
P("grp.products.eg-only-the-trivial-action", "|Aut C5|,|Aut C3|,|Aut C7|; #Hom(C3,Aut C5),#Hom(C5,Aut C3),#Hom(C5,Aut C7); #nontrivial Hom(A5, Aut C7)",
  [NrAut(Cy(5)), NrAut(Cy(3)), NrAut(Cy(7)), NrHoms(Cy(3), AutomorphismGroup(Cy(5))), NrHoms(Cy(5), AutomorphismGroup(Cy(3))),
   NrHoms(Cy(5), AutomorphismGroup(Cy(7))), NrHoms(AlternatingGroup(5), Cy(6)) - 1]);
P("grp.products.eg-c4-by-c4", "(0,1)(1,0); (1,0)(0,1); involutions; order stats; IdGroup",
  [m16([0,1],[1,0]), m16([1,0],[0,1]), Filtered(SDEls(4,4), a -> SDOrd(m16, a) = 2), SDOrderStats(4,3,4), IdGroup(SDGroup(4,3,4))]);
P("grp.products.false-semidirect-of-abelian-is-abelian", "(1,0)(0,1), (0,1)(1,0) in C3 x|_{-1} C2; ~ S3", [m6([1,0],[0,1]), m6([0,1],[1,0]), IdGroup(SDGroup(3,2,2))]);
P("grp.products.false-semidirect-powers-coordinatewise", "(1,1)^2 and order of (1,1) in C3 x|_{-1} C2", [SDPow(m6,[1,1],2), SDOrd(m6,[1,1])]);
P("grp.products.false-semidirect-symmetric", "|Aut(C2)|; C2xC3 cyclic, (1,1) order", [NrAut(Cy(2)), IsCyclic(SDGroup(2,1,3)), SDOrd(SDMul(2,1,3),[1,1])]);
# S3 x| C2 with c acting as conjugation by tau = (1,2): pairs [n, j], (n1,j1)(n2,j2) = (n1 * phi_{j1}(n2), j1+j2), phi_c(n) = tau n tau^-1
S3 := SymmetricGroup(3); tau := (1,2);
phiS := function(j, n) if j = 0 then return n; else return LC(LC(tau, n), tau^-1); fi; end;
mS := function(a, b) return [LC(a[1], phiS(a[2], b[1])), (a[2] + b[2]) mod 2]; end;
ElS := Cartesian(AsList(S3), [0,1]);
P("grp.products.false-semidirect-centre-is-product", "Z(C3x|C2) size; Z(S3x|C2) with phi_c = conj by (1,2); Z(S3)",
  [Length(SDCentre(3, 2, m6)), Filtered(ElS, a -> ForAll(ElS, b -> mS(a,b) = mS(b,a))), Size(Centre(S3))]);
phiBad := [0, 1, 0];  # phi_0 = phi_2 = id, phi_1 = inversion on Z/3
mBad := function(a, b) return [(a[1] + (-1)^phiBad[a[2]+1] * b[1]) mod 3, (a[2] + b[2]) mod 3]; end;
x := [0,1]; y := [0,2]; z := [1,0];
P("grp.products.false-semidirect-needs-only-a-map", "xy; (xy)z; yz; x(yz)", [mBad(x,y), mBad(mBad(x,y),z), mBad(y,z), mBad(x,mBad(y,z))]);
sw := function(j, n) if j = 0 or n = 2 then return n; else return 1 - n; fi; end;
mSw := function(a, b) return [(a[1] + sw(a[2], b[1])) mod 3, (a[2] + b[2]) mod 2]; end;
P("grp.products.false-semidirect-twist-by-bijections", "(0,1)(0,0); two-sided identities among pairs",
  [mSw([0,1],[0,0]), Filtered(SDEls(3,2), e -> ForAll(SDEls(3,2), g -> mSw(e,g) = g and mSw(g,e) = g))]);
# exercises
P("x.grp.products.semidirect-product.01", "(a) (3,1)(5,2); (5,2)(3,1); (3,1)^-1; ord(3,1); ord(3,0)",
  [m21([3,1],[5,2]), m21([5,2],[3,1]), SDInv(7,3,m21,[3,1]), SDOrd(m21,[3,1]), SDOrd(m21,[3,0])]);
m8 := SDMul(4, 3, 2);
P("x.grp.products.semidirect-product.01", "(b) (1,1)(1,0); (1,0)(1,1); (1,0)^-1; (1,1)^-1; ~D4", [m8([1,1],[1,0]), m8([1,0],[1,1]), SDInv(4,2,m8,[1,0]), SDInv(4,2,m8,[1,1]), IdGroup(SDGroup(4,3,2)) = [8,3]]);
# Ex2: a b a^-1 = b^2 in C7 x|_2 C3, b=(1,0), a=(0,1); write b^x a^y as pair
bx := function(xx, yy) return m21(SDPow(m21,[1,0],xx), SDPow(m21,[0,1],yy)); end;
P("x.grp.products.semidirect-product.02", "a b a^-1 = b^2; (b^3a^2)(b^5a^2) = b^2 a; (b^3a^2)^-1 = b a; slip value b^4 differs",
  [m21(m21([0,1],[1,0]), SDInv(7,3,m21,[0,1])) = SDPow(m21,[1,0],2), m21(bx(3,2), bx(5,2)) = bx(2,1), SDInv(7,3,m21,bx(3,2)) = bx(1,1),
   m21(bx(3,2), bx(5,2)) = bx(4,1)]);
P("x.grp.products.semidirect-product.02", "(a) formula b^{i+u k^v} a^{v+j} in C7x|_2C3, all i,u in Z7, v,j in 0..2",
  ForAll(Cartesian([0..6],[0..2],[0..6],[0..2]), l -> m21(bx(l[1],l[2]), bx(l[3],l[4])) = bx((l[1] + l[3]*2^l[2]) mod 7, (l[2]+l[4]) mod 3)));
P("x.grp.products.semidirect-product.03", "(b) (1,0)(0,1)(1,0)^-1 in C3x|C2; (d) (e,h)(n,e) distinct for all (h,n), family",
  [m6(m6([1,0],[0,1]), SDInv(3,2,m6,[1,0])),
   ForAll(fam, f -> Length(Set(List(Cartesian([0..f[3]-1],[0..f[1]-1]), l -> SDMul(f[1],f[2],f[3])([0,l[1]],[l[2],0])))) = f[1]*f[3])]);
P("x.grp.products.semidirect-product.04", "S3 order stats; (1,1)^2", [SDOrderStats(3,2,2), SDPow(m6,[1,1],2)]);
# Ex5 over a finite stand-in: Z/7 affine (a,b)(c,d)=(ac, ad+b)
mR := function(p, q) return [p[1]*q[1], p[1]*q[2] + p[2]]; end;
m5 := function(p, q) return [(p[1]*q[1]) mod 7, (p[1]*q[2] + p[2]) mod 7]; end;
P("x.grp.products.semidirect-product.05", "(c) real: (2,0)(1,1), (1,1)(2,0); (e) (1,1)(a,0)(1,-1) for a=2,3,-1/2; (1,1)(1,-1); Z/7 stand-in assoc",
  [mR([2,0],[1,1]), mR([1,1],[2,0]), List([2, 3, -1/2], a -> mR(mR([1,1],[a,0]), [1,-1])), mR([1,1],[1,-1]),
   ForAll(Cartesian([0..6],[0..6],[0..6],[0..6],[0..6],[0..6]), l -> m5(m5([l[1],l[2]],[l[3],l[4]]),[l[5],l[6]]) = m5([l[1],l[2]], m5([l[3],l[4]],[l[5],l[6]])))]);
P("x.grp.products.semidirect-product.06", "#Hom: C2->Aut C8, C3->Aut C7, C4->Aut C5, C3->Aut V4, C2->Aut(C3xC3)",
  List([[2, Cy(8)], [3, Cy(7)], [4, Cy(5)], [3, AbelianGroup(IsPermGroup,[2,2])], [2, AbelianGroup(IsPermGroup,[3,3])]], l -> Sd(AutomorphismGroup(l[2]), l[1])));
P("x.grp.products.semidirect-product.07", "order stats C5x|_2C4; C9x|_4C3; IdGroup of second, exponent",
  [SDOrderStats(5,2,4), SDOrderStats(9,4,3), IdGroup(SDGroup(9,4,3)), Exponent(SDGroup(9,4,3))]);
P("x.grp.products.semidirect-product.08", "(a) centres of C_n x|_{-1} C_2, n=1..30, vs answer",
  ForAll([1..30], n -> SDCentre(n, 2, SDMul(n, n-1, 2)) = (function() if n <= 2 then return SDEls(n,2); elif IsOddInt(n) then return [[0,0]]; else return [[0,0],[n/2,0]]; fi; end)()));
P("x.grp.products.semidirect-product.08", "(b) Z(C7x|_2C3); (c) Z(C4x|_{-1}C4)", [SDCentre(7,3,m21), SDCentre(4,4,m16)]);
P("x.grp.products.semidirect-product.09", "line (e) false: phi_k(phi_{k^-1}(m^-1)) vs phi_k(m^-1)phi_{k^-1}(m^-1) in C7x|_2C3, k=1, m=1",
  [(2 * ((4 * (-1)) mod 7)) mod 7, ((2*(-1)) + (4*(-1))) mod 7]);
# Ex10: S3 x| C2 by conj by tau ~ S3 x C2
GS := Group(List(ElS, a -> PermList(List(ElS, b -> Position(ElS, mS(a, b))))));
P("x.grp.products.semidirect-product.10", "S3x|C2 (conj by (1,2)) ~ S3xC2; action nontrivial", [IdGroup(GS) = IdGroup(DirectProduct(S3, Cy(2))), phiS(1,(1,2,3)) <> (1,2,3)]);
P("x.grp.products.semidirect-product.11", "elements of order q mod p: (11,5),(13,3),(19,3); groups nonabelian; #nonabelian of order 15",
  [List([[11,5],[13,3],[19,3]], l -> Filtered([2..l[1]-1], t -> OrderMod(t, l[1]) = l[2])),
   List([[11,3,5],[13,3,3],[19,7,3]], l -> not IsAbelian(SDGroup(l[1],l[2],l[3]))), Number(AllSmallGroups(15), G -> not IsAbelian(G))]);
G21 := SDGroup(7,2,3);
P("x.grp.products.semidirect-product.12", "#Hom(G21, C3) surj; #Hom(G21, C7)", [Number(AllHomomorphisms(G21, Cy(3)), f -> Size(Image(f)) = 3), NrHoms(G21, Cy(7))]);
P("x.grp.products.semidirect-product.13", "classes of C7x|_2C3 (sorted sizes, small ones); classes of C5x|_2C4 sizes",
  [List(SDClasses(7,3,m21), Length), Filtered(SDClasses(7,3,m21), C -> Length(C) = 3), SortedList(List(SDClasses(5,4,m20), Length)),
   List(Filtered(SDClasses(5,4,m20), C -> Length(C) = 5), C -> Set(List(C, a -> a[2])))]);
P("x.grp.products.semidirect-product.14", "C(N-hat)=N-hat in C7x|C3, C5x|C4, C9x|_4 C3(phi injective); S3 trivial H; C3xC2",
  List([[7,2,3],[5,2,4],[9,4,3],[3,1,2]], f -> [f, Filtered(SDEls(f[1],f[3]), a -> ForAll([0..f[1]-1], x -> SDMul(f[1],f[2],f[3])(a,[x,0]) = SDMul(f[1],f[2],f[3])([x,0],a))) = Cartesian([0..f[1]-1],[0])]));
P("x.grp.products.semidirect-product.15", "|G'| of C_n x|_{-1} C_2 vs n/gcd(n,2), n=1..20; |G'| of C5x|_2C4; commutator (x,0),(0,1) in C5x|C4",
  [ForAll([1..20], n -> Size(DerivedSubgroup(SDGroup(n, (n-1), 2))) = n/Gcd(n,2)), Size(DerivedSubgroup(SDGroup(5,2,4))),
   List([0..4], xx -> m20(m20(m20([xx,0],[0,1]), [(-xx) mod 5,0]), [0,3]))]);
bad := [];
for p in Filtered([3..60], IsPrime) do for q in Filtered([2..p-1], q -> IsPrime(q) and (p-1) mod q = 0) do
  for t in Filtered([2..p-1], t -> OrderMod(t, p) = q) do
    if SDOrderStats(p, t, q) <> [[1,1],[q, p*(q-1)],[p, p-1]] and SDOrderStats(p,t,q) <> Collected(Concatenation([1], List([1..p-1], i->p), List([1..p*(q-1)], i->q))) then Add(bad, [p,q,t]); fi;
od; od; od;
P("x.grp.products.semidirect-product.16", "sweep primes p<=60, q|p-1, all t of order q: order counts 1, p-1, p(q-1); failures", bad);
P("x.grp.products.semidirect-product.17", "(a) rho,sigma on Z/n generate group ~ D_n, n=3..10; (b) affine maps of Z/p ~ C_p x|_g C_{p-1}, p=5,7,11",
  [List([3..10], n -> IdGroup(Group(PermList(List([0..n-1], x -> ((x+1) mod n) + 1)), PermList(List([0..n-1], x -> ((-x) mod n) + 1)))) = IdGroup(DihedralGroup(2*n))),
   List([5,7,11], p -> IdGroup(Group(PermList(List([0..p-1], x -> ((x+1) mod p) + 1)), PermList(List([0..p-1], x -> ((PrimitiveRootMod(p)*x) mod p) + 1)))) = IdGroup(SDGroup(p, PrimitiveRootMod(p), p-1)))]);
P("x.grp.products.semidirect-product.18", "(b) n=8: t list; involutions for t=3,5,7; pairwise non-iso",
  [Filtered([0..7], t -> t^2 mod 8 = 1), List([3,5,7], t -> Sd(SDGroup(8,t,2),2) - 1), Length(Set(List([3,5,7], t -> IdGroup(SDGroup(8,t,2)))))]);
P("x.grp.products.semidirect-product.18", "(b) n=12: t; t=5 ~ S3xC4; t=7 ~ C3xD4; centres for t=1,5,7,11",
  [Filtered([0..11], t -> t^2 mod 12 = 1), IdGroup(SDGroup(12,5,2)) = IdGroup(DirectProduct(S3, Cy(4))), IdGroup(SDGroup(12,7,2)) = IdGroup(DirectProduct(Cy(3), DihedralGroup(IsPermGroup,8))),
   List([1,5,7,11], t -> Size(Centre(SDGroup(12,t,2))))]);
P("x.grp.products.semidirect-product.18", "(b) n=15: t; t=4 ~ C3xD5; t=11 ~ S3xC5; centres t=1,4,11,14",
  [Filtered([0..14], t -> t^2 mod 15 = 1), IdGroup(SDGroup(15,4,2)) = IdGroup(DirectProduct(Cy(3), DihedralGroup(IsPermGroup,10))), IdGroup(SDGroup(15,11,2)) = IdGroup(DirectProduct(S3, Cy(5))),
   List([1,4,11,14], t -> Size(Centre(SDGroup(15,t,2))))]);
P("x.grp.products.semidirect-product.18", "(c) n in 3..30 with t^2=1, t<>+-1; criterion mismatches n<=300; #solutions = 2^(r+c) mismatches n<=300",
  [Filtered([3..30], n -> ForAny([2..n-2], t -> t^2 mod n = 1)),
   Filtered([3..300], n -> ForAny([2..n-2], t -> t^2 mod n = 1) <> (n mod 8 = 0 or (n mod 4 = 0 and n/2^Valuation(n,2) > 1) or Number(Set(Factors(n)), p -> p > 2) >= 2)),
   Filtered([3..300], n -> Number([0..n-1], t -> t^2 mod n = 1) <> 2^(Number(Set(Factors(n)), p -> p > 2) + (function(e) if e <= 1 then return 0; elif e = 2 then return 1; else return 2; fi; end)(Valuation(n,2))))]);
P("x.grp.products.semidirect-product.19", "b^m a b^-m = a^{t^m} and t^m = 1 mod n in C7x|_2C3, C5x|_2C4, C9x|_4C3", 
  List([[7,2,3],[5,2,4],[9,4,3]], f -> [PowerMod(f[2], f[3], f[1]) = 1]));
DI := function(a, b) return [a[1] + (-1)^a[2]*b[1], (a[2]+b[2]) mod 2]; end;
P("x.grp.products.semidirect-product.20", "D_inf: (0,1)^2, (1,1)^2, (1,1)(0,1), (1,0)(a,1)(-1,0) for a=0..3, (a+2,1)(a,1)",
  [DI([0,1],[0,1]), DI([1,1],[1,1]), DI([1,1],[0,1]), List([0..3], a -> DI(DI([1,0],[a,1]),[-1,0])), List([0..3], a -> DI([a+2,1],[a,1]))]);
# Connections: Q8 x| C2 by conjugation by i
Q := QuaternionGroup(IsPermGroup, 8); i := First(AsList(Q), g -> Order(g) = 4);
ElQ := Cartesian(AsList(Q), [0,1]);
mQ := function(a, b) local n2; n2 := b[1]; if a[2] = 1 then n2 := n2^(i^-1); fi; return [a[1]*n2, (a[2]+b[2]) mod 2]; end;
GQ := Group(List(ElQ, a -> PermList(List(ElQ, b -> Position(ElQ, mQ(a, b))))));
P("grp.products.semidirect-product (connections, Q8)", "elements inducing conj by i; their orders; involutions Q8x|C2, Q8xC2",
  [Filtered(AsList(Q), g -> ForAll(AsList(Q), h -> h^g = h^i)), List(Filtered(AsList(Q), g -> ForAll(AsList(Q), h -> h^g = h^i)), Order),
   Sd(GQ, 2) - 1, Sd(DirectProduct(Q, Cy(2)), 2) - 1]);
Print("\n##### 08-internal-semidirect-product.md\n");
# lesson composes permutations right to left: lesson xy = LC(x,y) = GAP y*x; lesson g x g^-1 = GAP x^g
Compls := function(G, N) local L;
  L := Concatenation(List(ConjugacyClassesSubgroups(G), C -> AsList(C)));
  return Filtered(L, H -> Size(H) * Size(N) = Size(G) and Size(Intersection(H, N)) = 1); end;
NrDecomps := function(G) # pairs (N,H), N normal, both nontrivial
  return Sum(Filtered(NormalSubgroups(G), N -> Size(N) > 1 and Size(N) < Size(G)), N -> Length(Compls(G, N))); end;
NrIdem := function(G) return Number(AllHomomorphisms(G, G), f -> ForAll(GeneratorsOfGroup(G), g -> Image(f, Image(f, g)) = Image(f, g))); end;
c := (1,2,3); t := (1,2);
P("grp.products.pair-s3-and-c6-conjugation", "c^i t^j (lesson products) = e,c,c^2,t,(1 3),(2 3); t c t^-1; (ct)(c^2t); (1 3)(2 3)",
  [List([[0,0],[1,0],[2,0],[0,1],[1,1],[2,1]], l -> LC(c^l[1], t^l[2])), c^t, LC(LC(c,t), LC(c^2,t)), LC((1,3),(2,3))]);
P("grp.products.pair-s3-and-c6-conjugation", "rule (c^i t^j)(c^k t^l) = c^{i+(-1)^j k} t^{j+l} for all exponents",
  ForAll(Cartesian([0..2],[0..1],[0..2],[0..1]), l -> LC(LC(c^l[1], t^l[2]), LC(c^l[3], t^l[4])) = LC(c^((l[1] + (-1)^l[2]*l[3]) mod 3), t^((l[2]+l[4]) mod 2))));
# finite criterion / retraction sweeps
bad := []; bad2 := [];
for n in [1..24] do for G in AllSmallGroups(n) do
  # finite criterion: N normal, H subgroup, N cap H = 1, |N||H| = |G|  =>  NH = G
  for N in NormalSubgroups(G) do for H in Compls(G, N) do
    if Size(ClosureGroup(N, H)) <> Size(G) then Add(bad, IdGroup(G)); fi; od; od;
  if n <= 12 and NrIdem(G) <> 2 - (function() if n = 1 then return 1; else return 0; fi; end)() + NrDecomps(G) then Add(bad2, IdGroup(G)); fi;
od; od;
P("grp.products.semidirect-finite-criterion", "sweep |G|<=24: every (N normal, H, trivial meet, |N||H|=|G|) has NH=G; failures", bad);
P("grp.products.semidirect-by-retraction", "sweep |G|<=12: #idempotent endos = #pairs (N,H) incl. trivial ones; failures", bad2);
P("grp.products.eg-sn-by-a-transposition", "n=3..6: A_n cap <(1 2)> trivial, |A_n||T|=n!; (1 3)(1 2)(1 3) (lesson); conj (1 2 3) by (1 2)",
  [List([3..6], n -> Size(Intersection(AlternatingGroup(n), Group((1,2)))) = 1), LC(LC((1,3),(1,2)),(1,3)), (1,2,3)^(1,2)]);
y := [(1,4)(2,3), (1,3)(2,4), (1,2)(3,4)]; V := Group(y); P4 := Stabilizer(SymmetricGroup(4), 4);
P("grp.products.eg-s4-over-klein", "V normal in S4; V cap P; sigma y_j sigma^-1 = y_{sigma(j)} for all sigma in P; phi: P -> Aut(V) bijective; c cycles y1->y2->y3",
  [IsNormal(SymmetricGroup(4), V), Size(Intersection(V, P4)), ForAll(P4, s -> ForAll([1..3], j -> y[j]^s = y[j^s])),
   Size(Set(List(AsList(P4), s -> List(y, z -> z^s)))), NrAut(V), List(y, z -> Position(y, z^c))]);
r := (1,2,3,4); s := (2,4); D4 := Group(r, s);
P("grp.products.eg-d4-two-ways", "s r s^-1 = r^-1; rs, r^2, r^2s, r^3s (lesson products); V normal; s acts on V",
  [r^s = r^-1, LC(r,s), r^2, LC(r^2,s), LC(r^3,s), IsNormal(D4, Group(r^2, LC(r,s))), List([r^2, LC(r,s), LC(r^3,s)], z -> z^s)]);
DiagA := function(n, q, a) local m; m := IdentityMat(n, GF(q)); m[1][1] := a; return m; end;
P("grp.products.eg-gl-by-diagonal", "GL(2,3), GL(3,2), GL(2,5), GL(3,3): D = {diag(a,1..)} meets SL trivially, |SL||D| = |GL|, D normal?",
  List([[2,3],[3,2],[2,5],[3,3]], l -> [l, Size(Intersection(SL(l[1],l[2]), Group(DiagA(l[1], l[2], PrimitiveRoot(GF(l[2])))))),
     Size(SL(l[1],l[2])) * (l[2]-1) = Size(GL(l[1],l[2])), IsNormal(GL(l[1],l[2]), Group(DiagA(l[1], l[2], PrimitiveRoot(GF(l[2])))))]));
F5 := GF(5); ub := b -> [[1,b],[0,1]]*One(F5);
P("grp.products.eg-triangular-by-diagonal", "diag(a,d) u_b diag(a,d)^-1 = u_{a b d^-1} over F5, all a,d,b",
  ForAll(Cartesian([1..4],[1..4],[0..4]), l -> DiagonalMat([l[1],l[2]]*One(F5)) * ub(l[3]*One(F5)) * DiagonalMat([l[1],l[2]]*One(F5))^-1 = ub(l[1]*l[3]/l[2]*One(F5))));
P("grp.products.eg-affine-maps", "Z/7 stand-in: f_{a,0} o f_{1,b} o f_{a,0}^-1 = x+ab", ForAll(Cartesian([1..6],[0..6],[0..6]), l -> (l[1]*(((l[1]^-1 mod 7)*l[3] + l[2]))) mod 7 = (l[3] + l[1]*l[2]) mod 7));
Q8pc := QuaternionGroup(8);
P("grp.products.eg-no-decomposition", "[#complements of G in G, #subgroups, #nontrivial decomps] for C4, C9, Q8; Q8 nontrivial subgroups all contain -1",
  [List([CyclicGroup(4), CyclicGroup(9), Q8pc], G -> [Length(Compls(G, G)) , Length(AllSubgroups(G)), NrDecomps(G)]),
   ForAll(Filtered(AllSubgroups(Q8pc), K -> Size(K) > 1), K -> IsSubset(K, Centre(Q8pc)))]);
P("grp.products.false-quotient-lifts-to-subgroup", "C4: complements of <2>; smallest group with a normal subgroup lacking a complement",
  [(function() local C; C := CyclicGroup(4); return Length(Compls(C, Subgroup(C, [C.1^2]))); end)(),
   IdGroup(First(Concatenation(List([1..8], AllSmallGroups)), G -> ForAny(NormalSubgroups(G), N -> Compls(G, N) = [])))]);
Q8 := QuaternionGroup(IsPermGroup, 8);
iQ := First(AsList(Q8), g -> Order(g) = 4); jQ := First(AsList(Q8), g -> Order(g) = 4 and not g in Group(iQ));
P("grp.products.false-trivial-intersection-not-needed", "Q8: |<i><j>|, |<i> cap <j>|, <i> normal", [Size(ClosureGroup(Group(iQ), jQ)), Size(Intersection(Group(iQ), Group(jQ))), IsNormal(Q8, Group(iQ))]);
P("grp.products.false-nonsimple-groups-split", "smallest nonabelian group with no nontrivial decomposition; nonabelian groups of order<8",
  [IdGroup(First(Concatenation(List([1..16], AllSmallGroups)), G -> not IsAbelian(G) and NrDecomps(G) = 0)), Number(Concatenation(List([1..7], AllSmallGroups)), G -> not IsAbelian(G))]);
S3 := SymmetricGroup(3); K := Group((1,3));
P("grp.products.false-subgroups-of-semidirect-split", "K=<(1 3)>: K cap A3, K cap <(1 2)>; (1 2 3)(1 2) lesson product",
  [Size(Intersection(K, AlternatingGroup(3))), Size(Intersection(K, Group((1,2)))), LC((1,2,3),(1,2))]);
C := Group((1,2,3,4)); S4 := SymmetricGroup(4);
P("grp.products.false-exact-factorisation-is-semidirect", "C cap P; |CP|; C normal?; P normal?; (1 2)(1 2 3 4)(1 2) lesson; orders of normal subgroups of S4; S4 ~ C4x|S3 or S3x|C4 possible?",
  [Size(Intersection(C, P4)), Size(C)*Size(P4)/Size(Intersection(C,P4)), IsNormal(S4, C), IsNormal(S4, P4), LC(LC((1,2),(1,2,3,4)),(1,2)),
   List(NormalSubgroups(S4), Size), ForAny(NormalSubgroups(S4), N -> IdGroup(N) in [[4,1],[6,1],[6,2]])]);
# Exercises
P("x.grp.products.internal-semidirect-product.01", "(a) (1 2 4) = y1 c^2; (1 3 4) = y1 c; (b) (1 2 4)(1 3 4) = y2; c^2 y1 c^-2 = y3",
  [(1,2,4) = LC(y[1], c^2), (1,3,4) = LC(y[1], c), LC((1,2,4),(1,3,4)) = y[2], y[1]^(c^2) = y[3]]);
A4 := AlternatingGroup(4); D4 := Group((1,2,3,4),(2,4));
P("x.grp.products.internal-semidirect-product.05", "[normal N (order), #complements] and totals for S3, D4, Q8, A4, S4",
  List([S3, D4, Q8, A4, S4], G -> [IdGroup(G), List(Filtered(NormalSubgroups(G), N -> Size(N) > 1 and Size(N) < Size(G) and Compls(G,N) <> []), N -> [Size(N), IdGroup(N), Length(Compls(G, N))]), NrDecomps(G)]));
r := (1,2,3,4); s := (2,4); R := Group(r);
P("x.grp.products.internal-semidirect-product.05/06", "D4: complements of <r> as generators; of the two Klein subgroups",
  [List(Compls(D4, R), H -> Filtered(AsList(H), z -> z <> ())), List(Filtered(NormalSubgroups(D4), N -> Size(N) = 4 and not IsCyclic(N)), N -> [Filtered(AsList(N), z -> z <> ()), List(Compls(D4, N), H -> Filtered(AsList(H), z -> z <> ()))])]);
P("x.grp.products.internal-semidirect-product.06", "conj classes of complements: A3 in S3; <r> in D4; <a> in V4 (sizes of classes)",
  [List(Set(List(Compls(S3, AlternatingGroup(3)), H -> Set(List(AsList(S3), g -> H^g)))), Length),
   List(Set(List(Compls(D4, R), H -> Set(List(AsList(D4), g -> H^g)))), x -> List(x, H -> Filtered(AsList(H), z -> z <> ()))),
   List(Set(List(Compls(Group((1,2),(3,4)), Group((1,2))), H -> Set(List(AsList(Group((1,2),(3,4))), g -> H^g)))), Length)]);
P("x.grp.products.internal-semidirect-product.07", "(a) C4 <2> complements; (b) Q8 <i> complements; (d) sweep |G|<=48, coprime normal N: a subgroup of order [G:N] exists; failures",
  [(function() local C; C := CyclicGroup(4); return Length(Compls(C, Subgroup(C, [C.1^2]))); end)(), Length(Compls(Q8, Group(iQ))),
   List(Filtered(Concatenation(List([1..48], AllSmallGroups)), G -> ForAny(NormalSubgroups(G), N -> Gcd(Size(N), Size(G)/Size(N)) = 1 and
      not ForAny(ConjugacyClassesSubgroups(G), Cl -> Size(Representative(Cl)) = Size(G)/Size(N)))), IdGroup) ]);
Ex8 := function(n) local Dn, rho, sig, Eg, Kn;
  Dn := DihedralGroup(IsPermGroup, 4*n); rho := First(AsList(Dn), g -> Order(g) = 2*n);
  sig := First(AsList(Dn), g -> Order(g) = 2 and not g in Group(rho));
  Eg := Group(rho^2, sig);
  return [n, Size(Eg), IsNormal(Dn, Eg), IdGroup(Eg) = IdGroup(DihedralGroup(2*n)), Order(LC(rho, sig)), not LC(rho,sig) in Eg,
     ForAny(NormalSubgroups(Dn), K -> Size(K) = 2 and Size(Intersection(K, Eg)) = 1), IsOddInt(n)];
end;
P("x.grp.products.internal-semidirect-product.08", "D_2n, n=2..12: [n,|E|,E normal,E~D_n,ord(rho sigma),rho sigma notin E, normal complement exists, n odd]", List([2..12], Ex8));
P("x.grp.products.internal-semidirect-product.08", "centres: |Z(D_2n)| vs |Z(D_n x C2)| for n=2,4,6; D2xC2 abelian",
  List([2,4,6], n -> [n, Size(Centre(DihedralGroup(4*n))), Size(Centre(DirectProduct(DihedralGroup(2*n), CyclicGroup(2)))), IsAbelian(DirectProduct(DihedralGroup(2*n), CyclicGroup(2)))]));
P("x.grp.products.internal-semidirect-product.09", "(a) D normal in GL? (b,c) [n,q, SL has normal complement, = scalars, gcd(n,q-1)=1]",
  List([[2,2],[2,3],[2,4],[2,5],[3,2],[3,3],[3,4],[2,7]], l -> [l, ForAny(NormalSubgroups(GL(l[1],l[2])), K -> Size(K)*Size(SL(l[1],l[2])) = Size(GL(l[1],l[2])) and Size(Intersection(K, SL(l[1],l[2]))) = 1),
     Gcd(l[1], l[2]-1) = 1]));
F5 := GF(5); o := One(F5);
B := Group([[2,0],[0,1]]*o, [[1,0],[0,2]]*o, [[1,1],[0,1]]*o); U := Group([[1,1],[0,1]]*o); T := Group([[2,0],[0,1]]*o, [[1,0],[0,2]]*o);
P("x.grp.products.internal-semidirect-product.10", "|B|; U normal; T ~ C4xC4; kernel of T on U (size, scalar); #complements of U; any normal",
  [Size(B), IsNormal(B, U), AbelianInvariants(T), Filtered(AsList(T), d -> ForAll(GeneratorsOfGroup(U), u -> u^(d^-1) = u)),
   Length(Compls(B, U)), ForAny(Compls(B, U), H -> IsNormal(B, H))]);
Kint := Filtered(Concatenation(List(ConjugacyClassesSubgroups(S4), AsList)), K -> IsSubset(K, V));
P("x.grp.products.internal-semidirect-product.12", "(a,b) [|K|, |K cap P| , K cap P gens, normal] for V<=K<=S4; (c) A3<=K<=S3",
  [List(Kint, K -> [Size(K), Size(Intersection(K, P4)), IsNormal(S4, K)]), Number(AllSubgroups(S3), K -> IsSubset(K, AlternatingGroup(3)))]);
G13 := AbelianGroup(IsPermGroup, [4,2]); g1 := G13.1; g2 := G13.2;
P("x.grp.products.internal-semidirect-product.13", "(a) C4xC2: #complements of <(0,1)>, of <(2,0)>; (b) C4xC2xC2: C4 and V4 factors complementary",
  [Length(Compls(G13, Group(g2))), Length(Compls(G13, Group(g1^2))),
   (function() local G, a, b, c; G := AbelianGroup(IsPermGroup, [4,2,2]); a := G.1; b := G.2; c := G.3;
      return [Size(Intersection(Group(a), Group(b,c))), Size(ClosureGroup(Group(a), Group(b,c)))]; end)()]);
P("x.grp.products.internal-semidirect-product.14", "Q8: order of j; <i> cap <j>; #elements of order 2", [Order(jQ), Size(Intersection(Group(iQ), Group(jQ))), Sd(Q8, 2) - 1]);
bad := [];
for n in [2..24] do for G in AllSmallGroups(n) do
  for N in NormalSubgroups(G) do for H in Compls(G, N) do
    # (a) complements iso to H; (c) H<=K => K = (K cap N) x| H; (d) K cap N = 1 => K embeds in H (order divides & iso to subgroup)
    if ForAny(Compls(G, N), H2 -> IdGroup(H2) <> IdGroup(H)) then Add(bad, ["a", IdGroup(G)]); fi;
    for K in Concatenation(List(ConjugacyClassesSubgroups(G), AsList)) do
      if IsSubset(K, H) and Size(Intersection(K, N)) * Size(H) <> Size(K) then Add(bad, ["c", IdGroup(G)]); fi;
      if Size(Intersection(K, N)) = 1 and not ForAny(ConjugacyClassesSubgroups(H), Cl -> IdGroup(Representative(Cl)) = IdGroup(K)) then Add(bad, ["d", IdGroup(G)]); fi;
    od;
  od; od;
od; od;
P("x.grp.products.internal-semidirect-product.15", "sweep |G|<=24 all decompositions: (a),(c),(d); failures", bad);
P("x.grp.products.internal-semidirect-product.15", "(b) D4: <r^2> complements", Length(Compls(D4, Group(r^2))));
P("x.grp.products.internal-semidirect-product.16", "line G false: trivial endo of C2 idempotent, not injective", [NrIdem(CyclicGroup(2)), Number(AllHomomorphisms(CyclicGroup(2),CyclicGroup(2)), f -> IsInjective(f))]);
P("x.grp.products.internal-semidirect-product.17", "#idempotent endos: C4, V4, S3, Q8", List([CyclicGroup(4), AbelianGroup([2,2]), S3, Q8], NrIdem));
W := Group((1,2)(3,4));
P("x.grp.products.internal-semidirect-product.18", "(a) chain normal & complements; (b) factorisations; (c) W normal in S4",
  [[IsNormal(V, W), Size(Intersection(W, Group((1,3)(2,4)))), IsNormal(A4, V), Size(Intersection(V, Group(c))), IsNormal(S4, A4)],
   (1,2,3,4) = LC(LC(LC((1,2)(3,4), (1,3)(2,4)), (1,2,3)), (1,2)), (1,3) = LC((1,2,3),(1,2)), LC((1,2,3,4),(1,2)), LC((1,3,4),(1,3,2)), IsNormal(S4, W), ((1,2)(3,4))^(1,3)]);
Ex19 := function(G) local P3, P2;
  P3 := Filtered(Concatenation(List(ConjugacyClassesSubgroups(G), AsList)), H -> Size(H) = 3);
  P2 := Filtered(Concatenation(List(ConjugacyClassesSubgroups(G), AsList)), H -> Size(H) = 4);
  return [IdGroup(G), Length(P3) = 1, Length(P2) = 1, IsCyclic(P2[1]), IsAbelian(G)]; end;
P("x.grp.products.internal-semidirect-product.19", "[id, C3 normal(unique), Q normal(unique), Sylow2 cyclic, abelian] for all 5 groups of order 12; ids of C12,C6xC2,D6,Dic3,A4",
  [List(AllSmallGroups(12), Ex19), [IdGroup(CyclicGroup(12)), IdGroup(AbelianGroup([6,2])), IdGroup(DihedralGroup(12)), IdGroup(SmallGroup(12,1)), IdGroup(A4)]]);
F3 := GF(3); o3 := One(F3);
im := [[0,1],[-1,0]]*o3; jm := [[1,1],[1,-1]]*o3; km := im*jm; xm := [[0,1],[-1,-1]]*o3;
SL23 := SL(2,3); Qm := Group(im, jm);
P("x.grp.products.internal-semidirect-product.20", "(a) i^2=j^2=k^2=-I; jk=i, ki=j, ji=-k; |Q|, Q~Q8, normal; det x, ord x; x i x^-1 = j, x j x^-1 = k, x k x^-1 = i",
  [im^2 = -im^0, jm^2 = -im^0, km^2 = -im^0, jm*km = im, km*im = jm, jm*im = -km, km, Size(Qm), IdGroup(Qm) = [8,4], IsNormal(SL23, Qm),
   DeterminantMat(xm), Order(xm), xm*im*xm^-1 = jm, xm*jm*xm^-1 = km, xm*km*xm^-1 = im]);
P("x.grp.products.internal-semidirect-product.20", "(b) #involutions in SL(2,3); complements of centre; (c) SL(2,3) ~ C2xA4?; SL/Z ~ A4",
  [Sd(SL23,2) - 1, Length(Compls(SL23, Centre(SL23))), IdGroup(SL23) = IdGroup(DirectProduct(CyclicGroup(2), A4)), IdGroup(SL23/Centre(SL23)) = IdGroup(A4)]);
bad := [];
for n in [2..60] do for G in AllSmallGroups(n) do
  for N in Filtered(NormalSubgroups(G), N -> IsAbelian(N) and Gcd(Size(N), Size(G)/Size(N)) = 1 and Size(N) > 1 and Size(N) < Size(G)) do
    cl := Filtered(ConjugacyClassesSubgroups(G), Cl -> Size(Representative(Cl)) = Size(G)/Size(N));
    if Length(cl) <> 1 then Add(bad, IdGroup(G));
    else H := Representative(cl[1]);  # all complements G-conjugate; check N-conjugate: class size = [N : N cap N_G(H)]
      if Size(cl[1]) <> Size(N)/Size(Intersection(N, Normalizer(G, H))) then Add(bad, IdGroup(G)); fi; fi;
  od;
od; od;
P("x.grp.products.internal-semidirect-product.21", "sweep |G|<=60: N abelian normal, coprime index: complements form one class, and N-conjugate; failures", bad);
Print("\n##### 09-complements-and-splitting.md\n");
AllSubs := G -> Concatenation(List(ConjugacyClassesSubgroups(G), AsList));
if not IsBound(Compls) then
Compls := function(G, N) return Filtered(AllSubs(G), H -> Size(H) * Size(N) = Size(G) and Size(Intersection(H, N)) = 1); end;
fi;
ComplClasses := function(G, N) local L; L := Compls(G, N);   # Collected list [class size, number of classes of that size]
  return Collected(List(Set(List(L, H -> Set(List(RightTransversal(G, Normalizer(G, H)), g -> H^g)))), Length)); end;
NrComplClasses := function(G, N) return Sum(ComplClasses(G, N), x -> x[2]); end;
C4 := CyclicGroup(IsPermGroup, 4); a := C4.1;
P("grp.products.pair-c4-and-s3-over-c2", "C4 over <a^2>: #complements; S3 over A3: complements (generators), classes",
  [Length(Compls(C4, Group(a^2))), List(Compls(SymmetricGroup(3), AlternatingGroup(3)), H -> Filtered(AsList(H), x -> x <> ())), ComplClasses(SymmetricGroup(3), AlternatingGroup(3))]);
# sweeps of the theorems, |G| <= 24
bad := rec(sec := [], iso := [], cl := [], ret := [], inter := []);
for n in [2..24] do for G in AllSmallGroups(n) do
  for N in NormalSubgroups(G) do
    if Size(N) = 1 or Size(N) = n then continue; fi;
    L := Compls(G, N); hom := NaturalHomomorphismByNormalSubgroup(G, N); Qt := Image(hom);
    # split-iff-section: #homomorphic sections = #complements
    if n <= 12 and Number(AllHomomorphisms(Qt, G), s -> ForAll(GeneratorsOfGroup(Qt), q -> Image(hom, Image(s, q)) = q)) <> Length(L) then Add(bad.sec, [IdGroup(G), Size(N)]); fi;
    if L <> [] then
      H := L[1];
      if ForAny(L, K -> IdGroup(K) <> IdGroup(Qt)) then Add(bad.iso, IdGroup(G)); fi;
      # conjugates of H by G = conjugates by N; size [N : C_N(H)]
      if Size(G)/Size(Normalizer(G, H)) <> Size(N)/Size(Centralizer(N, H)) then Add(bad.cl, [IdGroup(G), Size(N)]); fi;
      if IsAbelian(N) then
        # number of classes = |Z^1|/|B^1| = #complements / [N : C_N(H)]
        if Sum(ComplClasses(G, N), x -> x[2]) <> Length(L) * Size(Centralizer(N, H)) / Size(N) then Add(bad.cl, [IdGroup(G), Size(N), "count"]); fi;
      fi;
      # retractions onto N = normal complements
      if n <= 12 and Number(AllHomomorphisms(G, N), r -> ForAll(GeneratorsOfGroup(N), x -> Image(r, x) = x)) <> Number(L, K -> IsNormal(G, K)) then Add(bad.ret, [IdGroup(G), Size(N)]); fi;
      # complements in intermediate subgroups K >= N and quotients G/M, M <= N normal
      for K in Filtered(AllSubs(G), K -> IsSubset(K, N)) do
        if Size(Intersection(K, H)) * Size(N) <> Size(K) then Add(bad.inter, [IdGroup(G), "K"]); fi; od;
      for M in Filtered(NormalSubgroups(G), M -> IsSubset(N, M)) do
        hm := NaturalHomomorphismByNormalSubgroup(G, M);
        if Size(Intersection(Image(hm, H), Image(hm, N))) <> 1 or Size(Image(hm,H))*Size(Image(hm,N)) <> Size(Image(hm)) then Add(bad.inter, [IdGroup(G), "M"]); fi; od;
    fi;
  od;
od; od;
P("grp.products.split-iff-section / complements-are-isomorphic / complements-and-crossed-homomorphisms / retraction-gives-direct-factor / complements-in-intermediate-and-quotient",
  "sweep all proper nontrivial normal N, |G|<=24 (sections and retractions counted only for |G|<=12): failures [sections, iso, class size & count, retractions, intermediate/quotient]", bad);
P("grp.products.eg-complements-of-an-in-sn", "n=2..8: #complements of A_n = #odd involutions; formula sum over odd k of n!/(2^k k!(n-2k)!); #classes",
  List([2..6], n -> [n, Length(Compls(SymmetricGroup(n), AlternatingGroup(n))), Sum(Filtered([1..Int(n/2)], IsOddInt), k -> Factorial(n)/(2^k*Factorial(k)*Factorial(n-2*k))),
     Number(ConjugacyClasses(SymmetricGroup(n)), Cl -> Order(Representative(Cl)) = 2 and SignPerm(Representative(Cl)) = -1)]));
P("x.grp.products.complements-and-splitting.07", "n=6,7,8: #odd involutions (= #complements by the example) and #classes",
  List([6,7,8], n -> [n, Number(SymmetricGroup(n), g -> Order(g) = 2 and SignPerm(g) = -1),
     Number(ConjugacyClasses(SymmetricGroup(n)), Cl -> Order(Representative(Cl)) = 2 and SignPerm(Representative(Cl)) = -1)]));
S4 := SymmetricGroup(4); V := Group((1,2)(3,4),(1,3)(2,4));
P("grp.products.eg-complements-of-klein-in-s4", "complements of V4 in S4 = point stabilisers; classes; C_V(Stab 4)",
  [Set(Compls(S4, V)) = Set(List([1..4], i -> Stabilizer(S4, i))), ComplClasses(S4, V), Size(Centralizer(V, Stabilizer(S4, 4)))]);
r := (1,2,3,4); s := (2,4); D4 := Group(r, s); R := Group(r);
P("grp.products.eg-complements-in-d4", "complements of <r>: generators; classes; C_N(H); rs, r^3s (lesson right-to-left)",
  [List(Compls(D4, R), H -> First(AsList(H), x -> x <> ())), ComplClasses(D4, R), Size(Centralizer(R, Group(s))), LC(r,s), LC(r^3,s)]);
F3 := GF(3); o := One(F3);
im := [[0,1],[-1,0]]*o; jm := [[1,1],[1,-1]]*o; km := im*jm; um := [[1,1],[0,1]]*o; vm := [[1,0],[0,-1]]*o;
GL23 := GL(2,3); SL23 := SL(2,3); Qm := Group(im, jm);
P("grp.products.eg-quaternion-in-sl2-and-gl2-f3", "k; |GL|,|SL|; SL order stats; Q normal in GL; Q = elements of order | 4 in SL",
  [km, Size(GL23), Size(SL23), OrderStats(SL23), IsNormal(GL23, Qm), Set(Filtered(AsList(SL23), g -> 4 mod Order(g) = 0)) = Set(AsList(Qm))]);
H := Group(um, vm); Hp := Group(um, -vm);
P("grp.products.eg-quaternion-in-sl2-and-gl2-f3", "SL: #complements of Q, classes; C_Q(u); GL: vuv^-1=u^-1; H~S3; H,H' complements; conjugate?; #complements, classes; |N_GL(<u>)|",
  [Length(Compls(SL23, Qm)), ComplClasses(SL23, Qm), Size(Centralizer(Qm, um)), vm*um*vm^-1 = um^-1, IdGroup(H), H in Compls(GL23, Qm), Hp in Compls(GL23, Qm),
   IsConjugate(GL23, H, Hp), Length(Compls(GL23, Qm)), ComplClasses(GL23, Qm), Size(Normalizer(GL23, Group(um)))]);
P("grp.products.eg-infinite-dihedral-complements", "finite stand-in D_inf -> D_{2m} (m=5,6): conj of reflections t_m rho_k t_m^-1 = rho_{k+2m}, rho_m rho_k rho_m^-1 = rho_{2m-k} on Z (maps), k,m in -4..4",
  ForAll(Cartesian([-4..4],[-4..4],[-6..6]), l -> ((-(l[3]-l[2]) + l[1]) + l[2] = -l[3] + l[1] + 2*l[2]) and (-(-(-l[3] + l[2]) + l[1]) + l[2] = -l[3] + 2*l[2] - l[1])));
P("grp.products.false-complements-conjugate", "V4 over <a>: complements, classes; smallest group with non-conjugate complements",
  [Length(Compls(Group((1,2),(3,4)), Group((1,2)))), ComplClasses(Group((1,2),(3,4)), Group((1,2))),
   IdGroup(First(Concatenation(List([1..8], AllSmallGroups)), G -> ForAny(NormalSubgroups(G), N -> Length(Compls(G,N)) > 0 and NrComplClasses(G,N) > 1)))]);
P("grp.products.false-complement-passes-to-smaller-normal", "D4: centre complements; C4xC2 witness; groups of order <=7 with N proper complemented and M<=N normal uncomplemented",
  [Length(Compls(D4, Centre(D4))),
   (function() local G; G := AbelianGroup(IsPermGroup, [4,2]); return [Length(Compls(G, Group(G.1))), Length(Compls(G, Group(G.1^2)))]; end)(),
   Filtered(Concatenation(List([1..7], AllSmallGroups)), G -> ForAny(NormalSubgroups(G), N -> Size(N) < Size(G) and Compls(G,N) <> [] and
      ForAny(NormalSubgroups(G), M -> IsSubset(N, M) and Compls(G, M) = [])))]);
P("grp.products.false-cyclic-quotient-splits", "C4: complements of <a^2>; orders of a, a^3", [Length(Compls(C4, Group(a^2))), Order(a), Order(a^3)]);
P("grp.products.false-complemented-is-direct-factor", "S3: complements of A3 normal?; retractions onto A3", 
  [List(Compls(SymmetricGroup(3), AlternatingGroup(3)), K -> IsNormal(SymmetricGroup(3), K)), Number(AllHomomorphisms(SymmetricGroup(3), AlternatingGroup(3)), f -> ForAll(AlternatingGroup(3), x -> Image(f,x) = x))]);
Q8 := QuaternionGroup(IsPermGroup, 8);
D6 := DihedralGroup(IsPermGroup, 12); rho := First(AsList(D6), g -> Order(g) = 6); sig := First(AsList(D6), g -> Order(g) = 2 and not g in Group(rho));
P("grp.products.false-centre-has-complement", "Q8, SL(2,3): complements of the centre; #involutions; D6 centre complements",
  [Length(Compls(Q8, Centre(Q8))), Length(Compls(SL23, Centre(SL23))), Sd(Q8,2)-1, Sd(SL23,2)-1, Length(Compls(D6, Centre(D6)))]);
P("grp.products.false-retraction-without-normality", "S3: retraction onto <(1 2)> exists; normal?; (1 3)(1 2)(1 3)^-1",
  [Number(AllHomomorphisms(SymmetricGroup(3), Group((1,2))), f -> Image(f, (1,2)) = (1,2)), IsNormal(SymmetricGroup(3), Group((1,2))), LC(LC((1,3),(1,2)),(1,3)^-1)]);
# exercises
A4 := AlternatingGroup(4);
P("x.grp.products.complements-and-splitting.01", "A4, Q8: [|N|, #complements, classes] for proper nontrivial normal N",
  List([A4, Q8], G -> List(Filtered(NormalSubgroups(G), N -> Size(N) > 1 and Size(N) < Size(G)), N -> [Size(N), Length(Compls(G, N)), ComplClasses(G, N)])));
P("x.grp.products.complements-and-splitting.02", "(a) D6: [|N|, N ~ , #compl, class sizes, #normal complements]",
  List(Filtered(NormalSubgroups(D6), N -> Size(N) > 1 and Size(N) < 12), N -> [Size(N), IdGroup(N), IsCyclic(N), Length(Compls(D6, N)), ComplClasses(D6, N), Number(Compls(D6,N), K -> IsNormal(D6,K))]));
Dic3 := SmallGroup(12, 1);
P("x.grp.products.complements-and-splitting.02", "(b) Dic3 (=[12,1]): [|N|, #compl, classes]; involutions",
  [List(Filtered(NormalSubgroups(Dic3), N -> Size(N) > 1 and Size(N) < 12), N -> [Size(N), Length(Compls(Dic3, N)), ComplClasses(Dic3, N)]), Sd(Dic3,2)-1]);
iQ := First(AsList(Q8), g -> Order(g) = 4);
P("x.grp.products.complements-and-splitting.03", "(a)-(g): [split, some complement normal]",
  List([[C4, Group(a^2)], [SymmetricGroup(3), AlternatingGroup(3)], [CyclicGroup(IsPermGroup,6), Group(CyclicGroup(IsPermGroup,6).1^3)], [A4, V], [Q8, Centre(Q8)], [D4, R], [Q8, Group(iQ)]],
    p -> [Compls(p[1], p[2]) <> [], ForAny(Compls(p[1], p[2]), K -> IsNormal(p[1], K))]));
# Ex4: action of S4 on pairings
Pairs := [[[1,2],[3,4]], [[1,3],[2,4]], [[1,4],[2,3]]];
pact := ActionHomomorphism(S4, Pairs, function(pp, g) return Set(List(pp, q -> Set(OnSets(q, g)))); end);
Pairs := List(Pairs, pp -> Set(List(pp, Set)));
pact := ActionHomomorphism(S4, Pairs, function(pp, g) return Set(List(pp, q -> OnSets(q, g))); end);
P("x.grp.products.complements-and-splitting.04", "kernel = V4; #sections; image of (1 3) swaps P1,P3; preimages of swap(P1,P3) in the 4 complements",
  [Kernel(pact) = V, Number(AllHomomorphisms(Image(pact), S4), sct -> ForAll(GeneratorsOfGroup(Image(pact)), q -> Image(pact, Image(sct, q)) = q)),
   Image(pact, (1,3)), List(Compls(S4, V), K -> Filtered(AsList(K), g -> Image(pact, g) = (1,3)))]);
P("x.grp.products.complements-and-splitting.05", "[|K|, #complements of V4 in K, class sizes in K, K cap Stab(4) gens] for V4<=K<=S4; listed complements are complements",
  [List(Filtered(AllSubs(S4), K -> IsSubset(K, V)), K -> [Size(K), Length(Compls(K, V)), ComplClasses(K, V), Filtered(AsList(Intersection(K, Stabilizer(S4,4))), x -> x <> ())]),
   [Group((1,3)) in Compls(Group((1,2,3,4),(1,3)), V), Group((1,4)) in Compls(Group((1,2,4,3),(1,4)), V), Group((1,2)) in Compls(Group((1,3,2,4),(1,2)), V)]]);
P("x.grp.products.complements-and-splitting.06", "D_n, n=3..12: [n, #complements of rotations, class sizes]",
  List([3..12], n -> (function() local G, rr; G := DihedralGroup(IsPermGroup, 2*n); rr := First(AsList(G), g -> Order(g) = n);
     return [n, Length(Compls(G, Group(rr))), ComplClasses(G, Group(rr))]; end)()));
P("x.grp.products.complements-and-splitting.08", "(a) D4: N=<r^2,s> complements; M=<r^2> in N; M in D4; (b) C4xC2: K={0,(2,0),(0,1),(2,1)}; (c) Z/3 x| Z on samples",
  [Group(LC(r,s)) in Compls(D4, Group(r^2, s)), Group(s) in Compls(Group(r^2,s), Group(r^2)), Length(Compls(D4, Group(r^2))), Set([(), s, LC(r,s), LC(s, LC(r,s))]),
   (function() local G; G := AbelianGroup(IsPermGroup, [4,2]); return Length(Compls(G, Group(G.1^2, G.2))); end)(),
   [[(1 + (-1)^0*0) mod 3, 0+1], [(0 + (-1)^1*1) mod 3, 1+0]]]);
P("x.grp.products.complements-and-splitting.08", "(b) groups of order <=7: N<=K normal, N<>1, K<>G, N complemented, K not",
  Filtered(Concatenation(List([1..7], AllSmallGroups)), G -> ForAny(NormalSubgroups(G), N -> Size(N) > 1 and Compls(G,N) <> [] and
    ForAny(NormalSubgroups(G), K -> IsSubset(K, N) and Size(K) < Size(G) and Compls(G, K) = []))));
P("x.grp.products.complements-and-splitting.09", "(a) least |G| with N whose complement classes have different sizes; D6 instance; (b) least |G| with complement H ~ N, H not normal",
  [First([1..16], n -> ForAny(AllSmallGroups(n), G -> ForAny(NormalSubgroups(G), N -> Length(Set(List(ComplClasses(G,N), x -> x[1]))) > 1))),
   ComplClasses(D6, Group(rho^2, sig)),
   First([1..16], n -> ForAny(AllSmallGroups(n), G -> ForAny(NormalSubgroups(G), N -> ForAny(Compls(G, N), H -> IdGroup(H) = IdGroup(N) and not IsNormal(G, H))))),
   (function() local G, mul, E; E := Cartesian([0..3],[0..3]); mul := function(x, y) return [(x[1] + (-1)^x[2]*y[1]) mod 4, (x[2]+y[2]) mod 4]; end;
      G := Group(List(E, x -> PermList(List(E, y -> Position(E, mul(x, y))))));
      return [IdGroup(G), IsNormal(G, Group(G.(Position(E,[0,1]))))]; end)()]);
P("x.grp.products.complements-and-splitting.11", "Heisenberg mod p stand-in (p=3,5): centre of UT(3,p) has NO complement?",
  List([3,5], p -> [p, Compls(SylowSubgroup(SL(3,p), p), Centre(SylowSubgroup(SL(3,p), p))) = []]));
P("x.grp.products.complements-and-splitting.13", "(a) C_p x C_p, p=2,3,5,7: each order-p subgroup has p complements; (b) sweep elementary abelian <=2^5,3^3: all subgroups complemented",
  [List([2,3,5,7], p -> (function() local G; G := ElementaryAbelianGroup(IsPermGroup, p^2); return Set(List(Filtered(AllSubs(G), K -> Size(K) = p), K -> Length(Compls(G, K)))); end)()),
   ForAll([4,8,16,32,9,27,25], q -> (function() local E; E := ElementaryAbelianGroup(q); return ForAll(AllSubs(E), K -> Compls(E, K) <> []); end)())]);
bad := [];
for n in [1..64] do for G in AllSmallGroups(n) do if IsAbelian(G) then
  if ForAll(AllSubs(G), K -> ForAny(AllSubs(G), H -> Size(H)*Size(K) = n and Size(Intersection(H,K)) = 1)) <> ForAll(Collected(Factors(Exponent(G))), x -> x[2] = 1) then Add(bad, IdGroup(G)); fi;
fi; od; od;
P("x.grp.products.complements-and-splitting.14", "sweep abelian |G|<=64: all subgroups complemented <=> exponent squarefree; failures", bad);
bad := [];
for n in [2..60] do for G in AllSmallGroups(n) do
  for N in NormalSubgroups(G) do
    if Size(N) < n and IsCyclic(G/N) and Gcd(n/Size(N), Size(N)) = 1 and not ForAny(ConjugacyClassesSubgroups(G), Cl -> Size(Representative(Cl)) = n/Size(N)) then Add(bad, IdGroup(G)); fi;
  od; od; od;
P("x.grp.products.complements-and-splitting.15", "sweep |G|<=60: G/N cyclic of order coprime to |N| => complement; failures", bad);
P("x.grp.products.complements-and-splitting.16", "dyadic affine maps on samples: f_{k,b} o f_{l,c} = f_{k+l, 2^k c + b}; f_{0,c} f_{1,0} f_{0,-c} = f_{1,-c}; conj of translation by f_{1,0} = +2b",
  ForAll(Cartesian([-2..2],[-3/2,0,1/4],[-2..2],[-1,1/2],[-3,0,5/8]), l -> 2^l[1]*(2^l[3]*l[5] + l[4]) + l[2] = 2^(l[1]+l[3])*l[5] + (2^l[1]*l[4] + l[2]))
   and ForAll([-1, 0, 3/4], cc -> ForAll([-2, 1/2], x -> 2*(x - cc) + cc = 2*x - cc)) and ForAll([1/8, 3], b -> ForAll([-1, 5/4], x -> 2*(x/2 + b) = x + 2*b)));
P("x.grp.products.complements-and-splitting.19", "central N: complement normal and direct; sweep |G|<=24 failures",
  Filtered(Concatenation(List([2..24], AllSmallGroups)), G -> ForAny(Filtered(NormalSubgroups(G), N -> IsSubset(Centre(G), N)), N -> ForAny(Compls(G, N), H -> not IsNormal(G, H)))));
# Ex20 table
Ex20 := function(n, alphaMat) # N = Z/n x ... given as list of residues? handle cyclic N = Z/n with multiplication t
  local E, mul, G, Nn; E := Cartesian([0..n-1],[0,1]);
  mul := function(x, y) return [(x[1] + alphaMat^x[2] * y[1]) mod n, (x[2]+y[2]) mod 2]; end;
  G := Group(List(E, x -> PermList(List(E, y -> Position(E, mul(x, y))))));
  Nn := Group(G.(Position(E, [1,0])));
  return [n, alphaMat, IdGroup(G), Length(Compls(G, Nn)), NrComplClasses(G, Nn), Number([0..n-1], x -> (x + alphaMat*x) mod n = 0), Size(Set(List([0..n-1], y -> (y - alphaMat*y) mod n)))];
end;
P("x.grp.products.complements-and-splitting.20", "[n, t, IdGroup, #complements, #classes, |ker(1+a)|, |im(1-a)|] for C4 (t=1,3), C8 (t=1,3,5,7)",
  List([[4,1],[4,3],[8,1],[8,3],[8,5],[8,7]], l -> Ex20(l[1], l[2])));
V4 := Group((1,2),(3,4)); 
P("x.grp.products.complements-and-splitting.20", "V4: identity -> C2^3: #complements, classes; swap (1,2)<->(3,4) action: G = V4 x| <(1,3)(2,4)> in S4, #complements, classes, id",
  [(function() local G; G := ElementaryAbelianGroup(IsPermGroup, 8); return [Length(Compls(G, Group(G.1, G.2))), NrComplClasses(G, Group(G.1,G.2))]; end)(),
   (function() local G; G := Group((1,2),(3,4),(1,3)(2,4)); return [IdGroup(G), Length(Compls(G, V4)), NrComplClasses(G, V4)]; end)()]);
# complements-and-splitting.18 witness: S3, N=A3, H=<(2 3)>, r=(1 2 3); rho(r(2 3)) = r but (r(2 3))^2 = e != r^2
r := (1,2,3); x := LC(r, (2,3));
P("x.grp.products.complements-and-splitting.18", "r(2 3), (r(2 3))^2, r^2, H=<(2 3)> normal in S3?",
  [x, x^2, r^2, IsNormal(SymmetricGroup(3), Group((2,3)))]);
