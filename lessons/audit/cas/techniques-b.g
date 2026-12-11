# techniques-b.g -- GAP 4.12 checks for the last eleven technique lessons in lessons/techniques/
#   count-two-ways, define-on-generators-and-check-relations, define-the-smallest-such-object,
#   distinguish-by-an-invariant, do-linear-algebra-over-fp, fibres-are-cosets, lift-from-a-quotient,
#   pass-through-a-characteristic-subgroup, recognise-a-product-from-inside, split-with-a-section,
#   use-the-smallest-prime-divisor.
# Run: timeout 900 gap -q techniques-b.g < /dev/null
# Each line prints: unit id | what is computed | value.  Compare by eye with the lesson text.
# Conventions (README): D_n of order 2n = DihedralGroup(2n); lesson sigma*tau = GAP tau*sigma
# for permutations (LP below); lesson g x g^-1 = GAP x^g for permutations, g*x*g^-1 otherwise.
SetInfoLevel(InfoWarning, 0); SetInfoLevel(InfoPerformance, 0);
SizeScreen([4000, 24]);
P := function(id, what, val) Print(id, " | ", what, " | ", val, "\n"); end;
LP := l -> Product(Reversed(l));             # lesson product of permutations, right to left
OrderStats := G -> Collected(List(AsList(G), Order));
ClassSizes := G -> SortedList(List(ConjugacyClasses(G), Size));
Iso := function(A, B) return IsomorphismGroups(A, B) <> fail; end;
Cy := n -> CyclicGroup(IsPermGroup, n);
Dn := n -> DihedralGroup(IsPermGroup, 2*n);
Fix := function(g, X, act) return Number(X, x -> act(x, g) = x); end;
SubsOfOrder := function(G, n) return Filtered(AllSubgroups(G), H -> Size(H) = n); end;
NrSyl := function(G, p) return Size(ConjugacyClassSubgroups(G, SylowSubgroup(G, p))); end;
Tm := Runtime();
r := (); s := (); x := 0;
TIME := function() Print("#time ", Runtime() - Tm, "\n"); Tm := Runtime(); end;

Print("\n##### count-two-ways.md\n");
S4 := SymmetricGroup(4);
pairs := Concatenation(List(SubsOfOrder(S4, 8), H -> List(SubsOfOrder(S4, 6), K -> [H, K])));
P("count-two-ways problem 1", "all (H,K) orders 8,6 in S4: nr pairs; set of [|H meet K|, |HK|]",
  [Length(pairs), Set(pairs, x -> [Size(Intersection(x[1], x[2])), Size(Set(ListX(AsList(x[1]), AsList(x[2]), \*)))])]);
H := Group((1,2,3,4), (1,3)); K := Stabilizer(S4, 4);
P("count-two-ways problem 1", "named H=<(1234),(13)>, K=Stab(4): sizes; fibre sizes of (h,k)->hk",
  [Size(H), Size(K), Set(Collected(ListX(AsList(H), AsList(K), \*)), x -> x[2]), Size(Set(ListX(AsList(H), AsList(K), \*)))]);
P("count-two-ways problem 2", "S4: fixed points by class (rep, size, nr fixed); total",
  [List(ConjugacyClasses(S4), c -> [Representative(c), Size(c), 4 - NrMovedPoints(Representative(c))]),
   Sum(AsList(S4), g -> 4 - NrMovedPoints(g))]);
P("count-two-ways problem 2", "n=1..7: sum_g |fix g| = n!",
  List([1..7], n -> [Sum(AsList(SymmetricGroup(n)), g -> Number([1..n], i -> i^g = i)), Factorial(n)]));
P("count-two-ways problem 3", "nr subgroups of order 4 in C2^3", Length(SubsOfOrder(ElementaryAbelianGroup(8), 4)));
P("count-two-ways problem 3", "p=2,3,5: nr subgroups of order p^2 in C_p^3; p^2+p+1",
  List([2,3,5], p -> [Length(SubsOfOrder(ElementaryAbelianGroup(p^3), p^2)), p^2+p+1]));
# cube faces: 1 front,2 back,3 left,4 right,5 top,6 bottom
vert := (1,3,2,4);   # quarter turn about vertical axis: front->left->back->right
horiz := (1,5,2,6);  # quarter turn about left-right axis: front->top->back->bottom
Cube := Group(vert, horiz);
P("tech.count-two-ways.eg-orbit-stabiliser", "|cube rotations on faces|; orbit of front; |stab front|; stab fixes back; orbits of front under <vert>, <horiz>",
  [Size(Cube), Length(Orbit(Cube, 1)), Size(Stabilizer(Cube, 1)), ForAll(Stabilizer(Cube,1), g -> 2^g = 2),
   Orbit(Group(vert), 1), Orbit(Group(horiz), 1)]);
S3 := SymmetricGroup(3);
X9 := Cartesian([1..3], [1..3]);
P("tech.count-two-ways.eg-orbit-counting", "S3 on ordered pairs: (rep, class size, fixed); sum; nr orbits",
  [List(ConjugacyClasses(S3), c -> [Representative(c), Size(c), Fix(Representative(c), X9, OnTuples)]),
   Sum(AsList(S3), g -> Fix(g, X9, OnTuples)), Length(Orbits(S3, X9, OnTuples))]);
P("tech.count-two-ways.eg-totient-sum", "phi(d) for d | 12; sum", [List(DivisorsInt(12), Phi), Sum(DivisorsInt(12), Phi)]);
P("tech.count-two-ways.eg-totient-sum", "sum_{d|n} phi(d) = n for n<=300", ForAll([1..300], n -> Sum(DivisorsInt(n), Phi) = n));
cnt := 0; bad := 0; eq := [];
for n in [1..64] do for G in AllSmallGroups(n) do
  cp := Sum(AsList(G), x -> Size(Centralizer(G, x)));
  if cp <> NrConjugacyClasses(G) * n then bad := bad + 1; fi;
  if not IsAbelian(G) then
    if 8*cp > 5*n^2 then bad := bad + 1; fi;
    if 8*cp = 5*n^2 then AddSet(eq, IdGroup(G)); fi;
  fi; cnt := cnt + 1;
od; od;
P("tech.count-two-ways.eg-commuting-probability", "groups of order <=64: nr groups; failures of #commuting=k|G| or <=5/8|G|^2; nonabelian with equality (IdGroup)", [cnt, bad, eq]);
P("tech.count-two-ways.eg-commuting-probability", "D4, Q8: order, nr classes", [[Size(Dn(4)), NrConjugacyClasses(Dn(4))], [8, NrConjugacyClasses(QuaternionGroup(8))]]);
for p in [2,3,5,7] do
  G := GL(2, p);
  UT := Group([[One(GF(p)), One(GF(p))], [Zero(GF(p)), One(GF(p))]]);
  Np := Filtered(Cartesian(List([1..4], i -> AsList(GF(p)))), v -> IsZero([[v[1],v[2]],[v[3],v[4]]]^2));
  P("tech.count-two-ways.eg-sylow-count-in-gl2", Concatenation("p=", String(p), ": |GL2|, p(p-1)^2(p+1), n_p, p+1, #elts of order p, #N with N^2=0, all have tr=det=0, unitriangular is Sylow"),
    [Size(G), p*(p-1)^2*(p+1), NrSyl(G, p), p+1, Number(AsList(G), x -> Order(x) = p), Length(Np),
     ForAll(Np, v -> IsZero(v[1]+v[4]) and IsZero(v[1]*v[4]-v[2]*v[3])), Size(UT) = p]);
od;
P("tech.count-two-ways.eg-sylow-count-in-gl2", "GL2(F2) iso S3", Iso(GL(2,2), S3));
# false-double-coset-size
h := (1,2); g := (1,3); Hs := [(), h];
P("tech.count-two-ways.false-double-coset-size", "HgK for H=K=<(12)>, g=(13), lesson products; |HgK|",
  [List([[g], [h, g], [g, h], [h, g, h]], LP), Size(Set(ListX(Hs, Hs, {a, b} -> LP([a, g, b]))))]);
P("tech.count-two-ways.false-double-coset-size", "g K g^-1 (lesson) for K=<(12)>, g=(13)", h^g);
bad := 0;
for n in [1..12] do for G in AllSmallGroups(n) do if IsAbelian(G) then
  for Hh in List(ConjugacyClassesSubgroups(G), Representative) do for Kk in List(ConjugacyClassesSubgroups(G), Representative) do
    for x in AsList(G) do
      if Size(Set(ListX(AsList(Hh), AsList(Kk), {a, b} -> a*x*b))) * Size(Intersection(Hh, Kk)) <> Size(Hh)*Size(Kk) then bad := bad+1; fi;
    od; od; od; fi; od; od;
P("tech.count-two-ways.false-double-coset-size", "abelian groups of order <=12: failures of the formula", bad);
D6 := Dn(6);
P("tech.count-two-ways.false-sylows-share-no-elements", "D6: n_2; elts of order 2 in each Sylow 2; total elts of order 2",
  [NrSyl(D6, 2), List(ConjugacyClassSubgroups(D6, SylowSubgroup(D6, 2)), Q -> Number(Q, x -> Order(x) = 2)), Number(D6, x -> Order(x) = 2)]);
wit := [];
for n in [1..12] do for G in AllSmallGroups(n) do for p in PrimeDivisors(n) do
  Q := SylowSubgroup(G, p);
  if Number(G, x -> Order(x) = p) <> NrSyl(G, p) * Number(Q, x -> Order(x) = p) then Add(wit, [IdGroup(G), p]); fi;
od; od; od;
P("tech.count-two-ways.false-sylows-share-no-elements", "groups of order <=12 where the claim fails [IdGroup, p]", wit);
P("tech.count-two-ways.false-average-over-classes", "S3 on {1,2,3}: fix of class reps; avg over reps; true avg; nr orbits",
  [List(ConjugacyClasses(S3), c -> 3 - NrMovedPoints(Representative(c))), Sum(ConjugacyClasses(S3), c -> 3 - NrMovedPoints(Representative(c)))/3,
   Sum(AsList(S3), x -> 3 - NrMovedPoints(x))/6, Length(Orbits(S3, [1..3]))]);
# near: tetrahedron rotations = A4 acting on faces 1..4
A4 := AlternatingGroup(4);
cols := Tuples([0,1], 4);
P("count-two-ways near averaging", "tetrahedron 2-colourings: fixed by (id, 3-cycle, double transp); nr orbits",
  [List([(), (1,2,3), (1,2)(3,4)], g -> Number(cols, c -> Permuted(c, g) = c)), Length(Orbits(A4, cols, Permuted)), Number(A4, x -> Order(x) = 3), Number(A4, x -> Order(x) = 2)]);
E8 := ElementaryAbelianGroup(8); nzE := Filtered(AsList(E8), x -> not IsOne(x));
S := Filtered(Cartesian(nzE, nzE), x -> x[1] <> x[2]);
# GL2(F2) acting on (u,v): generated by (u,v)->(v,u) and (u,v)->(u,uv)
sw := PermList(List(S, x -> Position(S, [x[2], x[1]])));
tr := PermList(List(S, x -> Position(S, [x[1], x[1]*x[2]])));
A := Group(sw, tr);
P("count-two-ways near averaging", "|S|; |action group|; free; nr orbits; each orbit = pairs generating one subgroup",
  [Length(S), Size(A), ForAll(A, a -> IsOne(a) or NrMovedPoints(a) = Length(S)), Length(Orbits(A, [1..42])),
   ForAll(Orbits(A, [1..42]), o -> Length(Set(o, i -> Subgroup(E8, S[i]))) = 1 and Length(o) = 6)]);
P("count-two-ways near orbit-sizes", "21 on 11 points: 11 as sum of 1-free {3,7}; 8 on 5 points sum of {2,4,8}",
  [Filtered(Cartesian([0..3],[0..1]), x -> 3*x[1] + 7*x[2] = 11), Filtered(Cartesian([0..2],[0..1]), x -> 2*x[1]+4*x[2] = 5)]);
S5 := SymmetricGroup(5);
P("x.tech.count-two-ways.01", "nr of type 2^2 in S5", Number(S5, x -> CycleLengths(x, [1..5]) = [1,2,2] or SortedList(CycleLengths(x,[1..5])) = [1,2,2]));
Ex2 := function(H, K) local l; l := ListX(AsList(H), AsList(K), \*); return [Size(H)*Size(K), Size(Set(l)), Size(Intersection(H, K))]; end;
P("x.tech.count-two-ways.02", "[|H||K|, |HK|, |H meet K|] for (Stab5, <(12345)>), (A5,<(12)>), (A5,<(12)(34)>)",
  [Ex2(Stabilizer(S5, 5), Group((1,2,3,4,5))), Ex2(AlternatingGroup(5), Group((1,2))), Ex2(AlternatingGroup(5), Group((1,2)(3,4)))]);
bad := 0; for n in [2,4..64] do for G in AllSmallGroups(n) do if IsEvenInt(Number(G, x -> Order(x) = 2)) then bad := bad+1; fi; od; od;
P("x.tech.count-two-ways.03", "groups of even order <=64 with an even number of involutions", bad);
P("x.tech.count-two-ways.04", "|GL2(5)|; upper triangular invertible", [Size(GL(2,5)), Number(GL(2,5), m -> IsZero(m[2][1]))]);
S6 := SymmetricGroup(6); pi := (1,2,3)(4,5,6);
C := Centralizer(S6, pi);
P("x.tech.count-two-ways.05", "class size of (123)(456); |C|; C = <(123),(456),(14)(25)(36)>",
  [Size(ConjugacyClass(S6, pi)), Size(C), C = Group((1,2,3), (4,5,6), (1,4)(2,5)(3,6))]);
P("x.tech.count-two-ways.06", "groups of order 12: [IdGroup, n3, n2, #order 3]",
  List(AllSmallGroups(12), G -> [IdGroup(G), StructureDescription(G), NrSyl(G, 3), NrSyl(G, 2), Number(G, x -> Order(x) = 3)]));
bad := 0;
for G in [S4, Dn(6), QuaternionGroup(IsPermGroup, 8), AlternatingGroup(5), Dn(4), SymmetricGroup(5)] do
  for a in G do for b in G do
    if LP([a, b, a^-1]) = b^2 and LP([b, a, b^-1]) = a^2 and not (IsOne(a) and IsOne(b)) then bad := bad + 1; fi;
  od; od; od;
P("x.tech.count-two-ways.07", "S4,D6,Q8,A5,D4,S5: pairs with aba^-1=b^2, bab^-1=a^2 other than (e,e)", bad);
G21 := First(AllSmallGroups(21), G -> not IsAbelian(G));
P("x.tech.count-two-ways.08", "nonabelian 21: class sizes; nr classes; solutions of 3a+7b=20",
  [ClassSizes(G21), NrConjugacyClasses(G21), Filtered(Cartesian([0..7],[0..3]), x -> 3*x[1]+7*x[2] = 20)]);
aff := Group(PermList(List([0..6], x -> (2*x) mod 7 + 1)), PermList(List([0..6], x -> (x+1) mod 7 + 1)));
P("x.tech.count-two-ways.08", "maps x->ux+v of Z/7, u in {1,2,4}: order, IdGroup, nonabelian", [Size(aff), IdGroup(aff), IdGroup(G21), IsAbelian(aff)]);
K := Stabilizer(S4, 4);
P("x.tech.count-two-ways.09", "double cosets K\\S4/K: sizes", SortedList(List(DoubleCosets(S4, K, K), Size)));
bad := 0; for n in [2..8] do for i in [1..NrTransitiveGroups(n)] do
  if ForAll(TransitiveGroup(n, i), x -> NrMovedPoints(x) < n) then bad := bad + 1; fi; od; od;
P("x.tech.count-two-ways.10", "transitive groups of degree 2..8 with no derangement", bad);
D4 := Group((1,2,3,4), (1,3));  # corners 1..4; (1,3) is a reflection in the diagonal 2-4
sq := Tuples([0,1], 4);
P("x.tech.count-two-ways.11", "square corners: [elt, fixed colourings]; total; orbits",
  [List(AsList(D4), g -> [g, Number(sq, c -> Permuted(c, g) = c)]), Sum(AsList(D4), g -> Number(sq, c -> Permuted(c, g) = c)), Length(Orbits(D4, sq, Permuted))]);
P("x.tech.count-two-ways.13", "n=3..12: [n, commuting pairs in D_n, formula, nr classes, formula, proportion]",
  List([3..12], n -> [n, Sum(AsList(Dn(n)), x -> Size(Centralizer(Dn(n), x))),
    function() if IsOddInt(n) then return n*(n+3); else return n*(n+6); fi; end(),
    NrConjugacyClasses(Dn(n)), function() if IsOddInt(n) then return (n+3)/2; else return (n+6)/2; fi; end(),
    Sum(AsList(Dn(n)), x -> Size(Centralizer(Dn(n), x)))/(4*n^2)]));
P("x.tech.count-two-ways.13", "n<=60 with proportion >= 1/2", Filtered([3..60], n -> 2*NrConjugacyClasses(Dn(n))*2*n >= 4*n^2));
bad := 0; for n in [1..64] do for G in AllSmallGroups(n) do
  hyp := ForAll(DivisorsInt(n), d -> Number(G, x -> IsOne(x^d)) <= d);
  if hyp <> IsCyclic(G) then bad := bad + 1; fi; od; od;
P("x.tech.count-two-ways.14", "groups of order <=64 where (x^d=e has <=d solutions for all d|n) <> cyclic", bad);
P("x.tech.count-two-ways.15", "[p,n, #order p, #order p^(n-1), (p^n-1)/(p-1)]",
  List([[2,1],[3,1],[5,1],[2,2],[2,3],[2,4],[3,2],[3,3],[5,2]], x -> [x[1], x[2],
     Length(SubsOfOrder(ElementaryAbelianGroup(x[1]^x[2]), x[1])), Length(SubsOfOrder(ElementaryAbelianGroup(x[1]^x[2]), x[1]^(x[2]-1))), (x[1]^x[2]-1)/(x[1]-1)]));
TIME();

Print("\n##### define-on-generators-and-check-relations.md\n");
# explicit D_n: r = (1..n), s = i -> -i  (points 0..n-1 as 1..n)
Rn := n -> PermList(List([0..n-1], i -> (i+1) mod n + 1));
Sn_ := n -> PermList(List([0..n-1], i -> (-i) mod n + 1));
IsHomByImgs := function(G, H, gens, imgs) return GroupHomomorphismByImages(G, H, gens, imgs) <> fail; end;
r6 := Rn(6); s6 := Sn_(6); D6e := Group(r6, s6);
rho := (1,2,3); sig := (1,2);
phi := GroupHomomorphismByImages(D6e, S3, [r6, s6], [rho, sig]);
P("define-on-generators problem 1", "lesson sigma*rho; relator values rho^6, sigma^2, sigma rho sigma rho; hom exists; onto; kernel = {e,r^3}",
  [LP([sig, rho]), rho^6, sig^2, LP([sig, rho, sig, rho]), phi <> fail, Image(phi) = S3, Set(Kernel(phi)) = Set([(), r6^3])]);
P("define-on-generators problem 2", "2^3 mod 7; 3^3 mod 7", [2^3 mod 7, 3^3 mod 7]);
# Z/7 x| C3 with (x,h)(y,k) = (x + 2^h y, h+k)
sdp := function(a, b) return [(a[1] + 2^a[2]*b[1]) mod 7, (a[2]+b[2]) mod 3]; end;
P("define-on-generators problem 2", "(0,b)(1,e); (1,e)(0,b)", [sdp([0,1],[1,0]), sdp([1,0],[0,1])]);
Q8hits := function(G) return ForAny(G, a -> Order(a) = 4 and ForAny(G, b -> not b in Group(a) and b^2 = a^2 and b*a*b^-1 = a^-1)); end;
P("define-on-generators problem 3", "groups of order 8 containing such a, b", List(Filtered(AllSmallGroups(8), Q8hits), StructureDescription));
P("tech.define-on-generators-and-check-relations.eg-homs-out-of-a-cyclic-group", "#h in S4 with h^4=e; #homs C4->S4; #h in S3, h^4=e; h^6=e; #homs C2xC2->S3",
  [Number(S4, h -> IsOne(h^4)), Length(AllHomomorphisms(CyclicGroup(4), S4)), Number(S3, h -> IsOne(h^4)), Number(S3, h -> IsOne(h^6)),
   Length(AllHomomorphisms(ElementaryAbelianGroup(4), S3))]);
res := [];
for n in [3..12] do for m in [3..n] do
  f := GroupHomomorphismByImages(Group(Rn(n), Sn_(n)), Group(Rn(m), Sn_(m)), [Rn(n), Sn_(n)], [Rn(m), Sn_(m)]);
  ok := (f <> fail);
  if ok <> (n mod m = 0) then Add(res, [n, m, "exists?"]); fi;
  if ok and (Size(Kernel(f)) <> n/m or Kernel(f) <> Group(Rn(n)^m)) then Add(res, [n, m, "kernel"]); fi;
od; od;
P("tech.define-on-generators-and-check-relations.eg-dihedral-onto-a-smaller-dihedral", "3<=m<=n<=12: failures of (hom r->rho,s->sigma exists iff m|n, kernel <r^m> of order n/m)", res);
P("tech.define-on-generators-and-check-relations.eg-dihedral-onto-a-smaller-dihedral", "D6->D4: rho^6 = rho^2 <> e", [Rn(4)^6 = Rn(4)^2, IsOne(Rn(4)^2)]);
res := [];
for m in [2..30] do for n in [1..8] do for t in Filtered([1..m], t -> Gcd(t, m) = 1) do
  G := CyclicGroup(IsPermGroup, n); A := Group(PermList(List([0..m-1], x -> (t*x) mod m + 1)));
  mu := PermList(List([0..m-1], x -> (t*x) mod m + 1));
  if (IsHomByImgs(G, SymmetricGroup(m), GeneratorsOfGroup(G){[1..Minimum(1, Length(GeneratorsOfGroup(G)))]}, [mu]{[1..Minimum(1, Length(GeneratorsOfGroup(G)))]})
       or n = 1 and IsOne(mu)) <> (PowerMod(t, n, m) = 1) then Add(res, [m, n, t]); fi;
od; od; od;
P("tech.define-on-generators-and-check-relations.eg-the-action-behind-a-semidirect-product", "m<=30, n<=8: failures of (b->mu_t extends iff t^n=1 mod m)", res);
P("tech.define-on-generators-and-check-relations.eg-the-action-behind-a-semidirect-product", "2^3 mod 7, 2^4 mod 5, 3^3 mod 7; nonabelian groups of order 20 with Z5 normal and C4 acting by 2",
  [2^3 mod 7, 2^4 mod 5, 3^3 mod 7, IdGroup(Group(PermList(List([0..4], x -> (x+1) mod 5 + 1)), PermList(List([0..4], x -> (2*x) mod 5 + 1))))]);
Q8 := QuaternionGroup(IsPermGroup, 8);
o4 := Filtered(AsList(Q8), x -> Order(x) = 4);
P("tech.define-on-generators-and-check-relations.eg-automorphisms-of-q8", "|Aut(Q8)|; |Inn(Q8)|; #pairs (u,v) of order 4 with v<>u^{+-1}; #such pairs giving a hom (i,j)->(u,v)",
  [Size(AutomorphismGroup(Q8)), Size(InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(Q8))),
   Number(Cartesian(o4, o4), x -> x[2] <> x[1] and x[2] <> x[1]^-1),
   Number(Cartesian(o4, o4), x -> x[2] <> x[1] and x[2] <> x[1]^-1 and IsHomByImgs(Q8, Q8, [o4[1], First(o4, y -> y <> o4[1] and y <> o4[1]^-1)], x))]);
res := [];
for n in [1..10] do
  F := FreeGroup("r", "s"); Gp := F / [F.1^n, F.2^2, F.2*F.1*F.2*F.1];
  F2 := FreeGroup("u", "v"); Hp := F2 / [F2.1^2, F2.2^2, (F2.1*F2.2)^n];
  Add(res, [n, Size(Gp), Size(Hp), IsHomByImgs(Gp, Hp, GeneratorsOfGroup(Gp), [Hp.1*Hp.2, Hp.2]) and IsHomByImgs(Hp, Gp, GeneratorsOfGroup(Hp), [Gp.1*Gp.2, Gp.2])]);
od;
P("tech.define-on-generators-and-check-relations.eg-two-presentations-of-dn", "n=1..10: [n, |<r,s|r^n,s^2,srsr>|, |<u,v|u^2,v^2,(uv)^n>|, maps r->uv,s->v and u->rs,v->s are homs]", res);
res := [];
for n in [2..6] do
  F := FreeGroup(n-1); g := GeneratorsOfGroup(F);
  rels := Concatenation(List(g, x -> x^2), List([1..n-2], i -> (g[i]*g[i+1])^3),
           Concatenation(List([1..n-1], i -> List([i+2..n-1], j -> (g[i]*g[j])^2))));
  Gp := F / rels;
  Add(res, [n, Size(Gp), Factorial(n), ForAll(rels, w -> IsEvenInt(Length(w))),
     IsHomByImgs(Gp, SymmetricGroup(n), GeneratorsOfGroup(Gp), List([1..n-1], i -> (i, i+1)))]);
od;
P("tech.define-on-generators-and-check-relations.eg-sign-from-a-presentation", "n=2..6: [n, |Coxeter presentation|, n!, all relators of even length, s_i->(i,i+1) hom]", res);
a := (1,2); b := (1,2,3);
P("tech.define-on-generators-and-check-relations.false-some-relations-are-enough", "lesson ab in S3; order; #homs S3->C3; a->0,b->1 hom?",
  [LP([a, b]), Order(LP([a, b])), Length(AllHomomorphisms(S3, CyclicGroup(3))), IsHomByImgs(S3, Cy(3), [a, b], [(), (1,2,3)])]);
F := FreeGroup("a", "b"); Gab := F / [F.1^2, F.2^3];
P("tech.define-on-generators-and-check-relations.false-some-relations-are-enough", "<a,b|a^2,b^3> -> A4 by (12)(34),(123) is hom, onto; order of product of images; (12),(13) commute?",
  [IsHomByImgs(Gab, A4, GeneratorsOfGroup(Gab), [(1,2)(3,4), (1,2,3)]), Group((1,2)(3,4), (1,2,3)) = A4, Order((1,2)(3,4)*(1,2,3)), (1,2)*(1,3) = (1,3)*(1,2)]);
V4 := ElementaryAbelianGroup(IsPermGroup, 4); Vg := GeneratorsOfGroup(V4);
P("tech.define-on-generators-and-check-relations.false-relations-hold-so-the-map-is-injective", "V4 -> C2, a,b -> c: hom; kernel size",
  [IsHomByImgs(V4, Cy(2), Vg, [(1,2), (1,2)]), Size(Kernel(GroupHomomorphismByImages(V4, Cy(2), Vg, [(1,2), (1,2)])))]);
Q8i := o4[1]; Q8j := First(o4, y -> y <> Q8i and y <> Q8i^-1);
P("tech.define-on-generators-and-check-relations.false-relations-up-to-the-centre", "C2 -> C4, a -> g a hom?; i^2, j^2, (ij)^2 equal -1 (central, nontrivial); V4 -> Q8 by i,j hom?; #homs V4->Q8; their images in Z(Q8); Q8/Z iso V4",
  [IsHomByImgs(Cy(2), Cy(4), [(1,2)], [(1,2,3,4)]), [Q8i^2, Q8j^2, (Q8i*Q8j)^2] = List([1..3], x -> Q8i^2) and Q8i^2 in Centre(Q8) and not IsOne(Q8i^2),
   IsHomByImgs(V4, Q8, Vg, [Q8i, Q8j]), Length(AllHomomorphisms(V4, Q8)), ForAll(AllHomomorphisms(V4, Q8), f -> IsSubgroup(Centre(Q8), Image(f))),
   IdGroup(Q8/Centre(Q8)) = IdGroup(V4)]);
F := FreeGroup("a", "b");
P("define-on-generators near free basis", "a->(12), b->(123): from <a,b|a^2,b^3,(ab)^2> iso? ; from C2xC3 hom?",
  [function() local Fp; Fp := F/[F.1^2, F.2^3, (F.1*F.2)^2]; return IsBijective(GroupHomomorphismByImages(Fp, S3, GeneratorsOfGroup(Fp), [(1,2), (1,2,3)])); end(),
   function() local Fp; Fp := F/[F.1^2, F.2^3, Comm(F.1, F.2)]; return IsHomByImgs(Fp, S3, GeneratorsOfGroup(Fp), [(1,2), (1,2,3)]); end()]);
P("define-on-generators near pin-down", "#homs Q8 -> C4", Length(AllHomomorphisms(Q8, CyclicGroup(4))));
P("define-on-generators near semidirect", "every nontrivial subgroup of Q8 contains Z(Q8)",
  ForAll(AllSubgroups(Q8), U -> Size(U) = 1 or IsSubgroup(U, Centre(Q8))));
P("x.tech.define-on-generators-and-check-relations.01", "#homs D5 -> C2; D6 -> C2", [Length(AllHomomorphisms(Dn(5), Cy(2))), Length(AllHomomorphisms(Dn(6), Cy(2)))]);
P("x.tech.define-on-generators-and-check-relations.02", "n=2..7: <(12), (1..n)> = S_n", List([2..7], n -> Group((1,2), PermList(Concatenation([2..n],[1]))) = SymmetricGroup(n)));
P("x.tech.define-on-generators-and-check-relations.03", "t^4 mod 13 for t=1..6; t with t^4=1; nonabelian SDPs among them",
  [List([1..6], t -> t^4 mod 13), Filtered([1..12], t -> PowerMod(t, 4, 13) = 1),
   Number(Filtered([1..12], t -> PowerMod(t, 4, 13) = 1), t -> not IsAbelian(Group(PermList(List([0..12], x -> (x+1) mod 13 + 1)), PermList(List([0..12], x -> (t*x) mod 13 + 1)))))]);
P("x.tech.define-on-generators-and-check-relations.04", "#homs S4 -> C4; # onto; image sizes", [Length(AllHomomorphisms(S4, CyclicGroup(4))),
   Number(AllHomomorphisms(S4, CyclicGroup(4)), f -> Size(Image(f)) = 4), Set(AllHomomorphisms(S4, CyclicGroup(4)), f -> Size(Image(f)))]);
P("x.tech.define-on-generators-and-check-relations.05", "lesson ab for a=(12)(34), b=(123); (ab)^3; #homs A4 -> C2; <a,b|a^2,b^3,(ab)^3> order",
  [LP([(1,2)(3,4), (1,2,3)]), LP([(1,2)(3,4), (1,2,3)])^3, Length(AllHomomorphisms(A4, Cy(2))), Size(F/[F.1^2, F.2^3, (F.1*F.2)^3])]);
P("x.tech.define-on-generators-and-check-relations.07", "nonabelian groups of order 6 iso S3", List(Filtered(AllSmallGroups(6), G -> not IsAbelian(G)), G -> Iso(G, S3)));
P("x.tech.define-on-generators-and-check-relations.08", "|Aut(S3)|; |Z(S3)|; |C(123)|", [Size(AutomorphismGroup(S3)), Size(Centre(S3)), Size(Centralizer(S3, (1,2,3)))]);
one := One(GF(3)); Am := [[0,-1],[1,0]]*one; Bm := [[1,1],[1,-1]]*one;
P("x.tech.define-on-generators-and-check-relations.09", "det A, det B; A^2 = -I; B^2 = -I; BA; A^-1 B; BAB^-1 = A^-1; |<A,B>|; <A,B> iso Q8; |SL2(3)|",
  [DeterminantMat(Am), DeterminantMat(Bm), Am^2 = -Am^0, Bm^2 = -Am^0, Bm*Am, Am^-1*Bm, Bm*Am*Bm^-1 = Am^-1, Size(Group(Am, Bm)),
   Iso(Group(Am, Bm), Q8), Size(SL(2,3))]);
phi := GroupHomomorphismByImages(Q8, Q8, [Q8i, Q8j], [Q8j, Q8i*Q8j]);
P("x.tech.define-on-generators-and-check-relations.11", "a->b, b->ab: hom; bijective; order; a->b, b->b^-1 hom?",
  [phi <> fail, IsBijective(phi), Order(phi), IsHomByImgs(Q8, Q8, [Q8i, Q8j], [Q8j, Q8j^-1])]);
phi := GroupHomomorphismByImages(S4, S3, [(1,2), (2,3), (3,4)], [(1,2), (2,3), (1,2)]);
P("x.tech.define-on-generators-and-check-relations.12", "(a) lesson t1t2, t2t3; hom; onto; kernel. (b) #homs S5 onto S3; orders of normal subgroups of S5",
  [LP([(1,2), (2,3)]), LP([(2,3), (1,2)]), phi <> fail, Image(phi) = S3, Kernel(phi) = Group((1,2)(3,4), (1,3)(2,4)),
   Number(AllHomomorphisms(S5, S3), f -> Size(Image(f)) = 6), List(NormalSubgroups(S5), Size)]);
S7 := SymmetricGroup(7);
P("x.tech.define-on-generators-and-check-relations.13", "Q8 regular rep in S8 faithful; Sylow 2 of S7: order, contains a Q8?",
  [IsInjective(RegularActionHomomorphism(Q8)), Size(SylowSubgroup(S7, 2)), ForAny(AllSubgroups(SylowSubgroup(S7, 2)), U -> Size(U) = 8 and IdGroup(U) = [8,4])]);
bad := 0;
for n in [2..32] do for G in AllSmallGroups(n) do
  inv := Filtered(AsList(G), x -> Order(x) = 2);
  for s in inv do for t in inv do if s <> t then
    U := Subgroup(G, [s, t]); k := Order(s*t);
    if Size(U) <> 2*k or k < 2 or (k >= 3 and IdGroup(U) <> IdGroup(DihedralGroup(2*k))) or (k = 2 and IdGroup(U) <> [4,2]) then bad := bad + 1; fi;
  fi; od; od; od; od;
P("x.tech.define-on-generators-and-check-relations.14", "groups of order <=32, all pairs of distinct involutions s,t: failures of |<s,t>| = 2n, D_n / C2xC2", bad);
res := [];
for n in [3..8] do
  r := Rn(n); s := Sn_(n); G := Group(r, s);
  homs := Number(Cartesian([0..n-1], [0..n-1]), x -> IsHomByImgs(G, G, [r, s], [r^x[1], LP([r^x[2], s])]));
  auts := Number(Cartesian([0..n-1], [0..n-1]), x -> IsHomByImgs(G, G, [r, s], [r^x[1], LP([r^x[2], s])]) and Gcd(x[1], n) = 1 and
      Size(Group(r^x[1], LP([r^x[2], s]))) = 2*n);
  imgsz := Set(Cartesian([0..n-1], [0..n-1]), x -> [Gcd(x[1], n), Size(Group(r^x[1], LP([r^x[2], s])))]);
  Hol := Group(Concatenation([Rn(n)], List(Filtered([1..n], u -> Gcd(u, n) = 1), u -> PermList(List([0..n-1], x -> (u*x) mod n + 1)))));
  Add(res, [n, homs, auts, Size(AutomorphismGroup(G)), n*Phi(n), IdGroup(AutomorphismGroup(G)) = IdGroup(Hol), imgsz,
     Size(AutomorphismGroup(G)) > Size(InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(G))), Length(AllHomomorphisms(G, G))]);
od;
P("x.tech.define-on-generators-and-check-relations.15", "n=3..8: [n, #(i,j) extending, #automorphisms among them, |Aut D_n|, n phi(n), Aut iso Hol(C_n), set of [gcd(i,n), |image|], has outer auts, #End(D_n)]", res);
# composition rule f_{i,j} f_{k,l} = f_{ik, il+j}, lesson order (apply f_{k,l} first); check n=5,6
res := [];
for n in [5, 6] do
  r := Rn(n); s := Sn_(n); G := Group(r, s);
  f := function(i, j) return GroupHomomorphismByImages(G, G, [r, s], [r^i, LP([r^j, s])]); end;
  for i in [0..n-1] do for j in [0..n-1] do for k in [0..n-1] do for l in [0..n-1] do
    if CompositionMapping(f(i, j), f(k, l)) <> f((i*k) mod n, (i*l+j) mod n) then Add(res, [n, i, j, k, l]); fi;
  od; od; od; od;
  # inner: conj by r^k (lesson g x g^-1 = x^g for perms)
  for k in [0..n-1] do
    if ConjugatorIsomorphism(G, r^k) <> f(1, (2*k) mod n) then Add(res, ["conj r", n, k]); fi;
    if ConjugatorIsomorphism(G, LP([r^k, s])) <> f(n-1, (2*k) mod n) then Add(res, ["conj rs", n, k]); fi;
  od;
od;
P("x.tech.define-on-generators-and-check-relations.15", "n=5,6: failures of the composition rule and of conj(r^k)=f_{1,2k}, conj(r^k s)=f_{-1,2k}", res);
TIME();

Print("\n##### define-the-smallest-such-object.md\n");
LComm := function(a, b) return LP([a, b, a^-1, b^-1]); end;   # lesson [a,b] = a b a^-1 b^-1, permutations
# Problem 1: generated equivalence relation by union-find on 1..6
cls := List([1..6], i -> [i]);
for pr in [[1,2],[2,3],[4,5]] do
  c1 := First(cls, c -> pr[1] in c); c2 := First(cls, c -> pr[2] in c);
  if c1 <> c2 then cls := Concatenation(Filtered(cls, c -> c <> c1 and c <> c2), [Union(c1, c2)]); fi;
od;
P("define-the-smallest problem 1", "classes of the generated equivalence; number of equivalence relations on 6 points (Bell)", [Set(cls), Bell(6)]);
P("define-the-smallest problem 2", "lesson [(12),(13)]; normal N of S4 with S4/N abelian (orders); derived subgroup",
  [LComm((1,2), (1,3)), List(Filtered(NormalSubgroups(S4), N -> IsAbelian(S4/N)), Size), DerivedSubgroup(S4) = A4]);
VS4 := Group((1,2)(3,4), (1,3)(2,4));
Op := function(G, p) return Intersection(List(ConjugacyClassSubgroups(G, SylowSubgroup(G, p)), x -> x)); end;
P("define-the-smallest problem 3", "S4: n_2; intersection of Sylow 2s = V; n_3; O_3; O_2(S3) (PCore)",
  [NrSyl(S4, 2), Op(S4, 2) = VS4, NrSyl(S4, 3), Size(Op(S4, 3)), Size(PCore(S3, 2))]);
bad := 0;
for n in [2..60] do for G in AllSmallGroups(n) do for p in PrimeDivisors(n) do
  O := Op(G, p);
  if O <> PCore(G, p) then bad := bad + 1; fi;
  # largest normal p-subgroup by brute force over normal subgroups
  if not ForAll(Filtered(NormalSubgroups(G), N -> IsPGroup(N) and (Size(N) = 1 or PrimePGroup(N) = p)), N -> IsSubgroup(O, N)) then bad := bad + 1; fi;
od; od; od;
P("define-the-smallest problem 3", "groups of order 2..60: failures of (intersection of Sylow p = O_p, contains every normal p-subgroup)", bad);
P("tech.define-the-smallest-such-object.eg-generated-subgroup", "<(123),(12)(34)> = A4; A4 has subgroup of order 6",
  [Group((1,2,3), (1,2)(3,4)) = A4, ForAny(AllSubgroups(A4), U -> Size(U) = 6)]);
r4 := Rn(4); s4 := Sn_(4); D4e := Group(r4, s4); r5 := Rn(5); s5 := Sn_(5); D5e := Group(r5, s5);
P("tech.define-the-smallest-such-object.eg-normal-closure", "D4: lesson r s r^-1 = r^2 s; <s> normal?; normal closure of s = {e,s,r^2,r^2 s}; D5: conjugates of s; normal closure = D5",
  [s4^r4 = LP([r4^2, s4]), IsNormal(D4e, Group(s4)), Set(NormalClosure(D4e, Group(s4))) = Set([(), s4, r4^2, LP([r4^2, s4])]),
   Size(ConjugacyClass(D5e, s5)), NormalClosure(D5e, Group(s5)) = D5e]);
H := Group((1,2,3,4), (1,3));
P("tech.define-the-smallest-such-object.eg-core-two-ways", "S4: nr conjugates of D4; core = V; core of <(12)> in S3",
  [Size(ConjugacyClassSubgroups(S4, H)), Core(S4, H) = VS4, Size(Core(S3, Group((1,2))))]);
P("tech.define-the-smallest-such-object.eg-fitting-subgroup", "F(S4) = V; nilpotent normal subgroups of S4 (orders); |Z(A4)|, |Z(S4)|; F = O_2 O_3",
  [FittingSubgroup(S4) = VS4, List(Filtered(NormalSubgroups(S4), IsNilpotentGroup), Size), Size(Centre(A4)), Size(Centre(S4)),
   ClosureGroup(PCore(S4, 2), PCore(S4, 3)) = FittingSubgroup(S4)]);
P("tech.define-the-smallest-such-object.eg-joins-in-the-subgroup-lattice", "S3, H=<(12)>, K=<(13)>: |H u K|, |HK|, join",
  [Size(Union(AsList(Group((1,2))), AsList(Group((1,3))))), Size(Set(ListX(AsList(Group((1,2))), AsList(Group((1,3))), \*))), StructureDescription(Group((1,2), (1,3)))]);
P("tech.define-the-smallest-such-object.eg-largest-quotient-killing-a-set", "normal subgroups of S4 containing (12)(34) (orders); normal closure = V; S4/V order, abelian",
  [List(Filtered(NormalSubgroups(S4), N -> (1,2)(3,4) in N), Size), NormalClosure(S4, Group((1,2)(3,4))) = VS4, Size(S4/VS4), IsAbelian(S4/VS4)]);
wit := [];
for n in [2..12] do for G in AllSmallGroups(n) do
  NN := Filtered(NormalSubgroups(G), N -> Size(N) > 1);
  if not ForAny(NN, N -> ForAll(NN, M -> IsSubgroup(M, N))) then Add(wit, StructureDescription(G)); fi;
od; od;
P("tech.define-the-smallest-such-object.false-smallest-nontrivial-normal-subgroup", "groups of order 2..12 with no smallest nontrivial normal subgroup", wit);
P("tech.define-the-smallest-such-object.false-smallest-nontrivial-normal-subgroup", "V4: order-2 subgroups normal, pairwise intersections trivial",
  [List(Filtered(AllSubgroups(V4), U -> Size(U) = 2), U -> IsNormal(V4, U)), Set(Combinations(Filtered(AllSubgroups(V4), U -> Size(U) = 2), 2), x -> Size(Intersection(x[1], x[2])))]);
wit := [];
for n in [1..16] do for G in AllSmallGroups(n) do
  AN := Filtered(NormalSubgroups(G), IsAbelian);
  if not ForAny(AN, N -> ForAll(AN, M -> IsSubgroup(N, M))) then Add(wit, StructureDescription(G)); fi;
od; od;
P("tech.define-the-smallest-such-object.false-largest-abelian-normal-subgroup", "groups of order <=16 with no largest abelian normal subgroup", wit);
AbN := Filtered(NormalSubgroups(D4e), IsAbelian);
P("tech.define-the-smallest-such-object.false-largest-abelian-normal-subgroup", "D4: abelian normal subgroups (orders); join of <r> and {e,s,r^2,r^2 s}; S3 abelian normal subgroups (orders)",
  [List(AbN, Size), Size(ClosureGroup(Group(r4), Group(s4, r4^2))), List(Filtered(NormalSubgroups(S3), IsAbelian), Size)]);
c := (1,2,3,4); t := (1,3);
P("x.tech.define-the-smallest-such-object.01", "lesson tct = c^-1; <c,t> elements; normal closure; conjugates of (13) number",
  [LP([t, c, t]) = c^-1, LP([t, c, t]), Set(Group(c, t)) = Set([(), (1,2,3,4), (1,3)(2,4), (1,4,3,2), (1,3), (2,4), (1,2)(3,4), (1,4)(2,3)]),
   NormalClosure(S4, Group(c, t)) = S4, Size(ConjugacyClass(S4, (1,3)))]);
U := Union(List(ConjugacyClassSubgroups(S3, Group((1,2))), AsList));
P("x.tech.define-the-smallest-such-object.02", "S3: union of conjugates of <(12)>; size; generates; nonabelian groups of order <6",
  [U, Size(U), Group(U) = S3, Number(Concatenation(List([1..5], AllSmallGroups)), G -> not IsAbelian(G))]);
Opp := function(G, p) local NN; NN := Filtered(NormalSubgroups(G), N -> Size(N) mod p <> 0); return First(NN, N -> ForAll(NN, M -> IsSubgroup(N, M))); end;
r6 := Rn(6); s6 := Sn_(6); D6e := Group(r6, s6);
P("x.tech.define-the-smallest-such-object.04", "D6: O_2' = <r^2>, O_3' = <r^3>; A4: |O_2'|, O_3' = V; #elts of D6 of order prime to 3",
  [Opp(D6e, 2) = Group(r6^2), Opp(D6e, 3) = Group(r6^3), Size(Opp(A4, 2)), Opp(A4, 3) = Group((1,2)(3,4), (1,3)(2,4)), Number(D6e, x -> Order(x) mod 3 <> 0)]);
bad := 0; for n in [2..60] do for G in AllSmallGroups(n) do for p in PrimeDivisors(n) do if Opp(G, p) = fail then bad := bad + 1; fi; od; od; od;
P("x.tech.define-the-smallest-such-object.04", "groups of order 2..60, p | n: no largest normal subgroup of order prime to p", bad);
P("x.tech.define-the-smallest-such-object.05", "#homs A4 -> C6; S4 -> C6", [Length(AllHomomorphisms(A4, CyclicGroup(6))), Length(AllHomomorphisms(S4, CyclicGroup(6)))]);
P("x.tech.define-the-smallest-such-object.06", "V4: union of two order-2 subgroups has 3 elements; A4, S4 commute elementwise?",
  [Size(Union(AsList(Group((1,2)(3,4))), AsList(Group((1,3)(2,4))))), ForAll(A4, x -> ForAll(S4, y -> x*y = y*x))]);
Pn := function(G, n) return Subgroup(G, List(AsList(G), g -> g^n)); end;
P("x.tech.define-the-smallest-such-object.08", "n=2: P(S3) = A3; P(S4) = A4; P(Q8) = Z(Q8); Q8/P: order, exponent; squares of 3-cycles, 4-cycles in S4",
  [Pn(S3, 2) = AlternatingGroup(3), Pn(S4, 2) = A4, Pn(Q8, 2) = Centre(Q8), Size(Q8/Pn(Q8, 2)), Exponent(Q8/Pn(Q8, 2)),
   Set(Filtered(AsList(S4), x -> Order(x) = 3), x -> CycleStructurePerm(x^2)), Set(Filtered(AsList(S4), x -> Order(x) = 4), x -> CycleStructurePerm(x^2))]);
bad := 0; for n in [1..32] do for G in AllSmallGroups(n) do for k in [2,3] do
  Pk := Pn(G, k);
  if not ForAll(NormalSubgroups(G), N -> (Exponent(G/N) mod k = 0 and k mod Exponent(G/N) = 0 or k mod Exponent(G/N) = 0) = IsSubgroup(N, Pk)) then bad := bad + 1; fi;
od; od; od;
P("x.tech.define-the-smallest-such-object.08", "groups of order <=32, n=2,3: failures of (G/N has exponent | n iff N contains <g^n>)", bad);
a := (1,2); d := (1,3);
P("x.tech.define-the-smallest-such-object.10", "S3: [a,e][e,d] vs [a,d] (lesson); set of commutators of S3 = A3?",
  [LP([LComm(a, ()), LComm((), d)]), LComm(a, d), Set(ListX(AsList(S3), AsList(S3), LComm)) = Set(AlternatingGroup(3))]);
CA := Centralizer(S4, (1,2));
P("x.tech.define-the-smallest-such-object.12", "C((12)) in S4; C(C((12))) = C((12))", [Set(CA), Centralizer(S4, CA) = CA]);
bad := 0;
for A in AllSubgroups(S4) do
  if Centralizer(S4, Centralizer(S4, Centralizer(S4, A))) <> Centralizer(S4, A) then bad := bad + 1; fi;
  if not IsSubgroup(Centralizer(S4, Centralizer(S4, A)), A) then bad := bad + 1; fi;
  # CC(A) is the smallest centraliser subgroup containing A
  if not ForAll(Filtered(Set(List(AllSubgroups(S4), X -> Centralizer(S4, X))), Y -> IsSubgroup(Y, A)), Y -> IsSubgroup(Y, Centralizer(S4, Centralizer(S4, A)))) then bad := bad + 1; fi;
od;
P("x.tech.define-the-smallest-such-object.12", "all subgroups A of S4: failures of (b), (c)", bad);
aV := (1,2)(3,4); bV := (1,3)(2,4);
P("x.tech.define-the-smallest-such-object.13", "V4: subgroups avoiding ab (orders)", List(Filtered(AllSubgroups(Group(aV, bV)), U -> not aV*bV in U), Size));
Kern := function(G, cl) return Filtered(NormalSubgroups(G), N -> cl(G/N)); end;
Smallest := function(L) local m; m := First(L, N -> ForAll(L, M -> IsSubgroup(M, N))); if m = fail then return fail; fi; return Size(m); end;
classes := [IsAbelian, IsSolvableGroup, IsNilpotentGroup, IsCyclic];
P("x.tech.define-the-smallest-such-object.14", "S4 quotients by normal subgroups (StructureDescription)", List(NormalSubgroups(S4), N -> [Size(N), StructureDescription(S4/N)]));
P("x.tech.define-the-smallest-such-object.14", "kernel orders and smallest kernel order for abelian, solvable, nilpotent, cyclic: S4; V4; D4; A5; D6 (nilpotent); A4 (nilpotent)",
  [List(classes, cl -> [List(Kern(S4, cl), Size), Smallest(Kern(S4, cl))]), List(classes, cl -> Smallest(Kern(V4, cl))), [List(Kern(D4e, IsCyclic), Size), Smallest(Kern(D4e, IsCyclic))],
   List(classes, cl -> Smallest(Kern(AlternatingGroup(5), cl))), Smallest(Kern(D6e, IsNilpotentGroup)) = 3 and First(Kern(D6e, IsNilpotentGroup), N -> Size(N) = 3) = Group(r6^2),
   First(Kern(A4, IsNilpotentGroup), N -> ForAll(Kern(A4, IsNilpotentGroup), M -> IsSubgroup(M, N))) = Group((1,2)(3,4), (1,3)(2,4))]);
P("x.tech.define-the-smallest-such-object.14", "S4: smallest normal subgroup with 2-group quotient; = <elements of order 3>",
  [Smallest(Kern(S4, Q -> Size(Q) = 1 or IsPGroup(Q) and PrimePGroup(Q) = 2)), Group(Filtered(AsList(S4), x -> Order(x) = 3)) = A4]);
bad := 0;
for n in [1..48] do for G in AllSmallGroups(n) do for cl in classes{[1..3]} do if Smallest(Kern(G, cl)) = fail then bad := bad + 1; fi; od; od; od;
P("x.tech.define-the-smallest-such-object.14", "groups of order <=48: abelian/solvable/nilpotent with no smallest kernel", bad);
auts := AsList(AutomorphismGroup(D4e));
P("x.tech.define-the-smallest-such-object.15", "D4: |Aut|; char. closure of s; normal closure order; normal closure characteristic?; a: r->r, s->rs (lesson rs) is aut; image of normal closure",
  [Length(auts), Subgroup(D4e, Set(auts, al -> Image(al, s4))) = D4e, Size(NormalClosure(D4e, Group(s4))), IsCharacteristicSubgroup(D4e, NormalClosure(D4e, Group(s4))),
   GroupHomomorphismByImages(D4e, D4e, [r4, s4], [r4, LP([r4, s4])]) <> fail,
   Set(Image(GroupHomomorphismByImages(D4e, D4e, [r4, s4], [r4, LP([r4, s4])]), NormalClosure(D4e, Group(s4)))) = Set([(), LP([r4, s4]), r4^2, LP([r4^3, s4])])]);
TIME();

Print("\n##### distinguish-by-an-invariant.md\n");
Z6Z10 := AbelianGroup([6, 10]);
P("distinguish problem 1", "Z6xZ10: max element order; exponent; Z60 has element of order 60", [Maximum(List(AsList(Z6Z10), Order)), Exponent(Z6Z10), Exponent(CyclicGroup(60))]);
z := E(6);
Mm := Group([[z, 0], [0, z^-1]], [[0, 1], [-1, 0]]);
Trot := A4;  # rotations of the tetrahedron act on 4 vertices as A4
P("distinguish problem 2", "|M|; a^3 = -I; order stats of T (A4), D6, M; IdGroup(M)",
  [Size(Mm), [[z,0],[0,z^-1]]^3 = -[[1,0],[0,1]], OrderStats(Trot), OrderStats(Dn(6)), OrderStats(Mm), IdGroup(Mm)]);
F2g := FreeGroup(2); F3g := FreeGroup(3);
P("distinguish problem 3", "#homs F2 -> C2, F3 -> C2 (epimorphisms by GQuotients, plus the trivial one)", [1 + Length(GQuotients(F2g, Cy(2))), 1 + Length(GQuotients(F3g, Cy(2)))]);
P("tech.distinguish-by-an-invariant.eg-unit-groups-of-order-8", "n=15,16,20,24,30: [n, solutions of x^2=1 among units, structure]",
  List([15,16,20,24,30], n -> [n, Filtered([1..n-1], x -> Gcd(x, n) = 1 and x^2 mod n = 1), StructureDescription(Units(ZmodnZ(n)))]));
P("tech.distinguish-by-an-invariant.eg-unit-groups-of-order-8", "number of solutions of x^2=e in C8, C4xC2, C2^3",
  List([[8],[4,2],[2,2,2]], l -> Number(AbelianGroup(l), x -> IsOne(x^2))));
SL23 := SL(2,3); A4C2 := DirectProduct(A4, Cy(2));
P("tech.distinguish-by-an-invariant.eg-three-groups-of-order-24", "|Z| of S4, SL2(3), A4xC2; G/Z of last two iso A4; order stats; |G^ab|",
  [List([S4, SL23, A4C2], G -> Size(Centre(G))), IdGroup(SL23/Centre(SL23)) = IdGroup(A4), IdGroup(A4C2/Centre(A4C2)) = IdGroup(A4),
   List([S4, SL23, A4C2], OrderStats), List([S4, SL23, A4C2], G -> Size(G/DerivedSubgroup(G)))]);
F := FreeGroup("a", "b");
Gp := F / [F.1^2, F.2^3, (F.1*F.2)^2]; Hp := F / [F.1^2, F.2^3, (F.1*F.2)^3];
P("tech.distinguish-by-an-invariant.eg-two-presentations", "AbelianInvariants of G, H; IdGroup(G), IdGroup(H)",
  [AbelianInvariants(Gp), AbelianInvariants(Hp), IdGroup(Image(IsomorphismPermGroup(Gp))), IdGroup(Image(IsomorphismPermGroup(Hp)))]);
W := Group((1,2), (3,4)); VS4 := Group((1,2)(3,4), (1,3)(2,4));
P("tech.distinguish-by-an-invariant.false-a-property-of-the-description", "V, W iso V4; orbit of 1 under V, W; V, W normal in S4",
  [IdGroup(VS4) = IdGroup(W), Orbit(VS4, 1), Orbit(W, 1), IsNormal(S4, VS4), IsNormal(S4, W)]);
P("tech.distinguish-by-an-invariant.false-a-property-of-the-description", "S3: subgroups of the same order conjugate",
  ForAll(AllSubgroups(S3), U -> ForAll(Filtered(AllSubgroups(S3), V -> Size(V) = Size(U)), V -> IsConjugate(S3, U, V))));
C4C2 := AbelianGroup(IsPermGroup, [4, 2]); g1 := GeneratorsOfGroup(C4C2);
P("tech.distinguish-by-an-invariant.false-a-property-of-the-description", "C4xC2 / <(2,0)>, / <(0,1)> (generators orders)",
  [List(g1, Order), StructureDescription(C4C2/Group(g1[1]^2)), StructureDescription(C4C2/Group(g1[2]))]);
wit := [];
for n in [1..7] do for G in AllSmallGroups(n) do
  NN := NormalSubgroups(G);
  for N in NN do for M in NN do if Size(N) = Size(M) and IdGroup(G/N) <> IdGroup(G/M) then AddSet(wit, IdGroup(G)); fi; od; od;
od; od;
P("tech.distinguish-by-an-invariant.false-a-property-of-the-description", "groups of order <8 with two normal subgroups of the same order and non-iso quotients", wit);
Inv := function(G) return [Size(G), IdGroup(Centre(G)), IdGroup(G/Centre(G)), IdGroup(G/DerivedSubgroup(G)), ClassSizes(G),
   Collected(List(NormalSubgroups(G), Size))]; end;
D4 := Dn(4);
P("tech.distinguish-by-an-invariant.false-many-agreeing-invariants", "invariants of D4 = invariants of Q8; D4: invariants; #subgroups of order 4 and normal; #involutions D4, Q8; Z = G'",
  [Inv(D4) = Inv(Q8), Inv(D4), List([D4, Q8], G -> [Number(AllSubgroups(G), U -> Size(U) = 4), Number(NormalSubgroups(G), U -> Size(U) = 4)]),
   [Number(D4, x -> Order(x) = 2), Number(Q8, x -> Order(x) = 2)], [Centre(D4) = DerivedSubgroup(D4), Centre(Q8) = DerivedSubgroup(Q8)]]);
wit := [];
for n in [1..16] do L := AllSmallGroups(n); for i in [1..Length(L)] do for j in [i+1..Length(L)] do
  if Inv(L[i]) = Inv(L[j]) then Add(wit, [IdGroup(L[i]), IdGroup(L[j])]); fi; od; od; od;
P("tech.distinguish-by-an-invariant.false-many-agreeing-invariants", "pairs of non-iso groups of order <=16 agreeing on the whole list", wit);
first := fail;
for n in [1..32] do L := AllSmallGroups(n); for i in [1..Length(L)] do for j in [i+1..Length(L)] do
  if first = fail and OrderStats(L[i]) = OrderStats(L[j]) then first := [IdGroup(L[i]), IdGroup(L[j])]; fi; od; od; od;
P("tech.distinguish-by-an-invariant.false-many-agreeing-invariants", "first pair of non-iso groups with equal order statistics", first);
C6C6 := DirectProduct(Cy(6), Cy(6));
UT3 := Group(List([[1,2],[2,3]], ij -> IdentityMat(3, GF(2)) + List([1..3], i -> List([1..3], j -> function() if [i,j] = ij then return One(GF(2)); else return Zero(GF(2)); fi; end()))));
P("distinguish near techniques", "#order 6 in C6xC6; unitriangular 3x3 over F2: order, abelian, #involutions, iso D4; C4 x| C2 groups and involutions",
  [Number(C6C6, x -> Order(x) = 6), Size(UT3), IsAbelian(UT3), Number(UT3, x -> Order(x) = 2), IdGroup(UT3) = IdGroup(D4),
   List(Filtered(AllSmallGroups(8), G -> ForAny(NormalSubgroups(G), N -> IsCyclic(N) and Size(N) = 4 and ForAny(G, x -> Order(x) = 2 and not x in N))), G -> [StructureDescription(G), Number(G, x -> Order(x) = 2)])]);
P("x.tech.distinguish-by-an-invariant.01", "involutions in Z2xZ12, Z4xZ6, Z24, Z2xZ2xZ6; Z2xZ12 iso Z4xZ6",
  [List([[2,12],[4,6],[24],[2,2,6]], l -> Number(AbelianGroup(l), x -> Order(x) = 2)), AbelianInvariants(AbelianGroup([2,12])) = AbelianInvariants(AbelianGroup([4,6]))]);
P("x.tech.distinguish-by-an-invariant.03", "|Z(S_n)| for n=3..6", List([3..6], n -> Size(Centre(SymmetricGroup(n)))));
P("x.tech.distinguish-by-an-invariant.04", "groups of order 12: [name, #involutions]", List(AllSmallGroups(12), G -> [StructureDescription(G), Number(G, x -> Order(x) = 2)]));
Gp := F / [F.1^6, F.2^2, F.2*F.1*F.2^-1*F.1]; Hp := F / [F.1^6, F.2^2*F.1^-3, F.2*F.1*F.2^-1*F.1];
P("x.tech.distinguish-by-an-invariant.05", "|G|, |H|; abelian invariants; names", [Size(Gp), Size(Hp), AbelianInvariants(Gp), AbelianInvariants(Hp), StructureDescription(Gp), StructureDescription(Hp)]);
bad := 0; for n in [1..100] do for G in AllSmallGroups(n) do if Number(G, x -> Order(x) = 2) = 2 then bad := bad + 1; fi; od; od;
P("x.tech.distinguish-by-an-invariant.06", "groups of order <=100 with exactly 2 involutions", bad);
lower := [[1,0],[1,1]]*One(GF(3));
P("x.tech.distinguish-by-an-invariant.07", "#order 3 in S4, SL2(3); lower unitriangular in SL2(3) of order 3; order-3 elements = trace 2, det 1, <> I",
  [Number(S4, x -> Order(x) = 3), Number(SL23, x -> Order(x) = 3), lower in SL23 and Order(lower) = 3,
   Set(Filtered(AsList(SL23), x -> Order(x) = 3)) = Set(Filtered(AsList(SL23), x -> TraceMat(x) = 2*One(GF(3)) and x <> x^0))]);
al := (1,2)(3,4); be := (1,3,5);
Gp := F / [F.1^2, F.2^3, (F.1*F.2)^5];
P("x.tech.distinguish-by-an-invariant.08", "abelian invariants; lesson alpha beta; order; <alpha,beta> = A5; |G|",
  [AbelianInvariants(Gp), LP([al, be]), Order(LP([al, be])), Group(al, be) = AlternatingGroup(5), Size(Gp)]);
# cube rotations: signed permutation matrices of determinant 1
CubeR := Group([[0,-1,0],[1,0,0],[0,0,1]], [[1,0,0],[0,0,-1],[0,1,0]]);
diag := [[1,1,1],[1,1,-1],[1,-1,1],[1,-1,-1]];
actD := function(v, g) local w; w := v*g; if w[1] < 0 or (w[1] = 0 and (w[2] < 0 or (w[2] = 0 and w[3] < 0))) then w := -w; fi; return w; end;
P("x.tech.distinguish-by-an-invariant.10", "|R|; order stats; action on 4 diagonals faithful, image = S4",
  [Size(CubeR), OrderStats(CubeR), Size(Image(ActionHomomorphism(CubeR, diag, actD))), Size(Kernel(ActionHomomorphism(CubeR, diag, actD)))]);
P("x.tech.distinguish-by-an-invariant.11", "(12), (12)(34)(56) conjugate in S6?; an automorphism of S6 sends (12) to a 2^3 element",
  [IsConjugate(SymmetricGroup(6), (1,2), (1,2)(3,4)(5,6)), ForAny(GeneratorsOfGroup(AutomorphismGroup(SymmetricGroup(6))), al -> CycleStructurePerm(Image(al, (1,2))) = [3])]);
P("x.tech.distinguish-by-an-invariant.12", "involutions in C4xC2, D4, Q8; -1 in every subgroup of order 4 of Q8",
  [List([AbelianGroup([4,2]), D4, Q8], G -> Number(G, x -> Order(x) = 2)), ForAll(Filtered(AllSubgroups(Q8), U -> Size(U) = 4), U -> IsSubgroup(U, Centre(Q8)))]);
GL23 := GL(2,3); S4C2 := DirectProduct(S4, Cy(2));
d0 := [[1,0],[0,-1]]*One(GF(3));
P("x.tech.distinguish-by-an-invariant.13", "#involutions GL2(3), S4xC2; |C(d)|; class size; |Z|; G/Z iso S4; |G^ab|",
  [Number(GL23, x -> Order(x) = 2), Number(S4C2, x -> Order(x) = 2), Size(Centralizer(GL23, d0)), Size(ConjugacyClass(GL23, d0)),
   [Size(Centre(GL23)), Size(Centre(S4C2))], [IdGroup(GL23/Centre(GL23)), IdGroup(S4C2/Centre(S4C2))], [Size(GL23/DerivedSubgroup(GL23)), Size(S4C2/DerivedSubgroup(S4C2))]]);
# Ex14: index-2 subgroups of F2 have rank 3; <a^2,b> has infinite index
F2 := FreeGroup("a", "b");
P("x.tech.distinguish-by-an-invariant.14", "index-2 subgroups of F2: ranks (AbelianInvariants of the subgroup); <a^2,b>: index",
  [List(LowIndexSubgroupsFpGroup(F2, 2){[2..4]}, U -> Length(AbelianInvariants(U))), Index(F2, Subgroup(F2, [F2.1^2, F2.2]))]);
P("x.tech.distinguish-by-an-invariant.15", "c(G) = |G| k(G) for groups of order 8 and 12; class sizes of D4, Q8, A4, D6, Dic3",
  [List(Concatenation(AllSmallGroups(8), AllSmallGroups(12)), G -> [StructureDescription(G), Sum(AsList(G), x -> Size(Centralizer(G, x))), Size(G)*NrConjugacyClasses(G)]),
   List([D4, Q8, A4, Dn(6), SmallGroup(12,1)], ClassSizes)]);
bad := 0;
for n in [1..64] do for G in AllSmallGroups(n) do if not IsAbelian(G) then
  if (8*Size(G)*NrConjugacyClasses(G) = 5*n^2) <> (Index(G, Centre(G)) = 4) then bad := bad + 1; fi; fi; od; od;
P("x.tech.distinguish-by-an-invariant.15", "nonabelian groups of order <=64: failures of (c(G)=5/8|G|^2 iff [G:Z]=4)", bad);
TIME();

Print("\n##### do-linear-algebra-over-fp.md\n");
NrSubOrd := function(G, n) return Number(AllSubgroups(G), U -> Size(U) = n); end;
Dfrat := function(G) return Length(Factors(Index(G, FrattiniSubgroup(G)))); end;   # for p-groups: dim of G/Phi
MaxCount := G -> Length(MaximalSubgroups(G));
P("do-linear-algebra problem 1", "subgroups of order 4 in C2^4", NrSubOrd(ElementaryAbelianGroup(16), 4));
D4C2 := DirectProduct(Dn(4), Cy(2));
P("do-linear-algebra problem 2", "D4xC2: #subgroups of index 2; d(G) (RankPGroup); dim G/Phi", [Number(AllSubgroups(D4C2), U -> Index(D4C2, U) = 2), RankPGroup(D4C2), Dfrat(D4C2)]);
bad := 0;
for n in [2,4,8,16,32,64] do for G in AllSmallGroups(n) do
  if Number(MaximalSubgroups(G), U -> Index(G, U) = 2) <> 2^RankPGroup(G) - 1 then bad := bad + 1; fi; od; od;
P("do-linear-algebra problem 2", "2-groups of order <=64: failures of (#index-2 subgroups = 2^d - 1)", bad);
GaussB := function(n, k, p) return Product([0..k-1], i -> p^n - p^i) / Product([0..k-1], i -> p^k - p^i); end;
res := [];
for pnk in [[2,2,1],[2,3,1],[2,3,2],[2,4,2],[3,2,1],[3,3,1],[3,3,2],[5,2,1],[2,4,1],[2,4,3]] do
  Add(res, [pnk, NrSubOrd(ElementaryAbelianGroup(pnk[1]^pnk[2]), pnk[1]^pnk[3]), GaussB(pnk[2], pnk[3], pnk[1])]);
od;
P("tech.do-linear-algebra-over-fp.eg-subgroups-of-elementary-abelian", "[[p,n,k], #subgroups of order p^k in C_p^n, formula]", res);
P("tech.do-linear-algebra-over-fp.eg-automorphisms-are-matrices", "|Aut| of V4, C2^3, C3^2, C4xC2, C8; Aut(V4) iso S3",
  [List([ElementaryAbelianGroup(4), ElementaryAbelianGroup(8), ElementaryAbelianGroup(9), AbelianGroup([4,2]), CyclicGroup(8)], G -> Size(AutomorphismGroup(G))),
   IdGroup(AutomorphismGroup(ElementaryAbelianGroup(4))) = IdGroup(S3)]);
P("tech.do-linear-algebra-over-fp.eg-rank-of-a-free-group", "F_n, p: #normal subgroups with quotient C_p = (p^n-1)/(p-1), for (n,p)=(2,2),(3,2),(2,3),(3,3)",
  List([[2,2],[3,2],[2,3],[3,3]], x -> [x, Length(GQuotients(FreeGroup(x[1]), CyclicGroup(x[2]))), (x[2]^x[1]-1)/(x[2]-1)]));
Hei := Group([[1,1,0],[0,1,0],[0,0,1]]*One(GF(3)), [[1,0,0],[0,1,1],[0,0,1]]*One(GF(3)));
r4 := Rn(4); s4 := Sn_(4); D4e := Group(r4, s4);
P("tech.do-linear-algebra-over-fp.eg-burnside-basis", "D4: Phi = <r^2>; max subgroups = <r>, <r^2,s>, <r^2,rs>; Q8: Phi = Z, #max; Heis27: exponent, Phi = Z, d, #max; D4xC2: d, #max",
  [FrattiniSubgroup(D4e) = Group(r4^2), Set(MaximalSubgroups(D4e)) = Set([Group(r4), Group(r4^2, s4), Group(r4^2, LP([r4, s4]))]),
   FrattiniSubgroup(Q8) = Centre(Q8), MaxCount(Q8), [Size(Hei), Exponent(Hei), FrattiniSubgroup(Hei) = Centre(Hei), DerivedSubgroup(Hei) = Centre(Hei), Dfrat(Hei), MaxCount(Hei)],
   [Dfrat(D4C2), MaxCount(D4C2)]]);
bad := 0; cnt := 0;
for n in [2,3,4,5,7,8,9,16,25,27,32,49,64,81] do for G in AllSmallGroups(n) do
  p := SmallestRootInt(n); p := PrimePGroup(G); d := Dfrat(G);
  if FrattiniSubgroup(G) <> ClosureGroup(DerivedSubgroup(G), Subgroup(G, List(AsList(G), x -> x^p))) then bad := bad + 1; fi;
  if MaxCount(G) <> (p^d - 1)/(p - 1) or RankPGroup(G) <> d then bad := bad + 1; fi;
  cnt := cnt + 1;
od; od;
P("tech.do-linear-algebra-over-fp.eg-burnside-basis", "p-groups of order 2..81 (excluding none): count; failures of (Phi = G'G^p, #max = (p^d-1)/(p-1), d(G) = d)", [cnt, bad]);
t := (1,2,3);
P("tech.do-linear-algebra-over-fp.eg-minimal-normal-irreducible", "A4: t (12)(34) t^-1 (lesson); V4 minimal normal in A4; lines fixed by t",
  [((1,2)(3,4))^t, ForAll(NormalSubgroups(A4), N -> Size(N) in [1, 4, 12]), Number([(1,2)(3,4), (1,3)(2,4), (1,4)(2,3)], v -> v^t = v)]);
o2 := One(GF(2));
Amat := TransposedMat([[0,1,0],[0,0,1],[1,1,0]]*o2);   # columns: A e1 = e2, A e2 = e3, A e3 = e1+e2
x_ := Indeterminate(GF(2), "x");
G56 := Group(List(Concatenation([Amat], List(IdentityMat(3, GF(2)), v -> IdentityMat(3, GF(2)))), M -> M));
# affine group as 4x4 matrices [[A, v],[0,1]] acting on columns
Aff := function(M, v) local R; R := IdentityMat(4, GF(2)); R{[1..3]}{[1..3]} := M; R{[1..3]}[4] := v; return R; end;
G56 := Group(Concatenation([Aff(Amat, [0,0,0]*o2)], List(IdentityMat(3, GF(2)), v -> Aff(IdentityMat(3, GF(2)), v))));
N56 := Group(List(IdentityMat(3, GF(2)), v -> Aff(IdentityMat(3, GF(2)), v)));
Pm := TransposedMat([[0,1,0],[0,0,1],[1,0,0]]*o2);
G24 := Group(Concatenation([Aff(Pm, [0,0,0]*o2)], List(IdentityMat(3, GF(2)), v -> Aff(IdentityMat(3, GF(2)), v))));
P("tech.do-linear-algebra-over-fp.eg-minimal-normal-irreducible", "A^3 = A + I; order A; (A+I)(A^2+A) = I; (x^7-1)/(x^3+x+1); |G|; N normal & minimal normal; #proper nontrivial subgroups of N; P case: |G|, N minimal?, line e1+e2+e3 and sum-zero plane invariant",
  [Amat^3 = Amat + Amat^0, Order(Amat), (Amat + Amat^0)*(Amat^2 + Amat) = Amat^0, (x_^7 - 1)/(x_^3 + x_ + 1), Size(G56), IsNormal(G56, N56),
   Filtered(NormalSubgroups(G56), U -> IsSubgroup(N56, U) and Size(U) > 1) = [N56], Number(AllSubgroups(N56), U -> Size(U) in [2, 4]),
   Size(G24), Number(NormalSubgroups(G24), U -> IsSubgroup(N56, U) and Size(U) > 1), Pm*[1,1,1]*o2 = [1,1,1]*o2,
   ForAll([[1,1,0],[0,1,1]]*o2, v -> Sum(Pm*v) = 0*o2)]);
C4C2 := AbelianGroup(IsPermGroup, [4, 2]);
P("tech.do-linear-algebra-over-fp.false-abelian-p-group-is-a-vector-space", "#subgroups of order 2 in C4, C4xC2; C9: #order 3; Omega(C4xC2) order",
  [NrSubOrd(Cy(4), 2), NrSubOrd(C4C2, 2), NrSubOrd(Cy(9), 3), Number(C4C2, x -> IsOne(x^2))]);
IrrSet := function(G, S) return Group(S) = G and ForAll(S, s -> Size(G) = 1 or Subgroup(G, Difference(S, [s])) <> G); end;
IrrSizes := function(G, maxk) local L, k; L := AsList(G);
  return Set(Filtered([0..maxk], k -> ForAny(Combinations(L, k), S -> Group(Concatenation(S, [One(G)])) = G and ForAll(S, s -> Subgroup(G, Concatenation(Difference(S, [s]), [One(G)])) <> G)))); end;
C6 := Cy(6); c6 := (1,2,3,4,5,6);
P("tech.do-linear-algebra-over-fp.false-irredundant-sets-have-one-size", "C6: {1}, {2,3} irredundant; S4: {(1234),(12)} and {(12),(23),(34)} irredundant; sizes of irredundant sets for groups of order 1..6",
  [IrrSet(C6, [c6]), IrrSet(C6, [c6^2, c6^3]), IrrSet(S4, [(1,2,3,4), (1,2)]), IrrSet(S4, [(1,2), (2,3), (3,4)]),
   List(Concatenation(List([1..6], AllSmallGroups)), G -> [IdGroup(G), IrrSizes(G, 4)])]);
P("tech.do-linear-algebra-over-fp.false-irredundant-sets-have-one-size", "Phi(C6), Phi(S4) sizes; |S4 / S4'S4^2|",
  [Size(FrattiniSubgroup(C6)), Size(FrattiniSubgroup(S4)), Index(S4, ClosureGroup(DerivedSubgroup(S4), Subgroup(S4, List(AsList(S4), x -> x^2))))]);
hmul := function(u, v) return [(u[1]+v[1]) mod 3, (u[2]+v[2]) mod 3, (u[3]+v[3]+u[1]*v[2]) mod 3]; end;
E27 := ElementaryAbelianGroup(27);
P("tech.do-linear-algebra-over-fp.false-exponent-p-is-enough", "(1,0,0)(0,1,0), (0,1,0)(1,0,0); Heis: #order 3, #subgroups order 3, 9; C3^3 same; |Aut(Heis)|; |GL3(3)|",
  [hmul([1,0,0],[0,1,0]), hmul([0,1,0],[1,0,0]), Number(Hei, x -> Order(x) = 3), NrSubOrd(Hei, 3), NrSubOrd(Hei, 9), NrSubOrd(E27, 3), NrSubOrd(E27, 9),
   Size(AutomorphismGroup(Hei)), Size(GL(3,3))]);
first := [];
for n in [2..200] do if IsPrimePowerInt(n) then for G in AllSmallGroups(n) do
  if not IsAbelian(G) and Exponent(G) = SmallestRootInt(n) then Add(first, IdGroup(G)); fi; od; fi; if first <> [] then break; fi; od;
P("tech.do-linear-algebra-over-fp.false-exponent-p-is-enough", "smallest nonabelian groups of prime exponent (prime-power order)", first);
P("tech.do-linear-algebra-over-fp.false-exponent-p-is-enough", "Heis/Phi iso C3^2; #maximal subgroups (= subgroups of order 9)", [IdGroup(Hei/FrattiniSubgroup(Hei)), MaxCount(Hei)]);
P("do-linear-algebra near work-in-quotient", "D4: subgroups of order 4 containing <r^2>; Heis: subgroups of order 9 containing Z; 3-cycles in A4",
  [Number(AllSubgroups(D4e), U -> Size(U) = 4 and r4^2 in U), Number(AllSubgroups(Hei), U -> Size(U) = 9 and IsSubgroup(U, Centre(Hei))), ForAll(Filtered(AsList(S4), x -> Order(x) = 3), x -> x in A4)]);
Q8C4 := DirectProduct(Q8, Cy(4));
P("do-linear-algebra near abelianise", "Q8xC4: #index 2 subgroups; abelian invariants; #homs to C4; #homs to C2",
  [Number(AllSubgroups(Q8C4), U -> Index(Q8C4, U) = 2), AbelianInvariants(Q8C4), Length(AllHomomorphisms(Q8C4, Cy(4))), Length(AllHomomorphisms(Q8C4, Cy(2)))]);
SL23 := SL(2,3);
P("do-linear-algebra near discard", "SL2(3): maximal subgroups (names); Phi = Z; SL2(3)/Z name",
  [List(MaximalSubgroups(SL23), StructureDescription), FrattiniSubgroup(SL23) = Centre(SL23), StructureDescription(SL23/Centre(SL23))]);
P("do-linear-algebra near successive", "#ordered pairs generating S3", Number(Cartesian(AsList(S3), AsList(S3)), x -> Group(x[1], x[2]) = S3));
C5C5 := ElementaryAbelianGroup(25);
P("x.tech.do-linear-algebra-over-fp.01", "C5xC5: #subgroups; #cyclic", [Length(AllSubgroups(C5C5)), Number(AllSubgroups(C5C5), IsCyclic)]);
P("x.tech.do-linear-algebra-over-fp.03", "#homs A4 -> C4; S4 -> C4; lesson (12)(13)(12)^-1(13)^-1; S4^2 (squares) = A4; |S4/S4'S4^2|; #homs S4 -> C2xC2; #homs C4 -> C4",
  [Length(AllHomomorphisms(A4, Cy(4))), Length(AllHomomorphisms(S4, Cy(4))), LComm((1,2), (1,3)), Subgroup(S4, List(AsList(S4), x -> x^2)) = A4,
   Index(S4, ClosureGroup(DerivedSubgroup(S4), Subgroup(S4, List(AsList(S4), x -> x^2)))), Length(AllHomomorphisms(S4, V4)), Length(AllHomomorphisms(Cy(4), Cy(4)))]);
bad := 0; for n in [2..200] do for G in AllSmallGroups(n) do if Exponent(G) = 3 and not IsPrimePowerInt(n) then bad := bad + 1; fi; od; od;
P("x.tech.do-linear-algebra-over-fp.04", "groups of order 2..200 of exponent 3 whose order is not a power of 3", bad);
G5 := AbelianGroup([2,6,10,15]);
P("x.tech.do-linear-algebra-over-fp.05", "abelian invariants; |G/2G|, |G/3G|, |G/5G|; iso C30xC30xC2",
  [AbelianInvariants(G5), List([2,3,5], p -> Index(G5, Subgroup(G5, List(AsList(G5), x -> x^p)))),
   AbelianInvariants(G5) = AbelianInvariants(AbelianGroup([30,30,2]))]);
P("x.tech.do-linear-algebra-over-fp.05", "least number of generators = max p-rank (dims of G/G^p for p=2,3,5); IndependentGenerators length", [Maximum(List([2,3,5], p -> Length(Factors(Index(G5, Subgroup(G5, List(GeneratorsOfGroup(G5), x -> x^p))))))), Length(IndependentGeneratorsOfAbelianGroup(G5))]);
P("x.tech.do-linear-algebra-over-fp.06", "#subgroups of S4 iso C2xC2", Number(AllSubgroups(S4), U -> Size(U) = 4 and not IsCyclic(U)));
F3 := FreeGroup("a", "b", "c"); fa := F3.1; fb := F3.2; fc := F3.3;
phi2 := GroupHomomorphismByImages(F3, ElementaryAbelianGroup(IsPermGroup, 8), [fa, fb, fc], GeneratorsOfGroup(ElementaryAbelianGroup(IsPermGroup, 8)));
P("x.tech.do-linear-algebra-over-fp.07", "image of <ab,bc,ca> in F/F'F^2 (size, of 8); det of exponent matrix; det mod 3",
  [Size(Image(phi2, Subgroup(F3, [fa*fb, fb*fc, fc*fa]))), DeterminantMat([[1,1,0],[0,1,1],[1,0,1]]), DeterminantMat([[1,1,0],[0,1,1],[1,0,1]]) mod 3]);
F2 := FreeGroup("a", "b");
K := Subgroup(F2, [F2.2, F2.1^2, F2.1*F2.2*F2.1^-1]);
P("x.tech.do-linear-algebra-over-fp.08", "<b, a^2, aba^-1>: index in F2; = kernel of a->1, b->0 ?; rank (abelian invariants of K)",
  [Index(F2, K), K = Kernel(GroupHomomorphismByImages(F2, Cy(2), [F2.1, F2.2], [(1,2), ()])), AbelianInvariants(K)]);
F4 := GF(4); w := Z(4);
P("x.tech.do-linear-algebra-over-fp.09", "|Aut(F4,+)|; Frobenius additive and moves omega; omega^2 = omega+1",
  [Size(AutomorphismGroup(ElementaryAbelianGroup(4))), ForAll(Cartesian(AsList(F4), AsList(F4)), x -> (x[1]+x[2])^2 = x[1]^2 + x[2]^2) and w^2 <> w, w^2 = w + One(F4)]);
P("x.tech.do-linear-algebra-over-fp.10", "nonabelian groups of order p^3, p=2,3,5: |Z|; exponent of C9 x| C3; Phi(D4) order",
  [List([8, 27, 125], n -> List(Filtered(AllSmallGroups(n), G -> not IsAbelian(G)), G -> Size(Centre(G)))), List(Filtered(AllSmallGroups(27), G -> not IsAbelian(G)), Exponent),
   Size(FrattiniSubgroup(D4e))]);
E27 := ElementaryAbelianGroup(27); E9 := ElementaryAbelianGroup(9);
epis := Filtered(AllHomomorphisms(E27, E9), f -> Size(Image(f)) = 9);
P("x.tech.do-linear-algebra-over-fp.11", "#surjections C3^3 -> C3^2; #kernels; |GL2(3)|; 26*24", [Length(epis), Length(Set(epis, Kernel)), Size(GL(2,3)), 26*24]);
bad := 0;
for n in [1..100] do for G in AllSmallGroups(n) do if IsCyclic(G/FrattiniSubgroup(G)) and not IsCyclic(G) then bad := bad + 1; fi; od; od;
P("x.tech.do-linear-algebra-over-fp.12", "groups of order <=100 with G/Phi(G) cyclic but G not cyclic; Phi(S3); |S3/S3'S3^2|, |S3/S3'S3^3|",
  [bad, Size(FrattiniSubgroup(S3)), Index(S3, ClosureGroup(DerivedSubgroup(S3), Subgroup(S3, List(AsList(S3), x -> x^2)))),
   Index(S3, ClosureGroup(DerivedSubgroup(S3), Subgroup(S3, List(AsList(S3), x -> x^3))))]);
res := List(AllSmallGroups(16), G -> [IdGroup(G)[2], RankPGroup(G), IrrSizes(G, 5)]);
P("x.tech.do-linear-algebra-over-fp.14", "groups of order 16: [id, d, sizes of irredundant generating sets up to 5]; all one size = d",
  [ForAll(res, x -> x[3] = [x[2]]), res]);
Xm := function(i, j) local M; M := IdentityMat(4, GF(2)); M[i][j] := o2; return M; end;
U4 := Group(Xm(1,2), Xm(2,3), Xm(3,4));
P("x.tech.do-linear-algebra-over-fp.15", "|<X12,X23,X34>|; = all unitriangular (64); d; #max; |Phi|; commutator identities; |GL4(2)|, its 2-part",
  [Size(U4), Size(U4) = 64, Dfrat(U4), MaxCount(U4), Size(FrattiniSubgroup(U4)),
   [Xm(1,2)*Xm(2,3)*Xm(1,2)*Xm(2,3) = Xm(1,3), Xm(2,3)*Xm(3,4)*Xm(2,3)*Xm(3,4) = Xm(2,4), Xm(1,2)*Xm(2,4)*Xm(1,2)*Xm(2,4) = Xm(1,4)],
   Size(GL(4,2)), Collected(Factors(Size(GL(4,2))))]);
AffP := function(M, p) local n, F, gens, R, v;
  n := Length(M); F := GF(p);
  R := function(A, v) local X; X := IdentityMat(n+1, F); X{[1..n]}{[1..n]} := A; X{[1..n]}[n+1] := v; return X; end;
  gens := Concatenation([R(M*One(F), Zero(F)*[1..n])], List(IdentityMat(n, F), v -> R(IdentityMat(n, F), v)));
  return [Group(gens), Group(List(IdentityMat(n, F), v -> R(IdentityMat(n, F), v)))]; end;
MinN := function(GN) return Filtered(NormalSubgroups(GN[1]), U -> IsSubgroup(GN[2], U) and Size(U) > 1) = [GN[2]]; end;
res := List([[[[0,1],[1,0]], 2], [[[0,1],[1,1]], 2], [[[0,-1],[1,0]], 3], [[[0,-1],[1,0]], 5]], x -> [x[2], Size(AffP(x[1], x[2])[1]), MinN(AffP(x[1], x[2]))]);
B := [[0,1],[1,1]];
Bl := [[0,1,0,0],[1,1,0,0],[0,0,0,1],[0,0,1,1]];
P("x.tech.do-linear-algebra-over-fp.16", "(a) [p, |G|, N minimal normal]; A(1,2) over F5; (c) block matrix: no eigenvector, N minimal?",
  [res, ([[0,-1],[1,0]]*[1,2]) mod 5, Number(Filtered(Tuples([0,1], 4), v -> v <> [0,0,0,0]), v -> (Bl*v) mod 2 = v), MinN(AffP(Bl, 2))]);
bad := 0;
for p in [2, 3] do for M in GL(3, p) do
  ev := ForAny(Filtered(Tuples(AsList(GF(p)), 3), v -> not IsZero(v)), v -> Rank([M*v, v]) <= 1);
  inv := ForAny(Filtered(Tuples(AsList(GF(p)), 3), v -> not IsZero(v)), v -> Rank([v, M*v, M*M*v]) < 3);   # some nonzero proper invariant subspace?
  # a proper invariant subspace exists iff char poly reducible; check equality with eigenvector existence
  if ev <> (not IsIrreducibleRingElement(CharacteristicPolynomial(M))) then bad := bad + 1; fi;
od; od;
P("x.tech.do-linear-algebra-over-fp.16", "GL3(2), GL3(3): failures of (eigenvector exists iff char poly reducible, i.e. iff proper invariant subspace)", bad);
bad := 0;
for n in [2,3,4,5,7,8,9,16,25,27,32,49,64,81] do for G in AllSmallGroups(n) do
  if (Number(MaximalSubgroups(G), U -> Index(G, U) = PrimePGroup(G)) = 1) <> IsCyclic(G) then bad := bad + 1; fi; od; od;
P("x.tech.do-linear-algebra-over-fp.17", "p-groups of order 2..81: failures of (exactly one subgroup of index p iff cyclic); S3: #index-2 subgroups",
  [bad, Number(AllSubgroups(S3), U -> Index(S3, U) = 2)]);
P("x.tech.do-linear-algebra-over-fp.18", "groups of order 8, 27, 125: [name, #subgroups of index p]",
  List([[8,2],[27,3],[125,5]], x -> List(AllSmallGroups(x[1]), G -> [StructureDescription(G), Number(MaximalSubgroups(G), U -> Index(G, U) = x[2])])));
A5 := AlternatingGroup(5); sg := (1,2,3,4,5); tg := (1,2,3);
A5A5 := DirectProduct(A5, A5); e1 := Embedding(A5A5, 1); e2 := Embedding(A5A5, 2);
xx := Image(e1, sg) * Image(e2, tg); yy := Image(e1, tg) * Image(e2, sg);
P("x.tech.do-linear-algebra-over-fp.19", "<sigma,tau> = A5; |<x,y>|; |<(s,s),(t,t)>|; abelianisation of A5xA5 trivial",
  [Group(sg, tg) = A5, Size(Group(xx, yy)), Size(Group(Image(e1, sg)*Image(e2, sg), Image(e1, tg)*Image(e2, tg))), Size(A5A5/DerivedSubgroup(A5A5))]);
TIME();

Print("\n##### fibres-are-cosets.md\n");
F5 := GF(5); F7 := GF(7);
P("fibres-are-cosets problem 1", "#2x2 matrices over F5 with det 3; |GL2(5)|", [Number(Tuples(AsList(F5), 4), v -> v[1]*v[4] - v[2]*v[3] = 3*One(F5)), Size(GL(2,5))]);
c7 := PermList(List([1..7], i -> i mod 7 + 1));   # point i stands for i-1: x -> x+1
sols := Filtered(SymmetricGroup(7), sg -> c7^sg = c7^2);   # lesson sigma c sigma^-1 = GAP c^sigma
aff := List([0..6], b -> PermList(List([0..6], x -> (2*x + b) mod 7 + 1)));
P("fibres-are-cosets problem 2", "#sigma with sigma c sigma^-1 = c^2; = {x -> 2x+b}; |C(c)|; #7-cycles in S7",
  [Length(sols), Set(sols) = Set(aff), Size(Centralizer(SymmetricGroup(7), c7)), Number(SymmetricGroup(7), g -> CycleLengths(g, [1..7]) = [7])]);
U35 := Filtered([0..34], x -> Gcd(x, 35) = 1);
P("fibres-are-cosets problem 3", "x in 0..34 with x^2 = 4 mod 35; K; |U|; #squares in U; 12^2 mod 35",
  [Filtered([0..34], x -> x^2 mod 35 = 4), Filtered(U35, x -> x^2 mod 35 = 1), Length(U35), Length(Set(U35, x -> x^2 mod 35)), 144 mod 35]);
P("tech.fibres-are-cosets.eg-sign-halves-the-symmetric-group", "(12)(123), (12)(132) lesson products; (12)A3 = odd perms of S3; |A_n| = n!/2, n=2..6",
  [LP([(1,2), (1,2,3)]), LP([(1,2), (1,3,2)]), Set(List(AsList(AlternatingGroup(3)), a -> LP([(1,2), a]))) = Set(Filtered(AsList(S3), g -> SignPerm(g) = -1)),
   List([2..6], n -> Size(AlternatingGroup(n)) = Factorial(n)/2)]);
GL27 := GL(2,7); SL27 := SL(2,7);
P("tech.fibres-are-cosets.eg-matrices-behind-a-projective-group", "|GL2(7)|, |Z(GL2(7))|, |PGL2(7)|, |SL2(7)|, |Z(SL2(7))|, |PSL2(7)|",
  [Size(GL27), Size(Centre(GL27)), Size(GL27)/Size(Centre(GL27)), Size(SL27), Size(Centre(SL27)), Size(SL27)/Size(Centre(SL27)), Size(PGL(2,7)), Size(PSL(2,7))]);
P1_ := Set([Set([1,2]), Set([3,4])]); P2_ := Set([Set([1,3]), Set([2,4])]); P3_ := Set([Set([1,4]), Set([2,3])]);
Dst := Stabilizer(S4, P1_, OnSetsSets);
Dlist := [(), (1,2), (3,4), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3), (1,3,2,4), (1,4,2,3)];
rho := ActionHomomorphism(S4, [P1_, P2_, P3_], OnSetsSets);
P("tech.fibres-are-cosets.eg-three-pairings", "stabiliser of P1 = lesson D; (23)P1 = P2, (24)P1 = P3; #perms P1->P2; = (23)D; kernel = V; |image|",
  [Set(Dst) = Set(Dlist), OnSetsSets(P1_, (2,3)) = P2_, OnSetsSets(P1_, (2,4)) = P3_, Number(S4, g -> OnSetsSets(P1_, g) = P2_),
   Set(Filtered(AsList(S4), g -> OnSetsSets(P1_, g) = P2_)) = Set(List(Dlist, d -> LP([(2,3), d]))), Kernel(rho) = VS4, Size(Image(rho))]);
HA := Group((1,2,3)); KA := Group((1,2,4));
P("tech.fibres-are-cosets.eg-a-product-set-in-a4", "|H cap K|; |HK|; <H,K> = A4", [Size(Intersection(HA, KA)), Length(Set(ListX(AsList(HA), AsList(KA), \*))), Group((1,2,3), (1,2,4)) = A4]);
bad := 0;
for G in AllSmallGroups(24) do for H in List(ConjugacyClassesSubgroups(G), Representative) do for K in [H, Group(Random(G))] do
  if Size(H)*Size(K) <> Length(Set(ListX(AsList(H), AsList(K), \*)))*Size(Intersection(H, K)) then bad := bad + 1; fi; od; od; od;
P("tech.fibres-are-cosets.eg-a-product-set-in-a4", "groups of order 24, class reps H, K in {H, random cyclic}: failures of |H||K| = |HK||H cap K|", bad);
g12 := (1,2);
kap := List(AsList(S4), x -> LP([x, g12, x^-1, g12^-1]));
P("tech.fibres-are-cosets.eg-commutators-with-a-fixed-element", "C((12)); lesson tau(12) products for (34),(13),(14),(23),(24); values of kappa with multiplicities",
  [Set(Centralizer(S4, g12)), List([(3,4), (1,3), (1,4), (2,3), (2,4)], t -> LP([t, g12])), Collected(kap)]);
bad := 0;
for n in [1..64] do for G in AllSmallGroups(n) do for gg in List(ConjugacyClasses(G), Representative) do
  if Set(List(Collected(List(AsList(G), x -> x*gg*x^-1*gg^-1)), y -> y[2])) <> [Size(Centralizer(G, gg))] then bad := bad + 1; fi; od; od; od;
P("tech.fibres-are-cosets.eg-commutators-with-a-fixed-element", "groups of order <=64, class reps g: failures of (each value of x g x^-1 g^-1 taken |C(g)| times)", bad);
P("tech.fibres-are-cosets.false-squaring-has-equal-fibres", "S3: multiplicities of x^2; lesson (12)(13); #x with x^2 = e; is that set a subgroup",
  [Collected(List(AsList(S3), x -> x^2)), LP([(1,2), (1,3)]), Number(S3, x -> IsOne(x^2)), false]);
first := fail;
for n in [1..12] do for G in AllSmallGroups(n) do if first = fail and Length(Set(List(Collected(List(AsList(G), x -> x^2)), y -> y[2]))) > 1 then first := IdGroup(G); fi; od; od;
P("tech.fibres-are-cosets.false-squaring-has-equal-fibres", "smallest group where squaring has unequal fibres", first);
P("tech.fibres-are-cosets.false-a-right-coset-of-the-stabiliser", "S3 on points: elements sending 1 to 2; G1; G1 h (lesson products); is the set a right coset of G1; G2 h",
  [Filtered(AsList(S3), g -> 1^g = 2), Set(Stabilizer(S3, 1)), List(AsList(Stabilizer(S3, 1)), x -> LP([x, (1,2)])),
   ForAny(AsList(S3), h -> Set(List(AsList(Stabilizer(S3, 1)), x -> LP([x, h]))) = Set([(1,2), (1,2,3)])),
   Set(List(AsList(Stabilizer(S3, 2)), x -> LP([x, (1,2)])))]);
P("tech.fibres-are-cosets.false-every-fibre-is-non-empty", "C2: #solutions of x^2 = e, x^2 = a", [Number(Cy(2), x -> IsOne(x^2)), Number(Cy(2), x -> x^2 = (1,2))]);
S7 := SymmetricGroup(7);
x5 := (1,2,3,4,5); X5 := Difference(AsList(Group(x5)), [()]);
P("fibres-are-cosets near partition", "S5: #order 5, #order 3; |X^-1 X| for X = <x>\\{e}, p=5 (vs |X| = 4); GL2(5): det fibre sizes",
  [Number(S5, g -> Order(g) = 5), Number(S5, g -> Order(g) = 3), Length(Set(ListX(List(X5, Inverse), X5, \*))),
   Collected(List(AsList(GL(2,5)), DeterminantMat))[1][2]]);
c01 := c7^(1,2);  # lesson (0 1) c (0 1)^-1 ; points shifted by 1
P("fibres-are-cosets near quotient", "(01)c(01)^-1 in 1-based points (lesson (1 0 2 3 4 5 6) = (2,1,3,4,5,6,7)); #conjugates of <c> in S7",
  [c01, c01 = (2,1,3,4,5,6,7), Size(ConjugacyClassSubgroups(S7, Group(c7)))]);
P("fibres-are-cosets near orbit-stabiliser", "A4: elements sending 1 to 2; |stab of 1|",
  [Set(Filtered(AsList(A4), g -> 1^g = 2)) = Set([(1,2)(3,4), (1,2,3), (1,2,4)]), Size(Stabilizer(A4, 1))]);
Z24 := [0..23];
P("x.tech.fibres-are-cosets.01", "9x = 6, 9x = 5 in Z/24; kernel; image size", [Filtered(Z24, x -> 9*x mod 24 = 6), Filtered(Z24, x -> 9*x mod 24 = 5), Filtered(Z24, x -> 9*x mod 24 = 0), Length(Set(Z24, x -> 9*x mod 24))]);
r5 := Rn(5); s5 := Sn_(5); D5e := Group(r5, s5);
sl := Filtered(AsList(D5e), g -> LP([g, s5, g^-1]) = LP([r5, s5]));
P("x.tech.fibres-are-cosets.02", "D5: g with g s g^-1 = rs; = {r^3, r^3 s}; C(s)", [Length(sl), Set(sl) = Set([r5^3, LP([r5^3, s5])]), Set(Centralizer(D5e, s5)) = Set([(), s5])]);
P("x.tech.fibres-are-cosets.03", "#GL2(7) with square det; |GL2(7)|", [Number(GL27, M -> DeterminantMat(M) in [1,2,4]*One(F7)), Size(GL27)]);
F3_ := GF(3); Am := [[1,1],[0,1]]*One(F3_); Bm := [[1,0],[1,1]]*One(F3_);
P("x.tech.fibres-are-cosets.04", "GL2(3): #trace 0,1,2; AB; trace of AB", [List([0,1,2], t -> Number(GL(2,3), M -> TraceMat(M) = t*One(F3_))), Am*Bm, TraceMat(Am*Bm)]);
bad := 0;
for n in [1..64] do for G in AllSmallGroups(n) do if (Length(Set(List(AsList(G), x -> x^2))) = n) <> IsOddInt(n) then bad := bad + 1; fi; od; od;
P("x.tech.fibres-are-cosets.05", "groups of order <=64: failures of (squaring injective iff |G| odd)", bad);
f6 := function(g) if IsOne(g) then return (); else return (1,2); fi; end; C3e := AsList(Cy(3));
P("x.tech.fibres-are-cosets.06", "C3 -> C2, e->e, a,a^2 -> b: fibre sizes; f(g^-1) = f(g)^-1 for all g; is a homomorphism; groups of order 1,2: every such map has equal fibres",
  [List(Collected(List(C3e, f6)), x -> x[2]), ForAll(C3e, g -> f6(g^-1) = f6(g)^-1), ForAll(Cartesian(C3e, C3e), x -> f6(x[1]*x[2]) = f6(x[1])*f6(x[2])), "orders 1,2: by the lesson's case split, not computed"]);
two := Combinations([1..4], 2); act7 := ActionHomomorphism(S4, two, OnSets);
P("x.tech.fibres-are-cosets.07", "S4 on 2-subsets: transitive; #elements carrying {1,2} to each 2-subset",
  [IsTransitive(Image(act7), [1..6]), Set(List(two, y -> Number(S4, g -> OnSets([1,2], g) = y)))]);
cl12 := RightCosets(A5, Group((1,2,3,4,5)));
P("x.tech.fibres-are-cosets.08", "A5 (icosahedral rotations) on cosets of C5: degree; |A5|; transporter sizes",
  [Length(cl12), Size(A5), Set(List([1..12], j -> Number(A5, g -> cl12[1]*g = cl12[j])))]);
vv := [1,1]*One(F5);
Stv := Filtered(AsList(GL(2,5)), M -> M*vv = vv);
P("x.tech.fibres-are-cosets.12", "F5: |stab of (1,1)|; #with det 2; #nonzero vectors; (rows (1,0),(1-d,d)) fixes v and has det d",
  [Length(Stv), Number(Stv, M -> DeterminantMat(M) = 2*One(F5)), 24,
   ForAll([1..4], d -> [[1,0],[1-d,d]]*One(F5)*vv = vv and DeterminantMat([[1,0],[1-d,d]]*One(F5)) = d*One(F5))]);
P("x.tech.fibres-are-cosets.13", "ways to write 11 as a sum of orbit sizes from {5,25} (no fixed point)", Number(Tuples([0..2], 2), t -> 5*t[1] + 25*t[2] = 11));
bad := 0;
for n in [1..48] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  if Gcd(Size(N), Index(G, N)) = 1 and Size(N) > 1 and Size(N) < n and Length(SubsOfOrder(G, Size(N))) <> 1 then bad := bad + 1; fi; od; od; od;
P("x.tech.fibres-are-cosets.14", "groups of order <=48: failures of (normal Hall subgroup is the only subgroup of its order)", bad);
bad := 0;
for n in [2..32] do for G in AllSmallGroups(n) do for cc in ConjugacyClassesSubgroups(G) do
  if Size(Representative(cc)) < n and Size(Union(List(AsList(cc), AsList))) = n then bad := bad + 1; fi; od; od; od;
P("x.tech.fibres-are-cosets.15", "groups of order 2..32: proper subgroups whose conjugates cover G", bad);
P("x.tech.fibres-are-cosets.16", "[p, |SL2|, |image of SL2 in PGL2|, |PGL2|, index] for p = 2,3,5,11",
  List([2,3,5,11], p -> [p, Size(SL(2,p)), Size(SL(2,p))/Size(Intersection(SL(2,p), Centre(GL(2,p)))), Size(PGL(2,p)), Size(PGL(2,p))*Size(Intersection(SL(2,p), Centre(GL(2,p))))/Size(SL(2,p))]));
TIME();

Print("\n##### lift-from-a-quotient.md\n");
P("lift-from-a-quotient problem 1", "normal N of S4 with S4/N simple (orders)", List(Filtered(NormalSubgroups(S4), N -> N <> S4 and IsSimpleGroup(S4/N)), Size));
# finite model of Q/Z torsion part of order dividing 360: subgroups of C360 = (1/360)Z/Z
C360 := Cy(360);
P("lift-from-a-quotient problem 2", "C360 (model of (1/360)Z/Z): #subgroups of order 6; for m,n | 360: (H_m <= H_n) iff m | n, failures",
  [Length(SubsOfOrder(C360, 6)), Number(Cartesian(DivisorsInt(360), DivisorsInt(360)), mn -> IsSubgroup(First(AllSubgroups(C360), U -> Size(U) = mn[2]), First(AllSubgroups(C360), U -> Size(U) = mn[1])) <> (mn[2] mod mn[1] = 0))]);
bad := 0; cnt := 0;
for n in [2,3,4,5,7,8,9,16,25,27,32] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  cnt := cnt + 1;
  if N <> G and not ForAny(NormalSubgroups(G), M -> Size(M) = Size(N)*PrimePGroup(G) and IsSubgroup(M, N)) then bad := bad + 1; fi; od; od; od;
P("lift-from-a-quotient problem 3", "p-groups of order <=32, all normal N < G: count; failures of (some normal M > N with |M| = p|N|)", [cnt, bad]);
r6 := Rn(6); s6 := Sn_(6); D6e := Group(r6, s6); Z6 := Centre(D6e);
above := Filtered(AllSubgroups(D6e), U -> IsSubgroup(U, Z6));
P("tech.lift-from-a-quotient.eg-subgroups-above-the-centre-of-d6", "Z = <r^3>; D6/Z name; subgroups above Z (orders); lesson's order-4 lists; #normal among them; order-4 ones conjugate; #subgroups of D6; all order-4 subgroups contain Z",
  [Z6 = Group(r6^3), StructureDescription(D6e/Z6), SortedList(List(above, Size)),
   Set(List(Filtered(above, U -> Size(U) = 4), Set)) = Set([Set([(), r6^3, s6, LP([r6^3, s6])]), Set([(), r6^3, LP([r6, s6]), LP([r6^4, s6])]), Set([(), r6^3, LP([r6^2, s6]), LP([r6^5, s6])])]),
   Number(above, U -> IsNormal(D6e, U)), Length(Set(List(Filtered(above, U -> Size(U) = 4), U -> ConjugacyClassSubgroups(D6e, U)))),
   Length(AllSubgroups(D6e)), ForAll(SubsOfOrder(D6e, 4), U -> IsSubgroup(U, Z6))]);
P("tech.lift-from-a-quotient.eg-composition-series-through-a-normal-subgroup", "S4 > A4 > V4 > <(12)(34)> > 1: each normal in previous; factor orders",
  [IsNormal(S4, A4) and IsNormal(A4, VS4) and IsNormal(VS4, Group((1,2)(3,4))), [2, 3, 2, 2], StructureDescription(S4/VS4)]);
C3S3 := DirectProduct(Cy(3), S3);
z := Image(Embedding(C3S3, 1), (1,2,3));
P("tech.lift-from-a-quotient.eg-sylow-from-a-central-element", "C3xS3: <z> central; quotient name; preimage of order-3 subgroup has order 9 and is C3xA3; Z(S3) trivial",
  [z in Centre(C3S3), StructureDescription(C3S3/Group(z)), Size(SylowSubgroup(C3S3, 3)), SylowSubgroup(C3S3, 3) = ClosureGroup(Group(z), Image(Embedding(C3S3, 2), (1,2,3))), Size(Centre(S3))]);
bad := 0;
for n in [2,3,4,5,7,8,9,16,25,27,32,49,81] do for G in AllSmallGroups(n) do
  if not ForAll(MaximalSubgroups(G), M -> IsNormal(G, M) and Index(G, M) = PrimePGroup(G)) then bad := bad + 1; fi; od; od;
P("tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-p-group", "p-groups of order <=81 except 64: failures; D4: max subgroups all order 4 contain Z; D4/Z name",
  [bad, ForAll(MaximalSubgroups(D4e), M -> Size(M) = 4 and IsSubgroup(M, Centre(D4e))), StructureDescription(D4e/Centre(D4e))]);
bad := 0;
for n in [2..60] do for G in AllSmallGroups(n) do if IsSolvableGroup(G) then
  if not ForAll(MaximalSubgroups(G), M -> IsPrimePowerInt(Index(G, M))) then bad := bad + 1; fi; fi; od; od;
P("tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-solvable-group", "solvable groups of order 2..60: failures of prime-power index of maximal subgroups; S4: maximal subgroups [order, contains V, index]",
  [bad, Collected(List(MaximalSubgroups(S4), M -> [Size(M), IsSubgroup(M, VS4), Index(S4, M), Size(Intersection(M, VS4))]))]);
first := fail;
for n in [1..8] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  hom := NaturalHomomorphismByNormalSubgroup(G, N);
  if first = fail and ForAny(AsList(G), g -> not ForAny(AsList(RightCoset(N, g)), h -> Order(h) = Order(Image(hom, g)))) then first := IdGroup(G); fi; od; od; od;
Q8N := Centre(Q8);
P("tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order", "C4/<a^2>: orders in coset aN; smallest witness; Q8/{+-1}: cosets of order 2 contain only order-4 elements",
  [List(AsList(RightCoset(Group((1,2,3,4)^2), (1,2,3,4))), Order), first,
   ForAll(Filtered(AsList(Q8), x -> not x in Q8N), x -> ForAll(AsList(RightCoset(Q8N, x)), y -> Order(y) = 4))]);
P("tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs", "Q8/Z iso V4; #involutions in Q8; Q8 has a V4 subgroup; any two nontrivial subgroups meet nontrivially; <i> has a complement",
  [IdGroup(Q8/Q8N) = [4,2], Number(Q8, x -> Order(x) = 2), ForAny(AllSubgroups(Q8), U -> IdGroup(U) = [4,2]),
   ForAll(Combinations(Filtered(AllSubgroups(Q8), U -> Size(U) > 1), 2), uv -> Size(Intersection(uv[1], uv[2])) > 1),
   ForAny(AllSubgroups(Q8), U -> Size(U) = 2 and Size(Intersection(U, First(SubsOfOrder(Q8, 4), IsCyclic))) = 1)]);
wit := [];
for n in [1..8] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  Qn := G/N; ids := Set(List(AllSubgroups(G), IdGroup));
  if ForAny(AllSubgroups(Qn), K -> not IdGroup(K) in ids) then AddSet(wit, IdGroup(G)); fi; od; od; od;
P("tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs", "groups of order <=8 where some subgroup of some quotient has no isomorphic copy in G", wit);
wit := [];
for n in [4, 8, 12] do for G in AllSmallGroups(n) do for H in Filtered(AllSubgroups(G), U -> Index(G, U) = 4) do
  if not ForAny(AllSubgroups(G), U -> Index(G, U) = 2 and IsSubgroup(U, H)) then Add(wit, [IdGroup(G), Size(H)]); fi; od; od; od;
H3 := Group((1,2,3));
P("tech.lift-from-a-quotient.false-lift-over-a-subgroup-that-is-not-normal", "groups of order 4,8,12, H of index 4 with no index-2 overgroup; A4 order-6 subgroups; lesson (12)(34) (123) ((12)(34))^-1; core of <(123)> in A4",
  [Set(wit), Length(SubsOfOrder(A4, 6)), LP([(1,2)(3,4), (1,2,3), (1,2)(3,4)]), Size(Core(A4, H3))]);
bad := 0;
for n in [1..32] do for G in AllSmallGroups(n) do for H in AllSubgroups(G) do
  if IsSubgroup(H, DerivedSubgroup(G)) and not IsNormal(G, H) then bad := bad + 1; fi; od; od; od;
P("tech.lift-from-a-quotient near work-in-quotient", "groups of order <=32: subgroups containing G' that are not normal", bad);
D4sub := AllSubgroups(D4e);
P("x.tech.lift-from-a-quotient.01", "D4: #subgroups by order; #normal", [Collected(List(D4sub, Size)), Number(D4sub, U -> IsNormal(D4e, U))]);
P("x.tech.lift-from-a-quotient.02", "groups of order 24 without a subgroup of order 6", Number(AllSmallGroups(24), G -> SubsOfOrder(G, 6) = []));
P("x.tech.lift-from-a-quotient.04", "C12, N = <3>: orders of 4, 10, 1; their cosets have order 3; g^4 in coset of order 3 (sweep over groups of order 12,24,48 with |N|=4)",
  [List([4, 10, 1], k -> 12/Gcd(12, k)), List([4, 10, 1], k -> First([1..3], j -> (j*k) mod 3 = 0))]);
bad := 0;
for n in [12, 24, 36, 48] do for G in AllSmallGroups(n) do for N in Filtered(NormalSubgroups(G), U -> Size(U) = 4) do
  for g in AsList(G) do if not g in N and g^3 in N then
    if not Order(g) in [3, 6, 12] or Order(g^4) <> 3 or not g^4 in RightCoset(N, g) then bad := bad + 1; fi; fi; od; od; od; od;
P("x.tech.lift-from-a-quotient.04", "groups of order 12,24,36,48, |N| = 4, gN of order 3: failures of (|g| in {3,6,12}, g^4 of order 3 in gN)", bad);
AGL18 := Group(Concatenation(List(AsList(GF(8)), b -> PermList(List(AsList(GF(8)), v -> Position(AsList(GF(8)), v + b)))),
   [PermList(List(AsList(GF(8)), v -> Position(AsList(GF(8)), Z(8)*v)))]));
P("x.tech.lift-from-a-quotient.05", "groups of order 56 with normal Sylow 7: failures of (subgroup of every order); AGL(1,8): order, n_7, has subgroup of order 28, elements of odd order, of order 7, has subgroup of order 14",
  [Number(Filtered(AllSmallGroups(56), G -> IsNormal(G, SylowSubgroup(G, 7))), G -> not ForAll(DivisorsInt(56), d -> SubsOfOrder(G, d) <> [])),
   Size(AGL18), NrSyl(AGL18, 7), SubsOfOrder(AGL18, 28) <> [], Number(AGL18, g -> IsOddInt(Order(g))), Number(AGL18, g -> Order(g) = 7), SubsOfOrder(AGL18, 14) <> []]);
P("x.tech.lift-from-a-quotient.06", "S3, N = A3: #Sylow 2; groups of order <6 nonabelian", [NrSyl(S3, 2), Number(Concatenation(List([1..5], AllSmallGroups)), G -> not IsAbelian(G))]);
P("x.tech.lift-from-a-quotient.07", "S3: <(12)> maximal, index, normal; D4: maximal subgroups normal, indices",
  [Group((1,2)) in MaximalSubgroups(S3) or ForAny(MaximalSubgroups(S3), M -> M = Group((1,2))), Index(S3, Group((1,2))), IsNormal(S3, Group((1,2))),
   List(MaximalSubgroups(D4e), M -> [IsNormal(D4e, M), Index(D4e, M)])]);
bad := 0;
for n in [1..64] do for G in AllSmallGroups(n) do if IsCyclic(G/Centre(G)) and not IsAbelian(G) then bad := bad + 1; fi; od; od;
P("x.tech.lift-from-a-quotient.08", "groups of order <=64 with G/Z cyclic and G nonabelian", bad);
bad := 0;
for n in [6, 12, 18, 24, 30, 36] do for G in AllSmallGroups(n) do for K in Filtered(NormalSubgroups(G), U -> Index(G, U) = 6) do
  if not ForAny(NormalSubgroups(G), U -> Index(G, U) = 2) or not ForAny(AllSubgroups(G), U -> Index(G, U) = 3) then bad := bad + 1; fi; od; od; od;
P("x.tech.lift-from-a-quotient.09", "orders 6..36 (mult of 6) with normal K of index 6: failures of (a),(b); S3 normal subgroups of index 3; lesson (13)(12)(13)^-1",
  [bad, Number(NormalSubgroups(S3), U -> Index(S3, U) = 3), LP([(1,3), (1,2), (1,3)])]);
bad := 0;
for n in [1..32] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do if N <> G then
  hom := NaturalHomomorphismByNormalSubgroup(G, N);
  if not IsSubgroup(FrattiniSubgroup(Image(hom)), Image(hom, FrattiniSubgroup(G))) then bad := bad + 1; fi; fi; od; od; od;
P("x.tech.lift-from-a-quotient.11", "groups of order <=32, N < G normal: failures of Phi(G)N/N <= Phi(G/N)", bad);
P("x.tech.lift-from-a-quotient.12", "S3/A3: N, G/N abelian, G not; V4: N, G/N cyclic, G not", [IsAbelian(AlternatingGroup(3)) and IsAbelian(S3/AlternatingGroup(3)) and not IsAbelian(S3), not IsCyclic(V4)]);
P("x.tech.lift-from-a-quotient.13", "S4' = A4; A4' = V4; A5 normal subgroups of prime index", [DerivedSubgroup(S4) = A4, DerivedSubgroup(A4) = VS4, Number(NormalSubgroups(A5), U -> IsPrimeInt(Index(A5, U)))]);
P("x.tech.lift-from-a-quotient.14", "SL2(3): order statistics; elements of order 1,2,4 form normal Q8; #subgroups of order 12",
  [OrderStats(SL23), IdGroup(Group(Filtered(AsList(SL23), x -> Order(x) in [1,2,4]))) = [8,4] and Number(SL23, x -> Order(x) in [1,2,4]) = 8, Length(SubsOfOrder(SL23, 12))]);
ab := function(G, N) return List(DivisorsInt(Index(G, N)), d -> [d, Length(SubsOfOrder(G, d*Size(N))), Length(SubsOfOrder(G/N, d))]); end;
P("x.tech.lift-from-a-quotient.15", "[d, a_d, b_d] for S4/V4 and D4/Z", [ab(S4, VS4), ab(D4e, Centre(D4e))]);
bad := 0;
for n in [1..24] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do if Gcd(Size(N), Index(G, N)) = 1 then
  if ForAny(ab(G, N), x -> x[2] <> x[3]) then bad := bad + 1; fi; fi; od; od; od;
P("x.tech.lift-from-a-quotient.15", "groups of order <=24, N normal Hall: failures of a_d = b_d", bad);
TIME();

Print("\n##### pass-through-a-characteristic-subgroup.md\n");
bad := [0, 0, 0];
for n in [1..48] do for G in AllSmallGroups(n) do
  for N in NormalSubgroups(G) do
    if IsCyclic(N) and not ForAll(AllSubgroups(N), U -> IsNormal(G, U)) then bad[1] := bad[1] + 1; fi;
    if IdGroup(N) = [8, 4] and not ForAny(AsList(Centre(G)), x -> Order(x) = 2) then bad[2] := bad[2] + 1; fi;
    if Size(N) > 1 and IsSolvableGroup(N) and not ForAny(NormalSubgroups(G), A -> Size(A) > 1 and IsAbelian(A) and IsSubgroup(N, A)) then bad[3] := bad[3] + 1; fi;
  od; od; od;
P("pass-through problems 1-3", "groups of order <=48: failures of P1 (subgroups of cyclic normal N normal), P2 (normal Q8 => central involution), P3 (solvable normal N > 1 contains nontrivial abelian normal subgroup of G)", bad);
P("tech.pass-through-a-characteristic-subgroup.eg-klein-four-in-s4", "A4: subgroups of order 4 = [V]; V = A4'; V char in A4; S4: #subgroups of order 4, #cyclic, #V4-type",
  [List(SubsOfOrder(A4, 4), U -> U = VS4), DerivedSubgroup(A4) = VS4, IsCharacteristicSubgroup(A4, VS4), Length(SubsOfOrder(S4, 4)), Number(SubsOfOrder(S4, 4), IsCyclic), Number(SubsOfOrder(S4, 4), U -> not IsCyclic(U))]);
GL23 := GL(2,3); F3o := One(GF(3));
Qs := SubsOfOrder(SL23, 8);
P("tech.pass-through-a-characteristic-subgroup.eg-quaternion-subgroup-of-gl2-f3", "|GL2(3)|; SL2(3): #2-power-order elements, #A^2=I, #order 4, all order-4 have trace 0, #trace-0 in SL; #subgroups of order 8, iso Q8; GL2(3): #subgroups of order 8 by type; Sylow 2 order; #order-4 elements of GL; order-4 elements of GL all in SL; Q generated by order-4 elements of GL; Q normal in GL",
  [Size(GL23), Number(SL23, A -> Order(A) in [1, 2, 4, 8, 16]), Number(SL23, A -> IsOne(A^2)), Number(SL23, A -> Order(A) = 4), ForAll(Filtered(AsList(SL23), A -> Order(A) = 4), A -> IsZero(TraceMat(A))),
   Number(SL23, A -> IsZero(TraceMat(A))), Length(Qs), IdGroup(Qs[1]) = [8, 4],
   Collected(List(SubsOfOrder(GL23, 8), StructureDescription)), Size(SylowSubgroup(GL23, 2)), Number(GL23, A -> Order(A) = 4), ForAll(Filtered(AsList(GL23), A -> Order(A) = 4), A -> A in SL23),
   Group(Filtered(AsList(GL23), A -> Order(A) = 4)) = Qs[1], IsNormal(GL23, Qs[1])]);
MinNormals := G -> Filtered(NormalSubgroups(G), N -> Size(N) > 1 and ForAll(NormalSubgroups(G), M -> not (Size(M) > 1 and Size(M) < Size(N) and IsSubgroup(N, M))));
P("tech.pass-through-a-characteristic-subgroup.eg-minimal-normal-is-elementary-abelian", "minimal normal subgroups: A4, S4 (= V?); GL2(3) (order, = {+-I}); A5 perfect",
  [List(MinNormals(A4), U -> U = VS4), List(MinNormals(S4), U -> U = VS4), List(MinNormals(GL23), U -> U = Group(-One(GL23))), DerivedSubgroup(A5) = A5]);
bad := 0;
for n in [2..60] do for G in AllSmallGroups(n) do for M in MinNormals(G) do
  if IsSolvableGroup(M) and not (IsElementaryAbelian(M)) then bad := bad + 1; fi; od; od; od;
P("tech.pass-through-a-characteristic-subgroup.eg-minimal-normal-is-elementary-abelian", "groups of order 2..60: solvable minimal normal subgroups that are not elementary abelian", bad);
P("tech.pass-through-a-characteristic-subgroup.eg-fitting-subgroup", "F(S4) = V; F(GL2(3)) = Q", [FittingSubgroup(S4) = VS4, FittingSubgroup(GL23) = Qs[1]]);
bad := 0; ords := [];
for n in [2..400] do f := Factors(n); if Length(f) = 3 and Length(Set(f)) = 3 then Add(ords, n);
  for G in AllSmallGroups(n) do if not IsNormal(G, SylowSubgroup(G, f[3])) then bad := bad + 1; fi; od; fi; od;
P("tech.pass-through-a-characteristic-subgroup.eg-order-pqr", "orders pqr <= 400 (count); groups with non-normal Sylow r; identity pq(r-1)+r(q-1)+q(p-1)+1 = pqr+(q-1)(r-1) on these",
  [Length(ords), bad, ForAll(ords, n -> ForAll([Factors(n)], f -> f[1]*f[2]*(f[3]-1) + f[3]*(f[2]-1) + f[2]*(f[1]-1) + 1 = n + (f[2]-1)*(f[3]-1)))]);
bad := 0;
for n in [2..64] do for G in AllSmallGroups(n) do for p in PrimeDivisors(n) do
  M := Normalizer(G, SylowSubgroup(G, p)); if Normalizer(G, M) <> M then bad := bad + 1; fi; od; od; od;
S3on123 := Group((1,2), (1,2,3));
P("tech.pass-through-a-characteristic-subgroup.eg-normaliser-of-a-sylow-normaliser", "S4, P = <(123)>: N(P) = S3 on {1,2,3}; N(N(P)) = N(P); sweep groups <=64 failures",
  [Normalizer(S4, Group((1,2,3))) = S3on123, Normalizer(S4, S3on123) = S3on123, bad]);
ND := Group(r4^2, s4); KD := Group(s4);
autD4 := AsList(AutomorphismGroup(D4e));
al := GroupHomomorphismByImages(D4e, D4e, [r4, s4], [r4, LP([r4, s4])]);
first := fail; first2 := fail;
for n in [1..16] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do for K in NormalSubgroups(N) do
  if first = fail and not IsNormal(G, K) then first := IdGroup(G); fi;
  if first2 = fail and IsCharacteristicSubgroup(G, N) and not IsNormal(G, K) then first2 := IdGroup(G); fi;
od; od; od; od;
P("tech.pass-through-a-characteristic-subgroup.false-normal-in-the-middle-will-do", "D4: N normal, K normal in N, K normal in G; lesson r s r^-1 = r^2 s; smallest witnesses (normal-in-normal; normal-in-characteristic); A4: V char in A4; <(12)(34)> normal in A4; alpha: r->r, s->rs is aut swapping the Klein subgroups; characteristic subgroups of D4 (orders); <r> characteristic in D4",
  [IsNormal(D4e, ND), IsNormal(ND, KD), IsNormal(D4e, KD), LP([r4, s4, r4^-1]) = LP([r4^2, s4]), first, first2, IsCharacteristicSubgroup(A4, VS4), IsNormal(A4, Group((1,2)(3,4))),
   al <> fail and IsBijective(al) and Image(al, ND) = Group(r4^2, LP([r4, s4])),
   SortedList(List(Filtered(AllSubgroups(D4e), U -> ForAll(autD4, a -> Image(a, U) = U)), Size)), Group(r4) in Filtered(AllSubgroups(D4e), U -> IsCharacteristicSubgroup(D4e, U))]);
N6 := Group(r6^2, s6);
first := fail;
for n in [1..12] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do if N <> G then for p in PrimeDivisors(Size(N)) do
  if first = fail and not IsNormal(G, SylowSubgroup(N, p)) then first := IdGroup(G); fi; od; fi; od; od; od;
P("tech.pass-through-a-characteristic-subgroup.false-a-chosen-subgroup-will-do", "D6: N = <r^2,s> normal, iso S3; <s> Sylow 2 of N; normal in D6?; lesson r s r^-1 = r^2 s; smallest witness with N proper; S3 with N = G; S4/A4/<(123)>",
  [IsNormal(D6e, N6), IdGroup(N6) = [6, 1], Size(Group(s6)) = 2, IsNormal(D6e, Group(s6)), LP([r6, s6, r6^-1]) = LP([r6^2, s6]), first, IsNormal(S3, Group((1,2))), IsNormal(S4, Group((1,2,3)))]);
P("tech.pass-through-a-characteristic-subgroup.false-the-middle-group-need-not-be-normal", "S3: <(12)> normal?, N(<(12)>) = <(12)>; S4: P = <(123)> unique order 3 in N(P), N(P) iso S3, P normal in S4",
  [IsNormal(S3, Group((1,2))), Normalizer(S3, Group((1,2))) = Group((1,2)), Length(SubsOfOrder(Normalizer(S4, Group((1,2,3))), 3)), IdGroup(Normalizer(S4, Group((1,2,3)))) = [6, 1], IsNormal(S4, Group((1,2,3)))]);
bad := 0;
for n in [1..48] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do for p in PrimeDivisors(Size(N)) do
  if Core(G, SylowSubgroup(N, p)) <> PCore(N, p) then bad := bad + 1; fi; od; od; od; od;
S4C2 := DirectProduct(S4, Cy(2)); e1 := Embedding(S4C2, 1);
P("pass-through near combine-all-conjugates", "groups <=48: failures of core_G(P) = O_p(N); S4xC2 example gives V4 x 1",
  [bad, Core(S4C2, Image(e1, SylowSubgroup(S4, 2))) = Image(e1, VS4)]);
S3C3 := DirectProduct(S3, Cy(3));
P("pass-through near show-normal-by-uniqueness", "S3xC3: derived subgroup order; abelian; #subgroups of order 3; #cyclic; #normal in S3xC3; groups of order 45: n_5",
  [Size(DerivedSubgroup(S3C3)), IsAbelian(DerivedSubgroup(S3C3)), Length(SubsOfOrder(S3C3, 3)), Number(SubsOfOrder(S3C3, 3), IsCyclic), Number(SubsOfOrder(S3C3, 3), U -> IsNormal(S3C3, U)), List(AllSmallGroups(45), G -> NrSyl(G, 5))]);
r12 := Rn(12); s12 := Sn_(12); D12e := Group(r12, s12);
P("x.tech.pass-through-a-characteristic-subgroup.01", "D12: #subgroups of <r> normal in D12; #subgroups of order 2; #non-normal; lesson r (r^k s) r^-1 = r^(k+2) s for k=0..11",
  [Number(AllSubgroups(Group(r12)), U -> IsNormal(D12e, U)), Length(SubsOfOrder(D12e, 2)), Number(SubsOfOrder(D12e, 2), U -> not IsNormal(D12e, U)),
   ForAll([0..11], k -> LP([r12, r12^k, s12, r12^-1]) = LP([r12^(k+2), s12]))]);
P("x.tech.pass-through-a-characteristic-subgroup.02", "groups of order 45: normal subgroup of order 5", List(AllSmallGroups(45), G -> ForAny(SubsOfOrder(G, 5), U -> IsNormal(G, U))));
P("x.tech.pass-through-a-characteristic-subgroup.03", "D4: <s> normal", IsNormal(D4e, KD));
bad := 0;
for n in [1..48] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do for p in PrimeDivisors(Size(N)) do
  Pn := SylowSubgroup(N, p); if IsNormal(N, Pn) and not IsNormal(G, Pn) then bad := bad + 1; fi; od; od; od; od;
P("x.tech.pass-through-a-characteristic-subgroup.04", "groups <=48: N normal, P normal Sylow of N, not normal in G", bad);
P("x.tech.pass-through-a-characteristic-subgroup.05", "S4: largest subgroup of a Sylow 2 normal in S4 = V", Core(S4, SylowSubgroup(S4, 2)) = VS4);
bad := [0, 0];
for n in [1..48] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  if FittingSubgroup(N) <> Intersection(FittingSubgroup(G), N) then bad[1] := bad[1] + 1; fi;
  for p in PrimeDivisors(Size(N)) do if ClosureGroup(N, Normalizer(G, SylowSubgroup(N, p))) <> G then bad[2] := bad[2] + 1; fi; od;
od; od; od;
P("x.tech.pass-through-a-characteristic-subgroup.06-07", "groups <=48: failures of F(N) = F(G) cap N (Ex 6); of G = N N_G(P) (Ex 7, Frattini)", bad);
P("x.tech.pass-through-a-characteristic-subgroup.08", "groups of order 30: Sylow 3 and Sylow 5 normal", List(AllSmallGroups(30), G -> [IsNormal(G, SylowSubgroup(G, 3)), IsNormal(G, SylowSubgroup(G, 5))]));
bad := 0;
for n in [8, 16, 24, 32, 40, 48] do for G in AllSmallGroups(n) do if ForAny(NormalSubgroups(G), N -> IdGroup(N) = [8, 3]) then
  if not ForAny(NormalSubgroups(G), U -> Size(U) = 4 and IsCyclic(U)) then bad := bad + 1; fi; fi; od; od;
r8 := Rn(8); s8 := Sn_(8); D8e := Group(r8, s8); N8 := Group(r8^2, s8);
P("x.tech.pass-through-a-characteristic-subgroup.09", "(a) groups <=48 with normal D4 but no normal C4: count; (b) D8 (order 16): N = <rho^2,sigma> normal, iso D4; #normal V4 subgroups of D8",
  [bad, IsNormal(D8e, N8), IdGroup(N8) = [8, 3], Number(NormalSubgroups(D8e), U -> IdGroup(U) = [4, 2])]);
bad := 0;
for n in [6..48] do for G in AllSmallGroups(n) do for N in Filtered(NormalSubgroups(G), U -> IdGroup(U) = [6, 1]) do
  C := Centralizer(G, N); if not (Size(Intersection(N, C)) = 1 and Size(N)*Size(C) = n) then bad := bad + 1; fi; od; od; od;
P("x.tech.pass-through-a-characteristic-subgroup.10", "groups <=48 with normal S3: failures of G = N x C_G(N)", bad);
P("x.tech.pass-through-a-characteristic-subgroup.11", "A4 normal subgroups (orders); class sizes; V minimal normal; <(12)(34)> normal in A4",
  [List(NormalSubgroups(A4), Size), ClassSizes(A4), VS4 in MinNormals(A4), IsNormal(A4, Group((1,2)(3,4)))]);
bad := [0, 0];
for n in [2..100] do for G in AllSmallGroups(n) do
  if n mod 4 = 2 and not ForAny(NormalSubgroups(G), U -> Index(G, U) = 2) then bad[1] := bad[1] + 1; fi;
  if n mod 8 = 4 and ForAny(AsList(G), x -> Order(x) = 4) and not ForAny(NormalSubgroups(G), U -> Size(U) = n/4) then bad[2] := bad[2] + 1; fi;
od; od;
P("x.tech.pass-through-a-characteristic-subgroup.13-14", "groups of order 2..100: failures of Ex 13 (|G| = 2m, m odd => normal index 2), Ex 14 (|G| = 4m, m odd, element of order 4 => normal of order m)", bad);
H123 := Group((1,2,3));
P("x.tech.pass-through-a-characteristic-subgroup.15", "S4, N = A4: (b),(d),(g),(h) witnesses normal in S4?; (123)^(34) (lesson (34)(123)(34)^-1); <(123)> maximal in A4; C_A4((123)); N_A4(<(123)>); A4: maximal subgroups of V normal?",
  [List([H123, H123, Centralizer(A4, (1,2,3)), Normalizer(A4, H123)], U -> IsNormal(S4, U)), LP([(3,4), (1,2,3), (3,4)]), ForAny(MaximalSubgroups(A4), M -> M = H123),
   Centralizer(A4, (1,2,3)) = H123, Normalizer(A4, H123) = H123, List(MaximalSubgroups(VS4), M -> IsNormal(A4, M))]);
bad := 0;
for n in [1..32] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  inv := Filtered(AsList(N), x -> Order(x) = 2);
  if not (IsNormal(G, Centre(N)) and IsNormal(G, FrattiniSubgroup(N)) and IsNormal(G, Subgroup(N, Concatenation(inv, [One(N)])))) then bad := bad + 1; fi;
  for p in PrimeDivisors(Size(N)) do if not IsNormal(G, PCore(N, p)) then bad := bad + 1; fi; od;
od; od; od;
P("x.tech.pass-through-a-characteristic-subgroup.15", "groups <=32: failures of (a),(c),(e),(f) always normal", bad);
TIME();

Print("\n##### recognise-a-product-from-inside.md\n");
IsIntDirect := function(G, A, B) return IsNormal(G, A) and IsNormal(G, B) and Size(Intersection(A, B)) = 1 and Size(A)*Size(B) = Size(G); end;
IsIntSemi := function(G, A, B) return IsNormal(G, A) and Size(Intersection(A, B)) = 1 and Size(A)*Size(B) = Size(G); end;
H4 := Stabilizer(S4, 4);
P("recognise problem 1", "V normal, H = Stab(4) iso S3, V cap H trivial, |VH| = 24; H normal; lesson (14)(12)(14)^-1; |Z(S4)|; action of H on V faithful",
  [IsNormal(S4, VS4), IdGroup(H4) = [6,1], Size(Intersection(VS4, H4)), Length(Set(ListX(AsList(VS4), AsList(H4), \*))), IsNormal(S4, H4), LP([(1,4), (1,2), (1,4)]), Size(Centre(S4)),
   Size(Image(ActionHomomorphism(H4, Difference(AsList(VS4), [()]), OnPoints)))]);
P("recognise problem 2", "groups of order 45: [n_3, n_5, abelian, invariants]", List(AllSmallGroups(45), G -> [NrSyl(G, 3), NrSyl(G, 5), IsAbelian(G), AbelianInvariants(G)]));
res := [];
for q in [3, 4, 5, 7, 2] do
  Fq := GF(q); Bq := Group(Concatenation(List(GeneratorsOfGroup(GL(1, q)), g -> [[g[1][1], 0*g[1][1]], [0*g[1][1], One(Fq)]]), List(GeneratorsOfGroup(GL(1, q)), g -> [[One(Fq), 0*g[1][1]], [0*g[1][1], g[1][1]]]), [[[One(Fq), One(Fq)], [Zero(Fq), One(Fq)]]]));
  Uq := Group([[One(Fq), One(Fq)], [Zero(Fq), One(Fq)]]);
  if q = 4 then Uq := Group([[One(Fq), One(Fq)], [Zero(Fq), One(Fq)]], [[One(Fq), Z(4)], [Zero(Fq), One(Fq)]]); fi;
  Tq := Group(Concatenation(List(GeneratorsOfGroup(GL(1, q)), g -> [[g[1][1], 0*g[1][1]], [0*g[1][1], One(Fq)]]), List(GeneratorsOfGroup(GL(1, q)), g -> [[One(Fq), 0*g[1][1]], [0*g[1][1], g[1][1]]]), [IdentityMat(2, Fq)]));
  Add(res, [q, Size(Bq), Size(Uq), Size(Tq), IsIntSemi(Bq, Uq, Tq), IsNormal(Bq, Tq), IsAbelian(Bq)]);
od;
P("recognise problem 3", "[q, |B|, |U|, |T|, B = U x| T, T normal, B abelian]", res);
r6 := Rn(6); s6 := Sn_(6); D6e := Group(r6, s6);
H6 := Group(r6^3, s6);
P("tech.recognise-a-product-from-inside.eg-hexagon", "<r> x| <s> (semi, direct?); <r^3> x <r^2,s> direct, iso S3; <r^2> x| {e,r^3,s,r^3s} semi, direct?, H iso V4; lesson r s r^-1 = r^2 s",
  [IsIntSemi(D6e, Group(r6), Group(s6)), IsIntDirect(D6e, Group(r6), Group(s6)), IsIntDirect(D6e, Group(r6^3), Group(r6^2, s6)), IdGroup(Group(r6^2, s6)) = [6,1],
   IsIntSemi(D6e, Group(r6^2), H6), IsIntDirect(D6e, Group(r6^2), H6), IdGroup(H6) = [4,2], Set(H6) = Set([(), r6^3, s6, LP([r6^3, s6])]), LP([r6, s6, r6^-1]) = LP([r6^2, s6])]);
bad := 0; cnt := 0;
for n in [6..300] do f := Factors(n); if Length(f) = 2 and f[1] < f[2] then for G in AllSmallGroups(n) do cnt := cnt + 1;
  if NrSyl(G, f[2]) <> 1 then bad := bad + 1; fi; if not IsAbelian(G) and (f[2] - 1) mod f[1] <> 0 then bad := bad + 1; fi; od; fi; od;
P("tech.recognise-a-product-from-inside.eg-order-pq", "groups of order pq <= 300: count; failures (Sylow q normal; nonabelian => p | q-1)", [cnt, bad]);
P("tech.recognise-a-product-from-inside.eg-order-twelve", "groups of order 12: [name, n_3, n_2, Sylow 2 type]",
  List(AllSmallGroups(12), G -> [StructureDescription(G), NrSyl(G, 3), NrSyl(G, 2), StructureDescription(SylowSubgroup(G, 2))]));
Fd := FreeGroup("a", "b"); Dic3 := Fd / [Fd.1^6, Fd.2^2 * Fd.1^-3, Fd.2*Fd.1*Fd.2^-1*Fd.1];
P("tech.recognise-a-product-from-inside.eg-order-twelve", "Dic3 presentation: IdGroup; order of b; b inverts a^2; A4 = V x| <(123)>; D6 = <r^2> x| {e,r^3,s,r^3 s}",
  [IdGroup(Dic3), Order(Dic3.2), Dic3.2*Dic3.1^2*Dic3.2^-1 = Dic3.1^-2, IsIntSemi(A4, VS4, Group((1,2,3))), IsIntSemi(D6e, Group(r6^2), H6)]);
bad := 0;
for n in [1..100] do for G in AllSmallGroups(n) do if ForAll(PrimeDivisors(n), p -> IsNormal(G, SylowSubgroup(G, p))) <> IsNilpotentGroup(G) then bad := bad + 1; fi; od; od;
C3s := SylowSubgroup(SL23, 3);
P("tech.recognise-a-product-from-inside.eg-all-sylows-normal", "groups <=100: failures of (all Sylows normal iff nilpotent); SL2(3): Q normal, n_3, Q x| C3",
  [bad, IsNormal(SL23, SylowSubgroup(SL23, 2)), NrSyl(SL23, 3), IsIntSemi(SL23, SylowSubgroup(SL23, 2), C3s)]);
Z12 := [0..11];
P("tech.recognise-a-product-from-inside.eg-coprime-exponents", "Z/12: A[4], A[3]; 1 = 9 + 4 mod 12; S3 elements with x^2 = e",
  [Filtered(Z12, a -> 4*a mod 12 = 0), Filtered(Z12, a -> 3*a mod 12 = 0), (-3) mod 12, (9 + 4) mod 12, Number(S3, x -> IsOne(x^2))]);
C2D4 := DirectProduct(Cy(2), D4e); ez := Embedding(C2D4, 1); ed := Embedding(C2D4, 2); zz := Image(ez, (1,2));
pr := function(a, b) local x; x := One(C2D4); if a then x := zz; fi; return x * Image(ed, b); end;
Hw := Group(pr(false, s4), pr(true, r4^2)); Kw := Group(pr(false, LP([r4, s4])), pr(true, ()));
Nw := Group(pr(false, r4^2), pr(false, s4));
first := fail;
for n in [1..16] do for G in AllSmallGroups(n) do if first = fail then
  subs := AllSubgroups(G);
  if ForAny(subs, H -> ForAny(subs, K -> Size(H)*Size(K) = n and Size(Intersection(H, K)) = 1 and not IsNormal(G, H) and not IsNormal(G, K))) then first := IdGroup(G); fi; fi; od; od;
P("tech.recognise-a-product-from-inside.false-one-factor-must-be-normal", "C2xD4: H, K sizes, iso V4, meet trivially, |HK|, H normal, K normal; conjugates by (e,r) (lesson); smallest witness; N = 1 x <r^2,s>: normal, V4, N cap K, C2xD4 = N x| K",
  [Size(Hw), Size(Kw), IdGroup(Hw) = [4,2] and IdGroup(Kw) = [4,2], Size(Intersection(Hw, Kw)), Length(Set(ListX(AsList(Hw), AsList(Kw), \*))), IsNormal(C2D4, Hw), IsNormal(C2D4, Kw),
   [pr(false, s4)^(Image(ed, r4)^-1) = pr(false, LP([r4^2, s4])), pr(false, LP([r4, s4]))^(Image(ed, r4)^-1) = pr(false, LP([r4^3, s4]))],
   first, IsNormal(C2D4, Nw), IdGroup(Nw) = [4,2], Size(Intersection(Nw, Kw)), IsIntSemi(C2D4, Nw, Kw)]);
K4 := Group((1,2,3,4));
P("tech.recognise-a-product-from-inside.false-one-factor-must-be-normal", "S4: Stab(4) cap <(1234)>; |HK|; normal subgroup orders; normal subgroups iso S3 or C4",
  [Size(Intersection(H4, K4)), Length(Set(ListX(AsList(H4), AsList(K4), \*))), List(NormalSubgroups(S4), Size), Number(NormalSubgroups(S4), U -> IdGroup(U) in [[6,1],[4,1]])]);
HasCompl := function(G, N) return ForAny(AllSubgroups(G), H -> Size(H)*Size(N) = Size(G) and Size(Intersection(H, N)) = 1); end;
first := fail;
for n in [1..4] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do if first = fail and not HasCompl(G, N) then first := [IdGroup(G), Size(N)]; fi; od; od; od;
P("tech.recognise-a-product-from-inside.false-every-normal-subgroup-has-a-complement", "smallest [G, |N|] without complement; Q8: proper nontrivial normal subgroups with a complement; nontrivial subgroups all contain -1; D4 #involutions; Q8 iso to C4 x C2 or D4",
  [first, Number(NormalSubgroups(Q8), N -> Size(N) > 1 and Size(N) < 8 and HasCompl(Q8, N)), ForAll(Filtered(AllSubgroups(Q8), U -> Size(U) > 1), U -> IsSubgroup(U, Centre(Q8))),
   Number(D4e, x -> Order(x) = 2), IdGroup(Q8) in [[8,2], [8,3]]]);
t12 := (1,2); V2 := ClosureGroup(VS4, t12);
P("recognise near multiply-by-normal", "S4: |V<(12)>|; iso D4; (12) fixes (12)(34), swaps (13)(24),(14)(23)",
  [Size(V2), IdGroup(V2) = [8,3], ((1,2)(3,4))^t12 = (1,2)(3,4), ((1,3)(2,4))^t12 = (1,4)(2,3)]);
P("recognise near classify-actions", "C3 x| C4 with nontrivial action iso Dic3 = SmallGroup(12,1)", IdGroup(Dic3) = [12, 1]);
U20 := Filtered([1..19], x -> Gcd(x, 20) = 1);
P("x.tech.recognise-a-product-from-inside.01", "U(20): elements; order of 3, of 11; <3> cap <11>; <3><11> = U; cyclic?",
  [U20, OrderMod(3, 20), OrderMod(11, 20), Intersection(List([0..3], k -> 3^k mod 20), [1, 11]), Set(ListX(List([0..3], k -> 3^k mod 20), [1, 11], function(a, b) return a*b mod 20; end)) = U20,
   ForAny(U20, x -> OrderMod(x, 20) = 8)]);
P("x.tech.recognise-a-product-from-inside.02", "S4: normal subgroups of order 2; S4 iso A4 x C2", [Number(NormalSubgroups(S4), U -> Size(U) = 2), IdGroup(S4) = IdGroup(DirectProduct(A4, Cy(2)))]);
P("x.tech.recognise-a-product-from-inside.03", "groups of order 99: count, all abelian", [NrSmallGroups(99), ForAll(AllSmallGroups(99), IsAbelian)]);
P("x.tech.recognise-a-product-from-inside.04", "groups of order 8 with one involution; for each: is there N normal, H with N cap H = 1, |N||H| = 8, both nontrivial",
  List(Filtered(AllSmallGroups(8), G -> Number(G, x -> Order(x) = 2) = 1), G -> [StructureDescription(G), ForAny(NormalSubgroups(G), N -> Size(N) > 1 and Size(N) < 8 and HasCompl(G, N))]));
G20 := Group((1,2,3,4,5), (2,3,5,4));
P("x.tech.recognise-a-product-from-inside.05", "|<(12345),(2354)>|; = N_S5(<(12345)>)", [Size(G20), G20 = Normalizer(S5, Group((1,2,3,4,5)))]);
B5 := Group([[Z(5), 0], [0, 1]]*One(GF(5)), [[1, 0], [0, Z(5)]]*One(GF(5)), [[1, 1], [0, 1]]*One(GF(5)));
F20 := Group(PermList(List([0..4], x -> (x + 1) mod 5 + 1)), PermList(List([0..4], x -> (2*x) mod 5 + 1)));
P("x.tech.recognise-a-product-from-inside.06", "|B(F5)|; |F20|; B iso C4 x F20", [Size(B5), Size(F20), IdGroup(B5) = IdGroup(DirectProduct(Cy(4), F20))]);
P("x.tech.recognise-a-product-from-inside.07", "groups of order 63: names", List(AllSmallGroups(63), StructureDescription));
bad := 0;
for n in [1..48] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do if Size(Intersection(N, DerivedSubgroup(G))) = 1 and not IsSubgroup(Centre(G), N) then bad := bad + 1; fi; od; od; od;
P("x.tech.recognise-a-product-from-inside.08", "groups <=48: N normal, N cap G' = 1, N not central", bad);
res := [];
for n in [4, 8, 16] do for G in AllSmallGroups(n) do
  nq := Filtered(NormalSubgroups(G), N -> IdGroup(G/N) = [4,1]);
  if ForAny(nq, M -> ForAny(nq, N -> Size(Intersection(M, N)) = 1)) then Add(res, StructureDescription(G)); fi; od; od;
P("x.tech.recognise-a-product-from-inside.09", "groups of order 4, 8, 16 (G embeds in C4xC4) with such M, N", res);
bad := 0;
for n in [1..200] do for G in Filtered(AllSmallGroups(n), IsAbelian) do
  if ForAll(PrimeDivisors(n), p -> Number(G, x -> Order(x) = p) <= p - 1) <> IsCyclic(G) then bad := bad + 1; fi; od; od;
P("x.tech.recognise-a-product-from-inside.10", "abelian groups <=200: failures of (at most one subgroup of each prime order iff cyclic)", bad);
P("x.tech.recognise-a-product-from-inside.11", "A4 iso V4 x C3; <(123)> normal in A4", [IdGroup(A4) = IdGroup(DirectProduct(V4, Cy(3))), IsNormal(A4, Group((1,2,3)))]);
res := [];
for n in [3..20] do Dn_ := Dn(n); subs := Filtered(AllSubgroups(Dn_), U -> Size(U) > 1 and Size(U) < 2*n);
  Add(res, [n, ForAny(subs, A -> ForAny(subs, B -> IsIntDirect(Dn_, A, B))), ForAny(subs, A -> ForAny(subs, B -> IsIntSemi(Dn_, A, B)))]); od;
P("x.tech.recognise-a-product-from-inside.14", "n=3..20: failures of (direct iff n = 2 mod 4), (semidirect always); D6 iso C2 x S3; D10 iso C2 x D5",
  [Number(res, x -> x[2] <> (x[1] mod 4 = 2)), Number(res, x -> not x[3]),
   IdGroup(Dn(6)) = IdGroup(DirectProduct(Cy(2), S3)), IdGroup(Dn(10)) = IdGroup(DirectProduct(Cy(2), Dn(5)))]);
P("x.tech.recognise-a-product-from-inside.15", "C4 -> C2: complement to <c^2>; C4 iso C2 x C2", [HasCompl(Cy(4), Group((1,2,3,4)^2)), IdGroup(Cy(4)) = [4,2]]);
TIME();

Print("\n##### split-with-a-section.md\n");
Fxy := FreeGroup("x", "y"); BS := Fxy / [Fxy.1*Fxy.2*Fxy.1^-1*Fxy.2^-2];
P("split-with-a-section problem 1", "abelian invariants of <x,y | xyx^-1 = y^2> (0 = Z, so x has infinite order)", AbelianInvariants(BS));
P("split-with-a-section problem 2", "k=3..10: [k, order of 5 mod 2^k, -1 in <5>?, U_k iso C_{2^(k-2)} x C2]",
  List([3..10], k -> [k, OrderMod(5, 2^k), (2^k - 1) in List([0..2^(k-2)], i -> 5^i mod 2^k), AbelianInvariants(Units(ZmodnZ(2^k))) = AbelianInvariants(AbelianGroup([2^(k-2), 2]))]));
HasCompl := function(G, N) return ForAny(AllSubgroups(G), H -> Size(H)*Size(N) = Size(G) and Size(Intersection(H, N)) = 1); end;
bad := 0;
for n in [1..32] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do
  if IsCyclic(G/N) and Gcd(Size(N), Index(G, N)) = 1 and not HasCompl(G, N) then bad := bad + 1; fi; od; od; od;
P("split-with-a-section problem 3", "groups <=32: N normal, G/N cyclic, coprime, no complement", bad);
res := [];
for n in [3, 4, 5] do An := AlternatingGroup(n); Sn := SymmetricGroup(n);
  cs := Filtered(AllSubgroups(Sn), H -> Size(H) = 2 and Size(Intersection(H, An)) = 1);
  Add(res, [n, Length(cs), Number(Sn, t -> Order(t) = 2 and SignPerm(t) = -1), Order((1,2,3,4)), SignPerm((1,2,3,4))]); od;
P("tech.split-with-a-section.eg-sign", "[n, #complements of A_n, #odd involutions, order and sign of (1234)]", res);
PM := function(sg) return PermutationMat(sg^-1, 3); end;   # P_sigma e_j = e_sigma(j) (columns)
Wp := Filtered(List(Cartesian([1,-1],[1,-1],[1,-1]), d -> DiagonalMat(d)), D -> true);
Grot := Group(Concatenation(List(AsList(S3), sg -> List(Filtered(Wp, D -> DeterminantMat(D) = SignPerm(sg)), D -> D*PM(sg)))));
Kax := Group(Filtered(Wp, D -> DeterminantMat(D) = 1));
sec := List(AsList(S3), sg -> SignPerm(sg)*PM(sg));
P("tech.split-with-a-section.eg-cube-rotations-over-the-axes", "|G|; P_sigma P_tau = P_(sigma tau) (lesson product); det P_(12); s(sigma) in G, det 1; s homomorphism; H = s(S3): order, meets K trivially; H fixes line through (1,1,1); -P_(12) (x,y,z) = (-y,-x,-z), fixes (1,-1,0); G iso S4",
  [Size(Grot), ForAll(Cartesian(AsList(S3), AsList(S3)), x -> PM(x[1])*PM(x[2]) = PM(LP([x[1], x[2]]))), DeterminantMat(PM((1,2))),
   ForAll(sec, M -> M in Grot and DeterminantMat(M) = 1), ForAll(Cartesian(AsList(S3), AsList(S3)), x -> SignPerm(LP([x[1], x[2]]))*PM(LP([x[1], x[2]])) = SignPerm(x[1])*PM(x[1])*SignPerm(x[2])*PM(x[2])),
   Size(Group(sec)), Size(Intersection(Group(sec), Kax)), ForAll(sec, M -> M*[1,1,1] in [[1,1,1], [-1,-1,-1]]), -PM((1,2))*[1,2,3] = [-2,-1,-3], -PM((1,2))*[1,-1,0] = [1,-1,0],
   IdGroup(Grot) = [24, 12], IsNormal(Grot, Kax)]);
P("tech.split-with-a-section.eg-retraction-of-a-free-product", "D_inf on the line: a(t) = -t, b(t) = 1-t: ab(t), aba^-1(t) at t = 0, 1 (lesson composition right to left)",
  [List([0, 1], t -> -(1 - t)), List([0, 1], t -> -(1 - (-t)))]);
first := fail; first2 := fail;
for n in [1..16] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do if not HasCompl(G, N) then
  hom := NaturalHomomorphismByNormalSubgroup(G, N); Q := Image(hom);
  if first2 = fail and ForAll(AsList(Q), q -> ForAny(PreImagesElm(hom, q), g -> Order(g) = Order(q))) then first2 := [IdGroup(G), Size(N)]; fi;
fi; od; od; od;
small := [];
for n in [1..7] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do if not HasCompl(G, N) then Add(small, [IdGroup(G), Size(N)]); fi; od; od; od;
r4 := Rn(4); s4 := Sn_(4); D4e := Group(r4, s4); ZD := Centre(D4e);
P("tech.split-with-a-section.false-generators-lift-to-their-orders", "D4/Z iso V4; lifts of sZ, rsZ orders; any lifts s',t' with (s't')^2 = e; Z complemented in D4; groups <=7 with uncomplemented normal N; smallest [G,|N|] where every element of Q lifts to its order but no complement",
  [IdGroup(D4e/ZD) = [4,2], List(AsList(RightCoset(ZD, s4)), Order), List(AsList(RightCoset(ZD, LP([r4, s4]))), Order),
   ForAny(Cartesian(AsList(RightCoset(ZD, s4)), AsList(RightCoset(ZD, LP([r4, s4])))), x -> IsOne((x[1]*x[2])^2)), HasCompl(D4e, ZD), small, first2]);
Fab := FreeGroup("a", "b"); G16 := Fab / [Fab.1^4, Fab.2^4, Fab.2*Fab.1*Fab.2^-1*Fab.1];
a16 := G16.1; b16 := G16.2; G16p := Image(IsomorphismPermGroup(G16)); iso := IsomorphismPermGroup(G16);
N16 := Group(Image(iso, a16^2*b16^2)); hom := NaturalHomomorphismByNormalSubgroup(G16p, N16);
P("tech.split-with-a-section.false-generators-lift-to-their-orders", "<a,b|a^4,b^4,bab^-1=a^-1>: order; IdGroup; N = <a^2b^2> normal of order 2; complement?; every element of G/N lifts to its order",
  [Size(G16), IdGroup(G16p), IsNormal(G16p, N16), Size(N16), HasCompl(G16p, N16), ForAll(AsList(Image(hom)), q -> ForAny(PreImagesElm(hom, q), g -> Order(g) = Order(q)))]);
C2D4 := DirectProduct(Cy(2), D4e); ez := Embedding(C2D4, 1); ed := Embedding(C2D4, 2); zz := Image(ez, (1,2));
ZG := Centre(C2D4); Mw := Group(Image(ed, r4^2), Image(ed, s4)); Kw := Group(zz, Image(ed, LP([r4, s4])));
AbsSplit := function(G, N) local Q; Q := G/N;
  return ForAny(NormalSubgroups(G), M -> IdGroup(M) = IdGroup(N) and ForAny(AllSubgroups(G), K -> Size(K)*Size(M) = Size(G) and Size(Intersection(K, M)) = 1 and IdGroup(K) = IdGroup(Q))); end;
cnt := 0; wit := [];
for n in [1..16] do for G in AllSmallGroups(n) do if n <= 15 then cnt := cnt + 1; fi; for N in NormalSubgroups(G) do
  if not HasCompl(G, N) and AbsSplit(G, N) then Add(wit, [IdGroup(G), Size(N)]); fi; od; od; od;
P("tech.split-with-a-section.false-abstractly-split-means-split", "C2xD4: Z(G) order, iso V4; G/Z iso V4; Z complemented; M normal V4, K V4, M cap K, M x| K; #groups of order <=15; witnesses of order <=16 [G, |N|]",
  [Size(ZG), IdGroup(ZG) = [4,2], IdGroup(C2D4/ZG) = [4,2], HasCompl(C2D4, ZG), IsNormal(C2D4, Mw) and IdGroup(Mw) = [4,2], IdGroup(Kw) = [4,2], Size(Intersection(Mw, Kw)), Size(Mw)*Size(Kw), cnt, wit, IdGroup(C2D4)]);
Z9 := [0..8];
P("split near choose-a-section", "Z/9 -> Z/3: 3g for g in {1,4,7}", List([1,4,7], g -> 3*g mod 9));
C42 := AbelianGroup(IsPermGroup, [4, 2]);
P("split near maximal-order", "Z/4 x Z/2: for each element u of order 2, [u in 2A, <u> has a complement]; the elements outside 2A = <(2,0)> are (0,1) and (2,1) (the lesson: <(1,0)> complements <(2,1)>)",
  List(Filtered(AsList(C42), u -> Order(u) = 2), u -> [u in Subgroup(C42, List(AsList(C42), x -> x^2)), HasCompl(C42, Group(u))]));
Z82 := Cartesian([0..7], [0..1]); add82 := function(x, y) return [(x[1] + y[1]) mod 8, (x[2] + y[2]) mod 2]; end;
ord82 := function(x) local k, y; k := 1; y := x; while y <> [0, 0] do y := add82(y, x); k := k + 1; od; return k; end;
U21 := Set(List([0..3], k -> [(2*k) mod 8, k mod 2]));
cos10 := Set(List(U21, u -> add82([1, 0], u)));
P("split near maximal-order", "Z/8 x Z/2, U = <(2,1)>: |U|; order of (1,0)+U in the quotient; lifts of (1,0)+U and their orders; U has a complement (cyclic of order 4 meeting U trivially, as the quotient is cyclic of order 4)",
  [Size(U21), First([1..8], k -> [k mod 8, 0] in U21), List(cos10, x -> [x, ord82(x)]),
   ForAny(Z82, g -> ord82(g) = 4 and Size(Intersection(U21, Set(List([0..3], k -> [(k*g[1]) mod 8, (k*g[2]) mod 2])))) = 1)]);
P("split near rule-out-by-orders", "Q8: orders outside centre", Set(List(Filtered(AsList(Q8), x -> not x in Centre(Q8)), Order)));
P("x.tech.split-with-a-section.01", "Z^2/<(6,4)>: 2(3,2) = (6,4); f(x,y) = 2x-3y: f(2,1), f(5,3), f(3,2); (5,3)-(2,1)",
  [2*[3,2] = [6,4], 2*2 - 3*1, 2*5 - 3*3, 2*3 - 3*2, [5,3] - [2,1]]);
F2_ := FreeGroup(2); A1 := F2_ / [Comm(F2_.1, F2_.2), F2_.1^6*F2_.2^4];
P("x.tech.split-with-a-section.01", "abelian invariants of Z^2/<(6,4)>", AbelianInvariants(A1));
P("x.tech.split-with-a-section.02", "groups of order 20: Sylow 5 normal and has a complement", List(AllSmallGroups(20), G -> IsNormal(G, SylowSubgroup(G, 5)) and HasCompl(G, SylowSubgroup(G, 5))));
P("x.tech.split-with-a-section.03", "U(16): 3^2, 7^2, 3*7 mod 16 and mod 8; abelian invariants", [3^2 mod 16, 7^2 mod 16, 21 mod 8, AbelianInvariants(Units(ZmodnZ(16)))]);
Dc := Image(IsomorphismPermGroup(Dic3)); isoD := IsomorphismPermGroup(Dic3); ad := Image(isoD, Dic3.1);
P("x.tech.split-with-a-section.05", "Dic3: complements of <a^2>, <a^3>, <a>", [HasCompl(Dc, Group(ad^2)), HasCompl(Dc, Group(ad^3)), HasCompl(Dc, Group(ad))]);
P("x.tech.split-with-a-section.06", "det [[1,3],[0,5]]; (1,3),(0,5) satisfy y = 3x mod 5; (x,y) = x(1,3) + ((y-3x)/5)(0,5) on a box", [DeterminantMat([[1,3],[0,5]]), ForAll([[1,3],[0,5]], v -> (v[2] - 3*v[1]) mod 5 = 0)]);
P("x.tech.split-with-a-section.07", "-I reduces to I mod 2; SL2(F2) has elements of order 2 (count)", [(-IdentityMat(2)) mod 2 = IdentityMat(2), Number(SL(2,2), M -> Order(M) = 2)]);
C44 := AbelianGroup(IsPermGroup, [4, 4]);
P("x.tech.split-with-a-section.09", "Z4xZ4: every cyclic order-4 subgroup complemented; some order-2 subgroup complemented",
  [ForAll(Filtered(AllSubgroups(C44), U -> Size(U) = 4 and IsCyclic(U)), U -> HasCompl(C44, U)), ForAny(Filtered(AllSubgroups(C44), U -> Size(U) = 2), U -> HasCompl(C44, U))]);
P("x.tech.split-with-a-section.10", "<(12),(123)> = S3", Group((1,2), (1,2,3)) = S3);
res := [];
for p in [2, 3, 5] do
  Hp := Group([[1,1,0],[0,1,0],[0,0,1]]*One(GF(p)), [[1,0,0],[0,1,1],[0,0,1]]*One(GF(p))); Zp := Centre(Hp);
  hom := NaturalHomomorphismByNormalSubgroup(Hp, Zp);
  Add(res, [p, Size(Hp), Size(Zp), AbelianInvariants(Image(hom)), HasCompl(Hp, Zp), ForAll(AsList(Image(hom)), q -> ForAny(PreImagesElm(hom, q), g -> Order(g) = Order(q)))]); od;
P("x.tech.split-with-a-section.12", "[p, |H|, |Z|, H/Z invariants, Z complemented, every element of H/Z lifts to its order]", res);
Am := [[0,-1],[1,-1]]; Bm := [[0,1],[1,0]]; H14 := Group(Am, Bm);
P("x.tech.split-with-a-section.14", "|<A,B>|; reduction mod 2 injective on it, image GL2(F2)",
  [Size(H14), Length(Set(List(AsList(H14), M -> M mod 2))), Size(Group(List([Am, Bm], M -> M*One(GF(2))))) = Size(GL(2,2))]);
res := [];
for n in [2..5] do
  # signed permutation matrices, taken over GF(3) (faithful: -1 <> 1 there) so that GAP can work with them
  dg := List(Tuples([1,-1], n), DiagonalMat);
  Kn := Group(List(Filtered(dg, D -> DeterminantMat(D) = 1), D -> D*One(GF(3))));
  # one lift of each generator of S_n (first diagonal entry sgn(sigma)), together with K, generates W_n^+
  Wn := ClosureGroup(Kn, List(GeneratorsOfGroup(SymmetricGroup(n)), sg -> DiagonalMat(Concatenation([SignPerm(sg)], List([2..n], i -> 1)))*PermutationMat(sg^-1, n)*One(GF(3))));
  isoW := IsomorphismPermGroup(Wn); Wp_ := Image(isoW); Kp := Image(isoW, Kn);
  ncompl := Sum(List(ComplementClassesRepresentatives(Wp_, Kp), H -> Index(Wp_, Normalizer(Wp_, H))));
  Add(res, [n, Size(Wn), Size(Kn), ncompl]); od;
P("x.tech.split-with-a-section.15", "[n, |W_n^+|, |K|, #complements of K = #homomorphic sections]", res);
TIME();

Print("\n##### use-the-smallest-prime-divisor.md\n");
SemiZ := function(m, t, n) local F, G; F := FreeGroup("a", "b");
  G := F / [F.1^m, F.2^n, F.2*F.1*F.2^-1*F.1^-t]; return Image(IsomorphismPermGroup(G)); end;
P("use-the-smallest-prime problem 1", "groups of order 105: #subgroups of order 35", List(AllSmallGroups(105), G -> Length(SubsOfOrder(G, 35))));
P("use-the-smallest-prime problem 2", "groups of order 1001: count; normal subgroups of order 7 central", [NrSmallGroups(1001), ForAll(AllSmallGroups(1001), G -> ForAll(Filtered(NormalSubgroups(G), N -> Size(N) = 7), N -> IsSubgroup(Centre(G), N)))]);
bad := 0;
for n in [2, 6..198] do for G in AllSmallGroups(n) do
  od_ := Filtered(AsList(G), x -> IsOddInt(Order(x)));
  if not (Length(od_) = n/2 and Size(Subgroup(G, od_)) = n/2) then bad := bad + 1; fi; od; od;
P("use-the-smallest-prime problem 3", "groups of order 2m, m odd, 2..198: failures of (odd-order elements form a subgroup of index 2)", bad);
r6 := Rn(6); s6 := Sn_(6); D6e := Group(r6, s6);
idx2 := G -> Filtered(AllSubgroups(G), U -> Index(G, U) = 2);
P("tech.use-the-smallest-prime-divisor.eg-index-two", "S4 index-2 = [A4]; D4 index-2 = lesson list; D6 = lesson list; Q8: count, all normal; A4 count",
  [idx2(S4) = [A4], Set(idx2(D4e)) = Set([Group(r4), Group(r4^2, s4), Group(r4^2, LP([r4, s4]))]), Set(idx2(D6e)) = Set([Group(r6), Group(r6^2, s6), Group(r6^2, LP([r6, s6]))]),
   Length(idx2(Q8)), ForAll(idx2(Q8), U -> IsNormal(Q8, U)), Length(idx2(A4))]);
S4C2 := DirectProduct(S4, Cy(2)); e1 := Embedding(S4C2, 1); e2 := Embedding(S4C2, 2);
D4C2s := ClosureGroup(Image(e1, Group((1,2,3,4), (1,3))), Image(e2, Cy(2)));
F20 := SemiZ(5, 2, 4);
P("tech.use-the-smallest-prime-divisor.eg-index-p", "gcd(|G|, l!) for 105/3, 385/5, 567/3, 48/3, 20/5; D4xC2 in S4xC2: index, normal; F20: #subgroups of order 4, any normal; F20 iso affine group",
  [List([[105,3],[385,5],[567,3],[48,3],[20,5]], x -> Gcd(x[1], Factorial(x[2]))), Index(S4C2, D4C2s), IsNormal(S4C2, D4C2s),
   Length(SubsOfOrder(F20, 4)), ForAny(SubsOfOrder(F20, 4), U -> IsNormal(F20, U)), IdGroup(F20) = [20, 3]]);
bad := [0, 0, 0];
for n in [2..63] do p := Factors(n)[1]; for G in AllSmallGroups(n) do
  if ForAny(MaximalSubgroupClassReps(G), M -> Index(G, M) = p and not IsNormal(G, M)) then bad[1] := bad[1] + 1; fi;
  if ForAny(NormalSubgroups(G), N -> Size(N) = p and not IsSubgroup(Centre(G), N)) then bad[2] := bad[2] + 1; fi;
  P_ := SylowSubgroup(G, p);
  if IsCyclic(P_) and not ForAny(NormalSubgroups(G), K -> Size(K) = n/Size(P_)) then bad[3] := bad[3] + 1; fi;
od; od;
P("use-the-smallest-prime sweeps", "groups of order 2..63: failures of index-p normal (use 1); normal of order p central (use 2); cyclic Sylow p => normal p-complement", bad);
first := fail;
for n in [2..200] do if not n in [128, 192] then for G in AllSmallGroups(n) do if first = fail then
  if ForAll(PrimeDivisors(n), q -> IsCyclic(SylowSubgroup(G, q))) and not IsSolvableGroup(G) then first := IdGroup(G); fi; fi; od; fi; od;
P("tech.use-the-smallest-prime-divisor.eg-all-sylow-cyclic-solvable", "groups of order 2..200 except 128, 192, with all Sylows cyclic but not solvable", first);
P("tech.use-the-smallest-prime-divisor.eg-central-and-cyclic-quotient", "S3: A3 normal, S3/A3 cyclic, S3 abelian; groups of order 2q (q odd prime <= 47) with normal order-2 subgroup are cyclic; D_q normal subgroups of order 2",
  [IsNormal(S3, AlternatingGroup(3)) and IsCyclic(S3/AlternatingGroup(3)), IsAbelian(S3),
   ForAll(Filtered([3..47], IsPrimeInt), q -> ForAll(AllSmallGroups(2*q), G -> not ForAny(NormalSubgroups(G), N -> Size(N) = 2) or IsCyclic(G))),
   List([3, 5, 7], q -> Number(NormalSubgroups(Dn(q)), N -> Size(N) = 2))]);
F21 := SemiZ(7, 2, 3); C5F21 := DirectProduct(Cy(5), F21);
P("tech.use-the-smallest-prime-divisor.eg-order-pqr", "order 30: [name, Sylow 5 normal, normal of order 15]; order 105: same with 7, 35; C5xF21: #subgroups of order 3",
  [List(AllSmallGroups(30), G -> [StructureDescription(G), IsNormal(G, SylowSubgroup(G, 5)), ForAny(NormalSubgroups(G), N -> Size(N) = 15)]),
   List(AllSmallGroups(105), G -> [StructureDescription(G), IsNormal(G, SylowSubgroup(G, 7)), ForAny(NormalSubgroups(G), N -> Size(N) = 35)]), Length(SubsOfOrder(C5F21, 3))]);
Dic5 := SemiZ(5, -1, 4); P20 := SylowSubgroup(F20, 2);
P("tech.use-the-smallest-prime-divisor.eg-cyclic-sylow-complement", "order 12 with cyclic Sylow 2 (names); order 20 with cyclic Sylow 2 (names); Dic5, F20 ids; F20: n_2, N(P) = C(P) = P",
  [List(Filtered(AllSmallGroups(12), G -> IsCyclic(SylowSubgroup(G, 2))), StructureDescription), List(Filtered(AllSmallGroups(20), G -> IsCyclic(SylowSubgroup(G, 2))), IdGroup),
   IdGroup(Dic5), IdGroup(F20), NrSyl(F20, 2), Normalizer(F20, P20) = P20 and Centralizer(F20, P20) = P20]);
first := fail;
for n in [1..12] do for G in AllSmallGroups(n) do for p in PrimeDivisors(n) do
  if first = fail and n mod p^2 = 0 and p = Factors(n)[1] and ForAny(AllSubgroups(G), U -> Index(G, U) = p^2 and not IsNormal(G, U)) then first := IdGroup(G); fi; od; od; od;
P("tech.use-the-smallest-prime-divisor.false-index-p-squared", "D4: <s> normal; lesson r s r^-1 = r^2 s; smallest witness; A4: core of <(123)>; gcd(8,24), gcd(12,24)",
  [IsNormal(D4e, Group(s4)), LP([r4, s4, r4^-1]) = LP([r4^2, s4]), first, Size(Core(A4, Group((1,2,3)))), Gcd(8, 24), Gcd(12, 24)]);
Z93 := SemiZ(9, 4, 3);
first := fail;
for n in [1..12] do for G in AllSmallGroups(n) do p := Factors(Maximum(n, 2))[1];
  if first = fail and ForAny(NormalSubgroups(G), N -> Size(N) = p^2 and not IsSubgroup(Centre(G), N)) then first := IdGroup(G); fi; od; od;
mul := function(x, y) return [(x[1] + 4^x[2]*y[1]) mod 9, (x[2] + y[2]) mod 3]; end;
inv := function(x) local y; y := First(Cartesian([0..8], [0..2]), z -> mul(x, z) = [0, 0]); return y; end;
P("tech.use-the-smallest-prime-divisor.false-normal-of-order-p-squared-central", "D4 <r> central?; smallest witness; Q8 <i> central?; Z9 x|_4 Z3: order, order of generator a, <a> normal, <a> central, (0,1)(1,0)(0,1)^-1; A4: V central?; |Aut C4|, |Aut V4|; image of A4 in Aut(V) order",
  [IsSubgroup(Centre(D4e), Group(r4)), first, ForAny(SubsOfOrder(Q8, 4), U -> IsSubgroup(Centre(Q8), U)), Size(Z93),
   Order(Z93.1), IsNormal(Z93, Group(Z93.1)), IsSubgroup(Centre(Z93), Group(Z93.1)), mul(mul([0,1], [1,0]), inv([0,1])), IsSubgroup(Centre(A4), VS4),
   Size(AutomorphismGroup(Cy(4))), Size(AutomorphismGroup(V4)), Index(A4, Centralizer(A4, VS4))]);
first := fail;
for n in [2..12] do p := Factors(n)[1]; for G in AllSmallGroups(n) do
  if first = fail and IsAbelian(SylowSubgroup(G, p)) and not ForAny(NormalSubgroups(G), K -> Size(K) = n/Size(SylowSubgroup(G, p))) then first := IdGroup(G); fi; od; od;
P("tech.use-the-smallest-prime-divisor.false-abelian-sylow-complement", "smallest group, abelian Sylow p (smallest p), no normal p-complement; A4 #order 3; S3 normal of order 2; |N(V)/C(V)| in A4",
  [first, Length(SubsOfOrder(A4, 3)), Number(NormalSubgroups(S3), N -> Size(N) = 2), Index(Normalizer(A4, VS4), Centralizer(A4, VS4))]);
P("smallest-prime near act-on-normal", "groups of order 105: normal N of order 3, 5, 7 central? (per group)",
  List(AllSmallGroups(105), G -> List([3, 5, 7], q -> ForAll(Filtered(NormalSubgroups(G), N -> Size(N) = q), N -> IsSubgroup(Centre(G), N)))));
P("smallest-prime near n-factorial", "S4 Sylow 2 normal; groups of order 15 all cyclic", [IsNormal(S4, SylowSubgroup(S4, 2)), ForAll(AllSmallGroups(15), IsCyclic)]);
res := [];
for n in [6, 27, 33, 48, 75] do Add(res, [n, ForAll(AllSmallGroups(n), G -> ForAll(MaximalSubgroupClassReps(G), M -> Index(G, M) <> 3 or IsNormal(G, M)))]); od;
P("x.tech.use-the-smallest-prime-divisor.01", "[n, every index-3 subgroup normal]; S3 lesson (13)(12)(13); D4xC2 index 3 in S4xC2, normal", [res, LP([(1,3), (1,2), (1,3)]), Index(S4C2, D4C2s), IsNormal(S4C2, D4C2s)]);
P("x.tech.use-the-smallest-prime-divisor.02", "groups of order 20: all subgroups of order 4 normal", List(AllSmallGroups(20), G -> ForAll(SubsOfOrder(G, 4), U -> IsNormal(G, U))));
r15 := Rn(15); s15 := Sn_(15); D15e := Group(r15, s15);
P("x.tech.use-the-smallest-prime-divisor.03", "(a) order 63: normal order 3 central; (b) D15: <r^5> normal, central",
  [ForAll(AllSmallGroups(63), G -> ForAll(Filtered(NormalSubgroups(G), N -> Size(N) = 3), N -> IsSubgroup(Centre(G), N))), IsNormal(D15e, Group(r15^5)), IsSubgroup(Centre(D15e), Group(r15^5))]);
P("x.tech.use-the-smallest-prime-divisor.04", "groups of order 12 with element of order 4 and no normal subgroup of order 3",
  Number(AllSmallGroups(12), G -> ForAny(AsList(G), x -> Order(x) = 4) and not ForAny(NormalSubgroups(G), N -> Size(N) = 3)));
bad := [0, 0, 0, 0];
for n in [1, 3..149] do for G in AllSmallGroups(n) do
  if ForAny(NormalSubgroups(G), N -> Size(N) = 5 and not IsSubgroup(Centre(G), N)) then bad[1] := bad[1] + 1; fi;
  if ForAny(List(ConjugacyClasses(G), Representative), x -> not IsOne(x) and IsConjugate(G, x, x^-1)) then bad[2] := bad[2] + 1; fi;
  if n <= 63 then for H in Filtered(MaximalSubgroupClassReps(G), M -> Index(G, M) = 3) do for K in AllSubgroups(G) do if not IsSubgroup(H, K) then
    if not (Size(H)*Size(K)/Size(Intersection(H, K)) = n and Index(K, Intersection(H, K)) = 3 and IsNormal(K, Intersection(H, K))) then bad[3] := bad[3] + 1; fi; fi; od; od; fi;
od; od;
for n in [2..48] do p := Factors(n)[1]; for G in AllSmallGroups(n) do for N in Filtered(NormalSubgroups(G), N -> Size(N) = p) do
  if not ForAll(ConjugacyClassSubgroups(G, SylowSubgroup(G, p)), S -> IsSubgroup(S, N)) then bad[4] := bad[4] + 1; fi; od; od; od;
P("x.tech.use-the-smallest-prime-divisor.05-09-10-11", "odd orders <150: Ex 5 failures, Ex 9 failures; odd orders <=63: Ex 10 failures (index-3 class reps only); orders <=48: Ex 11 failures", bad);
P("x.tech.use-the-smallest-prime-divisor.08", "#groups of order 255", NrSmallGroups(255));
P("x.tech.use-the-smallest-prime-divisor.12", "groups of order 210: normal subgroups of orders 105 and 35", List(AllSmallGroups(210), G -> [ForAny(NormalSubgroups(G), N -> Size(N) = 105), ForAny(NormalSubgroups(G), N -> Size(N) = 35)]));
P("x.tech.use-the-smallest-prime-divisor.13", "n with a nonabelian group of order n", Filtered([15, 21, 33, 35, 39, 51, 55, 57], n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G))));
P("x.tech.use-the-smallest-prime-divisor.06-07-15-16", "order 21: groups non-cyclic exist; 105: normal 35 and 7 in all; 45: all abelian; 36: none simple",
  [Number(AllSmallGroups(21), G -> not IsCyclic(G)), ForAll(AllSmallGroups(105), G -> ForAny(NormalSubgroups(G), N -> Size(N) = 35) and ForAny(NormalSubgroups(G), N -> Size(N) = 7)),
   ForAll(AllSmallGroups(45), IsAbelian), Number(AllSmallGroups(36), IsSimpleGroup)]);
TIME();
