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
for n in [2..100] do for G in AllSmallGroups(n) do for p in PrimeDivisors(n) do
  O := Op(G, p);
  if O <> PCore(G, p) then bad := bad + 1; fi;
  # largest normal p-subgroup by brute force over normal subgroups
  if not ForAll(Filtered(NormalSubgroups(G), N -> IsPGroup(N) and (Size(N) = 1 or PrimePGroup(N) = p)), N -> IsSubgroup(O, N)) then bad := bad + 1; fi;
od; od; od;
P("define-the-smallest problem 3", "groups of order 2..100: failures of (intersection of Sylow p = O_p, contains every normal p-subgroup)", bad);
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
bad := 0; for n in [1..64] do for G in AllSmallGroups(n) do for k in [2,3] do
  Pk := Pn(G, k);
  if not ForAll(NormalSubgroups(G), N -> (Exponent(G/N) mod k = 0 and k mod Exponent(G/N) = 0 or k mod Exponent(G/N) = 0) = IsSubgroup(N, Pk)) then bad := bad + 1; fi;
od; od; od;
P("x.tech.define-the-smallest-such-object.08", "groups of order <=64, n=2,3: failures of (G/N has exponent | n iff N contains <g^n>)", bad);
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
