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
