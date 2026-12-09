# actions.g -- CAS check of lessons/groups/actions/*.md with GAP 4.12.
# Run: timeout 900 gap -q actions.g < /dev/null
# Conventions (see README.md): lessons compose right to left, so the lesson
# product a b c is GAP's c*b*a; LP below does that.  For permutations, the
# lesson's g x g^-1 (right-to-left) is therefore GAP's g^-1*x*g = x^g, i.e.
# relabel the cycles of x by g.  (The README's row "g x g^-1 is x^(g^-1)" holds
# for products written in GAP's own order; combined with the reversal of
# composition it becomes x^g.)  D_n has order 2n: DihedralGroup(2*n).
SizeScreen([4000, 100]);;
LP := l -> Product(Reversed(l));
LConj := function(g, x) return LP([g, x, g^-1]); end;   # lesson g x g^-1 = GAP x^g
P := function(arg) local a; for a in arg do Print(a); od; Print("\n"); end;
OrdersHist := function(G) return Collected(List(Elements(G), Order)); end;
FixPts := function(g, n) return Filtered([1..n], i -> i^g = i); end;
P("\n===== 01-actions.md");
r := (1,2,3,4);; s := (2,4);;
P("grp.actions.pair-diagonals-and-turning-the-plane: r^2=", r^2, " r^2 s=", LP([r^2,s]),
  " r^3=", r^3, " rs=", LP([r,s]), " r^3 s=", LP([r^3,s]));
D := Group(r, s);; diags := [[1,3],[2,4]];;
hom := ActionHomomorphism(D, diags, OnSets);;
P("  |D|=", Size(D), " kernel on diagonals=", Elements(Kernel(hom)), " |image|=", Size(Image(hom)));
# dihedral on vertices: r^a s sends i -> 2-i+a ; fixed points of reflections
for n in [3..10] do
  r := PermList(Concatenation([2..n],[1]));
  s := PermList(List([1..n], i -> ((2-i-1) mod n)+1));
  ok := ForAll([0..n-1], a -> ForAll([1..n], i -> i^(LP([r^a,s])) = ((2-i+a-1) mod n)+1));
  Dn := Group(r,s);
  P("grp.actions.eg-dihedral-on-vertices n=", n, ": formula ", ok, " |image|=", Size(Dn),
    " (2n=", 2*n, ", n!=", Factorial(n), ") fixed-pt counts of reflections a=0..n-1: ",
    List([0..n-1], a -> Length(FixPts(LP([r^a,s]), n))),
    " rotations a>0 fixing a point: ", Number([1..n-1], a -> FixPts(r^a,n) <> []));
od;
g := (1,2);; h := (1,3);;
P("grp.actions.false-right-multiplication-is-a-left-action: gh=", LP([g,h]), " hg=", LP([h,g]));
W := Group((1,2),(3,4));;
P("grp.actions.false-kernel-is-some-stabiliser: stabs of 1..4 in W: ",
  List([1..4], i -> Elements(Stabilizer(W,i))), " kernel=", Elements(Intersection(List([1..4], i->Stabilizer(W,i)))));
# minimality claim: search all actions of groups of order <=4 on <=3 points, and order 4 on 4 points,
# plus S3 on 3 points, for kernel not equal to any stabiliser
KernNotStab := function(G, n)
  local hs, f, K, cnt;
  cnt := 0;
  for f in AllHomomorphisms(G, SymmetricGroup(n)) do
    K := Kernel(f);
    if not ForAny([1..n], i -> PreImage(f, Stabilizer(Image(f), i)) = K) then cnt := cnt+1; fi;
  od;
  return cnt;
end;
for m in [1..4] do for G in AllSmallGroups(m) do for n in [1..3] do
  if KernNotStab(G,n) > 0 then P("  WITNESS with |G|=", m, " n=", n, " ", StructureDescription(G)); fi;
od; od; od;
P("  witnesses among |G|<=4, n<=3: (none printed above means none found)");
P("  order 4 on 4 points: C4 ", KernNotStab(CyclicGroup(IsPermGroup,4),4), " V4 ", KernNotStab(Group((1,2),(3,4)),4),
  "; S3 on 3 points: ", KernNotStab(SymmetricGroup(3),3));
# Ex 2
S5 := SymmetricGroup(5);;
P("x.grp.actions.actions.02: #pi in S5 with pi^6=e: ", Number(S5, p -> IsOne(p^6)), " of order 6: ", Number(S5, p -> Order(p)=6),
  "; homs C6->S5: ", Length(AllHomomorphisms(CyclicGroup(6), S5)));
P("x.grp.actions.actions.03: Z(S3)=", Elements(Centre(SymmetricGroup(3))));
P("x.grp.actions.actions.05(c): element orders in S4: ", Set(List(SymmetricGroup(4), Order)), " 7 | 120? ", 120 mod 7 = 0);
R := PolynomialRing(Rationals, 4);; x := IndeterminatesOfPolynomialRing(R);;
f := x[1]*x[3]+x[2]*x[4];; S4 := SymmetricGroup(4);;
st := Stabilizer(S4, f, OnIndeterminates);;
P("x.grp.actions.actions.06: check OnIndeterminates convention: (1,2,3)*x1^2x2 -> ", OnIndeterminates(x[1]^2*x[2], (1,2,3)));
P("  stabiliser of x1x3+x2x4: order ", Size(st), " equals <(1234),(13)>: ", st = Group((1,2,3,4),(1,3)), " (12) image: ", OnIndeterminates(f,(1,2)));
f := x[1]+x[2]-x[3]-x[4];;
P("x.grp.actions.actions.07: stabiliser of x1+x2-x3-x4: ", Elements(Stabilizer(S4, f, OnIndeterminates)), " (13)(24)f = -f: ", OnIndeterminates(f,(1,3)(2,4)) = -f);
P("x.grp.actions.actions.08: min faithful degree C6,V4,D4,Q8: ",
  List([CyclicGroup(6), ElementaryAbelianGroup(4), DihedralGroup(8), QuaternionGroup(8)], MinimalFaithfulPermutationDegree));
spl := [[[1,2],[3,4]],[[1,3],[2,4]],[[1,4],[2,3]]];;
hom := ActionHomomorphism(S4, spl, OnSetsSets);;
P("x.grp.actions.actions.09: kernel=", Elements(Kernel(hom)), " |image|=", Size(Image(hom)),
  " (12) on splittings: ", Image(hom,(1,2)), " (123): ", Image(hom,(1,2,3)), " [action is right; lesson (123): P1->P3->P2->P1]");
P("  (123) sends P1 to P", Position(spl, OnSetsSets(spl[1],(1,2,3))), ", P3 to P", Position(spl, OnSetsSets(spl[3],(1,2,3))));
g := (1,2);; h := (1,3);;
P("x.grp.actions.actions.10: hg=", LP([h,g]), " gh=", LP([g,h]), " (hg)(3)=", 3^LP([h,g]), " (gh)(3)=", 3^LP([g,h]));
P("x.grp.actions.actions.11: order of (1234)(56) in A6: ", Order((1,2,3,4)(5,6)), " in A6: ", (1,2,3,4)(5,6) in AlternatingGroup(6));
P("x.grp.actions.actions.13: kernel of S4 on 2-subsets: ", Size(Kernel(ActionHomomorphism(S4, Combinations([1..4],2), OnSets))));
mu := function(n) local k; k := 1; while not ForAny(Partitions(k), p -> Lcm(p) = n) do k := k+1; od; return k; end;
P("x.grp.actions.actions.14: mu(2..12)=", List([2..12], mu));
P("  formula sum of prime powers agrees for n<=40: ", ForAll([2..40], n -> mu(n) = Sum(List(Collected(Factors(n)), q -> q[1]^q[2]))),
  "; mu(n)=n iff prime power for n<=40: ", ForAll([2..40], n -> (mu(n)=n) = IsPrimePowerInt(n)));
g := (1,2);; h := (1,3);;
P("x.grp.actions.actions.15(c): hgh^-1=", LConj(h,g), " Fix=", FixPts(LConj(h,g),3), " Fix(g)=", FixPts(g,3), " h(3)=", 3^h);
P("\n===== 02-orbit-stabiliser.md");
r := (1,2,3,4);; s := (2,4);;
els := [(), r, r^2, r^3, s, LP([r,s]), LP([r^2,s]), LP([r^3,s])];;
P("grp.actions.pair-square-vertices-and-two-subsets: elements=", els, " image of 1: ", List(els, g -> 1^g),
  " |group|=", Size(Group(els)));
S4 := SymmetricGroup(4);;
P("  S4 on 2-subsets: orbit of {1,2} size ", Length(Orbit(S4,[1,2],OnSets)), " stabiliser ", Elements(Stabilizer(S4,[1,2],OnSets)),
  "; #perms sending {1,2} to each Q: ", Collected(List(Elements(S4), g -> OnSets([1,2],g))));
# cube rotations
A := [[0,-1,0],[1,0,0],[0,0,1]];; B := [[1,0,0],[0,0,-1],[0,1,0]];;
Cube := Group(A,B);;
verts := Tuples([-1,1],3);; faces := Concatenation(IdentityMat(3), -IdentityMat(3));;
edges := Filtered(Combinations(verts,2), e -> Number([1..3], i -> e[1][i]<>e[2][i]) = 1);;
# GAP needs a right action: act(act(x,g),h) = act(x,g*h).  Matrices act on row vectors
# by v*M; for the (orthogonal) cube group this is the left action of M^-1 = M^T, so
# orbits and stabilisers are the same sets as for the lesson's column action Mv.
OnRow := function(v, M) return v*M; end;
OnEdge := function(e, M) return Set(List(e, v -> v*M)); end;
P("grp.actions.eg-cube-rotations: |G|=", Size(Cube), " all det 1: ", ForAll(Cube, M -> DeterminantMat(M)=1),
  " faces orbit ", Length(Orbit(Cube,[0,0,1],OnRow)), " stab ", Size(Stabilizer(Cube,[0,0,1],OnRow)),
  "; vertices orbit ", Length(Orbit(Cube,[1,1,1],OnRow)), " stab ", Size(Stabilizer(Cube,[1,1,1],OnRow)),
  "; #edges ", Length(edges), " edge orbit ", Length(Orbit(Cube,Set([[1,1,1],[1,1,-1]]),OnEdge)), " stab ", Size(Stabilizer(Cube,Set([[1,1,1],[1,1,-1]]),OnEdge)));
P("  (a,b,c)->(c,a,b) in G: ", [[0,0,1],[1,0,0],[0,1,0]] in Cube, "; (a,b,c)->(b,a,-c) in G: ", [[0,1,0],[1,0,0],[0,0,-1]] in Cube);
# 3x3 grid, cells (i,j) with i,j in -1..1, quarter turn (i,j)->(-j,i)
cells := Tuples([-1,0,1],2);; q := PermList(List(cells, c -> Position(cells, [-c[2],c[1]])));;
P("grp.actions.eg-grid-under-quarter-turns: orbit sizes ", List(Orbits(Group(q),[1..9]), Length));
P("grp.actions.eg-conjugation-in-s4: class of (12) size ", Size(ConjugacyClass(S4,(1,2))), " centraliser ", Elements(Centralizer(S4,(1,2))));
S3 := SymmetricGroup(3);;
P("grp.actions.false-same-orbit-same-stabiliser: Stab(1)=", Elements(Stabilizer(S3,1)), " Stab(2)=", Elements(Stabilizer(S3,2)),
  "; all groups of order <6 abelian: ", ForAll([1..5], n -> ForAll(AllSmallGroups(n), IsAbelian)));
M := Monoid(Transformation([2,2,2]), Transformation([3,3,3]));;
P("grp.actions.false-monoid-orbit-stabiliser: |M|=", Size(M), " orbit of q(=2): ", Set(List(M, m -> 2^m)),
  " #elements fixing q: ", Number(M, m -> 2^m = 2));
P("x.grp.actions.orbit-stabiliser.01: orbit of (1,2) size ", Length(Orbit(S4,[1,2],OnTuples)), " stab ", Elements(Stabilizer(S4,[1,2],OnTuples)));
# hexagon: vertices 1..6, D6 of order 12
r := (1,2,3,4,5,6);; s := (2,6)(3,5);; D6 := Group(r,s);;
diag := [[1,4],[2,5],[3,6]];; tri := [[1,3,5],[2,4,6]];;
P("x.grp.actions.orbit-stabiliser.02: |D6|=", Size(D6), " (a) orbit ", Length(Orbit(D6,1)), " stab ", Elements(Stabilizer(D6,1)),
  " (b) orbit ", Length(Orbit(D6,[1,4],OnSets)), " stab ", Elements(Stabilizer(D6,[1,4],OnSets)),
  " (c) orbit ", Length(Orbit(D6,[1,3,5],OnSets)), " stab ", Elements(Stabilizer(D6,[1,3,5],OnSets)));
# dodecahedron: rotation group A5; faces <-> cosets of C5, vertices <-> cosets of C3
A5 := AlternatingGroup(5);;
P("x.grp.actions.orbit-stabiliser.03: 12*5=", 12*5, "; A5 has subgroups of order 3 of index ", 60/3, "; (geometric part not CAS-checked)");
fp := function(n) local cnt, p; cnt := 0;
  for p in SymmetricGroup(n) do if IsOne(p^15) and ForAll([1..n], i -> i^p <> i) then cnt := cnt+1; fi; od; return cnt; end;
P("x.grp.actions.orbit-stabiliser.04: groups of order 15: ", NrSmallGroups(15),
  "; #pi in S7 with pi^15=1 and no fixed point: ", fp(7), "; in S8: ", fp(8), " order of (123)(45678): ", Order((1,2,3)(4,5,6,7,8)));
P("x.grp.actions.orbit-stabiliser.05: |S3.1|=", Length(Orbit(S3,1)), " |H.1|=", Length(Orbit(Group((1,2)),1)));
g := (1,2)(3,4,5);;
P("x.grp.actions.orbit-stabiliser.06: order ", Order(g), " orbits on 1..6: ", Orbits(Group(g),[1..6]),
  "; smallest order with subgroups of index 2 and 3: ",
  First([1..12], n -> ForAny(AllSmallGroups(n), G -> ForAny(ConjugacyClassesSubgroups(G), c -> Index(G,Representative(c))=2)
                                                  and ForAny(ConjugacyClassesSubgroups(G), c -> Index(G,Representative(c))=3))));
P("  S3 on 3 points + cosets of A3 (by multiplication) + fixed point: orbit sizes ", [Length(Orbit(S3,1)), Length(Orbit(S3, RightCoset(AlternatingGroup(3),()), OnRight)), 1]);
P("x.grp.actions.orbit-stabiliser.10: Stab(1),Stab(2) in S3: ", Elements(Stabilizer(S3,1)), Elements(Stabilizer(S3,2)));
S5 := SymmetricGroup(5);; C := Centralizer(S5, (1,2)(3,4));;
P("x.grp.actions.orbit-stabiliser.13: |C|=", Size(C), " equals <(12),(34),(13)(24)>: ", C = Group((1,2),(3,4),(1,3)(2,4)),
  " class size ", Size(ConjugacyClass(S5,(1,2)(3,4))));
for p in [2,3,5,7] do
  G := GL(2,p);; e1 := [1,0]*One(GF(p));;
  P("x.grp.actions.orbit-stabiliser.14 p=", p, ": orbit of e1 ", Length(Orbit(G,e1,OnRight)),
    " (p^2-1=", p^2-1, ") stab ", Size(Stabilizer(G,e1,OnRight)), " (p(p-1)=", p*(p-1), ") |GL2|=", Size(G),
    " formula ", (p^2-1)*(p^2-p));
od;
P("  |GL_n(p)| formula n<=4, p in 2,3,5: ", ForAll([1..4], n -> ForAll([2,3,5], p -> Size(GL(n,p)) = Product([0..n-1], j -> p^n-p^j))),
  "; p-part of |GL_n(p)| = p^(n(n-1)/2) for n<=4, p in 2,3,5: ",
  ForAll([1..4], n -> ForAll([2,3,5], p -> PValuation(Size(GL(n,p)),p) = n*(n-1)/2)));
res := [];
for n in [1..100] do for i in [1..NrSmallGroups(n)] do
  k := NrConjugacyClasses(SmallGroup(n,i)); if k <= 3 then Add(res, [n,i,k]); fi; od; od;
P("x.grp.actions.orbit-stabiliser.16: groups of order <=100 with <=3 classes [n,i,#classes]: ", res);
P("\n===== 03-transitive-and-regular.md");
r := (1,2,3,4);; s := (2,4);; D4 := Group(r,s);;
a := LP([r,s]);; b := r^2;; c := LP([r^3,s]);;
C4 := Group(r);; V := Group(a,b);;
Carry := function(G, x, y) return Filtered(Elements(G), g -> x^g = y); end;
P("grp.actions.pair-rotations-and-four-group: a,b,c=", [a,b,c], " ab=", LP([a,b]),
  " C4 table row 2: ", List([1..4], y -> List(Carry(C4,2,y), g -> Filtered([0..3], k -> r^k = g)[1])),
  " V table: ", List([1..4], x -> List([1..4], y -> Position([(),a,b,c], Carry(V,x,y)[1]))), " (1=e,2=a,3=b,4=c)",
  " regular: ", IsRegular(C4,[1..4]), IsRegular(V,[1..4]), " C4~V: ", IdGroup(C4)=IdGroup(V));
P("grp.actions.eg-six-questions-about-one-action: G1..G4=", List([1..4], i -> Elements(Stabilizer(D4,i))),
  " r^2 s=", LP([r^2,s]), " r s r^-1=", LConj(r,s), " = G2 gen: ", LConj(r,s) in Stabilizer(D4,2));
S3 := SymmetricGroup(3);;
P("grp.actions.eg-left-regular-action: S3 on itself, #fixed points of non-identity elements: ",
  List(Filtered(Elements(S3), g -> not IsOne(g)), g -> Number(Elements(S3), x -> g*x = x)));
P("grp.actions.eg-pairs-of-corners: D4 orbits on 2-sets: ", Orbits(D4, Combinations([1..4],2), OnSets),
  " stab{1,2}=", Elements(Stabilizer(D4,[1,2],OnSets)), " stab{1,3}=", Elements(Stabilizer(D4,[1,3],OnSets)),
  "; <r^2> orbits: ", Orbits(Group(r^2), Combinations([1..4],2), OnSets));
# smallest witnesses: faithful transitive non-regular = core-free nontrivial subgroup
FTnotReg := function(G) return ForAny(List(ConjugacyClassesSubgroups(G), Representative), H -> Size(H) > 1 and Size(Core(G,H)) = 1); end;
P("grp.actions.false-faithful-transitive-is-regular: S3 G1=", Elements(Stabilizer(S3,1)),
  " smallest order of a group with a faithful transitive non-regular action: ", First([1..20], n -> ForAny(AllSmallGroups(n), FTnotReg)),
  "; D4 on corners not regular: ", not IsRegular(D4,[1..4]));
P("grp.actions.false-normal-subgroup-of-transitive-is-transitive: <r^2> orbits ", Orbits(Group(r^2),[1..4]),
  "; A5 left-regular imprimitive: ", not IsPrimitive(Action(AlternatingGroup(5), Elements(AlternatingGroup(5)), OnLeftInverse)));
# minimality for false-equal-sizes-means-regular: subgroups H of S_n with |H|=n, non-transitive
for n in [1..4] do
  bad := Filtered(List(ConjugacyClassesSubgroups(SymmetricGroup(n)), Representative), H -> Size(H)=n and not IsTransitive(H,[1..n]));
  P("grp.actions.false-equal-sizes-means-regular n=", n, ": non-transitive subgroups of S_n of order n (classes): ",
    List(bad, H -> [StructureDescription(H), Size(ConjugacyClassSubgroups(SymmetricGroup(n),H)), Orbits(H,[1..n])]));
od;
H := Group((1,2),(3,4));;
P("  witness orbits ", Orbits(H,[1..4]), " (34) fixes 1: ", 1^(3,4)=1);
P("grp.actions.false-subgroup-orbits-equal-size: orbits of <(12)> ", Orbits(Group((1,2)),[1..3]),
  " (13) carries {1,2} to ", OnSets([1,2],(1,3)), " conj subgroup ", Elements(Group(LConj((1,3),(1,2)))));
P("x.grp.actions.transitive-and-regular.01: (a) ", Orbits(Group(r^2),[1..4]), " (b) ", Orbits(Group(s),[1..4]),
  " (c) ", Orbits(Group(LP([r,s])),[1..4]), " (d) ", Orbits(Group(()),[1..4]),
  " (e) transitive subgroups: ", List(Filtered(AllSubgroups(D4), K -> IsTransitive(K,[1..4])), K -> [Size(K), K = C4, K = V, K = D4]));
Reps := function(n, parts) return Filtered(Cartesian(List(parts, p -> [0..QuoInt(n,p)])), t -> t*parts = n); end;
P("x.grp.actions.transitive-and-regular.05: (a) solutions 39=5a+11b: ", Reps(39,[5,11]),
  " (b) order of g: ", Order((1,2,3,4,5)(6,7,8,9,10,11,12)(13,14,15,16,17,18,19)), " (c) 19=5a+7b: ", Reps(19,[5,7]),
  "; groups of order 55, 35: ", NrSmallGroups(55), ",", NrSmallGroups(35));
P("x.grp.actions.transitive-and-regular.07: <(12)(34)> free on 4 points: ", ForAll([1..4], i -> i^((1,2)(3,4)) <> i));
subs := Combinations([1..4]);;
orb := Orbits(D4, subs, OnSets);;
P("x.grp.actions.transitive-and-regular.09: orbits ", List(orb, o -> [o[1], Length(o)]),
  " stabs {1}:", Elements(Stabilizer(D4,[1],OnSets)), " {2,3,4}:", Elements(Stabilizer(D4,[2,3,4],OnSets)),
  " {1,2}:", Elements(Stabilizer(D4,[1,2],OnSets)), " {1,3}:", Elements(Stabilizer(D4,[1,3],OnSets)));
# cube vertex-edge pairs
VE := Concatenation(List(verts, v -> List(Filtered(edges, e -> v in e), e -> [v, e])));;
OnVE := function(ve, M) return [ve[1]*M, OnEdge(ve[2], M)]; end;
P("x.grp.actions.transitive-and-regular.12: #pairs ", Length(VE), " orbit size ", Length(Orbit(Cube, VE[1], OnVE)),
  " stab ", Size(Stabilizer(Cube, VE[1], OnVE)));
# Ex 17: sums of indices of proper subgroups, for all groups of order pq <= 100
res := [];
for n in Filtered([6..100], m -> Length(Factors(m)) = 2 and Length(Set(Factors(m))) = 2) do
  pp := Factors(n)[1]; qq := Factors(n)[2];
  for G in AllSmallGroups(n) do
    idx := Set(List(Filtered(List(ConjugacyClassesSubgroups(G), Representative), K -> Size(K) < n), K -> Index(G,K)));
    forced := Filtered([1..n], m -> Reps(m, idx) = []);
    Add(res, [n, IdGroup(G)[2], Maximum(forced) = pp*qq-pp-qq, Length(forced) = (pp-1)*(qq-1)/2]);
  od;
od;
P("x.grp.actions.transitive-and-regular.17: [n,id,largest forced = pq-p-q, #forced=(p-1)(q-1)/2] for all |G|=pq<=100: all true: ",
  ForAll(res, x -> x[3] and x[4]), " (", Length(res), " groups)");
P("  forced n for 15: ", Filtered([1..15], m -> Reps(m,[3,5]) = []), " largest for 35,55: ",
  Maximum(Filtered([1..35], m -> Reps(m,[5,7]) = [])), ",", Maximum(Filtered([1..55], m -> Reps(m,[5,11]) = [])));
P("  A4 has a subgroup of index 2: ", ForAny(AllSubgroups(AlternatingGroup(4)), K -> Size(K) = 6),
  "; indices of proper subgroups over groups of order 12: ", Set(Concatenation(List(AllSmallGroups(12), G -> List(Filtered(AllSubgroups(G), K -> Size(K) < 12), K -> Index(G,K))))));
P("\n===== 04-actions-on-cosets.md");
S3 := SymmetricGroup(3);; H := Group((1,2));;
LeftCos := function(G, H) return Set(List(Elements(G), a -> Set(List(Elements(H), h -> LP([a,h]))))); end;
P("grp.actions.pair-cosets-of-s3-and-d4: (13)(12)=", LP([(1,3),(1,2)]), " (23)(12)=", LP([(2,3),(1,2)]),
  " left cosets of <(12)>: ", LeftCos(S3,H), " images of 3 per coset: ", List(LeftCos(S3,H), C -> Set(List(C, a -> 3^a))));
# lesson left action g.aH = gaH, as a GAP permutation action on coset sets
# The lesson's left multiplication g.aH = gaH, with the lesson's right-to-left product,
# is a GAP right action: act(act(C,g),h) = h g C (lesson) = act(C, GAP g*h).
OnLeftCos := function(C, g) return Set(List(C, a -> LP([g, a]))); end;
r := (1,2,3,4);; s := (2,4);; D4 := Group(r,s);;
ZZ := Group(r^2);;
kerOf := function(G, L) local cos; cos := LeftCos(G,L); return Elements(Kernel(ActionHomomorphism(G, cos, OnLeftCos))); end;
P("  D4: kernel on cosets of <s>: ", kerOf(D4, Group(s)), " on cosets of <r^2>: ", kerOf(D4, ZZ),
  " r<s>r^-1=", Elements(Group(LConj(r,s))), " = <r^2 s>: ", Group(LConj(r,s)) = Group(LP([r^2,s])),
  "; squares of D4 in ZZ: ", ForAll(D4, g -> g^2 in ZZ));
cl := ConjugacyClassesSubgroups(S3);;
P("grp.actions.eg-transitive-actions-of-s3: classes of subgroups: ", List(cl, c -> [Size(Representative(c)), Size(c), Index(S3,Representative(c)), Size(Core(S3,Representative(c)))]),
  " [order, #conjugates, #points, |kernel|]");
# cube
diagsC := Set(List(verts, v -> Set([v,-v])));; axes := Set(List(faces, v -> Set([v,-v])));;
OnPairSet := function(e, M) return Set(List(e, v -> v*M)); end;
StabV := Stabilizer(Cube, [1,1,1], OnRow);; StabD := Stabilizer(Cube, Set([[1,1,1],[-1,-1,-1]]), OnPairSet);;
StabF := Stabilizer(Cube, [0,0,1], OnRow);; StabE := Stabilizer(Cube, Set([[1,1,1],[1,1,-1]]), OnEdge);;
P("grp.actions.eg-cube-and-its-coset-spaces: #diagonals ", Length(diagsC), " #axes ", Length(axes),
  " stab orders face,vertex,edge,diag,axis: ", [Size(StabF), Size(StabV), Size(StabE), Size(StabD), Size(Stabilizer(Cube, axes[1], OnPairSet))],
  "; diagonals fixed by V: ", Number(diagsC, d -> ForAll(StabV, M -> OnPairSet(d,M) = d)),
  "; N_G(V)=D: ", Normalizer(Cube, StabV) = StabD, " |N_G(V)|=", Size(Normalizer(Cube,StabV)),
  "; V in a conjugate of F: ", ForAny(Cube, g -> IsSubset(StabF^g, StabV)), " F in conj of D: ", ForAny(Cube, g -> IsSubset(StabD^g, StabF)),
  " V in conj of E: ", ForAny(Cube, g -> IsSubset(StabE^g, StabV)),
  "; kernel on axes order ", Size(Kernel(ActionHomomorphism(Cube, axes, OnPairSet))));
P("grp.actions.eg-conjugacy-class-as-coset-space: C_S3((12))=", Elements(Centralizer(S3,(1,2))), " N_S3(<(12)>)=", Elements(Normalizer(S3,H)));
for p in [2,3,5] do
  G := GL(2,p);; lines := Set(List(Filtered(Elements(GF(p)^2), v -> not IsZero(v)), v -> NormedRowVector(v)));;
  OnLine := function(v, M) return NormedRowVector(v*M); end;  # row action; stabiliser of <e1> is then lower triangular, same order
  hom := ActionHomomorphism(G, lines, OnLine);;
  P("grp.actions.eg-lines-in-the-plane p=", p, ": #lines ", Length(lines), " transitive ", IsTransitive(Image(hom), [1..Length(lines)]),
    " |B|=", Size(Stabilizer(G, NormedRowVector([1,0]*One(GF(p))), OnLine)), " (p-1)^2 p=", (p-1)^2*p,
    " |kernel|=", Size(Kernel(hom)), " kernel scalar: ", ForAll(Kernel(hom), M -> M = M[1][1]*One(G)),
    " image: ", StructureDescription(Image(hom)));
od;
P("grp.actions.false-kernel-of-coset-action-is-h: kernel ", kerOf(S3,H));
RightCos := function(H, a) return Set(List(Elements(H), h -> LP([h,a]))); end;
P("grp.actions.false-left-multiplication-on-right-cosets: (12)(13)=", LP([(1,2),(1,3)]), " H(13)=", RightCos(H,(1,3)),
  " (13)(12)=", LP([(1,3),(1,2)]), " H(123)=", RightCos(H,(1,2,3)));
V4 := Group((1,2)(3,4),(1,3)(2,4));; aa := (1,2)(3,4);; bb := (1,3)(2,4);; cc := (1,4)(2,3);;
P("grp.actions.false-isomorphic-stabilisers-isomorphic-actions: kernels ", kerOf(V4, Group(aa)), kerOf(V4, Group(bb)));
# X = V4/<a> + V4/<b> + V4/<c>; Y = V4/1 + 2 V4/V4 ; fixed-point counts via marks
Fix := function(G, L, g) return Number(LeftCos(G,L), C -> OnLeftCos(C,g) = C); end;
FixX := g -> Fix(V4,Group(aa),g)+Fix(V4,Group(bb),g)+Fix(V4,Group(cc),g);;
FixY := g -> Fix(V4,Group(()),g)+2*Fix(V4,V4,g);;
P("grp.actions.false-equal-fixed-point-counts-isomorphic: X counts ", List([(),aa,bb,cc], FixX), " Y counts ", List([(),aa,bb,cc], FixY),
  "; |X^V4| = ", Number(Concatenation(LeftCos(V4,Group(aa)),LeftCos(V4,Group(bb)),LeftCos(V4,Group(cc))), C -> ForAll(V4, g -> OnLeftCos(C,g)=C)),
  " |Y^V4| = 2");
P("grp.actions.false-transitive-action-of-every-divisor-size: subgroup orders of A4: ", Set(List(AllSubgroups(AlternatingGroup(4)), Size)));
S4 := SymmetricGroup(4);; G4 := Stabilizer(S4,4);; Hk := Group((1,2),(3,4));; Kl := Group((1,2)(3,4),(1,3)(2,4));;
P("grp.actions.false-large-subgroup-is-transitive: |H||G4|=", Size(Hk)*Size(G4), " H orbits ", Orbits(Hk,[1..4]),
  " |H G4|=", Size(Hk)*Size(G4)/Size(Intersection(Hk,G4)), " H cap G4=", Elements(Intersection(Hk,G4)),
  "; Klein: cap G4 ", Size(Intersection(Kl,G4)), " transitive ", IsTransitive(Kl,[1..4]), " normal ", IsNormal(S4,Kl));
Q8 := QuaternionGroup(8);;
P("x.grp.actions.actions-on-cosets.01: #subgroups ", Length(AllSubgroups(Q8)), " all normal ", ForAll(AllSubgroups(Q8), L -> IsNormal(Q8,L)),
  " [index, |core|]: ", List(AllSubgroups(Q8), L -> [Index(Q8,L), Size(Core(Q8,L))]), " #classes ", Length(ConjugacyClassesSubgroups(Q8)),
  " Q8/ZZ ", StructureDescription(Q8/Centre(Q8)));
P("x.grp.actions.actions-on-cosets.02(b): (12)(13)=", LP([(1,2),(1,3)]), " (12).(13)H=", OnLeftCos(Set(List(Elements(H), h -> LP([(1,3),h]))), (1,2) ),
  "", " (23)H=", Set(List(Elements(H), h -> LP([(2,3),h]))));
cl := ConjugacyClassesSubgroups(D4);;
P("x.grp.actions.actions-on-cosets.04: #subgroups ", Length(AllSubgroups(D4)), " #classes ", Length(cl),
  " #points per class ", List(cl, c -> Index(D4,Representative(c))), " faithful (core-free) classes: ",
  List(Filtered(cl, c -> Size(Core(D4,Representative(c))) = 1), c -> [Index(D4,Representative(c)), Elements(Representative(c))]),
  " <rs> = stabiliser of side {1,2}: ", Group(LP([r,s])) = Stabilizer(D4,[1,2],OnSets));
P("x.grp.actions.actions-on-cosets.05: witness (12)(13)=", LP([(1,2),(1,3)]), " and (132)H=(23)H: ", Set(List(Elements(H), h -> LP([(1,3,2),h]))) = Set(List(Elements(H), h -> LP([(2,3),h]))));
dc := DoubleCosets(S3, H, H);;
P("x.grp.actions.actions-on-cosets.07: H-orbits on S3/H: ", List(Orbits(H, LeftCos(S3,H), OnLeftCos), Length),
  " double coset sizes ", List(dc, Size), " elements ", List(dc, d -> Elements(d)));
P("x.grp.actions.actions-on-cosets.09: <s>,<rs> conjugate in D4: ", IsConjugate(D4, Group(s), Group(LP([r,s]))),
  " s on sides: ", List([[1,2],[2,3],[3,4],[1,4]], e -> OnSets(e,s)));
OnlyRegular := G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), L -> Size(L) = 1 or Size(Core(G,L)) > 1);
P("  (c) non-abelian groups of order <=32 whose only faithful transitive action is regular: ",
  Filtered(Concatenation(List([1..32], n -> List(Filtered(AllSmallGroups(n), G -> not IsAbelian(G)), IdGroup))), id -> OnlyRegular(SmallGroup(id))));
AutCount := function(G, Xs, act) local im; im := Image(ActionHomomorphism(G, Xs, act)); return Size(Centralizer(SymmetricGroup(Length(Xs)), im)); end;
P("x.grp.actions.actions-on-cosets.10: centraliser in Sym(X) of image: (a) ", AutCount(S3, Elements(S3), OnLeftInverse),
  " (b) ", AutCount(S3, [1,2,3], OnPoints), " (c) ", AutCount(D4, LeftCos(D4,ZZ), OnLeftCos), " (d) ", AutCount(D4, [1..4], OnPoints),
  " centraliser of D4 in S4: ", Elements(Centralizer(S4, D4)), "; [N:L]: ", [6, Index(Normalizer(S3,H),H), Index(Normalizer(D4,ZZ),ZZ), Index(Normalizer(D4,Group(s)),Group(s))],
  " N(<s>)=", Elements(Normalizer(D4,Group(s))));
ok := true;
for p in [2,3,5] do for n in [0..12] do
  k := Number(ConjugacyClasses(SymmetricGroup(Maximum(n,1))), c -> IsOne(Representative(c)^p)); if n = 0 then k := 1; fi;
  if k <> QuoInt(n,p)+1 then ok := false; P("  mismatch p=",p," n=",n," ",k); fi; od; od;
P("x.grp.actions.actions-on-cosets.11: classes of x in S7 with x^3=1: ", Number(ConjugacyClasses(SymmetricGroup(7)), c -> IsOne(Representative(c)^3)),
  "; floor(n/p)+1 for p in 2,3,5, n<=12: ", ok);
trans := Filtered(AllSubgroups(S4), K -> Size(K)*Size(G4)/Size(Intersection(K,G4)) = 24);;
P("x.grp.actions.actions-on-cosets.14: #H with HK=S4: ", Length(trans), " orders ", Collected(List(trans, Size)),
  " cyclic of order 4: ", Number(trans, K -> Size(K)=4 and IsCyclic(K)), " #subgroups of order 4: ", Number(AllSubgroups(S4), K -> Size(K)=4));
HomClasses := function(G, n) local Sn, gens, ims; Sn := SymmetricGroup(n); gens := GeneratorsOfGroup(G);
  ims := List(AllHomomorphisms(G, Sn), f -> List(gens, x -> Image(f,x)));
  return Length(Orbits(Sn, ims, OnTuples)); end;
P("x.grp.actions.actions-on-cosets.15: homs S3->S3 up to conj: ", HomClasses(S3,3), " S3->S6: ", HomClasses(S3,6));
subs := [Group(()), H, AlternatingGroup(3), S3];;
P("x.grp.actions.actions-on-cosets.18: table rows L, cols K: ", List(subs, L -> List(subs, K -> Number(LeftCos(S3,K), C -> ForAll(L, g -> OnLeftCos(C,g) = C)))));
FixS3 := function(mult, g) return Sum([1..4], i -> mult[i]*Fix(S3, subs[i], g)); end;
P("  (d) X=2 S3/C2 + S3/C3, Y = S3/1 + 2 S3/S3: counts for e,(12),(123): ", List([(),(1,2),(1,2,3)], g -> FixS3([0,2,1,0],g)),
  List([(),(1,2),(1,2,3)], g -> FixS3([1,0,0,2],g)));
P("\n===== 05-n-factorial.md");
A4 := AlternatingGroup(4);; V := Group((1,2)(3,4),(1,3)(2,4));;
P("grp.actions.pair-twelve-elements-on-three-cosets: A4 on cosets of V: kernel order ", Size(Core(A4,V)), " image order ",
  Size(Image(ActionHomomorphism(A4, LeftCos(A4,V), OnLeftCos))));
r := (1,2,3,4,5,6);; s := (2,6)(3,5);; D6 := Group(r,s);;
P("  D6 check sr = r^-1 s: ", LP([s,r]) = LP([r^-1,s]));
K := Group(r^3, s);; cosK := [LeftCos(D6,K)[1]];;
cK := Set(List(Elements(K), k -> k));; crK := Set(List(Elements(K), k -> LP([r,k])));; cr2K := Set(List(Elements(K), k -> LP([r^2,k])));;
cos := [cK, crK, cr2K];;
LAct := function(g, C) return Set(List(C, a -> LP([g,a]))); end;
nm := function(i) local a; if i < 6 or i = 6 then return Concatenation("r^", String(i)); fi; end;
P("  table: ", List([0..5], a -> [Concatenation("r^",String(a)), List(cos, C -> Position(cos, LAct(r^a, C)))]),
  List([0..5], a -> [Concatenation("r^",String(a),"s"), List(cos, C -> Position(cos, LAct(LP([r^a,s]), C)))]), " (images of [K,rK,r^2K] as positions)");
P("  core(K)=", Elements(Core(D6,K)), " = <r^3>: ", Core(D6,K) = Group(r^3), " rKr^-1 = {e,r^3,r^2 s,r^5 s}: ",
  Set(List(Elements(K), k -> LConj(r,k))) = Set([(), r^3, LP([r^2,s]), LP([r^5,s])]),
  " r^2Kr^-2 = {e,r^3,r^4 s,rs}: ", Set(List(Elements(K), k -> LConj(r^2,k))) = Set([(), r^3, LP([r^4,s]), LP([r,s])]),
  " |image| ", Size(Image(ActionHomomorphism(D6, cos, OnLeftCos))));
S4 := SymmetricGroup(4);; H := Group((1,2,3,4),(1,3));;
P("grp.actions.eg-s4-on-cosets-of-d4: H=", Elements(H), " core=", Elements(Core(S4,H)), " (12)(1234)(12)^-1=", LConj((1,2),(1,2,3,4)),
  " in H: ", LConj((1,2),(1,2,3,4)) in H, " S4/core: ", StructureDescription(S4/Core(S4,H)));
res := List(AllSmallGroups(140), G -> List(Filtered(AllSubgroups(G), L -> Size(L) = 35), L -> IsNormal(G,L)));;
D70 := DihedralGroup(IsPermGroup, 140);;
P("grp.actions.eg-normal-by-core-arithmetic: groups of order 140: ", Length(res), "; normality of subgroups of order 35: ", res,
  "; D70 has subgroup of order 35: ", ForAny(AllSubgroups(D70), L -> Size(L)=35), "; S3 <(12)> core ", Size(Core(SymmetricGroup(3),Group((1,2)))));
P("grp.actions.eg-bounds-and-hypotheses: core of stabiliser of n in S_n, n=2..7: ", List([2..7], n -> Size(Core(SymmetricGroup(n), Stabilizer(SymmetricGroup(n),n)))));
S3 := SymmetricGroup(3);;
P("grp.actions.false-prime-index-is-normal: (13)<(12)>(13)^-1=", Elements(Group(LConj((1,3),(1,2)))));
NoConverseLagrange := G -> ForAny(DivisorsInt(Size(G)), d -> not ForAny(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = d));
P("grp.actions.false-smallest-prime-index-exists: subgroup orders of A4: ", Set(List(AllSubgroups(A4), Size)),
  "; smallest order of a group failing the converse of Lagrange: ", First([1..24], n -> ForAny(AllSmallGroups(n), NoConverseLagrange)),
  " groups of that order failing: ", List(Filtered(AllSmallGroups(12), NoConverseLagrange), StructureDescription));
r4 := (1,2,3,4);; s4 := (2,4);; D4 := Group(r4,s4);;
P("grp.actions.false-non-normal-index-n-gives-all-of-sn: r<s>r^-1=", Elements(Group(LConj(r4,s4))), " = <r^2 s>: ", LConj(r4,s4) = LP([r4^2,s4]),
  " core ", Size(Core(D4,Group(s4))));
# infinite dihedral: <a,b | b^2, (ba)^2> ; H = <a^3, b>
F := FreeGroup("a","b");; a := F.1;; b := F.2;; Dinf := F/[b^2, (b*a)^2];; ga := Dinf.1;; gb := Dinf.2;;
Hinf := Subgroup(Dinf, [ga^3, gb]);;
hom := FactorCosetAction(Dinf, Hinf);;
P("grp.actions.false-index-three-is-normal-in-an-infinite-group: [G:H]=", Index(Dinf,Hinf), " aba^-1 in H: ", ga*gb*ga^-1 in Hinf,
  " image of G on cosets: ", StructureDescription(Image(hom)), " |image|=", Size(Image(hom)),
  " core contains a^3: ", ga^3 in Kernel(hom), " a in core: ", ga in Kernel(hom), " b in core: ", gb in Kernel(hom),
  "; index-2 subgroups: ", Length(LowIndexSubgroupsFpGroup(Dinf, 2)) - 1);
r5 := (1,2,3,4,5);; s5 := (2,5)(3,4);; D5 := Group(r5,s5);;
P("grp.actions.false-largest-prime-index-is-normal: r s r^-1=", LConj(r5,s5), " = r^2 s: ", LConj(r5,s5) = LP([r5^2,s5]),
  " <s> normal: ", IsNormal(D5, Group(s5)), " orbits of <s> on the 4 other cosets: ",
  List(Filtered(Orbits(Group(s5), LeftCos(D5,Group(s5)), OnLeftCos), o -> not Group(s5) = Group(o[1])), Length));
P("grp.actions.false-normal-only-if-smallest-prime: V normal in A4: ", IsNormal(A4,V), " index ", Index(A4,V));
cases := [[S4, Stabilizer(S4,4)], [S4, Group((1,2,3,4))], [D6, Group(s)], [D6, Group(r^2,s)]];;
P("x.grp.actions.n-factorial.01: [n,|N|,#perms]: ", List(cases, c -> [Index(c[1],c[2]), Size(Core(c[1],c[2])), Index(c[1],Core(c[1],c[2]))]),
  " (12)H(12)^-1 for H=<(1234)>: ", Elements(Group(LConj((1,2),(1,2,3,4)))));
aff := Group(PermList(List([0..6], x -> ((2*x) mod 7)+1)), PermList(List([0..6], x -> ((x+1) mod 7)+1)));;
m2 := PermList(List([0..6], x -> ((2*x) mod 7)+1));; t := PermList(List([0..6], x -> ((x+1) mod 7)+1));;
P("x.grp.actions.n-factorial.03: groups of order 21: all subgroups of index 3 normal: ",
  ForAll(AllSmallGroups(21), G -> ForAll(Filtered(AllSubgroups(G), L -> Index(G,L) = 3), L -> IsNormal(G,L))),
  "; affine group order ", Size(aff), " t(2x)t^-1 = 2x-1: ", LConj(t,m2) = PermList(List([0..6], x -> ((2*x-1) mod 7)+1)),
  " H normal: ", IsNormal(aff, Group(m2)));
cores := [];
for G in AllSmallGroups(108) do for L in Filtered(List(ConjugacyClassesSubgroups(G), Representative), L -> Size(L) = 27) do
  AddSet(cores, Size(Core(G,L))); od; od;
G := DirectProduct(CyclicGroup(IsPermGroup,9), A4);; Hc := ClosureGroup(Image(Embedding(G,1)), Image(Embedding(G,2), (1,2,3)));;
P("x.grp.actions.n-factorial.07: core orders of subgroups of order 27 over all ", NrSmallGroups(108), " groups of order 108: ", cores,
  "; C9 x A4 example core ", Size(Core(G,Hc)), " |H|=", Size(Hc), "; (12)(34)(123)((12)(34))^-1=", LConj((1,2)(3,4),(1,2,3)));
P("x.grp.actions.n-factorial.08: D6 K core order ", Size(Core(D6,K)), "; groups of order 12: core orders of subgroups of order 4: ",
  List(AllSmallGroups(12), G -> [StructureDescription(G), Set(List(Filtered(AllSubgroups(G), L -> Size(L)=4), L -> Size(Core(G,L))))]));
vals := [];
for n in [4..48] do if n mod 4 = 0 then for G in AllSmallGroups(n) do
  for L in Filtered(List(ConjugacyClassesSubgroups(G), Representative), L -> Index(G,L) = 4) do AddSet(vals, Index(G, Core(G,L))); od; od; fi; od;
P("x.grp.actions.n-factorial.10: values of [G:N] for index-4 subgroups, all groups of order <=48: ", vals,
  "; examples: C4 ", Index(CyclicGroup(IsPermGroup,4), Core(CyclicGroup(IsPermGroup,4), Group(()))), " D4 ", Index(D4,Core(D4,Group(s4))),
  " A4 ", Index(A4, Core(A4, Group((1,2,3)))), " S4 ", Index(S4, Core(S4, Stabilizer(S4,4))));
P("x.grp.actions.n-factorial.12/13: A5 subgroup indices < 6: ", Set(Filtered(List(AllSubgroups(AlternatingGroup(5)), L -> Index(AlternatingGroup(5),L)), i -> i < 6)),
  " (125)(123)(125)^-1=", LConj((1,2,5),(1,2,3)));
simp := [];
for n in [2..5] do
  if n = 2 then Add(simp, [2, ["C2"]]); continue; fi;
  Add(simp, [n, Set(List(Filtered(AllSubgroups(AlternatingGroup(n)), L -> Size(L) mod n = 0 and IsSimple(L) and Size(L) > 1), StructureDescription))]);
od;
A5 := AlternatingGroup(5);; L10 := Group((1,2,3,4,5),(2,5)(3,4));;
imA := Image(ActionHomomorphism(A5, RightCosets(A5,L10), OnRight));;
P("x.grp.actions.n-factorial.14: simple subgroups of A_n of order divisible by n: ", simp, "; <(12345),(25)(34)> order ", Size(L10),
  " A5 on its 6 cosets: |image| ", Size(imA), " even ", ForAll(GeneratorsOfGroup(imA), g -> SignPerm(g) = 1), " fixed-point-free on 6: ", IsTransitive(imA,[1..6]));
F := FreeGroup("u","w");; u := F.1;; w := F.2;; Kb := F/[w*u*w^-1*u];; gu := Kb.1;; gw := Kb.2;;
Hk := Subgroup(Kb, [gu^3, gw]);; hom := FactorCosetAction(Kb, Hk);;
P("x.grp.actions.n-factorial.16: [G:H]=", Index(Kb,Hk), " u w u^-1 in H: ", gu*gw*gu^-1 in Hk, " image ", StructureDescription(Image(hom)),
  " (torsion-freeness not CAS-checked)");
res := [];
for n in [3..7] do Sn := SymmetricGroup(n);
  Add(res, [n, Number(List(ConjugacyClassesSubgroups(Sn), Representative), L -> Index(Sn,L) = n and not ForAny([1..n], i -> L = Stabilizer(Sn,i)))]);
od;
PG := Action(GL(2,5), NormedRowVectors(GF(5)^2), OnLines);;
P("x.grp.actions.n-factorial.17: [n, #classes of index-n subgroups of S_n that are not point stabilisers]: ", res,
  "; PGL(2,5) on the 6 points of the projective line: order ", Size(PG), " transitive ", IsTransitive(PG,[1..6]));
P("\n===== 06-class-equation.md");
ClsInfo := G -> SortedList(List(ConjugacyClasses(G), c -> [Size(c), Size(Centralizer(G, Representative(c)))]));
S3 := SymmetricGroup(3);; r := (1,2,3,4);; s := (2,4);; D4 := Group(r,s);;
P("grp.actions.pair-s3-and-d4-under-conjugation: (13)(12)(13)^-1=", LConj((1,3),(1,2)), " (12)(123)(12)^-1=", LConj((1,2),(1,2,3)),
  " S3 [size,|C|]: ", ClsInfo(S3), " C((12))=", Elements(Centralizer(S3,(1,2))));
P("  D4: srs^-1=r^3: ", LConj(s,r) = r^3, " rsr^-1=r^2 s: ", LConj(r,s) = LP([r^2,s]), " r(rs)r^-1=r^3 s: ", LConj(r,LP([r,s])) = LP([r^3,s]),
  " classes: ", List(ConjugacyClasses(D4), c -> Elements(c)), " [size,|C|]: ", ClsInfo(D4),
  " C(s)={e,r^2,s,r^2 s}: ", Set(Elements(Centralizer(D4,s))) = Set([(),r^2,s,LP([r^2,s])]),
  " C(rs)={e,r^2,rs,r^3 s}: ", Set(Elements(Centralizer(D4,LP([r,s])))) = Set([(),r^2,LP([r,s]),LP([r^3,s])]));
P("grp.actions.eg-centre-of-a-p-group: min |Z(G)| over non-trivial p-groups of order <=243 (orders listed): ",
  List(Filtered([2,3,4,5,7,8,9,16,25,27,32,49,64,81,125,243], n -> true), n -> [n, Minimum(List(AllSmallGroups(n), G -> Size(Centre(G))))]));
A4 := AlternatingGroup(4);;
P("grp.actions.eg-class-equation-of-a4: classes ", List(ConjugacyClasses(A4), Elements), " C((12)(34))=", Elements(Centralizer(A4,(1,2)(3,4))),
  " normal subgroups orders ", List(NormalSubgroups(A4), Size));
P("grp.actions.false-class-equation-determines-group: D4 ", Collected(List(ConjugacyClasses(D4), Size)), " Q8 ", Collected(List(ConjugacyClasses(QuaternionGroup(8)), Size)),
  " #elements of order 2: D4 ", Number(D4, g -> Order(g)=2), " Q8 ", Number(QuaternionGroup(8), g -> Order(g)=2));
P("grp.actions.false-number-of-classes-divides-order: smallest group with k(G) not dividing |G|: ",
  First(Concatenation(List([1..12], n -> List(AllSmallGroups(n), IdGroup))), id -> Size(SmallGroup(id)) mod NrConjugacyClasses(SmallGroup(id)) <> 0),
  " groups of order 8 failing: ", List(Filtered(AllSmallGroups(8), G -> 8 mod NrConjugacyClasses(G) <> 0), StructureDescription));
S4 := SymmetricGroup(4);;
P("grp.actions.false-same-order-means-conjugate: (12)~(12)(34) in S4: ", IsConjugate(S4,(1,2),(1,2)(3,4)));
P("grp.actions.false-normal-of-prime-order-is-central: (12)(123)(12)^-1=", LConj((1,2),(1,2,3)));
P("grp.actions.false-subgroup-of-smallest-prime-order-is-central: (13)(12)(13)^-1=", LConj((1,3),(1,2)));
# sweep of the true theorem: normal subgroup of order p = smallest prime is central
bad := 0;
for n in [2..100] do pmin := Factors(n)[1]; for G in AllSmallGroups(n) do
  for c in ConjugacyClasses(G) do x := Representative(c);
    if Order(x) = pmin and Size(c) > 1 and IsSubset(Group(x), AsList(c)) then bad := bad + 1; fi; od; od; od;
P("  sweep: normal subgroups of order = smallest prime not central, all groups of order <=100: ", bad);
Q8 := QuaternionGroup(8);;
P("x.grp.actions.class-equation.01: |Z(Q8)|=", Size(Centre(Q8)), " class sizes ", List(ConjugacyClasses(Q8), Size), " centraliser of order-4 element: ",
  Size(Centralizer(Q8, First(Q8, g -> Order(g)=4))));
P("x.grp.actions.class-equation.05: (a) groups of order <=30 with an element not conjugate to its inverse: first ",
  IdGroup(First(Concatenation(List([1..30], n -> AllSmallGroups(n))), G -> ForAny(G, x -> not IsConjugate(G, x, x^-1)))),
  "; (b) xy~yx in all groups of order <=16: ", ForAll([1..16], n -> ForAll(AllSmallGroups(n), G -> ForAll(Cartesian(Elements(G),Elements(G)), p -> IsConjugate(G, p[1]*p[2], p[2]*p[1])))), " (orders <=16)");
P("x.grp.actions.class-equation.06: S4 [size,|C|]: ", ClsInfo(S4), " normal subgroups orders ", List(NormalSubgroups(S4), Size),
  " sums of 1+subsets of {3,6,6,8}: ", Set(List(Combinations([3,6,6,8]), c -> 1+Sum(c))));
ok := true;
for n in [3..20] do
  G := DihedralGroup(IsPermGroup, 2*n);; sz := SortedList(List(ConjugacyClasses(G), Size));
  if IsOddInt(n) then exp := SortedList(Concatenation([1], List([1..(n-1)/2], k -> 2), [n]));
  else exp := SortedList(Concatenation([1,1], List([1..n/2-1], k -> 2), [n/2, n/2])); fi;
  if sz <> exp or Size(Centre(G)) <> 2 - (n mod 2) then ok := false; P("  mismatch n=", n, sz); fi;
od;
P("x.grp.actions.class-equation.07: class sizes and centre of D_n match the stated formulas for 3<=n<=20: ", ok);
P("x.grp.actions.class-equation.10: S3, A3: class of (123) size ", Size(ConjugacyClass(S3,(1,2,3))));
NotSelfInv := G -> ForAny(G, x -> not IsConjugate(G, x, x^-1));
P("x.grp.actions.class-equation.13: non-abelian groups of order <=12 with an element not conjugate to its inverse: ",
  List(Filtered(Concatenation(List([1..12], n -> AllSmallGroups(n))), G -> not IsAbelian(G) and NotSelfInv(G)), G -> [IdGroup(G), StructureDescription(G)]),
  " A4: (132) in class of (123): ", (1,3,2) in ConjugacyClass(A4,(1,2,3)));
res := [];
for p in [2,3,5] do for G in Filtered(AllSmallGroups(p^3), G -> not IsAbelian(G)) do
  Add(res, [p^3, IdGroup(G)[2], Size(Centre(G)), Collected(List(ConjugacyClasses(G), Size)), NrConjugacyClasses(G) = p^2+p-1]); od; od;
P("x.grp.actions.class-equation.15: non-abelian p^3: [order,id,|Z|,class sizes,k=p^2+p-1]: ", res);
res := [];
for p in [2,3] do Add(res, [p^4, Set(List(Filtered(AllSmallGroups(p^4), G -> not IsAbelian(G)), G -> Size(Centre(G))))]); od;
P("  (d) centre orders of non-abelian groups of order p^4: ", res,
  "; D4xC2 class sizes ", SortedList(List(ConjugacyClasses(DirectProduct(D4, CyclicGroup(IsPermGroup,2))), Size)),
  "; D8 class sizes ", SortedList(List(ConjugacyClasses(DihedralGroup(IsPermGroup,16)), Size)));
for p in [3,5] do
  J := [[1,1,0],[0,1,1],[0,0,1]]*One(GF(p));; Vs := Elements(GF(p)^3);;
  # semidirect product F_p^3 x| <J> as a matrix group of 4x4 affine matrices
  M := function(v, t) local A, i; A := IdentityMat(4, GF(p)); A{[1..3]}{[1..3]} := J^t; for i in [1..3] do A[i][4] := v[i]; od; return A; end;
  Gs := Group(M([1,0,0]*One(GF(p)),0), M([0,1,0]*One(GF(p)),0), M([0,0,1]*One(GF(p)),0), M([0,0,0]*One(GF(p)),1));;
  P("  odd p=", p, ": J^p=I: ", IsOne(J^p), " |G|=", Size(Gs), " |Z(G)|=", Size(Centre(Gs)), " abelian ", IsAbelian(Gs));
od;
P("  k(G) = |G| mod (p-1) for groups of order 3^4, 5^3: ", ForAll(AllSmallGroups(81), G -> (NrConjugacyClasses(G) - 81) mod 2 = 0),
  ForAll(AllSmallGroups(125), G -> (NrConjugacyClasses(G) - 125) mod 4 = 0));
P("\n===== 07-subgroups-and-subsets.md");
S3 := SymmetricGroup(3);; A4 := AlternatingGroup(4);; S4 := SymmetricGroup(4);;
OnSub := function(H, g) return H^g; end;
SubInfo := G -> List(ConjugacyClassesSubgroups(G), c -> [Size(Representative(c)), Size(c), Size(Normalizer(G, Representative(c)))]);
P("grp.actions.pair-s3-and-a4-on-subgroups: S3 [order,#conj,|N|]: ", SubInfo(S3), " #subgroups ", Length(AllSubgroups(S3)),
  " (13)(12)(13)^-1=", LConj((1,3),(1,2)), " (23)(12)(23)^-1=", LConj((2,3),(1,2)),
  " images of (12) under (13),(123),(23),(132): ", List([(1,3),(1,2,3),(2,3),(1,3,2)], g -> LConj(g,(1,2))));
t := (1,2,3);;
P("  A4 [order,#conj,|N|]: ", SubInfo(A4), " #subgroups ", Length(AllSubgroups(A4)), " t(12)(34)t^-1=", LConj(t,(1,2)(3,4)),
  " again: ", LConj(t,LConj(t,(1,2)(3,4))), " N(<(12)(34)>)=V: ", Normalizer(A4, Group((1,2)(3,4))) = Group((1,2)(3,4),(1,3)(2,4)),
  " t^2 u t^-2=", LConj(t^2,(1,2)(3,4)));
ok := true;
for n in [3..12] do
  r := PermList(Concatenation([2..n],[1])); s := PermList(List([1..n], i -> ((2-i-1) mod n)+1)); D := Group(r,s);
  refl := List([0..n-1], i -> Group(LP([r^i,s])));
  orbs := Orbits(D, refl, OnSub);
  Ns := Normalizer(D, Group(s));
  if IsOddInt(n) then
    if not (Length(orbs) = 1 and Size(Ns) = 2) then ok := false; fi;
  else
    if not (SortedList(List(orbs, Length)) = [n/2, n/2] and Ns = Group(r^(n/2), s) and Size(Ns) = 4) then ok := false; fi;
  fi;
  if not (LConj(r, LP([r,s])) = LP([r^3,s]) and LConj(s, LP([r^2,s])) = LP([r^-2,s])) then ok := false; fi;
od;
P("grp.actions.eg-reflection-subgroups-of-dihedral: orbit structure and normaliser of <s> as stated for 3<=n<=12: ", ok);
twos := Combinations(Elements(S3), 2);;
OnLeftSet := function(S, g) return Set(List(S, x -> LP([g, x]))); end;  # lesson left translation = GAP right action
orbs := Orbits(S3, twos, OnLeftSet);;
P("grp.actions.eg-two-element-subsets-of-s3: #subsets ", Length(twos), " orbit sizes ", SortedList(List(orbs, Length)),
  " orbit of {e,(12)}: ", First(orbs, o -> [(),(1,2)] in o), " (132){e,(123)}=", Set([LP([(1,3,2),()]), LP([(1,3,2),(1,2,3)])]));
P("grp.actions.false-normaliser-is-normal: N_S3(<(12)>)=", Elements(Normalizer(S3,Group((1,2)))), " normal: ", IsNormal(S3, Normalizer(S3,Group((1,2)))));
r := (1,2,3,4);; s := (2,4);; D4 := Group(r,s);;
P("grp.actions.false-number-of-conjugates-is-index: <s> in D4: #conj ", Size(ConjugacyClassSubgroups(D4,Group(s))), " index ", Index(D4,Group(s)),
  " r^2<s>r^-2=<s>: ", Group(LConj(r^2,s)) = Group(s));
V := Group((1,2)(3,4),(1,3)(2,4));; W := Group((1,2),(3,4));;
P("grp.actions.false-isomorphic-subgroups-are-conjugate: V~W: ", IdGroup(V) = IdGroup(W), " #conj V ", Size(ConjugacyClassSubgroups(S4,V)),
  " #conj W ", Size(ConjugacyClassSubgroups(S4,W)), " conjugates of W: ", List(ConjugacyClassSubgroups(S4,W), Elements));
P("grp.actions.false-conjugation-stabiliser-divides-size: stabiliser of {(123),(132)} under conjugation: ", Size(Stabilizer(S3, [(1,2,3),(1,3,2)], OnSets)));
P("grp.actions.false-stabiliser-of-a-subset-has-its-size: C3={e,g,g^2}, S={e,g}: stabiliser size ",
  Size(Stabilizer(CyclicGroup(IsPermGroup,3), [(), (1,2,3)], OnLeftSet)));
H := Group((1,2,3));;
P("x.grp.actions.subgroups-and-subsets.01: conjugates of <(123)>: ", List(ConjugacyClassSubgroups(S4,H), K -> Elements(K)), " N=", Elements(Normalizer(S4,H)));
P("x.grp.actions.subgroups-and-subsets.02: S3 cosets of <(12)> and their stabilisers: ",
  List(LeftCos(S3, Group((1,2))), C -> [C, Elements(Stabilizer(S3, C, OnLeftSet))]));
P("x.grp.actions.subgroups-and-subsets.03: (a) N(e)=S3,N(<(12)>)=", Size(Normalizer(S3,Group(()))), ",", Size(Normalizer(S3,Group((1,2)))));
S5 := SymmetricGroup(5);; A5 := AlternatingGroup(5);; Pp := Group((1,2,3,4,5));;
P("x.grp.actions.subgroups-and-subsets.04: #subgroups of order 5 in S5: ", Number(AllSubgroups(S5), K -> Size(K)=5),
  " |N_S5(P)|=", Size(Normalizer(S5,Pp)), " = <(12345),(2354)>: ", Normalizer(S5,Pp) = Group((1,2,3,4,5),(2,3,5,4)),
  " (2354)(12345)(2354)^-1=", LConj((2,3,5,4),(1,2,3,4,5)), " = c^2: ", LConj((2,3,5,4),(1,2,3,4,5)) = (1,2,3,4,5)^2,
  " |N_A5(P)|=", Size(Normalizer(A5,Pp)), " = <(12345),(25)(34)>: ", Normalizer(A5,Pp) = Group((1,2,3,4,5),(2,5)(3,4)),
  " (2354)^2=", (2,3,5,4)^2, " #conj in A5: ", Size(ConjugacyClassSubgroups(A5,Pp)));
P("x.grp.actions.subgroups-and-subsets.05: r^2 normalises <s>: ", r^2 in Normalizer(D4,Group(s)), " r^2 in <s>: ", r^2 in Group(s));
Kk := Group(r^2, s);;
P("x.grp.actions.subgroups-and-subsets.06: K normal in D4 ", IsNormal(D4,Kk), " <s> normal in K ", IsNormal(Kk,Group(s)), " <s> normal in D4 ", IsNormal(D4,Group(s)),
  " <s>,<r^2 s> conjugate in K: ", IsConjugate(Kk, Group(s), Group(LP([r^2,s]))), " in D4: ", IsConjugate(D4, Group(s), Group(LP([r^2,s]))));
Q8 := QuaternionGroup(8);;
P("x.grp.actions.subgroups-and-subsets.11: Q8 all subgroups normal: ", ForAll(AllSubgroups(Q8), K -> IsNormal(Q8,K)),
  "; (c) sweep |G|<=64: all cyclic subgroups normal => all subgroups normal: ",
  ForAll([1..64], n -> ForAll(AllSmallGroups(n), G -> not ForAll(G, x -> IsNormal(G, Group(x))) or ForAll(AllSubgroups(G), K -> IsNormal(G,K)))));
NV := Normalizer(S4,V);; CV := Centralizer(S4,V);; NW := Normalizer(S4,W);; CW := Centralizer(S4,W);;
P("x.grp.actions.subgroups-and-subsets.12: |N(V)|=", Size(NV), " C(V)=V: ", CV = V, " |N(W)|=", Size(NW), " N(W)=", Elements(NW), " C(W)=W: ", CW = W,
  " |Aut(V4)|=", Size(AutomorphismGroup(V)), " (13)(24) on W gens: ", [LConj((1,3)(2,4),(1,2)), LConj((1,3)(2,4),(3,4))]);
Dd := Group((1,2,3,4),(1,3));;
P("x.grp.actions.subgroups-and-subsets.13: subgroups with normaliser D: ", List(Filtered(AllSubgroups(S4), K -> Normalizer(S4,K) = Dd), Elements));
cl := ConjugacyClassesSubgroups(S4);;
P("x.grp.actions.subgroups-and-subsets.15: #subgroups ", Length(AllSubgroups(S4)), " by order ", Collected(List(AllSubgroups(S4), Size)),
  " #classes ", Length(cl), " [order,#in class,|N|]: ", List(cl, c -> [Size(Representative(c)), Size(c), Size(Normalizer(S4,Representative(c)))]),
  " (12)(1234)(12)^-1=", LConj((1,2),(1,2,3,4)));
P("x.grp.actions.subgroups-and-subsets.16: |N_Sn(<c>)| n=3..10: ", List([3..10], n -> Size(Normalizer(SymmetricGroup(n), Group(PermList(Concatenation([2..n],[1])))))),
  " n*phi(n): ", List([3..10], n -> n*Phi(n)));
P("\n===== 08-fixed-point-congruence.md");
Cols := n -> Tuples([0,1], n);;
OnCol := function(c, g) return Permuted(c, g); end;   # colouring as a list; a genuine GAP right action
c3 := Group((1,2,3));;
P("grp.actions.pair-triangle-colourings-and-square-conjugation: C3 on 8 colourings orbit sizes ", SortedList(List(Orbits(c3, Cols(3), OnCol), Length)));
r := (1,2,3,4);; s := (2,4);; D4 := Group(r,s);;
P("  D4 classes sizes ", SortedList(List(ConjugacyClasses(D4), Size)), " centre ", Elements(Centre(D4)), " rsr^-1=r^2 s: ", LConj(r,s) = LP([r^2,s]));
S4 := SymmetricGroup(4);;
rows := [Group((1,2)), Group((1,2,3,4)), Group((1,2,3)), Group((1,2,3,4),(1,3))];;
P("grp.actions.eg-normalisers-in-s4: [index, N, [N:H]]: ", List(rows, H -> [Index(S4,H), Size(Normalizer(S4,H)), Index(Normalizer(S4,H),H)]),
  " N(<(12)>)=", Elements(Normalizer(S4,rows[1])), " N(<(123)>) fixes 4: ", ForAll(Normalizer(S4,rows[3]), g -> 4^g = 4),
  " #subgroups of order 8: ", Number(AllSubgroups(S4), K -> Size(K)=8));
# sweep the congruence [G:H] = [N(H):H] mod p for p-subgroups, groups of order <= 48
bad := 0;
for n in [2..48] do for G in AllSmallGroups(n) do for c in ConjugacyClassesSubgroups(G) do H := Representative(c);
  if Size(H) > 1 and IsPrimePowerInt(Size(H)) then p := Factors(Size(H))[1];
    if (Index(G,H) - Index(Normalizer(G,H),H)) mod p <> 0 then bad := bad+1; fi; fi; od; od; od;
P("  sweep of [G:H] = [N_G(H):H] mod p over p-subgroups H, all groups of order <=48: failures ", bad);
P("grp.actions.eg-scalars-on-vectors: q=7,n=2: #lines ", Length(NormedRowVectors(GF(7)^2)), " 49 = 1 + 8*6: ", 49 = 1 + 8*6);
S3 := SymmetricGroup(3);;
P("grp.actions.false-congruence-for-any-group: S3 on 3 points: fixed ", Number([1..3], i -> ForAll(GeneratorsOfGroup(S3), g -> i^g = i)));
V4 := Group((1,2)(3,4),(1,3)(2,4));; aa := (1,2)(3,4);; bb := (1,3)(2,4);; cc := (1,4)(2,3);;
XX := Concatenation(LeftCos(V4,Group(aa)), LeftCos(V4,Group(bb)), LeftCos(V4,Group(cc)));;
P("grp.actions.false-elementwise-fixed-points-give-common-one: #X ", Length(XX), " fixed by a,b,c: ", List([aa,bb,cc], g -> Number(XX, C -> OnLeftCos(C,g) = C)),
  " orbit sizes ", List(Orbits(V4, XX, OnLeftCos), Length));
P("grp.actions.false-fixed-vector-over-any-field: -x=x in F3: ", Filtered(Elements(GF(3)), x -> -x = x));
# Ex 2: realise orbit size patterns
P("x.grp.actions.fixed-point-congruence.02: (b) order ", Order((1,2)(3,4,5,6)(7,8,9,10,11,12,13,14)), " fixed points in 1..15: ",
  Number([1..15], i -> i^((1,2)(3,4,5,6)(7,8,9,10,11,12,13,14)) = i), "; (d) order ", Order((1,2)(3,4,5,6)), " fixed in 1..6: ", Number([1..6], i -> i^((1,2)(3,4,5,6)) = i));
C4 := Group(r);;
P("x.grp.actions.fixed-point-congruence.03: C4 orbit sizes ", SortedList(List(Orbits(C4, Cols(4), OnCol), Length)), " D4 orbit sizes ",
  SortedList(List(Orbits(D4, Cols(4), OnCol), Length)), " same orbits: ", Set(Orbits(C4,Cols(4),OnCol), Set) = Set(Orbits(D4,Cols(4),OnCol), Set),
  " Fix(r^2)=", Number(Cols(4), c -> OnCol(c, r^2) = c), " Fix(s)=", Number(Cols(4), c -> OnCol(c, s) = c));
# Ex5: fixed counts of all actions of groups of order 27 on 10 points = homs to S10 up to ... use elements/subgroups of S10 of 3-power order
# a transitive orbit of a group of order 27 has size 1,3,9,27; the orbit sizes available for each group = indices of its subgroups
P("x.grp.actions.fixed-point-congruence.05: indices of subgroups for each group of order 27: ",
  List(AllSmallGroups(27), G -> Set(List(ConjugacyClassesSubgroups(G), c -> Index(G, Representative(c))))),
  " => fixed counts f with 10-f a sum of parts in {3,9}: ", Filtered([0..10], f -> ForAny(Combinations(Concatenation(List([1..3],i->3),[9])), cmb -> Sum(cmb) = 10-f)));
H := Group((1,2,3,4));;
P("x.grp.actions.fixed-point-congruence.09: (13)(1234)(13)^-1=", LConj((1,3),(1,2,3,4)), " C(H)=H: ", Centralizer(S4,H) = H, " |N(H)|=", Size(Normalizer(S4,H)),
  " #cosets fixed by H: ", Number(LeftCos(S4,H), C -> ForAll(H, h -> OnLeftCos(C,h) = C)));
P("x.grp.actions.fixed-point-congruence.10: (c) Fix(r)=", Number([1..4], i -> i^r = i), " Fix(s)=", Number([1..4], i -> i^s = i));
P("x.grp.actions.fixed-point-congruence.13: binom(p^a m, p^a) = m mod p for p in 2,3,5, a<=3, m<=12: ",
  ForAll([2,3,5], p -> ForAll([0..3], a -> ForAll([1..12], m -> (Binomial(p^a*m, p^a) - m) mod p = 0))));
P("x.grp.actions.fixed-point-congruence.14: smallest |G| with two prime factors: ", First([2..20], n -> Length(Set(Factors(n))) >= 2),
  " groups: ", List(AllSmallGroups(6), StructureDescription));
grps := [CyclicGroup(8), AbelianGroup([4,2]), ElementaryAbelianGroup(8), DihedralGroup(8), QuaternionGroup(8), CyclicGroup(9), ElementaryAbelianGroup(9)];;
Append(grps, Filtered(AllSmallGroups(27), G -> not IsAbelian(G)));
P("x.grp.actions.fixed-point-congruence.15: #subgroups of order p: ", List(grps, G -> Number(AllSubgroups(G), K -> Size(K) = Factors(Size(G))[1])),
  " non-abelian 27: exponent ", List(Filtered(AllSmallGroups(27), G -> not IsAbelian(G)), Exponent), " #elements of order 3: ",
  List(Filtered(AllSmallGroups(27), G -> not IsAbelian(G)), G -> Number(G, x -> Order(x)=3)));
bad := 0;
for n in [2,3,4,5,7,8,9,11,13,16,25,27,32,49,81] do p := Factors(n)[1];
  for G in AllSmallGroups(n) do 
    if (Sum(List(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = p), Size)) - 1) mod p <> 0 then bad := bad+1; fi; od; od;
P("  sweep: #subgroups of order p = 1 mod p, all p-groups of orders 2..81 (listed): failures ", bad);
P("\n===== 09-cauchy.md");
S3 := SymmetricGroup(3);; A4 := AlternatingGroup(4);; S4 := SymmetricGroup(4);; S5 := SymmetricGroup(5);; A5 := AlternatingGroup(5);;
Q8 := QuaternionGroup(8);; D4 := DihedralGroup(IsPermGroup, 8);; V4 := Group((1,2)(3,4),(1,3)(2,4));;
OrdCount := G -> List(DivisorsInt(Size(G)), d -> Number(G, x -> Order(x) = d));
P("grp.actions.pair-element-orders-in-s3-and-a4: S3 by divisor ", OrdCount(S3), " A4 ", OrdCount(A4),
  " #x^p=e: S3 ", [Number(S3, x -> IsOne(x^2)), Number(S3, x -> IsOne(x^3))], " A4 ", [Number(A4, x -> IsOne(x^2)), Number(A4, x -> IsOne(x^3))]);
# Tuples with product e under rotation; the lesson's product x1 x2 ... xp (right-to-left) = GAP xp*...*x1; product e either way.
TupInfo := function(G, p) local X, rot, fixed, orbs;
  X := Filtered(Tuples(Elements(G), p-1), t -> true);
  X := List(X, t -> Concatenation(t, [Inverse(Product(Reversed(t)))]));   # lesson product x1..xp = e  <=>  GAP xp*...*x1 = e
  X := List(X, t -> Concatenation(t{[1..p-1]}, [Inverse(LP(t{[1..p-1]}))]));
  rot := t -> Concatenation(t{[2..p]}, [t[1]]);
  fixed := Number(X, t -> rot(t) = t);
  return [Length(X), fixed, ForAll(X, t -> IsOne(LP(t))), ForAll(X, t -> IsOne(LP(rot(t))))];
end;
P("grp.actions.eg-rotation-proof-in-s3: p=2 [|X|,fixed,..]: ", TupInfo(S3,2), " p=3: ", TupInfo(S3,3),
  " (12)(13)=", LP([(1,2),(1,3)]), " product of ((12),(13),(123)) = ", LP([(1,2),(1,3),(1,2,3)]));
r5 := (1,2,3,4,5);; s5 := (2,5)(3,4);; D5 := Group(r5,s5);;
P("grp.actions.eg-class-equation-proof-on-small-groups: class sizes S3 ", SortedList(List(ConjugacyClasses(S3), Size)), " A4 ",
  SortedList(List(ConjugacyClasses(A4), Size)), " D5 ", SortedList(List(ConjugacyClasses(D5), Size)),
  " |C(a)|: S3 (12):", Size(Centralizer(S3,(1,2))), " (123):", Size(Centralizer(S3,(1,2,3))), " A4 (12)(34):", Size(Centralizer(A4,(1,2)(3,4))),
  " (123):", Size(Centralizer(A4,(1,2,3))), " D5 r:", Size(Centralizer(D5,r5)), " s:", Size(Centralizer(D5,s5)));
els := Combinations(Elements(S3), 3);;
OnLeftSet := function(S, g) return Set(List(S, x -> LP([g, x]))); end;
o3 := Orbits(S3, els, OnLeftSet);; o2 := Orbits(S3, Combinations(Elements(S3),2), OnLeftSet);;
P("grp.actions.eg-subset-proof-on-s3: p=3 #subsets ", Length(els), " orbit sizes ", SortedList(List(o3, Length)), " small orbit ", First(o3, o -> Length(o) = 2),
  " stabs ", List(First(o3, o -> Length(o)=2), S -> Size(Stabilizer(S3,S,OnLeftSet))), "; p=2 orbit sizes ", SortedList(List(o2, Length)));
tbl := [[Q8,2],[D4,2],[A4,2],[A4,3],[S4,2],[S4,3],[A5,2],[A5,3],[A5,5]];;
P("grp.actions.eg-elements-of-order-p-in-small-groups: [#elements, #subgroups]: ", List(tbl, t -> [Number(t[1], x -> Order(x) = t[2]),
  Sum(List(Filtered(ConjugacyClassesSubgroups(t[1]), c -> Size(Representative(c)) = t[2]), Size))]));
P("grp.actions.eg-p-equals-two-by-inverses: #elements of order 2 odd in all groups of even order <=64: ",
  ForAll(Filtered([2..64], IsEvenInt), n -> ForAll(AllSmallGroups(n), G -> IsOddInt(Number(G, x -> Order(x) = 2)))));
P("grp.actions.eg-order-six: order counts C6 ", OrdCount(CyclicGroup(IsPermGroup,6)), " S3 ", OrdCount(S3));
P("grp.actions.false-element-of-every-divisor-order: smallest group lacking an element of some divisor order: ",
  IdGroup(First(Concatenation(List([1..12], n -> AllSmallGroups(n))), G -> ForAny(DivisorsInt(Size(G)), d -> not ForAny(G, x -> Order(x) = d)))),
  " A4 element orders ", Set(List(A4, Order)),
  "; #fixed 4-tuples = s_4 and 4 | s_4 for V4,C4,Q8,D4: ", List([V4, CyclicGroup(IsPermGroup,4), Q8, D4], G -> [TupInfo(G,4)[2], Number(G, x -> IsOne(x^4))]),
  " tuples (x,y,x,y) with x<>y in V4 having (xy)^2=e: ", Number(Tuples(Elements(V4),2), t -> t[1] <> t[2] and IsOne((t[1]*t[2])^2)));
P("grp.actions.false-unique-subgroup-of-order-p: V4 ", Number(AllSubgroups(V4), K -> Size(K) = 2), " S3 ", Number(AllSubgroups(S3), K -> Size(K)=2),
  " C3xC3 ", Number(AllSubgroups(ElementaryAbelianGroup(IsPermGroup,9)), K -> Size(K)=3));
C4 := CyclicGroup(IsPermGroup,4);;
P("grp.actions.false-elements-of-order-d-congruence: C4 #order 4 = ", Number(C4, x -> Order(x)=4), " V4: ", Number(V4, x -> Order(x)=4));
P("grp.actions.false-solutions-of-x-to-the-p-form-a-subgroup: S3 solutions of x^2=e: ", Number(S3, x -> IsOne(x^2)), " order of (12)(13): ", Order(LP([(1,2),(1,3)])));
P("x.grp.actions.cauchy.01: (a) Q8 p=2 [|X|,fixed]: ", TupInfo(Q8,2){[1,2]}, " orbits ", (TupInfo(Q8,2)[1]+TupInfo(Q8,2)[2])/2,
  " (b) C9 p=3: ", TupInfo(CyclicGroup(IsPermGroup,9),3){[1,2]}, " orbits ", (81-3)/3 + 3);
P("x.grp.actions.cauchy.04: (d) #subgroups of order 2 in D4: ", Number(AllSubgroups(D4), K -> Size(K)=2));
P("x.grp.actions.cauchy.05: S4 p=2,3: ", List([2,3], p -> [Number(S4, x -> Order(x)=p), Number(AllSubgroups(S4), K -> Size(K)=p)]),
  " S5 p=2,3,5: ", List([2,3,5], p -> [Number(S5, x -> Order(x)=p), Sum(List(Filtered(ConjugacyClassesSubgroups(S5), c -> Size(Representative(c)) = p), Size))]));
ok := true;
for n in [3..30] do G := DihedralGroup(IsPermGroup, 2*n);
  for p in Set(Factors(2*n)) do
    e := Number(G, x -> Order(x) = p);
    if p = 2 then exp := n + (1 - n mod 2); else exp := p - 1; fi;
    if e <> exp then ok := false; P("  D_n mismatch n=", n, " p=", p, " ", e); fi;
  od; od;
P("x.grp.actions.cauchy.06: element counts of order p in D_n as stated for 3<=n<=30: ", ok);
C6 := CyclicGroup(IsPermGroup,6);; g := MinimalGeneratingSet(C6)[1];;
P("x.grp.actions.cauchy.08: C6, x=g^2 order ", Order(g^2), " |G/N|=", Index(C6, Group(g^2)), " g order ", Order(g), " g^3 order ", Order(g^3));
P("x.grp.actions.cauchy.09: C4/<g^2>: coset {g,g^3} orders ", List([1,3], k -> Order(MinimalGeneratingSet(C4)[1]^k)));
P("x.grp.actions.cauchy.15: smallest group with two prime divisors and no element of order pq: ",
  IdGroup(First(Concatenation(List([1..12], n -> AllSmallGroups(n))), G -> Length(Set(Factors(Size(G)))) >= 2 and
    ForAny(Combinations(Set(Factors(Size(G))),2), pq -> not ForAny(G, x -> Order(x) = pq[1]*pq[2])))));
P("x.grp.actions.cauchy.16: smallest order with >1 subgroup of order p for an odd p: ",
  First([1..30], n -> ForAny(AllSmallGroups(n), G -> ForAny(Filtered(Set(Factors(n)), IsOddInt), p -> Number(AllSubgroups(G), K -> Size(K)=p) > 1))),
  " groups: ", List(Filtered(AllSmallGroups(9), G -> Number(AllSubgroups(G), K -> Size(K)=3) > 1), StructureDescription));
sd := G -> List(DivisorsInt(Size(G)), d -> [d, Number(G, x -> IsOne(x^d))]);
P("x.grp.actions.cauchy.23: s_d: S3 ", sd(S3), " Q8 ", sd(Q8), " A4 ", sd(A4), " S4 ", sd(S4));
P("  Frobenius d | s_d for all groups of order <=64 and all d | |G|: ",
  ForAll([1..64], n -> ForAll(AllSmallGroups(n), G -> ForAll(DivisorsInt(n), d -> Number(G, x -> IsOne(x^d)) mod d = 0))));
res := [];
for G in [Q8, A4, S4, D4] do
  n := Size(G); s2 := Number(G, x -> IsOne(x^2)); s4 := Number(G, x -> IsOne(x^4));
  XT := List(Tuples(Elements(G),3), t -> Concatenation(t, [Inverse(LP(t))]));
  rot := t -> Concatenation(t{[2..4]}, [t[1]]);
  f1 := Number(XT, t -> rot(t) = t); f2 := Number(XT, t -> rot(rot(t)) = t);
  Add(res, [n, f1 = s4, f2 = n*s2, Length(XT) = n^3]);
od;
P("  (c) [|G|, #fixed by rho = s4, #fixed by rho^2 = |G| s2, |X| = |G|^3]: ", res);
############################################################################
P("=== L10 10-orbit-counting.md ===");
NOrb := function(G, X, act) return Length(Orbits(G, X, act)); end;
FixCount := function(g, X, act) return Number(X, x -> act(x, g) = x); end;
# pair: C4 on 16 colourings of corners; S3 on 3 points
r4 := (1,2,3,4);; C4 := Group(r4);; cols4 := Tuples([0,1], 4);;
P("grp.actions.pair-square-colourings-and-three-points | pair-square: fixed by e,r,r^2,r^3 = ", List([0..3], j -> FixCount(r4^j, cols4, OnCol)),
  " orbits=", NOrb(C4, cols4, OnCol), " orbit sizes=", SortedList(List(Orbits(C4, cols4, OnCol), Length)));
S3 := SymmetricGroup(3);;
P("grp.actions.pair-square-colourings-and-three-points | pair-three-points: sum fixed=", Sum(Elements(S3), g -> Length(FixPts(g,3))), " orbits=", Length(Orbits(S3,[1..3])));
# eg-s4-and-a4-class-by-class
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);;
for G in [S4, A4] do
  P("grp.actions.eg-s4-and-a4-class-by-class | eg-s4-a4: |G|=", Size(G), " sum f=", Sum(Elements(G), g -> Length(FixPts(g,4))),
    " sum f^2=", Sum(Elements(G), g -> Length(FixPts(g,4))^2), " derangements=", Number(Elements(G), g -> FixPts(g,4) = []),
    " (cycle type, count, f)=", Collected(List(Elements(G), g -> [CycleStructurePerm(g), Length(FixPts(g,4))])));
od;
P("grp.actions.eg-s4-and-a4-class-by-class | eg-s4-a4: classes of A4 sizes=", List(ConjugacyClasses(A4), Size));
# eg-symmetric-group-moments, and Ex12: m_k(n) vs splits into at most n blocks
for n in [1..6] do
  P("grp.actions.eg-symmetric-group-moments | moments n=", n, " m_k for k=1..7: ", List([1..7], k -> Sum(Elements(SymmetricGroup(n)), g -> Length(FixPts(g,n))^k)/Factorial(n)),
    " splits into <=n blocks: ", List([1..7], k -> Sum([1..Minimum(k,n)], b -> Stirling2(k,b))));
od;
P("x.grp.actions.orbit-counting.12 | Ex12: sum f^3 over S4=", Sum(Elements(S4), g -> Length(FixPts(g,4))^3), " sum f^4 over S5=",
  Sum(Elements(SymmetricGroup(5)), g -> Length(FixPts(g,5))^4), " Bell 1..5=", List([1..5], Bell));
# eg-conjugation-in-s3
P("grp.actions.eg-conjugation-in-s3 | eg-conj-s3: k=", Length(ConjugacyClasses(S3)), " commuting pairs=", Number(Cartesian(S3,S3), p -> p[1]*p[2]=p[2]*p[1]),
  " centraliser orders=", List(ConjugacyClasses(S3), c -> Size(Centralizer(S3, Representative(c)))));
P("grp.actions.eg-conjugation-in-s3 | eg-conj-s3 products (lesson order): (12)(13)=", LP([(1,2),(1,3)]), " (13)(12)=", LP([(1,3),(1,2)]),
  " (123)(12)=", LP([(1,2,3),(1,2)]), " (12)(123)=", LP([(1,2),(1,2,3)]));
# eg-graphs-on-four-vertices
edges4 := Combinations([1..4], 2);; graphs4 := Combinations(edges4);;
OnGraph := function(E, g) return Set(List(E, e -> OnSets(e, g))); end;;
P("grp.actions.eg-graphs-on-four-vertices | eg-graphs4: #graphs=", Length(graphs4), " orbits=", NOrb(S4, graphs4, OnGraph),
  " by edge count=", List([0..6], m -> Length(Filtered(Orbits(S4, graphs4, OnGraph), o -> Length(o[1]) = m))));
for g in [(), (1,2), (1,2)(3,4), (1,2,3), (1,2,3,4)] do
  P("grp.actions.eg-graphs-on-four-vertices | eg-graphs4: ", g, " edge cycles c=", Length(Orbits(Group(g), edges4, OnSets)), " graphs fixed=", FixCount(g, graphs4, OnGraph));
od;
# false-orbits-number-size-over-order
P("grp.actions.false-orbits-number-size-over-order | false-size-over-order: <(12)> on 3 points orbits=", Orbits(Group((1,2)), [1..3]));
# false-average-over-class-reps
P("grp.actions.false-average-over-class-representatives | false-class-reps: avg over reps=", Sum(ConjugacyClasses(S3), c -> Length(FixPts(Representative(c),3)))/3,
  " true avg=", Sum(Elements(S3), g -> Length(FixPts(g,3)))/6);
# false-no-common-fixed-point: S3 on 3 points + 2 cosets of A3; V4 on 6 points
A3 := AlternatingGroup(3);;
cosA3 := LeftCos(S3, A3);;
fS3 := g -> Length(FixPts(g,3)) + Number(cosA3, C -> OnLeftCos(C,g) = C);;
P("grp.actions.false-no-common-fixed-point-gives-a-derangement | false-no-common-fp S3: fixed counts by class=", List(ConjugacyClasses(S3), c -> fS3(Representative(c))),
  " all elements=", List(Elements(S3), fS3), " orbits on coset part=", Length(Orbits(S3, cosA3, OnLeftCos)));
V4 := Group((1,2)(3,4), (1,3)(2,4));;
V4pts := Concatenation(List(Filtered(AllSubgroups(V4), H -> Size(H) = 2), H -> LeftCos(V4, H)));;
P("grp.actions.false-no-common-fixed-point-gives-a-derangement | false-no-common-fp V4: |X|=", Length(V4pts), " fixed counts=", List(Elements(V4), g -> Number(V4pts, C -> OnLeftCos(C,g)=C)),
  " any global fixed point=", ForAny(V4pts, C -> ForAll(V4, g -> OnLeftCos(C,g)=C)));
# false-orbits-on-pairs-is-a-square
S2 := SymmetricGroup(2);;
P("grp.actions.false-orbits-on-pairs-is-a-square | false-pairs-square: S2 orbits on points=", Length(Orbits(S2,[1,2])), " on pairs=", Length(Orbits(S2, Tuples([1,2],2), OnTuples)));
# Ex01
g1 := (1,2,3)(4,5);;
P("x.grp.actions.orbit-counting.01 | Ex01(a): fixed by g^0..g^5=", List([0..5], j -> Length(FixPts(g1^j, 6))), " orbits=", Orbits(Group(g1), [1..6]));
r := (1,2,3,4);; s := (2,4);; D4 := Group(r, s);; pairs4 := Combinations([1..4],2);;
P("x.grp.actions.orbit-counting.01 | Ex01(b): r^2s=", LP([r^2,s]), " rs=", LP([r,s]), " r^3s=", LP([r^3,s]), " |D4|=", Size(D4));
P("x.grp.actions.orbit-counting.01 | Ex01(b): fixed 2-sets e,r,r2,r3,s,r2s,rs,r3s=", List([(), r, r^2, r^3, s, LP([r^2,s]), LP([r,s]), LP([r^3,s])], g -> FixCount(g, pairs4, OnSets)),
  " orbits=", Orbits(D4, pairs4, OnSets));
# Ex02
X10 := Concatenation(List([1..4], i -> [i]), pairs4);;
OnX10 := function(x, g) if Length(x) = 1 then return [x[1]^g]; else return OnSets(x, g); fi; end;;
P("x.grp.actions.orbit-counting.02 | Ex02: fixed by (12)(34),(13)(24),(14)(23),(123)=", List([(1,2)(3,4),(1,3)(2,4),(1,4)(2,3),(1,2,3)], g -> FixCount(g, X10, OnX10)),
  " orbit sizes=", List(Orbits(A4, X10, OnX10), Length), " all 3-cycles fix=", Set(Filtered(Elements(A4), g -> Order(g)=3), g -> FixCount(g, X10, OnX10)));
# Ex02(b): pairs of divisors of 12 summing to 10
P("x.grp.actions.orbit-counting.02 | Ex02(b): ", Filtered(UnorderedTuples(DivisorsInt(12), 2), t -> Sum(t) = 10));
# Ex06
P("x.grp.actions.orbit-counting.06 | Ex06(b): C4 on 4 corners fixed counts=", List([0..3], j -> Length(FixPts(r4^j,4))));
P("x.grp.actions.orbit-counting.06 | Ex06(c): C2 on 2 points orbits=", Length(Orbits(Group((1,2)),[1,2])));
cnt := 0;; bad := 0;;
for n in [2..8] do for i in [1..NrTransitiveGroups(n)] do
  G := TransitiveGroup(n, i);
  for H in List(ConjugacyClassesSubgroups(G), Representative) do
    cnt := cnt + 1; if Length(Orbits(H, [1..n])) > Index(G, H) then bad := bad + 1; fi;
  od; od; od;
P("x.grp.actions.orbit-counting.06 | Ex06(d) sweep: transitive groups degree 2..8, subgroup classes checked=", cnt, " with more orbits than index=", bad);
# Ex07
f2avg := function(G, n) return Sum(Elements(G), g -> Length(FixPts(g,n))^2)/Size(G); end;;
P("x.grp.actions.orbit-counting.07 | Ex07(a): avg f^2=", f2avg(D4,4), " Stab(1)=", Elements(Stabilizer(D4,1)), " its orbits=", Orbits(Stabilizer(D4,1),[1..4]));
P("x.grp.actions.orbit-counting.07 | Ex07(b): avg f^2=", f2avg(A4,4), " Stab(4)=", Elements(Stabilizer(A4,4)), " its orbits=", Orbits(Stabilizer(A4,4),[1..4]));
aff := List(Cartesian([1..4],[0..4]), ab -> PermList(List([0..4], x -> (ab[1]*x+ab[2]) mod 5 + 1)));;
AGL15 := Group(aff);;
P("x.grp.actions.orbit-counting.07 | Ex07(c): |G|=", Size(AGL15), " fixed counts histogram=", Collected(List(aff, g -> Length(FixPts(g,5)))),
  " avg f^2=", f2avg(AGL15,5), " Stab(0) orbits (points 1..5 = 0..4)=", Orbits(Stabilizer(AGL15,1),[1..5]));
# Ex08
Q8 := SmallGroup(8,4);; D4s := SmallGroup(8,3);;
for G in [S3, D4s, A4, Q8] do
  P("x.grp.actions.orbit-counting.08 | Ex08: ", StructureDescription(G), " commuting pairs=", Number(Cartesian(Elements(G),Elements(G)), p -> p[1]*p[2]=p[2]*p[1]),
    " prob=", Number(Cartesian(Elements(G),Elements(G)), p -> p[1]*p[2]=p[2]*p[1])/Size(G)^2);
od;
# Ex09
K := Group((1,2));;
P("x.grp.actions.orbit-counting.09 | Ex09(a): double coset sizes=", List(DoubleCosets(S3, K, K), Size), " fixed cosets by (12)=", Number(LeftCos(S3,K), C -> OnLeftCos(C,(1,2))=C));
Dl := [(), (1,2), (3,4), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3), (1,3,2,4), (1,4,2,3)];;
D := Group(Dl);;
P("x.grp.actions.orbit-counting.09 | Ex09(b): |<D>|=", Size(D), " D equals listed set=", Set(Dl) = Elements(D), " D = Stab of {{1,2},{3,4}}=",
  D = Stabilizer(S4, Set([[1,2],[3,4]]), OnSetsSets));
P("x.grp.actions.orbit-counting.09 | Ex09(b): double coset sizes=", List(DoubleCosets(S4, D, D), Size), " fixed counts on S4/D for elements of D=",
  List(Dl, h -> Number(LeftCos(S4,D), C -> OnLeftCos(C,h)=C)));
V := Group((1,2)(3,4),(1,3)(2,4));;
P("x.grp.actions.orbit-counting.09 | Ex09(b): (23)D(23)^-1 cap D = V: ", Intersection(D, D^(2,3)) = V, "; (23)D(23)^-1 = Stab {{1,3},{2,4}}: ",
  D^(2,3) = Stabilizer(S4, Set([[1,3],[2,4]]), OnSetsSets));
# Ex10
S5 := SymmetricGroup(5);; pairs5 := Combinations([1..5],2);;
P("x.grp.actions.orbit-counting.10 | Ex10: per class [cycle type, size, f]=", List(ConjugacyClasses(S5), c -> [CycleStructurePerm(Representative(c)), Size(c), FixCount(Representative(c), pairs5, OnSets)]));
P("x.grp.actions.orbit-counting.10 | Ex10: sum f=", Sum(Elements(S5), g -> FixCount(g, pairs5, OnSets)), " sum f^2=", Sum(Elements(S5), g -> FixCount(g, pairs5, OnSets)^2),
  " orbits on ordered pairs=", NOrb(S5, Tuples(pairs5,2), OnTuplesSets),
  " Stab({1,2}) orbit sizes=", SortedList(List(Orbits(Stabilizer(S5,[1,2],OnSets), pairs5, OnSets), Length)));
# Ex13: GL2(p) on vectors, lines, pairs of lines; l(g) distribution; char polys
for p in [2,3,5,7] do
  G := GL(2,p); vecs := Elements(GF(p)^2); lines := NormedRowVectors(GF(p)^2);
  ell := List(Elements(G), g -> Number(lines, v -> NormedRowVector(v*g) = v));
  P("x.grp.actions.orbit-counting.13 | Ex13 p=", p, ": |G|=", Size(G), " formula=", p*(p-1)^2*(p+1), " orbits on vectors=", NOrb(G, vecs, OnRight),
    " on lines=", NOrb(G, lines, OnLines), " on pairs of lines=", NOrb(G, Tuples(lines,2), OnTuples),
    " l-hist=", Collected(ell), " n0 formula=", p^2*(p-1)^2/2, " n1 formula=", (p^2-1)*(p-1), " n2 formula=", p*(p^2-1)*(p-2)/2,
    " scalars=", p-1);
  # elements with no fixed line: char polys irreducible; each irreducible monic quadratic occurs how often
  P("x.grp.actions.orbit-counting.13 | Ex13 p=", p, ": char-poly multiplicities of l=0 elements=", Collected(Collected(List(Filtered(Elements(G), g -> Number(lines, v -> NormedRowVector(v*g) = v) = 0),
    g -> CharacteristicPolynomial(g)))), " #irreducible monic quadratics=", (p^2-p)/2);
od;
# Ex14: minimal |X|; sweep subgroups of S_n (images of actions on n points) n<=5
for n in [1..5] do
  found := Filtered(List(ConjugacyClassesSubgroups(SymmetricGroup(n)), Representative),
    G -> ForAll([1..n], i -> Length(Orbit(G, i)) > 1) and ForAll(Elements(G), g -> FixPts(g,n) <> []));
  P("x.grp.actions.orbit-counting.14 | Ex14: n=", n, " subgroup classes of S_n with no global fixed point but every element fixing a point: ", List(found, G -> [Size(G), Orbits(G,[1..n])]));
od;
############################################################################
P("=== L11 11-classes-and-subgroups.md ===");
NPieces := function(G, N, x) # number of N-classes inside cl_G(x), and their sizes
  local cl; cl := AsSet(ConjugacyClass(G, x));
  return Collected(List(Set(List(cl, y -> AsSet(ConjugacyClass(N, y)))), Length)); end;
CentrOrders := G -> SortedList(List(ConjugacyClasses(G), c -> Size(Centralizer(G, Representative(c)))));
c := 0;; R := 0;; x := 0;; H := 0;; G := 0;; N := 0;;
ClassEq := G -> SortedList(List(ConjugacyClasses(G), Size));
S3 := SymmetricGroup(3);; S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; S5 := SymmetricGroup(5);; A5 := AlternatingGroup(5);;
V4 := Group((1,2)(3,4),(1,3)(2,4));;
# pair
P("grp.actions.pair-a4-in-s4-and-v4-in-a4 | pair: (123).(12)(34)=", LConj((1,2,3),(1,2)(3,4)), " (132).(12)(34)=", LConj((1,3,2),(1,2)(3,4)));
P("grp.actions.pair-a4-in-s4-and-v4-in-a4 | pair: conj of (123) by V4 elements=", List(Elements(V4), v -> LConj(v,(1,2,3))), " cl_A4((123))=", AsSet(ConjugacyClass(A4,(1,2,3))));
P("grp.actions.pair-a4-in-s4-and-v4-in-a4 | pair: pieces in A4 of S4-class of x=(12)(34): ", NPieces(S4, A4, (1,2)(3,4)), " of y=(123): ", NPieces(S4, A4, (1,2,3)),
  " ; pieces in V4 of A4-class of x: ", NPieces(A4, V4, (1,2)(3,4)));
P("grp.actions.pair-a4-in-s4-and-v4-in-a4 | pair: |C_S4(x)|=", Size(Centralizer(S4,(1,2)(3,4))), " contains (12): ", (1,2) in Centralizer(S4,(1,2)(3,4)),
  " C_S4(y)=", Elements(Centralizer(S4,(1,2,3))), " C_A4(x)=V4: ", Centralizer(A4,(1,2)(3,4)) = V4);
# eg-splitting-in-dihedral
for n in [3..12] do
  G := DihedralGroup(IsPermGroup, 2*n); R := Group(G.1);  # G.1 is the rotation of order n
  if Order(G.1) <> n then R := First(CyclicSubgroups(G), H -> Size(H) = n); fi;
  refl := Difference(Elements(G), Elements(R));
  P("grp.actions.eg-splitting-in-dihedral | eg-dihedral n=", n, ": pieces of rotation classes in R=", List(Filtered(ConjugacyClasses(G), c -> Representative(c) in R and Size(c) > 1), c -> Sum(NPieces(G,R,Representative(c)), t -> t[2])), " C(r^j)=R for all j (n odd check)=", ForAll(Filtered(Elements(R), h -> not IsOne(h)), h -> Centralizer(G,h) = R),
    " #classes of reflections=", Number(ConjugacyClasses(G), c -> not Representative(c) in R), " reflection class sizes=", List(Filtered(ConjugacyClasses(G), c -> not Representative(c) in R), Size));
od;
# eg-unit-fraction-solutions
CeilQ := function(q) local m; m := Int(q); if m < q then m := m+1; fi; return m; end;
UF := function(k, q, lo) local m, res, s;   # solutions of q = sum of k unit fractions with entries >= lo, nondecreasing
  if k = 1 then if q > 0 and NumeratorRat(q) = 1 and DenominatorRat(q) >= lo then return [[DenominatorRat(q)]]; else return []; fi; fi;
  res := [];
  for m in [Maximum(lo, CeilQ(1/q))..Int(k/q)] do
    if 1/m < q then for s in UF(k-1, q - 1/m, m) do Add(res, Concatenation([m], s)); od; fi;
  od; return res; end;
UFS := List([1..5], k -> UF(k, 1, 1));;
P("grp.actions.eg-unit-fraction-solutions | eg-unit-fractions: counts=", List(UFS, Length), " M_k=", List(UFS, l -> Maximum(Flat(l))), " k=3: ", UFS[3]);
P("grp.actions.eg-unit-fraction-solutions | eg-unit-fractions: k=4: ", UFS[4]);
P("grp.actions.eg-unit-fraction-solutions | eg-unit-fractions: M_{k+1}=M_k(M_k+1) for k=1..4: ", List([1..4], k -> Maximum(Flat(UFS[k+1])) = Maximum(Flat(UFS[k]))*(Maximum(Flat(UFS[k]))+1)));
P("grp.actions.eg-unit-fraction-solutions | eg-unit-fractions: centraliser orders S3=", CentrOrders(S3), " C3=", CentrOrders(CyclicGroup(3)),
  " (2,4,4) realised by a group of order 4: ", ForAny(AllSmallGroups(4), G -> CentrOrders(G) = [2,4,4]));
# eg-commuting-probability-examples
for G in [S3, SmallGroup(8,3), SmallGroup(8,4), DihedralGroup(10)] do
  P("grp.actions.eg-commuting-probability-examples | eg-comm-prob: ", StructureDescription(G), " |Z|=", Size(Centre(G)), " k=", NrConjugacyClasses(G), " k/|G|=", NrConjugacyClasses(G)/Size(G),
    " (|G|+|Z|)/2=", (Size(G)+Size(Centre(G)))/2);
od;
# false-conjugate-in-group-conjugate-in-subgroup
P("grp.actions.false-conjugate-in-group-conjugate-in-subgroup | false-conj-in-subgroup: (123),(132) conj in S3: ", IsConjugate(S3,(1,2,3),(1,3,2)), " in A3: ", IsConjugate(AlternatingGroup(3),(1,2,3),(1,3,2)),
  " (12).(123)=", LConj((1,2),(1,2,3)), " C_S3((123))=", Elements(Centralizer(S3,(1,2,3))));
# false-splitting-is-all-or-nothing: D6, N=<r^2>
r6 := (1,2,3,4,5,6);; s6 := (2,6)(3,5);; D6 := Group(r6, s6);; N := Group(r6^2);;
P("grp.actions.false-splitting-is-all-or-nothing | false-splitting: |D6|=", Size(D6), " N normal=", IsNormal(D6,N), " index=", Index(D6,N), " cl(r^2)=", AsSet(ConjugacyClass(D6,r6^2)),
  " pieces=", NPieces(D6,N,r6^2), " C(r^2)=<r>: ", Centralizer(D6, r6^2) = Group(r6), " |N C(r^2)|=", Size(ClosureGroup(N, Centralizer(D6,r6^2))));
# minimality sweep: orders <= 12, N normal with composite index, a class of G in N splitting into a number not 1 and not [G:N]
SplitWitness := function(G) local N, c, m, k;
  for N in NormalSubgroups(G) do m := Index(G,N);
    if m > 1 and not IsPrimeInt(m) then
      for c in ConjugacyClasses(G) do if Representative(c) in N then
        k := Index(G, ClosureGroup(N, Centralizer(G, Representative(c))));
        if k <> 1 and k <> m then return [Size(N), m, k]; fi; fi; od; fi; od;
  return fail; end;;
P("grp.actions.false-splitting-is-all-or-nothing | false-splitting minimality sweep orders 1..12: first witnesses=", Filtered(List([1..12], n -> List(AllSmallGroups(n), G -> [IdGroup(G), SplitWitness(G)])), l -> ForAny(l, t -> t[2] <> fail)));
# also check that pieces = [G : N C_G(x)] (theorem class-splitting) on D6
# false-conjugate-to-inverse
P("grp.actions.false-conjugate-to-inverse-forces-order-two | false-conj-inverse: (12)(123)(12)^-1=", LConj((1,2),(1,2,3)), " = (123)^-1: ", LConj((1,2),(1,2,3)) = (1,2,3)^-1);
# false-subgroup-has-no-more-classes: D5 and minimality (orders < 10)
D5 := DihedralGroup(IsPermGroup, 10);;
P("grp.actions.false-subgroup-has-no-more-classes | false-subgroup-more-classes: k(D5)=", NrConjugacyClasses(D5), " class sizes=", ClassEq(D5), " k(C5)=5");
MoreClassesSub := G -> ForAny(List(ConjugacyClassesSubgroups(G), Representative), H -> NrConjugacyClasses(H) > NrConjugacyClasses(G));
P("grp.actions.false-subgroup-has-no-more-classes | false-subgroup-more-classes minimality: groups of order <=10 with a subgroup having more classes: ",
  List(Filtered(Concatenation(List([1..10], AllSmallGroups)), MoreClassesSub), IdGroup));
# false-any-sum-of-divisors
P("grp.actions.false-any-sum-of-divisors-is-a-class-equation | false-sum-of-divisors: class equations of order 4: ", List(AllSmallGroups(4), ClassEq), " order 6: ", List(AllSmallGroups(6), ClassEq));
# false-every-group-has-non-trivial-centre
P("grp.actions.false-every-group-has-non-trivial-centre | false-nontrivial-centre: S3 class eq=", ClassEq(S3), " |Z|=", Size(Centre(S3)));
# false-equal-centraliser-orders: D4 r,s; Q8 i,j; minimality for non-central elements (orders < 8)
r := (1,2,3,4);; s := (2,4);; D4 := Group(r,s);;
P("grp.actions.false-equal-centraliser-orders-conjugate | false-equal-centraliser: C_D4(r)=<r>: ", Centralizer(D4,r) = Group(r), " C_D4(s)=", AsSet(Centralizer(D4,s)), " = {e,s,r^2,r^2 s}: ",
  AsSet(Centralizer(D4,s)) = AsSet([(), s, r^2, LP([r^2,s])]), " r~s: ", IsConjugate(D4,r,s));
Q8 := SmallGroup(8,4);;
P("grp.actions.false-equal-centraliser-orders-conjugate | false-equal-centraliser: Q8 non-central classes with centraliser orders=", List(Filtered(ConjugacyClasses(Q8), c -> Size(c) > 1), c -> Size(Centralizer(Q8, Representative(c)))));
EqCentNonConj := G -> ForAny(Combinations(Filtered(ConjugacyClasses(G), c -> Size(c) > 1), 2), p -> Size(p[1]) = Size(p[2]));
P("grp.actions.false-equal-centraliser-orders-conjugate | false-equal-centraliser minimality: groups of order <8 with two non-central classes of equal centraliser order: ",
  List(Filtered(Concatenation(List([1..7], AllSmallGroups)), EqCentNonConj), IdGroup), " ; order 8: ", List(Filtered(AllSmallGroups(8), EqCentNonConj), IdGroup));
# Ex01: D4, R=<r>, K={e,r^2,s,r^2 s}
R := Group(r);; K := Group(r^2, s);;
P("x.grp.actions.classes-and-subgroups.01 | Ex01: D4 classes=", List(ConjugacyClasses(D4), c -> AsSet(c)), " rs=", LP([r,s]), " r^3s=", LP([r^3,s]));
for H in [R, K] do
  P("x.grp.actions.classes-and-subgroups.01 | Ex01: H=", AsSet(H), " D4-classes in H with pieces=", List(Filtered(ConjugacyClasses(D4), c -> Representative(c) in H), c -> [AsSet(c), NPieces(D4,H,Representative(c))]),
    " k(H)=", NrConjugacyClasses(H));
od;
# Ex02: commuting probability values over groups of order <= 64; D4 x C2
vals := Set(Concatenation(List([1..64], n -> List(Filtered(AllSmallGroups(n), G -> not IsAbelian(G)), G -> NrConjugacyClasses(G)/n))));;
P("x.grp.actions.classes-and-subgroups.02 | Ex02(a): max commuting probability among non-abelian groups of order <=64 = ", Maximum(vals), " ; 3/4 occurs: ", 3/4 in vals);
G := DirectProduct(SmallGroup(8,3), CyclicGroup(2));;
P("x.grp.actions.classes-and-subgroups.02 | Ex02(b): D4xC2 |Z|=", Size(Centre(G)), " k=", NrConjugacyClasses(G), " prob=", NrConjugacyClasses(G)/16,
  " ; order-16 groups with prob 5/8: ", List(Filtered(AllSmallGroups(16), H -> NrConjugacyClasses(H)/16 = 5/8), IdGroup));
# sweep commuting-probability-bound: k <= (|G|+|Z|)/2, equality 5/8 iff [G:Z]=4, orders <= 64
bad := 0;; cnt := 0;;
for n in [1..64] do for G in AllSmallGroups(n) do if not IsAbelian(G) then cnt := cnt+1;
  if NrConjugacyClasses(G) > (n + Size(Centre(G)))/2 or ((NrConjugacyClasses(G)*8 = 5*n) <> (Index(G, Centre(G)) = 4)) then bad := bad+1; fi; fi; od; od;
P("grp.actions.commuting-probability-bound | commuting-probability-bound sweep: non-abelian groups of order <=64 checked=", cnt, " failures=", bad);
# Ex03
x := (1,2)(3,4);; y := (1,2,3);;
P("x.grp.actions.classes-and-subgroups.03 | Ex03(a): |C_S4(x)|=", Size(Centralizer(S4,x)), " |V4 C(x)|=", Size(ClosureGroup(V4, Centralizer(S4,x))), " pieces=", NPieces(S4, V4, x), " [S4:V4]=", Index(S4,V4));
P("x.grp.actions.classes-and-subgroups.03 | Ex03(b): |C_S4(y)|=", Size(Centralizer(S4,y)), " A4 C(y)=A4: ", ClosureGroup(A4, Centralizer(S4,y)) = A4, " pieces=", NPieces(S4, A4, y));
# Ex04
sig := (1,2,3,4,5);; tau := (2,3,5,4);;
P("x.grp.actions.classes-and-subgroups.04 | Ex04: A5 class sizes=", List(ConjugacyClasses(A5), Size), " sigma~sigma^2 in A5: ", IsConjugate(A5, sig, sig^2), " in S5: ", IsConjugate(S5, sig, sig^2),
  " tau sigma tau^-1=", LConj(tau, sig), " = sigma^2: ", LConj(tau,sig) = sig^2, " sign(tau)=", SignPerm(tau),
  " C_S5(sigma)=<sigma>: ", Centralizer(S5,sig) = Group(sig), " (12) in C((12)(34)): ", (1,2) in Centralizer(S5,(1,2)(3,4)), " (45) in C((123)): ", (4,5) in Centralizer(S5,(1,2,3)));
# Ex05(a): C4 {0,1}; D6 {e, s, r^2 s, r^4 s}
P("x.grp.actions.classes-and-subgroups.05 | Ex05(a): D6 class of s=", AsSet(ConjugacyClass(D6, s6)), " = {s,r^2s,r^4s}: ", AsSet(ConjugacyClass(D6,s6)) = AsSet([s6, LP([r6^2,s6]), LP([r6^4,s6])]),
  " s*(r^2 s)=", LP([s6, LP([r6^2,s6])]), " = r^-2: ", LP([s6, LP([r6^2,s6])]) = r6^-2, " r^-2 in {e}+class: ", r6^-2 in Concatenation([()], AsList(ConjugacyClass(D6,s6))));
P("x.grp.actions.classes-and-subgroups.05 | Ex05(a) smallest-order sweep: order of smallest group with a union of classes containing e, size dividing |G|, not a subgroup: ",
  First([1..8], n -> ForAny(AllSmallGroups(n), function(G) local cls; cls := Filtered(ConjugacyClasses(G), c -> not IsOne(Representative(c)));
     return ForAny(Combinations(cls), S -> (1 + Sum(S, Size)) in DivisorsInt(n) and not IsSubgroup(G, Group(Concatenation([One(G)], Concatenation(List(S, AsList))))) or
       ((1 + Sum(S, Size)) in DivisorsInt(n) and Size(Group(Concatenation([One(G)], Concatenation(List(S, AsList))))) <> 1 + Sum(S, Size))); end)));
# Ex06(a) sweep: H index 2, x in H, |C_G(x)| odd => class splits in two; (b) C4
bad := 0;; cnt := 0;;
for n in [2,4..48] do for G in AllSmallGroups(n) do
  for H in Filtered(NormalSubgroups(G), H -> Index(G,H) = 2) do
    for c in ConjugacyClasses(G) do if Representative(c) in H and IsOddInt(Size(Centralizer(G, Representative(c)))) then cnt := cnt+1;
      if Sum(NPieces(G, H, Representative(c)), t -> t[2]) <> 2 then bad := bad+1; fi; fi; od; od; od; od;
P("x.grp.actions.classes-and-subgroups.06 | Ex06(a) sweep: even orders <=48, cases with |C_G(x)| odd=", cnt, " not splitting in two=", bad);
C4 := CyclicGroup(IsPermGroup, 4);; P("Ex06(b): C4: generator conjugate to its inverse: ", IsConjugate(C4, C4.1, C4.1^-1));
# sweep of the prime-index theorem (a)/(b), orders <= 48
bad := 0;; cnt := 0;;
for n in [2..48] do for G in AllSmallGroups(n) do
  for H in Filtered(NormalSubgroups(G), H -> IsPrimeInt(Index(G,H))) do
    for c in ConjugacyClasses(G) do if Representative(c) in H then cnt := cnt+1;
      x := Representative(c);
      if IsSubset(H, Centralizer(G,x)) then
        if NPieces(G,H,x) <> [[Size(c)/Index(G,H), Index(G,H)]] then bad := bad+1; fi;
      else if NPieces(G,H,x) <> [[Size(c),1]] then bad := bad+1; fi; fi; fi; od; od; od; od;
P("grp.actions.class-in-normal-subgroup-of-prime-index | prime-index theorem sweep: orders 2..48, (G,H,class) cases=", cnt, " failures=", bad);
# Ex07 line G
P("x.grp.actions.classes-and-subgroups.07 | Ex07: (12) commutes with (12)(34): ", LP([(1,2),(1,2)(3,4)]) = LP([(1,2)(3,4),(1,2)]), " c*(123)=", LP([(1,2),(1,2,3)]),
  " commutes with x: ", LP([(2,3),(1,2)(3,4)]) = LP([(1,2)(3,4),(2,3)]));
# Ex09, Ex11(b), Ex20: S3
P("x.grp.actions.classes-and-subgroups.09 | S3: S3 centraliser orders=", CentrOrders(S3), " k=", NrConjugacyClasses(S3), " class eq=", ClassEq(S3));
P("x.grp.actions.classes-and-subgroups.11 | S3: S3 centraliser orders=", CentrOrders(S3), " k=", NrConjugacyClasses(S3), " class eq=", ClassEq(S3));
P("x.grp.actions.classes-and-subgroups.20 | S3: S3 centraliser orders=", CentrOrders(S3), " k=", NrConjugacyClasses(S3), " class eq=", ClassEq(S3));
# Ex10: affine group of F_11 with a in <3>
A := List([0..4], i -> 3^i mod 11);;
affs := List(Cartesian(A, [0..10]), ab -> PermList(List([0..10], t -> (ab[1]*t + ab[2]) mod 11 + 1)));;
G := Group(affs);; xx := PermList(List([0..10], t -> (t+1) mod 11 + 1));; N := Group(xx);;
P("x.grp.actions.classes-and-subgroups.10 | Ex10: A=", A, " |G|=", Size(G), " N normal=", IsNormal(G,N), " index=", Index(G,N), " |cl_G(x)|=", Size(ConjugacyClass(G,xx)),
  " pieces in N=", NPieces(G,N,xx), " C_G(x)=N: ", Centralizer(G,xx) = N,
  " class = translations by A: ", AsSet(ConjugacyClass(G,xx)) = AsSet(List(A, a -> PermList(List([0..10], t -> (t+a) mod 11 + 1)))));
# Ex14: smallest G with index-2 H, G\H one class, H not cyclic
Ex14ok := function(G) return ForAny(Filtered(NormalSubgroups(G), H -> Index(G,H) = 2), H -> not IsCyclic(H) and
  Number(ConjugacyClasses(G), c -> not Representative(c) in H) = 1); end;;
P("x.grp.actions.classes-and-subgroups.14 | Ex14: orders <=18 with such (G,H): ", List(Filtered(Concatenation(List([2,4..18], AllSmallGroups)), Ex14ok), G -> [IdGroup(G), StructureDescription(G), ClassEq(G)]));
# sweep complement-of-index-two theorem (i)<=>(ii), part 3, orders <=48
bad := 0;; cnt := 0;;
for n in [2,4..48] do for G in AllSmallGroups(n) do for H in Filtered(NormalSubgroups(G), H -> Index(G,H) = 2) do cnt := cnt+1;
  c1 := ForAll(Filtered(Elements(H), h -> not IsOne(h)), h -> IsSubset(H, Centralizer(G,h)));
  c2 := Number(ConjugacyClasses(G), c -> not Representative(c) in H) = 1;
  if c1 <> c2 then bad := bad+1; fi;
  if c1 and not ForAll(Difference(Elements(G), Elements(H)), a -> Size(Centralizer(G,a)) = 2) then bad := bad+1; fi;
  if c1 and not (IsAbelian(H) and IsOddInt(Size(H))) then bad := bad+1; fi; od; od; od;
P("grp.actions.complement-of-index-two-is-one-class | complement-of-index-two sweep (incl. Ex13(a)(b) consequences): orders <=48, (G,H) pairs=", cnt, " failures=", bad);
# self-inverse-classes sweep orders <= 64
bad := 0;;
for n in [1..64] do for G in AllSmallGroups(n) do
  si := Number(ConjugacyClasses(G), c -> not IsOne(Representative(c)) and Inverse(Representative(c)) in c);
  if (IsOddInt(n) and si <> 0) or (IsEvenInt(n) and si = 0) then bad := bad+1; fi; od; od;
P("grp.actions.self-inverse-classes | self-inverse-classes sweep orders <=64: failures=", bad);
# Ex11(a) sweep: odd order => odd k
P("x.grp.actions.classes-and-subgroups.11 | Ex11(a) sweep odd orders <=99: groups with even k=", Number(Concatenation(List([1,3..99], AllSmallGroups)), G -> IsEvenInt(NrConjugacyClasses(G))));
# few-classes and Ex16: groups with k = 1..4 classes, orders <= M_k (1,2,6,42)
for k in [1..4] do
  P("grp.actions.few-classes | few-classes/Ex16: groups with k=", k, " classes, order <= ", Maximum(Flat(UFS[k])), ": ",
    List(Filtered(Concatenation(List([1..Maximum(Flat(UFS[k]))], AllSmallGroups)), G -> NrConjugacyClasses(G) = k), G -> [IdGroup(G), StructureDescription(G), CentrOrders(G)]));
od;
P("x.grp.actions.classes-and-subgroups.16 | Ex16(a): survivors of divisibility test=", Length(Filtered(UFS[4], m -> ForAll(m, a -> m[4] mod a = 0))), " failures=", Filtered(UFS[4], m -> not ForAll(m, a -> m[4] mod a = 0)));
P("x.grp.actions.classes-and-subgroups.16 | Ex16 (what else): centraliser orders S4=", CentrOrders(S4), " A5=", CentrOrders(A5), " in the 147 list: ", CentrOrders(S4) in UFS[5], CentrOrders(A5) in UFS[5]);
# Ex18
P("x.grp.actions.classes-and-subgroups.18 | Ex18: class equations realised: order 8: ", Set(List(AllSmallGroups(8), ClassEq)), " order 10: ", Set(List(AllSmallGroups(10), ClassEq)),
  " order 4: ", Set(List(AllSmallGroups(4), ClassEq)), " order 6: ", Set(List(AllSmallGroups(6), ClassEq)), " S4: ", ClassEq(S4),
  " order 24 with [1,3,6,6,8]: ", List(Filtered(AllSmallGroups(24), G -> ClassEq(G) = [1,3,6,6,8]), StructureDescription));
surv := Filtered(UFS[4], m -> ForAll(m, a -> m[4] mod a = 0));;
P("x.grp.actions.classes-and-subgroups.16 | Ex16(c): survivors with z=#entries equal to m4: ", List(surv, m -> [m, Number(m, a -> a = m[4])]));
############################################################################
P("=== L12 12-colourings.md ===");
SetInfoLevel(InfoWarning, 0);
NC := function(g, n) return Length(Cycles(g, [1..n])); end;          # cycles incl. fixed points
CycType := function(g, n) return SortedList(List(Cycles(g, [1..n]), Length)); end;
CycIndex := function(G, n) return Collected(List(Elements(G), g -> CycType(g, n))); end;
CountCol := function(G, n, k) return Sum(Elements(G), g -> k^NC(g, n)) / Size(G); end;
ColOrbits := function(G, n, k) return Orbits(G, Tuples([1..k], n), Permuted); end;
Rot := function(n, j) return PermList(List([0..n-1], i -> (i + j) mod n + 1)); end;   # bead i -> i+j, beads 0..n-1 as points 1..n
Ref := function(n, a) return PermList(List([0..n-1], i -> (a - i) mod n + 1)); end;   # bead i -> a-i
Cn := n -> Group(Concatenation([()], List([0..n-1], j -> Rot(n,j))));
Dn := n -> Group(Concatenation([()], List([0..n-1], j -> Rot(n,j)), List([0..n-1], a -> Ref(n,a))));
BlackSet := function(n, S) return List([0..n-1], i -> 1 + Number(S, x -> x = i)); end;  # colour 2 = black
# pair
for n in [4, 6] do
  P("grp.actions.pair-necklaces-and-bracelets | pair n=", n, ": fixed by rotations r^0..=", List([0..n-1], j -> 2^NC(Rot(n,j), n)), " by reflections s_0..=", List([0..n-1], a -> 2^NC(Ref(n,a), n)),
    " necklaces=", Length(ColOrbits(Cn(n), n, 2)), " bracelets=", Length(ColOrbits(Dn(n), n, 2)), " |Dn|=", Size(Dn(n)));
od;
P("grp.actions.pair-necklaces-and-bracelets | pair n=6: rotation cycle counts=", List([0..5], j -> NC(Rot(6,j),6)), " s_0.{0,1,3} black beads=",
  Filtered([0..5], i -> Permuted(BlackSet(6,[0,1,3]), Ref(6,0))[i+1] = 2), " {0,1,3} and {0,2,3} same necklace: ",
  BlackSet(6,[0,2,3]) in Orbit(Cn(6), BlackSet(6,[0,1,3]), Permuted), " same bracelet: ", BlackSet(6,[0,2,3]) in Orbit(Dn(6), BlackSet(6,[0,1,3]), Permuted));
P("grp.actions.pair-necklaces-and-bracelets | pair: s_a = r^a s_0 (lesson order) for n=6: ", ForAll([0..5], a -> Ref(6,a) = LP([Rot(6,a), Ref(6,0)])));
# eg-necklace-table, by direct orbit counting and by the formulas
for k in [2,3] do
  P("grp.actions.eg-necklace-table | eg-necklace-table k=", k, ": necklaces n=3..7: ", List([3..7], n -> Length(ColOrbits(Cn(n), n, k))), " bracelets: ", List([3..7], n -> Length(ColOrbits(Dn(n), n, k))));
od;
P("grp.actions.eg-necklace-table | eg-necklace-table: N(6,3) formula=", (729 + 27 + 2*9 + 2*3)/6, " B=", 130/2 + (27+81)/4, " N(7,2)=", (2^7-2)/7+2, " B(7,2)=", 10 + 2^4/2,
  " [1,2,3] and [1,3,2] same necklace: ", [1,3,2] in Orbit(Cn(3), [1,2,3], Permuted));
# eg-cycle-indices
P("grp.actions.eg-cycle-indices | eg-cycle-indices: C4=", CycIndex(Cn(4),4), " D4=", CycIndex(Dn(4),4));
for n in [3..10] do
  P("grp.actions.eg-cycle-indices | eg-cycle-indices: D_n n=", n, " reflection cycle types=", Collected(List([0..n-1], a -> CycType(Ref(n,a),n))),
    " C_n formula ok: ", CycIndex(Cn(n),n) = Collected(Concatenation(List(DivisorsInt(n), d -> List([1..Phi(d)], i -> List([1..n/d], t -> d))))));
od;
CubeF := Image(ActionHomomorphism(Cube, faces, OnRow));; CubeV := Image(ActionHomomorphism(Cube, verts, OnRow));;
CubeE := Image(ActionHomomorphism(Cube, edges, OnEdge));;
P("grp.actions.eg-cycle-indices | eg-cycle-indices: cube on faces=", CycIndex(CubeF, 6), " faithful: ", Size(CubeF) = 24);
# eg-six-bead-inventory
P("grp.actions.eg-six-bead-inventory | eg-six-bead-inventory: necklaces of 6 by #black 0..6: ", List([0..6], m -> Number(ColOrbits(Cn(6),6,2), o -> Number(o[1], c -> c = 2) = m)),
  " two black: ", List(Filtered(ColOrbits(Cn(6),6,2), o -> Number(o[1], c -> c=2) = 2), o -> Filtered([0..5], i -> o[1][i+1] = 2)));
# eg-cube-numbers
P("grp.actions.eg-cube-numbers | eg-cube-numbers: faces k=2: ", CountCol(CubeF,6,2), " k=3: ", CountCol(CubeF,6,3), " by #black: ",
  List([0..6], m -> Number(ColOrbits(CubeF,6,2), o -> Number(o[1], c -> c=2) = m)), " vertices k=2: ", CountCol(CubeV,8,2),
  " (orbits directly: ", Length(ColOrbits(CubeV,8,2)), ") edges k=2: ", CountCol(CubeE,12,2), " 6!/24=", Factorial(6)/24);
P("grp.actions.eg-cube-numbers | eg-cube-numbers: sums by class: faces k=2 ", Sum(Elements(CubeF), g -> 2^NC(g,6)), " k=3 ", Sum(Elements(CubeF), g -> 3^NC(g,6)),
  " vertices ", Sum(Elements(CubeV), g -> 2^NC(g,8)), " edges ", Sum(Elements(CubeE), g -> 2^NC(g,12)),
  " vertex cycle index=", CycIndex(CubeV,8), " edge cycle index=", CycIndex(CubeE,12));
# two black faces / three black faces descriptions
twoB := Filtered(ColOrbits(CubeF,6,2), o -> Number(o[1], c -> c=2) = 2);;
P("grp.actions.eg-cube-numbers | eg-cube-numbers: two black faces orbits: opposite? ", List(twoB, o -> (function(c) local i; i := Filtered([1..6], j -> c[j]=2); return faces[i[1]] = -faces[i[2]]; end)(o[1])));
# eg-tetrahedron
tv := [[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]];;
SignedPerms := Concatenation(List(Elements(SymmetricGroup(3)), p -> List(Tuples([-1,1],3), e -> List([1..3], i -> e[i]*PermutationMat(p,3)[i]))));;
Tet := Filtered(SignedPerms, M -> ForAll(tv, v -> v*M in tv));;
TetRot := Filtered(Tet, M -> DeterminantMat(M) = 1);;
TR := Group(List(TetRot, M -> PermList(List(tv, v -> Position(tv, v*M)))));; TF := Group(List(Tet, M -> PermList(List(tv, v -> Position(tv, v*M)))));;
P("grp.actions.eg-tetrahedron | eg-tetrahedron: #signed perms preserving vertices=", Length(Tet), " rotations=", Length(TetRot), " |rot image|=", Size(TR), " |full image|=", Size(TF),
  " rot cycle index=", CycIndex(TR,4), " counts k=2,3,4 rot: ", List([2,3,4], k -> CountCol(TR,4,k)), " full: ", List([2,3,4], k -> CountCol(TF,4,k)),
  " formula (k^4+11k^2)/12: ", List([2,3,4], k -> (k^4+11*k^2)/12), " binom(k+3,4): ", List([2,3,4], k -> Binomial(k+3,4)));
P("grp.actions.eg-tetrahedron | eg-tetrahedron: (a,b,c)->(c,a,b) as matrix fixes (1,1,1) and cycles others: ", List(tv, v -> v*TransposedMat([[0,0,1],[1,0,0],[0,1,0]])),
  " injective 4-colourings up to rot=", Length(Orbits(TR, PermutationsList([1..4]), Permuted)), " up to all=", Length(Orbits(TF, PermutationsList([1..4]), Permuted)));
# eg-dodecahedron: A5 on the 12 cosets of a C5 (face stabiliser)
A5 := AlternatingGroup(5);; C5 := Group((1,2,3,4,5));;
Dod := Image(FactorCosetAction(A5, C5));;
P("grp.actions.eg-dodecahedron | eg-dodecahedron: degree=", NrMovedPoints(Dod), " cycle index=", CycIndex(Dod,12), " k=2 count=", CountCol(Dod,12,2),
  " formula=", List([2,3], k -> (k^12 + 15*k^6 + 44*k^4)/60), " k=3 count=", CountCol(Dod,12,3));
# eg-neighbouring-beads-differ
proper := Filtered(Tuples([1..3],4), c -> ForAll([1..4], i -> c[i] <> c[i mod 4 + 1]));;
P("grp.actions.eg-neighbouring-beads-differ | eg-neighbouring-beads: proper colourings=", Length(proper), " fixed by r^0..r^3=", List([0..3], j -> Number(proper, c -> Permuted(c, Rot(4,j)) = c)),
  " necklaces=", Length(Orbits(Cn(4), proper, Permuted)), " all necklaces 4 beads 3 colours=", CountCol(Cn(4),4,3));
# false-divide-by-order
P("grp.actions.false-divide-by-the-order-of-the-group | false-divide: C2 on 2 beads 2 colours orbits=", Length(ColOrbits(Group((1,2)),2,2)));
# false-reflections-halve: n=3 k=2 and S=2B-N formula sweep
P("grp.actions.false-reflections-halve-the-count | false-reflections-halve: n=3: N=", Length(ColOrbits(Cn(3),3,2)), " B=", Length(ColOrbits(Dn(3),3,2)));
okS := true;;
for k in [2,3] do for n in [3..9] do
  Nn := Length(ColOrbits(Cn(n),n,k)); Bb := Length(ColOrbits(Dn(n),n,k));
  if IsOddInt(n) then Sf := k^((n+1)/2); else Sf := (k^(n/2) + k^(n/2+1))/2; fi;
  if 2*Bb - Nn <> Sf then okS := false; P("  S mismatch n=", n, " k=", k); fi;
  # S = number of necklaces equal to their mirror image
  if 2*Bb - Nn <> Number(ColOrbits(Cn(n),n,k), o -> Permuted(o[1], Ref(n,0)) in o) then okS := false; fi;
od; od;
P("grp.actions.false-reflections-halve-the-count | false-reflections-halve: S=2B-N formula and S = #self-mirror necklaces, n=3..9 (k=2), 3..9 (k=3): ", okS);
# false-two-colour-necklaces-are-symmetric
P("grp.actions.false-two-colour-necklaces-are-symmetric | false-two-colour-symmetric: n=1..6 necklaces=", List([1..6], n -> Length(ColOrbits(Cn(n),n,2))), " bracelets=",
  List([1..6], n -> Length(ColOrbits(Dn(n),n,2))));
# false-count-depends-only-on-group
Vreg := Group((1,2)(3,4),(1,3)(2,4));; Vnon := Group((1,2),(3,4));;
P("grp.actions.false-count-depends-only-on-the-group | false-count-depends: V4 regular=", CountCol(Vreg,4,2), " V4 other=", CountCol(Vnon,4,2), " fixed sums=", [Sum(Elements(Vreg), g -> 2^NC(g,4)), Sum(Elements(Vnon), g -> 2^NC(g,4))]);
S4E := Image(ActionHomomorphism(SymmetricGroup(4), Combinations([1..4],2), OnSets));;
P("grp.actions.false-count-depends-only-on-the-group | false-count-depends: S4 on tetra edges cycle index=", CycIndex(S4E,6), " count=", CountCol(S4E,6,2), " cube faces count=", CountCol(CubeF,6,2),
  " Cube rot group ~ S4: ", IdGroup(CubeF) = IdGroup(SymmetricGroup(4)));
# false-distinct-colourings-without-faithful: D4 on the two diagonals
r := (1,2,3,4);; s := (2,4);; D4 := Group(r,s);; diags := [[1,3],[2,4]];;
Dg := Image(ActionHomomorphism(D4, diags, OnSets));;
P("grp.actions.false-distinct-colourings-without-faithful | false-distinct-without-faithful: kernel on diagonals=", Elements(Kernel(ActionHomomorphism(D4, diags, OnSets))), " orbits on injective 2-colourings=",
  Length(Orbits(Dg, PermutationsList([1,2]), Permuted)));
# Ex01
P("x.grp.actions.colourings.01 | Ex01: N(7,2)=", CountCol(Cn(7),7,2), " N(7,3)=", CountCol(Cn(7),7,3), " N(5,3)=", CountCol(Cn(5),5,3));
# Ex02
D6 := Dn(6);;
two := Filtered(Tuples([1,2],6), c -> Number(c, x -> x = 2) = 2);;
P("x.grp.actions.colourings.02 | Ex02: (a) ", CountCol(D6,6,2), " (b) ", Length(Orbits(D6, two, Permuted)), " fixed sum=", Sum(Elements(D6), g -> Number(two, c -> Permuted(c,g) = c)), " (c) ", CountCol(D6,6,3));
# Ex04: r^j has gcd(n,j) cycles of length n/gcd
P("x.grp.actions.colourings.04 | Ex04 sweep n<=20: ", ForAll([1..20], n -> ForAll([0..n-1], j -> CycType(Rot(n,j),n) = List([1..Gcd(n,j)], t -> n/Gcd(n,j)))));
# Ex05: edge half turn (a,b,c)->(b,a,-c) on faces; wrong and right sums
eh := [[0,1,0],[1,0,0],[0,0,-1]];;
P("x.grp.actions.colourings.05 | Ex05: edge half turn face cycles=", Cycles(PermList(List(faces, f -> Position(faces, f*eh))), [1..6]), " faces=", faces,
  " wrong sum/24=", (2^6 + 6*2^3 + 3*2^4 + 8*2^2 + 6*2^4)/24, " right=", (64+48+48+32+48)/24);
# Ex06
P("x.grp.actions.colourings.06 | Ex06(a): n=1..5 N=B: ", List([1..5], n -> Length(ColOrbits(Cn(n),n,2)) = Length(ColOrbits(Dn(n),n,2))));
P("x.grp.actions.colourings.06 | Ex06(c): D4 on diagonals counts k=1..5: ", List([1..5], k -> CountCol(Dg,2,k)*1), " = (k^2+k)/2 with |D4|=8: ",
  List([1..5], k -> Sum(Elements(D4), g -> k^Length(Cycles(Image(ActionHomomorphism(D4,diags,OnSets),g),[1,2])))/8), " vs ", List([1..5], k -> (k^2+k)/2));
# Ex06(e) sweep: groups of prime order p acting on n points with no global fixed point
okE := true;;
for p in [2,3,5] do for m in [1..3] do
  G := Group(Product(List([0..m-1], t -> CycleFromList([1..p] + t*p))));
  for k in [2,3] do if k^(p*m) <= 20000 and Length(ColOrbits(G, p*m, k)) <> (k^(p*m) - k^m)/p + k^m then okE := false; fi; od; od; od;
P("x.grp.actions.colourings.06 | Ex06(e) check p=2,3,5, n=p*m (m<=3), k=2,3 with k^n<=20000: ", okE);
# Ex07
P("x.grp.actions.colourings.07 | Ex07: (a) 3R3B=", Length(Orbits(CubeF, Filtered(Tuples([1,2],6), c -> Number(c, x->x=1)=3), Permuted)),
  " (b) 2R2B2G=", Length(Orbits(CubeF, Filtered(Tuples([1,2,3],6), c -> List([1,2,3], j -> Number(c, x->x=j)) = [2,2,2]), Permuted)),
  " (c) numberings=", Length(Orbits(CubeF, PermutationsList([1..6]), Permuted)));
opp := List([1..6], i -> Position(faces, -faces[i]));;
dice := Filtered(PermutationsList([1..6]), c -> ForAll([1..6], i -> c[i] + c[opp[i]] = 7));;
P("x.grp.actions.colourings.07 | Ex07(d): dice numberings=", Length(dice), " up to rotation=", Length(Orbits(CubeF, dice, Permuted)));
# Ex08
D5 := Dn(5);;
P("x.grp.actions.colourings.08 | Ex08: cycle index=", CycIndex(D5,5), " k=3: ", CountCol(D5,5,3), " by #black: ", List([0..5], m -> Number(ColOrbits(D5,5,2), o -> Number(o[1], c->c=2) = m)));
# Ex09: 2x2 and 3x3 board under D4
Board := function(m) local cells, q, t; cells := Tuples([1..m],2);
  q := PermList(List(cells, c -> Position(cells, [c[2], m+1-c[1]]))); t := PermList(List(cells, c -> Position(cells, [c[2], c[1]])));
  return Group(q, t); end;;
P("x.grp.actions.colourings.09 | Ex09: 2x2: ", CountCol(Board(2),4,2), " 3x3: ", CountCol(Board(3),9,2), " |group|=", Size(Board(3)), " 3x3 cycle index=", CycIndex(Board(3),9));
# Ex10: smallest n with a necklace differing from its mirror image
for k in [2,3] do
  P("x.grp.actions.colourings.10 | Ex10 k=", k, ": smallest n with N<>B: ", First([1..10], n -> Length(ColOrbits(Cn(n),n,k)) <> Length(ColOrbits(Dn(n),n,k))));
od;
P("x.grp.actions.colourings.10 | Ex10: necklace {0,1,3}: mirror in its necklace? ", Permuted(BlackSet(6,[0,1,3]), Ref(6,0)) in Orbit(Cn(6), BlackSet(6,[0,1,3]), Permuted),
  " ; [1,2,3] n=3 k=3: mirror in necklace? ", Permuted([1,2,3], Ref(3,0)) in Orbit(Cn(3), [1,2,3], Permuted),
  " N(3,3)=", CountCol(Cn(3),3,3), " B(3,3)=", CountCol(Dn(3),3,3));
# Ex11: graphs on 5 vertices
E5 := Combinations([1..5],2);; S5E := Image(ActionHomomorphism(SymmetricGroup(5), E5, OnSets));;
gorb := ColOrbits(S5E, 10, 2);;
P("x.grp.actions.colourings.11 | Ex11: classes=", Length(gorb), " formula count=", CountCol(S5E,10,2), " by #edges 0..10: ", List([0..10], m -> Number(gorb, o -> Number(o[1], c->c=2) = m)));
P("x.grp.actions.colourings.11 | Ex11: c by class of S5: ", List(ConjugacyClasses(SymmetricGroup(5)), cl -> [CycleStructurePerm(Representative(cl)), Size(cl),
  Length(Cycles(Image(ActionHomomorphism(SymmetricGroup(5),E5,OnSets), Representative(cl)), [1..10]))]));
# Ex14: rotations x colour swap on face colourings
cols6 := Tuples([1,2],6);;
OnSwap := function(c, x) local d; d := Permuted(c, x[1]); if x[2] = -1 then d := List(d, v -> 3 - v); fi; return d; end;;
GS := DirectProduct(CubeF, Group((7,8)));;
OnFC := function(c, g) local d; d := Permuted(c, RestrictedPerm(g, [1..6])); if 7^g = 8 then d := List(d, v -> 3 - v); fi; return d; end;;
P("x.grp.actions.colourings.14 | Ex14: |G x C2|=", Size(GS), " orbits=", Length(Orbits(GS, cols6, OnFC)),
  " fixed by (g,swap) total=", Sum(Filtered(Elements(GS), g -> 7^g = 8), g -> Number(cols6, c -> OnFC(c,g) = c)));
# Ex15
for n in [6,7,8] do
  orbsN := ColOrbits(Cn(n), n, 2);
  asym := Filtered(orbsN, o -> not Permuted(o[1], Ref(n,0)) in o);
  P("x.grp.actions.colourings.15 | Ex15 n=", n, ": N=", Length(orbsN), " B=", Length(ColOrbits(Dn(n),n,2)), " pairs=", Length(asym)/2, " by #black: ",
    Collected(List(asym, o -> Number(o[1], c -> c=2))), " (each pair counted twice)",
    " black sets of asym necklaces: ", List(asym, o -> Filtered([0..n-1], i -> Minimum(o)[i+1] = 2)));
od;
Gaps := function(S, n) local t; t := List([1..Length(S)], i -> (S[i mod Length(S) + 1] - S[i] - 1) mod n); return t; end;;
ok3 := true;;
for n in [3..14] do for o in ColOrbits(Cn(n), n, 2) do
  if Number(o[1], c -> c=2) = 3 then
    if (not Permuted(o[1], Ref(n,0)) in o) <> (Length(Set(Gaps(Filtered([0..n-1], i -> o[1][i+1]=2), n))) = 3) then ok3 := false; fi; fi; od; od;
P("x.grp.actions.colourings.15 | Ex15(c) sweep n=3..14 (three black beads: differs from mirror iff gaps all different): ", ok3);
P("x.grp.actions.colourings.15 | Ex15 what-else: S=2B-N for n=3..14 vs 2^((n+1)/2) odd / 3*2^(n/2-1) even: ",
  ForAll([3..14], n -> 2*CountCol(Dn(n),n,2) - CountCol(Cn(n),n,2) = (function(n) if IsOddInt(n) then return 2^((n+1)/2); else return 3*2^(n/2-1); fi; end)(n)));
P("x.grp.actions.colourings.15 | Ex15(d): 4-gap sequences sum 4 up to rotation: ", Length(Set(List(Filtered(Tuples([0..4],4), t -> Sum(t)=4), t -> Minimum(List([0..3], i -> Concatenation(t{[i+1..4]}, t{[1..i]})))))));
############################################################################
P("===== supplement: units of lessons 01-09 not covered above");
SetInfoLevel(InfoWarning, 1);
# 01-actions.md
xr := IndeterminatesOfPolynomialRing(PolynomialRing(Rationals, 3));;
f1 := xr[1]^2*xr[2];;
P("grp.actions.eg-permuting-variables: (123).x1^2x2 = ", OnIndeterminates(f1, (1,2,3)),
  "; left-action law sigma.(tau.f) = (sigma tau).f for all sigma,tau in S3, f = x1^2 x2 + 3 x1 x3^4 (lesson product): ",
  ForAll(SymmetricGroup(3), s -> ForAll(SymmetricGroup(3), t -> OnIndeterminates(OnIndeterminates(xr[1]^2*xr[2] + 3*xr[1]*xr[3]^4, t), s) =
      OnIndeterminates(xr[1]^2*xr[2] + 3*xr[1]*xr[3]^4, LP([s,t])))),
  "; elements fixing x1,x2,x3: ", Filtered(SymmetricGroup(3), s -> ForAll(xr, v -> OnIndeterminates(v, s) = v)),
  "; x1+x2+x3 and x1x2x3 fixed by S3: ", ForAll(SymmetricGroup(3), s -> OnIndeterminates(Sum(xr), s) = Sum(xr) and OnIndeterminates(Product(xr), s) = Product(xr)));
P("grp.actions.false-faithful-moves-every-point: <(1,2)> on 3 points kernel=", Elements(Kernel(ActionHomomorphism(Group((1,2)), [1..3]))),
  " fixed points of (1,2)=", FixPts((1,2), 3), "; D5 reflections fixing a vertex: ",
  Number(Filtered(DihedralGroup(IsPermGroup, 10), g -> Order(g) = 2), g -> FixPts(g, 5) <> []), " of ", Number(DihedralGroup(IsPermGroup, 10), g -> Order(g) = 2));
P("grp.actions.false-fix-of-product: t=(1,2) on 2 points: Fix(t*t)=", FixPts((1,2)^2, 2), " Fix(t) cap Fix(t)=", Intersection(FixPts((1,2),2), FixPts((1,2),2)));
# Ex04: maps G x X -> X with (gh).x = g.(h.x): (a) constant map; (b) sweep: if x -> e.x is injective then e.x = x
Ex04sweep := function(G, n) local els, maps, m, cnt, bad, act, ok, e, g, h, x;
  els := Elements(G); cnt := 0; bad := 0; e := Position(els, One(G));
  for m in Tuples([1..n], Length(els)*n) do
    act := function(gi, x) return m[(gi-1)*n + x]; end;
    ok := ForAll([1..Length(els)], gi -> ForAll([1..Length(els)], hi -> ForAll([1..n], x ->
            act(Position(els, LP([els[gi], els[hi]])), x) = act(gi, act(hi, x)))));
    if ok and Length(Set(List([1..n], x -> act(e, x)))) = n then cnt := cnt + 1;
      if ForAny([1..n], x -> act(e, x) <> x) then bad := bad + 1; fi; fi;
  od; return [cnt, bad]; end;;
P("x.grp.actions.actions.04: (a) constant map g.x=p on {p,q}, G=C2: law holds and e.q=p: true by construction; ",
  "(b) sweep [laws-and-e-injective maps, of which e.x<>x somewhere]: C2 on 3 points ", Ex04sweep(CyclicGroup(IsPermGroup,2), 3),
  ", C3 on 2 points ", Ex04sweep(CyclicGroup(IsPermGroup,3), 2), ", C2 on 2 points ", Ex04sweep(CyclicGroup(IsPermGroup,2), 2));
# 02-orbit-stabiliser.md
C2on3 := Group((1,2));;
P("grp.actions.false-all-orbits-same-size: <(1,2)> on 3 points orbits=", Orbits(C2on3, [1..3]), " |G_1|=", Size(Stabilizer(C2on3, 1)), " |G_3|=", Size(Stabilizer(C2on3, 3)));
P("grp.actions.false-orbit-size-divides-set: orbit sizes ", List(Orbits(C2on3, [1..3]), Length), " in a set of size 3");
cells := Tuples([-1,0,1],2);; q := PermList(List(cells, c -> Position(cells, [-c[2],c[1]])));;
corner := Position(cells, [1,1]);; side := Position(cells, [1,0]);;
P("grp.actions.false-equal-stabilisers-same-orbit: trivial action of C2 on 2 points: stabilisers ", List([1,2], i -> Size(Stabilizer(C2on3, i, function(x,g) return x; end))),
  " orbits ", Orbits(C2on3, [1,2], function(x,g) return x; end), "; grid under quarter turns: |Stab(corner)|=", Size(Stabilizer(Group(q), corner)),
  " |Stab(side)|=", Size(Stabilizer(Group(q), side)), " same orbit: ", side in Orbit(Group(q), corner));
# 03-transitive-and-regular.md
P("grp.actions.false-abelian-faithful-is-free: <(1,2)> on 3 points faithful: ", Size(Kernel(ActionHomomorphism(C2on3, [1..3]))) = 1,
  " Stab(3)=", Elements(Stabilizer(C2on3, 3)), "; C2 on one point: transitive, stabiliser order ", Size(CyclicGroup(2)));
W := Group((1,2),(3,4));;
P("x.grp.actions.transitive-and-regular.08: (c) <(12),(34)> on 4 points: faithful ", Size(Kernel(ActionHomomorphism(W,[1..4]))) = 1,
  " orbits ", Orbits(W,[1..4]), " (34) fixes 1: ", 1^(3,4) = 1);
# (a),(b) sweep: actions of G on |G| points, as multisets of coset spaces G/H with indices summing to |G|
Ex08sweep := function(maxn) local n, G, reps, combos, bad, cnt, c, free, trans;
  bad := 0; cnt := 0;
  for n in [1..maxn] do for G in AllSmallGroups(n) do
    reps := List(ConjugacyClassesSubgroups(G), Representative);
    combos := Filtered(UnorderedTuples([1..Length(reps)], 1), t -> true);
    for c in Concatenation(List([1..n], k -> UnorderedTuples([1..Length(reps)], k))) do
      if Sum(c, i -> Index(G, reps[i])) = n then cnt := cnt + 1;
        free := ForAll(c, i -> Size(reps[i]) = 1); trans := Length(c) = 1;
        if free <> trans then bad := bad + 1; fi; fi; od; od; od;
  return [cnt, bad]; end;;
P("x.grp.actions.transitive-and-regular.08: (a),(b) sweep over all actions of groups of order <=8 on |G| points [actions, with free<>transitive]: ", Ex08sweep(8));
P("x.grp.actions.transitive-and-regular.11: (b) <(1,2)> on 3 points faithful, not free: ", Size(Stabilizer(C2on3,3)) > 1,
  "; (c) transitive actions of C_p (p<=11) on >=2 points are regular: ",
  ForAll(Filtered([2..11], IsPrimeInt), function(p) local Cp; Cp := CyclicGroup(p); return ForAll(List(ConjugacyClassesSubgroups(Cp), Representative), H -> Index(Cp, H) < 2 or Size(H) = 1); end));
# 04-actions-on-cosets.md
C2r := Group((1,2));;
P("grp.actions.false-isomorphism-of-actions-is-unique: automorphisms of C2 acting on itself = centraliser in Sym(2): ", Size(Centralizer(SymmetricGroup(2), C2r)));
P("grp.actions.false-there-is-always-an-equivariant-map: equivariant maps from one point (trivial C2-action) to C2 regular: ",
  Number([1,2], y -> y^(1,2) = y), "; from C2 regular to one point: 1 (constant map)");
EquivMaps := function(G, X, actX, Y, actY) local gens;
  gens := GeneratorsOfGroup(G);
  return Filtered(Tuples([1..Length(Y)], Length(X)), f -> ForAll(gens, g -> ForAll([1..Length(X)], i ->
     f[Position(X, actX(X[i], g))] = Position(Y, actY(Y[f[i]], g))))); end;;
Ex06sweep := function(G) local reps, H, K, X, Y, fs, f, a, b, c, n;
  reps := List(ConjugacyClassesSubgroups(G), Representative); a := 0; b := 0; c := 0; n := 0;
  for H in reps do for K in reps do
    X := RightCosets(G, H); Y := RightCosets(G, K);
    if Length(Y)^Length(X) <= 50000 then
      for f in EquivMaps(G, X, OnRight, Y, OnRight) do n := n + 1;
        if ForAll([1..Length(X)], i -> Stabilizer(G, X[i], OnRight) = Stabilizer(G, Y[f[i]], OnRight)) and Length(Set(f)) < Length(f) then b := b + 1; fi;
        if Length(Set(f)) < Length(Y) then c := c + 1; fi;
      od; fi; od; od;
  return [n, b, c]; end;;
P("x.grp.actions.actions-on-cosets.06: (a) trivial actions X={1,2} -> Y={1}: stabilisers all G, map not injective; ",
  "(b),(c) sweep of equivariant maps between transitive coset spaces (GAP right cosets, an equivalent model), S3, D4, A4 with |Y|^|X|<=50000 ",
  "[maps, counterexamples to (b), to (c)]: ", List([SymmetricGroup(3), DihedralGroup(IsPermGroup,8), AlternatingGroup(4)], Ex06sweep));
# 05-n-factorial.md
C3 := CyclicGroup(IsPermGroup, 3);;
P("grp.actions.false-index-of-core-is-n-factorial: C3, H=1: index ", Index(C3, TrivialSubgroup(C3)), " core index ", Index(C3, Core(C3, TrivialSubgroup(C3))));
# 06-class-equation.md
P("x.grp.actions.class-equation.03: groups of order 2..40: conjugation transitive for none: ",
  ForAll([2..40], n -> ForAll(AllSmallGroups(n), G -> NrConjugacyClasses(G) > 1)),
  "; left multiplication transitive for all (regular representation): ", ForAll([2..40], n -> ForAll(AllSmallGroups(n), G -> Length(Orbits(G, Elements(G), function(x,g) return g^-1*x; end)) = 1)));
# 07-subgroups-and-subsets.md
Aff := function(a, b) return [[a, b], [0, 1]]; end;;   # x -> a x + b on columns (x,1): composition = matrix product
g2 := Aff(2, 0);;
P("grp.actions.false-conjugate-inside-means-normalises: g t_m g^-1 = t_2m for m=-3..3: ", ForAll([-3..3], m -> g2*Aff(1,m)*g2^-1 = Aff(1,2*m)),
  "; g^-1 t_1 g = ", g2^-1*Aff(1,1)*g2, " = t_(1/2)");
UnionSweep := function(maxn) local n, G, H, cnt, bad;
  cnt := 0; bad := 0;
  for n in [2..maxn] do for G in AllSmallGroups(n) do for H in List(ConjugacyClassesSubgroups(G), Representative) do
    if Size(H) < n then cnt := cnt + 1;
      if Size(Union(List(ConjugacyClassSubgroups(G, H), AsSet))) >= n then bad := bad + 1; fi; fi; od; od; od;
  return [cnt, bad]; end;;
P("grp.actions.false-no-group-is-a-union-of-conjugates: finite-index part, sweep orders 2..32 [proper subgroup classes, covering G]: ", UnionSweep(32),
  "; GL_2(C) witness not CAS-checkable (infinite)");
# 08-fixed-point-congruence.md
C4 := CyclicGroup(IsPermGroup, 4);; im := Image(ActionHomomorphism(C4, [1,2], function(x, g) if IsOne(g) or Order(g) = 2 then return x; else return 3 - x; fi; end));;
P("grp.actions.false-congruence-modulo-group-order: C4 on 2 points via g -> swap: image ", Elements(im), " fixed points ", FixPts(Product(GeneratorsOfGroup(im)), 2),
  " 2 mod 4 = ", 2 mod 4);
# 09-cauchy.md
gg := (1,2,3,4);; N := Group(gg^2);; Q := FactorGroup(Group(gg), N);;
P("grp.actions.false-lift-has-order-p: order of gN=", Order(Image(NaturalHomomorphismByNormalSubgroup(Group(gg), N), gg)), " order of g=", Order(gg), " order of g^3=", Order(gg^3));
############################################################################
P("===== theorems: finite sweeps under the theorem ids");
# Universe: all groups of order <= 24, every conjugacy class of subgroups H, the action on the cosets of H
# (GAP's FactorCosetAction, on right cosets; an equivalent model of the lessons' left-coset action).
im := 0;; hom := 0;; homK := 0;; homH := 0;; n := 0;; K := 0;; H := 0;; G := 0;; N := 0;; x := 0;; c := 0;; p := 0;;
Univ := Concatenation(List([1..24], AllSmallGroups));;
Pairs := Concatenation(List(Univ, G -> List(List(ConjugacyClassesSubgroups(G), Representative), H -> [G, H])));;
P("sweep universe: ", Length(Univ), " groups of order <=24, ", Length(Pairs), " (G, H) pairs");
cntK := 0;; cntOS := 0;; cntSC := 0;; cntCA := 0;; cntNF := 0;; cntPL := 0;; cntRC := 0;; cntAut := 0;;
for pr in Pairs do
  G := pr[1]; H := pr[2]; hom := FactorCosetAction(G, H); im := Image(hom); n := Index(G, H); K := Kernel(hom);
  # kernel = intersection of stabilisers = core, normal; [G:K] divides n!
  if not (K = Intersection(List([1..n], i -> PreImage(hom, Stabilizer(im, i)))) and K = Core(G, H) and IsNormal(G, K) and Factorial(n) mod Index(G, K) = 0) then cntK := cntK + 1; fi;
  # orbit-stabiliser and stabilisers conjugate (GAP right action: Stab(i^g) = Stab(i)^g)
  if not ForAll([1..n], i -> Size(im) = Length(Orbit(im, i)) * Size(Stabilizer(im, i)) and
        ForAll(GeneratorsOfGroup(im), g -> Stabilizer(im, i^g) = Stabilizer(im, i)^g)) then cntOS := cntOS + 1; fi;
  # coset action: stabiliser of the point H is H; transitive
  if not (PreImage(hom, Stabilizer(im, 1)) = H and IsTransitive(im, [1..n])) then cntCA := cntCA + 1; fi;
  # n! theorem: n | [G:N], [G:N] | n!, [H:N] | (n-1)!
  if n > 0 then if not (Index(G,K) mod n = 0 and Factorial(n) mod Index(G,K) = 0 and Factorial(n-1) mod Index(H,K) = 0) then cntNF := cntNF + 1; fi; fi;
  # power lands in subgroup: every g has g^k in H for some 1<=k<=n, and g^(n!) in core
  if not ForAll(Elements(G), g -> ForAny([1..n], k -> g^k in H) and g^Factorial(n) in K) then cntPL := cntPL + 1; fi;
  # automorphisms of a coset space: |centraliser of image in Sym(n)| = [N_G(H):H]
  if n <= 12 and Size(Centralizer(SymmetricGroup(n), im)) <> Index(Normalizer(G, H), H) then cntAut := cntAut + 1; fi;
  # right cosets: Ha -> Hga well defined for all g iff H normal
  if (ForAll(Elements(G), g -> ForAll(RightCosets(G, H), C -> ForAll(Elements(C), a -> H*(g*a) = H*(g*Representative(C))))) <> IsNormal(G, H)) then cntRC := cntRC + 1; fi;
od;
Print("#time ", Runtime(), "\n");
P("grp.actions.kernel-is-intersection-of-stabilisers: sweep (G,H) coset actions, failures=", cntK);
P("grp.actions.quotient-acts-faithfully: [G:K] divides n! in the same sweep (counted with the line above), failures=", cntK);
P("grp.actions.orbit-stabiliser: |G| = |orbit| |stabiliser| at every point, same sweep, failures=", cntOS);
P("grp.actions.stabilisers-conjugate: stabiliser of i^g is the conjugate of that of i, same sweep (counted with the line above), failures=", cntOS);
P("grp.actions.coset-action: stabiliser of the point H is H, kernel is the core, transitive; same sweep, failures=", cntCA + cntK);
P("grp.actions.n-factorial: n | [G:N] | n! and [H:N] | (n-1)!, same sweep, failures=", cntNF);
P("grp.actions.power-lands-in-subgroup: same sweep, failures=", cntPL);
P("grp.actions.automorphisms-of-a-coset-space: |Aut_G(G/H)| = |centraliser of the image in Sym(G/H)| = [N_G(H):H], index <=12, failures=", cntAut);
P("grp.actions.right-cosets-need-the-inverse: part 3 (Ha -> Hga well defined for all g iff H normal), same sweep, failures=", cntRC);
# pairs of subgroups: double cosets, factorisation, maps between coset spaces, isomorphism of coset spaces
cntDC := 0;; cntTF := 0;; cntIso := 0;; cntMaps := 0;; npairs := 0;;
for G in Filtered(Univ, G -> Size(G) <= 16) do
  reps := List(ConjugacyClassesSubgroups(G), Representative);
  for H in reps do for K in reps do npairs := npairs + 1;
    dc := DoubleCosets(G, H, K);
    homK := FactorCosetAction(G, K); imK := Image(homK);
    orbsH := Orbits(Image(homK, H), [1..Index(G,K)]);
    if Length(dc) <> Length(orbsH) or not ForAll(dc, D -> Size(D) = Size(H)*Size(K)/Size(Intersection(H, K^(Representative(D)^-1)))) then cntDC := cntDC + 1; fi;
    if (Length(orbsH) = 1) <> (Size(H)/Size(Intersection(H,K)) = Index(G,K)) then cntTF := cntTF + 1; fi;
    # equivariant maps G/H -> G/K: number = fixed points of H on G/K; exists iff H is in a conjugate of K
    fixH := Number([1..Index(G,K)], i -> ForAll(GeneratorsOfGroup(Image(homK,H)), h -> i^h = i));
    if (fixH > 0) <> ForAny(ConjugacyClassSubgroups(G, K), L -> IsSubset(L, H)) then cntMaps := cntMaps + 1; fi;
    # coset spaces isomorphic iff conjugate (equivalent permutation representations)
    if Index(G,H) = Index(G,K) then
      homH := FactorCosetAction(G, H); gens := GeneratorsOfGroup(G);
      iso := RepresentativeAction(SymmetricGroup(Index(G,H)), List(gens, g -> Image(homH, g)), List(gens, g -> Image(homK, g)), OnTuples) <> fail;
      if iso <> IsConjugate(G, H, K) then cntIso := cntIso + 1; fi; fi;
  od; od; od;
Print("#time ", Runtime(), "\n");
P("grp.actions.orbits-on-cosets-are-double-cosets: groups of order <=16, all pairs of subgroup classes (", npairs, "): #H-orbits on G/K = #double cosets and |HgK| = |H||K|/|H cap gKg^-1|, failures=", cntDC);
P("grp.actions.transitive-subgroup-factorisation: part 3, H transitive on G/K iff |H|/|H cap K| = [G:K], same pairs, failures=", cntTF);
P("grp.actions.maps-between-coset-spaces: H has a fixed coset in G/K iff H lies in a conjugate of K, same pairs, failures=", cntMaps);
P("grp.actions.coset-actions-isomorphic-iff-conjugate: equal index pairs, permutation-equivalent iff conjugate, failures=", cntIso);
# transitive groups: regular criteria, abelian faithful transitive, normal subgroup orbits, derangements, orbits on pairs
cR := 0;; cA := 0;; cN := 0;; cD := 0;; cP := 0;; cOC := 0;; nT := 0;;
for n in [2..8] do for i in [1..NrTransitiveGroups(n)] do
  G := TransitiveGroup(n, i); nT := nT + 1; els := Elements(G);
  if (Size(G) = n) <> (Size(Stabilizer(G, 1)) = 1) then cR := cR + 1; fi;
  if IsAbelian(G) and Size(G) <> n then cA := cA + 1; fi;
  for N in NormalSubgroups(G) do
    if Length(Set(List(Orbits(N, [1..n]), Length))) <> 1 or n mod Length(Orbit(N, 1)) <> 0 or Size(N) mod Length(Orbit(N,1)) <> 0 then cN := cN + 1; fi; od;
  if not ForAny(els, g -> FixPts(g, n) = []) then cD := cD + 1; fi;
  f := List(els, g -> Length(FixPts(g, n)));
  if Sum(f) <> Size(G) or Sum(f, x -> x^2) <> Size(G) * Length(Orbits(G, Tuples([1..n],2), OnTuples))
     or Length(Orbits(G, Tuples([1..n],2), OnTuples)) <> Length(Orbits(Stabilizer(G,1), [1..n])) then cP := cP + 1; fi;
  if Sum(ConjugacyClasses(G), c -> Size(c) * Length(FixPts(Representative(c), n))) <> Size(G) then cOC := cOC + 1; fi;
od; od;
Print("#time ", Runtime(), "\n");
P("grp.actions.regular-criteria: part 3 (transitive: regular iff |G| = |X|), all transitive groups of degree 2..8 (", nT, "), failures=", cR);
P("grp.actions.abelian-faithful-transitive-is-regular: same groups, abelian ones have |G| = degree, failures=", cA);
P("grp.actions.normal-subgroup-orbits-equal-size: same groups, every normal subgroup: orbits of one size dividing |X| and |N|, failures=", cN);
P("grp.actions.derangement-exists: same groups, failures=", cD);
P("grp.actions.orbits-on-pairs: parts 1 and 2 on the same groups, failures=", cP);
P("grp.actions.orbit-counting: average number of fixed points is 1 on the same groups, failures=", cP);
P("grp.actions.fixed-points-constant-on-classes: class-weighted sum gives |G| x 1 orbit, same groups, failures=", cOC);
# orbit counting on intransitive actions: every subgroup class of S_n, n <= 6, on points and on pairs
bad := 0;;
for n in [1..6] do for G in List(ConjugacyClassesSubgroups(SymmetricGroup(n)), Representative) do
  if Sum(Elements(G), g -> Length(FixPts(g, n))) <> Size(G) * Length(Orbits(G, [1..n])) then bad := bad + 1; fi;
  if Sum(Elements(G), g -> Length(FixPts(g, n))^2) <> Size(G) * Length(Orbits(G, Tuples([1..n],2), OnTuples)) then bad := bad + 1; fi;
  if Sum(Elements(G), g -> Length(FixPts(g, n))) <> Sum([1..n], x -> Size(Stabilizer(G, x))) then bad := bad + 1; fi; od; od;
Print("#time ", Runtime(), "\n");
P("grp.actions.fixing-pairs-count: sum of |Fix(g)| = sum of |G_x|, every subgroup class of S_n, n<=6 (also orbit-counting and orbits-on-pairs part 1 there), failures=", bad);
# commuting pairs
P("grp.actions.commuting-pairs: groups of order <=32: #commuting pairs = k|G|, failures=",
  Number(Concatenation(List([1..32], AllSmallGroups)), G -> Sum(Elements(G), x -> Size(Centralizer(G, x))) <> NrConjugacyClasses(G) * Size(G)));
# class equation family, groups of order <= 64
bad := [0,0,0,0,0];;
for n in [1..64] do for G in AllSmallGroups(n) do
  ZZ := Centre(G); cls := ConjugacyClasses(G);
  if not ForAll(cls, c -> Size(c) = Index(G, Centralizer(G, Representative(c)))) then bad[1] := bad[1] + 1; fi;
  if not ForAll(Filtered(cls, c -> Size(c) > 1), c -> Index(G, ZZ) mod Size(c) = 0) or Size(ZZ) + Sum(Filtered(cls, c -> Size(c) > 1), Size) <> n then bad[2] := bad[2] + 1; fi;
  for c in cls do if not Inverse(Representative(c)) in ConjugacyClass(G, Representative(c)^-1) or Size(ConjugacyClass(G, Representative(c)^-1)) <> Size(c) then bad[3] := bad[3] + 1; fi; od;
  if n <= 24 then for H in List(ConjugacyClassesSubgroups(G), Representative) do
    if IsNormal(G, H) <> ForAll(cls, c -> IsSubset(H, AsSet(c)) or Intersection(AsSet(c), AsSet(H)) = []) then bad[4] := bad[4] + 1; fi;
    if Size(ConjugacyClassSubgroups(G, H)) <> Index(G, Normalizer(G, H)) or Index(G, H) mod Index(G, Normalizer(G, H)) <> 0 then bad[5] := bad[5] + 1; fi;
  od; fi;
od; od;
Print("#time ", Runtime(), "\n");
P("grp.actions.class-size-is-centraliser-index: groups of order <=64, failures=", bad[1]);
P("grp.actions.class-equation: |G| = |Z| + sum of non-central class sizes, each dividing [G:Z], orders <=64, failures=", bad[2]);
P("grp.actions.inverse-of-class-is-class: |cl(a^-1)| = |cl(a)|, orders <=64, failures=", bad[3]);
P("grp.actions.normal-subgroup-is-union-of-classes: normal iff union of classes, all subgroup classes, orders <=24, failures=", bad[4]);
P("grp.actions.number-of-conjugates: #conjugates = [G:N_G(H)] and divides [G:H], orders <=24, failures=", bad[5]);
P("grp.actions.union-of-conjugates: bound |union| <= |G| - [G:H] + 1, orders <=32: failures=",
  Number(Concatenation(List([2..32], n -> Concatenation(List(AllSmallGroups(n), G -> List(Filtered(List(ConjugacyClassesSubgroups(G), Representative), H -> Size(H) < n), H -> [G,H]))))),
    p -> Size(Union(List(ConjugacyClassSubgroups(p[1], p[2]), AsSet))) > Size(p[1]) - Index(p[1], p[2]) + 1));
# stabiliser of a subset under left translation: |K| divides |S|, all non-empty subsets of groups of order <= 8
bad := 0;; cnt := 0;;
for n in [1..8] do for G in AllSmallGroups(n) do for S in Combinations(Elements(G)) do if S <> [] then cnt := cnt + 1;
  K := Filtered(Elements(G), g -> Set(List(S, s -> g*s)) = Set(S));
  if Length(S) mod Length(K) <> 0 then bad := bad + 1; fi; fi; od; od; od;
Print("#time ", Runtime(), "\n");
P("grp.actions.stabiliser-of-subset-under-translation: all ", cnt, " non-empty subsets of groups of order <=8, |K| divides |S|, failures=", bad);
# cosets fixed by a subgroup (part 2) and the p-subgroup normaliser congruence
bad := 0;; bad2 := 0;;
for n in [1..24] do for G in AllSmallGroups(n) do for H in List(ConjugacyClassesSubgroups(G), Representative) do
  hom := FactorCosetAction(G, H); fixedH := Number([1..Index(G,H)], i -> ForAll(GeneratorsOfGroup(Image(hom, H)), h -> i^h = i));
  if fixedH <> Index(Normalizer(G, H), H) then bad := bad + 1; fi;
  if Size(H) > 1 and IsPrimePowerInt(Size(H)) then p := SmallestRootInt(Size(H)); if p = 1 then p := Size(H); fi;
    p := Factors(Size(H))[1]; if (Index(Normalizer(G,H), H) - Index(G, H)) mod p <> 0 then bad2 := bad2 + 1; fi; fi;
od; od; od;
Print("#time ", Runtime(), "\n");
P("grp.actions.cosets-fixed-by-a-subgroup: part 2, #cosets fixed by H = [N_G(H):H], orders <=24, failures=", bad);
P("grp.actions.p-subgroup-normaliser-congruence: [N_G(H):H] = [G:H] mod p for p-subgroups, orders <=24, failures=", bad2);
# fixed-point congruence: p-groups of order <= 64 on every coset space and by conjugation on themselves
bad := 0;;
for n in Filtered([2..64], IsPrimePowerInt) do p := Factors(n)[1]; for G in AllSmallGroups(n) do
  for H in List(ConjugacyClassesSubgroups(G), Representative) do
    hom := FactorCosetAction(G, H); m := Index(G, H); fx := Number([1..m], i -> ForAll(GeneratorsOfGroup(Image(hom)), g -> i^g = i));
    if (fx - m) mod p <> 0 or not ForAll(Orbits(Image(hom), [1..m]), o -> IsPrimePowerInt(Length(o)) or Length(o) = 1) then bad := bad + 1; fi; od;
  if (Size(Centre(G)) - n) mod p <> 0 then bad := bad + 1; fi; od; od;
Print("#time ", Runtime(), "\n");
P("grp.actions.fixed-point-congruence: p-groups of order <=64 on every coset space and on themselves by conjugation, failures=", bad);
P("grp.actions.lucas-congruence: binom(pa,pb) = binom(a,b) mod p for p in 2,3,5,7, 0<=b<=a<=12: ",
  ForAll([2,3,5,7], p -> ForAll([0..12], a -> ForAll([0..a], b -> (Binomial(p*a, p*b) - Binomial(a, b)) mod p = 0))),
  "; binom(p^k m, p^k) = m mod p for p in 2,3,5, k<=3, m<=10: ", ForAll([2,3,5], p -> ForAll([0..3], k -> ForAll([1..10], m -> (Binomial(p^k*m, p^k) - m) mod p = 0))));
# Cauchy family, orders <= 100
bad := [0,0,0,0];;
for n in [2..100] do for G in AllSmallGroups(n) do
  for p in Set(Factors(n)) do
    s := Number(G, x -> IsOne(x^p)); o := Number(G, x -> Order(x) = p);
    if o = 0 then bad[1] := bad[1] + 1; fi;
    if s mod p <> 0 or (o + 1) mod p <> 0 or (o/(p-1) - 1) mod p <> 0 then bad[2] := bad[2] + 1; fi;
  od;
od; od;
pq := Filtered([6..100], n -> Length(Factors(n)) = 2 and Factors(n)[1] < Factors(n)[2]);;
Print("#time ", Runtime(), "\n");
P("grp.actions.cauchy: every group of order <=100 has an element of each prime order dividing |G|, failures=", bad[1]);
P("grp.actions.solutions-of-x-to-the-p: orders <=100, p | #{x^p=e}, #{order p} = -1 mod p, #{subgroups of order p} = 1 mod p, failures=", bad[2]);
P("grp.actions.count-of-elements-of-order-p: #{order p} = (p-1) #{subgroups of order p}, orders <=48: ",
  ForAll(Concatenation(List([2..48], AllSmallGroups)), G -> ForAll(Set(Factors(Size(G))), p -> Number(G, x -> Order(x) = p) =
      (p-1)*Sum(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = p), Size))));
P("grp.actions.prime-power-order-by-elements: orders <=100 that are not prime powers have elements of two different prime orders: ",
  ForAll(Filtered([2..100], n -> not IsPrimePowerInt(n)), n -> ForAll(AllSmallGroups(n), G -> Length(Set(List(Filtered(Elements(G), x -> IsPrimeInt(Order(x))), Order))) >= 2)),
  "; p-groups of order <=64 have only p-power element orders: ", ForAll(Filtered([2..64], IsPrimePowerInt), n -> ForAll(AllSmallGroups(n), G -> ForAll(G, x -> IsOne(x^n)))));
P("grp.actions.order-pq-normal-subgroup: every group of order pq <= 100, p < q: exactly one subgroup of order q, normal; failures=",
  Number(Concatenation(List(pq, AllSmallGroups)), G -> Number(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = Factors(Size(G))[2]), c -> true) <> 1 or
    Size(First(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = Factors(Size(G))[2])) <> 1));
# n-factorial lesson: smallest prime index, small primes, index three, simple group in A_n, core criterion
bad := [0,0,0,0];;
for pr in Pairs do G := pr[1]; H := pr[2]; n := Index(G, H);
  if Size(G) > 1 and n = Factors(Size(G))[1] and not IsNormal(G, H) then bad[1] := bad[1] + 1; fi;
  if n >= 2 and ForAll(Filtered([2..n-1], IsPrimeInt), q -> Size(H) mod q <> 0) and not IsNormal(G, H) then bad[2] := bad[2] + 1; fi;
  if n = 3 and not IsNormal(G, H) and not (IdGroup(FactorGroup(G, Core(G,H))) = [6,1] and ForAny(NormalSubgroups(G), M -> Index(G, M) = 2)) then bad[3] := bad[3] + 1; fi;
  if n > 1 and n < Size(G) and Factorial(n) mod Size(G) <> 0 and (Size(Core(G,H)) = 1 or Core(G,H) = G) then bad[4] := bad[4] + 1; fi;
od;
Print("#time ", Runtime(), "\n");
P("grp.actions.smallest-prime-index: (G,H) sweep of order <=24, failures=", bad[1]);
P("grp.actions.small-primes-missing-from-h: same sweep, failures=", bad[2]);
P("grp.actions.index-three: same sweep, failures=", bad[3]);
P("grp.actions.core-nontrivial-criterion: same sweep (|G| not dividing n!), failures=", bad[4]);
A5 := AlternatingGroup(5);;
P("grp.actions.simple-group-embeds-in-an: A5 on the cosets of subgroups of index 5, 6, 10: images inside A_n: ",
  List(Filtered(List(ConjugacyClassesSubgroups(A5), Representative), H -> Index(A5, H) in [5,6,10]), H -> [Index(A5,H), ForAll(GeneratorsOfGroup(Image(FactorCosetAction(A5,H))), g -> SignPerm(g) = 1)]));
P("grp.actions.normal-of-smallest-prime-order-is-central: groups of order <=100, failures=",
  Number(Concatenation(List([2..100], AllSmallGroups)), G -> ForAny(Filtered(NormalSubgroups(G), N -> Size(N) = Factors(Size(G))[1]), N -> not IsSubset(Centre(G), N))));
# lesson 11: class splitting in a normal subgroup, finitely many groups with k classes
bad := 0;; cnt := 0;;
for n in [2..24] do for G in AllSmallGroups(n) do for N in NormalSubgroups(G) do for c in ConjugacyClasses(G) do
  x := Representative(c); if x in N then cnt := cnt + 1;
    pcs := Set(List(AsList(c), y -> AsSet(ConjugacyClass(N, y))));
    k := Index(G, ClosureGroup(N, Centralizer(G, x)));
    if Length(pcs) <> k or Index(G, N) mod k <> 0 or Length(Set(List(pcs, Length))) <> 1 then bad := bad + 1; fi; fi; od; od; od; od;
Print("#time ", Runtime(), "\n");
P("grp.actions.class-splitting-in-normal-subgroup: orders <=24, every normal N and class in N (", cnt, " cases): #pieces = [G : N C_G(x)], divides [G:N], equal sizes; failures=", bad);
P("grp.actions.finitely-many-groups-with-k-classes: groups of order <=100 with k <= 5 classes all have order <= M_k (1,2,6,42,1806): ",
  ForAll(Concatenation(List([1..100], AllSmallGroups)), G -> NrConjugacyClasses(G) > 5 or Size(G) <= [1,2,6,42,1806][NrConjugacyClasses(G)]));
P("grp.actions.few-classes.proof-unit-fractions: k=3 solutions (n; c2, c3) with c2, c3 dividing n: ",
  Filtered(UFS[3], m -> ForAll(m, a -> Maximum(m) mod a = 0)), " ; k=2: ", UFS[2]);
# lesson 12: necklace and bracelet formulas, cube polynomials, distinct colourings, Polya
okN := ForAll([1..9], n -> ForAll([1..3], k -> k^n > 20000 or Length(ColOrbits(Cn(n), n, k)) = Sum(DivisorsInt(n), d -> Phi(d) * k^(n/d)) / n));;
okB := ForAll([3..9], n -> ForAll([1..3], k -> k^n > 20000 or Length(ColOrbits(Dn(n), n, k)) =
  (function() if IsOddInt(n) then return Sum(DivisorsInt(n), d -> Phi(d)*k^(n/d))/n/2 + k^((n+1)/2)/2; else return Sum(DivisorsInt(n), d -> Phi(d)*k^(n/d))/n/2 + (k^(n/2) + k^(n/2+1))/4; fi; end)()));;
Print("#time ", Runtime(), "\n");
P("grp.actions.necklace-count: formula = direct orbit count for n <= 9, k <= 3 (k^n <= 20000): ", okN, "; prime case (k^p-k)/p+k for p in 2..7, k<=4: ",
  ForAll(Filtered([2..7], IsPrimeInt), p -> ForAll([1..4], k -> Sum(DivisorsInt(p), d -> Phi(d)*k^(p/d))/p = (k^p - k)/p + k)));
P("grp.actions.bracelet-count: formula = direct orbit count for 3 <= n <= 9, k <= 3: ", okB, "; n = 1, 2 remarks: ", ForAll([1..5], k -> k/2 + k/2 = k and (k^2+k)/4 + (k + k^2)/4 = (k^2+k)/2));
P("grp.actions.cube-colourings: faces, vertices, edges polynomials vs Burnside count for k = 1..5: ",
  List([1..5], k -> [CountCol(CubeF,6,k) = (k^6+3*k^4+12*k^3+8*k^2)/24, CountCol(CubeV,8,k) = (k^8+17*k^4+6*k^2)/24, CountCol(CubeE,12,k) = (k^12+6*k^7+3*k^6+8*k^4+6*k^3)/24]));
P("grp.actions.cube-colourings.proof-sort-the-rotations-by-axis: 48 signed permutation matrices, 24 of determinant 1 = the cube group: ",
  Length(SignedPerms) = 48, " ", Number(SignedPerms, M -> DeterminantMat(M) = 1), " ", Set(Filtered(SignedPerms, M -> DeterminantMat(M) = 1)) = Set(Elements(Cube)),
  "; kinds by (face, vertex, edge) cycle types with counts: ", Collected(List(Elements(Cube), M -> [CycType(Image(ActionHomomorphism(Cube,faces,OnRow), M), 6), Order(M)])));
bad := 0;;
for n in [1..5] do for G in List(ConjugacyClassesSubgroups(SymmetricGroup(n)), Representative) do for k in [n..n+1] do
  inj := Filtered(Tuples([1..k], n), c -> Length(Set(c)) = n);
  if Length(Orbits(G, inj, Permuted)) * Size(G) <> Length(inj) or ForAny(inj, c -> Size(Stabilizer(G, c, Permuted)) > 1) then bad := bad + 1; fi; od; od; od;
P("grp.actions.distinct-colourings: every subgroup class of S_n (faithful), n <= 5, k = n, n+1: free on injective colourings with k(k-1)...(k-n+1)/|G| orbits, failures=", bad);
bad := 0;;
for n in [1..6] do for G in List(ConjugacyClassesSubgroups(SymmetricGroup(n)), Representative) do for k in [1..3] do
  if k^n <= 800 and Length(ColOrbits(G, n, k)) <> CountCol(G, n, k) then bad := bad + 1; fi; od; od; od;
P("grp.actions.colouring-count: every subgroup class of S_n, n <= 6, k <= 3 (k^n <= 800): Burnside with k^c(g) = direct count, failures=", bad);
yy := IndeterminatesOfPolynomialRing(PolynomialRing(Rationals, ["y1","y2","y3"]));;
pol := Sum(Elements(CubeF), g -> Product(Cycles(g, [1..6]), c -> Sum(yy, y -> y^Length(c)))) / 24;;
invpol := Sum(ColOrbits(CubeF, 6, 3), o -> Product(o[1], j -> yy[j]));;
P("grp.actions.polya-enumeration: cube faces in 3 colours: Z(G,X) with a_i = y1^i+y2^i+y3^i equals the sum of the monomials of the ", Length(ColOrbits(CubeF,6,3)), " orbits: ", pol = invpol,
  "; coefficient of y1^3 y2^3 = ", Value(PolynomialCoefficientsOfPolynomial(Value(pol, [yy[3]], [0]), yy[1])[4], [yy[2]], [1]));
