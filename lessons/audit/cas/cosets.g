# cosets.g -- GAP 4.12 checks of the concrete claims in lessons/groups/cosets/*.md
# Run: timeout 900 gap -q cosets.g < /dev/null
# Conventions (see README.md): lessons compose permutations right to left,
# (st)(i) = s(t(i)); GAP composes left to right.  M(a,b,...) is the LESSON's
# product a b ... , i.e. GAP's ...*b*a.  Lesson conjugation g x g^-1 is Cj(g,x).
# D_n in the lessons has order 2n = DihedralGroup(2n).
SizeScreen([4000, 100]);
# Each check prints: <unit id> | <what> | <value computed by GAP>.

M := function(arg) local r, x; r := arg[1]; for x in arg{[2..Length(arg)]} do r := x*r; od; return r; end;
Cj := function(g, x) return M(g, x, g^-1); end;               # lesson g x g^-1
LC := function(H, g) return Set(List(AsList(H), h -> M(g, h))); end;   # lesson gH
RC := function(H, g) return Set(List(AsList(H), h -> M(h, g))); end;   # lesson Hg
SetProd := function(S, T) return Set(List(Cartesian(AsList(S), AsList(T)), p -> M(p[1], p[2]))); end;
LCosets := function(G, H) return Set(List(AsList(G), g -> LC(H, g))); end;
RCosets := function(G, H) return Set(List(AsList(G), g -> RC(H, g))); end;
Chk := function(id, what, val) Print(id, " | ", what, " | ", val, "\n"); end;
SG := function(arg) return Group(arg); end;
S3 := SymmetricGroup(3); A3 := AlternatingGroup(3);
S4 := SymmetricGroup(4); A4 := AlternatingGroup(4);
Q8 := QuaternionGroup(8);
# D4 as in the lessons: r = (1 2 3 4), s = (2 4)
r4 := (1,2,3,4); s4 := (2,4); D4 := Group(r4, s4);
NormalSubs := G -> Filtered(AllSubgroups(G), H -> IsNormal(G, H));
IsLT := function(G,H,T) return Size(Set(List(T, t -> LC(H,t)))) = Size(T) and Size(T) = Size(G)/Size(H); end;  # left transversal
IsRT := function(G,H,T) return Size(Set(List(T, t -> RC(H,t)))) = Size(T) and Size(T) = Size(G)/Size(H); end;  # right transversal
Permute := function(H,K) return SetProd(H,K) = SetProd(K,H); end;
# affine maps q -> alpha q + beta of Q, stored as [alpha, beta]; Comp(f,g) = f after g
Comp := function(f,g) return [f[1]*g[1], f[1]*g[2] + f[2]]; end;
Inv := f -> [1/f[1], -f[2]/f[1]];
Print("\n#### 01-cosets.md\n");
H := Group((1,2));
Chk("grp.cosets.pair-residues-and-s3", "(13)(12),(23)(12),(12)(13),(12)(23)", [M((1,3),(1,2)), M((2,3),(1,2)), M((1,2),(1,3)), M((1,2),(2,3))]);
Chk("grp.cosets.pair-residues-and-s3", "left cosets of <(12)> via (13),(23)", [LC(H,(1,3)), LC(H,(2,3))]);
Chk("grp.cosets.pair-residues-and-s3", "right cosets of <(12)> via (13),(23)", [RC(H,(1,3)), RC(H,(2,3))]);
Chk("grp.cosets.pair-residues-and-s3", "(123)H=(13)H, (132)H=(23)H, H(123)=H(23), H(132)=H(13)", [LC(H,(1,2,3))=LC(H,(1,3)), LC(H,(1,3,2))=LC(H,(2,3)), RC(H,(1,2,3))=RC(H,(2,3)), RC(H,(1,3,2))=RC(H,(1,3))]);
Chk("grp.cosets.pair-residues-and-s3", "Z: 1+3Z=4+3Z=-2+3Z (residues mod 3)", [1 mod 3, 4 mod 3, -2 mod 3]);
for K in [Group((1,2)), Group((1,3)), Group((2,3)), A3] do
  Chk("grp.cosets.eg-cosets-in-s3", Concatenation("subgroup ", String(AsList(K)), " left"), LCosets(S3,K));
  Chk("grp.cosets.eg-cosets-in-s3", Concatenation("subgroup ", String(AsList(K)), " right"), RCosets(S3,K));
  Chk("grp.cosets.eg-cosets-in-s3", "sets that are both left and right cosets", Intersection(LCosets(S3,K), RCosets(S3,K)));
od;
Chk("grp.cosets.eg-cosets-in-s3", "(12)(13), (13)(12)", [M((1,2),(1,3)), M((1,3),(1,2))]);
r := r4; s := s4; H := Group(s);
Chk("grp.cosets.eg-cosets-in-d4", "|D4|, sr = r^3 s, s r s^-1 = r^-1", [Size(D4), M(s,r) = M(r^3,s), Cj(s,r) = r^-1]);
Chk("grp.cosets.eg-cosets-in-d4", "s r^k = r^-k s for k=0..3", List([0..3], k -> M(s,r^k) = M(r^-k,s)));
Chk("grp.cosets.eg-cosets-in-d4", "sR = reflections {s,rs,r^2s,r^3s}", LC(Group(r),s) = Set([s, M(r,s), M(r^2,s), M(r^3,s)]));
Chk("grp.cosets.eg-cosets-in-d4", "left cosets of R = right cosets", LCosets(D4,Group(r)) = RCosets(D4,Group(r)));
Chk("grp.cosets.eg-cosets-in-d4", "Hr={r,r^3s}, Hr^2={r^2,r^2s}, Hr^3={r^3,rs}", [RC(H,r)=Set([r,M(r^3,s)]), RC(H,r^2)=Set([r^2,M(r^2,s)]), RC(H,r^3)=Set([r^3,M(r,s)])]);
Chk("grp.cosets.eg-cosets-in-d4", "left cosets of <s> that are right cosets (expect H, r^2H)", List(Intersection(LCosets(D4,H), RCosets(D4,H)), c -> c));
Chk("grp.cosets.eg-cosets-in-d4", "r^2 commutes with s; r does not", [M(r^2,s)=M(s,r^2), M(r,s)=M(s,r)]);
Chk("grp.cosets.false-left-coset-is-right-coset", "(13)H, H(13) for H=<(12)>", [LC(Group((1,2)),(1,3)), RC(Group((1,2)),(1,3))]);
Chk("grp.cosets.false-left-coset-is-right-coset", "non-abelian groups of order <= 5", Filtered([1..5], n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G))));
Chk("grp.cosets.false-left-coset-is-right-coset", "(13)(12)(13)^-1", Cj((1,3),(1,2)));
H := Group((1,2)); a := (1,3); b := (1,2,3);
Chk("grp.cosets.false-gh-to-hg-well-defined", "aH=bH, Ha, Hb, a^-1b, ab^-1", [LC(H,a)=LC(H,b), RC(H,a), RC(H,b), M(a^-1,b), M(a,b^-1)]);
T := [(), (1,3), (1,3,2)];
Chk("grp.cosets.false-left-transversal-is-right-transversal", "T left transv, right transv; T^-1, T^-1 right transv", [IsLT(S3,H,T), IsRT(S3,H,T), Set(List(T, t->t^-1)), IsRT(S3,H,List(T,t->t^-1))]);
Chk("grp.cosets.false-same-coset-same-square", "aH=bH, a^2, b^2, b^2 in H, a^-1(a^-1 b)b", [LC(H,a)=LC(H,b), a^2, M(b,b), M(b,b) in H, M(a^-1, M(a^-1,b), b)]);
S := [(1,2),(1,3)];
Chk("grp.cosets.false-squares-are-the-product-set", "squares, SS", [Set(List(S, x->x^2)), SetProd(S,S)]);
Chk("grp.cosets.false-squares-are-the-product-set", "Z: doubles of {1,2}, S+S", [Set([2,4]), Set(List(Cartesian([1,2],[1,2]), Sum))]);
Chk("grp.cosets.false-translates-of-any-subset-partition", "1+{-1,0,1}, intersection with S", [[0,1,2], Intersection([0,1,2],[-1,0,1])]);
# Exercise 1
Chk("x.grp.cosets.cosets.01", "(a) cosets of <8> in Z/12", Set(List([0..11], a -> Set(List([0,8,16], h -> (a+h) mod 12)))));
U15 := Filtered([1..14], x -> Gcd(x,15)=1);
Chk("x.grp.cosets.cosets.01", "(b) units mod 15; 4*4 mod 15; cosets of {1,4}", [U15, 16 mod 15, Set(List(U15, a -> Set([a, 4*a mod 15])))]);
Chk("x.grp.cosets.cosets.01", "(b) is {1,2,4,8} a transversal (distinct cosets count)", Size(Set(List([1,2,4,8], a -> Set([a, 4*a mod 15])))));
# Exercise 2
H := Group((1,2)); K := Group((1,3));
KH := SetProd(K,H); HK := SetProd(H,K);
Chk("x.grp.cosets.cosets.02", "(a) KH", KH);
Chk("x.grp.cosets.cosets.02", "(b) KH/H and its size", [Set(List(KH, x -> LC(H,x))), Size(Set(List(KH, x -> LC(H,x))))]);
Chk("x.grp.cosets.cosets.02", "(c) KH closed under products", ForAll(Cartesian(KH,KH), p -> M(p[1],p[2]) in KH));
Chk("x.grp.cosets.cosets.02", "(d) HK; union of left cosets of H?; #left cosets meeting HK; HK = H u H(13)", [HK, ForAll(HK, x -> IsSubset(HK, LC(H,x))), Size(Set(List(HK, x -> LC(H,x)))), HK = Union(AsList(H), RC(H,(1,3)))]);
# Exercise 3
a := (1,3); b := (1,2,3);
Chk("x.grp.cosets.cosets.03", "(b) aH=bH, a^-1H, b^-1H, equal?", [LC(H,a)=LC(H,b), LC(H,a^-1), LC(H,b^-1), LC(H,a^-1)=LC(H,b^-1)]);
a := (); b := (1,2); c := (1,3);
Chk("x.grp.cosets.cosets.03", "(d) aH=bH, acH, bcH, (12)(13)", [LC(H,a)=LC(H,b), LC(H,M(a,c)), LC(H,M(b,c)), M(b,c)]);
# sweep (a),(c) true for all subgroups of small groups
ok := true;
for n in [1..16] do for G in AllSmallGroups(n) do for Hs in List(ConjugacyClassesSubgroups(G), Representative) do
  for a in G do for b in RightCoset(Hs, a) do   # GAP right coset Hs*a = lesson a-left coset; b runs through aH (lesson)
    for c in G do
      if not (RC(Hs,a^-1) = RC(Hs,b^-1) and LC(Hs,M(c,a)) = LC(Hs,M(c,b))) then ok := false; fi;
    od; od; od; od; od; od;
Chk("x.grp.cosets.cosets.03", "(a),(c) hold for all G of order<=16, class reps H, a, b in aH, c", ok);
# Exercise 5
S := [(1,2),(1,3)];
Chk("x.grp.cosets.cosets.05", "squares, SS, SSS, cubes, SS subgroup", [Set(List(S,x->x^2)), SetProd(S,S), SetProd(S,SetProd(S,S)), Set(List(S,x->x^3)), SetProd(S,S) = Set(AsList(A3))]);
Chk("x.grp.cosets.cosets.05", "(12)(123),(12)(132),(13)(123),(13)(132)", [M((1,2),(1,2,3)), M((1,2),(1,3,2)), M((1,3),(1,2,3)), M((1,3),(1,3,2))]);
# Exercise 6
Ci := First(AllSubgroups(Q8), X -> Size(X)=4);
Chk("x.grp.cosets.cosets.06", "(a) each order-4 subgroup of Q8: left cosets = right cosets; #cosets", List(Filtered(AllSubgroups(Q8), X->Size(X)=4), X -> [LCosets(Q8,X)=RCosets(Q8,X), Size(LCosets(Q8,X))]));
H := Group((1,2,3));
Chk("x.grp.cosets.cosets.06", "(b) left cosets of <(123)> in A4", List([(1,2)(3,4),(1,3)(2,4),(1,4)(2,3)], g -> LC(H,g)));
Chk("x.grp.cosets.cosets.06", "(b) right cosets", List([(1,2)(3,4),(1,3)(2,4),(1,4)(2,3)], g -> RC(H,g)));
Chk("x.grp.cosets.cosets.06", "(b) number of sets both left and right coset", Size(Intersection(LCosets(A4,H), RCosets(A4,H))));
Chk("x.grp.cosets.cosets.06", "(b) (12)(34)(123), (12)(34)(132), (123)(12)(34), (132)(12)(34)", [M((1,2)(3,4),(1,2,3)), M((1,2)(3,4),(1,3,2)), M((1,2,3),(1,2)(3,4)), M((1,3,2),(1,2)(3,4))]);
V := [(), (1,2)(3,4),(1,3)(2,4),(1,4)(2,3)];
Chk("x.grp.cosets.cosets.06", "(b) V4 left and right transversal", [IsLT(A4,H,V), IsRT(A4,H,V)]);
# Exercise 7
H := Group((1,2));
Chk("x.grp.cosets.cosets.07", "(a) {e,(13),(132)} LT, RT", [IsLT(S3,H,[(),(1,3),(1,3,2)]), IsRT(S3,H,[(),(1,3),(1,3,2)])]);
Chk("x.grp.cosets.cosets.07", "(b) A3 LT, RT", [IsLT(S3,H,AsList(A3)), IsRT(S3,H,AsList(A3))]);
Chk("x.grp.cosets.cosets.07", "(c) {(12),(123),(132)} LT, RT", [IsLT(S3,H,[(1,2),(1,2,3),(1,3,2)]), IsRT(S3,H,[(1,2),(1,2,3),(1,3,2)])]);
LTs := Filtered(Combinations(AsList(S3),3), T -> IsLT(S3,H,T));
Chk("x.grp.cosets.cosets.07", "(d) #left transversals, #also right", [Size(LTs), Number(LTs, T -> IsRT(S3,H,T))]);
# Exercise 9
a := (1,3); b := (1,2,3);
Chk("x.grp.cosets.cosets.09", "aH=bH, Ha, Hb, a^-1b, ab^-1, (a^-1b)^-1 = b^-1 a", [LC(H,a)=LC(H,b), RC(H,a), RC(H,b), M(a^-1,b), M(a,b^-1), M(a^-1,b)^-1 = M(b^-1,a)]);
# Exercise 10
Chk("x.grp.cosets.cosets.10", "(a) class of (13) under ab^-1 in H, vs left coset", [Filtered(AsList(S3), b -> M((1,3),b^-1) in H), LC(H,(1,3))]);
ok := true;
for n in [1..8] do for G in AllSmallGroups(n) do
  for S in Combinations(AsList(G)) do
    if S <> [] and Set(List(Cartesian(S,S), p->p[1]*p[2])) = Set(S) and not IsSubgroup(G, Group(S)) then ok := false; fi;
    if S <> [] and Set(List(Cartesian(S,S), p->p[1]*p[2])) = Set(S) and Size(Group(S)) <> Size(S) then ok := false; fi;
  od; od; od;
Chk("x.grp.cosets.cosets.10", "(c) finite S with SS=S is a subgroup, all subsets of groups of order<=8", ok);
# Exercise 14
zS := [0,1]; zT := [0,2]; zU := [0,1];
SumSet := function(A,B) return Set(List(Cartesian(A,B), Sum)); end;
Chk("x.grp.cosets.cosets.14", "(a) S+(TnU), (S+T)n(S+U)", [SumSet(zS, Intersection(zT,zU)), Intersection(SumSet(zS,zT), SumSet(zS,zU))]);
T := [(),(1,3)]; U := [(1,2),(1,3)];
Chk("x.grp.cosets.cosets.14", "(b) H(TnU), HT n HU", [SetProd(H, Intersection(T,U)), Intersection(SetProd(H,T), SetProd(H,U))]);
ok := true;
for G in [S3, CyclicGroup(IsPermGroup,4)] do
  for S in Combinations(AsList(G)) do if Size(S) >= 1 then
    good := ForAll(Combinations(AsList(G)), T -> ForAll(Combinations(AsList(G)), U -> SetProd(S, Intersection(T,U)) = Intersection(SetProd(S,T), SetProd(S,U))));
    if good <> (Size(S) = 1) then ok := false; fi; fi; od; od;
Chk("x.grp.cosets.cosets.14", "(c) S with S(TnU)=STnSU for all T,U iff |S|=1 (S3, C4 exhaustively)", ok);
# Exercise 15
IsLRequal := function(G,H) return ForAll(AsList(G), g -> LC(H,g) = RC(H,g)); end;
Chk("x.grp.cosets.cosets.15", "S3: orders of subgroups with gH=Hg for all g", List(Filtered(AllSubgroups(S3), X -> IsLRequal(S3,X)), Size));
Chk("x.grp.cosets.cosets.15", "D4: #subgroups, #with gH=Hg", [Size(AllSubgroups(D4)), Number(AllSubgroups(D4), X -> IsLRequal(D4,X))]);
Chk("x.grp.cosets.cosets.15", "D4: named subgroups qualify: <r^2>, <r>, {e,r^2,s,r^2s}, {e,r^2,rs,r^3s}", List([Group(r^2), Group(r), Group(r^2,s), Group(r^2,M(r,s))], X -> [Size(X), IsLRequal(D4,X)]));
Chk("x.grp.cosets.cosets.15", "D4: reflection subgroups qualify", List([0..3], k -> IsLRequal(D4, Group(M(r^k,s)))));
# Exercise 20
H := Group(s); K := Group(r^2, s);
Chk("x.grp.cosets.cosets.20", "(a) r,rs: same left, same right", [LC(H,r)=LC(H,M(r,s)), RC(H,r)=RC(H,M(r,s))]);
Chk("x.grp.cosets.cosets.20", "(a) r,r^3s: same left, same right", [LC(H,r)=LC(H,M(r^3,s)), RC(H,r)=RC(H,M(r^3,s))]);
Chk("x.grp.cosets.cosets.20", "(b) K = {e,r^2,s,r^2s}?, rK = {r,r^3,rs,r^3s}?", [Set(AsList(K)) = Set([(),r^2,s,M(r^2,s)]), LC(K,r) = Set([r,r^3,M(r,s),M(r^3,s)])]);
Chk("x.grp.cosets.cosets.20", "(b) |aK/H| for each left coset aK", List(LCosets(D4,K), C -> Size(Set(List(C, x -> LC(H,x))))));
Chk("x.grp.cosets.cosets.20", "(b) K = H u r^2H, rK = rH u r^3H", [Set(AsList(K)) = Union(LC(H,()), LC(H,r^2)), LC(K,r) = Union(LC(H,r), LC(H,r^3))]);
Print("\n#### 02-lagrange.md\n");
SubOrderCounts := G -> Collected(List(AllSubgroups(G), Size));
Z12 := CyclicGroup(IsPermGroup, 12);
Chk("grp.cosets.pair-z12-and-a4", "Z/12 subgroup orders", SubOrderCounts(Z12));
Chk("grp.cosets.pair-z12-and-a4", "Z/12 cosets of {0,4,8}", Set(List([0..11], a -> Set(List([0,4,8], h -> (a+h) mod 12)))));
Chk("grp.cosets.pair-z12-and-a4", "A4: #subgroups, orders", [Size(AllSubgroups(A4)), SubOrderCounts(A4)]);
Chk("grp.cosets.pair-z12-and-a4", "A4: #3-cycles, #double transpositions", [Number(A4, x -> CycleStructurePerm(x) = [,1]), Number(A4, x -> CycleStructurePerm(x) = [2])]);
V := Group((1,2)(3,4),(1,3)(2,4));
Chk("grp.cosets.pair-z12-and-a4", "V, (123)V, (132)V distinct and cover A4", [Size(Set([LC(V,()), LC(V,(1,2,3)), LC(V,(1,3,2))])), Union(LC(V,()), LC(V,(1,2,3)), LC(V,(1,3,2))) = Set(AsList(A4))]);
Chk("grp.cosets.eg-subgroup-orders-small-groups", "S3", SubOrderCounts(S3));
Chk("grp.cosets.eg-subgroup-orders-small-groups", "D4", SubOrderCounts(D4));
Chk("grp.cosets.eg-subgroup-orders-small-groups", "Q8", SubOrderCounts(Q8));
Chk("grp.cosets.eg-subgroup-orders-small-groups", "A4", SubOrderCounts(A4));
Chk("grp.cosets.eg-order-fifteen", "groups of order 15: number, element orders", [NrSmallGroups(15), Set(List(SmallGroup(15,1), Order))]);
Chk("grp.cosets.eg-powers-mod-n", "3^100 mod 7, 7^222 mod 10, phi(10), units mod 10", [PowerMod(3,100,7), PowerMod(7,222,10), Phi(10), Filtered([1..9], x->Gcd(x,10)=1), 100 mod 6, 222 mod 4]);
Chk("grp.cosets.eg-units-mod-15", "phi(15), a^8 mod 15 for units, 7*4,11*4 mod 15", [Phi(15), Set(List(Filtered([1..14], x->Gcd(x,15)=1), a -> PowerMod(a,8,15))), 28 mod 15, 44 mod 15]);
Chk("grp.cosets.false-converse-of-lagrange", "A4 subgroups of order 6", Number(AllSubgroups(A4), X -> Size(X)=6));
gaps := [];
for n in [1..11] do for G in AllSmallGroups(n) do
  if Set(List(AllSubgroups(G), Size)) <> DivisorsInt(n) then Add(gaps, IdGroup(G)); fi; od; od;
Chk("grp.cosets.false-converse-of-lagrange", "groups of order < 12 missing a subgroup of some divisor order", gaps);
Chk("grp.cosets.false-converse-of-lagrange", "groups of order 12 missing some divisor order", List(Filtered(AllSmallGroups(12), G -> Set(List(AllSubgroups(G), Size)) <> DivisorsInt(12)), StructureDescription));
Chk("grp.cosets.false-element-of-each-divisor-order", "element orders in V4; V4 cyclic", [Collected(List(V, Order)), IsCyclic(V)]);
Chk("grp.cosets.false-converse-of-fermat", "341 factors, 2^10 mod 341, 2^340 mod 341", [Factors(341), 1024 - 3*341, PowerMod(2,340,341)]);
Chk("grp.cosets.false-converse-of-fermat", "561 factors, all a coprime: a^560 mod 561 = 1, phi(561), exponent of (Z/561)^x", [Factors(561), ForAll(Filtered([1..560], a->Gcd(a,561)=1), a -> PowerMod(a,560,561)=1), Phi(561), Lcm(List(Filtered([1..560], a->Gcd(a,561)=1), a -> OrderMod(a,561)))]);
Chk("grp.cosets.false-euler-without-coprime", "2^2 mod 4, powers of 2 mod 4, phi(6), 2^2 mod 6, 2*units mod 4", [PowerMod(2,2,4), Set(List([2..10], k -> PowerMod(2,k,4))), Phi(6), PowerMod(2,2,6), [2*1 mod 4, 2*3 mod 4]]);
Chk("x.grp.cosets.lagrange.01", "(a) divisors of 30", DivisorsInt(30));
Chk("x.grp.cosets.lagrange.01", "(b) element orders over all groups of order 30", Set(Concatenation(List(AllSmallGroups(30), G -> Set(List(G, Order))))));
Chk("x.grp.cosets.lagrange.01", "(c) order of 2 in Z/30", 30/Gcd(30,2));
Chk("x.grp.cosets.lagrange.02", "(a) 5^2026 mod 13; (b) 3^2026 mod 10; (c) 7^15 mod 40, phi(40), 7^4 mod 40, 7*23 mod 40", [PowerMod(5,2026,13), PowerMod(3,2026,10), PowerMod(7,15,40), Phi(40), PowerMod(7,4,40), 7*23 mod 40, 2026 mod 12, 2026 mod 4]);
Chk("x.grp.cosets.lagrange.04", "(a) groups of order 6 with element of order 6", List(AllSmallGroups(6), G -> [StructureDescription(G), 6 in List(G, Order)]));
r := r4; s := s4; R := Group(r); W := Group(r^2, s);
Chk("x.grp.cosets.lagrange.04", "(b) |R|,|W|, r^2, r^2s, sr^2, element orders of R and W, isomorphic?", [Size(R), Size(W), r^2, M(r^2,s), M(s,r^2), Set(List(R,Order)), Set(List(W,Order)), IsomorphismGroups(R,W) <> fail]);
Chk("x.grp.cosets.lagrange.04", "(c) groups of order 9: #subgroups of order 3", List(AllSmallGroups(9), G -> Number(AllSubgroups(G), X -> Size(X)=3)));
first := fail;
for n in [1..8] do for G in AllSmallGroups(n) do
  for d in DivisorsInt(n) do
    if first = fail and d in List(AllSubgroups(G), Size) and not d in List(G, Order) then first := [IdGroup(G), StructureDescription(G), d]; fi;
  od; od; od;
Chk("x.grp.cosets.lagrange.06", "(a) smallest group with subgroup but no element of order d", first);
bad := [];
for n in [1..100] do for G in AllSmallGroups(n) do
  if not IsCyclic(G) and IsSubset(Set(List(G, Order)), DivisorsInt(n)) then Add(bad, IdGroup(G)); fi; od; od;
Chk("x.grp.cosets.lagrange.06", "(b) non-cyclic groups of order <= 100 with an element of every divisor order", bad);
r := (1,2,3,4,5); s := (2,5)(3,4); D5 := Group(r, s);
Chk("x.grp.cosets.lagrange.07", "|D5|, #subgroups, orders, s r s", [Size(D5), Size(AllSubgroups(D5)), SubOrderCounts(D5), M(s,r,s), M(s,r,s) = r^-1]);
Chk("x.grp.cosets.lagrange.07", "D_p has p+3 subgroups, p = 3,5,7,11,13", List([3,5,7,11,13], p -> [p, Size(AllSubgroups(DihedralGroup(2*p)))]));
Chk("x.grp.cosets.lagrange.08", "max element order in A4, V4", [Maximum(List(A4, Order)), Maximum(List(V, Order))]);
H := Group((1,2),(3,4)); K := Stabilizer(S4, 4);
Chk("x.grp.cosets.lagrange.09", "(b) |H|, |K|, H n K", [Size(H), Size(K), AsList(Intersection(H,K))]);
ok := true;
for n in [1..60] do for G in AllSmallGroups(n) do
  sub := List(ConjugacyClassesSubgroups(G), Representative);
  for XX in sub do for YY in AllSubgroups(G) do
    if Size(XX)=6 and Size(YY)=10 and not Size(Intersection(XX,YY)) in [1,2] then ok := false; fi;
    if Gcd(Size(XX),Size(YY))=1 and Size(Intersection(XX,YY)) <> 1 then ok := false; fi;
  od; od; od; od;
Chk("x.grp.cosets.lagrange.09", "(a),(c) sweep over groups of order <= 60 (|H|=6,|K|=10 => |HnK| in {1,2}; coprime => trivial)", ok);
U31 := Filtered([1..30], a -> true);
Chk("x.grp.cosets.lagrange.14", "(a) 341 factors, 2^340 mod 341; (b) 3^340 mod 341; 3^5 mod 31; 3^10 mod 31", [Factors(341), PowerMod(2,340,341), PowerMod(3,340,341), PowerMod(3,5,31), PowerMod(3,10,31)]);
Chk("x.grp.cosets.lagrange.14", "(c) #a coprime with a^340=1 mod 341, phi(341), #x^10=1 mod 31", [Number(Filtered([1..340], a -> Gcd(a,341)=1), a -> PowerMod(a,340,341)=1), Phi(341), Number([1..30], a -> PowerMod(a,10,31)=1)]);
Print("\n#### 03-index.md\n");
V := Group((1,2)(3,4),(1,3)(2,4));
Idx := function(G,H) return Size(G)/Size(H); end;
Chk("grp.cosets.pair-two-towers-of-index-six", "Z: classes mod 6 inside even / odd", [Filtered([0..5], x -> x mod 2 = 0), Filtered([0..5], x -> x mod 2 = 1)]);
Chk("grp.cosets.pair-two-towers-of-index-six", "[S4:A4],[A4:V4],[S4:V4]", [Idx(S4,A4), Idx(A4,V), Idx(S4,V)]);
Chk("grp.cosets.pair-two-towers-of-index-six", "A4 = V u (123)V u (132)V; (12)A4 = (12)V u (23)V u (13)V", [Set(AsList(A4)) = Union(LC(V,()),LC(V,(1,2,3)),LC(V,(1,3,2))), LC(A4,(1,2)) = Union(LC(V,(1,2)),LC(V,(2,3)),LC(V,(1,3)))]);
Chk("grp.cosets.pair-two-towers-of-index-six", "(12)(123), (12)(132)", [M((1,2),(1,2,3)), M((1,2),(1,3,2))]);
Chk("grp.cosets.eg-familiar-indices", "|GL2(3)|, |SL2(3)|, [GL_n(q):SL_n(q)] for (2,3),(2,5),(3,4)", [Size(GL(2,3)), Size(SL(2,3)), List([[2,3],[2,5],[3,4]], p -> Size(GL(p[1],p[2]))/Size(SL(p[1],p[2])))]);
Chk("grp.cosets.eg-lattice-index", "|det [[2,1],[1,3]]|, Smith form, residues of y-3x on (k,0)", [AbsInt(DeterminantMat([[2,1],[1,3]])), SmithNormalFormIntegerMat([[2,1],[1,3]]), List([0..4], k -> (0 - 3*k) mod 5), (1-3*2) mod 5, (3-3*1) mod 5]);
Chk("grp.cosets.eg-transversals-v4-a4-s4", "products s t, = Stab(4)?, left transversal of V in S4?", [List(Cartesian([(),(1,2)], [(),(1,2,3),(1,3,2)]), p -> M(p[1],p[2])), Set(List(Cartesian([(),(1,2)], [(),(1,2,3),(1,3,2)]), p -> M(p[1],p[2]))) = Set(AsList(Stabilizer(S4,4))), Size(Set(List(Cartesian([(),(1,2)], [(),(1,2,3),(1,3,2)]), p -> LC(V, M(p[1],p[2])))))]);
r := r4; s := s4; R := Group(r); W := Group(r^2, s);
Chk("grp.cosets.false-same-index-isomorphic", "D4: [D4:R], [D4:W], W elements, isomorphic?", [Idx(D4,R), Idx(D4,W), AsList(W), IsomorphismGroups(R,W) <> fail]);
cnt := 0; wit := [];
for n in [1..7] do for G in AllSmallGroups(n) do cnt := cnt + 1;
  subs := AllSubgroups(G);
  for XX in subs do for YY in subs do
    if Size(XX) = Size(YY) and IdGroup(XX) <> IdGroup(YY) then Add(wit, IdGroup(G)); fi; od; od; od; od;
Chk("grp.cosets.false-same-index-isomorphic", "#groups of order < 8, witnesses among them", [cnt, Set(wit)]);
P3 := Group((1,2,3));
Chk("grp.cosets.false-maximal-has-prime-index", "A4: [A4:P], subgroups strictly containing P", [Idx(A4,P3), List(Filtered(AllSubgroups(A4), XX -> IsSubgroup(XX,P3) and XX <> P3), Size)]);
cnt := 0; bad := [];
for n in [1..11] do for G in AllSmallGroups(n) do cnt := cnt + 1;
  for XX in MaximalSubgroups(G) do if not IsPrimeInt(Idx(G,XX)) then Add(bad, IdGroup(G)); fi; od; od; od;
Chk("grp.cosets.false-maximal-has-prime-index", "#groups of order < 12; those with a maximal subgroup of non-prime index", [cnt, bad]);
Chk("grp.cosets.false-maximal-has-prime-index", "indices of maximal subgroups over groups of order <12", Set(Concatenation(List([1..11], n -> Concatenation(List(AllSmallGroups(n), G -> List(MaximalSubgroups(G), XX -> Idx(G,XX))))))));
H := Group((1,2)); K := Group((1,3));
Chk("grp.cosets.false-tower-without-containment", "[G:K], [G:H][H:HnK]", [Idx(S3,K), Idx(S3,H)*Idx(H,Intersection(H,K))]);
g := (1,3);
Chk("grp.cosets.false-index-power-lands", "g^3 in H; least k with g^k in H", [g^3 in H, First([1..6], k -> g^k in H)]);
Chk("x.grp.cosets.index.01", "(a) [S4:<(1234)>]; (b) [2Z:10Z]; (d) [GL2(5):SL2(5)]; (e) |GL2(3)|/3", [Idx(S4, Group((1,2,3,4))), 10/2, Size(GL(2,5))/Size(SL(2,5)), Size(GL(2,3))/3]);
U := Group([[Z(3)^0, Z(3)^0],[0*Z(3), Z(3)^0]]);
Chk("x.grp.cosets.index.01", "(e) |U|, [GL2(3):U], |GL2(3)| = 8*6", [Size(U), Size(GL(2,3))/Size(U), 8*6]);
Chk("x.grp.cosets.index.02", "(b) [S5:A4 fixing 5]", Size(SymmetricGroup(5))/Size(A4));
Chk("x.grp.cosets.index.02", "(d) divisors of 35", DivisorsInt(35));
St := Stabilizer(S4, 4);
Chk("x.grp.cosets.index.08", "maximal subgroups of S4: orders (classes and counts)", Collected(List(Concatenation(List(ConjugacyClassesMaximalSubgroups(S4), AsList)), Size)));
Chk("x.grp.cosets.index.08", "(a) Stab(4) maximal? index", [ForAny(MaximalSubgroups(S4), XX -> XX = St), Idx(S4,St)]);
C4 := Group((1,2,3,4)); D4b := Group((1,2,3,4),(1,3));
Chk("x.grp.cosets.index.08", "(b) <(1234)> maximal?, |<(1234),(13)>|", [ForAny(MaximalSubgroups(S4), XX -> XX = C4), Size(D4b)]);
r := (1,2,3,4,5,6); s := (2,6)(3,5); D6 := Group(r,s);
K := Group(s); H := Group(r^2, s);
Chk("x.grp.cosets.index.09", "s r s^-1 = r^-1; |H|; H = {r^i, r^i s : i even}", [Cj(s,r) = r^-1, Size(H), Set(AsList(H)) = Set(Concatenation(List([0,2,4], i -> [r^i, M(r^i,s)])))]);
Chk("x.grp.cosets.index.09", "(a) S={e,rs} left transv of H in D6; T={e,r^2s,r^4} left transv of K in H", [IsLT(D6,H,[(),M(r,s)]), IsLT(H,K,[(),M(r^2,s),r^4])]);
prods := List(Cartesian([(),M(r,s)], [(),M(r^2,s),r^4]), p -> M(p[1],p[2]));
Name6 := function(x) local i; for i in [0..5] do if x = r^i then return Concatenation("r^",String(i)); fi; if x = M(r^i,s) then return Concatenation("r^",String(i),"s"); fi; od; end;
Chk("x.grp.cosets.index.09", "(b) products st named; left transversal of K in D6", [List(prods, Name6), IsLT(D6,K,prods)]);
F := FreeGroup("a","b"); Z2 := F / [Comm(F.1,F.2)];
Chk("x.grp.cosets.index.12", "(b) # index-2 subgroups of Z x Z", Number(LowIndexSubgroupsFpGroup(Z2, 2), XX -> Index(Z2,XX) = 2));
Chk("x.grp.cosets.index.12", "(c) # index-2 subgroups of Q8, all cyclic?", [Number(AllSubgroups(Q8), XX -> Size(XX)=4), ForAll(Filtered(AllSubgroups(Q8), XX -> Size(XX)=4), IsCyclic)]);
Chk("x.grp.cosets.index.12", "(c) number of distinct squares in Q8 (expect 2: 1 and -1)", Size(Set(List(Q8, x -> x^2))));
H := Stabilizer(S4,4);
Chk("x.grp.cosets.index.13", "least k with g^k in H; g^4 in H, for (124),(12)(34),(1234)", List([(1,2,4),(1,2)(3,4),(1,2,3,4)], g -> [First([1..24], k -> g^k in H), g^4 in H]));
H := Group((1,2)); T := [(),(1,2)]; S := [(),(1,3),(1,3,2)];
Chk("x.grp.cosets.index.15", "(a) S left transversal; products ts; # distinct", [IsLT(S3,H,S), M((1,2),(1,3)), M((1,2),(1,3,2)), Size(Set(List(Cartesian(T,S), p -> M(p[1],p[2]))))]);
ok := true; cnt := 0;
for n in [1..12] do for G in AllSmallGroups(n) do
  for HH in List(ConjugacyClassesSubgroups(G), Representative) do
    cos := LCosets(G, HH);
    for S in Cartesian(cos) do cnt := cnt + 1;
      if (Size(Set(List(Cartesian(AsList(HH), S), p -> M(p[1],p[2])))) = Size(G)) <> IsRT(G,HH,S) then ok := false; fi;
    od; od; od; od;
Chk("x.grp.cosets.index.15", "(b) products ts (t in H) give G once each iff S right transversal: groups <=12, class reps H, all left transversals", [ok, cnt]);
Print("\n#### 04-product-of-subgroups.md\n");
H := Group((1,2)); K := Group((1,3)); A3 := AlternatingGroup(3);
Chk("grp.cosets.pair-two-products-in-s3", "Case1: (12)(13), HK, KH, |HK|, (132)^2 in HK", [M((1,2),(1,3)), SetProd(H,K), SetProd(K,H), Size(SetProd(H,K)), M((1,3,2),(1,3,2)) in SetProd(H,K)]);
Chk("grp.cosets.pair-two-products-in-s3", "Case2: (12)(123), (12)(132), |HK|, HK=KH", [M((1,2),(1,2,3)), M((1,2),(1,3,2)), Size(SetProd(H,A3)), Permute(H,A3)]);
subs := AllSubgroups(S3);
Chk("grp.cosets.eg-products-in-s3", "#subgroups; non-permuting pairs (orders)", [Size(subs), List(Filtered(Combinations(subs,2), p -> not Permute(p[1],p[2])), p -> [Size(p[1]),Size(p[2])])]);
Chk("grp.cosets.eg-products-in-s3", "|T_i T_j| (i<>j), T_i A3 = S3", [Set(List(Filtered(Combinations(subs,2), p -> Size(p[1])=2 and Size(p[2])=2), p -> Size(SetProd(p[1],p[2])))), ForAll(Filtered(subs, X -> Size(X)=2), X -> Size(SetProd(X,A3)) = 6 and Size(SetProd(A3,X)) = 6)]);
D := Group((1,2,3,4),(1,3)); St := Stabilizer(S4,4); V := Group((1,2)(3,4),(1,3)(2,4));
Chk("grp.cosets.eg-factorisations-of-s4", "|D|, elements of D, D n S", [Size(D), AsList(D), AsList(Intersection(D,St))]);
Chk("grp.cosets.eg-factorisations-of-s4", "|DS|, |A4<(12)>|, |V S|, |V n S|", [Size(SetProd(D,St)), Size(SetProd(A4,Group((1,2)))), Size(SetProd(V,St)), Size(Intersection(V,St))]);
Chk("grp.cosets.eg-order-twenty", "groups of order 20: max # subgroups of order 5", Maximum(List(AllSmallGroups(20), G -> Number(AllSubgroups(G), X -> Size(X)=5))));
A5 := AlternatingGroup(5); A := Stabilizer(A5,5); C := Group((1,2,3,4,5));
Chk("grp.cosets.eg-a5-as-a-product", "|A|, |A n C|, |AC|, |CA|, c^k(5)", [Size(A), Size(Intersection(A,C)), Size(SetProd(A,C)), Size(SetProd(C,A)), List([1..4], k -> 5^((1,2,3,4,5)^k))]);
Chk("grp.cosets.false-product-is-subgroup", "(13)(12), in HK?", [M((1,3),(1,2)), M((1,3),(1,2)) in SetProd(H,K)]);
r := r4; s := s4;
H := Group(s); K := Group(M(s,r));
Chk("grp.cosets.false-product-size-divides-means-subgroup", "HK = {e,s,sr,r}?, r^2 in HK, KH = {e,s,sr,r^3}?, sr*s", [SetProd(H,K) = Set([(),s,M(s,r),r]), r^2 in SetProd(H,K), SetProd(K,H) = Set([(),s,M(s,r),r^3]), M(s,r,s) = r^3]);
wit := [];
for n in [1..7] do for G in AllSmallGroups(n) do for XX in AllSubgroups(G) do for YY in AllSubgroups(G) do
  if n mod Size(SetProd(XX,YY)) = 0 and not Permute(XX,YY) then Add(wit, IdGroup(G)); fi; od; od; od; od;
Chk("grp.cosets.false-product-size-divides-means-subgroup", "witnesses of order < 8", Set(wit));
Chk("grp.cosets.false-product-size-divides-means-subgroup", "S3: sizes of non-subgroup products", Set(List(Filtered(Cartesian(subs,subs), p -> not Permute(p[1],p[2])), p -> Size(SetProd(p[1],p[2])))));
Chk("grp.cosets.false-permuting-means-commuting", "A3<(12)> = <(12)>A3 = S3; (12)(123), (123)(12), (132)(12)", [Size(SetProd(A3,Group((1,2)))), Permute(A3,Group((1,2))), M((1,2),(1,2,3)), M((1,2,3),(1,2)), M((1,3,2),(1,2))]);
Chk("grp.cosets.false-factorisation-needs-normal-factor", "D normal?, S normal?, S^(34) = Stab(3)?, (12)(13)(12)^-1", [IsNormal(S4,D), IsNormal(S4,St), ConjugateSubgroup(St,(3,4)) = Stabilizer(S4,3), Cj((1,2),(1,3)), Cj((1,2),(1,3)) in D]);
Chk("grp.cosets.false-order-of-product-divides", "orders of (12),(13),(12)(13)", [Order((1,2)), Order((1,3)), Order(M((1,2),(1,3)))]);
C3 := CyclicGroup(IsPermGroup,3); a := GeneratorsOfGroup(C3)[1]; S := [One(C3), a];
Chk("grp.cosets.false-product-formula-for-subsets", "|ST|*|SnT|, |S||T|, #ways for e, a, a^2", [Size(SetProd(S,S))*2, 4, List([One(C3), a, a^2], x -> Number(Cartesian(S,S), p -> p[1]*p[2] = x))]);
H := Group(s); K := Group(M(s,r^2));
Chk("x.grp.cosets.product-of-subgroups.01", "(a) HK = KH = {e,s,sr^2,r^2}?, subgroup", [SetProd(H,K) = SetProd(K,H), SetProd(H,K) = Set([(),s,M(s,r^2),r^2]), Size(Group(SetProd(H,K))) = 4]);
K := Group(M(s,r));
Chk("x.grp.cosets.product-of-subgroups.01", "(b) HK={e,s,sr,r}, KH={e,s,sr,r^3}, r^2 notin HK", [SetProd(H,K) = Set([(),s,M(s,r),r]), SetProd(K,H) = Set([(),s,M(s,r),r^3]), not r^2 in SetProd(H,K)]);
sm := fail;
for n in [1..6] do for G in AllSmallGroups(n) do if sm = fail and ForAny(Cartesian(AllSubgroups(G),AllSubgroups(G)), p -> not Permute(p[1],p[2])) then sm := [n, StructureDescription(G)]; fi; od; od;
Chk("x.grp.cosets.product-of-subgroups.02", "smallest group with non-subgroup HK", sm);
Chk("x.grp.cosets.product-of-subgroups.04", "(a) gcd(4,6), lcm, [2Z:6Z], [4Z:12Z]; (b) gcd(4,10), lcm, [2Z:10Z], [4Z:20Z]", [Gcd(4,6), Lcm(4,6), 6/2, 12/4, Gcd(4,10), Lcm(4,10), 10/2, 20/4]);
H := Stabilizer(S4,4); K := Stabilizer(S4,1);
HK := SetProd(H,K); KH := SetProd(K,H);
Chk("x.grp.cosets.product-of-subgroups.05", "|HK|, HnK, HK = {sigma(1)<>4}, KH = {sigma(4)<>1}, (124) in HK, in KH", [Size(HK), AsList(Intersection(H,K)), HK = Filtered(Set(AsList(S4)), x -> 1^x <> 4), KH = Filtered(Set(AsList(S4)), x -> 4^x <> 1), (1,2,4) in HK, (1,2,4) in KH]);
ok := true;
for n in [1..24] do for G in AllSmallGroups(n) do for XX in AllSubgroups(G) do for YY in AllSubgroups(G) do
  if Permute(XX,YY) then for h in XX do for k in YY do if (Size(XX)*Size(YY)) mod Order(h*k) <> 0 then ok := false; fi; od; od; fi; od; od; od; od;
Chk("x.grp.cosets.product-of-subgroups.06", "(a) sweep groups <= 24: HK subgroup => |hk| divides |H||K|", ok);
Chk("x.grp.cosets.product-of-subgroups.06", "(b) |(12)(13)|", Order(M((1,2),(1,3))));
H := Group((1,2)); K := Group((1,3)); L := Group((2,3));
Chk("x.grp.cosets.product-of-subgroups.07", "(b) products hkl in listed order; |HKL|; pairs permute?", [List(Cartesian(AsList(H),AsList(K),AsList(L)), t -> M(t[1],t[2],t[3])), Size(SetProd(SetProd(H,K),L)), [Permute(H,K), Permute(H,L), Permute(K,L)]]);
Chk("x.grp.cosets.product-of-subgroups.07", "(b) lesson's listed products (13)(23),(12)(23),(12)(13),(12)(13)(23)", [M((1,3),(2,3)), M((1,2),(2,3)), M((1,2),(1,3)), M((1,2),(1,3),(2,3))]);
Chk("x.grp.cosets.product-of-subgroups.08", "x=(13), y=(12): xy, in HK?", [M((1,3),(1,2)), M((1,3),(1,2)) in SetProd(H,K)]);
ok := true; res := []; pr := [];
for n in [36, 24] do for G in AllSmallGroups(n) do
  subs := AllSubgroups(G);
  if n = 36 then pr := [12,18]; else pr := [8,12]; fi;
  for XX in Filtered(subs, X -> Size(X) = pr[1]) do for YY in Filtered(subs, X -> Size(X) = pr[2]) do
    AddSet(res, [n, Size(Intersection(XX,YY)), Size(SetProd(XX,YY))]); od; od; od; od;
Chk("x.grp.cosets.product-of-subgroups.12", "all groups of order 36 (H 12, K 18) and 24 (H 8, K 12): [n, |HnK|, |HK|]", res);
Chk("x.grp.cosets.product-of-subgroups.12", "(b) S4: Sylow 2 n A4 = V4", ForAll(Filtered(AllSubgroups(S4), X -> Size(X)=8), X -> Intersection(X,A4) = V));
Chk("x.grp.cosets.product-of-subgroups.15", "(a) Q8: all pairs permute", ForAll(Cartesian(AllSubgroups(Q8),AllSubgroups(Q8)), p -> Permute(p[1],p[2])));
np := Filtered(Combinations(AllSubgroups(D4),2), p -> not Permute(p[1],p[2]));
Chk("x.grp.cosets.product-of-subgroups.15", "(b) D4 non-permuting pairs: count, generators", [Size(np), List(np, p -> [AsList(p[1]), AsList(p[2])])]);
Chk("x.grp.cosets.product-of-subgroups.15", "(b) lesson's pairs {e,sr^a},{e,sr^(a+1)} fail to permute", List([0..3], a -> not Permute(Group(M(s,r^a)), Group(M(s,r^(a+1))))));
Print("\n#### 05-poincare.md\n");
Chk("grp.cosets.pair-4z-6z-and-3z-4z", "Case 1 pairs (r mod 4, r mod 6), #distinct, (0,1) hit?", [List([0..11], r -> [r mod 4, r mod 6]), Size(Set(List([0..11], r -> [r mod 4, r mod 6]))), [0,1] in List([0..11], r -> [r mod 4, r mod 6])]);
Chk("grp.cosets.pair-4z-6z-and-3z-4z", "Case 2 pairs (r mod 3, r mod 4), #distinct", [List([0..11], r -> [r mod 3, r mod 4]), Size(Set(List([0..11], r -> [r mod 3, r mod 4])))]);
Chk("grp.cosets.pair-4z-6z-and-3z-4z", "Case 1: hit pairs = same parity pairs", Set(List([0..11], r -> [r mod 4, r mod 6])) = Filtered(Cartesian([0..3],[0..5]), p -> (p[1]-p[2]) mod 2 = 0));
Chk("grp.cosets.eg-lcm-and-gcd-in-z", "m n = lcm*gcd for m,n in 1..30", ForAll(Cartesian([1..30],[1..30]), p -> p[1]*p[2] = Lcm(p[1],p[2])*Gcd(p[1],p[2])));
D := Group((1,2,3,4),(1,3)); T := Stabilizer(S4,4); V := Group((1,2)(3,4),(1,3)(2,4));
Chk("grp.cosets.eg-s4-dihedral-meets-others", "[S4:D], D n A4 = V4, [S4:DnA4], |DnT|, [S4:DnT], |DA4|, |DT|", [Size(S4)/Size(D), Intersection(D,A4) = V, 24/Size(Intersection(D,A4)), Size(Intersection(D,T)), 24/Size(Intersection(D,T)), Size(SetProd(D,A4)), Size(SetProd(D,T))]);
Chk("grp.cosets.eg-simultaneous-congruences", "x=1 mod 4, x=3 mod 6 in [0..35]; x=1 mod 4, x=2 mod 6", [Filtered([0..35], x -> x mod 4 = 1 and x mod 6 = 3), Filtered([0..35], x -> x mod 4 = 1 and x mod 6 = 2)]);
Chk("grp.cosets.false-index-of-intersection-is-product", "lcm(4,6), 4*6", [Lcm(4,6), 24]);
H := Group((1,2)); K := Group((1,3));
Chk("grp.cosets.false-index-of-intersection-is-lcm", "S3: [G:HnK], lcm(3,3), |HK|", [6/Size(Intersection(H,K)), Lcm(3,3), Size(SetProd(H,K))]);
V4 := ElementaryAbelianGroup(IsPermGroup, 4); o2 := Filtered(AllSubgroups(V4), X -> Size(X)=2);
Chk("grp.cosets.false-index-of-intersection-is-lcm", "V4, two order-2 subgroups: |HK|, [V4:HnK]", [Size(SetProd(o2[1],o2[2])), 4/Size(Intersection(o2[1],o2[2]))]);
Chk("grp.cosets.false-index-of-intersection-divides-product", "S3: 9 mod 6", 9 mod 6);
wit := [];
for n in [1..60] do for G in AllSmallGroups(n, IsAbelian, true) do if IsAbelian(G) then
  for XX in AllSubgroups(G) do for YY in AllSubgroups(G) do
    if ((n/Size(XX))*(n/Size(YY))) mod (n/Size(Intersection(XX,YY))) <> 0 then Add(wit, IdGroup(G)); fi; od; od; fi; od; od;
Chk("grp.cosets.false-index-of-intersection-divides-product", "abelian witnesses of order <= 60", Set(wit));
Chk("grp.cosets.false-converse-of-coprime-indices", "V4: |HK| for two order-2 subgroups, indices", [Size(SetProd(o2[1],o2[2])), 2, 2]);
# S3 x S3 on points 1..6
sh := MappingPermListList([1,2,3],[4,5,6]);
Pr := function(x,y) return x * y^sh; end;   # the pair (x,y)
G := Group(Pr((1,2),()), Pr((1,2,3),()), Pr((),(1,2)), Pr((),(1,2,3)));
A := Group(Pr((1,2),()), Pr((1,2,3),()), Pr((),(1,2)));
B := Group(Pr((1,2),(1,2)), Pr((1,2,3),(1,2,3)));
C := Group(Pr((1,3),()), Pr((),(1,2)), Pr((),(1,2,3)));
Chk("grp.cosets.false-pairwise-products-give-three-subgroup-divisibility", "|G|,|A|,|B|,|C|", [Size(G), Size(A), Size(B), Size(C)]);
Chk("grp.cosets.false-pairwise-products-give-three-subgroup-divisibility", "|AnB|,|BnC|,|AnC|; |AB|,|BC|,|CA|", [Size(Intersection(A,B)), Size(Intersection(B,C)), Size(Intersection(A,C)), Size(SetProd(A,B)), Size(SetProd(B,C)), Size(SetProd(C,A))]);
Chk("grp.cosets.false-pairwise-products-give-three-subgroup-divisibility", "|AnBnC|, 54 mod 36, |(AnB)C|", [Size(Intersection(A,B,C)), 54 mod 36, Size(SetProd(Intersection(A,B),C))]);
Chk("x.grp.cosets.poincare.01", "(a) lcm(6,10), gcd, lcm(6,35), gcd", [Lcm(6,10), Gcd(6,10), Lcm(6,35), Gcd(6,35)]);
res := [];
for G in AllSmallGroups(30) do for XX in Filtered(AllSubgroups(G), X -> Size(X)=10) do for YY in Filtered(AllSubgroups(G), X -> Size(X)=6) do
  AddSet(res, [Size(Intersection(XX,YY)), Size(SetProd(XX,YY))]); od; od; od;
Chk("x.grp.cosets.poincare.01", "(b) all groups of order 30, |H|=10, |K|=6: [|HnK|,|HK|]", res);
D15 := DihedralGroup(IsPermGroup, 30); rr := First(GeneratorsOfGroup(D15), x -> Order(x)=15); ss := First(D15, x -> Order(x)=2);
Chk("x.grp.cosets.poincare.01", "(b) D15: |<r^3,s>|, |<r^5,s>|, intersection", [Size(Group(rr^3,ss)), Size(Group(rr^5,ss)), Size(Intersection(Group(rr^3,ss),Group(rr^5,ss)))]);
R := Group((1,2,3,4)); D2 := Group((1,2,4,3),(1,4));
for pr in [["(a) A4,T", A4, T], ["(b) R,T", R, T], ["(c) D,D'", D, D2], ["(d) R,A4", R, A4]] do
  XX := pr[2]; YY := pr[3]; I := Intersection(XX,YY);
  Chk("x.grp.cosets.poincare.02", pr[1], [24/Size(XX), 24/Size(YY), AsList(I), 24/Size(I), (24/Size(XX))*(24/Size(YY)), Size(SetProd(XX,YY)) = 24]);
od;
Chk("x.grp.cosets.poincare.02", "(c) elements of D', |DD'|", [AsList(D2), Size(SetProd(D,D2))]);
# Z x Z: work in (Z/2)^2 quotient? compute directly with parity on residues mod 2 (all subgroups contain 2Z^2)
Par := Cartesian([0,1],[0,1]);
Hs := Filtered(Par, v -> v[1] mod 2 = 0); Ks := Filtered(Par, v -> v[2] mod 2 = 0); Ls := Filtered(Par, v -> (v[1]+v[2]) mod 2 = 0);
Chk("x.grp.cosets.poincare.03", "indices of H,K,L; HnK,HnL,KnL; HnKnL (all contain 2Z^2, index = 4/#residues)", [4/Size(Hs), 4/Size(Ks), 4/Size(Ls), 4/Size(Intersection(Hs,Ks)), 4/Size(Intersection(Hs,Ls)), 4/Size(Intersection(Ks,Ls)), 4/Size(Intersection(Hs,Ks,Ls))]);
Chk("x.grp.cosets.poincare.03", "(c) (HnK)+L residues = L?", Set(List(Cartesian(Intersection(Hs,Ks), Ls), p -> (p[1]+p[2]) mod 2)) = Set(Ls));
Chk("x.grp.cosets.poincare.04", "(d) lcm(4,6)", Lcm(4,6));
ok := true;
for n in [1..24] do for G in AllSmallGroups(n) do subs := AllSubgroups(G);
  for XX in List(ConjugacyClassesSubgroups(G), Representative) do for YY in subs do i := n/Size(Intersection(XX,YY)); a := n/Size(XX); b := n/Size(YY);
    if i mod Lcm(a,b) <> 0 or i > a*b then ok := false; fi; od; od; od; od;
Chk("x.grp.cosets.poincare.04", "(a) and Poincare bound, all subgroup pairs in groups of order <= 24 (first subgroup up to conjugacy)", ok);
found := [];
for n in [1..24] do for G in AllSmallGroups(n) do subs := AllSubgroups(G);
  for XX in List(ConjugacyClassesSubgroups(G), Representative) do for YY in subs do
    AddSet(found, [n/Size(XX), n/Size(YY), n/Size(Intersection(XX,YY)), XX = YY]); od; od; od; od;
Chk("x.grp.cosets.poincare.05", "realised (a) [3,3,9], (b) [2,3,3], (c) [2,2,4], (d) [3,3,6], (e) [2,4,6], (f) [3,3,3,H<>K] in groups <= 24", [ForAny(found, f -> f{[1..3]} = [3,3,9]), ForAny(found, f -> f{[1..3]} = [2,3,3]), ForAny(found, f -> f{[1..3]} = [2,2,4]), ForAny(found, f -> f{[1..3]} = [3,3,6]), ForAny(found, f -> f{[1..3]} = [2,4,6]), [3,3,3,false] in found]);
Chk("x.grp.cosets.poincare.05", "(d) S3 <(12)>,<(13)>: [G:HnK]", 6/Size(Intersection(Group((1,2)),Group((1,3)))));
Chk("x.grp.cosets.poincare.06", "line X false: D n A4 = V4 (indices 3, 2)", [Intersection(D,A4) = V, 24/Size(D), 24/Size(A4)]);
Chk("x.grp.cosets.poincare.07", "S3: [G:HnK]=6, 9 mod 6, |HK|", [6, 9 mod 6, Size(SetProd(H,K))]);
Chk("x.grp.cosets.poincare.09", "(a) solutions in [0..35]; (b) solutions; (c) residues b with a solution", [Filtered([0..35], x -> x mod 9 = 2 and x mod 12 = 5), Filtered([0..35], x -> x mod 9 = 1 and x mod 12 = 5), Filtered([0..11], b -> ForAny([0..35], x -> x mod 9 = 2 and x mod 12 = b))]);
Chk("x.grp.cosets.poincare.09", "(a) 5,17,29 mod 9; #pairs hit (x mod 9, x mod 12)", [List([5,17,29], x -> x mod 9), Size(Set(List([0..35], x -> [x mod 9, x mod 12])))]);
Print("\n#### 06-dedekind-law.md\n");
Chk("grp.cosets.pair-multiples-and-dihedral-in-s4", "Z: lcm(18,4), gcd(24,36), gcd(24,18), lcm(6,4)", [Lcm(18,4), Gcd(24,36), Gcd(24,18), Lcm(6,4)]);
L := Group((1,2,3,4),(1,3)); H := Group((1,3)); K := Stabilizer(S4,1);
HK := SetProd(H,K);
Chk("grp.cosets.pair-multiples-and-dihedral-in-s4", "|L|, HK = {x(1) in {1,3}}, |HK|, (13)(23), (132)(13)", [Size(L), HK = Filtered(Set(AsList(S4)), x -> 1^x in [1,3]), Size(HK), M((1,3),(2,3)), M((1,3,2),(1,3))]);
Chk("grp.cosets.pair-multiples-and-dihedral-in-s4", "KnL, H(KnL), HK n L, subgroup?", [AsList(Intersection(K,L)), SetProd(H,Intersection(K,L)), Intersection(HK, Set(AsList(L))), IsSubgroup(L, Group(Intersection(HK, Set(AsList(L))))) and Size(Group(Intersection(HK, Set(AsList(L))))) = 4]);
ok := ForAll(Cartesian([1..60],[1..60],[1..60]), t -> t[1] mod t[3] <> 0 or Gcd(t[1], Lcm(t[2],t[3])) = Lcm(Gcd(t[1],t[2]), t[3]));
Chk("grp.cosets.eg-gcd-lcm-law-in-z", "identity for all a,b,c <= 60 with c|a; (24,18,4) sides; (2,1,3) sides", [ok, [Gcd(24,Lcm(18,4)), Lcm(Gcd(24,18),4)], [Gcd(2,Lcm(1,3)), Lcm(Gcd(2,1),3)]]);
r := r4; s := s4;
H := Group(s); L := Group(r^2, s); K := Group(M(s,r));
Chk("grp.cosets.eg-pentagon-in-d4", "r^2, sr, sr^2", [r^2, M(s,r), M(s,r^2)]);
Chk("grp.cosets.eg-pentagon-in-d4", "|KnH|, |KnL|, |<H,K>|, |<L,K>|, s*sr", [Size(Intersection(K,H)), Size(Intersection(K,L)), Size(Group(Concatenation(GeneratorsOfGroup(H),GeneratorsOfGroup(K)))), Size(Group(Concatenation(GeneratorsOfGroup(L),GeneratorsOfGroup(K)))), M(s,M(s,r)) = r]);
Chk("grp.cosets.eg-pentagon-in-d4", "HK={e,s,sr,r}, HK n L = H, KH = {e,sr,s,r^3}, (sr)s", [SetProd(H,K) = Set([(),s,M(s,r),r]), Intersection(SetProd(H,K), Set(AsList(L))) = Set(AsList(H)), SetProd(K,H) = Set([(),M(s,r),s,r^3]), M(s,r,s) = r^3]);
V := Group((1,2)(3,4),(1,3)(2,4)); T := Stabilizer(S4,4); Dsq := Group((1,2,3,4),(1,3));
Chk("grp.cosets.eg-restrict-a-factorisation-of-s4", "|VnT|, |VT|, A4 n T, A4 = V<(123)>, Dsq n T, Dsq = V{e,(13)}", [Size(Intersection(V,T)), Size(SetProd(V,T)), AsList(Intersection(A4,T)), SetProd(V,Group((1,2,3))) = Set(AsList(A4)), AsList(Intersection(Dsq,T)), SetProd(V,Group((1,3))) = Set(AsList(Dsq))]);
H := Group((1,2)); L := Group((1,3)); K := TrivialSubgroup(S3);
Chk("grp.cosets.false-dedekind-without-containment", "S3: H(KnL), HK n L", [SetProd(H,Intersection(K,L)), Intersection(SetProd(H,K), Set(AsList(L)))]);
V4 := Group((1,2)(3,4),(1,3)(2,4)); a := (1,2)(3,4); b := (1,3)(2,4); c := M(a,b);
Ha := Group(a); Kb := Group(b); Lc := Group(c);
Chk("grp.cosets.false-dedekind-without-containment", "V4: HK n L, H(KnL)", [Intersection(SetProd(Ha,Kb), Set(AsList(Lc))) = Set(AsList(Lc)), SetProd(Ha, Intersection(Kb,Lc)) = Set(AsList(Ha))]);
Chk("grp.cosets.false-distributive-law-for-products", "V4: |H(KnL)|, |HK n HL|, b = a*c", [Size(SetProd(Ha,Intersection(Kb,Lc))), Size(Intersection(SetProd(Ha,Kb), SetProd(Ha,Lc))), M(a,c) = b]);
Chk("grp.cosets.false-cancellation-without-containment", "V4: H=<a>,L=<b>,K=<c>: HnK=LnK, HK=LK", [Intersection(Ha,Lc) = Intersection(Kb,Lc), SetProd(Ha,Lc) = SetProd(Kb,Lc)]);
H := Group(s); L := Group(r^2, s); K := Group(M(s,r));
Join := function(X,Y) return Group(Concatenation(GeneratorsOfGroup(X), GeneratorsOfGroup(Y), [One(X)])); end;
Chk("grp.cosets.false-modular-law-for-joins", "|<H,KnL>|, |<H,K> n L|", [Size(Join(H,Intersection(K,L))), Size(Intersection(Join(H,K),L))]);
sm := fail;
for n in [1..8] do for G in AllSmallGroups(n) do subs := AllSubgroups(G);
  for HH in subs do for LL in Filtered(subs, X -> IsSubgroup(X,HH)) do for KK in subs do
    if sm = fail and Join(HH, Intersection(KK,LL)) <> Intersection(Join(HH,KK), LL) then sm := [n, StructureDescription(G)]; fi; od; od; od; od; od;
Chk("grp.cosets.false-modular-law-for-joins", "x.grp.cosets.dedekind-law.12: smallest group with a witness", sm);
Chk("x.grp.cosets.dedekind-law.01", "(a) lcm(45,6), gcd(60,90), gcd(60,45), lcm(15,6); (b) lcm(45,9), lcm(15,9)", [Lcm(45,6), Gcd(60,90), Gcd(60,45), Lcm(15,6), Lcm(45,9), Lcm(15,9)]);
L := A4; H := Group((1,2)(3,4)); K := Stabilizer(S4,4);
Chk("x.grp.cosets.dedekind-law.03", "(a) KnL, H(KnL)", [AsList(Intersection(K,L)), SetProd(H,Intersection(K,L))]);
Chk("x.grp.cosets.dedekind-law.03", "(a) (12)(34)(123), (12)(34)(132)", [M((1,2)(3,4),(1,2,3)), M((1,2)(3,4),(1,3,2))]);
HK := SetProd(H,K);
Chk("x.grp.cosets.dedekind-law.03", "(b) HK = {x(4) in {3,4}}, |HK|, HK n L = H(KnL)", [HK = Filtered(Set(AsList(S4)), x -> 4^x in [3,4]), Size(HK), Intersection(HK, Set(AsList(L))) = SetProd(H,Intersection(K,L))]);
Chk("x.grp.cosets.dedekind-law.03", "(c) (123)(243), in set?; (13),(34) in HK, (13)(34) sends 4 to", [M((1,2,3),(2,4,3)), M((1,2,3),(2,4,3)) in SetProd(H,Intersection(K,L)), (1,3) in HK, (3,4) in HK, 4^M((1,3),(3,4))]);
ok := [true, true];
for n in [1..12] do for G in AllSmallGroups(n) do subs := AllSubgroups(G);
  for HH in subs do for LL in Filtered(subs, X -> IsSubgroup(X,HH)) do for KK in subs do
    if SetProd(Intersection(KK,LL),HH) <> Intersection(SetProd(KK,HH), Set(AsList(LL))) then ok[1] := false; fi;
    if not IsSubset(Intersection(SetProd(HH,KK), SetProd(HH,LL)), SetProd(HH, Intersection(KK,LL))) then ok[2] := false; fi;
  od; od; od; od; od;
Chk("x.grp.cosets.dedekind-law.04", "(a),(d) hold for all triples in groups of order <= 12", ok);
Chk("x.grp.cosets.dedekind-law.04", "(e) D4: H(KnL) with L=D4 = {e,s,sr,r}, r^2 in it", [SetProd(Group(s), Intersection(Group(M(s,r)), D4)) = Set([(),s,M(s,r),r]), r^2 in SetProd(Group(s), Group(M(s,r)))]);
Chk("x.grp.cosets.dedekind-law.06", "|<H,K>|, |HK| in pentagon", [Size(Join(Group(s),Group(M(s,r)))), Size(SetProd(Group(s),Group(M(s,r))))]);
C := Group((1,2,3,4));
for pr in [["(a) H=V, L=A4", V, A4], ["(b) H=A4, L=S4", A4, S4]] do
  HH := pr[2]; LL := pr[3];
  Chk("x.grp.cosets.dedekind-law.07", pr[1], [Size(SetProd(LL,C)), Size(SetProd(HH,C)), Size(Intersection(LL,C))/Size(Intersection(HH,C)), Size(LL)/Size(HH), Size(SetProd(LL,C))/Size(SetProd(HH,C)) * Size(Intersection(LL,C))/Size(Intersection(HH,C))]);
od;
failA := []; failB := [];
for n in [1..24] do for G in AllSmallGroups(n) do subs := AllSubgroups(G);
  for HH in subs do for KK in subs do for NN in subs do
    if Gcd(Size(NN), Size(HH)) = 1 and Gcd(Size(NN), Size(KK)) = 1 and SetProd(HH,NN) = SetProd(KK,NN) and HH <> KK then
      if Permute(HH,KK) then AddSet(failA, IdGroup(G)); else AddSet(failB, IdGroup(G)); fi; fi;
  od; od; od; od; od;
Chk("x.grp.cosets.dedekind-law.11", "(a) failures in groups <= 24", failA);
Chk("x.grp.cosets.dedekind-law.11", "(b) failures in groups <= 24 (IdGroup)", failB);
Chk("x.grp.cosets.dedekind-law.11", "(b) named groups: S3, A4, D6, C3xS3, S4 ids", [IdGroup(S3), IdGroup(A4), IdGroup(DihedralGroup(12)), IdGroup(DirectProduct(CyclicGroup(3),SymmetricGroup(3))), IdGroup(S4)]);
H := Group((1,2)); K := Group((1,3)); N := Group((1,2,3));
Chk("x.grp.cosets.dedekind-law.11", "(b) S3 witness: |HN|, |KN|, HK n N", [Size(SetProd(H,N)), Size(SetProd(K,N)), Intersection(SetProd(H,K), Set(AsList(N)))]);
Chk("x.grp.cosets.dedekind-law.12", "smallest order with H <= L, K and <H, K n L> <> <H,K> n L (sweep orders 1..8)",
  First([1..8], n -> ForAny(AllSmallGroups(n), function(G) local S; S := AllSubgroups(G);
     return ForAny(S, L -> ForAny(Filtered(S, H -> IsSubgroup(L,H)), H -> ForAny(S, K -> ClosureGroup(H, Intersection(K,L)) <> Intersection(ClosureGroup(H,K), L)))); end)));
Print("\n#### 07-conjugation.md\n");
# Lesson conjugation g x g^-1 = Cj(g,x) (permutations, right-to-left composition). Matrices multiply as usual (no reversal).
r := r4; s := s4;
Chk("grp.cosets.pair-square-reflection-and-relabelled-cycle", "r s r^-1, r^2, r^2 s r^-2", [Cj(r,s), r^2, Cj(r^2,s)]);
Chk("grp.cosets.pair-square-reflection-and-relabelled-cycle", "sigma=(124): sigma(1..4); sigma c sigma^-1 for c=(123)", [List([1..4], i -> i^(1,2,4)), Cj((1,2,4),(1,2,3))]);
Classes := function(G) return Set(List(AsList(G), x -> Set(List(AsList(G), g -> Cj(g,x))))); end;
Chk("grp.cosets.eg-classes-of-small-groups", "S3 classes", Classes(S3));
Chk("grp.cosets.eg-classes-of-small-groups", "D4 classes", Classes(D4));
Chk("grp.cosets.eg-classes-of-small-groups", "D4: rs, r^3s, r^2s", [M(r,s), M(r^3,s), M(r^2,s)]);
Chk("grp.cosets.eg-classes-of-small-groups", "Q8 class sizes", Collected(List(ConjugacyClasses(Q8), Size)));
Chk("grp.cosets.eg-classes-of-small-groups", "A4 classes", Classes(A4));
Chk("grp.cosets.eg-classes-of-small-groups", "A4: each 3-cycle's inverse in the other class", ForAll(Filtered(AsList(A4), x -> Order(x)=3), x -> not x^-1 in Set(List(AsList(A4), g -> Cj(g,x)))));
A := [[1,1],[0,2]]; Q := [[1,1],[0,1]];
Chk("grp.cosets.eg-similar-matrices", "Q^-1 A Q, Q diag(1,2) Q^-1", [Q^-1*A*Q, Q*[[1,0],[0,2]]*Q^-1]);
Ps := [[[1,1],[0,1]], [[0,1],[1,0]], [[2,1],[1,1]], [[1,2],[3,4]]];
Chk("grp.cosets.eg-similar-matrices", "det, trace, char poly invariant under 4 choices of P", ForAll(Ps, P -> DeterminantMat(P*A*P^-1) = DeterminantMat(A) and TraceMat(P*A*P^-1) = TraceMat(A) and CharacteristicPolynomial(P*A*P^-1) = CharacteristicPolynomial(A)));
P := [[0,1],[1,0]];
Chk("grp.cosets.eg-similar-matrices", "P [[1,1],[0,1]] P^-1", P*[[1,1],[0,1]]*P^-1);
H := Group((1,2));
Chk("grp.cosets.eg-conjugate-subgroups-s3-d4", "S3: (13)H(13)^-1, (23)H(23)^-1; #classes of subgroups and sizes", [List(H, x -> Cj((1,3),x)), List(H, x -> Cj((2,3),x)), List(ConjugacyClassesSubgroups(S3), Size)]);
ConjSubs := function(G, X) return Set(List(AsList(G), g -> Set(List(AsList(X), x -> Cj(g,x))))); end;
Chk("grp.cosets.eg-conjugate-subgroups-s3-d4", "D4: conjugates of <s>, of <rs>; sizes of classes of subgroups (with orders)", [ConjSubs(D4, Group(s)) = Set([Set(AsList(Group(s))), Set(AsList(Group(M(r^2,s))))]), ConjSubs(D4, Group(M(r,s))) = Set([Set(AsList(Group(M(r,s)))), Set(AsList(Group(M(r^3,s))))]), List(ConjugacyClassesSubgroups(D4), c -> [Size(Representative(c)), Size(c)])]);
Chk("grp.cosets.eg-conjugate-subgroups-s3-d4", "S4: sigma St(i) sigma^-1 = St(sigma(i)) for all sigma, i", ForAll(Cartesian(AsList(S4),[1..4]), p -> Set(List(AsList(Stabilizer(S4,p[2])), x -> Cj(p[1],x))) = Set(AsList(Stabilizer(S4, p[2]^p[1])))));
ok := true;
for n in [3..12] do rr := PermList(Concatenation([2..n],[1])); ss := PermList(Concatenation([1], Reversed([2..n])));
  if Cj(ss,rr) <> rr^-1 then ok := false; fi;
  for k in [0..n-1] do for j in [0..n-1] do
    if Cj(M(rr^j,ss), rr^k) <> rr^-k or Cj(rr^j, rr^k) <> rr^k then ok := false; fi;
    if Cj(rr^j, M(rr^k,ss)) <> M(rr^(k+2*j),ss) then ok := false; fi;
    if Cj(ss, M(rr^k,ss)) <> M(rr^-k,ss) then ok := false; fi; od; od; od;
Chk("grp.cosets.eg-classes-of-dn", "three conjugation rules for 3 <= n <= 12", ok);
# affine maps of Q as [alpha, beta] : q -> alpha q + beta; Comp(f,g) = f after g
aa := [2,0]; tt := [1,1];
Chk("grp.cosets.eg-affine-group-of-q", "a t a^-1, a^-1 t a, a t^m a^-1 for m=-3..3", [Comp(aa,Comp(tt,Inv(aa))), Comp(Inv(aa),Comp(tt,aa)), List([-3..3], m -> Comp(aa, Comp([1,m], Inv(aa))))]);
Chk("grp.cosets.false-same-order-conjugate", "D4: order s, order r^2, class of r^2", [Order(s), Order(r^2), Set(List(AsList(D4), g -> Cj(g,r^2)))]);
Chk("grp.cosets.false-same-order-subgroups-conjugate", "D4: conjugates of <r^2>", ConjSubs(D4, Group(r^2)));
Chk("grp.cosets.false-conjugate-in-subgroup", "(23)(123)(23)^-1; class of (123) in A3", [Cj((2,3),(1,2,3)), Set(List(AsList(A3), g -> Cj(g,(1,2,3))))]);
Chk("grp.cosets.false-element-conjugate-to-inverse", "A4 class of (123); contains (132)?; S4 elements conjugating (123) to (132)", [Set(List(AsList(A4), g -> Cj(g,(1,2,3)))), (1,3,2) in List(AsList(A4), g -> Cj(g,(1,2,3))), Filtered(AsList(S4), g -> Cj(g,(1,2,3)) = (1,3,2))]);
g := (1,2); h := (1,3); x := (1,2);
Chk("grp.cosets.false-conjugate-twice-by-gh", "h(gxg^-1)h^-1, gh, (gh)x(gh)^-1, hg, (hg)x(hg)^-1", [Cj(h,Cj(g,x)), M(g,h), Cj(M(g,h),x), M(h,g), Cj(M(h,g),x)]);
Chk("grp.cosets.false-conjugate-into-is-equal", "a^-1 t a is q -> q + 1/2", Comp(Inv(aa),Comp(tt,aa)));
Chk("x.grp.cosets.conjugation.01", "(a) (12)(34) (134) ..^-1; (b) (123) (12)(34) ..^-1", [Cj((1,2)(3,4),(1,3,4)), Cj((1,2,3),(1,2)(3,4))]);
Chk("x.grp.cosets.conjugation.01", "(c) r s r^-1 = r^2 s, s r s^-1 = r^3", [Cj(r,s) = M(r^2,s), Cj(s,r) = r^3, M(r^2,s)]);
# Q8 as abstract group: lesson's ij = k is GAP's i*j (no reversal for an abstract group)
Fq := FreeGroup("i","j"); Qp := Fq / [Fq.1^4, Fq.1^2*Fq.2^-2, Fq.2^-1*Fq.1*Fq.2*Fq.1]; iso := IsomorphismPermGroup(Qp);
qi := Image(iso, Qp.1); qj := Image(iso, Qp.2); qk := qi*qj; m1 := qi^2;
Chk("x.grp.cosets.conjugation.01", "(d) Q8 check relations jk=i, ki=j; i j i^-1 = -j; j i j^-1 = -i", [qj*qk = qi, qk*qi = qj, qi*qj*qi^-1 = m1*qj, qj*qi*qj^-1 = m1*qi, Size(Image(iso))]);
Chk("x.grp.cosets.conjugation.01", "(e) P A P^-1", [[1,1],[0,1]]*[[1,0],[0,2]]*[[1,1],[0,1]]^-1);
Nm := 0;
for n in [5,6] do
  rr := PermList(Concatenation([2..n],[1])); ss := PermList(Concatenation([1], Reversed([2..n]))); Dn := Group(rr,ss);
  Nm := function(x) local i; for i in [0..n-1] do if x = rr^i then return Concatenation("r^",String(i)); fi; if x = M(rr^i,ss) then return Concatenation("r^",String(i),"s"); fi; od; end;
  Chk("x.grp.cosets.conjugation.02", Concatenation("classes of D", String(n)), List(Classes(Dn), c -> List(c, Nm)));
od;
Chk("x.grp.cosets.conjugation.02", "#classes of D_n, n=3..14, vs (n+3)/2 odd, (n+6)/2 even", List([3..14], n -> [n, NrConjugacyClasses(DihedralGroup(2*n)), (n + 3 + 3*((n+1) mod 2))/2]));
# affine group of order 21 on Z/7 (points 1..7 represent 0..6)
ax := PermList(List([0..6], q -> (2*q mod 7) + 1)); xx := PermList(List([0..6], q -> ((q+1) mod 7) + 1));
Chk("x.grp.cosets.conjugation.05", "order of <a,x>; a x a^-1 = x^2; a^-k x a^k = x^(4^k), k=0..6", [Size(Group(ax,xx)), Cj(ax,xx) = xx^2, List([0..6], k -> Cj(ax^-k, xx) = xx^(4^k))]);
Chk("x.grp.cosets.conjugation.05", "affine Q: t=-1 example: a x a^-1 for a: q->-q, x: q->q+1", Comp([-1,0], Comp([1,1], Inv([-1,0]))));
a := (1,2); b := (1,3); c := (1,2,3);
Chk("x.grp.cosets.conjugation.07", "(ab)^-1, abc, acb", [M(a,b)^-1, M(a,b,c), M(a,c,b)]);
ok := true;
for n in [1..10] do for G in AllSmallGroups(n) do for t in Cartesian(AsList(G),AsList(G),AsList(G)) do
  if not IsConjugate(G, t[1]*t[2]*t[3], t[2]*t[3]*t[1]) then ok := false; fi; od; od; od;
Chk("x.grp.cosets.conjugation.07", "abc conjugate to bca in all groups of order <= 10", ok);
Chk("x.grp.cosets.conjugation.08", "(a) A4 classes of subgroups: [order, size]", List(ConjugacyClassesSubgroups(A4), c -> [Size(Representative(c)), Size(c)]));
Chk("x.grp.cosets.conjugation.08", "(a) (123) conj of (12)(34); (132) conj", [Cj((1,2,3),(1,2)(3,4)), Cj((1,3,2),(1,2)(3,4))]);
Chk("x.grp.cosets.conjugation.08", "(b) <(12)>~<(34)>, <(12)(34)>~<(13)(24)>, <(12)>~<(12)(34)> in S4", [IsConjugate(S4,Group((1,2)),Group((3,4))), IsConjugate(S4,Group((1,2)(3,4)),Group((1,3)(2,4))), IsConjugate(S4,Group((1,2)),Group((1,2)(3,4))), Cj((1,3)(2,4),(1,2)), Cj((2,3),(1,2)(3,4))]);
Chk("x.grp.cosets.conjugation.09", "(a) every element of D_n conjugate to inverse, n=3..12", ForAll([3..12], n -> ForAll(DihedralGroup(IsPermGroup,2*n), x -> IsConjugate(DihedralGroup(IsPermGroup,2*n), x, x^-1))));
Chk("x.grp.cosets.conjugation.09", "(b) (123)~(132) in A4; (c) (12)~(12)(34) in S4", [IsConjugate(A4,(1,2,3),(1,3,2)), IsConjugate(S4,(1,2),(1,2)(3,4))]);
Chk("x.grp.cosets.conjugation.11", "(13){e,(12)}(13)^-1", List(Group((1,2)), x -> Cj((1,3),x)));
Chk("x.grp.cosets.conjugation.17", "(b) P [[1,1],[0,1]] P", [[0,1],[1,0]]*[[1,1],[0,1]]*[[0,1],[1,0]]);
Chk("x.grp.cosets.conjugation.17", "(c) I central; (d) dets 2, 3", [DeterminantMat([[2,0],[0,1]]), DeterminantMat([[1,0],[0,3]])]);
G2 := GL(2,2); o := One(GF(2)); z := 0*o;
Chk("x.grp.cosets.conjugation.17", "(e) class sizes of GL2(F2)", Collected(List(ConjugacyClasses(G2), Size)));
Qm := [[o,o],[z,o]]; Sm := [[z,o],[o,z]];
Chk("x.grp.cosets.conjugation.17", "(e) Q [[0,1],[1,0]] Q^-1 = [[1,0],[1,1]]; S [[0,1],[1,1]] S^-1 = [[1,1],[1,0]]; orders of listed elements", [Qm*Sm*Qm^-1 = [[o,z],[o,o]], Sm*[[z,o],[o,o]]*Sm^-1 = [[o,o],[o,z]], List([[[z,o],[o,z]],[[o,o],[z,o]],[[o,z],[o,o]],[[z,o],[o,o]],[[o,o],[o,z]]], Order)]);
# Ex 10: affine maps [alpha, beta] = (q -> alpha q + beta); a = [2,0], t = [1,1]
Chk("x.grp.cosets.conjugation.10", "a t^k a^-1 = translation by 2k (k=-5..5)", ForAll([-5..5], k -> Comp(Comp([2,0],[1,k]), Inv([2,0])) = [1, 2*k]));
Print("\n#### 08-normal-subgroups.md\n");
r := r4; s := s4; R := Group(r); H := Group(s);
Chk("grp.cosets.pair-rotations-and-a-reflection-in-d4", "rs, r^2s, r^3s, sr = r^3 s", [M(r,s), M(r^2,s), M(r^3,s), M(s,r) = M(r^3,s)]);
Chk("grp.cosets.pair-rotations-and-a-reflection-in-d4", "R: left cosets = right cosets; RR, R(sR), (sR)R, (sR)(sR); sRs^-1 = R", [LCosets(D4,R) = RCosets(D4,R), SetProd(R,R) = Set(AsList(R)), SetProd(R,LC(R,s)) = LC(R,s), SetProd(LC(R,s),R) = LC(R,s), SetProd(LC(R,s),LC(R,s)) = Set(AsList(R)), Cj(s,r) = r^3]);
Chk("grp.cosets.pair-rotations-and-a-reflection-in-d4", "H=<s>: left cosets gH and right Hg for g = e, r, r^2, r^3", List([(),r,r^2,r^3], g -> [LC(H,g), RC(H,g)]));
Chk("grp.cosets.pair-rotations-and-a-reflection-in-d4", "(rH)(rH) = {e,r^2,s,r^2s}?, r s r^-1 = r^2 s", [SetProd(LC(H,r),LC(H,r)) = Set([(),r^2,s,M(r^2,s)]), Cj(r,s) = M(r^2,s)]);
Chk("grp.cosets.eg-normal-subgroups", "A_n normal in S_n, n=3,4,5; rotations normal in D_n, n=3..12; SL2(3) normal in GL2(3); V4 normal in S4", [List([3,4,5], n -> IsNormal(SymmetricGroup(n), AlternatingGroup(n))), ForAll([3..12], n -> IsNormal(Group(PermList(Concatenation([2..n],[1])), PermList(Concatenation([1], Reversed([2..n])))), Group(PermList(Concatenation([2..n],[1]))))), IsNormal(GL(2,3), SL(2,3)), IsNormal(S4, Group((1,2)(3,4),(1,3)(2,4)))]);
Chk("grp.cosets.eg-normal-subgroups", "g t_b g^-1 = t_(alpha b) for (alpha,beta,b) = (2,3,1), (-1/2,5,3), (7,-1,-2/3)", List([[2,3,1],[-1/2,5,3],[7,-1,-2/3]], v -> Comp([v[1],v[2]], Comp([1,v[3]], Inv([v[1],v[2]]))) = [1, v[1]*v[3]]));
Chk("grp.cosets.eg-not-normal", "r s r^-1 in <s>?; (14)(12)(14)^-1; St(4)^(14) = St(1)", [Cj(r,s), Cj(r,s) in H, Cj((1,4),(1,2)), Set(List(AsList(Stabilizer(S4,4)), x -> Cj((1,4),x))) = Set(AsList(Stabilizer(S4,1)))]);
Chk("grp.cosets.eg-not-normal", "w u w^-1", [[0,1],[1,0]]*[[1,1],[0,1]]*[[0,1],[1,0]]^-1);
cs := [3,6,6,8];
sums := Set(List(Combinations(cs), c -> 1 + Sum(c)));
Chk("grp.cosets.eg-normal-subgroups-of-s4", "S4 class sizes; possible sums; those dividing 24", [Collected(List(ConjugacyClasses(S4), Size)), sums, Filtered(sums, x -> 24 mod x = 0)]);
Chk("grp.cosets.eg-normal-subgroups-of-s4", "#subgroups of S4, orders of normal subgroups", [Size(AllSubgroups(S4)), List(NormalSubs(S4), Size)]);
H := Group((1,2)); a := (1,3);
Chk("grp.cosets.eg-product-of-cosets-in-s3", "aH, four products, |(aH)(aH)|, (aA3)(aA3) = A3", [LC(H,a), [M((1,3),(1,3)), M((1,3),(1,2,3)), M((1,2,3),(1,3)), M((1,2,3),(1,2,3))], Size(SetProd(LC(H,a),LC(H,a))), SetProd(LC(A3,a),LC(A3,a)) = Set(AsList(A3))]);
Chk("grp.cosets.false-every-subgroup-normal", "(13)(12)(13)^-1; smallest non-normal subgroup's group order", [Cj((1,3),(1,2)), First([1..8], n -> ForAny(AllSmallGroups(n), G -> ForAny(AllSubgroups(G), X -> not IsNormal(G,X))))]);
Chk("grp.cosets.false-normal-means-elementwise-commuting", "(12)(123), (123)(12), (132)(12)", [M((1,2),(1,2,3)), M((1,2,3),(1,2)), M((1,3,2),(1,2))]);
fq := First(Concatenation(List([1..16], AllSmallGroups)), G -> not IsAbelian(G) and ForAll(AllSubgroups(G), X -> IsNormal(G,X)));
Chk("grp.cosets.false-all-subgroups-normal-implies-abelian", "Q8: #subgroups, all normal, abelian; D4 all normal?; smallest non-abelian group with all subgroups normal", [Size(AllSubgroups(Q8)), ForAll(AllSubgroups(Q8), X -> IsNormal(Q8,X)), IsAbelian(Q8), ForAll(AllSubgroups(D4), X -> IsNormal(D4,X)), IdGroup(fq), StructureDescription(fq)]);
Chk("grp.cosets.false-one-sided-containment", "g^-1 t g for g: q->2q, t: q->q+1", Comp(Inv([2,0]), Comp([1,1],[2,0])));
Chk("grp.cosets.false-generator-test-without-inverses", "a b a^-1, a^-1 b a", [Comp([2,0],Comp([1,1],Inv([2,0]))), Comp(Inv([2,0]),Comp([1,1],[2,0]))]);
# permutations of Z restricted to a window: sigma (i i+1) sigma^-1 and sigma^-1 (0 1) sigma, as maps on integers
sg := n -> n + 1; sgi := n -> n - 1;
Tp := function(i, n) if n = i then return i+1; elif n = i+1 then return i; else return n; fi; end;
Chk("grp.cosets.false-generator-test-without-inverses", "on -3..5: sigma (2 3) sigma^-1 = (3 4); sigma^-1 (0 1) sigma = (-1 0)", [ForAll([-3..5], n -> sg(Tp(2, sgi(n))) = Tp(3, n)), ForAll([-3..5], n -> sgi(Tp(0, sg(n))) = Tp(-1, n))]);
rr := (1,2,3,4,5,6); ss := (2,6)(3,5); D6 := Group(rr,ss);
cl := Set(List(AsList(D6), g -> Cj(g,ss)));
Chk("grp.cosets.false-union-of-classes-is-normal-subgroup", "D6: class of s = {s, sr^2, sr^4}?; {e} u class closed?; s*sr^2 = r^2", [cl = Set([ss, M(ss,rr^2), M(ss,rr^4)]), ForAll(Cartesian(Union(cl,[()]),Union(cl,[()])), p -> M(p[1],p[2]) in Union(cl,[()])), M(ss,M(ss,rr^2)) = rr^2, Cj(rr,ss) = M(rr^2,ss), M(rr^2,ss) = M(ss,rr^-2)]);
Chk("x.grp.cosets.normal-subgroups.01", "S3: orders of normal subgroups; #subgroups", [List(NormalSubs(S3), Size), Size(AllSubgroups(S3))]);
Chk("x.grp.cosets.normal-subgroups.02", "(a) D4 normal subgroups: generators listed in lesson normal?", List([Group(()), Group(r^2), Group(r), Group(r^2,s), Group(r^2,M(r,s)), D4], X -> IsNormal(D4,X)));
Chk("x.grp.cosets.normal-subgroups.02", "(a) reflection subgroups normal?; #normal subgroups", [List([0..3], k -> IsNormal(D4, Group(M(r^k,s)))), Size(NormalSubs(D4))]);
Chk("x.grp.cosets.normal-subgroups.02", "(b) Q8 #normal subgroups", Size(NormalSubs(Q8)));
ok := true;
for n in [1..24] do for G in AllSmallGroups(n) do for NN in NormalSubs(G) do if Size(NN) = 2 and not IsSubset(Centre(G), NN) then ok := false; fi; od; od; od;
Chk("x.grp.cosets.normal-subgroups.03", "(d) normal subgroups of order 2 central, groups <= 24", ok);
Chk("x.grp.cosets.normal-subgroups.03", "(c) (123) commutes with (12)?", M((1,2,3),(1,2)) = M((1,2),(1,2,3)));
sums := Set(List(Combinations([3,4,4]), c -> 1 + Sum(c)));
Chk("x.grp.cosets.normal-subgroups.07", "A4 class sizes; sums; dividing 12; normal subgroups' orders", [Collected(List(ConjugacyClasses(A4), Size)), sums, Filtered(sums, x -> 12 mod x = 0), List(NormalSubs(A4), Size)]);
Xm := [[0,-1],[1,0]]; P := [[2,0],[0,1]];
Chk("x.grp.cosets.normal-subgroups.09", "(b) P X P^-1; (c); (e) P X P^-1 and X X^T", [[[1,1],[0,1]]*[[1,0],[0,2]]*[[1,1],[0,1]]^-1, [[0,1],[1,0]]*[[1,1],[0,1]]*[[0,1],[1,0]]^-1, P*Xm*P^-1, Xm*TransposedMat(Xm)]);
Chk("x.grp.cosets.normal-subgroups.09", "(a),(d) in GL2(3)/GL3(2) instances: scalars normal, SL normal; diagonal, upper triangular normal?", [IsNormal(GL(2,3), Group(Z(3)*One(GL(2,3)))), IsNormal(GL(2,3), SL(2,3)), IsNormal(GL(2,3), Group([[Z(3),0*Z(3)],[0*Z(3),Z(3)^0]], [[Z(3)^0,0*Z(3)],[0*Z(3),Z(3)]])), IsNormal(GL(2,3), Group([[Z(3)^0,Z(3)^0],[0*Z(3),Z(3)^0]], [[Z(3),0*Z(3)],[0*Z(3),Z(3)^0]], [[Z(3)^0,0*Z(3)],[0*Z(3),Z(3)]]))]);
Chk("x.grp.cosets.normal-subgroups.15", "a b a^-1 = b^2, a^-1 b a not a translation by an integer", [Comp([2,0],Comp([1,1],Inv([2,0]))) = [1,2], Comp(Inv([2,0]),Comp([1,1],[2,0]))]);
H := Group((1,2)); cos := LCosets(S3,H);
Chk("x.grp.cosets.normal-subgroups.16", "(a) H*(13)H", SetProd(H, LC(H,(1,3))));
Chk("x.grp.cosets.normal-subgroups.16", "(b) #pairs (X,Y) with XY a left coset; all have Y = H?", [Number(Cartesian(cos,cos), p -> SetProd(p[1],p[2]) in cos), ForAll(Filtered(Cartesian(cos,cos), p -> SetProd(p[1],p[2]) in cos), p -> p[2] = Set(AsList(H)))]);
ok := [true, true];
for n in [1..24] do for G in AllSmallGroups(n) do for HH in AllSubgroups(G) do
  cond := ForAll(Cartesian(AsList(G),AsList(G)), p -> not p[1]*p[2] in HH or p[2]*p[1] in HH);
  if cond <> IsNormal(G,HH) then ok[1] := false; fi;
  if IsNormal(G,HH) then for KK in List(ConjugacyClassesSubgroups(G), Representative) do if not IsNormal(KK, Intersection(HH,KK)) then ok[2] := false; fi; od; fi;
od; od; od;
Chk("x.grp.cosets.normal-subgroups.21", "(a) condition iff normal; (c) HnK normal in K: groups <= 24", ok);
K := Group((1,2)(3,4));
Chk("x.grp.cosets.normal-subgroups.21", "(b) (13)(12)(34)(13)^-1, in K?, K normal in S4?", [Cj((1,3),(1,2)(3,4)), Cj((1,3),(1,2)(3,4)) in K, IsNormal(S4,K)]);
Print("\n#### 09-normal-calculus.md\n");
r := r4; s := s4; V := Group(r^2, s); K := Group(s);
Chk("grp.cosets.pair-reflection-in-d4-and-double-transposition-in-a4", "Case1: V abelian, K normal in V, V normal in D4, r s r^-1, in K?", [IsAbelian(V), IsNormal(V,K), IsNormal(D4,V), Cj(r,s), Cj(r,s) in K, M(s,r^-1) = M(r,s)]);
V4 := Group((1,2)(3,4),(1,3)(2,4)); K := Group((1,2)(3,4));
Chk("grp.cosets.pair-reflection-in-d4-and-double-transposition-in-a4", "Case2: K normal in V4, V4 normal in A4, (123)(12)(34)(123)^-1", [IsNormal(V4,K), IsNormal(A4,V4), Cj((1,2,3),(1,2)(3,4))]);
H := Group((1,2)); HN := SetProd(H, V4); rho := (1,3,2,4);
Chk("grp.cosets.eg-hn-in-s4", "|HnN|, |HN|, (12)*each of V4", [Size(Intersection(H,V4)), Size(HN), List([(1,2)(3,4),(1,3)(2,4),(1,4)(2,3)], x -> M((1,2),x))]);
Chk("grp.cosets.eg-hn-in-s4", "rho^2, order rho, HN = <rho,(12)>, rho (12) rho^-1, HN normal in S4", [rho^2, Order(rho), Set(AsList(Group(rho,(1,2)))) = HN, Cj(rho,(1,2)), IsNormal(S4, Group(HN))]);
Chk("grp.cosets.eg-hn-in-s4", "<(12)>V4, <(13)>V4, <(14)>V4 distinct and all subgroups of order 8", [Size(Set([SetProd(Group((1,2)),V4), SetProd(Group((1,3)),V4), SetProd(Group((1,4)),V4)])), Set(List(Filtered(AllSubgroups(S4), X -> Size(X)=8), X -> Set(AsList(X)))) = Set([SetProd(Group((1,2)),V4), SetProd(Group((1,3)),V4), SetProd(Group((1,4)),V4)])]);
G := Group((1,2,3),(4,5,6,7,8),(4,8)(5,7));
Chk("grp.cosets.eg-element-of-order-fifteen", "|G|, (48)(57) conj of (45678), P,Q normal, order of (123)(45678), abelian", [Size(G), Cj((4,8)(5,7),(4,5,6,7,8)), IsNormal(G,Group((1,2,3))), IsNormal(G,Group((4,5,6,7,8))), Order(M((1,2,3),(4,5,6,7,8))), IsAbelian(G)]);
R := Group(r);
Chk("grp.cosets.eg-d4-product-of-normal-abelian", "R,V normal & abelian; |RnV|; |RV|; rs; sr = r^3 s", [IsNormal(D4,R), IsNormal(D4,V), IsAbelian(R), IsAbelian(V), Size(Intersection(R,V)), Size(SetProd(R,V)), M(r,s), M(s,r), M(s,r) = M(r^3,s)]);
ModOK := function(G) local NS, a, b, c; NS := NormalSubs(G);
  for a in NS do for b in NS do for c in NS do
    if IsSubgroup(c,a) and SetProd(a, Intersection(b,c)) <> Intersection(SetProd(a,b), Set(AsList(c))) then return false; fi; od; od; od; return true; end;
Chk("grp.cosets.eg-normal-subgroup-lattices", "D4, Q8, S4: normal subgroup orders; modular law on all triples", List([D4, Q8, S4], G -> [List(NormalSubs(G), Size), ModOK(G)]));
V2 := Group(r^2, M(r,s));
Chk("grp.cosets.eg-normal-subgroup-lattices", "D4: R n (VV') = R, (RnV)(RnV') = Z; pairwise intersections of order-4 normal subgroups", [Intersection(R, Group(SetProd(V,V2))) = R, Size(SetProd(Intersection(R,V),Intersection(R,V2))), List([[R,V],[R,V2],[V,V2]], p -> AsList(Intersection(p[1],p[2])))]);
Chk("grp.cosets.eg-normal-subgroup-lattices", "S4 normal subgroups form a chain", ForAll(Combinations(NormalSubs(S4),2), p -> IsSubgroup(p[1],p[2]) or IsSubgroup(p[2],p[1])));
wit := [];
for n in [1..16] do for G in AllSmallGroups(n) do
  for NN in NormalSubs(G) do for KK in NormalSubs(NN) do if not IsNormal(G,KK) then AddSet(wit, IdGroup(G)); fi; od; od; od; od;
Chk("grp.cosets.false-normality-transitive", "groups of order <= 16 with K normal in N normal in G, K not normal in G", wit);
Chk("grp.cosets.false-normality-transitive", "order-8 witnesses (D4 = [8,3])", Filtered(wit, x -> x[1] = 8));
Chk("grp.cosets.false-disjoint-subgroups-commute", "(12)(123), (123)(12), c = n m n^-1 m^-1, (12)(23)", [M((1,2),(1,2,3)), M((1,2,3),(1,2)), M((1,2),(1,2,3),(1,2),(1,3,2)), M((1,2),(2,3))]);
Chk("grp.cosets.false-disjoint-subgroups-commute", "pieces: n m n^-1, m n^-1 m^-1", [Cj((1,2),(1,2,3)), Cj((1,2,3),(1,2))]);
C4 := Group((1,2,3,4));
Chk("grp.cosets.false-intersection-with-normal-is-normal", "S4: <(1234)> n A4; normal?; conj by (12)", [AsList(Intersection(C4,A4)), IsNormal(S4, Intersection(C4,A4)), Cj((1,2),(1,3)(2,4))]);
# group of maps t -> u t + v on Z/8 (points 1..8 represent 0..7)
Aff := function(u,v) return PermList(List([0..7], t -> ((u*t + v) mod 8) + 1)); end;
a := Aff(1,1); b := Aff(5,0); G := Group(a,b); B := Group(b);
Chk("grp.cosets.false-permutable-is-normal", "|G|, order a, order b, b a b^-1 = a^5, B normal?, a b a^-1 = a^4 b", [Size(G), Order(a), Order(b), Cj(b,a) = a^5, IsNormal(G,B), Cj(a,b) = M(a^4,b), IdGroup(G)]);
Chk("grp.cosets.false-permutable-is-normal", "B permutes with every subgroup; all pairs of subgroups permute", [ForAll(AllSubgroups(G), X -> Permute(B,X)), ForAll(Cartesian(AllSubgroups(G),AllSubgroups(G)), p -> Permute(p[1],p[2]))]);
wit := [];
for n in [1..15] do for G2 in AllSmallGroups(n) do subs := AllSubgroups(G2);
  for XX in subs do if not IsNormal(G2,XX) and ForAll(subs, Y -> Permute(XX,Y)) then AddSet(wit, IdGroup(G2)); fi; od; od; od;
Chk("grp.cosets.false-permutable-is-normal", "groups of order < 16 with a permutable non-normal subgroup", wit);
Chk("grp.cosets.false-permutable-is-normal", "permutable = normal in S3, D4, Q8, A4, S4", List([S3, D4, Q8, A4, S4], G2 -> ForAll(AllSubgroups(G2), XX -> ForAll(AllSubgroups(G2), Y -> Permute(XX,Y)) = IsNormal(G2,XX))));
Chk("grp.cosets.false-permutable-is-normal", "non-abelian groups of order < 16 (count)", Number(Concatenation(List([1..15], AllSmallGroups)), G2 -> not IsAbelian(G2)));
H := Group(s); K := Group(M(r^2,s));
Chk("grp.cosets.false-normal-product-has-normal-factor", "D4: HK = V?, HK normal, H normal, K normal, r(r^2s)r^-1 = s", [SetProd(H,K) = Set(AsList(V)), IsNormal(D4,V), IsNormal(D4,H), IsNormal(D4,K), Cj(r,M(r^2,s)) = s]);
D := Group((1,2,3,4),(1,3)); St := Stabilizer(S4,4);
Chk("grp.cosets.false-normal-product-has-normal-factor", "S4: |DS|, D normal, S normal", [Size(SetProd(D,St)), IsNormal(S4,D), IsNormal(S4,St)]);
wit := [];
for n in [1..7] do for G2 in AllSmallGroups(n) do subs := AllSubgroups(G2);
  for XX in subs do for Y in subs do if Permute(XX,Y) and IsNormal(G2, Group(SetProd(XX,Y))) and not IsNormal(G2,XX) and not IsNormal(G2,Y) then AddSet(wit, IdGroup(G2)); fi; od; od; od; od;
Chk("grp.cosets.false-normal-product-has-normal-factor", "witnesses of order < 8", wit);
rr := (1,2,3,4,5,6); ss := (2,6)(3,5); D6 := Group(rr,ss);
for t in [["(a)", A4, V4, Group((1,2,3))], ["(b)", D6, Group(rr^2), Group(rr^3, ss)], ["(c)", S4, A4, Group((1,2,3,4))], ["(d)", S4, V4, Stabilizer(S4,4)]] do
  Chk("x.grp.cosets.normal-calculus.01", t[1], [IsNormal(t[2],t[3]), Size(Intersection(t[4],t[3])), Size(SetProd(t[4],t[3])), Size(t[2])]);
od;
Chk("x.grp.cosets.normal-calculus.01", "(b) H = {e,r^3,s,r^3s} is a subgroup of order 4", Size(Group(rr^3,ss)));
ok := [true, true];
for n in [1..24] do for G2 in AllSmallGroups(n) do for NN in NormalSubs(G2) do for HH in List(ConjugacyClassesSubgroups(G2), Representative) do
  if IsSubgroup(HH,NN) and not IsNormal(HH,NN) then ok[1] := false; fi;
  if not IsNormal(HH, Intersection(HH,NN)) then ok[2] := false; fi; od; od; od; od;
Chk("x.grp.cosets.normal-calculus.02", "(b),(d) hold in groups of order <= 24", ok);
Chk("x.grp.cosets.normal-calculus.02", "(f) rho (12) rho^-1, H normal in HN?", [Cj(rho,(1,2)), IsNormal(Group(HN), H)]);
A := Group(rr^3); Bq := Group(rr^2); Rr := Group(rr); P := Group(rr^2,ss); P2 := Group(rr^2,M(rr,ss));
Chk("x.grp.cosets.normal-calculus.03", "D6 normal subgroups (orders); listed ones normal", [List(NormalSubs(D6), Size), List([A,Bq,Rr,P,P2], X -> IsNormal(D6,X))]);
L7 := [TrivialSubgroup(D6), A, Bq, Rr, P, P2, D6]; nm := ["1","A","B","R","P","P'","D6"];
Chk("x.grp.cosets.normal-calculus.03", "(a) proper inclusions among A,B,R,P,P'", Filtered(List(Cartesian([2..6],[2..6]), p -> [nm[p[1]], nm[p[2]], p[1] <> p[2] and IsSubgroup(L7[p[2]], L7[p[1]])]), x -> x[3]));
Chk("x.grp.cosets.normal-calculus.03", "(b) B(AnP), BA n P; (c) R n PP', (RnP)(RnP')", [SetProd(Bq, Intersection(A,P)) = Set(AsList(Bq)), Intersection(SetProd(Bq,A), Set(AsList(P))) = Set(AsList(Bq)), Size(Intersection(Rr, Group(SetProd(P,P2)))), Size(SetProd(Intersection(Rr,P),Intersection(Rr,P2)))]);
Chk("x.grp.cosets.normal-calculus.03", "modular law on all triples of normal subgroups of D6", ModOK(D6));
K := Group((1,2)(3,4));
cands := [];
for NN in NormalSubs(S4) do for KK in NormalSubs(NN) do if not IsNormal(S4,KK) then AddSet(cands, Set(AsList(KK))); fi; od; od;
Chk("x.grp.cosets.normal-calculus.04", "(a) (13)(12)(34)(13)^-1; (b) all K' with K' normal in N normal in S4, K' not normal", [Cj((1,3),(1,2)(3,4)), cands]);
Chk("x.grp.cosets.normal-calculus.05", "class of s in N = {s}; r s r^-1 in N", [Set(List(AsList(V), g -> Cj(g,s))), Cj(r,s) in V]);
Chk("x.grp.cosets.normal-calculus.10", "line E: V4 generated by (12)(34),(13)(24) cyclic?", IsCyclic(V4));
Chk("x.grp.cosets.normal-calculus.12", "(b) <s><rs>, <rs><s>; s*rs, rs*s; (c) Q8 all permutable", [SetProd(Group(s),Group(M(r,s))), SetProd(Group(M(r,s)),Group(s)), M(s,M(r,s)) = r^3, M(M(r,s),s) = r, ForAll(Cartesian(AllSubgroups(Q8),AllSubgroups(Q8)), p -> Permute(p[1],p[2]))]);
ok := true;
for n in [1..24] do for G2 in AllSmallGroups(n) do subs := AllSubgroups(G2);
  for XX in subs do if IsPrimeInt(n/Size(XX)) and ForAll(subs, Y -> Permute(XX,Y)) and not IsNormal(G2,XX) then ok := false; fi; od; od; od;
Chk("x.grp.cosets.normal-calculus.12", "(d) permutable of prime index => normal, groups <= 24", ok);
sm := fail;
for n in [1..8] do for G2 in AllSmallGroups(n) do if sm = fail and not IsAbelian(G2) then
  ab := Filtered(NormalSubs(G2), IsAbelian);
  if ForAny(Cartesian(ab,ab), p -> Size(SetProd(p[1],p[2])) = n) then sm := [n, StructureDescription(G2)]; fi; fi; od; od;
Chk("x.grp.cosets.normal-calculus.13", "(a) smallest non-abelian G = NM with N,M abelian normal", sm);
ok := true;
for n in [1..32] do for G2 in AllSmallGroups(n) do ab := Filtered(NormalSubs(G2), IsAbelian);
  for p in Cartesian(ab,ab) do if Size(Intersection(p[1],p[2])) = 1 and Size(p[1])*Size(p[2]) = n and not IsAbelian(G2) then ok := false; fi; od; od; od;
Chk("x.grp.cosets.normal-calculus.13", "(b) sweep groups <= 32", ok);
MinMax := function(G2) local NS, nt, mn, mx; NS := NormalSubs(G2); nt := Filtered(NS, X -> Size(X) > 1);
  mn := Filtered(nt, X -> ForAll(nt, Y -> not (IsSubgroup(X,Y) and Y <> X)));
  mx := Filtered(NS, X -> X <> G2 and ForAll(NS, Y -> Y = G2 or Y = X or not IsSubgroup(Y,X)));
  return [List(mn, Size), List(mx, Size)]; end;
Chk("x.grp.cosets.normal-calculus.14", "orders of minimal / maximal normal subgroups: D4, Q8, A4, S4, D6", List([D4, Q8, A4, S4, D6], MinMax));
Chk("x.grp.cosets.normal-calculus.14", "D4 minimal normal = <r^2>; D6 minimal = <r^3>,<r^2>", [List(MinMax(D4)[1], x -> x) = [2], Set(List(Filtered(NormalSubs(D6), X -> Size(X) in [2,3]), X -> Set(AsList(X)))) = Set([Set(AsList(A)), Set(AsList(Bq))])]);
QC := DirectProduct(Q8, CyclicGroup(4));
Chk("x.grp.cosets.normal-calculus.17", "(a) Q8 x C4 Hamiltonian?; (b) Q8 x C_n Hamiltonian for n=1..8", [ForAll(AllSubgroups(QC), X -> IsNormal(QC,X)), List([1..8], function(n) local QQ; QQ := DirectProduct(Q8,CyclicGroup(n)); return [n, ForAll(AllSubgroups(QQ), X -> IsNormal(QQ,X))]; end)]);
e1 := Embedding(QC,1); e2 := Embedding(QC,2);
qi := First(Q8, x -> Order(x) = 4); qj := First(Q8, x -> Order(x) = 4 and x*qi <> qi*x); cc := MinimalGeneratingSet(Source(e2))[1];
X0 := Group(Image(e1,qi)*Image(e2,cc));
Chk("x.grp.cosets.normal-calculus.17", "(a) <(i,c)> normal in Q8 x C4?; conj by (j,e) in X?", [IsNormal(QC,X0), Image(e1,qj)*Image(e1,qi)*Image(e2,cc)*Image(e1,qj)^-1 in X0]);
ok := true;
for n in [1..24] do for G2 in AllSmallGroups(n) do for NN in NormalSubgroups(G2) do if IsCyclic(NN) then
  for KK in AllSubgroups(NN) do if not IsNormal(G2,KK) then ok := false; fi; od; fi; od; od; od;
Chk("x.grp.cosets.normal-calculus.21", "(b) subgroups of cyclic normal subgroups normal: groups <= 24", ok);

Print("\n#### 10-index-two.md\n");
Idx2 := G -> Filtered(NormalSubgroups(G), H -> Index(G, H) = 2);
SqSub := G -> Subgroup(G, List(AsList(G), g -> g^2));
r := r4; s := s4;
Chk("grp.cosets.pair-rotations-in-d4-and-even-permutations-in-s3", "r^2, r^3, rs, r^2s, r^3s (lesson products)",
  [r^2, r^3, M(r,s), M(r^2,s), M(r^3,s)]);
R := Group(r); F := Difference(AsList(D4), AsList(R));
Chk("grp.cosets.pair-rotations-in-d4-and-even-permutations-in-s3", "sR = F, Rs = F, s.rs = r^3, all squares in R",
  [LC(R, s) = Set(F), RC(R, s) = Set(F), M(s, M(r,s)) = r^3, ForAll(D4, g -> g^2 in R)]);
Chk("grp.cosets.pair-rotations-in-d4-and-even-permutations-in-s3", "S3: (12)(123), (12)(132), (12)A3 = T = A3(12), (12)(13), squares in A3",
  [M((1,2),(1,2,3)), M((1,2),(1,3,2)), LC(A3,(1,2)) = Set([(1,2),(1,3),(2,3)]), RC(A3,(1,2)) = Set([(1,2),(1,3),(2,3)]), M((1,2),(1,3)), ForAll(S3, g -> g^2 in A3)]);
Chk("grp.cosets.pair-rotations-in-d4-and-even-permutations-in-s3", "parity table holds in both cases (inside/outside product rule)",
  List([[D4,R],[S3,A3]], p -> ForAll(Cartesian(AsList(p[1]),AsList(p[1])), ab -> (M(ab[1],ab[2]) in p[2]) = ((ab[1] in p[2]) = (ab[2] in p[2])))));
# eg-standard-index-two item 2: rotations index 2 in D_n
Chk("grp.cosets.eg-standard-index-two", "D_n, n=3..10: rotations <r> has index 2 and is normal",
  List([3..10], n -> [Index(Group(CycleFromList([1..n]), PermList(Concatenation([1], Reversed([2..n])))), Group(CycleFromList([1..n]))),
     IsNormal(Group(CycleFromList([1..n]), PermList(Concatenation([1], Reversed([2..n])))), Group(CycleFromList([1..n])))]));
Chk("grp.cosets.eg-standard-index-two", "A_n index 2 in S_n, n=2..6", List([2..6], n -> Index(SymmetricGroup(n), AlternatingGroup(n))));
# eg-index-two-in-v4-d4-q8
V4 := Group((1,2)(3,4),(1,3)(2,4));
ii := 0; Dd := 0;
for GG in [V4, D4, Q8] do
  ii := Filtered(AllSubgroups(GG), H -> Index(GG, H) = 2);
  Dd := Intersection(ii);
  Chk("grp.cosets.eg-index-two-in-v4-d4-q8", Concatenation(StructureDescription(GG), ": #index2, pairwise meets = D, |D|, D = squares, each outside D in exactly one, each = both-or-neither"),
   [Length(ii), ForAll(Combinations(ii,2), p -> Intersection(p[1],p[2]) = Dd), Size(Dd), Set(List(AsList(GG), g->g^2)) = Set(AsList(Dd)),
    ForAll(Difference(AsList(GG), AsList(Dd)), g -> Number(ii, H -> g in H) = 1),
    ForAll([1..3], t -> Set(AsList(ii[t])) = Set(Filtered(AsList(GG), g -> (g in ii[t mod 3 + 1]) = (g in ii[(t+1) mod 3 + 1]))))]);
od;
Chk("grp.cosets.eg-index-two-in-v4-d4-q8", "D4: index-2 subgroups are <r>, {e,r^2,s,r^2s}, {e,r^2,rs,r^3s}",
  Set(List(Filtered(AllSubgroups(D4), H -> Index(D4,H)=2), H -> Set(AsList(H)))) =
  Set([Set(AsList(R)), Set([(),r^2,s,M(r^2,s)]), Set([(),r^2,M(r,s),M(r^3,s)])]));
# false-index-three-normal
K := Group((1,2)); g := (1,3);
Chk("grp.cosets.false-index-three-normal", "gK, Kg, g(12)g^-1, normal?", [LC(K,g), RC(K,g), Cj(g,(1,2)), IsNormal(S3,K)]);
Chk("grp.cosets.false-index-three-normal", "smallest order with a non-normal subgroup of index 3 (sweep orders 1..30)",
  First([1..30], n -> ForAny(AllSmallGroups(n), G -> ForAny(List(ConjugacyClassesSubgroups(G), Representative), H -> Index(G,H)=3 and not IsNormal(G,H)))));
Chk("grp.cosets.false-index-three-normal", "(13)^3 in K?", (1,3)^3 in K);
Chk("grp.cosets.false-index-three-meets-subgroup", "[S3:H], |K n H|, [K:KnH]", [Index(S3,K), Size(Intersection(K, Group((1,3)))), Index(Group((1,3)), Intersection(K, Group((1,3))))]);
Chk("grp.cosets.false-even-order-has-index-two", "A4 #index2 subgroups; #3-cycles; smallest even order with a group lacking index 2 (to 30)",
  [Length(Idx2(A4)), Number(A4, x -> Order(x)=3),
   First([2,4..30], n -> ForAny(AllSmallGroups(n), G -> Idx2(G) = [])), List(Filtered(AllSmallGroups(12), G -> Idx2(G)=[]), IdGroup)]);
Chk("grp.cosets.false-index-two-unique", "V4 count; orders 1..3 max count", [Length(Filtered(AllSubgroups(V4), H->Index(V4,H)=2)),
   Maximum(List(Concatenation(List([1..3], AllSmallGroups)), G -> Number(AllSubgroups(G), H -> Index(G,H)=2)))]);
Chk("grp.cosets.false-index-two-unique", "no group up to order 32 has exactly 2 index-2 subgroups; counts seen",
  Set(Concatenation(List([1..32], n -> List(AllSmallGroups(n), G -> Number(NormalSubgroups(G), H -> Index(G,H)=2))))));
C4 := CyclicGroup(IsPermGroup, 4); c := GeneratorsOfGroup(C4)[1];
Chk("grp.cosets.false-index-two-splits-off", "C4: orders outside H={0,2}; C4 iso C2xC2?", [List([c, c^3], Order), IdGroup(C4) = IdGroup(DirectProduct(CyclicGroup(2),CyclicGroup(2)))]);
Chk("grp.cosets.false-index-two-splits-off", "groups of order <4 with index-2 subgroup", List(Filtered(Concatenation(List([1..3], AllSmallGroups)), G -> Idx2(G)<>[]), IdGroup));
Chk("grp.cosets.false-index-two-splits-off", "S3 abelian?, A3xC2 abelian?", [IsAbelian(S3), IsAbelian(DirectProduct(A3, CyclicGroup(2)))]);
Chk("grp.cosets.false-contains-squares-means-index-two", "C2^k, k=1..5: index of {e}; all squares e", List([1..5], k -> [2^k, ForAll(ElementaryAbelianGroup(2^k), x -> x^2 = One(x))]));
Chk("grp.cosets.false-contains-squares-means-index-two", "sweep orders 1..32: index of square subgroup Q0 is a power of 2; #index-2 subgroups = 2^k-1 where [G:Q0]=2^k (Ex 20)",
  ForAll([1..32], n -> ForAll(AllSmallGroups(n), function(G) local Q0, k; Q0 := SqSub(G); k := Log(Index(G,Q0),2);
      return 2^k = Index(G,Q0) and Number(NormalSubgroups(G), H -> Index(G,H)=2) = 2^k - 1; end)));
Chk("grp.cosets.false-contains-squares-means-index-two", "smallest order with a proper subgroup containing all squares, index <> 2", 
  First([1..16], n -> ForAny(AllSmallGroups(n), G -> ForAny(AllSubgroups(G), H -> H <> G and IsSubset(H, SqSub(G)) and Index(G,H) <> 2))));
# Ex 1
Dsq := D4;
for pr in [["a D", Dsq], ["b <(123)>", Group((1,2,3))], ["c Stab(4)", Stabilizer(S4, 4)], ["d <(1234)>", Group((1,2,3,4))], ["e V", V4], ["f <(12),(34)>", Group((1,2),(3,4))]] do
  Chk("x.grp.cosets.index-two.01", Concatenation(pr[1], ": K n A4, [K : K n A4]"), [Set(AsList(Intersection(pr[2], A4))), Index(pr[2], Intersection(pr[2], A4))]);
od;
Chk("x.grp.cosets.index-two.01", "(a) D equals the listed 8 elements", Set(AsList(D4)) = Set([(),(1,2,3,4),(1,3)(2,4),(1,4,3,2),(1,3),(2,4),(1,2)(3,4),(1,4)(2,3)]));
# Ex 2 sweep: index 2 contains squares
Chk("x.grp.cosets.index-two.02", "sweep orders 1..32: every index-2 subgroup contains all squares",
  ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> ForAll(Idx2(G), H -> ForAll(G, x -> x^2 in H)))));
# Ex 3 (a),(d),(e)
Chk("x.grp.cosets.index-two.03", "(a) sweep 1..32: elements outside index-2 subgroup have even order",
  ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> ForAll(Idx2(G), H -> ForAll(Difference(AsList(G),AsList(H)), x -> IsEvenInt(Order(x)))))));
Chk("x.grp.cosets.index-two.03", "(d) sweep 1..32: odd-order subgroups lie in every index-2 subgroup",
  ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> ForAll(Idx2(G), H -> ForAll(Filtered(List(ConjugacyClassesSubgroups(G), Representative), K -> IsOddInt(Size(K))), K -> ForAll(ConjugacyClassSubgroups(G,K), Kc -> IsSubset(H, Kc)))))));
Chk("x.grp.cosets.index-two.03", "(e) (12) in A3?", (1,2) in A3);
# Ex 5
Dn := n -> Group(CycleFromList([1..n]), PermList(Concatenation([1], Reversed([2..n]))));
Chk("x.grp.cosets.index-two.05", "D_n, n=3..16: number of index-2 subgroups", List([3..16], n -> [n, Number(NormalSubgroups(Dn(n)), H -> Index(Dn(n),H)=2)]));
Chk("x.grp.cosets.index-two.05", "D_n even n=4..16: index-2 subgroups = <r>, <r^2,s>, <r^2,rs>",
  List([4,6..16], function(n) local G, rr, ss; G := Dn(n); rr := CycleFromList([1..n]); ss := PermList(Concatenation([1], Reversed([2..n])));
     return Set(List(Filtered(NormalSubgroups(G), H -> Index(G,H)=2), H -> Set(AsList(H)))) = Set([Group(rr), Group(rr^2, ss), Group(rr^2, M(rr,ss))], H -> Set(AsList(H))); end));
# Ex 6
A4C2 := DirectProduct(A4,CyclicGroup(2));
Z42 := AbelianGroup(IsPermGroup, [4,2]);
Chk("x.grp.cosets.index-two.06", "(a) Z4xZ2, (b) S4, (c) A4xC2: number of index-2 subgroups",
  [Number(AllSubgroups(Z42), H -> Index(Z42,H)=2), Number(AllSubgroups(S4), H -> Index(S4,H)=2), Number(NormalSubgroups(A4C2), H -> Index(A4C2,H)=2)]);
Chk("x.grp.cosets.index-two.06", "(a) the three in Z4xZ2 (as subsets of Z/4 x Z/2)",
  Set(List(Filtered(Cartesian([0..3],[0..1]), v -> true), v -> 0) ) = [0] and
  Set(Filtered(Combinations(Cartesian([0..3],[0..1]), 4), S -> [0,0] in S and ForAll(Cartesian(S,S), p -> [(p[1][1]+p[2][1]) mod 4, (p[1][2]+p[2][2]) mod 2] in S))) =
  Set([Set([[0,0],[2,0],[0,1],[2,1]]), Set([[0,0],[1,0],[2,0],[3,0]]), Set([[0,0],[2,0],[1,1],[3,1]])]));
Chk("x.grp.cosets.index-two.06", "(b) (1234)^2, (1324)^2, (1243)^2 (lesson products)", [M((1,2,3,4),(1,2,3,4)), M((1,3,2,4),(1,3,2,4)), M((1,2,4,3),(1,2,4,3))]);
# Ex 8
Chk("x.grp.cosets.index-two.08", "S3,H=A3,S=S3: S n H = A3 (line D false)?, |S| divides |H| (line G)?", [Intersection(S3,A3) = A3, IsInt(Size(S3)/Size(A3)) and IsInt(Size(A3)/Size(S3))]);
Chk("x.grp.cosets.index-two.08", "sweep 1..32: [G:H]=2, S not in H => |S n H| = |S|/2",
  ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> ForAll(Idx2(G), H -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), Sx -> IsSubset(H,Sx) or 2*Size(Intersection(Sx,H)) = Size(Sx))))));
# Ex 9
Chk("x.grp.cosets.index-two.09", "gH, Hg, G\\H for H=<(12)>, g=(13)", [LC(Group((1,2)),(1,3)), RC(Group((1,2)),(1,3)), Difference(AsList(S3), AsList(Group((1,2))))]);
# Ex 14  (lesson r^j P r^-j of permutations = GAP P^(r^j), since GAP g^-1*x*g is the map g o x o g^-1)
D6 := Dn(6); r6 := CycleFromList([1..6]); s6 := PermList([1,6,5,4,3,2]);
P6 := Group(r6^3, s6);
Chk("x.grp.cosets.index-two.14", "(a) |P|, index, normal?, r s r^-1 = r^2 s?, #conjugates, conjugates by e,r,r^2 as listed",
  [Size(P6), Index(D6,P6), IsNormal(D6,P6), Cj(r6,s6) = M(r6^2,s6), Size(ConjugacyClassSubgroups(D6,P6)),
   List([0..2], j -> Set(AsList(P6^(r6^j)))) = [Set([(),r6^3,s6,M(r6^3,s6)]), Set([(),r6^3,M(r6^2,s6),M(r6^5,s6)]), Set([(),r6^3,M(r6^4,s6),M(r6,s6)])]]);
Chk("x.grp.cosets.index-two.14", "(a) groups of order 12 with a non-normal index-3 subgroup", List(Filtered(AllSmallGroups(12), G -> ForAny(List(ConjugacyClassesSubgroups(G),Representative), H -> Index(G,H)=3 and not IsNormal(G,H))), StructureDescription));
St4 := Stabilizer(S4,4);
Chk("x.grp.cosets.index-two.14", "(b) |Stab(4)|, index, normal?, (34)(123)(34)", [Size(St4), Index(S4,St4), IsNormal(S4,St4), Cj((3,4),(1,2,3))]);
SL23 := SL(2,3);
Chk("x.grp.cosets.index-two.14", "(c) |SL(2,3)|, order histogram [1,2,3,4,6], #trace0, #index2, # with trace 1 / -1",
  [Size(SL23), List([1,2,3,4,6], o -> Number(SL23, x -> Order(x)=o)), Number(SL23, x -> IsZero(TraceMat(x))), Length(Idx2(SL23)),
   Number(SL23, x -> TraceMat(x) = One(GF(3))), Number(SL23, x -> TraceMat(x) = -One(GF(3)))]);
Chk("x.grp.cosets.index-two.14", "(c) elements of order 6 = -x for x of order 3", Set(Filtered(AsList(SL23), x -> Order(x)=6)) = Set(List(Filtered(AsList(SL23), x -> Order(x)=3), x -> -x)));
Chk("x.grp.cosets.index-two.14", "groups of order 24 with no index-2 subgroup", List(Filtered(AllSmallGroups(24), G -> Idx2(G)=[]), StructureDescription));
# Ex 15
K15 := Group(r^2, s); H15 := Group(s);
Chk("x.grp.cosets.index-two.15", "(a) [D4:K], [K:H], H normal in D4?, r s r^-1 = r^2 s", [Index(D4,K15), Index(K15,H15), IsNormal(D4,H15), Cj(r,s) = M(r^2,s)]);
Chk("x.grp.cosets.index-two.15", "(b),(c) sweep 1..32: index-2 subgroups contain all order-3 elements; groups with index 2 have an involution",
  [ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> ForAll(Idx2(G), H -> ForAll(G, x -> Order(x) <> 3 or x in H)))),
   ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> Idx2(G) = [] or ForAny(G, x -> Order(x) = 2)))]);
Chk("x.grp.cosets.index-two.15", "(d) S3: #index2, #involutions", [Length(Idx2(S3)), Number(S3, x -> Order(x)=2)]);
# Ex 22 in finite models Z/60 and (Z/60)^2 -- indices only (index of K n H in K for subgroups containing 60Z)
Z60 := CyclicGroup(IsPermGroup, 60); z := GeneratorsOfGroup(Z60)[1]; H2 := Group(z^2);
Chk("x.grp.cosets.index-two.22", "(a) model Z/60: [K : K n 2Z] for K = 3Z, 4Z, 10Z, 15Z; |K n H| relative to <z^6>, <z^30>",
  [List([3,4,10,15], m -> Index(Group(z^m), Intersection(Group(z^m), H2))), Intersection(Group(z^3),H2) = Group(z^6), Intersection(Group(z^15),H2) = Group(z^30)]);
Chk("x.grp.cosets.index-two.22", "(b) parity of a+b on (a,0), (a,a), (a,2a): in H iff a even / always / iff a even",
  [ForAll([-10..10], a -> IsEvenInt(a+0) = IsEvenInt(a)), ForAll([-10..10], a -> IsEvenInt(2*a)), ForAll([-10..10], a -> IsEvenInt(3*a) = IsEvenInt(a))]);

Print("\n#### 11-quotient-group.md\n");
Chk("grp.cosets.pair-residues-quaternions-and-s3", "Case 1: (2+5), (8-1), (14+11) mod 6", List([[2,5],[8,-1],[14,11]], p -> (p[1]+p[2]) mod 6));
qi := First(AsList(Q8), x -> Order(x) = 4); qj := First(AsList(Q8), x -> Order(x) = 4 and x*qi <> qi*x); qk := qi*qj; m1 := qi^2;
ZQ := Centre(Q8);
Chk("grp.cosets.pair-residues-quaternions-and-s3", "Case 2: ij, (-i)j, i(-j), (-i)(-j) all in kZ; every square in Z; i*i = -1, i*(-i) = 1",
  [Set([qi*qj, m1*qi*qj, qi*m1*qj, m1*qi*m1*qj]) = Set([qk, m1*qk]), ForAll(AsList(Q8), x -> x*x in ZQ), qi*qi = m1, qi*(m1*qi) = One(Q8)]);
Chk("grp.cosets.pair-residues-quaternions-and-s3", "Case 2: Q8 cosets of {1,-1} multiply through representatives (well defined)",
  ForAll(Cartesian(AsList(Q8),AsList(Q8)), p -> ForAll(ZQ, z -> ForAll(ZQ, w -> (p[1]*z*p[2]*w)/(p[1]*p[2]) in ZQ))));
H := Group((1,2));
Chk("grp.cosets.pair-residues-quaternions-and-s3", "Case 3: (13)(12), (23)(12), (13)H, (2 3)H, (13)(13), (123)(123), H(13)",
  [M((1,3),(1,2)), M((2,3),(1,2)), LC(H,(1,3)), LC(H,(2,3)), M((1,3),(1,3)), M((1,2,3),(1,2,3)), RC(H,(1,3))]);
Chk("grp.cosets.eg-residues-and-circle", "orders in Q/Z: 3/8, 1/n (n=1..10) = denominator", [DenominatorRat(3/8), List([1..10], n -> First([1..100], k -> IsInt(k/n)))]);
r := r4; s := s4; ZD := Group(r^2);
Chk("grp.cosets.eg-quotients-by-centre-d4-q8", "Z(D4) = <r^2>; cosets rZ, sZ, rsZ; D4/Z, Q8/Z ids; #order-2 elements D4, Q8",
  [Centre(D4) = ZD, LC(ZD, r), LC(ZD, s), LC(ZD, M(r,s)), IdGroup(D4/ZD), IdGroup(Q8/ZQ), Number(D4, x -> Order(x)=2), Number(Q8, x -> Order(x)=2)]);
V := Group((1,2)(3,4),(1,3)(2,4));
Chk("grp.cosets.eg-a4-s4-mod-v4", "V normal in S4, A4/V id, S4/V id, (12)(123), (123)(12), (13)^-1(23)= (13)(23), in V?",
  [IsNormal(S4,V), IdGroup(A4/V), IdGroup(S4/V), StructureDescription(S4/V), M((1,2),(1,2,3)), M((1,2,3),(1,2)), M((1,3),(2,3)), M((1,3),(2,3)) in V]);
Chk("grp.cosets.eg-gl-mod-sl", "|GL(2,3)|, |SL(2,3)|, index; GL/SL id = C2", [Size(GL(2,3)), Size(SL(2,3)), Index(GL(2,3),SL(2,3)), IdGroup(GL(2,3)/SL(2,3))]);
Chk("grp.cosets.eg-integer-matrices-mod-even", "2x2 matrices over GF(2) under addition: count; every A has A+A = 0", [Size(GF(2)^[2,2]), ForAll(GF(2)^[2,2], A -> IsZero(A+A))]);
Chk("grp.cosets.eg-squaring-on-residues", "3^2, 5^2; a^2 = a mod 2 (a in -20..20); a^2 mod 4 depends only on a mod 2; 1,3 mod 4",
  [3^2, 5^2, ForAll([-20..20], a -> (a^2 - a) mod 2 = 0), ForAll([-20..20], a -> ForAll([-5..5], k -> ((a+2*k)^2 - a^2) mod 4 = 0)), [1 mod 4, 3 mod 4]]);
Chk("grp.cosets.eg-partition-of-multiplicative-integers", "0*2, 1*2", [0*2, 1*2]);
H := Group(s);
Chk("grp.cosets.eg-reflection-subgroup-of-d4", "sr = r^3 s; rH, r^2H, r^3H; rs, r^3s; e*r in rH, s*r in r^3H; r s r^-1 = r^2 s",
  [M(s,r) = M(r^3,s), LC(H,r), LC(H,r^2), LC(H,r^3), M(r,s), M(r^3,s), r in LC(H,r), M(s,r) in LC(H,r^3), Cj(r,s) = M(r^2,s)]);
H := Group((1,2));
Chk("grp.cosets.false-quotient-by-any-subgroup", "(13)H = (123)H; (13)(13)H; (123)(123)H = (132)H = (23)H",
  [LC(H,(1,3)) = LC(H,(1,2,3)), LC(H,M((1,3),(1,3))), LC(H, M((1,2,3),(1,2,3))) = LC(H,(1,3,2)), LC(H,(1,3,2)) = LC(H,(2,3))]);
QuotIsSub := function(G) return ForAll(NormalSubgroups(G), N -> ForAny(List(ConjugacyClassesSubgroups(G), Representative), K -> Size(K) = Index(G,N) and IdGroup(K) = IdGroup(G/N))); end;
Chk("grp.cosets.false-quotient-is-a-subgroup", "groups of order <= 16 with a quotient not isomorphic to any subgroup", Filtered(List(Concatenation(List([1..16], AllSmallGroups)), G -> [IdGroup(G), QuotIsSub(G)]), p -> not p[2]));
Chk("grp.cosets.false-quotient-is-a-subgroup", "S4/V iso Stab(4), D4/Z iso {e,r^2,s,r^2s}", [IdGroup(S4/V) = IdGroup(Stabilizer(S4,4)), IdGroup(D4/ZD) = IdGroup(Group(r^2,s))]);
Chk("grp.cosets.false-abelian-by-abelian", "S3: A3 abelian, S3/A3 abelian, S3 abelian; smallest non-abelian order", [IsAbelian(A3), IsAbelian(S3/A3), IsAbelian(S3), First([1..10], n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G)))]);
Z42 := AbelianGroup([4,2]); a1 := Z42.1; b1 := Z42.2;
Chk("grp.cosets.false-isomorphic-normal-subgroups-isomorphic-quotients", "Z4xZ2: G/<(2,0)>, G/<(0,1)> ids",
  [IdGroup(Z42/Subgroup(Z42,[a1^2])), IdGroup(Z42/Subgroup(Z42,[b1]))]);
Chk("grp.cosets.false-isomorphic-normal-subgroups-isomorphic-quotients", "witness orders <= 16 (isomorphic normal subgroups, non-isomorphic quotients)",
  List(Filtered(Concatenation(List([1..16], AllSmallGroups)), G -> ForAny(Combinations(NormalSubgroups(G),2), p -> IdGroup(p[1]) = IdGroup(p[2]) and IdGroup(G/p[1]) <> IdGroup(G/p[2]))), IdGroup));
Chk("grp.cosets.false-same-pieces-same-group", "C4 vs V4, C6 vs S3, D4 vs Q8: N ids, G/N ids, G ids",
  List([[CyclicGroup(4), DirectProduct(CyclicGroup(2),CyclicGroup(2)), 2], [CyclicGroup(6), S3, 3], [D4, Q8, 2]], function(t) local NN1, NN2;
     NN1 := First(NormalSubgroups(t[1]), X -> Size(X) = t[3] and (t[3] <> 2 or IsCyclic(t[1]/X) or IsSubset(Centre(t[1]),X)));
     NN2 := First(NormalSubgroups(t[2]), X -> Size(X) = t[3]);
     return [IdGroup(NN1) = IdGroup(NN2), IdGroup(t[1]/NN1) = IdGroup(t[2]/NN2), IdGroup(t[1]) = IdGroup(t[2])]; end));
# Ex 1
C12 := CyclicGroup(IsPermGroup, 12); g12 := MinimalGeneratingSet(C12)[1]; H := Group(g12^4); Qt := C12/H; hom := NaturalHomomorphismByNormalSubgroup(C12, H);
Chk("x.grp.cosets.quotient-group.01", "|H|, orders of 2+H, 3+H, 5+H, quotient cyclic?, table (a+b mod 4)", [Size(H), List([2,3,5], k -> Order(Image(hom, g12^k))), IsCyclic(Qt),
   ForAll(Cartesian([0..3],[0..3]), p -> Image(hom, g12^(p[1]+p[2])) = Image(hom, g12^((p[1]+p[2]) mod 4)))]);
# Ex 2
ordZ2 := function(v) return First([1..1000], k -> k*v[1] = k*v[2] and IsEvenInt(k*v[1])); end;   # K = {(2m,2m)}
Chk("x.grp.cosets.quotient-group.02", "(a) orders of (1,1),(3,3),(2,0),(3,1) mod <(2,2)> (fail = none up to 1000); (b) 5/12, 3/2, 3/4",
  [List([[1,1],[3,3],[2,0],[3,1]], ordZ2), List([5/12, 3/2, 3/4], x -> First([1..100], k -> IsInt(k*x)))]);
# Ex 3
U15 := Units(Integers mod 15); four := ZmodnZObj(4,15);
Hc := Group(four);
Chk("x.grp.cosets.quotient-group.03", "(a) |U|, H, cosets of H, U/H id", [Size(U15), List(AsList(Hc), Int), Set(List(AsList(U15), u -> Set(List(AsList(Hc), h -> Int(u*h))))), IdGroup(Image(IsomorphismPermGroup(U15)) / Image(IsomorphismPermGroup(U15), Hc))]);
D6 := DihedralGroup(IsPermGroup, 12); r6 := First(D6, x -> Order(x) = 6);
Chk("x.grp.cosets.quotient-group.03", "(b) D6/<r^3> structure", StructureDescription(D6/Group(r6^3)));
# Ex 4(c)
V4 := DirectProduct(CyclicGroup(IsPermGroup,2), CyclicGroup(IsPermGroup,2));
Chk("x.grp.cosets.quotient-group.04", "(c) V4 cyclic?; (b) S3 witness as before", [IsCyclic(V4)]);
Chk("x.grp.cosets.quotient-group.04", "(a) sweep <= 32: quotients of abelian groups abelian; (c) groups <= 32 with cyclic N and cyclic G/N but G not cyclic exist",
  [ForAll([1..32], n -> ForAll(Filtered(AllSmallGroups(n), IsAbelian), G -> ForAll(NormalSubgroups(G), N -> IsAbelian(G/N)))),
   First([1..10], n -> ForAny(AllSmallGroups(n), G -> not IsCyclic(G) and ForAny(NormalSubgroups(G), N -> IsCyclic(N) and IsCyclic(G/N))))]);
# Ex 5
h := (1,2)(3,4); b := (1,2,3); H := Group(h);
Chk("x.grp.cosets.quotient-group.05", "eH = hH; b^-1 h b; in H?; bH; hb; hb in bH?", [LC(H,()) = LC(H,h), M(b^-1,h,b), M(b^-1,h,b) in H, LC(H,b), M(h,b), M(h,b) in LC(H,b)]);
# Ex 6
Chk("x.grp.cosets.quotient-group.06", "hb, bh for h=(12), b=(13)", [M((1,2),(1,3)), M((1,3),(1,2))]);
# Ex 7
Chk("x.grp.cosets.quotient-group.07", "line Q false: S3/{e} abelian?", IsAbelian(S3/TrivialSubgroup(S3)));
# Ex 8
Chk("x.grp.cosets.quotient-group.08", "(a) (13)^3 in <(12)>? (13)^2; (b),(c) sweep <= 48", [(1,3)^3 in Group((1,2)), (1,3)^2,
   ForAll([1..48], n -> ForAll(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), N -> ForAll(G, g -> Index(G,N) <> 3 or g^3 in N)))),
   ForAll([1..48], n -> ForAll(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), N -> ForAll(G, g -> Gcd(Order(g), Index(G,N)) <> 1 or g in N))))]);
# Ex 12, 13
Chk("x.grp.cosets.quotient-group.12", "S3 = <(12),(13)>; A3 generated by its elements of order <=2?", [Group((1,2),(1,3)) = S3, Group(Concatenation([()], Filtered(AsList(A3), x -> Order(x) <= 2))) = A3]);
Chk("x.grp.cosets.quotient-group.12", "sweep <= 32: groups generated by involutions have quotients generated by involutions",
  ForAll([1..32], n -> ForAll(AllSmallGroups(n), function(G) local I; I := Filtered(AsList(G), x -> Order(x) <= 2); if Subgroup(G, I) <> G then return true; fi;
     return ForAll(NormalSubgroups(G), function(N) local hh; hh := NaturalHomomorphismByNormalSubgroup(G,N); return Subgroup(Image(hh), Filtered(AsList(Image(hh)), x -> Order(x) <= 2)) = Image(hh); end); end)));
Chk("x.grp.cosets.quotient-group.13", "Q8 #order-2; Q8/{+-1} #order-2; Q8 has a V4 subgroup?", [Number(Q8, x -> Order(x)=2), Number(Q8/ZQ, x -> Order(x)=2), ForAny(AllSubgroups(Q8), K -> IdGroup(K) = [4,2])]);
# Ex 14
Z42p := AbelianGroup(IsPermGroup, [4,2]);
Chk("x.grp.cosets.quotient-group.14", "Z4xZ2: subgroups of order 2 and quotient ids", List(Filtered(AllSubgroups(Z42p), K -> Size(K) = 2), K -> IdGroup(Z42p/K)));
# Ex 15
F2 := FreeGroup(2); fa := F2.1; fb := F2.2;
Chk("x.grp.cosets.quotient-group.15", "abelian invariants of Z^2/<(2,0),(0,3)> and Z^2/<(2,0),(0,2)>", [AbelianInvariants(F2/[Comm(fa,fb), fa^2, fb^3]), AbelianInvariants(F2/[Comm(fa,fb), fa^2, fb^2])]);
# Ex 20
Chk("x.grp.cosets.quotient-group.20", "#subgroups of D4/Z, #subgroups of D4 containing Z, their orders", [Length(AllSubgroups(D4/ZD)), Length(Filtered(AllSubgroups(D4), K -> IsSubset(K, ZD))),
   SortedList(List(Filtered(AllSubgroups(D4), K -> IsSubset(K, ZD)), Size)), SortedList(List(AllSubgroups(D4/ZD), Size))]);
Chk("x.grp.cosets.quotient-group.20", "subgroups of D4 containing Z are Z, <r>, {e,r^2,s,r^2s}, {e,r^2,rs,r^3s}, D4",
  Set(List(Filtered(AllSubgroups(D4), K -> IsSubset(K, ZD)), K -> Set(AsList(K)))) = Set([Set(AsList(ZD)), Set(AsList(Group(r))), Set([(),r^2,s,M(r^2,s)]), Set([(),r^2,M(r,s),M(r^3,s)]), Set(AsList(D4))]));
# Ex 22: finite part
Chk("x.grp.cosets.quotient-group.22", "no finite G (order <= 32) with G/N iso G for N nontrivial", ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), N -> Size(N) = 1 or Size(G/N) < Size(G)))));

Print("\n#### 12-centre-and-centralisers.md\n");
r := r4; s := s4;
Cs := function(G, x) return Set(AsList(Centralizer(G, x))); end;
Cl := function(G, x) return Set(List(AsList(G), g -> Cj(g, x))); end;
MaxAb := function(G) local ab; ab := Filtered(AllSubgroups(G), IsAbelian);
  return Filtered(ab, A -> not ForAny(ab, B -> Size(B) > Size(A) and IsSubset(B, A))); end;
Chk("grp.cosets.pair-d4-commuting-with-r-and-with-s", "rs sends 2 to; C(r) = <r>; class of r; C(s) = {e,r^2,s,r^2s}; class of s; |C|*|Cl|",
  [2^M(r,s), Cs(D4,r) = Set(AsList(Group(r))), Cl(D4,r), Cs(D4,s) = Set([(),r^2,s,M(r^2,s)]), Cl(D4,s) = Set([s, M(r^2,s)]), [Size(Centralizer(D4,r))*Length(Cl(D4,r)), Size(Centralizer(D4,s))*Length(Cl(D4,s)), Size(Centralizer(D4,r^2))*Length(Cl(D4,r^2))]]);
Chk("grp.cosets.pair-d4-commuting-with-r-and-with-s", "C(r) n C(s) = {e, r^2}; reflections = conjugators sending r to r^3 = s<r>",
  [Intersection(Cs(D4,r), Cs(D4,s)) = Set([(), r^2]), Set(Filtered(AsList(D4), g -> Cj(g,r) = r^3)) = LC(Group(r), s)]);
qi := First(AsList(Q8), x -> Order(x) = 4); qj := First(AsList(Q8), x -> Order(x) = 4 and x*qi <> qi*x); m1 := qi^2;
Chk("grp.cosets.eg-centres-of-small-groups", "C_S3((12)), C_S3((123)) = A3, Z(S3), Z(D4), C_Q8(i) size, Z(Q8) size",
  [Cs(S3,(1,2)), Cs(S3,(1,2,3)) = Set(AsList(A3)), Size(Centre(S3)), Set(AsList(Centre(D4))), Size(Centralizer(Q8,qi)), Size(Centre(Q8))]);
Dn := n -> Group(CycleFromList([1..n]), PermList(Concatenation([1], Reversed([2..n]))));
Chk("grp.cosets.eg-centre-of-dn", "n=3..14: Z(D_n) = {e} (n odd), {e, r^(n/2)} (n even)",
  ForAll([3..14], function(n) if IsOddInt(n) then return Set(AsList(Centre(Dn(n)))) = [()]; else return Set(AsList(Centre(Dn(n)))) = Set([(), CycleFromList([1..n])^(n/2)]); fi; end));
Chk("grp.cosets.eg-centralisers-in-s3-d4-q8", "per element [|Cl|, |C|]: S3, D4, Q8",
  List([S3, D4, Q8], G -> Collected(List(AsList(G), x -> [Size(ConjugacyClass(G,x)), Size(Centralizer(G,x))]))));
Chk("grp.cosets.eg-centralisers-in-s3-d4-q8", "D4: C(rs) = {e,r^2,rs,r^3s}; S3 nontrivial: C(x) = <x>; Q8: C(i) = {+-1,+-i}",
  [Cs(D4, M(r,s)) = Set([(), r^2, M(r,s), M(r^3,s)]), ForAll(S3, x -> x = () or Centralizer(S3,x) = Group(x)), Centralizer(Q8,qi) = Group(qi)]);
Chk("grp.cosets.eg-centraliser-of-diagonal-matrix", "GL(2,q), q=3,5,7, D=diag(1,2): centraliser = diagonal matrices (count (q-1)^2); GL(3,5) diag(1,2,3): size 64, all diagonal",
  [List([3,5,7], q -> [Size(Centralizer(GL(2,q), DiagonalMat([1,2]*One(GF(q))))), (q-1)^2]),
   [Size(Centralizer(GL(3,5), DiagonalMat([1,2,3]*One(GF(5))))), ForAll(Centralizer(GL(3,5), DiagonalMat([1,2,3]*One(GF(5)))), A -> A = DiagonalMat(List([1..3], i -> A[i][i])))]]);
Chk("grp.cosets.eg-maximal-abelian-subgroups-of-d4", "maximal abelian subgroups of D4 = R, V1, V2; pairwise meet Z; C(<s>) = V1",
  [Set(List(MaxAb(D4), A -> Set(AsList(A)))) = Set([Set(AsList(Group(r))), Set([(),r^2,s,M(r^2,s)]), Set([(),r^2,M(r,s),M(r^3,s)])]),
   ForAll(Combinations(MaxAb(D4),2), p -> Intersection(p[1],p[2]) = Centre(D4)), Cs(D4, s) = Set([(),r^2,s,M(r^2,s)])]);
Chk("grp.cosets.false-centraliser-is-normal", "C_S3((12)), (13)(12)(13)^-1, normal?, (13)C((12))(13)^-1 = C((23)); smallest order with non-normal centraliser",
  [Cs(S3,(1,2)), Cj((1,3),(1,2)), IsNormal(S3, Centralizer(S3,(1,2))), Set(List(Cs(S3,(1,2)), c -> Cj((1,3),c))) = Cs(S3,(2,3)),
   First([1..12], n -> ForAny(AllSmallGroups(n), G -> ForAny(G, x -> not IsNormal(G, Centralizer(G,x)))))]);
x := (1,2)(3,4); Cx := Centralizer(S4, x);
Chk("grp.cosets.false-centraliser-is-abelian", "|C_S4(x)|, = listed 8, abelian?, (12)(13)(24), (13)(24)(12), (1324)^2, C iso D4",
  [Size(Cx), Set(AsList(Cx)) = Set([(),(1,2),(3,4),(1,2)(3,4),(1,3)(2,4),(1,4)(2,3),(1,3,2,4),(1,4,2,3)]), IsAbelian(Cx), M((1,2),(1,3)(2,4)), M((1,3)(2,4),(1,2)), M((1,3,2,4),(1,3,2,4)), IdGroup(Cx) = IdGroup(D4)]);
Chk("grp.cosets.false-centraliser-is-abelian", "S3, D4, Q8: every non-central element has abelian centraliser", List([S3,D4,Q8], G -> ForAll(G, y -> y in Centre(G) or IsAbelian(Centralizer(G,y)))));
Chk("grp.cosets.false-normal-abelian-is-central", "A3 abelian, normal, in Z(S3)?; (12)(123), (123)(12)", [IsAbelian(A3), IsNormal(S3,A3), IsSubset(Centre(S3),A3), M((1,2),(1,2,3)), M((1,2,3),(1,2))]);
Chk("grp.cosets.false-normal-abelian-is-central", "sweep <= 32: normal subgroups of order 2 are central", ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> ForAll(Filtered(NormalSubgroups(G), N -> Size(N)=2), N -> IsSubset(Centre(G), N)))));
Chk("grp.cosets.false-centre-of-subgroup-in-centre", "|Z(A3)|, |Z(S3)|; sweep <= 24: Z(G) n H subset Z(H)", [Size(Centre(A3)), Size(Centre(S3)),
   ForAll([1..24], n -> ForAll(AllSmallGroups(n), G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), H -> IsSubset(Centre(H), Intersection(Centre(G), H)))))]);
Chk("grp.cosets.false-centre-of-quotient", "|Z(S3/A3)|, image of Z(S3); |Z(D4/Z)|, image size", [Size(Centre(S3/A3)), Size(Image(NaturalHomomorphismByNormalSubgroup(S3,A3), Centre(S3))), Size(Centre(D4/Centre(D4))), Size(Image(NaturalHomomorphismByNormalSubgroup(D4,Centre(D4)), Centre(D4)))]);
Chk("grp.cosets.false-commuting-with-a-non-generating-set", "s commutes with s, r^2; central?; |<s, r^2>|", [M(s,r^2) = M(r^2,s), s in Centre(D4), Size(Group(s, r^2))]);
# Ex 1
a := (1,2,3); b := (1,2)(3,4);
Chk("x.grp.cosets.centre-and-centralisers.01", "(a) Z(A4); ab, ba; |C_A4(a)|; aba^-1; <a,b> = A4", [Size(Centre(A4)), M(a,b), M(b,a), Size(Centralizer(A4,a)), Cj(a,b), Group(a,b) = A4]);
t := (1,2); c := (1,2,3,4);
Chk("x.grp.cosets.centre-and-centralisers.01", "(b) Z(S4); |C(t)|, C(t), C(c) = <c>, c^2, c^3, c^2 t c^-2", [Size(Centre(S4)), Size(Centralizer(S4,t)), Cs(S4,t), Centralizer(S4,c) = Group(c), c^2, c^3, Cj(c^2, t)]);
# Ex 2
V := Group((1,2)(3,4),(1,3)(2,4));
Chk("x.grp.cosets.centre-and-centralisers.02", "A4 per element: C(x) = <x> for 3-cycles, C = V for involutions; classes of 3-cycles as listed",
  [ForAll(A4, y -> Order(y) <> 3 or Centralizer(A4,y) = Group(y)), ForAll(A4, y -> Order(y) <> 2 or Centralizer(A4,y) = V),
   Set([Cl(A4,(1,2,3)), Cl(A4,(1,3,2))]) = Set([Set([(1,2,3),(1,3,4),(1,4,2),(2,4,3)]), Set([(1,3,2),(1,4,3),(1,2,4),(2,3,4)])]),
   Cl(A4,(1,2)(3,4)), ForAll(A4, y -> Size(Centralizer(A4,y))*Size(ConjugacyClass(A4,y)) = 12)]);
Chk("x.grp.cosets.centre-and-centralisers.02", "conjugates of (12)(34) by (123), (132) (lesson g x g^-1); (123) conj by V\\{e}",
  [Cj((1,2,3),(1,2)(3,4)), Cj((1,3,2),(1,2)(3,4)), List([(1,2)(3,4),(1,3)(2,4),(1,4)(2,3)], v -> Cj(v,(1,2,3)))]);
# Ex 3
UT := function(p, a, b, cc) return [[1,a,b],[0,1,cc],[0,0,1]]*One(GF(p)); end;
Chk("x.grp.cosets.centre-and-centralisers.03", "p=2,3,5: product formula; |UT3|; |Z|; Z = {M(0,b,0)}; non-abelian",
  List([2,3,5], function(p) local els, G, F; F := [0..p-1]; els := List(Cartesian(F,F,F), v -> UT(p, v[1], v[2], v[3])); G := Group(els);
     return [ForAll(Cartesian(F,F,F,F,F,F), v -> UT(p,v[1],v[2],v[3])*UT(p,v[4],v[5],v[6]) = UT(p, v[1]+v[4], v[2]+v[5]+v[1]*v[6], v[3]+v[6])),
       Size(G), Size(Centre(G)), Set(AsList(Centre(G))) = Set(List(F, bb -> UT(p,0,bb,0))), IsAbelian(G)]; end));
# Ex 4
Chk("x.grp.cosets.centre-and-centralisers.04", "q=2,3,5,7: |Z(GL2)| = q-1 and scalar; |Z(SL2)|",
  List([2,3,5,7], q -> [q, Size(Centre(GL(2,q))), ForAll(Centre(GL(2,q)), A -> A = A[1][1]*IdentityMat(2,GF(q))), Size(Centre(SL(2,q)))]));
# Ex 5
Chk("x.grp.cosets.centre-and-centralisers.05", "q=3,5,7: sizes of C(D), C(U), C(J); abelian; expected (q-1)^2, q(q-1), #{a^2+b^2<>0}",
  List([3,5,7], function(q) local F, o, D, U, J, G; F := GF(q); o := One(F); G := GL(2,q);
    D := DiagonalMat([1,2]*o); U := [[1,1],[0,1]]*o; J := [[0,-1],[1,0]]*o;
    return [q, List([D,U,J], X -> Size(Centralizer(G,X))), List([D,U,J], X -> IsAbelian(Centralizer(G,X))),
      [(q-1)^2, q*(q-1), Number(Cartesian(AsList(F),AsList(F)), v -> not IsZero(v[1]^2+v[2]^2))],
      ForAll(Centralizer(G,U), A -> IsZero(A[2][1]) and A[1][1] = A[2][2]), ForAll(Centralizer(G,J), A -> A[1][1] = A[2][2] and A[1][2] = -A[2][1])]; end));
Chk("x.grp.cosets.centre-and-centralisers.05", "F5: det(I+2J)", DeterminantMat(IdentityMat(2,GF(5)) + 2*[[0,-1],[1,0]]*One(GF(5))));
# Ex 7
Chk("x.grp.cosets.centre-and-centralisers.07", "(b) C_D4(r^2) = D4; (d) C_A4((12)(34)) = V, <Z(A4),g> order; (d) groups of order <= 8 nonabelian where (d) holds",
  [Centralizer(D4, r^2) = D4, Centralizer(A4,(1,2)(3,4)) = V, Size(Group((1,2)(3,4))),
   List([S3, D4, Q8, A4], G -> ForAll(G, y -> y in Centre(G) or Centralizer(G,y) = ClosureGroup(Centre(G), y)))]);
Chk("x.grp.cosets.centre-and-centralisers.07", "(a) sweep <= 32 non-abelian: Z(G) <> C_G(g) for all g", ForAll([1..32], n -> ForAll(Filtered(AllSmallGroups(n), G -> not IsAbelian(G)), G -> ForAll(G, g -> Centre(G) <> Centralizer(G,g)))));
# Ex 8
Chk("x.grp.cosets.centre-and-centralisers.08", "(a),(b),(d) sweep <= 32; (c) C_D4(r) size, C_D4(r^2) size",
  [ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> ForAll(G, y -> Centralizer(G,y) = Centralizer(G,y^-1) and IsSubgroup(Centralizer(G,y^2), Centralizer(G,y)) and (IsEvenInt(Order(y)) or Centralizer(G,y) = Centralizer(G,y^2))))),
   Size(Centralizer(D4,r)), Size(Centralizer(D4,r^2))]);
# Ex 11
SC := DirectProduct(S3, CyclicGroup(4)); DQ := DirectProduct(D4, Q8);
Chk("x.grp.cosets.centre-and-centralisers.11", "|Z(S3xC4)|, cyclic; |Z(D4xQ8)|, cyclic; sweep: Z(GxH) = Z(G)xZ(H) sizes for G,H of order <= 8",
  [Size(Centre(SC)), IsCyclic(Centre(SC)), Size(Centre(DQ)), IsCyclic(Centre(DQ)),
   ForAll(Concatenation(List([1..8], AllSmallGroups)), G -> ForAll(Concatenation(List([1..8], AllSmallGroups)), H -> Size(Centre(DirectProduct(G,H))) = Size(Centre(G))*Size(Centre(H))))]);
# Ex 12
Chk("x.grp.cosets.centre-and-centralisers.12", "(13)(12)(13)^-1; commutes with (12)?", [Cj((1,3),(1,2)), M(Cj((1,3),(1,2)),(1,2)) = M((1,2),Cj((1,3),(1,2)))]);
# Ex 20
Chk("x.grp.cosets.centre-and-centralisers.20", "(a) S3 maximal abelian orders; smallest order with max abelian subgroups of two orders; (b) Q8 maximal abelian (orders); S4: <(123)>, <(1234)> self-centralising",
  [SortedList(List(MaxAb(S3), Size)), First([1..12], n -> ForAny(AllSmallGroups(n), G -> Length(Set(List(MaxAb(G), Size))) > 1)),
   SortedList(List(MaxAb(Q8), Size)), [Centralizer(S4,(1,2,3)) = Group((1,2,3)), Centralizer(S4,(1,2,3,4)) = Group((1,2,3,4))]]);
# Ex 21
Chk("x.grp.cosets.centre-and-centralisers.21", "C_S4((123)) = <(123)>; C_S5((123)) = <(123)(45)>, order, cyclic; #3-cycles in S4, S5",
  [Centralizer(S4,(1,2,3)) = Group((1,2,3)), Centralizer(SymmetricGroup(5),(1,2,3)) = Group((1,2,3)(4,5)), Size(Centralizer(SymmetricGroup(5),(1,2,3))), IsCyclic(Centralizer(SymmetricGroup(5),(1,2,3))),
   Number(S4, y -> CycleStructurePerm(y) = [,1]), Number(SymmetricGroup(5), y -> CycleStructurePerm(y) = [,1])]);

Print("\n#### 13-quotient-by-centre.md\n");
r := r4; s := s4; ZD := Centre(D4);
CP := G -> Number(Cartesian(AsList(G),AsList(G)), p -> p[1]*p[2] = p[2]*p[1]);
CycQ := G -> IsCyclic(G/Centre(G));
Chk("grp.cosets.pair-d4-and-q8-central-quotients", "D4: Z; <Z,g> = C(g) and abelian of order 4 for all g outside Z; listed subgroups; squares in Z; D4/Z id",
  [Set(AsList(ZD)), ForAll(Difference(AsList(D4), AsList(ZD)), g -> ClosureGroup(ZD, g) = Centralizer(D4, g) and IsAbelian(ClosureGroup(ZD,g)) and Size(ClosureGroup(ZD,g)) = 4),
   Set(List(Difference(AsList(D4), AsList(ZD)), g -> Set(AsList(ClosureGroup(ZD,g))))) = Set([Set(AsList(Group(r))), Set([(),r^2,s,M(r^2,s)]), Set([(),r^2,M(r,s),M(r^3,s)])]),
   ForAll(D4, g -> g^2 in ZD), IdGroup(D4/ZD)]);
Chk("grp.cosets.pair-d4-and-q8-central-quotients", "Q8: |Z|; <Z,u> = C(u), abelian, order 4; squares in Z; Q8/Z id; S3/Z(S3) id",
  [Size(Centre(Q8)), ForAll(Difference(AsList(Q8), AsList(Centre(Q8))), g -> ClosureGroup(Centre(Q8), g) = Centralizer(Q8, g) and IsAbelian(ClosureGroup(Centre(Q8),g)) and Size(ClosureGroup(Centre(Q8),g)) = 4),
   ForAll(Q8, g -> g^2 in Centre(Q8)), IdGroup(Q8/Centre(Q8)), IdGroup(S3/Centre(S3)) = IdGroup(S3)]);
Chk("grp.cosets.eg-commuting-fractions", "[order, |Z|, classes, commuting pairs, fraction] for S3, D4, Q8; S3 bound n(n+z)/2",
  [List([S3, D4, Q8], G -> [Size(G), Size(Centre(G)), NrConjugacyClasses(G), CP(G), CP(G)/Size(G)^2]), 6*7/2]);
Chk("grp.cosets.eg-orders-6-10-15", "non-abelian groups of order 6, 10: centre sizes; order 15 groups cyclic; order 8 non-abelian centres; centres of A4, D6; sweep pq<=100: non-abelian => trivial centre",
  [List(Filtered(Concatenation(AllSmallGroups(6), AllSmallGroups(10)), G -> not IsAbelian(G)), G -> Size(Centre(G))), ForAll(AllSmallGroups(15), IsCyclic),
   List(Filtered(AllSmallGroups(8), G -> not IsAbelian(G)), G -> Size(Centre(G))), [Size(Centre(A4)), Size(Centre(DihedralGroup(12)))],
   ForAll(Filtered([4..100], n -> Length(Factors(n)) = 2), n -> ForAll(AllSmallGroups(n), G -> IsAbelian(G) or Size(Centre(G)) = 1))]);
UT := function(p, a, b, cc) return [[1,a,b],[0,1,cc],[0,0,1]]*One(GF(p)); end;
Chk("grp.cosets.eg-unitriangular", "p=2,3,5: |U|, |Z|, U/Z abelian invariants, classes = p^2+p-1; p=2 iso D4",
  List([2,3,5], function(p) local F, G; F := [0..p-1]; G := Group(List(Cartesian(F,F,F), v -> UT(p, v[1], v[2], v[3])));
     return [Size(G), Size(Centre(G)), AbelianInvariants(G/Centre(G)), NrConjugacyClasses(G) = p^2+p-1, p <> 2 or IdGroup(G) = IdGroup(D4)]; end));
Chk("grp.cosets.false-abelian-central-quotient", "D4/Z, Q8/Z abelian; smallest order non-abelian with G/Z abelian; [r,s] = r s r^-1 s^-1; [i,j] = -1",
  [IsAbelian(D4/ZD), IsAbelian(Q8/Centre(Q8)), First([1..16], n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G) and IsAbelian(G/Centre(G)))), M(r,s,r^-1,s^-1) = r^2]);
qi := First(AsList(Q8), x -> Order(x) = 4); qj := First(AsList(Q8), x -> Order(x) = 4 and x*qi <> qi*x);
Chk("grp.cosets.false-abelian-central-quotient", "[i,j] = i j i^-1 j^-1 = -1 (the element of order 2)", Order(qi*qj*qi^-1*qj^-1) = 2);
Chk("grp.cosets.false-cyclic-over-abelian-normal", "A3 abelian normal, S3/A3 cyclic, (12)(123), (123)(12)", [IsAbelian(A3), IsNormal(S3,A3), IsCyclic(S3/A3), M((1,2),(1,2,3)), M((1,2,3),(1,2))]);
Chk("grp.cosets.false-central-quotient-has-trivial-centre", "|Z(D4/Z)|, |Z(Q8/Z)|; smallest order with Z(G/Z(G)) nontrivial; [r,g] in {e,r^2} for all g",
  [Size(Centre(D4/ZD)), Size(Centre(Q8/Centre(Q8))), First([1..16], n -> ForAny(AllSmallGroups(n), G -> Size(Centre(G/Centre(G))) > 1)), Set(List(AsList(D4), g -> M(r,g,r^-1,g^-1))) = Set([(), r^2])]);
rho := b -> [-1, b];
Chk("grp.cosets.false-periodic-outside-a-proper-subgroup", "affine model: rho_b o rho_b = id (b=-3..3); rho_1 o rho_0 = t+1; rho_0 o rho_1 = t-1",
  [ForAll([-3..3], b -> Comp(rho(b), rho(b)) = [1,0]), Comp(rho(1), rho(0)), Comp(rho(0), rho(1))]);
# Ex 1
D5 := DihedralGroup(IsPermGroup, 10);
Chk("x.grp.cosets.quotient-by-centre.01", "[order, |Z|, classes, commuting pairs, fraction] A4, D5, S4",
  List([A4, D5, S4], G -> [Size(G), Size(Centre(G)), NrConjugacyClasses(G), CP(G), CP(G)/Size(G)^2]));
# Ex 2
C4g := CyclicGroup(4);
Chk("x.grp.cosets.quotient-by-centre.02", "(a),(e) sweep <= 64: G/Z(G) cyclic => trivial; (b) D4/Z id; (c) S3/Z iso S3; (d) C4/<2> cyclic, Z(C4)=C4",
  [ForAll([1..64], n -> ForAll(AllSmallGroups(n), G -> not CycQ(G) or IsAbelian(G))), IdGroup(D4/ZD), IdGroup(S3/Centre(S3)) = IdGroup(S3),
   [IsCyclic(C4g/Subgroup(C4g, [C4g.1^2])), IsAbelian(C4g)]]);
# Ex 3
Chk("x.grp.cosets.quotient-by-centre.03", "orders 21,12,16,30: divisors d with n/d neither 1 nor prime (the answer); centre orders that occur in non-abelian groups",
  List([21,12,16,30], n -> [n, Filtered(DivisorsInt(n), d -> n/d <> 1 and not IsPrimeInt(n/d)), Set(List(Filtered(AllSmallGroups(n), G -> not IsAbelian(G)), G -> Size(Centre(G))))]));
# Ex 4
D6 := Group((1,2,3,4,5,6), PermList([1,6,5,4,3,2])); r6 := (1,2,3,4,5,6); s6 := PermList([1,6,5,4,3,2]); Z6 := Centre(D6);
Chk("x.grp.cosets.quotient-by-centre.04", "Z(D6) = {e,r^3}; cosets as listed; D6/Z abelian?, id; r^5 s in rsZ?",
  [Set(AsList(Z6)) = Set([(), r6^3]), Set(List(AsList(D6), g -> LC(Z6, g))) = Set(Concatenation(List([0..2], k -> Set([r6^k, r6^(k+3)])), List([0..2], k -> Set([M(r6^k,s6), M(r6^(k+3),s6)])))),
   IsAbelian(D6/Z6), IdGroup(D6/Z6) = IdGroup(S3), M(r6^5,s6) in LC(Z6, M(r6,s6)), M(s6,r6) = M(r6^5,s6)]);
# Ex 5
V4 := Group((1,2)(3,4),(1,3)(2,4));
Chk("x.grp.cosets.quotient-by-centre.05", "V4 cyclic?; D4 = <Z, r, s>; sweep <= 32: G = <Z, x, y> with xy=yx => abelian",
  [IsCyclic(V4), ClosureGroup(ZD, [r, s]) = D4,
   ForAll([1..32], n -> ForAll(Filtered(AllSmallGroups(n), G -> not IsAbelian(G)), G -> ForAll(Cartesian(AsList(G),AsList(G)), p -> p[1]*p[2] <> p[2]*p[1] or ClosureGroup(Centre(G), p) <> G)))]);
# Ex 6
Chk("x.grp.cosets.quotient-by-centre.06", "rsZ = srZ; rsZ; rs = sr?", [LC(ZD, M(r,s)) = LC(ZD, M(s,r)), LC(ZD, M(r,s)), M(r,s) = M(s,r)]);
# Ex 7
Chk("x.grp.cosets.quotient-by-centre.07", "D4 commuting pairs; S3 commuting pairs; sweep <= 32 non-abelian: pairs <= 5/8 |G|^2", [CP(D4), CP(S3),
   ForAll([1..32], n -> ForAll(Filtered(AllSmallGroups(n), G -> not IsAbelian(G)), G -> NrConjugacyClasses(G)*Size(G) <= 5/8*Size(G)^2))]);
# Ex 10
Chk("x.grp.cosets.quotient-by-centre.10", "non-abelian order 6: |Z|, centraliser orders of x<>e, class sizes",
  List(Filtered(AllSmallGroups(6), G -> not IsAbelian(G)), G -> [Size(Centre(G)), Set(List(Filtered(AsList(G), x -> x <> One(G)), x -> Size(Centralizer(G,x)))), SortedList(List(ConjugacyClasses(G), Size))]));
# Ex 11
Chk("x.grp.cosets.quotient-by-centre.11", "sweep <= 64: [G:Z(G)] = 2 occurs?; (c) [D4 : Z(D4)]", [ForAny([1..64], n -> ForAny(AllSmallGroups(n), G -> Index(G, Centre(G)) = 2)), Index(D4, ZD)]);
# Ex 12
Chk("x.grp.cosets.quotient-by-centre.12", "(a) smallest non-abelian G with G/Z abelian: ids at that order", List(Filtered(AllSmallGroups(8), G -> not IsAbelian(G) and IsAbelian(G/Centre(G))), IdGroup));
# Ex 13
Dn := n -> Group(CycleFromList([1..n]), PermList(Concatenation([1], Reversed([2..n]))));
Chk("x.grp.cosets.quotient-by-centre.13", "n=3..30: n with commuting fraction 5/8; class count formula holds",
  [Filtered([3..30], n -> NrConjugacyClasses(Dn(n))/(2*n) = 5/8),
   ForAll([3..30], function(n) if IsOddInt(n) then return NrConjugacyClasses(Dn(n)) = (n+3)/2; else return NrConjugacyClasses(Dn(n)) = (n+6)/2; fi; end)]);
# Ex 18
Chk("x.grp.cosets.quotient-by-centre.18", "n <= 24 with a group of commuting fraction 5/8; D4xC2, D4xC3 fractions",
  [Filtered([1..24], n -> ForAny(AllSmallGroups(n), G -> NrConjugacyClasses(G)/Size(G) = 5/8)),
   List([2,3], m -> NrConjugacyClasses(DirectProduct(D4, CyclicGroup(m)))/(8*m))]);
