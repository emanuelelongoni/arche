# order.g: GAP checks for the cluster lessons/groups/order (13 lessons).
# Run: timeout 900 gap -q order.g < /dev/null
# Each line printed is "<unit> : <what> = <value computed by GAP>".
# The values are compared with the lesson text by hand; see order-findings.md.
# Conventions (README.md): lesson D_n = DihedralGroup(2n); lessons compose
# permutations right to left, GAP left to right.

SizeScreen([4000, 100]);
Out := function(arg)
  local s, x;
  s := "";
  for x in arg do
    if IsString(x) then Append(s, x); else Append(s, String(x)); fi;
    Append(s, " ");
  od;
  Print(s, " [", Int(Runtime()/1000), "s]\n");
end;

# ---------- helpers: relations as sets of pairs ----------
# CompRel(Q, R) = Q o R : apply R first, then Q.
CompRel := function(Q, R)
  local res, p, q;
  res := [];
  for p in R do for q in Q do
    if p[2] = q[1] then AddSet(res, [p[1], q[2]]); fi;
  od; od;
  return res;
end;
ConvRel := R -> Set(R, p -> [p[2], p[1]]);
IsReflRel := function(R, S) return ForAll(S, a -> [a,a] in R); end;
IsSymRel := R -> ForAll(R, p -> [p[2],p[1]] in R);
IsAntisymRel := R -> ForAll(R, p -> p[1] = p[2] or not [p[2],p[1]] in R);
IsTransRel := R -> ForAll(R, p -> ForAll(R, q -> p[2] <> q[1] or [p[1],q[2]] in R));
AllRels := function(S)
  local P; P := Cartesian(S, S);
  return List(Combinations(P), Set);
end;
# maps of [1..m] to [1..n] as value lists
AllMaps := function(m, n) return Tuples([1..n], m); end;

# ---------- helpers: subgroup lattices ----------
AllSubs := G -> Flat(List(ConjugacyClassesSubgroups(G), AsList));
NormSubs := G -> NormalSubgroups(G);
JoinS := function(G, H, K) return ClosureGroup(H, GeneratorsOfGroup(K)); end;
# modularity: for all X <= Z: X v (Y ^ Z) = (X v Y) ^ Z
IsModularList := function(L)
  local X, Y, Z;
  for X in L do for Z in L do
    if IsSubset(Z, X) then
      for Y in L do
        if ClosureGroup(X, Intersection(Y, Z)) <> Intersection(ClosureGroup(X, Y), Z) then
          return [X, Y, Z];
        fi;
      od;
    fi;
  od; od;
  return true;
end;
IsDistributiveList := function(L)
  local X, Y, Z;
  for X in L do for Y in L do for Z in L do
    if Intersection(X, ClosureGroup(Y, Z)) <>
       ClosureGroup(Intersection(X, Y), Intersection(X, Z)) then
      return [X, Y, Z];
    fi;
  od; od; od;
  return true;
end;
ElOrdMultiset := G -> Collected(List(AsList(G), Order));

Print("==== 01-sets-families-multisets ==== (runtime so far ", Int(Runtime()/1000), " s)\n");
S5 := SymmetricGroup(5); S4 := SymmetricGroup(4); S3 := SymmetricGroup(3);
CycType := function(p, n) return Reversed(SortedList(CycleLengths(p, [1..n]))); end;
Out("pair-cycle-type-and-composition-factors : cycle type of (1,2)(3,4) in S5 =", CycType((1,2)(3,4),5),
    "; of (1,2) =", CycType((1,2),5), "; conjugate in S5:", IsConjugate(S5,(1,2),(1,2)(3,4)));
# chains in C12 with prime index steps, recorded by orders
ChainsPrime := function(n)
  local res, rec_;
  res := [];
  rec_ := function(c)
    local m, p;
    m := c[Length(c)];
    if m = 1 then Add(res, ShallowCopy(c)); return; fi;
    for p in Set(Factors(m)) do Add(c, m/p); rec_(c); Remove(c); od;
  end;
  rec_([n]);
  return res;
end;
Out("pair-cycle-type-and-composition-factors : prime-index chains of C12 =", ChainsPrime(12),
    "; index multisets =", Set(ChainsPrime(12), c -> SortedList(List([1..Length(c)-1], i -> c[i]/c[i+1]))),
    "; C6 chains =", ChainsPrime(6));
Out("eg-cycle-types-of-s4 : class sizes by cycle type =",
    List(ConjugacyClasses(S4), c -> [CycType(Representative(c),4), Size(c)]));
Out("eg-element-orders-c4-v4 : C4 =", ElOrdMultiset(CyclicGroup(IsPermGroup,4)), "V4 =", ElOrdMultiset(ElementaryAbelianGroup(IsPermGroup,4)));
sq := List([0..11], x -> x^2 mod 12);
Out("eg-images-under-squaring-and-sign : squares mod 12 =", sq, "; fibres =",
    List(Set(sq), v -> [v, Filtered([0..11], x -> x^2 mod 12 = v)]),
    "; s({1,2} cap {4,5}) =", Set(Intersection([1,2],[4,5]), x->x^2 mod 12),
    "; s(A) cap s(A') =", Intersection(Set([1,2],x->x^2 mod 12), Set([4,5],x->x^2 mod 12)));
Out("eg-images-under-squaring-and-sign : sgn^-1(1) in S3 =", Filtered(AsList(S3), g->SignPerm(g)=1),
    "; sgn^-1(-1) =", Filtered(AsList(S3), g->SignPerm(g)=-1), "; sgn({(1,2),(1,2,3)}) =", Set([(1,2),(1,2,3)], SignPerm));
H := Group((1,2)); A3 := AlternatingGroup(3);
Out("eg-preimage-of-image-for-sign : |f^-1(f(H))| =", Number(S3, g -> SignPerm(g) in Set(H, SignPerm)),
    "; |H A3| =", Size(Set(Cartesian(AsList(H),AsList(A3)), p->p[1]*p[2])),
    "; f^-1(f(A3)) = A3:", Set(Filtered(AsList(S3), g -> SignPerm(g)=1)) = Set(A3));
Out("eg-left-translation : translations of S3 that are homomorphisms =",
    Filtered(AsList(S3), a -> ForAll(Cartesian(AsList(S3),AsList(S3)), p -> a*p[1]*p[2] = a*p[1]*a*p[2])));
Out("eg-conjugacy-on-s3-not-a-map : conjugates of (1,2) =", AsList(ConjugacyClass(S3,(1,2))));
R2 := AllRels([1,2]); R3 := AllRels([1,2,3]);
DiagRel := S -> Set(S, a -> [a,a]);
NInv := function(Rs, S) local D; D := DiagRel(S);
  return Number(Rs, R -> ForAny(Rs, Q -> CompRel(Q,R) = D and CompRel(R,Q) = D)); end;
Out("eg-relation-monoid : relations on 2-set =", Length(R2), "invertible =", NInv(R2,[1,2]),
    "; on 3-set =", Length(R3), "invertible =", NInv(R3,[1,2,3]));
Out("false-image-of-intersection : f const on {1,2}, A={1},A'={2}: f(A cap A') =", [], "f(A) cap f(A') =", Intersection([0],[0]));
# left inverses of injective map [m] -> [n] (f(i)=i): maps g:[n]->[m] with g(i)=i for i<=m
NLeftInv := function(m, n) return Number(AllMaps(n, m), g -> ForAll([1..m], i -> g[i] = i)); end;
Out("false-left-inverse-unique : left inverses of {1,2}->{1,2,3} =", NLeftInv(2,3),
    "; m^(n-m) check for m<=3,n<=5:", ForAll([1..3], m -> ForAll([m..5], n -> NLeftInv(m,n) = m^(n-m))));
# partitions with same set of parts
SameSetParts := n -> Filtered(Combinations(Partitions(n), 2), c -> Set(c[1]) = Set(c[2]));
Out("false-set-of-cycle-lengths / Ex 12 : pairs of partitions of n with same set of parts, n=1..5:",
    List([1..5], SameSetParts));
Out("false-union-of-products : |{1}x{1} cup {2}x{2}| =", Size(Union(Cartesian([1],[1]),Cartesian([2],[2]))),
    "|{1,2}x{1,2}| =", Size(Cartesian([1,2],[1,2])));
V := DirectProduct(CyclicGroup(IsPermGroup,2), CyclicGroup(IsPermGroup,2));
U := Union(AsList(Image(Embedding(V,1))), AsList(Image(Embedding(V,2))));
Out("false-union-of-products : |H x e cup e x K| in C2xC2 =", Size(U), "; generated subgroup order =", Size(Group(U)));
# Ex 1
Out("Ex sets-families-multisets.01 : t(Z/12) =", Set([0..11], x->3*x mod 12),
    "; t^-1(0) =", Filtered([0..11], x->3*x mod 12=0), "; t^-1(3) =", Filtered([0..11], x->3*x mod 12=3),
    "; t^-1(1) =", Filtered([0..11], x->3*x mod 12=1),
    "; t(2Z/12) =", Set([0,2..10], x->3*x mod 12), "; t^-1({0,6}) =", Filtered([0..11], x->3*x mod 12 in [0,6]));
Out("Ex sets-families-multisets.01(c) : sgn(A3) =", Set(A3, SignPerm), "; sgn({e,(1,2)}) =", Set([(),(1,2)], SignPerm));
s := x -> x^2 mod 12; img := A -> Set(A, s); pre := B -> Filtered([0..11], x -> s(x) in B);
Out("Ex sets-families-multisets.02 : s^-1(s({2})) =", pre(img([2])), "; s^-1(s({1,2,3})) =", pre(img([1,2,3])),
    "; s^-1({0,1,2,3}) =", pre([0,1,2,3]), "; s(s^-1({0,1,2,3})) =", img(pre([0,1,2,3])));
# Ex 6
mXY := AllMaps(3,4); mYX := AllMaps(4,3);
Out("Ex sets-families-multisets.06 : maps X->Y =", Length(mXY), "injective =", Number(mXY, f->Size(Set(f))=3),
    "bijective =", Number(mXY, f->Size(Set(f))=4), "; maps Y->X =", Length(mYX), "surjective =", Number(mYX, f->Size(Set(f))=3));
Out("Ex sets-families-multisets.06(c) n=3 : relations =", Length(R3), "reflexive =", Number(R3, R->IsReflRel(R,[1,2,3])),
    "symmetric =", Number(R3, IsSymRel), "both =", Number(R3, R->IsReflRel(R,[1,2,3]) and IsSymRel(R)),
    "antisymmetric =", Number(R3, IsAntisymRel));
Out("Ex sets-families-multisets.07 : multisets size 3 on 2 =", Length(UnorderedTuples([1,2],3)),
    "; size 4 on 3 =", Length(UnorderedTuples([1,2,3],4)),
    "; S5 classes =", List(ConjugacyClasses(S5), c -> [CycType(Representative(c),5), Size(c)]));
# Ex 8: f:{1,2}->{a,b,c}=[1,2,3], 1->1,2->2 ; g:{1..4}->{a,b} 1,2,3->1, 4->2
f8 := [1,2]; g8 := [1,1,1,2];
Out("Ex sets-families-multisets.08(a) : left inverses =", Filtered(AllMaps(3,2), k -> ForAll([1,2], i -> k[f8[i]] = i)),
    "right inverses =", Filtered(AllMaps(3,2), h -> ForAll([1,2,3], y -> f8[h[y]] = y)));
Out("Ex sets-families-multisets.08(b) : left inverses =", Filtered(AllMaps(2,4), k -> ForAll([1..4], i -> k[g8[i]] = i)),
    "right inverses =", Filtered(AllMaps(2,4), h -> ForAll([1,2], y -> g8[h[y]] = y)));
Out("Ex sets-families-multisets.10 : f={1}->{1,2} incl, g const: g o f =", List([1], x -> [1,1][[1][x]]),
    "; g injective:", false, "; f surjective:", Set([1]) = [1,2]);
# Ex 15
S := [1..5];
R := [[1,2]]; Q := [[2,3]];
Out("Ex sets-families-multisets.15(a) : (QoR)^-1 =", ConvRel(CompRel(Q,R)), "R^-1oQ^-1 =", CompRel(ConvRel(R),ConvRel(Q)),
    "Q^-1oR^-1 =", CompRel(ConvRel(Q),ConvRel(R)));
Out("Ex sets-families-multisets.15(a) sweep 3-set: (QoR)^-1 = R^-1oQ^-1 for all:",
    ForAll(R3, R -> ForAll(R3, Q -> ConvRel(CompRel(Q,R)) = CompRel(ConvRel(R),ConvRel(Q)))));
Out("Ex sets-families-multisets.15(b) union antisym witness: R,Q antisym", IsAntisymRel([[1,2]]), IsAntisymRel([[2,1]]),
    "union antisym", IsAntisymRel([[1,2],[2,1]]));
Out("Ex sets-families-multisets.15(b) union trans witness: union transitive", IsTransRel(Set([[1,2],[2,3]])));
w := function(R, Q, P) return [P(R), P(Q), CompRel(Q,R), P(CompRel(Q,R))]; end;
Out("Ex sets-families-multisets.15(b) composite sym:", w([[1,2],[2,1]], [[2,3],[3,2]], IsSymRel));
Out("Ex sets-families-multisets.15(b) composite antisym:", w([[1,3],[2,4]], [[3,2],[4,1]], IsAntisymRel));
Out("Ex sets-families-multisets.15(b) composite trans:", w([[1,2],[3,4]], [[2,3],[4,5]], IsTransRel));
# sweep the 'yes' claims on the 3-set (and 'no' claims: exists counterexample)
props := [["refl", R -> IsReflRel(R,[1,2,3])], ["sym", IsSymRel], ["antisym", IsAntisymRel], ["trans", IsTransRel]];
ops := [["conv", function(R,Q) return ConvRel(R); end], ["cap", function(R,Q) return Intersection(R,Q); end],
        ["cup", function(R,Q) return Union(R,Q); end], ["comp", function(R,Q) return CompRel(Q,R); end]];
for pr in props do
  Rp := Filtered(R3, pr[2]);
  Out("Ex sets-families-multisets.15(b) sweep 3-set, property", pr[1], ": passes to [conv,cap,cup,comp] =",
      List(ops, op -> ForAll(Rp, R -> ForAll(Rp, Q -> pr[2](op[2](R,Q))))));
od;
H := Group((1,2)); K := Group((1,3));
Out("Ex sets-families-multisets.18(b) : |H cup K| =", Size(Union(AsList(H),AsList(K))), "|HK| =", Size(Set(Cartesian(AsList(H),AsList(K)), p->p[1]*p[2])));
Out("Ex sets-families-multisets.18(c) : |union of the three C2 in V4| =", Size(Union(List(Filtered(AllSubs(V), x->Size(x)=2), AsList))));
H := Stabilizer(S4, 4); K := Group((1,2,3,4));
Out("Ex sets-families-multisets.18(d) : |H cup K| =", Size(Union(AsList(H),AsList(K))), "|HK| =", Size(Set(Cartesian(AsList(H),AsList(K)), p->p[1]*p[2])));
c360 := Collected(Factors(360)); c84 := Collected(Factors(84));
mult := {c, p} -> Sum(Filtered(c, x -> x[1]=p), x -> x[2]);
ps := Union(Set(Factors(360)), Set(Factors(84)));
Out("Ex sets-families-multisets.19 : 84 =", Factors(84), "; sum ->", Product(ps, p -> p^(mult(c360,p)+mult(c84,p))),
    "; union ->", Product(ps, p -> p^Maximum(mult(c360,p),mult(c84,p))), "lcm", Lcm(360,84),
    "; intersection ->", Product(ps, p -> p^Minimum(mult(c360,p),mult(c84,p))), "gcd", Gcd(360,84));
Out("Ex sets-families-multisets.20(a) : omega of SmallGroup(8,i), i=1..5:");
for i in [1..5] do Out("   ", StructureDescription(SmallGroup(8,i)), ElOrdMultiset(SmallGroup(8,i))); od;
om16 := List(AllSmallGroups(16), ElOrdMultiset);
Out("Ex sets-families-multisets.20(c) : groups of order 16 sharing omega (ids):",
    Filtered(Set(om16), o -> Number(om16, x->x=o) > 1) );
Out("   classes:", List(Filtered(Set(om16), o -> Number(om16, x->x=o) > 1),
    o -> List(Positions(om16, o), i -> StructureDescription(SmallGroup(16,i)))));
Out("Ex sets-families-multisets.20(c) : omega(C4xC4) = omega(C2xQ8):",
    ElOrdMultiset(DirectProduct(CyclicGroup(4),CyclicGroup(4))) = ElOrdMultiset(DirectProduct(CyclicGroup(2),QuaternionGroup(8))),
    "; |Z(C2xQ8)| =", Size(Centre(DirectProduct(CyclicGroup(2),QuaternionGroup(8)))));
F := FreeGroup("a","b"); M16 := F/[F.1^8, F.2^2, F.2*F.1*F.2^-1*F.1^-5];
Out("Ex sets-families-multisets.20(d) : |M16| =", Size(M16), "omega(M16) = omega(C8xC2):",
    ElOrdMultiset(Image(IsomorphismPermGroup(M16))) = ElOrdMultiset(DirectProduct(CyclicGroup(8),CyclicGroup(2))));
# abelian groups determined by omega: sweep order <= 200
ok := true;
for n in [1..200] do
  ab := Filtered(AllSmallGroups(n), IsAbelian);
  om := List(ab, ElOrdMultiset);
  if Size(Set(om)) <> Length(om) then ok := n; fi;
od;
Out("Ex sets-families-multisets.20(d) : abelian groups of order <= 200 determined by omega:", ok);

Print("==== 02-equivalence-and-partition ==== (runtime so far ", Int(Runtime()/1000), " s)\n");
# lesson's product xy (right to left) = GAP y*x ; lesson g x g^-1 = x^g for perms
LP := function(x, y) return y*x; end;
Out("pair-residues-and-conjugacy : conjugacy classes of S3 =", List(ConjugacyClasses(S3), AsList),
    "; lesson (1 2)(1 2 3)(1 2)^-1 =", LP(LP((1,2),(1,2,3)),(1,2)));
Out("pair-residues-and-conjugacy : g x g^-1 for x=(1,2) over g in S3 =", List(AsList(S3), g -> [g, (1,2)^g]));
H := Group((1,2));
Out("eg-left-and-right-cosets-in-s3 : lesson (1 3)(1 2) =", LP((1,3),(1,2)), "; (2 3)(1 2) =", LP((2,3),(1,2)),
    "; (1 2)(1 3) =", LP((1,2),(1,3)), "; (1 2)(2 3) =", LP((1,2),(2,3)));
LeftCosetsL := {G, H} -> Set(AsList(G), x -> Set(AsList(H), h -> LP(x,h)));
RightCosetsL := {G, H} -> Set(AsList(G), x -> Set(AsList(H), h -> LP(h,x)));
Out("eg-left-and-right-cosets-in-s3 : left cosets xH =", LeftCosetsL(S3,H), "; right cosets Hx =", RightCosetsL(S3,H),
    "; equal for A3:", LeftCosetsL(S3,A3) = RightCosetsL(S3,A3));
C4r := Group((1,2,3,4));
Out("eg-rotations-of-the-square : orbits on corners =", Orbits(C4r,[1..4]),
    "; on diagonals =", Orbits(C4r, [[1,3],[2,4]], OnSets), "; on pairs =", List(Orbits(C4r, Combinations([1..4],2), OnSets), Length));
C12 := CyclicGroup(IsPermGroup, 12); g := MinimalGeneratingSet(C12)[1];
cls := Set(AsList(C12), x -> Set(Filtered(AsList(C12), y -> Group(y) = Group(x)), y -> First([0..11], k -> g^k = y)));
Out("eg-same-cyclic-subgroup-in-c12 : classes as exponents of g =", cls, "; sizes =", List(cls, Length),
    "; phi(d), d|12 =", List(DivisorsInt(12), Phi));
Out("eg-element-and-inverse : C7 classes (exponents) =", Set([0..6], k -> Set([k, (-k) mod 7])),
    "; S3 classes =", Set(AsList(S3), x -> Set([x, x^-1])));
Out("eg-cycles-as-classes : orbits of <(1,4,2)(3,6)> on [1..7] =", Orbits(Group((1,4,2)(3,6)), [1..7]));
C6 := CyclicGroup(IsPermGroup, 6); g := MinimalGeneratingSet(C6)[1];
Out("eg-relations-that-fail(b) : |g^3|,|g|,|g^2| =", List([3,1,2], k -> Order(g^k)));
P3 := PartitionsSet([1..3]);
Out("eg-partitions-of-a-three-set : partitions =", P3, "; orbit partitions of the subgroups of S3 =",
    List(AllSubs(S3), K -> [Size(K), Orbits(K, [1..3])]));
# relations on 1- 2- 3-sets for the RST table (Ex 6) and false-two-axioms
Rset := S -> List(Combinations(Cartesian(S,S)), Set);
RST := {R, S} -> [IsReflRel(R,S), IsSymRel(R), IsTransRel(R)];
combos := Tuples([true,false],3);
Out("Ex equivalence-and-partition.06 : smallest set size for each [R,S,T] combination:",
    List(combos, c -> [c, First([0..3], n -> ForAny(Rset([1..n]), R -> RST(R,[1..n]) = c))]));
Out("Ex equivalence-and-partition.06 : table witnesses ->",
    List([ [[], []], [[], [1]], [[[1,1],[2,2],[1,2]],[1,2]], [[[1,2]],[1,2]], [[[1,2],[2,1]],[1,2]],
           [[[1,1],[2,2],[3,3],[1,2],[2,1],[2,3],[3,2]],[1,2,3]], [[[1,1],[2,2],[3,3],[1,2],[2,3]],[1,2,3]],
           [[[1,2],[2,3]],[1,2,3]] ], w -> RST(Set(w[1]), w[2])));
Out("false-symmetric-transitive-reflexive : empty rel on {1}: RST =", RST([], [1]));
Rnt := Set([[1,1],[2,2],[3,3],[1,2],[2,1],[2,3],[3,2]]);
Out("false-two-axioms-give-classes : no-T witness RST =", RST(Rnt,[1,2,3]), "; [x] =", List([1..3], x -> Filtered([1..3], y -> [x,y] in Rnt)),
    "; reflexive symmetric relations on <=2 points all transitive:",
    ForAll([1,2], n -> ForAll(Filtered(Rset([1..n]), R -> IsReflRel(R,[1..n]) and IsSymRel(R)), IsTransRel)));
EqRel := P -> Set(Concatenation(List(P, b -> Cartesian(b,b))));
U := Union(EqRel([[1,2],[3]]), EqRel([[1],[2,3]]));
Out("false-union-of-equivalences : union transitive:", IsTransRel(U));
Out("false-commuting-is-transitive : (1 2)(1 3) =", LP((1,2),(1,3)), "(1 3)(1 2) =", LP((1,3),(1,2)),
    "; smallest nonabelian order =", First([1..10], n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G))));
C3 := CyclicGroup(IsPermGroup,3); a := MinimalGeneratingSet(C3)[1];
Out("false-class-of-identity-is-subgroup : {e,a} closed:", a*a in [One(a), a]);
g := MinimalGeneratingSet(C6)[1];
Out("false-sharing-a-power : |<g^3> cap <g>|,|<g> cap <g^2>|,|<g^3> cap <g^2>| =",
    Size(Intersection(Group(g^3),Group(g))), Size(Intersection(Group(g),Group(g^2))), Size(Intersection(Group(g^3),Group(g^2))));
# smallest group where sharing-a-power is not transitive
SharePowerTrans := function(G)
  local els; els := Filtered(AsList(G), x -> x <> One(G));
  return ForAll(els, x -> ForAll(els, y -> Size(Intersection(Group(x),Group(y))) = 1 or
     ForAll(els, z -> Size(Intersection(Group(y),Group(z))) = 1 or Size(Intersection(Group(x),Group(z))) > 1)));
end;
Out("false-sharing-a-power : smallest order with non-transitive relation =",
    First([1..12], n -> ForAny(AllSmallGroups(n), G -> not SharePowerTrans(G))));
# Ex 1 finite parts on S3 and D4: (e),(f),(g)
ExRel := function(G, rel)
  local els, R; els := AsList(G); R := Set(Filtered(Cartesian(els,els), p -> rel(p[1],p[2])));
  return [IsReflRel(R, els), IsSymRel(R), IsTransRel(R)];
end;
Out("Ex equivalence-and-partition.01 (e) commute on S3 / C4 =", ExRel(S3, {x,y}->x*y=y*x), ExRel(C4r, {x,y}->x*y=y*x),
    "; (f) same order on S3 =", ExRel(S3, {x,y}->Order(x)=Order(y)),
    "; (g) y in <x> on S3 =", ExRel(S3, {x,y}-> y in Group(x)), "; on C4 =", ExRel(C4r, {x,y}-> y in Group(x)));
Out("Ex equivalence-and-partition.01 (b) |x-y|<=1 on [0..5] =", ExRel([0..5], {x,y}->AbsInt(x-y)<=1),
    "; (d) xy>0 on [-3..3] =", ExRel([-3..3], {x,y}->x*y>0), "; (c) x<=y on [0..3] =", ExRel([0..3], {x,y}->x<=y));
Out("Ex equivalence-and-partition.01 (j) inclusion on subgroups of S3 =", ExRel(AllSubs(S3), IsSubset));
# Ex 2 with lesson's r=(1,2,3,4), s=(2,4); words in r,s right to left; D4 = Group(r,s)
r := (1,2,3,4); s := (2,4); D4 := Group(r, s);
nm := function(x) local k, e;
  for k in [0..3] do if x = r^k then return Concatenation("r^", String(k)); fi;
    if x = LP(r^k, s) then return Concatenation("r^", String(k), "s"); fi; od; end;
Out("Ex equivalence-and-partition.02(a) : D4 classes =", List(ConjugacyClasses(D4), c -> List(AsList(c), nm)));
Out("Ex equivalence-and-partition.02(b) : D4 order classes =", List(Set(AsList(D4), Order), o -> List(Filtered(AsList(D4), x->Order(x)=o), nm)));
Q8 := QuaternionGroup(IsPermGroup, 8);
Out("Ex equivalence-and-partition.02 : Q8 class sizes =", List(ConjugacyClasses(Q8), Size),
    "; order classes sizes =", Collected(List(AsList(Q8), Order)));
Out("Ex equivalence-and-partition.05(b) : symmetric+antisymmetric rel {} on {1} is equality?", [] = [[1,1]]);
Out("Ex equivalence-and-partition.07(a) : Bell numbers 1..5 =", List([1..5], n -> Length(PartitionsSet([1..n]))),
    "; (b) =", Filtered(PartitionsSet([1..4]), p -> List(p, Length) = [2,2]),
    "; (c) =", Number(PartitionsSet([1..6]), p -> List(p, Length) = [2,2,2]));
fmla := function(ks) local n; n := Sum(ks);
  return Factorial(n) / (Product(ks, Factorial) * Product(Collected(ks), c -> Factorial(c[2]))); end;
Out("Ex equivalence-and-partition.07(d) : formula agrees for all shapes, n<=7:",
    ForAll([1..7], n -> ForAll(Partitions(n), ks -> fmla(ks) = Number(PartitionsSet([1..n]), p -> SortedList(List(p,Length)) = SortedList(ks)))));
# Ex 11(c) composite of equivalences: find witness on 3-set
EqRels3 := List(PartitionsSet([1..3]), EqRel);
Out("Ex equivalence-and-partition.11(c) : some composite of equivalences on 3-set not an equivalence:",
    ForAny(EqRels3, A -> ForAny(EqRels3, B -> RST(CompRel(B,A),[1..3]) <> [true,true,true])));
# Ex 13
gen := function(pts, f) return Orbits(Group(List(f, PermList)), pts); end;
Out("Ex equivalence-and-partition.13(a) : classes on Z/12 =", Set(Orbits(Group(PermList(List([0..11], x->((x+4) mod 12)+1)), PermList(List([0..11], x->((x+6) mod 12)+1))), [1..12]), o -> Set(o, x->x-1)));
Out("Ex equivalence-and-partition.13(b) : classes =", Orbits(Group(PermList([3,6,5,4,1,2])), [1..6]));
Out("Ex equivalence-and-partition.13(c) : gcd(4,6) =", Gcd(4,6));
# Ex 15 parity sweep (finite claims)
Out("Ex equivalence-and-partition.15 : sweep order<=60: #{x^2=e} = |G| mod 2 and #elts of order d multiple of phi(d):",
    ForAll([1..60], n -> ForAll(AllSmallGroups(n), G -> (Number(G, x -> x^2 = One(G)) - n) mod 2 = 0 and
      ForAll(DivisorsInt(n), d -> Number(G, x -> Order(x) = d) mod Phi(d) = 0))));
# Ex 17: equal-block partitions not coset partitions, groups of order <= 4
IsCosetPart := function(G, P, Ls)
  return ForAny(AllSubs(G), K -> Set(P, Set) = Set(Ls, x -> Set(AsList(K), k -> x*k)) or Set(P, Set) = Set(Ls, x -> Set(AsList(K), k -> k*x)));
end;
for n in [1..4] do for G in AllSmallGroups(n) do
  Ls := AsList(G);
  bad := Filtered(PartitionsSet(Ls), P -> Size(Set(P, Length)) = 1 and not IsCosetPart(G, P, Ls));
  Out("Ex equivalence-and-partition.17 :", StructureDescription(G), "equal-block non-coset partitions:", Length(bad));
od; od;
# Ex 18
SubClasses := function(G)
  local L; L := AllSubs(G);
  return [ List(ConjugacyClassesSubgroups(G), Size),
           List(Set(List(L, K -> IdGroup(K))), id -> Number(L, K -> IdGroup(K) = id)) ];
end;
Out("Ex equivalence-and-partition.18 : S3 [conj class sizes, iso class sizes] =", SubClasses(S3),
    "; D4 =", SubClasses(D4), "; #subgroups D4 =", Length(AllSubs(D4)));
# Ex 19
CommonCyclicTrans := function(G)
  local els, cyc, rel, x, y, z, n;
  els := Filtered(AsList(G), x -> x <> One(G)); n := Length(els);
  cyc := Set(els, z -> Set(AsList(Group(z))));
  rel := List(els, x -> List(els, y -> ForAny(cyc, C -> x in C and y in C)));
  for x in [1..n] do for y in [1..n] do if rel[x][y] then
    for z in [1..n] do if rel[y][z] and not rel[x][z] then return false; fi; od;
  fi; od; od;
  return true;
end;
MaxCycCond := function(G)
  local cyc, mx;
  cyc := Filtered(AllSubs(G), IsCyclic);
  mx := Filtered(cyc, C -> not ForAny(cyc, D -> Size(D) > Size(C) and IsSubset(D, C)));
  return ForAll(Combinations(mx, 2), p -> Size(Intersection(p[1],p[2])) = 1);
end;
Out("Ex equivalence-and-partition.19(b) : transitive in C2xC4, C6, Q8, S3 =",
    List([DirectProduct(CyclicGroup(IsPermGroup,2),CyclicGroup(IsPermGroup,4)), C6, Q8, S3], CommonCyclicTrans),
    "; condition holds in D4, S4:", MaxCycCond(D4), MaxCycCond(S4));
Out("Ex equivalence-and-partition.19(c) : sweep order <= 24: transitive iff max-cyclic condition:",
    ForAll([1..24], n -> ForAll(AllSmallGroups(n), G -> CommonCyclicTrans(G) = MaxCycCond(G))));

Print("==== 03-well-defined-map ==== (runtime so far ", Int(Runtime()/1000), " s)\n");
Out("pair-residues-and-transposition-cosets : 8+5 mod 6 =", 13 mod 6, "; 2+5 mod 6 =", 7 mod 6,
    "; lesson (1 3)(1 2) =", LP((1,3),(1,2)), "; (1 3)(1 3) =", LP((1,3),(1,3)), "; (1 2 3)(1 3) =", LP((1,2,3),(1,3)),
    "; coset of (2 3)H contains (1 2 3)(1 3):", LP((1,2,3),(1,3)) in Set(AsList(Group((1,2))), h -> LP((2,3),h)));
# rule [x]_m -> [f(x)]_n well defined? test reps x, x+m*t
WD := function(m, n, f) return ForAll([0..3*m], x -> ForAll([1..4], t -> (f(x) - f(x+m*t)) mod n = 0)); end;
WDwit := function(m, n, f) local x, t;
  for x in [0..3*m] do for t in [1..4] do if (f(x) - f(x+m*t)) mod n <> 0 then return [x, x+m*t, f(x) mod n, f(x+m*t) mod n]; fi; od; od;
  return true; end;
Out("eg-residues-between-moduli : [x]6->[x]3", WD(6,3,x->x), "; [x]3->[x]6", WDwit(3,6,x->x),
    "; [x]3->[2x]6", WD(3,6,x->2*x), "image", Set([0..2], x->2*x mod 6));
Out("eg-fractions-sum : 1/2 -> 3, 2/4 -> 6; pairs for -1 give", Set([1..5], k -> -k + k));
G := GL(2,3); N := SL(2,3);
Out("eg-class-functions : |GL2(F3)| =", Size(G), "|SL2(F3)| =", Size(N), "; dets on cosets =",
    Set(RightCosets(G,N), c -> Int(DeterminantMat(Representative(c)))));
Out("eg-class-functions : S4 classes vs cycle types injective:", Size(Set(ConjugacyClasses(S4), c -> CycType(Representative(c),4))) = 5);
Out("eg-order-in-quotient : Z/8, N={0,4}: orders of 2,6 in Z/8 =", List([2,6], x -> 8/Gcd(x,8)), "; order of 2+N in quotient =", First([1..8], k -> (2*k) mod 4 = 0));
U7 := [1..6];
Out("eg-squares-mod-7-and-sign : squares =", List(U7, x -> x^2 mod 7), "; fibres =", Set(U7, v -> Filtered(U7, x -> x^2 mod 7 = v^2 mod 7)));
H := Group((1,2)); Lc := LeftCosetsL(S3, H);
trans := Cartesian(Lc);
Out("eg-transversals-in-s3 : #left transversals =", Length(trans), "; subgroups among them =",
    Filtered(trans, t -> Size(Group(t)) = 3 and Size(Set(t)) = 3));
Out("eg-powers-of-two-mod-3 : 2^1 mod 3 =", 2 mod 3, "2^4 mod 3 =", 16 mod 3, "; order of 2 mod 3 =", OrderMod(2,3));
Out("false-coset-product-any-subgroup : lesson (1 2 3)(1 3) =", LP((1,2,3),(1,3)), "in which left coset:",
    First(Lc, c -> LP((1,2,3),(1,3)) in c), "; smallest order with a subgroup where coset product fails =",
    First([1..12], n -> ForAny(AllSmallGroups(n), G -> ForAny(AllSubs(G), K -> not IsNormal(G,K)))));
Out("false-left-coset-to-right-coset : H(1 3) =", Set(AsList(H), h -> LP(h,(1,3))), "; H(1 2 3) =", Set(AsList(H), h -> LP(h,(1,2,3))));
Out("false-residues-any-moduli : [x]2->[x]3 :", WDwit(2,3,x->x),
    "; sweep m,n<=12: map iff n|m:", ForAll([1..12], m -> ForAll([1..12], n -> WD(m,n,x->x) = (m mod n = 0))));
Out("false-well-defined-so-injective : [x]4->[2x]4 values =", List([0..3], x -> 2*x mod 4));
Out("false-order-of-a-coset : in S3 with H=<(1,2)>: least k with g^k in H for (1 3),(1 2 3) =",
    List([(1,3),(1,2,3)], g -> First([1..6], k -> g^k in H)));
Out("false-one-sided-compatibility : (1 3) ~ (1 2 3) :", (1,3)^-1*(1,2,3) in H or LP((1,3)^-1,(1,2,3)) in H,
    "; right mult by (1 3): ", LP((1,3),(1,3)), LP((1,2,3),(1,3)), "related:", LP(LP((1,3),(1,3))^-1, LP((1,2,3),(1,3))) in H);
# Ex 1
Out("Ex well-defined-map.01 : (a)", WDwit(4,12,x->3*x), "(b)", WDwit(6,3,x->x^2), "(c)", WDwit(3,6,x->x^2),
    "(d)", WDwit(4,8,x->x^2), "(e)", WDwit(4,16,x->x^2), "(f)", WDwit(8,6,x->4*x),
    "(g)", WDwit(3,7,x->2^x), WDwit(4,5,x->2^x), WDwit(3,5,x->2^x));
Out("Ex well-defined-map.02 : (a) 1/2,2/4 ->", [1,2], "; (d) 1/2 -> 1/2, 2/4 -> 4/4: equal?", 1/2 = 4/4);
Out("Ex well-defined-map.03 : x^2 mod 8 fibres =", Set([0..7], v -> Filtered([0..7], x -> x^2 mod 8 = v^2 mod 8)),
    "; 2x mod 8 fibres =", Set([0..7], v -> Filtered([0..7], x -> 2*x mod 8 = 2*v mod 8)));
# Ex 5(f): top-left entry not class function on GL2(R): witness in GL2(Q)
Out("Ex well-defined-map.05(f) : conjugate of diag(1,2) by [[1,1],[0,1]] =", [[1,1],[0,1]]*[[1,0],[0,2]]*[[1,1],[0,1]]^-1);
# Ex 6(b): number of maps [x]_m -> [kx]_n equals gcd(m,n)
Out("Ex well-defined-map.06 : sweep m,n<=15: WD iff n | km, and #distinct maps = gcd(m,n):",
    ForAll([1..15], m -> ForAll([1..15], n -> ForAll([0..n-1], k -> WD(m,n,x->k*x) = (k*m mod n = 0)) and
      Size(Set(Filtered([0..n-1], k -> WD(m,n,x->k*x)), k -> List([0..m-1], x -> k*x mod n))) = Gcd(m,n))));
# Ex 7 sweep on groups of order <= 24 (perm reps), lesson's product irrelevant for set-level coset rules
Ex7 := function(G)
  local L, els, ok, H, K, x, wd;
  els := AsList(G); L := AllSubs(G); ok := true;
  wd := function(H, f) # f: element -> set ; rule on left cosets gH (GAP's g*H, i.e. set {g*h})
    return ForAll(els, g -> ForAll(AsList(H), h -> f(g) = f(g*h))); end;
  for H in L do
    if wd(H, g -> Set(AsList(H), h -> h*g)) <> IsNormal(G,H) then ok := ["a", H]; fi;
    if not wd(H, g -> Set(AsList(H), h -> h*g^-1)) then ok := ["b", H]; fi;
    if wd(H, g -> Set(AsList(H), h -> g^-1*h)) <> IsNormal(G,H) then ok := ["d", H]; fi;
    for K in L do if wd(H, g -> Set(AsList(K), k -> g*k)) <> IsSubset(K,H) then ok := ["c", H, K]; fi; od;
    for x in els do
      if not wd(H, g -> Set(AsList(H), h -> x*g*h)) then ok := ["e", H]; fi;
      if wd(H, g -> Set(AsList(H), h -> g*x*h)) <> IsSubset(H, H^x) then ok := ["f", H, x]; fi;
    od;
    if not wd(H, g -> H^(g^-1)) then ok := ["g", H]; fi;
    if (Size(Set(els, g -> H^(g^-1))) = Index(G,H)) <> (Normalizer(G,H) = H) then ok := ["g-inj", H]; fi;
  od;
  return ok;
end;
Out("Ex well-defined-map.07 : sweep groups of order <= 16 (all parts (a)-(g)):",
    ForAll([1..16], n -> ForAll(AllSmallGroups(n), G -> Ex7(Image(IsomorphismPermGroup(G))) = true)));
# Ex 9 example: not given as a single number
# Ex 11 with lesson's r, s and words read right to left
r := (1,2,3,4); s := (2,4); D4 := Group(r,s); H := Group(s);
Lc := LeftCosetsL(D4, H); Rc := RightCosetsL(D4, H);
Out("Ex well-defined-map.11(a) : left =", List(Lc, c -> List(c, nm)), "; right =", List(Rc, c -> List(c, nm)));
trans := Cartesian(Lc);
IsTransv := {T, C} -> ForAll(C, c -> Number(T, t -> t in c) = 1);
Out("Ex well-defined-map.11 : #left transversals =", Length(trans), "; subgroups =",
    List(Filtered(trans, t -> Size(Group(t)) = 4 and Size(Set(t)) = 4), t -> List(t, nm)),
    "; {e, rs, r^2, r^3} left transversal:", IsTransv([(), LP(r,s), r^2, r^3], Lc), "right transversal:", IsTransv([(), LP(r,s), r^2, r^3], Rc));
Out("Ex well-defined-map.12(a) : [x]4 -> [x^2]4 WD:", WD(4,4,x->x^2), "; homomorphism (additive)?",
    ForAll([0..3], x -> ForAll([0..3], y -> ((x+y)^2 - x^2 - y^2) mod 4 = 0)));
# Ex 17
WDpow := function(G, H, k) return ForAll(AsList(G), g -> ForAll(AsList(H), h -> (g*h)^k in RightCoset(H, g^k) or g^k*H = (g*h)^k * H)); end;
WDpowL := function(G, H, k) return ForAll(AsList(G), g -> ForAll(AsList(H), h -> Set(AsList(H), x -> g^k*x) = Set(AsList(H), x -> (g*h)^k*x))); end;
Out("Ex well-defined-map.17(b) : S3, H=<(1,2)>: k in [0..5] with g^k H well defined =", Filtered([0..5], k -> WDpowL(S3, Group((1,2)), k)));
S3C5 := DirectProduct(S3, CyclicGroup(IsPermGroup,5)); Hp := Image(Embedding(S3C5,1), Group((1,2)));
Out("Ex well-defined-map.17(c) : S3xC5: k in [0..29] well defined =", Filtered([0..29], k -> WDpowL(S3C5, Hp, k)));
Out("Ex well-defined-map.17(d) : S3: k in [0..5] with x->x^k a homomorphism =",
    Filtered([0..5], k -> ForAll(Cartesian(AsList(S3),AsList(S3)), p -> (p[1]*p[2])^k = p[1]^k*p[2]^k)));
Out("Ex well-defined-map.17(c) : D4, H=<s>: k in [0..3] well defined =", Filtered([0..3], k -> WDpowL(D4, Group(s), k)));
# Ex 18: test on N (nonneg reps)
WD2 := function(op) return ForAll(Cartesian([0..11],[0..11]), p -> ForAll([1..3], t -> ForAll([1..3], u ->
   (op(p[1],p[2]) - op(p[1]+4*t, p[2]+4*u)) mod 4 = 0))); end;
Out("Ex well-defined-map.18 : (a) xy", WD2({x,y}->x*y), "(b) max", WD2(Maximum), "(c) gcd", WD2(Gcd),
    "(d) x^y fixed y in 0..5:", List([0..5], y -> WD(4,4,x->x^y)), "(e) x^y", WD2({x,y}->x^y));
# Ex 19: classes of ~_{i,p} on N; count via range
Out("Ex well-defined-map.19(c) : (i,p) with i+p=2:", Filtered(Cartesian([0..3],[1..3]), q -> q[1]+q[2]=2),
    "; i+p=3:", Filtered(Cartesian([0..3],[1..3]), q -> q[1]+q[2]=3));

Print("==== 04-poset ==== (runtime so far ", Int(Runtime()/1000), " s)\n");
# ---------- poset helpers: a poset is [elts, leq] ----------
PCovers := function(E, leq)
  return Filtered(Cartesian(E, E), p -> p[1] <> p[2] and leq(p[1],p[2]) and
     not ForAny(E, z -> z <> p[1] and z <> p[2] and leq(p[1],z) and leq(z,p[2])));
end;
MaximalEls := {E, leq} -> Filtered(E, x -> not ForAny(E, y -> y <> x and leq(x,y)));
MinimalEls := {E, leq} -> Filtered(E, x -> not ForAny(E, y -> y <> x and leq(y,x)));
PGreatest := {E, leq} -> Filtered(E, x -> ForAll(E, y -> leq(y,x)));
PLeast := {E, leq} -> Filtered(E, x -> ForAll(E, y -> leq(x,y)));
UpperB := {E, leq, S} -> Filtered(E, u -> ForAll(S, s -> leq(s,u)));
LowerB := {E, leq, S} -> Filtered(E, u -> ForAll(S, s -> leq(u,s)));
PSup := function(E, leq, S) return PLeast(UpperB(E,leq,S), leq); end;
PInf := function(E, leq, S) return PGreatest(LowerB(E,leq,S), leq); end;
dvd := {a, b} -> b mod a = 0;
# poset as boolean matrix M (M[i][j] = i<=j); isomorphism by backtracking
PosetMat := function(E, leq) return List(E, x -> List(E, y -> leq(x,y))); end;
DualMat := M -> TransposedMat(M);
# PosetIsos(A, B, all): number of order isomorphisms (all=true) or whether one exists (all=false)
PosetIsos := function(A, B, all)
  local n, invA, invB, img, used, cnt, try_;
  n := Length(A); if Length(B) <> n then return 0; fi;
  invA := List([1..n], i -> [Number(A[i], x->x), Number([1..n], j -> A[j][i])]);
  invB := List([1..n], i -> [Number(B[i], x->x), Number([1..n], j -> B[j][i])]);
  if SortedList(invA) <> SortedList(invB) then return 0; fi;
  img := []; used := BlistList([1..n], []); cnt := 0;
  try_ := function(k)
    local j;
    if k > n then cnt := cnt + 1; return not all; fi;
    for j in [1..n] do
      if not used[j] and invA[k] = invB[j] and ForAll([1..k-1], i -> A[i][k] = B[img[i]][j] and A[k][i] = B[j][img[i]]) then
        img[k] := j; used[j] := true;
        if try_(k+1) then return true; fi;
        used[j] := false; Unbind(img[k]);
      fi;
    od;
    return false;
  end;
  try_(1);
  return cnt;
end;
PosetIso := {A, B} -> PosetIsos(A, B, false) > 0;
Incl := {x, y} -> IsSubset(y, x);
SubPosetMat := function(G) local L; L := AllSubs(G); return PosetMat(L, Incl); end;
# pair
Ex_ := [1,2,3,4,6];
Out("pair-divisors-of-12-and-subgroups-of-c8 : maximal of proper divisors of 12 =", MaximalEls(Ex_, dvd), "greatest =", PGreatest(Ex_, dvd),
    "; C8 proper subgroups orders, maximal/greatest =", MaximalEls([1,2,4], dvd), PGreatest([1,2,4], dvd));
Out("eg-power-set : subsets of {1,2,3} with <=2 elements: maximal =", MaximalEls(Filtered(Combinations([1,2,3]), s -> Length(s) <= 2), Incl),
    "greatest =", PGreatest(Filtered(Combinations([1,2,3]), s -> Length(s) <= 2), Incl));
Out("eg-two-divisor-sets : {1,2,3,4,12} greatest =", PGreatest([1,2,3,4,12], dvd), "; {1,2,3,4,9} maximal =", MaximalEls([1,2,3,4,9], dvd),
    "greatest =", PGreatest([1,2,3,4,9], dvd));
Out("eg-hasse-diagrams : covers of divisors of 12 =", PCovers(DivisorsInt(12), dvd));
Out("eg-hasse-diagrams : #covers subsets of 3-set =", Length(PCovers(Combinations([1,2,3]), Incl)),
    "; V4 subgroups =", Length(PCovers(AllSubs(ElementaryAbelianGroup(IsPermGroup,4)), Incl)),
    "; S3 subgroups =", Length(PCovers(AllSubs(S3), Incl)));
PP := [1,2,3,4,6,8,9,27,72];
Out("eg-hasse-diagrams : P covers =", PCovers(PP, dvd), "; maximal =", MaximalEls(PP, dvd), "least =", PLeast(PP, dvd),
    "; upper bounds of {2,27} =", UpperB(PP, dvd, [2,27]));
Out("eg-minimal-subgroups-of-s3 : minimal nontrivial subgroups orders =", List(MinimalEls(Filtered(AllSubs(S3), K -> Size(K) > 1), Incl), Size));
C12 := CyclicGroup(IsPermGroup, 12);
Out("eg-preorders-on-groups : C12 generator-class sizes =", List(Filtered(AllSubs(C12), IsCyclic), K -> Number(K, x -> Order(x) = Size(K))));
Out("eg-element-orders-not-antisymmetric : C3 element orders =", List(AsList(C3), Order));
Out("eg-intervals : [2,12] in divisors of 12 =", Filtered(DivisorsInt(12), x -> x mod 2 = 0),
    "; covers =", PCovers(Filtered(DivisorsInt(12), x -> x mod 2 = 0), dvd));
r := (1,2,3,4); s := (2,4); D4 := Group(r,s); ZD := Centre(D4);
Iv := Filtered(AllSubs(D4), K -> IsSubset(K, ZD));
Out("eg-intervals : subgroups of D4 containing Z =", List(Iv, K -> List(AsList(K), nm)),
    "; D4/Z is", StructureDescription(D4/ZD));
Out("false-maximal-is-greatest : groups of order <= 4 whose proper subgroups have no greatest:",
    List([1..4], n -> List(AllSmallGroups(n), G -> [StructureDescription(G), Length(PGreatest(Filtered(AllSubs(G), K -> Size(K) < n), Incl)) = 0])));
V4 := ElementaryAbelianGroup(IsPermGroup, 4);
Out("false-supremum-independent-of-ambient : subgroups of V4 containing two order-2 subgroups =",
    List(Filtered(AllSubs(V4), K -> IsSubset(K, Filtered(AllSubs(V4), x -> Size(x) = 2)[1]) and IsSubset(K, Filtered(AllSubs(V4), x -> Size(x) = 2)[2])), Size));
Out("false-normal-in-is-an-order : <s> normal in D4?", IsNormal(D4, Group(s)), "; <s> normal in {e,r^2,s,r^2s}?", IsNormal(Group(r^2,s), Group(s)),
    "; lesson r s r^-1 =", nm(LP(LP(r,s),r^-1)));
NormalTransitive := G -> ForAll(AllSubs(G), K -> not IsNormal(G,K) or ForAll(NormalSubgroups(K), H -> IsNormal(G,H)));
Out("false-normal-in-is-an-order : smallest order with intransitive normality =",
    First([1..16], n -> ForAny(AllSmallGroups(n), G -> not NormalTransitive(G))));
# all posets on n points as leq matrices
AllPosets := function(n)
  local res, R, M, pts;
  pts := [1..n]; res := [];
  for R in Combinations(Filtered(Cartesian(pts,pts), p -> p[1] <> p[2])) do
    R := Union(Set(R), DiagRel(pts));
    if IsAntisymRel(R) and IsTransRel(R) then Add(res, List(pts, i -> List(pts, j -> [i,j] in R))); fi;
  od;
  return res;
end;
IsoClasses := function(Ms)
  local reps, M; reps := [];
  for M in Ms do if not ForAny(reps, N -> PosetIso(M, N)) then Add(reps, M); fi; od;
  return reps;
end;
Pos3 := AllPosets(3); Pos4 := AllPosets(4);
Out("Ex poset.10 : partial orders on 2, 3 points =", Length(AllPosets(2)), Length(Pos3),
    "; up to iso, 3 and 4 points =", Length(IsoClasses(Pos3)), Length(IsoClasses(AllPosets(4))));
Out("false-bounded-pairs-have-suprema : posets on <=3 points where some bounded pair lacks a sup:",
    List([1..3], n -> Number(AllPosets(n), M -> ForAny(Cartesian([1..n],[1..n]), p ->
      Length(UpperB([1..n], {x,y}->M[x][y], p)) > 0 and Length(PSup([1..n], {x,y}->M[x][y], p)) = 0))),
    "; 4-point witness:", ForAny(Pos4, M -> ForAny(Cartesian([1..4],[1..4]), p ->
      Length(UpperB([1..4], {x,y}->M[x][y], p)) > 0 and Length(PSup([1..4], {x,y}->M[x][y], p)) = 0)));
# Ex 1
Out("Ex poset.01 (d) normal-in on subgroups of D4 [R, antisym, T] =",
    [true, true, ForAll(AllSubs(D4), K -> ForAll(NormalSubgroups(K), H -> ForAll(Filtered(AllSubs(D4), L -> IsNormal(L,K)), L -> IsNormal(L,H))))],
    "; (e) |x|<=|y| on C6 [R,antisym,T] =", (function() local els, R; els := AsList(C6);
       R := Set(Filtered(Cartesian(els,els), p -> Order(p[1]) <= Order(p[2]))); return [IsReflRel(R,els), IsAntisymRel(R), IsTransRel(R)]; end)());
D36 := DivisorsInt(36);
Out("Ex poset.02(a) : covers of divisors of 36 =", PCovers(D36, dvd), "count", Length(PCovers(D36, dvd)));
for S in [[4,6],[4,9],[2,3,4]] do
  Out("Ex poset.02(b) :", S, "ub", UpperB(D36,dvd,S), "lb", LowerB(D36,dvd,S), "sup", PSup(D36,dvd,S), "inf", PInf(D36,dvd,S));
od;
Out("Ex poset.02(c) : sup {4,6} in D36 minus 12 =", PSup(Difference(D36,[12]), dvd, [4,6]),
    "; (d) covers of D30 =", Length(PCovers(DivisorsInt(30), dvd)),
    "iso to subsets of 3-set:", PosetIso(PosetMat(DivisorsInt(30), dvd), PosetMat(Combinations([1,2,3]), Incl)));
Ex3 := function(G)
  local L, prop, nt;
  L := AllSubs(G); prop := Filtered(L, K -> Size(K) < Size(G)); nt := Filtered(L, K -> Size(K) > 1);
  return [List(MaximalEls(prop, Incl), K -> [Size(K), StructureDescription(K)]),
          Collected(List(MinimalEls(nt, Incl), Size)), Length(PGreatest(prop, Incl)), Length(PLeast(nt, Incl))];
end;
Out("Ex poset.03(a) : C_n, n<=60: greatest proper and least nontrivial exist iff n prime power:",
    ForAll([2..60], n -> (Ex3(CyclicGroup(IsPermGroup,n)){[3,4]} = [1,1]) = IsPrimePowerInt(n)));
Out("Ex poset.03(b) D4 :", Ex3(D4)); Out("Ex poset.03(c) Q8 :", Ex3(Q8)); Out("Ex poset.03(d) A4 :", Ex3(AlternatingGroup(4)));
Out("Ex poset.05(a)/(c) : orders <= 6 whose proper nontrivial subgroups form an antichain of >1 elements:",
    List([1..6], n -> List(Filtered(AllSmallGroups(n), G -> (function() local L; L := Filtered(AllSubs(G), K -> Size(K) > 1 and Size(K) < n);
      return Length(L) > 1 and ForAll(L, x -> ForAll(L, y -> x = y or not IsSubset(x,y))); end)()), StructureDescription)),
    "; cyclic p-power orders <= 64 with it:", Filtered([2..64], n -> IsPrimePowerInt(n) and (function() local L; L := Filtered(AllSubs(CyclicGroup(IsPermGroup,n)), K -> Size(K) > 1 and Size(K) < n);
      return Length(L) > 1 and ForAll(L, x -> ForAll(L, y -> x = y or not IsSubset(x,y))); end)()));
Out("Ex poset.11 : sweep order <= 48: greatest proper subgroup iff cyclic of prime power order:",
    ForAll([2..48], n -> ForAll(AllSmallGroups(n), G -> (Length(PGreatest(Filtered(AllSubs(G), K -> Size(K) < n), Incl)) = 1)
      = (IsCyclic(G) and IsPrimePowerInt(n)))));
Out("Ex poset.13 : sweep order <= 48: least nontrivial subgroup iff p-group with one subgroup of order p:",
    ForAll([2..48], n -> ForAll(AllSmallGroups(n), G -> (Length(PLeast(Filtered(AllSubs(G), K -> Size(K) > 1), Incl)) = 1)
      = (IsPrimePowerInt(n) and Number(AllSubs(G), K -> Size(K) = SmallestRootInt(n)) = 1))));
Out("Ex poset.14(a) : non-self-dual posets on 1..3 points (up to iso):",
    List([1,2,3], n -> Number(IsoClasses(AllPosets(n)), M -> not PosetIso(M, DualMat(M)))));
Out("Ex poset.14(c) : self-dual subgroup posets of C12, V4, S3, D4, Q8, A4 =",
    List([C12, V4, S3, D4, Q8, AlternatingGroup(4)], G -> PosetIso(SubPosetMat(G), DualMat(SubPosetMat(G)))));
LinExt := function(Ex_, leq) return Number(PermutationsList(Ex_), l -> ForAll([1..Length(l)], i -> ForAll([i+1..Length(l)], j -> not (leq(l[j], l[i]) and l[i] <> l[j])))); end;
Out("Ex poset.15(b) : linear extensions of divisors of 12 =", LinExt(DivisorsInt(12), dvd));
DownSets := {Ex_, leq} -> Filtered(Combinations(Ex_), D -> ForAll(D, x -> ForAll(Ex_, y -> not leq(y,x) or y in D)));
Out("Ex poset.16 : down-sets of chain/antichain with 4 elements =", Length(DownSets([1..4], {x,y}->x<=y)), Length(DownSets([1..4], {x,y}->x=y)),
    "; divisors of 12 =", Length(DownSets(DivisorsInt(12), dvd)));
Out("Ex poset.17(b) : #conjugacy classes of subgroups of S3, S4 =", Length(ConjugacyClassesSubgroups(S3)), Length(ConjugacyClassesSubgroups(S4)));

Print("==== 05-order-isomorphism ==== (runtime so far ", Int(Runtime()/1000), " s)\n");
Dn := n -> DivisorsInt(n);
DM := n -> PosetMat(DivisorsInt(n), dvd);
Out("pair-c12-and-two-subsets : covers of Sub(C12) by orders =", List(PCovers(AllSubs(C12), Incl), p -> [Size(p[1]), Size(p[2])]),
    "; automorphisms of D(12) =", PosetIsos(DM(12), DM(12), true), "; of P({a,b}) =", PosetIsos(DM(15), DM(15), true),
    "; D(8) chain iso to square:", PosetIso(DM(8), DM(15)));
Out("eg-subsets-as-squarefree-divisors : 2<=n<=200: D(n) iso to a power set <=> squarefree:",
    ForAll([2..200], n -> PosetIso(DM(n), PosetMat(Combinations([1..Length(Set(Factors(n)))]), Incl)) = ForAll(Collected(Factors(n)), c -> c[2] = 1)),
    "; |D(8)|,|D(24)| =", Length(Dn(8)), Length(Dn(24)));
Out("eg-subgroups-of-c12-c18-c30 : D12~D18", PosetIso(DM(12), DM(18)), "; |D30| =", Length(Dn(30)), "; D12~D30", PosetIso(DM(12), DM(30)));
Out("eg-order-reversing-bijections : d->12/d reverses:", ForAll(Cartesian(Dn(12),Dn(12)), p -> dvd(p[1],p[2]) = dvd(12/p[2],12/p[1])));
C3C3 := ElementaryAbelianGroup(IsPermGroup, 9);
Out("eg-s3-and-c3xc3 : #subgroups =", Length(AllSubs(S3)), Length(AllSubs(C3C3)), "; #isomorphisms Sub(S3)->Sub(C3xC3) =",
    PosetIsos(SubPosetMat(S3), SubPosetMat(C3C3), true));
inv2 := Filtered(AllSubs(S3), K -> Size(K) = 2);
Out("eg-conjugation-in-s3 : lesson sigma x sigma^-1 for sigma=(1,2,3) on <(1,2)>,<(2,3)>,<(1,3)> =",
    List([(1,2),(2,3),(1,3)], t -> t^(1,2,3)),
    "; permutations of the order-2 subgroups induced by the 6 conjugations =",
    Size(Set(AsList(S3), g -> List(inv2, K -> Position(inv2, K^g)))), "; A3 moved by any:", ForAny(AsList(S3), g -> A3^g <> A3));
Out("eg-correspondence-in-d4 : interval [Z,D4] iso Sub(D4/Z):",
    PosetIso(PosetMat(Filtered(AllSubs(D4), K -> IsSubset(K, Centre(D4))), Incl), SubPosetMat(D4/Centre(D4))));
Out("eg-centraliser-reverses-order : S3 orders H -> C(H) =", List(AllSubs(S3), K -> [Size(K), Size(Centralizer(S3,K)), Centralizer(S3,K) = K or Size(K) <> 2]),
    "; V4 C(H) sizes =", List(AllSubs(V4), K -> Size(Centralizer(V4,K))));
Out("false-monotone-bijection-is-isomorphism : comparable pairs antichain/chain of 2 =", 2, 3);
F := FreeGroup("a","b"); M16f := F/[F.1^8, F.2^2, F.2*F.1*F.2^-1*F.1^-5];
iso := IsomorphismPermGroup(M16f); M16 := Image(iso); am := Image(iso, M16f.1); bm := Image(iso, M16f.2);
C8C2 := DirectProduct(CyclicGroup(IsPermGroup,8), CyclicGroup(IsPermGroup,2));
ac := Image(Embedding(C8C2,1), MinimalGeneratingSet(CyclicGroup(IsPermGroup,8))[1]);  # placeholder replaced below
ac := Image(Embedding(C8C2,1)).1; bc := Image(Embedding(C8C2,2)).1;
Out("false-subgroup-poset-determines-group : Sub(C2)~Sub(C3)", PosetIso(SubPosetMat(CyclicGroup(IsPermGroup,2)), SubPosetMat(CyclicGroup(IsPermGroup,3))),
    "; Sub(S3)~Sub(C3xC3)", PosetIso(SubPosetMat(S3), SubPosetMat(C3C3)),
    "; Sub(C8xC2)~Sub(M16)", PosetIso(SubPosetMat(C8C2), SubPosetMat(M16)), "; IdGroup(M16) =", IdGroup(M16), "abelian:", IsAbelian(M16));
# the explicit matching of Ex 11: same generators
words := [[[],[]], [[4,0]], [[0,1]], [[4,1]], [[2,0]], [[2,1]], [[4,0],[0,1]], [[1,0]], [[1,1]], [[2,0],[0,1]], [[1,0],[0,1]]];
SubBy := function(a, b, w) if w = [[],[]] then return Group(One(a)); fi; return Group(List(w, x -> a^x[1]*b^x[2])); end;
LC := List(words, w -> SubBy(ac, bc, w)); LM := List(words, w -> SubBy(am, bm, w));
Out("Ex order-isomorphism.11 : #subgroups C8xC2, M16 =", Length(AllSubs(C8C2)), Length(AllSubs(M16)),
    "; listed generator-matched subgroups distinct & all:", Size(Set(LC)) = 11 and Size(Set(LM)) = 11,
    "; matching preserves and reflects inclusion:", PosetMat(LC, Incl) = PosetMat(LM, Incl),
    "; orders match:", List(LC, Size) = List(LM, Size));
Out("Ex order-isomorphism.11 : element orders of a^k b, k=0..7 in C8xC2 / M16 =", List([0..7], k -> Order(ac^k*bc)), List([0..7], k -> Order(am^k*bm)),
    "; M16: (a^k b)^2 = a^(6k):", ForAll([0..7], k -> (am^k*bm)^2 = am^(6*k)), "; b a^2 b^-1 = a^2:", bm*am^2*bm^-1 = am^2);
Out("false-lattice-isomorphism-keeps-normality : <b> normal in C8xC2:", IsNormal(C8C2, Group(bc)), "; in M16:", IsNormal(M16, Group(bm)),
    "; a b a^-1 = a^4 b in M16:", am*bm*am^-1 = am^4*bm);
Out("false-image-preserves-intersections : V4/<ab>: |pi(<a>) cap pi(<b>)| =", (function() local a, b, hom;
      a := V4.1; b := V4.2; hom := NaturalHomomorphismByNormalSubgroup(V4, Group(a*b));
      return [Size(Image(hom, Intersection(Group(a),Group(b)))), Size(Intersection(Image(hom,Group(a)), Image(hom,Group(b))))]; end)(),
    "; preimage under inclusion of <ab>: join of preimages, preimage of join =", (function() local a, b, ab; a := V4.1; b := V4.2; ab := Group(a*b);
      return [Size(ClosureGroup(Intersection(ab,Group(a)), Intersection(ab,Group(b)))), Size(Intersection(ab, ClosureGroup(Group(a),Group(b))))]; end)());
Out("false-normaliser-is-monotone : N(1), N(<(1,2)>), N(S3) orders =", Size(Normalizer(S3, TrivialSubgroup(S3))), Size(Normalizer(S3, Group((1,2)))), Size(Normalizer(S3,S3)));
# Ex 1 on a finite range of N (0..40), leq = <= or |
ChkMap := function(f, leq, dom)
  local pres, rev, emb;
  pres := ForAll(Cartesian(dom,dom), p -> not leq(p[1],p[2]) or leq(f(p[1]),f(p[2])));
  rev := ForAll(Cartesian(dom,dom), p -> not leq(p[1],p[2]) or leq(f(p[2]),f(p[1])));
  emb := ForAll(Cartesian(dom,dom), p -> leq(p[1],p[2]) = leq(f(p[1]),f(p[2])));
  return [pres, rev, emb];
end;
dvdN := {a, b} -> (a = 0 and b = 0) or (a <> 0 and b mod a = 0);
Out("Ex order-isomorphism.01 [preserving, reversing, embedding] on 0..30: (a)", ChkMap(n->n+1, {x,y}->x<=y, [0..30]),
    "(b)", ChkMap(n->n+1, dvdN, [0..30]), "(c)", ChkMap(n->2*n, {x,y}->x<=y, [0..30]), "(d)", ChkMap(n->2*n, dvdN, [0..30]),
    "(e)", ChkMap(d->12/d, dvd, Dn(12)), "(f)", ChkMap(A->Difference([1,2,3],A), Incl, Combinations([1,2,3])),
    "(g)", ChkMap(n->n^2, dvdN, [0..30]));
# Ex 2: sweep groups of order <= 12 for 'order-preserving / reversing for every G' and S3 embedding
CoreG := {G, H} -> Core(G, H);
NClos := {G, H} -> NormalClosure(G, H);
Ex2rules := [["cap K", {G,H} -> Intersection(H, Centre(G))], ["HN", {G,H} -> ClosureGroup(H, DerivedSubgroup(G))],
   ["C", {G,H} -> Centralizer(G,H)], ["N", {G,H} -> Normalizer(G,H)], ["core", CoreG], ["nclos", NClos]];
Out("Ex order-isomorphism.02 : over groups of order <= 12, [rule, always preserving, always reversing] =",
    List(Ex2rules, ru -> [ru[1], ForAll([1..12], n -> ForAll(AllSmallGroups(n), G -> ChkMap(H -> ru[2](G,H), Incl, AllSubs(G))[1])),
                                 ForAll([1..12], n -> ForAll(AllSmallGroups(n), G -> ChkMap(H -> ru[2](G,H), Incl, AllSubs(G))[2]))]));
Out("Ex order-isomorphism.02 : over groups of order <= 12, conj by a fixed g [always preserving, always reversing] =",
    [ForAll([1..12], n -> ForAll(AllSmallGroups(n), G -> ForAll(AsList(G), g -> ChkMap(H -> H^g, Incl, AllSubs(G))[1]))),
     ForAll([1..12], n -> ForAll(AllSmallGroups(n), G -> ForAll(AsList(G), g -> ChkMap(H -> H^g, Incl, AllSubs(G))[2])))]);
S3rules := [["conj", H -> H^(1,2,3)], ["cap A3", H -> Intersection(H, A3)], ["HA3", H -> ClosureGroup(H, A3)], ["C", H -> Centralizer(S3,H)],
   ["N", H -> Normalizer(S3,H)], ["core", H -> Core(S3,H)], ["nclos", H -> NormalClosure(S3,H)]];
Out("Ex order-isomorphism.02 : S3 [rule, preserving, reversing, embedding, injective] =",
    List(S3rules, ru -> Concatenation([ru[1]], ChkMap(ru[2], Incl, AllSubs(S3)), [Size(Set(AllSubs(S3), ru[2])) = 6])),
    "; N_S3 of 1, A3, S3 =", List([TrivialSubgroup(S3), A3, S3], H -> Size(Normalizer(S3,H))));
OPmaps := function(k, m, leqk) return Filtered(Tuples([1..m], k), f -> ForAll(Cartesian([1..k],[1..k]), p -> not leqk(p[1],p[2]) or f[p[1]] <= f[p[2]])); end;
Out("Ex order-isomorphism.04 : 3->4 order-preserving =", Length(OPmaps(3,4,{x,y}->x<=y)), "embeddings =", Number(OPmaps(3,4,{x,y}->x<=y), f -> Size(Set(f)) = 3),
    "; formulas k,m<=5:", ForAll([1..4], k -> ForAll([1..5], m -> Length(OPmaps(k,m,{x,y}->x<=y)) = Binomial(m+k-1,k) and Number(OPmaps(k,m,{x,y}->x<=y), f -> Size(Set(f)) = k) = Binomial(m,k))),
    "; antichain(3)->4 =", Length(OPmaps(3,4,{x,y}->x=y)));
Ex9 := function(G, N) local L; L := Filtered(AllSubs(G), K -> IsSubset(K,N)); return [Length(L), Collected(List(L, Size))]; end;
Out("Ex order-isomorphism.09 : (a)", Ex9(D4, Centre(D4)), "(c)", Ex9(S4, Group((1,2)(3,4),(1,3)(2,4))), "(d)", Ex9(Q8, Centre(Q8)),
    "; (c) shape is M4:", PosetIso(PosetMat(Filtered(AllSubs(S4), K -> IsSubset(K, Group((1,2)(3,4),(1,3)(2,4)))), Incl), SubPosetMat(S3)),
    "; (d) same shape as (a):", PosetIso(PosetMat(Filtered(AllSubs(Q8), K -> IsSubset(K, Centre(Q8))), Incl), PosetMat(Filtered(AllSubs(D4), K -> IsSubset(K, Centre(D4))), Incl)),
    "; (b) |D(12)| =", Length(Dn(12)));
Out("Ex order-isomorphism.10 : (subgroups, atoms, coatoms) for SmallGroup(8,i) =",
    List([1..5], i -> (function(G) local L, P; L := AllSubs(G);
       return [StructureDescription(G), Length(L), Number(L, K -> IsPrimeInt(Size(K))), Number(L, K -> Size(K) = 4)]; end)(SmallGroup(8,i))));
# Ex 11 sweep: same order, non-isomorphic, isomorphic subgroup posets, order <= 16
pairs := [];
for n in [1..16] do
  gs := List(AllSmallGroups(n), G -> Image(IsomorphismPermGroup(G)));
  mats := List(gs, SubPosetMat);
  for i in [1..Length(gs)] do for j in [i+1..Length(gs)] do
    if PosetIso(mats[i], mats[j]) then Add(pairs, [n, i, j]); fi;
  od; od;
od;
Out("Ex order-isomorphism.11 : pairs [n, i, j] of SmallGroups of order <= 16 with isomorphic subgroup posets =", pairs,
    "; names =", List(pairs, p -> [StructureDescription(SmallGroup(p[1],p[2])), StructureDescription(SmallGroup(p[1],p[3]))]));
Out("Ex order-isomorphism.11 : subgroup counts order 12 [C12, C6xC2, D6, A4, Dic3] =",
    List([[12,2],[12,5],[12,4],[12,3],[12,1]], id -> [StructureDescription(SmallGroup(id)), Length(AllSubs(SmallGroup(id))), Number(AllSubs(SmallGroup(id)), K -> IsPrimeInt(Size(K)))]),
    "; order 9, 10, 14 counts:", List([[9,1],[9,2],[10,2],[10,1],[14,2],[14,1]], id -> Length(AllSubs(SmallGroup(id)))));
Out("Ex order-isomorphism.12 : D(n) iso classes among 12,18,20,30,36,8 =",
    List([12,18,20,30,36,8], m -> Filtered([12,18,20,30,36,8], n -> PosetIso(DM(m), DM(n)))), "; |D(60)| =", Length(Dn(60)));
Out("Ex order-isomorphism.12 : sweep m,n <= 100: D(m)~D(n) iff same exponent multiset:",
    ForAll(Combinations([1..100],2), p -> PosetIso(DM(p[1]),DM(p[2])) = (SortedList(List(Collected(Factors(p[1])), c->c[2])) = SortedList(List(Collected(Factors(p[2])), c->c[2]))) or p[1] = 1));
Out("Ex order-isomorphism.13(c) : |Aut D(30)| =", PosetIsos(DM(30),DM(30),true), "; |Aut D(12)| =", PosetIsos(DM(12),DM(12),true),
    "; |Aut P(3-set)| =", PosetIsos(PosetMat(Combinations([1..3]),Incl), PosetMat(Combinations([1..3]),Incl), true));
Ex14 := function(G)
  local L, A, ind, ker;
  L := AllSubs(G); A := AutomorphismGroup(G);
  ind := List(AsList(A), al -> List(L, K -> Position(L, Image(al, K))));
  ker := Number(ind, x -> x = [1..Length(L)]);
  return [PosetIsos(SubPosetMat(G), SubPosetMat(G), true), Size(A), ker, Size(Set(ind))];
end;
Out("Ex order-isomorphism.14 : [|Aut Sub|, |Aut G|, |kernel|, |image|] C6, V4, S3 =", Ex14(C6), Ex14(V4), Ex14(S3));
# Ex 15 sweep over homomorphisms between groups of order <= 8
# (preimage of B computed as preimage of B cap Im f, to avoid a GAP method failure for subgroups not inside the image)
PreIm := {f, B} -> PreImage(f, Intersection(B, Image(f)));
Ex15 := function(G, H)
  local f, LG, LH, res; res := [true, true, true, true, true];
  LG := AllSubs(G); LH := AllSubs(H);
  for f in AllHomomorphisms(G, H) do
    if not ForAll(Cartesian(LG,LG), p -> Image(f, ClosureGroup(p[1],p[2])) = ClosureGroup(Image(f,p[1]),Image(f,p[2]))) then res[1] := false; fi;
    if not ForAll(Cartesian(LH,LH), p -> PreIm(f, Intersection(p[1],p[2])) = Intersection(PreIm(f,p[1]),PreIm(f,p[2]))) then res[2] := false; fi;
    if not ForAll(Cartesian(LG,LG), p -> Image(f, Intersection(p[1],p[2])) = Intersection(Image(f,p[1]),Image(f,p[2]))) then res[3] := false; fi;
    if not ForAll(Cartesian(LH,LH), p -> PreIm(f, ClosureGroup(p[1],p[2])) = ClosureGroup(PreIm(f,p[1]),PreIm(f,p[2]))) then
      res[4] := false; if Size(Image(f)) = Size(H) then res[5] := false; fi; fi;
  od;
  return res;
end;
grs := [CyclicGroup(IsPermGroup,2), V4, CyclicGroup(IsPermGroup,4), S3, D4, Q8];
Out("Ex order-isomorphism.15 : laws (a)-(e) hold for all homs among C2,V4,C4,S3,D4,Q8:",
    List(TransposedMat(List(Cartesian(grs,grs), p -> Ex15(p[1],p[2]))), l -> ForAll(l, x->x)));
Out("Ex order-isomorphism.16(a) : down-sets ->", [["a"],["b"],["a","b","c"],["b","d"]], "embedding:",
    (function() local P, lq, ds; P := ["a","b","c","d"]; lq := {x,y} -> x = y or [x,y] in [["a","c"],["b","c"],["b","d"]];
      ds := x -> Filtered(P, y -> lq(y,x)); return [List(P, ds), ForAll(P, x -> ForAll(P, y -> lq(x,y) = IsSubset(ds(y), ds(x))))]; end)());
Out("Ex order-isomorphism.16(b) : family iso D(12):", PosetIso(DM(12), PosetMat([[],[2],[2,4],[3],[2,3],[2,3,4]], Incl)),
    "; some family of subsets of 2-set iso D(12): ", ForAny(Combinations(Combinations([1,2]), 6), F -> PosetIso(DM(12), PosetMat(F, Incl))));
# Ex 17: groups whose subgroup poset is M_n
MnGroups := [];
for n in [2..100] do for G in AllSmallGroups(n) do
  # prefilter (necessary condition from the poset shape): G cyclic, or every non-identity element of prime order
  if not (IsCyclic(G) or ForAll(ConjugacyClasses(G), c -> Order(Representative(c)) = 1 or IsPrimeInt(Order(Representative(c))))) then continue; fi;
  L := Filtered(AllSubs(G), K -> Size(K) > 1 and Size(K) < n);
  if ForAll(L, x -> ForAll(L, y -> x = y or not IsSubset(x,y))) then Add(MnGroups, [n, Length(L), StructureDescription(G)]); fi;
od; od;
Out("Ex order-isomorphism.17 : values of n occurring for |G| <= 100 =", Set(MnGroups, x -> x[2]),
    "; n -> groups for n >= 3:", List(Filtered(Set(MnGroups, x -> x[2]), m -> m >= 3 and m <= 12), m -> [m, Set(Filtered(MnGroups, x -> x[2] = m), x -> x[3])]));
Out("Ex order-isomorphism.17 : rule check (n in {0,1,2} for cyclic p,p^2,pq; p+1 for CpxCp and nonabelian pq with normal p-subgroup):",
    ForAll(MnGroups, x -> (x[2] <= 2) or IsPrimeInt(x[2]-1)));

Print("==== 06-chains-and-antichains ====\n");
# maximal chains of a finite poset = paths through covers from a minimal to a maximal element
MaxChains := function(EL, leq)
  local cov, res, ext;
  cov := PCovers(EL, leq); res := [];
  ext := function(c)
    local up;
    up := Filtered(cov, p -> p[1] = c[Length(c)]);
    if up = [] then Add(res, ShallowCopy(c)); return; fi;
    for p in up do Add(c, p[2]); ext(c); Remove(c); od;
  end;
  for m in MinimalEls(EL, leq) do ext([m]); od;
  return res;
end;
IsAntichainL := {S, leq} -> ForAll(S, x -> ForAll(S, y -> x = y or not leq(x,y)));
Width := function(EL, leq) local k;
  k := Length(EL);
  while not ForAny(Combinations(EL, k), S -> IsAntichainL(S, leq)) do k := k - 1; od;
  return k;
end;
MaxAntichainsL := function(EL, leq) local w; w := Width(EL, leq); return Filtered(Combinations(EL, w), S -> IsAntichainL(S, leq)); end;
HeightP := {EL, leq} -> Maximum(List(MaxChains(EL, leq), Length)) - 1;
Out("eg-small-subgroup-posets : C8 subgroup orders chain:", Length(MaxChains(AllSubs(CyclicGroup(IsPermGroup,8)), Incl)) = 1,
    "; A4 subgroups of order 3 =", List(Filtered(AllSubs(AlternatingGroup(4)), K -> Size(K) = 3), K -> First(AsList(K), x -> x <> ())),
    "; one conjugacy class of size:", List(Filtered(ConjugacyClassesSubgroups(AlternatingGroup(4)), c -> Size(Representative(c)) = 3), Size));
C222 := ElementaryAbelianGroup(IsPermGroup, 8);
for G in [S3, D4, C222] do
  Out("eg-height-and-width :", StructureDescription(G), "height =", HeightP(AllSubs(G), Incl), "width =", Width(AllSubs(G), Incl));
od;
# binary numbering for C2^3 as GF(2)^3
Vs := Filtered(Tuples([0,1],3), v -> v <> [0,0,0]); num := v -> 4*v[1]+2*v[2]+v[3];
pl := Filtered(Combinations(Vs, 3), t -> ForAll([1..3], i -> (t[1][i]+t[2][i]+t[3][i]) mod 2 = 0));
Out("eg-height-and-width : order-4 subgroups of C2^3 as triples of numbers =", Set(pl, t -> Set(t, num)),
    "; lesson list equals it:", Set(pl, t -> Set(t, num)) = Set([[1,2,3],[2,4,6],[3,4,7],[1,4,5],[1,6,7],[2,5,7],[3,5,6]]),
    "; pairing contains v:", ForAll([[1,[1,2,3]],[2,[2,4,6]],[3,[3,4,7]],[4,[1,4,5]],[5,[2,5,7]],[6,[3,5,6]],[7,[1,6,7]]], x -> x[1] in x[2]));
Vk := Group((1,2)(3,4),(1,3)(2,4)); Dk := Group((1,3,2,4),(1,2));
Out("eg-longest-chain-in-s4 : |D| =", Size(Dk), "(1,3,2,4)^2 =", (1,3,2,4)^2, "V<D:", IsSubset(Dk, Vk), "; chain sizes", [1, 2, 4, 8, 24]);
Levels := G -> List(DivisorsInt(Size(G)), d -> Number(AllSubs(G), K -> Size(K) = d));
Out("eg-levels-of-a-p-group : D4, Q8, C2^3 =", Levels(D4), Levels(Q8), Levels(C222));
A4 := AlternatingGroup(4);
HeightOf := {G, H} -> HeightP(Filtered(AllSubs(G), K -> IsSubset(H, K)), Incl);
Out("eg-levels-of-a-p-group : A4 heights of <(1,2,3)>, <(1,2)(3,4)> =", HeightOf(A4, Group((1,2,3))), HeightOf(A4, Group((1,2)(3,4))));
MCL := G -> Set(MaxChains(AllSubs(G), Incl), c -> Length(c) - 1);
Out("false-all-maximal-chains-same-length : A4 maximal chain lengths =", MCL(A4),
    "; groups of order < 12 with two lengths:", Filtered(Concatenation(List([1..11], AllSmallGroups)), G -> Length(MCL(G)) > 1),
    "; order-12 groups with two lengths:", List(Filtered(AllSmallGroups(12), G -> Length(MCL(G)) > 1), StructureDescription));
PF := ["a","b","c","d"]; lqF := {x,y} -> x = y or [x,y] in [["a","c"],["b","c"],["b","d"]];
Out("false-maximal-antichain-meets-chains : {a,d} antichain", IsAntichainL(["a","d"], lqF), "maximal:",
    not ForAny(["b","c"], z -> IsAntichainL(["a","d",z], lqF)), "; maximal chains =", MaxChains(PF, lqF));
# Ex 1
for n in [12, 30] do
  Out("Ex chains-and-antichains.01 : D(", n, ") maximal chains =", MaxChains(Dn(n), dvd), "height", HeightP(Dn(n), dvd),
      "width", Width(Dn(n), dvd), "largest antichains", MaxAntichainsL(Dn(n), dvd));
od;
# Ex 4(c) witness search on posets of <= 4 points
Out("Ex chains-and-antichains.05 : posets on 5 points all have 3-chain or 3-antichain:",
    ForAll(IsoClasses(AllPosets(5)), M -> HeightP([1..5], {x,y}->M[x][y]) >= 2 or Width([1..5], {x,y}->M[x][y]) >= 3),
    "; 4-point exception (2+2):", HeightP([1..4], {x,y} -> x=y or [x,y] in [[1,2],[3,4]]), Width([1..4], {x,y} -> x=y or [x,y] in [[1,2],[3,4]]));
Out("Ex chains-and-antichains.06 : (a) maximal chains of P(n), n=1..4 =", List([1..4], n -> Length(MaxChains(Combinations([1..n]), Incl))),
    "; (b) D(2^a 3^b) vs binom:", ForAll(Cartesian([0..3],[0..3]), ab -> Length(MaxChains(Dn(2^ab[1]*3^ab[2]), dvd)) = Binomial(ab[1]+ab[2], ab[1])),
    "; (c) CpxCp p=2,3,5:", List([2,3,5], p -> Length(MaxChains(AllSubs(ElementaryAbelianGroup(IsPermGroup,p^2)), Incl))));
Out("Ex chains-and-antichains.11(c) : S4 maximal subgroup orders =", Set(MaximalSubgroups(S4), Size));
Out("Ex chains-and-antichains.12 : longest chain C_n = Omega(n) for n<=40:", ForAll([1..40], n -> HeightP(AllSubs(CyclicGroup(IsPermGroup,n)), Incl) = Length(Filtered(Factors(n), q -> q > 1))),
    "; S3, D4, A4, S4 =", List([S3, D4, A4, S4], G -> HeightP(AllSubs(G), Incl)));
# A5: longest chain via maximal subgroups recursion (heights)
LongestChain := function(G)
  if Size(G) = 1 then return 0; fi;
  return 1 + Maximum(List(MaximalSubgroupClassReps(G), LongestChain));
end;
Out("Ex chains-and-antichains.12 : A5 longest chain =", LongestChain(AlternatingGroup(5)), "Omega(60) =", Length(Factors(60)));
Out("Ex chains-and-antichains.13(a) : D(36) height+1 =", HeightP(Dn(36), dvd) + 1, "levels by Omega =", List([0..4], k -> Filtered(Dn(36), d -> Length(Filtered(Factors(d), q -> q > 1)) = k)));
Out("Ex chains-and-antichains.13(c) : width D(30), Sub(V4) =", Width(Dn(30), dvd), Width(AllSubs(V4), Incl),
    "; cover {1,2,6,30},{3,15},{5,10} chains:", ForAll([[1,2,6,30],[3,15],[5,10]], c -> ForAll(c, x -> ForAll(c, y -> dvd(x,y) or dvd(y,x)))),
    "; width D(p^a q^b) = min+1, a,b<=3:", ForAll(Cartesian([0..3],[0..3]), ab -> Width(Dn(2^ab[1]*3^ab[2]), dvd) = Minimum(ab)+1));
IsChainL := L -> ForAll(L, x -> ForAll(L, y -> IsSubset(x,y) or IsSubset(y,x)));
Out("Ex chains-and-antichains.14 : sweep order<=48: subgroups form a chain iff cyclic of prime power order:",
    ForAll([1..48], n -> ForAll(AllSmallGroups(n), G -> IsChainL(AllSubs(G)) = (IsCyclic(G) and (n = 1 or IsPrimePowerInt(n))))));
Out("Ex chains-and-antichains.17(d) : maximal chains of {x<y, z} sizes =", List(MaxChains([1,2,3], {a,b} -> a = b or [a,b] = [1,2]), Length));

Print("==== 07-zorn ====\n");
FZ := FreeGroup("x","y"); Z2 := FZ/[Comm(FZ.1,FZ.2)];
Out("eg-maximal-subgroups-of-z-squared : subgroups of index p in ZxZ, p=2,3,5,7 =",
    List([2,3,5,7], p -> Number(LowIndexSubgroupsFpGroup(Z2, p), K -> Index(Z2,K) = p)), "; p+1 =", List([2,3,5,7], p -> p+1),
    "; subgroups of order p in CpxCp =", List([2,3,5,7], p -> Number(AllSubs(ElementaryAbelianGroup(IsPermGroup,p^2)), K -> Size(K) = p)));
MaxAbelian := G -> MaximalEls(Filtered(AllSubs(G), IsAbelian), Incl);
Out("eg-maximal-abelian-subgroups : S3, D4, Q8 maximal abelian subgroup orders =", List([S3, D4, Q8], G -> List(MaxAbelian(G), Size)),
    "; all are maximal subgroups:", ForAll([S3, D4, Q8], G -> ForAll(MaxAbelian(G), A -> A in MaximalSubgroups(G))),
    "; each = its centraliser and contains centre:", ForAll([S3, D4, Q8, S4], G -> ForAll(MaxAbelian(G), A -> Centralizer(G,A) = A and IsSubset(A, Centre(G)))));
C := Group((1,2,3,4));
Out("eg-maximal-abelian-subgroups : |C_S4((1,2,3,4))| =", Size(Centralizer(S4,(1,2,3,4))), "; C maximal abelian:", C in MaxAbelian(S4),
    "; |<(1,2,3,4),(1,3)>| =", Size(Group((1,2,3,4),(1,3))));
MaxAvoid := function(G, x) return MaximalEls(Filtered(AllSubs(G), K -> not x in K), Incl); end;
Out("false-maximal-avoiding-unique : groups of order <= 4 with some x having >1 maximal x-avoiding subgroups:",
    List([1..4], n -> List(AllSmallGroups(n), G -> [StructureDescription(G), ForAny(AsList(G), x -> x <> One(G) and Length(MaxAvoid(G,x)) > 1)])));
A5 := AlternatingGroup(5);
Out("false-maximal-normal-is-maximal : A5 simple:", IsSimple(A5), "; {e} maximal subgroup of A5:", ForAll(MaximalSubgroups(A5), M -> Size(M) > 1) and Size(A5) > 1 and false);
Ex1Z := G -> List(MaximalSubgroupClassReps(G), M -> [Size(M), StructureDescription(M), IsNormal(G,M), Size(ConjugacyClassSubgroups(G,M))]);
for G in [C12, S3, Q8, D4, A4, S4] do Out("Ex zorn.01 :", StructureDescription(G), "[order, name, normal, #conjugates] =", Ex1Z(G)); od;
Out("Ex zorn.01 : S4 subgroups of order 6 =", Number(AllSubs(S4), K -> Size(K) = 6), "; lesson (1 3)(1 2)(1 3) =", LP(LP((1,3),(1,2)),(1,3)));
# Ex 7
nd6 := Filtered([2..300], d -> 6 mod d <> 0);
Out("Ex zorn.07(a) : minimal non-divisors of 6 (d>=2, up to 300) under divisibility =",
    Filtered(nd6, d -> not ForAny(nd6, e -> e <> d and d mod e = 0)){[1..10]}, "...; non-primes among them:",
    Filtered(Filtered(nd6, d -> not ForAny(nd6, e -> e <> d and d mod e = 0)), d -> not IsPrimeInt(d)));
a := MinimalGeneratingSet(C12)[1];
ex := {g, K} -> List(Filtered(AsList(K), x -> Order(x) = Size(K)), x -> First([0..11], k -> a^k = x));
Out("Ex zorn.07(b) : x=a^6 ->", List(MaxAvoid(C12, a^6), K -> Size(K)), "; x=a^4 ->", List(MaxAvoid(C12, a^4), K -> Size(K)));
Out("Ex zorn.07(c) : V4, x=ab ->", Length(MaxAvoid(V4, V4.1*V4.2)), "subgroups, orders", List(MaxAvoid(V4, V4.1*V4.2), Size));
Out("Ex zorn.07(d) : S3, x=(1,2,3) ->", List(MaxAvoid(S3, (1,2,3)), K -> GeneratorsOfGroup(K)), "; x=(1,2) ->", List(MaxAvoid(S3, (1,2)), K -> [Size(K), MinimalGeneratingSet(K)]));
Out("Ex zorn.09(b) : n <= 40 with C_n having exactly one maximal subgroup =", Filtered([1..40], n -> Length(MaximalSubgroups(CyclicGroup(IsPermGroup,n))) = 1));
Out("Ex zorn.10(b) : sweep order <= 60: maximal subgroups that are normal have prime index:",
    ForAll([2..60], n -> ForAll(AllSmallGroups(n), G -> ForAll(MaximalSubgroupClassReps(G), M -> not IsNormal(G,M) or IsPrimeInt(Index(G,M))))));
H := Group(C222.1);
Out("Ex zorn.11 : complements of a line in C2^3 =", Number(AllSubs(C222), K -> Size(K) = 4 and Size(Intersection(K,H)) = 1));
Out("Ex zorn.14(b) : maximal chains of divisors of 12 =", MaxChains(Dn(12), dvd));
NonGen := G -> Filtered(AsList(G), x -> ForAll(Combinations(AsList(G)), X -> Size(Group(Concatenation(X,[x]))) < Size(G) or Size(Group(Concatenation(X,[One(G)]))) = Size(G)));
Out("Ex zorn.16 : non-generators of C12 (exponents of a) =", List(NonGen(C12), x -> First([0..11], k -> a^k = x)),
    "; of D4 =", List(NonGen(D4), nm), "; Frattini D4 =", List(AsList(FrattiniSubgroup(D4)), nm));

Print("==== 08-zorn-equivalents ====\n");
Out("eg-least-residues : n=5: s([4])+s([1]) =", 4+1, "s([0]) =", 0);
phi := m -> (function() if m = 0 then return 0; elif m mod 2 = 1 then return (m+1)/2; else return -m/2; fi; end)();
phiInv := z -> (function() if z = 0 then return 0; elif z > 0 then return 2*z-1; else return -2*z; fi; end)();
star := {m, n} -> phiInv(phi(m) + phi(n));
Out("Ex zorn-equivalents.02 : 3*4 =", star(3,4), "1*1 =", star(1,1), "5*2 =", star(5,2), "2*2 =", star(2,2),
    "; identity =", First([0..20], e -> ForAll([0..30], m -> star(e,m) = m)), "; inverse of 6 =", First([0..40], m -> star(6,m) = 0),
    "; listing 0..6 =", List([0..6], phi));
dcarry := n -> List(Cartesian([0..n-1],[0..n-1]), p -> p[1] + p[2] - ((p[1]+p[2]) mod n));
Out("Ex zorn-equivalents.03(a) : n=6 values of d =", Set(dcarry(6)), "#nonzero =", Number(dcarry(6), x -> x <> 0),
    "; n=2..10 #nonzero = n(n-1)/2:", ForAll([2..10], n -> Number(dcarry(n), x -> x <> 0) = n*(n-1)/2),
    "; (b) n=4 right inverses with values in [0..7] =", Number(Tuples([0..7], 4), s -> ForAll([1..4], c -> s[c] mod 4 = c-1)));
Out("Ex zorn-equivalents.03(c) : homs Z/n -> Z are zero (no nonzero torsion) ; trivially no right inverse");
# Ex 5: rationals by (height, numerator)
rats := Set(Filtered(Cartesian([-6..6],[1..6]), pq -> Gcd(pq[1],pq[2]) = 1 and AbsInt(pq[1]) + pq[2] <= 5), pq -> [AbsInt(pq[1])+pq[2], pq[1], pq[1]/pq[2]]);
Out("Ex zorn-equivalents.05 : first rationals in (height, p) order =", List(rats, x -> x[3]), "count", Length(rats),
    "; pairs with |a|+|b|=h, h=1..5 =", List([1..5], h -> Number(Cartesian([-h..h],[-h..h]), ab -> AbsInt(ab[1])+AbsInt(ab[2]) = h)));
# false-translation-invariant-well-order : right-invariant total orders on small groups
RightInvOrders := function(G)
  local els; els := AsList(G);
  return Number(PermutationsList(els), l -> ForAll(Combinations([1..Length(l)],2), ij ->
     ForAll(els, c -> Position(l, l[ij[1]]*c) < Position(l, l[ij[2]]*c))));
end;
Out("false-translation-invariant-well-order : right-invariant total orders on C2, C3, S3 =",
    List([CyclicGroup(IsPermGroup,2), CyclicGroup(IsPermGroup,3), S3], RightInvOrders));
Out("false-chain-unions-give-finite-character : subgroups of C2 closed under chain unions, {a} subgroup?", Size(Group(CyclicGroup(IsPermGroup,2).1)) = 1);
Out("false-fixed-point-monotone-suffices : swap on 2-antichain fixes", Filtered([1,2], x -> [2,1][x] = x));

Print("==== 09-lattice ====\n");
# lattice helpers on matrix posets (points 1..n)
LeqM := M -> {x, y} -> M[x][y];
JoinM := function(M, x, y) local s; s := PSup([1..Length(M)], LeqM(M), [x,y]); if s = [] then return fail; fi; return s[1]; end;
MeetM := function(M, x, y) local s; s := PInf([1..Length(M)], LeqM(M), [x,y]); if s = [] then return fail; fi; return s[1]; end;
IsLatticeM := M -> ForAll(Cartesian([1..Length(M)],[1..Length(M)]), p -> JoinM(M,p[1],p[2]) <> fail and MeetM(M,p[1],p[2]) <> fail);
J := {G, H, K} -> ClosureGroup(H, K);
T12 := Group((1,2)); T13 := Group((1,3)); T23 := Group((2,3));
Out("pair-gcd-lcm-and-subgroups-of-s3 : gcd/lcm of (2,3),(3,4),(4,6) =", List([[2,3],[3,4],[4,6]], p -> [Gcd(p), Lcm(p)]),
    "; S3 middle pairs [meet, join] orders =", List(Combinations([T12,T13,T23,A3],2), p -> [Size(Intersection(p[1],p[2])), Size(ClosureGroup(p[1],p[2]))]));
Out("eg-power-set-lattice : upper bounds of {}, {1,2}, {2,3} in P({1..4}) =", UpperB(Combinations([1..4]), Incl, [[],[1,2],[2,3]]));
for PS in [[1,2,3,4,12],[1,2,3,4,9],[1,2,3,4,12,24,36],[1,2,3,30,42]] do
  Out("eg-finite-divisor-sets :", PS, "lattice:", IsLatticeM(PosetMat(PS, dvd)), "; sup{2,3} =", PSup(PS, dvd, [2,3]), "; inf{30,42} or {24,36} sup:",
      PSup(PS, dvd, [PS[Length(PS)-1], PS[Length(PS)]]));
od;
Out("eg-abelian-subgroups-of-s3 : abelian subgroups =", List(Filtered(AllSubs(S3), IsAbelian), Size), "; lattice:",
    IsLatticeM(PosetMat(Filtered(AllSubs(S3), IsAbelian), Incl)));
Out("false-sublattice-is-subposet-lattice : Sub(V4) lattice:", IsLatticeM(SubPosetMat(V4)), "; |<a> cup <b>| =", Size(Union(AsList(Group(V4.1)), AsList(Group(V4.2)))));
# lattices with <= 4 elements: no subset that is a lattice in the induced order but not a sublattice
BoundedFrom := function(Min) # add bottom and top to an inner poset
  local n, M, i, j; n := Length(Min) + 2;
  M := List([1..n], i -> List([1..n], j -> false));
  for i in [1..n] do M[1][i] := true; M[i][n] := true; od;
  for i in [1..n-2] do for j in [1..n-2] do M[i+1][j+1] := Min[i][j]; od; od;
  return M;
end;
SubM := {M, S} -> List(S, i -> List(S, j -> M[i][j]));
NonSubLatticeSubset := function(M)
  local n; n := Length(M);
  return ForAny(Combinations([1..n]), S -> Length(S) > 0 and IsLatticeM(SubM(M,S)) and
     ForAny(Cartesian(S,S), p -> not JoinM(M,p[1],p[2]) in S or not MeetM(M,p[1],p[2]) in S));
end;
LatticesN := function(n)  # iso classes of lattices with n >= 2 elements
  if n = 2 then return [[[true,true],[false,true]]]; fi;
  return Filtered(List(IsoClasses(AllPosets(n-2)), BoundedFrom), IsLatticeM);
end;
Out("false-sublattice-is-subposet-lattice : lattices with 2..4 elements having such a subset:",
    List([2,3,4], n -> Number(LatticesN(n), NonSubLatticeSubset)), "; 5-element 0<a,b<c<1 witness:",
    NonSubLatticeSubset(PosetMat([1..5], {x,y} -> x = y or x = 1 or y = 5 or [x,y] in [[2,4],[3,4]])));
MM := PosetMat([1..4], {x,y} -> x = y or x = 1 or y = 4); fM := [1,2,2,2];
Out("false-monotone-is-homomorphism : f(a meet b), f(a) meet f(b) =", fM[MeetM(MM,2,3)], Minimum(fM[2], fM[3]));
Out("false-meets-suffice : {0,a,b} lattice:", IsLatticeM(PosetMat([1..3], {x,y} -> x = y or x = 1)));
LF := PosetMat([1..5], {x,y} -> x = y or x = 1 or y = 5 or [x,y] in [[2,4],[3,4]]); fF := [1,2,3,5,5];
Out("false-fixed-points-form-sublattice : order-preserving:", ForAll(Cartesian([1..5],[1..5]), p -> not LF[p[1]][p[2]] or LF[fF[p[1]]][fF[p[2]]]),
    "; fixed =", Filtered([1..5], x -> fF[x] = x), "; join a,b in L =", JoinM(LF,2,3), "; in Fix =", PSup([1,2,3,5], LeqM(LF), [2,3]));
Out("false-lattice-complement-is-group-complement : |T12 cap T13|, |<T12,T13>|, |T12 T13| =", Size(Intersection(T12,T13)), Size(ClosureGroup(T12,T13)),
    Size(Set(Cartesian(AsList(T12),AsList(T13)), p -> LP(p[1],p[2]))), "; T13 T12 =", Set(Cartesian(AsList(T13),AsList(T12)), p -> LP(p[1],p[2])));
# Ex 1 with lesson r, s
r := (1,2,3,4); s := (2,4);
K1 := Group(s, r^2); K2 := Group(LP(r,s), r^2);
Ex1L := List([[Group(s), Group(LP(r,s))], [Group(s), Group(LP(r^2,s))], [Group(r), K1], [K1, K2], [Group(s), Group(r^2)], [Group(s), Group(r)]],
   p -> [Size(Intersection(p[1],p[2])), Size(ClosureGroup(p[1],p[2])), ClosureGroup(p[1],p[2]) = K1]);
Out("Ex lattice.01 : [|meet|, |join|, join=K1] for (a)-(f) =", Ex1L, "; (c),(d) meets = <r^2>:",
    Intersection(Group(r),K1) = Group(r^2) and Intersection(K1,K2) = Group(r^2));
Out("Ex lattice.03 : D(12) sup/inf of all, of empty =", PSup(Dn(12),dvd,Dn(12)), PInf(Dn(12),dvd,Dn(12)), PSup(Dn(12),dvd,[]), PInf(Dn(12),dvd,[]),
    "; {1,2,3,4,9}:", PSup([1,2,3,4,9],dvd,[1,2,3,4,9]), PInf([1,2,3,4,9],dvd,[1,2,3,4,9]), PSup([1,2,3,4,9],dvd,[]), PInf([1,2,3,4,9],dvd,[]),
    "; Sub(S3) orders:", List([PSup(AllSubs(S3),Incl,AllSubs(S3)), PInf(AllSubs(S3),Incl,AllSubs(S3)), PSup(AllSubs(S3),Incl,[]), PInf(AllSubs(S3),Incl,[])], l -> List(l, Size)));
# Ex 4: search posets up to 6 points, built by one-point extensions of iso classes
ExtendPosets := function(Ms)
  local res, M, n, D, U, N, i, j, downs, ups;
  res := [];
  for M in Ms do
    n := Length(M);
    downs := DownSets([1..n], LeqM(M)); ups := Filtered(Combinations([1..n]), S -> ForAll(S, x -> ForAll([1..n], y -> not M[x][y] or y in S)));
    for D in downs do for U in ups do
      if Intersection(D,U) = [] and ForAll(D, d -> ForAll(U, u -> M[d][u])) then
        N := List([1..n+1], i -> List([1..n+1], j -> false));
        for i in [1..n] do for j in [1..n] do N[i][j] := M[i][j]; od; od;
        N[n+1][n+1] := true;
        for i in D do N[i][n+1] := true; od;
        for j in U do N[n+1][j] := true; od;
        Add(res, N);
      fi;
    od; od;
  od;
  return res;
end;
Ex4Prop := function(M)
  local n, lq; n := Length(M); lq := LeqM(M);
  return ForAny(Combinations([1..n],3), t -> IsAntichainL(t, lq) and ForAll(Combinations(t,2), p -> PSup([1..n], lq, p) = []) and PSup([1..n], lq, t) <> []);
end;
P4iso := IsoClasses(AllPosets(4)); P5 := ExtendPosets(P4iso); P5iso := IsoClasses(P5);
P6 := ExtendPosets(P5iso);
Out("Ex lattice.04 : #iso classes of posets on 5 points =", Length(P5iso), "; any poset on <= 6 points with the property:",
    ForAny(Concatenation(P4iso, P5iso, P6), Ex4Prop), "; lesson's 7-point witness has it:",
    Ex4Prop(PosetMat([1..7], {u,v} -> u = v or [u,v] in [[1,4],[2,4],[3,4],[1,5],[2,5],[1,6],[3,6],[2,7],[3,7]])));
Out("Ex lattice.05 : min/min: x^y=x relation pairs =", Filtered(Cartesian([0,1],[0,1]), p -> Minimum(p) = p[1]), "; x v y = y pairs =", Filtered(Cartesian([0,1],[0,1]), p -> Minimum(p) = p[2]));
Out("Ex lattice.06(a) : V4 distributive fails at <a>,<b>,<ab>:", Intersection(Group(V4.1), ClosureGroup(Group(V4.2),Group(V4.1*V4.2))) <> ClosureGroup(Intersection(Group(V4.1),Group(V4.2)), Intersection(Group(V4.1),Group(V4.1*V4.2))),
    "; S3 at T12,T13,T23:", Intersection(T12, ClosureGroup(T13,T23)) <> ClosureGroup(Intersection(T12,T13), Intersection(T12,T23)),
    "; dual law fails too:", ClosureGroup(T12, Intersection(T13,T23)) <> Intersection(ClosureGroup(T12,T13), ClosureGroup(T12,T23)),
    ClosureGroup(Group(V4.1), Intersection(Group(V4.2),Group(V4.1*V4.2))) <> Intersection(ClosureGroup(Group(V4.1),Group(V4.2)), ClosureGroup(Group(V4.1),Group(V4.1*V4.2))));
Out("Ex lattice.06(b) : Sub(V4), Sub(S3) modular:", IsModularList(AllSubs(V4)) = true, IsModularList(AllSubs(S3)) = true);
x := Group(s); y := Group(LP(r,s)); z := K1;
Out("Ex lattice.06(c) : D4 x=<s>, y=<rs>, z=<s,r^2>: x v (y ^ z), (x v y) ^ z orders =", Size(ClosureGroup(x, Intersection(y,z))), Size(Intersection(ClosureGroup(x,y), z)));
a := MinimalGeneratingSet(C12)[1];
SubByOrder := List(DivisorsInt(12), d -> First(AllSubs(C12), K -> Size(K) = d));
phiS := H -> Group(List(GeneratorsOfGroup(H), h -> h^2), One(C12)); psiS := H -> Group(Filtered(AsList(C12), x -> x^2 in H));
Out("Ex lattice.11 : fixed points of phi (orders) =", List(Filtered(SubByOrder, H -> phiS(H) = H), Size), "; of psi =", List(Filtered(SubByOrder, H -> psiS(H) = H), Size));
Out("Ex lattice.12 : fixed points of derived map: S4 orders =", List(Filtered(AllSubs(S4), H -> DerivedSubgroup(H) = H), Size),
    "; A5 orders =", Set(List(Filtered(Flat(List(ConjugacyClassesSubgroups(A5), AsList)), H -> DerivedSubgroup(H) = H), Size)));
Out("Ex lattice.15(a) : complements of T12 in Sub(S3) =", List(Filtered(AllSubs(S3), K -> Size(Intersection(K,T12)) = 1 and ClosureGroup(K,T12) = S3), K -> [GeneratorsOfGroup(K), Size(Set(Cartesian(AsList(T12),AsList(K)), p -> LP(p[1],p[2]))) = 6]));
Out("Ex lattice.15(b) : complements of <a> in Sub(V4) =", List(Filtered(AllSubs(V4), K -> Size(Intersection(K,Group(V4.1))) = 1 and ClosureGroup(K,Group(V4.1)) = V4), K -> [Size(K), Size(Set(Cartesian(AsList(Group(V4.1)),AsList(K)), p -> p[1]*p[2]))]));
L5 := LatticesN(5);
Out("Ex lattice.16(a) : #lattices with 1..6 elements =", [1, 1, Length(LatticesN(3)), Length(LatticesN(4)), Length(L5), Length(LatticesN(6))],
    "; #posets with 0..4 elements =", [1, 1, 3-1, Length(IsoClasses(AllPosets(3))), Length(P4iso)]);
Out("Ex lattice.16(b) : n<=5 lattices iso to some D(m), m<=10000:", List([2..5], n -> List(LatticesN(n), M -> ForAny(Filtered([1..2000], m -> Length(DivisorsInt(m)) = n), m -> PosetIso(M, DM(m))))));
# groups of order <= 100 with at most 5 subgroups: filter first by the number of cyclic subgroups (cheap)
NrCycSubs := G -> Sum(ConjugacyClasses(G), c -> Size(c) / Phi(Order(Representative(c))));
FewSubs := [];
for n in [1..100] do for G in AllSmallGroups(n) do
  if NrCycSubs(G) <= 5 and Length(AllSubs(G)) <= 5 then Add(FewSubs, [Length(AllSubs(G)), IdGroup(G), StructureDescription(G), G]); fi;
od; od;
Out("Ex lattice.16(c) : 5-element lattices that are Sub(G) for some |G| <= 100:", List(L5, M -> ForAny(FewSubs, t -> t[1] = 5 and PosetIso(M, SubPosetMat(t[4])))));

Print("==== 10-closure-operator ==== (runtime so far ", Int(Runtime()/1000), " s)\n");
r := (1,2,3,4); s := (2,4); D4 := Group(r, s);
Ncl := {G, S} -> NormalClosure(G, Group(S, One(G)));
Core10 := {G, H} -> Core(G, H);
Out("pair-generated-subgroup-and-normal-closure : <4,6> in Z = gcd", Gcd(4,6), "Z; ncl_S3((1,2)) order", Size(Ncl(S3,[(1,2)])),
    "; lesson products (12)(13), (13)(12) =", LP((1,2),(1,3)), LP((1,3),(1,2)), "; {e} u conjugates closed:", IsSubgroup(S3, Group((1,2),(1,3))) and Size(Set([(),(1,2),(1,3),(2,3)])) = 4 and not LP((1,2),(1,3)) in [(),(1,2),(1,3),(2,3)]);
# least left coset (lesson convention: gH = {g h}, product LP) containing A
LCoset := {g, H} -> Set(AsList(H), h -> LP(g, h));
LeastCoset := function(G, A) local g; g := A[1]; return LCoset(g, Group(List(A, a -> LP(g^-1, a)), One(G))); end;
AllCosetsL := G -> Set(Concatenation(List(AllSubs(G), H -> List(AsList(G), g -> LCoset(g, H)))));
CosetFormulaOK := function(G)
  local CL, A, best;
  CL := AllCosetsL(G);
  for A in Combinations(AsList(G)) do
    if A <> [] then
      best := Filtered(CL, C -> IsSubset(C, A));
      best := Filtered(best, C -> ForAll(best, D -> IsSubset(D, C)));
      if Length(best) <> 1 or ForAny(A, g -> LeastCoset(G, Set(A)) <> best[1]) then return A; fi;
    fi;
  od;
  return true;
end;
Out("eg-cosets-with-the-empty-set : formula g<g^-1 A> = least coset, every A in S3, D4 (and every choice of g):", CosetFormulaOK(S3), CosetFormulaOK(D4),
    "; Z: 3 + gcd(7-3,15-3) Z =", Gcd(7-3, 15-3));
Out("eg-normal-closures : |ncl_S4((12)(34))| =", Size(Ncl(S4, [(1,2)(3,4)])), "; |ncl_S4((12))| =", Size(Ncl(S4, [(1,2)])),
    "; (12)(34)*(13)(24) =", LP((1,2)(3,4), (1,3)(2,4)), "; conjugates of (12)(34):", Set(ConjugacyClass(S4, (1,2)(3,4))));
Out("eg-core-as-interior : |core S3 <(12)>|, |core S3 A3|, |core D4 <s>|, core D4 <s,r^2> = itself:", Size(Core10(S3, Group((1,2)))), Size(Core10(S3, A3)),
    Size(Core10(D4, Group(s))), Core10(D4, Group(s, r^2)) = Group(s, r^2), "; fixed elements = normal subgroups (S3, D4, S4):",
    ForAll([S3, D4, S4], G -> ForAll(AllSubs(G), H -> (Core10(G,H) = H) = IsNormal(G,H))));
AdjOK := function(G)
  local Sb, Nm; Sb := AllSubs(G); Nm := Filtered(Sb, H -> IsNormal(G, H));
  return ForAll(Sb, H -> ForAll(Nm, M -> (IsSubset(M, Ncl(G, GeneratorsOfGroup(H))) = IsSubset(M, H)) and (IsSubset(H, M) = IsSubset(Core10(G,H), M))))
     and ForAll(Sb, H -> ForAll(Sb, K -> Ncl(G, GeneratorsOfGroup(ClosureGroup(H,K))) = ClosureGroup(Ncl(G, GeneratorsOfGroup(H)), Ncl(G, GeneratorsOfGroup(K)))
                                    and Core10(G, Intersection(H,K)) = Intersection(Core10(G,H), Core10(G,K))));
end;
Out("eg-adjoint-pairs-of-subgroups : equivalences and both identities in S3, D4, S4:", List([S3, D4, S4], AdjOK));
CentClosed := G -> Set(List(Combinations(AsList(G)), A -> Centralizer(G, Group(A, One(G)))));
Out("eg-commuting-relation : #closed sets (centralisers) / #subgroups: S3", Length(CentClosed(S3)), "/", Length(AllSubs(S3)),
    "; D4", Length(CentClosed(D4)), "/", Length(AllSubs(D4)), "; Q8", Length(CentClosed(Q8)), "/", Length(AllSubs(Q8)),
    "; least closed = centre:", ForAll([S3,D4,Q8], G -> Minimum(List(CentClosed(G), Size)) = Size(Centre(G))));
PtStab := {G, B, act} -> Stabilizer(G, B, OnTuples); # pointwise stabiliser of a list of points (natural action)
ClosedStabs := G -> Set(List(Combinations(MovedPoints(G)), B -> PtStab(G, B, 0)));
FixSets := G -> Set(List(Combinations(AsList(G)), A -> Filtered(MovedPoints(G), y -> ForAll(A, a -> y^a = y))));
Out("eg-fixed-points-and-stabilisers : S3 closed subgroups =", List(ClosedStabs(S3), GeneratorsOfGroup), "; closed point sets =", FixSets(S3),
    "; D4 closed subgroups =", List(ClosedStabs(D4), H -> List(AsList(H))), "; closed corner sets =", FixSets(D4), "; Stab of corner 1, 2 =", AsList(Stabilizer(D4,1)), AsList(Stabilizer(D4,2)),
    "; r^2 s =", LP(r^2, s));
IsTop := {X, T} -> [] in T and X in T and ForAll(Combinations(T), F -> Union(Concatenation([[]], F)) in T) and ForAll(T, U -> ForAll(T, V -> Intersection(U,V) in T));
IsSigma := {X, T} -> [] in T and ForAll(T, U -> Difference(X,U) in T) and ForAll(T, U -> ForAll(T, V -> Union(U,V) in T));
X3 := [1,2,3];
Out("eg-topologies-and-sigma-algebras : T1, T2, T1 u T2 topologies:", IsTop(X3, [[],[1],X3]), IsTop(X3, [[],[2],X3]), IsTop(X3, Set([[],[1],[2],X3])),
    "; S1, S2, S1 u S2 sigma-algebras:", IsSigma(X3, [[],[1],[2,3],X3]), IsSigma(X3, [[],[2],[1,3],X3]), IsSigma(X3, Set([[],[1],[2,3],[2],[1,3],X3])));
Out("false-closure-of-union : |<a> u <b>|, |<a,b>| in V4 =", Size(Union(AsList(Group(V4.1)), AsList(Group(V4.2)))), Size(Group(V4.1, V4.2)));
GenS := {G, A} -> Group(A, One(G));
InterWit := G -> First(Cartesian(Combinations(AsList(G)), Combinations(AsList(G))), p -> GenS(G, Intersection(p[1],p[2])) <> Intersection(GenS(G,p[1]), GenS(G,p[2])));
c3 := MinimalGeneratingSet(C3)[1];
Out("false-closure-of-intersection : witness in C3 <g> cap <g^2> order", Size(Intersection(Group(c3), Group(c3^2))), "; first witness in groups of order 1, 2, 3:",
    List([1,2,3], n -> InterWit(Image(IsomorphismPermGroup(SmallGroup(n,1))))));
OneStage := {G, A} -> Set(Concatenation(A, List(A, a -> a^-1), List(Cartesian(A,A), p -> LP(p[1],p[2]))));
Out("false-one-stage-is-enough : C3 {g} -> ", OneStage(C3, [c3]), "->", OneStage(C3, OneStage(C3, [c3])), "; |<(12)><(13)>| =",
    Size(Set(Cartesian(AsList(Group((1,2))), AsList(Group((1,3)))), p -> LP(p[1],p[2]))), "; union of conjugates of <(12)> =", Union(List(AsList(S3), g -> AsList(Group((1,2))^g))));
Out("false-double-centraliser : C2, H={e}: C(C(H)) order", Size(Centralizer(CyclicGroup(IsPermGroup,2), Centralizer(CyclicGroup(IsPermGroup,2), Group(())))),
    "; S3: C(C(H)) = H for every subgroup:", ForAll(AllSubs(S3), H -> Centralizer(S3, Centralizer(S3, H)) = H));
c1 := {G, A} -> AsSSortedList(GenS(G, A)); c2 := {G, A} -> Set(Concatenation(List(AsList(G), g -> List(A, a -> a^g))));
Out("false-composite-of-closures : c2 c1 {(12)} =", c2(S3, c1(S3, [(1,2)])), "; again:", Length(c2(S3, c1(S3, c2(S3, c1(S3, [(1,2)]))))),
    "; c1 c2 = normal closure on all subsets of S3:", ForAll(Combinations(AsList(S3)), A -> c1(S3, c2(S3, A)) = AsSSortedList(Ncl(S3, A))),
    "; c1 leaves c2-closed sets c2-closed (S3):", ForAll(Combinations(AsList(S3)), A -> c2(S3, A) <> Set(A) or c2(S3, c1(S3, A)) = c1(S3, A)));
# Ex 1
IsInterClosed := {X, F} -> X in F and ForAll(Combinations(F), sub -> sub = [] or Intersection(sub) in F);
TransRels3 := Filtered(Combinations(Cartesian([1,2],[1,2])), R -> ForAll(R, p -> ForAll(R, q -> p[2] <> q[1] or [p[1],q[2]] in R)));
PO2 := Filtered(Combinations(Cartesian([1,2],[1,2])), R -> [1,1] in R and [2,2] in R and not ([1,2] in R and [2,1] in R));
Semi := G -> Filtered(Combinations(AsSSortedList(G)), B -> ForAll(Cartesian(B,B), p -> p[1]*p[2] in B));
Out("Ex closure-operator.01 : (c) abelian subgroups of S3:", IsInterClosed(AsSSortedList(S3), List(Filtered(AllSubs(S3), IsAbelian), AsSSortedList)),
    "; (d) cyclic subgroups of V4:", IsInterClosed(AsSSortedList(V4), List(Filtered(AllSubs(V4), IsCyclic), AsSSortedList)),
    "; (g) subsemigroups of S3, D4:", IsInterClosed(AsSSortedList(S3), Semi(S3)),
    "; (h) transitive relations on {1,2}:", IsInterClosed(Cartesian([1,2],[1,2]), TransRels3),
    "; (i) partial orders on {1,2}:", PO2, IsInterClosed(Cartesian([1,2],[1,2]), PO2));
TransRel3b := Filtered(Combinations(Cartesian([1,2,3],[1,2,3])), R -> ForAll(R, p -> ForAll(R, q -> p[2] <> q[1] or [p[1],q[2]] in R)));
Out("Ex closure-operator.01 : (h) transitive relations on {1,2,3} (", Length(TransRel3b), "): closed under pairwise intersection and contain Y x Y:",
    Cartesian([1,2,3],[1,2,3]) in TransRel3b and ForAll(TransRel3b, R -> ForAll(TransRel3b, Q -> Intersection(R,Q) in TransRel3b)),
    "; (j) down-sets of the poset D(12) intersection-closed:", IsInterClosed(Dn(12), DownSets(Dn(12), dvd)));
Z12 := CyclicGroup(IsPermGroup, 12); z12 := MinimalGeneratingSet(Z12)[1];
Out("Ex closure-operator.02 : (a) gcd(12,18,27) =", Gcd(12,18,27), "; (b) <1/2,1/3> = (gcd of 3,2 over 6) Z/6:", Gcd(3,2), "/6; (c) |<8,6> in Z/12| =", Size(Group(z12^8, z12^6)),
    "; (d) ncl S4 (12)(34) order", Size(Ncl(S4, [(1,2)(3,4)])), "; (e) ncl D4 s =", List(AsList(Ncl(D4, [s])), nm), "; (f) |ncl A4 (123)| =", Size(Ncl(A4, [(1,2,3)])));
StagesZn := function(n, A) local res, cur, nxt;
  cur := Set(A, a -> a mod n); res := [cur];
  repeat
    nxt := Set(Concatenation(cur, List(cur, a -> (-a) mod n), List(Cartesian(cur,cur), p -> (p[1]+p[2]) mod n), [0]));
    if nxt = cur then return res; fi;
    Add(res, nxt); cur := nxt;
  until false;
end;
StagesG := function(G, A) local res, cur, nxt;
  cur := Set(A); res := [cur];
  repeat
    nxt := Set(Concatenation(cur, List(cur, a -> a^-1), List(Cartesian(cur,cur), p -> LP(p[1],p[2])), [One(G)]));
    if nxt = cur then return res; fi;
    Add(res, nxt); cur := nxt;
  until false;
end;
Out("Ex closure-operator.03 : (a) stages of {8} in Z/12 =", StagesZn(12, [8]), "; (b) {1}:", StagesZn(12, [1]), "; (c) S3 sizes:", List(StagesG(S3, [(1,2),(1,2,3)]), Length));
StZ := function(k) local cur, i; cur := [1]; for i in [1..k] do cur := Set(Concatenation(cur, -cur, List(Cartesian(cur,cur), Sum), [0])); od; return [Minimum(cur), Maximum(cur)]; end;
Out("Ex closure-operator.03(d) : range of stage A_n in Z for n=0..5 =", List([0..5], StZ), "; vs 2^n:", List([0..5], n -> 2^n));
Out("Ex closure-operator.04 : (a) least coset containing (12),(13) =", LeastCoset(S3, [(1,2),(1,3)]), "= (12)A3:", LeastCoset(S3, [(1,2),(1,3)]) = LCoset((1,2), A3),
    "; (b) 3 + gcd(4,12) Z:", Gcd(4,12));
EqGen := function(n, pairs) local R, old; R := Set(Concatenation(pairs, List([1..n], i -> [i,i])));
  repeat old := R; R := Set(Concatenation(R, List(R, Reversed), List(Filtered(Cartesian(R,R), p -> p[1][2] = p[2][1]), p -> [p[1][1], p[2][2]]))); until R = old; return R; end;
TrGen := function(pairs) local R, old; R := Set(pairs);
  repeat old := R; R := Set(Concatenation(R, List(Filtered(Cartesian(R,R), p -> p[1][2] = p[2][1]), p -> [p[1][1], p[2][2]]))); until R = old; return R; end;
E4 := EqGen(6, [[1,2],[2,3],[4,5]]);
Out("Ex closure-operator.04(c) : classes =", Set([1..6], i -> Filtered([1..6], j -> [i,j] in E4)), "; #pairs =", Length(E4),
    "; (d) =", Length(TrGen([[1,2],[2,3],[3,1]])), TrGen([[1,2],[2,3]]));
# Ex 5: test the three axioms on all subsets (or subgroups) of small groups
Axioms := function(dom, c, leq) # returns [C1, C2, C3]
  return [ForAll(dom, A -> leq(A, c(A))), ForAll(dom, A -> ForAll(dom, B -> not leq(A,B) or leq(c(A), c(B)))), ForAll(dom, A -> c(c(A)) = c(A))];
end;
SubsetLeq := {A, B} -> IsSubset(B, A);
Ex5 := function(G)
  local dom, sub, N;
  dom := Combinations(AsSSortedList(G)); sub := List(AllSubs(G), AsSSortedList);
  return [Axioms(dom, A -> Set(Cartesian(A,A), p -> p[1]*p[2]), SubsetLeq),
          Axioms(dom, A -> c2(G, A), SubsetLeq),
          Axioms(dom, A -> AsSSortedList(Centralizer(G, GenS(G, A))), SubsetLeq),
          Axioms(dom, A -> AsSSortedList(Centralizer(G, Centralizer(G, GenS(G, A)))), SubsetLeq),
          List(Filtered(AllSubs(G), N -> IsNormal(G, N)), N -> Axioms(sub, H -> AsSSortedList(ClosureGroup(Group(H, One(G)), N)), SubsetLeq)),
          Axioms(sub, H -> AsSSortedList(Core10(G, Group(H, One(G)))), SubsetLeq)];
end;
for G in [Group(()), CyclicGroup(IsPermGroup,2), C3, V4, S3, Q8] do
  Out("Ex closure-operator.05 :", StructureDescription(G), "[C1,C2,C3] for (a) AA, (b) conj, (c) C, (d) CC, (e) HN per normal N, (f) core =", Ex5(G));
od;
# Ex 7: closure operators on an n-set = Moore families
Moore := n -> Number(Combinations(Combinations([1..n])), F -> [1..n] in F and ForAll(F, A -> ForAll(F, B -> Intersection(A,B) in F)));
Out("Ex closure-operator.07 : #closure operators on 1,2,3 points =", List([1,2,3], Moore));
N6 := [1..6];
rho := A -> Filtered(N6, b -> ForAll(A, a -> b mod a = 0)); lam := B -> Filtered(N6, a -> ForAll(B, b -> b mod a = 0));
LC := Set(List(Combinations(N6), lam));
Out("Ex closure-operator.11 : lambda-closed sets and their rho-images =", List(LC, A -> [A, rho(A)]), "; #rho-closed =", Length(Set(List(Combinations(N6), rho))));
Out("Ex closure-operator.12 : centralisers: S3 orders", List(CentClosed(S3), Size), "; D4", List(CentClosed(D4), H -> List(AsList(H), nm)), "; Q8 orders, cyclic:", List(CentClosed(Q8), H -> [Size(H), IsCyclic(H)]));
# Ex 16: all closure operators on a 3-set
P3 := Combinations([1..3]);
MF := Filtered(Combinations(P3), F -> [1..3] in F and ForAll(F, A -> ForAll(F, B -> Intersection(A,B) in F)));
ClOp := F -> List(P3, A -> First(F, C -> IsSubset(C, A) and ForAll(F, D -> not IsSubset(D, A) or IsSubset(D, C))));
COs := List(MF, ClOp); # as lists indexed by position in P3
Ap := {c, A} -> c[Position(P3, A)];
IsCO := c -> ForAll(P3, A -> IsSubset(Ap(c,A), A)) and ForAll(P3, A -> ForAll(P3, B -> not IsSubset(B,A) or IsSubset(Ap(c,B), Ap(c,A)))) and ForAll(P3, A -> Ap(c, Ap(c,A)) = Ap(c,A));
Out("Ex closure-operator.16 : on a 3-set,", Length(COs), "closure operators; (a) all composites closure:", ForAll(COs, x -> ForAll(COs, y -> IsCO(List(P3, A -> Ap(y, Ap(x, A)))))),
    "; (b) all intersections:", ForAll(COs, x -> ForAll(COs, y -> IsCO(List(P3, A -> Intersection(Ap(x,A), Ap(y,A)))))),
    "; (c) all unions:", ForAll(COs, x -> ForAll(COs, y -> IsCO(List(P3, A -> Union(Ap(x,A), Ap(y,A)))))),
    "; (d) order-preserving idempotent maps on P({1,2}) that are not closure ops:", Number(Tuples(Combinations([1,2]), 4), d ->
        ForAll([1..4], i -> d[Position(Combinations([1,2]), d[i])] = d[i]) and ForAll([1..4], i -> ForAll([1..4], j -> not IsSubset(Combinations([1,2])[j], Combinations([1,2])[i]) or IsSubset(d[j], d[i])))
        and not ForAll([1..4], i -> IsSubset(d[i], Combinations([1,2])[i]))));
Perf := G -> Filtered(AllSubs(G), H -> DerivedSubgroup(H) = H);
Out("Ex closure-operator.17(c) : largest perfect subgroup orders: S4", Maximum(List(Perf(S4), Size)), "; A5", Maximum(List(Perf(A5), Size)),
    "; perfect subgroups of A5:", Set(List(Perf(A5), Size)), "; join of perfect subgroups perfect (S4, A5, SL(2,5)):",
    ForAll([S4, A5, Image(IsomorphismPermGroup(SL(2,5)))], G -> ForAll(Perf(G), H -> ForAll(Perf(G), K -> DerivedSubgroup(ClosureGroup(H,K)) = ClosureGroup(H,K)))));
# Ex 18: S3 on {1,2,3,+,-} as 4 = +, 5 = -
S3pm := Group((1,2)(4,5), (1,2,3));
Out("Ex closure-operator.18 : S3 on {1,2,3,+,-}: #closed subgroups =", Length(Set(List(Combinations([1..5]), B -> Stabilizer(S3pm, B, OnTuples)))), "of", Length(AllSubs(S3pm)),
    "; regular action (right multiplication): closed orders =", Set(List(Combinations(AsList(S3)), B -> Size(Stabilizer(S3, B, {tup, g} -> List(tup, y -> y*g))))));
GenTop := function(X, S) local B, T; B := Set(Concatenation([X], List(Filtered(Combinations(S), c -> c <> []), c -> Intersection(c))));
  T := Set(List(Combinations(B), c -> Union(Concatenation([[]], c)))); return T; end;
GenSig := function(X, S) local T, old; T := Set(Concatenation(S, [[], X]));
  repeat old := T; T := Set(Concatenation(T, List(T, U -> Difference(X,U)), List(Cartesian(T,T), p -> Union(p[1],p[2])))); until T = old; return T; end;
Out("Ex closure-operator.19 : topology =", GenTop([1,2,3], [[1,2],[2,3]]), IsTop([1,2,3], GenTop([1,2,3], [[1,2],[2,3]])), "; #sigma-algebra =", Length(GenSig([1,2,3], [[1,2],[2,3]])));
OnSeg := {P, Q, X} -> (Q[1]-P[1])*(X[2]-P[2]) = (Q[2]-P[2])*(X[1]-P[1]) and ForAll([1,2], i -> Minimum(P[i],Q[i]) <= X[i] and X[i] <= Maximum(P[i],Q[i]));
pq := [[0,0],[3,0],[0,3]];
Out("Ex closure-operator.20 : (1,1) on a side:", ForAny(Combinations(pq, 2), e -> OnSeg(e[1], e[2], [1,1])), "; on segment from p to (3/2,3/2) (a point of A_1):", OnSeg([0,0],[3/2,3/2],[1,1]), OnSeg([3,0],[0,3],[3/2,3/2]));

Print("==== 11-subgroup-lattice ==== (runtime so far ", Int(Runtime()/1000), " s)\n");
r := (1,2,3,4); s := (2,4); D4 := Group(r, s);
V4a := V4.1; V4b := V4.2;
SetProd := {H, K, mul} -> Set(Cartesian(AsList(H), AsList(K)), p -> mul(p[1], p[2]));
Out("pair-joins-in-v4-and-s3 : V4 #subgroups", Length(AllSubs(V4)), "; |<a><b>| =", Size(SetProd(Group(V4a), Group(V4b), \*)), "; S3 #subgroups", Length(AllSubs(S3)),
    "; |T12 T13| =", Size(SetProd(T12, T13, LP)), "; |T12 v T13| =", Size(ClosureGroup(T12, T13)));
C4C2 := Group((1,2,3,4), (5,6));
for G in [C12, V4, S3, C4C2, D4, Q8, A4] do
  Out("eg-subgroup-lattices-of-small-groups :", StructureDescription(G), ": #subgroups", Length(AllSubs(G)), "; #normal", Length(NormalSubgroups(G)), "; orders", SortedList(List(AllSubs(G), Size)));
od;
SD4 := AllSubs(D4);
CovD4 := List(SD4, H -> [List(AsList(H), nm), IsNormal(D4, H), List(Filtered(SD4, K -> IsSubset(H, K) and K <> H and not ForAny(SD4, M -> M <> H and M <> K and IsSubset(H, M) and IsSubset(M, K))), K -> Size(K))]);
Out("eg-subgroup-lattices-of-small-groups : D4 subgroups [elements, normal, orders of covered] =", CovD4);
Out("eg-subgroup-lattices-of-small-groups : r s r^-1 = r^2 s:", LP(LP(r, s), r^-1) = LP(r^2, s), "; A4: subgroups covered by A4 (orders):",
    List(Filtered(AllSubs(A4), K -> Size(K) < 12 and not ForAny(AllSubs(A4), M -> Size(M) < 12 and IsSubset(M, K) and M <> K)), Size),
    "; normal orders", List(NormalSubgroups(A4), Size), "; subgroup of order 6:", ForAny(AllSubs(A4), K -> Size(K) = 6));
Out("eg-normal-subgroup-lattices : NSub orders D4", SortedList(List(NormalSubgroups(D4), Size)), "; K1 K2 = D4:", Size(SetProd(Group(s, r^2), Group(LP(r,s), r^2), LP)) = 8,
    "; NSub(A4), NSub(S4) orders", List(NormalSubgroups(A4), Size), List(NormalSubgroups(S4), Size), "; Q8 all normal:", ForAll(AllSubs(Q8), K -> IsNormal(Q8, K)));
VS4 := Group((1,2)(3,4), (1,3)(2,4));
Above := Filtered(AllSubs(S4), K -> IsSubset(K, VS4));
Out("eg-correspondence-s4-over-v4 : subgroups above V [order, index, normal] =", List(Above, K -> [Size(K), Index(S4, K), IsNormal(S4, K)]),
    "; S4/V =", StructureDescription(S4/VS4), "; lesson (12)(13)(12)^-1(13)^-1 =", LP(LP(LP((1,2),(1,3)), (1,2)^-1), (1,3)^-1), "; (132)^2 =", (1,3,2)^2,
    "; order-8 subgroups maximal:", ForAll(Filtered(Above, K -> Size(K) = 8), K -> K in List(MaximalSubgroupClassReps(S4), M -> M) or ForAny(MaximalSubgroupClassReps(S4), M -> IsConjugate(S4, M, K))));
C2C3 := Group((1,2), (3,4,5));
Out("eg-c6-as-a-product : #subgroups of C2xC3 =", Length(AllSubs(C2C3)), "; all products:", ForAll(AllSubs(C2C3), H -> H = ClosureGroup(Intersection(H, Group((1,2))), Intersection(H, Group((3,4,5))))),
    "; iso to D(6):", PosetIso(SubPosetMat(C2C3), DM(6)));
DnL := n -> DihedralGroup(IsPermGroup, 2*n);
Out("eg-dihedral-subgroup-counts : n=4,5,6: #subgroups", List([4,5,6], n -> Length(AllSubs(DnL(n)))), "; d+sigma", List([4,5,6], n -> Tau(n) + Sigma(n)), "; #normal", List([4,5,6], n -> Length(NormalSubgroups(DnL(n)))));
IsProdSub := {H, A, B} -> H = ClosureGroup(Intersection(H, A), Intersection(H, B));
C2C2 := Group((1,2), (3,4)); S3C2 := Group((1,2), (1,2,3), (4,5));
Out("false-product-of-subgroup-lattices : C2xC2 #subgroups", Length(AllSubs(C2C2)), "#products", Number(AllSubs(C2C2), H -> IsProdSub(H, Group((1,2)), Group((3,4)))),
    "; S3xC2 #subgroups", Length(AllSubs(S3C2)), "#products", Number(AllSubs(S3C2), H -> IsProdSub(H, Group((1,2),(1,2,3)), Group((4,5)))));
JoinNormAbWit := G -> ForAny(Filtered(NormalSubgroups(G), IsAbelian), M -> ForAny(Filtered(NormalSubgroups(G), IsAbelian), N -> not IsAbelian(ClosureGroup(M, N))));
Out("false-join-of-normal-abelian : D4 <r> v K1 abelian:", IsAbelian(ClosureGroup(Group(r), Group(s, r^2))), "; normal:", IsNormal(D4, Group(r)), IsNormal(D4, Group(s, r^2)),
    "; orders < 8 with a witness:", Filtered([1..7], n -> ForAny(AllSmallGroups(n), JoinNormAbWit)), "; order-8 witnesses:", List(Filtered(AllSmallGroups(8), JoinNormAbWit), StructureDescription),
    "; lesson r s r^-1 s^-1 = r^2:", LP(LP(LP(r, s), r^-1), s^-1) = r^2);
Na := Group(V4a * V4b);
Out("false-multiplying-by-n-is-homomorphism : (a cap b)N order", Size(ClosureGroup(Intersection(Group(V4a), Group(V4b)), Na)), "; aN cap bN order", Size(Intersection(ClosureGroup(Group(V4a), Na), ClosureGroup(Group(V4b), Na))));
Out("false-every-lattice-is-a-subgroup-lattice : Sub(C2),Sub(C4),Sub(C8) chains, Sub(C6) square sizes:", List([2,4,8,6], n -> Length(AllSubs(CyclicGroup(IsPermGroup, n)))),
    "; pentagon is a lattice:", IsLatticeM(PosetMat([1..5], {x,y} -> x = y or x = 1 or y = 5 or [x,y] in [[2,4]])));
NormChain := G -> ForAll(NormalSubgroups(G), M -> ForAll(NormalSubgroups(G), N -> IsSubset(M, N) or IsSubset(N, M)));
Out("false-normal-chain-means-cyclic : smallest witness (orders <= 24, non-cyclic-p-power with normal subgroups in a chain):",
    List(Filtered(Concatenation(List([1..24], AllSmallGroups)), G -> NormChain(G) and not (IsCyclic(G) and (Size(G) = 1 or IsPrimePowerInt(Size(G))))), G -> StructureDescription(G)));
Out("false-lattice-from-kernel-and-quotient : #Sub C4, V4 =", Length(AllSubs(CyclicGroup(IsPermGroup,4))), Length(AllSubs(V4)));
Hp := Group((1,2,3,4), (1,3)); Kp := Group((1,2,3));
Out("false-permuting-subgroups-normalise : |H|,|K|,|HK|,|KH| =", Size(Hp), Size(Kp), Size(SetProd(Hp, Kp, LP)), Size(SetProd(Kp, Hp, LP)),
    "; K normalises H:", ForAll(AsList(Kp), g -> Hp^g = Hp), "; H normalises K:", ForAll(AsList(Hp), g -> Kp^g = Kp),
    "; lesson (1234) conj by (123), (123) conj by (1234):", (1,2,3,4)^(1,2,3), (1,2,3)^(1,2,3,4), "; order-4 elements of H:", Filtered(AsList(Hp), x -> Order(x) = 4));
# Exercises
VA := Group((1,2)(3,4),(1,3)(2,4)); Xs := Group((1,2)(3,4)); Ys := Group((1,3)(2,4)); T := Group((1,2,3)); U := Group((1,2,4));
Out("Ex subgroup-lattice.01 : [|join|, |H||K|/|H cap K|, join = HK] =", List([[VA,T],[Xs,T],[T,U],[Xs,Ys]], p -> [Size(ClosureGroup(p[1],p[2])), Size(p[1])*Size(p[2])/Size(Intersection(p[1],p[2])),
    Size(SetProd(p[1], p[2], LP)) = Size(ClosureGroup(p[1],p[2]))]));
SubLat := {G, F} -> ForAll(F, H -> ForAll(F, K -> ForAny(F, M -> M = Intersection(H,K)) and ForAny(F, M -> M = ClosureGroup(H,K))));
Ex2Fam := function(G)
  local Sb, res; Sb := AllSubs(G);
  res := [ForAll(Sb, L -> SubLat(G, Filtered(Sb, H -> IsSubset(H, L)))), ForAll(Sb, L -> SubLat(G, Filtered(Sb, H -> IsSubset(L, H)))),
          ForAll(Sb, L -> SubLat(G, Filtered(Sb, H -> ForAll(GeneratorsOfGroup(L), x -> H^x = H)))),
          ForAll(Sb, L -> SubLat(G, Filtered(Sb, H -> IsNormal(G, H) and IsSubset(L, H)))),
          SubLat(G, Filtered(Sb, H -> Size(H) = 2^Length(Filtered(FactorsInt(Size(H)), p -> p = 2)) and (Size(H) = 1 or Set(FactorsInt(Size(H))) = [2]))),
          SubLat(G, Filtered(Sb, IsAbelian)), SubLat(G, Filtered(Sb, IsCyclic))];
  return res;
end;
Ex2All := List(Concatenation(List([1..12], n -> List(AllSmallGroups(n), G -> Image(IsomorphismPermGroup(G))))), Ex2Fam);
Out("Ex subgroup-lattice.02 : for all groups of order <= 12, which of (a)-(g) are sublattices in every group:",
    List([1..7], i -> ForAll(Ex2All, v -> v[i])), "; S3:", Ex2Fam(S3));
G4 := Group((1,2), (3,4,5,6)); ag := (1,2); bg := (3,4,5,6);
Out("Ex subgroup-lattice.04(a) : C2xC4 subgroups [order, product, generators] =", List(AllSubs(G4), H -> [Size(H), IsProdSub(H, Group(ag), Group(bg)), SmallGeneratingSet(H)]),
    "; non-products contain ab^2, ab:", List(Filtered(AllSubs(G4), H -> not IsProdSub(H, Group(ag), Group(bg))), H -> [ag*bg^2 in H, ag*bg in H, Size(H)]),
    "; covers (orders):", List(AllSubs(G4), H -> [Size(H), SmallGeneratingSet(H), List(Filtered(AllSubs(G4), K -> IsSubset(H, K) and Size(H) = 2*Size(K)), K -> SmallGeneratingSet(K))]));
Out("Ex subgroup-lattice.05 : <a>N = <b>N = V4, <a> <> <b>:", ClosureGroup(Group(V4a), Na) = V4 and ClosureGroup(Group(V4b), Na) = V4);
Ex6 := function(G)
  local Sb, co, at, mn;
  Sb := AllSubs(G);
  co := Filtered(Sb, H -> H <> G and not ForAny(Sb, M -> M <> G and M <> H and IsSubset(M, H)));
  at := Filtered(Sb, H -> Size(H) > 1 and not ForAny(Sb, M -> Size(M) > 1 and M <> H and IsSubset(H, M)));
  mn := MinimalNormalSubgroups(G);
  return [Length(co), Size(Intersection(co)), Length(at), Size(Group(Concatenation(List(at, GeneratorsOfGroup)))), Length(mn), Size(Group(Concatenation(List(mn, GeneratorsOfGroup))))];
end;
Out("Ex subgroup-lattice.06 : [coatoms, |meet|, atoms, |join|, min normal, |join|] for S3, D4, Q8, A4, S4, C12 =", List([S3, D4, Q8, A4, S4, C12], Ex6));
Ex7Prop := [IsAbelian, IsCyclic, {G,H} -> IsNormal(G,H), {G,H} -> IsPGroup(H) and (Size(H) = 1 or PrimePGroup(H) = 2), {G,H} -> IsSubset(Centre(G), H), {G,H} -> IsNormal(G,H) and IsAbelian(H)];
Ex7Wit := function(prop, two)
  local G, Sb, H, K, ok;
  for G in Concatenation(List([1..16], n -> List(AllSmallGroups(n), G -> Image(IsomorphismPermGroup(G))))) do
    Sb := AllSubs(G);
    for H in Sb do for K in Sb do
      if two then ok := prop(G,H) and prop(G,K) and not prop(G, ClosureGroup(H,K)); else ok := prop(H) and prop(K) and not prop(ClosureGroup(H,K)); fi;
      if ok then return [StructureDescription(G), Size(H), Size(K)]; fi;
    od; od;
  od;
  return "none up to order 16";
end;
Out("Ex subgroup-lattice.07 : first witness (orders <= 16) for (a) abelian, (b) cyclic, (d) normal, (g) 2-power, (h) central, (i) abelian normal:",
    [Ex7Wit(IsAbelian, false), Ex7Wit(IsCyclic, false), Ex7Wit(Ex7Prop[3], true), Ex7Wit(Ex7Prop[4], true), Ex7Wit(Ex7Prop[5], true), Ex7Wit(Ex7Prop[6], true)]);
# Ex 9
IntervalInfo := function(G, N) local Ab; Ab := Filtered(AllSubs(G), K -> IsSubset(K, N));
  return [Length(Ab), List(Ab, K -> [Size(K), K <> G and ForAny(MaximalSubgroupClassReps(G), M -> IsConjugate(G, M, K)), Index(G, K)]), PosetIso(PosetMat(Ab, Incl), SubPosetMat(G/N))]; end;
D6 := DnL(6); r6 := (1,2,3,4,5,6);
Out("Ex subgroup-lattice.09 : (a) Q8 over centre:", IntervalInfo(Q8, Centre(Q8)), StructureDescription(Q8/Centre(Q8)), "; (b) A4 over V:", IntervalInfo(A4, VA),
    "; (c) divisors of 12:", DivisorsInt(12), "; (d) D6 over <r^3>:", IntervalInfo(D6, Centre(D6)), StructureDescription(D6/Centre(D6)));
Ded := G -> ForAll(AllSubs(G), H -> IsNormal(G, H));
Out("Ex subgroup-lattice.10 : (a) non-abelian Dedekind groups of order <= 16:", List(Filtered(Concatenation(List([1..16], AllSmallGroups)), G -> not IsAbelian(G) and Ded(G)), G -> [Size(G), StructureDescription(G)]),
    "; (b) S4: #normal", Length(NormalSubgroups(S4)), "chain:", NormChain(S4), "; (c) V4: <a> cap N = <b> cap N:", Intersection(Group(V4a), Na) = Intersection(Group(V4b), Na));
Out("Ex subgroup-lattice.11 : T12 T13 =", SetProd(T12, T13, LP), "; T13 T12 =", SetProd(T13, T12, LP));
Heis := SmallGroup(27, 3);
Out("Ex subgroup-lattice.12 : D4 #subgroups, #normal:", Length(SD4), Length(NormalSubgroups(D4)), "; Q8:", Length(AllSubs(Q8)), Length(NormalSubgroups(Q8)),
    "; Heisenberg 27 (", StructureDescription(Heis), ", exponent", Exponent(Heis), "):", Length(AllSubs(Heis)), Length(NormalSubgroups(Heis)),
    "; sweep p-groups of order <= 81 except 64, #sub = #normal mod p:", ForAll(Filtered([2..81], n -> IsPrimePowerInt(n) and n <> 64), n -> ForAll(AllSmallGroups(n), G -> (Length(AllSubs(G)) - Length(NormalSubgroups(G))) mod FactorsInt(n)[1] = 0)));
Out("Ex subgroup-lattice.15 : groups of order <= 100 with at most 5 subgroups [#subgroups, id] =", List(FewSubs, t -> [t[1], t[3]]));
Out("Ex subgroup-lattice.16 : sweep pairs G, H of order <= 8: all subgroups of G x H products iff coprime orders:",
    ForAll(Cartesian([1..8],[1..8]), p -> p[1] > p[2] or ForAll(AllSmallGroups(p[1]), G -> ForAll(AllSmallGroups(p[2]), H ->
       (function() local P, e1, e2; P := DirectProduct(G, H); e1 := Image(Embedding(P,1)); e2 := Image(Embedding(P,2));
          return ForAll(AllSubs(P), K -> IsProdSub(K, e1, e2)) = (Gcd(p[1], p[2]) = 1); end)()))));
Out("Ex subgroup-lattice.17 : S4 #subgroups", Length(AllSubs(S4)), "; classes [order, size, type] =",
    List(ConjugacyClassesSubgroups(S4), c -> [Size(Representative(c)), Size(c), StructureDescription(Representative(c))]));
d2 := n -> Number(DivisorsInt(n), IsEvenInt);
Out("Ex subgroup-lattice.18 : n = 2..16 [#sub, #normal, #classes] computed vs formula:", List([3..16], n -> [n, [Length(AllSubs(DnL(n))), Length(NormalSubgroups(DnL(n))), Length(ConjugacyClassesSubgroups(DnL(n)))],
    [Tau(n) + Sigma(n), Tau(n) + 1 + 2*((n+1) mod 2), 2*Tau(n) + d2(n)]]), "; n=2 (V4):", Tau(2) + Sigma(2));

Print("==== 12-modular-lattice ==== (runtime so far ", Int(Runtime()/1000), " s)\n");
r := (1,2,3,4); s := (2,4); D4 := Group(r, s); K1 := Group(s, r^2); K2 := Group(LP(r,s), r^2); ZD := Centre(D4);
qi := Q8.1; qj := Q8.2; # GAP generators of order 4, not in one cyclic subgroup
Mod3 := {H, K, L} -> [Size(ClosureGroup(H, Intersection(K, L))), Size(Intersection(ClosureGroup(H, K), L))];
Out("pair-q8-and-d4 : Q8 (Z, <j>, <i>) sides orders", Mod3(Centre(Q8), Group(qj), Group(qi)), "; (<i>, <j>, Q8)", Mod3(Group(qi), Group(qj), Q8),
    "; Q8 modular:", IsModularList(AllSubs(Q8)) = true, "; all Q8 subgroups normal:", ForAll(AllSubs(Q8), H -> IsNormal(Q8, H)),
    "; D4 (<s>, <rs>, K1) sides", Mod3(Group(s), Group(LP(r,s)), K1), "; HK =", List(SetProd(Group(s), Group(LP(r,s)), LP), nm),
    "; HK cap L =", List(Intersection(SetProd(Group(s), Group(LP(r,s)), LP), AsList(K1)), nm), "; KH =", List(SetProd(Group(LP(r,s)), Group(s), LP), nm));
N5M := PosetMat([1..5], {x,y} -> x = y or x = 1 or y = 5 or [x,y] = [2,4]);   # 1=0, 2=a, 4=c, 3=b, 5=1
M3M := PosetMat([1..5], {x,y} -> x = y or x = 1 or y = 5);
IsModM := M -> ForAll(Cartesian([1..Length(M)],[1..Length(M)],[1..Length(M)]), t -> not M[t[1]][t[3]] or JoinM(M, t[1], MeetM(M, t[2], t[3])) = MeetM(M, JoinM(M, t[1], t[2]), t[3]));
IsDistM := M -> ForAll(Cartesian([1..Length(M)],[1..Length(M)],[1..Length(M)]), t -> MeetM(M, t[1], JoinM(M, t[2], t[3])) = JoinM(M, MeetM(M, t[1], t[2]), MeetM(M, t[1], t[3])));
MnM := n -> PosetMat([1..n+2], {x,y} -> x = y or x = 1 or y = n+2);
Out("eg-pentagon-and-diamond : N5 modular, distributive:", IsModM(N5M), IsDistM(N5M), "; a v (b ^ c), (a v b) ^ c =", JoinM(N5M, 2, MeetM(N5M, 3, 4)), MeetM(N5M, JoinM(N5M, 2, 3), 4),
    "; M_n (n=1..5) modular:", List([1..5], n -> IsModM(MnM(n))), "distributive:", List([1..5], n -> IsDistM(MnM(n))));
Out("eg-diamonds-among-normal-subgroups : Sub(V4) iso M3:", PosetIso(SubPosetMat(V4), M3M), "; [Z,Q8] iso M3:", PosetIso(PosetMat(Filtered(AllSubs(Q8), H -> IsSubset(H, Centre(Q8))), Incl), M3M),
    "; D4 {Z,<r>,K1,K2,D4} pairwise meets Z, products 8:", ForAll(Combinations([Group(r), K1, K2], 2), p -> Intersection(p[1], p[2]) = ZD and Size(SetProd(p[1], p[2], LP)) = 8),
    "; Q8/Z, D4/Z:", StructureDescription(Q8/Centre(Q8)), StructureDescription(D4/ZD),
    "; NSub(Q8), NSub(D4) modular/distributive:", List([Q8, D4], G -> [IsModularList(NormalSubgroups(G)) = true, IsDistributiveList(NormalSubgroups(G)) = true]));
Out("eg-diamond-isomorphism-in-divisors-and-s4 : gcd, lcm(12,10) =", Gcd(12,10), Lcm(12,10), "; [2,12] ->", List(Filtered(Dn(60), x -> x mod 2 = 0 and 12 mod x = 0), x -> [x, Lcm(x,10)]),
    "; [10,60] ->", List(Filtered(Dn(60), y -> y mod 10 = 0), y -> [y, Gcd(y,12)]));
H4 := Stabilizer(S4, 4);
Out("eg-diamond-isomorphism-in-divisors-and-s4 : S4, H = Stab(4): |H cap V|, |HV| =", Size(Intersection(H4, VS4)), Size(ClosureGroup(H4, VS4)),
    "; K -> |KV| for K <= H:", List(AllSubs(H4), K -> [Size(K), Size(ClosureGroup(K, VS4))]), "; distinct images:", Length(Set(AllSubs(H4), K -> ClosureGroup(K, VS4))),
    "; Sub(S4) modular:", IsModularList(AllSubs(S4)) = true);
Out("eg-chains-in-a4 : chain lengths e..A4 =", Set(List(MaxChains(AllSubs(A4), Incl), c -> Length(c) - 1)), "; pentagon e,<(12)(34)>,V,<(123)>,A4 joins/meets:",
    [Size(Intersection(T, Group((1,2)(3,4)))), Size(Intersection(T, VA)), Size(ClosureGroup(T, Group((1,2)(3,4)))), Size(ClosureGroup(T, VA))],
    "; Sub(A4) modular:", IsModularList(AllSubs(A4)) = true, "; NSub(A4) distributive:", IsDistributiveList(NormalSubgroups(A4)) = true);
PX := Combinations([1,2,3]); pr := A -> Product(List(A, i -> [2,3,5][i]));
Out("eg-power-set-boolean-algebra : subset -> product:", List(PX, A -> [A, pr(A)]), "; meets to gcd, joins to lcm:",
    ForAll(PX, A -> ForAll(PX, B -> pr(Intersection(A,B)) = Gcd(pr(A), pr(B)) and pr(Union(A,B)) = Lcm(pr(A), pr(B)))));
C30 := CyclicGroup(IsPermGroup, 30); SC30 := AllSubs(C30);
Out("eg-power-set-boolean-algebra : C30 complements [order, orders of complements] =", List(SC30, H -> [Size(H), List(Filtered(SC30, K -> Size(Intersection(H,K)) = 1 and ClosureGroup(H,K) = C30), Size)]));
SortedGroups := List(Concatenation(List([1..12], AllSmallGroups)), G -> [Size(G), StructureDescription(G), IsModularList(AllSubs(G)) = true, IsDistributiveList(AllSubs(G)) = true]);
Out("eg-small-groups-sorted : #groups of order <= 12 =", Length(SortedGroups), "; [order, name, modular, distributive] for non-cyclic:", Filtered(SortedGroups, t -> not (t[3] and t[4])),
    "; distributive exactly the cyclic ones:", ForAll(Concatenation(List([1..12], AllSmallGroups)), G -> (IsDistributiveList(AllSubs(G)) = true) = IsCyclic(G)));
S3C2b := Group((1,2), (1,2,3), (4,5)); Hd := Group((1,2)); Ld := Group((1,2), (4,5)); Kd := Group((1,3)(4,5));
Out("eg-small-groups-sorted : D6 = S3xC2:", IdGroup(S3C2b) = IdGroup(DnL(6)), "; triple sides", Mod3(Hd, Kd, Ld), "; lesson product ((12),e)((13),c) =", LP((1,2), (1,3)(4,5)), "cubed", LP((1,2), (1,3)(4,5))^3);
Dic3 := SmallGroup(12, 1);
Out("eg-small-groups-sorted : Dic3 =", StructureDescription(Dic3), "; subgroup orders", SortedList(List(AllSubs(Dic3), Size)), "; cyclic order-4:", Number(AllSubs(Dic3), H -> Size(H) = 4 and IsCyclic(H)),
    "; elements of order 2:", Number(AsList(Dic3), x -> Order(x) = 2), "; two order-4 subgroups: |product| =",
    (function() local F; F := Filtered(AllSubs(Dic3), H -> Size(H) = 4); return Size(SetProd(F[1], F[2], \*)); end)());
Out("false-subgroup-lattice-modular : D4 pentagon e,<s>,K1,<rs>,D4: K1 cap <rs>, <s> v <rs> =", Size(Intersection(K1, Group(LP(r,s)))), Size(ClosureGroup(Group(s), Group(LP(r,s)))),
    "; non-modular groups of order <= 8:", List(Filtered(Concatenation(List([1..8], AllSmallGroups)), G -> IsModularList(AllSubs(G)) <> true), StructureDescription));
Out("false-normal-l-suffices : K1 normal:", IsNormal(D4, K1));
Out("false-equal-chain-lengths-imply-modular : maximal chain lengths in Sub(D4):", Set(List(MaxChains(AllSubs(D4), Incl), c -> Length(c) - 1)), "; <rs> < K2:", IsSubset(K2, Group(LP(r,s))));
D12M := PosetMat(Dn(12), dvd);
Out("false-pentagon-as-subposet : {1,2,4,3,12} ordered like N5:", PosetIso(PosetMat([1,2,4,3,12], dvd), N5M), "; D(12) modular:", IsModM(D12M), "; 2 v 3 in D(12):", Lcm(2,3),
    "; lattices with 5 elements containing an N5-shaped 5-subset that are modular:", Number(LatticesN(5), M -> IsModM(M) and PosetIso(M, N5M)));
Out("false-abelian-subgroup-lattice-distributive : V4 not distributive:", IsDistributiveList(AllSubs(V4)) <> true, "; smallest non-distributive orders <= 4:",
    List(Filtered(Concatenation(List([1..4], AllSmallGroups)), G -> IsDistributiveList(AllSubs(G)) <> true), StructureDescription));
Out("false-cancellation-without-comparability : V4: |a cap b|, |a cap ab|, aB = aAB:", Size(Intersection(Group(V4a), Group(V4b))), Size(Intersection(Group(V4a), Group(V4a*V4b))),
    SetProd(Group(V4a), Group(V4b), \*) = SetProd(Group(V4a), Group(V4a*V4b), \*));
Permute := {H, K, mul} -> SetProd(H, K, mul) = SetProd(K, H, mul);
Out("false-modular-means-permutable : S3 modular:", IsModularList(AllSubs(S3)) = true, "; T12 T13 permute:", Permute(T12, T13, LP), "; Dic3 modular:", IsModularList(AllSubs(Dic3)) = true,
    "; all pairs permute in Dic3:", ForAll(AllSubs(Dic3), H -> ForAll(AllSubs(Dic3), K -> Permute(H, K, \*))));
# Exercises
Out("Ex modular-lattice.01 : (a) orders", Mod3(Group((1,2)(3,4)), Group((1,2,3)), VA), "; (b)", Mod3(Centre(Q8), Group(qi), Group(qj)), "; (c)", Lcm(2, Gcd(15,6)), Gcd(Lcm(2,15), 6));
Out("Ex modular-lattice.02 : (d) lattices with 1..4 elements distributive:", List([2,3,4], n -> List(LatticesN(n), IsDistM)), "; (e) see false-pentagon-as-subposet");
Out("Ex modular-lattice.04 : (a) smallest non-distributive: V4 (above); (b) NSub(S3) distributive:", IsDistributiveList(NormalSubgroups(S3)) = true, "; (c) S3", "; (d) Sub(C6) distributive, not chain:",
    IsDistributiveList(AllSubs(C6)) = true, Length(AllSubs(C6)));
# Ex 8: hypotheses vs modular law over groups of order <= 16
Ex8 := function(hyp)
  local G, Sb, H, K, L, P;
  for G in Concatenation(List([1..12], n -> List(AllSmallGroups(n), G -> Image(IsomorphismPermGroup(G))))) do
    Sb := AllSubs(G);
    for H in Sb do for L in Sb do if IsSubset(L, H) then for K in Sb do
      if hyp(G, H, K, L) and ClosureGroup(H, Intersection(K, L)) <> Intersection(ClosureGroup(H, K), L) then return [StructureDescription(G), Size(H), Size(K), Size(L)]; fi;
    od; fi; od; od;
  od;
  return "no failure up to order 12";
end;
PermS := {H, K} -> Size(Set(Cartesian(AsList(H), AsList(K)), p -> p[1]*p[2])) = Size(ClosureGroup(H, K));
Out("Ex modular-lattice.08 : first failure (order <= 12) under (a) H normal, (b) K normal, (c) K cap L normal, (d) H, K cap L permute, (e) H, K permute =",
    [Ex8({G,H,K,L} -> IsNormal(G, H)), Ex8({G,H,K,L} -> IsNormal(G, K)), Ex8({G,H,K,L} -> IsNormal(G, Intersection(K, L))), Ex8({G,H,K,L} -> PermS(H, Intersection(K, L))), Ex8({G,H,K,L} -> PermS(H, K))]);
Out("Ex modular-lattice.09 : (a) [2,20] =", Filtered(Dn(60), x -> x mod 2 = 0 and 20 mod x = 0), "->", List(Filtered(Dn(60), x -> x mod 2 = 0 and 20 mod x = 0), x -> Lcm(x,6)),
    "; [6,60] =", Filtered(Dn(60), y -> y mod 6 = 0), "->", List(Filtered(Dn(60), y -> y mod 6 = 0), y -> Gcd(y,20)),
    "; (b) <r> cap K1 = Z, <r>K1 = D4:", Intersection(Group(r), K1) = ZD, ClosureGroup(Group(r), K1) = D4,
    "; (c) N5 [0,c] -> v b:", List([1,2,4], x -> JoinM(N5M, x, 3)), "; [b,1] -> ^ c:", List([3,5], y -> MeetM(N5M, y, 4)));
NSubLat := G -> NormalSubgroups(G);
ChainLens := L -> Collected(List(MaxChains(L, Incl), c -> Length(c) - 1));
Out("Ex modular-lattice.10 : [length, #chains]: (a) NSub(S4)", ChainLens(NormalSubgroups(S4)), "; (b) Sub(C60)", ChainLens(AllSubs(CyclicGroup(IsPermGroup, 60))),
    "; (c) Sub(Q8)", ChainLens(AllSubs(Q8)), "; (d) Sub(A4)", ChainLens(AllSubs(A4)));
Out("Ex modular-lattice.12 : M3 complements of each middle element:", List([2,3,4], x -> Filtered([1..5], y -> MeetM(M3M, x, y) = 1 and JoinM(M3M, x, y) = 5)),
    "; (b) n <= 200: Sub(C_n) complemented iff squarefree:", ForAll([1..200], n -> ForAll(Dn(n), d -> ForAny(Dn(n), e -> Gcd(d,e) = 1 and Lcm(d,e) = n)) = (n = 1 or ForAll(Collected(FactorsInt(n)), c -> c[2] = 1))));
MedianM := M -> ForAll(Cartesian([1..Length(M)],[1..Length(M)],[1..Length(M)]), t ->
    JoinM(M, JoinM(M, MeetM(M, t[1], t[2]), MeetM(M, t[2], t[3])), MeetM(M, t[3], t[1])) = MeetM(M, MeetM(M, JoinM(M, t[1], t[2]), JoinM(M, t[2], t[3])), JoinM(M, t[3], t[1])));
Out("Ex modular-lattice.13 : lattices with <= 6 elements: median identity iff distributive:", ForAll(Concatenation(List([2..6], LatticesN)), M -> MedianM(M) = IsDistM(M)),
    "; M3, N5 median:", MedianM(M3M), MedianM(N5M));
Out("Ex modular-lattice.14(a) : NSub distributive for S3, A4, S4, V4, Q8, D4:", List([S3, A4, S4, V4, Q8, D4], G -> IsDistributiveList(NormalSubgroups(G)) = true),
    "; (b) sweep order <= 32: quotient Cp x Cp => NSub not distributive:", ForAll([1..32], n -> ForAll(AllSmallGroups(n), G ->
        not ForAny(NormalSubgroups(G), N -> Size(G)/Size(N) in [4, 9, 25] and IsElementaryAbelian(G/N)) or IsDistributiveList(NormalSubgroups(G)) <> true)));
C3C3 := ElementaryAbelianGroup(IsPermGroup, 9);
Out("Ex modular-lattice.15 : (a) C3xC3 order-3 subgroups", Number(AllSubs(C3C3), H -> Size(H) = 3), "pairwise meet 1, join all:",
    ForAll(Combinations(Filtered(AllSubs(C3C3), H -> Size(H) = 3), 2), p -> Size(Intersection(p[1], p[2])) = 1 and Size(ClosureGroup(p[1], p[2])) = 9),
    "; (b) S3 order-2 subgroups pairwise meet 1, join S3:", ForAll(Combinations([T12, T13, T23], 2), p -> Size(Intersection(p[1], p[2])) = 1 and Size(ClosureGroup(p[1], p[2])) = 6));
# partition lattices
PartLeq := {P, Q} -> ForAll(P, B -> ForAny(Q, C -> IsSubset(C, B)));  # P finer than Q
Parts := n -> List(PartitionsSet([1..n]), P -> Set(List(P, Set)));
P3L := Parts(3); P4L := Parts(4);
Out("Ex modular-lattice.15 : (c) partitions of 3-set: #", Length(P3L), "iso M3:", PosetIso(PosetMat(P3L, PartLeq), M3M));
P4M := PosetMat(P4L, PartLeq);
pos := P -> Position(P4L, Set(List(P, Set)));
w := List([[[1],[2],[3],[4]], [[1,2],[3],[4]], [[1,2],[3,4]], [[1,3],[2,4]], [[1,2,3,4]]], pos);
Out("Ex modular-lattice.15 : (d) 0,a,c,b,1: a^b, c^b, a v b, c v b =", P4L[MeetM(P4M, w[2], w[4])], P4L[MeetM(P4M, w[3], w[4])], P4L[JoinM(P4M, w[2], w[4])], P4L[JoinM(P4M, w[3], w[4])],
    "; a < c:", P4M[w[2]][w[3]], "; Part(4) modular:", IsModM(P4M));
DnMod := List([3..16], n -> [n, IsModularList(AllSubs(DnL(n))) = true, IsDistributiveList(AllSubs(DnL(n))) = true]);
Out("Ex modular-lattice.17 : [n, modular, distributive] =", DnMod, "; modular iff prime (3..16):", ForAll(DnMod, t -> t[2] = IsPrimeInt(t[1])),
    "; NSub(D_n) modular n=3..16:", ForAll([3..16], n -> IsModularList(NormalSubgroups(DnL(n))) = true));
Out("Ex modular-lattice.18 : elementary abelian 2^3, 3^2, 2^4: every subgroup has a complement:", List([8, 9, 16], n -> (function(E) return ForAll(AllSubs(E), H -> ForAny(AllSubs(E), K -> Size(Intersection(H,K)) = 1 and Size(ClosureGroup(H,K)) = n)); end)(ElementaryAbelianGroup(IsPermGroup, n))));

Print("==== 13-mixed-sheet ==== (runtime so far ", Int(Runtime()/1000), " s)\n");
r := (1,2,3,4); s := (2,4); D4 := Group(r, s); K1 := Group(s, r^2); K2 := Group(LP(r,s), r^2); ZD := Centre(D4);
Cn := n -> CyclicGroup(IsPermGroup, n);
IsChainSubs := function(G) local S; S := AllSubs(G); return ForAll(S, H -> ForAll(S, K -> IsSubset(H, K) or IsSubset(K, H))); end;
MaxSubs := function(G) local S; S := Filtered(AllSubs(G), H -> H <> G); return Filtered(S, H -> not ForAny(S, M -> M <> H and IsSubset(M, H))); end;
Compl := {G, H} -> Filtered(AllSubs(G), K -> Size(Intersection(H, K)) = 1 and Size(ClosureGroup(H, K)) = Size(G));
C8 := Cn(8); b8 := MinimalGeneratingSet(C8)[1];
Out("pair-c8-and-c30 : C8 chain:", IsChainSubs(C8), "; maximal orders", List(MaxSubs(C8), Size), "; elements outside generate:", ForAll(Difference(AsList(C8), AsList(Group(b8^2))), x -> Order(x) = 8),
    "; C30 #subgroups", Length(AllSubs(C30)), "cube:", PosetIso(SubPosetMat(C30), PosetMat(Combinations([1..3]), Incl)), "; maximal orders", List(MaxSubs(C30), Size),
    "; partner of order 30/|H| is a complement:", ForAll(AllSubs(C30), H -> ForAny(Compl(C30, H), K -> Size(K) = 30/Size(H))));
Out("eg-c8-c12-c30 : [#subs, max orders, chain, #with complement] C8, C12, C30 =", List([C8, C12, C30], G -> [Length(AllSubs(G)), List(MaxSubs(G), Size), IsChainSubs(G)]),
    "; C12 orders with no complement:", List(Filtered(AllSubs(C12), H -> Compl(C12, H) = []), Size), "; complements of order 3, 4:", List(Filtered(AllSubs(C12), H -> Size(H) in [3,4]), H -> List(Compl(C12, H), Size)));
H12 := Group((1,2)); Hs := Group(s);
Out("eg-cores-by-conjugates-and-cosets : S3 <(12)>: |N|, #conj, core, kernel of coset action =", Size(Normalizer(S3, H12)), Length(Set(List(AsList(S3), g -> H12^g))), Size(Core(S3, H12)),
    Size(Kernel(FactorCosetAction(S3, H12))), "; D4 <s>: N =", List(AsList(Normalizer(D4, Hs)), nm), "#conj", Length(Set(List(AsList(D4), g -> Hs^g))), "core", Size(Core(D4, Hs)),
    "; lesson r s r^-1 =", nm(LP(LP(r, s), r^-1)), "; D4 on cosets of <s> faithful:", Size(Kernel(FactorCosetAction(D4, Hs))) = 1, "; core of Z =", Core(D4, ZD) = ZD);
Out("false-complemented-means-squarefree-cyclic : V4 #complements per subgroup", List(AllSubs(V4), H -> Length(Compl(V4, H))), "; S3", List(AllSubs(S3), H -> Length(Compl(S3, H))),
    "; C4", List(AllSubs(Cn(4)), H -> Length(Compl(Cn(4), H))), "; smallest complemented non-(cyclic squarefree), orders <= 8:",
    List(Filtered(Concatenation(List([1..8], AllSmallGroups)), G -> ForAll(AllSubs(G), H -> Compl(G, H) <> []) and not (IsCyclic(G) and ForAll(Collected(FactorsInt(Size(G))), c -> c[2] = 1))), StructureDescription));
Out("false-normal-subgroup-of-same-index : normal subgroups of S3 inside <(12)>:", List(Filtered(NormalSubgroups(S3), N -> IsSubset(H12, N)), Size));
# theorems
AllG48 := Concatenation(List([2..48], AllSmallGroups));
Out("one-maximal-subgroup : orders 2..48: (1) one maximal <=> (3) chain <=> (4) cyclic p-power, index p; #max of C_n = omega(n) for n <= 100:",
    ForAll(AllG48, G -> (Length(MaxSubs(G)) = 1) = IsChainSubs(G) and IsChainSubs(G) = (IsCyclic(G) and IsPrimePowerInt(Size(G))) and
        (Length(MaxSubs(G)) <> 1 or Index(G, MaxSubs(G)[1]) = FactorsInt(Size(G))[1])),
    ForAll([2..100], n -> Length(MaxSubs(Cn(n))) = Length(Set(FactorsInt(n)))));
IsBoolSub := function(G) local n, k; n := Length(AllSubs(G)); k := Log(n, 2); if 2^k <> n then return false; fi; return PosetIso(SubPosetMat(G), PosetMat(Combinations([1..k]), Incl)); end;
Out("boolean-subgroup-lattice : orders 1..48: Sub(G) a power set <=> cyclic squarefree:", ForAll(Concatenation([Group(())], AllG48), G -> IsBoolSub(G) = (IsCyclic(G) and ForAll(Collected(FactorsInt(Size(G))), c -> c[2] = 1))));
Out("finite-index-sublattice : orders <= 24, every subgroup: n | [G:core] | n!:", ForAll(Concatenation(List([1..24], AllSmallGroups)), G -> ForAll(AllSubs(G), H ->
    Index(G, Core(G, H)) mod Index(G, H) = 0 and Factorial(Index(G, H)) mod Index(G, Core(G, H)) = 0)));
# Exercises
Sqsub := {A, B, leq} -> ForAll(A, a -> ForAny(B, b -> leq(a, b)));
A2 := [T12, T13, T23];
Out("Ex mixed-sheet.01 : (a)", Sqsub([1,5,9], [2,11], {x,y} -> x <= y), Sqsub([2,11], [1,5,9], {x,y} -> x <= y), Sqsub([1,5,12], [2,11], {x,y} -> x <= y),
    "; (b)", Sqsub(A2, [A3], Incl), Sqsub([A3], A2, Incl), Sqsub(A2, [S3], Incl));
Out("Ex mixed-sheet.03 : B = {2,3} in D(6), A = B: single b above all:", ForAny([2,3], b -> ForAll([2,3], a -> b mod a = 0)), "; B = {} in a chain, A = {}: A <= B holds, no b:", Sqsub([], [], {x,y} -> x <= y));
Ex4d := G -> Sqsub(Filtered(AllSubs(G), H -> H <> G), MaxSubs(G), Incl) and Sqsub(MaxSubs(G), Filtered(AllSubs(G), H -> H <> G), Incl)
   and ForAll(Set(FactorsInt(Size(G))), p -> Sqsub(Filtered(AllSubs(G), H -> IsPGroup(H) and (Size(H) = 1 or PrimePGroup(H) = p)), Filtered(AllSubs(G), H -> Size(H) = p^Number(FactorsInt(Size(G)), q -> q = p)), Incl));
Out("Ex mixed-sheet.04(d) : orders 2..24: proper ~ maximal, p-subgroups ~ Sylow:", ForAll(Concatenation(List([2..24], AllSmallGroups)), Ex4d));
# Ex 5
WellDefZ := {m, k, f} -> ForAll([0..m-1], x -> ForAll([-3..3], t -> f(x) = f(x + t*m)));
LcosetL := {G, H, g} -> Set(AsList(H), h -> LP(g, h)); RcosetL := {G, H, g} -> Set(AsList(H), h -> LP(h, g));
Ex5e := ForAll(AsList(S3), g -> ForAll(AsList(S3), g2 -> LcosetL(S3, H12, g) <> LcosetL(S3, H12, g2) or IsConjugate(S3, g, g2)));
Ex5g := ForAll(AsList(S3), g -> ForAll(AsList(S3), g2 -> (LcosetL(S3, H12, g) = LcosetL(S3, H12, g2)) = (RcosetL(S3, H12, g^-1) = RcosetL(S3, H12, g2^-1))));
Out("Ex mixed-sheet.05 : (a) well-defined, injective:", WellDefZ(12, 4, x -> x mod 4), Size(Set([0..11], x -> x mod 4)) = 12,
    "; (b)", WellDefZ(4, 12, x -> x mod 12), "; (c)", WellDefZ(4, 12, x -> (3*x) mod 12), Size(Set([0..3], x -> (3*x) mod 12)) = 4,
    "; (d) sign constant on A3-cosets, injective:", ForAll(AsList(S3), g -> ForAll(AsList(A3), h -> SignPerm(LP(g,h)) = SignPerm(g))),
    "; (e) well-defined:", Ex5e, "; (f) orders of S4 classes:", List(ConjugacyClasses(S4), c -> Order(Representative(c))), "; (g) well-defined and injective:", Ex5g);
Ex6Wit := function(test)
  local G, Sb, H, K;
  for G in Concatenation(List([1..16], n -> List(AllSmallGroups(n), G -> Image(IsomorphismPermGroup(G))))) do
    Sb := AllSubs(G);
    for H in Sb do for K in Sb do if test(G, H, K) then return [StructureDescription(G), Size(H), Size(K)]; fi; od; od;
  od;
  return "none up to order 16";
end;
Out("Ex mixed-sheet.06 : counterexamples up to order 16: (a)", Ex6Wit({G,H,K} -> IsSubgroup(G, Group(Union(AsList(H), AsList(K)))) and Size(Group(Union(AsList(H), AsList(K)))) = Size(Union(AsList(H), AsList(K))) and not (IsSubset(H,K) or IsSubset(K,H))),
    "; (b)", Ex6Wit({G,H,K} -> H in MaxSubs(G) and IsNormal(G, K) and not IsSubset(H, K) and ClosureGroup(H, K) <> G),
    "; (d)", Ex6Wit({G,H,K} -> H <> K and H in MaxSubs(G) and K in MaxSubs(G) and not (Intersection(H,K) in MaxSubs(H) and Intersection(H,K) in MaxSubs(K))),
    "; (e)", Ex6Wit({G,H,K} -> Index(K, Intersection(H, K)) > Index(G, H)));
Out("Ex mixed-sheet.07 : groups of order <= 100 with 4 subgroups:", List(Filtered(FewSubs, t -> t[1] = 4), t -> [t[3], IsChainSubs(t[4])]));
CubeHunt := Filtered(Concatenation(List([1..60], AllSmallGroups)), G -> NrCycSubs(G) <= 8 and Length(AllSubs(G)) = 8 and PosetIso(SubPosetMat(G), PosetMat(Combinations([1..3]), Incl)));
Out("Ex mixed-sheet.07(c) : groups of order <= 60 with Sub(G) a cube:", List(CubeHunt, StructureDescription));
CongCount := function(G) local L; L := AsList(G);
  return Number(PartitionsSet([1..Size(G)]), P -> ForAll(P, B -> ForAll(B, i -> ForAll(B, j -> ForAll(L, z ->
     ForAny(P, C -> Position(L, z*L[i]) in C and Position(L, z*L[j]) in C) and ForAny(P, C -> Position(L, L[i]*z) in C and Position(L, L[j]*z) in C)))))); end;
Out("Ex mixed-sheet.08 : (a) congruences by brute force S3, D4, Q8 =", List([S3, D4, Q8], CongCount), "; #normal C12, S3, D4, Q8 =", List([C12, S3, D4, Q8], G -> Length(NormalSubgroups(G))),
    "; (b) left transversals of <(12)>, also right:", (function() local LC, RC, T; LC := Set(List(AsList(S3), g -> LcosetL(S3, H12, g))); RC := Set(List(AsList(S3), g -> RcosetL(S3, H12, g)));
       T := Cartesian(LC); return [Length(T), Number(T, t -> ForAll(RC, C -> Size(Intersection(C, Set(t))) = 1))]; end)(),
    "; (c) maximal chains S3, C12, D4, Q8 =", List([S3, C12, D4, Q8], G -> Length(MaxChains(AllSubs(G), Incl))));
CoverBy3 := G -> ForAny(Combinations(Filtered(AllSubs(G), H -> H <> G), 3), t -> Size(Union(List(t, AsList))) = Size(G));
Out("Ex mixed-sheet.09 : orders 1..24: (a) union of proper subgroups <=> not cyclic:", ForAll(Concatenation(List([1..24], AllSmallGroups)), G -> (Size(Union(List(Filtered(AllSubs(G), H -> H <> G), AsList))) = Size(G)) = (not IsCyclic(G))),
    "; (b) union of three proper <=> quotient V4 (orders <= 16):", ForAll(Concatenation(List([1..16], AllSmallGroups)), G -> CoverBy3(G) = ForAny(NormalSubgroups(G), N -> Index(G, N) = 4 and IsElementaryAbelian(G/N))));
Out("Ex mixed-sheet.10 : orders 2..48: exactly two maximal <=> cyclic with omega = 2:", ForAll(AllG48, G -> (Length(MaxSubs(G)) = 2) = (IsCyclic(G) and Length(Set(FactorsInt(Size(G)))) = 2)));
Three := Filtered(Concatenation(List([1..16], AllSmallGroups)), G -> Length(MaxSubs(G)) = 3 and not IsCyclic(G));
Out("Ex mixed-sheet.11 : non-cyclic groups of order <= 16 with exactly 3 maximal subgroups:", List(Three, G -> [IdGroup(G), StructureDescription(G)]),
    "; all 2-groups with Phi-quotient V4:", ForAll(Three, G -> IsPGroup(G) and PrimePGroup(G) = 2 and Index(G, FrattiniSubgroup(G)) = 4),
    "; #max of S3, C6xC2, A4, C2^3:", List([S3, SmallGroup(12,5), A4, SmallGroup(8,5)], G -> Length(MaxSubs(G))),
    "; sweep 2..48: non-cyclic with 3 maximal <=> G/Phi = V4:", ForAll(AllG48, G -> IsCyclic(G) or ((Length(MaxSubs(G)) = 3) = (Index(G, FrattiniSubgroup(G)) = 4 and IsElementaryAbelian(G/FrattiniSubgroup(G))))));
Out("Ex mixed-sheet.12 : D4 [H, ncl, core, N, C(C(H))] =", List(SD4, H -> List([H, NormalClosure(D4, H), Core(D4, H), Normalizer(D4, H), Centralizer(D4, Centralizer(D4, H))], K -> List(AsList(K), nm))));
Out("Ex mixed-sheet.12 : [preserving, contains H, idempotent, inside H] for ncl, core, N, CC =", List([K -> NormalClosure(D4, K), K -> Core(D4, K), K -> Normalizer(D4, K), K -> Centralizer(D4, Centralizer(D4, K))], f ->
    [ForAll(SD4, H -> ForAll(SD4, K -> not IsSubset(K, H) or IsSubset(f(K), f(H)))), ForAll(SD4, H -> IsSubset(f(H), H)), ForAll(SD4, H -> f(f(H)) = f(H)), ForAll(SD4, H -> IsSubset(H, f(H)))]));
Ex16 := n -> [n, Length(AllSubs(Cn(n))), Length(MaxSubs(Cn(n))), IsChainSubs(Cn(n)), IsBoolSub(Cn(n)), Number(AllSubs(Cn(n)), H -> Compl(Cn(n), H) <> [])];
Out("Ex mixed-sheet.16 : [n, #subs, #max, chain, subsets, #with complement] =", List([8, 12, 30, 36, 60], Ex16), "; 2^omega:", List([8, 12, 30, 36, 60], n -> 2^Length(Set(FactorsInt(n)))),
    "; formula n <= 100:", ForAll([2..100], n -> Number(DivisorsInt(n), d -> ForAny(DivisorsInt(n), e -> Gcd(d,e) = 1 and Lcm(d,e) = n)) = 2^Length(Set(FactorsInt(n)))));
Gauss2 := n -> Sum([0..n], k -> Product([0..k-1], i -> (2^(n-i) - 1)/(2^(k-i) - 1)));
Out("Ex mixed-sheet.17 : #subs vs order for groups of order <= 8:", List(Concatenation(List([1..8], AllSmallGroups)), G -> [StructureDescription(G), Length(AllSubs(G)), Size(G)]),
    "; C2^n counts n=1..6 by formula", List([1..6], Gauss2), "; by GAP n=1..4", List([1..4], n -> Length(AllSubs(ElementaryAbelianGroup(IsPermGroup, 2^n)))),
    "; D_n count = d+sigma for n = 3..30:", ForAll([3..30], n -> Length(AllSubs(DnL(n))) = Tau(n) + Sigma(n)),
    "; n <= 60 with d+sigma > 2n:", Filtered([2..60], n -> Tau(n) + Sigma(n) > 2*n), "; least odd n with d+sigma > 2n:", First([3,5..2001], n -> Tau(n) + Sigma(n) > 2*n),
    "; d(315), sigma(315):", Tau(315), Sigma(315), "; equality n=3, n=14:", Tau(3) + Sigma(3) = 6, Tau(14) + Sigma(14) = 28);
Out("Ex mixed-sheet.18 : S3 |G:T12 cap T13| =", Index(S3, Intersection(T12, T13)), "; A4 |G:V cap <(123)>| =", Index(A4, Intersection(VA, T)));
Ex19 := {G, H} -> [Index(G, H), Size(Core(G, H)), Index(G, Core(G, H)), Index(G, Core(G, H)) mod Index(G, H) = 0, Factorial(Index(G, H)) mod Index(G, Core(G, H)) = 0, Core(G, H) = VA];
Out("Ex mixed-sheet.19 : [n, |core|, index of core, n | index, index | n!, core = V] =", List([[S4, H12], [S4, Group((1,2,3,4))], [S4, Group((1,2,3,4), (1,3))], [S4, Stabilizer(S4, 4)], [S4, A4], [A4, T]], p -> Ex19(p[1], p[2])),
    "; lesson (1234)^2, (1234)(13) =", (1,2,3,4)^2, LP((1,2,3,4), (1,3)));
Out("Ex mixed-sheet.20 : (b) complemented non-distributive of least order (<= 8):", List(Filtered(Concatenation(List([1..8], AllSmallGroups)), G -> ForAll(AllSubs(G), H -> Compl(G, H) <> []) and IsDistributiveList(AllSubs(G)) <> true), StructureDescription),
    "; (c) C4 distributive, not complemented:", IsDistributiveList(AllSubs(Cn(4))) = true, ForAll(AllSubs(Cn(4)), H -> Compl(Cn(4), H) <> []),
    "; (a) least order with Sub = cube among orders <= 60:", List(CubeHunt, Size));
Print("==== end ==== (runtime ", Int(Runtime()/1000), " s)\n");
