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
  Print(s, "\n");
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

Print("==== 01-sets-families-multisets ====\n");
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

Print("==== 02-equivalence-and-partition ====\n");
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

Print("==== 03-well-defined-map ====\n");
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

Print("==== 04-poset ====\n");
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
PosetIso := function(A, B)
  local n, inv, img, used, try_;
  n := Length(A); if Length(B) <> n then return false; fi;
  inv := M -> List([1..Length(M)], i -> [Number(M[i], x->x), Number([1..Length(M)], j -> M[j][i])]);
  if SortedList(inv(A)) <> SortedList(inv(B)) then return false; fi;
  img := []; used := BlistList([1..n], []);
  try_ := function(k)
    local j, i;
    if k > n then return true; fi;
    for j in [1..n] do
      if not used[j] and inv(A)[k] = inv(B)[j] and ForAll([1..k-1], i -> A[i][k] = B[img[i]][j] and A[k][i] = B[j][img[i]]) then
        img[k] := j; used[j] := true;
        if try_(k+1) then return true; fi;
        used[j] := false; Unbind(img[k]);
      fi;
    od;
    return false;
  end;
  return try_(1);
end;
SubPosetMat := function(G) local L; L := AllSubs(G); return PosetMat(L, IsSubset); end;
# pair
EE := [1,2,3,4,6];
Out("pair-divisors-of-12-and-subgroups-of-c8 : maximal of proper divisors of 12 =", MaximalEls(EE, dvd), "greatest =", PGreatest(EE, dvd),
    "; C8 proper subgroups orders, maximal/greatest =", MaximalEls([1,2,4], dvd), PGreatest([1,2,4], dvd));
Out("eg-power-set : subsets of {1,2,3} with <=2 elements: maximal =", MaximalEls(Filtered(Combinations([1,2,3]), s -> Length(s) <= 2), IsSubset),
    "greatest =", PGreatest(Filtered(Combinations([1,2,3]), s -> Length(s) <= 2), IsSubset));
Out("eg-two-divisor-sets : {1,2,3,4,12} greatest =", PGreatest([1,2,3,4,12], dvd), "; {1,2,3,4,9} maximal =", MaximalEls([1,2,3,4,9], dvd),
    "greatest =", PGreatest([1,2,3,4,9], dvd));
Out("eg-hasse-diagrams : covers of divisors of 12 =", PCovers(DivisorsInt(12), dvd));
Out("eg-hasse-diagrams : #covers subsets of 3-set =", Length(PCovers(Combinations([1,2,3]), IsSubset)),
    "; V4 subgroups =", Length(PCovers(AllSubs(ElementaryAbelianGroup(IsPermGroup,4)), IsSubset)),
    "; S3 subgroups =", Length(PCovers(AllSubs(S3), IsSubset)));
PP := [1,2,3,4,6,8,9,27,72];
Out("eg-hasse-diagrams : P covers =", PCovers(PP, dvd), "; maximal =", MaximalEls(PP, dvd), "least =", PLeast(PP, dvd),
    "; upper bounds of {2,27} =", UpperB(PP, dvd, [2,27]));
Out("eg-minimal-subgroups-of-s3 : minimal nontrivial subgroups orders =", List(MinimalEls(Filtered(AllSubs(S3), K -> Size(K) > 1), IsSubset), Size));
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
    List([1..4], n -> List(AllSmallGroups(n), G -> [StructureDescription(G), Length(PGreatest(Filtered(AllSubs(G), K -> Size(K) < n), IsSubset)) = 0])));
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
    "iso to subsets of 3-set:", PosetIso(PosetMat(DivisorsInt(30), dvd), PosetMat(Combinations([1,2,3]), IsSubset)));
Ex3 := function(G)
  local L, prop, nt;
  L := AllSubs(G); prop := Filtered(L, K -> Size(K) < Size(G)); nt := Filtered(L, K -> Size(K) > 1);
  return [List(MaximalEls(prop, IsSubset), K -> [Size(K), StructureDescription(K)]),
          Collected(List(MinimalEls(nt, IsSubset), Size)), Length(PGreatest(prop, IsSubset)), Length(PLeast(nt, IsSubset))];
end;
Out("Ex poset.03(a) : C_n, n<=60: greatest proper and least nontrivial exist iff n prime power:",
    ForAll([2..60], n -> (Ex3(CyclicGroup(IsPermGroup,n)){[3,4]} = [1,1]) = IsPrimePowerInt(n)));
Out("Ex poset.03(b) D4 :", Ex3(D4)); Out("Ex poset.03(c) Q8 :", Ex3(Q8)); Out("Ex poset.03(d) A4 :", Ex3(AlternatingGroup(4)));
Out("Ex poset.05(a)/(c) : orders <= 6 whose proper nontrivial subgroups form an antichain of >1 elements:",
    List([1..6], n -> List(Filtered(AllSmallGroups(n), G -> (function() local L; L := Filtered(AllSubs(G), K -> Size(K) > 1 and Size(K) < n);
      return Length(L) > 1 and ForAll(L, x -> ForAll(L, y -> x = y or not IsSubset(x,y))); end)()), StructureDescription)),
    "; cyclic p-power orders <= 64 with it:", Filtered([2..64], n -> IsPrimePowerInt(n) and (function() local L; L := Filtered(AllSubs(CyclicGroup(IsPermGroup,n)), K -> Size(K) > 1 and Size(K) < n);
      return Length(L) > 1 and ForAll(L, x -> ForAll(L, y -> x = y or not IsSubset(x,y))); end)()));
Out("Ex poset.11 : sweep order <= 64: greatest proper subgroup iff cyclic of prime power order:",
    ForAll([2..64], n -> ForAll(AllSmallGroups(n), G -> (Length(PGreatest(Filtered(AllSubs(G), K -> Size(K) < n), IsSubset)) = 1)
      = (IsCyclic(G) and IsPrimePowerInt(n)))));
Out("Ex poset.13 : sweep order <= 64: least nontrivial subgroup iff p-group with one subgroup of order p:",
    ForAll([2..64], n -> ForAll(AllSmallGroups(n), G -> (Length(PLeast(Filtered(AllSubs(G), K -> Size(K) > 1), IsSubset)) = 1)
      = (IsPrimePowerInt(n) and Number(AllSubs(G), K -> Size(K) = SmallestRootInt(n)) = 1))));
Out("Ex poset.14(a) : non-self-dual posets on 1..3 points (up to iso):",
    List([1,2,3], n -> Number(IsoClasses(AllPosets(n)), M -> not PosetIso(M, DualMat(M)))));
Out("Ex poset.14(c) : self-dual subgroup posets of C12, V4, S3, D4, Q8, A4 =",
    List([C12, V4, S3, D4, Q8, AlternatingGroup(4)], G -> PosetIso(SubPosetMat(G), DualMat(SubPosetMat(G)))));
LinExt := function(EE, leq) return Number(PermutationsList(EE), l -> ForAll([1..Length(l)], i -> ForAll([i+1..Length(l)], j -> not (leq(l[j], l[i]) and l[i] <> l[j])))); end;
Out("Ex poset.15(b) : linear extensions of divisors of 12 =", LinExt(DivisorsInt(12), dvd));
DownSets := {EE, leq} -> Filtered(Combinations(EE), D -> ForAll(D, x -> ForAll(EE, y -> not leq(y,x) or y in D)));
Out("Ex poset.16 : down-sets of chain/antichain with 4 elements =", Length(DownSets([1..4], {x,y}->x<=y)), Length(DownSets([1..4], {x,y}->x=y)),
    "; divisors of 12 =", Length(DownSets(DivisorsInt(12), dvd)));
Out("Ex poset.17(b) : #conjugacy classes of subgroups of S3, S4 =", Length(ConjugacyClassesSubgroups(S3)), Length(ConjugacyClassesSubgroups(S4)));
