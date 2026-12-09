# abelian.g -- CAS check of lessons/groups/abelian/*.md with GAP 4.12.
# Run: timeout 900 gap -q abelian.g < /dev/null
# Each line prints a unit id (or a short tag) and the values GAP computed;
# the values were compared with the lesson text by hand (see abelian-findings.md).
# Conventions (see README.md): lessons compose permutations right to left, so the
# lesson product a b is GAP's b*a (LP below).  D_n has order 2n: DihedralGroup(2*n).
# Groups given abstractly (pc groups, abelian groups, Z/n units) need no reversal.
SizeScreen([4000, 100]);;
P := function(arg) local a; for a in arg do Print(a); od; Print("\n"); end;
LP := l -> Product(Reversed(l));
OrdersHist := G -> Collected(List(Elements(G), Order));
MaxOrd := G -> Maximum(List(Elements(G), Order));
UnitsMod := n -> Filtered([1..n], x -> Gcd(x, n) = 1);
OrdMod := function(x, n) local k; k := 1; while PowerMod(x, k, n) <> 1 mod n do k := k+1; od; return k; end;
AbInv := G -> AbelianInvariants(G);            # elementary divisors (prime powers)
# invariant factors d1 | d2 | ... | dr of a finite abelian group, from its elementary divisors
InvFactors := function(G)
  local ed, ps, cols, r, res, i, p;
  ed := Filtered(AbelianInvariants(G), x -> x > 1);
  if ed = [] then return []; fi;
  ps := Set(List(ed, x -> FactorsInt(x)[1]));
  cols := List(ps, p -> Reversed(SortedList(Filtered(ed, x -> FactorsInt(x)[1] = p))));
  r := Maximum(List(cols, Length));
  res := [];
  for i in [1..r] do
    Add(res, Product(List(cols, c -> (function() if i <= Length(c) then return c[i]; else return 1; fi; end)())));
  od;
  return Reversed(res);
end;
AbelianOfOrder := n -> AllSmallGroups(n, IsAbelian, true);
T0 := Runtime();;

P("\n===== 01-exponent.md");
G := AbelianGroup([4,6]);;
P("grp.abelian.pair-c4-x-c6-and-s3: C4xC6 order hist ", OrdersHist(G), " exp ", Exponent(G), " maxord ", MaxOrd(G));
S3 := SymmetricGroup(3);;
a := (1,2,3);; b := (1,2);;
P("  S3 order hist ", OrdersHist(S3), " exp ", Exponent(S3), " m ", MaxOrd(S3), "; lesson ab = ", LP([a,b]), " ba = ", LP([b,a]), " |ab| = ", Order(LP([a,b])));
C4 := CyclicGroup(IsPermGroup,4);; C6 := CyclicGroup(IsPermGroup,6);;
D := DirectProduct(C4, C6);; g := Image(Embedding(D,1), C4.1);; h := Image(Embedding(D,2), C6.1);;
P("  |(g,e)|=", Order(g), " |(e,h^2)|=", Order(h^2), " |(g,h^2)|=", Order(g*h^2), " |(g,h)|=", Order(g*h));
# lcm lemma: m=12, n=18 in C12 x C18
D := DirectProduct(CyclicGroup(IsPermGroup,12), CyclicGroup(IsPermGroup,18));;
a := Image(Embedding(D,1), GeneratorsOfGroup(Source(Embedding(D,1)))[1]);; b := Image(Embedding(D,2), GeneratorsOfGroup(Source(Embedding(D,2)))[1]);;
P("grp.abelian.element-of-lcm-order: |a|=", Order(a), " |b|=", Order(b), " |a^3 b^2|=", Order(a^3*b^2), " lcm=", Lcm(12,18));
# lemma swept: commuting a,b of all order pairs in abelian groups up to order 64: a^{m/m'} b^{n/n'} has order lcm
lemmaOK := true;; cnt := 0;;
for n in [1..64] do for G in AbelianOfOrder(n) do
  for a in Elements(G) do for b in Elements(G) do
    m := Order(a);; nn := Order(b);;
    mp := Product(List(Set(FactorsInt(m*nn)), p -> (function() local x,y; x := p^Number(FactorsInt(m), q->q=p); y := p^Number(FactorsInt(nn), q->q=p); if x >= y then return x; else return 1; fi; end)()));
    np := Lcm(m,nn)/mp;;
    cnt := cnt+1;
    if not (IsInt(nn/np) and Gcd(mp,np)=1 and Order(a^(m/mp)*b^(nn/np)) = Lcm(m,nn)) then lemmaOK := false; fi;
  od; od; od; od;
P("  sweep abelian groups of order <= 64 (", cnt, " pairs): lemma holds ", lemmaOK);
P("grp.abelian.exponent-of-a-group: exp(C_n)=m(C_n) for n<=30 ", ForAll([1..30], n -> Exponent(CyclicGroup(n)) = n and MaxOrd(CyclicGroup(n)) = n), "; S3 exp ", Exponent(S3), " m ", MaxOrd(S3));
# theorem grp.abelian.exponent and maximal-order-and-exponent sweeps
ok1 := true;; ok2 := true;; ok3 := true;; ok4 := true;; firstfail := fail;;
for n in [1..100] do for G in AllSmallGroups(n) do
  e := Exponent(G);; m := MaxOrd(G);;
  if not IsInt(e/m) or not IsInt(Lcm([1..m])/e) then ok1 := false; fi;
  if not IsInt(n/e) then ok3 := false; fi;
  if IsAbelian(G) and m <> e then ok2 := false; fi;
  if (m = e) <> ForAll(Elements(G), x -> IsInt(m/Order(x))) then ok4 := false; fi;
  if m < e and firstfail = fail then firstfail := [n, StructureDescription(G)]; fi;
od; od;
P("grp.abelian.maximal-order-and-exponent / grp.abelian.exponent: sweep all groups of order <= 100: m | exp | lcm(1..m) ", ok1, "; exp | |G| ", ok3, "; stmt 4 equivalence ", ok4, "; abelian => m=exp ", ok2);
P("x.grp.abelian.exponent.05 / false-exponent-attained-without-commuting: smallest group with m < exp: ", firstfail);
P("  D4: exp ", Exponent(DihedralGroup(8)), " m ", MaxOrd(DihedralGroup(8)), "; Q8: exp ", Exponent(QuaternionGroup(8)), " m ", MaxOrd(QuaternionGroup(8)));
P("  all groups of order <= 5 abelian: ", ForAll([1..5], n -> ForAll(AllSmallGroups(n), IsAbelian)), "; number of groups of order 6 with m<exp: ", Number(AllSmallGroups(6), G -> MaxOrd(G) < Exponent(G)));
P("grp.abelian.finite-subgroup-of-field-cyclic: (Z/p)^x cyclic for p<200: ", ForAll(Filtered([2..200], IsPrime), p -> Size(Units(ZmodnZ(p))) = p-1 and IsCyclic(Units(ZmodnZ(p)))), "; GF(q)^x cyclic q in [4,8,9,16,25,27,32,49,64,81]: ", ForAll([4,8,9,16,25,27,32,49,64,81], q -> IsCyclic(Group(Z(q)))));
# product of all elements = product of elements of order 2, abelian sweep
ok := true;;
for n in [1..128] do for G in AbelianOfOrder(n) do
  if Product(Elements(G)) <> Product(Filtered(Elements(G), x -> Order(x) = 2), One(G)) then ok := false; fi;
od; od;
P("grp.abelian.product-of-all-elements: sweep abelian groups order <= 128: ", ok);
P("grp.abelian.eg-units-mod-11: powers of 2 mod 11 ", List([0..9], k -> PowerMod(2,k,11)), "; orders of 1..10 ", List([1..10], x -> [x, OrdMod(x,11)]));
P("grp.abelian.false-order-of-product-is-lcm: C2 a=b=g |ab|=", Order(CyclicGroup(IsPermGroup,2).1^2), "; C4 |g^2|=", Order(CyclicGroup(IsPermGroup,4).1^2));
P("grp.abelian.false-finite-unit-group-of-ring-cyclic: units mod 8 ", UnitsMod(8), " squares ", List(UnitsMod(8), x -> x^2 mod 8), " cyclic? ", IsCyclic(Units(ZmodnZ(8))), "; roots of X^2-1 in Z/8: ", Filtered([0..7], x -> (x^2-1) mod 8 = 0), "; (3-1)(3+1) mod 8 = ", (2*4) mod 8);
Hq := QuaternionAlgebra(Rationals);; bq := Basis(Hq);; one := bq[1];; qi := bq[2];; qj := bq[3];; qk := bq[4];;
P("grp.abelian.false-finite-subgroup-of-division-ring-cyclic: i^2=", qi^2, " ij=", qi*qj, " ji=", qj*qi);
Q8 := [one,-one,qi,-qi,qj,-qj,qk,-qk];;
P("  orders in {+-1,+-i,+-j,+-k}: ", List(Q8, x -> First([1..8], t -> x^t = one)), "; closed under mult ", ForAll(Q8, x -> ForAll(Q8, y -> x*y in Q8)));
P("  roots of X^4-1: ", Number(Q8, x -> x^4 = one), "; roots of X^2+1: ", Number(Q8, x -> x^2 + one = Zero(Hq)), "; j^2+1 = ", qj^2+one, "; (j-i)(j+i) = ", (qj-qi)*(qj+qi));
P("grp.abelian.false-product-of-all-elements-nonabelian: order 1,-1,i,-i,j,-j,k,-k: ", Product([one,-one,qi,-qi,qj,-qj,qk,-qk]), "; order 1,i,j,k,-1,-i,-j,-k: ", Product([one,qi,qj,qk,-one,-qi,-qj,-qk]));
P("  products over all 8! orders of Q8 (GAP QuaternionGroup(8)): set of values sizes ", (function() local Q, el, vals; Q := QuaternionGroup(8); el := Elements(Q); vals := Set(List(Arrangements(el, 8), l -> Product(l))); return List(vals, Order); end)());
P("x.grp.abelian.exponent.01: C6xC10 exp/m ", [Exponent(AbelianGroup([6,10])), MaxOrd(AbelianGroup([6,10]))], "; D4 ", [Exponent(DihedralGroup(8)), MaxOrd(DihedralGroup(8))], "; A4 ", [Exponent(AlternatingGroup(4)), MaxOrd(AlternatingGroup(4))], "; S4 ", [Exponent(SymmetricGroup(4)), MaxOrd(SymmetricGroup(4))]);
P("x.grp.abelian.exponent.02: product of units mod 9, 15, 8: ", List([9,15,8], n -> Product(UnitsMod(n)) mod n), "; order-2 elements mod 9 ", Filtered(UnitsMod(9), x -> x <> 1 and x^2 mod 9 = 1), " mod 15 ", Filtered(UnitsMod(15), x -> x<>1 and x^2 mod 15 = 1), "; 2240 mod 9 = ", 2240 mod 9, "; squares mod 9 ", List(UnitsMod(9), x->x^2 mod 9), " mod 15 ", List(UnitsMod(15), x->x^2 mod 15));
# Ex 4: abelian sweep of |ab| given |a|,|b|
res := rec(a := [], b := [], d := []);;
for n in [1..96] do for G in AbelianOfOrder(n) do
  el := Elements(G);;
  for a in el do for b in el do
    if Order(a)=4 and Order(b)=6 then AddSet(res.a, Order(a*b)); fi;
    if Order(a)=2 and Order(b)=6 then AddSet(res.b, Order(a*b)); fi;
    if Order(a)=6 and Order(b)=10 then AddSet(res.d, Order(a*b)); fi;
  od; od; od; od;
P("x.grp.abelian.exponent.04: abelian groups of order <= 96, possible |ab|: (a) |a|=4,|b|=6: ", res.a, "; (b) |a|=2,|b|=6: ", res.b, "; (d) |a|=6,|b|=10: ", res.d);
P("  witnesses: C6 b^3*b order ", Order(CyclicGroup(IsPermGroup,6).1^4), "; C30 g^5 g^3: orders ", List([5,3,8], k -> Order(CyclicGroup(IsPermGroup,30).1^k)), "; S3 has order 6 element: ", 6 in List(Elements(S3), Order));
A := [[0,-1],[1,0]];; B := [[0,1],[-1,-1]];;
P("x.grp.abelian.exponent.06: SL2(Z) |a|=", First([1..20], t -> A^t = A^0), " |b|=", First([1..20], t -> B^t = B^0), " ab=", A*B, " (ab)^5=", (A*B)^5, " det ", [DeterminantMat(A), DeterminantMat(B)]);
P("x.grp.abelian.exponent.07: C4 a=g, b=g^-1: |ab|=", Order(CyclicGroup(IsPermGroup,4).1 * CyclicGroup(IsPermGroup,4).1^-1));
ok := true;; okS := [];;
for n in [1..100] do for G in AllSmallGroups(n) do
  if IsAbelian(G) and (IsCyclic(G) <> (Exponent(G) = n)) then ok := false; fi;
  if not IsAbelian(G) and Exponent(G) = n then Add(okS, [n, StructureDescription(G)]); fi;
od; od;
P("x.grp.abelian.exponent.09: abelian order <= 100: cyclic iff exp=|G| ", ok, "; non-abelian with exp=|G| (order<=100): ", okS{[1..Minimum(5,Length(okS))]}, " ... count ", Length(okS));
P("x.grp.abelian.exponent.10: Wilson (n-1)! = -1 mod n exactly for primes, n in 2..200: ", ForAll([2..200], n -> ((Factorial(n-1)+1) mod n = 0) = IsPrime(n)));
ok := [true,true,true];; wit := fail;;
for n in [1..64] do for G in AbelianOfOrder(n) do
  for H in AllSubgroups(G) do
    eH := Exponent(H);; eQ := Exponent(G/H);; eG := Exponent(G);;
    if not (IsInt(eG/eH) and IsInt(eG/eQ)) then ok[1] := false; fi;
    if eG <> Lcm(eH,eQ) and wit = fail then wit := [n, AbelianInvariants(G), Size(H)]; fi;
    if not IsInt(eH*eQ/eG) then ok[3] := false; fi;
  od; od; od;
P("x.grp.abelian.exponent.11: abelian G order <= 64, all H: (a) ", ok[1], " (c) ", ok[3], "; first (b) counterexample [|G|, invariants, |H|] ", wit);
P("x.grp.abelian.exponent.12: orders of 2,3,4,5,12 mod 13: ", List([2,3,4,5,12], x -> OrdMod(x,13)), "; generators ", Filtered(UnitsMod(13), x -> OrdMod(x,13)=12), "; 2^4,2^6,2^5,2^7,2^11 mod 13: ", List([4,6,5,7,11], k -> PowerMod(2,k,13)));
P("x.grp.abelian.exponent.13: N_7(n) ", List([1..12], n -> Number(UnitsMod(7), x -> PowerMod(x,n,7)=1)), "; N_13(n) ", List([1..12], n -> Number(UnitsMod(13), x -> PowerMod(x,n,13)=1)), "; formula gcd(n,p-1) for p<60,n<=60: ", ForAll(Filtered([2..60],IsPrime), p -> ForAll([1..60], n -> Number(UnitsMod(p), x -> PowerMod(x,n,p)=1) = Gcd(n,p-1))), "; Z/8 x^2=1 count ", Number(UnitsMod(8), x -> x^2 mod 8 = 1));
P("x.grp.abelian.exponent.14: product of generators mod p for primes 2..200: ", List(Filtered([2..200], IsPrime), p -> [p, Product(Filtered(UnitsMod(p), x -> OrdMod(x,p) = p-1)) mod p]){[1..8]}, " ...; all p>3 give 1: ", ForAll(Filtered([5..200], IsPrime), p -> Product(Filtered(UnitsMod(p), x -> OrdMod(x,p) = p-1)) mod p = 1));
ok := true;;
for n in [1..128] do for G in AbelianOfOrder(n) do
  if Size(Subgroup(G, Filtered(Elements(G), x -> Order(x) = Exponent(G)))) <> n then ok := false; fi;
od; od;
P("x.grp.abelian.exponent.15: abelian G order <= 128 generated by elements of order exp: ", ok, "; S3 elements of order 3 generate a group of order ", Size(Subgroup(S3, Filtered(Elements(S3), x -> Order(x)=3))));
P("#time ", Runtime()-T0);

P("\n===== 02-generators.md");
# d(G) by brute force: least k such that some k elements generate G (small groups only)
DBrute := function(G)
  local k, el, n;
  if Size(G) = 1 then return 0; fi;
  el := Elements(G); n := Size(G);
  k := 1;
  while true do
    if ForAny(Combinations(el, k), c -> Size(Subgroup(G, c)) = n) then return k; fi;
    k := k + 1;
  od;
end;
DAb := G -> Length(InvFactors(G));   # number of invariant factors
# Z/m x Z/n as additive tuples: subgroup generated by vectors
AddSub := function(mods, gens)
  local S, new, v, w, x;
  S := Set([List(mods, x -> 0)]);
  repeat
    new := Set([]);
    for v in S do for w in gens do x := List([1..Length(mods)], i -> (v[i]+w[i]) mod mods[i]);
      if not x in S then AddSet(new, x); fi; od; od;
    S := Union(S, new);
  until new = [];
  return S;
end;
AddOrd := function(mods, v) return Lcm(List([1..Length(mods)], i -> mods[i]/Gcd(mods[i], v[i]))); end;
P("grp.abelian.pair-last-coordinate-in-two-groups: Case 1 HNF of lattice <(1,1),(2,0)> ", HermiteNormalFormIntegerMat([[1,1],[2,0]]), " (index 2 lattice {x+y even} has HNF [[1,1],[0,2]])");
K := AddSub([6,4], [[2,2],[3,0],[0,2]]);;
P("  Case 2: |K| = ", Size(K), "; K = Z/6 x {0,2}: ", K = Set(Cartesian([0..5],[0,2])), "; max element order ", Maximum(List(K, v -> AddOrd([6,4], v))), "; orders of generators ", List([[2,2],[3,0],[0,2]], v -> AddOrd([6,4], v)), "; 3*(2,2) = ", [6 mod 6, 6 mod 4]);
H := AddSub([4,8], [[2,2],[1,6],[3,4]]);;
P("grp.abelian.eg-three-generators-two-suffice: |H| = ", Size(H), " H = Z/4 x {0,2,4,6}: ", H = Set(Cartesian([0..3],[0,2,4,6])), "; second coords ", Set(List(H, v -> v[2])), "; (1,6)-3(2,2) = ", [(1-6) mod 4, (6-6) mod 8], "; (3,4)-2(2,2) = ", [(3-4) mod 4, (4-4) mod 8], "; exp(H) ", Lcm(List(H, v -> AddOrd([4,8], v))), "; orders of gens ", List([[2,2],[1,6],[3,4]], v -> AddOrd([4,8], v)));
P("grp.abelian.eg-bound-attained: d(C_p^n) brute force for p^n <= 32: ", List([[2,1],[2,2],[2,3],[2,4],[3,1],[3,2],[3,3],[5,2]], pn -> [pn, DBrute(ElementaryAbelianGroup(pn[1]^pn[2]))]));
# infinite dihedral and the group B as 2x2 affine matrices [[alpha, beta],[0,1]]: x -> alpha x + beta; lesson composition f g (g first) = matrix product f*g
Aff := function(al, be) return [[al, be],[0,1]]; end;
s := Aff(-1,0);; t := Aff(-1,1);;
P("grp.abelian.false-torsion-generators-finite-nonabelian: s^2=id ", s^2 = s^0, " t^2=id ", t^2 = t^0, "; st = ", s*t, " (x -> x-1); ts = ", t*s, "; tst = ", t*s*t, " (x -> 2-x); (st)^5 = ", (s*t)^5);
P("grp.abelian.product-of-cyclics-covers: products s^a t^b give 4 maps; ts in them? ", t*s in [s^0, s, t, s*t]);
c := (1,2);; u := (5,6)*(1,2,3);; v := (1,2)(3,4);;   # C2 = <(5,6)> on points 5,6
G := Group(u, v);;
V4 := Group((1,2)(3,4),(1,3)(2,4));;
Sub := ClosureGroup(V4, (5,6));;
P("grp.abelian.false-subgroups-of-n-generated-nonabelian: |<u,v>| = ", Size(G), " = |C2 x A4| = 24; u^3 = ", u^3, " u^4 = ", u^4, "; lesson (123)(12)(34)(123)^-1 = ", v^(1,2,3), "; C2xV4 inside: ", IsSubgroup(G, Sub), " invariants ", AbelianInvariants(Sub), " d = ", DBrute(Sub));
a := Aff(1,1);; b := Aff(2,0);;
P("  B: b^-k a b^k for k=0..3: ", List([0..3], k -> (b^-k*a*b^k)[1][2]), "; b a b^-1 a^-1 = a: ", b*a*b^-1*a^-1 = a, "; b^2 a^3 = ", b^2*a^3, " (2^k j = 12); a^3 b^2 = ", a^3*b^2);
P("grp.abelian.false-subgroup-generated-by-multiples-of-generators: det[(1,1),(1,0)] = ", DeterminantMat([[1,1],[1,0]]), "; HNF <(1,1),(2,0)> ", HermiteNormalFormIntegerMat([[1,1],[2,0]]), " = HNF of {x+y even} index ", AbsInt(DeterminantMat([[1,1],[2,0]])));
# irredundant generating sets
Irred := function(G)
  local res, el, k, c;
  res := Set([]); el := Filtered(Elements(G), x -> x <> One(G));
  for k in [1..4] do
    for c in Combinations(el, k) do
      if Size(Subgroup(G, c)) = Size(G) and ForAll([1..k], i -> Size(Subgroup(G, c{Difference([1..k],[i])})) < Size(G)) then AddSet(res, k); fi;
    od;
  od;
  return res;
end;
P("grp.abelian.false-irredundant-generating-set-is-smallest: sizes of irredundant generating sets vs d(G) for all groups of order 2..6: ", List(Filtered([2..6], n -> true), n -> List(AllSmallGroups(n), G -> [StructureDescription(G), Irred(G), DBrute(G)])));
g := CyclicGroup(IsPermGroup,6).1;;
P("  C6: |<g^2>| = ", Order(g^2), " |<g^3>| = ", Order(g^3), " <g^2,g^3> = C6: ", Size(Group(g^2,g^3)) = 6, "; 3*2+2*3 mod 6 = ", (3*2+2*3) mod 6);
# Ex 1
ords := Set([]);;
for n in DivisorsInt(24) do for G in AbelianOfOrder(n) do
  el := Elements(G);;
  for x in Filtered(el, z -> Order(z)=2) do for y in Filtered(el, z -> Order(z)=3) do for z in Filtered(el, z -> Order(z)=4) do
    if Size(Subgroup(G,[x,y,z])) = n then AddSet(ords, n); fi; od; od; od;
od; od;
c := CyclicGroup(IsPermGroup,12).1;;
P("x.grp.abelian.generators.01: |G| for abelian G=<x,y,z>, orders 2,3,4 (over abelian groups of order | 24): ", ords, "; C12: orders of c^6,c^4,c^3 ", List([6,4,3], k -> Order(c^k)), " generate C12: ", Size(Group(c^6,c^4,c^3)) = 12);
P("x.grp.abelian.generators.02: |<c^4, c^6>| in C12 = ", Size(Group(c^4, c^6)), " = <c^2>: ", Group(c^4,c^6) = Group(c^2));
G := AbelianGroup([2,8]);;
P("x.grp.abelian.generators.03: (a) every subgroup of C2xC8 2-generated: ", ForAll(AllSubgroups(G), H -> DAb(H) <= 2), "; (d) abelian groups generated by two elements of order 6: orders ", Set(Flat(List(DivisorsInt(36), n -> List(AbelianOfOrder(n), G -> (function() local el, e6; e6 := Filtered(Elements(G), x -> Order(x)=6); if ForAny(e6, x -> ForAny(e6, y -> Size(Subgroup(G,[x,y])) = n)) then return n; else return []; fi; end)())))), " (all divide 36)");
P("x.grp.abelian.generators.04: HNF of <(3,1),(1,3),(2,2)> = ", HermiteNormalFormIntegerMat([[3,1],[1,3],[2,2]]), "; HNF of <(3,1),(4,0)> = ", HermiteNormalFormIntegerMat([[3,1],[4,0]]), "; index ", AbsInt(DeterminantMat([[3,1],[4,0]])), "; (1,1) in H: ", SolutionIntMat([[3,1],[1,3],[2,2]], [1,1]) <> fail, "; (5,7) in H: ", SolutionIntMat([[3,1],[1,3],[2,2]], [5,7]) <> fail, "; 7(3,1)-4(4,0) = ", 7*[3,1]-4*[4,0], "; Smith form ", SmithNormalFormIntegerMat([[3,1],[1,3],[2,2]]));
P("x.grp.abelian.generators.05: kernel of x+2y+3z: NullspaceIntMat basis ", NullspaceIntMat([[1],[2],[3]]), "; HNF same lattice as <(-2,1,0),(-3,0,1)>: ", HermiteNormalFormIntegerMat(NullspaceIntMat([[1],[2],[3]])) = HermiteNormalFormIntegerMat([[-2,1,0],[-3,0,1]]));
ords := Set([]);;
for n in [1..16] do for G in AbelianOfOrder(n) do
  e2 := Filtered(Elements(G), x -> Order(x)=2);;
  for x in e2 do for y in e2 do if Size(Subgroup(G,[x,y])) = n then AddSet(ords, n); fi; od; od;
od; od;
P("x.grp.abelian.generators.09: (a) orders of abelian groups generated by two involutions (order <= 16): ", ords, "; (b) D_n generated by s and rs for n=3..12: ", List([3..12], n -> (function() local D, r, s; r := PermList(Concatenation([2..n],[1])); s := PermList(List([1..n], i -> ((n+2-i-1) mod n)+1)); D := Group(r,s); return [Order(s), Order(LP([r,s])), Size(Group(s, LP([r,s]))) = 2*n]; end)()));
P("x.grp.abelian.generators.13: d(Cm x Cn) table (brute force), rows m=1..6:");
for m in [1..6] do P("    ", List([1..6], n -> DBrute(AbelianGroup([m,n])))); od;
P("  conjecture d = 0/1/2 by gcd holds for m,n<=12 (invariant-factor count): ", ForAll([1..12], m -> ForAll([1..12], n -> DAb(AbelianGroup([m,n])) = (function() if m*n=1 then return 0; elif Gcd(m,n)=1 then return 1; else return 2; fi; end)())), "; d(C2xC4xC6) ", DBrute(AbelianGroup([2,4,6])), " d(C2xC3xC5) ", DBrute(AbelianGroup([2,3,5])));
# Ex 16 sweep
Is2Gen := function(H) local el; if Size(H) <= 2 then return true; fi; el := Elements(H);
  return ForAny(el, x -> ForAny(el, y -> Size(Subgroup(H,[x,y])) = Size(H))); end;
first := fail;;
for n in [1..16] do for G in AllSmallGroups(n) do
  if first = fail and Is2Gen(G) and ForAny(AllSubgroups(G), H -> not Is2Gen(H)) then first := [n, IdGroup(G), StructureDescription(G)]; fi;
od; od;
P("x.grp.abelian.generators.16: smallest 2-generated group with a non-2-generated subgroup (sweep orders 1..16): ", first);
N := ElementaryAbelianGroup(IsPermGroup, 4);;   # on points 1..4: generated by (1,2),(3,4)
x := (1,2);; y := (1,3,2,4)(5,6,7,8);;          # y^4 = e; y swaps (1,2) and (3,4) by conjugation
G := Group(x, y);;
P("  N x| C4 with swap: |G| = ", Size(G), " Id ", IdGroup(G), " y x y^-1 = ", x^(y^-1), "; C2^3 subgroup <(1,2),(3,4),y^2>: ", AbelianInvariants(Group((1,2),(3,4),y^2)), " size ", Size(Group((1,2),(3,4),y^2)), " in G: ", IsSubgroup(G, Group((1,2),(3,4),y^2)), "; Is2Gen of it: ", Is2Gen(Group((1,2),(3,4),y^2)), "; same Id as sweep: ", IdGroup(G) = first[2]);
ok := true;;
for n in [1..200] do for G in AbelianOfOrder(n) do if not IsInt(Exponent(G)^DAb(G)/n) then ok := false; fi; od; od;
P("grp.abelian.order-divides-power-of-exponent: |G| divides exp(G)^d(G), abelian order <= 200: ", ok);
P("#time ", Runtime()-T0);

P("\n===== 03-converse-of-lagrange.md");
SubOrders := G -> Set(List(ConjugacyClassesSubgroups(G), c -> Size(Representative(c))));
IsCLT := G -> SubOrders(G) = DivisorsInt(Size(G));
NumSubsOfOrder := function(G, d) return Sum(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = d), Size); end;
SubCountRow := G -> List(DivisorsInt(Size(G)), d -> [d, NumSubsOfOrder(G, d)]);
G := AbelianGroup([2,6]);;
P("grp.abelian.pair-c2xc6-and-a4: C2xC6 subgroup counts [order, number] ", SubCountRow(G), "; element order hist ", OrdersHist(G));
A4 := AlternatingGroup(4);;
P("  A4 subgroup counts ", SubCountRow(A4));
Hh := [(), (1,2)(3,4)];; Kk := [(), (1,2,3), (1,3,2)];;
HK := Set(List(Cartesian(Hh, Kk), hk -> LP(hk)));; KH := Set(List(Cartesian(Kk, Hh), kh -> LP(kh)));;
P("  A4: lesson HK (right-to-left) = ", HK, " (lesson lists e,(123),(132),(12)(34),(243),(143)); |HK| = ", Size(HK), "; HK subgroup? ", Size(Group(HK)) = 6, "; lesson (123)(12)(34) = ", LP([(1,2,3),(1,2)(3,4)]), " in HK? ", LP([(1,2,3),(1,2)(3,4)]) in HK);
a := Image(Embedding(DirectProduct(CyclicGroup(IsPermGroup,2), CyclicGroup(IsPermGroup,6)),1), CyclicGroup(IsPermGroup,2).1);;
# Case 1 in an abelian pc group with explicit generators a (order 2), b (order 6)
F := FreeGroup("a","b");; G := F/[F.1^2, F.2^6, Comm(F.1,F.2)];; a := G.1;; b := G.2;;
HKset := Set(List(Cartesian([One(G), a], [One(G), b^2, b^4]), x -> x[1]*x[2]));;
P("  C2xC6: HK = <ab^2>? ", HKset = Set(Elements(Subgroup(G,[a*b^2]))), "; |<ab^2>| = ", Order(a*b^2), "; order-6 elements b,b^5,ab,ab^2,ab^4,ab^5: ", List([b,b^5,a*b,a*b^2,a*b^4,a*b^5], Order), " ; <b>,<ab>,<ab^2> distinct: ", Size(Set([Subgroup(G,[b]), Subgroup(G,[a*b]), Subgroup(G,[a*b^2])])));
# eg-chain-in-c4xc6
F := FreeGroup("a","b");; G := F/[F.1^4, F.2^6, Comm(F.1,F.2)];; a := G.1;; b := G.2;;
P("grp.abelian.eg-chain-in-c4xc6: elements of order 2 ", Filtered(Elements(G), x -> Order(x)=2), "; |<a^2,b^3>| ", Size(Subgroup(G,[a^2,b^3])), " |<a,b^3>| ", Size(Subgroup(G,[a,b^3])), "; number of subgroups of order 8: ", Number(AllSubgroups(G), H -> Size(H)=8), "; G_2 = 2-power elements: ", Size(Filtered(Elements(G), x -> IsPrimePowerInt(Order(x)) and IsEvenInt(Order(x)) or Order(x)=1)), " = <a,b^3>: ", Set(Filtered(Elements(G), x -> Order(x) in [1,2,4,8])) = Set(Elements(Subgroup(G,[a,b^3]))));
G2 := Subgroup(G,[a,b^3]);;
P("  Proof B: |G2[2]| = ", Number(Elements(G2), x -> x^2 = One(G)), "; G2^2 = ", Size(Subgroup(G, List(Elements(G2), x -> x^2))), " = <a^2>: ", Subgroup(G, List(Elements(G2), x -> x^2)) = Subgroup(G,[a^2]), "; |<a^2,b>| = ", Size(Subgroup(G,[a^2,b])), "; |G3| = |<b^2>| = ", Order(b^2));
P("grp.abelian.eg-a4-not-clt: subgroup orders of A4 ", SubOrders(A4), "; |Z(A4)| = ", Size(Centre(A4)), "; |C((123))| = ", Size(Centralizer(A4,(1,2,3))), " |C((12)(34))| = ", Size(Centralizer(A4,(1,2)(3,4))), " = V: ", Centralizer(A4,(1,2)(3,4)) = Group((1,2)(3,4),(1,3)(2,4)), "; every 3-cycle a square: ", ForAll(Filtered(Elements(A4), x -> Order(x)=3), x -> x = (x^2)^2));
S4 := SymmetricGroup(4);;
P("grp.abelian.eg-s4-is-clt: subgroup orders ", SubOrders(S4), " CLT ", IsCLT(S4), "; listed subgroups orders: ", List([Group((1,2)), Group((1,2,3)), Group((1,2,3,4)), Stabilizer(S4,4), Group((1,2,3,4),(1,3)), A4], Size), "; |Z(S4)| = ", Size(Centre(S4)));
P("grp.abelian.false-converse-of-lagrange-nonabelian: lesson (124)(12)(34)(124)^-1 = ", (1,2)(3,4)^(1,2,4), "; (12)(34)(123)(12)(34)^-1 = ", (1,2,3)^((1,2)(3,4)), "; normal subgroups of order 2 or 3 in A4: ", Number(NormalSubgroups(A4), N -> Size(N) in [2,3]), "; 3-power-order elements: ", Number(Elements(A4), x -> Order(x) in [1,3]));
P("grp.abelian.false-subgroup-of-given-order-unique: V4 subgroups of order 2: ", NumSubsOfOrder(ElementaryAbelianGroup(4), 2), "; C2xC6 of order 2 and 6: ", [NumSubsOfOrder(AbelianGroup([2,6]),2), NumSubsOfOrder(AbelianGroup([2,6]),6)]);
P("grp.abelian.false-cyclic-subgroup-of-every-order: V4 element orders ", OrdersHist(ElementaryAbelianGroup(4)), " CLT ", IsCLT(ElementaryAbelianGroup(4)));
c := (5,6);; G := Group((1,2,3),(1,2)(3,4),c);;
P("grp.abelian.false-clt-passes-to-subgroups-and-quotients: A4xC2 subgroup orders ", SubOrders(G), " CLT ", IsCLT(G), "; |<((123),c)>| = ", Order((1,2,3)*c), "; quotient by C2 ~ A4: ", IdGroup(G/Group(c)) = IdGroup(A4), "; S4 CLT ", IsCLT(S4), " A4 CLT ", IsCLT(A4));
ok := true;; okInt := true;;
for n in [1..100] do for G in AbelianOfOrder(n) do if not IsCLT(G) then ok := false; fi; od; od;
for n in [1..32] do for G in AbelianOfOrder(n) do
  L := AllSubgroups(G);;
  for H in L do for K in L do if IsSubgroup(K,H) then
    if not ForAll(DivisorsInt(Size(K)/Size(H)), d -> ForAny(L, M -> IsSubgroup(K,M) and IsSubgroup(M,H) and Size(M) = d*Size(H))) then okInt := false; fi;
  fi; od; od; od; od;
P("grp.abelian.converse-of-lagrange: every abelian group of order <= 100 is CLT: ", ok, "; grp.abelian.intermediate-subgroups, abelian order <= 32: ", okInt);
ok := true;;
for n in [1..200] do for G in AbelianOfOrder(n) do for p in PrimeDivisors(n) do if n > 1 and not ForAny(Elements(G), x -> Order(x) = p) then ok := false; fi; od; od; od;
P("grp.abelian.cauchy-abelian: abelian order <= 200: ", ok);
# CLT remark sweep (i),(ii),(iii)
r := [true, true, true];; nonCLT := [];;
for n in Difference([1..80], [64]) do for G in AllSmallGroups(n) do
  clt := IsCLT(G);;
  if not clt then Add(nonCLT, IdGroup(G)); fi;
  if IsSupersolvable(G) and not clt then r[1] := false; fi;
  if clt and not IsSolvable(G) then r[2] := false; fi;
  if Index(G, Centre(G)) < 12 and not clt then r[3] := false; fi;
od; od;
P("grp.abelian.clt-groups remark: all groups of order <= 80 except 64: (i) supersolvable => CLT ", r[1], "; (ii) CLT => solvable ", r[2], "; (iii) [G:Z]<12 => CLT ", r[3], "; non-CLT groups: ", Length(nonCLT), ", the first: ", nonCLT{[1..Minimum(6,Length(nonCLT))]});
P("  S4 supersolvable? ", IsSupersolvable(S4), "; A4 solvable ", IsSolvable(A4), " supersolvable ", IsSupersolvable(A4));
Hq := QuaternionAlgebra(Rationals);; bq := Basis(Hq);;
P("  Q8: (ij)^2 = ", (bq[2]*bq[3])^2, ", i^2 j^2 = ", bq[2]^2*bq[3]^2, "; UT(3,3): order ", Size(Group([[1,1,0],[0,1,0],[0,0,1]]*Z(3)^0, [[1,0,0],[0,1,1],[0,0,1]]*Z(3)^0)), " exponent ", Exponent(Group([[1,1,0],[0,1,0],[0,0,1]]*Z(3)^0, [[1,0,0],[0,1,1],[0,0,1]]*Z(3)^0)), " abelian ", IsAbelian(Group([[1,1,0],[0,1,0],[0,0,1]]*Z(3)^0, [[1,0,0],[0,1,1],[0,0,1]]*Z(3)^0)));
F := FreeGroup("a","b");; G := F/[F.1^2, F.2^4, Comm(F.1,F.2)];; a := G.1;; b := G.2;;
P("x.grp.abelian.converse-of-lagrange.01: C2xC4: order-2 subgroups ", NumSubsOfOrder(G,2), " order-4 subgroups ", NumSubsOfOrder(G,4), " of which cyclic ", Number(Filtered(AllSubgroups(G), H -> Size(H)=4), IsCyclic), "; <ab> = {e,ab,b^2,ab^3}: ", Set(Elements(Subgroup(G,[a*b]))) = Set([One(G), a*b, b^2, a*b^3]), "; order-2 elements a,b^2,ab^2: ", List([a,b^2,a*b^2], Order));
P("x.grp.abelian.converse-of-lagrange.02: C2^3 subgroups of order 2 and 4: ", [NumSubsOfOrder(ElementaryAbelianGroup(8),2), NumSubsOfOrder(ElementaryAbelianGroup(8),4)]);
P("x.grp.abelian.converse-of-lagrange.03: abelian order 30: subgroup of order 15 ", ForAll(AbelianOfOrder(30), G -> 15 in SubOrders(G)), ", element of order 15 ", ForAll(AbelianOfOrder(30), G -> 15 in List(Elements(G), Order)), "; abelian order 16 with element of order 8: ", List(AbelianOfOrder(16), G -> [AbelianInvariants(G), 8 in List(Elements(G), Order)]), "; subgroup of order 8: ", ForAll(AbelianOfOrder(16), G -> 8 in SubOrders(G)));
ok := true;; cntp := 0;;
for n1 in [1..12] do for n2 in [n1..Int(60/n1)] do
  for A in Filtered(AllSmallGroups(n1), IsCLT) do for B in Filtered(AllSmallGroups(n2), IsCLT) do
    cntp := cntp + 1; if not IsCLT(DirectProduct(A,B)) then ok := false; fi; od; od; od; od;
P("x.grp.abelian.converse-of-lagrange.04: (a) A x B CLT for CLT A, B with |A||B| <= 60 (", cntp, " pairs): ", ok, "; (b) A4 proper subgroups all CLT: ", ForAll(Filtered(AllSubgroups(A4), H -> Size(H) < 12), IsCLT), " A4 CLT ", IsCLT(A4), "; (c) all groups of order 2p CLT, p odd prime <= 47: ", ForAll(Filtered([3..47], IsPrime), p -> ForAll(AllSmallGroups(2*p), IsCLT)));
first := fail;;
for n in [1..12] do for G in AbelianOfOrder(n) do if first = fail and not IsCyclic(G) then
  u := Filtered(DivisorsInt(n), d -> d > 1 and d < n and NumSubsOfOrder(G,d) = 1);
  if u <> [] then first := [n, AbelianInvariants(G), u]; fi; fi; od; od;
P("x.grp.abelian.converse-of-lagrange.05: smallest non-cyclic abelian group with a unique subgroup of some order 1<d<|G|: [n, invariants, d's] ", first, "; counts in C2xC2, C2xC4, C2^3, C3xC3: ", List([[2,2],[2,4],[2,2,2],[3,3]], l -> SubCountRow(AbelianGroup(l))));
first := fail;;
for n in [1..12] do for G in AllSmallGroups(n) do if first = fail and not IsCLT(G) then first := [n, StructureDescription(G)]; fi; od; od;
P("x.grp.abelian.converse-of-lagrange.06: smallest non-CLT group ", first, "; order 12: ", List(AllSmallGroups(12), G -> [StructureDescription(G), IsCLT(G)]));
g := CyclicGroup(IsPermGroup,6).1;;
P("x.grp.abelian.converse-of-lagrange.07: C6, b=g: |g| = ", Order(g), "; g^2 in <g^2>: true; g^3 order ", Order(g^3));
P("x.grp.abelian.converse-of-lagrange.08: line G witness C4/N order ", Size(CyclicGroup(4))/2);
H := Group((1,2,3));;
P("x.grp.abelian.converse-of-lagrange.10: (c) A4, H=<(123)>: index ", Index(A4,H), ", subgroups strictly between: ", Number(AllSubgroups(A4), L -> IsSubgroup(L,H) and Size(L) > 3 and Size(L) < 12));
ok := true;;
for n in Difference([1..80], [64]) do for G in AllSmallGroups(n) do
  ccs := List(ConjugacyClassesSubgroups(G), c -> [Size(Representative(c)), Size(c)]);
  if IsCyclic(G) <> ForAll(DivisorsInt(n), d -> Sum(Filtered(ccs, c -> c[1] = d), c -> c[2]) <= 1) then ok := false; fi; od; od;
P("x.grp.abelian.converse-of-lagrange.11: all groups of order <= 80 except 64: cyclic iff at most one subgroup of each order: ", ok);
ok := true;;
for n in [2..100] do for G in AbelianOfOrder(n) do for p in PrimeDivisors(n) do
  Gp := Subgroup(G, List(Elements(G), x -> x^p));;
  if Gp = G or not ForAny(AllSubgroups(G), M -> Index(G,M) = p and IsSubgroup(M,Gp)) then ok := false; fi; od; od; od;
P("x.grp.abelian.converse-of-lagrange.12: abelian order <= 100: G^p proper and in a subgroup of index p: ", ok);
S := SL(2,3);;
P("x.grp.abelian.converse-of-lagrange.13: SL(2,3) order ", Size(S), " element order hist ", OrdersHist(S), " |Z| ", Size(Centre(S)), " subgroup orders ", SubOrders(S), " index of centre ", Index(S, Centre(S)), "; elements of order 6: ", Number(Elements(S), x -> Order(x)=6));
UniqueDivs := G -> Filtered(DivisorsInt(Size(G)), d -> NumSubsOfOrder(G,d) = 1);
P("x.grp.abelian.converse-of-lagrange.14: (a) C2xC6 ", UniqueDivs(AbelianGroup([2,6])), "; C2xC4 ", UniqueDivs(AbelianGroup([2,4])), "; C2xC4xC3 ", UniqueDivs(AbelianGroup([2,4,3])));
Conj14 := function(G, d)
  local n, p, np, ap, Gp;
  n := Size(G);
  for p in PrimeDivisors(n) do
    np := p^Number(FactorsInt(n), q -> q = p); ap := p^Number(FactorsInt(d), q -> q = p);
    if d = 1 then ap := 1; fi;
    Gp := SylowSubgroup(G, p);
    if ap <> 1 and ap <> np and not IsCyclic(Gp) then return false; fi;
  od;
  return true;
end;
ok := true;;
for n in [2..100] do for G in AbelianOfOrder(n) do
  ccs := List(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)));
  for d in DivisorsInt(n) do
  if (Number(ccs, x -> x = d) = 1) <> Conj14(G,d) then ok := false; fi; od; od; od;
P("  (b)/(c) conjecture holds for all abelian groups of order <= 100: ", ok);
F := FreeGroup("a","b");; G := F/[F.1^3, F.2^9, Comm(F.1,F.2)];; a := G.1;; b := G.2;;
L9 := Filtered(AllSubgroups(G), H -> Size(H) = 9);;
P("x.grp.abelian.converse-of-lagrange.15: C3xC9 subgroups of order 9: ", Length(L9), ", cyclic: ", Number(L9, IsCyclic), "; listed <b>,<ab>,<a^2b>,<a,b^3> are these: ", Set(L9) = Set([Subgroup(G,[b]), Subgroup(G,[a*b]), Subgroup(G,[a^2*b]), Subgroup(G,[a,b^3])]), "; elements of order 9: ", Number(Elements(G), x -> Order(x)=9));
P("#time ", Runtime()-T0);

P("\n===== 04-primary-decomposition.md");
P("grp.abelian.pair-z12-and-units-mod-21: Z/12 sums table rows ", List([0,4,8], a -> List([0,3,6,9], b -> (a+b) mod 12)), " all distinct: ", Size(Set(Flat(List([0,4,8], a -> List([0,3,6,9], b -> (a+b) mod 12))))) = 12);
U21 := UnitsMod(21);;
P("  units mod 21 ", U21, "; x^4=1: ", Filtered(U21, x -> PowerMod(x,4,21)=1), "; x^3=1: ", Filtered(U21, x -> PowerMod(x,3,21)=1), "; products table ", List([1,8,13,20], a -> List([1,4,16], b -> a*b mod 21)), " distinct: ", Size(Set(Flat(List([1,8,13,20], a -> List([1,4,16], b -> a*b mod 21))))) = 12);
P("  4*7 mod 12 = ", 4*7 mod 12, ", 9*7 mod 12 = ", 9*7 mod 12, "; 2^4 mod 21 = ", PowerMod(2,4,21), ", 2^9 mod 21 = ", PowerMod(2,9,21), "; element of order 4 mod 21? ", ForAny(U21, x -> OrdMod(x,21)=4), "; 8*16 mod 21 = ", 8*16 mod 21);
P("grp.abelian.eg-units-mod-21: [x, ord, x^9, x^4] ", List(U21, x -> [x, OrdMod(x,21), PowerMod(x,9,21), PowerMod(x,4,21)]), "; x^-8 = x^4: ", ForAll(U21, x -> PowerMod(x,-8,21) = PowerMod(x,4,21)), "; structure ", AbelianInvariants(Units(ZmodnZ(21))), "; 3*3+4*(-2) = ", 3*3+4*(-2));
g := CyclicGroup(IsPermGroup,360).1;;
P("grp.abelian.eg-cyclic-primary-parts: n=360: q_i = ", [360/8, 360/9, 360/5], ", orders of g^45, g^40, g^72: ", List([45,40,72], k -> Order(g^k)));
Fr := x -> x - Int(x) + (function() if x - Int(x) < 0 then return 1; else return 0; fi; end)();   # representative in [0,1)
P("grp.abelian.eg-q-mod-z-primary: 1/6: 3*(1/6) = ", Fr(3*1/6), ", -2*(1/6) = ", Fr(-2*1/6), ", sum = ", Fr(1/2+2/3), "; 7/12: 9*(7/12) = ", Fr(9*7/12), ", -8*(7/12) = ", Fr(-8*7/12), ", sum = ", Fr(1/4+1/3), "; 1 = 3*3-2*4: ", 3*3-2*4, "; 1 = 3-2: true");
S3 := SymmetricGroup(3);;
GN := n -> Filtered(Elements(S3), x -> x^n = ());;
GP := n -> Set(List(Elements(S3), x -> x^n));;
IsSubgrSet := {G, S} -> Size(Subgroup(G, S)) = Size(S);
P("grp.abelian.false-primary-parts-nonabelian: S3 2-power elements ", GN(2), " subgroup? ", IsSubgrSet(S3, GN(2)), "; lesson (12)(13) = ", LP([(1,2),(1,3)]), " its square ", LP([(1,2),(1,3)])^2, "; 3-power elements subgroup? ", IsSubgrSet(S3, GN(3)), "; groups of order < 6 abelian: ", ForAll([1..5], n -> ForAll(AllSmallGroups(n), IsAbelian)));
P("grp.abelian.false-power-map-homomorphism-nonabelian: S3: G[2] ", GN(2), " subgroup ", IsSubgrSet(S3, GN(2)), "; G^2 ", GP(2), " subgroup ", IsSubgrSet(S3, GP(2)), "; G[3] ", GN(3), " subgroup ", IsSubgrSet(S3, GN(3)), "; G^3 ", GP(3), " subgroup ", IsSubgrSet(S3, GP(3)));
V := ElementaryAbelianGroup(IsPermGroup, 4);; x := V.1;; y := V.2;;
P("grp.abelian.false-pairwise-trivial-intersections: x*y*xy = ", x*y*(x*y), "; product map H1xH2xH3 -> V4 image size ", Size(Set(List(Cartesian([One(V),x],[One(V),y],[One(V),x*y]), Product))), " from 8 elements");
CycDecomps := function(G, o1, o2)
  local A, B, c;
  A := Filtered(AllSubgroups(G), H -> IsCyclic(H) and Size(H) = o1);
  B := Filtered(AllSubgroups(G), H -> IsCyclic(H) and Size(H) = o2);
  c := Set([]);
  for a in A do for b in B do if a <> b and Size(Intersection(a,b)) = 1 and Size(a)*Size(b) = Size(G) then AddSet(c, Set([a,b])); fi; od; od;
  return Length(c);
end;
P("grp.abelian.false-cyclic-decomposition-unique: decompositions of C2xC2 into two cyclic subgroups of order 2: ", CycDecomps(AbelianGroup([2,2]),2,2), "; of C4xC2 into C4 x C2: ", CycDecomps(AbelianGroup([4,2]),4,2), "; cyclic subgroups of order 4 in C4xC2: ", Number(AllSubgroups(AbelianGroup([4,2])), H -> Size(H)=4 and IsCyclic(H)), ", subgroups of order 2: ", Number(AllSubgroups(AbelianGroup([4,2])), H -> Size(H)=2));
ok := [true,true,true];;
for n in [1..100] do for G in AbelianOfOrder(n) do
  el := Elements(G);;
  for k in DivisorsInt(Exponent(G)) do
    Gk := Filtered(el, z -> z^k = One(G));; Pk := Set(List(el, z -> z^k));;
    if Length(Gk) * Length(Pk) <> n then ok[1] := false; fi;
  od;
  for p in PrimeDivisors(n) do
    Ap := Filtered(el, z -> IsPrimePowerInt(Order(z)) and Order(z) mod p = 0 or Order(z) = 1);;
    if n > 1 and Length(Ap) <> p^Number(FactorsInt(n), q -> q = p) then ok[2] := false; fi;
  od;
  for m in DivisorsInt(n) do mm := n/m;; if Gcd(m,mm) = 1 then
    Am := Set(Filtered(el, z -> z^m = One(G)));; An := Set(List(el, z -> z^mm));;
    if Am <> An or Length(Am) <> m then ok[3] := false; fi; fi; od;
od; od;
P("grp.abelian.power-and-torsion-subgroups / primary-decomposition / coprime-splitting: abelian order <= 100: |G[k]||G^k| = |G| ", ok[1], "; |A_p| = p^e ", ok[2], "; A[m] = A^n with |A[m]| = m for coprime mn = |A| ", ok[3]);
F := FreeGroup("x","y");; G := F/[F.1^12, F.2^18, Comm(F.1,F.2)];; x := G.1;; y := G.2;;
A2 := Filtered(Elements(G), z -> z^8 = One(G));; A3 := Filtered(Elements(G), z -> z^27 = One(G));;
P("x.grp.abelian.primary-decomposition.01: |A_2| = ", Length(A2), " = <x^3,y^9>: ", Set(A2) = Set(Elements(Subgroup(G,[x^3,y^9]))), " orders ", [Order(x^3), Order(y^9)], "; |A_3| = ", Length(A3), " = <x^4,y^2>: ", Set(A3) = Set(Elements(Subgroup(G,[x^4,y^2]))), " orders ", [Order(x^4), Order(y^2)], "; element of order 8: ", ForAny(Elements(G), z -> Order(z) = 8), "; max order in A_2: ", Maximum(List(A2, Order)));
U35 := UnitsMod(35);;
P("x.grp.abelian.primary-decomposition.02: A_2 = ", Filtered(U35, z -> PowerMod(z,8,35)=1), " A_3 = ", Filtered(U35, z -> PowerMod(z,3,35)=1), "; 2^9 = ", PowerMod(2,9,35), " 2^-8 = ", PowerMod(2,-8,35), " 22*16 = ", 22*16 mod 35, " orders ", [OrdMod(22,35), OrdMod(16,35), OrdMod(2,35)], " 22^2 = ", 22^2 mod 35);
ok := [true, true];; w := [];;
for n in [1..200] do for G in AbelianOfOrder(n) do
  inv := Number(Elements(G), z -> Order(z) = 2);;
  if n mod 4 = 2 and inv <> 1 then ok[1] := false; fi;
  if n mod 9 = 0 and Number(Elements(G), z -> IsPrimePowerInt(Order(z)) and Order(z) mod 3 = 0 or Order(z)=1) < 9 then ok[2] := false; fi;
od; od;
P("x.grp.abelian.primary-decomposition.03: abelian order <= 200: (a) |A| = 2m, m odd => one involution ", ok[1], "; (c) 9 | |A| => |A_3| >= 9 ", ok[2], "; (b) V4 involutions ", Number(Elements(AbelianGroup([2,2])), z -> Order(z) = 2), "; (d) C3xC3 has element of order 9: ", 9 in List(Elements(AbelianGroup([3,3])), Order));
prods := List(Cartesian(GN(2), GN(3)), ab -> LP(ab));;
P("x.grp.abelian.primary-decomposition.06: S3, multiplicities of ab (a in G[2], b in G[3], lesson order) ", Collected(List(prods, z -> [z, Order(z)])), "; with GAP order a*b ", Collected(List(Cartesian(GN(2), GN(3)), ab -> Order(ab[1]*ab[2]))), "; g = g^-2 * g^3 for all g: ", ForAll(Elements(S3), g -> g = LP([g^-2, g^3])));
G := AbelianGroup([2,4,3,9]);;
P("x.grp.abelian.primary-decomposition.07: C2xC4xC3xC9: elements of order 6: ", Number(Elements(G), z -> Order(z)=6), ", of order 36: ", Number(Elements(G), z -> Order(z)=36));
G := AbelianGroup([4,3]);;
P("x.grp.abelian.primary-decomposition.08: (a) sweep abelian order <= 100: H = prod (H cap A_p): ", ForAll([1..100], n -> ForAll(AbelianOfOrder(n), A -> ForAll(AllSubgroups(A), H -> Size(H) = Product(List(PrimeDivisors(n), p -> Size(Intersection(H, SylowSubgroup(A,p))))) ))), "; (b) V4 subgroups ", Length(AllSubgroups(AbelianGroup([2,2]))), " vs products H1xH2: 4; (c) C4xC3 subgroups ", Length(AllSubgroups(G)), " = 3*2 products: ", Length(AllSubgroups(G)) = 6);
P("x.grp.abelian.primary-decomposition.12: subgroups of C6xC2: ", Length(AllSubgroups(AbelianGroup([6,2]))), ", of C6xC10: ", Length(AllSubgroups(AbelianGroup([6,10]))), "; V4 subgroups ", Length(AllSubgroups(AbelianGroup([2,2]))));
ok := true;;
for n in [2..60] do for G in AbelianOfOrder(n) do
  if Size(AutomorphismGroup(G)) <> Product(List(PrimeDivisors(n), p -> Size(AutomorphismGroup(SylowSubgroup(G,p))))) then ok := false; fi; od; od;
P("x.grp.abelian.primary-decomposition.13: |Aut(C2xC6)| = ", Size(AutomorphismGroup(AbelianGroup([2,6]))), ", |Aut(C12)| = ", Size(AutomorphismGroup(CyclicGroup(12))), "; |Aut| multiplicative over primary parts, abelian order <= 60: ", ok, "; units mod 12 ", UnitsMod(12));
IsHomPow := {G, n} -> ForAll(Elements(G), a -> ForAll(Elements(G), b -> (a*b)^n = a^n*b^n));
Q8 := QuaternionGroup(8);;
P("x.grp.abelian.primary-decomposition.14: (b) n in 1..12 with g->g^n a hom of S3: ", Filtered([1..12], n -> IsHomPow(S3,n)), "; (c) Q8: |G[2]| = ", Number(Elements(Q8), z -> z^2 = One(Q8)), " |G^2| = ", Size(Set(List(Elements(Q8), z -> z^2))), "; n in 1..12 with hom of Q8: ", Filtered([1..12], n -> IsHomPow(Q8,n)), "; squaring hom => abelian, groups order <= 32: ", ForAll([1..32], n -> ForAll(AllSmallGroups(n), G -> not IsHomPow(G,2) or IsAbelian(G))));
ok := true;;
for n in [1..100] do for G in AllSmallGroups(n) do
  allsub := ForAll(PrimeDivisors(n), p -> n = 1 or IsSubgrSet(G, Filtered(Elements(G), z -> Order(z) = 1 or (IsPrimePowerInt(Order(z)) and Order(z) mod p = 0))));
  if allsub <> IsNilpotentGroup(G) then ok := false; fi;
  if allsub and n > 1 and IdGroup(DirectProduct(List(PrimeDivisors(n), p -> SylowSubgroup(G,p)))) <> IdGroup(G) then ok := false; fi;
od; od;
P("x.grp.abelian.primary-decomposition.15: all groups order <= 100: every G_p a subgroup <=> nilpotent, and then G = prod G_p: ", ok);
P("#time ", Runtime()-T0);

P("\n===== 05-p-groups.md");
ComplsOf := function(G, H) return Filtered(AllSubgroups(G), K -> Size(K)*Size(H) = Size(G) and Size(Intersection(K,H)) = 1); end;
F := FreeGroup("x","y");; G := F/[F.1^4, F.2^2, Comm(F.1,F.2)];; x := G.1;; y := G.2;; G := Image(IsomorphismPermGroup(G));;
# use a pc version to keep the words x, y
G := AbelianGroup([4,2]);; x := G.1;; y := G.2;;
P("grp.abelian.pair-c4-x-c2-and-units-mod-16: C4xC2 orders of x,x^3,xy,x^3y: ", List([x,x^3,x*y,x^3*y], Order), " of x^2,y,x^2y: ", List([x^2,y,x^2*y], Order), "; subgroups of order 2 / 4: ", [Number(AllSubgroups(G), H -> Size(H)=2), Number(AllSubgroups(G), H -> Size(H)=4)], "; complements of <x>: ", Set(List(ComplsOf(G, Subgroup(G,[x])), K -> Elements(K))), "; complements of <x^2>: ", Length(ComplsOf(G, Subgroup(G,[x^2]))));
U16 := UnitsMod(16);;
P("  units mod 16 ", U16, " orders ", List(U16, z -> OrdMod(z,16)), "; powers of 3: ", List([1..4], k -> PowerMod(3,k,16)), "; 15*{1,3,9,11} = ", List([1,3,9,11], z -> 15*z mod 16), "; subgroups of order 4 (as sets): ", Set(Filtered(Combinations(U16, 4), S -> 1 in S and ForAll(S, a -> ForAll(S, b -> a*b mod 16 in S)))));
UG := Units(ZmodnZ(16));; el := z -> ZmodnZObj(z,16);;
P("  complements of <3> (as integer sets): ", Set(List(ComplsOf(UG, Subgroup(UG,[el(3)])), K -> Set(List(Elements(K), Int)))), "; complements of <9>: ", Length(ComplsOf(UG, Subgroup(UG,[el(9)]))), "; of <5>: ", Set(List(ComplsOf(UG, Subgroup(UG,[el(5)])), K -> Set(List(Elements(K), Int)))));
P("grp.abelian.eg-units-mod-16: coset 5<3> = ", List([1,3,9,11], z -> 5*z mod 16), "; 5^2 = ", 25 mod 16, "; 5*3^-1 = 5*11 = ", 55 mod 16, "; 7 = 3^3*5? ", (27*5) mod 16, "; 15 = 3*5? ", 15 mod 16, "; F(7) with w=3: 3^4 = ", PowerMod(3,4,16), "; F(15) with w=11: 3*11 = ", 33 mod 16, "; 11^2 = ", 121 mod 16, "; <5> = ", Set(List([0..3], k -> PowerMod(5,k,16))));
F := FreeGroup("x","y");; B := F/[F.1^8, F.2^4, Comm(F.1,F.2)];;
hom := NaturalHomomorphismByNormalSubgroup(B, Subgroup(B, [B.1^4*B.2^2]));; Q := Image(hom);; xb := Image(hom, B.1);; yb := Image(hom, B.2);;
w := Image(hom, B.1^6*B.2);;
P("grp.abelian.eg-split-a-quotient: |Q| = ", Size(Q), " |xbar| = ", Order(xb), " |ybar| = ", Order(yb), "; ybar^2 = xbar^4: ", yb^2 = xb^4, "; ybar in <xbar>: ", yb in Subgroup(Q,[xb]), "; w = xbar^6 ybar order ", Order(w), " w = ybar xbar^-2: ", w = yb*xb^-2, "; Q invariants ", AbelianInvariants(Q), "; complements of <xbar>: ", Length(ComplsOf(Q, Subgroup(Q,[xb]))), " = {<w>, <w xbar^4>}: ", Set(ComplsOf(Q, Subgroup(Q,[xb]))) = Set([Subgroup(Q,[w]), Subgroup(Q,[w*xb^4])]), "; |<ybar> cap <xbar>| = ", Size(Intersection(Subgroup(Q,[yb]), Subgroup(Q,[xb]))), "; max order in Q ", MaxOrd(Q));
G := AbelianGroup([4,4]);; x := G.1;; y := G.2;;
C4s := Filtered(AllSubgroups(G), H -> Size(H)=4 and IsCyclic(H));;
P("grp.abelian.eg-decompositions-of-c4-x-c4: elements of order 4: ", Number(Elements(G), z -> Order(z)=4), "; cyclic subgroups of order 4: ", Length(C4s), "; complements of each: ", List(C4s, H -> Length(ComplsOf(G,H))), " all cyclic: ", ForAll(C4s, H -> ForAll(ComplsOf(G,H), IsCyclic)), "; complements of <x> = <x^j y>: ", Set(ComplsOf(G, Subgroup(G,[x]))) = Set(List([0..3], j -> Subgroup(G,[x^j*y]))), "; unordered decompositions: ", Size(Set(Concatenation(List(C4s, H -> List(ComplsOf(G,H), K -> Set([H,K])))))), "; <xy> x <xy^2>: ", Size(Intersection(Subgroup(G,[x*y]), Subgroup(G,[x*y^2]))) = 1);
C4 := CyclicGroup(4);;
P("grp.abelian.false-every-cyclic-subgroup-is-a-factor: C4, complements of <x^2>: ", Length(ComplsOf(C4, Subgroup(C4, [C4.1^2]))));
G := AbelianGroup([8,2]);; x := G.1;; y := G.2;; u := x^2*y;;
P("grp.abelian.false-maximal-cyclic-subgroup-is-a-factor: C8xC2, |u| = ", Order(u), " <u> in a larger cyclic subgroup: ", ForAny(Elements(G), g -> Order(g) > 4 and u in Subgroup(G,[g])), "; complements of <u>: ", Length(ComplsOf(G, Subgroup(G,[u]))), "; order-4 elements ", Filtered(Elements(G), z -> Order(z)=4), " squares ", Set(List(Filtered(Elements(G), z -> Order(z)=4), z -> z^2)));
# sweep: maximal cyclic subgroups that are not direct factors, abelian p-groups
first := fail;;
for n in [2,3,4,5,7,8,9,11,13,16,25,27,32] do for G in AbelianOfOrder(n) do
  for H in Filtered(AllSubgroups(G), IsCyclic) do
    if Size(H) > 1 and not ForAny(Filtered(AllSubgroups(G), IsCyclic), K -> Size(K) > Size(H) and IsSubgroup(K,H)) and ComplsOf(G,H) = [] and first = fail then first := [n, AbelianInvariants(G), Size(H)]; fi;
  od; od; od;
P("  smallest abelian p-group with a maximal cyclic subgroup that is not a direct factor (orders checked: p-powers <= 32): ", first);
G := AbelianGroup([4,2]);; x := G.1;; y := G.2;;
P("grp.abelian.false-greedy-largest-orders: C4xC2, max order outside <x>: ", Maximum(List(Filtered(Elements(G), z -> not z in Subgroup(G,[x])), Order)), "; |<x> cap <xy>| = ", Size(Intersection(Subgroup(G,[x]), Subgroup(G,[x*y]))));
P("grp.abelian.false-complement-unique: complements of <x> in C4xC2: ", Length(ComplsOf(G, Subgroup(G,[x]))), " = {<y>,<x^2y>}: ", Set(ComplsOf(G, Subgroup(G,[x]))) = Set([Subgroup(G,[y]), Subgroup(G,[x^2*y])]));
Q8 := QuaternionGroup(8);; i8 := First(Elements(Q8), z -> Order(z) = 4);;
D4 := Group((1,2,3,4),(2,4));;
P("grp.abelian.false-maximal-order-factor-nonabelian: Q8 complements of <i> (any subgroup): ", Length(ComplsOf(Q8, Subgroup(Q8,[i8]))), "; elements of order 2: ", Number(Elements(Q8), z -> Order(z)=2), "; D4: <r> cap <s> = ", Size(Intersection(Group((1,2,3,4)), Group((2,4)))), " lesson r s r^-1 = ", (2,4)^(1,2,3,4), "; normal complements of <r>: ", Number(ComplsOf(D4, Group((1,2,3,4))), K -> IsNormal(D4,K)), " (all complements: ", Length(ComplsOf(D4, Group((1,2,3,4)))), "); Z(D4) = ", Elements(Centre(D4)));
P("grp.abelian.false-unique-subgroup-of-order-p-nonabelian: Q8 subgroups of order 2: ", Number(AllSubgroups(Q8), H -> Size(H)=2), " cyclic ", IsCyclic(Q8), "; |Q8[2]| ", Number(Elements(Q8), z -> z^2 = One(Q8)), " |Q8^2| ", Size(Set(List(Elements(Q8), z -> z^2))));
P("grp.abelian.false-order-n-squared: C8xC2 max order ", MaxOrd(AbelianGroup([8,2])), "; abelian groups of order 16: ", Length(AbelianOfOrder(16)));
ok := [true, true, true];;
for n in [1..128] do for G in AbelianOfOrder(n) do
  m := MaxOrd(G);;
  for u in Filtered(Elements(G), z -> Order(z) = m) do
    if n <= 64 then if Length(ComplsOf(G, Subgroup(G,[u]))) <> n/m then ok[1] := false; fi; fi;
  od;
  if IsPrimePowerInt(n) then p := FactorsInt(n)[1];;
    c1 := IsCyclic(G);; c2 := Number(AllSubgroups(G), H -> Size(H)=p) = 1;; c3 := Number(Elements(G), z -> z^p = One(G)) = p;;
    if not (c1 = c2 and c2 = c3) then ok[2] := false; fi;
    if Number(Elements(G), z -> z^p = One(G)) <> p^Length(AbelianInvariants(G)) then ok[3] := false; fi;
  fi;
od; od;
P("grp.abelian.cyclic-of-maximal-order-is-direct-factor / x.grp.abelian.p-groups.14 / 16(c): every abelian G of order <= 64, every u of largest order: number of complements of <u> = [G:<u>] (so >= 1): ", ok[1], "; grp.abelian.unique-subgroup-of-order-p-cyclic (a)<=>(b)<=>(c), abelian p-groups <= 128: ", ok[2], "; x.grp.abelian.p-groups.12 |A[p]| = p^m, abelian p-groups <= 128: ", ok[3]);
G := AbelianGroup([8,2]);; x := G.1;; y := G.2;;
P("x.grp.abelian.p-groups.01: C8xC2: elements of order 8: ", Number(Elements(G), z -> Order(z)=8), "; complements of <xy> = {<y>,<x^4y>}: ", Set(ComplsOf(G, Subgroup(G,[x*y]))) = Set([Subgroup(G,[y]), Subgroup(G,[x^4*y])]), "; complements of <x^2>: ", Length(ComplsOf(G, Subgroup(G,[x^2]))));
P("x.grp.abelian.p-groups.02: groups of order 49: ", NrSmallGroups(49), "; subgroups of order 7: ", List(AllSmallGroups(49), G -> Number(AllSubgroups(G), H -> Size(H)=7)));
G := AbelianGroup([4,2]);; x := G.1;; y := G.2;;
P("x.grp.abelian.p-groups.03: (a) C4xC2: complements of <y> ", Length(ComplsOf(G, Subgroup(G,[y]))), " |y| = 2; (c) xy outside <x> with order ", Order(x*y), "; (b) complements of <u> pairwise isomorphic, abelian order <= 64: ", ForAll([1..64], n -> ForAll(AbelianOfOrder(n), A -> ForAll(Filtered(Elements(A), z -> Order(z) = MaxOrd(A)), u -> Size(Set(List(ComplsOf(A, Subgroup(A,[u])), AbelianInvariants))) = 1))));
U32 := UnitsMod(32);;
P("x.grp.abelian.p-groups.04: powers of 3 mod 32: ", List([1..8], k -> PowerMod(3,k,32)), "; elements of order 2: ", Filtered(U32, z -> OrdMod(z,32)=2), "; max order ", Maximum(List(U32, z -> OrdMod(z,32))), "; elements of order 8: ", Filtered(U32, z -> OrdMod(z,32)=8), "; complements of <3>: ", (function() local UG; UG := Units(ZmodnZ(32)); return Set(List(ComplsOf(UG, Subgroup(UG,[ZmodnZObj(3,32)])), K -> Set(List(Elements(K), Int)))); end)(), "; invariants ", AbelianInvariants(Units(ZmodnZ(32))));
G := AbelianGroup([9,3]);; x := G.1;; y := G.2;;
P("x.grp.abelian.p-groups.05: C9xC3: elements of order 3, 9: ", [Number(Elements(G), z -> Order(z)=3), Number(Elements(G), z -> Order(z)=9)], "; cyclic subgroups of order 9, subgroups of order 3, of order 9: ", [Number(AllSubgroups(G), H -> Size(H)=9 and IsCyclic(H)), Number(AllSubgroups(G), H -> Size(H)=3), Number(AllSubgroups(G), H -> Size(H)=9)], "; complements of <x> = {<y>,<x^3y>,<x^6y>}: ", Set(ComplsOf(G, Subgroup(G,[x]))) = Set([Subgroup(G,[y]), Subgroup(G,[x^3*y]), Subgroup(G,[x^6*y])]));
F := FreeGroup("x","y");; B := F/[F.1^9, F.2^9, Comm(F.1,F.2)];;
hom := NaturalHomomorphismByNormalSubgroup(B, Subgroup(B, [B.1^3*B.2^6]));; Q := Image(hom);; xb := Image(hom, B.1);; yb := Image(hom, B.2);;
P("x.grp.abelian.p-groups.06: |B/N| = ", Size(Q), " invariants ", AbelianInvariants(Q), "; |xbar| = ", Order(xb), "; ybar^3 = xbar^3: ", yb^3 = xb^3, "; w = xbar^-1 ybar order ", Order(xb^-1*yb), " meets <xbar> trivially: ", Size(Intersection(Subgroup(Q,[xb]), Subgroup(Q,[xb^-1*yb]))) = 1, "; SNF of [[9,0],[0,9],[3,6]]: ", SmithNormalFormIntegerMat([[9,0],[0,9],[3,6]]));
P("x.grp.abelian.p-groups.08: C4, v = x^2: complements ", Length(ComplsOf(C4, Subgroup(C4,[C4.1^2]))));
ok := [true, true];;
ComplsIn := {subs, G, H} -> Filtered(subs, K -> Size(K)*Size(H) = Size(G) and Size(Intersection(K,H)) = 1);
for n in [2,3,4,5,7,8,9,16,25,27,32,49,81] do p := FactorsInt(n)[1];; for G in AbelianOfOrder(n) do
  subs := AllSubgroups(G);;
  allfac := ForAll(subs, H -> ComplsIn(subs,G,H) <> []);;
  if allfac and Exponent(G) <> p then ok[1] := false; fi;
  Gp := Subgroup(G, List(Elements(G), z -> z^p));;
  for H in Filtered(AllSubgroups(G), H -> Size(H) = p) do
    if (ComplsIn(subs,G,H) <> []) = IsSubgroup(Gp, H) then ok[2] := false; fi; od;
od; od;
P("x.grp.abelian.p-groups.10: abelian p-groups of order <= 81 except 64: (a) all subgroups direct factors => exponent p: ", ok[1], "; (b) order-p subgroup direct factor <=> not in A^p: ", ok[2], "; (c) C4/<x^2> cyclic, <x^2> no complement");
# Ex 11: decompositions into nontrivial cyclic subgroups of prime-power order
Decomps := function(G)
  local cyc, res, rec_;
  cyc := Filtered(AllSubgroups(G), H -> Size(H) > 1 and IsCyclic(H) and IsPrimePowerInt(Size(H)));
  res := [];
  rec_ := function(chosen, start, cur)
    local i, H, new;
    if Size(cur) = Size(G) then Add(res, chosen); return; fi;
    for i in [start..Length(cyc)] do H := cyc[i];
      if Size(Intersection(cur, H)) = 1 then rec_(Concatenation(chosen, [H]), i+1, ClosureGroup(cur, H)); fi;
    od;
  end;
  rec_([], 1, TrivialSubgroup(G));
  return res;
end;
first := fail;;
for n in [1..16] do for G in AbelianOfOrder(n) do
  D := Decomps(G);;
  if first = fail and ForAny(D, d1 -> ForAny(D, d2 -> Intersection(d1, d2) = [])) and n > 1 then first := [n, AbelianInvariants(G)]; fi;
od; od;
D8 := Decomps(AbelianGroup([2,2,2]));;
G := AbelianGroup([4,2]);; x := G.1;; y := G.2;;
P("x.grp.abelian.p-groups.11: smallest abelian group with two disjoint cyclic prime-power decompositions: ", first, "; C4xC2 = <xy> x <x^2y>: ", Size(Intersection(Subgroup(G,[x*y]), Subgroup(G,[x^2*y]))) = 1 and Order(x*y)*Order(x^2*y) = 8, "; C2^3 also: ", ForAny(D8, d1 -> ForAny(D8, d2 -> Intersection(d1,d2) = [])));
P("x.grp.abelian.p-groups.13: abelian groups of order p^3 and their max orders, p=2,3,5: ", List([2,3,5], p -> List(AbelianOfOrder(p^3), G -> [AbelianInvariants(G), MaxOrd(G)])), "; order p^4 (p=2): max orders ", List(AbelianOfOrder(16), G -> [AbelianInvariants(G), MaxOrd(G)]));
P("x.grp.abelian.p-groups.15: k=3..14: [k, ord(5), 2^(k-2), -1 in <5>, max order, invariants] ", List([3..14], k -> [k, OrdMod(5,2^k), 2^(k-2), (2^k-1) in List([0..OrdMod(5,2^k)-1], j -> PowerMod(5,j,2^k)), (function() local m; m := 2^k; return Maximum(List(UnitsMod(m), z -> OrdMod(z,m))); end)(), AbelianInvariants(Units(ZmodnZ(2^k)))]));
P("  (a) 5^(2^j) = 1 + 2^(j+2) t_j, t_j odd, j = 0..8: ", ForAll([0..8], j -> IsOddInt((5^(2^j)-1)/2^(j+2))));
cnt := {a,b,p} -> Length(ComplsOf(AbelianGroup([p^a,p^b]), Subgroup(AbelianGroup([p^a,p^b]), [AbelianGroup([p^a,p^b]).1])));
P("x.grp.abelian.p-groups.16: (b) p=2 (a,b)=(1,1),(2,1),(1,2),(2,2),(3,1),(3,2),(3,3): ", List([[1,1],[2,1],[1,2],[2,2],[3,1],[3,2],[3,3]], ab -> (function() local A; A := AbelianGroup([2^ab[1],2^ab[2]]); return Length(ComplsOf(A, Subgroup(A,[A.1]))); end)()), "; p=3 (1,1),(2,1),(1,2),(2,2): ", List([[1,1],[2,1],[1,2],[2,2]], ab -> (function() local A; A := AbelianGroup([3^ab[1],3^ab[2]]); return Length(ComplsOf(A, Subgroup(A,[A.1]))); end)()), "; C12xC2 complements of <xy>: ", (function() local A; A := AbelianGroup([12,2]); return Length(ComplsOf(A, Subgroup(A,[A.1*A.2]))); end)(), "; C2xC2 subgroup of order 2: ", (function() local A; A := AbelianGroup([2,2]); return Length(ComplsOf(A, Subgroup(A,[A.1]))); end)());
ok := true;;
for n in [1..48] do for A in AbelianOfOrder(n) do for H in AllSubgroups(A) do
  Cs := ComplsOf(A,H);;
  if Cs <> [] then
    K := Cs[1];; nh := Size(H)^0 * Product(List(InvFactors(K), d -> Number(Elements(H), z -> z^d = One(H))));;
    if Length(Cs) <> nh then ok := false; fi;
  fi; od; od; od;
P("  (a) number of complements of H = |Hom(K,H)| for every subgroup H with a complement K, abelian order <= 48: ", ok);
P("x.grp.abelian.p-groups.17: (Z/p^k)^x cyclic for odd p^k <= 3^7, 5^5, 7^4, 11^3, 13^3: ", ForAll([[3,7],[5,5],[7,4],[11,3],[13,3]], pk -> ForAll([1..pk[2]], k -> IsCyclic(Units(ZmodnZ(pk[1]^k))))), "; ord(1+p) = p^(k-1): ", ForAll([[3,7],[5,5],[7,4]], pk -> ForAll([1..pk[2]], k -> OrdMod(1+pk[1], pk[1]^k) = pk[1]^(k-1))), "; ord of 3 mod 2^k, k=1..10: ", List([1..10], k -> OrdMod(3, 2^k)), "; 3^(2^j) = 1 + 2^(j+2) t odd t, j=1..8: ", ForAll([1..8], j -> IsOddInt((3^(2^j)-1)/2^(j+2))));
P("#time ", Runtime()-T0);

P("\n===== 06-finite-structure.md");
# abelian groups of order n built from partitions (one per isomorphism type)
AbelianTypes := function(n)
  local ps, choices;
  if n = 1 then return [[]]; fi;
  ps := Collected(FactorsInt(n));
  choices := List(ps, pe -> List(Partitions(pe[2]), part -> List(part, k -> pe[1]^k)));
  return List(Cartesian(choices), Concatenation);
end;
KillCount := {G, n} -> Number(Elements(G), z -> z^n = One(G));
P("grp.abelian.pair-counting-solutions: |X[2^k]|, k=0..4: A=C4xC4 ", List([0..4], k -> KillCount(AbelianGroup([4,4]),2^k)), "; B=C4xC2xC2 ", List([0..4], k -> KillCount(AbelianGroup([4,2,2]),2^k)), "; C=C8xC2xC2 ", List([0..4], k -> KillCount(AbelianGroup([8,2,2]),2^k)), "; D=C4xC4xC2 ", List([0..4], k -> KillCount(AbelianGroup([4,4,2]),2^k)), "; C16xC2xC2 ", List([0..4], k -> KillCount(AbelianGroup([16,2,2]),2^k)), "; exponents A,B: ", [Exponent(AbelianGroup([4,4])), Exponent(AbelianGroup([4,2,2]))]);
G := AbelianGroup([12,18,30]);;
P("grp.abelian.elementary-divisors: C12xC18xC30 elementary divisors ", AbelianInvariants(G), "; r_{2,1..3} = ", List([1..3], k -> Number(AbelianInvariants(G), q -> q mod 2^k = 0)));
ok := [true, true];;
for l in [[2,4,8],[6,10],[12,18,30],[9,3,27],[5,25,4]] do G := AbelianGroup(l);;
  for n in [1..60] do if KillCount(G,n) <> Product(l, ni -> Gcd(n,ni)) or Size(Set(List(Elements(G), z -> z^n))) <> Product(l, ni -> ni/Gcd(n,ni)) then ok[1] := false; fi; od; od;
for n in [1..200] do
  T := List(AbelianTypes(n), AbelianGroup);;
  stats := List(T, G -> Collected(List(Elements(G), Order)));;
  if Size(Set(stats)) <> Length(T) then ok[2] := false; fi;
  if Length(T) <> Length(AbelianInvariants(CyclicGroup(1))) + Length(T) then fi;
od;
P("grp.abelian.size-of-killed-subgroup: |G[n]| = prod gcd(n,n_i), |G^n| = prod n_i/gcd, 5 products, n <= 60: ", ok[1], "; grp.abelian.isomorphism-criterion (e): order statistics separate the abelian groups of each order <= 200: ", ok[2], "; number of types per order agrees with SmallGroups for n <= 100: ", ForAll([1..100], n -> Length(AbelianTypes(n)) = Length(AbelianOfOrder(n))));
# subgroup and quotient types
Dominated := function(lamG, lamK)   # lamK dominated by lamG, prime by prime
  local p, a, b;
  for p in Set(Flat(Concatenation(List(lamG, q -> FactorsInt(q)), List(lamK, q -> FactorsInt(q))))) do
    if p = 1 then continue; fi;
    a := Reversed(SortedList(Filtered(lamG, q -> q mod p = 0)));
    b := Reversed(SortedList(Filtered(lamK, q -> q mod p = 0)));
    if Length(b) > Length(a) or ForAny([1..Length(b)], i -> b[i] > a[i]) then return false; fi;
  od;
  return true;
end;
ok := true;;
for n in [1..64] do for G in List(AbelianTypes(n), AbelianGroup) do
  L := AllSubgroups(G);;
  subT := Set(List(L, H -> AbelianInvariants(H)));; quoT := Set(List(L, H -> AbelianInvariants(G/H)));;
  domT := Set(Filtered(Concatenation(List(DivisorsInt(n), d -> List(AbelianTypes(d), t -> AbelianInvariants(AbelianGroup(t))))), t -> Dominated(AbelianInvariants(G), t)));;
  if not (subT = quoT and subT = domT) then ok := false; fi;
od; od;
P("grp.abelian.subgroup-and-quotient-types (and Ex 13(a)): abelian order <= 64: subgroup types = quotient types = dominated types: ", ok);
G1 := AbelianGroup([6,20,45]);; G2 := AbelianGroup([10,60,9]);; G3 := AbelianGroup([15,30,12]);;
P("grp.abelian.eg-three-products-of-order-5400: elementary divisors ", List([G1,G2,G3], AbelianInvariants), "; orders ", List([G1,G2,G3], Size), "; |G1[3]| = ", Product([6,20,45], q -> Gcd(3,q)), " |G3[3]| = ", Product([15,30,12], q -> Gcd(3,q)), "; invariant factors of G1: ", InvFactors(G1));
G := AbelianGroup([8,2,2]);; x := G.1;;
G2s := Subgroup(G, List(Elements(G), z -> z^2));; G4s := Subgroup(G, List(Elements(G), z -> z^4));;
P("grp.abelian.eg-no-c4-x-c4-in-c8-x-c2-x-c2: subgroup isomorphic to C4xC4: ", ForAny(AllSubgroups(G), H -> AbelianInvariants(H) = [4,4]), "; quotient: ", ForAny(AllSubgroups(G), H -> AbelianInvariants(G/H) = [4,4]), "; |G^2| ", Size(G2s), " |G^2 cap G[2]| ", Number(Elements(G2s), z -> z^2 = One(G)), " |G^4| ", Size(G4s), "; K=C4xC4: |K^2 cap K[2]| ", Number(Set(List(Elements(AbelianGroup([4,4])), z -> z^2)), z -> z^2 = One(AbelianGroup([4,4]))));
P("grp.abelian.false-cyclic-decomposition-unique-as-subgroups: decompositions into cyclic prime-power factors: C4xC2 ", Length(Decomps(AbelianGroup([4,2]))), ", C8xC2 ", Length(Decomps(AbelianGroup([8,2]))), ", C8xC4 ", Length(Decomps(AbelianGroup([8,4]))), ", C9xC3 ", Length(Decomps(AbelianGroup([9,3]))), ", C4xC4 ", Length(Decomps(AbelianGroup([4,4]))), ", C3xC3 ", Length(Decomps(AbelianGroup([3,3]))), ", C2^3 ", Length(Decomps(AbelianGroup([2,2,2]))));
G := AbelianGroup([4,2]);; x := G.1;; y := G.2;;
P("  C4xC2: G^2 = <x^2>: ", Subgroup(G, List(Elements(G), z -> z^2)) = Subgroup(G,[x^2]), "; every cyclic order-4 factor meets G[2] in <x^2>: ", ForAll(Filtered(AllSubgroups(G), H -> Size(H)=4 and IsCyclic(H)), H -> Set(Filtered(Elements(H), z -> z^2 = One(G))) = Set(Elements(Subgroup(G,[x^2])))));
first := fail;;
for n in [1..64] do
  T := List(AbelianTypes(n), AbelianGroup);;
  for i in [1..Length(T)] do for j in [i+1..Length(T)] do
    if first = fail and Exponent(T[i]) = Exponent(T[j]) then first := [n, AbelianInvariants(T[i]), AbelianInvariants(T[j])]; fi; od; od; od;
P("grp.abelian.false-same-order-and-exponent-isomorphic: first pair of non-isomorphic abelian groups with the same order and exponent: ", first);
H27 := Group([[1,1,0],[0,1,0],[0,0,1]]*Z(3)^0, [[1,0,0],[0,1,1],[0,0,1]]*Z(3)^0);;
P("grp.abelian.false-order-statistics-determine-nonabelian: C3^3 ", OrdersHist(AbelianGroup([3,3,3])), " Heisenberg ", OrdersHist(H27), " abelian ", IsAbelian(H27), "; order 16: C4xC4 ", OrdersHist(AbelianGroup([4,4])), " Q8xC2 ", OrdersHist(DirectProduct(QuaternionGroup(8), CyclicGroup(2))), " SmallGroup(16,4) ", StructureDescription(SmallGroup(16,4)), " ", OrdersHist(SmallGroup(16,4)), " abelian ", IsAbelian(SmallGroup(16,4)));
F := FreeGroup("a","b");; G := F/[F.1^4, F.2^4, F.2^-1*F.1*F.2*F.1];;
P("  (a,b)(c,d) = (a+(-1)^b c, b+d) is C4 x| C4 with inversion: order ", Size(G), " Id ", IdGroup(G), " order hist ", OrdersHist(G), " abelian ", IsAbelian(G));
G := AbelianGroup([4,2]);; x := G.1;; y := G.2;;
P("grp.abelian.false-quotient-type-determined: C4xC2/<x^2> ", AbelianInvariants(G/Subgroup(G,[x^2])), ", C4xC2/<y> ", AbelianInvariants(G/Subgroup(G,[y])), "; complements of <x^2>: ", Length(ComplsOf(G, Subgroup(G,[x^2]))));
P("grp.abelian.false-subgroup-and-quotient-determine-group: C4/<x^2> and V4/C2 orders 2; C4 vs V4 max order ", [MaxOrd(CyclicGroup(4)), MaxOrd(AbelianGroup([2,2]))]);
G := AbelianGroup([2,2]);;
P("grp.abelian.false-subgroup-is-product-of-intersections: V4, H=<ab>: |H cap <a>|, |H cap <b>| = ", [Size(Intersection(Subgroup(G,[G.1*G.2]), Subgroup(G,[G.1]))), Size(Intersection(Subgroup(G,[G.1*G.2]), Subgroup(G,[G.2])))]);
L := [[6,10],[2,30],[60],[4,15],[2,2,15],[12,5]];;
P("x.grp.abelian.finite-structure.01: elementary divisors ", List(L, l -> AbelianInvariants(AbelianGroup(l))), "; involution counts ", List(L, l -> Number(Elements(AbelianGroup(l)), z -> Order(z)=2)));
G := AbelianGroup([2,4,8]);;
P("x.grp.abelian.finite-structure.02: C2xC4xC8 elements of order 2,4,8: ", List([2,4,8], d -> Number(Elements(G), z -> Order(z)=d)), "; subgroups of order 2: ", Number(AllSubgroups(G), H -> Size(H)=2), "; cyclic subgroups of order 4: ", Number(AllSubgroups(G), H -> Size(H)=4 and IsCyclic(H)), "; |G[2]|,|G[4]|,|G[8]| = ", List([2,4,8], n -> KillCount(G,n)));
P("x.grp.abelian.finite-structure.04: elementary divisors of units mod 15, 32, 36: ", List([15,32,36], n -> AbelianInvariants(Units(ZmodnZ(n)))), "; squares mod 15 ", List(UnitsMod(15), z -> z^2 mod 15), "; mod 32: squares of 1..15 odd ", List([1,3..15], z -> z^2 mod 32), " x^2=1: ", Filtered(UnitsMod(32), z -> z^2 mod 32 = 1), " x^4=1: ", Filtered(UnitsMod(32), z -> z^4 mod 32 = 1), " powers of 5: ", List([1..8], k -> PowerMod(5,k,32)), "; mod 36 squares ", List(UnitsMod(36), z -> z^2 mod 36), " x^2=1: ", Filtered(UnitsMod(36), z -> z^2 mod 36 = 1));
P("x.grp.abelian.finite-structure.05: (a) order 64 with |G[2]|,|G[4]|,|G[8]| = 4,16,32: ", List(Filtered(List(AbelianTypes(64), AbelianGroup), G -> List([2,4,8], n -> KillCount(G,n)) = [4,16,32]), AbelianInvariants), "; (b) order 72 with three involutions: ", List(Filtered(List(AbelianTypes(72), AbelianGroup), G -> Number(Elements(G), z -> Order(z)=2) = 3), AbelianInvariants));
ok := true;;
for n in [1..200] do for t in AbelianTypes(n) do G := AbelianGroup(t);;
  if ForAll(PrimeDivisors(n), p -> n = 1 or Number(Elements(G), z -> Order(z) = p) = p-1) and not IsCyclic(G) then ok := false; fi; od; od;
P("x.grp.abelian.finite-structure.06: (a) C4xC4 vs C8xC2 involutions ", [Number(Elements(AbelianGroup([4,4])), z -> Order(z)=2), Number(Elements(AbelianGroup([8,2])), z -> Order(z)=2)], "; (b) C8xC8 vs C16xC4 elements of order 2 and 4: ", List([[8,8],[16,4]], l -> [Number(Elements(AbelianGroup(l)), z -> Order(z)=2), Number(Elements(AbelianGroup(l)), z -> Order(z)=4), MaxOrd(AbelianGroup(l))]), "; (c) sweep abelian order <= 200: p-1 elements of order p for all p | n => cyclic: ", ok);
G := AbelianGroup([4,2]);; x := G.1;; y := G.2;;
P("x.grp.abelian.finite-structure.07: C4xC2 {<x>,<y>} and {<xy>,<y>} both decompositions: ", [Size(Intersection(Subgroup(G,[x]),Subgroup(G,[y]))), Size(Intersection(Subgroup(G,[x*y]),Subgroup(G,[y])))], " <x> <> <xy>: ", Subgroup(G,[x]) <> Subgroup(G,[x*y]));
G := AbelianGroup([8,4,2]);; x := G.1;; y := G.2;; w := G.3;;
L := AllSubgroups(G);;
P("x.grp.abelian.finite-structure.09: subgroup types (a) C4^3 ", ForAny(L, H -> AbelianInvariants(H) = [4,4,4]), " (b) C8xC8 ", ForAny(L, H -> AbelianInvariants(H) = [8,8]), " (c) C4xC4xC2 ", ForAny(L, H -> AbelianInvariants(H) = [2,4,4]), " given <x^2,y,w>: ", AbelianInvariants(Subgroup(G,[x^2,y,w])), "; quotients (d) C2^4 ", ForAny(L, H -> AbelianInvariants(G/H) = [2,2,2,2]), " (e) C8xC2 ", ForAny(L, H -> AbelianInvariants(G/H) = [2,8]), " G/<y> ", AbelianInvariants(G/Subgroup(G,[y])));
ok := true;;
for n in [1..100] do for t in AbelianTypes(n) do G := AbelianGroup(t);;
  for m in DivisorsInt(Exponent(G)) do
    if AbelianInvariants(Subgroup(G, Filtered(Elements(G), z -> z^m = One(G)))) <> AbelianInvariants(G/Subgroup(G, List(Elements(G), z -> z^m))) then ok := false; fi; od; od; od;
P("x.grp.abelian.finite-structure.10: G[n] ~ G/G^n, abelian order <= 100, n | exp: ", ok);
ok := true;;
for n in [1..100] do for t in AbelianTypes(n) do G := AbelianGroup(t);; L := AllSubgroups(G);;
  for p in PrimeDivisors(n) do if n > 1 and Number(L, H -> Size(H) = p) <> Number(L, H -> Index(G,H) = p) then ok := false; fi; od; od; od;
G := AbelianGroup([9,3,3]);;
P("x.grp.abelian.finite-structure.12: C9xC3xC3 subgroups of order 3 / index 3: ", [Number(AllSubgroups(G), H -> Size(H)=3), Number(AllSubgroups(G), H -> Index(G,H)=3)], "; equal for every abelian group of order <= 100 and every p: ", ok);
Q8 := QuaternionGroup(8);;
P("x.grp.abelian.finite-structure.13: Q8 subgroup types ", Set(List(AllSubgroups(Q8), IdGroup)), " quotient types ", Set(List(NormalSubgroups(Q8), N -> IdGroup(Q8/N))));
first := fail;;
for n in [1..256] do
  T := List(AbelianTypes(n), AbelianGroup);;
  inv := List(T, G -> [Exponent(G), List(PrimeDivisors(n), p -> Number(Elements(G), z -> Order(z) = p))]);;
  if first = fail and Size(Set(inv)) < Length(T) then
    first := [n, List(Filtered([1..Length(T)], i -> Number(inv, v -> v = inv[i]) > 1), i -> AbelianInvariants(T[i]))]; fi;
  if first <> fail then break; fi;
od;
P("x.grp.abelian.finite-structure.14: smallest order with non-isomorphic abelian groups sharing order, exponent and #elements of order p for all p: ", first);
P("x.grp.abelian.finite-structure.15: decompositions C2xC2 ", Length(Decomps(AbelianGroup([2,2]))), "; formula p^(2b) (a>b), p^(2a-1)(p+1)/2 (a=b) vs count: ", List([[2,1,2],[2,2,1],[2,3,1],[2,3,2],[2,2,2],[3,1,1],[3,2,1],[3,2,2],[5,1,1],[2,1,1]], pab -> (function() local p,a,b,f; p:=pab[1]; a:=pab[2]; b:=pab[3]; if a > b then f := p^(2*b); else f := p^(2*a-1)*(p+1)/2; fi; return [p^a, p^b, f, Length(Decomps(AbelianGroup([p^a,p^b])))]; end)()), "; C3^3: ", Length(Decomps(AbelianGroup([3,3,3]))), "; |GL(3,3)| ", Size(GL(3,3)), "; |GL(3,2)|/6 = ", Size(GL(3,2))/6);
ok := true;;
for n in [1..48] do for t in AbelianTypes(n) do G := AbelianGroup(t);;
  if (Length(Decomps(G)) = 1) <> ForAll(PrimeDivisors(n), p -> n = 1 or IsCyclic(SylowSubgroup(G,p))) then ok := false; fi; od; od;
P("  (c) unique primary cyclic decomposition <=> all G_p cyclic, abelian order <= 48: ", ok);
P("#time ", Runtime()-T0);

#################################################################
P("\n===== 07-invariant-factors.md");
AG := l -> AbelianGroup(Filtered(l, x -> x > 1));
IFL := l -> InvFactors(AG(l));
EDL := l -> SortedList(Filtered(AbelianInvariants(AG(l)), x -> x > 1));
IsoL := {l1, l2} -> IdGroup(AG(l1)) = IdGroup(AG(l2));
NAb := n -> Length(AbelianTypes(n));          # number of abelian groups of order n, from partitions
P("grp.abelian.pair-order-8-and-order-72: abelian groups of order 8 (library): ", Length(AbelianOfOrder(8)), ", involution+e counts ", List([[8],[4,2],[2,2,2]], l -> KillCount(AG(l),2)), "; order 72 (library): ", Length(AbelianOfOrder(72)), "; C2xC4xC3xC9 ~ C6xC36: ", IsoL([2,4,3,9],[6,36]), ", ~ C12xC18: ", IsoL([2,4,3,9],[12,18]), "; max element order of C12xC18: ", MaxOrd(AG([12,18])));
P("  P(0..8) = ", List([0..8], NrPartitions));
rows := List(AbelianTypes(72), t -> [SortedList(t), IFL(t), Exponent(AG(t)), Length(IFL(t)), KillCount(AG(t),2), KillCount(AG(t),3)]);;
P("grp.abelian.eg-order-72: [ED, IF, exp, d, #x^2=e, #x^3=e] ", rows, "; pairs distinct: ", Length(Set(List(rows, r -> r{[5,6]}))) = 6, "; exponents ", SortedList(List(rows, r -> r[3])), "; divisors of 72 divisible by 6: ", Filtered(DivisorsInt(72), d -> d mod 6 = 0));
ns := Filtered([1..2000], n -> Phi(n) = 16);;
P("grp.abelian.eg-order-16: n <= 2000 with phi(n) = 16: ", ns, "; ", List(ns, n -> [n, Filtered([1..n], x -> Gcd(x,n) = 1 and x^2 mod n = 1), InvFactors(Units(ZmodnZ(n)))]), "; order of 3 mod 32: ", OrdMod(3,32), ", 3^4 mod 32 = ", 3^4 mod 32);
P("grp.abelian.eg-order-540: IF G1=C6xC90 ", IFL([6,90]), " G2=C18xC30 ", IFL([18,30]), " G3=C10xC54 ", IFL([10,54]), "; G1~G2 ", IsoL([6,90],[18,30]), " G1~G3 ", IsoL([6,90],[10,54]), "; |G1[3]| ", KillCount(AG([6,90]),3), " |G3[3]| ", KillCount(AG([10,54]),3), "; subgroups of order 3 in G1: ", Number(AllSubgroups(AG([6,90])), H -> Size(H) = 3), ", in G3: ", Number(AllSubgroups(AG([10,54])), H -> Size(H) = 3));
P("grp.abelian.false-different-lists-different-groups: C2xC3 ~ C6 ", IsoL([2,3],[6]), "; C4xC6 ~ C2xC12 ", IsoL([4,6],[2,12]), "; ED ", EDL([4,6]), " ", EDL([2,12]));
P("grp.abelian.false-number-of-factors-is-number-of-primes: #IF(C6) ", Length(IFL([6])), "; #IF(C2xC2) ", Length(IFL([2,2])));
# number of unordered factorisations of n into factors > 1
NrFact := function(n, m)   # factorisations of n into factors >= m, nondecreasing
  local c, d; if n = 1 then return 1; fi; c := 0;
  for d in DivisorsInt(n) do if d >= m and d > 1 then c := c + NrFact(n/d, d); fi; od; return c; end;
P("grp.abelian.false-count-is-factorisations: n, #factorisations, N(n) for n=1..12: ", List([1..12], n -> [n, NrFact(n,2), NAb(n)]), "; least n with mismatch: ", First([1..100], n -> NrFact(n,2) <> NAb(n)));
P("grp.abelian.false-squarefree-order-cyclic-nonabelian: lesson (12)(13) = ", LP([(1,2),(1,3)]), ", (13)(12) = ", LP([(1,3),(1,2)]), ", (12)(123) = ", LP([(1,2),(1,2,3)]), "; S3 orders ", Set(List(Elements(SymmetricGroup(3)), Order)));
# order/exponent/rank: compare abelian types by (order, exponent, number of IF)
first := fail;;
for n in [1..256] do
  if first = fail then
    data := List(AbelianTypes(n), t -> [Exponent(AG(t)), Length(IFL(t))]);;
    if Length(Set(data)) < Length(data) then first := n; fi;
  fi; od;
P("grp.abelian.false-order-exponent-and-rank-determine: least n <= 256 with two abelian types sharing (exp, r): ", first, "; witness IF ", IFL([2,8,8]), " ", IFL([4,4,8]), "; exps ", Exponent(AG([2,8,8])), " ", Exponent(AG([4,4,8])), "; |G[4]| ", KillCount(AG([2,8,8]),4), " |H[4]| ", KillCount(AG([4,4,8]),4), "; partitions of 7 with largest 3 and 3 parts: ", Filtered(Partitions(7), p -> Length(p) = 3 and p[1] = 3));
# theorem sweeps
ok := true;;
for n in [1..64] do for G in AbelianOfOrder(n) do
  Ex := Exponent(G);; u := First(Elements(G), z -> Order(z) = Ex);; U := Subgroup(G, [u]);;
  for b in Elements(G) do
    m := First(DivisorsInt(Ex), k -> b^k in U);;
    if not ForAny(Elements(U), x -> (b*x)^m = One(G)) then ok := false; fi;
  od; od; od;
P("grp.abelian.lift-cosets-mod-exponent-element: abelian order <= 64, u of order exp: ", ok);
ok := true;;
for n in [1..200] do
  if (NAb(n) = 1) <> (n = 1 or ForAll(Collected(FactorsInt(n)), pe -> pe[2] = 1)) then ok := false; fi;
  if n <= 100 and NAb(n) <> Length(AbelianOfOrder(n)) then ok := false; fi; od;
P("grp.abelian.number-of-abelian-groups / all-abelian-groups-of-order-n-cyclic: N(n) = prod P(a_i) agrees with library count for n <= 100, and N(n) = 1 <=> squarefree for n <= 200: ", ok);
G := AG([4,2,3,9]);;
P("x.grp.abelian.invariant-factors.01: abelian groups of order 16 (library) ", Length(AbelianOfOrder(16)), "; types ", List(Partitions(4), p -> List(p, k -> 2^k)), "; #x^2=e ", List([[16],[2,8],[4,4],[2,2,4],[2,2,2,2]], l -> KillCount(AG(l),2)), "; exponents C2xC8, C4xC4: ", Exponent(AG([2,8])), " ", Exponent(AG([4,4])));
P("x.grp.abelian.invariant-factors.02: (a) C12xC18 ED ", EDL([12,18]), " IF ", IFL([12,18]), "; C6xC10xC15 ED ", EDL([6,10,15]), " IF ", IFL([6,10,15]), "; (b) IF of ED 2,4,3,3,9,5: ", IFL([2,4,3,3,9,5]), "; (c) ED of IF 2,6,36: ", EDL([2,6,36]));
P("x.grp.abelian.invariant-factors.04: (a) ", IsoL([4,6],[2,12]), " (b) ", IsoL([4,18],[6,12]), " (c) ", IsoL([6,6],[2,2,9]), " (d) ", IsoL([10,15],[5,30]), "; IF (b) ", IFL([4,18]), " ", IFL([6,12]), " |G[3]| ", KillCount(AG([4,18]),3), " ", KillCount(AG([6,12]),3), "; (c) IF ", IFL([6,6]), " ", IFL([2,2,9]), "; (d) IF ", IFL([10,15]));
rows := List(AbelianTypes(540), t -> [SortedList(t), IFL(t), Exponent(AG(t)), Length(IFL(t)), 4 in List(Elements(AG(t)), Order)]);;
P("x.grp.abelian.invariant-factors.05: N(540) = ", Length(rows), " (library ", Length(AllSmallGroups(540, IsAbelian, true)), "); [ED, IF, exp, d, has order 4] ", rows, "; with order-4 element and d <= 2: ", List(Filtered(rows, r -> r[5] and r[4] <= 2), r -> r[2]));
ok := true;;
for n in [2..200] do if not (n = 1 or ForAll(Collected(FactorsInt(n)), pe -> pe[2] = 1)) then
  p := First(PrimeDivisors(n), q -> n mod q^2 = 0);; if IsCyclic(AG([p, n/p])) then ok := false; fi; fi; od;
P("x.grp.abelian.invariant-factors.06: C4xC3 cyclic: ", IsCyclic(AG([4,3])), "; repair C_p x C_{n/p} non-cyclic for every non-squarefree n <= 200: ", ok);
P("x.grp.abelian.invariant-factors.07: IF of units mod 63, 100, 105: ", List([63,100,105], n -> InvFactors(Units(ZmodnZ(n)))), "; order of 2 mod 9 ", OrdMod(2,9), ", mod 25 ", OrdMod(2,25), "; 2^10 mod 25 = ", 2^10 mod 25);
ok := true;;
for n in [1..400] do for t in AbelianTypes(n) do G := AG(t);;
  if ForAll(PrimeDivisors(n), p -> KillCount(G,p) <= p^2) and Length(IFL(t)) > 2 then ok := false; fi; od; od;
P("x.grp.abelian.invariant-factors.08: no abelian G of order <= 400 with all |G[p]| <= p^2 and d(G) > 2: ", ok, "; C2^2xC3^2xC5^2 IF ", IFL([2,2,3,3,5,5]));
P("x.grp.abelian.invariant-factors.09: C_m x C_n ~ C_gcd x C_lcm for 1 <= m,n <= 30: ", ForAll([1..30], m -> ForAll([1..30], n -> IsoL([m,n],[Gcd(m,n),Lcm(m,n)]))), "; C12xC18 ~ C6xC36 ", IsoL([12,18],[6,36]));
P("x.grp.abelian.invariant-factors.10: kernel of phi: C4xC2 -> (Z/2)^2, |kernel| = |G^2| = ", Size(Set(List(Elements(AG([4,2])), z -> z^2))), " (nontrivial)");
P("x.grp.abelian.invariant-factors.11: n <= 1000 with N(n) = 4: ", Filtered([1..1000], n -> NAb(n) = 4){[1..8]}, "...; all of form p^2 q^2 m: ", ForAll(Filtered([1..1000], n -> NAb(n) = 4), n -> SortedList(List(Collected(FactorsInt(n)), pe -> pe[2])) = Concatenation(List([1..Length(PrimeDivisors(n))-2], i -> 1), [2,2])), "; IF of the four of order 36: ", List(AbelianTypes(36), IFL), "; P(0..5) ", List([0..5], NrPartitions));
ok := true;;
for m in [1,3..199] do
  if NAb(2*m) <> NAb(m) then ok := false; fi;
  for t in AbelianTypes(m) do d := IFL(t);;
    if d = [] then e := [2]; else e := Concatenation(d{[1..Length(d)-1]}, [2*d[Length(d)]]); fi;
    if IFL(Concatenation(t, [2])) <> e then ok := false; fi; od; od;
P("x.grp.abelian.invariant-factors.12: odd m <= 199: N(2m) = N(m) and IF(G x C2) = d1..d_{r-1}, 2 d_r: ", ok, "; order 90: ", List(AbelianTypes(90), IFL));
P("x.grp.abelian.invariant-factors.13: (a) p^2 q for (p,q) in (2,3),(3,2),(2,5),(5,2),(3,5): ", List([[2,3],[3,2],[2,5],[5,2],[3,5]], pq -> List(AbelianTypes(pq[1]^2*pq[2]), IFL)), "; (b) order 1000 by #IF: ", Collected(List(AbelianTypes(1000), t -> Length(IFL(t)))), "; (c) N(p^4) for p=2,3,5,7: ", List([2,3,5,7], p -> NAb(p^4)), "; (d) order 360 with no element of order 4: d(G) values ", Set(List(Filtered(AbelianTypes(360), t -> not 4 in List(Elements(AG(t)), Order)), t -> Length(IFL(t)))));
ok := true;;
for n in [1..64] do for G in AbelianOfOrder(n) do dG := InvFactors(G);;
  for H in AllSubgroups(G) do for Q in [H, G/H] do dH := InvFactors(Q);;
    if Length(dH) > Length(dG) or not ForAll([1..Length(dH)], j -> dG[Length(dG)+1-j] mod dH[Length(dH)+1-j] = 0) then ok := false; fi; od; od; od; od;
P("x.grp.abelian.invariant-factors.14: (a) subgroups and quotients, abelian order <= 64: ", ok, "; (b) C2xC8 has subgroup ~ C4xC4: ", ForAny(AllSubgroups(AG([2,8])), H -> IdGroup(H) = IdGroup(AG([4,4]))), "; #x^4=e in C4xC4, C2xC8: ", KillCount(AG([4,4]),4), " ", KillCount(AG([2,8]),4), "; C6xC36 has subgroup ~ C3xC18: ", ForAny(AllSubgroups(AG([6,36])), H -> Size(H) = 54 and IdGroup(H) = IdGroup(AG([3,18]))));
ok := true;;
for n in [1..2000] do
  b := 2^(Length(Filtered(FactorsInt(n), q -> q > 1)) - Length(PrimeDivisors(n)));;  # FactorsInt(1) = [1]
  if NAb(n) > b or ((NAb(n) = b) <> ForAll(Collected(FactorsInt(n)), pe -> pe[2] <= 2)) then ok := false; fi; od;
P("x.grp.abelian.invariant-factors.15: N(n) <= 2^(Omega-omega), equality <=> all a_i <= 2, n <= 2000: ", ok, "; N(72) ", NAb(72), " N(36) ", NAb(36), "; P(a) vs 2^(a-1), a=1..8: ", List([1..8], a -> [NrPartitions(a), 2^(a-1)]));
vals := List([1..100], NAb);;
P("x.grp.abelian.invariant-factors.16: (a) N(1..32) ", vals{[1..32]}, "; (c) value counts n<=100 ", Collected(vals), "; max ", Maximum(vals), " at ", Filtered([1..100], n -> vals[n] = Maximum(vals)), "; N=3 at ", Filtered([1..100], n -> vals[n] = 3), "; sum ", Sum(vals), "; (d) least n <= 2000 with N(n)=k, k=1..8: ", List([1..8], k -> First([1..2000], n -> NAb(n) = k)), "; partition numbers <= 15: ", Filtered(List([0..20], NrPartitions), x -> x <= 15));
P("x.grp.abelian.invariant-factors.17: order 1000 by d(G): ", Collected(List(AbelianTypes(1000), t -> Length(IFL(t)))), "; order 72 by d(G): ", Collected(List(AbelianTypes(72), t -> Length(IFL(t)))));
P("#time ", Runtime()-T0);

#################################################################
P("\n===== 08-characters.md");
Chars := G -> LinearCharacters(G);
Row := {chi, L} -> List(L, x -> x^chi);
RootOrd := z -> Order(z);
ChOrd := {G, chi} -> Lcm(List(Elements(G), x -> Order(x^chi)));
Ann := {G, H} -> Filtered(Chars(G), chi -> ForAll(Elements(H), h -> h^chi = 1));
i4 := E(4);;
C4 := CyclicGroup(4);; g := First(Elements(C4), z -> Order(z) = 4);; L4 := [One(C4), g, g^2, g^3];;
T4 := List(Chars(C4), chi -> Row(chi, L4));;
P("grp.abelian.pair-characters-of-c4-and-v4: C4 rows (as a set) = lesson table: ", Set(T4) = Set(List([0..3], j -> List([0..3], k -> i4^(j*k)))), "; #chars ", Length(T4), "; orders ", SortedList(List(Chars(C4), c -> ChOrd(C4,c))), "; row sums ", SortedList(List(T4, Sum)), "; column sums ", List([1..4], k -> Sum(T4, r -> r[k])));
V4 := AbelianGroup([2,2]);; a := V4.1;; b := V4.2;; LV := [One(V4), a, b, a*b];;
TV := List(Chars(V4), chi -> Row(chi, LV));;
P("  V4 rows = lesson table: ", Set(TV) = Set([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]]), "; psi1*psi2 = psi3 (entrywise): ", List([1..4], k -> [1,1,-1,-1][k]*[1,-1,1,-1][k]) = [1,-1,-1,1], "; all squares trivial: ", ForAll(Chars(V4), c -> ChOrd(V4,c) <= 2), "; row sums ", SortedList(List(TV, Sum)), "; column sums ", List([1..4], k -> Sum(TV, r -> r[k])));
subs := AllSubgroups(C4);;
P("grp.abelian.eg-characters-of-c4: |H^perp| for subgroups of orders ", List(subs, Size), ": ", List(subs, H -> Length(Ann(C4,H))), "; |Aut(C4)| = ", Size(AutomorphismGroup(C4)), "; chi_3(g^3) = i^9 = ", i4^9, "; chi_2 order ", ChOrd(C4, First(Chars(C4), c -> g^c = -1)));
P("grp.abelian.eg-characters-of-v4: column b * column c summed: ", Sum(List([1..4], j -> [1,-1,1,-1][j]*[1,-1,-1,1][j])), "; product ", List([1..4], j -> [1,-1,1,-1][j]*[1,-1,-1,1][j]), "; annihilators of the order-2 subgroups: sizes ", List(Filtered(AllSubgroups(V4), H -> Size(H) = 2), H -> Length(Ann(V4,H))), ", distinct: ", Length(Set(List(Filtered(AllSubgroups(V4), H -> Size(H) = 2), H -> Set(Ann(V4,H))))));
Q8 := QuaternionGroup(8);; ZQ := Centre(Q8);;
QA := QuaternionAlgebra(Rationals);; qi := Basis(QA)[2];; qj := Basis(QA)[3];; qk := Basis(QA)[4];;
P("grp.abelian.false-quotient-is-a-subgroup-nonabelian: Q8/Z id ", IdGroup(Q8/ZQ), " (V4 = [4,2]); subgroups of Q8 ~ V4: ", Number(AllSubgroups(Q8), H -> IdGroup(H) = [4,2]), "; elements of order 2: ", Number(Elements(Q8), z -> Order(z) = 2), "; subgroups order 2 / index 2: ", Number(AllSubgroups(Q8), H -> Size(H) = 2), " / ", Number(AllSubgroups(Q8), H -> Size(H) = 4), "; quotients of order 4: ", List(Filtered(NormalSubgroups(Q8), N -> Size(N) = 2), N -> IdGroup(Q8/N)), "; #characters ", Length(Chars(Q8)), "; i j i^-1 j^-1 = ", qi*qj*qi^-1*qj^-1, ", (ij)^2 = ", (qi*qj)^2, ", i^2 j^2 = ", qi^2*qj^2);
S3 := SymmetricGroup(3);;
P("grp.abelian.false-dual-has-order-of-group-nonabelian: #characters of S3 ", Length(Chars(S3)), "; lesson (13)(12) = ", LP([(1,3),(1,2)]), "; sum over characters at (1,2,3): ", Sum(Chars(S3), c -> (1,2,3)^c));
P("grp.abelian.false-as-many-subgroups-of-order-as-index-nonabelian: S3 order 2: ", Number(AllSubgroups(S3), H -> Size(H) = 2), ", index 2: ", Number(AllSubgroups(S3), H -> Size(H) = 3), "; #subgroups of S3 ", Length(AllSubgroups(S3)));
C2 := CyclicGroup(2);;
P("grp.abelian.false-homomorphisms-into-any-group-extend: homs C4 -> C2 sending g^2 to the generator: ", Number(AllHomomorphisms(C4, C2), f -> Image(f, g^2) <> One(C2)), "; squares in C2: ", Set(List(Elements(C2), z -> z^2)));
P("grp.abelian.false-quotient-is-a-complementary-subgroup: subgroups of order 2 in C4: ", Number(AllSubgroups(C4), H -> Size(H) = 2), "; C4 ~ C2xC2: ", IdGroup(C4) = IdGroup(V4));
# exercises
C6 := CyclicGroup(6);; g6 := First(Elements(C6), z -> Order(z) = 6);; w := E(6);;
J := chi -> First([0..5], j -> g6^chi = w^j);;
P("x.grp.abelian.characters.01: C6 rows = omega^(jk): ", Set(List(Chars(C6), c -> Row(c, List([0..5], k -> g6^k)))) = Set(List([0..5], j -> List([0..5], k -> w^(j*k)))), "; [j, order, real] ", SortedList(List(Chars(C6), c -> [J(c), ChOrd(C6,c), ForAll(Elements(C6), x -> GaloisCyc(x^c, -1) = x^c)])));
C12 := CyclicGroup(12);;
P("x.grp.abelian.characters.02: (a) all C6 values 6th roots: ", ForAll(Chars(C6), c -> ForAll(Elements(C6), x -> (x^c)^6 = 1)), " (b) value i occurs: ", ForAny(Chars(C6), c -> ForAny(Elements(C6), x -> x^c = i4)), " (d) real-valued chars of C12: ", Number(Chars(C12), c -> ForAll(Elements(C12), x -> GaloisCyc(x^c,-1) = x^c)), " (e) V4 takes -i: ", ForAny(Chars(V4), c -> ForAny(Elements(V4), x -> x^c = -i4)));
U9 := Units(ZmodnZ(9));; two := ZmodnZObj(2,9);;
real9 := Filtered(Chars(U9), c -> ForAll(Elements(U9), x -> GaloisCyc(x^c,-1) = x^c));;
P("x.grp.abelian.characters.04: (a) U9 cyclic ", IsCyclic(U9), ", powers of 2 mod 9 ", List([1..6], k -> 2^k mod 9), "; real-valued chars ", Length(real9), "; values of the nontrivial one at 1,2,4,5,7,8: ", List([1,2,4,5,7,8], k -> ZmodnZObj(k,9)^First(real9, c -> two^c = -1)), "; squares mod 9 among units ", Set(List([1,2,4,5,7,8], x -> x^2 mod 9)));
U12 := Units(ZmodnZ(12));;
P("  (b) units mod 12 self-inverse: ", ForAll(Elements(U12), x -> x^2 = One(U12)), "; 5*7 mod 12 = ", 35 mod 12, "; table rows on 1,5,7,11 = lesson: ", Set(List(Chars(U12), c -> List([1,5,7,11], k -> ZmodnZObj(k,12)^c))) = Set([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]), "; chi5(a) = 1 iff a = 1 mod 3: ", ForAll([1,5,7,11], k -> (k mod 3 = 1) = ([1,-1,1,-1][Position([1,5,7,11],k)] = 1)), "; chi7(a) = 1 iff a = 1 mod 4: ", ForAll([1,5,7,11], k -> (k mod 4 = 1) = ([1,1,-1,-1][Position([1,5,7,11],k)] = 1)));
G := AbelianGroup([2,4]);;
P("x.grp.abelian.characters.05: C2xC4 character orders ", Collected(List(Chars(G), c -> ChOrd(G,c))), "; element orders ", OrdersHist(G));
G := AbelianGroup([4,6]);;
P("x.grp.abelian.characters.06: C4xC6 real-valued chars ", Number(Chars(G), c -> ForAll(Elements(G), x -> GaloisCyc(x^c,-1) = x^c)), "; chars of order 12 ", Number(Chars(G), c -> ChOrd(G,c) = 12), "; max character order ", Maximum(List(Chars(G), c -> ChOrd(G,c))), " (|G| = 24, so dual cyclic iff 24)");
P("x.grp.abelian.characters.07: C4, characters with value -1 at x^2: ", Number(Chars(C4), c -> (g^2)^c = -1), ", their values at x: ", Set(List(Filtered(Chars(C4), c -> (g^2)^c = -1), c -> g^c)));
G := AbelianGroup([3,9]);;
a := First(GeneratorsOfGroup(G), z -> Order(z) = 3);; b := First(Elements(G), z -> Order(z) = 9 and not a in Subgroup(G,[z]) and z^3 <> One(G));;
S3s := Set(List([a, b^3, a*b^3, a*b^6], z -> Subgroup(G,[z])));; S9s := Set(Concatenation([Subgroup(G,[a,b^3])], List([b, a*b, a^2*b], z -> Subgroup(G,[z]))));;
P("x.grp.abelian.characters.09: C3xC9 subgroups of order 3: ", Number(AllSubgroups(G), H -> Size(H) = 3), ", order 9: ", Number(AllSubgroups(G), H -> Size(H) = 9), ", cyclic of order 9: ", Number(AllSubgroups(G), H -> Size(H) = 9 and IsCyclic(H)), "; elements of order 9: ", Number(Elements(G), z -> Order(z) = 9), "; lesson's 4 + 4 generators give all of them: ", Length(S3s) = 4 and ForAll(S3s, H -> Size(H) = 3), " ", Length(S9s) = 4 and ForAll(S9s, H -> Size(H) = 9));
ok := true;;
for n in [1..24] do for G in AbelianOfOrder(n) do Xc := Chars(G);; subs := AllSubgroups(G);;
  for H in subs do for K in subs do
    if Set(Ann(G, ClosureGroup(H,K))) <> Intersection(Set(Ann(G,H)), Set(Ann(G,K))) then ok := false; fi;
    if Set(Ann(G, Intersection(H,K))) <> Set(List(Cartesian(Ann(G,H), Ann(G,K)), p -> p[1]*p[2])) then ok := false; fi;
  od; od; od; od;
P("x.grp.abelian.characters.11: (HK)^perp = H^perp cap K^perp and (H cap K)^perp = H^perp K^perp, abelian order <= 24: ", ok);
ok := true;;
for n in [1..100] do for G in AbelianOfOrder(n) do
  if IsCyclic(G) <> ForAll(PrimeDivisors(n), p -> Number(AllSubgroups(G), H -> Index(G,H) = p) <= 1) then ok := false; fi; od; od;
A4 := AlternatingGroup(4);;
P("x.grp.abelian.characters.12: (a) abelian order <= 100: ", ok, "; (b) A4 subgroups of index 2, 3: ", Number(AllSubgroups(A4), H -> Index(A4,H) = 2), ", ", Number(AllSubgroups(A4), H -> Index(A4,H) = 3), "; order 2: ", Number(AllSubgroups(A4), H -> Size(H) = 2), "; cyclic ", IsCyclic(A4), "; lesson (12)(34)(13)(24) = ", LP([(1,2)(3,4),(1,3)(2,4)]));
SubNotQuot := function(G) local qs; qs := List(NormalSubgroups(G), N -> IdGroup(G/N)); return ForAny(List(ConjugacyClassesSubgroups(G), Representative), H -> not IdGroup(H) in qs); end;
QuotNotSub := function(G) local ss; ss := List(List(ConjugacyClassesSubgroups(G), Representative), IdGroup); return ForAny(NormalSubgroups(G), N -> not IdGroup(G/N) in ss); end;
P("x.grp.abelian.characters.13: least (order, id) with a subgroup not ~ any quotient: ", First(Concatenation(List([1..16], n -> List(AllSmallGroups(n), IdGroup))), id -> SubNotQuot(SmallGroup(id))), "; with a quotient not ~ any subgroup: ", First(Concatenation(List([1..16], n -> List(AllSmallGroups(n), IdGroup))), id -> QuotNotSub(SmallGroup(id))), " (S3 = [6,1], Q8 = [8,4]); groups of order < 6 abelian: ", ForAll([1..5], n -> ForAll(AllSmallGroups(n), IsAbelian)), "; lesson (13)(12)(13)^-1 = ", LP([(1,3),(1,2),(1,3)^-1]));
ok := true;;
for n in [1..48] do for G in AbelianOfOrder(n) do Xc := Chars(G);;
  for m in [1..8] do Gm := Set(List(Elements(G), z -> z^m));;
    for x in Elements(G) do
      if (x in Gm) <> ForAll(Filtered(Xc, c -> ForAll(Elements(G), y -> (y^c)^m = 1)), c -> x^c = 1) then ok := false; fi; od; od; od; od;
G := CyclicGroup(2);;
P("x.grp.abelian.characters.14: (a) abelian order <= 48, n <= 8: ", ok, "; (b) C2, n=4: chars of order 4: ", Number(Chars(G), c -> ChOrd(G,c) = 4), ", G^4 = ", Size(Set(List(Elements(G), z -> z^4))), "; (c) powers of 2 mod 13 ", List([1..12], k -> 2^k mod 13), "; 6^2 mod 13 = ", 36 mod 13, "; squares mod 13 contain 10: ", 10 in Set(List([1..12], x -> x^2 mod 13)));
ok := true;;
for n in [1..32] do for G in AbelianOfOrder(n) do Xc := Chars(G);;
  for m in [1..6] do Xm := Filtered(Xc, c -> ForAll(Elements(G), y -> (y^c)^m = 1));;
    for x in Elements(G) do
      if Number(Elements(G), y -> y^m = x) <> Sum(Xm, c -> x^c) then ok := false; fi; od; od; od; od;
U13 := Units(ZmodnZ(13));;
P("x.grp.abelian.characters.15: (a) #{x : x^n = a} = sum over chi^n = 1 of chi(a), abelian order <= 32, n <= 6: ", ok, "; (b) solutions of x^3 = 5 mod 13: ", Filtered([1..12], x -> x^3 mod 13 = 5), ", of x^3 = 2: ", Filtered([1..12], x -> x^3 mod 13 = 2), "; 2^9 mod 13 = ", 2^9 mod 13, "; 2^3, 2^7, 2^11 mod 13: ", List([3,7,11], k -> 2^k mod 13), "; character sums ", List([5,2], k -> Sum(Filtered(Chars(U13), c -> ForAll(Elements(U13), y -> (y^c)^3 = 1)), c -> ZmodnZObj(k,13)^c)));
ok := true;; Ls := Concatenation(List([1..8], n -> AbelianOfOrder(n)));;
for G in Ls do for H in Ls do if Length(AllHomomorphisms(G,H)) <> Length(AllHomomorphisms(H,G)) then ok := false; fi; od; od;
P("x.grp.abelian.characters.16: |Hom(G,H)| = |Hom(H,G)| for abelian G, H of order <= 8: ", ok, "; |Hom(C2,S3)| = ", Length(AllHomomorphisms(C2,S3)), ", |Hom(S3,C2)| = ", Length(AllHomomorphisms(S3,C2)), "; |Hom(C_m,C_n)| = gcd for m,n <= 12: ", ForAll([1..12], m -> ForAll([1..12], n -> Length(AllHomomorphisms(CyclicGroup(m), CyclicGroup(n))) = Gcd(m,n))));
Compat := function(n) local G, g, X, auts, Phi;
  G := CyclicGroup(n); g := First(Elements(G), z -> Order(z) = n); X := Chars(G); auts := Elements(AutomorphismGroup(G));
  Phi := {chi, x} -> chi^First([0..n-1], k -> g^k = x);     # the isomorphism g -> chi
  return ForAny(Filtered(X, c -> ChOrd(G,c) = n), chi ->
    ForAll(auts, al -> ForAll(Elements(G), y -> y^Phi(chi, Image(al, g)) = Image(Inverse(al), y)^chi)));
end;
P("x.grp.abelian.characters.17: n <= 40 with a compatible isomorphism C_n -> dual (brute force): ", Filtered([1..40], Compat), "; n <= 200 with k^2 = 1 mod n for all units k: ", Filtered([1..200], n -> ForAll(UnitsMod(n), k -> k^2 mod n = 1 mod n)), "; divisors of 24: ", DivisorsInt(24));
P("#time ", Runtime()-T0);

#################################################################
P("\n===== 09-free-abelian.md");
Det := M -> DeterminantMat(M);
InLat := {v, L} -> SolutionIntMat(L, v) <> fail;          # v an integer combination of the rows of L
SameLat := {L1, L2} -> ForAll(L1, v -> InLat(v, L2)) and ForAll(L2, v -> InLat(v, L1));
SNFd := M -> (function() local S; S := SmithNormalFormIntegerMat(M); return List([1..Minimum(Length(S), Length(S[1]))], i -> S[i][i]); end)();
# abelian group Z^n / <rows of A>, as abelian invariants of a finitely presented group (0 = infinite cyclic)
FpInv := function(n, A) local F, x, rels;
  F := FreeGroup(n); x := GeneratorsOfGroup(F);
  rels := Concatenation(List(A, r -> Product([1..n], i -> x[i]^r[i])), List(Combinations([1..n], 2), c -> Comm(x[c[1]], x[c[2]])));
  return AbelianInvariants(F / rels); end;
u := [2,1];; v := [1,1];;
P("grp.abelian.pair-a-basis-of-z2-and-q: det[u v] ", Det(TransposedMat([u,v])), "; u - v = ", u - v, ", -u + 2v = ", -u + 2*v, "; det[u' v'] ", Det(TransposedMat([[2,0],[0,1]])), "; (1,0) in <u',v'>: ", InLat([1,0], [[2,0],[0,1]]), "; 15*(2/3) - 8*(5/4) = ", 15*(2/3) - 8*(5/4), "; relation 2w - w1 u' - 2 w2 v' = 0 for w = (3,-7): ", 2*[3,-7] - 3*[2,0] - 2*(-7)*[0,1]);
P("grp.abelian.eg-q-has-no-basis: 2*(2/3) - 5/4 = ", 2*(2/3) - 5/4, "; 2/3 = 8/12, 5/4 = 15/12, gcd(8,15) = ", Gcd(8,15));
B := [[2,0,0],[1,1,0],[1,0,1]];;
P("grp.abelian.eg-basis-of-a-subgroup-of-z3: det ", Det(B), "; Z^3/H invariants (H = <basis>) ", FpInv(3, B), "; each basis vector has even coordinate sum: ", ForAll(B, w -> IsEvenInt(Sum(w))), "; formula reproduces every v in H with |coords| <= 4: ", ForAll(Filtered(Tuples([-4..4],3), w -> IsEvenInt(Sum(w))), w -> (w[1]-w[2]-w[3])/2*B[1] + w[2]*B[2] + w[3]*B[3] = w and IsInt((w[1]-w[2]-w[3])/2)), "; generators (1,0,1),(1,1,0),(2,0,0) and (0,1,1) span the same lattice: ", SameLat(B, [[1,0,1],[1,1,0],[0,1,1],[2,0,0]]));
Fm := [[1,2,3],[0,1,1]];;   # f as a 2x3 matrix acting on columns
fz := w -> Fm * w;;
P("grp.abelian.eg-splitting-a-map-onto-z2: f(1,0,0) ", fz([1,0,0]), " f(-3,0,1) ", fz([-3,0,1]), "; kernel basis (GAP) ", NullspaceIntMat(TransposedMat(Fm)), "; det[(1,1,-1),(1,0,0),(-3,0,1)] ", Det(TransposedMat([[1,1,-1],[1,0,0],[-3,0,1]])), "; a=(0,1,0): f(a) ", fz([0,1,0]), ", s(f(a)) ", (function(pq) return [pq[1]-3*pq[2], 0, pq[2]]; end)(fz([0,1,0])), ", a - s(f(a)) ", [0,1,0] - [-1,0,1]);
P("grp.abelian.false-independent-set-extends-to-basis: (1,0) in <(2,0),(0,1)>: ", InLat([1,0], [[2,0],[0,1]]), "; vectors (c,d) with |c|,|d| <= 20 completing (2,0) to a basis: ", Number(Tuples([-20..20],2), cd -> AbsInt(Det([[2,0],cd])) = 1));
P("grp.abelian.false-generating-set-contains-a-basis: 3*2 - 2*3 = ", 3*2-2*3, "; gcds of subsets of {2,3}: ", [Gcd(2,2), Gcd(3,3), Gcd(2,3)], "; (2,0),(0,3),(1,1) generate Z^2 (SNF): ", SNFd([[2,0],[0,3],[1,1]]), "; pair dets ", [Det([[2,0],[0,3]]), Det([[2,0],[1,1]]), Det([[0,3],[1,1]])]);
F2 := FreeGroup(2);;
C2g := CyclicGroup(2);; hom := GroupHomomorphismByImages(F2, C2g, GeneratorsOfGroup(F2), [C2g.1, C2g.1]);; K := Kernel(hom);;
P("grp.abelian.false-zn-is-a-free-group: lesson (12)(23) = ", LP([(1,2),(2,3)]), ", (23)(12) = ", LP([(2,3),(1,2)]), "; false-subgroup-rank-bound-nonabelian: index of kernel of F2 -> C2 ", Index(F2, K), ", its abelianization ", AbelianInvariants(K), " (free of rank 3)");
P("grp.abelian.false-every-surjection-splits: elements t of Z with 2t = 0 in [-100..100]: ", Filtered([-100..100], t -> 2*t = 0));
# exercises
P("x.grp.abelian.free-abelian.01: dets (a) ", Det(TransposedMat([[3,5],[1,2]])), " (b) ", Det(TransposedMat([[2,3],[4,5]])), " (d) ", Det(TransposedMat([[1,2,3],[0,1,4],[5,6,0]])), " (e) ", Det(TransposedMat([[1,1,0],[0,1,1],[1,0,1]])), "; (b) (1,0) in span ", InLat([1,0], [[2,3],[4,5]]), "; (c) (1,2)-2(3,4)+(5,6) = ", [1,2]-2*[3,4]+[5,6], "; (e) (1,0,0) in span ", InLat([1,0,0], [[1,1,0],[0,1,1],[1,0,1]]));
sols := Filtered(Tuples([-40..40],2), xy -> AbsInt(5*xy[2] - 7*xy[1]) = 1);;
P("x.grp.abelian.free-abelian.02: all v in [-40,40]^2 with (5,7),v a basis are +-(2,3)+t(5,7): ", ForAll(sols, xy -> ForAny([-10..10], t -> xy = [2,3] + t*[5,7] or xy = -[2,3] + t*[5,7])), " (", Length(sols), " found); 3*5 - 2*7 = ", 3*5-2*7);
P("x.grp.abelian.free-abelian.03/04: nonzero (a,b), |a|,|b| <= 10: in a basis (partner in [-10,10]^2) <=> gcd 1: ", ForAll(Filtered(Tuples([-10..10],2), ab -> ab <> [0,0]), ab -> (Gcd(ab) = 1) = ForAny(Tuples([-10..10],2), cd -> AbsInt(Det([ab, cd])) = 1)), "; det[(6,10,15),(0,1,1),(1,0,1)] ", Det([[6,10,15],[0,1,1],[1,0,1]]), "; Euclid chain gcds ", List([[6,10,15],[6,4,15],[2,4,15],[2,0,15],[2,0,1],[0,0,1]], Gcd));
L5 := [[1,2,3],[4,5,6],[7,8,9]];;
P("x.grp.abelian.free-abelian.05: HNF ", HermiteNormalFormIntegerMat(L5), "; same lattice as (1,2,3),(0,3,6): ", SameLat(L5, [[1,2,3],[0,3,6]]), "; rank ", RankMat(L5), "; (2,1,0), (1,1,1), (0,1,2) in H: ", List([[2,1,0],[1,1,1],[0,1,2]], w -> InLat(w, L5)), "; 2(1,2,3) - (0,3,6) = ", 2*[1,2,3] - [0,3,6]);
P("x.grp.abelian.free-abelian.06: (d) index of 2Z^2: ", Product(FpInv(2, [[2,0],[0,2]])));
Fm := [[1,1,1,1],[1,-1,2,0]];;
P("x.grp.abelian.free-abelian.11: SNF of f ", SNFd(Fm), " (onto iff 1,1); f(k1), f(k2) ", Fm*[1,1,0,-2], " ", Fm*[-2,0,1,1], "; kernel lattice = <k1,k2>: ", SameLat(NullspaceIntMat(TransposedMat(Fm)), [[1,1,0,-2],[-2,0,1,1]]), "; det of k1,k2,e4,e1-e4: ", Det([[1,1,0,-2],[-2,0,1,1],[0,0,0,1],[1,0,0,-1]]));
QnG := {n, A, m} -> Product(FpInv(n, Concatenation(A, List(IdentityMat(n), r -> m*r))));
P("x.grp.abelian.free-abelian.12: |Z^4/3Z^4| ", QnG(4, [], 3), "; Z x C2: |G/2G| ", QnG(2, [[0,2]], 2), " |G/3G| ", QnG(2, [[0,2]], 3), "; Z^2 x C6: |G/2G| ", QnG(3, [[0,0,6]], 2), " |G/3G| ", QnG(3, [[0,0,6]], 3));
P("x.grp.abelian.free-abelian.13: (b) gcds of pairs of 6,10,15: ", [Gcd(6,10), Gcd(6,15), Gcd(10,15)], "; 6+10-15 = ", 6+10-15, "; (a) 3(1,1)-(0,3)-(2,0) = ", 3*[1,1]-[0,3]-[2,0]);
ok := true;;
for M in Filtered(Tuples(Tuples([-2..2],3),2), M -> SNFd(M) = [1,1]) do if Length(NullspaceIntMat(TransposedMat(M))) <> 1 then ok := false; fi; od;
P("x.grp.abelian.free-abelian.14: (b) every surjection Z^3 -> Z^2 with entries in [-2,2] has kernel of rank 1: ", ok);
P("x.grp.abelian.free-abelian.17: subgroups of index n in Z^2 = subgroups of order n of (Z/n)^2, n=1..12: ", List([1..12], n -> Number(AllSubgroups(AbelianGroup(Filtered([n,n], x -> x > 1))), H -> Size(H) = n)), "; sigma(n): ", List([1..12], Sigma));
P("#time ", Runtime()-T0);

#################################################################
P("\n===== 10-smith-normal-form.md");
A := [[2,4],[6,2]];; Pm := [[1,0],[3,-1]];; Qm := [[1,-2],[0,1]];;
psi := xy -> [xy[1] mod 2, (xy[2] - 2*xy[1]) mod 10];;
P("grp.abelian.pair-two-relations-and-one-relation: SNF ", SNFd(A), " Fp invariants ", FpInv(2, A), " det ", Det(A), "; after row op ", [A[1], A[2]-3*A[1]], "; (x,y)->(x,y-2x) on (2,4), (0,-10): ", [[2,4-4],[0,-10]], "; case 2 Fp invariants ", FpInv(2, [[2,4]]), "; (1,2) in <(2,4)>: ", InLat([1,2], [[2,4]]), ", 2(1,2) = ", 2*[1,2]);
P("grp.abelian.eg-two-relations-c2-x-c10: PAQ ", Pm*A*Qm, " det P ", Det(Pm), " det Q ", Det(Qm), " Q^-1 ", Qm^-1, "; (6,2) = 3(2,4) - (0,10): ", 3*[2,4]-[0,10] = [6,2], "; psi kills relations ", [psi([2,4]), psi([6,2])], "; psi injective on 20 reps ", Length(Set(List(Cartesian([0..1],[0..9]), psi))) = 20, "; psi(e1) ", psi([1,0]), " psi(e2) ", psi([0,1]), "; Delta1 ", Gcd(Flat(A)), " Delta2 ", AbsInt(Det(A)), "; orders of classes of e1, e2: ", List([[1,0],[0,1]], w -> First([1..100], k -> InLat(k*w, A))), "; elementary divisors ", AbelianInvariants(AbelianGroup([2,10])));
psi2 := xy -> [xy[1] mod 2, xy[2] - 2*xy[1]];;
P("grp.abelian.eg-one-relation-z-x-c2: SNF ", SmithNormalFormIntegerMat([[2,4]]), "; [2,4]*Q ", [[2,4]]*Qm, "; psi(x,y) = 0 exactly on multiples of (2,4) in [-6,6]^2: ", ForAll(Tuples([-6..6],2), w -> (psi2(w) = [0,0]) = InLat(w, [[2,4]])), "; psi(0,1) ", psi2([0,1]), " psi(1,3) ", psi2([1,3]), "; order of class of (1,2): ", First([1..10], k -> InLat(k*[1,2], [[2,4]])));
A := [[2,4,4],[4,2,8],[6,0,12]];; Pm := [[1,0,0],[2,-1,0],[1,-2,1]];; Qm := [[1,-2,-2],[0,1,0],[0,0,1]];;
P("grp.abelian.eg-three-relations-rank-one: SNF ", SNFd(A), "; PAQ ", Pm*A*Qm, "; det P, Q ", Det(Pm), " ", Det(Qm), "; Q^-1 ", Qm^-1, "; row1 - 2 row2 + row3 = ", A[1]-2*A[2]+A[3], "; det A ", Det(A), "; (4,2,8) = 2(2,4,4) - (0,6,0): ", 2*[2,4,4]-[0,6,0] = [4,2,8], "; Fp invariants ", FpInv(3, A), "; Delta1 ", Gcd(Flat(A)), " Delta2 ", Gcd(Flat(List(Combinations([1..3],2), r -> List(Combinations([1..3],2), c -> Det(A{r}{c}))))), "; orders of classes of f1, f2, f3: ", List([[1,2,2],[0,1,0],[0,0,1]], w -> First([1..100], k -> InLat(k*w, A))));
M := [[4,0],[0,6]];; steps := [];;
M := [M[1]+M[2], M[2]];; Add(steps, M);; M := TransposedMat(M);; M := [M[1], M[2]-M[1]];; M := TransposedMat(M);; Add(steps, M);;
M := List(M, r -> [r[2], r[1]]);; Add(steps, M);; M := List(M, r -> [r[1], r[2]-2*r[1]]);; Add(steps, M);;
M := [M[1], M[2]-3*M[1]];; Add(steps, M);; M := [M[1], -M[2]];; Add(steps, M);;
P("grp.abelian.eg-diagonal-four-six: steps ", steps, "; SNF ", SNFd([[4,0],[0,6]]), "; order hists C4xC6, C2xC12: ", OrdersHist(AbelianGroup([4,6])), " ", OrdersHist(AbelianGroup([2,12])));
sfun := x -> -x;; tfun := x -> 1 - x;;
P("grp.abelian.false-torsion-elements-form-subgroup-nonabelian: s(s(x)), t(t(x)) at x=5: ", [sfun(sfun(5)), tfun(tfun(5))], "; (s o t)(x) - x on [-5..5]: ", Set(List([-5..5], x -> sfun(tfun(x)) - x)), "; (t o s)(x) - x: ", Set(List([-5..5], x -> tfun(sfun(x)) - x)));
P("grp.abelian.false-complement-of-torsion-unique: (1,1) a multiple of (1,0) in Z x C2: false by inspection of the second coordinate; (z,c) = z(1,1) + (0,c-z) for z in [-3..3], c in {0,1}: ", ForAll(Cartesian([-3..3],[0,1]), zc -> [zc[1], (zc[1] + (zc[2]-zc[1])) mod 2] = [zc[1], zc[2]]));
M := [[2,0],[0,3]];; M := [M[1]+M[2], M[2]];; M := TransposedMat(M);; M := [M[1], M[2]-M[1]];; M := TransposedMat(M);; M := List(M, r -> [r[2], r[1]]);; M := List(M, r -> [r[1], r[2]-2*r[1]]);; M := [M[1], M[2]-3*M[1]];; M := [M[1], -M[2]];;
P("grp.abelian.false-diagonal-entries-are-invariants: diag(2,3) after the lesson's operations ", M, "; SNF diag(2,3) ", SNFd([[2,0],[0,3]]), "; SNF diag(4,6) ", SNFd([[4,0],[0,6]]));
P("grp.abelian.false-every-basis-of-h-is-aligned: det ", Det([[2,0],[2,4]]), "; <(2,0),(2,4)> = <(2,0),(0,4)>: ", SameLat([[2,0],[2,4]], [[2,0],[0,4]]), "; aligned forms a f, b f' with a | 2, b | 2 and f, f' a basis: possible? ", ForAny(Cartesian([1,2],[1,2]), ab -> IsInt([2,0]/ab[1]) and IsInt([2,4]/ab[2]) and AbsInt(Det([[2,0]/ab[1], [2,4]/ab[2]])) = 1));
P("grp.abelian.false-equal-quotients-equal-subgroups: Fp invariants of Z^2/<(2,0)>, Z^2/<(0,2)>: ", FpInv(2, [[2,0]]), " ", FpInv(2, [[0,2]]), "; (0,2) in <(2,0)>: ", InLat([0,2], [[2,0]]));
P("x.grp.abelian.smith-normal-form.01: SNF ", SNFd([[3,6],[6,3]]), " Fp ", FpInv(2, [[3,6],[6,3]]));
A := [[4,6,10],[6,4,10]];; Qm := [[-1,3,-1],[1,-2,-1],[0,0,1]];;
P("x.grp.abelian.smith-normal-form.02: SNF ", SNFd(A), " Fp ", FpInv(3, A), "; Delta2 ", Gcd(List(Combinations([1..3],2), c -> Det(A{[1,2]}{c}))), "; 2x2 minors ", List(Combinations([1..3],2), c -> Det(A{[1,2]}{c})), "; AQ ", A*Qm, "; Q^-1 ", Qm^-1, "; (6,4,10) = 10 f2 - 2 f1: ", 10*[1,1,2]-2*[2,3,5] = [6,4,10], "; orders of 2a+3b+5c, a+b+2c, c: ", List([[2,3,5],[1,1,2],[0,0,1]], w -> First([1..100], k -> InLat(k*w, A))));
A := [[2,0,2],[0,2,2],[2,2,0]];;
P("x.grp.abelian.smith-normal-form.03: |det| ", AbsInt(Det(A)), " SNF ", SNFd(A), " Fp ", FpInv(3, A), "; elements of order 2 in C2xC2xC4: ", Number(Elements(AbelianGroup([2,2,4])), z -> Order(z) = 2));
P("x.grp.abelian.smith-normal-form.04: (a) Fp ", FpInv(2, [[3,5]]), "; 5*2 - 3*3 = ", 5*2-3*3, "; (b) (1,0) + (-1,1) = (0,1) of order 2 in Z x C2; (c) Fp ", FpInv(3, [[2,4,6]]), " det[(1,2,3),e2,e3] ", Det([[1,2,3],[0,1,0],[0,0,1]]));
ok := [true, true];;
for ab in Filtered(Tuples([-6..6],2), ab -> ab <> [0,0]) do if SNFd([ab]) <> [Gcd(ab)] then ok[1] := false; fi; od;
for M in Tuples(Tuples([-2..2],2),2) do d := SNFd(M);;
  if (Number(d, x -> x <> 1) <= 1) <> (Gcd(Flat(M)) = 1) then ok[2] := false; fi; od;
P("x.grp.abelian.smith-normal-form.05: (a) SNF of (a,b) = gcd for (a,b) in [-6,6]^2: ", ok[1], "; (b) Fp of 2I: ", FpInv(2, [[2,0],[0,2]]), "; (c) cyclic <=> gcd of entries 1, all 2x2 matrices with entries in [-2,2]: ", ok[2]);
P("x.grp.abelian.smith-normal-form.11: (a) torsion types of order 72: ", List(AbelianTypes(72), IFL), "; (b) d(Z^2 x T) = 2 + #IF: ", Collected(List(AbelianTypes(72), t -> 2 + Length(IFL(t)))), "; d(Z^2xT) for T=C72 via |G/pG| max: ", Maximum(List([2,3], p -> Length(Filtered(FpInv(3, [[0,0,72]]), x -> x mod p = 0)))));
Gna := function(n, a) local A, i; A := NullMat(n, n); for i in [1..n] do A[i][i] := 1; A[i][(i mod n)+1] := A[i][(i mod n)+1] + a; od; return A; end;
ok := true;;
for n in [2..6] do for a in [-3..3] do Nn := 1 - (-a)^n;; inv := FpInv(n, Gna(n,a));;
  if Nn = 0 then if inv <> [0] then ok := false; fi; elif AbsInt(Nn) = 1 then if inv <> [] then ok := false; fi;
  elif Product(inv) <> AbsInt(Nn) or not IsCyclic(AbelianGroup(inv)) then ok := false; fi;
  if Det(Gna(n,a)) <> Nn then ok := false; fi; od; od;
P("x.grp.abelian.smith-normal-form.15: (a) G_{n,1}, n=2..5: ", List([2..5], n -> FpInv(n, Gna(n,1))), "; (b) G22 ", FpInv(2, Gna(2,2)), " G32 ", FpInv(3, Gna(3,2)), " G42 ", FpInv(4, Gna(4,2)), " G3,-2 ", FpInv(3, Gna(3,-2)), " G_{n,-1} ", List([2..5], n -> FpInv(n, Gna(n,-1))), "; conjecture and det = 1-(-a)^n for n <= 6, |a| <= 3: ", ok, "; SNF of G_{4,1}: ", SNFd(Gna(4,1)));
P("x.grp.abelian.smith-normal-form.16: subgroups of index m in Z^2, m=1..12: ", List([1..12], n -> Number(AllSubgroups(AbelianGroup(Filtered([n,n], x -> x > 1))), H -> Size(H) = n)), " sigma ", List([1..12], Sigma));
P("x.grp.abelian.smith-normal-form.20: G1 ", FpInv(2, [[6,4],[4,6]]), " G2 ", FpInv(2, [[1,3],[3,-11]]), " G3 ", FpInv(2, [[4,0],[0,5]]), " G4 ", FpInv(2, [[2,4],[6,2]]), "; SNFs ", List([[[6,4],[4,6]], [[1,3],[3,-11]], [[4,0],[0,5]], [[2,4],[6,2]]], SNFd));
P("#time ", Runtime()-T0);
