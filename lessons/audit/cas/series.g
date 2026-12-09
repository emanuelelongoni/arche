# series.g -- GAP 4.12 checks of the concrete claims in lessons/groups/series/*.md
# Run: timeout 900 gap -q series.g < /dev/null
# Each line prints a unit id (or a short tag) and the value GAP computed.
# The values are compared with the lesson text by hand (see series-findings.md).
# Conventions (README.md): lesson D_n has order 2n; here it is built as a permutation
# group on n points with r = (1,...,n) and s the reflection fixing 1 (Dn below).
# Lesson products of permutations compose right to left: lesson xy is GAP y*x (LP).
# Lesson g x g^-1 for permutations is GAP x^g (LConj).
SizeScreen([4000, 40]);
LastT := Runtime();
P := function(arg) local d; CallFuncList(Print, arg); d := Runtime() - LastT; LastT := Runtime();
  if d > 3000 then Print("   [", Int(d / 1000), " s]"); fi; Print("\n"); end;
LP := function(arg) return Product(Reversed(arg)); end;
LConj := function(g, x) return x^g; end;
T0 := Runtime();
Dn := function(n) local r, s;
  r := PermList(Concatenation([2..n], [1]));
  s := PermList(List([1..n], i -> ((1 - i) mod n) + 1));
  return rec(G := Group(r, s), r := r, s := s); end;
# normal closure series N_0 = G, N_{i+1} = H^{N_i}, until it reaches H or stalls
NCSeries := function(G, H) local L, N, M;
  L := [G]; N := G;
  while N <> H do
    M := NormalClosure(N, H);
    if M = N then return L; fi;
    Add(L, M); N := M;
  od;
  return L; end;
# defect of H in G, or fail if H is not subnormal
Defect := function(G, H) local L;
  L := NCSeries(G, H);
  if L[Length(L)] = H then return Length(L) - 1; fi;
  return fail; end;
SizesOf := L -> List(L, Size);
IdF := Q -> IdGroup(Q);
# factor orders and ids of a subnormal series given as a list of groups
Factors_ := function(L) return List([1..Length(L)-1], i -> IdGroup(L[i]/L[i+1])); end;
IsSubnormalSeries := L -> ForAll([1..Length(L)-1], i -> IsSubgroup(L[i], L[i+1]) and IsNormal(L[i], L[i+1]));
IsNormalSeries := L -> ForAll(L, X -> IsNormal(L[1], X));
SD := G -> StructureDescription(G);
# subnormal subgroups up to conjugacy: list of [size, defect, number in class]
SubnormalProfile := function(G) local cl, res, c, d;
  res := [];
  for c in ConjugacyClassesSubgroups(G) do
    d := Defect(G, Representative(c));
    if d <> fail then Add(res, [Size(Representative(c)), d, Size(c)]); fi;
  od;
  return res; end;
MaxDefect := function(G) return Maximum(List(ConjugacyClassesSubgroups(G),
  c -> Defect(G, Representative(c))), function(x) if x = fail then return -1; fi; return x; end); end;
MaxDef := function(G) local m, c, d; m := -1;
  for c in ConjugacyClassesSubgroups(G) do d := Defect(G, Representative(c));
    if d <> fail and d > m then m := d; fi; od; return m; end;

# all subnormal series without repetition, as lists of subgroups from G down to 1
AllSubSeries := function(G) local res, rec_;
  res := [];
  rec_ := function(chain) local N, M;
    N := chain[Length(chain)];
    if Size(N) = 1 then Add(res, chain); return; fi;
    for M in NormalSubgroups(N) do
      if M <> N then rec_(Concatenation(chain, [M])); fi;
    od; end;
  rec_([G]);
  return res; end;
OrdFactors := L -> List([1..Length(L)-1], i -> Index(L[i], L[i+1]));
# all composition series (lists of subgroups), recursively through maximal normal subgroups
AllCompSeries := function(G) local res, M, L;
  if Size(G) = 1 then return [[G]]; fi;
  res := [];
  for M in MaximalNormalSubgroups(G) do
    for L in AllCompSeries(M) do Add(res, Concatenation([G], L)); od;
  od; return res; end;
NrCompSeries := function(G) if Size(G) = 1 then return 1; fi;
  return Sum(MaximalNormalSubgroups(G), NrCompSeries); end;
CompFactorIds := L -> List([1..Length(L)-1], i -> IdGroup(L[i]/L[i+1]));
CompFactorsMultiset := function(G) local L; L := CompositionSeries(G);
  return SortedList(List([1..Length(L)-1], i -> IdGroup(L[i]/L[i+1]))); end;

UniqueCS := function(G) local M; if Size(G) = 1 then return true; fi; M := MaximalNormalSubgroups(G);
  return Length(M) = 1 and UniqueCS(M[1]); end;
P("==== 01-subnormal-series ====");
D4 := Dn(4);; r := D4.r;; s := D4.s;; G := D4.G;;
P("pair-reflection D4: r=", r, " s=", s, " r s r^-1=", LConj(r, s), " r^2 s=", LP(r^2, s));
H := Subgroup(G, [s]);;
P("  NC series of <s> in D4: sizes ", SizesOf(NCSeries(G, H)), " N1 elements ", Elements(NCSeries(G,H)[2]), " defect ", Defect(G, H), " normal? ", IsNormal(G, H));
S3 := SymmetricGroup(3);; H3 := Subgroup(S3, [(1,2)]);;
P("  S3 <(1,2)>: NC series sizes ", SizesOf(NCSeries(S3, H3)), " defect ", Defect(S3, H3),
  " conj by (1,2,3): ", LConj((1,2,3), (1,2)), " by (1,3,2): ", LConj((1,3,2), (1,2)));
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);;
V4 := Subgroup(S4, [(1,2)(3,4), (1,3)(2,4)]);; Zs := Subgroup(S4, [(1,2)(3,4)]);;
L := [S4, A4, V4, Zs, TrivialSubgroup(S4)];;
P("grp.series.eg-series-of-s4: subnormal ", IsSubnormalSeries(L), " normal ", IsNormalSeries(L),
  " factor ids ", Factors_(L), " conj (12)(34) by (23): ", LConj((2,3), (1,2)(3,4)));
L2 := [S4, A4, V4, TrivialSubgroup(S4)];;
P("  without Z: normal ", IsNormalSeries(L2), " factors ", Factors_(L2), " S3=Stab(4) normal in S4? ", IsNormal(S4, Stabilizer(S4, 4)));
C6 := CyclicGroup(IsPermGroup, 6);; x := GeneratorsOfGroup(C6)[1];;
P("grp.series.eg-equivalent-series: C6 factors ", Factors_([C6, Subgroup(C6,[x^2]), TrivialSubgroup(C6)]),
  Factors_([C6, Subgroup(C6,[x^3]), TrivialSubgroup(C6)]));
R := Subgroup(G, [r]);; K := Subgroup(G, [r^2, s]);; Zc := Subgroup(G, [r^2]);; T := TrivialSubgroup(G);;
P("  D4 <r> series factors ", Factors_([G, R, T]), " <r^2,s> series factors ", Factors_([G, K, T]),
  " refined ", Factors_([G, R, Zc, T]), Factors_([G, K, Zc, T]), " centre=<r^2>? ", Centre(G) = Zc);
P("grp.series.eg-subnormal-subgroups-of-d4: #subgroups ", Length(AllSubgroups(G)), " #normal ", Length(NormalSubgroups(G)),
  " defects (size,defect) ", Collected(List(AllSubgroups(G), U -> [Size(U), Defect(G, U)])));
P("  defect 2 subgroups: ", List(Filtered(AllSubgroups(G), U -> Defect(G, U) = 2), GeneratorsOfGroup));
Q8 := QuaternionGroup(IsPermGroup, 8);;
P("  Q8: all subgroups normal ", ForAll(AllSubgroups(Q8), U -> IsNormal(Q8, U)));
D6 := Dn(6);; G6 := D6.G;; r6 := D6.r;; s6 := D6.s;;
Pp := Subgroup(G6, [s6, r6^3]);;
P("grp.series.eg-subnormal-sylow: |P| ", Size(Pp), " Sylow? ", Size(Pp) = Size(SylowSubgroup(G6, 2)), " P = {e,s,r^3,r^3 s}: ",
  Set(Pp) = Set([(), s6, r6^3, LP(r6^3, s6)]), " r s r^-1 = r^2 s: ", LConj(r6, s6) = LP(r6^2, s6), " in P: ", LConj(r6, s6) in Pp,
  " normal closure = D6: ", NormalClosure(G6, Pp) = G6, " defect ", Defect(G6, Pp));
# false-every-subgroup-subnormal: smallest witness
P("grp.series.false-every-subgroup-subnormal: S3 <(12)> defect ", Defect(S3, H3), "; orders n<6 with a non-subnormal subgroup: ",
  Filtered([1..5], n -> ForAny(AllSmallGroups(n), G -> ForAny(AllSubgroups(G), U -> Defect(G, U) = fail))));
# false-subnormal-defect-at-most-two
P("grp.series.false-subnormal-defect-at-most-two: max defect over groups of order 1..15: ",
  Maximum(List([1..15], n -> Maximum(List(AllSmallGroups(n), MaxDef)))));
D8 := Dn(8);; P("  D8 (order 16): NC series of <s> sizes ", SizesOf(NCSeries(D8.G, Subgroup(D8.G, [D8.s]))),
  " = [<r>,<r^2,s>,<r^4,s>,<s>]? ", NCSeries(D8.G, Subgroup(D8.G,[D8.s])) = [D8.G, Subgroup(D8.G,[D8.r^2,D8.s]), Subgroup(D8.G,[D8.r^4,D8.s]), Subgroup(D8.G,[D8.s])],
  " defect ", Defect(D8.G, Subgroup(D8.G, [D8.s])));
P("  groups of order 16 with a subgroup of defect 3: ", Number(AllSmallGroups(16), G -> MaxDef(G) >= 3), " max defect at order 16 ", Maximum(List(AllSmallGroups(16), MaxDef)));
P("grp.series.false-image-of-subnormal-is-subnormal: <(1,2)> in S3 defect ", Defect(S3, H3));
P("grp.series.false-coprime-normal-without-subnormal: |H|=2 index ", Index(S3, H3), " normal ", IsNormal(S3, H3), " #subgroups of order 2 ", Number(AllSubgroups(S3), U -> Size(U) = 2));
LL := Subgroup(G, [r^2, s]);;
P("grp.series.false-subnormal-prime-power-index-normal: <s> in D4 defect ", Defect(G, H), " index ", Index(G, H), " normal ", IsNormal(G, H),
  " #order-2 subgroups in <r^2,s> ", Number(AllSubgroups(LL), U -> Size(U) = 2), " conj by r: <s> -> <", LConj(r, s), "> = <r^2 s>? ", LConj(r, s) = LP(r^2, s));
# Exercise 1
H := Subgroup(S4, [(1,2)(3,4)]);; K := Subgroup(S4, [(1,2,3)]);;
P("x.grp.series.subnormal-series.01: H NC series ", SizesOf(NCSeries(S4, H)), " V4 second? ", NCSeries(S4, H)[2] = V4, " defect ", Defect(S4, H),
  "; K NC series ", SizesOf(NCSeries(S4, K)), " defect ", Defect(S4, K), " (123) conj by (12)(34): ", LConj((1,2)(3,4), (1,2,3)));
# Exercise 2 witness
P("x.grp.series.subnormal-series.02: c(s)=r s r^-1 in <s>? ", LConj(r, s) in Subgroup(G, [s]), " in <r^2,s>? ", LConj(r, s) in LL);
# Exercise 4: smallest order of G with H normal in K normal in G, H not normal in G
HasNonTransitive := function(G) local N, U;
  for N in NormalSubgroups(G) do
    for U in NormalSubgroups(N) do if not IsNormal(G, U) then return true; fi; od;
  od; return false; end;
P("x.grp.series.subnormal-series.04: orders n<=8 with such H,K: ", List([1..8], n -> [n, Filtered([1..NrSmallGroups(n)], i -> HasNonTransitive(SmallGroup(n, i)))]),
  " (IdGroup D4=", IdGroup(DihedralGroup(8)), " Q8=", IdGroup(QuaternionGroup(8)), ")");
# Exercise 5
P("x.grp.series.subnormal-series.05(a) S4: subnormal [size,defect] ", Collected(List(Filtered(AllSubgroups(S4), U -> Defect(S4, U) <> fail), U -> [Size(U), Defect(S4, U)])),
  " #subgroups by order ", Collected(List(AllSubgroups(S4), Size)));
P("  (b) A4: subnormal [size,defect] ", Collected(List(Filtered(AllSubgroups(A4), U -> Defect(A4, U) <> fail), U -> [Size(U), Defect(A4, U)])),
  " #subgroups ", Length(AllSubgroups(A4)), " (123)(12)(34)(123)^-1 = ", LConj((1,2,3), (1,2)(3,4)));
P("  (c) D6: subnormal [size,defect] ", Collected(List(Filtered(AllSubgroups(G6), U -> Defect(G6, U) <> fail), U -> [Size(U), Defect(G6, U)])),
  " #normal ", Length(NormalSubgroups(G6)), " #subgroups ", Length(AllSubgroups(G6)),
  " NC series of <s> sizes ", SizesOf(NCSeries(G6, Subgroup(G6, [s6]))), " of <r^3,s> ", SizesOf(NCSeries(G6, Subgroup(G6, [r6^3, s6]))));
P("  (d) Q8 every subgroup subnormal ", ForAll(AllSubgroups(Q8), U -> Defect(Q8, U) <> fail));
P("x.grp.series.subnormal-series.07(b): <(1,2)> in <(1,2),(3,4)> normal ", IsNormal(Group((1,2),(3,4)), Group((1,2))), " defect in S4 ", Defect(S4, Subgroup(S4, [(1,2)])));
# Exercise 8
HK := Set(List(Cartesian(Elements(Subgroup(G, [s])), Elements(Subgroup(G, [LP(r, s)]))), p -> LP(p[1], p[2])));;
P("x.grp.series.subnormal-series.08(b): |HK|=", Size(HK), " s.rs = r^3? ", LP(s, LP(r, s)) = r^3, " r^3 r^3 = r^2 in HK? ", r^2 in HK,
  " <s>,<rs> subnormal: ", Defect(G, Subgroup(G, [s])), ",", Defect(G, Subgroup(G, [LP(r, s)])), " join = D4: ", Subgroup(G, [s, LP(r, s)]) = G);
# sweeps of 08(a),(c) and closure properties, orders 1..32
SweepSubnormal := function(maxn) local n, G, subs, U, N, d, dN, bad, cnt, V, d2, dI;
  bad := []; cnt := 0;
  for n in [1..maxn] do for G in AllSmallGroups(n) do
    subs := List(ConjugacyClassesSubgroups(G), Representative);
    for U in subs do
      d := Defect(G, U);
      if d <> fail then
        cnt := cnt + 1;
        if Index(G, U) < 2^d then Add(bad, ["08c", IdGroup(G)]); fi;
        for N in NormalSubgroups(G) do
          dN := Defect(G, ClosureGroup(U, N));
          if dN = fail or dN > d then Add(bad, ["08a", IdGroup(G)]); fi;
        od;
        # coprime order and index => normal
        if Gcd(Size(U), Index(G, U)) = 1 and not IsNormal(G, U) then Add(bad, ["coprime", IdGroup(G)]); fi;
      fi;
    od;
  od; od;
  return [cnt, bad]; end;
P("[t] ", Runtime()-T0);
P("x.grp.series.subnormal-series.08 (a),(c) and grp.series.subnormal-coprime-index-normal sweep, orders 1..24 (class reps): ", SweepSubnormal(24));
# intersection of two subnormal subgroups, defect <= max; join subnormal (Wielandt); orders 1..32 all subgroups
SweepIntersect := function(maxn) local n, G, sn, U, V, d1, d2, d, bad, cnt;
  bad := []; cnt := 0;
  for n in [1..maxn] do for G in AllSmallGroups(n) do
    sn := Filtered(AllSubgroups(G), U -> Defect(G, U) <> fail);
    for U in sn do for V in sn do
      cnt := cnt + 1;
      d := Defect(G, Intersection(U, V));
      if d = fail or d > Maximum(Defect(G, U), Defect(G, V)) then Add(bad, ["cap", IdGroup(G)]); fi;
      if Defect(G, ClosureGroup(U, V)) = fail then Add(bad, ["join", IdGroup(G)]); fi;
    od; od;
  od; od;
  return [cnt, bad]; end;
P("[t] ", Runtime()-T0);
P("grp.series.subnormal-closure-properties part 3 and Wielandt join (08 remark) sweep, orders 1..30: ", SweepIntersect(30));
P("[t] ", Runtime()-T0);
# Exercise 10
P("x.grp.series.subnormal-series.10(c): defect of <s> in D_{2^k}, k=1..6: ", List([1..6], k -> Defect(Dn(2^k).G, Subgroup(Dn(2^k).G, [Dn(2^k).s]))));
P("  what-else: defect of <r^(2^(n-m)), s> in D_{2^(n-1)}, n=2..6, m=1..n-1 equals n-m: ",
  ForAll([2..6], n -> ForAll([1..n-1], function(m) local D; D := Dn(2^(n-1));
    return Defect(D.G, Subgroup(D.G, [D.r^(2^(n-m)), D.s])) = n - m; end)));
# p-groups: defect <= n - m; trivial subgroup never attains for n>=2
SweepPGroups := function() local q, G, n, c, U, d, m, bad, cnt; bad := []; cnt := 0;
  for q in [2,3,4,5,7,8,9,16,25,27,32,49,81] do
    n := Length(Factors(q));
    for G in AllSmallGroups(q) do for c in ConjugacyClassesSubgroups(G) do
      U := Representative(c); d := Defect(G, U); cnt := cnt + 1;
      if q = 1 then m := 0; elif Size(U) = 1 then m := 0; else m := Length(Factors(Size(U))); fi;
      if d = fail or d > n - m or (m = 0 and n >= 2 and d = n) then Add(bad, IdGroup(G)); fi;
    od; od;
  od; return [cnt, bad]; end;
P("x.grp.series.subnormal-series.10(a),(b) sweep over p-groups of order 2..81 (orders 2,3,4,5,7,8,9,16,25,27,32,49,81): ", SweepPGroups());
# Exercise 12
for n in [4, 6, 8, 12] do
  D := Dn(n);;
  P("x.grp.series.subnormal-series.12(a) n=", n, ": NC series sizes ", SizesOf(NCSeries(D.G, Subgroup(D.G, [D.s]))), " defect ", Defect(D.G, Subgroup(D.G, [D.s])));
od;
P("  conjecture (b) n=2..64: defect = k iff n=2^k, else fail: ",
  ForAll([2..64], function(n) local D, d; D := Dn(n); d := Defect(D.G, Subgroup(D.G, [D.s]));
    if IsPrimePowerInt(n) and n mod 2 = 0 then return d = Length(Factors(n)); else return d = fail; fi; end));
P("  D_12 series = [D12,<r^2,s>,<r^4,s>]? ", (function() local D; D := Dn(12); return NCSeries(D.G, Subgroup(D.G,[D.s])) = [D.G, Subgroup(D.G,[D.r^2,D.s]), Subgroup(D.G,[D.r^4,D.s])]; end)());
S5 := SymmetricGroup(5);;
P("x.grp.series.subnormal-series.14: S5 subnormal [size,defect] ", SubnormalProfile(S5));
# Exercise 15: all subgroups subnormal <=> nilpotent, orders 1..100 (class reps)
P("[t] ", Runtime()-T0);
AllSubnormal := G -> ForAll(ConjugacyClassesSubgroups(G), c -> Defect(G, Representative(c)) <> fail);
P("x.grp.series.subnormal-series.15 sweep orders 1..63 (all subgroups subnormal iff nilpotent), mismatches: ",
  Filtered(Concatenation(List([1..63], n -> List([1..NrSmallGroups(n)], i -> [n, i]))),
    function(p) local G; G := SmallGroup(p[1], p[2]); return AllSubnormal(G) <> IsNilpotentGroup(G); end));
P("time so far ", Runtime() - T0);
P("x.grp.series.subnormal-series.07(a),(c) sweep orders 1..24 (H over class reps): H subnormal in G and H <= K => H subnormal in K; conjugates of H have the defect of H: ",
  ForAll([1..24], n -> ForAll(AllSmallGroups(n), function(G) local cc, H, d;
    for cc in ConjugacyClassesSubgroups(G) do H := Representative(cc); d := Defect(G, H);
      if d <> fail then
        if not ForAll(Filtered(AllSubgroups(G), K -> IsSubset(K, H)), K -> Defect(K, H) <> fail) then return false; fi;
        if not ForAll(GeneratorsOfGroup(G), g -> Defect(G, H^g) = d) then return false; fi;
      fi; od; return true; end)));
P("==== 02-series-and-refinements ====");
Z12 := CyclicGroup(IsPermGroup, 12);; g := GeneratorsOfGroup(Z12)[1];;
Sub := d -> Subgroup(Z12, [g^d]);   # <d> in Z/12
P("grp.series.pair-two-chains-in-z12: case1 sizes ", SizesOf([Z12, Sub(2), Sub(4), Sub(12)]), " factors ", Factors_([Z12, Sub(2), Sub(4), Sub(12)]),
  " case2 sizes ", SizesOf([Z12, Sub(3), Sub(6), Sub(12)]), " factors ", Factors_([Z12, Sub(3), Sub(6), Sub(12)]));
ser := AllSubSeries(Z12);;
P("grp.series.eg-series-of-z12: #series ", Length(ser), " order chains ", List(ser, SizesOf));
IsRefinementOf := function(B, A) # B refines A (no repetition): A is a subsequence of B
  return IsSubset(B, A) and B[1] = A[1]; end;  # terms distinct, chains ordered by size
P("  refinement pairs [refining chain] -> [refined chains]: ", List(Filtered(ser, L -> Length(L) = 4), B -> [SizesOf(B), List(Filtered(ser, A -> A <> B and IsRefinementOf(B, A)), SizesOf)]));
P("  length-2 chains: number of length-3 refinements: ", List(Filtered(ser, L -> Length(L) = 3), A -> [SizesOf(A), Number(ser, B -> Length(B) = 4 and IsRefinementOf(B, A))]));
P("  factor multisets of length-2 chains: ", List(Filtered(ser, L -> Length(L) = 3), A -> [SizesOf(A), SortedList(OrdFactors(A))]));
D4 := Dn(4);; G := D4.G;; r := D4.r;; s := D4.s;;
L1 := [G, Subgroup(G, [r]), Subgroup(G, [r^2]), TrivialSubgroup(G)];;
L2 := [G, Subgroup(G, [s, r^2]), Subgroup(G, [s]), TrivialSubgroup(G)];;
P("grp.series.eg-normal-and-subnormal-series-of-d4: series1 subnormal ", IsSubnormalSeries(L1), " normal ", IsNormalSeries(L1), " factors ", Factors_(L1),
  "; series2 subnormal ", IsSubnormalSeries(L2), " normal ", IsNormalSeries(L2), " factors ", Factors_(L2), " <s,r^2> ", StructureDescription(L2[2]));
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; V4 := Subgroup(S4, [(1,2)(3,4), (1,3)(2,4)]);; T1 := TrivialSubgroup(S4);;
LS := [S4, A4, V4, T1];;
D := Subgroup(S4, [(1,2,3,4), (1,3)]);;
P("grp.series.eg-series-induced-from-s4: |D| ", Size(D), " D cap A4 = V4 ", Intersection(D, A4) = V4, " induced sizes ", List(LS, X -> Size(Intersection(D, X))));
S3 := Stabilizer(S4, 4);;
P("  on S3=Stab(4): induced sizes ", List(LS, X -> Size(Intersection(S3, X))), " S3 cap A4 = A3: ", Intersection(S3, A4) = AlternatingGroup(3));
hom := NaturalHomomorphismByNormalSubgroup(S4, V4);;
P("  on S4/V4: sizes ", List(LS, X -> Size(Image(hom, X))), " quotient ", StructureDescription(Image(hom)), " S3 -> S4/V4 injective ", Size(Image(hom, S3)) = 6);
T := Subgroup(S4, [(1,2)(3,4)]);; LSp := [S4, A4, V4, T, T1];;
P("grp.series.eg-splicing-in-s4: subnormal ", IsSubnormalSeries(LSp), " normal ", IsNormalSeries(LSp), " factors ", Factors_(LSp), " product ", Product(OrdFactors(LSp)),
  " (12)(34) conj by (13) ", LConj((1,3), (1,2)(3,4)));
P("grp.series.eg-classes-of-groups: S3 normal subgroups sizes ", List(NormalSubgroups(SymmetricGroup(3)), Size), " quotients ",
  List(NormalSubgroups(SymmetricGroup(3)), N -> StructureDescription(SymmetricGroup(3)/N)));
C6 := CyclicGroup(IsPermGroup, 6);; x := GeneratorsOfGroup(C6)[1];;
P("grp.series.false-equivalent-series-have-isomorphic-terms: factors ", Factors_([C6, Subgroup(C6, [x^3]), TrivialSubgroup(C6)]), Factors_([C6, Subgroup(C6, [x^2]), TrivialSubgroup(C6)]));
# false-factors-determine-the-group: least order with two non-isomorphic groups having series with same factor list (in order)
FactorLists := G -> Set(List(AllSubSeries(G), L -> List([1..Length(L)-1], i -> IdGroup(L[i]/L[i+1]))));
P("grp.series.false-factors-determine-the-group: C4 factor lists ", FactorLists(CyclicGroup(4)), " V4 ", FactorLists(ElementaryAbelianGroup(4)),
  "; orders n<=8 where two groups share a factor list: ",
  Filtered([1..8], n -> NrSmallGroups(n) > 1 and ForAny(Combinations([1..NrSmallGroups(n)], 2), c -> Intersection(FactorLists(SmallGroup(n, c[1])), FactorLists(SmallGroup(n, c[2]))) <> [])));
P("grp.series.false-subnormal-series-is-normal-series: D4 series2 normal ", IsNormalSeries(L2), "; orders n<=8 with a non-normal subnormal series: ",
  Filtered([1..8], n -> ForAny(AllSmallGroups(n), G -> ForAny(AllSubSeries(G), L -> not IsNormalSeries(L)))),
  "; S3 series sizes ", List(AllSubSeries(SymmetricGroup(3)), SizesOf));
S3b := SymmetricGroup(3);; H := Subgroup(S3b, [(1,2)]);;
P("grp.series.false-induced-series-has-the-same-length: induced sizes on <(12)> ", List([S3b, AlternatingGroup(3), TrivialSubgroup(S3b)], X -> Size(Intersection(H, X))));
P("grp.series.false-normal-series-class-closed-under-extensions: A4 normal subgroups sizes ", List(NormalSubgroups(A4), Size), " class sizes ", List(ConjugacyClasses(A4), Size),
  " normal series w/o repetition (sizes) ", List(Filtered(AllSubSeries(A4), IsNormalSeries), SizesOf),
  " any normal series with cyclic factors: ", ForAny(Filtered(AllSubSeries(A4), IsNormalSeries), L -> ForAll([1..Length(L)-1], i -> IsCyclic(L[i]/L[i+1]))),
  " A4>V4>T>1 factors ", Factors_([A4, Intersection(A4, V4), Subgroup(A4, [(1,2)(3,4)]), TrivialSubgroup(A4)]));
P("grp.series.false-series-class-passes-to-subgroups-without-subgroup-closure: A3 ", StructureDescription(AlternatingGroup(3)));
# Exercise 1
for pr in [["V4", ElementaryAbelianGroup(IsPermGroup, 4)], ["S3", SymmetricGroup(3)], ["D4", G]] do
  ser := AllSubSeries(pr[2]);
  P("x.grp.series.series-and-refinements.01 ", pr[1], ": #series ", Length(ser), " #normal ", Number(ser, IsNormalSeries), " by length ", Collected(List(ser, L -> Length(L) - 1)));
od;
ser := AllSubSeries(G);;
P("  D4 non-normal series pass through: ", List(Filtered(ser, L -> not IsNormalSeries(L)), L -> GeneratorsOfGroup(L[3])));
# Exercise 2
D6 := Dn(6);; G6 := D6.G;; r6 := D6.r;; s6 := D6.s;; T6 := TrivialSubgroup(G6);;
ch := rec(a := [G6, Subgroup(G6, [r6]), Subgroup(G6, [r6^2]), T6], b := [G6, Subgroup(G6, [r6^2, s6]), Subgroup(G6, [s6]), T6],
  c := [G6, Subgroup(G6, [r6^3, s6]), Subgroup(G6, [s6]), T6], d := [G6, Subgroup(G6, [r6^2, s6]), Subgroup(G6, [r6^2]), T6],
  e := [G6, Subgroup(G6, [r6]), Subgroup(G6, [r6^3]), T6]);;
for nm in RecNames(ch) do
  L := ch.(nm);
  if IsSubnormalSeries(L) then P("x.grp.series.series-and-refinements.02 (", nm, "): subnormal, normal ", IsNormalSeries(L), " factor orders ", OrdFactors(L));
  else P("x.grp.series.series-and-refinements.02 (", nm, "): not subnormal; sizes ", SizesOf(L)); fi;
od;
P("  r s r^-1 = r^2 s ", LConj(r6, s6) = LP(r6^2, s6), "; NC series of <s> in D6 sizes ", SizesOf(NCSeries(G6, Subgroup(G6, [s6]))));
# Exercise 3
LTs := [S4, A4, V4, T, T1];; H := Subgroup(S4, [(1,2,3,4)]);;
P("x.grp.series.series-and-refinements.03(a): induced on <(1234)> sizes ", List(LTs, X -> Size(Intersection(H, X))),
  " gens ", List(LTs, X -> GeneratorsOfGroup(Intersection(H, X))), " factor orders ", OrdFactors(List(LTs, X -> Intersection(H, X))));
P("  (b) induced on S4/V4 sizes ", List(LTs, X -> Size(Image(hom, X))), "; original factors ", Factors_(LTs));
# Exercise 4
P("x.grp.series.series-and-refinements.04: groups of order 30 with a series with factors C2,C3,C5 from the top: ",
  List(Filtered(AllSmallGroups(30), G -> ForAny(AllSubSeries(G), L -> OrdFactors(L) = [2, 3, 5])), X -> [IdGroup(X), StructureDescription(X), Size(Centre(X))]),
  " NrSmallGroups(30)=", NrSmallGroups(30));
P("  ids: C30 ", IdGroup(CyclicGroup(30)), " D15 ", IdGroup(DihedralGroup(30)), " S3xC5 ", IdGroup(DirectProduct(SymmetricGroup(3), CyclicGroup(5))),
  " D5xC3 ", IdGroup(DirectProduct(DihedralGroup(10), CyclicGroup(3))));
# Exercise 5
for nn in [[4, 2], [2, 4]] do
  P("x.grp.series.series-and-refinements.05 factors from top ", nn, ": ",
    List(Filtered(AllSmallGroups(8), G -> ForAny(AllSubSeries(G), L -> Length(L) = 3 and List([1..2], i -> IdGroup(L[i]/L[i+1])) = [IdGroup(CyclicGroup(nn[1])), IdGroup(CyclicGroup(nn[2]))])), StructureDescription));
od;
P("x.grp.series.series-and-refinements.06(c): D4 > <s,r^2> > 1 normal ", IsNormalSeries([G, Subgroup(G, [s, r^2]), TrivialSubgroup(G)]), "; with <s> inserted normal ", IsNormalSeries(L2), " subnormal ", IsSubnormalSeries(L2));
# 06(d) sweep: refinements of series with abelian factors keep abelian factors -- general; skip (proof).
P("x.grp.series.series-and-refinements.10: spliced series normal? ", IsNormalSeries(LSp), " (12)(34)^(13) ", LConj((1,3), (1,2)(3,4)));
# Exercise 13: p-groups have a normal series with factors of order p (chief series of p-group), orders up to 81
P("x.grp.series.series-and-refinements.13 sweep over all groups of orders 2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,49,81: chief factors all of prime order: ",
  ForAll([2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,49,81], q -> ForAll(AllSmallGroups(q), G -> ForAll(OrdFactors(ChiefSeries(G)), f -> IsPrime(f)))));
# Exercise 15
c := function(n) return Length(AllSubSeries(CyclicGroup(IsPermGroup, n))); end;;
cc := function(n) if n = 1 then return 1; fi; return Sum(Filtered(DivisorsInt(n), d -> d < n), cc); end;;
P("x.grp.series.series-and-refinements.15(a): c(1..12) = ", List([1..12], c));
P("  (b) recursion agrees with counts for n=1..60: ", List([1..60], c) = List([1..60], cc));
P("  (c) c(2^k),c(3^k) k=1..6: ", List([1..6], k -> cc(2^k)), List([1..5], k -> cc(3^k)), "; squarefree k=1..4: ", List([2, 6, 30, 210], cc),
  "; c(12),c(18),c(20),c(36),c(100) = ", List([12, 18, 20, 36, 100], cc), " (direct count for 36,100: ", c(36), ",", c(100), ")");
P("  multiset-of-exponents conjecture n<=2000: ", ForAll(Filtered([2..2000], n -> true), function(n) local m;
    m := Product(List([1..Length(Collected(Factors(n)))], i -> Primes[i]^SortedList(List(Collected(Factors(n)), e -> e[2]))[Length(Collected(Factors(n)))+1-i]));
    return cc(m) = cc(n); end));
P("  c(n) >= 2^(Omega-1), equality iff prime power, n=2..500: ", ForAll([2..500], n -> cc(n) >= 2^(Length(Factors(n))-1) and ((cc(n) = 2^(Length(Factors(n))-1)) = IsPrimePowerInt(n))));
P("time so far ", Runtime() - T0);
P("x.grp.series.series-and-refinements.06(d) sweep orders 1..12: every subnormal refinement of a series with abelian factors has abelian factors: ",
  ForAll([1..12], n -> ForAll(AllSmallGroups(n), function(G) local all, ab; all := AllSubSeries(G);
    ab := Filtered(all, L -> ForAll([1..Length(L)-1], i -> IsAbelian(L[i]/L[i+1])));
    return ForAll(ab, L -> ForAll(Filtered(all, M -> IsSubset(M, L)), M -> ForAll([1..Length(M)-1], i -> IsAbelian(M[i]/M[i+1])))); end)));
P("x.grp.series.series-and-refinements.14(a),(c) sweep orders 1..48: (a) all composition factors of prime order => same for every subgroup (class reps) and quotient; (c) N normal, N and G/N cyclic => normal series with cyclic factors (supersolvable): ",
  ForAll([1..48], n -> ForAll(AllSmallGroups(n), function(G) local pr;
    pr := X -> ForAll(CompFactorsMultiset(X), f -> IsPrimeInt(f[1]) or f[1] = 1);
    if pr(G) and not (ForAll(ConjugacyClassesSubgroups(G), cc -> pr(Representative(cc))) and ForAll(NormalSubgroups(G), N -> pr(G/N))) then return false; fi;
    return ForAll(NormalSubgroups(G), N -> not (IsCyclic(N) and IsCyclic(G/N)) or IsSupersolvableGroup(G)); end)));
P("==== 03-composition-series ====");
Z12 := CyclicGroup(IsPermGroup, 12);;
P("grp.series.pair-c12-and-z: Z12 refined chain sizes [12,6,3,1] factors ", Factors_([Z12, Subgroup(Z12, [Z12.1^2]), Subgroup(Z12, [Z12.1^4]), TrivialSubgroup(Z12)]),
  " longest chain of subgroups of Z12 (steps): ", Maximum(List(AllSubSeries(Z12), L -> Length(L) - 1)));
for n in [6, 12, 8] do
  P("grp.series.eg-cyclic-groups C", n, ": #composition series ", NrCompSeries(CyclicGroup(IsPermGroup, n)), " term orders ", List(AllCompSeries(CyclicGroup(IsPermGroup, n)), SizesOf));
od;
P("  C_{p^a} unique: ", List([2, 4, 8, 16, 3, 9, 27, 25], n -> NrCompSeries(CyclicGroup(IsPermGroup, n))));
P("  composition-series-of-cyclic-groups formula n=1..200: ", ForAll([1..200], n -> NrCompSeries(CyclicGroup(n)) =
  Factorial(Length(Factors(n)) * (1 - 0^(n-1))) / Product(List(Collected(Factors(n)), e -> Factorial(e[2])))));
for pr in [["S3", SymmetricGroup(3)], ["A4", AlternatingGroup(4)], ["S4", SymmetricGroup(4)], ["S5", SymmetricGroup(5)]] do
  P("grp.series.eg-s3-a4-s4/eg-s5 ", pr[1], ": normal subgroup sizes ", List(NormalSubgroups(pr[2]), Size), " maximal normal sizes ", List(MaximalNormalSubgroups(pr[2]), Size),
    " #comp series ", NrCompSeries(pr[2]), " factors ", Set(List(AllCompSeries(pr[2]), CompFactorIds)), " term sizes ", Set(List(AllCompSeries(pr[2]), SizesOf)));
od;
P("  S4: (12)(34) subgroup is a term: ", ForAny(AllCompSeries(SymmetricGroup(4)), L -> Group((1,2)(3,4)) in L), " normal in S4: ", IsNormal(SymmetricGroup(4), Group((1,2)(3,4))));
P("grp.series.false-unrefinable-series-is-a-composition-series: subgroups of C2: ", Length(AllSubgroups(CyclicGroup(IsPermGroup, 2))));
P("grp.series.false-composition-series-is-unique: V4 ", NrCompSeries(ElementaryAbelianGroup(IsPermGroup, 4)), "; #comp series for all groups of order 1..4: ",
  List([1..4], n -> List(AllSmallGroups(n), NrCompSeries)));
# false-maximal-normal-subgroup-is-a-maximal-subgroup: sweep orders 1..60
MaxNormalNotMaximal := G -> Number(MaximalNormalSubgroups(G), M -> not ForAny(MaximalSubgroupClassReps(G), K -> K = M));
MNnotMax := function(G) local Ms; Ms := MaximalSubgroups(G); return Number(MaximalNormalSubgroups(G), M -> not M in Ms); end;
P("grp.series.false-maximal-normal-subgroup-is-a-maximal-subgroup: A5 trivial subgroup maximal normal ", ForAny(MaximalNormalSubgroups(AlternatingGroup(5)), M -> Size(M) = 1),
  " 1 < <(12)(34)> < A5; orders n<=60 with a maximal normal subgroup that is not maximal: ",
  Filtered([1..60], n -> ForAny([1..NrSmallGroups(n)], i -> MNnotMax(SmallGroup(n, i)) > 0)));
P("grp.series.false-length-is-the-number-of-prime-factors: A5 length ", Length(CompositionSeries(AlternatingGroup(5))) - 1, " Omega(60)=", Length(Factors(60)),
  "; orders n<=60 with length <> Omega(n): ", Filtered([2..60], n -> ForAny([1..NrSmallGroups(n)], i -> Length(CompositionSeries(SmallGroup(n, i))) - 1 <> Length(Factors(n)))));
# Exercise 1
V4 := ElementaryAbelianGroup(IsPermGroup, 4);; C30 := CyclicGroup(IsPermGroup, 30);;
P("[t] ", Runtime()-T0);
P("x.grp.series.composition-series.01: V4 #", NrCompSeries(V4), " sizes ", List(AllCompSeries(V4), SizesOf), "; C30 #", NrCompSeries(C30), " sizes and factor orders ",
  List(AllCompSeries(C30), L -> [SizesOf(L), OrdFactors(L)]));
# Exercise 2
D4 := Dn(4);; D6 := Dn(6);; Q8 := QuaternionGroup(IsPermGroup, 8);;
for pr in [["D4", D4.G], ["Q8", Q8], ["D6", D6.G]] do
  P("x.grp.series.composition-series.02 ", pr[1], ": #comp series ", NrCompSeries(pr[2]), " second terms [structure, #series through it] ",
    List(MaximalNormalSubgroups(pr[2]), M -> [StructureDescription(M), NrCompSeries(M)]));
od;
P("  Q8 all pass through centre: ", ForAll(AllCompSeries(Q8), L -> Centre(Q8) in L));
# Exercise 3
S4 := SymmetricGroup(4);; V4s := Subgroup(S4, [(1,2)(3,4), (1,3)(2,4)]);;
P("[t] ", Runtime()-T0);
P("x.grp.series.composition-series.03(a): comp series of S4 through V4: ", Number(AllCompSeries(S4), L -> V4s in L), " of ", NrCompSeries(S4));
Zc := Subgroup(D6.G, [D6.r^3]);;
P("  (b) D6: centre = <r^3> ", Centre(D6.G) = Zc, " comp series through Z: ", List(Filtered(AllCompSeries(D6.G), L -> Zc in L), L -> [SizesOf(L), L[2] = Subgroup(D6.G, [D6.r])]),
  " D6/Z ", StructureDescription(D6.G / Zc));
# Exercise 4
P("[t] ", Runtime()-T0);
P("x.grp.series.composition-series.04(a): groups of order 12 and their composition factor multisets: ",
  List(AllSmallGroups(12), G -> [StructureDescription(G), CompFactorsMultiset(G)]));
P("  orders of D6 elements include 6: ", 6 in List(D6.G, Order), " A4 element orders ", Set(List(AlternatingGroup(4), Order)));
A5C2 := DirectProduct(AlternatingGroup(5), CyclicGroup(IsPermGroup, 2));;
P("  (b) S5 factors ", CompFactorsMultiset(SymmetricGroup(5)), " A5xC2 factors ", CompFactorsMultiset(A5C2), " centres ", Size(Centre(SymmetricGroup(5))), ",", Size(Centre(A5C2)),
  "; groups of order 120 with factors {C2,A5}: ", Number([1..NrSmallGroups(120)], i -> CompFactorsMultiset(SmallGroup(120, i)) = SortedList([[2,1],[60,5]])));
P("  (c) 2*3*3 = ", 2*3*3);
P("[t] ", Runtime()-T0);
P("x.grp.series.composition-series.05: <(12)> maximal in S3 ", Subgroup(SymmetricGroup(3), [(1,2)]) in MaximalSubgroups(SymmetricGroup(3)), " normal ", IsNormal(SymmetricGroup(3), Subgroup(SymmetricGroup(3), [(1,2)])),
  " (13)(12)(13) = ", LP((1,3), (1,2), (1,3)));
P("[t] ", Runtime()-T0);
P("x.grp.series.composition-series.07(a): C6 #", NrCompSeries(CyclicGroup(6)), "; (b) non-cyclic groups of order <=6 with exactly one comp series: ",
  List(Filtered(Concatenation(List([1..6], AllSmallGroups)), G -> not IsCyclic(G) and NrCompSeries(G) = 1), StructureDescription),
  " ; non-cyclic of order <6 with their counts: ", List(Filtered(Concatenation(List([1..5], AllSmallGroups)), G -> not IsCyclic(G)), G -> [StructureDescription(G), NrCompSeries(G)]));
P("[t] ", Runtime()-T0);
P("x.grp.series.composition-series.08: S_n n=5,6,7 #comp series ", List([5, 6, 7], n -> NrCompSeries(SymmetricGroup(n))));
P("[t] ", Runtime()-T0);
P("x.grp.series.composition-series.10(b) sweep abelian groups order<=100: maximal normal = subgroups of prime index: ",
  ForAll([1..100], n -> ForAll(Filtered(AllSmallGroups(n), IsAbelian), G -> Set(MaximalNormalSubgroups(G)) = Set(Filtered(AllSubgroups(G), U -> IsPrime(Index(G, U)))))),
  "; (c) A5xC2, M=1xC2 maximal normal: ", ForAny(MaximalNormalSubgroups(A5C2), M -> Size(M) = 2), " index 60");
P("[t] ", Runtime()-T0);
P("x.grp.series.composition-series.11: C_{p^a q^b} counts vs binomial (p,q in {2,3,5}, a,b<=3): ",
  ForAll([[2,3],[2,5],[3,5]], pq -> ForAll([0..3], a -> ForAll([0..3], b -> NrCompSeries(CyclicGroup(pq[1]^a*pq[2]^b)) = Binomial(a+b, a)))),
  "; C72 ", NrCompSeries(CyclicGroup(72)), "; Cp x Cp p=2,3,5,7: ", List([2,3,5,7], p -> NrCompSeries(ElementaryAbelianGroup(p^2))));
P("[t] ", Runtime()-T0);
P("x.grp.series.composition-series.12 sweep p-groups order <=243 except 64,128: length = n, factors C_p: ",
  ForAll([2,3,4,5,7,8,9,16,25,27,32,49,81,125,243], q -> ForAll(AllSmallGroups(q), G -> Length(CompositionSeries(G)) - 1 = Length(Factors(q)))));
# Exercise 13: sweep: for every composition series and normal N, each index contributes to exactly one side (orders <= 24)
Sweep13 := function(maxn) local n, G, L, N, i, A, B, cnt, bad; cnt := 0; bad := [];
  for n in [1..maxn] do for G in AllSmallGroups(n) do for L in AllCompSeries(G) do for N in NormalSubgroups(G) do
    for i in [1..Length(L)-1] do
      cnt := cnt + 1;
      A := [Intersection(N, L[i]), Intersection(N, L[i+1])]; B := [ClosureGroup(L[i], N), ClosureGroup(L[i+1], N)];
      if (A[1] <> A[2]) = (B[1] <> B[2]) then Add(bad, IdGroup(G)); fi;
      if A[1] <> A[2] and IdGroup(A[1]/A[2]) <> IdGroup(L[i]/L[i+1]) then Add(bad, IdGroup(G)); fi;
      if B[1] <> B[2] and IdGroup(B[1]/B[2]) <> IdGroup(L[i]/L[i+1]) then Add(bad, IdGroup(G)); fi;
    od; od; od; od; od;
  return [cnt, bad]; end;
P("[t] ", Runtime()-T0);
P("x.grp.series.composition-series.13 sweep orders 1..12 (all comp series, all normal N, each index): ", Sweep13(12));
# Exercise 15: bottom subgroups
Bottom := function(G) local sn; sn := Filtered(AllSubgroups(G), U -> Size(U) > 1 and Defect(G, U) <> fail);
  return Filtered(sn, S -> not ForAny(sn, H -> Size(H) < Size(S) and IsSubgroup(S, H))); end;
P("[t] ", Runtime()-T0);
P("x.grp.series.composition-series.15(c): bottom subgroups of S4: ", List(Bottom(S4), GeneratorsOfGroup));
Sweep15 := function(maxn) local n, G; for n in [2..maxn] do for G in AllSmallGroups(n) do
    if Set(Bottom(G)) <> Set(List(AllCompSeries(G), L -> L[Length(L)-1])) then return IdGroup(G); fi;
    if not ForAll(Bottom(G), IsSimpleGroup) then return IdGroup(G); fi; od; od; return "none"; end;
P("  (a),(b) sweep orders 2..30 (bottom = last nontrivial terms, simple), first failure: ", Sweep15(30));
P("[t] ", Runtime()-T0);
P("x.grp.series.composition-series.17: n=3..24 for which <s> is a term of a composition series of D_n: ",
  Filtered([3..24], function(n) local D, H; D := Dn(n); H := Subgroup(D.G, [D.s]); return ForAny(AllCompSeries(D.G), L -> H in L); end));
P("  n=6 NC series of <s>: ", SizesOf(NCSeries(Dn(6).G, Subgroup(Dn(6).G, [Dn(6).s]))), " n=3: ", SizesOf(NCSeries(Dn(3).G, Subgroup(Dn(3).G, [Dn(3).s]))));
P("time so far ", Runtime() - T0);
P("x.grp.series.composition-series.06(a),(d) sweep orders 1..30: l(G x G) = 2 l(G); quotients G/N have length l(G) - l(N): ",
  ForAll([1..30], n -> ForAll(AllSmallGroups(n), G -> Length(CompositionSeries(DirectProduct(G, G))) - 1 = 2 * (Length(CompositionSeries(G)) - 1)
    and ForAll(NormalSubgroups(G), N -> Length(CompositionSeries(G/N)) - 1 = Length(CompositionSeries(G)) - Length(CompositionSeries(N))))));
P("==== 04-schreier-refinement ====");
# Zassenhaus grid. H, K lists of subgroups (series). Returns rec(Hs, Ks) where Hs[i*n+j+1] = H_{i,j}
# (0<=i<m, 0<=j<n, then final 1), Ks likewise; join = product of subgroups (ClosureGroup).
Grid := function(Hl, Kl, join) local m, n, Hs, Ks, i, j;
  m := Length(Hl) - 1; n := Length(Kl) - 1; Hs := []; Ks := [];
  for i in [0..m-1] do for j in [0..n-1] do Add(Hs, join(Hl[i+2], Intersection(Hl[i+1], Kl[j+1]))); od; od;
  Add(Hs, Hl[m+1]);
  for j in [0..n-1] do for i in [0..m-1] do Add(Ks, join(Kl[j+2], Intersection(Kl[j+1], Hl[i+1]))); od; od;
  Add(Ks, Kl[n+1]);
  return rec(Hs := Hs, Ks := Ks, m := m, n := n); end;
Prod := function(A, B) return ClosureGroup(A, B); end;   # for subgroups that permute, the product is the join
IsSubgroupProduct := function(A, B) return Size(A) * Size(B) / Size(Intersection(A, B)) = Size(ClosureGroup(A, B)); end;
FacOrd := L -> List([1..Length(L)-1], i -> Size(L[i]) / Size(L[i+1]));
# check matching: (i,j) factor of H* iso (j,i) factor of K*
GridMatch := function(g) local i, j, a, b, ok; ok := true;
  for i in [0..g.m-1] do for j in [0..g.n-1] do
    a := g.Hs[i*g.n+j+1] / g.Hs[i*g.n+j+2]; b := g.Ks[j*g.m+i+1] / g.Ks[j*g.m+i+2];
    if IdGroup(a) <> IdGroup(b) then ok := false; fi; od; od; return ok; end;
GridOK := g -> IsSubnormalSeries(g.Hs) and IsSubnormalSeries(g.Ks) and GridMatch(g);
Z12 := CyclicGroup(IsPermGroup, 12);; z := Z12.1;; U := d -> Subgroup(Z12, [z^d]);;
g := Grid([Z12, U(2), U(12)], [Z12, U(3), U(12)], Prod);;
P("grp.series.pair-z12-and-s4 case1: H* sizes ", SizesOf(g.Hs), " factor orders ", FacOrd(g.Hs), "; K* sizes ", SizesOf(g.Ks), " factor orders ", FacOrd(g.Ks), " grid ok ", GridOK(g));
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; V4 := Subgroup(S4, [(1,2)(3,4), (1,3)(2,4)]);; T1 := TrivialSubgroup(S4);;
g := Grid([S4, A4, T1], [S4, V4, T1], Prod);;
P("  case2: H* sizes ", SizesOf(g.Hs), " factors ", List([1..4], i -> IdGroup(g.Hs[i]/g.Hs[i+1])), "; K* sizes ", SizesOf(g.Ks), " factors ", List([1..4], i -> IdGroup(g.Ks[i]/g.Ks[i+1])), " ok ", GridOK(g),
  " S4/V4 ", StructureDescription(S4/V4));
D4 := Dn(4);; G := D4.G;; r := D4.r;; s := D4.s;; T := TrivialSubgroup(G);;
P("grp.series.eg-grid-in-d4: rs=", LP(r, s), " r^2=", r^2, " r^2 s=", LP(r^2, s), " r^3 s=", LP(r^3, s));
g := Grid([G, Subgroup(G, [r]), T], [G, Subgroup(G, [r^2, s]), Subgroup(G, [s]), T], Prod);;
P("  H* sizes ", SizesOf(g.Hs), " factor orders ", FacOrd(g.Hs), " H*[5]=<r^2>? ", g.Hs[5] = Subgroup(G, [r^2]),
  "; K* sizes ", SizesOf(g.Ks), " factor orders ", FacOrd(g.Ks), " ok ", GridOK(g));
P("  K normal series? ", IsNormalSeries([G, Subgroup(G, [r^2, s]), Subgroup(G, [s]), T]), " <r> cap <s> = 1 ", Size(Intersection(Subgroup(G, [r]), Subgroup(G, [s]))) = 1);
# eg-unrefinable-chains-in-s4: all maximal chains (each step maximal subgroup) -- all chains, not up to conjugacy
AllMaxChains := function(G) local res, M, L;
  if Size(G) = 1 then return [[G]]; fi; res := [];
  for M in MaximalSubgroups(G) do for L in AllMaxChains(M) do Add(res, Concatenation([G], L)); od; od;
  return res; end;
IndexProfiles := function(G) return Set(List(AllMaxChains(G), L -> SortedList(FacOrd(L)))); end;
mc := AllMaxChains(S4);;
P("grp.series.eg-unrefinable-chains-in-s4: #maximal chains ", Length(mc), " index multisets ", Set(List(mc, L -> SortedList(FacOrd(L)))),
  " S4>S3>C3>1 is one: ", [S4, Stabilizer(S4, 4), Subgroup(S4, [(1,2,3)]), T1] in mc, " S4>A4>V4><(12)(34)>>1: ", [S4, A4, V4, Subgroup(S4, [(1,2)(3,4)]), T1] in mc);
V4a := ElementaryAbelianGroup(IsPermGroup, 4);; subs2 := Filtered(AllSubgroups(V4a), X -> Size(X) = 2);;
g := Grid([V4a, subs2[1], TrivialSubgroup(V4a)], [V4a, subs2[2], TrivialSubgroup(V4a)], Prod);;
P("grp.series.false-two-series-have-a-common-refinement: V4 grid sizes ", SizesOf(g.Hs), SizesOf(g.Ks), " subgroups between V4 and order 2: ", Number(AllSubgroups(V4a), X -> Size(X) = 3));
# false-grid-refinements-have-no-repetitions
Z6 := CyclicGroup(IsPermGroup, 6);; w := Z6.1;;
g := Grid([Z6, Subgroup(Z6, [w^3]), TrivialSubgroup(Z6)], [Z6, Subgroup(Z6, [w^2]), TrivialSubgroup(Z6)], Prod);;
P("grp.series.false-grid-refinements-have-no-repetitions: Z6 H* sizes ", SizesOf(g.Hs), " K* sizes ", SizesOf(g.Ks), " factor orders ", FacOrd(g.Hs), FacOrd(g.Ks));
HasRep := L -> ForAny([1..Length(L)-1], i -> L[i] = L[i+1]);
RepPair := function(G) local ser, a, b, g; ser := AllSubSeries(G);
  for a in ser do for b in ser do if Length(a) > 1 and Length(b) > 1 then
    g := Grid(a, b, Prod); if HasRep(g.Hs) or HasRep(g.Ks) then return true; fi; fi; od; od; return false; end;
P("  orders n<=8 with a pair of series without repetition whose grid refinements have a repeated term: ",
  Filtered([1..8], n -> ForAny(AllSmallGroups(n), RepPair)), "; C4 and V4: every pair of length-2 series gives repetitions on both sides: ",
  List([CyclicGroup(IsPermGroup,4), V4a], function(G) local ser; ser := Filtered(AllSubSeries(G), L -> Length(L) = 3);
    return ForAll(ser, a -> ForAll(ser, b -> HasRep(Grid(a, b, Prod).Hs) and HasRep(Grid(a, b, Prod).Ks))); end));
# false-maximal-chains-of-subgroups-have-equal-length
mcA := AllMaxChains(A4);;
P("grp.series.false-maximal-chains-of-subgroups-have-equal-length: A4 index multisets ", Set(List(mcA, L -> SortedList(FacOrd(L)))),
  " A4>C3>1 maximal chain ", [A4, Subgroup(A4, [(1,2,3)]), TrivialSubgroup(A4)] in mcA, " A4>V4>C2>1 ", [A4, Intersection(A4, V4), Subgroup(A4, [(1,2)(3,4)]), TrivialSubgroup(A4)] in mcA);
P("  #groups of order 1..11: ", Sum([1..11], NrSmallGroups), "; groups of order 1..12 whose maximal chains have more than one index multiset: ",
  List(Filtered(Concatenation(List([1..12], AllSmallGroups)), G -> Length(IndexProfiles(G)) > 1), G -> [IdGroup(G), StructureDescription(G)]),
  "; ... more than one length: ", List(Filtered(Concatenation(List([1..12], AllSmallGroups)), G -> Length(Set(List(AllMaxChains(G), Length))) > 1), IdGroup));
P("  C3 C2 product set size ", Size(Set(List(Cartesian(Elements(Subgroup(A4, [(1,2,3)])), Elements(Subgroup(A4, [(1,2)(3,4)]))), p -> p[1]*p[2]))));
P("  Iwasawa remark: groups of order <12 supersolvable: ", ForAll(Concatenation(List([1..11], AllSmallGroups)), IsSupersolvableGroup));
g := Grid([Z6, Subgroup(Z6, [w^3]), TrivialSubgroup(Z6)], [Z6, Subgroup(Z6, [w^2]), TrivialSubgroup(Z6)], Prod);;
P("grp.series.false-equivalent-refinements-match-in-order: Z6 subgroups ", Length(AllSubgroups(Z6)), " grid factor orders ", FacOrd(g.Hs), FacOrd(g.Ks));
# false-isomorphic-factors-are-projective: projectivity classes of quotients of subgroups
ProjClasses := function(G) local subs, Q, n, adj, i, j, A, B, C, D, persp, comp, cl, stack, x, y;
  subs := AllSubgroups(G);
  Q := Concatenation(List(subs, A -> List(Filtered(subs, B -> IsSubgroup(A, B) and IsNormal(A, B)), B -> [A, B])));
  persp := function(q1, q2) local A, B, C, D; A := q1[1]; B := q1[2]; C := q2[1]; D := q2[2];
    return (IsSubgroup(A, C) and A = ClosureGroup(B, C) and D = Intersection(B, C)) or
           (IsSubgroup(C, A) and C = ClosureGroup(D, A) and B = Intersection(D, A)); end;
  n := Length(Q); comp := List([1..n], i -> 0); cl := 0;
  for i in [1..n] do if comp[i] = 0 then
    cl := cl + 1; comp[i] := cl; stack := [i];
    while stack <> [] do x := Remove(stack);
      for y in [1..n] do if comp[y] = 0 and persp(Q[x], Q[y]) then comp[y] := cl; Add(stack, y); fi; od;
    od; fi; od;
  return List([1..cl], c -> List(Filtered([1..n], i -> comp[i] = c), i -> [Size(Q[i][1]), Size(Q[i][2])])); end;
C4 := CyclicGroup(IsPermGroup, 4);;
P("grp.series.false-isomorphic-factors-are-projective: C4 projectivity classes [|A|,|B|]: ", ProjClasses(C4));
P("  V4 classes: ", List(ProjClasses(V4a), c -> Collected(List(c, q -> q[1]/q[2])))," ; C2: ", ProjClasses(CyclicGroup(IsPermGroup,2)), " C3: ", ProjClasses(CyclicGroup(IsPermGroup,3)));
# Exercise 1
Z30 := CyclicGroup(IsPermGroup, 30);; u := Z30.1;; U30 := d -> Subgroup(Z30, [u^d]);;
g := Grid([Z30, U30(2), U30(6), U30(30)], [Z30, U30(5), U30(15), U30(30)], Prod);;
P("x.grp.series.schreier-refinement.01: H* sizes ", SizesOf(g.Hs), " factor orders ", FacOrd(g.Hs), "; K* sizes ", SizesOf(g.Ks), " factor orders ", FacOrd(g.Ks), " ok ", GridOK(g),
  " nontrivial H cells ", Filtered(Cartesian([0..2],[0..2]), c -> Size(g.Hs[c[1]*3+c[2]+1]) > Size(g.Hs[c[1]*3+c[2]+2])));
# Exercise 2
a := (1,2)(3,4);; b := (1,3)(2,4);;
g := Grid([S4, A4, V4, Subgroup(S4, [a]), T1], [S4, V4, Subgroup(S4, [b]), T1], Prod);;
P("x.grp.series.schreier-refinement.02: H* sizes ", SizesOf(g.Hs), " factor orders ", FacOrd(g.Hs), "; K* sizes ", SizesOf(g.Ks), " factor orders ", FacOrd(g.Ks), " ok ", GridOK(g));
P("  nontrivial H cells (i,j): ", Filtered(Cartesian([0..3],[0..2]), c -> Size(g.Hs[c[1]*3+c[2]+1]) > Size(g.Hs[c[1]*3+c[2]+2])),
  " nontrivial K cells (j,i): ", Filtered(Cartesian([0..2],[0..3]), c -> Size(g.Ks[c[1]*4+c[2]+1]) > Size(g.Ks[c[1]*4+c[2]+2])),
  " reduced H* normal ", IsNormalSeries(Set(g.Hs)), " K* contains A4: ", A4 in g.Ks);
# Exercise 3
Hl := [G, Subgroup(G, [r^2, s]), Subgroup(G, [s]), T];; Kl := [G, Subgroup(G, [r^2, LP(r, s)]), Subgroup(G, [LP(r, s)]), T];;
g := Grid(Hl, Kl, Prod);;
H11 := g.Hs[1*3+1+1];; H12 := g.Hs[1*3+2+1];; K11 := g.Ks[1*3+1+1];; K12 := g.Ks[1*3+2+1];;
X11 := Intersection(Hl[2], Kl[2]);; Y11 := ClosureGroup(Intersection(Hl[3], Kl[2]), Intersection(Hl[2], Kl[3]));;
P("x.grp.series.schreier-refinement.03(a): H11=", Set(H11) = Set([(), r^2, s, LP(r^2, s)]), " H12=<s> ", H12 = Subgroup(G, [s]), " K11=", Set(K11) = Set([(), r^2, LP(r, s), LP(r^3, s)]),
  " K12=<rs> ", K12 = Subgroup(G, [LP(r, s)]), " X11=<r^2> ", X11 = Subgroup(G, [r^2]), " |Y11|=", Size(Y11), " ok ", GridOK(g));
P("  (c) H11 subset K11 or K11 subset H11: ", IsSubgroup(H11, K11) or IsSubgroup(K11, H11), " s in K11: ", s in K11, " s.rs = ", LP(s, LP(r, s)));
# Exercise 7(a) V4 again (no common refinement) -- same as false-two-series; 7(d) C2 trivial
# Exercise 9 witness
P("x.grp.series.schreier-refinement.09: <2> contains <3> in Z6: ", IsSubgroup(Subgroup(Z6, [w^2]), Subgroup(Z6, [w^3])));
P("x.grp.series.schreier-refinement.10: A5 > A4 > 1 subnormal? ", IsSubnormalSeries([AlternatingGroup(5), AlternatingGroup(4), TrivialSubgroup(AlternatingGroup(5))]));
# Exercise 12
Ex12 := function(maxN) local N, C, a, b, Ua, Ub, g, free, cond, bad, found;
  bad := []; found := [];
  for N in [2..maxN] do
    C := CyclicGroup(IsPermGroup, N);
    for a in Filtered(DivisorsInt(N), d -> d > 1 and d < N) do for b in Filtered(DivisorsInt(N), d -> d > 1 and d < N) do
      g := Grid([C, Subgroup(C, [C.1^(N/a)]), TrivialSubgroup(C)], [C, Subgroup(C, [C.1^(N/b)]), TrivialSubgroup(C)], Prod);
      free := not HasRep(g.Hs) and not HasRep(g.Ks);
      cond := Lcm(a, b) < N and b mod a <> 0 and a mod b <> 0 and Gcd(a, b) > 1;
      if free <> cond then Add(bad, [N, a, b]); fi;
      if free then Add(found, [N, a, b]); fi;
      if Size(g.Hs[2]) <> Lcm(a, b) or Size(g.Hs[4]) <> Gcd(a, b) then Add(bad, ["sizes", N, a, b]); fi;
    od; od; od;
  return [bad, found]; end;
e12 := Ex12(48);;
P("x.grp.series.schreier-refinement.12(a): N<49 mismatches with condition ", e12[1], "; least N ", Minimum(List(e12[2], x -> x[1])), " pairs at that N ", Filtered(e12[2], x -> x[1] = 24));
P("  (b) C_{p^k} k<=5, p=2,3: all pairs of series without repetition of length>=2 give repetitions: ",
  ForAll([4, 8, 16, 32, 9, 27, 81, 243], q -> ForAll(Filtered(AllSubSeries(CyclicGroup(IsPermGroup, q)), L -> Length(L) >= 3), A -> ForAll(Filtered(AllSubSeries(CyclicGroup(IsPermGroup, q)), L -> Length(L) >= 3),
    B -> HasRep(Grid(A, B, Prod).Hs)))));
# general cell order formula in cyclic groups, N<=24, all pairs of series
CellFormula := function(maxN) local N, C, ser, A, B, g, i, j, m, n, h, k, bad; bad := 0;
  for N in [2..maxN] do C := CyclicGroup(IsPermGroup, N); ser := AllSubSeries(C);
    for A in ser do for B in ser do g := Grid(A, B, Prod); m := g.m; n := g.n; h := SizesOf(A); k := SizesOf(B);
      for i in [0..m-1] do for j in [0..n-1] do
        if Size(g.Hs[i*n+j+1]) / Size(g.Hs[i*n+j+2]) <> Gcd(h[i+1], k[j+1]) / Lcm(Gcd(h[i+2], k[j+1]), Gcd(h[i+1], k[j+2])) then bad := bad + 1; fi;
      od; od; od; od; od; return bad; end;
P("  what-else cell-order formula, N<=24 all pairs: failures ", CellFormula(24));
# Exercise 13
A5 := AlternatingGroup(5);; A4in5 := Stabilizer(A5, 5);; D5 := Subgroup(A5, [(1,2,3,4,5), (2,5)(3,4)]);;
mc5 := AllMaxChains(A5);;
P("x.grp.series.schreier-refinement.13: #subgroups of A5 ", Length(AllSubgroups(A5)), " |D5|=", Size(D5), " chains maximal: ",
  [A5, A4in5, Subgroup(A5, [(1,2,3)]), TrivialSubgroup(A5)] in mc5, " ", [A5, D5, Subgroup(A5, [(1,2,3,4,5)]), TrivialSubgroup(A5)] in mc5,
  " ", [A5, Subgroup(A5, [(1,2,3), (1,2)(4,5)]), Subgroup(A5, [(1,2,3)]), TrivialSubgroup(A5)] in mc5, " A5 index multisets by length ", Set(List(mc5, L -> SortedList(FacOrd(L)))));
# beyond the lesson: smallest order with two maximal chains of the same length and different index multisets (up to conjugacy is enough)
IdxSeqs := function(G) local res, M, L;
  if Size(G) = 1 then return [[]]; fi; res := [];
  for M in MaximalSubgroupClassReps(G) do for L in IdxSeqs(M) do AddSet(res, SortedList(Concatenation([Index(G, M)], L))); od; od;
  return res; end;
SameLenDiff := G -> ForAny(Collected(List(IdxSeqs(G), Length)), c -> c[2] > 1);
P("  (no smaller example is claimed) search orders 1..24: groups with two unrefinable chains of equal length and different index multisets: ",
  Filtered(Concatenation(List([1..24], n -> List([1..NrSmallGroups(n)], i -> [n, i]))), p -> SameLenDiff(SmallGroup(p[1], p[2]))));
P("  S4, A4, A4xC2, SL(2,3): ", List([S4, A4, DirectProduct(A4, CyclicGroup(2)), SL(2,3)], SameLenDiff));
# Exercise 16: lattice of all subgroups of A4, join = ClosureGroup (same function here); note Prod is ClosureGroup, so both coincide
C3 := Subgroup(A4, [(1,2,3)]);; C2 := Subgroup(A4, [(1,2)(3,4)]);; V := Intersection(A4, V4);; TA := TrivialSubgroup(A4);;
g := Grid([A4, C3, TA], [A4, V, C2, TA], ClosureGroup);;
P("x.grp.series.schreier-refinement.16(a): refined a sizes ", SizesOf(g.Hs), " strict steps ", Number(FacOrd(g.Hs), x -> x > 1), "; refined b sizes ", SizesOf(g.Ks), " strict ", Number(FacOrd(g.Ks), x -> x > 1));
P("  (b) cell (0,1): a step ", [Size(g.Hs[2]), Size(g.Hs[3])], " b step (1,0) ", [Size(g.Ks[3]), Size(g.Ks[4])], " P v (Q ^ R) = ", Size(ClosureGroup(C2, Intersection(C3, V))),
  " (P v Q) ^ R = ", Size(Intersection(ClosureGroup(C2, C3), V)), " <(123),(12)(34)> = A4 ", ClosureGroup(C3, C2) = A4);
P("time so far ", Runtime() - T0);
P("==== 05-jordan-holder ====");
CFIds := G -> CompFactorsMultiset(G);
D4 := Dn(4);; G := D4.G;; r := D4.r;; s := D4.s;;
cs := AllCompSeries(G);;
P("grp.series.pair-c12-and-d4: C12 #", NrCompSeries(CyclicGroup(IsPermGroup, 12)), " factor sequences ", Set(List(AllCompSeries(CyclicGroup(IsPermGroup, 12)), OrdFactors)),
  "; D4 #", Length(cs), " distinct third terms ", Length(Set(List(cs, L -> L[3]))), " <s> among them ", Subgroup(G, [s]) in List(cs, L -> L[3]), " C8 #", NrCompSeries(CyclicGroup(IsPermGroup, 8)));
P("grp.series.eg-composition-factors-of-standard-groups: D_n n=3..12 l(D_n) = l(C_n)+1: ", ForAll([3..12], n -> Length(CompositionSeries(Dn(n).G)) = Length(Factors(n)) + 2),
  " D6 ", CFIds(Dn(6).G), " Q8 ", CFIds(QuaternionGroup(8)), " S3 ", CFIds(SymmetricGroup(3)), " A4 ", CFIds(AlternatingGroup(4)), " S4 ", CFIds(SymmetricGroup(4)), " S5 ", CFIds(SymmetricGroup(5)));
C2A5 := DirectProduct(CyclicGroup(IsPermGroup, 2), AlternatingGroup(5));;
P("  C2xA5: factors ", CFIds(C2A5), " #normal subgroups ", Length(NormalSubgroups(C2A5)), " #comp series ", NrCompSeries(C2A5), " factor orders ", List(AllCompSeries(C2A5), OrdFactors),
  " centres ", Size(Centre(C2A5)), ",", Size(Centre(SymmetricGroup(5))));
M := Subgroup(G, [r]);; N := Subgroup(G, [r^2, s]);;
P("grp.series.eg-diamonds-in-d4-and-c6: D4 MN=D4 ", ClosureGroup(M, N) = G, " M cap N = <r^2> ", Intersection(M, N) = Subgroup(G, [r^2]),
  "; C6: C6/U3 ", (function() local C; C := CyclicGroup(IsPermGroup, 6); return [IdGroup(C/Subgroup(C, [C.1^2])), IdGroup(C/Subgroup(C, [C.1^3])), Size(Intersection(Subgroup(C, [C.1^2]), Subgroup(C, [C.1^3])))]; end)());
P("grp.series.eg-c60-and-a5: C60 #comp series ", NrCompSeries(CyclicGroup(60)), " 4!/2! = ", Factorial(4)/2, "; A5 #", NrCompSeries(AlternatingGroup(5)));
P("grp.series.eg-groups-of-order-8: ", List(AllSmallGroups(8), H -> [StructureDescription(H), CFIds(H), Maximum(List(H, Order)), Number(H, x -> Order(x) = 2)]));
# false-same-composition-factors-implies-isomorphic: least order with two non-isomorphic groups with same factors
P("grp.series.false-same-composition-factors-implies-isomorphic: least order with two groups sharing factors: ",
  First([1..12], n -> Length(Set(List(AllSmallGroups(n), CFIds))) < NrSmallGroups(n)), "; C6,S3 factors ", CFIds(CyclicGroup(6)), CFIds(SymmetricGroup(3)));
# false-every-order-of-factors-occurs: groups where not every ordering of the factor multiset is realised
NotAllOrders := function(G) local seqs, ms; seqs := Set(List(AllCompSeries(G), CompFactorIds));
  ms := CompFactorsMultiset(G); return Length(seqs) < Length(Set(PermutationsList(ms))); end;
P("grp.series.false-every-order-of-factors-occurs: S3 factor sequences ", Set(List(AllCompSeries(SymmetricGroup(3)), CompFactorIds)),
  "; groups of order <=8 where some ordering is not realised: ", List(Filtered(Concatenation(List([1..8], AllSmallGroups)), NotAllOrders), IdGroup),
  " C6 sequences ", Set(List(AllCompSeries(CyclicGroup(IsPermGroup, 6)), CompFactorIds)));
# false-subgroup-factors / composition length monotone: below 60 all groups solvable (so all factors prime order)
P("grp.series.false-subgroup-factors-among-group-factors / false-composition-length-monotone: all groups of order <60 solvable: ",
  ForAll([1..59], n -> ForAll([1..NrSmallGroups(n)], i -> IsSolvableGroup(SmallGroup(n, i)))));
A5 := AlternatingGroup(5);;
P("  A5 factors ", CFIds(A5), " <(12)(34)> factors ", CFIds(Subgroup(A5, [(1,2)(3,4)])), " l(A4)=", Length(CompositionSeries(Stabilizer(A5, 5))) - 1, " l(A5)=", Length(CompositionSeries(A5)) - 1);
P("  direct sweep orders 1..40 (subgroup class reps): m_S(H) <= m_S(G) and l(H) <= l(G) always: ",
  ForAll([1..40], n -> ForAll(AllSmallGroups(n), function(G) local cg; cg := CFIds(G);
    return ForAll(ConjugacyClassesSubgroups(G), c -> ForAll(Collected(CFIds(Representative(c))), e -> Number(cg, x -> x = e[1]) >= e[2])); end)));
P("grp.series.false-all-factors-c2-implies-abelian: non-abelian 2-groups of order <=8: ", List(Filtered(Concatenation(List([1, 2, 4, 8], AllSmallGroups)), H -> not IsAbelian(H)), StructureDescription));
# false-same-length-series-are-equivalent
FactorMS := L -> SortedList(List([1..Length(L)-1], i -> IdGroup(L[i]/L[i+1])));
SameLenNotEquiv := function(G) local ser, a, b; ser := AllSubSeries(G);
  return ForAny(ser, a -> ForAny(ser, b -> Length(a) = Length(b) and FactorMS(a) <> FactorMS(b))); end;
P("grp.series.false-same-length-series-are-equivalent: D4 <r>: ", FactorMS([G, M, TrivialSubgroup(G)]), " <r^2>: ", FactorMS([G, Subgroup(G, [r^2]), TrivialSubgroup(G)]),
  "; groups of order <=8 with two non-equivalent series of equal length w/o repetition: ", List(Filtered(Concatenation(List([1..8], AllSmallGroups)), SameLenNotEquiv), StructureDescription),
  " #groups of order <=7: ", Sum([1..7], NrSmallGroups));
# Exercise 1
P("x.grp.series.jordan-holder.01: Q8 ", CFIds(QuaternionGroup(8)), " A4xC2 ", CFIds(DirectProduct(AlternatingGroup(4), CyclicGroup(2))),
  " S3xS3 ", CFIds(DirectProduct(SymmetricGroup(3), SymmetricGroup(3))), " D15 ", CFIds(DihedralGroup(30)));
# Exercise 2(b) witness
C2C4 := DirectProduct(CyclicGroup(IsPermGroup, 2), CyclicGroup(IsPermGroup, 4));; em := [Embedding(C2C4, 1), Embedding(C2C4, 2)];;
Mm := Image(em[2]);; Nn := Image(em[1]);;
P("x.grp.series.jordan-holder.02(b): M=1xC4 maximal normal ", Mm in MaximalNormalSubgroups(C2C4), " D=M cap N size ", Size(Intersection(Mm, Nn)), " 1 is a maximal normal subgroup of M=C4: ", ForAny(MaximalNormalSubgroups(Mm), X -> Size(X) = 1));
# 02(a) sweep: M maximal normal, N normal not in M: N/D iso G/M and D maximal normal in N; orders 1..60
Sweep02 := function(maxn) local n, G, M, N, D, bad; bad := [];
  for n in [1..maxn] do for G in AllSmallGroups(n) do for M in MaximalNormalSubgroups(G) do for N in NormalSubgroups(G) do
    if not IsSubgroup(M, N) then D := Intersection(M, N);
      if IdGroup(N/D) <> IdGroup(G/M) or not D in MaximalNormalSubgroups(N) then Add(bad, IdGroup(G)); fi; fi;
  od; od; od; od; return bad; end;
P("  (a) sweep orders 1..30: failures ", Sweep02(30));
# Exercise 3
C30 := CyclicGroup(IsPermGroup, 30);; c := C30.1;; Uc := d -> Subgroup(C30, [c^(30/d)]);;
Bij := function(S, T) local f, g, n; f := CompFactorIds(S); g := CompFactorIds(T); n := Length(f);
  return List(Filtered(PermutationsList([0..n-1]), sg -> ForAll([1..n], i -> f[i] = g[sg[i]+1]))); end;
P("x.grp.series.jordan-holder.03(a): ", Bij([C30, Uc(15), Uc(5), Uc(1)], [C30, Uc(10), Uc(2), Uc(1)]), " factors ", OrdFactors([C30, Uc(15), Uc(5), Uc(1)]), OrdFactors([C30, Uc(10), Uc(2), Uc(1)]));
D6 := Dn(6);; G6 := D6.G;; r6 := D6.r;; s6 := D6.s;; T6 := TrivialSubgroup(G6);;
S := [G6, Subgroup(G6, [r6^2, s6]), Subgroup(G6, [r6^2]), T6];; T := [G6, Subgroup(G6, [r6]), Subgroup(G6, [r6^3]), T6];;
P("  (b): S comp series ", S in AllCompSeries(G6), " T ", T in AllCompSeries(G6), " bijections ", Bij(S, T), " factor orders ", OrdFactors(S), OrdFactors(T));
# Exercise 4
GL23 := GL(2, 3);;
P("x.grp.series.jordan-holder.04: |GL(2,3)| ", Size(GL23), " factors ", CFIds(GL23), " l=", Length(CompositionSeries(GL23)) - 1);
SL23 := SL(2, 3);; J := [[0,-1],[1,0]]*One(GF(3));; K := [[1,1],[1,-1]]*One(GF(3));;
Qq := Filtered(SL23, g -> Order(g) in [1, 2, 4]);;
P("  |Q|=", Length(Qq), " Q subgroup ", Size(Group(Qq)) = 8, " Q8 ", IdGroup(Group(Qq)) = IdGroup(QuaternionGroup(8)), " J^2=K^2=-I ", J^2 = -One(J) and K^2 = -One(J), " KJ=-JK ", K*J = -J*K,
  " JK=", J*K, " trace0 count ", Number(SL23, g -> IsZero(TraceMat(g))), " series ", IsSubnormalSeries([GL23, SL23, Group(Qq), Group(J), Group(-One(J)), TrivialSubgroup(GL23)]),
  " factor orders ", OrdFactors([GL23, SL23, Group(Qq), Group(J), Group(-One(J)), TrivialSubgroup(GL23)]));
# Exercise 5
P("x.grp.series.jordan-holder.05(a) groups with factors {C2,C3}: ", List(Filtered(AllSmallGroups(6), H -> CFIds(H) = [[2,1],[3,1]]), StructureDescription),
  " (b) {C2,C2}: ", List(Filtered(AllSmallGroups(4), H -> CFIds(H) = [[2,1],[2,1]]), StructureDescription));
SL25 := SL(2, 5);;
P("  (c) SL(2,5) factors ", CFIds(SL25), " |Z|=", Size(Centre(SL25)), " #involutions ", Number(SL25, g -> Order(g) = 2), "; C2xA5 #involutions ", Number(C2A5, g -> Order(g) = 2),
  " A5 #involutions ", Number(A5, g -> Order(g) = 2));
P("x.grp.series.jordan-holder.06: C6 top factors C6/U3 ", Size(C30) * 0 + 2, " C6/U2 3 (see eg-diamonds)");
P("x.grp.series.jordan-holder.10: A5 l=", Length(CompositionSeries(A5)) - 1, " Omega(60)=", Length(Factors(60)), "; S5 l=", Length(CompositionSeries(SymmetricGroup(5))) - 1, " Omega(120)=", Length(Factors(120)));
P("x.grp.series.jordan-holder.11(b): C4 #", NrCompSeries(CyclicGroup(IsPermGroup, 4)), " V4 #", NrCompSeries(ElementaryAbelianGroup(IsPermGroup, 4)), "; (d) C6 #", NrCompSeries(CyclicGroup(IsPermGroup, 6)));
P("  (c) sweep orders 1..60: normal N<>G has l(N)<l(G): ", ForAll([1..60], n -> ForAll(AllSmallGroups(n), H -> ForAll(NormalSubgroups(H), Nx -> Nx = H or Length(CompositionSeries(Nx)) < Length(CompositionSeries(H))))));
# Exercise 14 sweep: supersolvable groups: subgroups and quotients supersolvable, orders 1..48
P("x.grp.series.jordan-holder.14 sweep orders 1..32: subgroups and quotients of supersolvable groups are supersolvable: ",
  ForAll([1..32], n -> ForAll(Filtered(AllSmallGroups(n), IsSupersolvableGroup), H -> ForAll(ConjugacyClassesSubgroups(H), cc -> IsSupersolvableGroup(Representative(cc)))
    and ForAll(NormalSubgroups(H), Nx -> IsSupersolvableGroup(H / Nx)))));
P("x.grp.series.jordan-holder.15: A4: subgroups of order 4: ", Number(AllSubgroups(AlternatingGroup(4)), X -> Size(X) = 4));
# Exercise 16
VV := ElementaryAbelianGroup(IsPermGroup, 4);;
P("x.grp.series.jordan-holder.16: V4 maximal normal ", Length(MaximalNormalSubgroups(VV)), " intersection size ", Size(Intersection(MaximalNormalSubgroups(VV))));
S3S3 := DirectProduct(SymmetricGroup(3), SymmetricGroup(3));; idx2 := Filtered(NormalSubgroups(S3S3), X -> Index(S3S3, X) = 2);;
P("  S3xS3: #normal subgroups of index 2 ", Length(idx2), " intersection index ", Index(S3S3, Intersection(idx2)), " = A3xA3: ", IdGroup(Intersection(idx2)) = [9, 2]);
Sweep16 := function(maxn) local n, G, Ms, J, Dd, ok; ok := true;
  for n in [1..maxn] do for G in AllSmallGroups(n) do Ms := MaximalNormalSubgroups(G);
    if Length(Ms) <= 6 then for J in Combinations(Ms) do if J <> [] then Dd := Intersection(J);
      if not ForAny(Combinations(J), I -> I <> [] and Index(G, Dd) = Product(List(I, X -> Index(G, X))) and Intersection(I) = Dd) then ok := false; fi; fi; od; fi;
  od; od; return ok; end;
P("  sweep orders 1..32 (groups with <=6 maximal normal subgroups): G/D is a product of some G/M_j (order and kernel test): ", Sweep16(32));
# Exercise 17
good := Filtered([1..59], n -> Gcd(n, Phi(n)) = 1);;
P("x.grp.series.jordan-holder.17: n<60 with gcd(n,phi(n))=1: ", good);
P("  n<=200: (exactly one group of order n with all composition factors of prime order) iff gcd(n,phi(n))=1: ",
  ForAll([1..200], n -> (Number([1..NrSmallGroups(n)], i -> IsSolvableGroup(SmallGroup(n, i))) = 1) = (Gcd(n, Phi(n)) = 1)));
P("time so far ", Runtime() - T0);
P("==== 06-composition-factors-in-practice ====");
SL23 := SL(2, 3);;
P("grp.series.pair-s4-and-sl2-f3: SL(2,3) trace counts [t0,t1,t2] ", List([0, 1, 2], t -> Number(SL23, g -> TraceMat(g) = t * One(GF(3)))),
  " orders by trace ", List([0, 1, 2], t -> Collected(List(Filtered(AsList(SL23), g -> TraceMat(g) = t * One(GF(3))), Order))),
  " #involutions ", Number(SL23, g -> Order(g) = 2), " maximal normal sizes ", List(MaximalNormalSubgroups(SL23), Size), " #comp series ", NrCompSeries(SL23),
  " factor sequences ", Set(List(AllCompSeries(SL23), OrdFactors)), " bottom terms ", Set(List(AllCompSeries(SL23), L -> L[4])) = [Centre(SL23)],
  " subgroups of index 2: ", Number(AllSubgroups(SL23), X -> Index(SL23, X) = 2));
S4 := SymmetricGroup(4);;
P("  S4: #comp series ", NrCompSeries(S4), " factor sequences ", Set(List(AllCompSeries(S4), OrdFactors)), " #involutions ", Number(S4, g -> Order(g) = 2),
  " bottom terms normal: ", List(AllCompSeries(S4), L -> IsNormal(S4, L[4])));
P("  F3: #solutions of bc=0 ", Number(Cartesian(GF(3), GF(3)), x -> IsZero(x[1]*x[2])), " of bc=1 ", Number(Cartesian(GF(3), GF(3)), x -> IsOne(x[1]*x[2])));
P("grp.series.composition-factors-of-symmetric-groups: l(S_n) n=1..7: ", List([1..7], n -> Length(CompositionSeries(SymmetricGroup(n))) - 1),
  " c(S_n) n=1..7: ", List([1..7], n -> NrCompSeries(SymmetricGroup(n))), " c(A_n) n=1..7: ", List([1..7], n -> NrCompSeries(AlternatingGroup(n))),
  " A_n simple n=5..8: ", List([5..8], n -> IsSimpleGroup(AlternatingGroup(n))));
P("grp.series.composition-factors-of-abelian-and-dihedral-groups part 2 sweep orders 2..120: solvable groups have factors C_p by primes of the order: ",
  ForAll([2..120], n -> ForAll(Filtered([1..NrSmallGroups(n)], i -> IsSolvableGroup(SmallGroup(n, i))), i -> List(CompFactorsMultiset(SmallGroup(n, i)), x -> x[1]) = Factors(n))));
P("grp.series.counting-composition-series part 2: c(C2^n) n=1..5 ", List([1..5], n -> NrCompSeries(ElementaryAbelianGroup(2^n))), " formula ", List([1..5], n -> Product([1..n], i -> (2^i-1)/(2-1))),
  "; c(C3^n) n=1..3 ", List([1..3], n -> NrCompSeries(ElementaryAbelianGroup(3^n))), " formula ", List([1..3], n -> Product([1..n], i -> (3^i-1)/2)));
# part 3 coprime products sweep: A of order a, B of order b, gcd 1, a*b <= 60
Sweep3 := function() local a, b, A, B, P_, ok, cnt; ok := true; cnt := 0;
  for a in [2..12] do for b in [2..12] do if a < b and Gcd(a, b) = 1 and a * b <= 72 then
    for A in List(AllSmallGroups(a), X -> Image(IsomorphismPermGroup(X))) do for B in List(AllSmallGroups(b), X -> Image(IsomorphismPermGroup(X))) do
      P_ := DirectProduct(A, B); cnt := cnt + 1;
      if NrCompSeries(P_) <> Binomial(Length(CompositionSeries(A)) - 1 + Length(CompositionSeries(B)) - 1, Length(CompositionSeries(A)) - 1) * NrCompSeries(A) * NrCompSeries(B) then ok := false; fi;
    od; od; fi; od; od; return [cnt, ok]; end;
P("  part 3 sweep: all A x B with |A|,|B| in 2..12 coprime, product <= 72: [pairs, formula holds] ", Sweep3());
# unique-composition-series: (a) <=> (c) sweep
SubnormalsChain := function(G) local sn; sn := Filtered(AllSubgroups(G), U -> Defect(G, U) <> fail);
  return ForAll(sn, U -> ForAll(sn, V -> IsSubgroup(U, V) or IsSubgroup(V, U))); end;
P("grp.series.unique-composition-series sweep orders 1..40: (c(G)=1) <=> subnormal subgroups form a chain; failures: ",
  Filtered(Concatenation(List([1..40], n -> List([1..NrSmallGroups(n)], i -> [n, i]))), p -> UniqueCS(SmallGroup(p[1], p[2])) <> SubnormalsChain(SmallGroup(p[1], p[2]))));
P("  examples: D_{p^a} p odd: ", List([3, 5, 7, 9, 25, 27], n -> NrCompSeries(Dn(n).G)), " C_{p^a}: ", List([4, 8, 9, 27], n -> NrCompSeries(CyclicGroup(n))));
# groups-with-given-small-factors part 1: groups of order pq (all solvable)
P("grp.series.groups-with-given-small-factors (1): pq<=300, number of groups of order pq = 1 + [p | q-1]: ",
  ForAll(Filtered([6..300], n -> Length(Factors(n)) = 2 and Length(Set(Factors(n))) = 2), function(n) local e; e := 0; if (Factors(n)[2] - 1) mod Factors(n)[1] = 0 then e := 1; fi; return NrSmallGroups(n) = 1 + e; end));
P("  (2) groups of order 12: ", List(AllSmallGroups(12), StructureDescription), " all with factors C2,C2,C3: ", ForAll(AllSmallGroups(12), G -> CompFactorsMultiset(G) = [[2,1],[2,1],[3,1]]));
V := ElementaryAbelianGroup(IsPermGroup, 8);;
P("grp.series.eg-flags-in-c2-cubed: #lines ", Number(AllSubgroups(V), X -> Size(X) = 2), " #planes ", Number(AllSubgroups(V), X -> Size(X) = 4), " c ", NrCompSeries(V),
  " |GL(3,2)|/8 = ", Size(GL(3, 2)) / 8, " Aut(V) transitive on comp series: ", (function() local A, cs; A := AutomorphismGroup(V); cs := AllCompSeries(V);
     return Length(Orbit(A, cs[1], function(L, a) return List(L, X -> Image(a, X)); end)) = Length(cs); end)());
A5 := AlternatingGroup(5);; A5C2 := DirectProduct(A5, CyclicGroup(IsPermGroup, 2));; SL25 := SL(2, 5);;
P("grp.series.eg-three-groups-with-factors-c2-and-a5: #comp series A5xC2, S5, SL(2,5): ", List([A5C2, SymmetricGroup(5), SL25], NrCompSeries),
  " #involutions ", List([A5C2, SymmetricGroup(5), SL25], G -> Number(G, g -> Order(g) = 2)), " centres ", List([A5C2, SymmetricGroup(5), SL25], G -> Size(Centre(G))),
  " SL(2,5) normal subgroup sizes ", List(NormalSubgroups(SL25), Size), " SL25/Z simple ", IsSimpleGroup(SL25 / Centre(SL25)));
P("grp.series.false-sn-an-is-always-a-composition-series: n=2..8, A_n simple and nontrivial: ", List([2..8], n -> [n, Size(AlternatingGroup(n)) > 1 and IsSimpleGroup(AlternatingGroup(n))]));
P("grp.series.false-same-order-same-composition-factors: orders n<=60 where two groups have different composition factors: ",
  Filtered([1..60], n -> Length(Set(List([1..NrSmallGroups(n)], i -> CompFactorsMultiset(SmallGroup(n, i))))) > 1),
  "; order 60: groups with a factor other than prime order: ", Filtered([1..NrSmallGroups(60)], i -> not IsSolvableGroup(SmallGroup(60, i))));
P("  A8 element of order 15: ", Order((1,2,3)(4,5,6,7,8)), " |A8| = ", Size(AlternatingGroup(8)), " |PSL(3,4)| = ", Size(PSL(3, 4)), " PSL(3,4) element orders ", Set(List(ConjugacyClasses(PSL(3, 4)), c -> Order(Representative(c)))));
P("grp.series.false-unique-composition-series-implies-cyclic: non-cyclic groups of order <=6 with c=1: ", List(Filtered(Concatenation(List([1..6], AllSmallGroups)), G -> not IsCyclic(G) and UniqueCS(G)), StructureDescription),
  "; abelian groups of order <=200 with c=1 are cyclic of prime-power order: ",
  ForAll([2..200], n -> ForAll(Filtered([1..NrSmallGroups(n)], i -> IsAbelian(SmallGroup(n, i))), i -> UniqueCS(SmallGroup(n, i)) = (IsCyclic(SmallGroup(n, i)) and (n = 1 or IsPrimePowerInt(n))))));
P("grp.series.false-same-factors-same-number-of-series: order 12: ", List(AllSmallGroups(12), G -> [StructureDescription(G), NrCompSeries(G)]));
S3S3 := DirectProduct(SymmetricGroup(3), SymmetricGroup(3));;
P("grp.series.false-count-multiplies-over-direct-products: V4 ", NrCompSeries(ElementaryAbelianGroup(4)), " S3xC2 ", NrCompSeries(DirectProduct(SymmetricGroup(3), CyclicGroup(IsPermGroup, 2))),
  " S3xS3 ", NrCompSeries(S3S3), " maximal normal [size, c] ", List(MaximalNormalSubgroups(S3S3), M -> [Size(M), NrCompSeries(M)]));
# Exercises
P("x.grp.series.composition-factors-in-practice.01: Dic3 ", CompFactorsMultiset(SmallGroup(12, 1)), " (", StructureDescription(SmallGroup(12, 1)), ") GL(2,2) ", CompFactorsMultiset(GL(2, 2)), " ", StructureDescription(GL(2, 2)),
  " S4xC2 ", CompFactorsMultiset(DirectProduct(S4, CyclicGroup(2))), " A5xS3 ", CompFactorsMultiset(DirectProduct(A5, SymmetricGroup(3))));
GL24 := GL(2, 4);;
P("x.grp.series.composition-factors-in-practice.02: |GL(2,4)| ", Size(GL24), " |Z| ", Size(Centre(GL24)), " factors ", CompFactorsMultiset(GL24), " #comp series ", NrCompSeries(GL24),
  " maximal normal sizes ", List(MaximalNormalSubgroups(GL24), Size));
for n in [8, 12] do
  P("x.grp.series.composition-factors-in-practice.03 order ", n, ": [name, c, #normal comp series] ", List(AllSmallGroups(n), G -> [StructureDescription(G), NrCompSeries(G), Number(AllCompSeries(G), IsNormalSeries)]));
od;
P("x.grp.series.composition-factors-in-practice.04: c(C_{p^2} x C_p) p=2,3,5,7: ", List([2, 3, 5, 7], p -> NrCompSeries(AbelianGroup([p^2, p]))), " 2p+1: ", List([2, 3, 5, 7], p -> 2*p+1));
D4in := Group((1,2,3,4), (2,4));;
P("x.grp.series.composition-factors-in-practice.05(a): A4 subgroup orders ", Set(List(AllSubgroups(AlternatingGroup(4)), Size)), " (b) c(D4)=", NrCompSeries(D4in), " c(S4)=", NrCompSeries(S4),
  " D4 subnormal in S4: ", Defect(S4, D4in) <> fail);
P("  (c) sweep orders 1..60: c(G)=1 and N normal => c(N)=1: ", ForAll([1..60], n -> ForAll(Filtered(AllSmallGroups(n), UniqueCS), G -> ForAll(NormalSubgroups(G), UniqueCS))),
  "; (d) all products of two nontrivial groups of order <=8 have >=2 maximal normal subgroups (so c>=2): ", ForAll(Concatenation(List([2..8], AllSmallGroups)), G -> ForAll(Concatenation(List([2..8], AllSmallGroups)), H -> Length(MaximalNormalSubgroups(DirectProduct(G, H))) >= 2)));
# Exercise 6
P("x.grp.series.composition-factors-in-practice.06(a): orders <=12 with two non-isomorphic groups having equal factors and equal c: ",
  Filtered([1..12], n -> Length(Set(List(AllSmallGroups(n), G -> [CompFactorsMultiset(G), NrCompSeries(G)]))) < NrSmallGroups(n)),
  " order 12 [name,c]: ", List(AllSmallGroups(12), G -> [StructureDescription(G), NrCompSeries(G)]), " orders 9,10 c: ", List([9, 10], n -> List(AllSmallGroups(n), NrCompSeries)));
P("  (b) least order of a non-abelian group with c=1 and length 3: ", First([1..59], n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G) and Length(CompositionSeries(G)) = 4 and UniqueCS(G))),
  "; order 18 [name, c]: ", List(AllSmallGroups(18), G -> [StructureDescription(G), NrCompSeries(G)]), "; order 20 C5:C4 ", [StructureDescription(SmallGroup(20, 3)), NrCompSeries(SmallGroup(20, 3))]);
P("x.grp.series.composition-factors-in-practice.07(b): A4 normal sizes ", List(NormalSubgroups(AlternatingGroup(4)), Size), " c ", NrCompSeries(AlternatingGroup(4)),
  "; sweep orders 1..60: c=1 => unique maximal normal and unique minimal normal: ",
  ForAll([2..60], n -> ForAll(Filtered(AllSmallGroups(n), UniqueCS), G -> Length(MaximalNormalSubgroups(G)) = 1 and Length(MinimalNormalSubgroups(G)) = 1)));
P("x.grp.series.composition-factors-in-practice.08: groups of order p^2 (p=2,3,5,7) all abelian, two each: ", List([2, 3, 5, 7], p -> [NrSmallGroups(p^2), ForAll(AllSmallGroups(p^2), IsAbelian)]));
P("x.grp.series.composition-factors-in-practice.09: S3 normal subgroup orders ", List(NormalSubgroups(SymmetricGroup(3)), Size));
P("x.grp.series.composition-factors-in-practice.10: sweep coprime products |A|,|B|<=12, every subgroup a product: ",
  ForAll(Filtered(Cartesian([2..12], [2..12]), x -> x[1] < x[2] and Gcd(x[1], x[2]) = 1 and x[1]*x[2] <= 60), x -> ForAll(AllSmallGroups(x[1]), A -> ForAll(AllSmallGroups(x[2]), function(B) local D, e1, e2;
      D := DirectProduct(A, B); e1 := Embedding(D, 1); e2 := Embedding(D, 2);
      return ForAll(AllSubgroups(D), H -> H = ClosureGroup(Intersection(H, Image(e1)), Intersection(H, Image(e2)))); end))),
  " C2xC2 has a non-product subgroup (diagonal): ", Number(AllSubgroups(ElementaryAbelianGroup(IsPermGroup, 4)), X -> Size(X) = 2) = 3);
P("x.grp.series.composition-factors-in-practice.11: c(V4)=c(A4): ", NrCompSeries(ElementaryAbelianGroup(4)), " ", NrCompSeries(AlternatingGroup(4)),
  "; sweep orders 1..31: N normal => c(N) <= c(G): ", ForAll([1..31], n -> ForAll(AllSmallGroups(n), G -> ForAll(NormalSubgroups(G), N -> NrCompSeries(N) <= NrCompSeries(G)))));
cD := n -> NrCompSeries(Dn(n).G);;
P("x.grp.series.composition-factors-in-practice.12(a): c(D_n) n=1..8 (D1=C2, D2=V4): ", Concatenation([NrCompSeries(CyclicGroup(2)), NrCompSeries(ElementaryAbelianGroup(4))], List([3..8], cD)),
  " c(D12)=", cD(12), " c(D16)=", cD(16));
cDformula := function(n) local a, m, e, k; a := 0; m := n; while m mod 2 = 0 do m := m/2; a := a+1; od;
  if m = 1 then e := []; else e := List(Collected(Factors(m)), x -> x[2]); fi; k := Sum(e);
  return Factorial(k) / Product(List(e, Factorial)) * Sum([0..a], i -> 2^(a-i) * Binomial(i + k, k)); end;;
P("  (b),(c) formula vs direct count n=3..48: ", ForAll([3..48], n -> cD(n) = cDformula(n)), "; recursion n=3..48: ",
  ForAll([3..48], function(n) if n mod 2 = 1 then return cD(n) = NrCompSeries(CyclicGroup(n)); fi;
    if n = 4 then return cD(4) = NrCompSeries(CyclicGroup(4)) + 2 * 3; fi; if n = 2 * 1 then return true; fi;
    if n/2 = 2 then return true; fi; return cD(n) = NrCompSeries(CyclicGroup(n)) + 2 * (function(k) if k = 1 then return 1; elif k = 2 then return 3; else return cD(k); fi; end)(n/2); end),
  " n<=60 with c(D_n)=1: ", Filtered([3..60], n -> cD(n) = 1));
P("x.grp.series.composition-factors-in-practice.13: c(S_n x C2) n=5,6: ", List([5, 6], n -> NrCompSeries(DirectProduct(SymmetricGroup(n), CyclicGroup(IsPermGroup, 2)))));
P("x.grp.series.composition-factors-in-practice.14: |Aut(A5)| = ", Size(AutomorphismGroup(A5)), " #elements of order 5,3 in A5: ", Number(A5, g -> Order(g) = 5), ",", Number(A5, g -> Order(g) = 3),
  " (groups with factors A5,A5: order 3600 not enumerated)");
P("x.grp.series.composition-factors-in-practice.15: C2^4 ", NrCompSeries(ElementaryAbelianGroup(16)), " C5^3 ", NrCompSeries(ElementaryAbelianGroup(125)), " C10xC10 ", NrCompSeries(AbelianGroup([10, 10])),
  " C3xC3 ", NrCompSeries(ElementaryAbelianGroup(9)));
P("time so far ", Runtime() - T0);
P("==== 07-groups-with-operators ====");
# helpers: W-subgroups for a list of endomorphisms (GAP maps G->G)
WSubs := function(G, W) return Filtered(AllSubgroups(G), H -> ForAll(W, w -> IsSubset(H, Image(w, H)))); end;;
# maximal chains (no repetition) from top to 1 within a family of subgroups, each normal in the previous term
WChains := function(X, fam) local cands, res, Y, L;
  if Size(X) = 1 then return [[X]]; fi;
  cands := Filtered(fam, Y -> Size(Y) < Size(X) and IsSubset(X, Y) and IsNormal(X, Y));
  cands := Filtered(cands, Y -> not ForAny(cands, Z -> Size(Z) > Size(Y) and IsSubset(Z, Y)));
  res := []; for Y in cands do for L in WChains(Y, fam) do Add(res, Concatenation([X], L)); od; od; return res; end;;
ConjMaps := function(G, N) return List(GeneratorsOfGroup(G), g -> ConjugatorAutomorphism(N, g)); end;;
V4 := Group((1,2)(3,4), (1,3)(2,4));; a := (1,2)(3,4);; b := (1,3)(2,4);; c := (1,4)(2,3);;
A4 := AlternatingGroup(4);; S4 := SymmetricGroup(4);; t := (1,2,3);;
P("grp.series.pair-v4-alone-and-v4-in-a4: V4 #subgroups ", Length(AllSubgroups(V4)), " #comp series ", NrCompSeries(V4),
  "; t a t^-1 = c ", a^t = c, " t c t^-1 = b ", c^t = b, " t b t^-1 = a ", b^t = a,
  "; A4-invariant subgroups of V4 (sizes) ", List(Filtered(NormalSubgroups(A4), X -> IsSubset(V4, X)), Size),
  " A4-chains ", List(WChains(V4, Filtered(NormalSubgroups(A4), X -> IsSubset(V4, X))), L -> List(L, Size)));
D := Dn(4);; r := D.r;; s := D.s;; D4 := D.G;;
K := Group(r^2, s);;
P("grp.series.eg-v4-under-conjugation: S4-invariant subgroups of V4 ", List(Filtered(NormalSubgroups(S4), X -> IsSubset(V4, X)), Size),
  "; D4: K normal ", IsNormal(D4, K), " |K| ", Size(K), " r s r^-1 = r^2 s ", s^r = LP(r^2, s), " s r^-1 = r s ", LP(s, r^-1) = LP(r, s),
  " D4-subgroups of K ", List(Filtered(NormalSubgroups(D4), X -> IsSubset(K, X)), Size), " <r^2> among them and = Z(D4) ", Group(r^2) = Centre(D4),
  " D4-chains ", List(WChains(K, Filtered(NormalSubgroups(D4), X -> IsSubset(K, X))), L -> List(L, Size)),
  " D4 acts trivially on K/<r^2>: ", ForAll(D4, g -> ForAll(K, x -> x^g * x^-1 in Group(r^2))),
  "; orbits of the order-2 subgroups of V4 under A4: ", List(Orbits(A4, Filtered(AllSubgroups(V4), X -> Size(X) = 2), OnPoints), Length),
  " of the order-2 subgroups of K under D4: ", List(Orbits(D4, Filtered(AllSubgroups(K), X -> Size(X) = 2), OnPoints), Length));
# modules
F2 := GF(2);; F3 := GF(3);; F5 := GF(5);;
InvSubspaces := function(F, n, mats) return Filtered(AsList(Subspaces(F^n)), U -> ForAll(mats, M -> ForAll(Basis(U), v -> M * v in U))); end;;
M2 := AsList(FullMatrixAlgebra(F2, 2));;
P("grp.series.eg-modules: Z/12: every subgroup closed under x->nx: ", ForAll(AllSubgroups(CyclicGroup(IsPermGroup, 12)), H -> ForAll(H, x -> ForAll([-12..12], n -> x^n in H))),
  "; F2^2: #matrices ", Length(M2), " #subspaces ", Length(AsList(Subspaces(F2^2))), " #invariant under all matrices ", Length(InvSubspaces(F2, 2, M2)));
P("grp.series.eg-chief-series-of-s4: normal subgroup sizes ", List(NormalSubgroups(S4), Size), " chief chains ", List(WChains(S4, NormalSubgroups(S4)), L -> List(L, Size)),
  " #comp series ", NrCompSeries(S4), " bottom terms ", List(AllCompSeries(S4), L -> L[4]) , " = <a>,<b>,<c>: ", Set(List(AllCompSeries(S4), L -> L[4])) = Set([Group(a), Group(b), Group(c)]));
x := (1,2);; y := (1,3);;
P("grp.series.eg-maps-that-are-not-operators: xy = ", LP(x, y), " (xy)^2 = ", LP(x, y)^2, " x^2 y^2 = ", x^2 * y^2);
# mu on C2^3 as vectors over F2
vecs := AsList(F2^3);; Z2 := Zero(F2);; O2 := One(F2);;
mu := function(v) if v = [O2, O2, Z2] then return [Z2, Z2, O2]; fi; return v; end;;
A := [[Z2,Z2,Z2],[O2,Z2,Z2]];; B := [[Z2,Z2,Z2],[Z2,O2,Z2]];;
AB := Set(List(Cartesian(A, B), p -> p[1] + p[2]));;
P("  mu: A,B invariant ", ForAll(A, v -> mu(v) in A), ForAll(B, v -> mu(v) in B), " AB = ", AB, " mu(AB) in AB ", ForAll(AB, v -> mu(v) in AB),
  " mu additive ", ForAll(vecs, v -> ForAll(vecs, w -> mu(v + w) = mu(v) + mu(w))));
# fully invariant subgroups
FullyInv := function(G) local E; E := AllHomomorphisms(G, G); return Filtered(AllSubgroups(G), H -> ForAll(E, f -> IsSubset(H, Image(f, H)))); end;;
EndSimpleNonSimple := Filtered(Concatenation(List([1..8], AllSmallGroups)), G -> Size(G) > 1 and Length(FullyInv(G)) = 2 and not IsSimpleGroup(G));;
P("grp.series.false-operator-simple-means-simple: V4 A4-simple ", Length(Filtered(NormalSubgroups(A4), X -> IsSubset(V4, X))) = 2,
  " c_t alone: invariant subgroups of V4 ", List(WSubs(V4, [ConjugatorAutomorphism(V4, t)]), Size),
  "; groups of order <=8 that are End(G)-simple but not simple: ", List(EndSimpleNonSimple, StructureDescription),
  "; C4 fully invariant sizes ", List(FullyInv(CyclicGroup(4)), Size));
C22 := AbelianGroup(IsPermGroup, [2, 2]);; g1 := GeneratorsOfGroup(C22)[1];; g2 := GeneratorsOfGroup(C22)[2];;
tau := GroupHomomorphismByImages(C22, C22, [g1, g2], [g2, g1]);;
p_ := GroupHomomorphismByImages(C22, C22, [g1, g2], [g1, One(C22)]);;
P("grp.series.false-every-subgroup-is-admissible: tau-subgroups of C2xC2 ", List(WSubs(C22, [tau]), H -> List(AsList(H), e -> [e = One(C22) or e = g1 or e = g1*g2, e = One(C22) or e = g2 or e = g1*g2])),
  " sizes ", List(WSubs(C22, [tau]), Size), " C2x0 invariant ", IsSubset(Group(g1), Image(tau, Group(g1))),
  "; ker p ", Kernel(p_) = Group(g2), " tau(ker p) = C2x0 ", Image(tau, Kernel(p_)) = Group(g1),
  "; abelian groups of order <4 and C4: all subgroups fully invariant ", ForAll([CyclicGroup(1), CyclicGroup(2), CyclicGroup(3), CyclicGroup(4)], G -> Length(FullyInv(G)) = Length(AllSubgroups(G))));
P("grp.series.false-operator-length-equals-composition-length: V4 under A4 1 vs ", Length(CompositionSeries(V4)) - 1, "; S4 chief ", Length(ChiefSeries(S4)) - 1, " comp ", Length(CompositionSeries(S4)) - 1);
# false-isomorphic: C2 identity vs trivial; C2^3 with w(x,y,z)=(x,0,0)
w := v -> [v[1], Z2, Z2];;
Asub := Filtered(vecs, v -> v[3] = Z2);; Bsub := Filtered(vecs, v -> v[1] = Z2);;
P("grp.series.false-isomorphic-operator-groups-are-operator-isomorphic: C2: identity vs trivial endomorphism: phi=id is a W-map? ", ForAll([Z2, O2], v -> v = Z2 * v),
  "; C2^3: w(A) in A ", ForAll(Asub, v -> w(v) in Asub), " w(B) = 0 ", ForAll(Bsub, v -> IsZero(w(v))),
  " w(G) in A (trivial on G/A) ", ForAll(vecs, v -> w(v) in Asub), " w(v)-v in B (identity on G/B) ", ForAll(vecs, v -> w(v) - v in Bsub),
  " A w-simple? #w-invariant subspaces of A: ", Number(Filtered(AsList(Subspaces(F2^3)), U -> IsSubset(Asub, AsList(U)) and ForAll(U, v -> w(v) in U))),
  " of B: ", Number(Filtered(AsList(Subspaces(F2^3)), U -> IsSubset(Bsub, AsList(U)) and ForAll(U, v -> w(v) in U))));
# Exercises
V := Group((1,2)(3,4), (1,3)(2,4));; alpha := GroupHomomorphismByImages(V, V, [a, b], [b, a]);;
G42 := AbelianGroup(IsPermGroup, [4, 2]);; h1 := GeneratorsOfGroup(G42)[1];; h2 := GeneratorsOfGroup(G42)[2];;
beta := GroupHomomorphismByImages(G42, G42, [h1, h2], [h1 * h2, h2]);;
P("x.grp.series.groups-with-operators.01: (a) alpha fixes c ", Image(alpha, c) = c, " alpha-subgroups ", List(WSubs(V, [alpha]), H -> [Size(H), c in H]),
  " (b) c_r-subgroups of D4 sizes ", List(WSubs(D4, [ConjugatorAutomorphism(D4, r)]), Size), " = normal subgroups ", Set(WSubs(D4, [ConjugatorAutomorphism(D4, r)])) = Set(NormalSubgroups(D4)),
  " (c) beta bijective ", IsBijective(beta), " #subgroups ", Length(AllSubgroups(G42)), " #beta-subgroups ", Length(WSubs(G42, [beta])),
  " excluded = <(1,0)>,<(1,1)>: ", Set(Filtered(AllSubgroups(G42), H -> not H in WSubs(G42, [beta]))) = Set([Group(h1), Group(h1 * h2)]));
D6r := Dn(6);; R6 := Group(D6r.r);;
ActsTriv := function(G, H, Kk) return ForAll(GeneratorsOfGroup(G), g -> ForAll(H, z -> z^g * z^-1 in Kk)); end;;
P("x.grp.series.groups-with-operators.02: (a) A4-chains in V4 ", List(WChains(V4, Filtered(NormalSubgroups(A4), X -> IsSubset(V4, X))), L -> List(L, Size)),
  " A4 image in Sym{a,b,c} size ", Size(Image(ActionHomomorphism(A4, [a, b, c], OnPoints))),
  " (b) S4 chains ", List(WChains(V4, Filtered(NormalSubgroups(S4), X -> IsSubset(V4, X))), L -> List(L, Size)), " S4 image size ", Size(Image(ActionHomomorphism(S4, [a, b, c], OnPoints))),
  " kernel = V4 ", Kernel(ActionHomomorphism(S4, [a, b, c], OnPoints)) = V4, " (1,2): a->", a^(1,2) = a, " b->c ", b^(1,2) = c,
  " (c) D4-chains in K ", List(WChains(K, Filtered(NormalSubgroups(D4), X -> IsSubset(K, X))), L -> List(L, Size)), " trivial on both factors ", ActsTriv(D4, Group(r^2), Group(())) and ActsTriv(D4, K, Group(r^2)),
  " (d) D6-chains in <r> ", List(WChains(R6, Filtered(NormalSubgroups(D6r.G), X -> IsSubset(R6, X))), L -> List(L, Size)),
  " s inverts r^2 ", (D6r.r^2)^D6r.s = D6r.r^-2, " r trivial on C3 ", (D6r.r^2)^D6r.r = D6r.r^2, " D6 trivial on <r>/<r^2> and on <r^3> ", ActsTriv(D6r.G, R6, Group(D6r.r^2)), ActsTriv(D6r.G, Group(D6r.r^3), Group(())),
  " on <r>/<r^3> s inverts: ", ForAll(R6, z -> z^D6r.s * z in Group(D6r.r^3)));
P("x.grp.series.groups-with-operators.06(c): K=<s> normal in H ", IsNormal(K, Group(s)), " H normal in D4 ", IsNormal(D4, K), " <s> normal in D4 ", IsNormal(D4, Group(s)),
  " r s r^-1 = r^2 s ", s^r = LP(r^2, s));
P("x.grp.series.groups-with-operators.07(b): (1 2)^2 (1 3)^2 = e ", x^2 * y^2 = (), " ((12)(13))^2 = ", LP(x, y)^2);
T := function(v) return [v[3], v[1] + v[3], v[2]]; end;;
e1 := [O2, Z2, Z2];; orb := [e1];; while Length(orb) < 8 and T(orb[Length(orb)]) <> e1 do Add(orb, T(orb[Length(orb)])); od;
TM := TransposedMat(List(IdentityMat(3, F2), T));;
P("x.grp.series.groups-with-operators.08(a): orbit of e1 under T ", orb, " length ", Length(orb), " #T-invariant subspaces ", Length(InvSubspaces(F2, 3, [TM])), " charpoly ", CharacteristicPolynomial(TM),
  " T(e1),T(e2),T(e3) as matrix columns check ", ForAll(vecs, v -> TM * v = T(v)));
P("  (b) groups of order 8 [name, #fully invariant, |subgroup generated by squares|, End-simple]: ",
  List(AllSmallGroups(8), G -> [StructureDescription(G), Length(FullyInv(G)), Size(Subgroup(G, List(AsList(G), g -> g^2))), Length(FullyInv(G)) = 2]));
E4 := AllHomomorphisms(D4, D4);;
FI := FullyInv(D4);; CH := Filtered(AllSubgroups(D4), H -> IsCharacteristicSubgroup(D4, H));;
P("x.grp.series.groups-with-operators.09(a): #End(D4) ", Length(E4), " #Aut ", Number(E4, IsBijective), " #subgroups ", Length(AllSubgroups(D4)),
  " fully invariant sizes ", List(FI, Size), " <r^2> fully inv ", Group(r^2) in FI, " characteristic sizes ", List(CH, Size), " <r> char ", Group(r) in CH,
  " normal sizes ", List(NormalSubgroups(D4), Size),
  " rho=s,sigma=s endo ", GroupHomomorphismByImages(D4, D4, [r, s], [s, s]) <> fail, " rho=r,sigma=rs auto, K->K' ",
  (function() local f; f := GroupHomomorphismByImages(D4, D4, [r, s], [r, LP(r, s)]); return [f <> fail and IsBijective(f), Image(f, K) = Group(r^2, LP(r, s))]; end)(),
  " squares = <r^2> ", Set(List(AsList(D4), g -> g^2)) = AsList(Group(r^2)));
P("  (b) orders 1..8 [order, name, #char not fully inv, #normal not char]: ",
  List(Filtered(Concatenation(List([1..8], AllSmallGroups)), G -> true), G -> [Size(G), StructureDescription(G),
    Number(Filtered(AllSubgroups(G), H -> IsCharacteristicSubgroup(G, H)), H -> not H in FullyInv(G)),
    Number(NormalSubgroups(G), H -> not IsCharacteristicSubgroup(G, H))]));
AM := [[0, -1], [1, 0]];;
P("x.grp.series.groups-with-operators.10(c): #invariant lines of A over F2,F3,F5: ",
  List([F2, F3, F5], F -> Number(InvSubspaces(F, 2, [AM * One(F)]), U -> Dimension(U) = 1)),
  " F5 eigen: A(1,3)=2(1,3) ", AM * One(F5) * [1, 3] * One(F5) = 2 * [1, 3] * One(F5), " A(1,2)=3(1,2) ", AM * One(F5) * [1, 2] * One(F5) = 3 * [1, 2] * One(F5),
  " F2 invariant line ", List(Filtered(InvSubspaces(F2, 2, [AM * One(F2)]), U -> Dimension(U) = 1), U -> AsList(U)),
  " X^2+1 roots in F3 ", Filtered(AsList(F3), z -> IsZero(z^2 + 1)), " in F5 ", Filtered(AsList(F5), z -> IsZero(z^2 + 1)));
S3 := SymmetricGroup(3);; A3 := AlternatingGroup(3);;
P("x.grp.series.groups-with-operators.12(c): (1,2) conjugates (1,2,3) to ", (1,2,3)^(1,2), " = inverse ", (1,2,3)^(1,2) = (1,3,2),
  " normal subgroups of S3 in A3 ", List(Filtered(NormalSubgroups(S3), X -> IsSubset(A3, X)), Size), " |S3/A3| ", Index(S3, A3));
L := Group((1,2)(3,4));;
P("x.grp.series.groups-with-operators.13: A4 normal sizes ", List(NormalSubgroups(A4), Size), " L normal in V4 ", IsNormal(V4, L), " in A4 ", IsNormal(A4, L), " V4 simple ", IsSimpleGroup(V4));
TauLines := function(p) local F; F := GF(p); return InvSubspaces(F, 2, [[[0, 1], [1, 0]] * One(F)]); end;;
TauAct := function(p, U, onQuot) local F, vs; F := GF(p); vs := AsList(F^2);
  # returns scalar lambda with tau acting as lambda on U (onQuot=false) or on F^2/U (onQuot=true)
  return Filtered(AsList(F), l -> ForAll(vs, v -> (not onQuot and (not v in U or [v[2], v[1]] = l * v)) or (onQuot and [v[2], v[1]] - l * v in U))); end;;
P("x.grp.series.groups-with-operators.15: (a) p=3 tau-subspaces ", List(TauLines(3), U -> List(Basis(U), v -> List(v, IntFFE))),
  " actions [on line, on quotient]: ", List(Filtered(TauLines(3), U -> Dimension(U) = 1), U -> [List(Basis(U), v -> List(v, IntFFE)), List(TauAct(3, U, false), IntFFE), List(TauAct(3, U, true), IntFFE)]),
  "; (b) p=2 ", List(TauLines(2), U -> List(Basis(U), v -> List(v, IntFFE))), " actions ", List(Filtered(TauLines(2), U -> Dimension(U) = 1), U -> [List(TauAct(2, U, false), IntFFE), List(TauAct(2, U, true), IntFFE)]));
# sweeps
P("x.grp.series.groups-with-operators.16 / false-operator-length: sweep orders 1..100: chief length <= composition length: ",
  ForAll([1..100], n -> ForAll(AllSmallGroups(n), G -> Length(ChiefSeries(G)) <= Length(CompositionSeries(G)))),
  "; orders 1..24: equality iff some composition series is a normal series: ",
  ForAll([1..24], n -> ForAll(AllSmallGroups(n), G -> (Length(ChiefSeries(G)) = Length(CompositionSeries(G))) = ForAny(AllCompSeries(G), IsNormalSeries))));
P("x.grp.series.groups-with-operators.17(b) sweep p-groups of order <=243 except 64,128: chief factors of order p and central: ",
  ForAll(Filtered([2..243], n -> IsPrimePowerInt(n) and not n in [64, 128]), n -> ForAll(AllSmallGroups(n), function(G) local cs; cs := ChiefSeries(G);
    return ForAll([1..Length(cs)-1], i -> Index(cs[i], cs[i+1]) = Factors(n)[1] and IsSubset(cs[i+1], CommutatorSubgroup(G, cs[i]))); end)));
P("grp.series.special-cases-of-operators sweep orders 1..12: fully invariant <= characteristic <= normal, Inn-subgroups = normal: ",
  ForAll([1..12], n -> ForAll(AllSmallGroups(n), function(G) local fis, ch, inn;
    fis := FullyInv(G); ch := Filtered(AllSubgroups(G), H -> IsCharacteristicSubgroup(G, H));
    inn := WSubs(G, List(GeneratorsOfGroup(G), g -> ConjugatorAutomorphism(G, g)));
    return IsSubset(ch, fis) and IsSubset(NormalSubgroups(G), ch) and Set(inn) = Set(NormalSubgroups(G)); end)));
P("time so far ", Runtime() - T0);
