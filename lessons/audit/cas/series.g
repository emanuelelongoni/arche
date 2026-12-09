# series.g -- GAP 4.12 checks of the concrete claims in lessons/groups/series/*.md
# Run: timeout 900 gap -q series.g < /dev/null
# Each line prints a unit id (or a short tag) and the value GAP computed.
# The values are compared with the lesson text by hand (see series-findings.md).
# Conventions (README.md): lesson D_n has order 2n; here it is built as a permutation
# group on n points with r = (1,...,n) and s the reflection fixing 1 (Dn below).
# Lesson products of permutations compose right to left: lesson xy is GAP y*x (LP).
# Lesson g x g^-1 for permutations is GAP x^g (LConj).
SizeScreen([4000, 40]);
P := function(arg) CallFuncList(Print, arg); Print("\n"); end;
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
P("x.grp.series.subnormal-series.08 (a),(c) and grp.series.subnormal-coprime-index-normal sweep, orders 1..48 (class reps): ", SweepSubnormal(48));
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
P("grp.series.subnormal-closure-properties part 3 and Wielandt join (08 remark) sweep, orders 1..30: ", SweepIntersect(30));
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
AllSubnormal := G -> ForAll(ConjugacyClassesSubgroups(G), c -> Defect(G, Representative(c)) <> fail);
P("x.grp.series.subnormal-series.15 sweep orders 1..100 (all subgroups subnormal iff nilpotent), mismatches: ",
  Filtered(Concatenation(List([1..100], n -> List([1..NrSmallGroups(n)], i -> [n, i]))),
    function(p) local G; G := SmallGroup(p[1], p[2]); return AllSubnormal(G) <> IsNilpotentGroup(G); end));
P("time so far ", Runtime() - T0);
