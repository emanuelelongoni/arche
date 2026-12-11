# free.g -- CAS check of lessons/groups/free/*.md (lessons 01-08) with GAP 4.12.
# Run (from lessons/audit/cas): timeout 900 gap -q free.g < /dev/null
# Each line prints a unit id (prefix grp.free. / x.grp.free. kept) and what GAP computed;
# the comparison with the lesson text is in free-findings.md.
# Conventions (see README.md): D_n has order 2n = DihedralGroup(2*n).  Lessons compose
# permutations right to left, so the lesson product a b c is GAP's c*b*a: LP below.
# In free and finitely presented groups there is no reversal: the lesson's word xy is x*y.
# The lessons' commutator is [a,b] = a b a^-1 b^-1, written LComm below (GAP's Comm is
# a^-1 b^-1 a b).
SizeScreen([4000, 100]);;
LP := l -> Product(Reversed(l));
LComm := function(x, y) return x*y*x^-1*y^-1; end;
P := function(arg) local a; for a in arg do Print(a); od; Print("\n"); end;
# finite fp group -> isomorphic perm group
PermIso := function(G)
  local iso, gens;
  iso := IsomorphismPermGroup(G);
  # GAP may return fail for a presentation of the trivial group.
  if iso = fail and Size(G) = 1 then
    gens := GeneratorsOfGroup(G);
    return GroupHomomorphismByImages(G, Group(()), gens, List(gens, g -> ()));
  fi;
  return iso;
end;
PG := function(G) return Image(PermIso(G)); end;
# IdGroups of all quotients of a finite group (the groups that "fit" a template without
# an order condition), sorted, without repetition
Quots := function(G) local H;
  H := PG(G);
  return Set(List(NormalSubgroups(H), N -> IdGroup(H/N))); end;
Ids := l -> List(l, x -> StructureDescription(SmallGroup(x)));
# number of homomorphisms from an fp group G to a finite group H, by brute force on
# images of the generators
NHom := function(G, H) local F, rels, gens, n, c, t;
  F := FreeGroupOfFpGroup(G); rels := RelatorsOfFpGroup(G);
  n := Length(GeneratorsOfGroup(F)); c := 0;
  for t in Tuples(AsList(H), n) do
    if ForAll(rels, r -> MappedWord(r, GeneratorsOfGroup(F), t) = One(H)) then c := c+1; fi;
  od; return c; end;
NEpi := function(G, H) local F, rels, gens, n, c, t;
  F := FreeGroupOfFpGroup(G); rels := RelatorsOfFpGroup(G);
  n := Length(GeneratorsOfGroup(F)); c := 0;
  for t in Tuples(AsList(H), n) do
    if ForAll(rels, r -> MappedWord(r, GeneratorsOfGroup(F), t) = One(H))
       and Size(Subgroup(H, t)) = Size(H) then c := c+1; fi;
  od; return c; end;
# free reduction etc. on letter lists: letters are +-i
Red := function(w) local out, x;
  out := [];
  for x in w do
    if Length(out) > 0 and out[Length(out)] = -x then Remove(out); else Add(out, x); fi;
  od; return out; end;
# all words reachable from w by single cancellations (removing an adjacent x x^-1)
Steps := function(w) local i, res;
  res := [];
  for i in [1..Length(w)-1] do
    if w[i] = -w[i+1] then Add(res, Concatenation(w{[1..i-1]}, w{[i+2..Length(w)]})); fi;
  od; return res; end;
# all removal sequences from w down to an irreducible word: list of lists of words
Seqs := function(w) local nx;
  nx := Steps(w);
  if nx = [] then return [[w]]; fi;
  return Concatenation(List(nx, v -> List(Seqs(v), s -> Concatenation([w], s)))); end;
Reach := function(w) local seen, todo, v, u;
  seen := [w]; todo := [w];
  while todo <> [] do v := Remove(todo);
    for u in Steps(v) do if not u in seen then Add(seen, u); Add(todo, u); fi; od; od;
  return seen; end;
P("\n===== 01-words-and-relations.md");
r := (1,2,3,4);; s := (2,4);;
P("grp.free.pair-square-and-collapse: sr=", LP([s,r]), " r^-1 s=", LP([r^-1,s]),
  " (1 4)(2 3)? ", LP([s,r]) = (1,4)(2,3));
P("  r^i s^j on corners 1,2: ", List([0..3], i -> List([0,1], j ->
   [1^LP([r^i,s^j]), 2^LP([r^i,s^j])])));
F := FreeGroup("r","s");; G := F/[F.1^4, F.2^2, F.2*F.1*F.2^-1*F.1];;
P("  |<r,s|r^4,s^2,srs^-1r>| = ", Size(G), " ", StructureDescription(G));
F := FreeGroup("a","b");; a := F.1;; b := F.2;;
G := F/[a^3, b^3, b*a*b^-1*a^-2];;
P("  case 2 |<a,b|a^3,b^3,bab^-1a^-2>| = ", Size(G), " ", StructureDescription(G));
G := F/[a^4, b^2, b*a*b^-1*a];;
P("  quotients of D4 that satisfy case 1 relations: ", Ids(Quots(G)));
# eg-d4-by-its-rule
D := Group(r, s);;
P("grp.free.eg-d4-by-its-rule: orders r^i s: ", List([0..3], i -> Order(LP([r^i,s]))),
  " (r^2 s) r = r s ? ", LP([r^2,s,r]) = LP([r,s]));
# table formula: r^i s^j r^k s^l = r^(i+(-1)^j k) s^(j+l)
P("  formula r^i s^j r^k s^l = r^(i+(-1)^j k) s^(j+l): ", ForAll(Tuples([0..3],2), ij ->
  ForAll(Tuples([0..3],2), kl -> kl[2] > 1 or ij[2] > 1 or
  LP([r^ij[1], s^ij[2], r^kl[1], s^kl[2]]) = LP([r^(ij[1]+(-1)^ij[2]*kl[1]), s^(ij[2]+kl[2])]))));
for m in [3..10] do
  G := F/[a^m, b^2, b*a*b^-1*a];
  P("  m=", m, ": |<r,s|r^m,s^2,srs^-1=r^-1>| = ", Size(G), " IdGroup ", IdGroup(G),
    " = D_m ", IdGroup(G) = IdGroup(DihedralGroup(2*m)));
od;
# eg-orders-21-and-20
AffMap := function(m, n, t, i, j) # (x,y) -> (t^j x + i, y + j) on Z_m x Z_n, as perm
  local pts; pts := Cartesian([0..m-1],[0..n-1]);
  return PermList(List(pts, p -> Position(pts, [(t^j*p[1]+i) mod m, (p[2]+j) mod n]))); end;
al := AffMap(7,3,2,1,0);; be := AffMap(7,3,2,0,1);; H := Group(al, be);;
P("grp.free.eg-orders-21-and-20: Z7xZ3, alpha=(x+1,y), beta=(2x,y+1): |<alpha,beta>|=", Size(H),
  " abelian ", IsAbelian(H), " ", StructureDescription(H));
al := AffMap(5,4,2,1,0);; be := AffMap(5,4,2,0,1);; H := Group(al, be);;
pts := Cartesian([0..4],[0..3]);;
P("  Z5xZ4: |<alpha,beta>|=", Size(H), " beta^-1 = (3x,y-1)? ",
  be^-1 = PermList(List(pts, p -> Position(pts, [(3*p[1]) mod 5, (p[2]-1) mod 4]))),
  " alpha^i beta^j : (x,y)->(2^j x+i,y+j)? ",
  ForAll([0..4], i -> ForAll([0..3], j -> LP([al^i, be^j]) = AffMap(5,4,2,i,j))),
  " IdGroup ", IdGroup(H), " = SmallGroup(20,3) ", IdGroup(H) = [20,3]);
# first coordinate image
first := Group(List([al,be], g -> PermList(List([0..4], x -> ((Position(pts,[x,0])^g - 1) - ((Position(pts,[x,0])^g-1) mod 4))/4 + 1))));;
P("  image on first coordinate: order ", Size(first), " IdGroup ", IdGroup(first));
# eg-templates-of-order-four
P("grp.free.eg-templates-of-order-four: groups of order 4 with an a,b, a^2=b^2=1, ab=ba generating: ",
  Filtered([1,2], k -> ForAny(Tuples(AsList(SmallGroup(4,k)),2), t -> t[1]^2 = One(t[1]) and t[2]^2 = One(t[1])
    and t[1]*t[2] = t[2]*t[1] and Size(Group(t)) = 4)), " (SmallGroup(4,k), k=2 is V4)");
G := F/[a^4];; G := F/[a^4, b];;
P("  quotients of <a|a^4>: ", Ids(Quots(G)));
# eg-collapsing-templates
G := F/[a^2, b^3, a^4*b^-2, LComm(a,b)];;
P("grp.free.eg-collapsing-templates: <a,b|a^2,b^3,a^4=b^2,ab=ba> order ", Size(G),
  " (so |a|=2,|b|=3 cannot hold)");
G := F/[a^2, b^3, a*b^-2];;
P("  <a,b|a^2,b^3,ab^-2> order ", Size(G));
# eg-q8-from-a-template
F3 := FreeGroup("a","b","c");; G := F3/[F3.1^2*(F3.1*F3.2*F3.3)^-1, F3.2^2*(F3.1*F3.2*F3.3)^-1, F3.3^2*(F3.1*F3.2*F3.3)^-1];;
P("grp.free.eg-q8-from-a-template: |<a,b,c|a^2=b^2=c^2=abc>| = ", Size(G), " ", StructureDescription(G),
  " = Q8 ", IdGroup(G) = IdGroup(QuaternionGroup(8)));
i := E(4);; A := [[i,0],[0,-i]];; B := [[0,1],[-1,0]];; C := [[0,i],[i,0]];; I2 := IdentityMat(2);;
P("  A^2=B^2=C^2=-I: ", A^2 = -I2 and B^2 = -I2 and C^2 = -I2, " AB=C ", A*B = C, " ABC=-I ", A*B*C = -I2);
Q := Group(A, B);;
P("  product rule (a^i b^j)(a^k b^l) = a^(i+(-1)^j k+2jl) b^((j+l) mod 2): ",
  ForAll(Tuples([0..3],2), ij -> ForAll(Tuples([0..3],2), kl -> ij[2] > 1 or kl[2] > 1 or
   A^ij[1]*B^ij[2]*A^kl[1]*B^kl[2] = A^(ij[1]+(-1)^ij[2]*kl[1]+2*ij[2]*kl[2]) * B^((ij[2]+kl[2]) mod 2))),
  " orders A,B,C: ", List([A,B,C], Order), " A^2 central and = -I: ", A^2 = -I2);
# metacyclic theorem sweep: |<a,b|a^m,b^n,bab^-1a^-t>| = n gcd(m, t^n - 1)
bad := [];; cnt := 0;;
for m in [1..12] do for n in [1..6] do for t in [0..m-1] do
  G := F/[a^m, b^n, b*a*b^-1*a^-t]; cnt := cnt + 1;
  if Size(G) <> n*Gcd(m, t^n-1) then Add(bad, [m,n,t,Size(G)]); fi;
od; od; od;
P("grp.free.metacyclic-by-generators: sweep m<=12, n<=6, 0<=t<m of |<a,b|a^m,b^n,bab^-1a^-t>| = n gcd(m,t^n-1) (so order mn iff t^n = 1 mod m): ", cnt, " cases, failures ", bad);
Q8 := QuaternionGroup(8);;
P("  Q8 pairs (a,b) generating Q8 with b^2=1: ", Number(Tuples(AsList(Q8),2), t -> t[2]^2 = One(Q8) and Size(Group(t)) = 8));
# eg-what-a-template-allows
G := F/[a^3*b^-1, b^2];;
P("grp.free.eg-what-a-template-allows: quotients of <a,b|a^3=b,b^2>: ", Ids(Quots(G)));
G := F/[a^4, b^4, LComm(a,b)];;
P("  quotients of <a,b|a^4,b^4,ab=ba>: ", Ids(Quots(G)), " count ", Length(Quots(G)));
G := F/[LComm(a,b)];;
P("grp.free.eg-z-squared: AbelianInvariants <a,b|ab=ba> = ", AbelianInvariants(G));
G := F/[a^2, b^2];;
# affine maps x -> ux+v as matrices [[u,v],[0,1]] acting on columns (x,1): lesson
# composition f g (g first) is the matrix product Mf*Mg.
Aff := function(u, v) return [[u,v],[0,1]]; end;
sg := Aff(-1,0);; ta := Aff(-1,1);;
P("grp.free.eg-two-reflections-of-the-line: <s,t|s^2,t^2> AbelianInvariants ", AbelianInvariants(G),
  "; with sigma=-x, tau=1-x, k=1..4: (st)^k ", List([1..4], k -> (sg*ta)^k), " (ts)^k ", List([1..4], k -> (ta*sg)^k),
  " (st)^k s ", List([1..4], k -> (sg*ta)^k*sg), " (ts)^k t ", List([1..4], k -> (ta*sg)^k*ta));
# false statements of lesson 01: tables on {0..4} stored as T[x+1][y+1] = x*y + 1
T := [[0,1,2,3,4],[1,0,3,4,2],[2,3,4,0,1],[3,4,1,2,0],[4,2,0,1,3]] + 1;;
mul := function(T, x, y) return T[x+1][y+1]-1; end;;
P("grp.free.false-latin-square-with-identity-is-a-group: rows Latin ", ForAll(T, r -> Set(r) = [1..5]),
  " columns Latin ", ForAll([1..5], j -> Set(List(T, r -> r[j])) = [1..5]),
  " 0 two-sided identity ", T[1] = [1..5] and List(T, r -> r[1]) = [1..5],
  " (1*1)*2=", mul(T, mul(T,1,1), 2), " 1*(1*2)=", mul(T, 1, mul(T,1,2)),
  " row1 o row1 = ", List([0..4], x -> mul(T,1,mul(T,1,x))), " is a row? ",
  List([0..4], x -> mul(T,1,mul(T,1,x))) in List(T, r -> r - 1));
# e,a,b = 0,1,2 : aa=e, bb=e, ab=ba=a
T2 := [[0,1,2],[1,0,1],[2,1,0]];;
m2 := function(x,y) return T2[x+1][y+1]; end;;
P("grp.free.false-identity-and-inverses-suffice: (aa)b=", m2(m2(1,1),2), " a(ab)=", m2(1,m2(1,2)),
  " commutative ", T2 = TransposedMat(T2));
G := F/[a^3, b^3, b*a*b^-1*a^-2];;
P("grp.free.false-count-of-normal-forms-is-the-order: order ", Size(G));
G := F/[a^5, b^2, b*a*b^-1*a^-2];;
P("grp.free.false-relation-exponent-is-the-order: order ", Size(G), " a=e? ", IsOne(G.1));
G := F/[a^2, b^2, (a*b)^2];;
P("grp.free.false-same-relations-same-group: <a,b|a^2,b^2,(ab)^2> is ", StructureDescription(G),
  " quotients ", Ids(Quots(G)));
G := F/[a^2, b^2, LComm(a,b)];;
P("grp.free.false-order-condition-is-redundant: quotients of <a,b|a^2,b^2,ab=ba> ", Ids(Quots(G)));
# Ex1 in D5 (fp group, word order as written)
G := F/[a^5, b^2, b*a*(a^-1*b)^-1];; r := G.1;; s := G.2;;
NFrs := function(G, x) local i, j; for i in [0..4] do for j in [0,1] do
   if x = G.1^i*G.2^j then return [i,j]; fi; od; od; end;;
P("x.grp.free.words-and-relations.01: |G|=", Size(G), " (a) ", NFrs(G, r^2*s*r^3*s), " (b) ", NFrs(G, s*r^3*s*r),
  " (c) ", NFrs(G, (r*s*r^2)^-1), "  [i,j] means r^i s^j");
P("x.grp.free.words-and-relations.02: quotients of <a|a^m>, m=1..12: ",
  List([1..12], m -> [m, List(Quots(F/[a^m, b]), x -> x[1])]));
P("x.grp.free.words-and-relations.03: for m,n<=12: a in <a|a^n> of order exactly m exists iff m|n: ",
  ForAll([1..12], m -> ForAll([1..12], n -> (m in List(Quots(F/[a^n,b]), x->x[1])) = (n mod m = 0))));
G := F/[a^2, b^3, a*b^-2];;
P("x.grp.free.words-and-relations.04: |<a,b|a^2,b^3,a=b^2>| = ", Size(G), " so no group of order 6: false");
G := F/[a^2, b^2, LComm(a,b)];;
P("x.grp.free.words-and-relations.05: quotients of <a,b|a^2,b^2,ab=ba> in which a<>e: ",
  Ids(Set(Filtered(NormalSubgroups(PG(G)), N -> not (Image(PermIso(G), G.1) in N)),
     N -> IdGroup(PG(G)/N))));
names := [["A",A],["B",B],["C",C]];;
P("x.grp.free.words-and-relations.06: namings (a,b,c) with c^2=abc: ",
  List(Filtered(PermutationsList(names), t -> t[3][2]^2 = t[1][2]*t[2][2]*t[3][2]), t -> List(t, x->x[1])),
  "; abc for the others: ", List(Filtered(PermutationsList(names), t -> t[3][2]^2 <> t[1][2]*t[2][2]*t[3][2]),
    t -> t[1][2]*t[2][2]*t[3][2] = I2),
  "; BC=A ", B*C = A, " CA=B ", C*A = B, " BA=-C ", B*A = -C, " CB=-A ", C*B = -A, " AC=-B ", A*C = -B,
  " |<A,B>|=", Size(Group(A,B)));
G := F/[a^6, b^2, b*a*b^-1*a];; r := G.1;; s := G.2;;
F3G := F3/[F3.1^2*(F3.1*F3.2*F3.3)^-1, F3.2^2*(F3.1*F3.2*F3.3)^-1, F3.3^2*(F3.1*F3.2*F3.3)^-1];;
P("x.grp.free.words-and-relations.07: (a) orders r^2,r^3,r^2 s, rs in D6: ", List([r^2, r^3, r^2*s, r*s], Order),
  " (b) orders ab, a^2 b: ", List([F3G.1*F3G.2, F3G.1^2*F3G.2], Order));
# Ex8(a): all 3-element Latin squares with identity 0
cnt := 0;; grp := 0;; T3 := 0;; Tn := 0;;
for t in Tuples([0..2], 4) do
  T3 := [[0,1,2],[1,t[1],t[2]],[2,t[3],t[4]]];
  if ForAll(T3, r -> Set(r) = [0..2]) and ForAll([1..3], j -> Set(List(T3, r -> r[j])) = [0..2]) then
    cnt := cnt + 1;
    if ForAll(Tuples([0..2],3), x -> T3[T3[x[1]+1][x[2]+1]+1][x[3]+1] = T3[x[1]+1][T3[x[2]+1][x[3]+1]+1]) then grp := grp+1; fi;
  fi; od;
P("x.grp.free.words-and-relations.08: (a) 3-element Latin squares with identity: ", cnt, " associative: ", grp);
T4 := [[0,1,2],[1,2,0],[2,0,0]];;  # e,a,b = 0,1,2 ; aa=b, ab=ba=e, bb=e
m4 := function(x,y) return T4[x+1][y+1]; end;;
P("  (b) (aa)a=", m4(m4(1,1),1), " a(aa)=", m4(1,m4(1,1)), " (ab)b=", m4(m4(1,2),2), " a(bb)=", m4(1,m4(2,2)));
# Ex9: tables of size 1,2,3 with identity 0 and two-sided inverses; count non-associative
for n in [1..3] do
  c := 0; nonass := 0;
  for t in Tuples([0..n-1], (n-1)^2) do
    Tn := List([0..n-1], x -> List([0..n-1], y -> 0));
    for x in [0..n-1] do Tn[1][x+1] := x; Tn[x+1][1] := x; od;
    for x in [1..n-1] do for y in [1..n-1] do Tn[x+1][y+1] := t[(x-1)*(n-1)+y]; od; od;
    if ForAll([0..n-1], x -> ForAny([0..n-1], y -> Tn[x+1][y+1] = 0 and Tn[y+1][x+1] = 0)) then
      c := c + 1;
      if not ForAll(Tuples([0..n-1],3), x -> Tn[Tn[x[1]+1][x[2]+1]+1][x[3]+1] = Tn[x[1]+1][Tn[x[2]+1][x[3]+1]+1]) then
        nonass := nonass + 1; fi;
    fi; od;
  P("x.grp.free.words-and-relations.09: size ", n, ": tables with identity and inverses ", c, ", non-associative ", nonass);
od;
P("  witness: (aa)b=", m2(m2(1,1),2), " a(ab)=", m2(1,m2(1,2)));
# Ex10: Z5 x Z2 with alpha=(x+1,y), beta=(2x,y+1)
al := AffMap(5,2,2,1,0);; be := AffMap(5,2,2,0,1);;
P("x.grp.free.words-and-relations.10: on Z5xZ2: beta^2 = id? ", IsOne(be^2), " order beta ", Order(be),
  " order alpha ", Order(al), " beta alpha beta^-1 = alpha^2 ", LP([be,al,be^-1]) = al^2,
  " |<alpha,beta>| = ", Size(Group(al,be)), "; |<a,b|a^5,b^2,bab^-1=a^2>| = ", Size(F/[a^5,b^2,b*a*b^-1*a^-2]));
P("x.grp.free.words-and-relations.11: line D: in Q8 a^2=b^2 but ab<>ba: ", A^2 = B^2, " ", A*B <> B*A,
  "; <a,b|a^2=b^2=abab>: a^4 trivial? ", IsOne((F/[a^2*b^-2, a^2*(a*b*a*b)^-1]).1^4));
G := F/[a^4, b^4, LComm(a,b)];;
P("x.grp.free.words-and-relations.16: quotients of C4xC4: ", Ids(Quots(G)));
for mn in [[7,3],[5,4],[8,2]] do
  m := mn[1]; n := mn[2];
  ts := Filtered([0..m-1], t -> Size(F/[a^m, b^n, b*a*b^-1*a^-t]) = m*n);
  P("x.grp.free.words-and-relations.17: (m,n)=", mn, " consistent t: ", ts, " IdGroups ",
    List(ts, t -> [t, IdGroup(F/[a^m, b^n, b*a*b^-1*a^-t])]), " involutions ",
    List(ts, t -> [t, Number(AsList(F/[a^m, b^n, b*a*b^-1*a^-t]), x -> Order(x) = 2)]),
    " names ", List(ts, t -> StructureDescription(F/[a^m, b^n, b*a*b^-1*a^-t])));
od;
P("x.grp.free.words-and-relations.18: orders ", List([[5,2,2],[4,2,2],[3,3,2],[6,2,2],[9,2,2],[8,3,3],[7,3,2],[12,2,5],[10,2,3],[7,3,0],[6,2,0]],
  x -> [x, Size(F/[a^x[1], b^x[2], b*a*b^-1*a^-x[3]]), x[2]*Gcd(x[1], x[3]^x[2]-1)]));
P("x.grp.free.words-and-relations.19: quotients of <a,b,c|a^2=b^2=c^2=abc>: ", Ids(Quots(F3G)));
P("\n===== 02-finitely-generated-groups.md");
# least number of generators of a finite group, by brute force over tuples (up to 3)
DGen := function(G) local k, el;
  if Size(G) = 1 then return 0; fi;
  if IsCyclic(G) then return 1; fi;
  el := AsList(G);
  for k in [2..4] do
    if ForAny(Tuples(el, k), t -> Size(Subgroup(G, t)) = Size(G)) then return k; fi;
  od; return fail; end;
# BFS distances in the Cayley graph (out-edges x -> x*s in GAP order; for sets closed under
# inverses or abelian groups the orientation does not matter)
Dist := function(el, one, mult, S) local d, frontier, nxt, x, s, y;
  d := [[one, 0]]; frontier := [one];
  while frontier <> [] do nxt := [];
    for x in frontier do for s in S do y := mult(x, s);
      if not ForAny(d, p -> p[1] = y) then Add(d, [y, d[First([1..Length(d)], i -> d[i][1] = x)][2] + 1]); Add(nxt, y); fi;
    od; od; frontier := nxt; od;
  return d; end;
A := [[0,-1],[1,0]];; B := [[1,1],[0,1]];;
P("grp.free.eg-finitely-generated-groups: AB=", A*B, " BA=", B*A, " A^2=", A^2,
  " ; D_inf with s=-n, t=1-n (matrices [[u,v],[0,1]]): st=", Aff(-1,0)*Aff(-1,1), " ts=", Aff(-1,1)*Aff(-1,0),
  " ; pair maps a=2u, b=u+1: ab=", Aff(2,0)*Aff(1,1), " ba=", Aff(1,1)*Aff(2,0));
# eg-schreier-generators, right cosets, gamma(t,s) = t s (bar ts)^-1, lesson composition
H := AlternatingGroup(3);; T := [(), (1,2)];;
Bar := function(T, H, g) return First(T, t -> LP([g, t^-1]) in H); end;
P("grp.free.eg-schreier-generators: lesson (1 2)(1 2 3) = ", LP([(1,2),(1,2,3)]), "; gamma(t,s) for t in {e,(12)}, s in {(12),(123)}: ",
  List(T, t -> List([(1,2),(1,2,3)], s -> LP([t, s, Bar(T, H, LP([t,s]))^-1]))));
P("  D_inf: gamma(e,t)=ts=", Aff(-1,1)*Aff(-1,0), " gamma(s,t)=st=", Aff(-1,0)*Aff(-1,1));
# LowIndexSubgroupsFpGroup returns conjugacy class representatives: count all subgroups
NSubIndex := function(G, n) return Sum(Filtered(LowIndexSubgroupsFpGroup(G, n), K -> Index(G, K) = n),
  K -> Index(G, Normalizer(G, K))); end;
# eg-cayley-graphs
c6 := function(S) return Dist([0..5], 0, function(x,s) return (x+s) mod 6; end, Concatenation(S, -S)); end;
d1 := c6([1]);; d2 := c6([2,3]);;
P("grp.free.eg-cayley-graphs: C6 S={1} (edges both ways): ", d1, " max ", Maximum(List(d1, p->p[2])), " sum ", Sum(List(d1, p->p[2])));
P("  C6 S={2,3} (edges both ways): ", d2, " max ", Maximum(List(d2, p->p[2])), " sum ", Sum(List(d2, p->p[2])));
d3 := Dist(0, (), function(x,s) return LP([x,s]); end, [(1,2),(2,3)]);;
P("  S3 S={(12),(23)}: ", d3);
d4 := Dist(0, (), function(x,s) return LP([x,s]); end, [(1,2),(1,2,3),(1,3,2)]);;
P("  S3 S={(12),(123)} with inverses: ", d4, "  (lesson (12)(23)(12) = ", LP([(1,2),(2,3),(1,2)]), ")");
S6 := SymmetricGroup(6);; H := Group((1,2),(3,4),(5,6));;
P("grp.free.false-generator-number-monotone: <(12),(123456)> = S6 ", Size(Group((1,2),(1,2,3,4,5,6))) = 720,
  " S6 cyclic ", IsCyclic(S6), " |H|=", Size(H), " d(H)=", DGen(H), " [S6:H]=", Index(S6, H));
P("x.grp.free.finitely-generated-groups.01: d(C_m x C_n), m,n=2..6: ",
  List(Tuples([2..6],2), mn -> [mn, DGen(DirectProduct(CyclicGroup(IsPermGroup,mn[1]), CyclicGroup(IsPermGroup,mn[2]))), Gcd(mn[1],mn[2]) = 1]));
P("  d(C2^n), n=1..4: ", List([1..4], n -> DGen(ElementaryAbelianGroup(IsPermGroup, 2^n))),
  " d(D_n), n=3..7: ", List([3..7], n -> DGen(DihedralGroup(IsPermGroup, 2*n))),
  " d(Q8)=", DGen(QuaternionGroup(IsPermGroup, 8)), " d(S_n), n=3..5: ", List([3..5], n -> DGen(SymmetricGroup(n))),
  " d(A4)=", DGen(AlternatingGroup(4)), " |<(123),(12)(34)>|=", Size(Group((1,2,3),(1,2)(3,4))));
P("x.grp.free.finitely-generated-groups.02: gcd(6,10,15)=", Gcd([6,10,15]), " pair gcds ", [Gcd(6,10),Gcd(6,15),Gcd(10,15)],
  " ; in C6 <2,3>: ", Set(List(Tuples([0..5],2), t -> (2*t[1]+3*t[2]) mod 6)), " |<2>|=3, |<3>|=2");
# Ex6: S4, H = Stab(4), c=(1234), tau=(12), T = {e,c,c^2,c^3}, right cosets H g ; lesson composition
S4 := SymmetricGroup(4);; H := Stabilizer(S4, 4);; c := (1,2,3,4);; tau := (1,2);; T := List([0..3], j -> c^j);;
P("x.grp.free.finitely-generated-groups.06: T is a right transversal (H g = H g' iff g g'^-1 in H, lesson order): ",
  Length(Set(List(T, t -> Set(List(H, h -> LP([h, t])))))) = 4,
  " ; gamma(c^j, c) = ", List(T, t -> LP([t, c, Bar(T, H, LP([t,c]))^-1])),
  " ; gamma(c^j, tau) = ", List(T, t -> LP([t, tau, Bar(T, H, LP([t,tau]))^-1])),
  " ; they generate a group of order ", Size(Group(List(T, t -> LP([t, tau, Bar(T, H, LP([t,tau]))^-1])))), " = |H| ", Size(H));
Z2 := F/[LComm(a,b)];; Dinf := F/[a^2, b^2];;
P("x.grp.free.finitely-generated-groups.09: index-2 subgroups: Z^2 ", NSubIndex(Z2, 2),
  ", D_inf ", NSubIndex(Dinf, 2),
  "; index-3 subgroups of Z^2: ", NSubIndex(Z2, 3));
# Ex11
a8 := (1,2,3,4)(5,6,7,8);; c8 := (1,5)(3,7);; b8 := LP([c8, a8, c8^-1, a8^-1]);;
G := Group(a8, c8);; V := Group(a8^2, b8, c8);;
P("x.grp.free.finitely-generated-groups.11: b = c a c^-1 a^-1 = ", b8, " a^2=", a8^2, " |V|=", Size(V), " d(V)=", DGen(V),
  " |G|=", Size(G), " d(G)=", DGen(G), " bc=", LP([b8,c8]), " a c a^-1 = ", LP([a8, c8, a8^-1]), " IdGroup(G)=", IdGroup(G));
bad := [];;
for n in [1..15] do for k in [1..NrSmallGroups(n)] do
  G := SmallGroup(n, k); dg := DGen(G);
  for H in List(ConjugacyClassesSubgroups(G), Representative) do
    if DGen(H) > dg then Add(bad, [n, k, Size(H)]); fi; od; od; od;
P("  groups of order < 16 with a subgroup H, d(H) > d(G): ", bad,
  " ; groups of order 16 that have one: ",
  Filtered([1..14], k -> ForAny(List(ConjugacyClassesSubgroups(SmallGroup(16,k)), Representative), H -> DGen(H) > DGen(SmallGroup(16,k)))));
x := F.1;; y := F.2;;
P("x.grp.free.finitely-generated-groups.12: y x x^-1 y x y^-2 = ", y*x*x^-1*y*x*y^-2, " ; g1 g1^-1 g2 = ", (y*x*y^-1)*(y*x*y^-1)^-1*(y^2*x*y^-2));
S3 := SymmetricGroup(3);; FF := F/[];;
P("x.grp.free.finitely-generated-groups.14: subgroups of F2 of index exactly n=1..4: ",
  List([1..4], n -> NSubIndex(FF, n)) ,
  " ; transitive pairs in S3: ", Number(Tuples(AsList(S3),2), t -> IsTransitive(Group(t), [1..3])),
  " ; generating pairs ", Number(Tuples(AsList(S3),2), t -> Size(Group(t)) = 6),
  " ; commuting transitive pairs ", Number(Tuples(AsList(S3),2), t -> t[1]*t[2] = t[2]*t[1] and IsTransitive(Group(t), [1..3])));
# theorem: index-n count = #transitive homs F_d -> S_n / (n-1)!, checked for d=2, n=1..4
P("grp.free.finitely-many-subgroups-of-index-n: d=2: transitive pairs in S_n / (n-1)!, n=1..4: ",
  List([1..4], n -> Number(Tuples(AsList(SymmetricGroup(n)),2), t -> IsTransitive(Group(Concatenation(t,[()])), [1..n]))/Factorial(n-1)),
  " bound n (n!)^(d-1): ", List([1..4], n -> n*Factorial(n)));
# Ex15 ball sizes with S u S^-1
Ball := function(gens, one, N, mult) local seen, frontier, nxt, x, s, y, res, k;
  seen := [one]; frontier := [one]; res := [1];
  for k in [1..N] do nxt := [];
    for x in frontier do for s in gens do y := mult(x, s);
      if not y in seen then Add(seen, y); Add(nxt, y); fi; od; od;
    frontier := nxt; Add(res, Length(seen)); od;
  return res; end;
P("x.grp.free.finitely-generated-groups.15: beta(0..4): Z ", Ball([1,-1], 0, 4, \+),
  " Z^2 ", Ball([[1,0],[-1,0],[0,1],[0,-1]], [0,0], 4, \+),
  " D_inf ", Ball([Aff(-1,0), Aff(-1,1)], Aff(1,0), 4, \*),
  " dyadic <2u,u+1> ", Ball([Aff(2,0), Aff(1/2,0), Aff(1,1), Aff(1,-1)], Aff(1,0), 4, \*),
  " F2 ", List([0..4], n -> 2*3^n-1));
P("\n===== 03-reduced-words.md");
# letters: a=1, a^-1=-1, b=2, b^-1=-2 ; words are lists
W := function(l) return Product(List(l, i -> F.(AbsInt(i))^SignInt(i)), One(F)); end;
Show := function(l) return W(l); end;
w := [1,2,-2,-1,1,2];;
P("grp.free.pair-two-orders-of-cancelling: case 1: removal sequences from a b b^-1 a^-1 a b: ", Length(Seqs(w)),
  " ends ", Set(List(Seqs(w), s -> s[Length(s)])));
# string rewriting on words in letters "a","b" (and others): rules as [lhs, rhs] strings
OneStep := function(wd, rules) local res, r, i, L;
  res := [];
  for r in rules do L := Length(r[1]);
    for i in [1..Length(wd)-L+1] do
      if wd{[i..i+L-1]} = r[1] then Add(res, Concatenation(wd{[1..i-1]}, r[2], wd{[i+L..Length(wd)]})); fi;
    od; od; return Set(res); end;
# all words reachable (bounded number of words explored)
Reachable := function(wd, rules, cap) local seen, todo, v, u;
  seen := [wd]; todo := [wd];
  while todo <> [] and Length(seen) < cap do v := Remove(todo, 1);
    for u in OneStep(v, rules) do if not u in seen then Add(seen, u); Add(todo, u); fi; od; od;
  return seen; end;
IrrForms := function(wd, rules) return Filtered(Reachable(wd, rules, 100000), u -> OneStep(u, rules) = []); end;
AllWords := function(alph, n) return Concatenation(List([0..n], k -> List(Tuples(alph, k), t -> Concatenation(t)))); end;
LocConfl := function(wd, rules, cap) local nx, u, v;
  nx := OneStep(wd, rules);
  for u in nx do for v in nx do
    if Intersection(Reachable(u, rules, cap), Reachable(v, rules, cap)) = [] then return [u, v]; fi; od; od;
  return true; end;
R2 := [["ab","a"],["ba","b"]];;
P("  case 2 (ab->a, ba->b): irreducible forms of aba: ", IrrForms("aba", R2));
w := [-1,2,-2,1,1,-2,2];;
P("grp.free.eg-all-removal-sequences: words reachable besides w: ", Length(Reach(w)) - 1,
  " sequences ", Length(Seqs(w)), " ends ", Set(List(Seqs(w), s -> W(s[Length(s)]))), " steps ", Set(List(Seqs(w), s -> Length(s)-1)));
# van der Waerden: sigma_y(r) = y r reduced (r reduced)
Sig := function(y, r) if Length(r) > 0 and r[1] = -y then return r{[2..Length(r)]}; fi; return Concatenation([y], r); end;
SigW := function(w, r) local i; for i in Reversed([1..Length(w)]) do r := Sig(w[i], r); od; return r; end;
w := [2,-1,1,-2,1];;
P("grp.free.eg-van-der-waerden-steps: sigma_w(eps) = ", W(SigW(w, [])), " sigma_w(b) = ", W(SigW(w, [2])),
  " ; intermediate values from eps: ", List([0..4], k -> W(SigW(w{[5-k..5]}, []))), " ; from b: ", List([0..4], k -> W(SigW(w{[5-k..5]}, [2]))));
# reduced words in F2 by length
RedOfLen := function(n, k) return Filtered(Tuples(Concatenation([1..n], -[1..n]), k), t -> Red(t) = t); end;
P("grp.free.eg-tree-on-two-letters: spheres 0..3: ", List([0..3], k -> Length(RedOfLen(2, k))), " ball ", Sum([0..3], k -> Length(RedOfLen(2, k))),
  " ; formula 2n(2n-1)^(k-1) for n=1..3, k=1..4 matches: ", ForAll([1..3], n -> ForAll([1..4], k -> Length(RedOfLen(n,k)) = 2*n*(2*n-1)^(k-1))));
w := [1,2,-2,-2,1];;
P("  walk of a b b^-1 b^-1 a: ", List([0..5], k -> W(Red(w{[1..k]}))));
P("grp.free.eg-systems-without-unique-forms: (ab->a, ba->b) aba -> ", OneStep("aba", R2), " irreducible forms ", IrrForms("aba", R2),
  " ; (ab->ba, ba->ab): irreducible words of length <= 6: ", Filtered(AllWords(["a","b"], 6), u -> OneStep(u, [["ab","ba"],["ba","ab"]]) = []));
Rs := [["ba","ab"]];;
P("grp.free.eg-sorting-system: every word of length <= 7 has one irreducible form, a^m b^n: ",
  ForAll(AllWords(["a","b"], 7), u -> IrrForms(u, Rs) = [Concatenation(List(Filtered(u, x -> x = 'a'), x -> 'a'), List(Filtered(u, x -> x = 'b'), x -> 'b'))]));
RL := [["a","b"],["b","a"],["a","c"],["b","d"]];;
P("grp.free.false-local-confluence-suffices: locally confluent at a, b: ", LocConfl("a", RL, 100), " ", LocConfl("b", RL, 100),
  " ; irreducible forms of a: ", IrrForms("a", RL));
P("grp.free.false-length-of-a-power: (a b a^-1)^2 = ", (a*b*a^-1)^2, " length ", Length((a*b*a^-1)^2),
  " ; lengths of (aba^-1)^n, n=1..5: ", List([1..5], n -> Length((a*b*a^-1)^n)));
P("grp.free.false-length-is-additive: a * a^-1 = ", a*a^-1);
P("grp.free.false-substitution-preserves-reducedness: x y y^-1 is the image of ab: ", Red([1,2,-2]), " (not equal to [1,2,-2])");
P("grp.free.false-junction-rule-for-any-words: rho(a a^-1 b) = ", W(Red([1,-1,2])));
# exercises
P("x.grp.free.reduced-words.01: (a) ", a*b*b^-1*a^-1*b*a, " ; ", b^-1*a^2*b*b^-1*a^-3*b, " ; ", a*b*a^-1*b^-1*b*a*b^-1*a^-1,
  " (b) removal sequences from a a^-1 a b b^-1: ", Length(Seqs([1,-1,1,2,-2])), " ends ", Set(List(Seqs([1,-1,1,2,-2]), s -> W(s[3]))));
P("x.grp.free.reduced-words.02: (a) reduced words of length <= k, n=1..3, k=0..4: ",
  List([1..3], n -> List([0..4], k -> Sum([0..k], j -> Length(RedOfLen(n, j))))),
  " formula ", List([1..3], n -> List([0..4], function(k) if n = 1 then return 2*k+1; fi; return 1 + n*((2*n-1)^k-1)/(n-1); end)) ,
  " (b) words of length 4 over a,b with reduced form eps: ", Number(Tuples([1,-1,2,-2], 4), t -> Red(t) = []));
u := a*b*a^-1*b^-1*a;; v := a^-1*b*a*b^-1*a;;
P("x.grp.free.reduced-words.04: (a) uv = ", u*v, " (b) u^-1 v = ", u^-1*v, " length ", Length(u^-1*v),
  " ; u v^-1 = ", u*v^-1, " length ", Length(u*v^-1), " (c) w^n, n=1..5: ", List([1..5], n -> (a*b*a*b^-1*a^-1)^n),
  " lengths ", List([1..5], n -> Length((a*b*a*b^-1*a^-1)^n)));
P("x.grp.free.reduced-words.05: (e) a b a^-1 b^-1 = ", a*b*a^-1*b^-1, " exponent sums ", ExponentSums(a*b*a^-1*b^-1),
  " (f) u=ab, v=a^-1: |uv| = ", Length(a*b*a^-1), " |vu| = ", Length(a^-1*a*b),
  " ; sweep (b): rho(w^-1)=rho(w)^-1 for all words of length <= 6: ",
  ForAll(Concatenation(List([0..6], k -> Tuples([1,-1,2,-2], k))), t -> Red(-Reversed(t)) = -Reversed(Red(t))),
  " ; sweep (c): reduced u,v with rho(uv)=eps implies v=u^-1, lengths <= 3: ",
  ForAll(Concatenation(List([0..3], k -> RedOfLen(2,k))), x -> ForAll(Concatenation(List([0..3], k -> RedOfLen(2,k))), y ->
    Red(Concatenation(x,y)) <> [] or y = -Reversed(x))));
RW := Concatenation(List([0..4], k -> RedOfLen(2, k)));;
P("x.grp.free.reduced-words.06: (a) rho(aba . a^-1b^-1a^-1b) = ", W(Red([1,2,1,-1,-2,-1,2])),
  " ; (b) pairs of reduced words of length 3 with |rho(uv)|=3: ",
  Number(Tuples(RedOfLen(2,3),2), t -> Length(Red(Concatenation(t[1],t[2]))) = 3),
  " ; (c) non-empty reduced u, length <= 4 (all 2 letters) or <= 3 (3 letters), with |rho(u^2)| <= |u|: ",
  Number(Concatenation(Concatenation(List([1..4], k -> RedOfLen(2,k))), Concatenation(List([1..3], k -> RedOfLen(3,k)))), x -> Length(Red(Concatenation(x,x))) <= Length(x)));
P("x.grp.free.reduced-words.09: line C: one-step rewrites of a a^-1 b b^-1: ", List(Steps([1,-1,2,-2]), W));
R10 := [[["ab","ba"]], [["aa","b"],["bb","a"]], [["ab","ba"],["ba","ab"]], [["aba","b"]]];;
for k in [1,2,4] do
  P("x.grp.free.reduced-words.10: system ", ["(i)","(ii)","(iii)","(iv)"][k],
    ": words of length <= 6 with more than one irreducible form: ",
    Number(AllWords(["a","b"], 6), u -> Length(IrrForms(u, R10[k])) > 1),
    " ; first non-locally-confluent word: ", First(AllWords(["a","b"], 6), u -> LocConfl(u, R10[k], 100000) <> true),
    " ; irreducible words of length <= 4: ", Filtered(AllWords(["a","b"], 4), u -> OneStep(u, R10[k]) = []));
od;
P("x.grp.free.reduced-words.10: system (iii): ab -> ", OneStep("ab", R10[3]), " -> ", OneStep("ba", R10[3]),
  " ; locally confluent on words of length <= 6: ", ForAll(AllWords(["a","b"], 6), u -> LocConfl(u, R10[3], 100000) = true),
  " ; irreducible words of length <= 4: ", Filtered(AllWords(["a","b"], 4), u -> OneStep(u, R10[3]) = []),
  " ; (ii) aaa -> ", OneStep("aaa", R10[2]), " (iv) ababa -> ", OneStep("ababa", R10[4]));
P("x.grp.free.reduced-words.13: rho(aba . a^-1ba) = ", a*b*a*a^-1*b*a);
S3a := (1,2);; S3b := (1,2,3);;
P("x.grp.free.reduced-words.14: in S3 (lesson composition) a b a^-1 -> ", LP([S3a, S3b, S3a^-1]), " a b a^-1 b^-1 -> ", LP([S3a, S3b, S3a^-1, S3b^-1]));
A2 := [[1,2],[0,1]];; B2 := [[1,0],[2,1]];; A1 := [[1,1],[0,1]];; B1 := [[1,0],[1,1]];;
P("x.grp.free.reduced-words.16: A^k for k=-2..2: ", List([-2..2], k -> A2^k), " B^k: ", List([-2..2], k -> B2^k),
  " ; (e) A1 B1^-1 A1 = ", A1*B1^-1*A1, " fourth power ", (A1*B1^-1*A1)^4, " A1 (1,-2) = ", A1*[1,-2],
  " ; (a b^-1 a)^4 as letters (1=a,2=b) ", LetterRepAssocWord((a*b^-1*a)^4),
  " ; (c) non-empty reduced words of length <= 6 with value I: ", Number(Concatenation(List([1..6], k -> RedOfLen(2,k))),
    t -> Product(List(t, i -> [A2,B2][AbsInt(i)]^SignInt(i))) = [[1,0],[0,1]]));
R17 := [["ab",""]];;
cls := function(m, n) return Concatenation(List([1..m], i -> 'b'), List([1..n], i -> 'a')); end;;
P("x.grp.free.reduced-words.17: (a) unique irreducible forms, words of length <= 7: ", ForAll(AllWords(["a","b"], 7), u -> Length(IrrForms(u, R17)) = 1),
  " ; (c) product formula for m,n,p,q <= 3: ", ForAll(Tuples([0..3], 4), t ->
     IrrForms(Concatenation(cls(t[1],t[2]), cls(t[3],t[4])), R17) = [cls(t[1]+t[3]-Minimum(t[2],t[3]), t[2]+t[4]-Minimum(t[2],t[3]))]),
  " ; idempotents among b^m a^n, m,n <= 4: ", Filtered(Tuples([0..4],2), t -> IrrForms(Concatenation(cls(t[1],t[2]),cls(t[1],t[2])), R17) = [cls(t[1],t[2])]),
  " ; (e) with ba -> eps too, irreducible forms unique, length <= 7: ", ForAll(AllWords(["a","b"], 7), u -> Length(IrrForms(u, [["ab",""],["ba",""]])) = 1));
P("\n===== 04-free-group.md");
S3 := SymmetricGroup(3);; S3el := AsList(S3);;
P("grp.free.pair-maps-out-of-z-and-z-squared: commuting pairs in S3: ", Number(Tuples(S3el,2), t -> t[1]*t[2] = t[2]*t[1]),
  " ; lesson (12)(123) = ", LP([(1,2),(1,2,3)]), " (123)(12) = ", LP([(1,2,3),(1,2)]), " ; |Hom(Z,S3)| = ", Size(S3),
  " ; |Hom(Z^2,S3)| = ", NHom(F/[LComm(a,b)], S3), " ; |Hom(F2,S3)| = ", NHom(F/[], S3));
u := a*b*a^-1;; v := a*b^-1*a^2;;
fS3 := w -> MappedWord(w, [a,b], [(1,2),(1,2,3)]);;          # GAP order
fL := w -> LP(List(LetterRepAssocWord(w), i -> [(1,2),(1,2,3)][AbsInt(i)]^SignInt(i)));  # lesson order
P("grp.free.eg-computing-in-f2: uv=", u*v, " vu=", v*u, " |vu|=", Length(v*u), " u^-1=", u^-1, " v^-1=", v^-1, " u^2=", u^2,
  " ; f (lesson composition): f(u)=", fL(u), " f(v)=", fL(v), " f(u)f(v)=", LP([fL(u), fL(v)]), " f(uv)=", fL(u*v),
  " f(aba^-1b^-1)=", fL(a*b*a^-1*b^-1));
P("grp.free.eg-homs-from-f2-counted: F2 -> C2: ", NHom(F/[], CyclicGroup(IsPermGroup,2)), " onto ", NEpi(F/[], CyclicGroup(IsPermGroup,2)),
  " ; F2 -> S3: ", NHom(F/[], S3), " onto ", NEpi(F/[], S3));
# free bases: substitute into all non-empty reduced words in s,t of length <= 6, look for value e
NoRel := function(imgs, maxlen) local k;
  return ForAll([1..maxlen], k -> ForAll(RedOfLen(Length(imgs), k), t ->
     not IsOne(Product(List(t, i -> imgs[AbsInt(i)]^SignInt(i)))))); end;
P("grp.free.eg-free-subgroups-of-f2: no relation of length <= 7 among a^2, b^2: ", NoRel([a^2,b^2], 7),
  " ; among ab, ba: ", NoRel([a*b,b*a], 7), " ; value length = 2 x word length for ab, ba (length <= 5): ",
  ForAll([1..5], k -> ForAll(RedOfLen(2,k), t -> Length(Product(List(t, i -> [a*b,b*a][AbsInt(i)]^SignInt(i)))) = 2*k)));
P("grp.free.false-generating-set-of-free-group-is-a-basis: (a^2)^3 (a^3)^-2 = ", (a^2)^3*(a^3)^-2, " a = a^3 (a^2)^-1: ", a = a^3*a^-2);
P("grp.free.false-z-squared-is-free: (12)(123) = ", LP([(1,2),(1,2,3)]), " (123)(12) = ", LP([(1,2,3),(1,2)]));
P("grp.free.false-three-elements-rank-three: a b (ab)^-1 = ", a*b*(a*b)^-1);
G := DirectProduct(CyclicGroup(IsPermGroup, 2), CyclicGroup(IsPermGroup,2));;
P("grp.free.false-free-on-image-of-a-non-injective-map: homs C2 -> C2 (stand-in for Z x C2 -> C2 with (1,0) -> 0): ",
  NHom(F/[a^2, b], CyclicGroup(IsPermGroup, 2)), " (2 maps, so not unique)");
P("x.grp.free.free-group.01: u=a^2b^-1, v=ba^-1b: uv=", a^2*b^-1*b*a^-1*b, " vu=", b*a^-1*b*a^2*b^-1, " u^-1=", (a^2*b^-1)^-1,
  " v^-1=", (b*a^-1*b)^-1, " uvu^-1=", (a^2*b^-1)*(b*a^-1*b)*(a^2*b^-1)^-1, " v^2=", (b*a^-1*b)^2);
ws := [b*a*b^-1, (a*b)^3, a*b*a^-1*b^-1, (a*b)^2*(b*a)^-2];;
P("x.grp.free.free-group.02: f (lesson composition): ", List(ws, fL), " ; g: ", List(ws, w -> ExponentSums(w)*[2,-3]),
  " ; f(ab)=", fL(a*b), " f(ba)=", fL(b*a), " ; w4 = ", ws[4]);
P("x.grp.free.free-group.03: (a) F3->C2 ", [2^3, NEpi(FreeGroup(3)/[], CyclicGroup(IsPermGroup,2))],
  " (b) F2->C3 ", [NHom(F/[], CyclicGroup(IsPermGroup,3)), NEpi(F/[], CyclicGroup(IsPermGroup,3))],
  " (c) F2->V4 ", [NHom(F/[], ElementaryAbelianGroup(IsPermGroup,4)), NEpi(F/[], ElementaryAbelianGroup(IsPermGroup,4))],
  " (d) F3->S3 ", [NHom(FreeGroup(3)/[], S3), NEpi(FreeGroup(3)/[], S3)]);
P("x.grp.free.free-group.04: (a) a^2 <> b ", a^2 <> b, " (b) aba^-1 <> b ", a*b*a^-1 <> b, " f(aba^-1) = ", fL(a*b*a^-1),
  " (c) a^2 b^2 = b^2 a^2 ? ", a^2*b^2 = b^2*a^2);
g := [(1,2), 1];; h := [(1,2,3), 1];;   # S3 x Z, lesson composition in the first coordinate
Pm := function(x, y) return [LP([x[1], y[1]]), x[2]+y[2]]; end;;
Iv := x -> [x[1]^-1, -x[2]];;
gp := (1,2)*(4,5,6,7,8);; hp := (1,2,3)*(4,5,6,7,8);;   # images in S3 x C5
P("x.grp.free.free-group.07: g^-1 h = ", Pm(Iv(g), h), " h g^-1 = ", Pm(h, Iv(g)), " ; g^2 = ", Pm(g,g),
  " ; images in S3 x C5: |<g,h>| = ", Size(Group(gp, hp)), " (= 30), g^2 central ", ForAll([gp,hp], x -> x*gp^2 = gp^2*x));
# Ex8 witness u=ab, v=b^-1, w=a^-1
P("x.grp.free.free-group.08: (u*v)*w = ", (a*b*b^-1)*a^-1, " ; u1 m w1 = a a^-1 (not reduced)");
P("x.grp.free.free-group.11: (aba^-1)^n, n=1..5: ", List([1..5], n -> (a*b*a^-1)^n),
  " ; (ab)^n is the n-fold concatenation, lengths ", List([1..5], n -> Length((a*b)^n)));
P("x.grp.free.free-group.12: (a) (aba^-1)(ab^-1a^-1) = ", (a*b*a^-1)*(a*b^-1*a^-1), " (b) f(a^2) = ", fL(a^2), " f(a) <> f(b): ", fL(a) <> fL(b));
s1 := a^2;; t1 := b;; p1 := a*b^2;;
P("x.grp.free.free-group.15: (a) no relation of length <= 7 among a, bab^-1: ", NoRel([a, b*a*b^-1], 7),
  " (b) s^-1 p t^-2 p t^-2 = ", s1^-1*p1*t1^-2*p1*t1^-2, " (c) p p q^-1 = ", (a*b*a^-1)^2*(a*b^2*a^-1)^-1);
# Ex17: search g among reduced words of length <= 6
cand := Concatenation(List([0..6], k -> List(RedOfLen(2, k), W)));;
P("x.grp.free.free-group.17: words of length <= 6 with (a) ga=ag: ", Filtered(cand, g -> g*a = a*g),
  " (b) ga=bg: ", Filtered(cand, g -> g*a = b*g), " (c) gb=bg and ga^2=a^2g: ", Filtered(cand, g -> g*b = b*g and g*a^2 = a^2*g));
P("  exact words: v^2 = b a^-1 b^2 a^-1 b ? ", (b*a^-1*b)^2 = b*a^-1*b^2*a^-1*b, " ; w4 = a b a b a^-1 b^-1 a^-1 b^-1 ? ",
  (a*b)^2*(b*a)^-2 = a*b*a*b*a^-1*b^-1*a^-1*b^-1, " ; letters of w4: ", LetterRepAssocWord((a*b)^2*(b*a)^-2));
P("\n===== 05-cyclic-reduction.md");
LW := w -> LetterRepAssocWord(w);;
FromL := l -> W(l);;
# cyclic reduction: w = u c u^-1 reduced, c cyclically reduced
CycRed := function(w) local l, k;
  l := LW(w); k := 0;
  while Length(l) - 2*k >= 2 and l[k+1] = -l[Length(l)-k] do k := k + 1; od;
  return [FromL(l{[1..k]}), FromL(l{[k+1..Length(l)-k]})]; end;
Rots := function(w) local l; l := LW(w);
  return Set(List([0..Length(l)-1], i -> FromL(Concatenation(l{[i+1..Length(l)]}, l{[1..i]})))); end;
IsConjF := function(x, y) local cx, cy; cx := CycRed(x)[2]; cy := CycRed(y)[2];
  return Length(cx) = Length(cy) and cy in Rots(cx); end;
# primitive root of a cyclically reduced word: shortest prefix t with c = t^m
PrimRoot := function(c) local l, d; l := LW(c);
  if l = [] then return [c, 1]; fi;
  for d in DivisorsInt(Length(l)) do
    if Concatenation(List([1..Length(l)/d], i -> l{[1..d]})) = l then return [FromL(l{[1..d]}), Length(l)/d]; fi; od; end;
FRoot := function(w) local uc, pr; uc := CycRed(w); pr := PrimRoot(uc[2]);
  return [uc[1]*pr[1]*uc[1]^-1, pr[2]]; end;
# all elements of F2 of length <= n
Ball2 := function(n) return Concatenation(List([0..n], k -> List(RedOfLen(2, k), W))); end;
B6 := Ball2(6);;
P("grp.free.pair-commuting-pairs-in-z2-and-f2: a^2 a^3 = a^3 a^2: ", a^2*a^3 = a^3*a^2, " ; abab.ab = ab.abab: ", (a*b)^2*(a*b) = (a*b)*(a*b)^2,
  " ; (ba^2b^-1)(ba^-5b^-1) = ", (b*a^2*b^-1)*(b*a^-5*b^-1), " both orders equal ", (b*a^2*b^-1)*(b*a^-5*b^-1) = (b*a^-5*b^-1)*(b*a^2*b^-1),
  " ; (bab^-1)^2 = ", (b*a*b^-1)^2 = b*a^2*b^-1, " (bab^-1)^-5 = ", (b*a*b^-1)^-5 = b*a^-5*b^-1,
  " ; (2,0),(0,3) multiples of one (x,y), |x|,|y| <= 6: ", Filtered(Cartesian([-6..6],[-6..6]), xy -> ForAny([-6..6], k -> k*xy = [2,0]) and ForAny([-6..6], m -> m*xy = [0,3])));
P("grp.free.eg-cyclic-reduction: ", List([a*b*a*b^-1*a^-1, a^-1*b*a*b*a, a*b*a^-1*b^-1], CycRed),
  " ; (abab^-1a^-1)^n lengths n=1..5: ", List([1..5], n -> Length((a*b*a*b^-1*a^-1)^n)));
P("grp.free.eg-deciding-conjugacy: aba^-1b ~ b^2: ", IsConjF(a*b*a^-1*b, b^2), " exponent sums ", ExponentSums(a*b*a^-1*b), ExponentSums(b^2),
  " ; a^2b ~ aba: ", IsConjF(a^2*b, a*b*a), " (ab)(aab)(ab)^-1 = ", (a*b)*(a^2*b)*(a*b)^-1, " rotations of aab ", Rots(a^2*b),
  " ; ab ~ ab^-1: ", IsConjF(a*b, a*b^-1));
P("grp.free.eg-centralisers: root of abab ", FRoot(a*b*a*b), " ; root of ba^6b^-1 ", FRoot(b*a^6*b^-1),
  " ; centraliser of abab in ball of radius 6: ", Filtered(B6, g -> g*(a*b)^2 = (a*b)^2*g),
  " ; centraliser of ba^6b^-1, radius 6: ", Filtered(B6, g -> g*b*a^6*b^-1 = b*a^6*b^-1*g));
P("grp.free.eg-solving-equations: x^2 = abab, |x| <= 6: ", Filtered(B6, x -> x^2 = (a*b)^2), " ; x^3 = a^6: ", Filtered(B6, x -> x^3 = a^6),
  " ; x a x^-1 = b: ", Filtered(B6, x -> x*a*x^-1 = b));
P("grp.free.eg-axes-in-the-tree: b^-1(ab)b = ", b^-1*a*b*b, " length ", Length(b^-1*a*b*b), " ; a(ab)a^-1 = ", a*a*b*a^-1, " length ", Length(a*a*b*a^-1),
  " ; b(ab)b^-1 = ", b*a*b*b^-1, " ; |bab^-1| = ", Length(b*a*b^-1), " ; (ba^i)^-1 bab^-1 (ba^i) = a for i=-3..3: ",
  ForAll([-3..3], i -> (b*a^i)^-1*(b*a*b^-1)*(b*a^i) = a),
  " ; vertices g with |g^-1 (bab^-1) g| = 1, |g| <= 6: ", Filtered(B6, g -> Length(g^-1*b*a*b^-1*g) = 1));
# Klein bottle group: 3x3 matrices on (x,y,1); lesson composition = matrix product
al := [[1,0,0],[0,1,1],[0,0,1]];; be := [[1,0,1],[0,-1,0],[0,0,1]];;
P("grp.free.eg-z2-and-klein-bottle-group: beta alpha beta^-1 = alpha^-1 ", be*al*be^-1 = al^-1, " beta^2 = ", be^2,
  " beta^2 commutes with alpha, beta: ", be^2*al = al*be^2, " ", be^2*be = be*be^2, " alpha beta = ", al*be, " beta alpha = ", be*al,
  " ; values of words of length <= 6 other than I with a power I (exponent <= 6): ",
  Number(Set(List(Concatenation(List([1..6], k -> RedOfLen(2,k))), t -> Product(List(t, i -> [al,be][AbsInt(i)]^SignInt(i))))),
    m -> m <> IdentityMat(3) and ForAny([1..6], N -> m^N = IdentityMat(3))));
P("grp.free.false-cyclically-reduced-conjugates-are-equal: a^-1 (ab) a = ", a^-1*a*b*a);
P("grp.free.false-conjugates-have-equal-length: lengths ", Length(a), " ", Length(b*a*b^-1));
fm := Aff(1,1);; hm := Aff(2,0);;
P("grp.free.false-torsion-free-two-generator-is-free: (h^-k f h^k)^(2^k) = f for k=0..5: ", ForAll([0..5], k -> (hm^-k*fm*hm^k)^(2^k) = fm),
  " ; fh = ", fm*hm, " hf = ", hm*fm);
P("grp.free.false-proper-power-seen-in-the-reduced-word: (aba^-1)^2 = ", (a*b*a^-1)^2, " root of abba^-1: ", FRoot(a*b*b*a^-1));
P("grp.free.false-roots-unique-in-torsion-free-groups: (beta alpha)^2 = beta^2 ", (be*al)^2 = be^2, " beta alpha <> beta ", be*al <> be);
P("x.grp.free.cyclic-reduction.01: ", List([a*b^-1*a*b*a^-1, b*a^2*b*a^-1*b^-1, a*b*a^-1*b^-1, a*b*b^-1*a*b*a^-1*a^-1], CycRed));
P("x.grp.free.cyclic-reduction.02: (a) ", IsConjF(b^-1*a^2, a^2*b^-1), " g=a^2 works ", a^2*(b^-1*a^2)*a^-2 = a^2*b^-1,
  " (b) ", IsConjF(b*a*b^-1*a^-1, a*b*a^-1*b^-1), " (c) ", IsConjF(a^2*b^2, b^-1*a*b^2*a*b), " g=b^-1ab^2 works ",
  (b^-1*a*b^2)*(a^2*b^2)*(b^-1*a*b^2)^-1 = b^-1*a*b^2*a*b, " (d) ", IsConjF(b^2, a*b*a^-1*b));
CR := k -> Filtered(RedOfLen(2,k), t -> t[1] <> -t[k]);;
P("x.grp.free.cyclic-reduction.03: cyclically reduced words of length 2: ", Length(CR(2)), " classes ", Length(Set(List(CR(2), t -> Rots(W(t))))),
  " ; length 3: ", Length(CR(3)), " classes ", Length(Set(List(CR(3), t -> Rots(W(t))))));
P("x.grp.free.cyclic-reduction.04: (a) |a|, |bab^-1| = ", [1,3], " (b) x^k = aba^-1b^-1, k >= 2, |x| <= 6: ",
  Filtered(B6, x -> ForAny([2..4], k -> x^k = a*b*a^-1*b^-1)), " (d) a^2, a^3 commute ", a^2*a^3 = a^3*a^2);
P("x.grp.free.cyclic-reduction.05: roots ", List([(a*b*a^-1*b^-1)^2, a^-1*b*a*b*a*b*a^2, b*a^2*b*a^2*b^-1], FRoot),
  " ; (a^-1ba^2)^3 = ", (a^-1*b*a^2)^3, " ; brute force: the k in 2..6 with an x of length <= 6, x^k = w: ",
  List([(a*b*a^-1*b^-1)^2, a^-1*b*a*b*a*b*a^2, b*a^2*b*a^2*b^-1], w -> Filtered([2..6], k -> ForAny(B6, x -> x^k = w))));
P("x.grp.free.cyclic-reduction.06: |x| <= 6: (a) ", Filtered(B6, x -> x^2 = a*b^2*a*b^2), " (b) ", Filtered(B6, x -> x^2 = a*b*a^-1*b^-1),
  " (c) ", Filtered(B6, x -> x^4 = b*a^8*b^-1), " (d) ", Filtered(B6, x -> x*b^2 = b^2*x and x*a*b = a*b*x));
P("x.grp.free.cyclic-reduction.07: g with g a^2b g^-1 = aba, |g| <= 6: ", Filtered(B6, g -> g*a^2*b*g^-1 = a*b*a),
  " ; (aba)^k ab, k=-3..2: ", List([-3..2], k -> (a*b*a)^k*a*b), " lengths ", List([-3..2], k -> Length((a*b*a)^k*a*b)));
P("x.grp.free.cyclic-reduction.11: number of rotations (cyclically reduced conjugates) of a^6, (ab)^3, (aab)^2, a^5b: ",
  List([a^6, (a*b)^3, (a^2*b)^2, a^5*b], w -> Length(Rots(w))), " ; values over all cyclically reduced words of length 6: ",
  Set(List(CR(6), t -> Length(Rots(W(t))))));
P("x.grp.free.cyclic-reduction.12: (c) lesson (12)(13) = ", LP([(1,2),(1,3)]), " (13)(12) = ", LP([(1,3),(1,2)]));
P("x.grp.free.cyclic-reduction.17: (c) h f h^-1 = f^2 ", hm*fm*hm^-1 = fm^2, " ; (a) sweep: g of length 1..6 conjugate to g^2, g^3 or g^-1: ",
  Number(Filtered(B6, g -> not IsOne(g)), g -> IsConjF(g, g^2) or IsConjF(g, g^3) or IsConjF(g, g^-1)));
# Ex18 sweep
F2el := k -> Concatenation(List([1..k], j -> List(RedOfLen(2, j), W)));;
Us := F2el(3);; Vs := F2el(2);; Rw := Concatenation(List([1..4], k -> RedOfLen(2,k)));;
bad := 0;; cntp := 0;;
for u in Us do for v in Vs do if u*v <> v*u then cntp := cntp + 1;
  if ForAny(Rw, t -> IsOne(Product(List(t, i -> [u,v][AbsInt(i)]^SignInt(i))))) then bad := bad + 1; fi; fi; od; od;
P("x.grp.free.cyclic-reduction.18: non-commuting pairs (|u|<=3, |v|<=2): ", cntp, " ; of them satisfying a reduced word of length <= 4: ", bad,
  " ; Klein bottle: s t s^-1 t with s=beta, t=alpha: ", be*al*be^-1*al = IdentityMat(3));
P("\n===== 06-rank.md");
C2 := CyclicGroup(IsPermGroup, 2);; C3 := CyclicGroup(IsPermGroup, 3);; C4 := CyclicGroup(IsPermGroup, 4);;
V4 := ElementaryAbelianGroup(IsPermGroup, 4);; F1 := FreeGroup(1)/[];; FF2 := F/[];; FF3 := FreeGroup(3)/[];;
P("grp.free.pair-free-groups-and-vector-spaces: Hom(F1,C2), Hom(F2,C2), Hom(F1,C3), Hom(F2,C3) = ",
  [NHom(F1,C2), NHom(FF2,C2), NHom(F1,C3), NHom(FF2,C3)]);
NNormQ := function(G, Q) return NEpi(G, Q) / Size(AutomorphismGroup(Q)); end;
P("grp.free.normal-subgroups-by-quotient: normal subgroups of F2 with quotient C2, C3, S3 (Epi/|Aut|): ",
  [NNormQ(FF2, C2), NNormQ(FF2, C3), NNormQ(FF2, S3)], " ; by GQuotients (kernels up to Aut(Q)): ",
  List([C2, C3, S3], Q -> Length(GQuotients(FF2, Q))));
# eg-homs-from-f2-to-s3: generating pairs by kind
kind := x -> Order(x);;
P("grp.free.eg-homs-from-f2-to-s3: generating pairs by (order, order): ",
  Collected(List(Filtered(Tuples(S3el,2), t -> Size(Group(t)) = 6), t -> List(t, Order))),
  " ; Aut(S3) orbits of generating pairs: ", Collected(List(Orbits(AutomorphismGroup(S3), Filtered(Tuples(S3el,2), t -> Size(Group(t)) = 6), OnTuples), o -> [Length(o), List(o[1], Order)])));
N1 := Kernel(GroupHomomorphismByImages(FF2, S3, GeneratorsOfGroup(FF2), [(1,2),(2,3)]));;
N2 := Kernel(GroupHomomorphismByImages(FF2, S3, GeneratorsOfGroup(FF2), [(1,2),(1,2,3)]));;
N3 := Kernel(GroupHomomorphismByImages(FF2, S3, GeneratorsOfGroup(FF2), [(1,2,3),(1,2)]));;
P("  a^2 in N1,N2,N3: ", List([N1,N2,N3], N -> FF2.1^2 in N), " b^2 in N1,N2,N3: ", List([N1,N2,N3], N -> FF2.2^2 in N),
  " ; N1,N2,N3 distinct ", (N1 <> N2 and N1 <> N3 and N2 <> N3));
P("grp.free.eg-index-two-subgroups-of-f2: ", NSubIndex(FF2, 2), " ; a, b, ab lie in K_(1,0), K_(0,1), K_(1,1): ",
  List([FF2.1, FF2.2, FF2.1*FF2.2], w -> List([[1,0],[0,1],[1,1]], v -> (ExponentSums(UnderlyingElement(w))*v) mod 2 = 0)));
P("grp.free.eg-generator-numbers: d(C2^3)=", DGen(ElementaryAbelianGroup(IsPermGroup,8)), " d(S4)=", DGen(SymmetricGroup(4)),
  " d(Q8)=", DGen(QuaternionGroup(IsPermGroup,8)), " |<(12),(1234)>|=", Size(Group((1,2),(1,2,3,4))));
ZC3 := F/[b^3, LComm(a,b)];;
P("grp.free.eg-counting-to-c2-does-not-separate: Z x C3: Hom to C2 ", NHom(ZC3, C2), ", to C3 ", NHom(ZC3, C3), " ; Z: ", NHom(F1, C2), ", ", NHom(F1, C3));
al := (1,2,3,4)(5,6,7,8);; ga := (1,5)(3,7);; G16 := Group(al, ga);;
fG := GroupHomomorphismByImages(FF2, G16, GeneratorsOfGroup(FF2), [al, ga]);;
H := Kernel(GroupHomomorphismByImages(FF2, C2, GeneratorsOfGroup(FF2), [C2.1, ()]));;
P("grp.free.false-subgroup-rank-at-most-ambient-rank: |f(H)| = ", Size(Image(fG, H)), " d(f(H)) = ", DGen(Image(fG, H)),
  " ; [F2:H] = ", Index(FF2, H), " AbelianInvariants(H) = ", AbelianInvariants(H),
  " ; images gamma, alpha^2, alpha gamma alpha^-1 (lesson order): ", [ga, al^2, LP([al, ga, al^-1])],
  " products: gamma alpha^2 = ", LP([ga, al^2]), ", gamma.(alpha gamma alpha^-1) = ", LP([ga, LP([al,ga,al^-1])]),
  ", alpha^2.(alpha gamma alpha^-1) = ", LP([al^2, LP([al,ga,al^-1])]),
  " ; they generate a group of order ", Size(Group(ga, al^2, LP([al,ga,al^-1]))),
  " ; b, a^2, aba^-1 in H: ", List([FF2.2, FF2.1^2, FF2.1*FF2.2*FF2.1^-1], w -> w in H),
  " ; they generate H: ", Index(FF2, Subgroup(FF2, [FF2.2, FF2.1^2, FF2.1*FF2.2*FF2.1^-1])) = 2);
P("grp.free.false-epimorphisms-count-normal-subgroups: Epi(F2,C3) = ", NEpi(FF2, C3), " normal subgroups with quotient C3: ",
  Number(LowIndexSubgroupsFpGroup(FF2, 3), K -> Index(FF2, K) = 3 and IsNormal(FF2, K)));
P("x.grp.free.rank.01: [Hom F2, Epi F2, Hom F3, Epi F3] for C2, C4, V4: ",
  List([C2, C4, V4], Q -> [NHom(FF2,Q), NEpi(FF2,Q), NHom(FF3,Q), NEpi(FF3,Q)]));
P("x.grp.free.rank.02: P(pair generates) for S3, V4, C4: ", List([S3, V4, C4], Q -> NEpi(FF2,Q)/Size(Q)^2));
P("x.grp.free.rank.04: (b) <(12),(12..n)> = S_n for n=2..7: ", List([2..7], n -> Size(Group((1,2), CycleFromList([1..n]))) = Factorial(n)),
  " (d) no relation of length <= 5 among a, bab^-1, b^2ab^-2: ", NoRel([a, b*a*b^-1, b^2*a*b^-2], 5),
  " (f) F2 onto C2^3: ", NEpi(FF2, ElementaryAbelianGroup(IsPermGroup, 8)));
P("x.grp.free.rank.05: [Epi(F2,G), |Aut G|, Epi/|Aut|] for D4, Q8, A4: ",
  List([DihedralGroup(IsPermGroup,8), QuaternionGroup(IsPermGroup,8), AlternatingGroup(4)], Q ->
    [NEpi(FF2,Q), Size(AutomorphismGroup(Q)), NEpi(FF2,Q)/Size(AutomorphismGroup(Q))]),
  " ; by GQuotients: ", List([DihedralGroup(IsPermGroup,8), QuaternionGroup(IsPermGroup,8), AlternatingGroup(4)], Q -> Length(GQuotients(FF2, Q))));
P("x.grp.free.rank.06: (a) index-2 subgroups of F_n, n=1..3: ", List([1..3], n -> NSubIndex(FreeGroup(n)/[], 2)),
  " (b) normal index-p subgroups of F_n (p=2,3,5; n=1,2,3) vs (p^n-1)/(p-1): ",
  List([2,3,5], p -> List([1..3], n -> [NEpi(FreeGroup(n)/[], CyclicGroup(IsPermGroup,p))/(p-1), (p^n-1)/(p-1)])),
  " (c) index-3 subgroups of F2: ", NSubIndex(FF2, 3), " normal: ", Number(LowIndexSubgroupsFpGroup(FF2, 3), K -> Index(FF2, K) = 3 and IsNormal(FF2, K)));
P("x.grp.free.rank.08: (a) theta_n o theta_-n = id on a,b, n=-3..3: ", ForAll([-3..3], n ->
    List([a, a^n*b], w -> MappedWord(w, [a,b], [a, a^-n*b])) = [a, b]),
  " (b) s^(n+1) t^-n with s=x^n, t=x^(n+1), n=1..4: ", List([1..4], n -> (a^n)^(n+1)*(a^(n+1))^-n));
P("x.grp.free.rank.09: (a) no b-exponent-odd image, and phi injective on words of length <= 6: ",
  ForAll(Concatenation(List([1..6], k -> RedOfLen(2,k))), t -> not IsOne(MappedWord(W(t), [a,b], [a, b^2]))),
  " (b) f(x0^-1 x1) with x1 -> x0: ", a^-1*a);
P("x.grp.free.rank.12: (d) index-2 and index-3 subgroups of Z^2: ", NSubIndex(Z2, 2), " ", NSubIndex(Z2, 3),
  " ; (c) d(<(12),(34),(56)>) = ", DGen(Group((1,2),(3,4),(5,6))));
Mat := function(imgs) return List([1,2], i -> List(imgs, w -> ExponentSums(w)[i] mod 2)); end;
Ma := Mat([a*b, b]);; Mb := Mat([b, a]);; Mg := Mat([a, a*b*a^-1]);;
P("x.grp.free.rank.14: (b) M(alpha) = ", Ma, " M(beta) = ", Mb, " M(gamma) = ", Mg,
  " ; alpha' alpha = id: ", List([a*b, b], w -> MappedWord(w, [a,b], [a*b^-1, b])) = [a,b],
  " ; (c) products over GF(2): ", List([IdentityMat(2), Ma, Mb, Ma*Mb, (Ma*Mb)^2, Mb*Ma*Mb], m -> m mod 2),
  " distinct: ", Length(Set(List([IdentityMat(2), Ma, Mb, Ma*Mb, (Ma*Mb)^2, Mb*Ma*Mb], m -> m mod 2))),
  " |GL(2,2)| = ", Size(GL(2,2)), " ; (d) exponent sums of a^2b^2 mod 2: ", ExponentSums(a^2*b^2) mod 2);
J := n -> Number(Tuples([0..n-1],2), t -> Gcd(t[1], t[2], n) = 1);;
P("x.grp.free.rank.16: (a) J(n), n=1..12: ", List([1..12], J), " formula n^2 prod(1-1/p^2): ",
  List([1..12], n -> n^2*Product(PrimeDivisors(n), p -> 1 - 1/p^2))  ,
  " (b) J/phi for n=2,3,4,6: ", List([2,3,4,6], n -> J(n)/Phi(n)));
S33 := DirectProduct(S3, S3);; e1 := Embedding(S33, 1);; e2 := Embedding(S33, 2);;
gg := Image(e1, (1,2))*Image(e2, (1,2,3));; hh := Image(e1, (1,2,3))*Image(e2, (1,2));;
P("  (c) |<g,h>| in S3 x S3 = ", Size(Group(gg, hh)), " ; g^3 = ((12),e) ", gg^3 = Image(e1,(1,2)), " h^2 = ((132),e) ", hh^2 = Image(e1,(1,3,2)),
  " g^2 = (e,(132)) ", gg^2 = Image(e2,(1,3,2)), " h^3 = (e,(12)) ", hh^3 = Image(e2,(1,2)),
  " ; F2 onto C2^k for k=1..3: ", List([1..3], k -> NEpi(FF2, ElementaryAbelianGroup(IsPermGroup, 2^k)) > 0),
  " ; F2 onto S3^3: ", Length(GQuotients(FF2, DirectProduct(S3,S3,S3))) > 0);
A5 := AlternatingGroup(5);;
P("  (d) A5: generating pairs ", Number(Tuples(AsList(A5),2), t -> Size(Group(t)) = 60), " of ", 60^2, " |Aut(A5)| = ", Size(AutomorphismGroup(A5)),
  " quotient ", Number(Tuples(AsList(A5),2), t -> Size(Group(t)) = 60)/Size(AutomorphismGroup(A5)), " ; GQuotients(F2, A5): ", Length(GQuotients(FF2, A5)));
P("\n===== 07-presentations.md");
c := LComm(a, b);;   # lesson commutator [a,b] = a b a^-1 b^-1
P("grp.free.pair-z-squared-and-s3-as-quotients: c (b c b^-1) = ", c*(b*c*b^-1), " ; a^-1 c^-1 a = ", a^-1*c^-1*a,
  " ; exponent sums of abab^-1a^-1b^-1: ", ExponentSums(a*b*a*b^-1*a^-1*b^-1));
s := a;; t := b;;  # F(s,t) realised as F(a,b)
piL := w -> LP(List(LetterRepAssocWord(w), i -> [(1,2),(2,3)][AbsInt(i)]^SignInt(i)));;
P("  S3, s->(12), t->(23), lesson composition: st -> ", piL(s*t), " order ", Order(piL(s*t)), " ; t(st)^3t^-1 = (ts)^3 ", t*(s*t)^3*t^-1 = (t*s)^3,
  " ; stst -> ", piL(s*t*s*t), " ; <s,t|s^2,t^2,(st)^3> is ", StructureDescription(F/[s^2, t^2, (s*t)^3]));
P("grp.free.eg-what-a-presentation-cannot-say: quotients of <a|a^6>: ", Ids(Quots(F/[a^6, b])));
P("grp.free.eg-reading-presentations: a c a^-1 . c = [a^2,b] ", a*c*a^-1*c = LComm(a^2, b), " ; c . b c b^-1 = [a,b^2] ", c*b*c*b^-1 = LComm(a, b^2),
  " ; <a|a^n> orders n=1..6: ", List([1..6], n -> Size(F/[a^n, b])), " ; <a,b|a> abelian invariants ", AbelianInvariants(F/[a]),
  " ; <a,b|[a,b]> abelian invariants ", AbelianInvariants(F/[c]));
w := t*s*t*s^-1*t^-1*s^-1;; Aw := t*s*t;;
cert := (Aw*(s^2)^-1*Aw^-1) * ((Aw*s)*(t^2)^-1*(Aw*s)^-1) * ((Aw*s*t)*(s^2)^-1*(Aw*s*t)^-1) * (t*(s*t)^3*t^-1);;
P("grp.free.eg-certifying-consequences: value of w in S3: ", piL(w), " ; certificate product = w: ", cert = w,
  " ; ststs -> ", piL(s*t*s*t*s));
# table presentations
F3x := FreeGroup("x0","x1","x2");; x := GeneratorsOfGroup(F3x);;
tab3 := Concatenation(List([0..2], i -> List([0..2], j -> x[i+1]*x[j+1]*x[((i+j) mod 3)+1]^-1)));;
G3 := F3x/tab3;; G3s := F3x/[x[1], x[2]^2*x[3]^-1, x[2]^3];;
P("grp.free.eg-table-presentations-of-c3-and-v4: C3: 9 relators, group order ", Size(G3), " ; the three short relators trivial in G3: ",
  ForAll([x[1], x[2]^2*x[3]^-1, x[2]^3], r -> IsOne(MappedWord(r, x, GeneratorsOfGroup(G3)))),
  " ; the nine trivial in <short>: ", ForAll(tab3, r -> IsOne(MappedWord(r, x, GeneratorsOfGroup(G3s)))));
V4l := [(), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3)];;  # e,u,v,w with w = uv
F4x := FreeGroup("xe","xu","xv","xw");; y := GeneratorsOfGroup(F4x);;
tab4 := Concatenation(List([1..4], i -> List([1..4], j -> y[i]*y[j]*y[Position(V4l, V4l[i]*V4l[j])]^-1)));;
short4 := [y[1], y[2]^2, y[3]^2, LComm(y[2], y[3]), y[2]*y[3]*y[4]^-1];;
G4 := F4x/tab4;; G4s := F4x/short4;;
P("  V4: ", Length(tab4), " relators, group order ", Size(G4), " ", StructureDescription(G4), " ; five short trivial in table group: ",
  ForAll(short4, r -> IsOne(MappedWord(r, y, GeneratorsOfGroup(G4)))), " ; sixteen trivial in short group: ",
  ForAll(tab4, r -> IsOne(MappedWord(r, y, GeneratorsOfGroup(G4s)))), " ; w = uv ", V4l[4] = V4l[2]*V4l[3]);
F3c := FreeGroup("a","b","c");;
P("grp.free.eg-maps-onto-z-by-linear-algebra: <a,b|a^2b^3>: (3,-2) kills relator ", [2,3]*[3,-2], " abelian invariants ", AbelianInvariants(F/[a^2*b^3]),
  " ; <a,b,c|abc,a^2b^-1>: (1,2,-3) kills ", [[1,1,1],[2,-1,0]]*[1,2,-3], " abelian invariants ",
  AbelianInvariants(F3c/[F3c.1*F3c.2*F3c.3, F3c.1^2*F3c.2^-1]));
N := Kernel(GroupHomomorphismByImages(FF2, Group(()), GeneratorsOfGroup(FF2), [(), ()]));;
P("grp.free.eg-normal-closure-of-a-in-f2: <a,b|a> abelian invariants ", AbelianInvariants(F/[a]), " ; <a,b|a> is ", StructureDescription(F/[a]),
  " ; sigma of b^n a b^-n: ", List([-2..2], n -> ExponentSums(b^n*a*b^-n)));
P("grp.free.eg-stated-without-proof: alpha beta alpha^-1 = beta^2 (alpha=2u, beta=u+1): ", Aff(2,0)*Aff(1,1)*Aff(2,0)^-1 = Aff(1,1)^2,
  " ; <a,b|aba^-1b^-2> abelian invariants ", AbelianInvariants(F/[a*b*a^-1*b^-2]));
P("grp.free.false-subgroup-generated-by-relators-is-normal: b a b^-1 = ", b*a*b^-1, " is a power of a? ", ForAny([-5..5], k -> b*a*b^-1 = a^k));
P("grp.free.false-normal-closure-finitely-generated: phi(b^-j a^m b^j) with a->tau, b->delta: ",
  List(Cartesian([0..3],[1,3]), jm -> (Aff(2,0)^-jm[1]*Aff(1,1)^jm[2]*Aff(2,0)^jm[1])[1][2]));
P("grp.free.false-number-of-relators-decides-finiteness: <a,b|a^2,b^2>: alpha beta = ", Aff(-1,0)*Aff(-1,1), " ; abelian invariants ",
  AbelianInvariants(F/[a^2,b^2]), " ; low-index: number of conjugacy classes of subgroups of index <= 6: ", Length(LowIndexSubgroupsFpGroup(F/[a^2,b^2], 6)),
  " ; <a,b|[a,b],[a^2,b],[a,b^2]> abelian invariants ", AbelianInvariants(F/[c, LComm(a^2,b), LComm(a,b^2)]));
P("grp.free.false-isomorphic-presentations-have-equal-normal-closures: <a,b|a>, <a,b|b>: ", AbelianInvariants(F/[a]), AbelianInvariants(F/[b]),
  " ; a in <<b>> (a trivial in <a,b|b>)? ", IsOne((F/[b]).1));
ws := [b*a^-1*b^-1*a, a^2*b*a^-1*b^-1*a^-1, a*b*a*b^-1*a^-1*b^-1, b^2*a^-1*b^-2*a^2, a*b^-1*a^-1*b*a*b*a^-1*b^-1];;
P("x.grp.free.presentations.01: exponent sums ", List(ws, ExponentSums), " ; certificates: a^-1 c a = (a) ", a^-1*c*a = ws[1],
  " ; a c a^-1 = (b) ", a*c*a^-1 = ws[2], " ; (b^-1 c^-1 b) c = (e) ", (b^-1*c^-1*b)*c = ws[5]);
cert2 := (s*(t^2)^-1*s^-1) * ((s*t*s)*(t^2)^-1*(s*t*s)^-1) * ((s*t*s*t*s)*(t^2)^-1*(s*t*s*t*s)^-1) * (s*t)^3;;
P("x.grp.free.presentations.02: certificate = (st^-1)^3: ", cert2 = (s*t^-1)^3);
G := F/[a*b*a^-1*b^-2, b*a*b^-1*a^-2];;
P("x.grp.free.presentations.05: (a) |<a,b|aba^-1b^-2, bab^-1a^-2>| = ", Size(G),
  " (b) <a,b|aba^-1b^-2> abelian invariants ", AbelianInvariants(F/[a*b*a^-1*b^-2]),
  " ; relator under a->delta, b->tau: ", Aff(2,0)*Aff(1,1)*Aff(2,0)^-1*Aff(1,1)^-2 = Aff(1,0), " tau^k(0), k=1..4: ", List([1..4], k -> (Aff(1,1)^k*[0,1])[1]));
G := F/[a^2*b^3, a^3*b^2];;
P("x.grp.free.presentations.06: |<a,b|a^2b^3,a^3b^2>| = ", Size(G), " ", StructureDescription(G), " ; abelian invariants ", AbelianInvariants(G),
  " ; a = b in G: ", G.1 = G.2);
F4c := FreeGroup("x0","x1","x2","x3");; z := GeneratorsOfGroup(F4c);;
tabC4 := Concatenation(List([0..3], i -> List([0..3], j -> z[i+1]*z[j+1]*z[((i+j) mod 4)+1]^-1)));;
four := [z[1]*z[1]*z[1]^-1, z[2]*z[2]*z[3]^-1, z[2]*z[3]*z[4]^-1, z[2]*z[4]*z[1]^-1];;
G16 := F4c/tabC4;; Gfour := F4c/four;;
P("x.grp.free.presentations.09: (a) ", Length(tabC4), " relators ; order of table group ", Size(G16), " ; (b) in <four>: x0=e ", IsOne(Gfour.1),
  " x2=x1^2 ", Gfour.3 = Gfour.2^2, " x3=x1^3 ", Gfour.4 = Gfour.2^3, " x1^4=e ", IsOne(Gfour.2^4),
  " ; (c) sixteen trivial in <four>: ", ForAll(tabC4, r -> IsOne(MappedWord(r, z, GeneratorsOfGroup(Gfour)))));
N := Kernel(GroupHomomorphismByImages(FF2, C2, GeneratorsOfGroup(FF2), [(), C2.1]));;
P("x.grp.free.presentations.13: (a) |<a,b|a,b^2>| = ", Size(F/[a, b^2]), " ; (b) <a, bab^-1, b^2> = ker: ",
  Subgroup(FF2, [FF2.1, FF2.2*FF2.1*FF2.2^-1, FF2.2^2]) = N, " ; Schreier elements t s bar(ts)^-1: ",
  List([[One(F), a], [One(F), b], [b, a], [b, b]], p -> p[1]*p[2]*[One(F), b][1 + (ExponentSums(p[1]*p[2])[2] mod 2)]^-1));
A := [[0,-1],[1,-1]];; B := [[0,1],[-1,-1]];;
P("x.grp.free.presentations.14: (a) A^3 = I ", IsOne(A^3), " B^3 = I ", IsOne(B^3), " AB = ", A*B, " (AB)^k, k=1..5: ", List([1..5], k -> (A*B)^k),
  " ; <a,b|a^3,b^3>: index <= 6 subgroup classes ", Length(LowIndexSubgroupsFpGroup(F/[a^3,b^3], 6)), " ; |<A,B>| finite? ",
  ForAny([1..30], k -> IsOne((A*B)^k)),
  " ; (c) <a,b|ab^-1,a^2b> = ", StructureDescription(F/[a*b^-1, a^2*b]));
G := F/[a^2, a*b*a^-1*b^-2];;
th := GroupHomomorphismByImages(FF2, S3, GeneratorsOfGroup(FF2), [(1,2), (1,2,3)]);;
P("x.grp.free.presentations.15: <a,b|a^2,aba^-1b^-2> = ", StructureDescription(G), " ; lesson (12)(123)(12) = ", LP([(1,2),(1,2,3),(1,2)]),
  " (123)^2 = ", (1,2,3)^2, " ; GAP-order theta(aba^-1b^-2) = ", Image(th, FF2.1*FF2.2*FF2.1^-1*FF2.2^-2),
  " ; ker theta = normal closure: ", Kernel(th) = NormalClosure(FF2, Subgroup(FF2, [FF2.1^2, FF2.1*FF2.2*FF2.1^-1*FF2.2^-2])));
P("x.grp.free.presentations.16: abelian invariants of <a,b|a^m b^n> vs Z x C_d (as abelian invariants of <a,b|a^d>): ",
  Filtered(Cartesian([-4..6],[-4..6]), mn -> mn <> [0,0] and
    AbelianInvariants(F/[a^mn[1]*b^mn[2]]) <> AbelianInvariants(F/[a^Gcd(mn[1],mn[2])])),
  " (list of failures) ; a^2b^3 -> S3 (lesson order): ", LP([(1,2),(1,2),(1,2,3),(1,2,3),(1,2,3)]),
  " ; examples: ", List([[2,3],[2,4],[6,9]], mn -> AbelianInvariants(F/[a^mn[1]*b^mn[2]])));
P("\n===== 08-von-dyck.md");
# D_n as permutations of Z/n (points 1..n stand for 0..n-1): rho = x+1, sigma = -x
Rho := n -> PermList(List([0..n-1], x -> ((x+1) mod n) + 1));;
Sgm := n -> PermList(List([0..n-1], x -> ((-x) mod n) + 1));;
Dn := n -> Group(Rho(n), Sgm(n));;
C4 := CyclicGroup(IsPermGroup, 4);; S4 := SymmetricGroup(4);; D4 := Dn(4);;
Q8 := Group([[E(4),0],[0,-E(4)]], [[0,1],[-1,0]]);;
Fa := FreeGroup("a");; xa := Fa.1;;
CycP := n -> Fa/[xa^n];;
Fr := FreeGroup("r","s");; r := Fr.1;; s := Fr.2;;
DnP := n -> Fr/[r^n, s^2, s*r*s*r];;
Fu := FreeGroup("u","v");; u := Fu.1;; v := Fu.2;;
DnP2 := n -> Fu/[u^2, v^2, (u*v)^n];;
Q8P := F/[a^4, a^2*b^-2, b*a*b^-1*a];;
Q8P2 := F/[a^2*b^-2, b^2*(a*b)^-2];;
Meta := function(m, n, t) return F/[a^m, b^n, b*a*b^-1*a^-t]; end;;
P("grp.free.pair-maps-out-of-c6-and-d4: |Hom(C6,S3)| = ", NHom(CycP(6), S3), " |Hom(C6,C4)| = ", NHom(CycP(6), C4),
  " |Hom(<r,s|r^4,s^2,srsr>,S3)| = ", NHom(DnP(4), S3), " ; |G2| = ", Size(DnP(4)),
  "");
G2 := DnP(4);; P("  in G2: (rs)^2 = e ", IsOne((G2.1*G2.2)^2), " r^2 s = s r^2 ", G2.1^2*G2.2 = G2.2*G2.1^2);
P("grp.free.cyclic-and-abelian-presentations: <a|a^n> orders n=1..8: ", List([1..8], n -> Size(CycP(n))),
  " ; <a,b|a^m,b^n,[a,b]> = C_m x C_n for m,n<=6: ",
  ForAll(Cartesian([1..6],[1..6]), mn -> IdGroup(PG(F/[a^mn[1], b^mn[2], LComm(a,b)])) = IdGroup(DirectProduct(CyclicGroup(mn[1]), CyclicGroup(mn[2])))),
  " ; <a,b|[a,b]> abelian invariants ", AbelianInvariants(F/[LComm(a,b)]));
P("grp.free.dihedral-presentation: n=1..10: [|<r,s|r^n,s^2,srsr>|, |<u,v|u^2,v^2,(uv)^n>|]: ",
  List([1..10], n -> [Size(DnP(n)), Size(DnP2(n))]));
P("  order of image of uv in <u,v|u^2,v^2,(uv)^n>, n=1..10: ", List([1..10], function(n) local G, h;
     G := DnP2(n); h := PermIso(G); return Order(Image(h, G.1*G.2)); end));
P("  IdGroup equal to D_n (n>=3) for both presentations: ", List([3..10], n -> IdGroup(PG(DnP(n))) = IdGroup(Dn(n)) and IdGroup(PG(DnP2(n))) = IdGroup(Dn(n))),
  " ; sigma, sigma rho satisfy u,v relators, rho,sigma satisfy r,s relators: ",
  ForAll([1..10], n -> IsOne(Sgm(n)^2) and IsOne((Sgm(n)*Rho(n))^2) and IsOne((Sgm(n)*Sgm(n)*Rho(n))^n)
     and IsOne(Rho(n)^n) and IsOne((Sgm(n)*Rho(n))^2)));
A := [[E(4),0],[0,-E(4)]];; B := [[0,1],[-1,0]];;
P("grp.free.quaternion-presentation: |<a,b|a^4,a^2b^-2,bab^-1a>| = ", Size(Q8P), " ", StructureDescription(PG(Q8P)),
  " ; |<a,b|a^2=b^2=(ab)^2>| = ", Size(Q8P2), " ", StructureDescription(PG(Q8P2)),
  " ; A,B satisfy relators: ", [IsOne(A^4), A^2 = B^2, IsOne(B*A*B^-1*A), A^2 = (A*B)^2],
  " ; |<A,B>| = ", Size(Group(A,B)), " ; a^i b^j distinct in Q8P: ",
  Length(Set(List(Cartesian([0..3],[0..1]), ij -> Image(PermIso(Q8P), Q8P.1^ij[1]*Q8P.2^ij[2])))));
P("grp.free.metacyclic-presentation: sweep m<=10, n<=5, 0<=t<m: |G| = n gcd(m,t^n-1), |a| = d, |b| = n, failures: ",
  Filtered(Cartesian([1..10],[1..5],[0..9]), function(x) local m, n, t, d, G, h;
     m := x[1]; n := x[2]; t := x[3]; if t >= m then return false; fi;
     d := Gcd(m, t^n - 1); G := Meta(m, n, t); h := PermIso(G);
     return not (Size(G) = n*d and Order(Image(h, G.1)) = d and Order(Image(h, G.2)) = n
       and (Size(G) = m*n) = ((t^n - 1) mod m = 0)); end));
P("grp.free.eg-homs-out-of-a-cyclic-presentation: |Hom(C4,S3)| = ", NHom(CycP(4), S3), " |Hom(C6,S3)| = ", NHom(CycP(6), S3),
  " ; |Hom(C_n,C_m)| = gcd for m,n<=8: ", ForAll(Cartesian([1..8],[1..8]), nm -> NHom(CycP(nm[1]), CyclicGroup(IsPermGroup, nm[2])) = Gcd(nm[1], nm[2])));
P("grp.free.eg-homs-out-of-d4: Hom(D4,C2) ", NHom(DnP(4), C2), " Hom(D4,V4) ", NHom(DnP(4), ElementaryAbelianGroup(IsPermGroup,4)),
  " End(D4) ", NHom(DnP(4), D4), " Aut(D4) via epis ", NEpi(DnP(4), D4), " |AutomorphismGroup(D4)| ", Size(AutomorphismGroup(D4)),
  " ; elements of D4 with square e: ", Number(D4, g -> IsOne(g^2)));
P("grp.free.eg-an-assignment-that-does-not-extend: r->(123), s->(12): r^4 ", (1,2,3)^4, " s^2 ", (1,2)^2,
  " srsr (lesson order) ", LP([(1,2),(1,2,3),(1,2),(1,2,3)]), " (12)(123) lesson = ", LP([(1,2),(1,2,3)]),
  " ; D3 relators hold: ", IsOne((1,2,3)^3), " ; any hom D4->S3 with a 3-cycle in its image: ",
  ForAny(Tuples(AsList(S3),2), t -> ForAll(RelatorsOfFpGroup(DnP(4)), w -> IsOne(MappedWord(w, FreeGeneratorsOfFpGroup(DnP(4)), t))) and ForAny(Group(t), g -> Order(g) = 3)));
P("grp.free.eg-metacyclic-presentations: G(7,3,t), t=0..6, orders: ", List([0..6], t -> Size(Meta(7,3,t))),
  " t^3 mod 7: ", List([0..6], t -> t^3 mod 7),
  " ; IdGroups t=1,2,4: ", List([1,2,4], t -> IdGroup(PG(Meta(7,3,t)))), " C21=[21,2], C7:C3=[21,1]",
  " ; G(9,2,2): ", Size(Meta(9,2,2)), " ", StructureDescription(PG(Meta(9,2,2))),
  " ; G(9,2,8): ", Size(Meta(9,2,8)), " is D9: ", IdGroup(PG(Meta(9,2,8))) = IdGroup(Dn(9)));
# affine model of G(7,3,2): x+1 and 2x on Z/7
al7 := PermList(List([0..6], x -> ((x+1) mod 7)+1));; be7 := PermList(List([0..6], x -> ((2*x) mod 7)+1));;
P("  model: x+1, 2x on Z/7: |<.,.>| = ", Size(Group(al7, be7)), " ; relators (beta alpha beta^-1 = alpha^2 as maps): ",
  [IsOne(al7^7), IsOne(be7^3), LP([be7, al7, be7^-1]) = al7^2]);
M734 := Meta(7,3,4);;
P("  G(7,3,4) -> G(7,3,2) by a->a, b->b^2 : relators of G(7,3,2) hold in G(7,3,4): ",
  ForAll(RelatorsOfFpGroup(Meta(7,3,2)), w -> IsOne(MappedWord(w, FreeGeneratorsOfFpGroup(Meta(7,3,2)), [M734.1, M734.2^2]))));
P("grp.free.eg-largest-abelian-quotients: D_n^ab, n=1..8: ", List([1..8], n -> AbelianInvariants(DnP(n))),
  " ; Q8^ab: ", AbelianInvariants(Q8P), " ; with commutators added, orders: ", List([1..8], n -> Size(Fr/[r^n, s^2, s*r*s*r, LComm(r,s)])));
P("grp.free.false-any-map-on-generators-extends: value of relator a^2 in Z under a -> 1 (exponent sum): ", ExponentSums(xa^2)[1]*1,
  " ; elements of order dividing 2 in Z/N for N = 3, 5, 7 (stand-ins for Z): ", List([3,5,7], N -> Number([0..N-1], k -> (2*k) mod N = 0)));
P("grp.free.false-relations-hold-implies-isomorphism: |<a|a^4>| = ", Size(CycP(4)), " ; <a|a^3> -> S3, a -> (123): image order ", Size(Group((1,2,3))));
P("grp.free.false-order-is-the-product-of-exponents: orders (3,3,2), (5,2,2), (9,2,2): ", List([[3,3,2],[5,2,2],[9,2,2]], x -> Size(Meta(x[1],x[2],x[3]))),
  " ; t^n mod m: ", List([[3,3,2],[5,2,2],[9,2,2]], x -> x[3]^x[2] mod x[1]), " ; t=1 orders mn: ", List([[3,3],[5,2],[9,2]], x -> Size(Meta(x[1],x[2],1))),
  " ; n=2, t=-1: ", List([3,5,9], m -> Size(Meta(m,2,-1))));
D3 := Dn(3);;
P("grp.free.false-right-orders-of-generators-imply-injective: <a,b|a^2,b^2> abelian invariants ", AbelianInvariants(F/[a^2,b^2]),
  " ; low index subgroups (classes) of index <= 8: ", Length(LowIndexSubgroupsFpGroup(F/[a^2,b^2], 8)),
  " ; |<u,v|u^2,v^2,(uv)^6>| = ", Size(DnP2(6)), " ; u->sigma, v->sigma rho relators in D3: ",
  [IsOne(Sgm(3)^2), IsOne((Sgm(3)*Rho(3))^2), IsOne((Sgm(3)*Sgm(3)*Rho(3))^6)]);
G6 := DnP2(6);; h6 := GroupHomomorphismByImages(G6, D3, GeneratorsOfGroup(G6), [Sgm(3), Sgm(3)*Rho(3)]);;
P("  kernel order ", Size(Kernel(h6)), " ; (uv)^3 in kernel ", (G6.1*G6.2)^3 in Kernel(h6), " ; order uv ", Order(Image(PermIso(G6), G6.1*G6.2)),
  " image order ", Order(Image(h6, G6.1*G6.2)), " ; kernel meets <u>,<v> trivially: ",
  [Size(Intersection(Kernel(h6), Subgroup(G6,[G6.1]))), Size(Intersection(Kernel(h6), Subgroup(G6,[G6.2])))]);
P("grp.free.false-orders-dividing-the-exponents-suffice: r->(12), s->(13): (13)(12) lesson = ", LP([(1,3),(1,2)]),
  " srsr = ", LP([(1,3),(1,2),(1,3),(1,2)]), " ; Hom(D4,S3) solutions containing ((12),(13)): ",
  ForAll(RelatorsOfFpGroup(DnP(4)), w -> IsOne(MappedWord(w, FreeGeneratorsOfFpGroup(DnP(4)), [(1,2),(1,3)]))));
# Exercise 1 (images in lesson composition: a word w1 w2 ... is evaluated as LP)
EvL := function(w, gens, imgs) local l, i, e;  # lesson-order value of a word
  l := []; for i in [1..NrSyllables(w)] do
    e := ExponentSyllable(w, i); Append(l, ListWithIdenticalEntries(AbsInt(e), imgs[GeneratorSyllable(w, i)]^SignInt(e))); od;
  return LP(l); end;;
Ext := function(G, imgs) return ForAll(RelatorsOfFpGroup(G), w -> IsOne(EvL(w, FreeGeneratorsOfFpGroup(G), imgs))); end;;
cx := (1,2,3,4);; rh := Rho(4);; sg := Sgm(4);;
P("x.grp.free.von-dyck.01: (a) ext ", Ext(CycP(6), [cx^2]), " image ", Size(Group(cx^2)),
  " (b) ext ", Ext(CycP(6), [cx]),
  " (c) ext ", Ext(DnP(3), [(1,2,3),(1,2)]), " onto ", Size(Group((1,2,3),(1,2))) = 6,
  " (d) ext ", Ext(DnP(3), [(1,2),(1,3)]),
  " (e) ext ", Ext(F/[LComm(a,b)], [(1,2,3),(1,3,2)]), " image ", Size(Group((1,2,3),(1,3,2))),
  " (f) ext ", Ext(Q8P, [rh, sg]),
  " (g) ext ", Ext(DnP2(4), [(1,3),(1,2)(3,4)]), " (13)(12)(34) lesson = ", LP([(1,3),(1,2)(3,4)]), " image order ", Size(Group((1,3),(1,2)(3,4))));
P("x.grp.free.von-dyck.02: Hom(C6,S4) ", NHom(CycP(6), S4), " Hom(Q8,S3) ", NHom(Q8P, S3), " Hom(Q8,D4) ", NHom(Q8P, D4));
P("x.grp.free.von-dyck.03: ", List([[7,3,2],[7,3,3],[10,4,3],[9,3,4],[8,2,2],[6,4,5]], x -> [x, Size(Meta(x[1],x[2],x[3])),
  StructureDescription(PG(Meta(x[1],x[2],x[3]))), IsAbelian(PG(Meta(x[1],x[2],x[3])))]));
M645 := Meta(6,4,5);;
P("  (f): image of b^2 commutes with a: ", IsOne(LComm(M645.2^2, M645.1)) , " ; 5^4-1 = ", 5^4-1, " gcd(6,624) = ", Gcd(6,624));
P("x.grp.free.von-dyck.04: (a) |<a,b|a^2,b^2,(ab)^3>| = ", Size(F/[a^2,b^2,(a*b)^3]), " (b) |<a|a^4,a^6>| = ", Size(Fa/[xa^4,xa^6]),
  " (c) C4xC6 cyclic? ", IsCyclic(PG(F/[a^4,b^6,LComm(a,b)])), " exponent ", Exponent(PG(F/[a^4,b^6,LComm(a,b)])), " order ", Size(F/[a^4,b^6,LComm(a,b)]),
  " (e) a->0,b->1 in Z: value of relator a = ", ExponentSums(a)*[0,1], " value of relator b = ", ExponentSums(b)*[0,1]);
P("x.grp.free.von-dyck.05: (a) rho,sigma satisfy D4 relators ", Ext(DnP(4), [rh, sg]), " Q8 relators ", Ext(Q8P, [rh, sg]),
  " ; C8 <a,b|a^8,b> order ", Size(F/[a^8,b]), " C4xC2 ", IdGroup(PG(F/[a^4,b^2,LComm(a,b)])),
  " ; (b) D4^ab, Q8^ab: ", AbelianInvariants(DnP(4)), AbelianInvariants(Q8P),
  " ; Hom(D4,C4)=Hom(Q8,C4)? ", [NHom(DnP(4), C4), NHom(Q8P, C4)], " Hom to C2xC4: ", [NHom(DnP(4), DirectProduct(C2,C4)), NHom(Q8P, DirectProduct(C2,C4))]);
P("x.grp.free.von-dyck.06: n=3..12, |<a,b|a^2,b^2,(ab)^n>| = 2n and |ab| = n: ",
  ForAll([3..12], n -> Size(DnP2(n)) = 2*n and (function(G) return Order(Image(PermIso(G), G.1*G.2)) = n; end)(DnP2(n))),
  " ; model x->-x, x->1-x on Z/n gives group of order 2n: ", ForAll([3..12], n -> Size(Group(Sgm(n), PermList(List([0..n-1], x -> ((1-x) mod n)+1)))) = 2*n));
P("x.grp.free.von-dyck.07: (a) exists epi D_n -> D_m iff m|n, for 3<=m,n<=9: ",
  ForAll(Cartesian([3..9],[3..9]), nm -> (NEpi(DnP(nm[1]), Dn(nm[2])) > 0) = (nm[1] mod nm[2] = 0)),
  " ; (b) |Epi(D_n,D_m)| = m phi(m) for m|n, n<=12: ",
  ForAll(Filtered(Cartesian([3..12],[3..12]), nm -> nm[1] mod nm[2] = 0), nm -> NEpi(DnP(nm[1]), Dn(nm[2])) = nm[2]*Phi(nm[2])),
  " ; |Aut(D_m)| = m phi(m), m=3..10: ", ForAll([3..10], m -> Size(AutomorphismGroup(Dn(m))) = m*Phi(m)));
G9 := F/[a^8, b^2, b*a*b^-1*a^-2];;
P("x.grp.free.von-dyck.09: |<a,b|a^8,b^2,bab^-1a^-2>| = ", Size(G9), " a trivial: ", IsOne(Image(PermIso(G9), G9.1)),
  " ; gcd(8,3) = ", Gcd(8,3));
P("x.grp.free.von-dyck.10: |<a,b|a^3,b^2,(ab)^2>| = ", Size(F/[a^3,b^2,(a*b)^2]), " ", StructureDescription(PG(F/[a^3,b^2,(a*b)^2])),
  " ; alpha beta = (123)(12) lesson = ", LP([(1,2,3),(1,2)]), " ; extends: ", Ext(F/[a^3,b^2,(a*b)^2], [(1,2,3),(1,2)]));
P("x.grp.free.von-dyck.11: Epi(Q8P,Q8) = ", NEpi(Q8P, Q8), " |Aut(Q8)| = ", Size(AutomorphismGroup(Q8)),
  " ; Epi(D5P,D5) = ", NEpi(DnP(5), Dn(5)), " |Aut(D5)| = ", Size(AutomorphismGroup(Dn(5))));
G1x := F/[a^6, b^2, b*a*b*a];; G2x := F/[a^6, a^3*b^-2, b*a*b^-1*a];;
P("x.grp.free.von-dyck.12: G1^ab ", AbelianInvariants(G1x), " G2^ab ", AbelianInvariants(G2x), " orders ", [Size(G1x), Size(G2x)],
  " IdGroups ", [IdGroup(PG(G1x)), IdGroup(PG(G2x))], " names ", [StructureDescription(PG(G1x)), StructureDescription(PG(G2x))],
  " G1 = D6: ", IdGroup(PG(G1x)) = IdGroup(Dn(6)), " ; isomorphic: ", IdGroup(PG(G1x)) = IdGroup(PG(G2x)));
P("  C4 model a->z^2, b->z: ", Ext(F/[a^6, a^3*b^-2, b*a*b^-1*a, LComm(a,b)], [(1,2,3,4)^2, (1,2,3,4)]));
F3 := FreeGroup("a","b","c");; G13 := F3/[F3.1^2*F3.2^-2, F3.2^2*F3.3^-2, F3.3^2*(F3.1*F3.2*F3.3)^-1];;
P("x.grp.free.von-dyck.13: |<a,b,c|a^2=b^2=c^2=abc>| = ", Size(G13), " ", StructureDescription(PG(G13)),
  " ; A^2=B^2=C^2=-I, ABC=-I with C=AB: ", [A^2 = B^2, A^2 = (A*B)^2, A*B*(A*B) = -A^0]);
G14 := F/[a*b*a*b^-1, b*a*b*a^-1];;
P("x.grp.free.von-dyck.14: |<x,y|xyx=y,yxy=x>| = ", Size(G14), " ", StructureDescription(PG(G14)),
  " ; ABA = B, BAB = A: ", [A*B*A = B, B*A*B = A], " ; x->a, y->b satisfies Q relators and back: ",
  [ForAll(RelatorsOfFpGroup(Q8P), w -> IsOne(MappedWord(w, FreeGeneratorsOfFpGroup(Q8P), GeneratorsOfGroup(G14)))),
   ForAll(RelatorsOfFpGroup(G14), w -> IsOne(MappedWord(w, FreeGeneratorsOfFpGroup(G14), GeneratorsOfGroup(Q8P))))]);
P("x.grp.free.von-dyck.15: (a) h(n) = |Hom(D_n,S3)|, n=1..6: ", List([1..6], n -> NHom(DnP(n), S3)),
  " ; formula 4+6[2|n]+6[3|n], n=1..18 ok: ", ForAll([1..18], n -> NHom(DnP(n), S3) = 4 + 6*Number([2,3], p -> n mod p = 0)),
  " ; (c) onto, n=1..12: ", List([1..12], n -> NEpi(DnP(n), S3)));
HomDD := function(n, m) return m*Gcd(n,m) + Gcd(Gcd(n,m),2)*Gcd(m,2) + 2*m*Gcd(m,2)*(1 - (n mod 2)); end;;
P("  Hom(D_n,D_m) formula vs count, n=1..8, m=3..7: failures ",
  Filtered(Cartesian([1..8],[3..7]), nm -> NHom(DnP(nm[1]), Dn(nm[2])) <> HomDD(nm[1], nm[2])),
  " ; |Hom(D1,D3)| = ", NHom(DnP(1), Dn(3)), " |Hom(D1,D5)| = ", NHom(DnP(1), Dn(5)),
  " ; non-onto homs into order-2 subgroups 3+6[2|n] , n=1..6: ", List([1..6], n -> NHom(DnP(n), S3) - NEpi(DnP(n), S3) - 1),
  " ; Epi(D_n,C2) n=1..4: ", List([1..4], n -> NEpi(DnP(n), C2)));
P("x.grp.free.von-dyck.16: Hom(Z^2,G) for S3,S4,Q8: ", List([S3, S4, Q8], G -> NHom(F/[LComm(a,b)], G)),
  " vs |G| k: ", List([S3, S4, Q8], G -> Size(G)*Length(ConjugacyClasses(G))));
# Finite pieces of false-statement witnesses and of other units, lessons 02-07, added after
# the per-lesson blocks; each line repeats its lesson's header.
P("\n===== 02-finitely-generated-groups.md");
P("grp.free.false-finitely-many-subgroups-of-index-two: finite truncations C2^k, k=1..6, number of index-2 subgroups: ",
  List([1..6], k -> Number(MaximalSubgroups(ElementaryAbelianGroup(IsPermGroup, 2^k)), H -> Index(ElementaryAbelianGroup(IsPermGroup, 2^k), H) = 2)), " (2^k - 1, unbounded)");
P("grp.free.false-characteristic-subgroup-without-finite-generation: characteristic subgroups of C2^m, m=1..4: ",
  List([1..4], m -> Length(CharacteristicSubgroups(ElementaryAbelianGroup(2^m)))), " (only 0 and V)");
P("x.grp.free.finitely-generated-groups.07: (b) C2^3 -> C2 by first coordinate onto: ", Size(Image(Projection(DirectProduct(C2, ElementaryAbelianGroup(IsPermGroup,4)), 1))) = 2);
P("\n===== 03-reduced-words.md");
P("grp.free.false-terminating-rewriting-has-unique-normal-forms: (ab->a, ba->b) irreducible forms of aba: ", IrrForms("aba", R2));
P("grp.free.false-overlapping-reduced-words: u=a, v=e, w=a^-1: uv, vw reduced, uvw = ", a*One(F)*a^-1, " ; letter lists Red([1,-1]) = ", Red([1,-1]));
P("x.grp.free.reduced-words.08: deletions in a a^-1 a: ", Steps([1,-1,1]), " ; a word with no inverse pair after deleting a^-1 a: ", Steps([1]) = []);
P("\n===== 04-free-group.md");
P("grp.free.eg-small-free-groups: reduced words of length k in a,b, k=1..6: ", List([1..6], k -> Length(RedOfLen(2, k))), " vs 4*3^(k-1): ", List([1..6], k -> 4*3^(k-1)));
P("grp.free.eg-non-examples: Z^2 -> S3 with (12),(123): images commute? ", (1,2)*(1,2,3) = (1,2,3)*(1,2),
  " ; Q8 i^2 = j^2: ", A^2 = B^2);
P("grp.free.false-relation-free-subset-is-a-basis: a^n <> e in F2 for 0<|n|<=10: ", ForAll(Difference([-10..10],[0]), n -> not IsOne(a^n)),
  " ; b a power of a (|n|<=10)? ", ForAny([-10..10], n -> b = a^n));
P("\n===== 05-cyclic-reduction.md");
P("grp.free.false-free-times-z-is-free: (a,0),(b,0) commute? ", a*b = b*a, "");
P("x.grp.free.cyclic-reduction.09: ab, ba equal? ", a*b = b*a, " conjugate? ", (a^-1)*(a*b)*a = b*a);
P("\n===== 06-rank.md");
P("grp.free.eg-f3-onto-f2: F3 onto C2^3: ", NEpi(FF3, ElementaryAbelianGroup(IsPermGroup, 8)) > 0, " F2 onto C2^3: ", NEpi(FF2, ElementaryAbelianGroup(IsPermGroup, 8)) > 0,
  "");
P("grp.free.false-injective-endomorphism-is-surjective: a -> a^2 on F(a): a in image <a^2>? ", ForAny([-10..10], n -> xa^(2*n) = xa));
P("\n===== 07-presentations.md");
G74 := F/[a^2];;
P("x.grp.free.presentations.04: b a^2 b^-1 trivial in <a,b|a^2>: ", IsOne(G74.2*G74.1^2*G74.2^-1),
  " ; b a^2 b^-1 a power of a in F2 (|n|<=10)? ", ForAny([-10..10], n -> b*a^2*b^-1 = a^n));
P("x.grp.free.presentations.08: (c) <a|> abelian invariants ", AbelianInvariants(Fa/[]), " ; (f) <a|a^2> order ", Size(Fa/[xa^2]));
P("\n===== 04-free-group.md");
P("grp.free.free-group-small-rank.proof-map-onto-a-non-abelian-group: f(xy) = (12)(123) lesson = ", LP([(1,2),(1,2,3)]), " f(yx) = (123)(12) lesson = ", LP([(1,2,3),(1,2)]),
  " ; f(x^n) = n for x -> 1 in Z, n = -3..3: ", List([-3..3], n -> ExponentSums(xa^n)[1]));
P("\n===== 08-von-dyck.md");
# Proof B: points a^i b^j (i mod 4, j in 0,1) numbered 1 + i + 4j; maps act as functions
Pt := function(i, j) return 1 + (i mod 4) + 4*j; end;;
alB := PermList(List([0..7], p -> Pt((p mod 4) + 1, QuoInt(p, 4))));;
beB := PermList(List([0..7], function(p) local i, j; i := p mod 4; j := QuoInt(p, 4);
  if j = 0 then return Pt(-i, 1); else return Pt(2 - i, 0); fi; end));;
P("grp.free.quaternion-presentation.proof-act-on-the-normal-forms: alpha^4 = id ", IsOne(alB^4), " beta^2 = alpha^2 ", beB^2 = alB^2,
  " beta alpha = alpha^-1 beta (as functions) ", LP([beB, alB]) = LP([alB^-1, beB]),
  " ; alpha^i beta^j (a^0) = a^i b^j for all 8: ", ForAll(Cartesian([0..3],[0..1]), ij -> Pt(0,0)^LP([alB^ij[1], beB^ij[2]]) = Pt(ij[1], ij[2])),
  " ; |<alpha,beta>| = ", Size(Group(alB, beB)), " ", StructureDescription(Group(alB, beB)));
