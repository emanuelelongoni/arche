# extensions.g -- CAS check of lessons/groups/extensions/*.md with GAP 4.12.
# Run: timeout 900 gap -q extensions.g < /dev/null
# Conventions (see README.md): lessons compose permutations right to left, so the
# lesson's product a b is GAP's b*a, and the lesson's g x g^-1 is GAP's x^g.
# Pc groups, fp groups and matrices: lesson x y is GAP x*y.  D_n has order 2n.
# Each check prints the unit id, a label and the computed value; the comparison
# with the lesson text is done by reading the output.
SizeScreen([4000, 100]);;
P := function(arg) local a; for a in arg do Print(a); od; Print("\n"); end;
SD := StructureDescription;;
CG := n -> CyclicGroup(IsPermGroup, n);;
V4 := Group((1,2),(3,4));;
Q8 := function() return QuaternionGroup(IsPermGroup, 8); end;
OrdersHist := G -> Collected(List(AsList(G), Order));;

# ---- extension classes, by brute force: X = all pairs (iota, pi) on (G,K),
# Aut(G) acts by (iota,pi) -> (a o iota, pi o a^-1); classes = orbits.
# Returns a list of records, one per middle group G of order |N||Q| carrying
# at least one extension: id, name, classes (number of orbits), selfeq (sizes
# of stabilisers = self-equivalences), rho (count by the index formula of
# grp.extensions.count-classes-on-a-middle-group, summed over Aut(G)-orbits of K).
ExtData := function(N, Q)
  local n, res, G, A, Ks, K, X, gensN, gensG, autN, autQ, iso, hom, F, isoFQ,
        a, b, iotaI, act, orbs, acts, o, iota, pi, rhoSum, KOrbs, AK, ker, AKl, rep, ok;
  n := Size(N) * Size(Q);
  gensN := GeneratorsOfGroup(N);
  autN := AsList(AutomorphismGroup(N)); autQ := AsList(AutomorphismGroup(Q));
  res := [];
  for G in AllSmallGroups(n) do
    gensG := GeneratorsOfGroup(G);
    Ks := Filtered(NormalSubgroups(G), K -> Size(K) = Size(N)
            and IsomorphismGroups(K, N) <> fail
            and IsomorphismGroups(FactorGroup(G, K), Q) <> fail);
    if Ks <> [] then
      A := AutomorphismGroup(G);
      X := [];
      for K in Ks do
        iso := IsomorphismGroups(N, K);
        hom := NaturalHomomorphismByNormalSubgroup(G, K);
        F := Image(hom); isoFQ := IsomorphismGroups(F, Q);
        for a in autN do
          iotaI := List(gensN, x -> Image(iso, Image(a, x)));
          for b in autQ do
            Add(X, [iotaI, List(gensG, g -> Image(b, Image(isoFQ, Image(hom, g))))]);
          od;
        od;
      od;
      X := Set(X);
      act := function(t, a) local pi;
        pi := GroupHomomorphismByImagesNC(G, Q, gensG, t[2]);
        return [List(t[1], x -> Image(a, x)),
                List(gensG, g -> Image(pi, PreImagesRepresentative(a, g)))];
      end;
      orbs := Orbits(A, X, act);
      # index formula, independent of the orbits above
      KOrbs := Orbits(A, Ks, function(K, a) return Image(a, K); end);
      rhoSum := 0;
      for rep in List(KOrbs, o -> o[1]) do
        AK := Stabilizer(A, rep, function(K, a) return Image(a, K); end);
        AKl := AsList(AK);
        ker := Number(AKl, a -> ForAll(GeneratorsOfGroup(rep), x -> Image(a, x) = x)
                 and ForAll(gensG, g -> g^-1 * Image(a, g) in rep));
        rhoSum := rhoSum + Size(AutomorphismGroup(N)) * Size(AutomorphismGroup(Q)) * ker / Size(AK);
      od;
      acts := [];
      if IsAbelian(N) then
        for o in orbs do
          iota := GroupHomomorphismByImagesNC(N, G, gensN, o[1][1]);
          pi := GroupHomomorphismByImagesNC(G, Q, gensG, o[1][2]);
          Add(acts, List(GeneratorsOfGroup(Q), function(q) local g; g := PreImagesRepresentative(pi, q);
               return List(gensN, n -> PreImagesRepresentative(iota, g * Image(iota, n) * g^-1)); end));
        od;
      fi;
      Add(res, rec(id := IdGroup(G), name := SD(G), classes := Length(orbs), acts := acts,
                   selfeq := List(orbs, o -> Size(A) / Length(o)), rho := rhoSum, nK := Length(Ks)));
    fi;
  od;
  return res;
end;
ShowExt := function(label, N, Q)
  local d, r;
  d := ExtData(N, Q);
  P(label, ": total classes ", Sum(d, r -> r.classes), "; per middle group ",
    List(d, r -> [r.name, r.classes]), "; self-equivalences ", List(d, r -> [r.name, r.selfeq]),
    "; index formula agrees: ", ForAll(d, r -> r.rho = r.classes));
  return d;
end;
# all complements of N in G (not just classes)
NrComplements := function(G, N)
  return Sum(ComplementClassesRepresentatives(G, N), K -> Index(G, Normalizer(G, K)));
end;
Complements := function(G, N)
  return Concatenation(List(ComplementClassesRepresentatives(G, N),
           K -> List(ConjugacyClassSubgroups(G, K), x -> x)));
end;

# classes of extensions of an abelian N by Q, grouped by the action (from ExtData):
# returns a list of [number of classes, middle groups with multiplicity] per action
ByAction := function(N, Q)
  local d, keys, out, k, r, i, triv;
  d := ExtData(N, Q); keys := [];
  triv := List(GeneratorsOfGroup(Q), q -> GeneratorsOfGroup(N));
  for r in d do for i in [1..r.classes] do Add(keys, [r.acts[i], r.name]); od; od;
  out := [];
  for k in Set(List(keys, x -> x[1])) do
    Add(out, [Number(keys, x -> x[1] = k), k = triv,
      Collected(List(Filtered(keys, x -> x[1] = k), x -> x[2]))]);
  od;
  return out;
end;
# entries [number of classes, trivial action?, middle groups with multiplicity]
Central := function(N, Q) return First(ByAction(N, Q), r -> r[2]); end;
# Cohomology H^n(Q, A), n = 0,1,2, normalised cochains, A = Z^r / diag(m), x.a = a*T(x)
Coh := function(Q, m, T, n)
  local el, ne, r, idx, tuples, Ms, D, Mat, k, L, ns, B, im, coeffs, ed, i, nb;
  el := Concatenation([One(Q)], Difference(AsList(Q), [One(Q)]));
  ne := Filtered(el, x -> x <> One(Q));
  r := Length(m);
  tuples := k -> Tuples(ne, k);
  # matrix of d^k : C^k -> C^{k+1}, rows indexed by (tuple, coordinate)
  Mat := function(k)
    local src, tgt, pos, M, t, j, c, row, u, sgn, i, args, val, p, add;
    src := tuples(k); tgt := tuples(k+1);
    pos := function(tup) return Position(src, tup); end;
    M := NullMat(Length(src)*r, Length(tgt)*r);
    for j in [1..Length(tgt)] do
      u := tgt[j];
      # d f(u) = u1 . f(u2..) + sum_i (-1)^i f(.., u_i u_{i+1}, ..) + (-1)^{k+1} f(u1..uk)
      add := function(tup, sgn, mat)  # adds sgn * f(tup) * mat to column block j
        local p, a, b;
        if ForAny(tup, x -> x = One(Q)) then return; fi;
        p := pos(tup);
        for a in [1..r] do for b in [1..r] do
          M[(p-1)*r + a][(j-1)*r + b] := M[(p-1)*r + a][(j-1)*r + b] + sgn * mat[a][b];
        od; od;
      end;
      if k = 0 then
        # d a (x) = x.a - a ; C^0 = A, single "tuple" []
        for c in [1..r] do for i in [1..r] do
          M[c][(j-1)*r + i] := M[c][(j-1)*r + i] + T(u[1])[c][i] - IdentityMat(r)[c][i];
        od; od;
      else
        add(u{[2..k+1]}, 1, T(u[1]));
        for i in [1..k] do
          args := Concatenation(u{[1..i-1]}, [u[i]*u[i+1]], u{[i+2..k+1]});
          add(args, (-1)^i, IdentityMat(r));
        od;
        add(u{[1..k]}, (-1)^(k+1), IdentityMat(r));
      fi;
    od;
    return M;
  end;
  D := function(k) local len; len := Length(tuples(k)); 
    return DiagonalMat(Concatenation(List([1..len], i -> m))); end;
  # kernel of d^n
  Ms := Mat(n);
  ns := NullspaceIntMat(Concatenation(Ms, D(n+1)));
  L := List(ns, v -> v{[1..Length(Ms)]});
  L := Concatenation(L, D(n));
  L := Filtered(L, v -> not IsZero(v));
  if L = [] then return []; fi;
  B := Filtered(HermiteNormalFormIntegerMat(L), v -> not IsZero(v));
  if n = 0 then im := D(0); else im := Concatenation(Mat(n-1) , D(n)); fi;
  im := Filtered(im, v -> not IsZero(v));
  if im = [] then coeffs := [ListWithIdenticalEntries(Length(B), 0)];
  else coeffs := List(im, v -> SolutionIntMat(B, v)); fi;
  if fail in coeffs then Error("image not in kernel"); fi;
  ed := ElementaryDivisorsMat(coeffs);
  nb := Length(B);
  ed := Concatenation(ed, ListWithIdenticalEntries(nb - Length(ed), 0));
  return Filtered(ed, d -> d <> 1);   # abelian invariants; 0 means Z
end;

# The group G_f on A x Q, (a,x)(b,y) = (a + x.b + f(x,y), xy), x.b = b*T(x);
# returned as the permutation group of right multiplications (regular if f is a cocycle).
CocycleElements := function(Q, m)
  return Cartesian(List(Cartesian(List(m, k -> [0..k-1])), v -> v), AsList(Q));
end;
CocycleMult := function(m, T, f)
  return function(p1, p2) local a;
    a := p1[1] + p2[1] * T(p1[2]) + f(p1[2], p2[2]);
    return [List([1..Length(m)], i -> a[i] mod m[i]), p1[2] * p2[2]];
  end;
end;
CocycleGroup := function(Q, m, T, f)
  local E, mult;
  E := CocycleElements(Q, m); mult := CocycleMult(m, T, f);
  return Group(List(E, g -> PermList(List(E, h -> Position(E, mult(h, g))))));
end;
CocycleGroupA := function(Q, m, T, f)   # [G_f, image of A]
  local E, mult, perms;
  E := CocycleElements(Q, m); mult := CocycleMult(m, T, f);
  perms := List(E, g -> PermList(List(E, h -> Position(E, mult(h, g)))));
  return [Group(perms), Group(perms{Filtered([1..Length(E)], i -> E[i][2] = One(Q))})];
end;
IsAssoc := function(Q, m, T, f)
  local E, mult;
  E := CocycleElements(Q, m); mult := CocycleMult(m, T, f);
  return ForAll(E, a -> ForAll(E, b -> ForAll(E, c -> mult(mult(a, b), c) = mult(a, mult(b, c)))));
end;
# cyclic Q = C_n = <t> as a perm group; exponent of an element
CycQ := n -> CyclicGroup(IsPermGroup, n);;
ExpOf := function(Q, x) local t; t := GeneratorsOfGroup(Q)[1];
  if Size(Q) = 1 then return 0; fi; return First([0..Size(Q)-1], k -> t^k = x); end;
Carry := function(Q, a)  # carry cocycle f_a on Q = C_n, values a (a vector)
  local n; n := Size(Q);
  return function(x, y) if ExpOf(Q, x) + ExpOf(Q, y) >= n then return a; else return 0 * a; fi; end;
end;
MulAct := function(Q, u) return x -> [[u^ExpOf(Q, x)]]; end;   # t acts on Z/m by a -> u a

P("\n===== 01-extension-problem.md");
P("grp.extensions.pair-two-ways-to-differ: lesson (1 2)(1 2 3)(1 2)^-1 = ", (1,2,3)^(1,2),
  "; (1 2 3)^-1 = ", (1,2,3)^-1, "; each transposition t gives ", List([(1,2),(1,3),(2,3)], t -> (1,2,3)^t),
  "; C6 ~ S3? ", IdGroup(CG(6)) = IdGroup(SymmetricGroup(3)), "; C4 ~ V4? ", IdGroup(CG(4)) = IdGroup(V4),
  "; squares in C4 of 1,3: ", List([1,3], x -> (2*x) mod 4), "; exponent of V4 ", Exponent(V4));
ShowExt("grp.extensions.eg-extensions-of-c2-by-c2 (C2 by C2)", CG(2), CG(2));;
ShowExt("grp.extensions.eg-c9-two-ways (C3 by C3)", CG(3), CG(3));;
P("grp.extensions.eg-c9-two-ways: u in (Z/9)^* with u=1 mod 3 and -u=1 mod 3: ",
  Filtered([1,2,4,5,7,8], u -> u mod 3 = 1 and (-u) mod 3 = 1));
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);;
VV := Group((1,2)(3,4),(1,3)(2,4));;
P("grp.extensions.eg-outer-action: |Aut(A4)| = ", Size(AutomorphismGroup(A4)), ", |Inn(A4)| = ",
  Size(InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(A4))),
  "; lesson (1 2)(1 2 3)(1 2)^-1 = ", (1,2,3)^(1,2), "; (123),(132) conjugate in A4? ",
  IsConjugate(A4, (1,2,3), (1,3,2)), "; conjugates of (1 2 3) by V (lesson v x v^-1 = x^v) ",
  Set(List(VV, v -> (1,2,3)^v)), "; class of (1 2 3) in A4 ", Set(ConjugacyClass(A4, (1,2,3))),
  "; V*<(123)> = A4? ", Size(Set(List(Cartesian(AsList(VV), AsList(Group((1,2,3)))), p -> p[1]*p[2]))) = 12,
  "; element orders S4 ", Set(List(S4, Order)), " A4xC2 ", Set(List(DirectProduct(A4, CG(2)), Order)));
# D4 = <r,s>, r=(1,2,3,4), s=(2,4); lesson products right-to-left
r := (1,2,3,4);; s := (2,4);; D4 := Group(r, s);;
LP := l -> Product(Reversed(l));;
K := Group(r^2, s);;
P("grp.extensions.eg-outer-action (D4): K = {e,r^2,s,r^2 s} = ", Set(K) = Set([(), r^2, s, LP([r^2,s])]),
  ", normal ", IsNormal(D4, K), "; r r^2 r^-1 = r^2? ", (r^2)^r = r^2, "; r s r^-1 = r^2 s? ", s^r = LP([r^2, s]),
  " ; r (r^2 s) r^-1 = s? ", LP([r^2,s])^r = s);
P("grp.extensions.false-kernel-and-quotient-determine-group: numbers of groups of orders 1..4: ",
  List([1..4], NrSmallGroups), "; C4, V4 have normal C2 with quotient C2: ",
  List([CG(4), V4], G -> ForAny(NormalSubgroups(G), N -> Size(N) = 2)));
# least order witnesses: sweep groups of order <= 8 for pairs (G,N),(G',N') with N~N', G/N~G'/N', G!~G'
WitnessOrdersKQ := function(maxn)
  local n, data, G, N, found, i, j;
  found := [];
  for n in [1..maxn] do
    data := [];
    for G in AllSmallGroups(n) do
      for N in NormalSubgroups(G) do
        Add(data, [IdGroup(N), IdGroup(FactorGroup(G, N)), IdGroup(G)]);
      od;
    od;
    if ForAny(data, x -> ForAny(data, y -> x[1] = y[1] and x[2] = y[2] and x[3] <> y[3])) then Add(found, n); fi;
  od;
  return found;
end;
P("grp.extensions.false-kernel-and-quotient-determine-group: orders <= 9 with a witness: ", WitnessOrdersKQ(9));
d := ShowExt("grp.extensions.false-isomorphic-middle-groups-equivalent (V4 by C2)", V4, CG(2));;
# Least order: for every (N,Q) with |N||Q| <= 7, is there at most one class per middle group?
mx := 0;;
for n in [1..7] do for N in AllSmallGroups(n) do for m in [1..QuoInt(7, n)] do for Q in AllSmallGroups(m) do
  d2 := ExtData(N, Q);
  mx := Maximum(Concatenation([mx], List(d2, r -> r.classes)));
od; od; od; od;
P("grp.extensions.false-isomorphic-middle-groups-equivalent: max classes on one middle group over all N,Q with |N||Q|<=7: ", mx);
C42 := AbelianGroup(IsPermGroup, [4, 2]);;
x := C42.1;; y := C42.2;; Kc := Group(x^2, y);;
Ac := AutomorphismGroup(C42);;
P("grp.extensions.false-isomorphic-middle-groups-equivalent: C4xC2 elements of order<=2 form K ~ ",
  SD(Group(Filtered(AsList(C42), g -> g^2 = ()))), ", outside squares ", Set(List(Filtered(AsList(C42), g -> not g in Kc), g -> g^2)),
  " (x^2=", x^2, "); image of Stab_Aut(K) in Sym(K\\{e}) has order ",
  Size(Image(ActionHomomorphism(Stabilizer(Ac, Kc, function(K,a) return Image(a,K); end), Difference(AsList(Kc), [()]), OnPoints))),
  "; every automorphism fixes x^2: ", ForAll(GeneratorsOfGroup(Ac), a -> Image(a, x^2) = x^2));
ShowExt("  (C2 by C3)", CG(2), CG(3));; ShowExt("  (C3 by C2)", CG(3), CG(2));;
P("  S3 normal subgroups of order 2: ", Number(NormalSubgroups(SymmetricGroup(3)), N -> Size(N) = 2));
# false-isomorphic-kernels-isomorphic-quotients
N1 := Group(x^2);; M1 := Group(y);;
P("grp.extensions.false-isomorphic-kernels-isomorphic-quotients: C4xC2/<(2,0)> = ", SD(C42/N1),
  ", C4xC2/<(0,1)> = ", SD(C42/M1), "; dual: <(1,0)>=", SD(Group(x)), " quotient ", SD(C42/Group(x)),
  ", {0,(2,0),(0,1),(2,1)}=", SD(Kc), " quotient ", SD(C42/Kc));
WitIsoKer := function(maxn, dual)
  local n, G, Ns, found, A, B;
  found := [];
  for n in [1..maxn] do for G in AllSmallGroups(n) do
    Ns := NormalSubgroups(G);
    for A in Ns do for B in Ns do
      if not dual and IdGroup(A) = IdGroup(B) and IdGroup(G/A) <> IdGroup(G/B) then AddSet(found, n); fi;
      if dual and IdGroup(G/A) = IdGroup(G/B) and IdGroup(A) <> IdGroup(B) then AddSet(found, n); fi;
    od; od;
  od; od;
  return found;
end;
P("  orders <= 12 with a witness: statement ", WitIsoKer(12, false), ", dual ", WitIsoKer(12, true));
# five lemma witnesses on V4 = <n> x <t>
nn := (1,2);; tt := (3,4);;
th1 := GroupHomomorphismByImages(V4, V4, [nn, tt], [(), tt]);;
th2 := GroupHomomorphismByImages(V4, V4, [nn, tt], [nn, ()]);;
P("grp.extensions.false-five-lemma-kernel-into-kernel: theta(n),theta(t),theta(tn) = ", [Image(th1, nn), Image(th1, tt), Image(th1, nn*tt)],
  " injective ", IsInjective(th1), "; pi o theta = pi (t-coordinate kept): ", ForAll(V4, g -> (Image(th1,g) in Group(nn)) = (g in Group(nn))));
P("grp.extensions.false-five-lemma-without-quotient: theta(n),theta(t),theta(tn) = ", [Image(th2, nn), Image(th2, tt), Image(th2, nn*tt)],
  " injective ", IsInjective(th2), "; theta(t) in iota(N)? ", Image(th2, tt) in Group(nn));
# lifts: S3 x C2; kappa_{s(q)}^2 = conj by (123)^2 = (132)
S3 := SymmetricGroup(3);;
P("grp.extensions.false-lifts-give-an-action: (1 2 3)^2 = ", (1,2,3)^2, ", central in S3? ", (1,3,2) in Centre(S3),
  "; c_(132) moves ", Number(S3, g -> g^(1,3,2) <> g), " elements");
# Exercises
Q8g := Q8();;
qi := Q8g.1;; qj := Q8g.2;;
P("x.grp.extensions.extension-problem.01: (a) s r s^-1 = r^-1? ", r^s = r^-1,
  " (b) Q8 (pc): j i j^-1 = i^-1? ", qj*qi*qj^-1 = qi^-1, " (Q8 generators orders ", [Order(qi), Order(qj)], ", <i> normal ", IsNormal(Q8g, Group(qi)), ")",
  " (c) C4xC2 abelian ", IsAbelian(C42), "; involutions D4 ", Number(D4, g -> Order(g) = 2), " Q8 ", Number(Q8g, g -> Order(g) = 2),
  "; squares of elements of Q8 outside <i>: ", Set(List(Filtered(AsList(Q8g), g -> not g in Group(qi)), g -> g^2)), " (-1 = ", qi^2, ")");
P("x.grp.extensions.extension-problem.03:");
for G in AllSmallGroups(8) do
  P("   ", SD(G), ": ", Set(List(Filtered(NormalSubgroups(G), N -> Size(N) in [2, 4]), N -> [SD(N), SD(G/N)])));
od;
d := ExtData(CG(3), CG(3));;
P("x.grp.extensions.extension-problem.04: self-equivalences of the extensions of C3 by C3 on C9: ",
  First(d, r -> r.id = [9,1]).selfeq, "; homs C3->C3: ", Length(AllHomomorphisms(CG(3), CG(3))),
  "; u in Z/9 with u=1 mod 3: ", Filtered([0..8], u -> u mod 3 = 1));
# Ex 5: iota sends a,b,c to r^2,s,r^2 s; iota' sends a,b,c to s,r^2,r^2 s; r acts by x -> x^(r^-1)?? lesson r x r^-1 = x^r
act := List([r^2, s, LP([r^2,s])], z -> z^r);;
P("x.grp.extensions.extension-problem.05: conjugation by r on (r^2, s, r^2 s) gives ", act = [r^2, LP([r^2,s]), s],
  " (r^2 fixed, s<->r^2 s): through iota q fixes a, swaps b,c; through iota' q fixes b, swaps a,c");
# Ex 6: least order of G non-nilpotent with N, G/N nilpotent
least := fail;;
for n in [1..12] do
  if least = fail and ForAny(AllSmallGroups(n), G -> not IsNilpotent(G) and
     ForAny(NormalSubgroups(G), N -> IsNilpotent(N) and IsNilpotent(G/N))) then least := n; fi;
od;
P("x.grp.extensions.extension-problem.06: least order ", least, "; S3: A3 nilpotent ", IsNilpotent(AlternatingGroup(3)),
  ", S3 nilpotent ", IsNilpotent(S3), ", Z(S3) = ", Size(Centre(S3)));
P("x.grp.extensions.extension-problem.09 (n<=60 only; arithmetic): n with -x=x mod n for all x: ",
  Filtered([1..60], n -> ForAll([0..n-1], x -> (-x - x) mod n = 0)));
P("x.grp.extensions.extension-problem.10: |Aut(C2)| = ", Size(AutomorphismGroup(CG(2))),
  "; C4 ~ C2xC2? ", IdGroup(CG(4)) = IdGroup(V4));
ShowExt("x.grp.extensions.extension-problem.12 (C2 by C4)", CG(2), CG(4));;
ShowExt("x.grp.extensions.extension-problem.13 (V4 by C2)", V4, CG(2));;
for p in [2, 3, 5] do
  ShowExt(Concatenation("x.grp.extensions.extension-problem.14 (C", String(p), " by C", String(p), ")"), CG(p), CG(p));;
od;
P("x.grp.extensions.extension-problem.17 (remark): |Out(C2)| = 1; classes of C2 by C2 = ",
  Sum(ExtData(CG(2), CG(2)), r -> r.classes));
# count-classes theorem: the index formula against the orbit count, a sweep
bad := 0;; cnt := 0;;
for n in [1..8] do for N in AllSmallGroups(n) do for m in [2..QuoInt(16, n)] do for Q in AllSmallGroups(m) do
  if n > 1 then
    for r0 in ExtData(N, Q) do cnt := cnt + 1; if r0.rho <> r0.classes then bad := bad + 1; fi; od;
  fi;
od; od; od; od;
P("grp.extensions.count-classes-on-a-middle-group: sweep over all N,Q with |N||Q| <= 16, |N|,|Q| >= 2: ",
  cnt, " (N,Q,G) cases, index formula <> orbit count in ", bad);

Print("#time ", Runtime(), "\n");
P("\n===== 02-split-extensions.md");
rot := Group(r);;
P("grp.extensions.pair-d4-and-q8-over-c4: complements of <r> in D4: ", NrComplements(D4, rot),
  "; complements of <i> in Q8: ", NrComplements(Q8g, Group(qi)), "; orders of elements of Q8 outside <i>: ",
  Set(List(Filtered(AsList(Q8g), g -> not g in Group(qi)), Order)), "; every g outside <r> inverts r: ",
  ForAll(Filtered(AsList(D4), g -> not g in rot), g -> r^g = r^-1));
H4 := Stabilizer(S4, 4);;
CV := Complements(S4, VV);;
P("grp.extensions.eg-s4-over-v4: V normal ", IsNormal(S4, VV), "; complements of V: ", Length(CV),
  ", equal to the point stabilisers: ", Set(CV) = Set(List([1..4], i -> Stabilizer(S4, i))),
  ", conjugacy classes ", Length(ComplementClassesRepresentatives(S4, VV)), ", normal ones ", Number(CV, K -> IsNormal(S4, K)),
  "; H4 ~ ", SD(H4));
S3C2 := DirectProduct(S3, CG(2));;
NS := Image(Embedding(S3C2, 1));;
CS := Complements(S3C2, NS);;
P("grp.extensions.eg-s3-times-c2: complements of S3 x 0: ", Length(CS), ", normal ones ", Number(CS, K -> IsNormal(S3C2, K)),
  "; conjugation by (1 2) moves ", Number(S3, g -> g^(1,2) <> g), " of 6 elements of S3");
P("grp.extensions.false-every-extension-splits: complements of {0,2} in C4: ", NrComplements(CG(4), Group((1,3)(2,4))),
  "; least order of (G,N) with N normal without a complement: ",
  First([1..8], n -> ForAny(AllSmallGroups(n), G -> ForAny(NormalSubgroups(G), N -> ComplementClassesRepresentatives(G, N) = []))));
P("grp.extensions.false-split-means-direct: complements of A3 in S3: ", NrComplements(S3, AlternatingGroup(3)),
  "; least order of (G,N) with N complemented but no normal complement: ",
  First([1..12], n -> ForAny(AllSmallGroups(n), G -> ForAny(NormalSubgroups(G), N ->
     ComplementClassesRepresentatives(G, N) <> [] and not ForAny(ComplementClassesRepresentatives(G, N), K -> IsNormal(G, K))))));
Nx := Group(x);; Mx := Group(x^2);;
P("grp.extensions.false-complement-passes-down: C4xC2: complements of <(1,0)> ", NrComplements(C42, Nx),
  ", of <(2,0)> ", NrComplements(C42, Mx), "; subgroups of order 4: ", Number(AllSubgroups(C42), H -> Size(H) = 4),
  ", all contain (2,0): ", ForAll(Filtered(AllSubgroups(C42), H -> Size(H) = 4), H -> x^2 in H),
  "; D4: complements of <r> ", NrComplements(D4, rot), ", of <r^2> ", NrComplements(D4, Group(r^2)),
  "; r^2 in all three subgroups of order 4: ", ForAll(Filtered(AllSubgroups(D4), H -> Size(H) = 4), H -> r^2 in H));
LeastPassDown := function(maxn)
  local n, G, Ns, N, M;
  for n in [1..maxn] do for G in AllSmallGroups(n) do
    Ns := NormalSubgroups(G);
    for N in Ns do
      if N <> G and ComplementClassesRepresentatives(G, N) <> [] then
        for M in Ns do
          if IsSubgroup(N, M) and ComplementClassesRepresentatives(G, M) = [] then return [n, IdGroup(G)]; fi;
        od;
      fi;
    od;
  od; od;
  return fail;
end;
P("  least order of a witness (N proper normal, complemented; M <= N normal, not): ", LeastPassDown(12));
Hm := function(x, y, z) return [[1, x, z], [0, 1, y], [0, 0, 1]]; end;;
HX := Hm(1,0,0);; HY := Hm(0,1,0);; HZ := Hm(0,0,1);;
P("grp.extensions.false-free-abelian-quotient-splits: product formula on a grid: ",
  ForAll(Tuples([-2..2], 6), v -> Hm(v[1],v[2],v[3]) * Hm(v[4],v[5],v[6]) = Hm(v[1]+v[4], v[2]+v[5], v[3]+v[6]+v[1]*v[5])),
  "; (XZ^a)^-1 (YZ^b)^-1 (XZ^a)(YZ^b) = Z for a,b in [-3..3]: ",
  ForAll(Tuples([-3..3], 2), ab -> (HX*HZ^ab[1])^-1 * (HY*HZ^ab[2])^-1 * (HX*HZ^ab[1]) * (HY*HZ^ab[2]) = HZ));
# Ex 1: sections, normalised sections, homomorphic sections, for G/N of order 2
Sections := function(G, N)
  local hom, Qg, q, Cs, homo;
  hom := NaturalHomomorphismByNormalSubgroup(G, N); Qg := Image(hom);
  q := First(AsList(Qg), y -> y <> One(Qg));
  Cs := Filtered(AsList(G), g -> Image(hom, g) = q);
  homo := Number(Cs, g -> IsOne(g^2));   # s(e)=e, s(q)=g: homomorphic iff g^2 = e
  return [Size(N) * Length(Cs), Length(Cs), homo];
end;
P("x.grp.extensions.split-extensions.01: (a) ", Sections(CG(4), Group((1,3)(2,4))), " (b) ", Sections(S3, AlternatingGroup(3)),
  " (c) ", Sections(C42, Nx), "  [sections, normalised, homomorphic]");
P("x.grp.extensions.split-extensions.03: D4: ", List(NormalSubgroups(D4), N -> [Size(N), SD(N), NrComplements(D4, N)]),
  "; Q8: ", List(NormalSubgroups(Q8g), N -> [Size(N), NrComplements(Q8g, N)]),
  "; conjugacy classes of complements of <r>: ", List(ComplementClassesRepresentatives(D4, rot), K -> Set(List(ConjugacyClassSubgroups(D4, K), H -> Elements(H)))));
P("x.grp.extensions.split-extensions.04: (a) S_n, n=2..7, A_n complemented: ",
  List([2..7], n -> ComplementClassesRepresentatives(SymmetricGroup(n), AlternatingGroup(n)) <> []),
  "; (b) SL complemented in GL_n(q) for (n,q) in (1,2),(2,2),(2,3),(2,4),(2,5),(3,2),(3,3): ",
  List([[1,2],[2,2],[2,3],[2,4],[2,5],[3,2],[3,3]], nq -> ComplementClassesRepresentatives(GL(nq[1],nq[2]), SL(nq[1],nq[2])) <> []),
  "; diag(a,1) section is a homomorphism with det = a in GL(2,5): ",
  ForAll(Tuples(Filtered(AsList(GF(5)), a -> a <> 0*Z(5)), 2), ab -> DiagonalMat([ab[1],Z(5)^0])*DiagonalMat([ab[2],Z(5)^0]) = DiagonalMat([ab[1]*ab[2],Z(5)^0])
     and DeterminantMat(DiagonalMat([ab[1],Z(5)^0])) = ab[1]));
a5 := (1,2);; b5 := (3,4);;
P("x.grp.extensions.split-extensions.05: (c) V4 complements of <a>: ", List(Complements(V4, Group(a5)), Elements), " conjugate? ",
  Length(ComplementClassesRepresentatives(V4, Group(a5))) = 1,
  "; (d) H=<(1,1)>: N meet H = ", Elements(Intersection(Nx, Group(x*y))), ", complements in H: ", NrComplements(Group(x*y), Intersection(Nx, Group(x*y))));
# sweep (a) and (b)
bad := 0;; cnt := 0;;
for n in [1..24] do for G in AllSmallGroups(n) do
  for N in NormalSubgroups(G) do
    Ks := ComplementClassesRepresentatives(G, N);
    if Ks <> [] then
      cnt := cnt + 1;
      if Length(Set(List(Ks, IdGroup))) > 1 then bad := bad + 1; fi;
      for M in Filtered(NormalSubgroups(G), M -> IsSubgroup(N, M)) do
        hom := NaturalHomomorphismByNormalSubgroup(G, M);
        if ComplementClassesRepresentatives(Image(hom), Image(hom, N)) = [] then bad := bad + 1; fi;
      od;
    fi;
  od;
od; od;
P("  sweep of (a) and (b) over all groups of order <= 24: ", cnt, " complemented normal subgroups, failures ", bad);
SL23 := SL(2,3);;
Zs := Centre(SL23);;
P("x.grp.extensions.split-extensions.06: |SL(2,3)| = ", Size(SL23), ", |GL(2,3)| = ", Size(GL(2,3)), ", centre {I,-I}: ", Elements(Zs) = [One(SL23), -One(SL23)],
  ", quotient ", SD(SL23/Zs), ", complements ", NrComplements(SL23, Zs), ", involutions ", Number(SL23, g -> Order(g) = 2),
  ", kernel of action on the 4 lines ", Size(Kernel(ActionHomomorphism(SL23, Set(List(Filtered(GF(3)^2, v -> not IsZero(v)), v -> Set([v, -v]))), OnSets))),
  "; C2 x A4 involutions ", Number(DirectProduct(CG(2), A4), g -> Order(g) = 2));
P("x.grp.extensions.split-extensions.09: sweep n <= 60 (subgroup of order d in C_n complemented iff gcd(d,n/d)=1): failures ",
  Number(Concatenation(List([1..60], n -> List(DivisorsInt(n), d -> [n, d]))), nd ->
    (ComplementClassesRepresentatives(CG(nd[1]), First(AllSubgroups(CG(nd[1])), H -> Size(H) = nd[2])) <> []) <> (Gcd(nd[2], nd[1]/nd[2]) = 1)));
bad := 0;; cnt := 0;;
for n in [2,3,4,5,7,8,9,16,25,27,32,49,81] do for G in AllSmallGroups(n) do
  for N in Filtered(NormalSubgroups(G), N -> IsPrimeInt(Size(N))) do
    cnt := cnt + 1;
    if (ComplementClassesRepresentatives(G, N) <> []) = IsSubgroup(FrattiniSubgroup(G), N) then bad := bad + 1; fi;
  od;
od; od;
P("x.grp.extensions.split-extensions.10: sweep over p-groups of order <= 81 except 64 (p^k for p=2,3,5,7): ", cnt, " normal subgroups of order p, failures ", bad,
  "; Phi(D4) = <r^2>: ", FrattiniSubgroup(D4) = Group(r^2), "; Phi(C4xC2) = <(2,0)>: ", FrattiniSubgroup(C42) = Mx);
P("x.grp.extensions.split-extensions.12: n, |Z(D_n)|, complements of Z(D_n), D_n ~ C2 x D_{n/2}:");
for n in [3..12] do
  Dn := DihedralGroup(IsPermGroup, 2*n);
  P("   n=", n, ": |Z|=", Size(Centre(Dn)), " complements ", NrComplements(Dn, Centre(Dn)),
    " normal ", Number(Complements(Dn, Centre(Dn)), K -> IsNormal(Dn, K)),
    " ", (n mod 4 = 2 and IdGroup(Dn) = IdGroup(DirectProduct(CG(2), DihedralGroup(n)))));
od;
bad := 0;; cnt := 0;;
for n in [1..32] do for G in AllSmallGroups(n, IsAbelian, true) do
  for N in NormalSubgroups(G) do
    if IdGroup(DirectProduct(N, G/N)) = IdGroup(G) then
      cnt := cnt + 1; if ComplementClassesRepresentatives(G, N) = [] then bad := bad + 1; fi;
    fi;
  od;
od; od;
P("x.grp.extensions.split-extensions.13: sweep over abelian groups of order <= 32: ", cnt, " (G,N) with G ~ N x G/N, without complement: ", bad);

# ---- common definitions, restored before each lesson (earlier sections reuse these names)
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; S3 := SymmetricGroup(3);;
VV := Group((1,2)(3,4),(1,3)(2,4));;
r := (1,2,3,4);; s := (2,4);; D4 := Group(r, s);;
LP := l -> Product(Reversed(l));;
C42 := AbelianGroup(IsPermGroup, [4, 2]);;
x := C42.1;; y := C42.2;;
Q8g := Q8();; qi := Q8g.1;; qj := Q8g.2;;
Print("#time ", Runtime(), "\n");

P("\n===== 03-factor-sets.md");
P("grp.extensions.pair-carry-and-quaternion-signs: carry f(x,y) = s(x)+s(y)-s(x+y mod 10) on digits: values ",
  Set(List(Tuples([0..9], 2), xy -> xy[1] + xy[2] - ((xy[1] + xy[2]) mod 10))), ", f=10 iff x+y>=10: ",
  ForAll(Tuples([0..9], 2), xy -> (xy[1] + xy[2] - ((xy[1] + xy[2]) mod 10) = 10) = (xy[1] + xy[2] >= 10)),
  "; carry identity f(y,z)+f(x,y+z)=f(x,y)+f(x+y,z): ",
  "see next line");
fc := function(a, b) if a + b >= 10 then return 10; else return 0; fi; end;;
P("   carry cocycle identity on Z/10: ", ForAll(Tuples([0..9], 3), t -> fc(t[2], t[3]) + fc(t[1], (t[2]+t[3]) mod 10) = fc(t[1], t[2]) + fc((t[1]+t[2]) mod 10, t[3])));
m1 := qi^2;; qk := qi*qj;;
P("   Q8: i^2=j^2=k^2=-1 ", qi^2 = m1 and qj^2 = m1 and qk^2 = m1, ", ji=-k ", qj*qi = m1*qk, ", jk=i ", qj*qk = qi, ", kj=-i ", qk*qj = m1*qi,
  ", ki=j ", qk*qi = qj, ", ik=-j ", qi*qk = m1*qj);
sQ := [One(Q8g), qi, qj, qk];;
cosetOf := g -> First([1..4], t -> g = sQ[t] or g = m1*sQ[t]);;
P("   sign table f(x,y) (rows x = 1,i,j,k): ", List([1..4], a -> List([1..4], b -> function() local g; g := sQ[a]*sQ[b];
     if g = sQ[cosetOf(g)] then return "+"; else return "-"; fi; end())));
# eg-inverting-cyclic-index-two
P("grp.extensions.eg-inverting-cyclic-index-two: m, H^2(C2, Z/m sign), groups of the carry classes a in A^Q, involution counts:");
C2q := CycQ(2);;
for mm in [3..12] do
  G0 := CocycleGroup(C2q, [mm], MulAct(C2q, -1), Carry(C2q, [0]));
  line := [mm, Coh(C2q, [mm], MulAct(C2q, -1), 2), SD(G0), Number(G0, g -> Order(g) = 2)];
  if mm mod 2 = 0 then
    G1 := CocycleGroup(C2q, [mm], MulAct(C2q, -1), Carry(C2q, [mm/2]));
    Append(line, [SD(G1), IdGroup(G1) = IdGroup(QuaternionGroup(2*mm)), Number(G1, g -> Order(g) = 2)]);
  fi;
  P("   ", line);
od;
fbad := function(x, y) if x <> One(C2q) and y <> One(C2q) then return [1]; else return [0]; fi; end;;
mlt := CocycleMult([3], MulAct(C2q, -1), fbad);; tq := C2q.1;;
P("grp.extensions.false-any-function-is-a-factor-set: ((0,t)(0,t))(0,t) = ", mlt(mlt([[0], tq], [[0], tq]), [[0], tq]),
  ", (0,t)((0,t)(0,t)) = ", mlt([[0], tq], mlt([[0], tq], [[0], tq])), "; associative? ", IsAssoc(C2q, [3], MulAct(C2q, -1), fbad),
  "; values v of f(t,t) giving a cocycle: ", Filtered([0..2], v -> IsAssoc(C2q, [3], MulAct(C2q, -1),
     function(x, y) if x <> One(C2q) and y <> One(C2q) then return [v]; else return [0]; fi; end)));
P("grp.extensions.false-nonzero-factor-set-means-nonsplit: Z/6: f_s(t,t)=1+1-0 = ", (1+1) mod 6, ", f_s'(t,t) = ", (3+3) mod 6,
  ", {0,3} complement of {0,2,4}: ", NrComplements(CG(6), Group((1,3,5)(2,4,6))) > 0, ", (dc)(t,t) with c(t)=4: ", (4+4) mod 6,
  "; A=Q=C2: coboundaries 2c(t) for c(t) in Z/2: ", Set(List([0,1], c -> (2*c) mod 2)));
P("grp.extensions.false-classes-count-groups: C3 by C3 (trivial action): ", Central(CG(3), CG(3)),
  "; V4 by C2 trivial: ", Central(V4, CG(2)), "; C2 by V4: ", Central(CG(2), V4),
  "; orders < 8: C2 by C2 ", ByAction(CG(2), CG(2)), ", C3 by C2 ", ByAction(CG(3), CG(2)), ", C2 by C3 ", ByAction(CG(2), CG(3)));
swap := x -> PermutationMat(x, 2);;  # C2 = <(1,2)> swaps coordinates
P("grp.extensions.false-h2-ignores-the-action: H^2(C2, V4) trivial ", Coh(C2q, [2,2], x -> IdentityMat(2), 2), ", swap ", Coh(C2q, [2,2], swap, 2),
  "; extensions of V4 by C2 per action: ", ByAction(V4, CG(2)));
# Ex 1
fs := function(sec) return List(Tuples([0,1,2], 2), xy -> (sec[xy[1]+1] + sec[xy[2]+1] - sec[((xy[1]+xy[2]) mod 3) + 1]) mod 9); end;;
P("x.grp.extensions.factor-sets.01: pairs (x,y) in order ", Tuples([0,1,2], 2), "; (a) f_s ", fs([0,1,2]), " (b) f_s' ", fs([0,4,2]),
  " (c) c=s'-s ", [0,3,0], " dc ", List(Tuples([0,1,2], 2), xy -> ([0,3,0][xy[1]+1] + [0,3,0][xy[2]+1] - [0,3,0][((xy[1]+xy[2]) mod 3)+1]) mod 9),
  " (d) f(t,t)+f(t^2,t): ", [(fs([0,1,2])[5] + fs([0,1,2])[8]) mod 9, (fs([0,4,2])[5] + fs([0,4,2])[8]) mod 9]);
P("x.grp.extensions.factor-sets.02: (a) H^2 ", Coh(C2q, [4], MulAct(C2q, 1), 2), " groups ", List([0,1], a -> SD(CocycleGroup(C2q, [4], MulAct(C2q, 1), Carry(C2q, [a])))),
  "; (b) H^2 ", Coh(C2q, [4], MulAct(C2q, -1), 2), " groups ", List([0,2], a -> SD(CocycleGroup(C2q, [4], MulAct(C2q, -1), Carry(C2q, [a])))),
  "; (c) H^2 ", Coh(C2q, [2,2], x -> IdentityMat(2), 2), " groups ", List([[0,0],[1,0],[0,1],[1,1]], a -> SD(CocycleGroup(C2q, [2,2], x -> IdentityMat(2), Carry(C2q, a)))),
  "; (d) H^2 ", Coh(C2q, [2,2], swap, 2), " group ", SD(CocycleGroup(C2q, [2,2], swap, Carry(C2q, [0,0]))),
  "; elements of order 2 in Aut(V4): ", Number(AutomorphismGroup(V4), g -> Order(g) = 2));
P("x.grp.extensions.factor-sets.03: H^2(C2, Z) trivial ", Coh(C2q, [0], MulAct(C2q, 1), 2), ", sign ", Coh(C2q, [0], MulAct(C2q, -1), 2), " (0 means Z)");
P("x.grp.extensions.factor-sets.04: H^2(C2,-): V4 swap ", Coh(C2q, [2,2], swap, 2), ", Z/8 by 3 ", Coh(C2q, [8], MulAct(C2q, 3), 2),
  ", Z/8 by 5 ", Coh(C2q, [8], MulAct(C2q, 5), 2), ", Z/2 ", Coh(C2q, [2], MulAct(C2q, 1), 2), ", Z/4 by 1 ", Coh(C2q, [4], MulAct(C2q, 1), 2),
  ", Z/4 by -1 ", Coh(C2q, [4], MulAct(C2q, -1), 2));
f61 := function(x, y) if x <> One(C2q) and y <> One(C2q) then return [1]; else return [0]; fi; end;;
P("x.grp.extensions.factor-sets.06: f(t,t)=1 on Z/4 with inversion a cocycle? ", IsAssoc(C2q, [4], MulAct(C2q, -1), f61),
  "; t.f(t,t) + f(t,e) = ", (-1) mod 4, " vs f(t,t)+f(e,t) = 1; values v allowed: ",
  Filtered([0..3], v -> IsAssoc(C2q, [4], MulAct(C2q, -1), function(x, y) if x <> One(C2q) and y <> One(C2q) then return [v]; else return [0]; fi; end)),
  "; groups for u^2=2, 0: ", SD(CocycleGroup(C2q, [4], MulAct(C2q, -1), Carry(C2q, [2]))), ", ", SD(CocycleGroup(C2q, [4], MulAct(C2q, -1), Carry(C2q, [0]))));
C3q := CycQ(3);;
P("x.grp.extensions.factor-sets.08: (a) f_a + f_b = f_{a+b} on C3 (pointwise): ",
  ForAll(Tuples([0,1,2], 2), ab -> ForAll(Tuples(AsList(C3q), 2), xy -> (Carry(C3q, [ab[1]])(xy[1], xy[2]) + Carry(C3q, [ab[2]])(xy[1], xy[2])) mod 3
        = Carry(C3q, [(ab[1] + ab[2]) mod 3])(xy[1], xy[2]))),
  "; groups of f_0, f_1, f_2: ", List([0,1,2], a -> SD(CocycleGroup(C3q, [3], MulAct(C3q, 1), Carry(C3q, [a])))),
  "; (c) p=2,3,5: H^2(Cp,Cp) ", List([2,3,5], p -> Coh(CycQ(p), [p], MulAct(CycQ(p), 1), 2)), ", groups of f_a: ",
  List([2,3,5], p -> List([0..p-1], a -> SD(CocycleGroup(CycQ(p), [p], MulAct(CycQ(p), 1), Carry(CycQ(p), [a]))))));
# Ex 10: V4 = F2^2, trivial action, Q8 sign cocycle; is any cocycle in its class symmetric?
Vel := [[0,0],[1,0],[0,1],[1,1]] * Z(2)^0;;
fq8 := function(a, b) local g; g := sQ[a]*sQ[b]; if g = sQ[cosetOf(g)] then return 0; else return 1; fi; end;;  # indices 1..4 = 1,i,j,k
# identify V4 elements: 1->0, i->e1, j->e2, k->e1+e2
vi := v -> Position(Vel, v);;
Fq8 := function(u, v) return fq8(vi(u), vi(v)); end;;
cochains := Filtered(Tuples([0,1], 4), c -> c[1] = 0);;
symm := Number(cochains, c -> ForAll(Tuples(Vel, 2), uv -> (Fq8(uv[1], uv[2]) + c[vi(uv[1])] + c[vi(uv[2])] - c[vi(uv[1]+uv[2])]) mod 2
                               = (Fq8(uv[2], uv[1]) + c[vi(uv[2])] + c[vi(uv[1])] - c[vi(uv[2]+uv[1])]) mod 2));;
P("x.grp.extensions.factor-sets.10: |H^2(V4,Z/2)| invariants ", Coh(V4, [2], x -> [[1]], 2), "; Q8 sign table is a cocycle: ",
  ForAll(Tuples(Vel, 3), t -> (Fq8(t[2], t[3]) + Fq8(t[1], t[2]+t[3]) - Fq8(t[1], t[2]) - Fq8(t[1]+t[2], t[3])) mod 2 = 0),
  ", f(i,j), f(j,i) = ", [Fq8(Vel[2], Vel[3]), Fq8(Vel[3], Vel[2])], ", symmetric cocycles in its class: ", symm);
# Ex 11: C3 on Z/7 by 2
T7 := MulAct(C3q, 2);; tt3 := C3q.1;;
c11 := function(x) if x = tt3 then return 1; else return 0; fi; end;;
d11 := function(x, y) return (c11(x) + c11(y) * T7(x)[1][1] - c11(x*y)) mod 7; end;;
cnt := 0;; okid := true;; okstat := false;;
el3 := AsList(C3q);;
ne3 := Filtered(el3, g -> g <> One(C3q));;
for vals in Tuples([0..6], 4) do
  ff := function(a, b) if a = One(C3q) or b = One(C3q) then return 0; fi; return vals[2*(Position(ne3, a)-1) + Position(ne3, b)]; end;
  if ForAll(Tuples(el3, 3), t -> (T7(t[1])[1][1]*ff(t[2], t[3]) + ff(t[1], t[2]*t[3]) - ff(t[1], t[2]) - ff(t[1]*t[2], t[3])) mod 7 = 0) then
    cnt := cnt + 1;
    for g in el3 do
      if ff(g, g^-1) mod 7 <> (T7(g)[1][1] * ff(g^-1, g)) mod 7 then okid := false; fi;
      if ff(g, g^-1) <> ff(g^-1, g) then okstat := true; fi;
    od;
  fi;
od;
P("x.grp.extensions.factor-sets.11: 2^3 mod 7 = ", 2^3 mod 7, "; f(t,t^2) = ", d11(tt3, tt3^2), ", f(t^2,t) = ", d11(tt3^2, tt3),
  ", t.4 = ", (2*4) mod 7, "; all ", cnt, " normalised cocycles satisfy f(x,x^-1) = x.f(x^-1,x): ", okid, "; some has f(x,x^-1) <> f(x^-1,x): ", okstat);
C6q := CycQ(6);;
P("x.grp.extensions.factor-sets.12: H^2(C6, Z) ", Coh(C6q, [0], MulAct(C6q, 1), 2), "; Z^2/<(k,-6)> for k=0..5: ",
  List([0..5], k -> AbelianInvariantsOfList(Filtered(ElementaryDivisorsMat([[k, -6]]), d -> d <> 1))), " (rank-1 free part implicit; gcd ", List([0..5], k -> Gcd(k, 6)), ")");
# Ex 13 and theorem h2-of-cyclic: sweep C_n on Z/m, every action t -> u
bad := 0;; cnt := 0;;
for n in [2..6] do for mm in [2..10] do
  Qn := CycQ(n);
  for u in Filtered([1..mm-1], u -> Gcd(u, mm) = 1 and PowerMod(u, n, mm) = 1) do
    h2 := Coh(Qn, [mm], MulAct(Qn, u), 2);
    AQ := Filtered([0..mm-1], a -> (u*a - a) mod mm = 0);
    NA := Set(List([0..mm-1], a -> Sum([0..n-1], k -> u^k * a) mod mm));
    K := Filtered([0..mm-1], a -> Sum([0..n-1], k -> u^k * a) mod mm = 0);
    tA := Set(List([0..mm-1], a -> (u*a - a) mod mm));
    cnt := cnt + 1;
    # A^Q/N(A) is cyclic (subgroup quotient of cyclic) of order |A^Q|/|N(A)|
    if Product(h2) <> Length(AQ)/Length(NA) or Length(h2) > 1 or Length(K)/Length(tA) <> Length(AQ)/Length(NA) then bad := bad + 1; fi;
  od;
od; od;
P("grp.extensions.h2-of-cyclic + x.grp.extensions.factor-sets.13: sweep n<=6, m<=10, every action of C_n on Z/m: ", cnt,
  " modules; H^2 <> A^Q/N(A) or |K|/|(t-1)A| <> |A^Q|/|N(A)| in ", bad, "; |H^2(C2, Z/m, -1)| m=3..12: ", List([3..12], mm -> Product(Coh(C2q, [mm], MulAct(C2q, -1), 2))));
# carry cocycle sweep: f_a gives a group, which splits iff a in N(A)
bad := 0;; cnt := 0;;
for n in [2..6] do for mm in [2..8] do
  Qn := CycQ(n);
  for u in Filtered([1..mm-1], u -> Gcd(u, mm) = 1 and PowerMod(u, n, mm) = 1) do
    NA := Set(List([0..mm-1], a -> Sum([0..n-1], k -> u^k * a) mod mm));
    for a in Filtered([0..mm-1], a -> (u*a - a) mod mm = 0) do
      Ga := CocycleGroupA(Qn, [mm], MulAct(Qn, u), Carry(Qn, [a]));
      cnt := cnt + 1;
      if Size(Ga[1]) <> n*mm or (ComplementClassesRepresentatives(Ga[1], Ga[2]) <> []) <> (a in NA) then bad := bad + 1; fi;
    od;
  od;
od; od;
P("grp.extensions.h2-of-cyclic item 3: carry cocycles f_a, a in A^Q, C_n on Z/m, n<=6, m<=8: ", cnt, " cases; group of wrong order or (splits <> a in N(A)) in ", bad);
G16 := Filtered(AllSmallGroups(16), G -> ForAny(AsList(G), g -> Order(g) = 8));;
P("x.grp.extensions.factor-sets.14: groups of order 16 with an element of order 8: ", Length(G16), " ", List(G16, SD),
  "; [abelian, involutions]: ", List(G16, G -> [IsAbelian(G), Number(G, g -> Order(g) = 2)]),
  "; H^2(C2, Z/8, lambda) for lambda=1,3,5,7: ", List([1,3,5,7], l -> Coh(C2q, [8], MulAct(C2q, l), 2)));
G12 := Filtered(AllSmallGroups(12), G -> ForAny(NormalSubgroups(G), N -> Size(N) = 3 and IsCyclic(G/N)));;
P("x.grp.extensions.factor-sets.15: groups of order 12 with normal C3 and quotient C4: ", List(G12, SD),
  ", each has a C4 subgroup: ", List(G12, G -> ForAny(AsList(G), g -> Order(g) = 4)), "; H^2(C4, Z/3) trivial, inversion: ",
  Coh(CycQ(4), [3], MulAct(CycQ(4), 1), 2), Coh(CycQ(4), [3], MulAct(CycQ(4), -1), 2));

# ---- common definitions, restored before each lesson (earlier sections reuse these names)
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; S3 := SymmetricGroup(3);;
VV := Group((1,2)(3,4),(1,3)(2,4));;
r := (1,2,3,4);; s := (2,4);; D4 := Group(r, s);;
LP := l -> Product(Reversed(l));;
C42 := AbelianGroup(IsPermGroup, [4, 2]);;
x := C42.1;; y := C42.2;;
Q8g := Q8();; qi := Q8g.1;; qj := Q8g.2;;
Print("#time ", Runtime(), "\n");

P("\n===== 04-central-extensions.md");
m1 := qi^2;; qk := qi*qj;;
Kc := Group(x^2);;
P("grp.extensions.pair-q8-and-c4xc2-over-c2: C4xC2/<(2,0)> = ", SD(C42/Kc), ", doubles of lifts of (1,0),(0,1),(1,1): ",
  List([x, y, x*y], g -> List(RightCoset(Kc, g), h -> h^2 = ())), ", complements of <(2,0)>: ", NrComplements(C42, Kc),
  ", elements of order 2 outside K: ", Number(C42, g -> Order(g) = 2 and not g in Kc),
  "; Q8: lesson [g,h] = g h g^-1 h^-1: [i,j] = -1 ", qi*qj*qi^-1*qj^-1 = m1, ", [j,k] = -1 ", qj*qk*qj^-1*qk^-1 = m1, ", [k,i] = -1 ", qk*qi*qk^-1*qi^-1 = m1,
  ", [-i,j] = [i,j] ", (m1*qi)*qj*(m1*qi)^-1*qj^-1 = m1, ", [i,-i] = 1 ", IsOne(qi*(m1*qi)*qi^-1*(m1*qi)^-1),
  ", complements of Z(Q8): ", NrComplements(Q8g, Centre(Q8g)));
P("grp.extensions.central-extensions-of-c2-by-v4 (by extensions): ", Central(CG(2), V4));
# cocycle enumeration on F2^2: normalised functions on nonzero pairs (9 values)
Vel := [[0,0],[1,0],[0,1],[1,1]] * Z(2)^0;;
nz := Vel{[2..4]};;
mkf := vals -> function(u, v) if IsZero(u) or IsZero(v) then return 0*Z(2); fi; return vals[3*(Position(nz, u)-1) + Position(nz, v)]; end;;
allf := List(Tuples([0*Z(2), Z(2)^0], 9), mkf);;
cocyc := Filtered(allf, f -> ForAll(Tuples(Vel, 3), t -> f(t[2], t[3]) + f(t[1], t[2]+t[3]) = f(t[1], t[2]) + f(t[1]+t[2], t[3])));;
isbil := f -> ForAll(Tuples(Vel, 3), t -> f(t[1]+t[2], t[3]) = f(t[1], t[3]) + f(t[2], t[3]) and f(t[1], t[2]+t[3]) = f(t[1], t[2]) + f(t[1], t[3]));;
cob := Set(List(Filtered(Tuples([0*Z(2), Z(2)^0], 4), c -> IsZero(c[1])), c -> List(Tuples(Vel, 2), uv -> c[Position(Vel, uv[1])] + c[Position(Vel, uv[2])] + c[Position(Vel, uv[1]+uv[2])])));;
qf := f -> List(Vel{[2..4]}, v -> f(v, v));;
tab := List(cocyc, f -> qf(f));;
P("   normalised cocycles: ", Length(cocyc), ", all bilinear: ", ForAll(cocyc, isbil), "; coboundaries (as tables over Vel^2): ", Length(cob),
  " = {0, x1y2+x2y1}: ", cob = Set([List(Tuples(Vel, 2), uv -> 0*Z(2)), List(Tuples(Vel, 2), uv -> uv[1][1]*uv[2][2] + uv[1][2]*uv[2][1])]),
  "; b -> (b(x,x)) takes ", Length(Set(tab)), " values, each twice: ", ForAll(Set(tab), q -> Number(tab, t -> t = q) = 2));
# for each class: group from cocycle, its form, and elements of order 4 = lifts of x with q(x)=1
P("   form (values at e1,e2,e1+e2) -> middle group:");
for q in Set(tab) do
  f := cocyc[Position(tab, q)];
  G := CocycleGroup(Group((1,2),(3,4)), [2], x -> [[1]], function(a, b)   # Q = V4 perm; map to F2^2
         local va, vb; va := Vel[Position(AsList(Group((1,2),(3,4))), a)]; vb := Vel[Position(AsList(Group((1,2),(3,4))), b)];
         return [IntFFE(f(va, vb))]; end);
  P("     ", List(q, IntFFE), " ", SD(G), " elements of order 4: ", Number(G, g -> Order(g) = 4));
od;
P("   (Vel order of V4 perm elements: ", AsList(Group((1,2),(3,4))), ")");
P("grp.extensions.eg-groups-over-their-centres: non-abelian groups of order 8: ",
  List(Filtered(AllSmallGroups(8), G -> not IsAbelian(G)), G -> [SD(G), Size(Centre(G)), SD(G/Centre(G))]),
  "; Z(D4) = {e, r^2}: ", Centre(D4) = Group(r^2), "; Z(Q8) = {1,-1}: ", Centre(Q8g) = Group(m1), "; |Z(S3)| = ", Size(Centre(S3)));
P("grp.extensions.eg-cyclic-by-cyclic and central-extensions-of-cyclic: (m, n): [#central classes, gcd, middle groups equal to Z^2/<(m,0),(-k,n)>]:");
bad := 0;;
for mm in [1..6] do for n in [1..6] do
  if mm > 1 and n > 1 then
    c := Central(CG(mm), CG(n));
    pred := Collected(List(Set(List([0..mm-1], k -> k mod Gcd(mm, n))), k ->
              SD(AbelianGroup(Filtered(ElementaryDivisorsMat([[mm, 0], [-k, n]]), d -> d <> 1)))));
    lineok := c[1] = Gcd(mm, n) and Set(c[3]) = Set(pred);
    if not lineok then bad := bad + 1; fi;
    if [mm, n] in [[2,2],[3,3],[2,4],[2,3],[3,2],[6,4]] then P("   ", [mm, n], ": ", c[1], " ", Gcd(mm, n), " ", c[3], " predicted ", pred); fi;
  fi;
od; od;
P("   sweep 2<=m,n<=6: lines where count <> gcd or groups differ from the formula: ", bad);
# false statements
P("grp.extensions.false-central-with-abelian-quotient-is-abelian: least order of a non-abelian G with central K, G/K abelian: ",
  First([1..16], n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G) and IsAbelian(G/Centre(G)))));
qform := function(G, Z0, lifts) return List(lifts, g -> g^2 <> One(G)); end;;
P("grp.extensions.false-pairing-determines-class: D4, lifts r, s, rs: q = ", qform(D4, 0, [r, s, LP([r, s])]),
  "; Q8 lifts i, j, k: q = ", qform(Q8g, 0, [qi, qj, qk]), "; C2 by C2 central classes: ", Central(CG(2), CG(2)));
P("grp.extensions.false-abelian-by-abelian-central-or-split: Q8 over <i>: central ", IsSubgroup(Centre(Q8g), Group(qi)),
  ", complements ", NrComplements(Q8g, Group(qi)), ", j i j^-1 = -i ", qj*qi*qj^-1 = m1*qi,
  "; least order of (G,N), N, G/N abelian, N not central, N not complemented: ",
  First([1..16], n -> ForAny(AllSmallGroups(n), G -> ForAny(NormalSubgroups(G), N -> IsAbelian(N) and IsAbelian(G/N)
      and not IsSubgroup(Centre(G), N) and ComplementClassesRepresentatives(G, N) = []))),
  "; extensions of C4 by C2 per action: ", ByAction(CG(4), CG(2)));
P("grp.extensions.false-squares-of-lifts-additive: Q8 q(e1),q(e2),q(e1+e2) = ", qform(Q8g, 0, [qi, qj, qi*qj]),
  "; D4 (r->e1, s->e2) = ", qform(D4, 0, [r, s, LP([r,s])]));
S3C2 := DirectProduct(CG(2), S3);; e2 := Embedding(S3C2, 2);;
cm := Image(e2, (1,3))*Image(e2, (1,2))*Image(e2, (1,3))^-1*Image(e2, (1,2))^-1;;   # lesson [a,b] = a b a^-1 b^-1 = GAP b^-1 a^-1 b a (perms)
P("grp.extensions.false-commutator-of-lifts-without-centrality: lesson [s,e] = e, [s,r] = s r s^-1 r^-1 = ", LP([s, r, s^-1, r^-1]), " (r^2 = ", r^2,
  "); C2xS3: lesson [(1 2),(1 3)] = ", LP([(1,2), (1,3), (1,2)^-1, (1,3)^-1]), " order ", Order(LP([(1,2), (1,3), (1,2)^-1, (1,3)^-1])));
# Exercises
P("x.grp.extensions.central-extensions.01: (gh)^2 = [h,g] g^2 h^2 when [h,g] commutes with g: sweep over groups of order <= 32: failures ",
  Sum(Concatenation(List([1..32], AllSmallGroups)), G -> Number(Tuples(AsList(G), 2), gh -> gh[2]*gh[1]*gh[2]^-1*gh[1]^-1 * gh[1] = gh[1] * (gh[2]*gh[1]*gh[2]^-1*gh[1]^-1)
     and (gh[1]*gh[2])^2 <> (gh[2]*gh[1]*gh[2]^-1*gh[1]^-1) * gh[1]^2 * gh[2]^2)));
P("x.grp.extensions.central-extensions.02: (a) central classes C3 by C2: ", Central(CG(3), CG(2)), "; (b) normal subgroups of order 2 central, groups of order <= 63: ",
  ForAll(Concatenation(List([1..63], AllSmallGroups)), G -> ForAll(Filtered(NormalSubgroups(G), N -> Size(N) = 2), N -> IsSubgroup(Centre(G), N))),
  "; (c) C2 x S3 abelian? ", IsAbelian(S3C2));
for p in [2, 3, 5, 7] do
  F := GF(p);
  M := function(a, b, c) return [[1, a, c], [0, 1, b], [0, 0, 1]] * One(F); end;
  H := Group(M(1,0,0), M(0,1,0), M(0,0,1));
  el := List(Tuples([0..p-1], 3), t -> t);
  P("x.grp.extensions.central-extensions.03 p=", p, ": |H| = ", Size(H), ", Z(H) = {M(0,0,c)}: ", Set(Centre(H)) = Set(List([0..p-1], c -> M(0,0,c))),
    ", product rule: ", ForAll(Tuples(el, 2), t -> M(t[1][1],t[1][2],t[1][3]) * M(t[2][1],t[2][2],t[2][3]) = M(t[1][1]+t[2][1], t[1][2]+t[2][2], t[1][3]+t[2][3]+t[1][1]*t[2][2])),
    ", [g,h] = gh(hg)^-1 = M(0,0,ab'-a'b): ", ForAll(Tuples(el, 2), t -> M(t[1][1],t[1][2],t[1][3]) * M(t[2][1],t[2][2],t[2][3]) * (M(t[2][1],t[2][2],t[2][3]) * M(t[1][1],t[1][2],t[1][3]))^-1
           = M(0, 0, t[1][1]*t[2][2] - t[2][1]*t[1][2])), ", exponent ", Exponent(H));
od;
P("x.grp.extensions.central-extensions.04: D4 lifts: (a) r->e1, s->e2: q at (r, s, rs) = ", qform(D4, 0, [r, s, LP([r,s])]),
  "; (b) r->e2, s->e1: q at (e1,e2,e1+e2) = (s, r, rs) ", qform(D4, 0, [s, r, LP([r,s])]),
  "; r->e1+e2, s->e1: e2 is the coset of rs: q at (s, rs, r) ", qform(D4, 0, [s, LP([r,s]), r]),
  "; Q8: every element outside the centre has order 4: ", ForAll(Filtered(AsList(Q8g), g -> not g in Centre(Q8g)), g -> Order(g) = 4));
P("x.grp.extensions.central-extensions.05: central extensions of C6 by C4: ", Central(CG(6), CG(4)), "; C24 ~ Z^2/<(6,0),(-1,4)>: ", ElementaryDivisorsMat([[6,0],[-1,4]]));
SL23 := SL(2,3);;
P("x.grp.extensions.central-extensions.06: (a) SL(2,3): centre ", Size(Centre(SL23)), ", quotient ", SD(SL23/Centre(SL23)), ", complements ", NrComplements(SL23, Centre(SL23)),
  "; central extensions of C2 by A4: ", Central(CG(2), A4),
  "; (b) central extensions of C5 by C6: ", Central(CG(5), CG(6)), "; (c) see Exercise 3, p=3: exponent 3, non-abelian; central ext C3 by C3^2 groups: ",
  Central(CG(3), ElementaryAbelianGroup(IsPermGroup, 9))[3]);
D12 := SmallGroup(12, 1);;
P("x.grp.extensions.central-extensions.07: SmallGroup(12,1) = ", SD(D12), ", |Z| = ", Size(Centre(D12)), ", quotient ", SD(D12/Centre(D12)),
  ", involutions ", Number(D12, g -> Order(g) = 2), ", complements of Z ", NrComplements(D12, Centre(D12)),
  "; central extensions of C2 by S3: ", Central(CG(2), S3));
# Ex 8: sweep for counterexamples
found := 0;;
for n in [8, 12 .. 40] do for G in AllSmallGroups(n) do
  if not IsAbelian(G) then
    for K in Filtered(NormalSubgroups(G), K -> Size(K) = n/4 and IsSubgroup(Centre(G), K) and IdGroup(G/K) = [4,2]) do
      hom := NaturalHomomorphismByNormalSubgroup(G, K);
      invs := Filtered(AsList(G), g -> IsOne(g^2));
      if ForAny(invs, g -> ForAny(invs, h -> IsOne((g*h)^2) and Size(Group(Image(hom, g), Image(hom, h))) = 4)) then found := found + 1; fi;
    od;
  fi;
od; od;
P("x.grp.extensions.central-extensions.08: sweep non-abelian G of order <= 40 (orders divisible by 4) with central K, G/K ~ V4: witnesses ", found,
  "; S3 x C2 example: g=((1 2),0), h=(e,1): ", function() local G, a, b, A3; G := DirectProduct(S3, CG(2)); a := Image(Embedding(G,1), (1,2)); b := Image(Embedding(G,2), (1,2));
     A3 := Image(Embedding(G,1), AlternatingGroup(3));
     return [IsOne(a^2), IsOne(b^2), IsOne((a*b)^2), SD(G/A3), IsAbelian(G), IsSubgroup(Centre(G), A3)]; end());
P("x.grp.extensions.central-extensions.10: Q8/Z(Q8) = ", SD(Q8g/Centre(Q8g)));
P("x.grp.extensions.central-extensions.11: groups G of order 8k <= 64 (and 96) with G/Z(G) ~ Q8: ",
  Number(Concatenation(List([16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96], AllSmallGroups)), G -> Size(G/Centre(G)) = 8 and IdGroup(G/Centre(G)) = [8,4]));
P("x.grp.extensions.central-extensions.12: non-abelian groups of order p^3, p=2,3,5,7: [|Z|, G/Z, G'=Z]: ",
  List([2,3,5,7], p -> Set(List(Filtered(AllSmallGroups(p^3), G -> not IsAbelian(G)), G -> [Size(Centre(G)), SD(G/Centre(G)), DerivedSubgroup(G) = Centre(G)]))));
cnt := 0;; bad := 0;;
for n in Difference([1..100], [64]) do for G in AllSmallGroups(n) do
  if not IsAbelian(G) then
    Q := G/Centre(G);
    if IsElementaryAbelian(Q) and Size(Q) in [4, 9, 25, 49] then cnt := cnt + 1; if Size(DerivedSubgroup(G))^2 <> Size(Q) then bad := bad + 1; fi; fi;
  fi;
od; od;
for G in AllSmallGroups(64) do
  if not IsAbelian(G) and Size(Centre(G)) = 16 and IsElementaryAbelian(G/Centre(G)) then cnt := cnt + 1; if Size(DerivedSubgroup(G)) <> 2 then bad := bad + 1; fi; fi;
od;
P("x.grp.extensions.central-extensions.13: groups of order <= 100 with G/Z(G) ~ Cp x Cp: ", cnt, ", |G'| <> p in ", bad);
c := Central(CG(2), V4);;
P("x.grp.extensions.central-extensions.14 (b): classes ", c[1], ", abelian middle group in ",
  Sum(Filtered(c[3], g -> g[1] in ["C2 x C2 x C2", "C4 x C2"]), g -> g[2]));
P("x.grp.extensions.central-extensions.15: p=3 central ext of C3 by C3^2: ", Central(CG(3), ElementaryAbelianGroup(IsPermGroup, 9)),
  "; p=2: ", c[3]);
P("   (groups of order 27: ", List(AllSmallGroups(27), G -> [SD(G), Exponent(G)]), ")");

# ---- common definitions, restored before each lesson (earlier sections reuse these names)
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; S3 := SymmetricGroup(3);;
VV := Group((1,2)(3,4),(1,3)(2,4));;
r := (1,2,3,4);; s := (2,4);; D4 := Group(r, s);;
LP := l -> Product(Reversed(l));;
C42 := AbelianGroup(IsPermGroup, [4, 2]);;
x := C42.1;; y := C42.2;;
Q8g := Q8();; qi := Q8g.1;; qj := Q8g.2;;
Print("#time ", Runtime(), "\n");

P("\n===== 05-derivations-and-schur-zassenhaus.md");
C2q := CycQ(2);;
for n in [3, 4] do
  Dn := DihedralGroup(IsPermGroup, 2*n); R := First(NormalSubgroups(Dn), N -> Size(N) = n and IsCyclic(N));
  P("grp.extensions.pair-reflections-in-d3-and-d4: n=", n, ": complements of R ", NrComplements(Dn, R), ", classes ",
    List(ComplementClassesRepresentatives(Dn, R), K -> Size(ConjugacyClassSubgroups(Dn, K))),
    "; classes under conjugation by R alone: ", Length(Orbits(R, Complements(Dn, R), OnPoints)));
od;
# complements-and-h1 item 5 (+ derivation item 3): sweep
bad := 0;; cnt := 0;;
for n in [1..24] do for G in AllSmallGroups(n) do
  for A in Filtered(NormalSubgroups(G), IsAbelian) do
    reps := ComplementClassesRepresentatives(G, A);
    if reps <> [] then
      cnt := cnt + 1;
      CA := Centralizer(G, A); CAG := Intersection(A, Centre(G));
      idx := Index(A, Intersection(A, Centralizer(G, reps[1])));
      if ForAny(reps, K -> Size(ConjugacyClassSubgroups(G, K)) <> idx) or Length(Orbits(A, Complements(G, A), OnPoints)) <> Length(reps) then bad := bad + 1; fi;
    fi;
  od;
od; od;
P("grp.extensions.complements-and-h1: sweep over all groups of order <= 24, abelian normal A with a complement: ", cnt,
  " cases; some class size <> [A:A^Q] or A-classes <> G-classes in ", bad);
# h1-of-cyclic and order-kills-cohomology: sweep cyclic Q on Z/m
bad := 0;; cnt := 0;;
for n in [2..6] do for mm in [2..10] do
  Qn := CycQ(n);
  for u in Filtered([1..mm-1], u -> Gcd(u, mm) = 1 and PowerMod(u, n, mm) = 1) do
    h1 := Coh(Qn, [mm], MulAct(Qn, u), 1); h2 := Coh(Qn, [mm], MulAct(Qn, u), 2);
    kerN := Filtered([0..mm-1], a -> Sum([0..n-1], k -> u^k * a) mod mm = 0);
    tA := Set(List([0..mm-1], a -> (a - u*a) mod mm));
    cnt := cnt + 1;
    if Product(h1) <> Length(kerN)/Length(tA) or ForAny(Concatenation(h1, h2), e -> n mod e <> 0)
       or (Gcd(n, mm) = 1 and (h1 <> [] or h2 <> [])) then bad := bad + 1; fi;
  od;
od; od;
P("grp.extensions.h1-of-cyclic + order-kills-cohomology: sweep C_n on Z/m, n<=6, m<=10, all actions: ", cnt,
  " modules; |H^1| <> |ker N/(1-t)A|, or exponent of H^1,H^2 not dividing n, or coprime and nonzero, in ", bad);
P("   non-cyclic Q: H^1, H^2 of V4 on F2 ", Coh(V4, [2], x -> [[1]], 1), Coh(V4, [2], x -> [[1]], 2), ", S3 on Z/3 by sign ",
  Coh(S3, [3], x -> [[SignPerm(x)]], 1), Coh(S3, [3], x -> [[SignPerm(x)]], 2), ", S3 on Z/2 ", Coh(S3, [2], x -> [[1]], 1), Coh(S3, [2], x -> [[1]], 2),
  ", S3 on Z/5 by sign ", Coh(S3, [5], x -> [[SignPerm(x)]], 1), Coh(S3, [5], x -> [[SignPerm(x)]], 2));
# Schur-Zassenhaus abelian kernel; central coprime is direct
bad := 0;; cnt := 0;; bad2 := 0;; cnt2 := 0;;
for n in [1..60] do if true then for G in AllSmallGroups(n) do
  for A in Filtered(NormalSubgroups(G), A -> IsAbelian(A) and Gcd(Size(A), Index(G, A)) = 1) do
    cnt := cnt + 1;
    reps := ComplementClassesRepresentatives(G, A);
    if Length(reps) <> 1 or NrComplements(G, A) <> Number(Concatenation(List(ConjugacyClassesSubgroups(G), c -> List(c, H -> H))), H -> Size(H) = Index(G, A))
       or Length(Orbits(A, Complements(G, A), OnPoints)) <> 1 then bad := bad + 1; fi;
    if IsSubgroup(Centre(G), A) then
      cnt2 := cnt2 + 1;
      K := Subgroup(G, Filtered(AsList(G), g -> IsOne(g^Index(G, A))));
      if NrComplements(G, A) <> 1 or not IsNormal(G, reps[1]) or Set(reps[1]) <> Set(Filtered(AsList(G), g -> IsOne(g^Index(G, A)))) then bad2 := bad2 + 1; fi;
    fi;
  od;
od; fi; od;
P("grp.extensions.schur-zassenhaus-abelian-kernel: sweep over all groups of order <= 60: ", cnt,
  " abelian normal Hall subgroups; not (one class, = subgroups of order [G:A], conjugate by A) in ", bad);
P("grp.extensions.central-coprime-is-direct: same range, central ones: ", cnt2, "; not (one normal complement = {g : g^|Q| = e}) in ", bad2);
# eg-averaging-in-a4, lesson composition right to left
VV := Group((1,2)(3,4),(1,3)(2,4));;
s1 := (1,2,3);; s2 := (1,2,4);;
P("grp.extensions.eg-averaging-in-a4: coset (1 2 3)V = ", Set(List(VV, v -> LP([(1,2,3), v]))), ", (1 3 2)V = ", Set(List(VV, v -> LP([(1,3,2), v]))));
fA := [LP([s1, s1, s2^-1]), LP([s1, s2, One(A4)]), LP([s2, s1, One(A4)]), LP([s2, s2, s1^-1])];;
cA := LP([fA[1], fA[2]]);;
P("   f(t,t), f(t,t^2), f(t^2,t), f(t^2,t^2) = ", fA, "; (1 2 3)^2 (1 2 4)^-1 = ", LP([s1^2, s2^-1]), "; c(t) = f(t,t)f(t,t^2) = ", cA,
  ", c(t^2) = ", LP([fA[3], fA[4]]), "; s'(t) = ", LP([cA, s1]), ", s'(t^2) = ", LP([LP([fA[3], fA[4]]), s2]),
  "; subgroup = Stab(1): ", Set(Group(LP([cA, s1]))) = Set(Stabilizer(A4, 1)),
  "; composed left to right instead (GAP products): s'(t) = ", (s1^2*s2^-1*s1*s2) * s1, " ... stabiliser of ",
  Filtered([1..4], i -> i^((s1*s1*s2^-1 * s1*s2*One(A4)) * s1) = i));
P("   complements of V in A4: ", NrComplements(A4, VV), ", classes ", Length(ComplementClassesRepresentatives(A4, VV)));
C3q := CycQ(3);;
F21 := SmallGroup(21, 1);;
P("grp.extensions.eg-frobenius-group-of-order-21: H^1(C3, Z/7, t->2) = ", Coh(C3q, [7], MulAct(C3q, 2), 1), ", SmallGroup(21,1) = ", SD(F21),
  ", complements of C7: ", NrComplements(F21, SylowSubgroup(F21, 7)), ", classes ", Length(ComplementClassesRepresentatives(F21, SylowSubgroup(F21, 7))),
  ", Sylow 3-subgroups ", Size(ConjugacyClassSubgroups(F21, SylowSubgroup(F21, 3))));
LeastNonConj := function(maxn, cond)
  local n, G, A, reps;
  for n in [1..maxn] do for G in AllSmallGroups(n) do for A in Filtered(NormalSubgroups(G), IsAbelian) do
    reps := ComplementClassesRepresentatives(G, A);
    if cond(G, A, reps) then return [n, IdGroup(G)]; fi;
  od; od; od;
  return fail;
end;
P("grp.extensions.false-complements-are-conjugate: V4, complements of <a>: ", NrComplements(V4, Group((1,2))), " in ",
  Length(ComplementClassesRepresentatives(V4, Group((1,2)))), " classes; least order with two classes: ", LeastNonConj(12, function(G, A, reps) return Length(reps) > 1; end));
KA := Group(r^2, s);;
P("grp.extensions.false-conjugate-complements-need-coprime: D4, A = {e,r^2,s,r^2 s}: complements ", List(Complements(D4, KA), Elements),
  " classes ", Length(ComplementClassesRepresentatives(D4, KA)), "; least order with A abelian normal, complemented, one class, not coprime: ",
  LeastNonConj(12, function(G, A, reps) return Length(reps) = 1 and Gcd(Size(A), Index(G, A)) > 1; end));
P("grp.extensions.false-h1-counts-complements: S3, A3: complements ", NrComplements(S3, AlternatingGroup(3)), ", H^1(C2, Z/3 sign) = ",
  Coh(C2q, [3], MulAct(C2q, -1), 1), " (|Z^1| = |H^1|*[A:A^Q] = 1*3)");
A5 := AlternatingGroup(5);;
P("grp.extensions.false-hall-subgroup-has-complement: A5 subgroups of order 15: ", Number(ConjugacyClassesSubgroups(A5), c -> Size(Representative(c)) = 15));
cnt := 0;; bad := 0;;
for n in [1..59] do for G in AllSmallGroups(n) do
  ords := Set(List(ConjugacyClassesSubgroups(G), c -> Size(Representative(c))));
  for d in Filtered(ords, d -> Gcd(d, n/d) = 1) do cnt := cnt + 1; if not (n/d in ords) then bad := bad + 1; fi; od;
od; od;
P("   groups of order < 60: ", cnt, " Hall orders d occurring; n/d not a subgroup order in ", bad);
# Exercises
P("x.grp.extensions.derivations-and-schur-zassenhaus.01: m, H^1(C2, Z/m sign), complements of R in D_m, classes:");
for mm in [2..12] do
  Dn := DihedralGroup(IsPermGroup, 2*mm);
  R := Group(First(GeneratorsOfGroup(Dn), g -> Order(g) = mm));
  if Size(R) <> mm then R := First(NormalSubgroups(Dn), N -> Size(N) = mm and IsCyclic(N)); fi;
  P("   ", [mm, Coh(C2q, [mm], MulAct(C2q, -1), 1), Product(Coh(C2q, [mm], MulAct(C2q, -1), 1)) * mm / Gcd(2, mm), NrComplements(Dn, R),
     Length(ComplementClassesRepresentatives(Dn, R))], "  [m, H^1, |H^1|*|B^1|, complements, classes]");
od;
P("x.grp.extensions.derivations-and-schur-zassenhaus.02: d(t)=1 on Z/3 sign: d(t^2) = d(t) + t.d(t) = ", (1 + (-1)*1) mod 3, " = d(e)=0; d(t^-1) = 1, -d(t) = ", (-1) mod 3);
P("x.grp.extensions.derivations-and-schur-zassenhaus.04: S4: complements of V ", NrComplements(S4, VV), " = point stabilisers ",
  Set(Complements(S4, VV)) = Set(List([1..4], i -> Stabilizer(S4, i))), ", classes ", Length(ComplementClassesRepresentatives(S4, VV)),
  "; A4: complements ", List(Complements(A4, VV), K -> Elements(K)), ", classes ", Length(ComplementClassesRepresentatives(A4, VV)),
  "; C_V(H4) = ", Elements(Intersection(VV, Centralizer(S4, Stabilizer(S4, 4)))));
G12 := Filtered(AllSmallGroups(12), G -> ForAny(NormalSubgroups(G), N -> Size(N) = 3));;
P("x.grp.extensions.derivations-and-schur-zassenhaus.05: ", List(G12, G -> function() local A; A := First(NormalSubgroups(G), N -> Size(N) = 3);
   return [SD(G), NrComplements(G, A), Length(ComplementClassesRepresentatives(G, A)), SD(ComplementClassesRepresentatives(G, A)[1])]; end()));
P("x.grp.extensions.derivations-and-schur-zassenhaus.06: p, complements of a subgroup of order p in Cp x Cp, classes: ",
  List([2,3,5,7], p -> function() local G; G := ElementaryAbelianGroup(IsPermGroup, p^2);
     return [p, NrComplements(G, Group(GeneratorsOfGroup(G)[1])), Length(ComplementClassesRepresentatives(G, Group(GeneratorsOfGroup(G)[1])))]; end()));
cnt := 0;; bad := 0;;
for n in [1..60] do if true then for G in AllSmallGroups(n) do
  for p in PrimeDivisors(n) do
    P0 := SylowSubgroup(G, p);
    if IsNormal(G, P0) and IsAbelian(P0) then
      cnt := cnt + 1;
      if Number(ConjugacyClassesSubgroups(G), c -> Size(Representative(c)) = Index(G, P0)) <> 1 then bad := bad + 1; fi;
    fi;
  od;
od; fi; od;
P("x.grp.extensions.derivations-and-schur-zassenhaus.07: sweep orders <= 60: ", cnt, " normal abelian Sylow subgroups; subgroups of order [G:P] in more than one class: ", bad);
P("x.grp.extensions.derivations-and-schur-zassenhaus.08: b in {0,2} with 2b = 2 in Z/4: ", Filtered([0,2], b -> (2*b) mod 4 = 2));
# Ex 11 finite example: S3 on W = sum-zero vectors of F3^3, via x -> PermutationMat(x^-1) (see findings for the translation)
Bw := [[1,2,0],[0,1,2]] * Z(3)^0;;
TW := function(x) return List(Bw * PermutationMat(x^-1, 3, GF(3)), v -> List(SolutionMat(Bw, v), IntFFE)); end;;
P("x.grp.extensions.derivations-and-schur-zassenhaus.11: H^1(S3, W) = ", Coh(S3, [3,3], TW, 1), ", H^2(S3, W) = ", Coh(S3, [3,3], TW, 2),
  "; H^1(C2, Z sign) = ", Coh(C2q, [0], MulAct(C2q, -1), 1), ", H^2 = ", Coh(C2q, [0], MulAct(C2q, -1), 2));
# the group W x| S3 as affine 3x3 matrices over F3 (row vectors: [v,1] * [[T,0],[w,1]])
Aff := function(T, w) local M; M := NullMat(3, 3, GF(3)); M{[1,2]}{[1,2]} := T; M[3]{[1,2]} := w; M[3][3] := Z(3)^0; return M; end;;
GW := Group(Concatenation(List(GeneratorsOfGroup(S3), x -> Aff(TW(x) * Z(3)^0, [0,0]*Z(3))), [Aff(IdentityMat(2, GF(3)), [1,0]*Z(3)), Aff(IdentityMat(2, GF(3)), [0,1]*Z(3))]));;
NW := Group(Aff(IdentityMat(2, GF(3)), [1,0]*Z(3)), Aff(IdentityMat(2, GF(3)), [0,1]*Z(3)));;
P("   W x| S3: order ", Size(GW), ", complements of W ", NrComplements(GW, NW), ", classes ", Length(ComplementClassesRepresentatives(GW, NW)),
  ", class sizes ", List(ComplementClassesRepresentatives(GW, NW), K -> Size(ConjugacyClassSubgroups(GW, K))));
cnt := 0;; bad := 0;;
for n in [1..100] do if n <> 64 and n <> 96 then for G in AllSmallGroups(n) do
  Zg := Centre(G);
  if Gcd(Size(Zg), Index(G, Zg)) = 1 then
    cnt := cnt + 1;
    if IdGroup(G) <> IdGroup(DirectProduct(Zg, G/Zg)) or Size(Centre(G/Zg)) <> 1 then bad := bad + 1; fi;
  fi;
od; fi; od;
P("x.grp.extensions.derivations-and-schur-zassenhaus.12: sweep orders <= 100 except 64, 96: ", cnt, " groups with gcd(|Z|,[G:Z])=1; failures ", bad,
  "; S3 x C5: |Z| ", Size(Centre(DirectProduct(S3, CG(5)))), "; D4/Z(D4) centre order ", Size(Centre(D4/Centre(D4))));
P("x.grp.extensions.derivations-and-schur-zassenhaus.13: groups of order 20: ", List(AllSmallGroups(20), G -> [SD(G), Number(G, g -> Order(g) = 2),
   SD(ComplementClassesRepresentatives(G, SylowSubgroup(G, 5))[1])]));
for p in [2, 3, 5] do for k in Filtered([1..5], k -> k <= p and p^(k+1) <= 5^4) do
  F := GF(p);
  J := List([1..k], i -> List([1..k], j -> 0*Z(p)));
  for i in [1..k] do J[i][i] := Z(p)^0; if i < k then J[i][i+1] := Z(p)^0; fi; od;   # column action t(x,y)=(x+y,y): J = [[1,1],[0,1]]
  # affine maps on column vectors: [[J, 0],[0,1]] and translations [[I, a],[0,1]]
  AffC := function(T, a) local M; M := IdentityMat(k+1, F); M{[1..k]}{[1..k]} := T; M{[1..k]}[k+1] := a; return M; end;
  Gk := Group(Concatenation([AffC(J, List([1..k], i -> 0*Z(p)))], List(IdentityMat(k, F), e -> AffC(IdentityMat(k, F), e))));
  Nk := Group(List(IdentityMat(k, F), e -> AffC(IdentityMat(k, F), e)));
  P("x.grp.extensions.derivations-and-schur-zassenhaus.14: p=", p, " block size k=", k, ": |G|=", Size(Gk), ", complements ", NrComplements(Gk, Nk),
    ", classes ", Length(ComplementClassesRepresentatives(Gk, Nk)), ", G ~ ", SD(Gk), ", exponent ", Exponent(Gk));
od; od;
# Ex 15 Gaschutz sweep
cnt := 0;; bad := 0;;
for n in [1..24] do for G in AllSmallGroups(n) do
  cls := List(ConjugacyClassesSubgroups(G), Representative);
  for A in Filtered(NormalSubgroups(G), IsAbelian) do
    hasG := ComplementClassesRepresentatives(G, A) <> [];
    for H in Filtered(cls, H -> IsSubgroup(H, A) and Gcd(Size(A), Index(G, H)) = 1) do
      if ComplementClassesRepresentatives(H, A) <> [] then cnt := cnt + 1; if not hasG then bad := bad + 1; fi; fi;
    od;
  od;
od; od;
P("x.grp.extensions.derivations-and-schur-zassenhaus.15: sweep all groups of order <= 24: ", cnt, " triples (A, H) with A complemented in H, gcd(|A|,[G:H])=1; A not complemented in G: ", bad);

# ---- common definitions, restored before each lesson (earlier sections reuse these names)
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; S3 := SymmetricGroup(3);;
VV := Group((1,2)(3,4),(1,3)(2,4));;
r := (1,2,3,4);; s := (2,4);; D4 := Group(r, s);;
LP := l -> Product(Reversed(l));;
C42 := AbelianGroup(IsPermGroup, [4, 2]);;
x := C42.1;; y := C42.2;;
Q8g := Q8();; qi := Q8g.1;; qj := Q8g.2;;
Print("#time ", Runtime(), "\n");

P("\n===== 06-transfer.md");
# Transfer with the lesson's conventions: left cosets tH, g t_i = t_j h_i, V(g) = prod h_i H'.
# mult(a,b) is the lesson's product ab: for permutations (composed right to left) GAP's b*a;
# for pc groups and other abstract groups GAP's a*b.
PermMult := function(a, b) return b * a; end;;
AbsMult := function(a, b) return a * b; end;;
LeftTr := function(G, H, mult)
  local T, u;
  T := [];
  for u in AsList(G) do if not ForAny(T, t -> mult(t^-1, u) in H) then Add(T, u); fi; od;
  return T;
end;
TrFac := function(H, g, T, mult)   # the h_i, in the order of T
  return List(T, function(ti) local x, tj; x := mult(g, ti); tj := First(T, u -> mult(u^-1, x) in H); return mult(tj^-1, x); end);
end;
TrHom := H -> NaturalHomomorphismByNormalSubgroup(H, DerivedSubgroup(H));;
Tr := function(H, g, T, mult) local phi; phi := TrHom(H); return Product(List(TrFac(H, g, T, mult), h -> Image(phi, h)), One(Image(phi))); end;
# pair, case 1: units mod 7 over {1,-1}
Gauss := function(p, g) local n; n := (p-1)/2;   # factors for transversal 1..n
  return List([1..n], i -> function() local x; x := (g*i) mod p; if x <= n then return 1; else return -1; fi; end()); end;;
P("grp.extensions.pair-gauss-lemma-and-sign-of-s3: mod 7, factors for g=3: ", Gauss(7, 3), ", g=2: ", Gauss(7, 2), "; V(g) for g=1..6: ",
  List([1..6], g -> Product(Gauss(7, g))), "; squares mod 7: ", Set(List([1..6], x -> x^2 mod 7)));
H12 := Group((1,2));; T3 := [(), (1,3), (2,3)];;
P("   S3, H=<(1 2)>, transversal e,(1 3),(2 3): cosets ", List(T3, t -> Set(List(H12, h -> PermMult(t, h)))),
  "; factors of (1 2): ", TrFac(H12, (1,2), T3, PermMult), ", of (1 2 3): ", TrFac(H12, (1,2,3), T3, PermMult),
  "; V on S3: ", List(AsList(S3), g -> [g, Product(TrFac(H12, g, T3, PermMult))]));
# theorem sweeps: independence of transversal, homomorphism, cycle formula, central case, V_R (Ex 6), transitivity (Ex 13)
bad := [0,0,0,0,0];; cnt := 0;;
for n in [2..24] do for G in AllSmallGroups(n) do
  phiG := List(ConjugacyClassesSubgroups(G), Representative);
  for H in Filtered(phiG, H -> Size(H) < n) do
    cnt := cnt + 1;
    T1 := LeftTr(G, H, AbsMult); T2 := List(Reversed(T1), t -> t * Random(AsList(H)));
    V1 := List(AsList(G), g -> Tr(H, g, T1, AbsMult)); V2 := List(AsList(G), g -> Tr(H, g, T2, AbsMult));
    if V1 <> V2 then bad[1] := bad[1] + 1; fi;
    el := AsList(G);
    if ForAny(Tuples([1..Length(el)], 2), ij -> V1[Position(el, el[ij[1]]*el[ij[2]])] <> V1[ij[1]] * V1[ij[2]]) then bad[2] := bad[2] + 1; fi;
    # cycle formula
    phi := TrHom(H);
    if ForAny([1..Length(el)], function(k) local g, cyc, val;
          g := el[k]; val := One(Image(phi));
          for cyc in Cycles(PermList(List(T1, t -> Position(T1, First(T1, u -> (u^-1 * g * t) in H)))), [1..Length(T1)]) do
            val := val * Image(phi, T1[cyc[1]]^-1 * g^Length(cyc) * T1[cyc[1]]);
          od;
          return val <> V1[k]; end) then bad[3] := bad[3] + 1; fi;
    if IsSubgroup(Centre(G), H) and ForAny([1..Length(el)], k -> V1[k] <> Image(phi, el[k]^Index(G, H))) then bad[4] := bad[4] + 1; fi;
    # right-coset version: r_i g = h_i r_sigma(i)
    TR := List(T1, t -> t^-1);
    if ForAny([1..Length(el)], function(k) local g, val; g := el[k];
          val := Product(List(TR, ri -> Image(phi, ri * g * First(TR, u -> ri * g * u^-1 in H)^-1)), One(Image(phi)));
          return val <> V1[k]; end) then bad[5] := bad[5] + 1; fi;
  od;
od; od;
P("grp.extensions.transfer / transfer-cycle-formula / transfer-into-central-subgroup / x.grp.extensions.transfer.06: sweep over all proper subgroup classes H of all groups of order <= 24: ",
  cnt, " pairs; failures [transversal-dependence, not a homomorphism, cycle formula, central power map, V_R <> V] = ", bad);
P("grp.extensions.eg-transfer-from-the-integers (arithmetic, n<=10, |a|<=20): sum of factors = na: ",
  ForAll(Tuples([1..10], 1), nn -> ForAll([-20..20], a -> Sum([0..nn[1]-1], i -> (a + i) - ((a + i) mod nn[1])) = nn[1]*a)));
HD := Group((1,2,3,4), (1,3));;
TS := LeftTr(S4, HD, PermMult);;
phiD := TrHom(HD);;
P("grp.extensions.eg-transfer-from-s4-to-d4: H' = ", Elements(DerivedSubgroup(HD)), ", |H/H'| = ", Size(Image(phiD)),
  "; lesson (2 3)(1 2)(2 3) = ", LP([(2,3),(1,2),(2,3)]), "; V((1 2)) = (1 3)H': ", Tr(HD, (1,2), TS, PermMult) = Image(phiD, (1,3)),
  "; V even -> trivial, odd -> (1 3)H': ", ForAll(S4, g -> Tr(HD, g, TS, PermMult) = Image(phiD, (1,3)^((1 - SignPerm(g))/2))),
  "; cycle type of (1 2) on cosets: ", CycleLengths(PermList(List(TS, t -> Position(TS, First(TS, u -> PermMult(u^-1, PermMult((1,2), t)) in HD)))), [1..3]));
fac := TrFac(HD, (1,2,3), [(), (2,3), (3,4)], PermMult);;
P("grp.extensions.false-transfer-without-abelianising: n=1, t=(1 3): lesson t^-1 (1 2) t = ", LP([(1,3),(1,2),(1,3)]),
  "; S4/D4 transversal e,(2 3),(3 4), g=(1 2 3): factors ", fac, ", product in order ", LP(fac), ", opposite order ", LP(Reversed(fac)));
C4 := CG(4);; c4 := C4.1;;
P("grp.extensions.false-transfer-restricts-to-projection: C4: V(2) = ", Tr(Group(c4^2), c4^2, [(), c4], AbsMult), " (identity of H) vs c4^2 = ", c4^2,
  "; V4, H=<(1,2)>: V((1,2)) = ", Tr(Group((1,2)), (1,2), LeftTr(V4, Group((1,2)), AbsMult), AbsMult),
  "; least order of (G,H) with V|_H <> quotient map: ",
  First([1..8], n -> ForAny(AllSmallGroups(n), G -> ForAny(List(ConjugacyClassesSubgroups(G), Representative), H ->
     ForAny(AsList(H), h -> Tr(H, h, LeftTr(G, H, AbsMult), AbsMult) <> Image(TrHom(H), h))))));
A3 := AlternatingGroup(3);;
P("grp.extensions.false-power-map-with-abelian-subgroup: (1 2)^2 (1 3)^2 = ", (1,2)^2*(1,3)^2, ", lesson (1 2)(1 3) = ", LP([(1,2),(1,3)]),
  ", its square ", LP([(1,2),(1,3)])^2, "; factors of (1 2 3), transversal e,(1 2): ", TrFac(A3, (1,2,3), [(), (1,2)], PermMult),
  "; V on S3 -> A3 trivial: ", ForAll(S3, g -> IsOne(Tr(A3, g, [(), (1,2)], PermMult))));
# Exercises
m1 := qi^2;; qk := qi*qj;;
HQ := Group(qi);; TQ := [One(Q8g), qj];;
P("x.grp.extensions.transfer.01: V on (1, i, j, k, -1, -i, -j, -k) = ", List([One(Q8g), qi, qj, qk, m1, m1*qi, m1*qj, m1*qk], g -> Product(TrFac(HQ, g, TQ, AbsMult))),
  " (1=", One(Q8g), ", -1=", m1, "); factors of i: ", TrFac(HQ, qi, TQ, AbsMult), " (-i = ", m1*qi, "); to Z(Q8): ",
  Set(List(AsList(Q8g), g -> Tr(Centre(Q8g), g, LeftTr(Q8g, Centre(Q8g), AbsMult), AbsMult))));
C12 := CG(12);; g12 := C12.1;;
P("x.grp.extensions.transfer.02: V(g^k) = g^(3k) for all k: ", ForAll([0..11], k -> Tr(Group(g12^3), g12^k, [(), g12, g12^2], AbsMult) = g12^(3*k)),
  "; kernel = <g^4>: ", Filtered([0..11], k -> IsOne(Tr(Group(g12^3), g12^k, [(), g12, g12^2], AbsMult))));
KD := Group(r^2, s);; TD := [(), r];;
P("x.grp.extensions.transfer.03: K = ", Elements(KD), "; V(r), V(s), V(rs) = ", List([r, s, LP([r,s])], g -> Product(TrFac(KD, g, TD, PermMult))),
  " (r^2 = ", r^2, "); kernel ", Filtered(AsList(D4), g -> IsOne(Product(TrFac(KD, g, TD, PermMult)))));
A5 := AlternatingGroup(5);;
P("x.grp.extensions.transfer.04: A5 -> A4/A4' (A4 = Stab(5)): image ", Set(List(AsList(A5), g -> Tr(Stabilizer(A5, 5), g, LeftTr(A5, Stabilizer(A5, 5), PermMult), PermMult))),
  ", |A4/A4'| = ", Index(A4, DerivedSubgroup(A4)));
P("x.grp.extensions.transfer.05: S3, A3: lesson t^-1 g t = ", LP([(1,2)^-1, (1,2,3), (1,2)]), ", V((1 2 3)) = ", Product(TrFac(A3, (1,2,3), [(), (1,2)], PermMult)),
  ", g^2 = ", (1,2,3)^2, "; sweep index 2, orders <= 32, V(g) = g^2 H' for g outside H: failures ",
  Sum(Concatenation(List([2,4..32], AllSmallGroups)), G -> Number(Filtered(NormalSubgroups(G), H -> Index(G, H) = 2), H ->
     ForAny(Filtered(AsList(G), g -> not g in H), g -> Tr(H, g, LeftTr(G, H, AbsMult), AbsMult) <> Image(TrHom(H), g^2)))));
P("x.grp.extensions.transfer.07: sweep orders <= 24, proper subgroups: injective transfers ",
  Sum(Concatenation(List([2..24], AllSmallGroups)), G -> Number(List(ConjugacyClassesSubgroups(G), Representative), H -> Size(H) < Size(G) and
     Size(Set(List(AsList(G), g -> Tr(H, g, LeftTr(G, H, AbsMult), AbsMult)))) = Size(G))));
VA := Group((1,2)(3,4), (1,3)(2,4));; ta := (1,2,3);; aa := (1,2)(3,4);;
P("x.grp.extensions.transfer.10: lesson a t = ", LP([aa, ta]), ", t a = ", LP([ta, aa]), ", t^-1 a t = ", LP([ta^-1, aa, ta]), ", t a t^-1 = ", LP([ta, aa, ta^-1]),
  "; factors of a, transversal e, t, t^2: ", TrFac(VA, aa, [(), ta, ta^2], PermMult), "; V(a) = ", Product(TrFac(VA, aa, [(), ta, ta^2], PermMult)),
  "; product of the three involutions ", (1,2)(3,4)*(1,3)(2,4)*(1,4)(2,3));
P("x.grp.extensions.transfer.11: S4 -> V4 on V4: ", List(AsList(VV), h -> Tr(VV, h, LeftTr(S4, VV, PermMult), PermMult)),
  "; with the transversal Stab(4): ", List(AsList(VV), h -> Product(TrFac(VV, h, AsList(Stabilizer(S4, 4)), PermMult))));
P("x.grp.extensions.transfer.12: odd p < 60: (-1)^mu(g) = g^((p-1)/2) mod p = [g is a square] for all g: ",
  ForAll(Filtered([3..59], IsPrimeInt), p -> ForAll([1..p-1], g -> (Product(Gauss(p, g)) mod p = PowerMod(g, (p-1)/2, p))
      and ((Product(Gauss(p, g)) = 1) = (g in List([1..p-1], x -> x^2 mod p))))),
  "; p=7: mu(2) = ", Number(Gauss(7, 2), x -> x = -1), ", mu(3) = ", Number(Gauss(7, 3), x -> x = -1));
bad := 0;; cnt := 0;;
for n in [2..16] do for G in AllSmallGroups(n) do
  subs := List(ConjugacyClassesSubgroups(G), Representative);
  for H in subs do for K in Filtered(AllSubgroups(H), K -> true) do
    cnt := cnt + 1;
    phiH := TrHom(H); TGH := LeftTr(G, H, AbsMult); THK := LeftTr(H, K, AbsMult); TGK := LeftTr(G, K, AbsMult);
    VbarImg := function(c) return Tr(K, PreImagesRepresentative(phiH, c), THK, AbsMult); end;
    if ForAny(AsList(G), g -> Tr(K, g, TGK, AbsMult) <> VbarImg(Tr(H, g, TGH, AbsMult))) then bad := bad + 1; fi;
  od; od;
od; od;
P("x.grp.extensions.transfer.13: sweep orders <= 16, all K <= H (H up to conjugacy): ", cnt, " pairs, V_GK <> Vbar o V_GH in ", bad);
cnt := 0;; bad := 0;;
for n in [2..100] do if n <> 64 and n <> 96 then for G in AllSmallGroups(n) do
  for p in PrimeDivisors(n) do
    P0 := SylowSubgroup(G, p);
    if IsSubgroup(Centre(G), P0) then cnt := cnt + 1; if not ForAny(NormalSubgroups(G), K -> Size(K) = n/Size(P0) and Size(Intersection(K, P0)) = 1) then bad := bad + 1; fi; fi;
  od;
od; fi; od;
SC := DirectProduct(S3, CG(5));; P5 := SylowSubgroup(SC, 5);;
P("x.grp.extensions.transfer.14: sweep orders <= 100 except 64, 96: ", cnt, " central Sylow subgroups, without a normal complement: ", bad,
  "; S3 x C5: V = g^6 ", ForAll(SC, g -> Tr(P5, g, LeftTr(SC, P5, AbsMult), AbsMult) = g^6), ", kernel ~ ", SD(Group(Filtered(AsList(SC), g -> IsOne(g^6)))));
P("x.grp.extensions.transfer.15: groups of order 2m, m odd, 2m <= 198, without a normal subgroup of index 2: ",
  Sum(List([2, 6 .. 198], n -> Number(AllSmallGroups(n), G -> not ForAny(MaximalNormalSubgroups(G), N -> Index(G, N) = 2)))));
P("x.grp.extensions.transfer.16: n, V((1 2)) as a sign, V = sign^n on S_n:");
for n in [3..7] do
  Sn := SymmetricGroup(n); Hn := Stabilizer(Sn, n); Tn := LeftTr(Sn, Hn, PermMult); ph := TrHom(Hn);
  sgn := function(c) return SignPerm(PreImagesRepresentative(ph, c)); end;
  P("   n=", n, ": |H/H'| = ", Size(Image(ph)), ", V((1 2)) -> ", sgn(Tr(Hn, (1,2), Tn, PermMult)), ", V = sign^n on generators: ",
    ForAll(GeneratorsOfGroup(Sn), g -> sgn(Tr(Hn, g, Tn, PermMult)) = SignPerm(g)^n));
od;
P("   A_n point stabiliser abelianisation orders n=5..8: ", List([5..8], n -> Index(AlternatingGroup(n-1), DerivedSubgroup(AlternatingGroup(n-1)))));
cnt := 0;; bad := 0;;
for n in [2, 4 .. 200] do if not n in [64, 128, 192] then for G in AllSmallGroups(n) do
  if IsCyclic(SylowSubgroup(G, 2)) then
    cnt := cnt + 1;
    if not ForAny(MaximalNormalSubgroups(G), N -> Index(G, N) = 2) or
       Size(Subgroup(G, Filtered(AsList(G), g -> Order(g) mod 2 = 1))) * Size(SylowSubgroup(G, 2)) <> n then bad := bad + 1; fi;
  fi;
od; fi; od;
P("x.grp.extensions.transfer.17: even orders <= 200 except 64, 128, 192: ", cnt, " groups with cyclic Sylow 2-subgroup; no normal subgroup of index 2, or odd-order elements not a subgroup of index 2^a: ", bad);

# ---- common definitions, restored before each lesson (earlier sections reuse these names)
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; S3 := SymmetricGroup(3);;
VV := Group((1,2)(3,4),(1,3)(2,4));;
r := (1,2,3,4);; s := (2,4);; D4 := Group(r, s);;
LP := l -> Product(Reversed(l));;
C42 := AbelianGroup(IsPermGroup, [4, 2]);;
x := C42.1;; y := C42.2;;
Q8g := Q8();; qi := Q8g.1;; qj := Q8g.2;;
Print("#time ", Runtime(), "\n");
Print("\n===== 07-schur-centre-finite-index.md\n");
# Lesson commutator [a,b] = a b a^-1 b^-1.  For abstract (pc, matrix, fp) groups, GAP's
# product is the lesson product, so LC is used there.  For explicit permutations the lesson
# composes right to left, so the lesson [a,b] is LP([a,b,a^-1,b^-1]).
LC := function(a, b) return a*b*a^-1*b^-1; end;;
LCP := function(a, b) return LP([a, b, a^-1, b^-1]); end;;
CommSet := G -> Set(List(Tuples(AsList(G), 2), t -> LC(t[1], t[2])));;
# Finite model of a Heisenberg-type group by its regular permutation representation:
# elements are records encoded as lists, mult is the product; returns the group of right
# multiplications (an isomorphic copy, via x -> (g -> g*x)), with the element list.
RegGroup := function(els, mult)
  local gens;
  gens := List(els, x -> PermList(List(els, g -> Position(els, mult(g, x)))));
  return [Group(gens), gens];
end;;
# H_m mod N: (a,b,c) with a,b mod N, c mod m, product (a+a', b+b', c+c'+ab').  For m | N
# this is a quotient of H_m by <x^N, y^N>, central in H_m only through the third coordinate.
HeisMod := function(m, N)
  local els, mult;
  els := Cartesian([0..N-1], [0..N-1], [0..m-1]);
  mult := function(g, h) return [(g[1]+h[1]) mod N, (g[2]+h[2]) mod N, (g[3]+h[3]+g[1]*h[2]) mod m]; end;
  return [els, mult];
end;;
# pair, case 1: Z x S3 modelled by C_N x S3 (the Z factor only adds central elements)
G := DirectProduct(CG(12), S3);;
cs := CommSet(G);;
P("grp.extensions.pair-z-times-s3-and-heisenberg-mod-squares case 1 (C12 x S3 as a model): |Z|/12 = ", Size(Centre(G))/12,
  ", index ", Index(G, Centre(G)), ", commutators ", Length(cs), ", G' order ", Size(DerivedSubgroup(G)),
  ", commutators = G': ", Set(cs) = Set(AsList(DerivedSubgroup(G))),
  "; lesson [(1 2),(1 2 3)] = ", LCP((1,2),(1,2,3)), ", [(1 2 3),(1 2)] = ", LCP((1,2,3),(1,2)));
for N in [2, 4, 6] do
  h := HeisMod(2, N);; R := RegGroup(h[1], h[2]);; G := R[1];;
  ctr := Filtered([1..Length(h[1])], i -> R[2][i] in Centre(G));;
  P("   case 2 (H_2 with a,b mod ", N, "): centre = {a,b even}: ", Set(List(ctr, i -> h[1][i])) = Filtered(h[1], g -> g[1] mod 2 = 0 and g[2] mod 2 = 0),
    ", index ", Index(G, Centre(G)), ", commutators ", Length(CommSet(G)), ", |G'| ", Size(DerivedSubgroup(G)),
    ", commutator of (a,b,c),(a',b',c') = (0,0,ab'-a'b): ",
    ForAll(Tuples([1..Length(h[1])], 2), t -> h[1][Position(R[2], LC(R[2][t[1]], R[2][t[2]]))] =
       [0, 0, (h[1][t[1]][1]*h[1][t[2]][2] - h[1][t[2]][1]*h[1][t[1]][2]) mod 2]));
od;
# example table
Sl := SL(2, 3);;
tab := List([["S3", S3], ["D4", D4], ["Q8", Q8g], ["A4", A4], ["SL(2,3)", Sl]], p -> [p[1], Index(p[2], Centre(p[2])),
  Length(CommSet(p[2])), SD(DerivedSubgroup(p[2])), Size(DerivedSubgroup(p[2])), Exponent(DerivedSubgroup(p[2]))]);;
P("grp.extensions.eg-exponent-in-small-groups: [G, n, commutators, G', |G'|, exp G'] = ", tab,
  "; exp | n and #comm <= (n-1)^2+1 in every row: ", ForAll(tab, t -> t[2] mod t[6] = 0 and t[3] <= (t[2]-1)^2+1), "; Z(D4) = ", Elements(Centre(D4)));
# theorem bounds, swept
bad := [0, 0, 0, 0, 0];; cnt := 0;;
for n in [1..80] do if n <> 64 then for G in AllSmallGroups(n) do
  cnt := cnt + 1; idx := Index(G, Centre(G)); D := DerivedSubgroup(G); cs := CommSet(G);
  if Length(cs) > (idx-1)^2 + 1 then bad[1] := bad[1] + 1; fi;
  if idx mod Exponent(D) <> 0 then bad[2] := bad[2] + 1; fi;
  # commutator depends only on the cosets of the centre
  if ForAny(GeneratorsOfGroup(G), a -> ForAny(AsList(Centre(G)), w -> ForAny(GeneratorsOfGroup(G), b -> LC(a*w, b) <> LC(a, b)))) then bad[3] := bad[3] + 1; fi;
  # finite-derived-finitely-generated bound with k = minimal number of generators
  if idx > Size(D)^Length(MinimalGeneratingSet(G)) then bad[4] := bad[4] + 1; fi;
  # commutator-power-shortens identity, for all x, y in a generating set and a few more
  if ForAny(Tuples(Set(Concatenation(GeneratorsOfGroup(G), [Random(G), Random(G)])), 2), t -> LC(t[1], t[2])^(idx+1) <>
       LC(t[1], t[2]^2) * LC(t[2]*t[1]*t[2]^-1, t[2])^(idx-1) or not LC(t[1],t[2])^idx in Centre(G)) then bad[5] := bad[5] + 1; fi;
od; fi; od;
P("theorems of lesson 07, all groups of order <= 80 except 64 (", cnt, " groups): failures of [#comm <= (n-1)^2+1, exp G' | n, depends on cosets, [G:Z] <= |G'|^k with k = rank, c^(n+1) identity and c^n central] = ", bad);
# D_infinity as affine integer maps k -> eps k + t, matrices [[eps,t],[0,1]] acting on column (k,1)
rr := [[1,1],[0,1]];; ss := [[-1,0],[0,1]];;
P("grp.extensions.false-abelian-subgroup-of-finite-index-suffices: [s, r^t] = r^(-2t) for t in -5..5: ",
  ForAll([-5..5], t -> LC(ss, rr^t) = rr^(-2*t)), "; [s,r] = r^-2: ", LC(ss, rr) = rr^-2, ", [s,r^2] = r^-4: ", LC(ss, rr^2) = rr^-4,
  "; s r has order 2: ", IsOne((ss*rr)^2), " and r = s * (s r): ", rr = ss*(ss*rr));
# converse of Schur: truncate to k places; central product of k copies of D4
for k in [1, 2, 3] do
  els := Cartesian(Tuples([0,1], k), Tuples([0,1], k), [0,1]);;
  mult := function(g, h) return [List([1..k], i -> (g[1][i]+h[1][i]) mod 2), List([1..k], i -> (g[2][i]+h[2][i]) mod 2), (g[3]+h[3]+g[1]*h[2]) mod 2]; end;;
  R := RegGroup(els, mult);; G := R[1];;
  P("grp.extensions.false-converse-of-schur, ", k, " places: |G| ", Size(G), ", |Z| ", Size(Centre(G)), ", |G'| ", Size(DerivedSubgroup(G)),
    ", index ", Index(G, Centre(G)), ", max class size ", Maximum(List(ConjugacyClasses(G), Size)),
    ", inverse (a,b,c+a.b): ", ForAll([1..Length(els)], i -> els[Position(R[2], R[2][i]^-1)] = [els[i][1], els[i][2], (els[i][3] + els[i][1]*els[i][2]) mod 2]),
    ", exponent ", Exponent(G), ", IdGroup ", IdGroup(G), (function() if k = 1 then return Concatenation(" = D8: ", String(IdGroup(G) = [8,3]),
       ", x1 y1 has order ", String(Order(R[2][Position(els, [[1],[0],0])] * R[2][Position(els, [[0],[1],0])]))); fi; return ""; end)());
od;
# central-by-finite: H_2 power formula with integer unitriangular matrices
UM := function(a, b, c) return [[1, a, c], [0, 1, b], [0, 0, 1]]; end;;
P("grp.extensions.false-central-by-finite-is-finite-times-abelian: (a,b,c)^k = (ka, kb, ...) for k in 1..6, |a|,|b| <= 3: ",
  ForAll(Cartesian([-3..3], [-3..3], [0,1], [1..6]), t -> (function(M) return M[1][2] = t[4]*t[1] and M[2][3] = t[4]*t[2]; end)(UM(t[1], t[2], t[3])^t[4])),
  "; [(1,0,c),(0,1,c')] third coordinate mod 2 = ", List([0,1], c -> List([0,1], c2 -> LC(UM(1,0,c), UM(0,1,c2))[1][3] mod 2)));
# G_d
GdData := function(d)
  local pairs, els, mult;
  pairs := Filtered(Cartesian([1..d], [1..d]), p -> p[1] < p[2]);
  els := Cartesian(Tuples([0,1], d), Tuples([0,1], Length(pairs)));
  mult := function(g, h) return [List([1..d], i -> (g[1][i]+h[1][i]) mod 2),
     List([1..Length(pairs)], t -> (g[2][t] + h[2][t] + g[1][pairs[t][1]]*h[1][pairs[t][2]]) mod 2)]; end;
  return [els, mult, pairs];
end;;
for d in [2, 3, 4] do
  gd := GdData(d);; R := RegGroup(gd[1], gd[2]);; G := R[1];;
  D := DerivedSubgroup(G);; cs := CommSet(G);;
  line := [Size(G), Index(G, Centre(G)), Size(D), Length(cs), Size(Centre(G)) = Size(D) and IsSubgroup(Centre(G), D)];
  if d = 4 then
    w := List(gd[3], p -> 0);; w[Position(gd[3], [1,2])] := 1;; w[Position(gd[3], [3,4])] := 1;;
    el := R[2][Position(gd[1], [[0,0,0,0], w])];;
    Add(line, [el in D, el in cs, el = LC(R[2][Position(gd[1], [[1,0,0,0], 0*w])], R[2][Position(gd[1], [[0,1,0,0], 0*w])]) *
                                       LC(R[2][Position(gd[1], [[0,0,1,0], 0*w])], R[2][Position(gd[1], [[0,0,0,1], 0*w])])]);
  fi;
  P("G_", d, ": [|G|, n, |G'|, #commutators, Z = G'] (+ for d=4: (0,e12+e34) in G', is a commutator, = [(e1,0),(e2,0)][(e3,0),(e4,0)]) = ", line);
od;
# d = 5 by the formula: commutators depend only on (v, v'); count the distinct wedge values; also the plane count
d := 5;; pairs := Filtered(Cartesian([1..d], [1..d]), p -> p[1] < p[2]);;
wedges := Set(List(Tuples(Tuples([0,1], d), 2), t -> List(pairs, p -> (t[1][p[1]]*t[2][p[2]] + t[1][p[2]]*t[2][p[1]]) mod 2)));;
P("x.grp.extensions.schur-centre-finite-index.16: d=5 (by the commutator formula): commutators ", Length(wedges), ", |G'| = 2^", Length(pairs),
  "; 1 + planes (2^d-1)(2^d-2)/6 for d=2..5: ", List([2..5], d -> 1 + (2^d-1)*(2^d-2)/6), "; n^((d-1)/2) = 2^(d(d-1)/2): ", List([2..5], d -> [2^d, 2^(d*(d-1)/2)]));
# exercises
G := DirectProduct(CG(4), Q8());; G2 := DirectProduct(CG(4), A4);;
P("x.grp.extensions.schur-centre-finite-index.01 (C4 as a model of Z): Q8 part: index ", Index(G, Centre(G)), ", commutators ", Length(CommSet(G)),
  ", |G'| ", Size(DerivedSubgroup(G)), ", exp ", Exponent(DerivedSubgroup(G)), "; A4 part: index ", Index(G2, Centre(G2)), ", commutators ", Length(CommSet(G2)),
  ", G' ", SD(DerivedSubgroup(G2)), ", exp ", Exponent(DerivedSubgroup(G2)), "; Q8 [i,j] = -1: ", LC(qi, qj) = qi^2,
  "; lesson [(1 2 3),(1 2 4)] = ", LCP((1,2,3),(1,2,4)));
for m in [2, 3, 4, 5, 6] do
  h := HeisMod(m, m);; R := RegGroup(h[1], h[2]);; G := R[1];;
  P("x.grp.extensions.schur-centre-finite-index.02 m=", m, " (a,b mod m): index ", Index(G, Centre(G)), ", centre = {m|a, m|b}: ",
    Set(List(Filtered([1..Length(h[1])], i -> R[2][i] in Centre(G)), i -> h[1][i])) = Filtered(h[1], g -> g[1] = 0 and g[2] = 0),
    ", commutators ", Length(CommSet(G)), ", G' cyclic of order ", Size(DerivedSubgroup(G)), ": ", IsCyclic(DerivedSubgroup(G)));
od;
bad4 := 0;; c4 := 0;; bad6 := 0;; c6 := 0;; bad12 := 0;; c12 := 0;; bad13 := 0;; c13 := 0;; ex13 := [];;
for n in [1..100] do if n <> 64 then for G in AllSmallGroups(n) do
  ZG := Centre(G); idx := Index(G, ZG);
  if idx = 4 then c4 := c4 + 1; if Size(DerivedSubgroup(G)) <> 2 then bad4 := bad4 + 1; fi; fi;
  if idx > 1 and IsPrimePowerInt(idx) then c6 := c6 + 1; if not IsPGroup(DerivedSubgroup(G)) or (Size(DerivedSubgroup(G)) > 1 and PrimePGroup(DerivedSubgroup(G)) <> SmallestRootInt(idx)) then bad6 := bad6 + 1; fi; fi;
  if idx > 1 and IsAbelian(G/ZG) then c12 := c12 + 1; if Exponent(G/ZG) mod Exponent(DerivedSubgroup(G)) <> 0 then bad12 := bad12 + 1; fi; fi;
  if idx = 6 and not IsAbelian(G) then c13 := c13 + 1; if IdGroup(DerivedSubgroup(G)) <> [3,1] then bad13 := bad13 + 1; fi; if n <= 12 then Add(ex13, SD(G)); fi; fi;
od; fi; od;
P("x.grp.extensions.schur-centre-finite-index.04: groups of order <= 100 (not 64) with [G:Z] = 4: ", c4, ", |G'| <> 2: ", bad4);
G := SmallGroup(24, 3);;
P("x.grp.extensions.schur-centre-finite-index.05: SL(2,3) index ", Index(Sl, Centre(Sl)), ", |G'| ", Size(DerivedSubgroup(Sl)), ", exp G' ", Exponent(DerivedSubgroup(Sl)),
  (function() local a, b, F; F := GF(3); a := [[0,1],[-1,0]]*One(F); b := [[1,1],[1,-1]]*One(F);
     return Concatenation("; det a, b = ", String([DeterminantMat(a), DeterminantMat(b)]), ", ab = a^-1 b^-1: ", String(a*b = a^-1*b^-1),
       ", ab = [[1,-1],[-1,-1]]: ", String(a*b = [[1,-1],[-1,-1]]*One(F)), ", [a,b] = (ab)^2 = -I: ", String(LC(a, b) = (a*b)^2 and (a*b)^2 = -One(a))); end)());
P("x.grp.extensions.schur-centre-finite-index.06: groups of order <= 100 (not 64) with [G:Z] a prime power > 1: ", c6, ", G' not a p-group for that p: ", bad6);
# Ex 7: Z^2 x| C2 (swap), as 3x3 affine integer matrices
sw := [[0,1,0],[1,0,0],[0,0,1]];; tr := function(p, q) return [[1,0,p],[0,1,q],[0,0,1]]; end;;
P("x.grp.extensions.schur-centre-finite-index.07: [s, (p,q)] = (q-p, p-q) for |p|,|q| <= 4: ",
  ForAll(Cartesian([-4..4], [-4..4]), t -> LC(sw, tr(t[1], t[2])) = tr(t[2]-t[1], t[1]-t[2])),
  ", s (1,0) s^-1 = (0,1): ", sw*tr(1,0)*sw^-1 = tr(0,1), ", (1,1) commutes with s: ", sw*tr(1,1) = tr(1,1)*sw);
P("x.grp.extensions.schur-centre-finite-index.08: D_infinity s(k) = -k and sr(k) = -k-1 have order 2: ", [IsOne(ss^2), IsOne((ss*rr)^2)],
  " (ss*rr is the matrix of k -> -(k+1) acting on columns: ", ss*rr, ")");
fails9 := 0;;
for n in [1..60] do if n <> 32 then for G in AllSmallGroups(n) do idx := Index(G, Centre(G));
  for t in Tuples(GeneratorsOfGroup(G), 2) do x := t[1]; y := t[2]; c := LC(x, y);
    if not (c^idx in Centre(G) and c^idx = (y*c*y^-1)^idx and c^(idx+1) = c*(y*c*y^-1)^idx and c*y*c*y^-1 = LC(x, y^2) and y*c*y^-1 = LC(y*x*y^-1, y)) then fails9 := fails9 + 1; fi;
  od; od; fi; od;
P("x.grp.extensions.schur-centre-finite-index.09: steps 1-4 on generator pairs, groups of order <= 60 except 32: failures ", fails9);
H := AlternatingGroup(3);;
P("x.grp.extensions.schur-centre-finite-index.10: S3, H = A3: Z(H) = A3: ", Centre(H) = H, ", D = H n Z(S3) = ", Elements(Intersection(H, Centre(S3))));
h := HeisMod(2, 8);; R := RegGroup(h[1], h[2]);; G := R[1];;
P("x.grp.extensions.schur-centre-finite-index.11 (H_2 with a,b mod 8): k with g -> g^k a homomorphism, k = 0..15: ",
  Filtered([0..15], k -> ForAll(Tuples(GeneratorsOfGroup(G), 2), t -> (t[1]*t[2])^k = t[1]^k*t[2]^k) and
     ForAll(Tuples(R[2]{[1..40]}, 2), t -> (t[1]*t[2])^k = t[1]^k*t[2]^k)),
  "; x^2 y^2 = ", h[1][Position(R[2], (R[2][Position(h[1], [1,0,0])]^2)*(R[2][Position(h[1], [0,1,0])]^2))],
  ", (xy)^2 = ", h[1][Position(R[2], (R[2][Position(h[1], [1,0,0])]*R[2][Position(h[1], [0,1,0])])^2)],
  "; r(r-1)/2 for r = 0..3: ", List([0..3], r -> r*(r-1)/2));
P("x.grp.extensions.schur-centre-finite-index.12: groups of order <= 100 (not 64), G/Z abelian non-trivial: ", c12, ", exp G' not dividing exp G/Z: ", bad12);
G := SmallGroup(12, 1);;
P("x.grp.extensions.schur-centre-finite-index.13: groups of order <= 100 (not 64) with G/Z of order 6 (so ~ S3): ", c13, ", G' not C3: ", bad13,
  "; those of order <= 12: ", ex13, "; dicyclic 12: |Z| ", Size(Centre(G)), ", G/Z ", SD(G/Centre(G)));

# ---- common definitions, restored before each lesson (earlier sections reuse these names)
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; S3 := SymmetricGroup(3);;
VV := Group((1,2)(3,4),(1,3)(2,4));;
r := (1,2,3,4);; s := (2,4);; D4 := Group(r, s);;
LP := l -> Product(Reversed(l));;
C42 := AbelianGroup(IsPermGroup, [4, 2]);;
x := C42.1;; y := C42.2;;
Q8g := Q8();; qi := Q8g.1;; qj := Q8g.2;;
Print("#time ", Runtime(), "\n");
Print("\n===== 08-burnside-normal-complement.md\n");
if not IsBound(Sl) then Sl := SL(2, 3); fi;
if not IsBound(SylowList) then SylowList := function(G, p) return AsList(ConjugacyClassSubgroups(G, SylowSubgroup(G, p))); end; fi;
# Normal p-complement: the subgroup generated by the p'-elements, if its order is the p'-part.
PprimeGen := function(G, p) local cl;
  cl := Filtered(ConjugacyClasses(G), c -> Order(Representative(c)) mod p <> 0);
  return NormalClosure(G, Subgroup(G, List(cl, Representative)));
end;;
PPart := function(n, p) local q; q := 1; while n mod p = 0 do n := n/p; q := q*p; od; return q; end;;
HasNPC := function(G, p) return Size(PprimeGen(G, p)) = Size(G)/PPart(Size(G), p); end;;
BurnsideHyp := function(G, p) local P; P := SylowSubgroup(G, p); return Normalizer(G, P) = Centralizer(G, P); end;;
Focal := function(G, P) local gens, reps, x, y, firsts, i;
  # x^-1 y over pairs conjugate in G; generated by x0^-1 y with x0 a fixed element of P in each G-class
  reps := []; firsts := []; gens := [];
  for y in AsList(P) do
    i := PositionProperty(reps, x -> IsConjugate(G, x, y));
    if i = fail then Add(reps, y); else Add(gens, reps[i]^-1*y); fi;
  od;
  return Subgroup(P, Concatenation([One(P)], gens));
end;;
# transfer G -> P/P' (left transversal; GAP product; target abelian, so the order of factors is irrelevant)
TransferToAb := function(G, P) local T, hom, A;
  T := List(RightCosets(G, P), c -> Representative(c)^-1);   # left transversal
  hom := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P)); A := Range(hom);
  return function(g) local res, t, j, h;
    res := One(A);
    for t in T do
      j := First(T, u -> u^-1*g*t in P); h := j^-1*g*t; res := res * Image(hom, h);
    od;
    return [res, hom];
  end;
end;;
# pair
P("grp.extensions.pair-s3-at-2-and-a4-at-3: S3, p=2: |N(P)| ", Size(Normalizer(S3, Group((1,2)))), ", p'-elements form normal A3: ", HasNPC(S3, 2),
  "; A4, p=3: |N(P)| ", Size(Normalizer(A4, Group((1,2,3)))), ", 3'-elements = V4: ", PprimeGen(A4, 3) = VV, ", HasNPC ", HasNPC(A4, 3),
  "; A4, p=2: odd-order elements ", Number(AsList(A4), g -> Order(g) mod 2 = 1), ", HasNPC ", HasNPC(A4, 2),
  ", (1 2)(3 4) conjugated by (1 2 3) (lesson g x g^-1 = x^g in GAP): ", ((1,2)(3,4))^(1,2,3));
# theorems swept
cnt := 0;; bad := [0,0,0,0,0,0];;
for n in [2..60] do if not n in [64] then for G in AllSmallGroups(n) do for p in Filtered(Set(Factors(n)), IsPrimeInt) do
  cnt := cnt + 1; P0 := SylowSubgroup(G, p); N := Normalizer(G, P0); C := Centralizer(G, P0); npc := HasNPC(G, p);
  if N = C and not npc then bad[1] := bad[1] + 1; fi;                      # Burnside
  if N = C and not IsAbelian(P0) then bad[2] := bad[2] + 1; fi;            # hypothesis forces P abelian
  if IsAbelian(P0) and (N = C) <> npc then bad[3] := bad[3] + 1; fi;      # converse for abelian P (Ex 2)
  if p = Minimum(Factors(n)) and IsCyclic(P0) and not (N = C) then bad[4] := bad[4] + 1; fi;   # cyclic Sylow, smallest prime
  if Size(P0) <= 32 then F := Focal(G, P0);
    if not (IsSubgroup(F, DerivedSubgroup(P0)) and F = Intersection(P0, DerivedSubgroup(G))) then bad[5] := bad[5] + 1; fi;
    if IsAbelian(P0) and Intersection(P0, DerivedSubgroup(G)) <> Intersection(P0, DerivedSubgroup(N)) then bad[6] := bad[6] + 1; fi;   # Ex 16
  fi;
od; od; fi; od;
P("theorems of lesson 08, (G,p) with |G| <= 60 (", cnt, " pairs): failures of [Burnside, N=C => P abelian, converse for abelian P, cyclic Sylow at smallest prime, focal = P n G' >= P', Ex16 P n G' = P n N'] = ", bad);
# transfer image and kernel, a few groups
trc := 0;; trbad := 0;;
for n in [2..40] do if n <> 32 then for G in AllSmallGroups(n) do for p in Filtered(Set(Factors(n)), IsPrimeInt) do
  P0 := SylowSubgroup(G, p); if Size(P0) < n then
  V := TransferToAb(G, P0); hom := V(One(G))[2];
  img := Group(Concatenation([One(Range(hom))], List(GeneratorsOfGroup(G), g -> V(g)[1])));
  trc := trc + 1;
  if Size(img) <> Size(P0) / Size(Focal(G, P0)) then trbad := trbad + 1; fi;
  if BurnsideHyp(G, p) and not ForAll(GeneratorsOfGroup(P0), x -> V(x)[1] = Image(hom, x^(n/Size(P0)))) then trbad := trbad + 1; fi;
  fi;
od; od; fi; od;
P("focal-subgroup part 4 and Burnside part 1 via an explicit transfer, (G,p) with |G| <= 40 except 32, P not all of G: ", trc, " pairs, failures ", trbad);
V := TransferToAb(A4, Group((1,2,3)));;
P("grp.extensions.eg-transfer-in-a4-at-3: V((1 2 3)) = image of ", PreImagesRepresentative(V(())[2], V((1,2,3))[1]),
  "; kernel = V4: ", Filtered(AsList(A4), g -> IsOne(V(g)[1])) = AsList(VV), "; cosets fixed by x among V4 transversal: ",
  Number(AsList(VV), t -> t^-1*(1,2,3)*t in Group((1,2,3))), " (in GAP product t^-1 x t; the lesson's t^-1 x t is the same test up to the anti-isomorphism)");
A5 := AlternatingGroup(5);; P2 := Group((1,2)(3,4), (1,3)(2,4));;
G168 := Group((1,2,3,4,5,6,7), (1,2)(3,6));;
P("grp.extensions.eg-two-simple-groups-against-the-bound: A5: |N(V4)| ", Size(Normalizer(A5, P2)), ", N = A4 fixing 5: ", Normalizer(A5, P2) = AlternatingGroup(4),
  ", C(V4) = V4: ", Centralizer(A5, P2) = P2, "; G168: order ", Size(G168), ", simple ", IsSimple(G168), ", Sylow 2 ", SD(SylowSubgroup(G168, 2)),
  ", ~ GL(3,2): ", IdGroup(G168) = IdGroup(GL(3,2)), "; normal p-complements: A5 ", List([2,3,5], p -> HasNPC(A5, p)), ", G168 ", List([2,3,7], p -> HasNPC(G168, p)));
# simple group restriction, simple groups of order <= 10^5
si := SimpleGroupsIterator(60, 100000);; res := [];;
for G in si do p := Minimum(Factors(Size(G))); Add(res, [Size(G), Size(G) mod p^3 = 0 or (p = 2 and Size(G) mod 12 = 0)]); od;
P("grp.extensions.simple-group-order-restriction: non-abelian simple groups of order <= 10^5: ", Length(res), ", failing the restriction: ", Filtered(res, r -> not r[2]));
# least orders of the false statements
LeastOrder := function(test, maxn) local n, G; for n in [1..maxn] do for G in AllSmallGroups(n) do if test(G) then return [n, IdGroup(G)]; fi; od; od; return fail; end;;
P("grp.extensions.false-abelian-sylow-suffices: S3 p=3: abelian P ", IsAbelian(SylowSubgroup(S3,3)), ", NPC ", HasNPC(S3, 3),
  "; least order with abelian Sylow and no NPC: ", LeastOrder(G -> ForAny(Filtered(Set(Factors(Size(G))), IsPrimeInt), p -> IsAbelian(SylowSubgroup(G, p)) and not HasNPC(G, p)), 30));
P("grp.extensions.false-smallest-prime-abelian-sylow: A4 p=2 NPC ", HasNPC(A4, 2), "; least order (smallest prime, abelian Sylow, no NPC): ",
  LeastOrder(G -> Size(G) > 1 and (function(p) return IsAbelian(SylowSubgroup(G, p)) and not HasNPC(G, p); end)(Minimum(Factors(Size(G)))), 60),
  "; least odd order: ", (function() local n, G, p; for n in [3,5..199] do for G in AllSmallGroups(n) do p := Minimum(Factors(n));
       if IsAbelian(SylowSubgroup(G, p)) and not HasNPC(G, p) then return [n, IdGroup(G)]; fi; od; od; return fail; end)());
P8 := Group((1,2,3,4), (2,4));;
P("grp.extensions.false-self-normalising-sylow-suffices: S4: N(P) = P ", Normalizer(S4, P8) = P8, ", NPC ", HasNPC(S4, 2),
  "; least order with some N(P)=P and no NPC: ", LeastOrder(G -> ForAny(Filtered(Set(Factors(Size(G))), IsPrimeInt), p -> Normalizer(G, SylowSubgroup(G,p)) = SylowSubgroup(G,p) and not HasNPC(G, p)), 60),
  "; least odd p: ", (function() local n, G, p; for n in [3..220] do for G in AllSmallGroups(n) do for p in Difference(Set(Factors(n)), [2]) do
       if Normalizer(G, SylowSubgroup(G,p)) = SylowSubgroup(G,p) and not HasNPC(G, p) then return [n, p, IdGroup(G)]; fi; od; od; od; return fail; end)(),
  "; C6 at 2: hypothesis ", BurnsideHyp(CG(6), 2));
P("grp.extensions.false-fusion-in-the-centraliser: C_A4(V4) = V4: ", Centralizer(A4, VV) = VV, ", involutions conjugate in A4: ", IsConjugate(A4, (1,2)(3,4), (1,3)(2,4)),
  "; lesson conjugation by (1 2 3), (1 3 2) of (1 2)(3 4): ", [((1,2)(3,4))^(1,2,3), ((1,2)(3,4))^(1,3,2)]);
P("grp.extensions.false-subgroup-not-sylow: C4, Q of order 2: complements ", (function(C4) return Length(ComplementClassesRepresentatives(C4, Subgroup(C4, [C4.1^2]))); end)(CG(4)),
  "; least order of (G, p-subgroup Q central in N(Q), no normal complement to Q): ",
  LeastOrder(G -> ForAny(Filtered(List(ConjugacyClassesSubgroups(G), Representative), Q -> IsPGroup(Q) and Size(Q) > 1),
     Q -> IsSubgroup(Centre(Normalizer(G, Q)), Q) and not ForAny(NormalSubgroups(G), K -> Size(Intersection(K, Q)) = 1 and Size(K)*Size(Q) = Size(G))), 30));
# exercises
D12 := Group((1,2,3,4,5,6), (2,6)(3,5));;
twelve := [["C12", CG(12)], ["C2xC6", AbelianGroup(IsPermGroup, [2,6])], ["A4", A4], ["D6", D12], ["Dic3", SmallGroup(12,1)]];;
P("x.grp.extensions.burnside-normal-complement.01: [group, p, P, |N(P)|, P central in N(P), NPC, |NPC|] = ",
  List(Cartesian(twelve, [2,3]), t -> [t[1][1], t[2], SD(SylowSubgroup(t[1][2], t[2])), Size(Normalizer(t[1][2], SylowSubgroup(t[1][2], t[2]))),
     BurnsideHyp(t[1][2], t[2]), HasNPC(t[1][2], t[2]), Size(PprimeGen(t[1][2], t[2]))]));
G := DirectProduct(D4, CG(3));;
c3b := 0;; c3 := 0;;
for n in [2..60] do if not n in [64, 96] then for G2 in AllSmallGroups(n) do for p in Filtered(Set(Factors(n)), IsPrimeInt) do
  if BurnsideHyp(G2, p) then
    for H in List(ConjugacyClassesSubgroups(G2), Representative) do
      if IsSubgroup(H, SylowSubgroup(G2, p)) or ForAny(SylowList(G2, p), Q -> IsSubgroup(H, Q)) then c3 := c3 + 1; if not HasNPC(H, p) then c3b := c3b + 1; fi; fi;
    od;
  fi; od; od; fi; od;
P("x.grp.extensions.burnside-normal-complement.03: (a) D4 at 2: NPC ", HasNPC(D4, 2), ", hypothesis ", BurnsideHyp(D4, 2), "; D4 x C3: NPC ", HasNPC(G, 2), ", hypothesis ", BurnsideHyp(G, 2),
  "; (b) subgroups containing a Sylow p-subgroup, groups of order <= 60, when hypothesis holds: ", c3, ", without NPC: ", c3b);
Q3 := Group((1,2,3));;
P("x.grp.extensions.burnside-normal-complement.04: Foc(P) = ", Elements(Focal(S4, P8)), " = P n A4: ", Focal(S4, P8) = Intersection(P8, A4),
  ", P' = ", Elements(DerivedSubgroup(P8)), ", |P/P'| ", Size(P8)/Size(DerivedSubgroup(P8)), ", transfer image order ",
  (function() local V; V := TransferToAb(S4, P8); return Size(Group(Concatenation([One(Range(V(())[2]))], List(GeneratorsOfGroup(S4), g -> V(g)[1])))); end)(),
  "; Foc(Q) = Q: ", Focal(S4, Q3) = Q3, ", transfer to Q trivial: ", (function() local V; V := TransferToAb(S4, Q3); return ForAll(GeneratorsOfGroup(S4), g -> IsOne(V(g)[1])); end)());
P("x.grp.extensions.burnside-normal-complement.05: numbers excluded by the restriction: ",
  Filtered([30, 105, 140, 200, 220, 300, 1001], n -> not (function(p) return n mod p^3 = 0 or (p = 2 and n mod 12 = 0); end)(Minimum(Factors(n)))),
  "; groups of order 200 with normal Sylow 5: ", ForAll(AllSmallGroups(200), G -> IsNormal(G, SylowSubgroup(G, 5))), "; 300 divides 360: ", 360 mod 300 = 0);
c6 := [0,0];; b6 := [0,0];; ex6 := [];;
for m in [1,3..49] do for G in AllSmallGroups(4*m) do P0 := SylowSubgroup(G, 2);
  hasIdx4 := ForAny(NormalSubgroups(G), K -> Index(G, K) = 4);
  if IsCyclic(P0) then c6[1] := c6[1] + 1; if not hasIdx4 then b6[1] := b6[1] + 1; fi; else c6[2] := c6[2] + 1; if not hasIdx4 then b6[2] := b6[2] + 1; Add(ex6, IdGroup(G)); fi; fi;
od; od;
P("x.grp.extensions.burnside-normal-complement.06: groups of order 4m, m odd <= 49: (a) cyclic Sylow 2: ", c6[1], ", without normal subgroup of index 4: ", b6[1],
  "; (b) V4 Sylow: ", c6[2], ", without: ", b6[2], ", first ", ex6{[1..Minimum(3, Length(ex6))]}, " (A4 = [12,3]); C5:C4 = SmallGroup(20,3): cyclic Sylow ",
  IsCyclic(SylowSubgroup(SmallGroup(20,3), 2)), ", NPC C5 ", HasNPC(SmallGroup(20,3), 2));
V := TransferToAb(A4, VV);;
P("x.grp.extensions.burnside-normal-complement.07: transfer A4 -> V4 trivial: ", ForAll(AsList(A4), g -> IsOne(V(g)[1])), ", Foc(V4) = V4: ", Focal(A4, VV) = VV,
  ", (1 2 3) commutes with (1 2)(3 4): ", (1,2,3)*(1,2)(3,4) = (1,2)(3,4)*(1,2,3));
G := SmallGroup(21, 1);;
P("x.grp.extensions.burnside-normal-complement.08: non-abelian group of order 21: N(P3) = P3: ", Normalizer(G, SylowSubgroup(G,3)) = SylowSubgroup(G,3),
  ", NPC = Sylow 7: ", PprimeGen(G, 3) = SylowSubgroup(G, 7), "; odd orders <= 495 with 3 || n and fewer than 60 groups: orders with a group without NPC at 3: ",
  Number(Filtered([3,9..495], n -> n mod 9 <> 0 and NumberSmallGroups(n) < 60), n -> ForAny(AllSmallGroups(n), G -> not HasNPC(G, 3))));
P("x.grp.extensions.burnside-normal-complement.09: groups of order 396: ", NumberSmallGroups(396), ", simple: ", Number(AllSmallGroups(396), IsSimple),
  ", divisors of 36 that are 1 mod 11: ", Filtered(DivisorsInt(36), d -> d mod 11 = 1), ", groups of order 33 all cyclic: ", ForAll(AllSmallGroups(33), IsCyclic));
P("x.grp.extensions.burnside-normal-complement.10: S4, x=(1 3)(2 4), y=(1 2)(3 4) in P: ", [(1,3)(2,4) in P8, (1,2)(3,4) in P8],
  ", conjugate in N(P)=P: ", IsConjugate(P8, (1,3)(2,4), (1,2)(3,4)), "; least order with fusion not controlled by N(P): ",
  LeastOrder(G -> ForAny(Filtered(Set(Factors(Size(G))), IsPrimeInt), function(p) local P0, N; P0 := SylowSubgroup(G, p); N := Normalizer(G, P0);
     return ForAny(Tuples(AsList(P0), 2), t -> IsConjugate(G, t[1], t[2]) and not IsConjugate(N, t[1], t[2])); end), 30));
b11 := 0;; b12 := 0;; b13 := 0;; c13 := 0;; ex13 := [];;
for n in [1..200] do if not n in [64, 128, 192] then for G in AllSmallGroups(n) do
  if ForAny(Filtered(Set(Factors(n)), IsPrimeInt), p -> not IsSubgroup(DerivedSubgroup(SylowSubgroup(G, p)), Intersection(Centre(G), DerivedSubgroup(G), SylowSubgroup(G, p)))) then b11 := b11 + 1; fi;
  if (n = 1 or ForAll(Filtered(Set(Factors(n)), IsPrimeInt), p -> HasNPC(G, p))) <> IsNilpotentGroup(G) then b12 := b12 + 1; fi;
  if n mod 4 = 0 and n mod 8 <> 0 and IdGroup(SylowSubgroup(G, 2)) = [4,2] then c13 := c13 + 1;
    i := ForAny(NormalSubgroups(G), K -> IsOddInt(Size(K)) and Index(G, K) = 4 and IdGroup(G/K) = [4,2]);
    ii := not ForAny(NormalSubgroups(G), K -> Index(G, K) = 2);
    if i = ii then b13 := b13 + 1; fi; if ii and Length(ex13) < 4 then Add(ex13, IdGroup(G)); fi;
  fi;
od; fi; od;
P("x.grp.extensions.burnside-normal-complement.11 (a): groups of order <= 200 except 64,128,192, failures of Z n G' n P <= P': ", b11,
  "; (c) SL(2,3): -I in Z n G': ", -One(Sl) in Intersection(Centre(Sl), DerivedSubgroup(Sl)), ", G' ", SD(DerivedSubgroup(Sl)));
P("x.grp.extensions.burnside-normal-complement.12: NPC for all p <=> nilpotent, same range: failures ", b12);
P("x.grp.extensions.burnside-normal-complement.13: groups with V4 Sylow 2-subgroup, same range: ", c13, ", not exactly one of (i),(ii): ", b13, "; first with (ii): ", ex13,
  "; D6 (i): ", ForAny(NormalSubgroups(D12), K -> Index(D12, K) = 4 and IsOddInt(Size(K))), ", A5 (ii): ", not ForAny(NormalSubgroups(A5), K -> Index(A5, K) = 2));
G := DirectProduct(S3, CG(3));; P0 := SylowSubgroup(G, 3);;
P("x.grp.extensions.burnside-normal-complement.14: S3 x C3 p=3: P abelian ", IsAbelian(P0), ", hypothesis ", BurnsideHyp(G, 3), ", normal subgroup of index 3 ",
  ForAny(NormalSubgroups(G), K -> Index(G, K) = 3), ", NPC ", HasNPC(G, 3), ", |Foc| ", Size(Focal(G, P0)), ", transfer image ",
  (function() local V; V := TransferToAb(G, P0); return Size(Group(Concatenation([One(P0)], List(GeneratorsOfGroup(G), g -> V(g)[1])))); end)());
P("x.grp.extensions.burnside-normal-complement.15: A5: [p, P, |N|, |C|, P abelian, N = C] = ",
  List([2,3,5], p -> (function(P0) return [p, SD(P0), Size(Normalizer(A5, P0)), Size(Centralizer(A5, P0)), IsAbelian(P0), Normalizer(A5, P0) = Centralizer(A5, P0)]; end)(SylowSubgroup(A5, p))),
  "; N((1 2 3)) = listed six: ", Set(Normalizer(A5, Group((1,2,3)))) = Set([(), (1,2,3), (1,3,2), (1,2)(4,5), (1,3)(4,5), (2,3)(4,5)]),
  ", (2 5)(3 4) inverts (1 2 3 4 5): ", ((1,2,3,4,5))^((2,5)(3,4)) = (1,2,3,4,5)^-1, "; simple groups <= 10^5 with some Sylow in Z(N(P)): ",
  (function() local c, G; c := 0; for G in SimpleGroupsIterator(60, 20000) do if ForAny(Filtered(Set(Factors(Size(G))), IsPrimeInt), p -> BurnsideHyp(G, p)) then c := c + 1; fi; od; return c; end)(),
  " (of ", (function() local c, G; c := 0; for G in SimpleGroupsIterator(60, 20000) do c := c + 1; od; return c; end)(), " simple groups of order <= 20000)");
P("x.grp.extensions.burnside-normal-complement.16: A5 p=2: N' = P ", DerivedSubgroup(Normalizer(A5, P2)) = P2);

# ---- common definitions, restored before each lesson (earlier sections reuse these names)
S4 := SymmetricGroup(4);; A4 := AlternatingGroup(4);; S3 := SymmetricGroup(3);;
VV := Group((1,2)(3,4),(1,3)(2,4));;
r := (1,2,3,4);; s := (2,4);; D4 := Group(r, s);;
LP := l -> Product(Reversed(l));;
C42 := AbelianGroup(IsPermGroup, [4, 2]);;
x := C42.1;; y := C42.2;;
Q8g := Q8();; qi := Q8g.1;; qj := Q8g.2;;
Print("#time ", Runtime(), "\n");
Print("\n===== 09-all-sylow-cyclic.md\n");
if not IsBound(SylowList) then SylowList := function(G, p) return AsList(ConjugacyClassSubgroups(G, SylowSubgroup(G, p))); end; fi;
if not IsBound(LCP) then LCP := function(a, b) return LP([a, b, a^-1, b^-1]); end; fi;
IsZG := G -> ForAll(Filtered(Set(Factors(Size(G))), IsPrimeInt), p -> IsCyclic(SylowSubgroup(G, p)));;
# G(m,n,r) as a permutation group: a = x -> x+1 on Z/m, b = x -> r x on Z/m together with an n-cycle on n more points.
# (Composing right to left, the lesson's b a b^-1 is x -> x + r = a^r; the GAP group is that group or its opposite, which is isomorphic.)
Gmnr := function(m, n, r) local a, b;
  if m = 1 then return CyclicGroup(IsPermGroup, n); fi;
  a := PermList(Concatenation(List([0..m-1], x -> ((x+1) mod m) + 1), [m+1..m+n]));
  b := PermList(Concatenation(List([0..m-1], x -> ((r*x) mod m) + 1), List([1..n], j -> m + (j mod n) + 1)));
  if n = 1 then return Group(a); fi;
  return Group(a, b);
end;;
Admissible := function(m, n, r) return PowerMod(r, n, m) = 1 mod m and Gcd(m, n*(r-1)) = 1; end;;
# triples (m, n, H) of the isomorphism theorem, counted per order N
CountTriples := function(N) local c, m, n, U, Hs;
  c := 0;
  for m in DivisorsInt(N) do n := N/m;
    if Gcd(m, n) = 1 then
      if m = 1 then c := c + 1; else
        U := Units(ZmodnZ(m));
        Hs := Filtered(List(ConjugacyClassesSubgroups(U), Representative), H -> IsCyclic(H) and n mod Size(H) = 0 and
                (Size(H) = 1 and false or (Size(H) > 1 and Gcd(m, Int(MinimalGeneratingSet(H)[1]) - 1) = 1)));
        c := c + Length(Hs);
      fi;
    fi;
  od;
  return c;
end;;
# pair
a := (1,2,3);; b := (1,2);;
F5 := GF(5);; aff := function(u, v) return [[u, 0], [v, 1]] * One(F5); end;;   # x -> u x + v acting on row vectors [x, 1]
tt := aff(1, 1);; bb := aff(2, 0);; F20 := Group(tt, bb);;
P("grp.extensions.pair-s3-and-f20: S3: Z-group ", IsZG(S3), ", lesson [b,a] = ", LCP(b, a), ", b a b^-1 = ", LP([b, a, b^-1]), ", n2 = ", Length(SylowList(S3, 2)),
  "; F20 (affine maps, row action, so GAP product = composition left to right): |G| ", Size(F20), ", Z-group ", IsZG(F20), ", |G'| ", Size(DerivedSubgroup(F20)),
  ", G/G' ", SD(F20/DerivedSubgroup(F20)), ", composition b o t o b^-1 = t^2: ", bb^-1*tt*bb = tt^2, ", n2 = ", Length(SylowList(F20, 2)),
  ", ~ G(5,4,2): ", IdGroup(F20) = IdGroup(Gmnr(5,4,2)), ", b^2 fixes only e in T: ", Number([0..4], v -> (4*v) mod 5 = v));
P("grp.extensions.metacyclic-group: D_k = G(k,2,-1) for k = 3..10: ", ForAll([3..10], k -> IdGroup(Gmnr(k, 2, k-1)) = IdGroup(DihedralGroup(2*k))),
  "; |G(m,n,r)| = mn and a^r relation for admissible-or-not triples with mn <= 60: ",
  ForAll(Filtered(Cartesian([1..20], [1..12], [0..19]), t -> t[1]*t[2] <= 60 and t[3] < t[1] and PowerMod(t[3], t[2], t[1]) = 1 mod t[1]),
     t -> Size(Gmnr(t[1], t[2], t[3])) = t[1]*t[2]));
# coprime automorphisms of a cyclic p-group
bad := 0;; cnt := 0;;
for q in [2, 4, 8, 16, 32, 3, 9, 27, 81, 5, 25, 125, 7, 49, 11, 121, 13] do p := SmallestRootInt(q); if not IsPrimeInt(p) then p := Factors(q)[1]; fi;
  for k in Filtered([2..q-1], k -> Gcd(k, q) = 1) do
    o := OrderMod(k, q);
    if o mod p <> 0 then cnt := cnt + 1;
      if k mod p = 1 or Number([1..q-1], x -> (k*x - x) mod q = 0) > 0 or Gcd(k - 1, q) <> 1 then bad := bad + 1; fi;
    fi;
  od;
  if p = 2 and not IsPrimePowerInt(Phi(q)) and Phi(q) > 1 then bad := bad + 1; fi;
od;
P("grp.extensions.coprime-automorphism-of-cyclic-p-group: units k <> 1 of order prime to p, cyclic p-groups up to order 125: ", cnt, ", failures ", bad,
  "; for p = 2, |Aut C_{2^e}| is a power of 2: ", ForAll([1..7], e -> Phi(2^e) = 2^Maximum(e-1, 0)));
# sweeps over small groups
cntZ := 0;; badS := [0,0,0,0,0,0,0,0];; zcount := [];;
for N in [1..200] do if not N in [64, 128, 192] then zc := 0;
 for G in AllSmallGroups(N) do
  # in-or-out for every cyclic Sylow subgroup
  for p in Filtered(Set(Factors(N)), IsPrimeInt) do P0 := SylowSubgroup(G, p); if IsCyclic(P0) then
    I := Intersection(P0, DerivedSubgroup(G));
    if not (IsSubgroup(DerivedSubgroup(G), P0) or Size(I) = 1) then badS[1] := badS[1] + 1; fi;
    if (Size(I) = 1) <> (Normalizer(G, P0) = Centralizer(G, P0)) then badS[1] := badS[1] + 1; fi;
  fi; od;
  if N = 1 or IsZG(G) then
    zc := zc + 1; cntZ := cntZ + 1; D := DerivedSubgroup(G); m := Size(D); n := N/m;
    if not IsSolvableGroup(G) then badS[2] := badS[2] + 1; fi;
    if not (IsCyclic(D) and IsCyclic(G/D) and Gcd(m, n) = 1 and IsOddInt(m)) then badS[3] := badS[3] + 1; fi;
    # isomorphic to G(m, n, r) for some admissible r
    if not ForAny(Filtered([0..Maximum(m-1,0)], r -> Admissible(m, n, r)), r -> IdGroup(Gmnr(m, n, r)) = IdGroup(G)) then badS[4] := badS[4] + 1; fi;
    # Ex 5 (a), (c); Ex 8 centre; Ex 9 largest prime; Ex 10 subgroups of every order; Ex 13 G' abelian; Ex 16 conjugacy of equal-order subgroups
    if not (m = 1 or ForAll(Set(Factors(m)), p -> IsNormal(G, SylowSubgroup(G, p)))) then badS[5] := badS[5] + 1; fi;
    if IsEvenInt(N) and not ForAny(NormalSubgroups(G), K -> Index(G, K) = 2) then badS[5] := badS[5] + 1; fi;
    if N > 1 and not IsNormal(G, SylowSubgroup(G, Maximum(Factors(N)))) then badS[6] := badS[6] + 1; fi;
    cls := List(ConjugacyClassesSubgroups(G), Representative);
    if Set(List(cls, Size)) <> DivisorsInt(N) or Length(cls) <> Length(DivisorsInt(N)) then badS[7] := badS[7] + 1; fi;
    if not IsAbelian(D) then badS[8] := badS[8] + 1; fi;
  fi;
 od;
 Add(zcount, [N, zc]);
fi; od;
P("lesson 09 theorems, all groups of order <= 200 except 64, 128, 192: Z-groups ", cntZ,
  "; failures of [in-or-out and N=C criterion, solvable, G' and G/G' cyclic coprime with m odd, ~ G(m,n,r) admissible, Ex5(a)+(c), Ex9 largest prime Sylow normal, Ex10/Ex16 one class of subgroups per divisor, Ex13 G' abelian] = ", badS);
P("grp.extensions.z-group-isomorphism: orders N <= 200 (except 64,128,192) where #Z-groups <> #triples (m,n,H): ",
  Filtered(zcount, t -> t[2] <> CountTriples(t[1])));
bad := 0;; cnt := 0;; isob := 0;;
for N in [1..200] do
  adm := Filtered(Concatenation(List(DivisorsInt(N), m -> List(Filtered([0..Maximum(m-1,0)], r -> Admissible(m, N/m, r)), r -> [m, N/m, r]))), t -> true);
  for t in adm do cnt := cnt + 1; G := Gmnr(t[1], t[2], t[3]);
    if not (Size(G) = N and IsZG(G) and Size(DerivedSubgroup(G)) = t[1] and IsCyclic(G/DerivedSubgroup(G))) then bad := bad + 1; fi;
    # Ex 8: centre = <b^k>, order n/k; G/Z ~ G(m, k, r)
    k := OrderMod(t[3] mod Maximum(t[1],1), Maximum(t[1],1)); if t[1] = 1 then k := 1; fi;
    if Size(Centre(G)) <> t[2]/k or Size(Intersection(Centre(G), DerivedSubgroup(G))) <> 1 or IdGroup(G/Centre(G)) <> IdGroup(Gmnr(t[1], k, t[3])) then bad := bad + 1; fi;
  od;
  # isomorphism criterion among admissible triples with the same m, n
  for t in adm do for u in adm do if t[1] = u[1] and t[3] < u[3] and t[1] > 1 then
    same := Set(List([0..t[2]], j -> PowerMod(t[3], j, t[1]))) = Set(List([0..t[2]], j -> PowerMod(u[3], j, u[1])));
    if same <> (IdGroup(Gmnr(t[1], t[2], t[3])) = IdGroup(Gmnr(u[1], u[2], u[3]))) then isob := isob + 1; fi;
  fi; od; od;
od;
P("grp.extensions.z-group-converse + Ex 8: admissible triples with mn <= 200: ", cnt, ", failures ", bad, "; isomorphism criterion (same <r>) failures: ", isob);
P("grp.extensions.cyclic-numbers: N <= 2000 with (all groups cyclic) <> (gcd(N, phi(N)) = 1): ",
  Filtered(Filtered([1..2000], SmallGroupsAvailable), N -> (NumberSmallGroups(N) = 1) <> (Gcd(N, Phi(N)) = 1)), " (orders with the library available: ", Number([1..2000], SmallGroupsAvailable), ")",
  "; square-free N <= 300 with a non-Z-group: ", Filtered(Filtered([1..300], N -> ForAll(Collected(Factors(N)), c -> c[2] = 1) and N > 1), N -> not ForAll(AllSmallGroups(N), IsZG)));
P("grp.extensions.eg-in-or-out-in-s4-and-a4: S4 p=3: |N| ", Size(Normalizer(S4, Group((1,2,3)))), ", N = Sym{1,2,3}: ", Normalizer(S4, Group((1,2,3))) = SymmetricGroup(3),
  ", C = P: ", Centralizer(S4, Group((1,2,3))) = Group((1,2,3)), ", P <= A4 ", IsSubgroup(A4, Group((1,2,3))),
  "; A4: |N| ", Size(Normalizer(A4, Group((1,2,3)))), ", P n A4' = ", Size(Intersection(Group((1,2,3)), DerivedSubgroup(A4))));
tab := [];;
for N in [1..30] do for G in AllSmallGroups(N) do if not IsAbelian(G) and IsZG(G) then
  D := DerivedSubgroup(G); m := Size(D); n := N/m;
  rs := Filtered([0..m-1], r -> Admissible(m, n, r) and IdGroup(Gmnr(m, n, r)) = IdGroup(G));
  Add(tab, [N, m, n, OrderMod(rs[1], m), SD(G), Size(Centre(G))]);
fi; od; od;
P("grp.extensions.eg-small-z-groups: non-abelian Z-groups of order <= 30 [N, m, n, ord r, structure, |Z|]: ", Length(tab), " groups: ", tab);
P("   Z-groups of order 24: ", List(Filtered(AllSmallGroups(24), IsZG), SD), "; dicyclic rows have one involution: ",
  List([[12,1],[20,1],[28,1]], id -> Number(SmallGroup(id[1], id[2]), g -> Order(g) = 2)));
LeastOrderZ := function(test, maxn) local n, G; for n in [1..maxn] do for G in AllSmallGroups(n) do if test(G) then return [n, IdGroup(G)]; fi; od; od; return fail; end;;
G := DirectProduct(CG(3), S3);;
P("grp.extensions.false-cyclic-derived-and-quotient-suffice: C3 x S3: G' ", SD(DerivedSubgroup(G)), ", G/G' ", SD(G/DerivedSubgroup(G)), ", Z-group ", IsZG(G),
  ", ~ G(3,6,2): ", IdGroup(G) = IdGroup(Gmnr(3, 6, 2)), "; least order: ",
  LeastOrderZ(G -> IsCyclic(DerivedSubgroup(G)) and IsCyclic(G/DerivedSubgroup(G)) and not IsZG(G), 60));
P("grp.extensions.false-abelian-sylows-mean-solvable: A5 Sylows ", List([2,3,5], p -> SD(SylowSubgroup(AlternatingGroup(5), p))),
  "; least non-solvable order with all Sylows abelian: ", LeastOrderZ(G -> not IsSolvableGroup(G) and ForAll(Filtered(Set(Factors(Size(G))), IsPrimeInt), p -> IsAbelian(SylowSubgroup(G, p))), 120));
P("grp.extensions.false-m-and-n-determine-the-group: G(5,4,4): |Z| ", Size(Centre(Gmnr(5,4,4))), ", ~ Dic5: ", IdGroup(Gmnr(5,4,4)) = [20,1],
  "; G(5,4,2): |Z| ", Size(Centre(Gmnr(5,4,2))), "; least N with two non-isomorphic Z-groups with the same (m,n): ",
  First([1..200], N -> ForAny(DivisorsInt(N), m -> m > 1 and Gcd(m, N/m) = 1 and
     Length(Set(List(Filtered([0..m-1], r -> Admissible(m, N/m, r)), r -> IdGroup(Gmnr(m, N/m, r))))) > 1)));
P("grp.extensions.false-in-or-out-without-cyclic: D4 P n G' order ", Size(Intersection(D4, DerivedSubgroup(D4))), "; S4: P n A4 ", SD(Intersection(SylowSubgroup(S4,2), A4)),
  "; C3 x S3 at 3: P n G' ", Size(Intersection(SylowSubgroup(G, 3), DerivedSubgroup(G))), "; least order (any P): ",
  LeastOrderZ(G -> ForAny(Filtered(Set(Factors(Size(G))), IsPrimeInt), p -> (function(P0, I) return Size(I) > 1 and I <> P0; end)(SylowSubgroup(G,p), Intersection(SylowSubgroup(G,p), DerivedSubgroup(G)))), 60),
  ", least with P abelian: ",
  LeastOrderZ(G -> ForAny(Filtered(Set(Factors(Size(G))), IsPrimeInt), p -> IsAbelian(SylowSubgroup(G,p)) and (function(P0, I) return Size(I) > 1 and I <> P0; end)(SylowSubgroup(G,p), Intersection(SylowSubgroup(G,p), DerivedSubgroup(G)))), 60));
AllAbCyc := G -> ForAll(List(ConjugacyClassesSubgroups(G), Representative), H -> not IsAbelian(H) or IsCyclic(H));;
P("grp.extensions.false-every-abelian-subgroup-cyclic-suffices: Q8: ", AllAbCyc(Q8g), ", Z-group ", IsZG(Q8g), "; least: ", LeastOrderZ(G -> AllAbCyc(G) and not IsZG(G), 60),
  "; SL(2,5): all abelian subgroups cyclic ", AllAbCyc(SL(2,5)), ", solvable ", IsSolvableGroup(SL(2,5)));
G := Gmnr(15, 2, 4);;
P("grp.extensions.false-converse-without-fixed-point-condition: G(15,2,4): |G'| ", Size(DerivedSubgroup(G)), ", ~ C3 x D5 ", IdGroup(G) = IdGroup(DirectProduct(CG(3), DihedralGroup(IsPermGroup, 10))),
  ", ~ G(5,6,4) ", IdGroup(G) = IdGroup(Gmnr(5, 6, 4)), ", Z-group ", IsZG(G), "; least mn with r^n=1, gcd(m,n)=1, r<>1 mod m and G' <> <a>: ",
  First([1..200], N -> ForAny(DivisorsInt(N), m -> m > 1 and Gcd(m, N/m) = 1 and ForAny(Filtered([2..m-1], r -> PowerMod(r, N/m, m) = 1), r -> Size(DerivedSubgroup(Gmnr(m, N/m, r))) <> m))));
# exercises
ex1 := [["D5", DihedralGroup(10)], ["D6", DihedralGroup(12)], ["Q8", Q8g], ["Dic3", SmallGroup(12,1)], ["A4", A4], ["F20", F20], ["C2xC10", AbelianGroup([2,10])], ["S4", S4], ["C7:C3", SmallGroup(21,1)]];;
P("x.grp.extensions.all-sylow-cyclic.01: [name, Z-group, m, n, ord r] = ", List(ex1, e -> (function(G) local D, m, n, rs; if not IsZG(G) then return [e[1], false]; fi;
   D := DerivedSubgroup(G); m := Size(D); n := Size(G)/m; rs := Filtered([0..m-1], r -> Admissible(m, n, r) and IdGroup(Gmnr(m, n, r)) = IdGroup(G));
   return [e[1], true, m, n, OrderMod(rs[1], m)]; end)(e[2])));
P("x.grp.extensions.all-sylow-cyclic.02: N, all cyclic, gcd(N,phi(N)), phi(N): ", List([255, 1001, 21, 175], N -> [N, NumberSmallGroups(N) = 1, Gcd(N, Phi(N)), Phi(N)]),
  "; C5xC5xC7 non-cyclic ", not IsCyclic(AbelianGroup([5,5,7])));
for N in [30, 42] do
  lst := [];;
  for m in Filtered(DivisorsInt(N), m -> Gcd(m, N/m) = 1) do seen := [];
    for r in Filtered([0..Maximum(m-1,0)], r -> Admissible(m, N/m, r)) do id := IdGroup(Gmnr(m, N/m, r)); if not id in seen then Add(seen, id); Add(lst, [m, N/m, r, id, SD(Gmnr(m, N/m, r))]); fi; od;
  od;
  P("x.grp.extensions.all-sylow-cyclic.03: order ", N, ": ", Length(lst), " groups (", NumberSmallGroups(N), " in the library): ", lst);
od;
P("   names: G(7,6,3) ~ AGL(1,7): ", IdGroup(Gmnr(7,6,3)) = IdGroup(Group(PermList(Concatenation([2..7],[1])), PermList(List([0..6], x -> (3*x mod 7)+1)))),
  ", G(7,6,2) ~ (C7:C3) x C2: ", IdGroup(Gmnr(7,6,2)) = IdGroup(DirectProduct(SmallGroup(21,1), CyclicGroup(2))),
  ", G(7,6,6) ~ D7 x C3: ", IdGroup(Gmnr(7,6,6)) = IdGroup(DirectProduct(DihedralGroup(14), CyclicGroup(3))),
  ", G(3,14,2) ~ S3 x C7: ", IdGroup(Gmnr(3,14,2)) = IdGroup(DirectProduct(SymmetricGroup(3), CyclicGroup(IsPermGroup, 7))),
  ", G(3,10,2) ~ S3 x C5: ", IdGroup(Gmnr(3,10,2)) = IdGroup(DirectProduct(SymmetricGroup(3), CyclicGroup(IsPermGroup, 5))),
  ", G(5,6,4) ~ D5 x C3: ", IdGroup(Gmnr(5,6,4)) = IdGroup(DirectProduct(DihedralGroup(10), CyclicGroup(3))));
IsMetacyclicG := G -> ForAny(NormalSubgroups(G), N -> IsCyclic(N) and IsCyclic(G/N));;
P("x.grp.extensions.all-sylow-cyclic.04: (a) Q8 metacyclic ", IsMetacyclicG(Q8g), "; (b) Q8: cyclic normal N with cyclic quotient and a complement: ",
  ForAny(NormalSubgroups(Q8g), N -> IsCyclic(N) and IsCyclic(Q8g/N) and ComplementClassesRepresentatives(Q8g, N) <> []),
  "; (c) Z-groups of order <= 200 (sweep above) are ~ G(m,n,r), hence metacyclic; (d) V4 metacyclic ", IsMetacyclicG(VV), ", Z-group ", IsZG(VV));
P("x.grp.extensions.all-sylow-cyclic.05: (b) S3 Sylow 2 normal ", IsNormal(S3, Group((1,2))), "; (d) S3 normal subgroup of order 2 ", ForAny(NormalSubgroups(S3), K -> Size(K) = 2),
  "; (e) C4: complement of C2 ", (function(C4) return ComplementClassesRepresentatives(C4, Subgroup(C4, [C4.1^2])) <> []; end)(CG(4)), ", Dic3: complement of Z ",
  (function(D) return ComplementClassesRepresentatives(D, Centre(D)) <> []; end)(SmallGroup(12,1)),
  "; Z-groups of order <= 100 with a normal subgroup without complement: ", Number(Filtered(Concatenation(List([2..100], AllSmallGroups)), IsZG), G -> ForAny(NormalSubgroups(G), K -> ComplementClassesRepresentatives(G, K) = [])));
bad6 := 0;;
for N in [2..100] do if N <> 64 then for G in AllSmallGroups(N) do for p in Set(Factors(N)) do
  if Size(DerivedSubgroup(G)) mod p <> 0 and IsNormal(G, SylowSubgroup(G, p)) and not IsSubgroup(Centre(G), SylowSubgroup(G, p)) then bad6 := bad6 + 1; fi;
od; od; fi; od;
P("x.grp.extensions.all-sylow-cyclic.06: all groups of order <= 100 except 64: normal Sylow p, p not dividing |G'|, not central: ", bad6);
P("x.grp.extensions.all-sylow-cyclic.07: least odd order of a non-abelian Z-group: ", First([1,3..99], N -> ForAny(AllSmallGroups(N), G -> not IsAbelian(G) and IsZG(G))),
  "; G(7,3,2): |Z| ", Size(Centre(Gmnr(7,3,2))), ", 2^3 mod 7 = ", 2^3 mod 7);
G := Gmnr(3, 6, 2);;
P("x.grp.extensions.all-sylow-cyclic.11: G(3,6,2): G' ", SD(DerivedSubgroup(G)), ", G/G' ", SD(G/DerivedSubgroup(G)), ", order of 2 mod 3 ", OrderMod(2, 3));
bad14 := 0;; c14 := 0;;
for N in [3,5..399] do if N <> 243 then for G in AllSmallGroups(N) do if AllAbCyc(G) then c14 := c14 + 1; if not IsZG(G) then bad14 := bad14 + 1; fi; fi; od; fi; od;
P("x.grp.extensions.all-sylow-cyclic.14: odd orders <= 399 except 243: groups with all abelian subgroups cyclic ", c14, ", not Z-groups ", bad14);
Hf := function(p, q, s) local d; d := function(x, y) if y mod x = 0 then return 1; fi; return 0; end;
  return 1 + d(p, q-1) + d(p, s-1) + d(q, s-1) + d(p, s-1)*d(q, s-1) + (p-1)*d(p, q-1)*d(p, s-1); end;;
trip := Filtered(Cartesian(Primes{[1..20]}, Primes{[1..20]}, Primes{[1..20]}), t -> t[1] < t[2] and t[2] < t[3] and Product(t) <= 2000);;
P("x.grp.extensions.all-sylow-cyclic.15: (a) pq <= 200: formula 1+[p|q-1] vs library failures: ",
  Number(Filtered(Cartesian(Primes{[1..10]}, Primes{[1..25]}), t -> t[1] < t[2] and t[1]*t[2] <= 200), t -> NumberSmallGroups(t[1]*t[2]) <> 1 + (function() if (t[2]-1) mod t[1] = 0 then return 1; fi; return 0; end)()),
  "; (b) pqs <= 2000: ", Length(trip), " orders, formula vs library failures: ", Filtered(trip, t -> Hf(t[1], t[2], t[3]) <> NumberSmallGroups(Product(t))),
  "; values 30, 42, 273, 182: ", List([[2,3,5],[2,3,7],[3,7,13],[2,7,13]], t -> [Hf(t[1],t[2],t[3]), NumberSmallGroups(Product(t))]));

Print("#time ", Runtime(), "\n");
QUIT;
