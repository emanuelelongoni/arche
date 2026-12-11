# Replay for the atoms
#   grp.permutations.an-simple
#   grp.permutations.an-simple.proof-cases-on-cycle-type-down-to-a-3-cycle
#   grp.permutations.false-a4-is-simple (+ .witness)
#   grp.permutations.false-an-simple-iff-n-at-least-5 (+ .witness)
# Run from the repository root:
#   gap -q library/evidence/replays/grp.permutations.an-simple.g < /dev/null
#
# Scope. Every check below is a computation in finitely many degrees. It tests
# the explicit formulas of the proof and the boundary cases; it does not prove
# the theorem for all n >= 5. The general statement rests on the written proof.
#
# Conventions. The atoms compose permutations right to left, GAP left to right,
# so the atoms' product AB is GAP's B*A, and the atoms' g x g^-1 is GAP's x^g.
# The atoms' element w = g x g^-1 x^-1 is therefore GAP's x^-1 * x^g.

W := function(g, x) return x^-1 * x^g; end;

Is3Cycle := p -> CycleStructurePerm(p) = [ , 1 ];

fails := 0;
Check := function(label, ok)
  if ok <> true then fails := fails + 1; fi;
  Print(label, ": ", ok, "\n");
end;

# The reduction of the proof, case by case. Returns a 3-cycle that the proof
# claims lies in every normal subgroup of A_n containing x, and fails (returns
# fail) if any displayed formula of the proof does not hold for x.
Reduce := function(x, n)
  local cyc, c3, c2, a, g, w, u, h, f, rest;
  cyc := List(Cycles(x, MovedPoints(x)), ShallowCopy);
  SortBy(cyc, c -> -Length(c));
  if Length(cyc[1]) >= 4 then                      # Case 1
    a := cyc[1];
    g := (a[1], a[2], a[3]);
    w := W(g, x);
    if w <> (a[1], a[2], a[4]) then return fail; fi;
    return [1, w];
  fi;
  c3 := Filtered(cyc, c -> Length(c) = 3);
  c2 := Filtered(cyc, c -> Length(c) = 2);
  if Length(c3) >= 2 then                          # Case 2
    a := Concatenation(c3[1], c3[2]);
    g := (a[1], a[2], a[4]);
    w := W(g, x);
    if w <> (a[1], a[2], a[5], a[3], a[4]) then return fail; fi;
    u := Reduce(w, n);                             # w has a 5-cycle: Case 1 applies
    if u = fail or u[1] <> 1 then return fail; fi;
    h := (a[1], a[2], a[5]);                       # the proof's explicit choice
    if W(h, w) <> (a[1], a[2], a[3]) then return fail; fi;
    return [2, W(h, w)];
  fi;
  if Length(c3) = 1 then                           # Case 3
    a := c3[1];
    w := x^2;
    if w <> (a[1], a[3], a[2]) then return fail; fi;
    return [3, w];
  fi;
  if Length(c2) < 2 then return fail; fi;          # Case 4: x is even
  a := Concatenation(c2[1], c2[2]);
  g := (a[1], a[2], a[3]);
  u := W(g, x);
  if u <> (a[1], a[3])(a[2], a[4]) then return fail; fi;
  rest := Difference([1 .. n], a);
  if Length(rest) = 0 then return fail; fi;        # needs a fifth point
  f := rest[1];
  h := (a[1], a[3], f);
  w := W(h, u);
  if w <> (a[1], f, a[3]) then return fail; fi;
  return [4, w];
end;

Print("GAP ", GAPInfo.Version, "\n");

# 1. The proof's formulas on every non-identity element of A_n, n = 5..8.
for n in [5 .. 8] do
  A := AlternatingGroup(n);
  seen := [0, 0, 0, 0];
  ok := true;
  for x in A do
    if x <> () then
      r := Reduce(x, n);
      if r = fail or not Is3Cycle(r[2]) or not r[2] in NormalClosure(A, Group(x)) then
        ok := false;
      else
        seen[r[1]] := seen[r[1]] + 1;
      fi;
    fi;
  od;
  Check(Concatenation("reduction on all of A_", String(n), " minus e, elements per case ", String(seen)), ok);
od;

# 2. The same on one representative of every non-identity class, n = 9..12.
for n in [9 .. 12] do
  A := AlternatingGroup(n);
  ok := ForAll(ConjugacyClasses(A), function(c)
    local x, r;
    x := Representative(c);
    if x = () then return true; fi;
    r := Reduce(x, n);
    return r <> fail and Is3Cycle(r[2]);
  end);
  Check(Concatenation("reduction on class representatives of A_", String(n)), ok);
od;

# 3. Independent of the proof: GAP's own test of simplicity, n = 5..9.
Check("IsSimpleGroup(A_n), n = 5..9", ForAll([5 .. 9], n -> IsSimpleGroup(AlternatingGroup(n))));

# 4. Boundary, n = 4: V is a normal subgroup of A_4 other than 1 and A_4.
A4 := AlternatingGroup(4);
V := Group((1,2)(3,4), (1,3)(2,4));
Check("V normal in A_4, |V| = 4, |A_4| = 12", IsNormal(A4, V) and Size(V) = 4 and Size(A4) = 12);
Check("A_4 is not simple", not IsSimpleGroup(A4));
Check("normal subgroup orders of A_4 are 1, 4, 12", SortedList(List(NormalSubgroups(A4), Size)) = [1, 4, 12]);
# Where the proof stops: for a double transposition x of A_4 every w = g x g^-1 x^-1 stays in V.
Check("in A_4, every g x g^-1 x^-1 with x in V lies in V", ForAll(V, x -> ForAll(A4, g -> W(g, x) in V)));
Check("Case 4 has no fifth point for n = 4", Reduce((1,2)(3,4), 4) = fail);

# 5. Boundary, n <= 3: A_3 is simple of order 3; A_1 and A_2 are trivial.
Check("A_3 is simple of order 3", IsSimpleGroup(AlternatingGroup(3)) and Size(AlternatingGroup(3)) = 3);
Check("A_1 and A_2 are trivial", Size(AlternatingGroup(1)) = 1 and Size(AlternatingGroup(2)) = 1);

Print("failures: ", fails, "\n");
QUIT_GAP(fails);
