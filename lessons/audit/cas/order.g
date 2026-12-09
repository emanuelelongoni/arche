# order.g: GAP checks for the cluster lessons/groups/order (13 lessons).
# Run: timeout 900 gap -q order.g < /dev/null
# Each line printed is "<unit> : <what> = <value computed by GAP>".
# The values are compared with the lesson text by hand; see order-findings.md.
# Conventions (README.md): lesson D_n = DihedralGroup(2n); lessons compose
# permutations right to left, GAP left to right.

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
