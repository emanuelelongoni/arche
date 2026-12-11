# Replay for grp.permutations.normal-subgroups-of-sn and its degree-four refuted claim.
failures := 0; ns := [];
Check := function(label, ok)
  if ok then Print("ok   ", label, "\n"); else Print("FAIL ", label, "\n"); failures := failures + 1; fi;
end;
for n in [5..9] do
  S := SymmetricGroup(n);; A := AlternatingGroup(n);;
  ns := NormalSubgroups(S);;
  Check(Concatenation("S_", String(n), " has exactly the normal subgroups 1, A_n, S_n"),
    Length(ns) = 3 and ForAll([TrivialSubgroup(S), A, S], H -> H in ns));
  Check(Concatenation("Z(S_", String(n), ") is trivial"), Size(Centre(S)) = 1);
od;
S := SymmetricGroup(4);; A := AlternatingGroup(4);;
V := Group((1,2)(3,4), (1,3)(2,4));;
ns := NormalSubgroups(S);;
Check("S_4 has exactly four normal subgroups, of orders 1, 4, 12, 24", SortedList(List(ns, Size)) = [1,4,12,24]);
Check("V is normal in S_4", IsNormal(S, V) and V in ns);
Check("normal subgroups of A_4 have orders 1, 4, 12", SortedList(List(NormalSubgroups(A), Size)) = [1,4,12]);
Check("Z(S_4) is trivial", Size(Centre(S)) = 1);
Check("S_4 has three Sylow 2-subgroups, of order 8", Size(SylowSubgroup(S,2)) = 8 and Length(ConjugateSubgroups(S, SylowSubgroup(S,2))) = 3);
Check("no normal subgroup N of S_4 has N meet A_4 = V except V", ForAll(ns, N -> Intersection(N, A) <> V or N = V));
for n in [1..3] do
  S := SymmetricGroup(n);; A := AlternatingGroup(n);;
  Check(Concatenation("every normal subgroup of S_", String(n), " is 1, A_n or S_n"),
    ForAll(NormalSubgroups(S), H -> H = TrivialSubgroup(S) or H = A or H = S));
od;
Print("failures: ", failures, "\n");
QUIT_GAP(failures);
