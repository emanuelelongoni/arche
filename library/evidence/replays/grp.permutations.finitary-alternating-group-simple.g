# Replay for grp.permutations.finitary-alternating-group-simple and the finitary sign.
# Finite model: permutations of {1..12}, with finite subsets Y in the role of the finite pieces.
failures := 0; Y := []; AY := fail; x := (); y := (); N := fail;
Check := function(label, ok)
  if ok then Print("ok   ", label, "\n"); else Print("FAIL ", label, "\n"); failures := failures + 1; fi;
end;
# sign by the cycle-count formula on a finite set Y containing the support
SignOn := function(s, Y)
  return (-1)^(Length(Y) - Length(Orbits(Group(s), Y)));
end;
rs := RandomSource(IsMersenneTwister, 58);
ok := true;
for i in [1..400] do
  x := Random(rs, SymmetricGroup(8));
  Y := Union(MovedPoints(x), [1]);
  if SignOn(x, Y) <> SignPerm(x) or SignOn(x, Union(Y, [9])) <> SignOn(x, Y)
     or SignOn(x, [1..12]) <> SignOn(x, Y) then ok := false; fi;
od;
Check("the cycle-count sign is the same on Y, on Y with one more point, and on a larger set (400 samples)", ok);
ok := true;
for i in [1..400] do
  x := Random(rs, SymmetricGroup(8)); y := Random(rs, SymmetricGroup(8));
  if not IsSubset(Union(MovedPoints(x), MovedPoints(y)), MovedPoints(x*y)) then ok := false; fi;
od;
Check("supp(xy) lies in supp(x) union supp(y) (400 samples)", ok);
# the capture step: x <> e and y even, Y their supports padded to five points
ok := true;
for i in [1..300] do
  repeat x := Random(rs, AlternatingGroup(7)); until x <> ();
  y := Random(rs, AlternatingGroup(9));
  Y := Union(MovedPoints(x), MovedPoints(y));
  if Length(Y) < 5 then Y := Union(Y, Difference([1..12], Y){[1..5-Length(Y)]}); fi;
  AY := AlternatingGroup(Y);
  N := NormalClosure(AY, Subgroup(AY, [x]));
  if not (y in N and N = AY) then ok := false; fi;
od;
Check("with Y containing both supports and at least five points, the normal closure of x in Alt_Y contains y (300 samples)", ok);
x := (1,2)(3,4); y := (1,2,3);
AY := AlternatingGroup([1..4]);
Check("four points are not enough: the normal closure of (1,2)(3,4) in Alt_{1..4} has order 4 and misses (1,2,3)",
  Size(NormalClosure(AY, Subgroup(AY, [x]))) = 4 and not y in NormalClosure(AY, Subgroup(AY, [x])));
AY := AlternatingGroup([1..5]);
Check("a fifth point repairs it", y in NormalClosure(AY, Subgroup(AY, [x])));
Check("the 3-cycles (1,2,c) for c = 3..12 are different and even",
  Length(Set(List([3..12], c -> (1,2,c)))) = 10 and ForAll([3..12], c -> SignPerm((1,2,c)) = 1));
Print("failures: ", failures, "\n");
QUIT_GAP(failures);
