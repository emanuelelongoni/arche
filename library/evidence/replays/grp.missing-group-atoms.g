# Finite claims of four atoms, checked with GAP. Products are read from left to right.
# Run: gap -q -b --quitonbreak library/evidence/replays/grp.missing-group-atoms.g < /dev/null
# Every check prints "ok <claim>"; the first failure ends GAP with exit code 1.

SizeScreen([200,24]);;
Check := function(claim, value)
  if value <> true then Print("FAILED ", claim, "\n"); QuitGap(1); fi;
  Print("ok ", claim, "\n");
end;

# ---- grp.permutation-groups.eg-pocket-cube ----
corners := ["RFU","LFU","LBU","RBU","RFD","LFD","RBD"];
stickers := Concatenation(List(corners, C -> List(C, f -> [LowercaseString([f])[1], C])));
St := function(name)   # "l:LFD" -> number of the sticker
  local p; p := Position(stickers, [name[1], name{[3..5]}]);
  if p = fail then Error("no such sticker"); fi; return p;
end;
# corner cycle; the face that turns; the cycle in which the other faces move
Turn := function(cyc, face, faces)
  local img, i, s, f, C, D;
  img := [1..21];
  for i in [1..21] do
    f := stickers[i][1]; C := stickers[i][2];
    if C in cyc then
      D := cyc[Position(cyc, C) mod 4 + 1];
      if f <> face then f := faces[Position(faces, f) mod 4 + 1]; fi;
      img[i] := Position(stickers, [f, D]);
    fi;
  od;
  return PermList(img);
end;
R := Turn(["RBU","RBD","RFD","RFU"], 'r', "ubdf");
U := Turn(["RBU","RFU","LFU","LBU"], 'u', "brfl");
F := Turn(["RFU","RFD","LFD","LFU"], 'f', "urdl");
Check("pocket cube: R, U, F are permutations of the 21 stickers of order 4",
  ForAll([R,U,F], g -> g <> fail and Order(g) = 4));
v := U*R*F*R^-1*F^-1*U^-1*R^-1;
w := F^-1*U*F*R*U*R^-1*U^-1;
c := R*U^2*F^2*U*R*U^-1*F^2*U*R^-1*U;
t := R*U*R^-1*U*F^-1*R*U^-1*R^-1*F^2*U^2;
CycOf := function(arg)
  local g, z, l, i;
  g := ();
  for z in arg do
    l := List(z, St); g := g * MappingPermListList(l, Concatenation(l{[2..Length(l)]}, [l[1]]));
  od;
  return g;
end;
Check("pocket cube: cycles of v",
  v = CycOf(["r:RBU","r:RFD","u:RBU","d:RFD","b:RBU","f:RFD"], ["r:RFU","u:RFU","f:RFU"]));
Check("pocket cube: cycles of w",
  w = CycOf(["r:RBU","u:RFU","b:RBU","f:RFU","u:RBU","r:RFU"], ["r:RFD","d:RFD","f:RFD"]));
Check("pocket cube: cycles of c",
  c = CycOf(["r:RFU","r:RFD"], ["f:RFU","d:RFD"], ["u:RFU","f:RFD"]));
Check("pocket cube: cycles of t",
  t = CycOf(["r:RFU","f:RFU","u:RFU"], ["r:RFD","f:RFD","d:RFD"]));
base := List(["l:LFD","l:LBU","l:LFU","r:RBD","r:RBU","r:RFD"], St);
gens := [[R,U,F],[R,U],[R,U^-1*R*U],[R,v,w],[v,w],[c,t]];
orbs := [21,18,15,12,9,6];
G := Group(R,U,F);
stab := G;
for i in [1..6] do
  Check(Concatenation("pocket cube: level ", String(i), ", elements fix the earlier points"),
    ForAll(gens[i], g -> ForAll(base{[1..i-1]}, b -> b^g = b)));
  Check(Concatenation("pocket cube: level ", String(i), ", orbit of length ", String(orbs[i])),
    Length(Orbit(Group(gens[i]), base[i])) = orbs[i]);
  Check(Concatenation("pocket cube: level ", String(i), ", elements of this and the later levels generate the stabilizer"),
    Group(Concatenation(gens{[i..6]})) = stab);
  stab := Stabilizer(stab, base[i]);
od;
Check("pocket cube: level 7 is trivial", IsTrivial(stab));
Check("pocket cube: |G| = 3674160 = 7! 3^6",
  Size(G) = 3674160 and Size(G) = Product(orbs) and Size(G) = Factorial(7)*3^6);
# the run of the algorithm: input R, U, F, U'RU, v, w, c, t
inp := [R,U,F,U^-1*R*U,v,w,c,t];
S := [inp, [R,U,U^-1*R*U,v,w,c,t], [R,U^-1*R*U,v,w,c,t], [R,v,w,c,t], [v,w,c,t], [c,t]];
Check("pocket cube, run: the eight generators are distinct", IsDuplicateFreeList(inp));
for i in [1..6] do
  Check(Concatenation("pocket cube, run: S_", String(i), " consists of the generators that fix the first ", String(i-1), " points"),
    Set(S[i]) = Set(Filtered(inp, g -> ForAll(base{[1..i-1]}, b -> b^g = b))));
  Check(Concatenation("pocket cube, run: the orbit under S_", String(i), " has length ", String(orbs[i])),
    Length(Orbit(Group(S[i]), base[i])) = orbs[i]);
od;
# level 6, transcribed from the table: point, word
tab6 := [["r:RFD",()], ["r:RFU",c], ["f:RFD",t], ["f:RFU",c*t], ["u:RFU",t*c], ["d:RFD",t*t]];
words6 := List(tab6, x -> x[2]);
Check("pocket cube, run: level 6, the six words carry r:RFD to the stated points",
  ForAll(tab6, x -> St("r:RFD")^x[2] = St(x[1])) and Length(Set(tab6, x -> x[1])) = 6);
Check("pocket cube, run: level 6, c^2 = 1, t^3 = 1, ctc = tt", c^2 = () and t^3 = () and c*t*c = t*t);
Check("pocket cube, run: level 6, the six words form a group",
  Length(Set(words6)) = 6 and Set(words6) = Set(Elements(Group(c,t))));
# level 5, transcribed from the table: point, word, entries for s = v, w, c, t
tab5 := [
  ["r:RBU", (),  [(),  (),  c,   t  ]],
  ["r:RFD", v,   [(),  (),  (),  () ]],
  ["u:RFU", w,   [(),  (),  c*t, c*t]],
  ["u:RBU", v*v, [c,   c,   c,   t  ]],
  ["d:RFD", v*w, [c,   t,   c,   t*c]],
  ["r:RFU", v*c, [(),  c,   (),  t  ]],
  ["f:RFD", v*t, [t*t, c*t, c*t, t*c]],
  ["f:RFU", w*v, [c,   c,   c,   t*c]],
  ["b:RBU", w*w, [t,   c,   c,   t  ]]];
Check("pocket cube, run: level 5, the nine words carry r:RBU to the stated points",
  ForAll(tab5, x -> St("r:RBU")^x[2] = St(x[1])) and Length(Set(tab5, x -> x[1])) = 9);
rep5 := function(p) return First(tab5, x -> St(x[1]) = p)[2]; end;
for x in tab5 do
  for j in [1..4] do
    Check(Concatenation("pocket cube, run: level 5, entry for ", x[1], " and s = ", ["v","w","c","t"][j]),
      x[2]*S[5][j]*rep5(St(x[1])^S[5][j])^-1 = x[3][j]);
  od;
od;
# representatives for all levels: breadth first for levels 1 to 4, the tables for levels 5 and 6
rep := List([1..6], i -> []);
for i in [1..4] do
  rep[i][base[i]] := (); queue := [base[i]];
  for p in queue do for s in S[i] do
    if not IsBound(rep[i][p^s]) then rep[i][p^s] := rep[i][p]*s; Add(queue, p^s); fi;
  od; od;
od;
for x in tab5 do rep[5][St(x[1])] := x[2]; od;
for x in tab6 do rep[6][St(x[1])] := x[2]; od;
# returns [level where the sifting stops, remaining element]
Sift := function(g, j)
  while j <= 6 do
    if not IsBound(rep[j][base[j]^g]) then return [j, g]; fi;
    g := g*rep[j][base[j]^g]^-1; j := j+1;
  od;
  return [7, g];
end;
number := [168,126,90,60,36,12];
for i in [6,5..1] do
  res := [];
  for p in [1..21] do if IsBound(rep[i][p]) then for s in S[i] do
    Add(res, Sift(rep[i][p]*s*rep[i][p^s]^-1, i+1));
  od; fi; od;
  Check(Concatenation("pocket cube, run: level ", String(i), ", ", String(Length(res)), " elements sifted, all with result 1 at level 7"),
    Length(res) = number[i] and ForAll(res, r -> r = [7, ()]));
od;

# ---- grp.congruence.not-every-subgroup.proof ----
x := (1,2)(3,4)(5,6)(7,8);; y := (1,3,6)(2,4,9)(5,8,7);;
z := x*y;
Check("A_9: first x, then y gives (1 4 6 8 5)(2 3 9)", z = (1,4,6,8,5)(2,3,9));
Check("A_9: z^6 = (1 4 6 8 5) and z^10 = (2 3 9)", z^6 = (1,4,6,8,5) and z^10 = (2,3,9));
Check("A_9: <x, y> is primitive", IsPrimitive(Group(x,y), [1..9]));
Check("A_9: <x, y> = A_9, of order 9!/2",
  Group(x,y) = AlternatingGroup(9) and Size(Group(x,y)) = Factorial(9)/2);
Check("A_9: a Sylow 3-subgroup has order 81 and is not cyclic",
  Size(SylowSubgroup(Group(x,y),3)) = 81 and not IsCyclic(SylowSubgroup(Group(x,y),3)));

# ---- grp.linear.gl4-f2-is-a8.proof ----
e := [[1,2,3,4],[1,2,6,7],[1,3,7,8]];; f := [[1,2,3,5],[1,2,6,8],[2,3,7,8]];;
b := [e[1],f[1],e[2],f[2],e[3],f[3]];
Check("GL(4,2): the six subsets have four elements", ForAll(b, s -> Length(s) = 4));
Check("GL(4,2): table of intersections, 3 for e_i and f_i, 2 for all others",
  ForAll([1..6], i -> ForAll([1..6], j -> i = j or
    Length(Intersection(b[i],b[j])) = (function() if QuoInt(i+1,2) = QuoInt(j+1,2)
      then return 3; else return 2; fi; end)())));
# V: even subsets modulo complement, represented by the subset without 8
rep := function(s) if 8 in s then return Difference([1..8], s); else return Set(s); fi; end;
V := Set(List(Filtered(Combinations([1..8]), s -> Length(s) mod 2 = 0), rep));
q := s -> (Length(s)/2) mod 2;
beta := function(s,r) return Length(Intersection(s,r)) mod 2; end;
add := function(s,r) return rep(Union(Difference(s,r), Difference(r,s))); end;
Check("GL(4,2): |V| = 64", Length(V) = 64);
Check("GL(4,2): beta(v,w) = q(v+w) + q(v) + q(w)",
  ForAll(V, s -> ForAll(V, r -> beta(s,r) = (q(add(s,r)) + q(s) + q(r)) mod 2)));
span := [[]]; for s in b do span := Union(span, List(span, r -> add(r, rep(s)))); od;
Check("GL(4,2): the six subsets are a basis of V", Length(span) = 64);
Check("GL(4,2): 35 vectors v <> 0 with q(v) = 0",
  Number(V, s -> s <> [] and q(s) = 0) = 35);
e1 := rep(e[1]);; f1 := rep(f[1]);;
Check("GL(4,2): 16 vectors w with beta(e_1,w) = 1 and q(w) = 0",
  Number(V, s -> beta(e1,s) = 1 and q(s) = 0) = 16);
V1 := Filtered(V, s -> beta(e1,s) = 0 and beta(f1,s) = 0);
Check("GL(4,2): dimension 4: 9 vectors v <> 0 with q(v) = 0",
  Length(V1) = 16 and Number(V1, s -> s <> [] and q(s) = 0) = 9);
e2 := rep(e[2]);; f2 := rep(f[2]);;
Check("GL(4,2): dimension 4: 4 vectors w with beta(e_2,w) = 1 and q(w) = 0",
  Number(V1, s -> beta(e2,s) = 1 and q(s) = 0) = 4);
V2 := Filtered(V1, s -> beta(e2,s) = 0 and beta(f2,s) = 0);
Check("GL(4,2): dimension 2: 2 vectors v <> 0 with q(v) = 0, and 1 vector w for each",
  Length(V2) = 4 and Number(V2, s -> s <> [] and q(s) = 0) = 2 and
  ForAll(Filtered(V2, s -> s <> [] and q(s) = 0),
    s -> Number(V2, r -> beta(s,r) = 1 and q(r) = 0) = 1));
Check("GL(4,2): (35*16)*(9*4)*(2*1) = 40320 = 8!", 35*16*9*4*2 = Factorial(8));
# the exterior square of F_2^4 with the form p12 p34 + p13 p24 + p14 p23
pairs := Combinations([1..4],2);
U4 := Elements(GF(2)^4);
wedge := function(v,w) return List(pairs, p -> v[p[1]]*w[p[2]] - v[p[2]]*w[p[1]]); end;
qq := p -> p[1]*p[6] + p[2]*p[5] + p[3]*p[4];
dec := Set(Concatenation(List(U4, v -> List(U4, w -> wedge(v,w)))));
Check("GL(4,2): q' = 0 exactly for the 36 decomposable elements (0 included)",
  dec = Set(Filtered(Elements(GF(2)^6), p -> IsZero(qq(p)))) and Length(dec) = 36);
Check("GL(4,2): F_2^4 has 35 subspaces of dimension 2",
  Size(Subspaces(GF(2)^4, 2)) = 35);
GL42 := GL(4,2);
Check("GL(4,2): order 15*14*12*8 = 20160 = 8!/2",
  Size(GL42) = 20160 and 15*14*12*8 = 20160 and Size(AlternatingGroup(8)) = 20160);
iso := IsomorphismGroups(GL42, AlternatingGroup(8));
Check("GL(4,2) is isomorphic to A_8", iso <> fail and IsGroupHomomorphism(iso) and IsBijective(iso));
Check("PSL(3,4) has order 20160 and is not isomorphic to A_8",
  Size(PSL(3,4)) = 20160 and not (15 in List(ConjugacyClasses(PSL(3,4)), k -> Order(Representative(k)))) and
  15 in List(ConjugacyClasses(AlternatingGroup(8)), k -> Order(Representative(k))));

# ---- the order of B(2,4) ----
# P is the largest 2-quotient of class at most 7 of the group with the relations u^4 = 1 for all
# words u of length at most 6. If it has class less than 7, it is the largest 2-quotient of that group;
# if it has exponent 4, it is the largest 2-quotient of B(2,4). By Sanov B(2,4) is a finite 2-group.
Fr := FreeGroup("a","b");; a := Fr.1;; bb := Fr.2;;
words := [One(Fr)];; layer := [One(Fr)];;
for i in [1..6] do
  layer := Set(Concatenation(List(layer, u -> List([a,bb,a^-1,bb^-1], s -> u*s))));
  words := Union(words, layer);
od;
rels := Set(List(Filtered(words, u -> not IsOne(u)), u -> u^4));
Q := PQuotient(Fr/rels, 2, 7);;
P := Image(EpimorphismQuotientSystem(Q));;
Check("B(2,4): the largest 2-quotient has order 2^12, class 5 and exponent 4",
  Size(P) = 2^12 and Length(PCentralSeries(P,2)) - 1 < 7 and
  NilpotencyClassOfGroup(P) = 5 and Exponent(P) = 4);
QuitGap(0);
