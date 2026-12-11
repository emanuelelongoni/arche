SizeScreen([4000, 40]);
# foundations.g -- GAP 4.12 checks of the concrete claims in lessons/groups/foundations/*.md
# Run: timeout 900 gap -q foundations.g < /dev/null
# Each line prints a unit id (or a short tag) and the value GAP computed.
# Conventions (see README.md): lesson D_n has order 2n = DihedralGroup(2*n);
# lesson composition f o g (apply g first) is GAP g*f for permutations/transformations;
# maps of {1..n} are also written here as value lists [f(1),...,f(n)] and composed by
# Comp(f,g) = f o g, so that no GAP convention enters those checks.

P := function(arg) CallFuncList(Print, arg); Print("\n"); end;

# value-list maps
Comp := function(f, g) return List([1..Length(g)], x -> f[g[x]]); end;

# operation tables: T[x][y] = x*y on {1..n}
TabAssoc := function(T) local n,x,y,z; n := Length(T);
  for x in [1..n] do for y in [1..n] do for z in [1..n] do
    if T[T[x][y]][z] <> T[x][T[y][z]] then return [x,y,z]; fi;
  od; od; od; return true; end;
TabComm := T -> ForAll([1..Length(T)], x -> ForAll([1..Length(T)], y -> T[x][y] = T[y][x]));
TabLeftNeutral := T -> Filtered([1..Length(T)], l -> ForAll([1..Length(T)], b -> T[l][b] = b));
TabRightNeutral := T -> Filtered([1..Length(T)], r -> ForAll([1..Length(T)], b -> T[b][r] = b));
TabNeutral := T -> Intersection(TabLeftNeutral(T), TabRightNeutral(T));
# is T the table of a group? (assoc, neutral, every element has two-sided inverse)
TabIsGroup := function(T) local e, n; n := Length(T);
  if TabAssoc(T) <> true then return false; fi;
  e := TabNeutral(T); if Length(e) <> 1 then return false; fi; e := e[1];
  return ForAll([1..n], x -> ForAny([1..n], y -> T[x][y] = e and T[y][x] = e)); end;

# all tables on {1..n}, as an iterator over tuples
AllTables := function(n) local t;
  return List(Tuples([1..n], n^2), t -> List([0..n-1], i -> t{[i*n+1..i*n+n]})); end;

# element orders in a group, as a sorted collected list
OrderStats := G -> Collected(List(AsList(G), Order));
# foundations.g -- GAP 4.12 checks of the concrete claims in lessons/groups/foundations/*.md
# Run: timeout 900 gap -q foundations.g < /dev/null
# Each line prints a unit id (or a short tag) and the value GAP computed.
# Conventions (see README.md): lesson D_n has order 2n = DihedralGroup(2*n);
# lesson composition f o g (apply g first) is GAP g*f for permutations/transformations;
# maps of {1..n} are also written here as value lists [f(1),...,f(n)] and composed by
# Comp(f,g) = f o g, so that no GAP convention enters those checks.

P := function(arg) CallFuncList(Print, arg); Print("\n"); end;

# value-list maps
Comp := function(f, g) return List([1..Length(g)], x -> f[g[x]]); end;

# operation tables: T[x][y] = x*y on {1..n}
TabAssoc := function(T) local n,x,y,z; n := Length(T);
  for x in [1..n] do for y in [1..n] do for z in [1..n] do
    if T[T[x][y]][z] <> T[x][T[y][z]] then return [x,y,z]; fi;
  od; od; od; return true; end;
TabComm := T -> ForAll([1..Length(T)], x -> ForAll([1..Length(T)], y -> T[x][y] = T[y][x]));
TabLeftNeutral := T -> Filtered([1..Length(T)], l -> ForAll([1..Length(T)], b -> T[l][b] = b));
TabRightNeutral := T -> Filtered([1..Length(T)], r -> ForAll([1..Length(T)], b -> T[b][r] = b));
TabNeutral := T -> Intersection(TabLeftNeutral(T), TabRightNeutral(T));
# is T the table of a group? (assoc, neutral, every element has two-sided inverse)
TabIsGroup := function(T) local e, n; n := Length(T);
  if TabAssoc(T) <> true then return false; fi;
  e := TabNeutral(T); if Length(e) <> 1 then return false; fi; e := e[1];
  return ForAll([1..n], x -> ForAny([1..n], y -> T[x][y] = e and T[y][x] = e)); end;

# all tables on {1..n}, as an iterator over tuples
AllTables := function(n) local t;
  return List(Tuples([1..n], n^2), t -> List([0..n-1], i -> t{[i*n+1..i*n+n]})); end;

# element orders in a group, as a sorted collected list
OrderStats := G -> Collected(List(AsList(G), Order));
P("\n===== 01-binary-operations.md =====");
# pair-adding-and-composing
f := [2,3,1]; g := [1,1,3]; h := [3,2,2];
P("grp.foundations.pair-adding-and-composing: (2+3)+4, 2+(3+4) = ", (2+3)+4, " ", 2+(3+4));
P("grp.foundations.pair-adding-and-composing: #maps of 3-set = ", Size(FullTransformationSemigroup(3)),
  "; invertible = ", Number(Tuples([1..3],3), t -> Size(Set(t)) = 3));
P("grp.foundations.pair-adding-and-composing: g o h = ", Comp(g,h), " f o (g o h) = ", Comp(f,Comp(g,h)),
  " f o g = ", Comp(f,g), " (f o g) o h = ", Comp(Comp(f,g),h), " g o f = ", Comp(g,f));
# same with GAP transformations (lesson f o g = GAP g*f)
P("  (GAP transformations) f o g = ", ImageListOfTransformation(Transformation(g)*Transformation(f),3));
# eg-maps-of-a-set-under-composition: matrices
A := [[0,1],[0,0]]; B := [[0,0],[1,0]];
P("grp.foundations.eg-maps-of-a-set-under-composition: AB = ", A*B, " BA = ", B*A);
P("grp.foundations.eg-maps-of-a-set-under-composition: c_u o c_v = c_u (u=1,v=2): ", Comp([1,1],[2,2]) = [1,1]);
# eg-cross-product
Cross := function(u,v) return [u[2]*v[3]-u[3]*v[2], u[3]*v[1]-u[1]*v[3], u[1]*v[2]-u[2]*v[1]]; end;
i := [1,0,0]; j := [0,1,0]; k := [0,0,1];
P("grp.foundations.eg-cross-product: i x j = ", Cross(i,j), " j x k = ", Cross(j,k), " k x i = ", Cross(k,i), " j x i = ", Cross(j,i));
P("grp.foundations.eg-cross-product: (i x i) x j = ", Cross(Cross(i,i),j), " i x (i x j) = ", Cross(i,Cross(i,j)));
x := List([1..3], t -> Indeterminate(Rationals, t));; # symbolic u
u := [x[1],x[2],x[3]];
P("grp.foundations.eg-cross-product: (u x v).v = 0 symbolic: ",
  Cross(u, List([4..6], t -> Indeterminate(Rationals,t))) * List([4..6], t -> Indeterminate(Rationals,t)));
v := List([4..6], t -> Indeterminate(Rationals,t)); w := List([7..9], t -> Indeterminate(Rationals,t));
P("grp.foundations.eg-cross-product: Jacobi sum symbolic = ", Cross(u,Cross(v,w)) + Cross(v,Cross(w,u)) + Cross(w,Cross(u,v)));
# eg-square-then-multiply
sq := function(a,b) return a^2*b; end;
P("grp.foundations.eg-square-then-multiply: (2*1)*1, 2*(1*1) = ", sq(sq(2,1),1), " ", sq(2,sq(1,1)),
  "; 2*1, 1*2 = ", sq(2,1), " ", sq(1,2), "; (-17)*1 = ", sq(-17,1));
P("grp.foundations.eg-square-then-multiply: left neutral in [-20..20] = ", Filtered([-20..20], l -> ForAll([-20..20], b -> sq(l,b) = b)),
  "; right neutral in [-20..20] = ", Filtered([-20..20], r -> ForAll([-20..20], b -> sq(b,r) = b)));
# eg-subtraction
P("grp.foundations.eg-subtraction: (1-1)-1 = ", (1-1)-1, " 1-(1-1) = ", 1-(1-1), " 0-1 = ", 0-1);
# eg-table-without-neutral-element: elements 1,a,b -> 1,2,3
T := [[1,3,2],[3,2,1],[2,1,3]];
P("grp.foundations.eg-table-without-neutral-element: left neutral ", TabLeftNeutral(T), " right neutral ", TabRightNeutral(T),
  " commutative ", TabComm(T), " latin ", ForAll(T, r -> Set(r)=[1..3]) and ForAll(TransposedMat(T), r -> Set(r)=[1..3]),
  " idempotent ", ForAll([1..3], x -> T[x][x]=x), " assoc ", TabAssoc(T), " (1*1)*a=", T[T[1][1]][2], " 1*(1*a)=", T[1][T[1][2]]);
# eg-closure-inside-the-reals
P("grp.foundations.eg-closure-inside-the-reals: (-1/2)(-1/3) = ", (-1/2)*(-1/3));
# false-commutative-implies-associative
m := function(a,b) return (a+b)/2; end;
P("grp.foundations.false-commutative-implies-associative: m(m(0,0),4) = ", m(m(0,0),4), " m(0,m(0,4)) = ", m(0,m(0,4)));
d := function(a,b) return AbsInt(a-b); end;
P("grp.foundations.false-commutative-implies-associative: (1*2)*3 = ", d(d(1,2),3), " 1*(2*3) = ", d(1,d(2,3)));
# false-left-neutral-element-is-unique: a*b=b on 3 elements
T := List([1..3], a -> [1..3]);
P("grp.foundations.false-left-neutral-element-is-unique: a*b=b on 3 pts: assoc ", TabAssoc(T), " left neutral ", TabLeftNeutral(T), " right neutral ", TabRightNeutral(T));
# false-one-sided-inverse-is-two-sided: check on N truncated to [0..50]
s := n -> n+1; t := function(n) if n = 0 then return 0; else return n-1; fi; end;
P("grp.foundations.false-one-sided-inverse-is-two-sided: t(s(n))=n on [0..50]: ", ForAll([0..50], n -> t(s(n)) = n), " s(t(0)) = ", s(t(0)));
# false-powers-of-a-product-split
a := [2,1]; b := [1,1];
P("grp.foundations.false-powers-of-a-product-split: ab = ", Comp(a,b), " (ab)^2 = ", Comp(Comp(a,b),Comp(a,b)),
  " a^2 = ", Comp(a,a), " b^2 = ", Comp(b,b), " a^2 b^2 = ", Comp(Comp(a,a),Comp(b,b)), " ba = ", Comp(b,a));
P("  Map({1}) commutative (size) = ", Size(FullTransformationSemigroup(1)));
# false-inverses-agree-without-associativity: e,u,v -> 1,2,3
T := [[1,2,3],[2,1,1],[3,1,1]];
P("grp.foundations.false-inverses-agree-without-associativity: neutral ", TabNeutral(T), " two-sided inverses of u: ",
  Filtered([1..3], y -> T[2][y]=1 and T[y][2]=1), " v*(u*u)=", T[3][T[2][2]], " (v*u)*u=", T[T[3][2]][2], " assoc fails at ", TabAssoc(T));
# Ex 1: spot values
P("x.grp.foundations.binary-operations.01: (0+1)/2 = ", (0+1)/2, " 1-2 = ", 1-2, " (1,0,0).(1,0,0) = ", [1,0,0]*[1,0,0]);
# Ex 2 witnesses
P("x.grp.foundations.binary-operations.02: (a) 1+2=3 power of 2? ", 3 in List([-5..5], k -> 2^k),
  "; (b) 1+1 mod 3 = ", (1+1) mod 3, " (-1-1) mod 3 = ", (-1-1) mod 3, " (3x+1)(3y+1) mod 3 = 1 for x,y in [-5..5]: ",
  ForAll(Cartesian([-5..5],[-5..5]), p -> ((3*p[1]+1)*(3*p[2]+1)) mod 3 = 1));
P("x.grp.foundations.binary-operations.02: (c) Sqrt(2)*Sqrt(2) = ", ER(2)*ER(2), " (e) closure of {-1,0,1} under *, neg: ",
  IsSubset([-1,0,1], List(Cartesian([-1,0,1],[-1,0,1]), p -> p[1]*p[2])), " ", IsSubset([-1,0,1], List([-1,0,1], x -> -x)));
xx := Indeterminate(Rationals,"xx");; yy := Indeterminate(Rationals,"yy");; uu := Indeterminate(Rationals,"uu");; vv := Indeterminate(Rationals,"vv");;
P("x.grp.foundations.binary-operations.02: (f) (x+y r)(u+v r) - ((xu+2yv)+(xv+yu) r) with r^2=2: ",
  (xx*uu + yy*vv*2 + (xx*vv+yy*uu)*1) - ((xx*uu+2*yy*vv) + (xx*vv+yy*uu)), " [coefficient check; also numeric: ",
  (3+5*ER(2))*(7-2*ER(2)) = (3*7+2*5*(-2)) + (3*(-2)+5*7)*ER(2), "]");
# Ex 3: p,q,r -> 1,2,3
Tabs := rec(
  T1 := [[1,1,1],[1,2,2],[1,2,3]],
  T2 := [[3,1,2],[1,2,3],[2,3,1]],
  T3 := [[1,2,3],[2,3,2],[3,3,2]],
  T4 := [[1,1,1],[2,2,2],[3,3,3]]);
for nm in RecNames(Tabs) do
  T := Tabs.(nm);
  P("x.grp.foundations.binary-operations.03: ", nm, " assoc ", TabAssoc(T), " comm ", TabComm(T),
    " left neutral ", List(TabLeftNeutral(T), i -> "pqr"[i]), " right neutral ", List(TabRightNeutral(T), i -> "pqr"[i]));
od;
P("x.grp.foundations.binary-operations.03: T2 is a group: ", TabIsGroup(Tabs.T2), "; T3 (q*q)*r = ", "pqr"[Tabs.T3[Tabs.T3[2][2]][3]],
  " q*(q*r) = ", "pqr"[Tabs.T3[2][Tabs.T3[2][3]]]);
# Ex 4 and Ex 16 counts (n = 2, 3)
for n in [2,3] do
  L := AllTables(n);
  P("x.grp.foundations.binary-operations.04 / .16: n=", n, ": all ", Length(L), " commutative ", Number(L, TabComm),
    " with neutral ", Number(L, T -> TabNeutral(T) <> []), " associative ", Number(L, T -> TabAssoc(T) = true),
    " assoc & comm ", Number(L, T -> TabComm(T) and TabAssoc(T) = true),
    " assoc among neutral ", Number(L, T -> TabNeutral(T) <> [] and TabAssoc(T) = true),
    " groups ", Number(L, TabIsGroup));
od;
# Ex 5
T := [[1,2,3],[1,2,3],[3,3,3]];
P("x.grp.foundations.binary-operations.05: assoc ", TabAssoc(T), " left neutral ", TabLeftNeutral(T), " right neutral ", TabRightNeutral(T));
# sweep: operations on 3 points with two different left neutral elements and a right neutral one
P("x.grp.foundations.binary-operations.05: tables on 3 points with >=2 left neutral and >=1 right neutral: ",
  Number(AllTables(3), T -> Length(TabLeftNeutral(T)) >= 2 and TabRightNeutral(T) <> []));
# Ex 8 line F witness
P("x.grp.foundations.binary-operations.08: [2,1]o[1,1] = ", Comp([2,1],[1,1]), " [1,1]o[2,1] = ", Comp([1,1],[2,1]));
# Ex 9
P("x.grp.foundations.binary-operations.09: 1-(1-1) = ", 1-(1-1), " (1-1)-1 = ", (1-1)-1);
# Ex 10
a := [1,1]; b := [2,1];
P("x.grp.foundations.binary-operations.10: ab = ", Comp(a,b), " (ab)^2 = ", Comp(Comp(a,b),Comp(a,b)), " a^2 b^2 = ", Comp(Comp(a,a),Comp(b,b)), " ba = ", Comp(b,a));
# exhaustive: monoids of transformations of {1,2} -- all pairs in Map({1,2}) with (ab)^2=a^2b^2 and ab<>ba
M2 := Tuples([1,2],2);
P("x.grp.foundations.binary-operations.10: pairs in Map({1,2}) with (ab)^2=a^2b^2 and ab<>ba: ",
  Filtered(Cartesian(M2,M2), p -> Comp(Comp(p[1],p[2]),Comp(p[1],p[2])) = Comp(Comp(p[1],p[1]),Comp(p[2],p[2])) and Comp(p[1],p[2]) <> Comp(p[2],p[1])));
# Ex 12
D := x -> [[x,0],[0,0]];
P("x.grp.foundations.binary-operations.12: D(2)D(3) = D(6): ", D(2)*D(3) = D(6), " D(1) neutral on D(5): ", D(1)*D(5) = D(5) and D(5)*D(1) = D(5),
  " det D(1) = ", Determinant(D(1)));
# Ex 16(a): the 16 operations on {0,1}, values string 00 01 10 11
for st in Tuples([0,1],4) do
  T := [[st[1],st[2]],[st[3],st[4]]] + 1;
  P("x.grp.foundations.binary-operations.16: ", Concatenation(List(st, String)), " assoc ", TabAssoc(T) = true,
    " first failing triple (0-based) ", (function(r) if r = true then return "-"; fi; return r-1; end)(TabAssoc(T)),
    " comm ", TabComm(T), " neutral ", TabNeutral(T) - 1);
od;
# 16(a) the listed failing triples, checked directly
Fails := [["0010",[1,0,1]],["0100",[1,0,1]],["1000",[0,0,1]],["1010",[0,0,0]],["1011",[0,1,0]],["1100",[0,0,0]],["1101",[0,1,0]],["1110",[1,1,0]]];
for pr in Fails do
  st := List(pr[1], c -> Int([c])); T := [[st[1],st[2]],[st[3],st[4]]] + 1; tr := pr[2] + 1;
  P("x.grp.foundations.binary-operations.16: listed triple ", pr[1], " ", pr[2], " fails assoc: ", T[T[tr[1]][tr[2]]][tr[3]] <> T[tr[1]][T[tr[2]][tr[3]]]);
od;
# 16(c): e,a,b -> 1,2,3
T := [[1,2,3],[2,3,2],[3,2,2]];
P("x.grp.foundations.binary-operations.16: (c) neutral ", TabNeutral(T), " (a*a)*b = ", T[T[2][2]][3], " a*(a*b) = ", T[2][T[2][3]]);
# Ex 17: the polynomial difference
pp := Indeterminate(Rationals,"p");; qq := Indeterminate(Rationals,"q");; rr := Indeterminate(Rationals,"r");; ss := Indeterminate(Rationals,"s");;
aa := Indeterminate(Rationals,"a");; bb := Indeterminate(Rationals,"b");; cc := Indeterminate(Rationals,"c");;
op := function(x,y) return rr + pp*x + qq*y + ss*x*y; end;
dif := op(op(aa,bb),cc) - op(aa,op(bb,cc));
P("x.grp.foundations.binary-operations.17: (a*b)*c - a*(b*c) minus lesson's difference = ",
  dif - (rr*(pp-qq) + (pp^2-pp-rr*ss)*aa + (qq-qq^2+rr*ss)*cc + ss*(pp-qq)*aa*cc));
P("x.grp.foundations.binary-operations.17: s*(a*b)+q - (sa+q)(sb+q) with p=q, r=(q^2-q)/s: ",
  ss*(((qq^2-qq)/ss) + qq*aa + qq*bb + ss*aa*bb) + qq - (ss*aa+qq)*(ss*bb+qq));
P("\n===== 02-group-axioms.md =====");
# pair-two-equations
P("grp.foundations.pair-two-equations: (4/3)(5/2) = ", (4/3)*(5/2), " (3/4)(10/3) = ", (3/4)*(10/3));
S3 := SymmetricGroup(3); f := (1,2,3); g := (1,2);
# lesson f o x = GAP x*f ; lesson x o f = GAP f*x
P("grp.foundations.pair-two-equations: solutions of f o x = g: ", Filtered(AsList(S3), x -> x*f = g),
  "; of x o f = g: ", Filtered(AsList(S3), x -> f*x = g), "; f^-1 = ", f^-1);
# eg-residues-under-addition: Z/4 addition table
P("grp.foundations.eg-residues-under-addition: Z/4 table rows ", List([0..3], a -> List([0..3], b -> (a+b) mod 4)));
P("grp.foundations.eg-residues-under-addition: Z/n mult monoid not group n=2..6: ", List([2..6], n -> IsGroup(Units(ZmodnZ(n))) and Size(Units(ZmodnZ(n))) < n));
# eg-bijections-of-a-set
P("grp.foundations.eg-bijections-of-a-set: |S_n| n=1..5 = ", List([1..5], n -> Size(SymmetricGroup(n))),
  "; (1 2)o(2 3) = ", (2,3)*(1,2), " (2 3)o(1 2) = ", (1,2)*(2,3));
# eg-invertible-matrices
A := [[1,1],[0,1]]; B := [[1,0],[1,1]];
P("grp.foundations.eg-invertible-matrices: AB = ", A*B, " BA = ", B*A, " det A, det B = ", Determinant(A), " ", Determinant(B),
  " det [[1,2],[2,4]] = ", Determinant([[1,2],[2,4]]));
# eg-circle-operation
xx := Indeterminate(Rationals,"x");; yy := Indeterminate(Rationals,"y");; zz := Indeterminate(Rationals,"z");;
circ := function(x,y) return x + y + x*y; end;
P("grp.foundations.eg-circle-operation: (x*y)+1 - (x+1)(y+1) = ", circ(xx,yy) + 1 - (xx+1)*(yy+1),
  "; (x*y)*z - x*(y*z) = ", circ(circ(xx,yy),zz) - circ(xx,circ(yy,zz)),
  "; x * (-x/(1+x)) = ", circ(xx, -xx/(1+xx)),
  "; f(s)*f(t) - f(st) = ", circ(xx-1,yy-1) - (xx*yy-1), "; 1/(x+1)-1 + x/(x+1) = ", 1/(xx+1) - 1 + xx/(xx+1));
# eg-symmetric-difference: S with k = 0..3 elements
for k in [0..3] do
  sub := Combinations([1..k]);
  T := List(sub, a -> List(sub, b -> Position(sub, SortedList(Union(Difference(a,b), Difference(b,a))))));
  P("grp.foundations.eg-symmetric-difference: k=", k, " order ", Length(sub), " group ", TabIsGroup(T), " comm ", TabComm(T),
    " every element self-inverse ", ForAll([1..Length(sub)], i -> T[i][i] = Position(sub, [])));
od;
# eg-abstract-and-concrete
A := [[2,1],[1,1]]; B := [[1,0],[3,1]];
P("grp.foundations.eg-abstract-and-concrete: A^-1 = ", A^-1, " X = A^-1 B = ", A^-1*B, " A X = B: ", A*(A^-1*B) = B);
# false-a-finite-set-is-a-group: counted in 01 sweep; repeat
L := AllTables(2);
P("grp.foundations.false-a-finite-set-is-a-group: ops on 2 points = ", Length(L), " group ops = ", Number(L, TabIsGroup),
  " their identities = ", List(Filtered(L, TabIsGroup), T -> TabNeutral(T)[1]-1), "; {0,1} under * group? ", TabIsGroup([[1,1],[1,2]]));
# false-coprime-residues-below-n-for-every-n
P("grp.foundations.false-coprime-residues-below-n-for-every-n: n=1: #{1<=a<1, gcd=1} = ", Number([1..0], a -> Gcd(a,1)=1),
  " Phi(1) = ", Phi(1), " |Units(Z/1)| = ", Size(Units(ZmodnZ(1))));
P("  n=2..60: {1<=a<n, gcd(a,n)=1} closed under mult mod n and of size Phi(n): ",
  ForAll([2..60], n -> ForAll(Cartesian(Filtered([1..n-1], a -> Gcd(a,n)=1), Filtered([1..n-1], a -> Gcd(a,n)=1)), p -> Gcd((p[1]*p[2]) mod n, n) = 1 and (p[1]*p[2]) mod n <> 0)));
# false-units-of-a-structure-without-associativity: e,a,b,z -> 1..4
T := [[1,2,3,4],[2,1,4,4],[3,4,1,4],[4,4,4,4]];
P("grp.foundations.false-units-of-a-structure-without-associativity: neutral ", TabNeutral(T),
  " invertible ", Filtered([1..4], x -> ForAny([1..4], y -> T[x][y]=1 and T[y][x]=1)), " ab = ", "eabz"[T[2][3]],
  " (aa)b = ", "eabz"[T[T[2][2]][3]], " a(ab) = ", "eabz"[T[2][T[2][3]]], " (ab)(ba) = ", "eabz"[T[T[2][3]][T[3][2]]],
  " a(bb)a = ", "eabz"[T[T[2][T[3][3]]][2]], " assoc ", TabAssoc(T));
# Ex 1
op := function(a,b) return a+b-1; end;
P("x.grp.foundations.group-axioms.01: (b) (1-2)-3 = ", (1-2)-3, " 1-(2-3) = ", 1-(2-3), "; (f) (a*b)*c - a*(b*c) = ",
  op(op(xx,yy),zz) - op(xx,op(yy,zz)), " a*(2-a) = ", op(xx, 2-xx), "; (h) (1/1)/2 = ", (1/1)/2, " 1/(1/2) = ", 1/(1/2));
C4 := [1,-1,E(4),-E(4)];
P("x.grp.foundations.group-axioms.01: (g) {1,-1,i,-i} closed: ", IsSubset(C4, List(Cartesian(C4,C4), p -> p[1]*p[2])),
  " inverses ", List(C4, x -> x^-1));
# Ex 2
U := Filtered([1..12], a -> Gcd(a,12) = 1);
P("x.grp.foundations.group-axioms.02: units of Z/12 = ", U, " (GAP Units size ", Size(Units(ZmodnZ(12))), ") table ",
  List(U, a -> List(U, b -> (a*b) mod 12)), " inverses ", List(U, a -> First(U, b -> (a*b) mod 12 = 1)),
  " IdGroup ", IdGroup(Units(ZmodnZ(12))), " = ", StructureDescription(Units(ZmodnZ(12))));
# Ex 3 : constant op on sets of size 1..4
P("x.grp.foundations.group-axioms.03: constant op is group for |S| = 1..4: ", List([1..4], n -> TabIsGroup(List([1..n], i -> List([1..n], j -> 1)))),
  " assoc ", List([1..4], n -> TabAssoc(List([1..n], i -> List([1..n], j -> 1)))));
# Ex 4 (d) smallest non-abelian order
P("x.grp.foundations.group-axioms.04: (d) smallest order of a non-abelian group = ", First([1..20], n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G))));
# Ex 6
op := function(a,b) return a+b-5; end;
P("x.grp.foundations.group-axioms.06: (a) 5*b = ", op(5,yy), " a*(10-a) = ", op(xx,10-xx), " (a*b)*c = ", op(op(xx,yy),zz), " a*(b*c) = ", op(xx,op(yy,zz)));
h := function(k) if k >= 0 then return 2*k; else return -2*k-1; fi; end;
hi := function(m) if m mod 2 = 0 then return m/2; else return -(m+1)/2; fi; end;
hop := function(m,n) return h(hi(m)+hi(n)); end;
P("x.grp.foundations.group-axioms.06: (b) h bijective on [-50..49] onto [0..99]: ", Set(List([-50..49], h)) = [0..99],
  " hi o h = id: ", ForAll([-50..49], k -> hi(h(k)) = k), " 1*2 = ", hop(1,2), " 3*3 = ", hop(3,3),
  " assoc on [0..30]^3: ", ForAll(Tuples([0..30],3), t -> hop(hop(t[1],t[2]),t[3]) = hop(t[1],hop(t[2],t[3]))));
F := t -> t/(1+t); Fi := x -> x/(1-x);
cop := function(x,y) return x*y/(1-x-y+2*x*y); end;
P("x.grp.foundations.group-axioms.06: (c) F(Fi(x)Fi(y)) - xy/(1-x-y+2xy) = ", F(Fi(xx)*Fi(yy)) - cop(xx,yy),
  " (1/2)*y = ", cop(1/2,yy), " x*(1-x) = ", cop(xx,1-xx), " F(1) = ", F(1), " F((1-x)/x) = ", F((1-xx)/xx));
# Ex 7: all completions with e row/col fixed and aa=b; e,a,b,c -> 1..4
sols := [];
for t in Tuples([1..4], 8) do
  T := [[1,2,3,4],[2,3,t[1],t[2]],[3,t[3],t[4],t[5]],[4,t[6],t[7],t[8]]];
  if TabIsGroup(T) then Add(sols, T); fi;
od;
P("x.grp.foundations.group-axioms.07: group tables with identity e and aa=b: ", Length(sols), " table ", List(sols, T -> List(T, r -> List(r, i -> "eabc"[i]))));
R := [[0,-1],[1,0]];
P("x.grp.foundations.group-axioms.07: R^4 = I ", R^4 = R^0, " powers distinct ", Size(Set([R^0,R,R^2,R^3])),
  " table matches powers of R: ", sols[1] = List([0..3], i -> List([0..3], j -> Position([R^0,R,R^2,R^3], R^(i+j)))));
# Ex 8: P(G) units for small groups
for G in [CyclicGroup(IsPermGroup,2), CyclicGroup(IsPermGroup,3), SymmetricGroup(3)] do
  el := AsList(G); sub := Combinations(el); e := Position(sub, [One(G)]);
  T := List(sub, a -> List(sub, b -> Position(sub, Set(Cartesian(a,b), p -> p[1]*p[2]))));
  inv := Filtered([1..Length(sub)], i -> ForAny([1..Length(sub)], j -> T[i][j] = e and T[j][i] = e));
  ne := Filtered([1..Length(sub)], i -> sub[i] <> []);
  P("x.grp.foundations.group-axioms.08: |G|=", Size(G), " P(G) monoid assoc ", TabAssoc(T), " invertible subsets all singletons: ",
    ForAll(inv, i -> Length(sub[i]) = 1), " #invertible = ", Length(inv), " nonempty subsets form a group: ", TabIsGroup(List(ne, i -> List(ne, j -> Position(ne, T[i][j])))));
od;
# Ex 9
NzGroup := function(n) local T; T := List([1..n-1], a -> List([1..n-1], b -> (a*b) mod n));
  if ForAny(T, r -> 0 in r) then return false; fi; return TabIsGroup(T); end;
P("x.grp.foundations.group-axioms.09: [2][2] in Z/4 = ", (2*2) mod 4, "; n in [2..60] where nonzero classes form a group: ",
  Filtered([2..60], n -> NzGroup(n)),
  " = primes: ", Filtered([2..60], n -> NzGroup(n)) = Filtered([2..60], IsPrime));
# Ex 11
P("x.grp.foundations.group-axioms.11: Phi(2250) = ", Phi(2250), " |Units(Z/2250)| = ", Size(Units(ZmodnZ(2250))), " factors ", Factors(2250),
  " inclusion-exclusion terms ", [2250/2,2250/3,2250/5,2250/6,2250/10,2250/15,2250/30], " phi(2),phi(9),phi(125) = ", [Phi(2),Phi(9),Phi(125)]);
# Ex 14
cc := Indeterminate(Rationals,"c");;
st := function(x,y) return x + y + cc*x*y; end;
P("x.grp.foundations.group-axioms.14: assoc diff = ", st(st(xx,yy),zz) - st(xx,st(yy,zz)),
  "; (-1/c)*y = ", st(-1/cc, yy), "; x*(-x/(1+cx)) = ", st(xx, -xx/(1+cc*xx)),
  "; f(s)*f(t)-f(st) = ", st((xx-1)/cc,(yy-1)/cc) - (xx*yy-1)/cc, "; (-2/c)*(-2/c) = ", st(-2/cc,-2/cc));
al := Indeterminate(Rationals,"alpha");; be := Indeterminate(Rationals,"beta");; ga := Indeterminate(Rationals,"gamma");;
gop := function(x,y) return al + be*(x+y) + ga*x*y; end;
P("x.grp.foundations.group-axioms.14: alpha-beta-gamma assoc diff = ", gop(gop(xx,yy),zz) - gop(xx,gop(yy,zz)));
# Ex 15
Idem := n -> Filtered([0..n-1], e -> (e*e) mod n = e);
P("x.grp.foundations.group-axioms.15: (a) {2,4,6,8} mod 10 closed ", IsSubset([2,4,6,8], List(Tuples([2,4,6,8],2), p -> (p[1]*p[2]) mod 10)),
  " neutral ", Filtered([2,4,6,8], e -> ForAll([2,4,6,8], s -> (e*s) mod 10 = s)), " 2*8, 4*4 = ", (2*8) mod 10, " ", (4*4) mod 10);
# largest group with identity e = { s : es = s and exists t with es... st = e, et = t }
LargestGroup := function(n, e)
  local cand; cand := Filtered([0..n-1], s -> (e*s) mod n = s);
  return Filtered(cand, s -> ForAny(cand, t -> (s*t) mod n = e)); end;
Ge := function(n, e) local k, m; k := Gcd(n,e); m := Gcd(n, e-1);
  return Filtered([0..n-1], s -> s mod k = 0 and Gcd(s, m) = 1); end;
P("x.grp.foundations.group-axioms.15: (b) idempotents mod 10 = ", Idem(10), " largest groups ", List(Idem(10), e -> [e, LargestGroup(10,e)]));
P("x.grp.foundations.group-axioms.15: n=15: G_6 = ", Ge(15,6), " G_10 = ", Ge(15,10), "; n=4: idempotents ", Idem(4), " union of G_e ", Union(List(Idem(4), e -> Ge(4,e))));
ok := true; bad := [];
for n in [1..150] do
  for e in Idem(n) do
    G := Ge(n,e); k := Gcd(n,e); m := Gcd(n,e-1);
    if not (k*m = n and Gcd(k,m) = 1 and G = LargestGroup(n,e) and Length(G) = Phi(m)
            and TabIsGroup(List(G, a -> List(G, b -> Position(G, (a*b) mod n))))) then ok := false; Add(bad, [n,e]); fi;
  od;
  if Length(Idem(n)) <> 2^Length(Set(Factors(n))) and n > 1 then ok := false; Add(bad, [n,"count"]); fi;
od;
P("x.grp.foundations.group-axioms.15: (c) conjecture and 2^r count, sweep n=2..150 (n=1 has 1 idempotent): ", ok, " ", bad);
# Ex 16: number of group operations on n points = number of distinct tables from transporting each group
CountGroupOps := function(n) local tabs, G, el, mult, pi, T;
  tabs := [];
  for G in AllSmallGroups(n) do
    el := AsList(G);
    for pi in SymmetricGroup(n) do
      T := List([1..n], i -> List([1..n], j -> (Position(el, el[i^pi]*el[j^pi]))^(pi^-1)));
      AddSet(tabs, T);
    od;
  od; return Length(tabs); end;
P("x.grp.foundations.group-axioms.16: group operations on n points, n=1..5: ", List([1..5], CountGroupOps),
  "; n!/|Aut| per group: ", List([3,4,5], n -> List(AllSmallGroups(n), G -> Factorial(n)/Size(AutomorphismGroup(G)))));
L := AllTables(3);
P("x.grp.foundations.group-axioms.16: brute force n=3 group tables among 19683: ", Number(L, TabIsGroup));
P("\n===== 03-first-consequences.md =====");
# Lesson product xy of permutations (apply y first) = GAP y*x.  LP(x,y) := y*x.
LP := function(x,y) return y*x; end;
# pair-residues-mod-4-and-rectangle
r := (1,3)(2,4); hh := (1,4)(2,3); v := (1,2)(3,4); el := [(), r, hh, v]; nm := "erhv";
P("grp.foundations.pair-residues-mod-4-and-rectangle: hv = ", LP(hh,v), " table ", List(el, x -> List(el, y -> nm[Position(el, LP(x,y))])));
P("grp.foundations.pair-residues-mod-4-and-rectangle: #x with 2x=0 in Z/4: ", Number([0..3], x -> (2*x) mod 4 = 0), "; #x with xx=e in rectangle: ", Number(el, x -> x^2 = ()));
# eg-reversal-for-matrices-and-maps
A := [[1,1],[0,1]]; B := [[1,0],[1,1]];
P("grp.foundations.eg-reversal-for-matrices-and-maps: AB = ", A*B, " (AB)^-1 = ", (A*B)^-1, " B^-1A^-1 = ", B^-1*A^-1, " A^-1B^-1 = ", A^-1*B^-1);
yy := Indeterminate(Rationals,"y");;
ff := x -> 2*x; gg := x -> x+1; ffi := y -> y/2; ggi := y -> y-1;
P("grp.foundations.eg-reversal-for-matrices-and-maps: (f o g)(x) = ", ff(gg(yy)), " (g^-1 o f^-1)(y) = ", ggi(ffi(yy)), " applied to f o g: ", ggi(ffi(ff(gg(yy)))),
  "; (f^-1 o g^-1)(y) = ", ffi(ggi(yy)), " applied to g o f: ", ffi(ggi(gg(ff(yy)))));
# eg-table-with-no-identity: 1,a,b -> residues 0,1,2 ; x*y = -x-y mod 3
T := List([0..2], x -> List([0..2], y -> ((-x-y) mod 3) + 1));
P("grp.foundations.eg-table-with-no-identity: -x-y mod 3 table = ", List(T, rw -> List(rw, i -> "1ab"[i])), " left identities ", TabLeftNeutral(T),
  " (1*a)*b = ", "1ab"[T[T[1][2]][3]], " 1*(a*b) = ", "1ab"[T[1][T[2][3]]]);
# eg-tables-of-order-at-most-four and false-latin-square: normalised Latin squares with identity in first row/col
LatinWithIdentity := function(n)
  local res, T, cells, rec_;
  res := []; T := List([1..n], i -> List([1..n], j -> 0));
  T[1] := [1..n]; for i in [1..n] do T[i][1] := i; od;
  cells := Cartesian([2..n],[2..n]);
  rec_ := function(k) local c, s;
    if k > Length(cells) then Add(res, StructuralCopy(T)); return; fi;
    c := cells[k];
    for s in [1..n] do
      if not s in T[c[1]] and not s in List([1..n], i -> T[i][c[2]]) then
        T[c[1]][c[2]] := s; rec_(k+1); T[c[1]][c[2]] := 0; fi;
    od; end;
  rec_(1); return res; end;
for n in [1..5] do
  L := LatinWithIdentity(n);
  P("grp.foundations.eg-tables-of-order-at-most-four: n=", n, " Latin squares with identity row/col: ", Length(L), " of which group tables: ", Number(L, TabIsGroup));
od;
L4 := LatinWithIdentity(4);
P("grp.foundations.eg-tables-of-order-at-most-four: n=4 tables (e,a,b,c): ", List(L4, T -> List(T, rw -> List(rw, i -> "eabc"[i]))));
T := [[1,2,3,4,5],[2,1,4,5,3],[3,5,1,2,4],[4,3,5,1,2],[5,4,2,3,1]];
P("grp.foundations.false-latin-square-is-a-group-table: Latin ", ForAll(T, rw -> Set(rw)=[1..5]) and ForAll(TransposedMat(T), c -> Set(c)=[1..5]),
  " neutral ", TabNeutral(T), " self-inverse ", ForAll([1..5], x -> T[x][x] = 1), " (aa)b = ", "eabcd"[T[T[2][2]][3]], " a(ab) = ", "eabcd"[T[2][T[2][3]]]);
# eg-relation-forces-a-fifth-power and Ex 12
F := FreeGroup("a","b"); a := F.1; b := F.2;
G := F / [a^2, a*b^2*a*b^-3];
P("grp.foundations.eg-relation-forces-a-fifth-power: |<a,b | a^2, ab^2a=b^3>| = ", Size(G), " order of b = ", Order(G.2), " ", StructureDescription(G));
G := F / [a^2, a*b*a*b^-2];
P("x.grp.foundations.first-consequences.12: (b) |<a,b | a^2, aba=b^2>| = ", Size(G), " order b = ", Order(G.2), " ", StructureDescription(G));
a := (1,2); b := (1,2,3);
P("x.grp.foundations.first-consequences.12: (b) in S3 lesson aba = ", LP(LP(a,b),a), " b^2 = ", b^2);
# (c) pentagon: D_5 = DihedralGroup(10); rotation b, reflection a
D := DihedralGroup(IsPermGroup, 10); b := First(AsList(D), x -> Order(x) = 5); a := First(AsList(D), x -> Order(x) = 2);
P("x.grp.foundations.first-consequences.12: (c) D_5: a b^2 a = b^3: ", a*b^2*a = b^3, " order b = ", Order(b));
# (d) k-gon: a(x) = -x, b(x) = x+1 on Z/k as permutations of [1..k] (point x+1 stands for residue x)
for k in [1..8] do
  a := PermList(List([0..k-1], x -> ((-x) mod k) + 1)); b := PermList(List([0..k-1], x -> ((x+1) mod k) + 1));
  # lesson aba (composition, right to left) = GAP a*b*a since a=a^-1 and product is symmetric here
  P("x.grp.foundations.first-consequences.12: (d) k=", k, " a^2=e ", a^2 = (), " aba=b^-1 ", a*b*a = b^-1, " order b ", Order(b));
od;
# (a) sweep: a^2=e and a b^m a = b^n  =>  b^(n^2-m^2) = e, all groups of order <= 24, m,n in [-3..3]
bad := 0; cnt := 0;
for n in [1..24] do for G in AllSmallGroups(n) do
  inv := Filtered(AsList(G), x -> x^2 = One(G));
  for a in inv do for b in AsList(G) do for m in [-3..3] do for k in [-3..3] do
    if a*b^m*a = b^k then cnt := cnt + 1; if b^(k^2-m^2) <> One(G) then bad := bad + 1; fi; fi;
  od; od; od; od;
od; od;
P("x.grp.foundations.first-consequences.12: (a) sweep orders 1..24, m,n in [-3..3]: instances ", cnt, " counterexamples ", bad);
# false-left-identity-with-right-inverses / false-one-sided-division / false-one-sided-cancellation-suffices: x*y = y on {p,q}
T := [[1,2],[1,2]];
P("grp.foundations.false-left-identity-with-right-inverses: assoc ", TabAssoc(T), " left identities ", TabLeftNeutral(T),
  " right inverse wrt p for all: ", ForAll([1,2], x -> T[x][1] = 1), " group ", TabIsGroup(T));
P("grp.foundations.false-one-sided-division: aS = S for all a: ", ForAll([1,2], x -> Set(T[x]) = [1,2]), " Sa = ", List([1,2], x -> Set(List([1,2], s -> T[s][x]))));
P("grp.foundations.false-one-sided-cancellation-suffices: left cancel ", ForAll([1,2], x -> Size(Set(T[x])) = 2), " right cancel ", ForAll([1,2], y -> Size(Set(List([1,2], x -> T[x][y]))) = 2));
# false-inverse-of-product-keeps-the-order / false-square-of-product: a=(1 2), b=(2 3), lesson products
a := (1,2); b := (2,3);
P("grp.foundations.false-inverse-of-product-keeps-the-order: ab = ", LP(a,b), " (ab)^-1 = ", LP(a,b)^-1, " a^-1b^-1 = ", LP(a^-1,b^-1));
P("grp.foundations.false-square-of-product: (ab)^2 = ", LP(a,b)^2, " a^2b^2 = ", LP(a^2,b^2));
cnt := 0;
for n in [1..32] do for G in AllSmallGroups(n) do
  for a in AsList(G) do for b in AsList(G) do
    if ((a*b)^-1 = a^-1*b^-1) <> (a*b = b*a) or (((a*b)^2 = a^2*b^2) <> (a*b = b*a)) then cnt := cnt + 1; fi;
  od; od; od; od;
P("grp.foundations.false-inverse-of-product-keeps-the-order / false-square-of-product: 'iff commute' sweep orders 1..32, failures: ", cnt);
# Ex 1: lesson a x b = c  <=>  GAP b*x*a = c
a := (1,2,3); b := (1,2); c := (2,3);
P("x.grp.foundations.first-consequences.01: solutions x in S3 of axb=c: ", Filtered(AsList(SymmetricGroup(3)), x -> b*x*a = c),
  "; a^-1 c b^-1 (lesson) = ", LP(LP(a^-1,c),b^-1), "; a^-1 b^-1 c = ", LP(LP(a^-1,b^-1),c), "; ab = ", LP(a,b), "; a(1 2 3) = ", LP(a,(1,2,3)));
# Ex 2
P("x.grp.foundations.first-consequences.02: idempotents of (Z,*) in [-10..10]: ", Filtered([-10..10], x -> x*x = x),
  " of Z/2: ", Filtered([0,1], x -> (x*x) mod 2 = x), " of Z/4: ", Filtered([0..3], x -> (x*x) mod 4 = x));
# Ex 4
for n in [5,8] do
  U := Filtered([1..n-1], x -> Gcd(x,n) = 1);
  P("x.grp.foundations.first-consequences.04: mod ", n, " table ", List(U, x -> List(U, y -> (x*y) mod n)), " #squares = 1: ", Number(U, x -> (x*x) mod n = 1),
    " IdGroup ", IdGroup(Units(ZmodnZ(n))));
od;
P("x.grp.foundations.first-consequences.04: renaming 1,2,4,3 -> 0,1,2,3 is iso to Z/4: ",
  ForAll(Tuples([0..3],2), p -> (([1,2,4,3][p[1]+1] * [1,2,4,3][p[2]+1]) mod 5) = [1,2,4,3][((p[1]+p[2]) mod 4) + 1]));
P("x.grp.foundations.first-consequences.04: 3*5, 3*7, 5*7 mod 8 = ", [15 mod 8, 21 mod 8, 35 mod 8]);
# Ex 6: Heisenberg mod 3
Hm := function(u,v,w) return [[1,u,w],[0,1,v],[0,0,1]]*One(GF(3)); end;
H := Group(Hm(1,0,0), Hm(0,1,0));
XX := Hm(1,0,0); YY := Hm(0,1,0);
P("x.grp.foundations.first-consequences.06: (c) |Heis(3)| = ", Size(H), " all cubes I: ", ForAll(AsList(H), g -> g^3 = One(H)), " abelian ", IsAbelian(H),
  " XY = ", List(XX*YY, rw -> List(rw, IntFFE)), " YX = ", List(YY*XX, rw -> List(rw, IntFFE)), " (ab)^3 = a^3b^3 for all pairs: ",
  ForAll(Tuples(AsList(H),2), p -> (p[1]*p[2])^3 = p[1]^3*p[2]^3));
P("x.grp.foundations.first-consequences.06: product top-right check w+w'+uv': ", Hm(1,2,1)*Hm(2,1,2) = Hm(0,0,1+2+1*1));
cnt := [0,0];
for n in [1..64] do for G in AllSmallGroups(n) do
  if not IsAbelian(G) then
    el := AsList(G);
    if ForAll(el, x -> ForAll(el, y -> (x*y)^-1 = x^-1*y^-1)) then cnt[1] := cnt[1] + 1; fi;
    if ForAll(el, x -> ForAll(el, y -> (x*y)^2 = x^2*y^2)) then cnt[2] := cnt[2] + 1; fi;
  fi; od; od;
P("x.grp.foundations.first-consequences.06: (a),(b) sweep non-abelian groups of order <= 64 satisfying the identity: ", cnt);
# Ex 10: all group tables on e,a,b,c,d,f with identity e (transport C6 and S3 by bijections fixing e)
GroupTablesWithIdentity1 := function(n) local tabs, G, el, pi, T, e;
  tabs := [];
  for G in AllSmallGroups(n) do
    el := AsList(G); e := Position(el, One(G));
    for pi in SymmetricGroup(n) do
      if e^pi = 1 then
        T := List([1..n], i -> List([1..n], j -> Position(el, el[i^(pi^-1)]*el[j^(pi^-1)])^pi));
        AddSet(tabs, T);
      fi;
    od;
  od; return tabs; end;
T6 := GroupTablesWithIdentity1(6);
# e,a,b,c,d,f -> 1..6
sa := Filtered(T6, T -> T[2][2] = 3 and T[2][3] = 1 and T[4][4] = 1 and T[4][2] = 5 and T[2][4] = 6);
P("x.grp.foundations.first-consequences.10: (a) group tables of order 6 with identity e: ", Length(T6), "; matching the five entries: ", Length(sa),
  " table ", List(sa, T -> List(T, rw -> List(rw, i -> "eabcdf"[i]))));
P("x.grp.foundations.first-consequences.10: (b) group tables with cc=a, ca=d, ac=f: ", Number(T6, T -> T[4][4] = 2 and T[4][2] = 5 and T[2][4] = 6));
L6 := Filtered(LatinWithIdentity(6), T -> T[4][4] = 2 and T[4][2] = 5 and T[2][4] = 6);
P("x.grp.foundations.first-consequences.10: (b) Latin squares with identity and those entries: ", Length(L6), " associative among them: ", Number(L6, T -> TabAssoc(T) = true));
a := (1,2,3); c := (1,2);
P("x.grp.foundations.first-consequences.10: S3 a=(1 2 3), c=(1 2): ca = ", LP(c,a), " ac = ", LP(a,c), " cac = ", LP(LP(c,a),c), " a^-1 = ", a^-1);
# Ex 13: all semigroups on <= 3 points
res := [];
for n in [1..3] do for T in AllTables(n) do
  if TabAssoc(T) = true then
    Sa := List([1..n], x -> Set(List([1..n], s -> T[s][x]))); aS := List([1..n], x -> Set(T[x]));
    condA := ForAll(Sa, s -> s = [1..n]); condB := condA and ForAny(aS, s -> s = [1..n]);
    condC := ForAny([1..n], x -> Sa[x] = [1..n] and aS[x] = [1..n]);
    Add(res, [n, condA, condB, condC, TabIsGroup(T)]);
  fi; od; od;
P("x.grp.foundations.first-consequences.13: semigroups of order <= 3: (a)-hyp & not group: ", Number(res, r -> r[2] and not r[5]),
  "; (b)-hyp & not group: ", Number(res, r -> r[3] and not r[5]), "; (c)-hyp & not group: ", Number(res, r -> r[4] and not r[5]));
T := [[1,1],[2,2]];
P("x.grp.foundations.first-consequences.13: (a) x*y=x: assoc ", TabAssoc(T), " Sa ", List([1,2], x -> Set(List([1,2], s -> T[s][x]))), " pS ", Set(T[1]));
T := [[1,1],[1,2]];
P("x.grp.foundations.first-consequences.13: (c) Z/2 mult (0,1 -> 1,2): 1S = ", Set(T[2]), " S1 = ", Set(List([1,2], s -> T[s][2])), " group ", TabIsGroup(T));
P("\n===== 04-order-of-element.md =====");
UnitOrders := n -> List(Filtered([1..n], x -> Gcd(x,n) = 1 and (n > 1 or x = 1)), x -> [x mod n, OrderMod(x mod n, n)]);
ByOrder := L -> List(Set(List(L, p -> p[2])), d -> [d, List(Filtered(L, p -> p[2] = d), p -> p[1])]);
AddOrder := function(x, n) return n / Gcd(n, x); end;
# pair-powers-repeat
P("grp.foundations.pair-powers-repeat: 3^k mod 7, k=1..8: ", List([1..8], k -> PowerModInt(3,k,7)), " 3^-1 mod 7 = ", 3^-1 mod 7, " 3^5 mod 7 = ", PowerModInt(3,5,7),
  " order ", OrderMod(3,7), " k in [-12..12] with 3^k=1: ", Filtered([-12..12], k -> (3^k mod 7) = 1));
A := [[0,-1],[1,0]];
P("grp.foundations.pair-powers-repeat: A^2, A^3, A^4 = ", A^2, " ", A^3, " ", A^4, " A^-1 = A^3: ", A^-1 = A^3, " order ", Order(A),
  " k in [-12..12] with A^k=I: ", Filtered([-12..12], k -> A^k = A^0));
# eg-orders-of-residues-mod-12
P("grp.foundations.eg-orders-of-residues-mod-12: orders of 0..11 = ", List([0..11], x -> AddOrder(x,12)));
C12 := CyclicGroup(IsPermGroup, 12); gen := MinimalGeneratingSet(C12)[1];
P("grp.foundations.eg-orders-of-residues-mod-12: (GAP C12, k*gen) orders ", List([0..11], k -> Order(gen^k)), " elements of order 2: ", Filtered([0..11], x -> AddOrder(x,12) = 2),
  " of order 12: ", Filtered([0..11], x -> AddOrder(x,12) = 12), " 8: ", [8, 16 mod 12, 24 mod 12]);
# eg-quarter-turn-and-shear
B := [[1,1],[0,1]];
P("grp.foundations.eg-quarter-turn-and-shear: |A| = ", Order(A), " B^m = [[1,m],[0,1]] for m in [-20..20]: ", ForAll([-20..20], m -> B^m = [[1,m],[0,1]]));
# eg-orders-of-units-mod-15
L := UnitOrders(15);
P("grp.foundations.eg-orders-of-units-mod-15: units ", List(L, p -> p[1]), " squares ", List(L, p -> (p[1]^2) mod 15), " by order ", ByOrder(L));
# eg-conjugation-relation-and-a-congruence: maps of Z/7, lesson composition right to left
Aff := function(u, v, p) return PermList(List([0..p-1], x -> ((u*x + v) mod p) + 1)); end;  # x -> ux+v
a := Aff(2,0,7); b := Aff(1,1,7);
# lesson a b a^-1 (apply a^-1 first) = GAP a^-1 * b * a
P("grp.foundations.eg-conjugation-relation-and-a-congruence: a^-1 = x->4x: ", a^-1 = Aff(4,0,7), " aba^-1 = b^2: ", a^-1*b*a = b^2, " |a| = ", Order(a), " |b| = ", Order(b), " (2^3-1) mod 7 = ", (2^3-1) mod 7);
cnt := 0; bad := 0;
for n in [1..32] do for G in AllSmallGroups(n) do for a in AsList(G) do for b in AsList(G) do for k in [-4..6] do
  if a*b*a^-1 = b^k then cnt := cnt + 1; if (k^Order(a) - 1) mod Order(b) <> 0 then bad := bad + 1; fi; fi;
od; od; od; od; od;
P("grp.foundations.eg-conjugation-relation-and-a-congruence: sweep orders 1..32, k in [-4..6]: instances ", cnt, " with |b| not dividing k^|a|-1: ", bad);
# false-order-of-power-is-n-over-k
P("grp.foundations.false-order-of-power-is-n-over-k: order of 4 in Z/6 = ", AddOrder(4,6), " multiples ", [4, 8 mod 6, 12 mod 6]);
# false-kth-power-trivial-means-order-k
P("grp.foundations.false-kth-power-trivial-means-order-k: 12*6 mod 12 = ", (12*6) mod 12, " order of 6 = ", AddOrder(6,12));
# false-order-divisible-by-four-gives-order-four
V4 := Group((1,3)(2,4), (1,4)(2,3));
P("grp.foundations.false-order-divisible-by-four-gives-order-four: rectangle orders ", OrderStats(V4), "; units mod 15 has order 8 element: ", ForAny(L, p -> p[2] = 8));
cnt := [];
for n in Filtered([4..64], n -> n mod 4 = 0) do for G in AllSmallGroups(n) do
  if Number(AsList(G), g -> g^4 = One(G)) mod 4 <> 0 then Add(cnt, IdGroup(G)); fi; od; od;
P("grp.foundations.false-order-divisible-by-four-gives-order-four: Frobenius remark, groups of order 4|n<=64 with #{g^4=e} not a multiple of 4: ", cnt);
# Ex 1
P("x.grp.foundations.order-of-element.01: (a) orders of g^k, |g|=30, k=12,25,7,-18,30: ", List([12,25,7,-18,30], k -> 30/Gcd(30,k)),
  " (GAP C30) ", List([12,25,7,-18,30], k -> Order(MinimalGeneratingSet(CyclicGroup(IsPermGroup,30))[1]^k)));
P("x.grp.foundations.order-of-element.01: (b) |h|=18: k with order 6: ", Filtered([0..17], k -> 18/Gcd(18,k) = 6), " order 18: ", Filtered([0..17], k -> 18/Gcd(18,k) = 18), " phi(18) = ", Phi(18));
# Ex 2 : sweep all elements of groups of order <= 48
res := [true,true,true,true];
for n in [1..48] do for G in AllSmallGroups(n) do for g in AsList(G) do
  if g^12 = One(G) and Order(g) <> 12 then res[1] := false; fi;
  if g^12 = One(G) and g^18 = One(G) and g^6 <> One(G) then res[2] := false; fi;
  if g^4 <> One(G) and g^8 = One(G) and Order(g) <> 8 then res[3] := false; fi;
  if g^6 <> One(G) and g^12 = One(G) and Order(g) <> 12 then res[4] := false; fi;
od; od; od;
P("x.grp.foundations.order-of-element.02: (a)-(d) hold in all groups of order <= 48: ", res, "; residue 3 mod 12: 6*3 mod 12 = ", (6*3) mod 12, " order ", AddOrder(3,12));
# Ex 3
for n in [16,20] do
  P("x.grp.foundations.order-of-element.03: units mod ", n, " by order ", ByOrder(UnitOrders(n)), " cyclic ", IsCyclic(Units(ZmodnZ(n))), " IdGroup ", IdGroup(Units(ZmodnZ(n))));
od;
P("x.grp.foundations.order-of-element.03: IdGroup units mod 15 ", IdGroup(Units(ZmodnZ(15))), " (all three isomorphic)");
# Ex 4
P("x.grp.foundations.order-of-element.04: for N in 2..12, least k>=1 with k*1=0 in Z/N: ", List([2..12], N -> AddOrder(1,N)));
# Ex 5 sweep |ab| = |ba|
cnt := 0;
for n in [1..32] do for G in AllSmallGroups(n) do for a in AsList(G) do for b in AsList(G) do
  if Order(a*b) <> Order(b*a) then cnt := cnt + 1; fi; od; od; od; od;
P("x.grp.foundations.order-of-element.05: |ab| <> |ba| in groups of order <= 32: ", cnt);
# Ex 7
U24 := Units(ZmodnZ(24));
P("x.grp.foundations.order-of-element.07: involution counts: Z/8 ", Number([0..7], x -> AddOrder(x,8) = 2), " units mod 24 ", Number(AsList(U24), x -> Order(x) = 2),
  " units mod 15 ", Number(AsList(Units(ZmodnZ(15))), x -> Order(x) = 2), " D_4 ", Number(AsList(DihedralGroup(8)), x -> Order(x) = 2),
  " Q8 ", Number(AsList(QuaternionGroup(8)), x -> Order(x) = 2), "; all groups of order 8: ", List(AllSmallGroups(8), G -> Number(AsList(G), x -> Order(x) = 2)),
  "; squares of units mod 24 = ", Set(List([1,5,7,11,13,17,19,23], x -> x^2 mod 24)));
# Ex 9
S4 := SymmetricGroup(4);
P("x.grp.foundations.order-of-element.09: #{x in S4 : x^3=e} = ", Number(AsList(S4), x -> x^3 = ()), "; parity sweep: groups of order <= 64 with even #{x^3=e}: ",
  Number(Concatenation(List([1..64], AllSmallGroups)), G -> IsEvenInt(Number(AsList(G), x -> x^3 = One(G)))));
# Ex 10
for pr in [[3,7,3],[3,7,4],[2,5,2],[2,5,4]] do
  found := false;
  for n in [1..60] do if n mod (pr[1]*pr[2]) = 0 then for G in AllSmallGroups(n) do
    if found = false and ForAny(AsList(G), a -> Order(a) = pr[1] and ForAny(AsList(G), b -> Order(b) = pr[2] and a*b*a^-1 = b^pr[3])) then found := IdGroup(G); fi;
  od; fi; od;
  P("x.grp.foundations.order-of-element.10: |a|=", pr[1], " |b|=", pr[2], " aba^-1=b^", pr[3], ": first group of order <= 60 with such a pair: ", found,
    "; congruence q | k^p-1: ", (pr[3]^pr[1]-1) mod pr[2] = 0);
od;
a := Aff(4,0,7); b := Aff(1,1,7);
P("x.grp.foundations.order-of-element.10: (b) a=x->4x, b=x->x+1 mod 7: aba^-1 = b^4: ", a^-1*b*a = b^4, " |a| = ", Order(a), " |b| = ", Order(b), " 4^-1 mod 7 = ", 4^-1 mod 7);
# Ex 13 (b): finite part -- zeta^j 2^k with k=0 have order dividing n; |zeta^j| computed in cyclotomics
P("x.grp.foundations.order-of-element.13: orders of E(n)^j: n=6 -> ", List([0..5], j -> Order(E(6)^j)), "; order of E(n), n=1..10: ", List([1..10], n -> Order(E(n))));
# Ex 15
for p in [5,7,11,13] do
  L := UnitOrders(p);
  P("x.grp.foundations.order-of-element.15: p=", p, " ", ByOrder(L), " counts vs phi: ", List(DivisorsInt(p-1), d -> [d, Number(L, q -> q[2] = d), Phi(d)]),
    " smallest primitive root ", PrimitiveRootMod(p));
od;
P("x.grp.foundations.order-of-element.15: (d) roots of x^2-1 mod 15: ", Filtered([0..14], x -> (x^2 - 1) mod 15 = 0));
P("x.grp.foundations.order-of-element.15: conjecture sweep, primes < 200: ", ForAll(Filtered([2..200], IsPrime), p -> ForAll(DivisorsInt(p-1), d -> Number([1..p-1], x -> OrderMod(x,p) = d) = Phi(d))),
  "; only involution is -1 for odd p < 200: ", ForAll(Filtered([3..200], IsPrime), p -> Filtered([1..p-1], x -> OrderMod(x,p) = 2) = [p-1]));
P("\n===== 05-exponents.md =====");
LP := function(x,y) return y*x; end;   # lesson product xy of permutations, y applied first
LawHolds := function(G, n) local el; el := AsList(G); return ForAll(el, a -> ForAll(el, b -> (a*b)^n = a^n*b^n)); end;
LSet := function(G, rng) return Filtered(rng, n -> LawHolds(G, n)); end;
# pair-transpositions-and-units-mod-8
a := (1,2); b := (1,3);
P("grp.foundations.pair-transpositions-and-units-mod-8: ab = ", LP(a,b), " (ab)^2 = ", LP(a,b)^2, " a^2b^2 = ", LP(a^2,b^2), " ba = ", LP(b,a), " (1 3 2)^2 = ", (1,3,2)^2);
P("grp.foundations.pair-transpositions-and-units-mod-8: mod 8: ab = ", 15 mod 8, " (ab)^2 = ", 49 mod 8, " a^2 = ", 9 mod 8, " b^2 = ", 25 mod 8);
# eg-multiples-in-z12
P("grp.foundations.eg-multiples-in-z12: k*5 mod 12, k=0..11: ", List([0..11], k -> (k*5) mod 12), " (-1)*5 = ", (-5) mod 12, " (-3)*5 = ", (-15) mod 12, " 7*5 = ", 35 mod 12);
# eg-relation-forces-b-to-the-31
Aff := function(u, v, p) return PermList(List([0..p-1], x -> ((u*x + v) mod p) + 1)); end;
a := Aff(2,0,31); b := Aff(1,1,31);
P("grp.foundations.eg-relation-forces-b-to-the-31: a^-1 = x->16x ", a^-1 = Aff(16,0,31), " aba^-1 = b^2 ", a^-1*b*a = b^2, " a^5 = e ", a^5 = (), " |b| = ", Order(b));
F := FreeGroup("a","b"); G := F / [F.1*F.2*F.1^-1*F.2^-2, F.1^5];
P("grp.foundations.eg-relation-forces-b-to-the-31: |<a,b | aba^-1=b^2, a^5>| = ", Size(G), " order of b = ", Order(G.2));
# eg-power-laws-in-s3
S3 := SymmetricGroup(3); t := (1,2); u := (1,3);
P("grp.foundations.eg-power-laws-in-s3: L(S3) in [-12..12] = ", LSet(S3, [-12..12]));
P("grp.foundations.eg-power-laws-in-s3: table r=2..5: ", List([2..5], r -> [r, LP(t,u)^r, LP(t^r,u^r)]));
# false-involutions-commute
P("grp.foundations.false-involutions-commute: tu = ", LP(t,u), " ut = ", LP(u,t));
# false-commuting-powers-give-commuting: square corners 1..4
r := (1,2,3,4); s := (2,4); D4 := Group(r, s);
P("grp.foundations.false-commuting-powers-give-commuting: r^2 = ", r^2, " commutes with s ", r^2*s = s*r^2, " centre of D4 = ", AsList(Centre(D4)),
  " rs = ", LP(r,s), " sr = ", LP(s,r));
cnt := 0;
for n in [1..32] do for G in AllSmallGroups(n) do for a in AsList(G) do for m in [1..Order(a)] do if Gcd(m, Order(a)) = 1 then
  if not a in Group(a^m) then cnt := cnt + 1; fi; fi; od; od; od; od;
P("grp.foundations.false-commuting-powers-give-commuting: a in <a^m> when gcd(m,|a|)=1, failures in groups <= 32: ", cnt);
# false-one-exponent-law-forces-abelian
P("grp.foundations.false-one-exponent-law-forces-abelian: law at 6 in S3 ", LawHolds(S3, 6), "; law at 4 in D4 ", LawHolds(DihedralGroup(8), 4), " orders in D4 ", OrderStats(DihedralGroup(8)));
# Heisenberg
Hm := function(u,v,w) return [[1,u,w],[0,1,v],[0,0,1]]*One(GF(3)); end;
Heis := Group(Hm(1,0,0), Hm(0,1,0)); XX := Hm(1,0,0); YY := Hm(0,1,0);
P("grp.foundations.false-two-consecutive-powers: S3 laws at 6,7 ", LawHolds(S3,6), LawHolds(S3,7), "; Heis laws at 3,4 ", LawHolds(Heis,3), LawHolds(Heis,4), " Heis abelian ", IsAbelian(Heis));
P("grp.foundations.false-cube-law-abelian: |Heis| = ", Size(Heis), " IdGroup ", IdGroup(Heis), " exponent ", Exponent(Heis), " M^-1 = M^2 all ", ForAll(AsList(Heis), M -> M^-1 = M^2),
  " XY = YX? ", XX*YY = YY*XX);
# Ex 17 minimal witness: non-abelian groups with the cube law, order <= 54
P("x.grp.foundations.exponents.17 / false-cube-law-abelian: non-abelian groups of order <= 54 with (ab)^3=a^3b^3 for all a,b: ",
  List(Filtered(Concatenation(List([1..54], AllSmallGroups)), G -> not IsAbelian(G) and LawHolds(G,3)), IdGroup));
# cube-law statement 4 and three-consecutive-powers: sweep
bad := [];
for n in [1..60] do for G in AllSmallGroups(n) do
  if not IsAbelian(G) then
    if LawHolds(G,3) and not ForAny(AsList(G), x -> Order(x) = 3) then Add(bad, ["cube", IdGroup(G)]); fi;
    for k in [-6..6] do if LawHolds(G,k) and LawHolds(G,k+1) and LawHolds(G,k+2) then Add(bad, ["3cons", IdGroup(G), k]); fi; od;
    if LawHolds(G,2) or LawHolds(G,-1) then Add(bad, ["2 or -1", IdGroup(G)]); fi;
  fi;
  if Exponent(G) <= 2 and not IsAbelian(G) then Add(bad, ["exp2", IdGroup(G)]); fi;
od; od;
P("grp.foundations.cube-law / three-consecutive-powers / square-law / exponent-two: counterexamples in groups of order <= 60 (k in [-6..6]): ", bad);
# false-cube-law-for-one-pair: AGL(1,5) maps x -> ux+t, lesson composition right to left
a := Aff(1,1,5); b := Aff(3,0,5);
# lesson ab = a o b = GAP b*a
ab := b*a; ba := a*b;
P("grp.foundations.false-cube-law-for-one-pair: |<a,b>| = ", Size(Group(a,b)), " ab = x->3x+1 ", ab = Aff(3,1,5), " ba = x->3x+3 ", ba = Aff(3,3,5),
  " (ab)^3 = x->2x+3 ", ab^3 = Aff(2,3,5), " a^3b^3 = ", LP(a^3,b^3) = Aff(2,3,5), " b^3a^3 = x->2x+1 ", LP(b^3,a^3) = Aff(2,1,5), " (ba)^3 = x->2x+4 ", ba^3 = Aff(2,4,5),
  " elements of order 3: ", Number(AsList(Group(a,b)), g -> Order(g) = 3), " IdGroup ", IdGroup(Group(a,b)));
a := (2,3,4); b := (1,2,4);
P("grp.foundations.false-cube-law-for-one-pair: A4 a=(2 3 4), b=(1 2 4): ab = ", LP(a,b), " ba = ", LP(b,a), " (ab)^3 = a^3b^3 ", LP(a,b)^3 = LP(a^3,b^3));
NoncommCubePairs := G -> Number(Tuples(AsList(G),2), p -> p[1]*p[2] <> p[2]*p[1] and (p[1]*p[2])^3 = p[1]^3*p[2]^3);
P("x.grp.foundations.exponents.18 / false-cube-law-for-one-pair: non-commuting pairs with (ab)^3=a^3b^3: S3 ", NoncommCubePairs(S3), " D4 ", NoncommCubePairs(DihedralGroup(8)),
  " Q8 ", NoncommCubePairs(QuaternionGroup(8)), " D5 ", NoncommCubePairs(DihedralGroup(10)), " A4 ", NoncommCubePairs(AlternatingGroup(4)));
# false-commuting-is-transitive
a := (1,2); b := (1,2)(3,4); c := (1,3)(2,4);
P("grp.foundations.false-commuting-is-transitive: ab=ba ", a*b = b*a, " bc=cb ", b*c = c*b, " bc = ", LP(b,c), " ac = ", LP(a,c), " ca = ", LP(c,a), " centre S4 ", AsList(Centre(SymmetricGroup(4))));
# Ex 1
c := (1,2,3,4,5);
P("x.grp.foundations.exponents.01: (a) c^-1 = ", c^-1, " c^-2 = ", c^-2, " c^23 = ", c^23);
P("x.grp.foundations.exponents.01: (b) 3^-1, 3^-2, 3^-4, 3^100 mod 7 = ", List([-1,-2,-4,100], k -> 3^k mod 7), " (c) (-7)*5 mod 12 = ", (-35) mod 12);
R := [[E(6), 0],[0, E(6)^-1]];  # rotation by 60 degrees diagonalised; R^k is rotation by 60k
P("x.grp.foundations.exponents.01: (d) R^-2 angle = ", (60*(-2)) mod 360, " R^20 angle = ", (60*20) mod 360, " least k>=1 with R^-7 = R^k: ", First([1..12], k -> R^-7 = R^k));
# Ex 2 (e)
P("x.grp.foundations.exponents.02: (e) residues a mod 12 with b+a-b = 2a for some b: ", Filtered([0..11], a -> ForAny([0..11], b -> (b+a-b) mod 12 = (2*a) mod 12)));
# Ex 4 sweep
res := [true, true, true];
for n in [1..32] do for G in AllSmallGroups(n) do for a in AsList(G) do for b in AsList(G) do
  if a^2 = b^2 and a <> b then res[1] := false; fi;
  if a^2*b^2 = b^2*a^2 and a*b <> b*a then res[2] := false; fi;
  for mn in [[2,3],[3,4],[3,5],[-2,3],[5,7]] do if a^mn[1] = b^mn[1] and a^mn[2] = b^mn[2] and a <> b then res[3] := false; fi; od;
od; od; od; od;
P("x.grp.foundations.exponents.04: (a),(b),(c) hold in all groups of order <= 32: ", res);
# Ex 6
B := [[0,1],[-2,3]]; PP := [[1,1],[1,2]]; D := [[1,0],[0,2]];
P("x.grp.foundations.exponents.06: P D P^-1 = B ", PP*D*PP^-1 = B, " P^-1 = ", PP^-1, " PD = ", PP*D, " B^10 = ", B^10, " B^-1 = ", B^-1,
  " formula for n in [-10..12] ", ForAll([-10..12], n -> B^n = [[2-2^n, 2^n-1],[2-2^(n+1), 2^(n+1)-1]]));
# Ex 8
P("x.grp.foundations.exponents.08: S3 a=(1 2), b=(1 3): n=1 law ", LP(a,b) = LP(a,b), " ab = ", LP((1,2),(1,3)), " ba = ", LP((1,3),(1,2)), " law at 2 ", LP((1,2),(1,3))^2 = LP((1,2)^2,(1,3)^2));
# Ex 9 line D/H: D fails witness (b^n central but b not) e.g. D4 with n=2
P("x.grp.foundations.exponents.09: line D counterexample exists (b^2 commutes with a, b doesn't) in D4: ",
  ForAny(Tuples(AsList(DihedralGroup(8)),2), p -> p[2]^2*p[1] = p[1]*p[2]^2 and p[2]*p[1] <> p[1]*p[2]));
# Ex 10
P("x.grp.foundations.exponents.10: (b) S3 generated by involutions ", Group(Filtered(AsList(S3), x -> Order(x) = 2)) = S3, " (1 2 3) = (1 3)(1 2): ", LP((1,3),(1,2)) = (1,2,3),
  " (1 3 2) = (1 2)(1 3): ", LP((1,2),(1,3)) = (1,3,2));
cnt := [0,0];
for n in [1..32] do for G in AllSmallGroups(n) do for a in AsList(G) do for b in AsList(G) do
  if a^2 = One(G) and b^2 = One(G) and (a*b)^2 = One(G) and a*b <> b*a then cnt[1] := cnt[1] + 1; fi;
  if a^2 = One(G) and b^2 = One(G) and a*b = b*a and (a*b)^2 <> One(G) then cnt[2] := cnt[2] + 1; fi;
od; od; od; od;
P("x.grp.foundations.exponents.10: (a),(c) counterexamples in groups <= 32: ", cnt);
# Ex 14
F := FreeGroup("a","b"); G := F / [F.1^7, F.2^3, F.2*F.1*(F.1^2*F.2)^-1];
P("x.grp.foundations.exponents.14: |<a,b | a^7, b^3, ba=a^2b>| = ", Size(G), " ", StructureDescription(G));
a := Aff(1,1,7); b := Aff(2,0,7);
# lesson ba = b o a = GAP a*b ; lesson a^2 b = GAP b*a^2
P("x.grp.foundations.exponents.14: (d) a=x+1, b=2x mod 7: ba = a^2 b ", a*b = b*a^2, " |a| ", Order(a), " |b| ", Order(b), " |<a,b>| ", Size(Group(a,b)));
ab := LP(a,b); ab2 := LP(a,b^2);
P("x.grp.foundations.exponents.14: (c) (ab)^2 = a^3b^2 ", ab^2 = LP(a^3,b^2), " (ab)^3 = e ", ab^3 = (), " (ab^2)^3 = e ", ab2^3 = (), " |ab| = ", Order(ab),
  "; (b) (ab)^n = a^(2^n-1) b^n for n=1..12 ", ForAll([1..12], n -> ab^n = LP(a^(2^n-1), b^n)), "; (a) b^i a^j = a^(2^i j) b^i ", ForAll(Tuples([0..6],2), ij -> LP(b^ij[1],a^ij[2]) = LP(a^(2^ij[1]*ij[2]), b^ij[1])));
# Ex 15
a := (1,2,3,4); b := (1,2,4,3);
P("x.grp.foundations.exponents.15: a^2 = ", a^2, " b^2 = ", b^2, " a^2b^2 = ", LP(a^2,b^2), " b^2a^2 = ", LP(b^2,a^2), " ab = ", LP(a,b), " ba = ", LP(b,a));
P("x.grp.foundations.exponents.15: squares of the six 4-cycles: ", Set(List(Filtered(AsList(SymmetricGroup(4)), x -> Order(x) = 4), x -> x^2)));
# Ex 16
Q8C3 := DirectProduct(QuaternionGroup(8), CyclicGroup(3)); HC2 := DirectProduct(Heis, CyclicGroup(2));
P("x.grp.foundations.exponents.16: L(S3) = ", LSet(S3,[-12..12]), "; L(D4) = ", LSet(DihedralGroup(8),[-12..12]), "; L(Q8) = ", LSet(QuaternionGroup(8),[-12..12]));
P("x.grp.foundations.exponents.16: Q8xC3 exponent ", Exponent(Q8C3), " L = ", LSet(Q8C3,[-12..12]), "; Heis x C2 exponent ", Exponent(HC2), " 3 in L: ", LawHolds(HC2,3));
# Ex 18 (a),(b): done above.  Ex 19 (c)
g := [[1,0],[0,0]]; a := [[2,0],[5,3]]; c := [[2,0],[0,7]];
P("x.grp.foundations.exponents.19: (c) ga = cg ", g*a = c*g, " ga = ", g*a, " det g ", Determinant(g), " g a^n = c^n g = [[2^n,0],[0,0]] for n=0..10 ", ForAll([0..10], n -> g*a^n = c^n*g and c^n*g = [[2^n,0],[0,0]]));
# Ex 20
P("x.grp.foundations.exponents.20: (b) X^2 = ", List(XX^2, r -> List(r, IntFFE)), " X^2 Y = ", List(XX^2*YY, r -> List(r, IntFFE)), " Y X^2 = ", List(YY*XX^2, r -> List(r, IntFFE)),
  "; (a) sweep a^(n-1) b^n = b^n a^(n-1) when law at n, groups <= 32, n in [-4..6]: ",
  ForAll(Concatenation(List([1..32], AllSmallGroups)), G -> ForAll([-4..6], n -> not LawHolds(G,n) or ForAll(Tuples(AsList(G),2), p -> p[1]^(n-1)*p[2]^n = p[2]^n*p[1]^(n-1)))));
P("\n===== 06-order-of-power.md =====");
LP := function(x,y) return y*x; end;
Aff := function(u, v, p) return PermList(List([0..p-1], x -> ((u*x + v) mod p) + 1)); end;
# Cn as powers of a generator, to compute orders and sets of powers
CG := function(n) local G; G := CyclicGroup(IsPermGroup, n); return [G, MinimalGeneratingSet(G)[1]]; end;
# pair
P("grp.foundations.pair-orders-of-powers-mod-12-and-mod-13: 2^k mod 13, k=0..12: ", List([0..12], k -> PowerModInt(2,k,13)),
  " orders of 2^k mod 13: ", List([0..11], k -> OrderMod(PowerModInt(2,k,13),13)), " orders of k mod 12: ", List([0..11], k -> 12/Gcd(12,k)));
P("grp.foundations.pair-orders-of-powers-mod-12-and-mod-13: powers of 9 ", Set(List([0..2], i -> PowerModInt(9,i,13))), " of 3 ", Set(List([0..2], i -> PowerModInt(3,i,13))),
  " of 5 ", Set(List([0..3], i -> PowerModInt(5,i,13))), " of 8 ", Set(List([0..3], i -> PowerModInt(8,i,13))), "; multiples of 8 and 4 mod 12 ", Set(List([0..2], i -> 8*i mod 12)), Set(List([0..2], i -> 4*i mod 12)),
  "; k with <2^k> everything: ", Filtered([0..11], k -> OrderMod(PowerModInt(2,k,13),13) = 12));
# eg-powers-of-an-element-of-order-100
x := CG(100); g := x[2];
P("grp.foundations.eg-powers-of-an-element-of-order-100: |g^35| = ", Order(g^35), " <g^35> = <g^5> ", Group(g^35) = Group(g^5), " g^5 = (g^35)^3 ", g^5 = (g^35)^3,
  "; k with |g^k|=10: ", Filtered([0..99], k -> Order(g^k) = 10), "; powers x with x^15=e: exponents ", Filtered([0..99], j -> (g^j)^15 = ()),
  "; #k with g in <g^k>: ", Number([0..99], k -> g in Group(g^k)));
# eg-translation-by-8-modulo-12
sig := PermList(List([0..11], x -> ((x+1) mod 12) + 1));
P("grp.foundations.eg-translation-by-8-modulo-12: cycles of sigma^8 (points shifted by -1): ", List(Cycles(sig^8, [1..12]), c -> c - 1),
  "; sweep n<=30, 1<=k<=n: translation by k has gcd(n,k) cycles of length n/gcd: ",
  ForAll([1..30], n -> ForAll([1..n], k -> Collected(CycleLengths(PermList(List([0..n-1], x -> ((x+k) mod n) + 1)), [1..n])) = [[n/Gcd(n,k), Gcd(n,k)]])));
# eg-cycles-of-left-multiplication-in-s3: x -> c x (lesson) = GAP x*c
c := (1,2,3); a := (1,2); S3 := SymmetricGroup(3);
P("grp.foundations.eg-cycles-of-left-multiplication-in-s3: ca = ", LP(c,a), " c^2a = ", LP(c^2,a), " ac = ", LP(a,c), " ac^2 = ", LP(a,c^2),
  "; orbits of x->cx: ", Orbits(Group(c), AsList(S3), function(x,h) return LP(h,x); end),
  "; orbits of x->ax: ", Orbits(Group(a), AsList(S3), function(x,h) return LP(h,x); end));
# false-order-of-power-is-quotient
P("grp.foundations.false-order-of-power-is-quotient: order of 2 mod 4 = ", 4/Gcd(4,2), "; n<=50 where all 0<k<n have order n: ", Filtered([1..50], n -> ForAll([1..n-1], k -> Gcd(n,k) = 1)));
# false-order-of-root
P("grp.foundations.false-order-of-root: orders of 1 and 2 mod 3: ", [3/Gcd(3,1), 3/Gcd(3,2)]);
# false-same-order-same-power
P("grp.foundations.false-same-order-same-power: n<=40 where |g^j|=|g^k| implies g^j=g^(+-k): ",
  Filtered([1..40], n -> ForAll(Tuples([0..n-1],2), p -> Gcd(n,p[1]) <> Gcd(n,p[2]) or (p[1]-p[2]) mod n = 0 or (p[1]+p[2]) mod n = 0)),
  "; d<=100 with phi(d)<=2: ", Filtered([1..100], d -> Phi(d) <= 2), "; V4 involutions' sets of powers distinct: ",
  Size(Set(List(Filtered(AsList(ElementaryAbelianGroup(IsPermGroup,4)), x -> Order(x) = 2), x -> Set(AsList(Group(x)))))));
# false-order-of-product-divides-lcm
a := (1,2); b := (2,3);
P("grp.foundations.false-order-of-product-divides-lcm: ab = ", LP(a,b), " order ", Order(LP(a,b)), " (ab)^2 = ", LP(a,b)^2, " a^2b^2 = ", LP(a^2,b^2));
cnt := 0;
for n in [1..32] do for G in AllSmallGroups(n) do for a in AsList(G) do for b in AsList(G) do
  if a*b = b*a and Lcm(Order(a),Order(b)) mod Order(a*b) <> 0 then cnt := cnt + 1; fi; od; od; od; od;
P("grp.foundations.false-order-of-product-divides-lcm: commuting pairs violating it, groups <= 32: ", cnt);
# false-product-of-finite-orders-finite
A := [[0,-1],[1,0]]; C := [[0,1],[-1,-1]];
P("grp.foundations.false-product-of-finite-orders-finite: C^2 = ", C^2, " C^3 = ", C^3, " |A| ", Order(A), " |C| ", Order(C), " AC = ", A*C, " dets ", [Determinant(A), Determinant(C)],
  " (AC)^k <> I for k=1..50 ", ForAll([1..50], k -> (A*C)^k <> A^0));
yy := Indeterminate(Rationals,"x");;
s := x -> -x; r := x -> 1 - x;
P("grp.foundations.false-product-of-finite-orders-finite: s(r(x)) = ", s(r(yy)), " s(s(x)) = ", s(s(yy)), " r(r(x)) = ", r(r(yy)));
# false-element-of-group-order
P("grp.foundations.false-element-of-group-order: S3 orders ", SortedList(List(AsList(S3), Order)), " V4 ", SortedList(List(AsList(ElementaryAbelianGroup(IsPermGroup,4)), Order)),
  " Q8 ", Set(List(AsList(QuaternionGroup(8)), Order)), "; smallest n with a group of order n lacking an element of order n: ",
  First([1..20], n -> ForAny(AllSmallGroups(n), G -> not IsCyclic(G))), "; orders n<=3 all cyclic: ", ForAll([1..3], n -> ForAll(AllSmallGroups(n), IsCyclic)));
# false-power-of-size-is-neutral-in-a-monoid
P("grp.foundations.false-power-of-size-is-neutral-in-a-monoid: 0^2 = ", 0^2);
# false-every-involution-is-central
P("grp.foundations.false-every-involution-is-central: ab = ", LP((1,2),(2,3)), " ba = ", LP((2,3),(1,2)), " a b a^-1 = ", LP(LP((1,2),(2,3)),(1,2)^-1));
# false-central-involution-is-unique
D4 := DihedralGroup(IsPermGroup, 8);
P("grp.foundations.false-central-involution-is-unique: D4 central involutions ", Number(AsList(Centre(D4)), x -> Order(x) = 2), " involutions ", Number(AsList(D4), x -> Order(x) = 2),
  "; Q8 involutions ", Number(AsList(QuaternionGroup(8)), x -> Order(x) = 2), " central ", Number(AsList(Centre(QuaternionGroup(8))), x -> Order(x) = 2));
# false-element-with-only-its-inverse-is-central
c := (1,2,3); a := (1,2);
P("grp.foundations.false-element-with-only-its-inverse-is-central: order-3 elements of S3 ", Filtered(AsList(S3), x -> Order(x) = 3), " ca = ", LP(c,a), " ac = ", LP(a,c), " a c a^-1 = ", LP(LP(a,c),a^-1));
# false-solutions-of-x-to-the-m-count-gcd
P("grp.foundations.false-solutions-of-x-to-the-m-count-gcd: V4 #x^2=e ", Number(AsList(ElementaryAbelianGroup(4)), x -> x^2 = One(x)), " S3 #x^2=e ", Number(AsList(S3), x -> x^2 = ()));
cnt := 0;
for n in [1..48] do for G in AllSmallGroups(n) do for m in DivisorsInt(n) do
  if Number(AsList(G), x -> x^m = One(G)) mod Gcd(m,n) <> 0 then cnt := cnt + 1; fi; od; od; od;
P("grp.foundations.false-solutions-of-x-to-the-m-count-gcd: Frobenius remark, failures in groups <= 48 (m | n): ", cnt);
# theorems: order-divides-group-order, unique-involution-central, roots-of-identity-among-powers sweeps
cnt := [0,0];
for n in [1..64] do for G in AllSmallGroups(n) do
  if ForAny(AsList(G), x -> n mod Order(x) <> 0) then cnt[1] := cnt[1] + 1; fi;
  inv := Filtered(AsList(G), x -> Order(x) = 2);
  if Length(inv) = 1 and not inv[1] in Centre(G) then cnt[2] := cnt[2] + 1; fi;
od; od;
P("grp.foundations.order-divides-group-order / unique-involution-central: failures in groups <= 64: ", cnt);
P("grp.foundations.roots-of-identity-among-powers: n<=40, m in [-20..40]: #{j : (g^j)^m = e} = gcd(m,n): ",
  ForAll([1..40], n -> ForAll([-20..40], m -> Number([0..n-1], j -> (j*m) mod n = 0) = Gcd(m,n))));
# Ex 1
x := CG(60); g := x[2];
P("x.grp.foundations.order-of-power.01: orders of g^14, g^-25, g^45, g^59, g^0: ", List([14,-25,45,59,0], k -> Order(g^k)),
  "; k with <g^k> = <g^25>: ", Filtered([0..59], k -> Group(g^k) = Group(g^25)), " g^-25 = g^35 ", g^-25 = g^35);
# Ex 2
P("x.grp.foundations.order-of-power.02: counts for n = 12,18,30,100: ", List([12,18,30,100], n -> Number([0..n-1], k -> Gcd(n,k) = 1)),
  " lists n=12: ", Filtered([0..11], k -> Gcd(12,k) = 1), " n=18: ", Filtered([0..17], k -> Gcd(18,k) = 1), " n=30: ", Filtered([0..29], k -> Gcd(30,k)=1));
# Ex 3
x := CG(24); g := x[2];
P("x.grp.foundations.order-of-power.03: exponents j with (g^j)^9=e: ", Filtered([0..23], j -> (g^j)^9 = ()), " ^16: ", Filtered([0..23], j -> (g^j)^16 = ()), " ^-10: ", Filtered([0..23], j -> (g^j)^-10 = ()),
  " (g^4)^9 = g^12 ", (g^4)^9 = g^12);
# Ex 4
P("x.grp.foundations.order-of-power.04: (b) n | 30 with n/gcd(n,6) = 5: ", Filtered(DivisorsInt(30), n -> n/Gcd(n,6) = 5), " and = 1: ", Filtered(DivisorsInt(30), n -> n/Gcd(n,6) = 1),
  "; (a) sweep |g^k| divides |g| (cyclic up to 60): ", ForAll([1..60], n -> ForAll([-60..60], k -> n mod (n/Gcd(n,k)) = 0)),
  "; (c) finite n with n/gcd(n,2)=n are odd: ", ForAll(Filtered([1..200], n -> n/Gcd(n,2) = n), IsOddInt),
  "; (d) <g^4> = <g^8> for |g|=12: ", Group(CG(12)[2]^4) = Group(CG(12)[2]^8), "; (e) 4 vs 2, -2 mod 10: ", [4 mod 10, 2, (-2) mod 10]);
# Ex 6
P("x.grp.foundations.order-of-power.06: n with n/gcd(n,4)=15 and n/gcd(n,6)=10 among n<=1000: ", Filtered([1..1000], n -> n/Gcd(n,4) = 15 and n/Gcd(n,6) = 10),
  "; first condition alone among divisors of 60: ", Filtered(DivisorsInt(60), n -> n/Gcd(n,4) = 15), " second alone: ", Filtered(DivisorsInt(60), n -> n/Gcd(n,6) = 10));
# Ex 7
P("x.grp.foundations.order-of-power.07: ord 3 mod 17 = ", OrderMod(3,17), " 3^k, k=0..15: ", List([0..15], k -> PowerModInt(3,k,17)),
  " by order: ", List(DivisorsInt(16), d -> [d, Filtered([1..16], u -> OrderMod(u,17) = d)]),
  " x^12=1: ", Filtered([1..16], u -> PowerModInt(u,12,17) = 1), " same powers as 9: ", Filtered([1..16], u -> Set(List([0..15], i -> PowerModInt(u,i,17))) = Set(List([0..15], i -> PowerModInt(9,i,17)))));
# Ex 8
P("x.grp.foundations.order-of-power.08: (b) k with |E(12)^k|=12: ", Filtered([0..11], k -> Order(E(12)^k) = 12), " (c) |E(35)^14| = ", Order(E(35)^14), " |E(8)^-6| = ", Order(E(8)^-6),
  " (d) #{z in mu_36 : z^18=1 and z^12=1} = ", Number([0..35], j -> (E(36)^j)^18 = 1 and (E(36)^j)^12 = 1), " #{j<18: E(18)^(12j) = 1} = ", Number([0..17], j -> E(18)^(12*j) = 1));
# Ex 14
a := (1,2); b := (1,2,3);
P("x.grp.foundations.order-of-power.14: ab = ", LP(a,b), " |ab| = ", Order(LP(a,b)), " (ab)^2 = ", LP(a,b)^2, " a^2b^2 = ", LP(a^2,b^2));
# Ex 15
x := CG(3); g := x[2];
P("x.grp.foundations.order-of-power.15: b=a, |a|=2: |a^2| = ", Order(CG(2)[2]^2), "; b=a^-1 |a|=3: |ab| = ", Order(g*g^-1));
cnt := 0;
for n in [1..48] do for G in AllSmallGroups(n) do for a in AsList(G) do for b in AsList(G) do
  if a*b = b*a and Intersection(AsList(Group(a)), AsList(Group(b))) = [One(G)] and Order(a*b) <> Lcm(Order(a),Order(b)) then cnt := cnt + 1; fi;
od; od; od; od;
P("x.grp.foundations.order-of-power.15: commuting pairs with trivial intersection but |ab|<>lcm, groups <= 48: ", cnt);
# Ex 16
a := (1,2); b := (2,3); c := LP(a,b)^-1;
P("x.grp.foundations.order-of-power.16: (d) c = ", c, " abc = ", LP(LP(a,b),c), " cba = ", LP(LP(c,b),a), " |acb| = ", Order(LP(LP(a,c),b)), " |bac| = ", Order(LP(LP(b,a),c)));
res := [true,true,true,true,true];
for n in [1..32] do for G in AllSmallGroups(n) do
  if Number(AsList(G), x -> Order(x) = 3) = 1 then res[5] := false; fi;
  for a in AsList(G) do for b in AsList(G) do
    if a*b = b*a and Order(a*b) > Order(a)*Order(b) then res[1] := false; fi;
    if Order(a) = 2 and Order(b) = 2 and Order(a*b) > 2 then res[2] := false; fi;
  od; od;
  if n <= 16 then for a in AsList(G) do for b in AsList(G) do for c in AsList(G) do
    if Order(a*b*c) <> Order(c*a*b) then res[3] := false; fi;
    if Order(a*b*c) <> Order(c*b*a) then res[4] := false; fi;
  od; od; od; fi;
od; od;
P("x.grp.foundations.order-of-power.16: (a)-(e) hold in all groups (<=32; (c),(d) <=16; (e) 'some group has one element of order 3' read as 'no group has'): ", res);
# Ex 17
P("x.grp.foundations.order-of-power.17: (a) Q8 involutions ", Number(AsList(QuaternionGroup(8)), x -> Order(x)=2), " abelian ", IsAbelian(QuaternionGroup(8)),
  "; (d) S3 involutions central? ", List(Filtered(AsList(S3), x -> Order(x) = 2), x -> x in Centre(S3)),
  "; (c),(e) groups <= 64 with exactly one element of order 4 / exactly two involutions: ",
  Number(Concatenation(List([1..64], AllSmallGroups)), G -> Number(AsList(G), x -> Order(x) = 4) = 1), " / ", Number(Concatenation(List([1..64], AllSmallGroups)), G -> Number(AsList(G), x -> Order(x) = 2) = 2));
P("x.grp.foundations.order-of-power.17: (d) (1 2)(2 3) = ", LP((1,2),(2,3)), " (2 3)(1 2) = ", LP((2,3),(1,2)), " (1 3)(1 2) = ", LP((1,3),(1,2)), " (1 2)(1 3) = ", LP((1,2),(1,3)));
# Ex 19
P("x.grp.foundations.order-of-power.19: (a) orders of ab, involutions of S3: ", Collected(List(Tuples(Filtered(AsList(S3), x -> Order(x)=2),2), p -> Order(p[1]*p[2]))),
  " of D4: ", Collected(List(Tuples(Filtered(AsList(D4), x -> Order(x)=2),2), p -> Order(p[1]*p[2]))));
ok := true;
for n in [3..15] do
  a := Aff(-1,0,n); b := Aff(-1,1,n); rr := LP(a,b);
  if not (a^2 = () and b^2 = () and a <> () and b <> () and Order(rr) = n and rr = Aff(1,-1,n) and LP(b,a) = rr^-1 and LP(LP(a,rr),a^-1) = rr^-1) then ok := false; fi;
  if IsOddInt(n) and LP(LP(rr^(-(n+1)/2), a), rr^((n+1)/2)) <> b then ok := false; fi;
od;
P("x.grp.foundations.order-of-power.19: (c),(d) models a=-x, b=1-x mod n, n=3..15: |ab|=n, ba=(ab)^-1, a(ab)a^-1=(ab)^-1, b = r^-(n+1)/2 a r^(n+1)/2 for odd n: ", ok);
# Ex 20
x := CG(12); g := x[2];
P("x.grp.foundations.order-of-power.20: n=12,k=8: values 8j mod 12 ", Collected(List([0..11], j -> (8*j) mod 12)), " j with 8j=4: ", Filtered([0..11], j -> (8*j) mod 12 = 4),
  "; general sweep n<=40, k in [-20..40]: ", ForAll([1..40], n -> ForAll([-20..40], k -> Collected(List(Collected(List([0..n-1], j -> (j*k) mod n)), q -> q[2])) = [[Gcd(n,k), n/Gcd(n,k)]])),
  "; V4 squares ", Collected(List(AsList(ElementaryAbelianGroup(4)), x -> x^2)));
P("\n===== 07-subgroups.md =====");
LP := function(x,y) return y*x; end;
NrSubs := G -> Sum(List(ConjugacyClassesSubgroups(G), Size));
r := (1,2,3,4); s := (2,4); D4 := Group(r,s);
# pair-evens-and-rotations
refl := [s, LP(r,s), LP(r^2,s), LP(r^3,s)];
P("grp.foundations.pair-evens-and-rotations: r^2, r^3 = ", r^2, " ", r^3, "; rs, r^2s, r^3s = ", refl{[2..4]}, "; s.r^2s = ", LP(s,LP(r^2,s)), " s.rs = ", LP(s,LP(r,s)), " = r^3? ", LP(s,LP(r,s)) = r^3);
rot := AsList(Group(r)); RS := Concatenation([()], refl);
P("grp.foundations.pair-evens-and-rotations: rotations closed ", ForAll(Tuples(rot,2), p -> p[1]*p[2] in rot), "; reflections closed ", ForAll(Tuples(refl,2), p -> p[1]*p[2] in refl),
  " closed under inverses ", ForAll(refl, x -> x^-1 in refl), "; {e}+reflections closed ", ForAll(Tuples(RS,2), p -> p[1]*p[2] in RS));
# eg-subgroups-of-small-groups
ShowSubs := G -> List(AllSubgroups(G), H -> SortedList(AsList(H)));
Z6 := CyclicGroup(IsPermGroup, 6); gZ6 := MinimalGeneratingSet(Z6)[1];
P("grp.foundations.eg-subgroups-of-small-groups: Z/6 subgroups as exponent sets: ", List(AllSubgroups(Z6), H -> Set(Filtered([0..5], k -> gZ6^k in H))),
  "; #subgroups V4 ", NrSubs(ElementaryAbelianGroup(4)), " S3 ", Length(AllSubgroups(SymmetricGroup(3))), " S3 list ", ShowSubs(SymmetricGroup(3)), "; (1 2)(1 3) = ", LP((1,2),(1,3)));
# eg-powers-of-a-sixth-root-of-unity
w := E(6);
P("grp.foundations.eg-powers-of-a-sixth-root-of-unity: |w| = ", Order(w), " w^3 = ", w^3, " <w^2> = <w^4>: ", Set(List([0..5], k -> w^(2*k))) = Set(List([0..5], k -> w^(4*k))),
  " |<w^2>| = ", Size(Set(List([0..5], k -> w^(2*k)))), " <w^5> = <w>: ", Set(List([0..5], k -> w^(5*k))) = Set(List([0..5], k -> w^k)), " 2 in <4> in Q*: false since 4^k = 2 has no integer k (2^(2k)=2^1)");
# eg-finite-groups-of-matrices
R := [[0,-1],[1,0]]; S := [[1,0],[0,-1]];
M8 := Concatenation(List([0..3], k -> R^k), List([0..3], k -> R^k*S));
P("grp.foundations.eg-finite-groups-of-matrices: 8 distinct ", Size(Set(M8)), " closed ", ForAll(Tuples(M8,2), p -> p[1]*p[2] in M8), " R^4=I ", R^4 = R^0, " S^2=I ", S^2 = S^0, " SR = R^-1 S ", S*R = R^-1*S,
  " IdGroup ", IdGroup(Group(R,S)), " orthogonal ", ForAll(M8, m -> m*TransposedMat(m) = R^0));
ii := [[E(4),0],[0,-E(4)]]; jj := [[0,1],[-1,0]]; kk := ii*jj; I2 := ii^0;
Q := Concatenation(List([ii^0, ii, jj, kk], m -> [m, -m]));
P("grp.foundations.eg-finite-groups-of-matrices: k = ij = ", kk, " i^2=j^2=k^2=-I ", ii^2 = -I2 and jj^2 = -I2 and kk^2 = -I2, " ji=-k ", jj*ii = -kk, " jk=i ", jj*kk = ii, " ki=j ", kk*ii = jj,
  " closed ", ForAll(Tuples(Q,2), p -> p[1]*p[2] in Q), " IdGroup ", IdGroup(Group(ii,jj)), " orders ", Collected(List(Q, Order)));
# eg-rotation-scaling-matrices
xa := Indeterminate(Rationals,"a");; xb := Indeterminate(Rationals,"b");; xc := Indeterminate(Rationals,"c");; xd := Indeterminate(Rationals,"d");;
MM := function(a,b) return [[a,b],[-b,a]]; end;
P("grp.foundations.eg-rotation-scaling-matrices: M(a,b)M(c,d) - M(ac-bd, ad+bc) = ", MM(xa,xb)*MM(xc,xd) - MM(xa*xc-xb*xd, xa*xd+xb*xc), " det = ", Determinant(MM(xa,xb)),
  " M(a,b) M(a/(a^2+b^2), -b/(a^2+b^2)) = ", MM(xa,xb)*MM(xa/(xa^2+xb^2), -xb/(xa^2+xb^2)));
# false-group-needs-ambient-identity
U := [2,4,6,8];
P("grp.foundations.false-group-needs-ambient-identity: products ", List(Combinations(U,2), p -> [p, (p[1]*p[2]) mod 10]), " squares ", List(U, x -> (x*x) mod 10),
  " neutral ", Filtered(U, e -> ForAll(U, x -> (e*x) mod 10 = x)), " powers of 2: ", List([1..4], k -> PowerModInt(2,k,10)));
xs := Indeterminate(Rationals,"s");; xt := Indeterminate(Rationals,"t");;
AA := t -> [[t,t],[t,t]];
P("grp.foundations.false-group-needs-ambient-identity: A_s A_t - A_{2st} = ", AA(xs)*AA(xt) - AA(2*xs*xt), " A_{1/2} A_t - A_t = ", AA(1/2)*AA(xt) - AA(xt),
  " A_t A_{1/(4t)} - A_{1/2} = ", AA(xt)*AA(1/(4*xt)) - AA(1/2), " det A_{1/2} = ", Determinant(AA(1/2)));
# false-union-of-subgroups
P("grp.foundations.false-union-of-subgroups: S3 (1 2)(1 3) = ", LP((1,2),(1,3)), "; smallest order of a group with two subgroups neither containing the other: ",
  First([1..10], n -> ForAny(AllSmallGroups(n), G -> ForAny(Tuples(AllSubgroups(G),2), p -> not IsSubset(p[1],p[2]) and not IsSubset(p[2],p[1])))),
  "; C4 subgroups form a chain: ", Collected(List(AllSubgroups(CyclicGroup(4)), Size)));
# false-never-union-of-three and Exercise 15 claim (three proper subgroups covering G all have index 2, pairwise intersections equal)
CoverTriples := function(G) local subs, res, t; subs := Filtered(AllSubgroups(G), H -> Size(H) < Size(G)); res := [];
  for t in Combinations(subs, 3) do if Size(Union(List(t, AsList))) = Size(G) then Add(res, t); fi; od; return res; end;
P("grp.foundations.false-never-union-of-three: V4 covering triples ", Length(CoverTriples(ElementaryAbelianGroup(IsPermGroup,4))), " Q8 ", Length(CoverTriples(QuaternionGroup(IsPermGroup,8))),
  " D4 ", Length(CoverTriples(D4)), " D4 triple from lesson covers: ", Size(Union(AsList(Group(r)), AsList(Group(r^2,s)), AsList(Group(r^2,LP(r,s))))) = 8,
  " S3 ", Length(CoverTriples(SymmetricGroup(3))), " cyclic C12 ", Length(CoverTriples(CyclicGroup(IsPermGroup,12))));
bad := [];
for n in [1..24] do for G in AllSmallGroups(n) do
  G := Image(IsomorphismPermGroup(G));
  for t in CoverTriples(G) do
    if not (ForAll(t, H -> Index(G,H) = 2) and Intersection(t[1],t[2]) = Intersection(t[2],t[3]) and Intersection(t[1],t[3]) = Intersection(t[2],t[3])) then Add(bad, IdGroup(G)); fi;
  od; od; od;
P("x.grp.foundations.subgroups.15 (used in false-never-union-of-three, ex 18): covering triples not all of index 2 / unequal intersections, groups <= 24: ", Set(bad));
# false-squares-form-subgroup
SqIsSub := function(G) local Sq; Sq := Set(List(AsList(G), x -> x^2)); return Size(Subgroup(G, Sq)) = Size(Sq); end;
P("grp.foundations.false-squares-form-subgroup: groups of order <= 24 whose squares are not a subgroup: ", List(Filtered(Concatenation(List([1..24], AllSmallGroups)), G -> not SqIsSub(G)), IdGroup),
  "; A4 #squares ", Size(Set(List(AsList(AlternatingGroup(4)), x -> x^2))), " (1 2 3)(1 2 4) = ", LP((1,2,3),(1,2,4)), " (1 3 2)(1 4 2) = ", LP((1,3,2),(1,4,2)), " its square ", LP((1,3,2),(1,4,2))^2,
  "; Dic3 = SmallGroup(12,1) ", StructureDescription(SmallGroup(12,1)), " #squares ", Size(Set(List(AsList(SmallGroup(12,1)), x -> x^2))));
P("grp.foundations.false-squares-form-subgroup: non-abelian groups of order < 12 and their #squares: ", List(Filtered(Concatenation(List([1..11], AllSmallGroups)), G -> not IsAbelian(G)), G -> [StructureDescription(G), Size(Set(List(AsList(G), x -> x^2)))]));
# Ex 1
P("x.grp.foundations.subgroups.01: (g) (1 2)(1 3) = ", LP((1,2),(1,3)), " (h) (1 2 3)^2 = ", (1,2,3)^2, " is subgroup ", IsSubgroup(SymmetricGroup(3), Group((1,2,3))));
# Ex 2
Z8 := CyclicGroup(IsPermGroup, 8); g8 := MinimalGeneratingSet(Z8)[1];
P("x.grp.foundations.subgroups.02: (a) Z/8 subgroups: ", List(AllSubgroups(Z8), H -> Set(Filtered([0..7], k -> g8^k in H))));
P("x.grp.foundations.subgroups.02: (b) #subgroups Q8 ", NrSubs(QuaternionGroup(8)), " sizes ", Collected(List(AllSubgroups(QuaternionGroup(IsPermGroup,8)), Size)));
lab := function(x) local m; for m in [0..3] do if x = r^m then return Concatenation("r^", String(m)); fi; if x = LP(r^m,s) then return Concatenation("r^", String(m), "s"); fi; od; end;
P("x.grp.foundations.subgroups.02: (c) D4 subgroups (", Length(AllSubgroups(D4)), "): ", List(AllSubgroups(D4), H -> List(AsList(H), lab)));
P("x.grp.foundations.subgroups.02: (c) rule r^a s . r^b s = r^(a-b): ", ForAll(Tuples([0..3],2), p -> LP(LP(r^p[1],s), LP(r^p[2],s)) = r^(p[1]-p[2])));
# Ex 3 sweeps
res := [true, true];
for n in [2..24] do for G in AllSmallGroups(n) do for H in AllSubgroups(G) do
  if Size(H) < n then
    if IsSubgroup(G, Subgroup(G, Difference(AsList(G), AsList(H)))) and Size(Subgroup(G, Difference(AsList(G), AsList(H)))) = n - Size(H) then res[1] := false; fi;
    for g in Difference(AsList(G), AsList(H)) do if One(G) in AsList(H)*g then res[2] := false; fi; od;
  fi; od; od; od;
P("x.grp.foundations.subgroups.03: (b) complement never a subgroup, (c) coset gH (g not in H) never contains e -- groups 2..24: ", res, "; (e) #subgroups Z/3 = ", NrSubs(CyclicGroup(3)));
# Ex 5
P("x.grp.foundations.subgroups.05: gcd(12,18) = ", Gcd(12,18), " lcm = ", Lcm(12,18), " ; 12Z+18Z in [-100..100] = 6Z: ",
  Set(Filtered(List(Cartesian([-20..20],[-20..20]), p -> 12*p[1]+18*p[2]), x -> AbsInt(x) <= 100)) = Filtered([-100..100], x -> x mod 6 = 0),
  " 12Z cap 18Z in [-200..200] = 36Z: ", Filtered([-200..200], x -> x mod 12 = 0 and x mod 18 = 0) = Filtered([-200..200], x -> x mod 36 = 0));
# Ex 10 sharpness and sweep
P("x.grp.foundations.subgroups.10: subgroups with |H| > |G|/2 and H <> G, groups <= 30: ",
  Number(Concatenation(List([1..30], AllSmallGroups)), G -> ForAny(AllSubgroups(G), H -> 2*Size(H) > Size(G) and Size(H) < Size(G))), "; A3 in S3 index ", Index(SymmetricGroup(3), AlternatingGroup(3)));
# Ex 11
HKSub := function(G, H, K) local HK; HK := Set(Cartesian(AsList(H),AsList(K)), p -> p[1]*p[2]); return Size(Group(HK)) = Size(HK); end;
P("x.grp.foundations.subgroups.11: (a) S3, H=<(1 2)>, K=<(1 3)>: HK = ", Set(Cartesian([(),(1,2)],[(),(1,3)]), p -> LP(p[1],p[2])), " subgroup ", HKSub(SymmetricGroup(3), Group((1,2)), Group((1,3))),
  " (1 3)(1 2) = ", LP((1,3),(1,2)), "; (c) groups of order < 6 with HK not a subgroup: ", Number(Concatenation(List([1..5], AllSmallGroups)), G -> ForAny(Tuples(AllSubgroups(G),2), p -> not HKSub(G,p[1],p[2]))),
  " all abelian ", ForAll(Concatenation(List([1..5], AllSmallGroups)), IsAbelian));
# Ex 12: smallest S with e in S, S = S^-1, not a subgroup (groups <= 12)
best := infinity;
for n in [1..12] do for G in AllSmallGroups(n) do
  el := Difference(AsList(G), [One(G)]);
  for k in [0..Minimum(3, Length(el))] do for c in Combinations(el, k) do
    S := Concatenation([One(G)], c);
    if ForAll(S, x -> x^-1 in S) and not ForAll(Tuples(S,2), p -> p[1]*p[2] in S) then best := Minimum(best, Length(S)); fi;
  od; od; od; od;
P("x.grp.foundations.subgroups.12: least size of a symmetric set containing e that is not a subgroup (groups <= 12): ", best);
# Ex 17
P("x.grp.foundations.subgroups.17: least n with 30 | n! (i.e. 7/30 in Q_n): ", First([1..20], n -> Factorial(n) mod 30 = 0), "; least n with 7 | n!: ", First([1..20], n -> Factorial(n) mod 7 = 0),
  "; least n with 7*n!/30 integer: ", First([1..20], n -> IsInt(7*Factorial(n)/30)));
# Ex 18
P("x.grp.foundations.subgroups.18: (a) #subgroups of Z/n, n=1..12: ", List([1..12], n -> NrSubs(CyclicGroup(n))), " #divisors: ", List([1..12], n -> Length(DivisorsInt(n))));
cls := List([2..6], s -> []);
for n in [1..60] do for G in AllSmallGroups(n) do
  k := NrSubs(G); if k in [2..6] then Add(cls[k-1], [IdGroup(G), StructureDescription(G)]); fi; od; od;
for s in [2..5] do P("x.grp.foundations.subgroups.18: (d),(e) groups of order <= 60 with exactly ", s, " subgroups: ", cls[s-1]); od;
P("x.grp.foundations.subgroups.18: six subgroups (order <= 60): ", List(cls[5], x -> x[2]));
############ 08-generated-subgroup.md ############
P("===== 08-generated-subgroup.md =====");
LP := function(x, y) return y*x; end;   # lesson xy (y first)
a := (1,2); b := (2,3);
P("pair: ab=", LP(a,b), " ba=", LP(b,a), " aba=", LP(LP(a,b),a), " |<a,b>|=", Size(Group(a,b)));
P("pair: Gcd(4,6)=", Gcd(4,6));
P("eg-generated-subgroups-of-z: gcd(6,10,15)=", Gcd([6,10,15]), " pairs ", [Gcd(6,10),Gcd(6,15),Gcd(10,15)]);
P("eg-two-generator-groups S3: |<(1,2,3),(1,2)>|=", Size(Group((1,2,3),(1,2))),
  " (1,2,3)^k(1,2) send 2 to ", List([0..2], k -> 2^LP((1,2,3)^k,(1,2))));
r := (1,2,3,4); s := (2,4);
P("eg-two-generator-groups D4: |<r,s>|=", Size(Group(r,s)), " rs=", LP(r,s), " (rs)s=", LP(LP(r,s),s), " |<s,rs>|=", Size(Group(s,LP(r,s))));
Q := QuaternionGroup(8);
P("eg-two-generator-groups Q8: max element order ", Maximum(List(AsList(Q),Order)), " d=2? ", ForAny(Combinations(AsList(Q),2), p -> Size(Group(p))=8));
U8 := Filtered([1..7], x -> Gcd(x,8)=1);
P("eg-units-mod-8: units ", U8, " squares mod 8 ", List(U8, x -> x^2 mod 8), " 3*5 mod 8=", 15 mod 8,
  " powers of 2 mod 5: ", List([1..4], k -> 2^k mod 5));
P("eg-three-cycles-of-s3: |<c,c^-1>|=", Size(Group((1,2,3),(1,3,2))));
A := [[0,-1],[1,0]]; C := [[0,1],[-1,-1]];
P("eg-orders-four-and-three: |A|=", Order(A), " |C|=", Order(C), " AC=", A*C, " (AC)^5=", (A*C)^5);
P("eg-words-name-elements-many-ways: aba=", LP(LP(a,b),a), " bab=", LP(LP(b,a),b), " aa=", LP(a,a), " (ab)(ab)=", LP(LP(a,b),LP(a,b)), " ba=", LP(b,a));
# irredundant generating sets
IrrGenSets := function(G)
  local els, res, k, X;
  els := Filtered(AsList(G), x -> x <> One(G));
  res := [];
  for k in [0..Length(els)] do
    for X in Combinations(els, k) do
      if (k=0 and Size(G)=1) or (k>0 and Size(Group(X, One(G))) = Size(G)) then
        if ForAll([1..k], i -> Size(Group(Concatenation(X{[1..i-1]},X{[i+1..k]}), One(G))) < Size(G)) then
          Add(res, X);
        fi;
      fi;
    od;
  od;
  return res;
end;
Z6 := CyclicGroup(IsPermGroup, 6); g6 := MinimalGeneratingSet(Z6)[1];
P("false-irredundant-sets-same-size: sizes of irredundant gen sets of Z/6: ", Collected(List(IrrGenSets(Z6), Length)),
  " ; <2,3> = Z6? ", Size(Group(g6^2,g6^3))=6, " |<2>|=", Order(g6^2), " |<3>|=", Order(g6^3));
P("false-irredundant-sets-same-size: script claim C1..C5,V4 sizes: ",
  Collected(List(IrrGenSets(Group(())), Length)), " ",
  List([2..5], n -> Collected(List(IrrGenSets(CyclicGroup(IsPermGroup,n)), Length))),
  " V4 ", Collected(List(IrrGenSets(Group((1,2),(3,4))), Length)));
H := Group((1,2)); K := Group((1,3));
HK := Set(Concatenation(List(AsList(H), h -> List(AsList(K), k -> LP(h,k)))));
P("false-join-is-product-set: HK=", HK, " |HK|=", Size(HK), " (1 3)(1 2)=", LP((1,3),(1,2)), " in HK? ", LP((1,3),(1,2)) in HK, " |join|=", Size(Group((1,2),(1,3))));
P("false-join-is-product-set (2nd): set {e,a,b,ab,ba}=", Set([(),a,b,LP(a,b),LP(b,a)]), " aba in it? ", LP(LP(a,b),a) in Set([(),a,b,LP(a,b),LP(b,a)]));
P("false-property-of-generators: |(1,2)(2,3)|=", Order(LP(a,b)));
P("false-two-involutions-small: |S3|=", Size(Group(a,b)));
P("false-finitely-generated-abelian-is-cyclic: V4 cyclic? ", IsCyclic(Group((1,2),(3,4))), " max order ", Maximum(List(AsList(Group((1,2),(3,4))),Order)));
# Exercise 1
Z18 := CyclicGroup(IsPermGroup,18); g := MinimalGeneratingSet(Z18)[1];
P("x.08.01(a): gcd(6,10,15)=", Gcd([6,10,15]), " 6+10-15=", 6+10-15);
P("x.08.01(b): <8,12> in Z/18 = ", Set(List(AsList(Group(g^8,g^12)), x -> First([0..17], i -> g^i = x))));
r2s := LP(r^2, s);
P("x.08.01(c): <r^2,s>=", Set(AsList(Group(r^2,s))), " r^2=", r^2, " r^2 s=", r2s, " s r^2=", LP(s,r^2));
P("x.08.01(d): Q8 orders; |<-1>|=2, |<i>|=4, |<i,-1>|: ", List(Filtered(AsList(Q), x -> Order(x)=4), x -> Size(Group(x, x^2))));
x := (1,2)(3,4); y := (1,3)(2,4);
P("x.08.01(e): <x,y>=", Set(AsList(Group(x,y))), " xy=", LP(x,y), " yx=", LP(y,x));
# Exercise 2
U15 := Filtered([1..14], x -> Gcd(x,15)=1);
P("x.08.02(a): units ", U15, " orders ", List(U15, x -> OrderMod(x,15)));
GenMod := function(gens, n) local S, T; S := [1]; repeat T := S; S := Set(Concatenation(S, List(Cartesian(S,gens), p -> p[1]*p[2] mod n))); until S = T; return S; end;
P("x.08.02(b): <2>=", GenMod([2],15), " <4,11>=", GenMod([4,11],15), " <2,14>=", GenMod([2,14],15), " 44,28,56,112 mod 15: ", List([44,28,56,112], v -> v mod 15));
P("x.08.02(c): max order ", Maximum(List(U15, x -> OrderMod(x,15))));
# Exercise 3
F := GF(2); o := One(F); z := Zero(F);
UU := [[o,o],[z,o]]; LL := [[o,z],[o,o]]; PP := [[z,o],[o,z]];
GL2 := SL(2,2);
P("x.08.03(a): |GL2(F2)|=", Size(GL(2,2)));
P("x.08.03(b): UL=", UU*LL, " LU=", LL*UU, " ULU=", UU*LL*UU, " distinct=", Size(Set([UU^0,UU,LL,UU*LL,LL*UU,UU*LL*UU])), " U^2=I? ", UU^2=UU^0, " LUL=ULU? ", LL*UU*LL=UU*LL*UU);
P("x.08.03(c): PUP=L? ", PP*UU*PP=LL, " |<P,U>|=", Size(Group(PP,UU)));
# Exercise 4 witnesses
P("x.08.04(a): |<(1,2)><(1,3)>|=", Size(HK), " (b): Gcd(2,3)=", Gcd(2,3));
P("x.08.04(f): orders of A,C ", [Order(A),Order(C)], " AC infinite order (powers of shear) (AC)^10=", (A*C)^10);
# Exercise 5
S3 := SymmetricGroup(3); V4 := Group((1,2),(3,4));
P("x.08.05(a): V4 irredundant gen sets ", IrrGenSets(V4));
P("x.08.05(a): S3 irredundant gen sets: number ", Length(IrrGenSets(S3)), " sizes ", Collected(List(IrrGenSets(S3), Length)),
  " cycle types ", Collected(List(IrrGenSets(S3), X -> SortedList(List(X, Order)))));
E8grp := ElementaryAbelianGroup(IsPermGroup, 8);
P("x.08.05(b): d(D4)=", Length(MinimalGeneratingSet(DihedralGroup(IsPermGroup,8))), " d(Q8)=", Length(MinimalGeneratingSet(Q)), " d(E)=", Length(MinimalGeneratingSet(E8grp)));
# Exercise 14 non-generators = Frattini
NonGens := function(G)
  local els, subs;
  els := AsList(G);
  subs := List(ConjugacyClassesSubgroups(G), c -> AsList(c));
  # x non-generator iff for every subgroup H (as <X>) with <H,x>=G, H=G
  return Filtered(els, x -> ForAll(Concatenation(subs), H -> Size(H)=Size(G) or Size(ClosureGroup(H, x)) < Size(G)));
end;
Z4 := CyclicGroup(IsPermGroup,4); g4 := MinimalGeneratingSet(Z4)[1];
P("x.08.14: Z/4 non-generators ", List(NonGens(Z4), x -> First([0..3], i -> g4^i=x)), " Frattini size ", Size(FrattiniSubgroup(Z4)));
P("x.08.14: Z/6 non-generators ", List(NonGens(Z6), x -> First([0..5], i -> g6^i=x)));
D4 := Group(r,s);
P("x.08.14: D4 non-generators ", NonGens(D4), " r^2=", r^2,
  " products s.rs,s.r^3s,r^2s.rs,r^2s.r^3s = ", List([[s,LP(r,s)],[s,LP(r^3,s)],[LP(r^2,s),LP(r,s)],[LP(r^2,s),LP(r^3,s)]], p -> LP(p[1],p[2])), " r,r^3=", [r,r^3]);
# Exercise 17
P("x.08.17(a): ", List([[(1,2),(2,3)],[(1,2),(3,4)],[(1,2)(3,4),(1,3)]], p -> [Order(LP(p[1],p[2])), Size(Group(p))]),
  " third ab=", LP((1,2)(3,4),(1,3)));
c := LP((1,2)(3,4),(1,3));
P("x.08.17(a): third list c^k, c^k a: ", List([0..3], k -> c^k), List([0..3], k -> LP(c^k,(1,2)(3,4))));
sw := 0;
for n in [1..60] do for G in AllSmallGroups(n) do
  inv := Filtered(AsList(G), x -> Order(x)=2);
  for p in Combinations(inv,2) do
    if Size(Subgroup(G,p)) <> 2*Order(p[1]*p[2]) then sw := sw+1; fi;
  od; od; od;
P("x.08.17(c) sweep orders 1..60, pairs of distinct involutions: |<a,b>| <> 2|ab| count ", sw);
# Exercise 20
UZ := [[1,1],[0,1]]; LZ := [[1,0],[1,1]];
S := UZ*LZ^-1*UZ;
P("x.08.20(a): U^5=", UZ^5, " L^-3=", LZ^-3, " UL^-1=", UZ*LZ^-1, " S=", S, " S^2=", S^2);
P("x.08.20(d): AS=I? ", A*S = A^0, " AC=U? ", A*C=UZ, " S U^-1=", S*UZ^-1, " S U^-1 S^-1=", S*UZ^-1*S^-1, " S^-1=", S^-1,
  " A^-1=S? ", A^-1=S, " C=SU? ", C = S*UZ, " A^4,C^3 ", [A^4=A^0, C^3=C^0]);
P("x.08.20(c) step3: S^2 U^-5=", S^2*UZ^-5);
# Exercise 7: count orders of B ... F with G,C before E and H before A
pos := function(o, ch) return Position(o, ch); end;
ords := Filtered(PermutationsList("GCEHA"), o -> pos(o,'G') < pos(o,'E') and pos(o,'C') < pos(o,'E') and pos(o,'H') < pos(o,'A'));
adjHA := Filtered(ords, o -> pos(o,'A') = pos(o,'H')+1);
both := Filtered(adjHA, o -> pos(o,'E') >= 3 and Set([o[pos(o,'E')-1], o[pos(o,'E')-2]]) = Set("GC"));
P("x.08.07: valid orders ", Length(ords), " with A right after H ", Length(adjHA), " both ", Length(both), " ", List(both, o -> Concatenation("B",o,"F")));
############ 09-subgroup-lattice.md ############
P("===== 09-subgroup-lattice.md =====");
LP := function(x, y) return y*x; end;
AllSubsL := G -> Concatenation(List(ConjugacyClassesSubgroups(G), c -> AsList(c)));
IsChainLat := function(G) local S; S := AllSubsL(G);
  return ForAll(S, A -> ForAll(S, B -> IsSubset(A,B) or IsSubset(B,A))); end;
MiddleSubs := G -> Filtered(AllSubsL(G), H -> Size(H) > 1 and Size(H) < Size(G));
IsAntichainMiddle := function(G) local M; M := MiddleSubs(G);
  return ForAll(M, A -> ForAll(M, B -> A = B or not IsSubset(A,B))); end;
C4 := CyclicGroup(IsPermGroup,4); V4 := Group((1,2),(3,4));
P("pair: C4 #subs=", Length(AllSubsL(C4)), " chain? ", IsChainLat(C4), " ; V4 #subs=", Length(AllSubsL(V4)), " orders ", SortedList(List(AllSubsL(V4), Size)), " #order2 C4,V4: ",
  [Number(AllSubsL(C4), H -> Size(H)=2), Number(AllSubsL(V4), H -> Size(H)=2)]);
Z8 := CyclicGroup(IsPermGroup,8); Q8 := QuaternionGroup(IsPermGroup,8); D4 := Group((1,2,3,4),(2,4));
P("eg-diagrams-of-z8-and-q8: Z8 #subs=", Length(AllSubsL(Z8)), " chain? ", IsChainLat(Z8), " ; Q8 #subs=", Length(AllSubsL(Q8)), " orders ", SortedList(List(AllSubsL(Q8), Size)),
  " ; #order-2 subs Z8,Q8,D4 = ", List([Z8,Q8,D4], G -> Number(AllSubsL(G), H -> Size(H)=2)),
  " ; Q8 elements of order 4 square to the central involution: ", Set(List(Filtered(AsList(Q8), x -> Order(x)=4), x -> x^2)));
S3 := SymmetricGroup(3); C33 := ElementaryAbelianGroup(IsPermGroup, 9);
P("false-lattice-determines-group: S3 subs orders ", SortedList(List(AllSubsL(S3),Size)), " antichain middle ", IsAntichainMiddle(S3),
  " ; C3xC3 subs orders ", SortedList(List(AllSubsL(C33),Size)), " antichain middle ", IsAntichainMiddle(C33), " ; C2,C3 #subs ", [Length(AllSubsL(CyclicGroup(IsPermGroup,2))), Length(AllSubsL(CyclicGroup(IsPermGroup,3)))]);
SubLatDistrib := function(G) local S, H, K, L;
  S := AllSubsL(G);
  for H in S do for K in S do for L in S do
    if Intersection(H, ClosureGroup(K,L)) <> ClosureGroup(Intersection(H,K), Intersection(H,L)) then return [H,K,L]; fi;
  od; od; od; return true; end;
a := (1,2); b := (3,4); c := (1,2)(3,4);
H := Group(a); K := Group(b); L := Group(c);
P("false-lattice-distributive: V4: H^(K v L) size ", Size(Intersection(H, ClosureGroup(K,L))), " (H^K)v(H^L) size ", Size(ClosureGroup(Intersection(H,K),Intersection(H,L))));
P("false-lattice-distributive: smallest witness; distributive? for all groups of order 1..4: ",
  List([1..4], n -> List(AllSmallGroups(n), G -> SubLatDistrib(G) = true)));
MaxOrders := G -> Set(List(MaximalSubgroupClassReps(G), Size));
P("false-maximal-subgroups-same-order: S3 max orders ", MaxOrders(S3), " Z6 ", MaxOrders(CyclicGroup(6)),
  " ; groups of order 1..5 with maximal subgroups of 2+ orders: ", Filtered(Concatenation(List([1..5], AllSmallGroups)), G -> Length(MaxOrders(G)) > 1));
mo := []; for n in [1..40] do for G in AllSmallGroups(n) do if Length(MaxOrders(G))>1 then Add(mo, IdGroup(G)); fi; od; od;
P("false-maximal-subgroups-same-order: first witnesses up to order 40: ", mo{[1..Minimum(5,Length(mo))]});
# Exercise 1: Z/12, additive model
n := 12; g := (1,2,3,4,5,6,7,8,9,10,11,12); Z12 := Group(g);
R := x -> First([0..11], i -> g^i = x);   # residue of an element
Gs := k -> Group(g^k);
P("x.09.01(a): orders of subgroups ", SortedList(List(AllSubsL(Z12), Size)), " <6>,<4>,<3>,<2> orders ", List([6,4,3,2], k -> Size(Gs(k))));
P("x.09.01(b): <8>^<6>=", Set(List(AsList(Intersection(Gs(8),Gs(6))),R)), " <8>v<6>=", Set(List(AsList(ClosureGroup(Gs(8),Gs(6))),R)),
  " <3>v<4> size ", Size(ClosureGroup(Gs(3),Gs(4))), " <2>^<3>=", Set(List(AsList(Intersection(Gs(2),Gs(3))),R)));
P("x.09.01(c): maximal (as generator residues) ", List(MaximalSubgroups(Z12), M -> Minimum(Filtered(List(AsList(M),R), x->x>0))),
  " minimal orders ", Set(List(Filtered(AllSubsL(Z12), M -> Size(M)>1 and ForAll(AllSubsL(Z12), N -> not (Size(N)>1 and Size(N)<Size(M) and IsSubset(M,N)))), Size)));
# Exercise 2
P("x.09.02: <(1,2)>v<(1,3)> size ", Size(Group((1,2),(1,3))), " <(1,2)>v<(1,2,3)> size ", Size(Group((1,2),(1,2,3))), " meet size ", Size(Intersection(Group((1,2)),Group((1,2,3)))),
  " maximal orders ", SortedList(List(MaximalSubgroups(S3),Size)));
# Exercise 3
r := (1,2,3,4); s := (2,4);
P("x.09.03: #subs ", Length(AllSubsL(D4)), " by order ", Collected(List(AllSubsL(D4),Size)), " srs=", LP(LP(s,r),s), " r^3=", r^3,
  " (r^i s)(r^j s)=r^(i-j) all? ", ForAll(Cartesian([0..3],[0..3]), p -> LP(LP(r^p[1],s),LP(r^p[2],s)) = r^(p[1]-p[2])),
  " maximal ", SortedList(List(MaximalSubgroups(D4),Size)));
V1 := Group(r^2, s); V2 := Group(r^2, LP(r,s));
P("x.09.03: V1=", Set(AsList(V1)), " V2=", Set(AsList(V2)), " ; covers of <r^2>: ", Number(AllSubsL(D4), M -> Size(M)=4 and r^2 in M));
# Exercise 4 (arithmetic in Z)
P("x.09.04: gcd(4,6)=", Gcd(4,6), " lcm(4,6)=", Lcm(4,6), " 6/2 prime? ", IsPrime(3), " 6/1 prime? ", IsPrime(6));
# Exercise 6(a): Z/16
P("x.09.06(a): Z/16 #subs ", Length(AllSubsL(CyclicGroup(IsPermGroup,16))), " chain? ", IsChainLat(CyclicGroup(IsPermGroup,16)), " V4 #subs ", Length(AllSubsL(V4)));
P("x.09.06(c): <(1,2)> maximal in S3? ", ForAny(MaximalSubgroups(S3), M -> M = Group((1,2))), " contains <(1,2,3)>? ", IsSubset(Group((1,2)), Group((1,2,3))));
# Exercise 11
P("x.09.11: Frattini sizes Z12, D4, Q8: ", List([Z12, D4, Q8], G -> Size(FrattiniSubgroup(G))),
  " Z12 Frattini residues ", Set(List(AsList(FrattiniSubgroup(Z12)), R)), " D4 Frattini ", Set(AsList(FrattiniSubgroup(D4))), " r^2=", r^2,
  " <r> meet V1 ", Set(AsList(Intersection(Group(r), V1))));
# Exercise 13(c)
P("x.09.13(c): V4 #subs ", Length(AllSubsL(V4)), " ; product subsets A x B: 4 ; diagonal is subgroup ", IsSubgroup(V4, Group(c)));
CycComparable := G -> ForAll(AsList(G), x -> ForAll(AsList(G), y -> x in Group(y) or y in Group(x)));
P("x.09.13(a,b) sweep: non-cyclic groups of order <= 64 in which all cyclic subgroups are comparable (necessary for a chain lattice): ",
  Filtered(Concatenation(List([1..64], AllSmallGroups)), G -> not IsCyclic(G) and CycComparable(G)));
# Exercise 14
Hs := Group(s); Kr := Group(LP(r,s));
lhs := ClosureGroup(Hs, Intersection(Kr, V1)); rhs := Intersection(ClosureGroup(Hs,Kr), V1);
HKset := Set(Concatenation(List(AsList(Hs), h -> List(AsList(Kr), k -> LP(h,k)))));
P("x.09.14(b): rs=", LP(r,s), " in V1? ", LP(r,s) in V1, " |lhs|=", Size(lhs), " |H v K|=", Size(ClosureGroup(Hs,Kr)), " |rhs|=", Size(rhs), " s.rs=", LP(s,LP(r,s)), " r^3=", r^3);
P("x.09.14(c): HK=", HKset, " HK^L=", Intersection(HKset, AsList(V1)), " |HK|=", Size(HKset));
sw := 0;
for n in [1..16] do for G in AllSmallGroups(n) do
  if IsAbelian(G) then S := AllSubsL(G);
    for H in S do for L in S do if IsSubset(L,H) then for K in S do
      if ClosureGroup(H, Intersection(K,L)) <> Intersection(ClosureGroup(H,K), L) then sw := sw+1; fi;
    od; fi; od; od; fi; od; od;
P("x.09.14(d) sweep abelian groups order 1..16: modular-law failures ", sw);
# Exercise 15
P("x.09.15: middle counts and antichain: ", List([CyclicGroup(4), CyclicGroup(6), V4, S3, C33, ElementaryAbelianGroup(25), DihedralGroup(10)],
  G -> [Size(G), Length(MiddleSubs(G)), IsAntichainMiddle(G)]));
res := [];
for n in [1..200] do
  if Length(Factors(n)) <= 2 or n = 1 then
    for G in AllSmallGroups(n) do
      if IsAntichainMiddle(G) then Add(res, [Length(MiddleSubs(G)), IdGroup(G)]); fi;
    od;
  fi;
od;
P("x.09.15 sweep orders 1..200 (orders with Omega(n)>2 skipped: such groups have a chain of length 3, checked below for n<=64): middle counts found for k<=6: ",
  List([1..6], k -> [k, Number(res, x -> x[1]=k), List(Filtered(res, x -> x[1]=k), x -> x[2]){[1..Minimum(3, Number(res, x -> x[1]=k))]}]));
# Exercise 19
MCmemo := rec();
MaxChain := function(G) local memo, f;
  memo := MCmemo;
  f := function(H) local key, v;
    if Size(H) = 1 then return 0; fi;
    key := String(IdGroup(H));
    if IsBound(memo.(key)) then return memo.(key); fi;
    v := 1 + Maximum(List(MaximalSubgroupClassReps(H), f));
    memo.(key) := v; return v; end;
  return f(G); end;
P("x.09.19(a): Z/n longest chain for n=2,4,6,8,12,30,36: ", List([2,4,6,8,12,30,36], n -> MaxChain(CyclicGroup(n))), " Omega: ", List([2,4,6,8,12,30,36], n -> Length(Factors(n))));
P("x.09.19(b): S3 ", MaxChain(S3), " D4 ", MaxChain(D4));
MCtab := List([2..64], n -> List(AllSmallGroups(n), MaxChain));
P("x.09.19(c) sweep orders 2..64: max over groups of longest chain = Omega(n)? ",
  ForAll([2..64], n -> Maximum(MCtab[n-1]) = Length(Factors(n))));
P("x.09.15 check of the skip criterion, orders 2..64: every group of order n with Omega(n)>=3 has a chain of length >=3? ",
  ForAll(Filtered([2..64], n -> Length(Factors(n)) >= 3), n -> Minimum(MCtab[n-1]) >= 3));
A6 := AlternatingGroup(6);
P("x.09.19 A6: |A6|=", Size(A6), " Omega=", Length(Factors(360)), " longest chain ", MaxChain(A6), " min index of proper subgroup ", Minimum(List(MaximalSubgroupClassReps(A6), M -> Index(A6,M))));
############ 10-cyclic-groups.md ############
P("===== 10-cyclic-groups.md =====");
LP := function(x, y) return y*x; end;
z := E(5);
P("pair: zeta^3*zeta^4 = zeta^", First([0..4], k -> z^3*z^4 = z^k), " zeta^2*zeta^3 = zeta^", First([0..4], k -> z^2*z^3 = z^k),
  " five distinct powers? ", Size(Set(List([0..4], k -> z^k)))=5, " ; (1/8)*32=", (1/8)*32, " exps ", -3+5);
P("eg-standard-cyclic-groups: mu_n distinct powers n=1..12: ", ForAll([1..12], n -> Size(Set(List([0..n-1], k -> E(n)^k)))=n),
  " ; Z generators among -5..5: ", Filtered([-5..5], k -> Gcd(k,0) = 1));
P("eg-cyclic-groups-matched-by-exponents: 3^k mod 7 ", List([0..5], k -> PowerModInt(3,k,7)), " 2^k mod 9 ", List([0..5], k -> PowerModInt(2,k,9)),
  " units mod 9 ", Filtered([1..8], x -> Gcd(x,9)=1), " 2*4 mod 7=", 8 mod 7, " 4*7 mod 9=", 28 mod 9,
  " ; C4 orders 4/gcd(4,k): ", List([0..3], k -> 4/Gcd(4,k)));
P("eg-cyclic-or-not-units-mod-5-and-15: orders mod 5 ", List([1..4], x -> OrderMod(x,5)), " orders mod 15 collected ", Collected(List(Filtered([1..14], x -> Gcd(x,15)=1), x -> OrderMod(x,15))));
P("eg-generators-of-c5-and-c4: C5 generators k ", Filtered([1..4], k -> Gcd(k,5)=1), " C4 generators k ", Filtered([0..3], k -> 4/Gcd(4,k) = 4),
  " powers of a^2 in C5 exps ", List([1..5], m -> 2*m mod 5), " powers of a^3 in C4 exps ", List([1..4], m -> 3*m mod 4));
P("eg-exponent-arithmetic-in-c6: 24 mod 6=", 24 mod 6, " -10 mod 6=", -10 mod 6, " 14 mod 6=", 14 mod 6, " 10 mod 6=", 10 mod 6);
P("eg-groups-that-are-not-cyclic: max orders V4,(Z/8)^x,S3,Q8: ", [Maximum(List(AsList(Group((1,2),(3,4))),Order)), Maximum(List([1,3,5,7], x -> OrderMod(x,8))),
  Maximum(List(AsList(SymmetricGroup(3)),Order)), Maximum(List(AsList(QuaternionGroup(8)),Order))], " (1 2)(2 3)=", LP((1,2),(2,3)), " (2 3)(1 2)=", LP((2,3),(1,2)));
P("false-abelian-is-cyclic: all groups of order 1..3 cyclic? ", ForAll(Concatenation(List([1..3], AllSmallGroups)), IsCyclic),
  " smallest non-cyclic abelian: ", First(Concatenation(List([1..8], AllSmallGroups)), G -> IsAbelian(G) and not IsCyclic(G)), " = V4 id ", IdGroup(Group((1,2),(3,4))));
P("false-same-order-isomorphic: NrSmallGroups(1..4) ", List([1..4], NumberSmallGroups));
P("false-cyclic-unique-generator: #generators of C_n, n=1..12: ", List([1..12], n -> Number([0..n-1], k -> Gcd(k,n)=1 or n=1)));
IrrPairs := function(n) local g, G; G := CyclicGroup(IsPermGroup, n); 
  return Filtered(Combinations(Filtered(AsList(G), x -> x <> One(G)), 2), p -> Size(Group(p))=n and Size(Group(p[1])) < n and Size(Group(p[2])) < n); end;
P("false-two-generators-not-cyclic: # irredundant 2-sets in C1..C6: ", List([1..6], n -> Length(IrrPairs(n))));
# order-preserving bijections of G to itself that are not automorphisms
BadOrderBij := function(G) local els, ords, n, cnt, p, f, ok, i, j;
  els := AsList(G); n := Length(els); ords := List(els, Order); cnt := 0;
  for p in SymmetricGroup(n) do
    if ForAll([1..n], i -> ords[i^p] = ords[i]) then
      ok := ForAll([1..n], i -> ForAll([1..n], j -> els[Position(els, els[i]*els[j])^p] = els[i^p]*els[j^p]));
      if not ok then cnt := cnt + 1; fi;
    fi; od; return cnt; end;
P("false-order-preserving-bijection: non-automorphic order-preserving self-bijections, groups of order 1..5: ", List([1..5], n -> List(AllSmallGroups(n), BadOrderBij)));
P("false-order-preserving-bijection: swap [1],[2] in Z/5: f(1+1)=", 1, " f(1)+f(1)=", (2+2) mod 5);
# Exercise 1
P("x.10.01: (a) ", (5+6) mod 8, " (b) ", (8-3) mod 8, " (c) ", (-13) mod 8, " (d) ", [(100 mod 8 + (-37) mod 8) mod 8, (100-37) mod 8], " (e) ", 8/Gcd(8,6), " (f) ", -3+7);
# Exercise 2
P("x.10.02: (a) ", Filtered([0..11], k -> Gcd(k,12)=1), " (b) ", Filtered([1..6], x -> OrderMod(x,7)=6), " (c) ", Filtered([1..10], x -> OrderMod(x,11)=10),
  " powers of 2 mod 11 ", List([1..10], k -> PowerModInt(2,k,11)), " (d) generators of mu8 = zeta^k, k in ", Filtered([0..7], k -> Order(E(8)^k)=8), " zeta=(1+i)/sqrt2? ", E(8) = (1+E(4))/ER(2));
# Exercise 3
UnitsGp := n -> Units(ZmodnZ(n));
P("x.10.03: IdGroup of (Z/n)^x for n=8,12,5,10,7: ", List([8,12,5,10,7], n -> IdGroup(UnitsGp(n))), " Z4=", IdGroup(CyclicGroup(4)), " V4=", IdGroup(Group((1,2),(3,4))), " Z6=", IdGroup(CyclicGroup(6)));
phi := [[1,1],[3,5],[5,7],[7,11]];
P("x.10.03(b): map 1->1,3->5,5->7,7->11 hom? ", ForAll(phi, a -> ForAll(phi, b -> First(phi, c -> c[1] = a[1]*b[1] mod 8)[2] = a[2]*b[2] mod 12)),
  " (c) powers of 3 mod 10 ", List([1..4], k -> PowerModInt(3,k,10)), " map 2^k->3^k: ", List([0..3], k -> [PowerModInt(2,k,5), PowerModInt(3,k,10)]));
# Exercise 5
P("x.10.05: (a) ", List([0..5], k -> PowerModInt(3,k,7)), " (b) x in 0..17 with 3^x=5: ", Filtered([0..17], x -> PowerModInt(3,x,7)=5),
  " (c) y^2=2: ", Filtered([0..6], y -> y^2 mod 7 = 2), " y^3=6: ", Filtered([0..6], y -> y^3 mod 7 = 6), " (d) y^3=2: ", Filtered([0..6], y -> y^3 mod 7 = 2));
# Exercise 6
P("x.10.06: cyclic n in 2..20: ", Filtered([2..20], n -> IsCyclic(UnitsGp(n))), " ; non-cyclic with max order: ", List(Filtered([2..20], n -> not IsCyclic(UnitsGp(n))), n -> [n, Maximum(List(Filtered([1..n], x -> Gcd(x,n)=1), x -> OrderMod(x,n)))]));
tab := [[5,4,2],[7,6,3],[9,6,2],[10,4,3],[11,10,2],[13,12,2],[14,6,3],[17,16,3],[18,6,5],[19,18,2]];
P("x.10.06 table: [n, Phi(n)=N?, OrderMod(g,n)=N?, checks g^(N/p)] ", List(tab, t -> [t[1], Phi(t[1])=t[2], OrderMod(t[3],t[1])=t[2], List(Set(Factors(t[2])), p -> PowerModInt(t[3], t[2]/p, t[1]))]));
P("x.10.06 squares: mod 15 ", List([1,2,4,7,8,11,13,14], x -> x^2 mod 15), " mod 16 ", List([1,3,5,7,9,11,13,15], x -> x^2 mod 16), " mod 20 ", List([1,3,7,9,11,13,17,19], x -> x^2 mod 20),
  " 3^2,3^4,3^8 mod 17 ", List([2,4,8], k -> PowerModInt(3,k,17)));
# Exercise 7
P("x.10.07: n with Phi(n)=k for k=1..4, n<=100: ", List([1..4], k -> [k, Filtered([1..100], n -> Phi(n)=k)]));
# Exercise 8
P("x.10.08(a): powers of 2 mod 13 ", List([1..12], k -> PowerModInt(2,k,13)), " (b) sweep order<=60: groups in which every non-identity element generates: ",
  List(Filtered(Concatenation(List([1..60], AllSmallGroups)), G -> ForAll(AsList(G), x -> x = One(G) or Order(x) = Size(G))), Size),
  " (d) |Aut(Z3)|=", Size(AutomorphismGroup(CyclicGroup(3))), " (e) |A|=", Order([[0,-1],[1,0]]), " (Z/5)^x cyclic of order 4? ", IdGroup(UnitsGp(5)) = [4,1]);
P("x.10.08(d) sweep: |Aut(C_n)| = #generators for n=1..30? ", ForAll([1..30], n -> Size(AutomorphismGroup(CyclicGroup(n))) = Phi(n)));
# Exercise 11
P("x.10.11: V4 element orders ", Collected(List(AsList(Group((1,2),(3,4))), Order)), " groups of order 4 abelian non-cyclic: ", Number(AllSmallGroups(4), G -> IsAbelian(G) and not IsCyclic(G)));
# Exercise 19
P("x.10.19: cyclic n in 1..30: ", Filtered([1..30], n -> n = 1 or IsCyclic(UnitsGp(n))));
P("x.10.19: generators claimed: ", List([[7,22],[5,23],[2,25],[7,26],[2,27],[2,29]], p -> OrderMod(p[1],p[2]) = Phi(p[2])));
Sq1 := n -> Filtered([0..n-1], x -> Gcd(x,n)=1 and x^2 mod n = 1 mod n);
P("x.10.19: solutions of x^2=1 mod 8,12,15,21,24: ", List([8,12,15,21,24], Sq1), " ; max #sols over cyclic cases n<=30: ", Maximum(List(Filtered([1..30], n -> n=1 or IsCyclic(UnitsGp(n))), n -> Length(Sq1(n)))));
IsConjForm := function(n) local f; if n in [1,2,4] then return true; fi; if n mod 4 = 0 then return false; fi;
  f := Set(Factors(n)); f := Filtered(f, p -> p <> 2); return Length(f) = 1; end;
P("x.10.19: conjecture agrees with IsCyclic for n=1..300? ", ForAll([1..300], n -> IsConjForm(n) = (n=1 or IsCyclic(UnitsGp(n)))),
  " ; #sols of x^2=1 a power of 2 for n=1..300? ", ForAll([1..300], n -> IsPrimePowerInt(2*Length(Sq1(n)))));
P("x.10.19: 2^(s-1)+1 squares to 1 mod 2^s, s=3..12: ", ForAll([3..12], s -> (2^(s-1)+1)^2 mod 2^s = 1));
############ 11-subgroups-of-cyclic.md ############
P("===== 11-subgroups-of-cyclic.md =====");
Mults := function(r, n) return Set(List([0..n-1], k -> k*r mod n)); end;
P("pair: Z/12 multiples of r=0..11 (least positive member): ", List([0..11], r -> [r, Size(Mults(r,12)), First([1..11], x -> x in Mults(r,12))]),
  " ; distinct subgroups ", Size(Set(List([0..11], r -> Mults(r,12)))), " ; <4> in <2>? ", IsSubset(Mults(2,12), Mults(4,12)), " <4> in <6>? ", IsSubset(Mults(6,12), Mults(4,12)));
C := n -> CyclicGroup(IsPermGroup, n);
AllSubsC := G -> Concatenation(List(ConjugacyClassesSubgroups(G), c -> AsList(c)));
Covers := function(G, H) local S; S := AllSubsC(G);   # subgroups covered by H
  return Filtered(S, K -> K <> H and IsSubset(H,K) and not ForAny(S, M -> M <> H and M <> K and IsSubset(H,M) and IsSubset(M,K))); end;
G24 := C(24); g := MinimalGeneratingSet(G24)[1];
P("eg-subgroups-of-c24: #subs ", Length(AllSubsC(G24)), " ; order d -> orders covered: ", List(SortedList(List(AllSubsC(G24), Size)), d -> [d, SortedList(List(Covers(G24, First(AllSubsC(G24), H -> Size(H)=d)), Size))]));
P("eg-subgroups-of-c24: |<g^9>|=", Size(Group(g^9)), " =<g^3>? ", Group(g^9)=Group(g^3), " |<g^20>|=", Size(Group(g^20)), " =<g^4>? ", Group(g^20)=Group(g^4),
  " meet ", Size(Intersection(Group(g^9),Group(g^20))), " join ", Size(Group(g^9,g^20)), " ; maximal orders ", SortedList(List(MaximalSubgroups(G24), Size)));
G30 := C(30); G32 := C(32);
P("eg-subgroups-of-c30-and-prime-powers: C30 #subs ", Length(AllSubsC(G30)), " atoms ", Number(AllSubsC(G30), H -> IsPrimeInt(Size(H))),
  " orders 6,10,15 each cover ", List([6,10,15], d -> Length(Covers(G30, First(AllSubsC(G30), H -> Size(H)=d)))), " ; C32 #subs ", Length(AllSubsC(G32)), " orders ", SortedList(List(AllSubsC(G32),Size)));
MulClosure := function(gens) local S, T; S := [1]; repeat T := S; S := Set(Concatenation(S, List(Cartesian(S, gens), p -> p[1]*p[2]))); until S = T; return S; end;
Mu := n -> Set(List([0..n-1], k -> E(n)^k));
P("eg-roots-of-unity-inside-roots-of-unity: mu4 meet mu6 = ", Intersection(Mu(4),Mu(6)), " ; group gen by i and zeta6 inside mu12 has size ",
  Size(MulClosure([E(4), E(6)])), " ; zeta_n^(n/d)=zeta_d for n=12,d in divisors: ", ForAll(DivisorsInt(12), d -> E(12)^(12/d) = E(d)));
P("eg-subgroup-of-order-4-mod-13: powers of 2 ", List([1..12], k -> PowerModInt(2,k,13)), " <8>=", Set(List([1..4], k -> PowerModInt(8,k,13))),
  " x^4=1 sols ", Filtered([1..12], x -> PowerModInt(x,4,13)=1), " order-2 elements ", Filtered([1..12], x -> OrderMod(x,13)=2));
wit := Filtered(Concatenation(List([1..12], n -> List([1..n], a -> [n,a]))), p -> p[1]/Gcd(p[1],p[2]) <> p[1]/p[2]);
P("false-power-subgroup-order: first witness (n,a) by n: ", wit[1], " ; n=12,a=8: |g^8|=", 12/Gcd(12,8), " <g^8>=<g^4>? ", Group(MinimalGeneratingSet(C(12))[1]^8) = Group(MinimalGeneratingSet(C(12))[1]^4));
AllProperCyclic := G -> ForAll(AllSubsC(G), H -> H = G or IsCyclic(H));
w := Filtered(Concatenation(List([1..8], AllSmallGroups)), G -> not IsCyclic(G) and AllProperCyclic(G));
P("false-all-proper-subgroups-cyclic: non-cyclic groups of order <=8 with all proper subgroups cyclic: ", List(w, IdGroup), " ; S3 ", IdGroup(SymmetricGroup(3)), " Q8 ", IdGroup(QuaternionGroup(8)), " V4 ", IdGroup(Group((1,2),(3,4))));
P("false-one-subgroup-per-order-abelian: V4 #subgroups of order 2: ", Number(AllSubsC(Group((1,2),(3,4))), H -> Size(H)=2),
  " ; smallest abelian group with two subgroups of one order: ", IdGroup(First(Concatenation(List([1..8], AllSmallGroups)), G -> IsAbelian(G) and not IsDuplicateFree(List(AllSubsC(G), Size)))));
P("false-no-proper-subgroups-implies-prime-order: groups of order <= 30 with at most 2 subgroups: ", List(Filtered(Concatenation(List([1..30], AllSmallGroups)), G -> Length(AllSubsC(G)) <= 2), Size));
# Exercise 1
G18 := C(18); g := MinimalGeneratingSet(G18)[1];
P("x.11.01(a): c -> |<g^c>| ", List(DivisorsInt(18), c -> [c, Size(Group(g^c))]), " ; #subs ", Length(AllSubsC(G18)));
P("x.11.01(b): k -> c, order: ", List([12,8,15,-3], k -> [k, First(DivisorsInt(18), c -> Group(g^k) = Group(g^c)), Size(Group(g^k))]));
P("x.11.01(c): ", [IsSubset(Group(g^4), Group(g^10)), IsSubset(Group(g^8), Group(g^15)), IsSubset(Group(g^15), Group(g^12))]);
# Exercise 2
P("x.11.02: powers of 3 mod 17 ", List([1..16], k -> PowerModInt(3,k,17)), " ord-4 subgroup ", Set(List([1..4], k -> PowerModInt(13,k,17))),
  " ord-8 subgroup ", Set(List([1..8], k -> PowerModInt(9,k,17))), " order-2 elements ", Filtered([1..16], x -> OrderMod(x,17)=2), " #subs ", Length(AllSubsC(Units(ZmodnZ(17)))));
# Exercise 3
P("x.11.03: (b) C20 has subgroup of order 8? ", 8 in List(AllSubsC(C(20)), Size), " (d) V4 subgroup orders ", Set(List(AllSubsC(Group((1,2),(3,4))), Size)));
# Exercise 5 line 4: # powers of g in C_n with x^d=e is gcd(d,n)
P("x.11.05 (line 4) sweep n<=40, d<=40: #{x in C_n : x^d=e} = gcd(d,n)? ", ForAll([1..40], n -> ForAll([1..40], d -> Number([0..n-1], k -> (k*d) mod n = 0) = Gcd(d,n))));
P("x.11.06: V4 # solutions x^2=e: ", Number(AsList(Group((1,2),(3,4))), x -> x^2 = ()));
# Exercise 7
G36 := C(36); g := MinimalGeneratingSet(G36)[1];
P("x.11.07(a): #subs ", Length(AllSubsC(G36)), " orders ", SortedList(List(AllSubsC(G36), Size)), " (b) maximal orders ", SortedList(List(MaximalSubgroups(G36), Size)),
  " minimal orders ", SortedList(List(Filtered(AllSubsC(G36), H -> IsPrimeInt(Size(H))), Size)));
P("x.11.07(c): <g^8> meet <g^30> = <g^12>? ", Intersection(Group(g^8), Group(g^30)) = Group(g^12), " order ", Size(Intersection(Group(g^8), Group(g^30))),
  " join = <g^2>? ", Group(g^8, g^30) = Group(g^2), " order ", Size(Group(g^8,g^30)), " (d) Omega(36)=", Length(Factors(36)));
# Exercise 8: Z as model of infinite cyclic: <a^k> = kZ ; meet lcm, join gcd
P("x.11.08: (a) ", [Lcm(12,18), Gcd(12,18)], " (b) ", [Lcm(4,6), Gcd(4,6)], " (c) ", [Lcm(0,7), Gcd(0,7)], " (d) ", DivisorsInt(12), " (e) ", Filtered(DivisorsInt(36), k -> k mod 6 = 0 and k <> 6 and k <> 36));
# Exercise 9
P("x.11.09: (a) tau ", List([60,64,97,100], Tau), " (b) least n with tau=5,6,8: ", List([5,6,8], t -> First([1..1000], n -> Tau(n)=t)),
  " ; #subs of C60 by GAP ", Length(AllSubsC(C(60))));
# Exercise 13
P("x.11.13: (a) S3 non-abelian, all proper cyclic? ", AllProperCyclic(SymmetricGroup(3)), " (c) least order of a group with exactly 3 subgroups: ",
  First(Concatenation(List([1..8], AllSmallGroups)), G -> Length(AllSubsC(G)) = 3), " id ", IdGroup(First(Concatenation(List([1..8], AllSmallGroups)), G -> Length(AllSubsC(G)) = 3)));
# Exercise 15: order isomorphism of divisor lattices by backtracking
DivPosetIso := function(m, n) local A, B, k, rel, img, used, bt;
  A := DivisorsInt(m); B := DivisorsInt(n); k := Length(A);
  if k <> Length(B) then return false; fi;
  img := []; used := [];
  bt := function(i) local j, ok, t;
    if i > k then return true; fi;
    for j in [1..k] do if not j in used then
      ok := ForAll([1..i-1], t -> ((A[i] mod A[t] = 0) = (B[j] mod B[img[t]] = 0)) and ((A[t] mod A[i] = 0) = (B[img[t]] mod B[j] = 0)));
      if ok then img[i] := j; Add(used, j); if bt(i+1) then return true; fi; Remove(used); Unbind(img[i]); fi;
    fi; od;
    return false; end;
  return bt(1); end;
ExpSig := n -> SortedList(List(Collected(Filtered(Factors(n), p -> p > 1)), x -> x[2]));
bad := [];
for m in [1..60] do for n in [m..60] do
  if DivPosetIso(m,n) <> (ExpSig(m) = ExpSig(n)) then Add(bad, [m,n]); fi; od; od;
P("x.11.15(b) sweep 1<=m<=n<=60: lattice iso iff same exponent multiset; disagreements ", bad);
P("x.11.15(a,b): iso pairs ", List([[12,18],[8,27],[6,10],[72,200],[24,30]], p -> [p, DivPosetIso(p[1],p[2])]), " atoms of D(24),D(30): ", [Number(DivisorsInt(24), IsPrimeInt), Number(DivisorsInt(30), IsPrimeInt)]);
############ 12-generators-and-totient.md ############
P("===== 12-generators-and-totient.md =====");
P("pair: residues mod 12 by additive order: ", List(DivisorsInt(12), d -> [d, Filtered([0..11], k -> 12/Gcd(12,k) = d)]),
  " ; fractions k/12 by reduced denominator: ", List(DivisorsInt(12), d -> [d, Filtered([1..12], k -> DenominatorRat(k/12) = d)]), " ; Phi(d): ", List(DivisorsInt(12), Phi));
P("eg-units-mod-19-by-order: powers of 2 ", List([1..18], k -> PowerModInt(2,k,19)), " generators ", List(Filtered([0..17], k -> Gcd(k,18)=1), k -> PowerModInt(2,k,19)),
  " ; by order: ", List(DivisorsInt(18), d -> [d, Filtered([1..18], x -> OrderMod(x,19) = d), Phi(d)]));
P("eg-units-mod-19: 4^r for r=1,2,4,5,7,8: ", List([1,2,4,5,7,8], r -> PowerModInt(4,r,19)), " order-9 elements ", Filtered([1..18], x -> OrderMod(x,19)=9));
NrCyc := function(G, d) return Number(Filtered(AsList(G), x -> Order(x)=d)) / Phi(d); end;
Q8 := QuaternionGroup(8); A4 := AlternatingGroup(4);
P("eg-q8-and-a4-by-cyclic-subgroups: Q8 orders ", Collected(List(AsList(Q8), Order)), " cyclic subgroups of order 4: ", Size(Set(List(Filtered(AsList(Q8), x -> Order(x)=4), x -> Group(x)))),
  " ; A4 orders ", Collected(List(AsList(A4), Order)), " cyclic subgroups of order 3: ", Size(Set(List(Filtered(AsList(A4), x -> Order(x)=3), x -> Group(x)))));
P("eg-totient-values: Phi(13..24) ", List([13..24], Phi), " Phi(2250)=", Phi(2250), " Factors(2250)=", Factors(2250), " sum Phi(d), d|24: ", Sum(DivisorsInt(24), Phi));
P("false-totient-multiplicative-always: Phi(4), Phi(2)^2: ", [Phi(4), Phi(2)^2], " Phi(36), Phi(6)^2: ", [Phi(36), Phi(6)^2],
  " ; first (m,n) with m*n minimal and Phi(mn)<>Phi(m)Phi(n): ", First(Concatenation(List([1..20], s -> Filtered(List(DivisorsInt(s), m -> [m, s/m]), p -> true))), p -> Phi(p[1]*p[2]) <> Phi(p[1])*Phi(p[2])));
CountOrd := G -> Collected(List(AsList(G), Order));
P("false-phi-d-elements-in-any-group: V4 ", CountOrd(Group((1,2),(3,4))), " S3 ", CountOrd(SymmetricGroup(3)),
  " ; groups of order <=12 with #elements of order d = Phi(d) for all d|n: ", List(Filtered(Concatenation(List([1..12], AllSmallGroups)), G -> ForAll(DivisorsInt(Size(G)), d -> Number(AsList(G), x -> Order(x)=d) = Phi(d))), IdGroup),
  " ; all cyclic? ", ForAll(Filtered(Concatenation(List([1..60], AllSmallGroups)), G -> ForAll(DivisorsInt(Size(G)), d -> Number(AsList(G), x -> Order(x)=d) = Phi(d))), IsCyclic));
P("false-totient-injective: Phi(1..6) ", List([1..6], Phi), " ; odd n<=99 with Phi(2n)=Phi(n): all? ", ForAll([1,3..99], n -> Phi(2*n) = Phi(n)));
P("false-prime-power-formula-for-any-base: (1,1) ", [Phi(1), 1-1], " (4,1) ", [Phi(4), 4-1], " (6,2) ", [Phi(36), 36-6],
  " ; Phi(n^k)=n^(k-1)Phi(n) for n<=30,k<=4? ", ForAll([1..30], n -> ForAll([1..4], k -> Phi(n^k) = n^(k-1)*Phi(n))));
fw := First(Concatenation(List([1..12], AllSmallGroups)), G -> ForAny(Set(List(AsList(G), Order)), d -> Size(G) mod Number(AsList(G), x -> Order(x)=d) <> 0));
P("false-elements-of-order-d-count-divides-order: smallest witness ", IdGroup(fw), " ", CountOrd(fw));
P("elements-of-order-d-multiple-of-phi (theorem) sweep order<=100: ", ForAll(Concatenation(List([1..100], AllSmallGroups)), G -> ForAll(CountOrd(G), c -> c[2] mod Phi(c[1]) = 0)));
# Exercise 1
P("x.12.01: ", List([36,97,100,210,1001,1024], Phi));
# Exercise 2
P("x.12.02: (a) ", Filtered([0..29], k -> Gcd(k,30)=1), " (b) ", List(DivisorsInt(30), d -> [d, Number([0..29], k -> 30/Gcd(30,k) = d)]),
  " order 5: ", Filtered([0..29], k -> 30/Gcd(30,k) = 5), " order 6: ", Filtered([0..29], k -> 30/Gcd(30,k) = 6), " (c) ", Sum(DivisorsInt(30), Phi));
# Exercise 3
P("x.12.03: (a) n<=50 failing: ", Filtered([1..50], n -> Phi(n) <> Number([1..n-1], a -> Gcd(a,n)=1)), " (b) n<=200 failing: ", Filtered([1..200], n -> (Phi(n) = n-1) <> IsPrime(n)),
  " (c) n<=30: ", ForAll([1..30], n -> Number(AsList(CyclicGroup(IsPermGroup, n)), x -> Order(x) = n) = Phi(n)));
P("x.12.04: V4 |E_2|,|E_4| = ", [Number(AsList(Group((1,2),(3,4))), x -> Order(x)=2), Number(AsList(Group((1,2),(3,4))), x -> Order(x)=4)], " Phi(2),Phi(4)=", [Phi(2),Phi(4)]);
# Exercise 5
P("x.12.05: Phi(4),Phi(12),Phi(7) ", [Phi(4),Phi(12),Phi(7)], " C7 #order7 ", Number(AsList(CyclicGroup(IsPermGroup,7)), x -> Order(x)=7),
  " #order2 in V4,S3 ", [Number(AsList(Group((1,2),(3,4))), x -> Order(x)=2), Number(AsList(SymmetricGroup(3)), x -> Order(x)=2)]);
cnt := [[],[]];
for n in [1..100] do for G in AllSmallGroups(n) do
  if Number(AsList(G), x -> Order(x)=4) = 9 then Add(cnt[1], IdGroup(G)); fi;
  if Number(AsList(G), x -> Order(x)=12) = 10 then Add(cnt[2], IdGroup(G)); fi; od; od;
P("x.12.05 sweep order<=100: groups with exactly 9 elements of order 4: ", cnt[1], " ; exactly 10 of order 12: ", cnt[2]);
# Exercise 6
P("x.12.06: |5| mod 23 = ", OrderMod(5,23), " 5^2, 5^11 mod 23: ", [PowerModInt(5,2,23), PowerModInt(5,11,23)], " odd powers ", List([1,3..21], k -> PowerModInt(5,k,23)),
  " even powers ", List([2,4..20], k -> PowerModInt(5,k,23)), " order 22: ", Filtered([1..22], x -> OrderMod(x,23)=22), " order 11: ", Filtered([1..22], x -> OrderMod(x,23)=11), " order 2: ", Filtered([1..22], x -> OrderMod(x,23)=2));
# Exercise 7
P("x.12.07: (a) first n with Phi(n) not dividing n: ", First([1..100], n -> n mod Phi(n) <> 0), " (b) a|b => Phi(a)|Phi(b), b<=300: ", ForAll([1..300], b -> ForAll(DivisorsInt(b), a -> Phi(b) mod Phi(a) = 0)),
  " (c) first n with Phi(n) < n/2: ", First([1..100], n -> Phi(n) < n/2), " (d) Phi(n^2)=n Phi(n), n<=300: ", ForAll([1..300], n -> Phi(n^2) = n*Phi(n)));
# Exercise 9
P("x.12.09: line B counterexample n=12,k=3: denominator ", DenominatorRat(3/12), " gcd ", Gcd(3,12), " ; line A gcd(a*(n/d),n)=n/d for coprime a<=d, n<=60: ",
  ForAll([1..60], n -> ForAll(DivisorsInt(n), d -> ForAll(Filtered([1..d], a -> Gcd(a,d)=1), a -> Gcd(a*(n/d), n) = n/d))));
# Exercise 10
P("x.12.10: rho(0), rho(2) for m=n=2: ", [[0 mod 2, 0 mod 2],[2 mod 2, 2 mod 2]]);
# Exercise 11
A5 := AlternatingGroup(5); S4 := SymmetricGroup(4);
P("x.12.11: A5 ", List([2,3,5], d -> [d, Number(AsList(A5), x -> Order(x)=d), Size(Set(List(Filtered(AsList(A5), x -> Order(x)=d), x -> Group(x))))]),
  " ; S4 ", List([2,3,4], d -> [d, Number(AsList(S4), x -> Order(x)=d), Size(Set(List(Filtered(AsList(S4), x -> Order(x)=d), x -> Group(x))))]),
  " ; S4 order-4 cyclic subgroups generated by (1234),(1324),(1243) distinct & complete: ", Set([Group((1,2,3,4)), Group((1,3,2,4)), Group((1,2,4,3))]) = Set(List(Filtered(AsList(S4), x -> Order(x)=4), x -> Group(x))));
# Exercise 12
P("x.12.12: p, #order p, #subgroups of order p in Cp x Cp: ", List([2,3,5,7], p -> [p, Number(AsList(ElementaryAbelianGroup(p^2)), x -> Order(x)=p), Number(Filtered(Concatenation(List(ConjugacyClassesSubgroups(ElementaryAbelianGroup(p^2)), AsList)), H -> Size(H)=p))]));
P("x.12.12(c): lines in F3^2 generated by (1,0),(0,1),(1,1),(1,2): ", Set(List([[1,0],[0,1],[1,1],[1,2]], v -> Set(List([0..2], t -> List(v, c -> (t*c) mod 3))))));
# Exercise 13
P("x.12.13: n<=10000 with Phi(n)=m: ", List([1,2,4,6,8,14], m -> [m, Filtered([1..10000], n -> Phi(n) = m)]));
# Exercise 15
P("x.12.15: (a) Phi(mn)=Phi(m)Phi(n) with gcd>1, m,n<=150: ", Number(Cartesian([1..150],[1..150]), p -> Gcd(p[1],p[2]) > 1 and Phi(p[1]*p[2]) = Phi(p[1])*Phi(p[2])),
  " identity Phi(m)Phi(n)gcd = Phi(mn)Phi(gcd), m,n<=80: ", ForAll(Cartesian([1..80],[1..80]), p -> Phi(p[1])*Phi(p[2])*Gcd(p[1],p[2]) = Phi(p[1]*p[2])*Phi(Gcd(p[1],p[2]))),
  " (b) ", ForAll([1,3..199], n -> Phi(2*n) = Phi(n)), " (c) ", ForAll([2,4..200], n -> Phi(2*n) = 2*Phi(n)), " (d) first failure ", First([1..100], n -> Phi(3*n) <> 2*Phi(n)),
  " ; holds iff 3 does not divide n (n<=300): ", ForAll([1..300], n -> (Phi(3*n) = 2*Phi(n)) = (n mod 3 <> 0)));
# Exercise 16
P("x.12.16: (a) Phi(1..12) ", List([1..12], Phi), " (c) n=12: ", Sum(DivisorsInt(12), e -> MoebiusMu(e)*12/e), " n=30: ", Sum(DivisorsInt(30), e -> MoebiusMu(e)*30/e),
  " ; Moebius formula for Phi, n<=500: ", ForAll([1..500], n -> Phi(n) = Sum(DivisorsInt(n), e -> MoebiusMu(e)*n/e)));
# Exercise 17
S := n -> Sum(Filtered([0..n-1], k -> Gcd(k,n)=1), k -> E(n)^k);
P("x.12.17: (a) S(1..12) ", List([1..12], S), " ; S(n)=mu(n) for n<=60: ", ForAll([1..60], n -> S(n) = MoebiusMu(n)),
  " ; sum of k-th powers of primitive n-th roots depends only on gcd(k,n), n<=24, k<=48: ",
  ForAll([1..24], n -> ForAll([1..48], k -> Sum(Filtered([0..n-1], j -> Gcd(j,n)=1), j -> E(n)^(j*k)) = Sum(Filtered([0..n-1], j -> Gcd(j,n)=1), j -> E(n)^(j*Gcd(k,n))))));
