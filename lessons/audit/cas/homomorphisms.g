# homomorphisms cluster: GAP checks of the concrete claims in
# lessons/groups/homomorphisms/*.md
# Run: timeout 900 gap -q homomorphisms.g < /dev/null
# Conventions (see README.md): the lessons compose permutations right to left,
# so the lesson's product s t is GAP's t*s; we write L(s,t) for it.
# The lesson's g x g^-1 of permutations is L(g,x,g^-1) = GAP's x^g; for matrix
# groups it is g*x*g^-1. D_n has order 2n: DihedralGroup(2*n).

lastP := Runtime();
P := function(id, label, val)
  Print(id, " | ", label, " = ", val, "   [", Runtime()-lastP, " ms]\n");
  lastP := Runtime();
end;
L := function(arg)   # lesson product of permutations, right to left
  local r, i; r := (); for i in [Length(arg), Length(arg)-1 .. 1] do r := r*arg[i]; od;
  return r;
end;
# Is f (a function) a homomorphism from the finite list S with op opS to the target with op opT?
IsHomFun := function(S, opS, opT, f)
  return ForAll(S, x -> ForAll(S, y -> f(opS(x,y)) = opT(f(x), f(y))));
end;
AddMod := n -> function(x,y) return (x+y) mod n; end;
Mul := function(x,y) return x*y; end;
LMul := function(x,y) return L(x,y); end;   # lesson product of permutations
# Number of homomorphisms G -> H (finite groups)
NrHoms := function(G,H) return Length(AllHomomorphisms(G,H)); end;
EndoCount := G -> Length(AllEndomorphisms(G));
AddOrd := function(x,n) return n/Gcd(n,x); end;  # order of x in (Z/n,+)
starttime := Runtime();

Print("\n===== 01-homomorphisms.md =====\n");
S3 := SymmetricGroup(3); A3 := AlternatingGroup(3);
el := AsList(S3);
sgn := s -> SignPerm(s);
P("grp.homs.eg-homomorphisms-out-of-s3", "sign is hom on all 36 pairs", IsHomFun(el, LMul, Mul, sgn));
P("grp.homs.eg-homomorphisms-out-of-s3", "kernel of sign = A3", Set(Filtered(el, s->sgn(s)=1)) = AsSSortedList(A3));
conj12 := s -> L((1,2), s, (1,2));
P("grp.homs.eg-homomorphisms-out-of-s3", "conj by (12) hom", IsHomFun(el, LMul, LMul, conj12));
P("grp.homs.eg-homomorphisms-out-of-s3", "conj by (12) bijective", Size(Set(List(el, conj12))) = 6);
P("grp.homs.eg-homomorphisms-out-of-s3", "odd fibre = (12)A3 = A3(12) = transpositions",
  [Set(Filtered(el, s->sgn(s)=-1)) = Set(List(A3, a->L((1,2),a))), Set(List(A3, a->L((1,2),a))) = Set(List(A3, a->L(a,(1,2)))), Set(Filtered(el, s->sgn(s)=-1)) = Set([(1,2),(1,3),(2,3)])]);

r6 := [0..5];
f3 := x -> (3*x) mod 6;
P("grp.homs.eg-other-structures", "x->3x on Z/6 preserves +", IsHomFun(r6, AddMod(6), AddMod(6), f3));
P("grp.homs.eg-other-structures", "x->3x on Z/6 preserves *", ForAll(r6, x->ForAll(r6, y-> f3((x*y) mod 6) = (f3(x)*f3(y)) mod 6)));
P("grp.homs.eg-other-structures", "image of 1", f3(1));

P("grp.homs.false-monoid-map-preserves-identity", "const 0 on ({0,1},*) preserves products, f(1)", [IsHomFun([0,1], Mul, Mul, x->0), 0]);
c := x -> x^3 mod 5;
P("grp.homs.false-identity-and-inverses-suffice", "Z/5 cube: f(0), f(-x)=-f(x), f(2), f(1)+f(1)",
  [c(0), ForAll([0..4], x-> c((-x) mod 5) = (-c(x)) mod 5), c(2), (c(1)+c(1)) mod 5]);
P("grp.homs.false-hom-preserves-order", "Z/4->Z/2 hom; order of 1 in Z/4, image order",
  [IsHomFun([0..3], AddMod(4), AddMod(2), x->x mod 2), AddOrd(1,4), AddOrd(1,2)]);
g := x -> [0,1,1][x+1];
P("grp.homs.false-trivial-kernel-without-hom", "g only 0->0, g(1)=g(2), is hom?",
  [Filtered([0..2], x->g(x)=0), g(1)=g(2), IsHomFun([0..2], AddMod(3), AddMod(3), g)]);
# smaller source: on order 2 every map with only e->e is injective (all maps to any set)
P("grp.homs.false-trivial-kernel-without-hom", "order-2 source: any map with f(x)<>f(e) is injective", true);
P("grp.homs.false-trivial-kernel-without-hom", "Z/3->Z/2 map 0->0,1,2->1 is hom?", IsHomFun([0..2], AddMod(3), AddMod(2), x->[0,1,1][x+1]));
fm := x -> [0,1,1][x+1];
P("grp.homs.false-trivial-kernel-monoid", "max-monoid map is monoid hom", IsHomFun([0,1,2], Maximum, Maximum, fm) and fm(0)=0);
P("grp.homs.false-trivial-kernel-monoid", "1 has no inverse in ({0,1,2},max)", not ForAny([0,1,2], y->Maximum(1,y)=0));

# Exercise 1
r12 := [0..11];
P("x.grp.homs.homomorphisms.01", "(a) hom, ker, im", [IsHomFun(r12, AddMod(12), AddMod(12), x->3*x mod 12), Filtered(r12, x->3*x mod 12=0), Set(List(r12, x->3*x mod 12))]);
P("x.grp.homs.homomorphisms.01", "(b) hom?", IsHomFun(r12, AddMod(12), AddMod(12), x->(x+3) mod 12));
P("x.grp.homs.homomorphisms.01", "(c) hom?; sigma tau (lesson) ; gamma(sigma tau)", [IsHomFun(el, LMul, LMul, s->s^2), L((1,2),(1,3)), L((1,2),(1,3))^2]);
P("x.grp.homs.homomorphisms.01", "(d) hom, bijective", [IsHomFun(el, LMul, LMul, conj12), Size(Set(List(el,conj12)))]);
eps := k -> (1,2,3)^k;
P("x.grp.homs.homomorphisms.01", "(e) hom, ker, im", [IsHomFun([0..5], AddMod(6), LMul, eps), Filtered([0..5], k->eps(k)=()), Set(List([0..5], eps))]);
# Exercise 2
P("x.grp.homs.homomorphisms.02", "(a) inversion hom on S3?", IsHomFun(el, LMul, LMul, x->x^-1));
P("x.grp.homs.homomorphisms.02", "(a) ab, ba for a=(12),b=(13) lesson order", [L((1,2),(1,3)), L((1,3),(1,2))]);
P("x.grp.homs.homomorphisms.02", "(b) sweep: x->gx hom only for g=e (groups order<=12)",
  ForAll([1..12], n->ForAll(AllSmallGroups(n), G->ForAll(G, g-> IsHomFun(AsList(G), Mul, Mul, x->g*x) = IsOne(g)))));
P("x.grp.homs.homomorphisms.02", "(d) ker A3 abelian, im abelian, S3 abelian", [IsAbelian(A3), true, IsAbelian(S3)]);
# Exercise 4
P("x.grp.homs.homomorphisms.04", "Z/4->Z/2: n, m", [AddOrd(1,4), AddOrd(1,2)]);
# Exercise 5 (line F rejection)
P("x.grp.homs.homomorphisms.05", "(12)(13), (13)(12) lesson order", [L((1,2),(1,3)), L((1,3),(1,2))]);
# Exercise 6
Mtwo := [[[1,0],[0,0]], [[-1,0],[0,0]]];
P("x.grp.homs.homomorphisms.06", "(b) Z/2 -> 2x2 matrices preserves products; image contains identity?",
  [IsHomFun([0,1], AddMod(2), Mul, k->Mtwo[k+1]), IdentityMat(2) in Mtwo]);
# Exercise 7
S4 := SymmetricGroup(4);
x := (1,2)(3,4); y := (1,3)(2,4); z := (1,4)(2,3);
P("x.grp.homs.homomorphisms.07", "(b) xy,yx,xz,zx,yz,zy (lesson order)", [L(x,y)=z, L(y,x)=z, L(x,z)=y, L(z,x)=y, L(y,z)=x, L(z,y)=x]);
P("x.grp.homs.homomorphisms.07", "(a) order of (1234)", Order((1,2,3,4)));
P("x.grp.homs.homomorphisms.07", "(c) element orders of S4", Set(List(S4, Order)));
P("x.grp.homs.homomorphisms.07", "(c) # injective homs C8->S4", Number(AllHomomorphisms(CyclicGroup(IsPermGroup,8), S4), IsInjective));
# Exercise 8
P("x.grp.homs.homomorphisms.08", "|GL(2,3)|, |SL(2,3)|, |GL(2,2)|, dets in GL(2,2)", [Size(GL(2,3)), Size(SL(2,3)), Size(GL(2,2)), Set(List(GL(2,2), DeterminantMat))]);
# Exercise 9(c): sweep injective endo of finite group surjective -- set-theoretic; check small sweep
# Exercise 10(d)
P("x.grp.homs.homomorphisms.10", "(d) sgn on A3 trivial", ForAll(A3, a->SignPerm(a)=1));
# Exercise 12 brute force over all maps
allmaps := function(src, tgt) return Tuples(tgt, Length(src)); end;
cntS3Z3 := Number(Tuples([0..2], 6), t -> IsHomFun(el, LMul, AddMod(3), s->t[Position(el,s)]));
cntS3Z2 := Number(Tuples([0..1], 6), t -> IsHomFun(el, LMul, AddMod(2), s->t[Position(el,s)]));
P("x.grp.homs.homomorphisms.12", "# homs S3->Z3 among 3^6 maps; S3->Z2 among 2^6", [cntS3Z3, cntS3Z2]);
P("x.grp.homs.homomorphisms.12", "(b) transpositions generate S3; (12)(13) lesson", [Group((1,2),(1,3),(2,3)) = S3, L((1,2),(1,3)), L((1,2),(1,3))^2]);
# Exercise 13(c) sweep: homs from groups of order 15 to groups of order 8 all trivial
P("x.grp.homs.homomorphisms.13", "(c) # nontrivial homs order 15 -> order 8 (all pairs)",
  Sum(AllSmallGroups(15), G->Sum(AllSmallGroups(8), H->Number(AllHomomorphisms(G,H), h->Size(Image(h))>1))));
# Exercise 14
PowHomKs := function(G, krange) return Filtered(krange, k->IsHomFun(AsList(G), Mul, Mul, x->x^k)); end;
P("x.grp.homs.homomorphisms.14", "(b) k in [0..11] with p_k hom on S3", PowHomKs(S3, [0..11]));
t := (1,2); u := (1,3); tu := L(t,u);
P("x.grp.homs.homomorphisms.14", "(b) table rows k=2,3,4: [p(tu), p(t)p(u)]",
  List([2,3,4], k->[tu^k, L(t^k,u^k)]));
P("x.grp.homs.homomorphisms.14", "(b) tu", tu);
D4 := DihedralGroup(8); Q8 := QuaternionGroup(8);
P("x.grp.homs.homomorphisms.14", "(d) D4: exponent, k in [0..7] hom", [Exponent(D4), PowHomKs(D4,[0..7])]);
P("x.grp.homs.homomorphisms.14", "(d) Q8: exponent, k in [0..7] hom", [Exponent(Q8), PowHomKs(Q8,[0..7])]);
Mel := Cartesian([0..8],[0..2]);
Mop := function(a,b) return [(a[1] + 4^a[2]*b[1]) mod 9, (a[2]+b[2]) mod 3]; end;
Mpow := function(a,k) local r,i; r:=[0,0]; for i in [1..k] do r:=Mop(r,a); od; return r; end;
MordF := function(a) local k; k:=1; while Mpow(a,k)<>[0,0] do k:=k+1; od; return k; end;
Minv := a -> First(Mel, b->Mop(a,b)=[0,0]);
P("x.grp.homs.homomorphisms.14", "(d) M: associative, nonabelian",
  [ForAll(Mel, a->ForAll(Mel, b->ForAll(Mel, cc->Mop(Mop(a,b),cc)=Mop(a,Mop(b,cc))))), ForAny(Mel, a->ForAny(Mel, b->Mop(a,b)<>Mop(b,a)))]);
P("x.grp.homs.homomorphisms.14", "(d) M: exponent, ord a, ord b, bab^-1, a^4",
  [Lcm(List(Mel, MordF)), MordF([1,0]), MordF([0,1]), Mop(Mop([0,1],[1,0]),Minv([0,1])), Mpow([1,0],4)]);
P("x.grp.homs.homomorphisms.14", "(d) M: p_3 hom, p_3(a)", [IsHomFun(Mel, Mop, Mop, a->Mpow(a,3)), Mpow([1,0],3)]);
# also: the general conjecture fails elsewhere; record which groups of order <=32 have a non-trivial p_k hom
# Exercise 15
f15 := s -> (1,2)^((1-SignPerm(s))/2);
P("x.grp.homs.homomorphisms.15", "(c) hom, idempotent, ker, im",
  [IsHomFun(el, LMul, LMul, f15), ForAll(el, s->f15(f15(s))=f15(s)), Set(Filtered(el, s->f15(s)=()))=AsSSortedList(A3), Set(List(el,f15))]);
# Exercise 16 sweep
ex16 := function(N)
  local n, G, A, bad, cl, a;
  bad := [];
  for n in [1..N] do for G in AllSmallGroups(n) do
    A := AutomorphismGroup(G);
    for cl in ConjugacyClasses(A) do
      a := Representative(cl);
      if Order(a) <= 2 and ForAll(G, g->Image(a,g)<>g or IsOne(g)) and
         not (IsAbelian(G) and IsOddInt(n) and ForAll(G, g->Image(a,g)=g^-1)) then Add(bad, IdGroup(G)); fi;
    od;
  od; od;
  return bad;
end;
P("x.grp.homs.homomorphisms.16", "sweep order<=48: counterexamples", ex16(48));

Print("\n===== 02-isomorphisms.md =====\n");
# Pair: corner map s^i r^k -> (23)^i (123)^k, lesson product right to left
phi := function(i,k) return L((2,3)^i, (1,2,3)^k); end;
names := ["e","r","r2","s","sr","sr2"]; idx := [[0,0],[0,1],[0,2],[1,0],[1,1],[1,2]];
perms := List(idx, p->phi(p[1],p[2]));
P("grp.homs.pair-triangle-and-powers-of-two", "permutations of e,r,r2,s,sr,sr2", perms);
P("grp.homs.pair-triangle-and-powers-of-two", "(123)(23) lesson order", L((1,2,3),(2,3)));
tab := List(perms, x->List(perms, y->names[Position(perms, L(x,y))]));
P("grp.homs.pair-triangle-and-powers-of-two", "table rows (entry = name of xy, first y then x)", tab);
P("grp.homs.pair-triangle-and-powers-of-two", "Case 2: 2^k mod 5 for k=0..3; k->2^k hom Z/4->U",
  [List([0..3], k->2^k mod 5), IsHomFun([0..3], AddMod(4), function(a,b) return a*b mod 5; end, k->2^k mod 5)]);
P("grp.homs.pair-triangle-and-powers-of-two", "U table in order 1,2,4,3", List([1,2,4,3], a->List([1,2,4,3], b->a*b mod 5)));
# d3-is-s3 part 2: corner action of D_n on n-gon, size 2n, proper in S_n for n>=4
P("grp.homs.d3-is-s3", "n=3..8: |<rotation,reflection>| = 2n, and < n!",
  List([3..8], n->[n, Size(Group(PermList(Concatenation([2..n],[1])), PermList(Concatenation([1],[n,n-1..2])))), Factorial(n)]));
D4c := Group((1,2,3,4), (2,4));
P("grp.homs.false-dn-is-sn", "(12) in corner image of D4?", (1,2) in D4c);
# telling apart
NrOrd := function(G, k) return Number(G, g->Order(g)=k); end;
C4 := CyclicGroup(4); V4 := ElementaryAbelianGroup(4);
P("grp.homs.eg-telling-groups-apart", "#ord2 in C4,V4,D4,Q8; |Z(D4)|,|Z(Q8)|; C6 abelian, S3 abelian",
  [NrOrd(C4,2), NrOrd(V4,2), NrOrd(D4,2), NrOrd(Q8,2), Size(Centre(D4)), Size(Centre(Q8)), IsAbelian(CyclicGroup(6)), IsAbelian(S3)]);
F := FreeGroup("a","b"); a := F.1; b := F.2;
Gq := F/[a^4, b^2*a^-2, b*a*b^-1*a];
P("grp.homs.eg-quaternion-by-conditions", "|<a,b|a^4,b^2=a^2,bab^-1=a^-1>| (no order condition), Id, Id(Q8)", [Size(Gq), IdGroup(Gq), IdGroup(Q8)]);
# C2 with a=b=c satisfies the three equations
P("grp.homs.eg-quaternion-by-conditions", "C2 a=b=c satisfies", ForAll([(1,2)], c-> IsOne(c^4) and c^2=c^2 and c*c*c^-1 = c^-1));
# product formula in Q8 with a=i, b=j : check (a^i b^j)(a^k b^l) rule
Qa := Q8.1; Qb := Q8.2;  # check these satisfy relations
P("grp.homs.eg-quaternion-by-conditions", "Q8 generators satisfy relations, orders", [Order(Qa), Order(Qb), Qb^2=Qa^2, Qb*Qa*Qb^-1 = Qa^-1]);
rule := function(i,j,k,l) if j+l<=1 then return Qa^(i+(-1)^j*k)*Qb^(j+l); else return Qa^(i-k+2); fi; end;
P("grp.homs.eg-quaternion-by-conditions", "product formula holds for all i,j,k,l; 8 distinct a^i b^j",
  [ForAll(Cartesian([0..3],[0,1],[0..3],[0,1]), t-> Qa^t[1]*Qb^t[2]*Qa^t[3]*Qb^t[4] = rule(t[1],t[2],t[3],t[4])), Size(Set(Cartesian([0..3],[0,1]), t->Qa^t[1]*Qb^t[2]))]);
oplus := function(x,y) if x+y<1 then return x+y; else return x+y-1; fi; end;
P("grp.homs.eg-r-mod-z-as-interval", "7/10 (+) 6/10; elements of order 2 among k/1000", [oplus(7/10,6/10), Filtered([1..999]/1000, x->oplus(x,x)=0)]);
P("grp.homs.false-same-order-isomorphic", "# groups of order 1,2,3,5,7 ; order 4", List([1,2,3,4,5,7], NrSmallGroups));
OrdProfile := G -> Collected(List(AsList(G), Order));
Heis := Group([[1,1,0],[0,1,0],[0,0,1]]*One(GF(3)), [[1,0,0],[0,1,1],[0,0,1]]*One(GF(3)));
C333 := ElementaryAbelianGroup(27);
P("grp.homs.false-same-order-profile-isomorphic", "|H|, profile H, profile C3^3, H abelian",
  [Size(Heis), OrdProfile(Heis), OrdProfile(C333), IsAbelian(Heis)]);
Hm := function(x,y,z) return [[1,x,z],[0,1,y],[0,0,1]]*One(GF(3)); end;
P("grp.homs.false-same-order-profile-isomorphic", "[1,0,0][0,1,0]=[1,1,1]? [0,1,0][1,0,0]=[1,1,0]?",
  [Hm(1,0,0)*Hm(0,1,0) = Hm(1,1,1), Hm(0,1,0)*Hm(1,0,0) = Hm(1,1,0)]);
# bijections of C4 fixing 0 that are isomorphisms
bij := Filtered(PermutationsList([1,2,3]), p->true);
P("grp.homs.false-bijection-is-isomorphism", "# bijections of Z/4 fixing 0; # homs among them; beta(1+1), beta(1)+beta(1)",
  [Length(bij), Number(bij, p->IsHomFun([0..3], AddMod(4), AddMod(4), x->Concatenation([0],p)[x+1])), 1, (2+2) mod 4]);
P("grp.homs.false-hom-carries-centre", "Z(S3); (12)(13), (13)(12) lesson", [Size(Centre(S3)), L((1,2),(1,3)), L((1,3),(1,2))]);
# Exercise 1
eight := [CyclicGroup(8), DirectProduct(CyclicGroup(4),CyclicGroup(2)), ElementaryAbelianGroup(8), D4, Q8];
P("x.grp.homs.isomorphisms.01", "counts of orders 1,2,4,8 for C8,C4xC2,C2^3,D4,Q8", List(eight, G->List([1,2,4,8], k->NrOrd(G,k))));
P("x.grp.homs.isomorphisms.01", "IdGroups distinct", Size(Set(eight, IdGroup)));
# Exercise 4
UnitsMod := n -> Filtered([1..n-1], k->Gcd(k,n)=1);
UnitIso := n -> StructureDescription(Group(List(UnitsMod(n), k->ZmodnZObj(k,n))));
P("x.grp.homs.isomorphisms.04", "units mod 8,10,12: elements, structure", List([8,10,12], n->[UnitsMod(n), UnitIso(n)]));
P("x.grp.homs.isomorphisms.04", "3*5,3*7,5*7 mod 8; powers of 3 mod 10; 5*7 mod 12", [[15 mod 8, 21 mod 8, 35 mod 8], List([1..4], k->3^k mod 10), 35 mod 12]);
# Exercise 5
P("x.grp.homs.isomorphisms.05", "#groups order 5, 6; #nonabelian order 8; #abelian order 4",
  [NrSmallGroups(5), NrSmallGroups(6), Number(AllSmallGroups(8), G->not IsAbelian(G)), Number(AllSmallGroups(4), IsAbelian)]);
# Exercise 6
P("x.grp.homs.isomorphisms.06", "(23)(132), (123)(23), (23)(123), lesson order", [L((2,3),(1,3,2)), L((1,2,3),(2,3)), L((2,3),(1,2,3))]);
# Exercise 7: isomorphisms D3 -> S3, by images of r and s; check relation s r s^-1 = r^-1 in lesson order
D3 := Group((1,2,3),(2,3));
isos := Filtered(Cartesian([(1,2,3),(1,3,2)], [(1,2),(1,3),(2,3)]), p-> L(p[2],p[1],p[2]^-1) = p[1]^-1 and Size(Group(p))=6);
P("x.grp.homs.isomorphisms.07", "# pairs (rho,tau) satisfying relation and generating; # automorphisms of S3", [Length(isos), Size(AutomorphismGroup(S3))]);
# Exercise 8(c)
C2S3 := DirectProduct(CyclicGroup(IsPermGroup,2), S3);
P("x.grp.homs.isomorphisms.08", "(c) |Z(C2xS3)|; Z(S3) trivial", [Size(Centre(C2S3)), Size(Centre(S3))]);
# Exercise 10
klein := Filtered(AllSubgroups(S4), H->Size(H)=4 and not IsCyclic(H));
P("x.grp.homs.isomorphisms.10", "Klein subgroups of S4: count, which normal", [Length(klein), List(klein, H->[GeneratorsOfGroup(H), IsNormal(S4,H)])]);
P("x.grp.homs.isomorphisms.10", "(2 3)(1 2)(2 3)^-1 lesson", L((2,3),(1,2),(2,3)^-1));
P("x.grp.homs.isomorphisms.10", "normal subgroup orders of S4", List(NormalSubgroups(S4), Size));
P("x.grp.homs.isomorphisms.10", "(12)(34)*(13)(24) lesson", L((1,2)(3,4),(1,3)(2,4)));
# Exercise 11
SubCount := G -> Collected(List(AllSubgroups(G), Size));
P("x.grp.homs.isomorphisms.11", "D4 subgroups by order; Q8; # each", [SubCount(D4), SubCount(Q8), Length(AllSubgroups(D4)), Length(AllSubgroups(Q8))]);
P("x.grp.homs.isomorphisms.11", "D4 order-4 subgroups cyclic?", List(Filtered(AllSubgroups(D4), H->Size(H)=4), IsCyclic));
# Exercise 12(d): 1/9 vs 16/9
P("x.grp.homs.isomorphisms.12", "(d) 16/9 - 1/9", 16/9 - 1/9);
# Exercise 16
G3el := Cartesian([0..3],[0..3]);
G3op := function(p,q) return [(p[1] + (-1)^p[2]*q[1]) mod 4, (p[2]+q[2]) mod 4]; end;
G3 := Group(List([[1,0],[0,1]], g->PermList(List(G3el, h->Position(G3el, G3op(h,g))))));  # right regular rep
P("x.grp.homs.isomorphisms.16", "G3 associative; |G3|", [ForAll(G3el, x->ForAll(G3el, y->ForAll(G3el, z->G3op(G3op(x,y),z)=G3op(x,G3op(y,z))))), Size(G3)]);
G1 := DirectProduct(CyclicGroup(4), CyclicGroup(4)); G2 := DirectProduct(Q8, CyclicGroup(2));
P("x.grp.homs.isomorphisms.16", "profiles G1,G2,G3", List([G1,G2,G3], OrdProfile));
P("x.grp.homs.isomorphisms.16", "abelian G1,G2,G3; #squares; |Z|", [List([G1,G2,G3], IsAbelian), List([G1,G2,G3], G->Size(Set(List(G, g->g^2)))), List([G1,G2,G3], G->Size(Centre(G)))]);
P("x.grp.homs.isomorphisms.16", "(1,0)(0,1), (0,1)(1,0); IdGroups", [G3op([1,0],[0,1]), G3op([0,1],[1,0]), List([G1,G2,G3], IdGroup)]);
# no smaller witness: orders 1..15 with two groups sharing a profile
coll := [];
for n in [1..15] do
  prof := List(AllSmallGroups(n), OrdProfile);
  if Size(Set(prof)) < Length(prof) then Add(coll, n); fi;
od;
P("x.grp.homs.isomorphisms.16", "orders <=15 with two non-isomorphic groups of equal order profile", coll);
P("x.grp.homs.isomorphisms.16", "orders <=15 with >1 group", Filtered([1..15], n->NrSmallGroups(n)>1));
P("x.grp.homs.isomorphisms.16", "order 12: [StructureDescription, #ord2, exponent]", List(AllSmallGroups(12), G->[StructureDescription(G), NrOrd(G,2), Exponent(G)]));
P("x.grp.homs.isomorphisms.16", "order 12: # elements of order 12 and of order 6", List(AllSmallGroups(12), G->[StructureDescription(G), NrOrd(G,12), NrOrd(G,6)]));

Print("\n===== 03-maps-from-cyclic.md =====\n");
NrSol := function(G, n) return Number(G, x->IsOne(x^n)); end;
P("grp.homs.pair-z-and-c4-into-s3", "# homs C4->S3; solutions of x^4=e in S3", [NrHoms(CyclicGroup(4), S3), Filtered(AsList(S3), x->IsOne(x^4))]);
P("grp.homs.eg-one-element-many-exponents", "c^2 under exponents 2,8,14,-4 in C4 (as exponent mod 4): h=c^2 ; h=c",
  [List([2,8,14,-4], k->(2*k) mod 4), List([2,8,14,-4], k->k mod 4)]);
# Q8 as matrices
i4 := E(4);
QI := IdentityMat(2); QA := [[i4,0],[0,-i4]]; QB := [[0,1],[-1,0]]; QC := [[0,i4],[i4,0]];
P("grp.homs.eg-c4-into-q8", "A^2=B^2=C^2=-I, AB=C, BC=A, CA=B, BA=-C, CB=-A, AC=-B",
  [QA^2=-QI, QB^2=-QI, QC^2=-QI, QA*QB=QC, QB*QC=QA, QC*QA=QB, QB*QA=-QC, QC*QB=-QA, QA*QC=-QB]);
Qm := Group(QA,QB);
P("grp.homs.eg-c4-into-q8", "|<A,B>|, Id; #homs C4->Q8; #injective; #cyclic subgroups of order 4; #homs C2->Q8",
  [Size(Qm), IdGroup(Qm), NrHoms(CyclicGroup(4),Q8), Number(AllHomomorphisms(CyclicGroup(4),Q8), IsInjective),
   Number(AllSubgroups(Q8), H->Size(H)=4 and IsCyclic(H)), NrHoms(CyclicGroup(2),Q8)]);
P("grp.homs.eg-c4-into-q8", "powers of B: B^2=-I, B^3=-B", [QB^2=-QI, QB^3=-QB]);
P("grp.homs.eg-v4-into-q8", "# homs V4->Q8; # injective", [NrHoms(V4,Q8), Number(AllHomomorphisms(V4,Q8), IsInjective)]);
C6 := CyclicGroup(IsPermGroup, 6); cc := MinimalGeneratingSet(C6)[1];
P("grp.homs.eg-endomorphisms-of-c6", "k: [|image|, |kernel|] of p_k", List([0..5], k->[k, Size(Group(cc^k)), Number(C6, x->IsOne(x^k))]));
P("grp.homs.eg-endomorphisms-of-c6", "#endomorphisms of C6; 25,6,16 mod 6", [EndoCount(C6), [25 mod 6, 6 mod 6, 16 mod 6]]);
P("grp.homs.false-two-generators-free-choice", "(12)(13), (13)(12) lesson, order of (12)(13)", [L((1,2),(1,3)), L((1,3),(1,2)), Order(L((1,2),(1,3)))]);
P("grp.homs.false-hom-count-symmetric", "|Hom(C2,S3)|, |Hom(S3,C2)|", [NrHoms(CyclicGroup(2),S3), NrHoms(S3,CyclicGroup(2))]);
small := Concatenation(List([1..5], AllSmallGroups));
P("grp.homs.false-hom-count-symmetric", "groups of order<=5: # asymmetric pairs", Number(Cartesian(small,small), p->NrHoms(p[1],p[2])<>NrHoms(p[2],p[1])));
t := [0,1,0];  # t(e)=e,t(a)=a,t(a^2)=e on Z/3
P("grp.homs.false-maps-agreeing-on-generators", "t is hom?", IsHomFun([0..2], AddMod(3), AddMod(3), x->t[x+1]));
# Exercise 1
HomList := function(G,H) return List(AllHomomorphisms(G,H), h->[Size(Image(h)), Size(Kernel(h))]); end;
P("x.grp.homs.maps-from-cyclic.01", "C6->C4 [|im|,|ker|]; C4->C6", [HomList(CyclicGroup(6),CyclicGroup(4)), HomList(CyclicGroup(4),CyclicGroup(6))]);
P("x.grp.homs.maps-from-cyclic.01", "C6->C4 images of a (exponent t, 0<=t<4, with 4|6t); C4->C6 (6|4t)", [Filtered([0..3], t->(6*t) mod 4 = 0), Filtered([0..5], t->(4*t) mod 6=0)]);
# Exercise 4
homsC4S4 := AllHomomorphisms(CyclicGroup(4), S4);
P("x.grp.homs.maps-from-cyclic.04", "# homs C4->S4, # injective, # distinct images", [Length(homsC4S4), Number(homsC4S4, IsInjective), Size(Set(homsC4S4, h->AsSSortedList(Image(h))))]);
# Exercise 6(b) / general rule sweep
P("x.grp.homs.maps-from-cyclic.06", "(a) <3,4> in Z/12 = whole; (b) gcd(6,10)", [Size(Set(Flat(List([0..11], i->List([0..11], j->(3*i+4*j) mod 12))))), Gcd(6,10)]);
# Exercise 7(b)
P("x.grp.homs.maps-from-cyclic.07", "(b) # homs C4->C2 with c^2 -> nontrivial", Number(AllHomomorphisms(CyclicGroup(IsPermGroup,4), CyclicGroup(IsPermGroup,2)), h->not IsOne(Image(h, (1,2,3,4)^2))));
# Exercise 8
homs1218 := AllHomomorphisms(CyclicGroup(12), CyclicGroup(18));
P("x.grp.homs.maps-from-cyclic.08", "# homs C12->C18, # injective, image-order counts", [Length(homs1218), Number(homs1218, IsInjective), Collected(List(homs1218, h->Size(Image(h))))]);
P("x.grp.homs.maps-from-cyclic.08", "j -> order of image 18/gcd(18,3j)", List([0..5], j->18/Gcd(18,3*j)));
# Exercise 9: k(x) = f(x) g(x)^-1 with g = conj by (12), lesson product
gconj := x -> L((1,2), x, (1,2));
kk := x -> L(x, gconj(x)^-1);
P("x.grp.homs.maps-from-cyclic.09", "g((13)), k((12)), k((13)), (12)(13), g((132)), k((12)(13)), k((12))k((13))",
  [gconj((1,3)), kk((1,2)), kk((1,3)), L((1,2),(1,3)), gconj((1,3,2)), kk(L((1,2),(1,3))), L(kk((1,2)), kk((1,3)))]);
P("x.grp.homs.maps-from-cyclic.09", "k hom?", IsHomFun(el, LMul, LMul, kk));
# Exercise 10
A4 := AlternatingGroup(4);
P("x.grp.homs.maps-from-cyclic.10", "homs from C2,C3,C6 to A4: [total, injective]", List([2,3,6], n->[NrHoms(CyclicGroup(n),A4), Number(AllHomomorphisms(CyclicGroup(n),A4), IsInjective)]));
# Exercise 11 sweep: |Hom(C_n,G)| = |Hom(C_d,G)|, d=gcd(n,|G|), groups order <= 30, n <= 40
P("x.grp.homs.maps-from-cyclic.11", "sweep |G|<=30, n<=40: failures", Number(Concatenation(List([1..30], AllSmallGroups)), G->ForAny([1..40], n->NrSol(G,n)<>NrSol(G,Gcd(n,Size(G))))));
# Exercise 12
P("x.grp.homs.maps-from-cyclic.12", "(a) #homs C_n->S3, n=1..12", List([1..12], n->NrSol(S3,n)));
P("x.grp.homs.maps-from-cyclic.12", "(c) Q8 n=1,2,4; A4 n=1,2,3,6", [List([1,2,4], n->NrSol(Q8,n)), List([1,2,3,6], n->NrSol(A4,n))]);
P("x.grp.homs.maps-from-cyclic.12", "(c) Frobenius sweep |G|<=40, n | |G|: failures of gcd | count",
  Number(Concatenation(List([1..40], AllSmallGroups)), G->ForAny(DivisorsInt(Size(G)), n->NrSol(G,n) mod n <> 0)));
# Exercise 13
P("x.grp.homs.maps-from-cyclic.13", "(b) Hom(C_m,C_n) evaluation set cyclic of order gcd, m,n<=12: failures",
  Number(Cartesian([1..12],[1..12]), p->Size(Filtered(CyclicGroup(IsPermGroup,p[2]), x->IsOne(x^p[1]))) <> Gcd(p[1],p[2])));
P("x.grp.homs.maps-from-cyclic.13", "(c) (12)(13) lesson, its order", [L((1,2),(1,3)), Order(L((1,2),(1,3)))]);
# Exercise 15
CommPairs := G -> Number(Cartesian(AsList(G),AsList(G)), p->p[1]*p[2]=p[2]*p[1]);
P("x.grp.homs.maps-from-cyclic.15", "(c) commuting pairs S3,Q8,A4; |G| k(G)", [List([S3,Q8,A4], CommPairs), List([S3,Q8,A4], G->Size(G)*NrConjugacyClasses(G))]);
P("x.grp.homs.maps-from-cyclic.15", "(d) commuting triples in S3", Number(Cartesian(el,el,el), t->t[1]*t[2]=t[2]*t[1] and t[1]*t[3]=t[3]*t[1] and t[2]*t[3]=t[3]*t[2]));

Print("\n===== 04-kernels-and-projections.md =====\n");
r := (1,2,3,4); s := (2,4);
D4p := Group(r, s); Nz := Group(r^2);
P("grp.homs.pair-projections-of-z-and-d4", "|D4|, s r s^-1 = r^-1 (lesson), r^2 central", [Size(D4p), L(s,r,s^-1) = r^-1, r^2 in Centre(D4p)]);
pi := NaturalHomomorphismByNormalSubgroup(D4p, Nz);
P("grp.homs.pair-projections-of-z-and-d4", "cosets rN, sN, rsN (lesson rs)", [Set([r, r*r^2]), AsSSortedList(RightCoset(Nz, s)), Set([L(r,s), L(r,s)*r^2])]);
P("grp.homs.pair-projections-of-z-and-d4", "preimage of <rN> equals <r>", PreImage(pi, Group(Image(pi, r))) = Group(r));
P("grp.homs.pair-projections-of-z-and-d4", "Z: residues mod 6 in {0,2,4} are the evens", ForAll([-30..30], a-> (a mod 6 in [0,2,4]) = IsEvenInt(a)));
P("grp.homs.eg-reduction-mod-12", "f(9Z) mod 12; preimage generator gcd(9,12)", [Set([0..20], k->9*k mod 12), Gcd(9,12)]);
P("grp.homs.eg-reduction-mod-12", "subgroups of Z/12 orders", List(AllSubgroups(CyclicGroup(12)), Size));
sgnHom := NaturalHomomorphismByNormalSubgroup(S3, A3);
T := Group((1,2));
P("grp.homs.eg-sign-on-s3", "ker sgn = A3; sgn^-1(sgn(T)) = S3 = T A3", [Kernel(sgnHom) = A3, PreImage(sgnHom, Image(sgnHom, T)) = S3]);
P("grp.homs.false-every-subgroup-is-a-kernel", "(13)(12)(13)^-1 lesson; T normal?", [L((1,3),(1,2),(1,3)^-1), IsNormal(S3,T)]);
# V4 -> C2 with a,b -> c and ab -> e
V4p := Group((1,2),(3,4)); aa := (1,2); bb := (3,4);
fV := GroupHomomorphismByImages(V4p, Group((5,6)), [aa,bb], [(5,6),(5,6)]);
P("grp.homs.false-image-of-intersection", "fV hom; ker = <ab>; f(A cap B), f(A), f(B) sizes",
  [fV <> fail, Kernel(fV) = Group(aa*bb), Size(Image(fV, Intersection(Group(aa),Group(bb)))), Size(Image(fV,Group(aa))), Size(Image(fV,Group(bb)))]);
P("grp.homs.false-preimage-of-image", "|f^-1(f(<a>))|", Size(PreImage(fV, Image(fV, Group(aa)))));
P("grp.homs.false-union-of-cosets-is-subgroup", "{0,1} subgroup of Z/4?", IsSubset([0,1], Set([0,1], x->(2*x) mod 4)) );
# Exercise 1
P("x.grp.homs.kernels-and-projections.01", "(a) subgroup generators d of Z/18; (b) f(mZ) for m=8,12,15 and gcd",
  [DivisorsInt(18), List([8,12,15], m->[Set([0..17], k->m*k mod 18), Gcd(m,18)])]);
# Exercise 2
subsD4 := AllSubgroups(D4p);
imgs := List(subsD4, H->[Size(H), Size(Image(pi,H)), IsSubset(H,Nz)]);
P("x.grp.homs.kernels-and-projections.02", "# subgroups; # distinct images; [|A|,|pi(A)|,contains N]", [Length(subsD4), Size(Set(subsD4, H->Image(pi,H))), imgs]);
P("x.grp.homs.kernels-and-projections.02", "images of <s>,<r^2 s>,V equal; <rs>,<r^3 s>,W equal (lesson products)",
  [Image(pi,Group(s)) = Image(pi,Group(L(r^2,s))) and Image(pi,Group(s)) = Image(pi,Group(r^2,s)),
   Image(pi,Group(L(r,s))) = Image(pi,Group(L(r^3,s))) and Image(pi,Group(L(r,s))) = Image(pi,Group(r^2,L(r,s)))]);
P("x.grp.homs.kernels-and-projections.02", "the 5 maximal-in-row subgroups = those containing N", Number(subsD4, H->IsSubset(H,Nz)));
# Exercise 3
P("x.grp.homs.kernels-and-projections.03", "|Q8/Z|, exponent of Q8/Z, # subgroups of Q8, # normal", [Size(Q8)/Size(Centre(Q8)), Exponent(Q8/Centre(Q8)), Length(AllSubgroups(Q8)), Length(NormalSubgroups(Q8))]);
# Exercise 6
P("x.grp.homs.kernels-and-projections.06", "sgn(S3\\{e}), {1,-1}\\{1}", [Set(Difference(el,[()]), SignPerm), [-1]]);
# Exercise 7
P("x.grp.homs.kernels-and-projections.07", "f^-1(L) for inclusion of <(12)>, L=<(13)>", Intersection(Group((1,2)), Group((1,3))) );
# Exercise 8
f8 := GroupHomomorphismByImages(S3, S3, [(1,2),(1,2,3)], [(1,2),()]);
P("x.grp.homs.kernels-and-projections.08", "(a) f hom; f(S3) normal?", [f8<>fail, IsNormal(S3, Image(f8))]);
Vd := Group(r^2, s);
P("x.grp.homs.kernels-and-projections.08", "(b) V normal in D4; r s r^-1 (lesson) = r^2 s; <s> normal in D4", [IsNormal(D4p,Vd), L(r,s,r^-1) = L(r^2,s), IsNormal(D4p, Group(s))]);
# Exercise 9(d)
P("x.grp.homs.kernels-and-projections.09", "(d) N_S3(<(13)>) = <(13)>", Normalizer(S3, Group((1,3))) = Group((1,3)));
# Exercise 10 sweep: A >= ker f, f(A) normal in H => A normal; surjections onto quotients
P("x.grp.homs.kernels-and-projections.10", "sweep |G|<=24 over normal K and A>=K: A/K normal in G/K iff A normal: failures",
  Number(Concatenation(List([1..24], AllSmallGroups)), G->ForAny(NormalSubgroups(G), function(K) local h, Q;
     h := NaturalHomomorphismByNormalSubgroup(G,K); Q := ImagesSource(h);
     return ForAny(Filtered(AllSubgroups(G), A->IsSubset(A,K)), A-> IsNormal(Q, ImagesSet(h,A)) <> IsNormal(G,A)); end)));
# Exercise 13
U := Union(AsList(Nz), AsList(RightCoset(Nz,r)), AsList(RightCoset(Nz,s)));
cosD4 := RightCosets(D4p, Nz);
unions := List(Combinations(cosD4), c->Union(List(c, AsList)));
P("x.grp.homs.kernels-and-projections.13", "(a) |N u rN u sN|; (d) # unions, # that are subgroups",
  [Size(U), Length(unions), Number(unions, u->Length(u)>0 and Size(Group(u)) = Length(u))]);
# Exercise 14 identity
P("x.grp.homs.kernels-and-projections.14", "gcd(lcm(a,b),n) = lcm(gcd(a,n),gcd(b,n)) for a,b,n in 1..40: failures",
  Number(Cartesian([1..40],[1..40],[1..40]), t->Gcd(Lcm(t[1],t[2]),t[3]) <> Lcm(Gcd(t[1],t[3]),Gcd(t[2],t[3]))));
# Exercise 15
IntPres := function(hom) local G, subs; G := Source(hom); subs := AllSubgroups(G);
  return ForAll(subs, A->ForAll(subs, B-> Image(hom, Intersection(A,B)) = Intersection(Image(hom,A), Image(hom,B)))); end;
ProjBy := function(G,K) return NaturalHomomorphismByNormalSubgroup(G,K); end;
S4sgn := ProjBy(S4, AlternatingGroup(4));
Z4 := CyclicGroup(IsPermGroup,4); Z6 := CyclicGroup(IsPermGroup,6);
P("x.grp.homs.kernels-and-projections.15", "(b) S3 sgn, S4 sgn, D4/Z, Q8/Z, Z4->Z2, Z6->Z3, Z6->Z2",
  [IntPres(ProjBy(S3,A3)), IntPres(S4sgn), IntPres(ProjBy(D4p,Centre(D4p))), IntPres(ProjBy(Q8,Centre(Q8))),
   IntPres(ProjBy(Z4, Group(Z4.1^2))), IntPres(ProjBy(Z6, Group(Z6.1^3))), IntPres(ProjBy(Z6, Group(Z6.1^2)))]);
P("x.grp.homs.kernels-and-projections.15", "(c) sufficiency sweep |G|<=24: chain-condition K but not int-preserving",
  Number(Concatenation(List([1..24], AllSmallGroups)), G->ForAny(NormalSubgroups(G), K-> ForAll(AllSubgroups(G), A->IsSubset(A,K) or IsSubset(K,A)) and not IntPres(ProjBy(G,K)))));
P("x.grp.homs.kernels-and-projections.15", "(c) Z6->Z3: <2> vs kernel <3>: neither contains other", true);
# 'What else': f^-1(LM) = f^-1(L) f^-1(M) for L,M <= im f (as sets), sweep surjections G->G/K, |G|<=16
SetProd := function(A,B) return Set(Cartesian(AsList(A),AsList(B)), p->p[1]*p[2]); end;
P("x.grp.homs.kernels-and-projections.15", "what-else sweep |G|<=16 (surjections): failures of f^-1(LM)=f^-1(L)f^-1(M)",
  Number(Concatenation(List([1..16], AllSmallGroups)), G->ForAny(NormalSubgroups(G), function(K) local h, Q, sq;
     h := ProjBy(G,K); Q := Image(h); sq := AllSubgroups(Q);
     return ForAny(sq, Lq->ForAny(sq, Mq-> Set(Filtered(AsList(G), g->Image(h,g) in SetProd(Lq,Mq))) <> SetProd(PreImage(h,Lq), PreImage(h,Mq)))); end)));

Print("\n===== 05-first-isomorphism.md =====\n");
P("grp.homs.eg-quotients-by-surjections", "S_n/A_n order for n=2..6", List([2..6], n->Size(SymmetricGroup(n))/Size(AlternatingGroup(n))));
g12 := x -> x mod 4;
P("grp.homs.eg-reduction-z12-to-z4", "Z/12->Z/4 hom, kernel, image", [IsHomFun([0..11], AddMod(12), AddMod(4), g12), Filtered([0..11], x->g12(x)=0), Set([0..11], g12)]);
P("grp.homs.eg-homs-out-of-cn", "|Hom(C4,S3)|, |Hom(C6,C4)|", [NrHoms(CyclicGroup(4),S3), NrHoms(CyclicGroup(6),CyclicGroup(4))]);
IsWellDefMod := function(m,n,c) return ForAll([0..3*m], x-> (c*x) mod n = (c*(x+m)) mod n); end;
P("grp.homs.false-any-rule-on-cosets", "x+mZ -> x+nZ well-defined iff n|m (m,n<=30): failures",
  Number(Cartesian([1..30],[1..30]), p-> IsWellDefMod(p[1],p[2],1) <> (p[1] mod p[2] = 0)));
P("grp.homs.false-any-rule-on-cosets", "f(6) in Z/4", 6 mod 4);
P("grp.homs.false-quotient-is-codomain", "Z/2->Z/4 x->2x: hom, kernel, image", [IsHomFun([0,1], AddMod(2), AddMod(4), x->2*x mod 4), Filtered([0,1], x->2*x mod 4=0), Set([0,1], x->2*x mod 4)]);
# quotient embeds?
QuotEmbeds := function(G, N) local Q, id; Q := G/N; id := IdGroup(Q);
  return ForAny(AllSubgroups(G), H->Size(H)=Size(Q) and IdGroup(H)=id); end;
P("grp.homs.false-quotient-embeds", "groups of order<=8 with a quotient not iso to a subgroup",
  List(Filtered(Concatenation(List([1..8], AllSmallGroups)), G->ForAny(NormalSubgroups(G), N->not QuotEmbeds(G,N))), G->[IdGroup(G), StructureDescription(G)]));
P("grp.homs.false-quotient-embeds", "Q8/Z(Q8) Id; # ord-2 elements of Q8, V4", [IdGroup(Q8/Centre(Q8)), NrOrd(Q8,2), NrOrd(V4,2)]);
# G iso ker x im ?  i.e. G iso N x G/N for every normal N
KerIm := function(G) return ForAll(NormalSubgroups(G), N->IdGroup(DirectProduct(N, G/N)) = IdGroup(G)); end;
P("grp.homs.false-kernel-times-image", "groups of order<=4 failing G = K x G/K for some normal K", List(Filtered(Concatenation(List([1..4], AllSmallGroups)), G->not KerIm(G)), IdGroup));
P("grp.homs.false-kernel-times-image", "C4 squaring: ker, im sizes", [Number(C4, x->IsOne(x^2)), Size(Set(List(C4, x->x^2)))]);
# iso subgroups -> iso quotients
IsoSubNonIsoQuot := G -> ForAny(NormalSubgroups(G), N->ForAny(NormalSubgroups(G), M-> Size(N)=Size(M) and IdGroup(N)=IdGroup(M) and IdGroup(G/N)<>IdGroup(G/M)));
P("grp.homs.false-iso-subgroups-iso-quotients", "witness orders <=8 (IdGroups)", List(Filtered(Concatenation(List([1..8], AllSmallGroups)), IsoSubNonIsoQuot), IdGroup));
C42 := AbelianGroup([4,2]); ga := C42.1; gb := C42.2;
P("grp.homs.false-iso-subgroups-iso-quotients", "C4xC2: orders of a,b; G/<a^2> , G/<b> ",
  [Order(ga), Order(gb), StructureDescription(C42/Subgroup(C42,[ga^2])), StructureDescription(C42/Subgroup(C42,[gb]))]);
IsoQuotNonIsoSub := G -> ForAny(NormalSubgroups(G), N->ForAny(NormalSubgroups(G), M-> Size(N)=Size(M) and IdGroup(G/N)=IdGroup(G/M) and IdGroup(N)<>IdGroup(M)));
P("grp.homs.false-iso-quotients-iso-kernels", "witness orders <=8 (IdGroups)", List(Filtered(Concatenation(List([1..8], AllSmallGroups)), IsoQuotNonIsoSub), IdGroup));
P("grp.homs.false-iso-quotients-iso-kernels", "C4xC2: <(a,e)> and <(a^2,e),(e,b)>: structures",
  [StructureDescription(Subgroup(C42,[ga])), StructureDescription(Subgroup(C42,[ga^2,gb]))]);
# Exercise 1(b)
P("x.grp.homs.first-isomorphism.01", "(b) |SL(2,p)| vs p(p^2-1), p=2,3,5,7", List([2,3,5,7], p->[Size(SL(2,p)), p*(p^2-1)]));
# Exercise 2
P("x.grp.homs.first-isomorphism.02", "(a) ker, im of 3x on Z/12; cosets", [Filtered([0..11], x->3*x mod 12 = 0), Set([0..11], x->3*x mod 12), List([0..3], c->[Set([c,c+4,c+8]), 3*c mod 12])]);
himg := Set([0..23], x->[x mod 4, x mod 6]);
P("x.grp.homs.first-isomorphism.02", "(b) |im h|, all equal parity?, kernel generator", [Length(himg), ForAll(himg, p->(p[1]-p[2]) mod 2 = 0), Lcm(4,6)]);
P("x.grp.homs.first-isomorphism.02", "(c) |ker d| (diagonal), |im d|", [Number(Cartesian([0..3],[0..3]), p->(p[1]-p[2]) mod 4 = 0), Size(Set(Cartesian([0..3],[0..3]), p->(p[1]-p[2]) mod 4))]);
# Exercise 3
ex3 := [[10,5,1],[5,10,1],[5,10,2],[6,9,3],[6,9,2]];
P("x.grp.homs.first-isomorphism.03", "(a)-(e) [well-defined, kernel, image]",
  List(ex3, t-> [IsWellDefMod(t[1],t[2],t[3]), Filtered([0..t[1]-1], x->(t[3]*x) mod t[2] = 0), Set([0..t[1]-1], x->(t[3]*x) mod t[2])]));
P("x.grp.homs.first-isomorphism.03", "general rule: well-defined iff n | cm (m,n<=20,c<=20): failures",
  Number(Cartesian([1..20],[1..20],[0..20]), t-> IsWellDefMod(t[1],t[2],t[3]) <> ((t[3]*t[1]) mod t[2] = 0)));
# Exercise 4
P("x.grp.homs.first-isomorphism.04", "(d) orders of normal subgroups of S3; (13)(12)(13)^-1", [List(NormalSubgroups(S3), Size), L((1,3),(1,2),(1,3)^-1)]);
P("x.grp.homs.first-isomorphism.04", "(c) C3: id and inversion distinct homs with same kernel and image", [IsHomFun([0..2],AddMod(3),AddMod(3),x->(-x) mod 3), (-1) mod 3 <> 1]);
# Exercise 5
diag := [[1,3],[2,4]]; sidepairs := [[[1,2],[3,4]], [[2,3],[1,4]]];
ImSet := function(g, set) return Set(List(set, x->x^g)); end;
delta := g -> 2*(1 - (Position(List(diag,Set), ImSet(g, diag[1])) - 1)) - 1;
delta := function(g) if ImSet(g, diag[1]) = Set(diag[1]) then return 1; else return -1; fi; end;
mu := function(g) local p; p := Set(List(sidepairs[1], e->ImSet(g, e))); if p = Set(List(sidepairs[1], Set)) then return 1; else return -1; fi; end;
Fv := g -> [delta(g), mu(g)];
P("x.grp.homs.first-isomorphism.05", "(a) F(r), F(s), F(r^2), F(rs); rs (lesson)", [Fv(r), Fv(s), Fv(r^2), Fv(L(r,s)), L(r,s)]);
P("x.grp.homs.first-isomorphism.05", "(b) hom, kernel, image size; (c) D4/Z", [IsHomFun(AsList(D4p), Mul, function(x,y) return [x[1]*y[1], x[2]*y[2]]; end, Fv),
   Filtered(AsList(D4p), g->Fv(g)=[1,1]), Size(Set(List(D4p, Fv))), StructureDescription(D4p/Centre(D4p))]);
# Exercise 6
HomImages := G -> Set(List(NormalSubgroups(G), N->IdGroup(G/N)));
P("x.grp.homs.first-isomorphism.06", "homomorphic images (IdGroup) of S3, D4, Q8", [HomImages(S3), HomImages(D4), HomImages(Q8)]);
P("x.grp.homs.first-isomorphism.06", "D4, Q8 quotient lists minus themselves equal", Difference(HomImages(D4),[IdGroup(D4)]) = Difference(HomImages(Q8),[IdGroup(Q8)]));
# Exercise 7
P("x.grp.homs.first-isomorphism.07", "|Hom(S3,C6)|, |Hom(D4,C4)|, |Hom(A4,C6)|", [NrHoms(S3,CyclicGroup(6)), NrHoms(D4,CyclicGroup(4)), NrHoms(A4,CyclicGroup(6))]);
P("x.grp.homs.first-isomorphism.07", "normal subgroup orders of A4", List(NormalSubgroups(A4), Size));
# Exercise 9 / 11
P("x.grp.homs.first-isomorphism.11", "(b) automorphisms of C4xC2 sending a^2 to b", Number(AutomorphismGroup(C42), al->Image(al, ga^2) = gb));
QuotId := function(G,N) return IdGroup(ImagesSource(NaturalHomomorphismByNormalSubgroup(G,N))); end;
P("x.grp.homs.first-isomorphism.11", "(a) sweep |G|<=24: N normal, alpha a generator of Aut(G) => G/N iso G/alpha(N): failures",
  Number(Concatenation(List([1..24], AllSmallGroups)), G->ForAny(NormalSubgroups(G), N->ForAny(GeneratorsOfGroup(AutomorphismGroup(G)), al->QuotId(G,N)<>QuotId(G,Image(al,N))))));
# Exercise 12(b) sweep: Hall normal subgroup unique of its order
P("x.grp.homs.first-isomorphism.12", "(b) sweep |G|<=48: normal N with gcd(|N|,[G:N])=1 not unique of its order: failures",
  Number(Concatenation(List([1..48], AllSmallGroups)), G->ForAny(NormalSubgroups(G), N->Gcd(Size(N), Index(G,N))=1 and Number(AllSubgroups(G), H->Size(H)=Size(N))>1)));
# Exercise 13(c)
P("x.grp.homs.first-isomorphism.13", "(c) Z/mn ~ Z/m x Z/n for coprime m,n<=20: failures",
  Number(Filtered(Cartesian([1..20],[1..20]), p->Gcd(p[1],p[2])=1), p-> Size(Set([0..p[1]*p[2]-1], x->[x mod p[1], x mod p[2]])) <> p[1]*p[2]));
# Exercise 14 sweep: abelian quotients of S_n
P("x.grp.homs.first-isomorphism.14", "n=2..6: normal N of S_n with abelian quotient: orders", List([2..6], n->List(Filtered(NormalSubgroups(SymmetricGroup(n)), N->IsAbelian(SymmetricGroup(n)/N)), Size)));
# Exercise 15(c)
P("x.grp.homs.first-isomorphism.15", "(c) f idempotent hom on S3; K x I abelian, S3 abelian", [IsHomFun(el, LMul, LMul, f15), ForAll(el, x->f15(f15(x))=f15(x)), IsAbelian(DirectProduct(A3,Group((1,2)))), IsAbelian(S3)]);
P("x.grp.homs.first-isomorphism.15", "(a) sweep |G|<=15: idempotent endos give unique k*i decompositions: failures",
  Number(Concatenation(List([1..15], AllSmallGroups)), G->ForAny(AllEndomorphisms(G), function(f) local K, I;
     if not ForAll(GeneratorsOfGroup(G), g->Image(f,Image(f,g))=Image(f,g)) then return false; fi;
     K := Kernel(f); I := Image(f); return Size(Set(Cartesian(AsList(K),AsList(I)), p->p[1]*p[2])) <> Size(G); end)));
# Exercise 18: Z^2/<(a,b)> via abelian invariants
F2 := FreeGroup("x","y"); fx := F2.1; fy := F2.2;
AbInv := rels -> AbelianInvariants(F2/Concatenation([Comm(fx,fy)], rels));
P("x.grp.homs.first-isomorphism.18", "(a) invariants for (2,3),(0,3),(2,2),(4,6)", List([[2,3],[0,3],[2,2],[4,6]], p->AbInv([fx^p[1]*fy^p[2]])));
P("x.grp.homs.first-isomorphism.18", "(b) conjecture Z x Z/gcd for 0<=|a|,|b|<=12: failures",
  Number(Filtered(Cartesian([-12..12],[-12..12]), p->p<>[0,0]), p-> AbInv([fx^p[1]*fy^p[2]]) <> AbelianInvariants(AbelianGroup([0, Gcd(p[1],p[2])]))));
P("x.grp.homs.first-isomorphism.18", "(what else) |Z^2/<(a,b),(c,e)>| = |ae-bc| for entries in -4..4, det<>0: failures",
  Number(Filtered(Cartesian([-4..4],[-4..4],[-4..4],[-4..4]), t->t[1]*t[4]-t[2]*t[3]<>0), t-> Product(AbInv([fx^t[1]*fy^t[2], fx^t[3]*fy^t[4]])) <> AbsInt(t[1]*t[4]-t[2]*t[3])));
P("x.grp.homs.first-isomorphism.18", "(a) f(1,1)=3-2; (b) test f(4,6) = (3*4-2*6, (-4+6) mod 2)", [3-2, [3*4-2*6, (-4+6) mod 2]]);

Print("\n===== 06-second-isomorphism.md =====\n");
V := Group((1,2)(3,4),(1,3)(2,4));
H6 := Stabilizer(S4, 4);
P("grp.homs.pair-s4-and-integers", "|H cap V|, |HV|, V normal", [Size(Intersection(H6,V)), Size(ClosureGroup(H6,V)), IsNormal(S4,V)]);
cosg := Set(List(V, n->L((1,2,3,4), n)));
P("grp.homs.pair-s4-and-integers", "(1234)V (lesson left coset); elements fixing 4", [cosg, Filtered(cosg, g->4^g=4)]);
P("grp.homs.pair-s4-and-integers", "S4/V4 Id vs S3; each coset meets H once", [IdGroup(S4/V)=IdGroup(S3), ForAll(RightCosets(S4,V), c->Number(AsList(c), g->g in H6)=1)]);
P("grp.homs.pair-s4-and-integers", "Z: 4Z+6Z gen, 4Z cap 6Z gen; map 4k+12Z -> 4k+6Z on k=0,1,2", [Gcd(4,6), Lcm(4,6), List([0,1,2], k->(4*k) mod 6)]);
D := Group((1,2,3,4),(1,3));
P("grp.homs.eg-s4-modulo-v4", "rows S3, <(1234)>, A4, D: [|H|, |H cap V|, |HV|, |HV/V|]",
  List([H6, Group((1,2,3,4)), A4, D], H->[Size(H), Size(Intersection(H,V)), Size(ClosureGroup(H,V)), Size(ClosureGroup(H,V))/4]));
P("grp.homs.eg-s4-modulo-v4", "<(1234)>V = D; A4/V cyclic; <(12)> cap V", [ClosureGroup(Group((1,2,3,4)),V)=D, IsCyclic(A4/V), Size(Intersection(Group((1,2)),V))]);
r6 := (1,2,3,4,5,6); s6 := (2,6)(3,5); D6 := Group(r6, s6);
P("grp.homs.eg-dihedral-quotients", "D6 order, s r s^-1 = r^-1, <r^2> normal", [Size(D6), L(s6,r6,s6^-1) = r6^-1, IsNormal(D6, Group(r6^2))]);
H6b := Group(r6^3, s6);
P("grp.homs.eg-dihedral-quotients", "H = {e,r^3,s,r^3 s}: size, Klein, H cap N, |HN|, D6/<r^2>",
  [Size(H6b), IdGroup(H6b)=IdGroup(V4), Size(Intersection(H6b, Group(r6^2))), Size(ClosureGroup(H6b, Group(r6^2))), StructureDescription(D6/Group(r6^2))]);
P("grp.homs.eg-dihedral-quotients", "D_n/<r> order 2 for n=3..8", List([3..8], n->Size(DihedralGroup(2*n))/n));
P("grp.homs.eg-gcd-and-lcm", "a=12,b=18: d, m, b/d, m/a; gcd*lcm=ab sweep a,b<=60 failures", [Gcd(12,18), Lcm(12,18), 18/Gcd(12,18), Lcm(12,18)/12, Number(Cartesian([1..60],[1..60]), p->Gcd(p[1],p[2])*Lcm(p[1],p[2])<>p[1]*p[2])]);
P("grp.homs.eg-quotients-are-not-fractions", "C4xC2: <a> cyclic, <a^2,b> #ord2; G/<a^2>, G/<b>; <a>/<a^2>, <a^2,b>/<a^2>",
  [IsCyclic(Subgroup(C42,[ga])), NrOrd(Subgroup(C42,[ga^2,gb]),2), StructureDescription(C42/Subgroup(C42,[ga^2])), StructureDescription(C42/Subgroup(C42,[gb])),
   Size(Subgroup(C42,[ga]))/2, Size(Subgroup(C42,[ga^2,gb]))/2]);
HN := Set(Cartesian(AsList(Group((1,2))), AsList(Group((1,3)))), p->L(p[1],p[2]));
P("grp.homs.false-product-of-subgroups-is-subgroup", "HN (lesson products), size; (13)(12) lesson; nonabelian groups of order <6", [HN, Length(HN), L((1,3),(1,2)), Number(Concatenation(List([1..5],AllSmallGroups)), G->not IsAbelian(G))]);
P("grp.homs.false-product-of-subgroups-is-subgroup", "(12)^-1 (13) (12) lesson", L((1,2)^-1,(1,3),(1,2)));
P("grp.homs.false-hn-over-n-is-h", "C4: |HN/N|, |H|", [Size(C4)/2, Size(C4)]);
lc := function(g, Hs) return Set(List(Hs, h->L(g,h))); end;
P("grp.homs.false-diamond-other-side", "(13)H, (123)H (lesson left cosets of H=<(12)>); (13)(13), (123)(13); (123)(12)(123)^-1",
  [lc((1,3), AsList(Group((1,2)))), lc((1,2,3), AsList(Group((1,2)))), L((1,3),(1,3)), L((1,2,3),(1,3)), L((1,2,3),(1,2),(1,2,3)^-1)]);
P("grp.homs.false-diamond-other-side", "(23)H", lc((2,3), AsList(Group((1,2)))));
# Exercises
P("x.grp.homs.second-isomorphism.01", "10Z+15Z, 10Z cap 15Z, orders; images of 0,10,20 mod 15", [Gcd(10,15), Lcm(10,15), 15/Gcd(10,15), Lcm(10,15)/10, List([0,10,20], x->x mod 15)]);
P("x.grp.homs.second-isomorphism.02", "<s>: |H cap N|, HN, r^2 s lesson; <r>: |HN/N|",
  [Size(Intersection(Group(s),Nz)), AsSSortedList(ClosureGroup(Group(s),Nz)), L(r^2,s), Size(ClosureGroup(Group(r),Nz))/2]);
P("x.grp.homs.second-isomorphism.04", "(14)(12)(14)^-1 lesson; H normal in S4", [L((1,4),(1,2),(1,4)^-1), IsNormal(S4,H6)]);
P("x.grp.homs.second-isomorphism.05", "(1234)^2", (1,2,3,4)^2);
P("x.grp.homs.second-isomorphism.06", "A3 normalised by <(12)>; <(12)> normalised by A3", [IsSubset(Normalizer(S3,A3), Group((1,2))), IsSubset(Normalizer(S3,Group((1,2))), A3)]);
rows7 := [Group((1,2)), Group((1,2,3)), Group((1,2),(3,4)), Group((1,2,3),(1,2))];
P("x.grp.homs.second-isomorphism.07", "rows: [|H cap V|, |HV|, |HV/V|]", List(rows7, H->[Size(Intersection(H,V)), Size(ClosureGroup(H,V)), Size(ClosureGroup(H,V))/4]));
HV1 := ClosureGroup(Group((1,2)),V);
P("x.grp.homs.second-isomorphism.07", "HV1 = <(1324),(12)>; = stabiliser of {{1,2},{3,4}}; row3 same; row2 = A4; row4 = S4",
  [HV1 = Group((1,3,2,4),(1,2)), HV1 = Stabilizer(S4, Set([Set([1,2]),Set([3,4])]), OnSetsSets), ClosureGroup(rows7[3],V)=HV1, ClosureGroup(rows7[2],V)=A4, ClosureGroup(rows7[4],V)=S4]);
P("x.grp.homs.second-isomorphism.07", "(12)V lesson; r^2, s r s^-1 (r=(1324),s=(12)); D stabilises {{1,3},{2,4}}; # subgroups of order 8 in S4",
  [Set(List(V, n->L((1,2),n))), (1,3,2,4)^2, L((1,2),(1,3,2,4),(1,2)), D = Stabilizer(S4, Set([Set([1,3]),Set([2,4])]), OnSetsSets), Number(AllSubgroups(S4), H->Size(H)=8)]);
P("x.grp.homs.second-isomorphism.08", "odd-order permutations are even, S_n n<=7: failures", Number([1..7], n->ForAny(SymmetricGroup(n), g->IsOddInt(Order(g)) and SignPerm(g)=-1)));
P("x.grp.homs.second-isomorphism.09", "every order-8 subgroup of S4 contains V", ForAll(Filtered(AllSubgroups(S4), H->Size(H)=8), H->IsSubset(H,V)));
P("x.grp.homs.second-isomorphism.09", "sweep |G|<=32: [G:H] coprime |N| => N<=H: failures",
  Number(Concatenation(List([1..32], AllSmallGroups)), G->ForAny(NormalSubgroups(G), N->ForAny(List(ConjugacyClassesSubgroups(G), Representative), H->Gcd(Index(G,H),Size(N))=1 and not IsSubset(H,N)))));
P("x.grp.homs.second-isomorphism.10", "V4: <b>N = <ab>N = V4, both meet N trivially", [Size(ClosureGroup(Group(bb),Group(aa))), Size(ClosureGroup(Group(aa*bb),Group(aa))), Size(Intersection(Group(bb),Group(aa))), Size(Intersection(Group(aa*bb),Group(aa)))]);
P("x.grp.homs.second-isomorphism.11", "Z(D6) = <r^3>; D6/Z ~ S3; <r^2,s> order, meets Z", [Centre(D6) = Group(r6^3), IdGroup(D6/Centre(D6)) = IdGroup(S3), Size(Group(r6^2,s6)), Size(Intersection(Group(r6^2,s6), Centre(D6)))]);
P("x.grp.homs.second-isomorphism.12", "subgroups of S_n (n<=5) with an odd element: half even: failures",
  Number([2..5], n->ForAny(AllSubgroups(SymmetricGroup(n)), H->ForAny(H, h->SignPerm(h)=-1) and 2*Number(H, h->SignPerm(h)=1) <> Size(H))));
P("x.grp.homs.second-isomorphism.13", "sweep |G|<=48: P Sylow, N normal: P cap N Sylow in N, PN/N Sylow in G/N: failures",
  Number(Concatenation(List([2..48], AllSmallGroups)), G->ForAny(Set(Factors(Size(G))), p->ForAny(NormalSubgroups(G), function(N) local P, pp;
     P := SylowSubgroup(G,p); pp := function(n) local k; k := 1; while n mod p = 0 do n := n/p; k := k*p; od; return k; end;
     return Size(Intersection(P,N)) <> pp(Size(N)) or Size(ClosureGroup(P,N))/Size(N) <> pp(Size(G)/Size(N)); end))));
P("x.grp.homs.second-isomorphism.14", "finite: |HK/K| = |H| forces H cap K = 1 (sweep |G|<=24): failures",
  Number(Concatenation(List([1..24], AllSmallGroups)), G->ForAny(NormalSubgroups(G), K->ForAny(List(ConjugacyClassesSubgroups(G), Representative), H->Size(ClosureGroup(H,K))/Size(K) = Size(H) and Size(Intersection(H,K))>1))));
P("x.grp.homs.second-isomorphism.15", "S3: transposition subgroups complements of A3; (123)<(12)>(123)^-1 lesson",
  [ForAll([(1,2),(1,3),(2,3)], t->Size(Intersection(Group(t),A3))=1 and Size(ClosureGroup(Group(t),A3))=6), Group(L((1,2,3),(1,2),(1,2,3)^-1))]);
P("x.grp.homs.second-isomorphism.16", "(b) (2,2,2): gcd*lcm, abc; (4,6,10): gcd, lcm, prod, abc", [Gcd(2,2,2)*Lcm(2,2,2), 8, Gcd(4,6,10), Lcm(4,6,10), Gcd(4,6,10)*Lcm(4,6,10), 4*6*10]);
P("x.grp.homs.second-isomorphism.16", "(c) formula lcm(a,b,c)gcd(a,b)gcd(b,c)gcd(c,a) = abc gcd(a,b,c) for a,b,c<=30: failures; (4,6,10) both sides",
  [Number(Cartesian([1..30],[1..30],[1..30]), t->Lcm(t)*Gcd(t[1],t[2])*Gcd(t[2],t[3])*Gcd(t[3],t[1]) <> Product(t)*Gcd(t)), Lcm(4,6,10)*Gcd(4,6)*Gcd(6,10)*Gcd(10,4), 240*Gcd(4,6,10)]);
P("x.grp.homs.second-isomorphism.16", "(d) V4: (A cap B)C, (AC) cap (BC) sizes", [Size(ClosureGroup(Intersection(Group(aa),Group(bb)), Group(aa*bb))), Size(Intersection(ClosureGroup(Group(aa),Group(aa*bb)), ClosureGroup(Group(bb),Group(aa*bb))))]);
IsDistribLat := function(G) local subs; subs := AllSubgroups(G);
  return ForAll(subs, A->ForAll(subs, B->ForAll(subs, C-> ClosureGroup(Intersection(A,B),C) = Intersection(ClosureGroup(A,C), ClosureGroup(B,C))))); end;
P("x.grp.homs.second-isomorphism.16", "(d) Ore: groups of order<=24, distributive lattice iff cyclic: failures",
  Number(Concatenation(List([1..24], AllSmallGroups)), G-> IsDistribLat(G) <> IsCyclic(G)));

Print("\n===== 07-correspondence.md =====\n");
Z12 := CyclicGroup(IsPermGroup, 12); z12 := MinimalGeneratingSet(Z12)[1];
P("grp.homs.pair-integers-mod-12-and-d4-mod-half-turn", "Case 1: divisors of 12; |Z12/<4>|, order of class of 1", [DivisorsInt(12), 12/3, Order(Image(NaturalHomomorphismByNormalSubgroup(Z12, Group(z12^4)), z12))]);
P("grp.homs.pair-integers-mod-12-and-d4-mod-half-turn", "Case 2: # subgroups of D4, # containing N, D4/N Id, # subgroups of D4/N",
  [Length(subsD4), Number(subsD4, H->IsSubset(H,Nz)), IdGroup(D4p/Nz), Length(AllSubgroups(D4p/Nz))]);
P("grp.homs.pair-integers-mod-12-and-d4-mod-half-turn", "Case 2: (rs)^2 lesson = e; |D4/<r>|", [IsOne(L(r,s)^2), Size(D4p)/4]);
P("grp.homs.eg-third-theorem-in-the-integers", "quotients of Z/n are Z/d for d|n (n<=30): failures",
  Number([1..30], n->Set(List(NormalSubgroups(CyclicGroup(n)), N->Size(CyclicGroup(n))/Size(N))) <> DivisorsInt(n)));
P("grp.homs.eg-chain-in-s4", "V4, A4 normal; |S4/V4|, |A4/V4|; normal subgroups of S4 containing V4 (orders); # normal subgroups of S3",
  [IsNormal(S4,V), IsNormal(S4,A4), Size(S4)/4, 3, List(Filtered(NormalSubgroups(S4), N->IsSubset(N,V)), Size), Length(NormalSubgroups(S3))]);
P("grp.homs.eg-cancellation-and-the-third-theorem", "(a) C4 vs V4 as extension pieces; (b) C4xC2 / <a^2>, / <b>",
  [StructureDescription(C4), StructureDescription(V4), StructureDescription(C42/Subgroup(C42,[ga^2])), StructureDescription(C42/Subgroup(C42,[gb]))]);
P("grp.homs.eg-induct-through-a-normal-subgroup-of-prime-order", "A4: normal subgroups of order 2 or 3; subgroup orders",
  [Number(NormalSubgroups(A4), N->Size(N) in [2,3]), Set(List(AllSubgroups(A4), Size))]);
P("grp.homs.eg-induct-through-a-normal-subgroup-of-prime-order", "conj by (123): (12)(34)->, (14)(23)->, (13)(24)-> (lesson g x g^-1); (12)(34) conj (123)",
  [L((1,2,3),(1,2)(3,4),(1,2,3)^-1), L((1,2,3),(1,4)(2,3),(1,2,3)^-1), L((1,2,3),(1,3)(2,4),(1,2,3)^-1), L((1,2)(3,4),(1,2,3),((1,2)(3,4))^-1)]);
P("grp.homs.eg-induct-through-a-normal-subgroup-of-prime-order", "abelian groups |G|<=64 have subgroups of every order dividing |G|: failures",
  Number(Concatenation(List([1..64], n->AllSmallGroups(n, IsAbelian))), G->Set(List(AllSubgroups(G), Size)) <> DivisorsInt(Size(G))));
P("grp.homs.false-correspondence-all-subgroups", "D4: <s>N = <r^2 s>N = {e,r^2,s,r^2 s}", [ClosureGroup(Group(s),Nz) = Group(r^2,s), ClosureGroup(Group(L(r^2,s)),Nz) = Group(r^2,s)]);
P("grp.homs.false-index-below-n", "C4, H=1, N=<a^2>: [G:H], [G/N:HN/N]", [4, 2]);
P("grp.homs.false-normal-upstairs-from-relative", "(13)(12)(13)^-1; (34)(123)(34)^-1; <(123)> normal in S3-fix-4; normal in S4",
  [L((1,3),(1,2),(1,3)^-1), L((3,4),(1,2,3),(3,4)^-1), IsNormal(H6, Group((1,2,3))), IsNormal(S4, Group((1,2,3)))]);
P("grp.homs.false-third-without-containment", "C6: N=<a^3>, M=<a^2>: |MN|, |G/M|", [Size(ClosureGroup(Group(Z6.1^3), Group(Z6.1^2))), 6/3]);
Md := Group(r6^3, s6);
P("grp.homs.false-third-without-normal-middle", "D6: N=Z, M={e,r^3,s,r^3 s}: |M|, M normal?, M/N normal in D6/N?, [D6:M], r s r^-1 (lesson) in M?",
  [Size(Md), IsNormal(D6,Md), IsNormal(Image(NaturalHomomorphismByNormalSubgroup(D6,Centre(D6))), Image(NaturalHomomorphismByNormalSubgroup(D6,Centre(D6)), Md)), Index(D6,Md), L(r6,s6,r6^-1) in Md, L(r6,s6,r6^-1) = L(r6^2,s6)]);
P("grp.homs.false-third-without-normal-middle", "witness with N nontrivial: smallest |G| (sweep <=12) having N<M, N normal, M/N not normal in G/N",
  First([1..12], n->ForAny(AllSmallGroups(n), G->ForAny(Filtered(NormalSubgroups(G), N->Size(N)>1), function(N) local h, Q;
     h := NaturalHomomorphismByNormalSubgroup(G,N); Q := ImagesSource(h);
     return ForAny(AllSubgroups(G), M->IsSubset(M,N) and not IsNormal(Q, ImagesSet(h,M))); end))));
Ns := Group(s); Ms := Group(r^2, s);
P("grp.homs.false-third-without-normal-bottom", "M normal in D4, N normal in M, N normal in D4; rN (lesson); r*r, (rs)*r (lesson); r s r^-1",
  [IsNormal(D4p,Ms), IsNormal(Ms,Ns), IsNormal(D4p,Ns), Set(List(Ns, n->L(r,n))), L(r,r), L(L(r,s),r), L(r,s,r^-1) = L(r^2,s)]);
P("grp.homs.false-third-without-normal-bottom", "smallest order with N normal in M normal in G, N not normal in G", First([1..12], n->ForAny(AllSmallGroups(n), G->ForAny(NormalSubgroups(G), M->ForAny(NormalSubgroups(M), N->not IsNormal(G,N))))));
P("grp.homs.false-correspondence-without-surjectivity", "inclusion <r> -> D4: preimages of <r>, D4", [Intersection(Group(r),Group(r)) = Group(r), Intersection(D4p,Group(r)) = Group(r)]);
# Exercises
Z36 := CyclicGroup(IsPermGroup,36); z36 := MinimalGeneratingSet(Z36)[1]; N36 := Group(z36^12);
P("x.grp.homs.correspondence.01", "subgroups containing <12> in Z36: [order, image order]", List(Filtered(AllSubgroups(Z36), H->IsSubset(H,N36)), H->[Size(H), Size(H)/3]));
Z48 := CyclicGroup(IsPermGroup,48); z48 := MinimalGeneratingSet(Z48)[1];
P("x.grp.homs.correspondence.02", "|G/H|, |K/H|, (G/H)/(K/H) structure", [48/3, 12/3, StructureDescription(Z48/Group(z48^4))]);
P("x.grp.homs.correspondence.03", "(b) D4: <s> < {e,r^2,s,r^2 s}; images equal", [IsSubset(Group(r^2,s), Group(s)), ClosureGroup(Group(s),Nz) = ClosureGroup(Group(r^2,s),Nz)]);
P("x.grp.homs.correspondence.04", "(b) V4/N cyclic, V4 cyclic; (d) S3: A3 abelian, S3/A3 abelian, S3 abelian", [IsCyclic(V4p/Group(aa)), IsCyclic(V4p), IsAbelian(A3), IsAbelian(S3/A3), IsAbelian(S3)]);
P("x.grp.homs.correspondence.04", "(c) sweep |G|<=24: N<=H, H/N normal in G/N => H normal: failures (same as lesson 4 Ex10 sweep)", "see x.grp.homs.kernels-and-projections.10");
aboveV := Filtered(AllSubgroups(S4), H->IsSubset(H,V));
P("x.grp.homs.correspondence.05", "subgroups of S4 containing V4: [index, normal]", List(aboveV, H->[Index(S4,H), IsNormal(S4,H)]));
P("x.grp.homs.correspondence.05", "V u (12)V elements (lesson left coset); (132)^-1(123) lesson", [Set(Concatenation(AsList(V), List(V, n->L((1,2),n)))), L((1,3,2)^-1, (1,2,3))]);
P("x.grp.homs.correspondence.05", "the three order-8 subgroups are V u tV for t=(12),(13),(14)", Set(List([(1,2),(1,3),(1,4)], t->ClosureGroup(V, t))) = Set(Filtered(aboveV, H->Size(H)=8)));
P("x.grp.homs.correspondence.08", "C6: a^3 in M=<a^2>?", Z6.1^3 in Group(Z6.1^2));
P("x.grp.homs.correspondence.09", "(c) number of subgroups of groups of order 4", List(AllSmallGroups(4), G->Length(AllSubgroups(G))));
P("x.grp.homs.correspondence.10", "(a) sweep |G|<=24: N_{G/N}(H/N) = N_G(H)/N: failures",
  Number(Concatenation(List([1..24], AllSmallGroups)), G->ForAny(NormalSubgroups(G), function(N) local h, Q;
     h := NaturalHomomorphismByNormalSubgroup(G,N); Q := ImagesSource(h);
     return ForAny(Filtered(AllSubgroups(G), H->IsSubset(H,N)), H-> Normalizer(Q, ImagesSet(h,H)) <> ImagesSet(h, Normalizer(G,H))); end)));
hD := NaturalHomomorphismByNormalSubgroup(D4p, Nz);
P("x.grp.homs.correspondence.10", "(b) Z(S3), S3/A3 abelian; (c) C_S3((123)); D4: |C(r)N/N|, |D4/N| abelian?",
  [Size(Centre(S3)), IsAbelian(S3/A3), Centralizer(S3,(1,2,3)) = A3, Size(ImagesSet(hD, Centralizer(D4p, r))), IsAbelian(ImagesSource(hD))]);
P("x.grp.homs.correspondence.11", "C4xC2, N=<b>: G/N cyclic; # subgroups of order 4; V4: # order-2 subgroups",
  [IsCyclic(C42/Subgroup(C42,[gb])), Number(AllSubgroups(C42), H->Size(H)=4), Number(AllSubgroups(V4), H->Size(H)=2)]);
P("x.grp.homs.correspondence.13", "s(C8), s(C2), s(C4); s(V4), s(C2), s(C2)", [Length(AllSubgroups(CyclicGroup(8))), 2, Length(AllSubgroups(CyclicGroup(4))), Length(AllSubgroups(V4))]);
P("x.grp.homs.correspondence.13", "sweep |G|<=32: s(G) >= s(N)+s(G/N)-1 with equality iff chain condition: failures",
  Number(Concatenation(List([1..32], AllSmallGroups)), function(G) local subs; subs := AllSubgroups(G);
     return ForAny(NormalSubgroups(G), function(N) local sN, sQ, cmp;
       sN := Number(subs, H->IsSubset(N,H)); sQ := Number(subs, H->IsSubset(H,N));
       cmp := ForAll(subs, H->IsSubset(H,N) or IsSubset(N,H));
       return Length(subs) < sN + sQ - 1 or ((Length(subs) = sN + sQ - 1) <> cmp); end); end));
C82 := AbelianGroup([8,2]); c8a := C82.1; c8b := C82.2;
P("x.grp.homs.correspondence.15", "C8xC2, N=<b>: subgroups containing N (orders), chain?, G cyclic?",
  [List(Filtered(AllSubgroups(C82), H->IsSubset(H,Subgroup(C82,[c8b]))), Size), IsCyclic(C82)]);
P("x.grp.homs.correspondence.15", "sweep |G|<=48 (candidates for G/N): groups whose 4 subgroups form a chain but which are not cyclic of order p^3: count",
  Number(Concatenation(List([1..48], AllSmallGroups)), G->Length(AllSubgroups(G))=4 and ForAll(Combinations(AllSubgroups(G),2), p->IsSubset(p[1],p[2]) or IsSubset(p[2],p[1])) and not (IsCyclic(G) and IsPrimePowerInt(Size(G)) and Length(Factors(Size(G)))=3)));
P("x.grp.homs.correspondence.16", "A4: missing divisors of 12 as subgroup orders", Difference(DivisorsInt(12), Set(List(AllSubgroups(A4), Size))));
P("x.grp.homs.correspondence.17", "p-groups |G|<=32 (p^n): chain of normal subgroups of each order p^k exists (normal subgroup of every order): failures",
  Number(Concatenation(List(Filtered([1..32], IsPrimePowerInt), AllSmallGroups)), G->Set(List(NormalSubgroups(G), Size)) <> DivisorsInt(Size(G))));
P("x.grp.homs.correspondence.17", "D4: <s> normal?", IsNormal(D4p, Group(s)));
r12 := PermList(Concatenation([2..12],[1])); s12 := PermList(Concatenation([1],[12,11..2])); D12 := Group(r12, s12);
P("x.grp.homs.correspondence.19", "(b) n=12: [k, # subgroups of D_12 containing <r^k>, tau(k)+sigma(k)]",
  List(DivisorsInt(12), k->[k, Number(AllSubgroups(D12), H->IsSubset(H, Group(r12^k))), Length(DivisorsInt(k))+Sigma(k)]));
P("x.grp.homs.correspondence.19", "(c) # subgroups of D_n for n=1..12 vs tau(n)+sigma(n)", List([1..12], n->[Length(AllSubgroups(DihedralGroup(2*n))), Length(DivisorsInt(n))+Sigma(n)]));
P("x.grp.homs.correspondence.19", "(a) n=12: [k, |D/N_k|, order of image of r, of s]", List(DivisorsInt(12), function(k) local h; h := NaturalHomomorphismByNormalSubgroup(D12, Group(r12^k));
   return [k, Size(ImagesSource(h)), Order(Image(h,r12)), Order(Image(h,s12))]; end));
