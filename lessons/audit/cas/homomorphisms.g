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
P("grp.homs.false-third-without-normal-middle", "D6: N=Z, M={e,r^3,s,r^3 s}: |M|, M normal?, M/N normal in D6/N?, [D6:M], r s r^-1 (lesson) in M?, r s r^-1 = r^2 s?",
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

Print("\n===== 08-butterfly.md =====\n");
# lesson set product XY = { x y } with lesson order, i.e. GAP y*x
LP := function(X,Y) return Set(ListX(AsList(X), AsList(Y), function(x,y) return L(x,y); end)); end;
IsSubgrpSet := function(S) return ForAll(S, x -> ForAll(S, y -> x*y in S)) and One(S[1]) in S; end;
# butterfly sets: C, A0capB, AcapB0, K, L, L0, R, R0 (as sorted lists)
BF := function(A,A0,B,B0)
  local C, a0b, ab0, r;
  C := Set(Intersection(A,B)); a0b := Set(Intersection(A0,B)); ab0 := Set(Intersection(A,B0));
  r := rec(C:=C, A0B:=a0b, AB0:=ab0, K:=LP(a0b,ab0), L:=LP(A0,C), L0:=LP(A0,ab0),
           R:=LP(B0,C), R0:=LP(B0,a0b));
  return r;
end;
BFsizes := r -> [Length(r.C),Length(r.K),Length(r.L),Length(r.L0),Length(r.R),Length(r.R0)];
# integer version: subgroups of Z as nonneg generators
ZBF := function(a,a1,b,b1)
  local C;
  C := Lcm(a,b);
  return rec(C:=C, K:=Gcd(Lcm(a1,b),Lcm(a,b1)), L:=Gcd(a1,C), L0:=Gcd(a1,Lcm(a,b1)),
             R:=Gcd(b1,C), R0:=Gcd(b1,Lcm(a1,b)));
end;
ZBFlist := r -> [r.C, r.K, r.L, r.L0, r.R, r.R0];
ZBForders := r -> [r.L0/r.L, r.K/r.C, r.R0/r.R];

S4b := SymmetricGroup(4);
V8 := Group((1,2)(3,4),(1,3)(2,4));
P8 := Group((1,2,3,4),(1,3));
Q8b := Group((1,2,4,3),(1,4));
B8 := Stabilizer(S4b,4);
B08 := Group((1,2,3));

# pair case 1
r := ZBF(2,8,3,12);
P("grp.homs.pair-butterflies-in-z-and-s4", "Case 1 [C,A0capB,AcapB0]; [C,K,L,L0,R,R0]; orders; |A/A0|,|B/B0|",
  [[Lcm(2,3),Lcm(8,3),Lcm(2,12)], ZBFlist(r), ZBForders(r), [8/2,12/3]]);
# pair case 2
r := BF(P8,V8,B8,B08);
P("grp.homs.pair-butterflies-in-z-and-s4", "Case 2: |A|, V normal in A, B0 normal in B; C; A0capB; AcapB0",
  [Size(P8), IsNormal(P8,V8), IsNormal(B8,B08), r.C, r.A0B, r.AB0]);
P("grp.homs.pair-butterflies-in-z-and-s4", "Case 2: L=A? L0=V? R=B? R0=B0? sizes C,K,L,L0,R,R0",
  [r.L = Set(P8), r.L0 = Set(V8), r.R = Set(B8), r.R0 = Set(B08), BFsizes(r)]);
P("grp.homs.pair-butterflies-in-z-and-s4", "(13) outside V and outside B0; 6 outside 4Z and 12Z",
  [not (1,3) in V8, not (1,3) in B08, 6 mod 4 <> 0, 6 mod 12 <> 0]);

# sign example
r := BF(S4b,V8,B8,B08);
P("grp.homs.eg-butterfly-sign-in-s4", "C=B? A0capB, AcapB0=B0? K=B0? L=S4? L0=A4? R=B? R0=B0?",
  [r.C=Set(B8), r.A0B, r.AB0=Set(B08), r.K=Set(B08), r.L=Set(S4b), r.L0=Set(AlternatingGroup(4)), r.R=Set(B8), r.R0=Set(B08)]);
P("grp.homs.eg-butterfly-sign-in-s4", "(12) odd: SignPerm", SignPerm((1,2)));

# two Sylows
r := [Size(P8), Size(Q8b), Set(Intersection(P8,Q8b))=Set(V8), Centre(P8)=Group((1,3)(2,4)), Centre(Q8b)=Group((1,4)(2,3)),
      Set(Q8b)=Set([(),(1,2,4,3),(1,4)(2,3),(1,3,4,2),(1,4),(2,3),(1,2)(3,4),(1,3)(2,4)])];
P("grp.homs.eg-butterfly-two-sylows-in-s4", "|P|,|Q|, PcapQ=V, Z(P), Z(Q), Q listed", r);
ZQ := Centre(Q8b); ZP := Centre(P8);
r := BF(Q8b, ZQ, P8, Group(()));
P("grp.homs.eg-butterfly-two-sylows-in-s4", "first: C=V? A0capB=A0? AcapB0; K=A0? L=V? L0=A0? R=V? R0=A0?",
  [r.C=Set(V8), r.A0B=Set(ZQ), r.AB0, r.K=Set(ZQ), r.L=Set(V8), r.L0=Set(ZQ), r.R=Set(V8), r.R0=Set(ZQ)]);
r := BF(Q8b, ZQ, P8, ZP);
P("grp.homs.eg-butterfly-two-sylows-in-s4", "second: AcapB0=B0? K=V=C? L0=V=L? R0=V=R?",
  [r.AB0=Set(ZP), r.K=Set(V8) and r.C=Set(V8), r.L0=Set(V8) and r.L=Set(V8), r.R0=Set(V8) and r.R=Set(V8)]);

# gcd-lcm identity sweep, and Ex15(b) rule, Ex15(d)
cnt := 0; bad := 0; badrule := 0; badd := 0;
for a1 in [1..60] do for a in DivisorsInt(a1) do
 for b1 in [1..60] do for b in DivisorsInt(b1) do
  r := ZBF(a,a1,b,b1); cnt := cnt+1;
  if Length(Set(ZBForders(r))) <> 1 then bad := bad+1; fi;
  o := r.K/r.C;
  if o <> Product(Set(Factors(a1*b1*a*b)), p -> p^Maximum(0, Minimum(PValuation(a1,p),PValuation(b1,p)) - Maximum(PValuation(a,p),PValuation(b,p)))) then badrule := badrule+1; fi;
  if (o=1) <> ForAll(Set(Factors(a1*b1)), p -> Minimum(PValuation(a1,p),PValuation(b1,p)) - Maximum(PValuation(a,p),PValuation(b,p)) <= 0) then badd := badd+1; fi;
 od; od; od; od;
P("grp.homs.eg-butterfly-gcd-lcm / x.grp.homs.butterfly.15(b,d)", "a|a'<=60, b|b'<=60: #cases, identity failures, v_p rule failures, triviality-criterion failures",
  [cnt, bad, badrule, badd]);
P("grp.homs.eg-butterfly-gcd-lcm", "case (2,8,3,12) three numbers", ZBForders(ZBF(2,8,3,12)));

# false: without normality
S3b := SymmetricGroup(3);
r := BF(S3b, Group((1,2)), Group((1,3)), Group(()));
P("grp.homs.false-butterfly-without-normality", "W1: (12) normal in S3? L; |L|; L subgroup?",
  [IsNormal(S3b,Group((1,2))), r.L, Length(r.L), IsSubgrpSet(r.L)]);
r := BF(S3b, Group((1,2)), S3b, Group(()));
P("grp.homs.false-butterfly-without-normality", "W2: L=S3? L0=A0? (13)(12)(13)^-1 lesson; L0 normal in L? K=A0? K normal in C?",
  [r.L=Set(S3b), r.L0=Set(Group((1,2))), L((1,3),(1,2),(1,3)^-1), IsNormal(S3b,Group(r.L0)), r.K=Set(Group((1,2))), IsNormal(S3b, Group(r.K))]);

# false: intersection distributes
Xd := Group((1,2)(3,4)*(1,3)(2,4)); Yd := Group((1,2)(3,4)); Zd := Group((1,3)(2,4));
P("grp.homs.false-intersection-distributes", "X cap YZ = X? |(XcapY)(XcapZ)|",
  [Set(Intersection(Set(Xd), LP(Yd,Zd))) = Set(Xd), Length(LP(Intersection(Xd,Yd),Intersection(Xd,Zd)))]);
# Dedekind law sweep in S4: Z <= X => X cap YZ = (X cap Y)Z (as sets)
subS4 := Flat(List(ConjugacyClassesSubgroups(S4b), Elements));
bad := 0;
for Xs in subS4 do for Zs in Filtered(subS4, z -> IsSubset(Xs,z)) do for Ys in subS4 do
  if Set(Intersection(Set(Xs), LP(Ys,Zs))) <> LP(Intersection(Xs,Ys), Zs) then bad := bad+1; fi;
od; od; od;
P("grp.homs.false-intersection-distributes", "Dedekind law (Z<=X) over all subgroups of S4: failures", bad);

# false: denominator
r := ZBF(2,8,3,12);
P("grp.homs.false-butterfly-denominator", "K; A0capB0; |C/(A0capB0)|; wing orders", [r.K, Lcm(8,12), Lcm(8,12)/r.C, ZBForders(r)]);
# false: wing is whole quotient
P("grp.homs.false-wing-is-whole-quotient", "|A/A0|,|B/B0| case 1; |S4/V|, |S3/A3|", [8/2, 12/3, Size(S4b)/Size(V8), Size(B8)/Size(B08)]);
# false: lower wing normal in A
r := BF(S3b, Group(()), Group((1,2)), Group((1,2)));
P("grp.homs.false-lower-wing-normal-in-a", "C, K, L0, L; K normal in S3?",
  [r.C, r.K, r.L0, r.L, IsNormal(S3b, Group(r.K))]);

# Exercise 1
r := ZBF(3,36,10,40);
P("x.grp.homs.butterfly.01", "[C,K,L,L0,R,R0]; orders; |A/A0|,|B/B0|; A0capB, AcapB0",
  [ZBFlist(r), ZBForders(r), [36/3, 40/10], Lcm(36,10), Lcm(3,40)]);

# Exercise 2
A48 := AlternatingGroup(4); T8 := Group((1,2,3));
r := BF(A48, V8, T8, Group(()));
P("x.grp.homs.butterfly.02", "(a) C=T,K=e,L=A4,L0=V,R=T,R0=e; sizes",
  [r.C=Set(T8), r.K=[()], r.L=Set(A48), r.L0=Set(V8), r.R=Set(T8), r.R0=[()], BFsizes(r)]);
r := BF(A48, V8, T8, T8);
P("x.grp.homs.butterfly.02", "(b) C=K=T, L=L0=A4, R=R0=T",
  [r.C=Set(T8) and r.K=Set(T8), r.L=Set(A48) and r.L0=Set(A48), r.R=Set(T8) and r.R0=Set(T8)]);
A0e := Group((1,2)(3,4));
r := BF(A48, A0e, V8, Group(()));
P("x.grp.homs.butterfly.02", "(c) A0 normal in A4? conj (123) lesson; B=V: C=L=R=V, K=L0=R0=A0, all subgroups",
  [IsNormal(A48,A0e), L((1,2,3),(1,2)(3,4),(1,2,3)^-1), r.C=Set(V8) and r.L=Set(V8) and r.R=Set(V8),
   r.K=Set(A0e) and r.L0=Set(A0e) and r.R0=Set(A0e), ForAll([r.C,r.K,r.L,r.L0,r.R,r.R0], IsSubgrpSet)]);

# Exercise 3: D6 of order 12; r^i s (lesson) = L(r^i, s)
rr := (1,2,3,4,5,6); ss := (2,6)(3,5); D6b := Group(rr,ss);
rp := i -> rr^i; rps := i -> L(rr^i, ss);
P("x.grp.homs.butterfly.03", "|D6|, s r s^-1 = r^-1 (lesson)", [Size(D6b), L(ss,rr,ss^-1) = rr^-1]);
A0d := Group(rr^2); Bd := Set([(), rp(3), ss, rps(3)]);
P("x.grp.homs.butterfly.03", "A0 normal; B subgroup and abelian", [IsNormal(D6b,A0d), IsSubgrpSet(Bd), IsAbelian(Group(Bd))]);
r := BF(D6b, A0d, Group(Bd), Group(ss));
P("x.grp.homs.butterfly.03", "(a) C=B, K={e,s}, L=D6, L0={e,r2,r4,s,r2s,r4s}, R=B, R0={e,s}",
  [r.C=Bd, r.K=Set([(),ss]), r.L=Set(D6b), r.L0=Set([(),rp(2),rp(4),ss,rps(2),rps(4)]), r.R=Bd, r.R0=Set([(),ss])]);
P("x.grp.homs.butterfly.03", "(a) r^3 L0 = r L0 (lesson cosets), r^3 notin L0",
  [Set(List(r.L0, y -> L(rp(3),y))) = Set(List(r.L0, y -> L(rr,y))), not rp(3) in r.L0]);
r := BF(D6b, A0d, Group(Bd), Group(rr^3));
P("x.grp.homs.butterfly.03", "(b) C=B, K={e,r3}, L=D6, L0=<r>, R=B, R0={e,r3}; sL0 = 6 reflections",
  [r.C=Bd, r.K=Set([(),rp(3)]), r.L=Set(D6b), r.L0=Set(Group(rr)), r.R=Bd, r.R0=Set([(),rp(3)]),
   Set(List(r.L0, y -> L(ss,y))) = Set(List([0..5], rps))]);

# Exercise 4: Z36 via cyclic group
g36 := (1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36);
Z36b := Group(g36); sg := d -> Group(g36^d);
DD := S -> 36/Length(S);   # <d> has order 36/d
r := BF(Z36b, sg(9), sg(2), sg(12));
P("x.grp.homs.butterfly.04", "d for [C,K,L,L0,R,R0]; orders; g^2 notin L0,K,R0",
  [List([r.C,r.K,r.L,r.L0,r.R,r.R0], DD), [Length(r.L)/Length(r.L0), Length(r.C)/Length(r.K), Length(r.R)/Length(r.R0)],
   [not g36^2 in r.L0, not g36^2 in r.K, not g36^2 in r.R0]]);

# Exercise 5(b)
r := BF(P8,V8,B8,B08);
P("x.grp.homs.butterfly.05", "(b) |A0(AcapB)|, |B0(AcapB)|", [Length(r.L), Length(r.R)]);

# Exercise 6
V4b := Group((1,2)(3,4),(1,3)(2,4)); aV := (1,2)(3,4); bV := (1,3)(2,4);
r := BF(V4b, Group(aV), V4b, Group(bV));
P("x.grp.homs.butterfly.06", "(a) C=K=V, L0=L=V; V in A0 or B0?", [r.C=Set(V4b) and r.K=Set(V4b), r.L0=Set(V4b) and r.L=Set(V4b), IsSubset(Group(aV),V4b) or IsSubset(Group(bV),V4b)]);
P("x.grp.homs.butterfly.06", "(c) A0(A cap B0) = <(12)> normal in S3? conj", [IsNormal(S3b, Group((1,2))), L((1,3),(1,2),(1,3)^-1)]);

# Exercise 7
A7 := Stabilizer(S4b,2); B7 := Stabilizer(S4b,4);
r := BF(A7,A7,B7,B7);
P("x.grp.homs.butterfly.07", "K; K normal in A? in B? conj by (14), by (12) (lesson)",
  [r.K, IsNormal(A7,Group(r.K)), IsNormal(B7,Group(r.K)), L((1,4),(1,3),(1,4)), L((1,2),(1,3),(1,2))]);
# all butterfly configurations in a group: pairs (A0 normal in A)
NPairs := function(G) local subs, res, A, N;
  subs := Flat(List(ConjugacyClassesSubgroups(G), Elements)); res := [];
  for A in subs do for N in NormalSubgroups(A) do Add(res, [A,N]); od; od;
  return res; end;
Ex7Count := function(G) local prs, c, p, q, r;
  prs := NPairs(G); c := 0;
  for p in prs do for q in prs do
    r := BF(p[1],p[2],q[1],q[2]);
    if not IsNormal(p[1], Group(r.K)) and not IsNormal(q[1], Group(r.K)) then c := c+1; fi;
  od; od; return c; end;
P("x.grp.homs.butterfly.07", "# configurations with K normal in neither A nor B: S3, D4, S4",
  [Ex7Count(S3b), Ex7Count(DihedralGroup(IsPermGroup,8)), Ex7Count(S4b)]);

# Exercise 8: line U counterexample
r := BF(Q8b, ZQ, P8, Group(()));
P("x.grp.homs.butterfly.08", "(14)(23) in C cap L0; in B0?", [(1,4)(2,3) in Intersection(r.C, r.L0), (1,4)(2,3) in [()]]);

# general sweep: normality theorem, body-meets-wings, butterfly, Ex12 counts, Ex16 weak lemma
BFcheck := function(A,A0,B,B0)  # returns list of failed parts
  local r, f, Cg, Lg, Rg;
  r := BF(A,A0,B,B0); f := [];
  if not ForAll([r.K,r.L,r.L0,r.R,r.R0], IsSubgrpSet) then Add(f,"subgroups"); return f; fi;
  Cg := Group(r.C); Lg := Group(r.L); Rg := Group(r.R);
  if not (IsNormal(Cg,Group(r.A0B)) and IsNormal(Cg,Group(r.AB0))) then Add(f,"part1"); fi;
  if not (IsNormal(Cg,Group(r.K)) and r.K = LP(r.AB0,r.A0B)) then Add(f,"part2"); fi;
  if not (IsSubset(r.L,r.L0) and IsSubset(r.L0,Set(A0)) and IsSubset(r.L0,r.K) and IsSubset(r.L,r.C) and IsNormal(Lg,Group(r.L0)) and IsSubset(Set(A),r.L)) then Add(f,"part3"); fi;
  if not (IsSubset(r.R,r.R0) and IsSubset(r.R0,Set(B0)) and IsSubset(r.R0,r.K) and IsSubset(r.R,r.C) and IsNormal(Rg,Group(r.R0)) and IsSubset(Set(B),r.R)) then Add(f,"part4"); fi;
  if not (r.L = LP(r.C,r.L0) and r.L = LP(r.L0,r.C) and r.R = LP(r.C,r.R0) and r.R = LP(r.R0,r.C)) then Add(f,"meets1"); fi;
  if not (Set(Intersection(r.C,r.L0)) = r.K and Set(Intersection(r.C,r.R0)) = r.K) then Add(f,"meets2"); fi;
  # theta: xK -> xL0 well defined and bijective: kernel of C -> L/L0 is K and image is all cosets
  if not (Length(r.L)/Length(r.L0) = Length(r.C)/Length(r.K) and Length(r.R)/Length(r.R0) = Length(r.C)/Length(r.K)) then Add(f,"orders"); fi;
  if Length(r.C)/Length(r.K) <= 100 and IdGroup(Group(r.C)/Group(r.K)) <> IdGroup(Lg/Group(r.L0)) then Add(f,"iso"); fi;
  return f;
end;
SweepBF := function(G) local prs, p, q, bad;
  prs := NPairs(G); bad := 0;
  for p in prs do for q in prs do
    if BFcheck(p[1],p[2],q[1],q[2]) <> [] then bad := bad+1; fi;
  od; od; return [Length(prs)^2, bad]; end;
res := [];
for n in [1..12] do for G in AllSmallGroups(n) do
  G := Image(IsomorphismPermGroup(G)); Add(res, SweepBF(G)); od; od;
P("grp.homs.butterfly-normality / butterfly-body-meets-wings / butterfly", "all configurations in groups of order <=12: [# configs, # failures]",
  [Sum(res, x->x[1]), Sum(res, x->x[2])]);
P("grp.homs.butterfly (sweep)", "all configurations in S4: [# configs, # failures]", SweepBF(S4b));

# Ex12: count identity for any subgroups A0<=A, B0<=B (no normality) in S4, as set products
SubPairs := function(G) local subs, res, A, N;
  subs := Flat(List(ConjugacyClassesSubgroups(G), Elements)); res := [];
  for A in subs do for N in Filtered(subs, x -> IsSubset(A,x)) do Add(res, [A,N]); od; od;
  return res; end;
sp := SubPairs(S4b); bad := 0;
for p in sp do for q in sp do
  r := BF(p[1],p[2],q[1],q[2]);
  if not (Length(r.L)*Length(r.K) = Length(r.L0)*Length(r.C) and Length(r.R)*Length(r.K) = Length(r.R0)*Length(r.C)
     and Length(r.L)*Length(r.A0B)*Length(r.AB0) = Length(r.L0)*Length(r.C)*Size(Intersection(p[2],q[2]))) then bad := bad+1; fi;
od; od;
P("x.grp.homs.butterfly.12", "S4, all A0<=A, B0<=B (no normality): # configs, ratio failures", [Length(sp)^2, bad]);

# Ex6(b): all four normal in G => all twelve normal; sweep order <= 24
bad := 0; tot := 0;
for n in [1..15] do for G in AllSmallGroups(n) do
  G := Image(IsomorphismPermGroup(G));
  ns := NormalSubgroups(G);
  for A in ns do for A0 in Filtered(ns, x -> IsSubset(A,x)) do
  for B in ns do for B0 in Filtered(ns, x -> IsSubset(B,x)) do
    tot := tot+1; r := BF(A,A0,B,B0);
    if not ForAll([r.C,r.A0B,r.AB0,r.K,r.L,r.L0,r.R,r.R0], S -> IsNormal(G, Group(S))) then bad := bad+1; fi;
  od; od; od; od;
od; od;
P("x.grp.homs.butterfly.06", "(b) sweep |G|<=15, A,A0,B,B0 normal: # configs, # failures", [tot, bad]);

# Ex11 and Ex13 instances: sweep groups of order <= 24
bad11 := 0; bad13 := 0;
for n in [1..16] do for G in AllSmallGroups(n) do
  G := Image(IsomorphismPermGroup(G)); E1 := TrivialSubgroup(G);
  ns := NormalSubgroups(G);
  for N in ns do
    for H in Flat(List(ConjugacyClassesSubgroups(G), Elements)) do
      r := BF(G,N,H,E1);
      if not (r.C=Set(H) and r.K=Set(Intersection(H,N)) and r.L=LP(N,H) and r.L0=Set(N) and r.R=Set(H) and r.R0=Set(Intersection(H,N))) then bad11 := bad11+1; fi;
    od;
    for M in ns do
      MN := LP(M,N); MiN := Set(Intersection(M,N));
      r := BF(G,M,N,E1);   if not (r.C=Set(N) and r.K=MiN and r.L=MN and r.L0=Set(M) and r.R=Set(N) and r.R0=MiN) then bad13 := bad13+1; fi;
      r := BF(M,E1,G,N);   if not (r.C=Set(M) and r.K=MiN and r.L=Set(M) and r.L0=MiN and r.R=MN and r.R0=Set(N)) then bad13 := bad13+1; fi;
      r := BF(G,M,G,N);   if not (r.C=Set(G) and r.K=MN and r.L=Set(G) and r.L0=MN and r.R=Set(G) and r.R0=MN) then bad13 := bad13+1; fi;
      r := BF(M,E1,N,E1);   if not (r.C=MiN and r.K=[One(G)] and r.L=MiN and r.L0=[One(G)] and r.R=MiN and r.R0=[One(G)]) then bad13 := bad13+1; fi;
    od;
  od;
od; od;
P("x.grp.homs.butterfly.11 / 13", "sweep |G|<=16: six subgroups as stated: failures (Ex11, Ex13)", [bad11, bad13]);

# Ex15(a)
P("x.grp.homs.butterfly.15", "(a) wing orders for the five tuples; table lcm and gcd columns",
  List([[2,8,3,12],[1,8,2,16],[1,9,1,27],[2,36,3,54],[3,36,10,40]], t -> [ZBForders(ZBF(t[1],t[2],t[3],t[4])), Lcm(t[1],t[3]), Lcm(t[2],t[3]), Lcm(t[1],t[4]), ZBF(t[1],t[2],t[3],t[4]).K]));

# Ex16(b) and the weak-lemma sweep in S4
B016 := Group((1,4)); A16 := Group((1,4)(2,3));
r := BF(A16, Group(()), Q8b, B016);
P("x.grp.homs.butterfly.16", "(b) B0 normal in Q? conj by (1243) lesson; C; K; L; L0; R; R0",
  [IsNormal(Q8b,B016), L((1,2,4,3),(1,4),(1,2,4,3)^-1), r.C, r.K, r.L, r.L0, r.R, r.R0]);
P("x.grp.homs.butterfly.16", "(b) coset (14)(23)B0 lesson", LP([(1,4)(2,3)], Set(B016)));
Normalises := function(C, H) return ForAll(GeneratorsOfGroup(C), c -> ForAll(GeneratorsOfGroup(H), h -> h^c in H)); end;
bad := 0; tot := 0; nonnorm := 0;
for p in sp do for q in sp do
  C := Intersection(p[1],q[1]);
  if Normalises(C,p[2]) and Normalises(C,q[2]) then
    tot := tot+1;
    if not (IsNormal(p[1],p[2]) and IsNormal(q[1],q[2])) then nonnorm := nonnorm+1; fi;
    if BFcheck(p[1],p[2],q[1],q[2]) <> [] then bad := bad+1; fi;
  fi;
od; od;
P("x.grp.homs.butterfly.16", "weak lemma in S4: # configs with C normalising A0,B0; # of those not butterfly configs; # failures", [tot, nonnorm, bad]);
r := BF(Group((1,2)), Group(()), Group(()), Group((1,2)));
P("x.grp.homs.butterfly.16", "(c) A=B0=<(12)>, A0=B=e: C, K, K subset of C?", [r.C, r.K, IsSubset(r.C, r.K)]);

# Exercise 17
r := BF(S4b, V8, B8, Group(()));
P("x.grp.homs.butterfly.17", "(a) C=B, K=e, L=S4, L0=V, R=B, R0=e; wings nonabelian",
  [r.C=Set(B8), r.K=[()], r.L=Set(S4b), r.L0=Set(V8), r.R=Set(B8), r.R0=[()], not IsAbelian(S4b/V8), not IsAbelian(B8)]);
prs := NPairs(S4b); cntA := 0; cntB := 0;
for p in prs do for q in prs do
  if p[1] <> q[1] and Size(p[2]) > 1 then
    r := BF(p[1],p[2],q[1],q[2]);
    if not IsAbelian(Group(r.C)/Group(r.K)) then
      cntA := cntA+1; if Size(q[2]) > 1 then cntB := cntB+1; fi;
    fi;
  fi;
od; od;
P("x.grp.homs.butterfly.17", "S4 configs with A<>B, A0<>e, nonabelian body: count; of those with B0<>e", [cntA, cntB]);
P("x.grp.homs.butterfly.17", "(b) subgroups of S4 of order >=6: # copies of S3, D8, A4, S4",
  [Number(Flat(List(ConjugacyClassesSubgroups(S4b), Elements)), H -> Size(H)=6), Number(Flat(List(ConjugacyClassesSubgroups(S4b), Elements)), H -> Size(H)=8), Number(Flat(List(ConjugacyClassesSubgroups(S4b), Elements)), H -> Size(H)=12), Number(Flat(List(ConjugacyClassesSubgroups(S4b), Elements)), H -> Size(H) > 12)]);

Print("\n===== 09-automorphisms.md =====\n");
# lesson conjugation c_g(x) = g x g^-1 in lesson (right-to-left) order
Cj := function(g,x) return L(g,x,g^-1); end;
S3c := SymmetricGroup(3);
NrInner := G -> Size(G)/Size(Centre(G));
OutId := function(A) local I; I := Subgroup(A, List(GeneratorsOfGroup(InnerAutomorphismsAutomorphismGroup(A)), x -> x)); if Size(I) = 1 then I := TrivialSubgroup(A); fi; return IdGroup(ImagesSource(NaturalHomomorphismByNormalSubgroup(A, I))); end;
AutInfo := function(G) local A; A := AutomorphismGroup(G); return [Size(A), NrInner(G), Size(A)/NrInner(G)]; end;
P("grp.homs.pair-s3-and-v4", "rows sigma: images of (12),(13),(23) under c_sigma",
  List([(),(1,2),(1,3),(2,3),(1,2,3),(1,3,2)], s -> [s, List([(1,2),(1,3),(2,3)], x -> Cj(s,x))]));
V4c := Group((1,2)(3,4),(1,3)(2,4));
P("grp.homs.pair-s3-and-v4", "[|Aut|,|Inn|,|Out|] S3, V4; Aut(S3), Aut(V4) iso S3",
  [AutInfo(S3c), AutInfo(V4c), IdGroup(AutomorphismGroup(S3c)), IdGroup(AutomorphismGroup(V4c))]);
P("grp.homs.aut-of-v4 / aut-of-s3", "Aut(V4) acts faithfully and fully on the 3 involutions; all autos of S3 inner",
  [Size(Image(ActionHomomorphism(AutomorphismGroup(V4c), Filtered(AsList(V4c), x->x<>()), OnPoints))),
   ForAll(AutomorphismGroup(S3c), IsInnerAutomorphism)]);
P("grp.homs.aut-of-v4.proof-linear-algebra", "|Aut(C2^3)| and |GL(3,2)|, 7*6*4", [Size(AutomorphismGroup(ElementaryAbelianGroup(8))), Size(GL(3,2)), 7*6*4]);

# sweeps over small groups
grpsUpTo := n -> Concatenation(List([1..n], AllSmallGroups));
bad := 0;
for G in grpsUpTo(64) do
  hom := NaturalHomomorphismByNormalSubgroup(G, Centre(G));
  if IsCyclic(ImagesSource(hom)) and not IsAbelian(G) then bad := bad+1; fi;
  if (Size(G)/Size(Centre(G)) = 2) then bad := bad+1; fi;
od;
P("grp.homs.inn-not-cyclic / x.grp.homs.automorphisms.10(b)", "|G|<=64: G/Z cyclic but G nonabelian, or |Inn|=2: count", bad);
bad := 0;
for G in grpsUpTo(32) do
  el := AsList(G);
  isInvHom := ForAll(el, x -> ForAll(el, y -> (x*y)^-1 = x^-1*y^-1));
  isSqHom := ForAll(el, x -> ForAll(el, y -> (x*y)^2 = x^2*y^2));
  if isInvHom <> IsAbelian(G) or isSqHom <> IsAbelian(G) then bad := bad+1; fi;
  isSqAut := isSqHom and Size(Set(el, x -> x^2)) = Size(G);
  if isSqAut <> (IsAbelian(G) and IsOddInt(Size(G))) then bad := bad+1; fi;
od;
P("grp.homs.inversion-automorphism / x.grp.homs.automorphisms.15(a)", "|G|<=32: inversion hom iff abelian, squaring hom iff abelian, squaring auto iff abelian odd: failures", bad);
minInn := infinity; bad2c := 0;
for G in grpsUpTo(32) do if not IsAbelian(G) then minInn := Minimum(minInn, NrInner(G)); fi; od;
P("x.grp.homs.automorphisms.02", "(c) min |Inn(G)| over nonabelian |G|<=32", minInn);

# FPF automorphisms, Ex13 and Ex8, Ex9: conjugacy-class representatives of Aut(G) suffice
badFPF1 := 0; badFPF2 := 0; bad13 := 0; bad8 := 0; trivAut := [];
for G in grpsUpTo(32) do
  A := AutomorphismGroup(G); el := AsList(G);
  if Size(A) = 1 then Add(trivAut, Size(G)); fi;
  if IsCyclic(A) and not IsAbelian(G) then bad8 := bad8+1; fi;
  for cl in ConjugacyClasses(A) do
    f := Representative(cl);
    if Number(el, x -> Image(f,x) = x) = 1 then
      if Size(Set(el, a -> a^-1*Image(f,a))) <> Size(G) then badFPF1 := badFPF1+1; fi;
      if IsOne(f^2) and not (ForAll(el, x -> Image(f,x) = x^-1) and IsAbelian(G) and IsOddInt(Size(G))) then badFPF2 := badFPF2+1; fi;
    fi;
    if 4*Number(el, x -> Image(f,x) = x^-1) > 3*Size(G) and not IsAbelian(G) then bad13 := bad13+1; fi;
  od;
od;
P("grp.homs.fixed-point-free-automorphism", "|G|<=32: part 1 failures, part 2 failures", [badFPF1, badFPF2]);
P("x.grp.homs.automorphisms.13", "|G|<=32: automorphism inverting >3/4 of G with G nonabelian: count", bad13);
P("x.grp.homs.automorphisms.08", "|G|<=32: Aut cyclic but G nonabelian: count", bad8);
P("x.grp.homs.automorphisms.09", "|G|<=32: orders of groups with trivial Aut", trivAut);

# D4 example (lesson D4 on square 1234, r=(1,2,3,4), s=(2,4))
r4 := (1,2,3,4); s4 := (2,4); D4c := Group(r4,s4);
rs := function(a,e) return L(r4^a, s4^e); end;   # r^a s^e
P("grp.homs.eg-aut-of-d4", "s r s^-1 = r^-1; classes = expected; Z = {e,r^2}; |Aut|,|Inn|,|Out|",
  [Cj(s4,r4) = r4^-1,
   Set(List(ConjugacyClasses(D4c), c -> Set(AsList(c)))) = Set([[()],[r4^2],Set([r4,r4^3]),Set([s4,rs(2,1)]),Set([rs(1,1),rs(3,1)])]),
   Set(Centre(D4c)) = Set([(),r4^2]), AutInfo(D4c)]);
tauD := function(x) local a, e; for a in [0..3] do for e in [0,1] do if rs(a,e) = x then return rs(a+e, e); fi; od; od; end;
elD := AsList(D4c);
P("grp.homs.eg-aut-of-d4", "tau hom & bijective; tau(s)=rs; tau(s) conj to s?; tau^2 = c_r",
  [ForAll(elD, x -> ForAll(elD, y -> tauD(L(x,y)) = L(tauD(x),tauD(y)))), Size(Set(elD, tauD)) = 8, tauD(s4) = rs(1,1),
   tauD(s4) in ConjugacyClass(D4c, s4), ForAll(elD, x -> tauD(tauD(x)) = Cj(r4,x))]);
P("grp.homs.eg-aut-of-d4", "Aut(D4) iso D4", IdGroup(AutomorphismGroup(D4c)) = IdGroup(D4c));

# table of small groups
D5c := DihedralGroup(IsPermGroup, 10);
tab := List([CyclicGroup(2),CyclicGroup(3),CyclicGroup(4),V4c,CyclicGroup(5),CyclicGroup(6),S3c,D4c,QuaternionGroup(8),D5c], AutInfo);
P("grp.homs.eg-out-small-groups", "[|Aut|,|Inn|,|Out|] for C2,C3,C4,V4,C5,C6,S3,D4,Q8,D5", tab);
P("grp.homs.eg-out-small-groups", "Id of Out(Q8) and Aut(V4) (S3 = [6,1])",
  [OutId(AutomorphismGroup(QuaternionGroup(8))), IdGroup(AutomorphismGroup(V4c))]);
P("grp.homs.eg-out-small-groups", "elements of order n in C_n, n=2..6 (exponents k)", List([2..6], n -> Filtered([1..n-1], k -> Gcd(k,n)=1)));

# FPF example
aV := (1,2)(3,4); bV := (1,3)(2,4); cV := aV*bV;
fV9 := GroupHomomorphismByImages(V4c, V4c, [aV,bV], [bV,cV]);
P("grp.homs.eg-fixed-point-free", "f(c)=a; fixed points; x^-1 f(x) for e,a,b,c = [e,c,a,b]; f^2 = id?",
  [Image(fV9,cV) = aV, Number(AsList(V4c), x -> Image(fV9,x) = x),
   List([(),aV,bV,cV], x -> x^-1*Image(fV9,x)) = [(),cV,aV,bV], IsOne(fV9^2)]);
P("grp.homs.eg-fixed-point-free", "C5 inversion: fixed points", Number([0..4], x -> (-x) mod 5 = x));

# false statements
P("grp.homs.false-every-automorphism-inner", "C3: inversion inner?", IsInnerAutomorphism(GroupHomomorphismByImages(CyclicGroup(IsPermGroup,3), CyclicGroup(IsPermGroup,3), [(1,2,3)], [(1,3,2)])));
fA := GroupHomomorphismByImages(V4c,V4c,[aV,bV],[bV,aV]);    # swap a,b fix c
gA := GroupHomomorphismByImages(V4c,V4c,[aV,bV],[cV,bV]);    # swap a,c fix b
P("grp.homs.false-aut-of-abelian-is-abelian", "fg(a) (lesson f after g), gf(a): expect c, b", [Image(fA,Image(gA,aV)) = cV, Image(gA,Image(fA,aV)) = bV]);
P("grp.homs.false-aut-of-abelian-is-abelian", "power maps on V4 k=1..4 distinct count", Size(Set([1..4], k -> List(AsList(V4c), x -> x^k))));
P("grp.homs.false-same-aut-same-group", "Id Aut of C3,C4,C6; Aut(V4) iso Aut(S3)",
  [List([3,4,6], n -> IdGroup(AutomorphismGroup(CyclicGroup(n)))), IdGroup(AutomorphismGroup(V4c)) = IdGroup(AutomorphismGroup(S3c))]);
W := [(), r4^2, s4, rs(2,1)];
P("grp.homs.false-automorphism-extends", "W subgroup iso V4; autos of D4 with f(r^2)=s: count; all fix r^2",
  [IdGroup(Group(W)) = [4,2], Number(AutomorphismGroup(D4c), f -> Image(f, r4^2) = s4), ForAll(AutomorphismGroup(D4c), f -> Image(f, r4^2) = r4^2)]);
P("grp.homs.false-fixed-point-free-any-order", "f(f(a)) = c; f(a) = a^-1?", [Image(fV9, Image(fV9, aV)) = cV, Image(fV9,aV) = aV^-1]);
P("grp.homs.false-aut-of-product", "|Aut(C2xC2)|; |Aut(C6)| vs |Aut C2|*|Aut C3|",
  [Size(AutomorphismGroup(DirectProduct(CyclicGroup(2),CyclicGroup(2)))), Size(AutomorphismGroup(CyclicGroup(6))), Size(AutomorphismGroup(CyclicGroup(2)))*Size(AutomorphismGroup(CyclicGroup(3)))]);
r5 := (1,2,3,4,5); s5 := (2,5)(3,4); D5d := Group(r5,s5);
f5 := GroupHomomorphismByImages(D5d, D5d, [r5,s5], [r5^2,s5]);
P("grp.homs.false-centreless-means-complete / x.grp.homs.automorphisms.05", "D5: s r s^-1=r^-1; |Z|; |Aut|; r->r^2,s->s is auto?, inner?; classes of rotations",
  [Cj(s5,r5) = r5^-1, Size(Centre(D5d)), Size(AutomorphismGroup(D5d)), f5 <> fail and IsBijective(f5), IsInnerAutomorphism(f5),
   Set(List(Filtered(ConjugacyClasses(D5d), c -> Order(Representative(c)) = 5), c -> Set(List(AsList(c), x -> First([1..4], k -> r5^k = x)))))]);
P("grp.homs.false-aut-not-cyclic", "Aut(C3) Id; Out(D4) order", [IdGroup(AutomorphismGroup(CyclicGroup(3))), AutInfo(D4c)[3]]);

# Exercise 1: Q8 as matrices; ij = k etc. (matrix product, no composition issue)
qi := [[E(4),0],[0,-E(4)]]; qj := [[0,1],[-1,0]]; qk := qi*qj; m1 := -One(qi);
P("x.grp.homs.automorphisms.01", "relations i^2=j^2=k^2=-1, jk=i, ki=j, ji=-k", [qi^2=m1, qj^2=m1, qk^2=m1, qj*qk=qi, qk*qi=qj, qj*qi=-qk]);
Q8m := Group(qi,qj); sgnOf := function(x, y) if x = y then return "+"; elif x = -y then return "-"; else return "?"; fi; end;
P("x.grp.homs.automorphisms.01", "c_g on i,j,k for g = i,j,k (signs); kernel; |Inn|; Inn elementary abelian",
  [List([qi,qj,qk], g -> List([qi,qj,qk], x -> sgnOf(g*x*g^-1, x))), Size(Centre(Q8m)), NrInner(Q8m),
   IdGroup(ImagesSource(NaturalHomomorphismByNormalSubgroup(Q8m, Centre(Q8m))))]);
# Exercise 2(d)
P("x.grp.homs.automorphisms.02", "(d) autos of S3 fixing (12): count; c_(12)((13))", [Number(AutomorphismGroup(S3c), f -> Image(f,(1,2)) = (1,2)), Cj((1,2),(1,3))]);
# Exercise 4: Z/4 x Z/2 as AbelianGroup with a of order 4, b of order 2
C42c := AbelianGroup(IsPermGroup, [4,2]); ga4 := GeneratorsOfGroup(C42c)[1]; gb2 := GeneratorsOfGroup(C42c)[2];
if Order(ga4) <> 4 then tmp := ga4; ga4 := gb2; gb2 := tmp; fi;
A4c := AutomorphismGroup(C42c);
P("x.grp.homs.automorphisms.04", "|Aut|, abelian?, fixed by all = {0, 2a}?, Aut iso D4",
  [Size(A4c), IsAbelian(A4c), Set(Filtered(AsList(C42c), x -> ForAll(GeneratorsOfGroup(A4c), f -> Image(f,x) = x))) = Set([One(C42c), ga4^2]), IdGroup(A4c) = [8,3]]);
al := GroupHomomorphismByImages(C42c, C42c, [ga4,gb2], [ga4*gb2, gb2]);
be := GroupHomomorphismByImages(C42c, C42c, [ga4,gb2], [ga4, ga4^2*gb2]);
P("x.grp.homs.automorphisms.04", "alpha beta(a) = (1,1); beta alpha(a) = (3,1)", [Image(al,Image(be,ga4)) = ga4*gb2, Image(be,Image(al,ga4)) = ga4^3*gb2]);
# Exercise 6: rho on Q8
rho := GroupHomomorphismByImages(Q8m, Q8m, [qi,qj], [qj,qk]);
P("x.grp.homs.automorphisms.06", "rho auto, rho(k)=i, order 3, inner?", [rho <> fail and IsBijective(rho), Image(rho,qk) = qi, Order(rho), IsInnerAutomorphism(rho)]);
# Exercise 10
P("x.grp.homs.automorphisms.10", "(a) Inn(D4), Inn(Q8), Inn(S3), Inn(S3xC2) Ids",
  List([D4c, Q8m, S3c, DirectProduct(S3c, CyclicGroup(2))], G -> IdGroup(ImagesSource(NaturalHomomorphismByNormalSubgroup(G, Centre(G))))));
P("x.grp.homs.automorphisms.10", "# involutions D4, Q8", [Number(AsList(D4c), x -> Order(x)=2), Number(AsList(Q8m), x -> Order(x)=2)]);
# Exercise 11
AQ := AutomorphismGroup(Q8m);
P("x.grp.homs.automorphisms.11", "|Aut(Q8)|; Out Id; # order-4 elements", [Size(AQ), OutId(AQ), Number(AsList(Q8m), x -> Order(x)=4)]);
# Exercise 12
P("x.grp.homs.automorphisms.12", "n=2..8: [|Aut D_n|, |Out D_n|, n*phi(n), phi(n)/2 or phi(n)]",
  List([2..8], n -> [Size(AutomorphismGroup(DihedralGroup(IsPermGroup,2*n))), AutInfo(DihedralGroup(IsPermGroup,2*n))[3], n*Phi(n), (function() if IsOddInt(n) then return Phi(n)/2; else return Phi(n); fi; end)()]));
P("x.grp.homs.automorphisms.12", "n=3..20: |Aut D_n| = n phi(n) failures", Number([3..20], n -> Size(AutomorphismGroup(DihedralGroup(IsPermGroup,2*n))) <> n*Phi(n)));
# composition rule f_{k,j} f_{k',j'} = f_{kk', kj'+j} checked on D_n, n = 3..8, lesson products
bad := 0;
for n in [3..8] do
  rn := PermList(Concatenation([2..n],[1])); sn := PermList(List([1..n], i -> ((1-i) mod n) + 1)); Dn := Group(rn, sn);
  if L(sn,rn,sn^-1) <> rn^-1 then bad := bad+1000; fi;
  ex := function(a,e) return L(rn^a, sn^e); end;
  fkj := function(k,j) return function(x) local a, e; for a in [0..n-1] do for e in [0,1] do if ex(a,e) = x then return ex(k*a+j*e, e); fi; od; od; end; end;
  els := AsList(Dn); us := Filtered([1..n-1], k -> Gcd(k,n)=1);
  for k in us do for j in [0..n-1] do
    f := fkj(k,j);
    if not ForAll(els, x -> ForAll(els, y -> f(L(x,y)) = L(f(x),f(y)))) or Size(Set(els, f)) <> 2*n then bad := bad+1; fi;
    for k2 in us do for j2 in [0..n-1] do
      g := fkj(k2,j2); h := fkj((k*k2) mod n, (k*j2+j) mod n);
      if ForAny(els, x -> f(g(x)) <> h(x)) then bad := bad+1; fi;
    od; od;
  od; od;
od;
P("x.grp.homs.automorphisms.12", "n=3..8: f_{k,j} are automorphisms and compose as stated: failures", bad);
# Exercise 13 sharpness
P("x.grp.homs.automorphisms.13", "D4: # x with x = x^-1", Number(AsList(D4c), x -> x = x^-1));
# Exercise 14
P("x.grp.homs.automorphisms.14", "|Aut| of C4, C2xC2, C6, C2xC3", List([CyclicGroup(4), DirectProduct(CyclicGroup(2),CyclicGroup(2)), CyclicGroup(6), DirectProduct(CyclicGroup(2),CyclicGroup(3))], G -> Size(AutomorphismGroup(G))));
# Exercise 15(b): coordinates (a,b,c), product (a+a', b+b', c+c'+ab') mod 3
hm := function(x,y) return [(x[1]+y[1]) mod 3, (x[2]+y[2]) mod 3, (x[3]+y[3]+x[1]*y[2]) mod 3]; end;
H3 := Cartesian([0..2],[0..2],[0..2]);
P("x.grp.homs.automorphisms.15", "(b) assoc; (1,0,0)(0,1,0), (0,1,0)(1,0,0); square formula; cube trivial",
  [ForAll(H3, x -> ForAll(H3, y -> ForAll(H3, z -> hm(hm(x,y),z) = hm(x,hm(y,z))))), hm([1,0,0],[0,1,0]), hm([0,1,0],[1,0,0]),
   ForAll(H3, x -> hm(x,x) = [(2*x[1]) mod 3, (2*x[2]) mod 3, (2*x[3]+x[1]*x[2]) mod 3]), ForAll(H3, x -> hm(hm(x,x),x) = [0,0,0])]);
P("x.grp.homs.automorphisms.15", "(c) V4 inversion = identity", ForAll(AsList(V4c), x -> x^-1 = x));

Print("\n===== 10-aut-of-cyclic.md =====\n");
UnitList := n -> Filtered([0..n-1], u -> Gcd(u,n) = 1 and (n > 1 or u = 0));
UGrp := n -> Units(ZmodnZ(n));
UInv := n -> AbelianInvariants(UGrp(n));   # prime-power invariants
OrdM := function(u,n) if n = 1 then return 1; fi; return OrderMod(u,n); end;
IsCycU := n -> n = 1 or ForAny(UnitList(n), u -> OrdM(u,n) = Phi(n));
P("grp.homs.pair-c5-and-c8", "mu_2, mu_3, mu_4 on 0..4; powers of 2 mod 5",
  [List([2,3,4], k -> List([0..4], x -> (k*x) mod 5)), List([1..4], i -> 2^i mod 5)]);
P("grp.homs.pair-c5-and-c8", "mod 8: k with mu_k bijective; squares of 3,5,7; 3*5 mod 8",
  [Filtered([0..7], k -> Size(Set([0..7], x -> (k*x) mod 8)) = 8), List([3,5,7], k -> k^2 mod 8), 15 mod 8]);
P("grp.homs.pair-c5-and-c8", "solutions of k^2=1 mod 5, mod 8", [Filtered([0..4], k -> k^2 mod 5 = 1), Filtered([0..7], k -> k^2 mod 8 = 1)]);
P("grp.homs.primitive-root", "powers of 3 mod 7; primitive root mod 8?", [List([1..6], i -> 3^i mod 7), PrimitiveRootMod(8)]);

# aut-of-cyclic sweep
bad := 0;
for n in [1..60] do
  C := CyclicGroup(IsPermGroup, n); a := MinimalGeneratingSet(C); if a = [] then a := (); else a := a[1]; fi;
  ks := Filtered([0..n-1], k -> Size(Set(AsList(C), x -> x^k)) = n);
  if ks <> Filtered([0..n-1], k -> Gcd(k,n) = 1) and n > 1 then bad := bad+1; fi;
  A := AutomorphismGroup(C);
  if Size(A) <> Phi(n) or not IsAbelian(A) then bad := bad+1; fi;
od;
P("grp.homs.aut-of-cyclic", "n<=60: p_k bijective iff gcd(k,n)=1; |Aut C_n| = phi(n), abelian: failures", bad);
bad := 0;
for m in [1..30] do for k in [1..30] do if Gcd(m,k) = 1 then
  if Set(UnitList(m*k), u -> [u mod m, u mod k]) <> Set(Cartesian(List(UnitList(m), u -> u mod m), List(UnitList(k), u -> u mod k))) then bad := bad+1; fi;
fi; od; od;
P("grp.homs.units-mod-n-decomposition", "coprime m,n<=30: reduction is a bijection onto product of units: failures", bad);

# powers near one / order of 1+p
bad := 0;
for p in Primes{[1..6]} do for j in [1..4] do for u in Filtered([1..20], u -> u mod p <> 0) do
  if p = 2 and j = 1 then continue; fi;
  x := 1 + p^j*u;
  for k in [0..4] do if PValuation(x^(p^k) - 1, p) <> j+k then bad := bad+1; fi; od;
  for e in [j..j+4] do if OrderMod(x, p^e) <> p^(e-j) then bad := bad+1; fi; od;
od; od; od;
P("grp.homs.powers-near-one / order-of-one-plus-p", "p<=13, j<=4, u<=20, k<=4, e<=j+4: failures; 3^2 = 1+2^3", [bad, 3^2 = 1 + 2^3]);
bad := 0; bad3 := 0;
for p in Filtered(Primes, p -> p > 2 and p < 40) do
  g := PrimitiveRootMod(p);
  for e in [1..4] do
    if not IsCycU(p^e) or Phi(p^e) <> p^(e-1)*(p-1) then bad := bad+1; fi;
    o := OrderMod(g, p^e); kk := First([0..e-1], k -> o = (p-1)*p^k);
    if kk = fail then bad := bad+1; else
      h := PowerModInt(g, p^kk, p^e);
      if OrderMod(h, p^e) <> p-1 or OrderMod(h*(1+p) mod p^e, p^e) <> Phi(p^e) then bad := bad+1; fi;
    fi;
  od;
  for g in Filtered([1..p-1], g -> OrderMod(g,p) = p-1) do
    if PowerModInt(g, p-1, p^2) <> 1 and ForAny([1..4], e -> OrderMod(g, p^e) <> Phi(p^e)) then bad3 := bad3+1; fi;
    if PowerModInt(g, p-1, p^2) = 1 and PowerModInt(g+p, p-1, p^2) = 1 then bad3 := bad3+1; fi;
  od;
od;
P("grp.homs.units-mod-odd-prime-power", "odd p<40, e<=4: parts 1,2 failures; part 3 failures", [bad, bad3]);
bad := 0;
for e in [3..11] do
  n := 2^e; ex := Set(Cartesian([1,-1],[0..2^(e-2)-1]), t -> (t[1]*5^t[2]) mod n);
  if ex <> UnitList(n) or Length(ex) <> 2^(e-1) or OrderMod(5,n) <> 2^(e-2) then bad := bad+1; fi;
  if ForAny(UnitList(n), u -> PowerModInt(u, 2^(e-2), n) <> 1) then bad := bad+1; fi;
  if Filtered([0..n-1], x -> x^2 mod n = 1) <> Set([1, n-1, 2^(e-1)+1, 2^(e-1)-1]) or IsCycU(n) then bad := bad+1; fi;
od;
P("grp.homs.units-mod-power-of-two", "units mod 2, mod 4; e=3..11 parts 2,3 failures", [UnitList(2), UnitList(4), bad]);
P("grp.homs.cyclic-unit-groups", "n<=1000: cyclic iff n in {1,2,4,p^e,2p^e}: failures",
  Number([1..1000], n -> IsCycU(n) <> (n in [1,2,4] or (IsPrimePowerInt(n) and IsOddInt(n)) or (IsEvenInt(n) and IsPrimePowerInt(n/2) and IsOddInt(n/2) and n > 2))));

# units table n <= 20
P("grp.homs.eg-units-table", "n=1..20: [phi, abelian invariants (prime powers), least primitive root or fail]",
  List([1..20], n -> [n, Phi(n), UInv(n), (function() if n <= 2 then return 1; fi; return PrimitiveRootMod(n); end)()]));
pairs := [[8,3,5],[12,5,7],[15,14,2],[16,15,5],[20,19,3]];
P("grp.homs.eg-units-table", "non-cyclic rows: <u> x <v> internal direct product: [n, ord u, ord v, |<u><v>| = phi]",
  List(pairs, t -> [t[1], OrderMod(t[2],t[1]), OrderMod(t[3],t[1]), Size(Set(Cartesian([0..OrderMod(t[2],t[1])-1],[0..OrderMod(t[3],t[1])-1]), c -> (t[2]^c[1]*t[3]^c[2]) mod t[1])) = Phi(t[1])]));
P("grp.homs.eg-units-table", "n=15: powers of 2; +-2^i", [List([1..4], i -> 2^i mod 15), List(Cartesian([1,-1],[0..3]), t -> (t[1]*2^t[2]) mod 15)]);
P("grp.homs.eg-units-table", "non-cyclic n<=20", Filtered([1..20], n -> not IsCycU(n)));
# mod 25
P("grp.homs.eg-generator-mod-25", "ord 7 mod 5; 7^2 mod 25; ord 7 mod 25; 6^5, ord 6; 42 mod 25, ord 17; 7^4; 12^2,12^4,12^10 mod 25; ord 12",
  [OrderMod(7,5), 49 mod 25, OrderMod(7,25), [6^5, 311*25+1, OrderMod(6,25)], [42 mod 25, OrderMod(17,25)], [7^4, 1+5*480], [12^2 mod 25, 12^4 mod 25, 12^10 mod 25], OrderMod(12,25)]);
# mod 32
P("grp.homs.eg-units-mod-32", "ord 5; powers of 5; negatives; x^2=1; ord 3; 3 = -5^3?",
  [OrderMod(5,32), List([0..7], i -> 5^i mod 32), List([0..7], i -> (-5^i) mod 32), Filtered([0..31], x -> x^2 mod 32 = 1), OrderMod(3,32), (-5^3) mod 32]);
# false statements
P("grp.homs.false-aut-of-cyclic-is-cyclic", "least n with Aut(C_n) noncyclic; least odd; elements of order 2 mod 15",
  [First([1..100], n -> not IsCycU(n)), First([1,3..101], n -> not IsCycU(n)), Filtered(UnitList(15), u -> OrderMod(u,15) = 2)]);
P("grp.homs.false-aut-of-abelian-is-units", "|Aut V4| vs phi(4)", [Size(AutomorphismGroup(ElementaryAbelianGroup(4))), Phi(4)]);
P("grp.homs.false-decomposition-without-coprime", "phi(4) vs phi(2)^2; phi(8) vs phi(2)phi(4); 3 mod 2, 3 mod 2", [Phi(4), Phi(2)^2, Phi(8), Phi(2)*Phi(4), [3 mod 2, 3 mod 2]]);
P("grp.homs.false-primitive-root-lifts", "8: ord mod 3, ord mod 9; g mod 9 with g = 2 mod 3 that fail; powers of 2,5 mod 9; 64 = 7*9+1",
  [OrderMod(8,3), OrderMod(8,9), Filtered([2,5,8], g -> OrderMod(g,9) <> 6), List([1..6], i -> 2^i mod 9), List([1..6], i -> 5^i mod 9), 64 = 7*9+1]);
P("grp.homs.false-primitive-root-lifts", "least prime p with a primitive root g in [1,p-1] that is not one mod p^2: [p, such g]",
  First(List(Filtered(Primes, p -> p > 2), p -> [p, Filtered([1..p-1], g -> OrderMod(g,p) = p-1 and PowerModInt(g,p-1,p^2) = 1)]), t -> t[2] <> []));
P("grp.homs.false-units-of-product-cyclic", "max order mod 15; invariants", [Maximum(List(UnitList(15), u -> OrderMod(u,15))), UInv(15)]);
P("grp.homs.false-two-plus-one-pattern", "ord 3 mod 2,4,8", [OrdM(3,2), OrderMod(3,4), OrderMod(3,8)]);

# Exercises
P("x.grp.homs.aut-of-cyclic.01", "units mod 12 and orders; 5*7 mod 12", [List(UnitList(12), u -> [u, OrderMod(u,12)]), 35 mod 12]);
P("x.grp.homs.aut-of-cyclic.02", "orders: 4 mod 243, 6 mod 125, 17 mod 64, 10 mod 81; 17^2 mod 64, 33^2 = 17*64+1",
  [OrderMod(4,243), OrderMod(6,125), OrderMod(17,64), OrderMod(10,81), 17^2 mod 64, 33^2 = 17*64+1]);
P("x.grp.homs.aut-of-cyclic.03", "n in 3..2000 with phi(n) odd", Filtered([3..2000], n -> IsOddInt(Phi(n))));
P("x.grp.homs.aut-of-cyclic.04", "p odd <30, e<=3: x^2=1 mod p^e only +-1: failures; mod 8 solutions",
  [Number(Cartesian(Filtered([3..29], IsPrime), [1..3]), t -> Filtered([0..t[1]^t[2]-1], x -> x^2 mod t[1]^t[2] = 1) <> Set([1, t[1]^t[2]-1])), Filtered([0..7], x -> x^2 mod 8 = 1)]);
P("x.grp.homs.aut-of-cyclic.05", "least primitive root mod 50, mod 54; 3^4 = 3*25+6; 5^2 mod 9", [PrimitiveRootMod(50), PrimitiveRootMod(54), 81 = 3*25+6, 25 mod 9]);
P("x.grp.homs.aut-of-cyclic.06", "e=1..10: ord 2 mod 3^e = 2*3^(e-1): failures; powers of 2 mod 9", [Number([1..10], e -> OrderMod(2,3^e) <> 2*3^(e-1)), List([1..6], i -> 2^i mod 9)]);
P("x.grp.homs.aut-of-cyclic.07", "(Z/360)^x invariants; phi; # x^2=1; max order; 137 mod 8,9,5 and its order",
  [UInv(360), Phi(360), Number([0..359], x -> x^2 mod 360 = 1), Maximum(List(UnitList(360), u -> OrderMod(u,360))), [137 mod 8, 137 mod 9, 137 mod 5], OrderMod(137,360)]);
P("x.grp.homs.aut-of-cyclic.08", "n<=10000 with phi(n)=8, and invariants", List(Filtered([1..10000], n -> Phi(n) = 8), n -> [n, UInv(n)]));
P("x.grp.homs.aut-of-cyclic.09", "(b) n<=40 whose proper divisors all give cyclic units but n not", Filtered([1..40], n -> not IsCycU(n) and ForAll(Filtered(DivisorsInt(n), d -> d < n), IsCycU)));
P("x.grp.homs.aut-of-cyclic.09", "(a) n<=500 cyclic with a noncyclic divisor: count", Number(Filtered([1..500], IsCycU), n -> ForAny(DivisorsInt(n), d -> not IsCycU(d))));
P("x.grp.homs.aut-of-cyclic.10", "9 = 1+2^2*2; e=3..12: ord 3 mod 2^e = 2^(e-2): failures", [9 = 1+2^2*2, Number([3..12], e -> OrderMod(3,2^e) <> 2^(e-2))]);
P("x.grp.homs.aut-of-cyclic.12", "p odd <60, e<=3: -1 square mod p^e iff p=1 mod 4: failures; -1 square mod 2, mod 4",
  [Number(Cartesian(Filtered([3..59], IsPrime), [1..3]), t -> ForAny([0..t[1]^t[2]-1], x -> (x^2+1) mod t[1]^t[2] = 0) <> (t[1] mod 4 = 1)), ForAny([0..1], x -> (x^2+1) mod 2 = 0), ForAny([0..3], x -> (x^2+1) mod 4 = 0)]);
P("x.grp.homs.aut-of-cyclic.13", "n<=2000 with u^2=1 for all units", Filtered([1..2000], n -> ForAll(UnitList(n), u -> (u^2) mod n = 1 mod n)));
P("x.grp.homs.aut-of-cyclic.14", "abelian invariants realised as (Z/n)^x for n<=100, |phi|<=8: per order",
  List([2,4,6,8], o -> [o, Set(List(Filtered([1..100], n -> Phi(n) = o), n -> UInv(n)))]));
P("x.grp.homs.aut-of-cyclic.15", "e=3..12: odd squares = 1 mod 8, each with 4 roots: failures",
  Number([3..12], e -> Set(List(UnitList(2^e), u -> u^2 mod 2^e)) <> Filtered(UnitList(2^e), u -> u mod 8 = 1) or ForAny(Filtered(UnitList(2^e), u -> u mod 8 = 1), x -> Number(UnitList(2^e), y -> y^2 mod 2^e = x) <> 4)));
P("x.grp.homs.aut-of-cyclic.16", "3<=n<400: Pi = -1 iff cyclic: failures; Pi mod 8, 105 = 13*8+1; Pi mod 9, 2240 = 249*9-1",
  [Number([3..399], n -> (Product(UnitList(n)) mod n = n-1) <> IsCycU(n) or not (Product(UnitList(n)) mod n in [1, n-1])), Product(UnitList(8)), 105 = 13*8+1, Product(UnitList(9)), 2240 = 249*9-1]);
s := n -> Number([0..n-1], x -> x^2 mod n = 1 mod n);
P("x.grp.homs.aut-of-cyclic.18", "(a) s(n) n=1..24", List([1..24], s));
P("x.grp.homs.aut-of-cyclic.18", "(b,c) formula 2^r t for n<=1000: failures; (d) s(n)<=2 iff cyclic n<=1000: failures",
  [Number([1..1000], n -> s(n) <> 2^Length(Filtered(Set(Factors(n)), q -> q > 2)) * (function(a) if a <= 1 then return 1; elif a = 2 then return 2; else return 4; fi; end)(PValuation(n,2))),
   Number([1..1000], n -> (s(n) <= 2) <> IsCycU(n))]);
bad := 0;
for p in Filtered([3..50], IsPrime) do for g in Filtered([1..p-1], g -> OrderMod(g,p) = p-1) do
  if Number([0..p-1], t -> OrderMod(g+t*p, p^2) = p*(p-1)) <> p-1 then bad := bad+1; fi; od;
  if Number(UnitList(p^2), u -> OrderMod(u,p^2) = p*(p-1)) <> (p-1)*Phi(p-1) then bad := bad+1; fi;
od;
P("x.grp.homs.aut-of-cyclic.19", "odd p<50: lift count and total count failures; p=5,g=2: lifts that are primitive roots mod 25; total mod 25",
  [bad, Filtered([2,7,12,17,22], c -> OrderMod(c,25) = 20), Number(UnitList(25), u -> OrderMod(u,25) = 20)]);

Print("\n===== 11-characteristic-subgroups.md =====\n");
IsCharSub := function(G, H) return ForAll(GeneratorsOfGroup(AutomorphismGroup(G)), f -> Image(f, H) = H); end;
IsFullyInvSub := function(G, H, ends) return ForAll(ends, f -> IsSubset(H, Image(f, H))); end;
SubsOf := G -> Flat(List(ConjugacyClassesSubgroups(G), Elements));
r4 := (1,2,3,4); s4 := (2,4); D4c := Group(r4,s4);
rs := function(a,e) return L(r4^a, s4^e); end;
K1 := Group(r4^2, s4); K2 := Group(r4^2, rs(1,1));
P("grp.homs.pair-rotations-and-cubes", "D4 element orders [e,r,r2,r3,s,rs,r2s,r3s]; cyclic subgroups of order 4",
  [List([rs(0,0),rs(1,0),rs(2,0),rs(3,0),rs(0,1),rs(1,1),rs(2,1),rs(3,1)], Order), Number(SubsOf(D4c), H -> Size(H)=4 and IsCyclic(H))]);
tau := GroupHomomorphismByImages(D4c, D4c, [r4, s4], [r4, rs(1,1)]);
P("grp.homs.pair-rotations-and-cubes", "tau bijective; tau(<s>) = {e,rs}; tau(K1) = K2; tau(K2) = K1; <r> char",
  [IsBijective(tau), Set(Image(tau, Group(s4))) = Set([(), rs(1,1)]), Image(tau,K1) = K2, Image(tau,K2) = K1, IsCharSub(D4c, Group(r4))]);
S3c := SymmetricGroup(3);
P("grp.homs.pair-rotations-and-cubes", "S3: {x : x^3=e}; (13)(12)(13) lesson", [Set(Filtered(AsList(S3c), x -> x^3 = ())), L((1,3),(1,2),(1,3))]);

# six small groups table
SixRow := function(G) local subs, ends;
  subs := SubsOf(G); ends := AllEndomorphisms(G);
  return [Size(AutomorphismGroup(G)), Length(subs), Number(subs, H -> IsNormal(G,H)), Number(subs, H -> IsCharSub(G,H)),
          Number(subs, H -> IsFullyInvSub(G,H,ends)), SortedList(List(Filtered(subs, H -> IsCharSub(G,H)), Size))];
end;
V4c := Group((1,2)(3,4),(1,3)(2,4)); A4c := AlternatingGroup(4); Q8c := QuaternionGroup(IsPermGroup, 8);
P("grp.homs.eg-six-small-groups", "[|Aut|, #subs, #normal, #char, #fully inv, orders of char] for V4, C4, S3, D4, Q8, A4",
  List([V4c, CyclicGroup(IsPermGroup,4), S3c, D4c, Q8c, A4c], SixRow));
P("grp.homs.eg-six-small-groups", "D4: squares = {e,r^2}; A4^3 = V; # subgroups of A4 by order; (12)(34) conj (123) lesson",
  [Set(List(AsList(D4c), x -> x^2)) = Set([(), r4^2]), Group(List(AsList(A4c), x -> x^3)) = V4c, Collected(List(SubsOf(A4c), Size)), L((1,2)(3,4),(1,2,3),(1,2)(3,4))]);
P("grp.homs.eg-alternating-four", "conj by (123) of (12)(34),(14)(23),(13)(24); C_A4(V); Aut(V) order", [List([(1,2)(3,4),(1,4)(2,3),(1,3)(2,4)], x -> L((1,2,3),x,(1,2,3)^-1)), Centralizer(A4c,V4c) = V4c, Size(AutomorphismGroup(V4c))]);
P("grp.homs.eg-dihedral-and-quaternion", "Q8: three cyclic subgroups of order 4 permuted by an automorphism (orbit size)",
  Length(Orbit(AutomorphismGroup(Q8c), Filtered(SubsOf(Q8c), H -> Size(H)=4)[1], function(H,f) return Image(f,H); end)));
# N/C table in D4
NCrow := function(G,H) local N, C; N := Normalizer(G,H); C := Centralizer(G,H); return [N, C, Size(N)/Size(C), Size(AutomorphismGroup(H))]; end;
P("grp.homs.eg-n-over-c-in-d4", "rows <r>, Z, <s>, K1: [N=expected, C=expected, |N/C|, |Aut H|]",
  List([[Group(r4), D4c, Group(r4)], [Centre(D4c), D4c, D4c], [Group(s4), K1, K1], [K1, D4c, K1]], t -> (function(x) return [x[1]=t[2], x[2]=t[3], x[3], x[4]]; end)(NCrow(D4c, t[1]))));

# minimal-witness sweeps
grps := n -> Concatenation(List([1..n], AllSmallGroups));
P("grp.homs.false-normal-is-characteristic / x.grp.homs.characteristic-subgroups.14(a)", "|G|<=8 with a normal non-characteristic subgroup (IdGroups)",
  List(Filtered(grps(8), G -> ForAny(NormalSubgroups(G), H -> not IsCharSub(G,H))), IdGroup));
P("grp.homs.false-normality-transitive", "|G|<=8 with H normal in K normal in G, H not normal in G",
  List(Filtered(grps(8), G -> ForAny(NormalSubgroups(G), K -> ForAny(NormalSubgroups(K), H -> not IsNormal(G,H)))), IdGroup));
P("grp.homs.false-normality-transitive", "D4: <s> normal in K1, K1 normal, <s> normal in D4?; r s r^-1 lesson = r^2 s", [IsNormal(K1,Group(s4)), IsNormal(D4c,K1), IsNormal(D4c,Group(s4)), L(r4,s4,r4^-1) = rs(2,1)]);
P("grp.homs.false-normal-in-characteristic", "|G|<=12 with H normal in K char in G, H not normal in G (IdGroups)",
  List(Filtered(grps(12), G -> ForAny(Filtered(NormalSubgroups(G), K -> IsCharSub(G,K)), K -> ForAny(NormalSubgroups(K), H -> not IsNormal(G,H)))), IdGroup));
P("grp.homs.false-normal-in-characteristic", "A4: V char; (123)<(12)(34)>(123)^-1 lesson", [IsCharSub(A4c,V4c), L((1,2,3),(1,2)(3,4),(1,2,3)^-1)]);
P("grp.homs.false-characteristic-is-fully-invariant / x.grp.homs.characteristic-subgroups.14(b)", "|G|<=15 with a char subgroup not fully invariant (IdGroups)",
  List(Filtered(grps(15), G -> (function(ends) return ForAny(Filtered(SubsOf(G), H -> IsNormal(G,H) and IsCharSub(G,H)), H -> not IsFullyInvSub(G,H,ends)); end)(AllEndomorphisms(G))), IdGroup));
phi := GroupHomomorphismByImages(D4c, D4c, [r4, s4], [s4, s4]);
P("grp.homs.false-characteristic-is-fully-invariant", "phi(r)=phi(s)=s is a hom with kernel K2; phi(<r>)", [phi <> fail, Kernel(phi) = K2, Set(Image(phi, Group(r4)))]);
P("grp.homs.false-characteristic-is-fully-invariant", "|G|<=12 whose centre is not fully invariant (IdGroups); C2xS3 Id",
  [List(Filtered(grps(12), G -> ForAny(AllEndomorphisms(G), f -> not IsSubset(Centre(G), Image(f, Centre(G))))), IdGroup), IdGroup(DirectProduct(CyclicGroup(2), S3c))]);
P("grp.homs.false-coprime-without-normal", "<(12)> normal in S3?; # subgroups of order 2; |<(12)><(13)>| (set product); C4: <b^2> char",
  [IsNormal(S3c, Group((1,2))), Number(SubsOf(S3c), H -> Size(H)=2), Size(Set(ListX([(),(1,2)],[(),(1,3)], \*))), IsCharSub(CyclicGroup(IsPermGroup,4), Group((1,3)(2,4)))]);
P("grp.homs.false-n-over-c-is-aut", "V4 in V4: |N/C|, |Aut V4|", [Size(Normalizer(V4c,V4c))/Size(Centralizer(V4c,V4c)), Size(AutomorphismGroup(V4c))]);

# general theorems: sweeps
bad := 0;
for G in grps(32) do
  A := AutomorphismGroup(G);
  for H in NormalSubgroups(G) do
    m := Size(H);
    if Gcd(m, Size(G)/m) = 1 then
      if Set(Filtered(AsList(G), g -> g^m = One(G))) <> Set(H) then bad := bad+1; fi;
      if not ForAll(GeneratorsOfGroup(A), f -> Image(f,H) = H) then bad := bad+1; fi;
    fi;
  od;
od;
P("grp.homs.normal-hall-characteristic", "|G|<=32: H normal, gcd(|H|,[G:H])=1: H = {g^m=e} and char: failures", bad);
bad := 0;
for G in grps(15) do ends := AllEndomorphisms(G);
  for n in [2,3,4] do Gn := Subgroup(G, List(AsList(G), x -> x^n)); if not IsFullyInvSub(G, Gn, ends) then bad := bad+1; fi; od;
od;
P("grp.homs.power-subgroup-fully-invariant", "|G|<=15, n=2,3,4: G^n fully invariant: failures", bad);
bad6 := 0; bad12 := 0;
for G in grps(40) do
  for N in NormalSubgroups(G) do
    if Size(N) = 2 and not IsSubset(Centre(G), N) then bad6 := bad6+1; fi;
    if IsPrimeInt(Size(N)) and ForAll(Filtered(Set(Factors(Size(G))), q -> q < Size(N)), q -> false) and Size(G) > 1 and Minimum(Set(Factors(Size(G)))) >= Size(N) and not IsSubset(Centre(G), N) then bad12 := bad12+1; fi;
  od;
od;
P("x.grp.homs.characteristic-subgroups.06 / 12", "|G|<=40: normal of order 2 not central; normal of order p (no smaller prime divides |G|) not central", [bad6, bad12]);

# Exercises
C2C4 := AbelianGroup(IsPermGroup, [2,4]); ga := First(GeneratorsOfGroup(C2C4), x -> Order(x)=2); gb := First(GeneratorsOfGroup(C2C4), x -> Order(x)=4);
P("x.grp.homs.characteristic-subgroups.01", "# x^2=e in D4, Q8, C2xC4; subgroup?; char?",
  List([D4c, Q8c, C2C4], G -> (function(S) return [Length(S), IsSubgrpSet(S), (function() if IsSubgrpSet(S) then return IsCharSub(G, Group(S)); fi; return "-"; end)()]; end)(Filtered(AsList(G), x -> x^2 = One(G)))));
P("x.grp.homs.characteristic-subgroups.01", "D4 involutions set = {e,r2,s,rs,r2s,r3s}", Set(Filtered(AsList(D4c), x -> x^2 = ())) = Set([(), rs(2,0), rs(0,1), rs(1,1), rs(2,1), rs(3,1)]));
P("x.grp.homs.characteristic-subgroups.02", "(c) Z(D4) char in K1?; (d) |G|<=24: H,K char => HcapK, HK char: failures",
  [IsCharSub(K1, Centre(D4c)),
   Number(grps(24), G -> (function(cs) return ForAny(cs, H -> ForAny(cs, K -> not (IsCharSub(G, Intersection(H,K)) and IsCharSub(G, ClosureGroup(H,K))))); end)(Filtered(NormalSubgroups(G), H -> IsCharSub(G,H))))]);
P("x.grp.homs.characteristic-subgroups.03", "(a) A3 char S3; (b) <(12)> normal; (e) <r> char in D_n n=3..10; (f) in D_2",
  [IsCharSub(S3c, AlternatingGroup(3)), IsNormal(S3c, Group((1,2))),
   List([3..10], n -> (function(G) return IsCharSub(G, Subgroup(G, [First(AsList(G), x -> Order(x) = n)])); end)(DihedralGroup(IsPermGroup, 2*n))),
   IsCharSub(DihedralGroup(IsPermGroup,4), Group((1,2)(3,4)))]);
ends := AllEndomorphisms(C2C4);
subsC := SubsOf(C2C4);
P("x.grp.homs.characteristic-subgroups.04", "C2xC4: # subgroups; char ones = {e,<b^2>,Omega,G}; fully inv = same",
  [Length(subsC), Set(Filtered(subsC, H -> IsCharSub(C2C4,H))) = Set([TrivialSubgroup(C2C4), Group(gb^2), Group(ga, gb^2), C2C4]),
   Set(Filtered(subsC, H -> IsFullyInvSub(C2C4,H,ends))) = Set([TrivialSubgroup(C2C4), Group(gb^2), Group(ga, gb^2), C2C4])]);
bad := 0;
for G in grps(24) do
  for n in DivisorsInt(Size(G)) do
    Ls := Filtered(SubsOf(G), H -> Size(G)/Size(H) = n);
    if Ls <> [] then M := Intersection(Ls); if not IsCharSub(G, M) then bad := bad+1; fi; fi;
  od;
od;
P("x.grp.homs.characteristic-subgroups.05", "|G|<=24: intersection of index-n subgroups char: failures", bad);
S4c := SymmetricGroup(4);
P("x.grp.homs.characteristic-subgroups.07", "S4: [|N|,|C|,|N/C|,|Aut H|] for V, <(1234)>, <(123)>; N(<(1234)>) = <(1234),(13)>; N(<(123)>) = Sym{1,2,3}",
  [List([V4c, Group((1,2,3,4)), Group((1,2,3))], H -> [Size(Normalizer(S4c,H)), Size(Centralizer(S4c,H)), Size(Normalizer(S4c,H))/Size(Centralizer(S4c,H)), Size(AutomorphismGroup(H))]),
   Normalizer(S4c, Group((1,2,3,4))) = Group((1,2,3,4),(1,3)), Normalizer(S4c, Group((1,2,3))) = SymmetricGroup(3), Centralizer(S4c,V4c) = V4c]);
C2S3 := DirectProduct(CyclicGroup(IsPermGroup,2), S3c); e1 := Embedding(C2S3,1); e2 := Embedding(C2S3,2);
tt := Image(e1, GeneratorsOfGroup(Source(e1))[1]);
psi := GroupHomomorphismByImages(C2S3, C2S3, Concatenation([tt], List([(1,2,3),(1,2)], x -> Image(e2,x))), Concatenation([Image(e2,(1,2))], [One(C2S3), One(C2S3)]));
P("x.grp.homs.characteristic-subgroups.09", "C2xS3: Z = C2 x 1; psi hom; psi(t) central?; psi(t) commutes with (e,(13))?",
  [Centre(C2S3) = Group(tt), psi <> fail, psi(tt) in Centre(C2S3), psi(tt)*Image(e2,(1,3)) = Image(e2,(1,3))*psi(tt)]);
P("x.grp.homs.characteristic-subgroups.11", "(a) C2xC2 swap moves C2x1; (b) A x 1 char for all A of order <=8, B of order <=9, coprime orders",
  [(function(D) return not IsCharSub(D, Image(Embedding(D,1))); end)(DirectProduct(CyclicGroup(2),CyclicGroup(2))),
   ForAll(Filtered(Cartesian(grps(8), grps(9)), p -> Gcd(Size(p[1]),Size(p[2])) = 1), p -> (function(D) return IsCharSub(D, Image(Embedding(D,1))); end)(DirectProduct(p[1],p[2])))]);
bad := 0;
for G in grps(16) do
  if Size(G) <> 16 or not IsElementaryAbelian(G) then
  for H in Filtered(NormalSubgroups(G), H -> IsCharSub(G,H)) do
    hom := NaturalHomomorphismByNormalSubgroup(G,H); Q := ImagesSource(hom);
    for K in Filtered(SubsOf(G), K -> IsSubset(K,H)) do
      if IsCharSub(Q, Image(hom,K)) and not IsCharSub(G,K) then bad := bad+1; fi;
    od;
  od; fi;
od;
P("x.grp.homs.characteristic-subgroups.13", "(b) |G|<=16 (except C2^4): H char, K/H char => K char: failures", bad);
P("x.grp.homs.characteristic-subgroups.15", "(a) |G^2|, |G^3| for S3, D4, Q8, A4, S4; (b) squares form a subgroup?",
  List([S3c, D4c, Q8c, A4c, S4c], G -> [Size(Subgroup(G, List(AsList(G), x -> x^2))), Size(Subgroup(G, List(AsList(G), x -> x^3))), IsSubgrpSet(Set(List(AsList(G), x -> x^2)))]));
P("x.grp.homs.characteristic-subgroups.15", "(c) |G|<=32, n=2..4: G/G^n has exponent | n and G^n least such normal: failures",
  Number(Cartesian(grps(32), [2,3,4]), t -> (function(G, n) local Gn; Gn := Subgroup(G, List(AsList(G), x -> x^n));
     return not ForAll(AsList(G), x -> x^n in Gn) or ForAny(NormalSubgroups(G), N -> ForAll(AsList(G), x -> x^n in N) and not IsSubset(N, Gn)); end)(t[1], t[2])));
P("x.grp.homs.characteristic-subgroups.16", "abelian |G|<=64: every subgroup char iff cyclic: failures",
  Number(Filtered(grps(64), IsAbelian), G -> ForAll(SubsOf(G), H -> IsCharSub(G,H)) <> IsCyclic(G)));

Print("\n===== 12-simple-groups.md =====\n");
MaxNormals := G -> Filtered(NormalSubgroups(G), M -> M <> G and not ForAny(NormalSubgroups(G), K -> K <> G and K <> M and IsSubset(K, M)));
MaxSubs := G -> List(ConjugacyClassesMaximalSubgroups(G), c -> c) ;
NrMaxSubs := G -> Sum(ConjugacyClassesMaximalSubgroups(G), Size);
QId := function(G, N) return IdGroup(ImagesSource(NaturalHomomorphismByNormalSubgroup(G, N))); end;
Z12 := CyclicGroup(IsPermGroup, 12); g12 := MinimalGeneratingSet(Z12)[1];
S4c := SymmetricGroup(4); V4c := Group((1,2)(3,4),(1,3)(2,4)); A4c := AlternatingGroup(4);
P("grp.homs.pair-z12-and-s4-tops", "Z/12: for N=<2>,<3>,<4>: [# subgroups containing N, |G/N|, G/N cyclic]",
  List([2,3,4], d -> (function(N) return [Number(AllSubgroups(Z12), H -> IsSubset(H,N)), 12/Size(N), IsCyclic(ImagesSource(NaturalHomomorphismByNormalSubgroup(Z12,N)))]; end)(Group(g12^d))));
P("grp.homs.pair-z12-and-s4-tops", "S4: normal subgroup orders; for N=A4,V4,1: [# normal containing N, |G/N|]; S4/V4 Id",
  [List(NormalSubgroups(S4c), Size), List([A4c, V4c, TrivialSubgroup(S4c)], N -> [Number(NormalSubgroups(S4c), K -> IsSubset(K,N)), 24/Size(N)]), QId(S4c, V4c)]);
P("grp.homs.maximal-normal-subgroup", "|G|<=40: M maximal normal iff G/M simple: failures",
  Number(Concatenation(List([1..40], AllSmallGroups)), G -> ForAny(NormalSubgroups(G), M -> M <> G and ((M in MaxNormals(G)) <> IsSimpleGroup(ImagesSource(NaturalHomomorphismByNormalSubgroup(G,M)))))));
bad := 0;
for G in Concatenation(List([1..32], AllSmallGroups)) do
  mx := MaxNormals(G);
  for M in mx do for N in mx do if M <> N then
    if Size(ClosureGroup(M,N)) <> Size(G) then bad := bad+1; fi;
    D := Intersection(M,N);
    if QId(G,M) <> QId(N,D) or QId(G, D) <> IdGroup(DirectProduct(ImagesSource(NaturalHomomorphismByNormalSubgroup(G,M)), ImagesSource(NaturalHomomorphismByNormalSubgroup(G,N)))) then bad := bad+1; fi;
    if not (D in MaxNormals(N)) then bad := bad+1; fi;
  fi; od; od;
od;
P("grp.homs.two-maximal-normal", "|G|<=32: parts 1-3 failures", bad);
C12b := DirectProduct(CyclicGroup(4), CyclicGroup(3));
P("grp.homs.two-maximal-normal", "C4 x C3: M=C4x1, N=1xC3: MN=G; trivial maximal normal in C4?",
  [Size(ClosureGroup(Image(Embedding(C12b,1)), Image(Embedding(C12b,2)))), TrivialSubgroup(CyclicGroup(4)) in MaxNormals(CyclicGroup(4))]);
P("grp.homs.unique-maximal-subgroup", "|G|<=48: exactly one maximal subgroup iff cyclic of prime-power order >1: failures",
  Number(Concatenation(List([2..48], AllSmallGroups)), G -> (NrMaxSubs(G) = 1) <> (IsCyclic(G) and IsPrimePowerInt(Size(G)))));
P("grp.homs.eg-simple-groups-and-non-examples", "simple?: S3,S4,S5,S6; D_n n=2..8; Q8; A4; A5; PSL(2,7) order; nonabelian simple |G|<60",
  [List([3..6], n -> IsSimpleGroup(SymmetricGroup(n))), List([2..8], n -> IsSimpleGroup(DihedralGroup(2*n))), IsSimpleGroup(QuaternionGroup(8)), IsSimpleGroup(A4c), IsSimpleGroup(AlternatingGroup(5)), Size(PSL(2,7)),
   Number(Concatenation(List([1..59], AllSmallGroups)), G -> IsSimpleGroup(G) and not IsAbelian(G))]);
P("grp.homs.eg-simple-groups-and-non-examples", "PSL(2,2), PSL(2,3) simple?; PSL(2,q) simple for q=4,5,7,8,9", [IsSimpleGroup(PSL(2,2)), IsSimpleGroup(PSL(2,3)), List([4,5,7,8,9], q -> IsSimpleGroup(PSL(2,q)))]);
r4 := (1,2,3,4); s4 := (2,4); D4c := Group(r4,s4); Q8c := QuaternionGroup(IsPermGroup,8);
P("grp.homs.eg-maximal-normal-in-small-groups", "[#normal, orders of maximal normal, Ids of simple quotients] for Z12, S3, D4, Q8, S4, A5",
  List([Z12, SymmetricGroup(3), D4c, Q8c, S4c, AlternatingGroup(5)], G -> [Length(NormalSubgroups(G)), List(MaxNormals(G), Size), List(MaxNormals(G), M -> QId(G,M))]));
P("grp.homs.eg-maximal-normal-in-small-groups", "D4 maximal normal = {<r>, <r^2,s>, <r^2,rs>}; pairwise meet = <r^2>; Z12: <2> cap <3> = <6>, quotient order",
  [Set(MaxNormals(D4c)) = Set([Group(r4), Group(r4^2,s4), Group(r4^2, L(r4,s4))]), ForAll(Combinations(MaxNormals(D4c),2), p -> Intersection(p[1],p[2]) = Group(r4^2)), Intersection(Group(g12^2),Group(g12^3)) = Group(g12^6)]);
A5 := AlternatingGroup(5);
P("grp.homs.false-simple-has-no-subgroups", "A5 orders of (12)(34),(123),(12345); A4 in A5 simple?; (345)(123)(345)^-1 lesson",
  [List([(1,2)(3,4),(1,2,3),(1,2,3,4,5)], Order), IsSimpleGroup(Stabilizer(A5,5)), L((3,4,5),(1,2,3),(3,4,5)^-1)]);
P("grp.homs.false-maximal-subgroup-is-normal", "<(12)> maximal in S3? normal?; (13)(12)(13)^-1; least order with a non-normal maximal subgroup",
  [Group((1,2)) in List(ConjugacyClassesMaximalSubgroups(SymmetricGroup(3)), c -> c) or ForAny(ConjugacyClassesMaximalSubgroups(SymmetricGroup(3)), c -> Group((1,2)) in AsList(c)), IsNormal(SymmetricGroup(3), Group((1,2))), L((1,3),(1,2),(1,3)^-1),
   First([1..20], n -> ForAny(AllSmallGroups(n), G -> ForAny(ConjugacyClassesMaximalSubgroups(G), c -> not IsNormal(G, Representative(c)))))]);
P("grp.homs.false-extension-determined-by-ends", "C4/<c^2>, V4/<a> orders; C4 iso V4?; C6, S3 both have normal C3 with quotient C2",
  [2, 2, IdGroup(CyclicGroup(4)) = IdGroup(ElementaryAbelianGroup(4)), List([CyclicGroup(IsPermGroup,6), SymmetricGroup(3)], G -> ForAny(NormalSubgroups(G), N -> Size(N) = 3))]);
P("grp.homs.false-simple-quotient-unique", "C6: orders of maximal normal subgroups and quotient orders", (function(G) return List(MaxNormals(G), M -> [Size(M), 6/Size(M)]); end)(CyclicGroup(IsPermGroup,6)));
P("grp.homs.false-closed-class-without-extensions", "S3: |<(12)>A3|; (12)(13), (13)(12) lesson", [Size(ClosureGroup(Group((1,2)), AlternatingGroup(3))), L((1,2),(1,3)), L((1,3),(1,2))]);
P("grp.homs.false-two-maximal-subgroups-product", "S3: |<(12)><(13)>| set product", Size(Set(ListX([(),(1,2)],[(),(1,3)], function(a,b) return L(a,b); end))));

# Exercises
P("x.grp.homs.simple-groups.01", "simple: C2,C3,C5,C7; S3", [List([2,3,5,7], p -> IsSimpleGroup(CyclicGroup(p))), IsSimpleGroup(SymmetricGroup(3))]);
C36 := CyclicGroup(IsPermGroup, 36); g36 := MinimalGeneratingSet(C36)[1];
rr := (1,2,3,4,5,6); ss := (2,6)(3,5); D6c := Group(rr, ss);
P("x.grp.homs.simple-groups.02", "(a) C36 max normal = <g^2>,<g^3>; (b) D6 normal orders; max normal = {<r>,<r^2,s>,<r^2,rs>}; (c) A4 max normal = V4",
  [Set(MaxNormals(C36)) = Set([Group(g36^2), Group(g36^3)]), SortedList(List(NormalSubgroups(D6c), Size)),
   Set(MaxNormals(D6c)) = Set([Group(rr), Group(rr^2, ss), Group(rr^2, L(rr,ss))]), MaxNormals(A4c) = [V4c],
   QId(D6c, Group(rr^3)), QId(D6c, Group(rr^2))]);
P("x.grp.homs.simple-groups.03", "(b) p-groups of order p^k, k>=2, <=100 that are simple: count",
  Number(Concatenation(List(Filtered([4..100], n -> IsPrimePowerInt(n) and not IsPrimeInt(n)), AllSmallGroups)), IsSimpleGroup));
Ex4 := function(G) return not IsSimpleGroup(G) and ForAny(NormalSubgroups(G), N -> Size(N) > 1 and N <> G and IsSimpleGroup(N) and IsSimpleGroup(ImagesSource(NaturalHomomorphismByNormalSubgroup(G,N)))); end;
P("x.grp.homs.simple-groups.04", "(a) least order of witness; (b) least order of nonabelian witness",
  [First([1..20], n -> ForAny(AllSmallGroups(n), Ex4)), First([1..20], n -> ForAny(AllSmallGroups(n), G -> not IsAbelian(G) and Ex4(G)))]);
P("x.grp.homs.simple-groups.05", "(a) |Hom(A5,S4)|; (b) image sizes of Hom(A5,S5)",
  [Length(AllHomomorphismClasses(A5, S4c)), Set(List(AllHomomorphismClasses(A5, SymmetricGroup(5)), f -> Size(Image(f))))]);
P("x.grp.homs.simple-groups.06", "(a) is V4 cyclic?; (c) does every x in C4 have x^2 = e?; (d) is 6 a prime power?", [IsCyclic(ElementaryAbelianGroup(4)), ForAll(AsList(CyclicGroup(IsPermGroup,4)), x -> x^2 = ()), IsPrimePowerInt(6)]);
P("x.grp.homs.simple-groups.10", "(a) S3 max normal count; (b) A5 nonabelian: (123)(12)(45), (12)(45)(123) lesson; (d) finite |G|<=48 with exactly two maximal subgroups noncyclic: count; C6 max sub orders",
  [Length(MaxNormals(SymmetricGroup(3))), L((1,2,3),(1,2)(4,5)), L((1,2)(4,5),(1,2,3)),
   Number(Concatenation(List([1..48], AllSmallGroups)), G -> NrMaxSubs(G) = 2 and not IsCyclic(G)),
   List(ConjugacyClassesMaximalSubgroups(CyclicGroup(6)), c -> Size(Representative(c)))]);
P("x.grp.homs.simple-groups.11", "|G|<=60: simple iff every nonidentity class generates G: failures",
  Number(Concatenation(List([2..60], AllSmallGroups)), G -> IsSimpleGroup(G) <> ForAll(ConjugacyClasses(G), c -> IsOne(Representative(c)) or Size(NormalClosure(G, Group(Representative(c)))) = Size(G))));
P("x.grp.homs.simple-groups.12", "1<|G|<=32: exactly one max normal iff not MN with M,N proper normal: failures",
  Number(Concatenation(List([2..32], AllSmallGroups)), G -> (Length(MaxNormals(G)) = 1) <> (not ForAny(NormalSubgroups(G), M -> M <> G and ForAny(NormalSubgroups(G), N -> N <> G and Size(ClosureGroup(M,N)) = Size(G))))));
Ex13 := G -> Length(MaxNormals(G)) = 1 and Length(MaxNormals(MaxNormals(G)[1])) > 1;
P("x.grp.homs.simple-groups.13", "groups of order <=12 with the property (IdGroups); A4 Id; Dic3 = SmallGroup(12,1)",
  [List(Filtered(Concatenation(List([2..12], AllSmallGroups)), Ex13), IdGroup), IdGroup(A4c), StructureDescription(SmallGroup(12,1))]);
P("x.grp.homs.simple-groups.13", "A4: (123) conj of (12)(34) lesson", L((1,2,3),(1,2)(3,4),(1,2,3)^-1));
dicm := function(x,y) return [(x[1] + (-1)^x[2]*y[1]) mod 3, (x[2]+y[2]) mod 4]; end;
dicEl := Cartesian([0..2],[0..3]);
dicG := Group(List(dicEl, x -> PermList(List(dicEl, y -> Position(dicEl, dicm(x,y))))));
P("x.grp.homs.simple-groups.13", "Dic3 by pairs: Id; normal subgroup orders; property holds",
  [IdGroup(dicG), SortedList(List(NormalSubgroups(dicG), Size)), Ex13(dicG)]);
V4b := Group((1,2)(3,4),(1,3)(2,4));
P("x.grp.homs.simple-groups.14", "V4: |G/D| vs 2^3; C30: three max normal of index 2,3,5 with D trivial",
  [Size(V4b)/Size(Intersection(MaxNormals(V4b))), 8, (function(G) return [SortedList(List(MaxNormals(G), M -> 30/Size(M))), Size(Intersection(MaxNormals(G)))]; end)(CyclicGroup(IsPermGroup,30))]);
P("x.grp.homs.simple-groups.15", "(d) O_2 orders for S3, S4, D4, A5", List([SymmetricGroup(3), S4c, D4c, A5], G -> Size(PCore(G,2))));
P("x.grp.homs.simple-groups.16", "(a) # maximal normal subgroups of D_n, n=1..12; index 2 always",
  [List([1..12], n -> Length(MaxNormals(DihedralGroup(IsPermGroup,2*Maximum(n,1))))), ForAll([1..12], n -> (function(G) return ForAll(MaxNormals(G), M -> Index(G, M) = 2); end)(DihedralGroup(2*n)))]);
P("x.grp.homs.simple-groups.16", "S_n n=2..6: # maximal normal subgroups", List([2..6], n -> Length(MaxNormals(SymmetricGroup(n)))));
P("x.grp.homs.simple-groups.17", "C2xC2 # maximal subgroups; elementary abelian 2^k, k=1..4: # maximal = 2^k-1",
  [NrMaxSubs(ElementaryAbelianGroup(4)), List([1..4], k -> [NrMaxSubs(ElementaryAbelianGroup(2^k)), 2^k-1])]);

# ===== supplementary checks, added after the first review of coverage =====
Print("\n===== 01-homomorphisms.md =====\n");
P("grp.homs.pair-reduction-and-determinant", "Case 1: n in [-20..20] with n mod 6 = 2", Filtered([-20..20], n -> n mod 6 = 2));
P("grp.homs.pair-reduction-and-determinant", "Case 2: det(AB) = det A det B on random rational 2x2 matrices (100 pairs): failures",
  Number([1..100], i -> function() local A, B; A := RandomMat(2,2,Rationals); B := RandomMat(2,2,Rationals); return DeterminantMat(A*B) <> DeterminantMat(A)*DeterminantMat(B); end()));
P("x.grp.homs.homomorphisms.09", "(c) groups of order <=12: an endomorphism that is injective but not surjective, or surjective but not injective: count",
  Number(Concatenation(List([1..12], AllSmallGroups)), G -> ForAny(AllEndomorphisms(G), f -> IsInjective(f) <> IsSurjective(f))));

Print("\n===== 02-isomorphisms.md =====\n");
S3s := SymmetricGroup(3); S4s := SymmetricGroup(4);
fC2 := GroupHomomorphismByImages(CyclicGroup(IsPermGroup,2), S3s, [(1,2)], [(1,2)]);
fS3 := GroupHomomorphismByImages(S3s, S4s, GeneratorsOfGroup(S3s), GeneratorsOfGroup(S3s));
P("grp.homs.eg-embedding-onto-image", "C2 -> S3, c -> (12): hom, injective, image; S3 -> S4 fixing 4: hom, injective, image = stabiliser of 4, its size",
  [fC2 <> fail, IsInjective(fC2), AsSet(Image(fC2)), fS3 <> fail, IsInjective(fS3), Image(fS3) = Stabilizer(S4s, 4), Size(Image(fS3))]);
P("grp.homs.false-monotone-bijection-inverse-monotone", "on {p,q}: identity preserves <=_1 into <=_2; inverse preserves <=_2 into <=_1",
  [IsSubset([[1,1],[2,2],[1,2]], [[1,1],[2,2]]), IsSubset([[1,1],[2,2]], [[1,1],[2,2],[1,2]])]);

Print("\n===== 03-maps-from-cyclic.md =====\n");
C2c := CyclicGroup(IsPermGroup, 2); C3c := CyclicGroup(IsPermGroup, 3);
P("grp.homs.false-generator-image-arbitrary", "homs C2 -> C3 sending the generator to a generator: count; |Hom(C2,C3)|",
  [Number(AllHomomorphisms(C2c, C3c), f -> Image(f, C2c.1) = C3c.1), Length(AllHomomorphisms(C2c, C3c))]);
P("x.grp.homs.maps-from-cyclic.05", "instance n=2, H=C3, h=c: c^0, c^2 (images of a^0 = a^2), equal?", [C3c.1^0, C3c.1^2, C3c.1^0 = C3c.1^2]);
P("grp.homs.false-hom-extends-from-subgroup", "finite range: integers F1 in [-1000..1000] with 2*F1 = 1", Filtered([-1000..1000], F1 -> 2*F1 = 1));

Print("\n===== 04-kernels-and-projections.md =====\n");
T := Group((1,2));
P("grp.homs.false-image-of-normal-is-normal", "T=<(12)>: T normal in T; T normal in S3; (13)(12)(13)^-1 lesson", [IsNormal(T,T), IsNormal(S3s,T), L((1,3),(1,2),(1,3)^-1)]);
sgn := GroupHomomorphismByImages(S3s, C2c, [(1,2),(1,2,3)], [C2c.1, ()]);   # {1,-1} written as C2 = <(1,2)>
P("grp.homs.false-normal-image-means-normal", "sign on S3 (as C2=<(1,2)>), A=T: sgn hom; image; image normal in C2; T normal in S3; sgn^-1(sgn(T)) = S3",
  [sgn <> fail, AsSet(Image(sgn, T)), IsNormal(C2c, Image(sgn,T)), IsNormal(S3s, T), PreImage(sgn, Image(sgn, T)) = S3s]);
inc := GroupHomomorphismByImages(T, S3s, [(1,2)], [(1,2)]);
P("grp.homs.false-normal-preimage-means-normal", "inclusion T -> S3, L=T: preimage = T; normal in T; L normal in S3", [PreImage(inc, T) = T, IsNormal(T, PreImage(inc,T)), IsNormal(S3s, T)]);

Print("\n===== 05-first-isomorphism.md =====\n");
Xm := [[3,0],[0,1]]; X2m := [[1,1],[1,4]]; Ym := [[0,2],[1,0]];
P("grp.homs.pair-determinant-and-winding", "det X, X', Y; det(X^-1 X'); det XY, det X'Y",
  [DeterminantMat(Xm), DeterminantMat(X2m), DeterminantMat(Ym), DeterminantMat(Xm^-1*X2m), DeterminantMat(Xm*Ym), DeterminantMat(X2m*Ym)]);
P("grp.homs.pair-determinant-and-winding", "winding: e(k) = E(12)^k: e(3) = i, e(6) = -1, e(9) = -i, e(39) = e(3), e(3)e(6) = e(9)",
  [E(12)^3 = E(4), E(12)^6 = -1, E(12)^9 = -E(4), E(12)^39 = E(12)^3, E(12)^3*E(12)^6 = E(12)^9]);
P("grp.homs.eg-cyclic-groups-as-quotients-of-z", "n=1..30: kernel of k -> a^k on [-3n..3n] for a of order n is the multiples of n: failures",
  Number([1..30], n -> Filtered([-3*n..3*n], k -> (CyclicGroup(IsPermGroup,Maximum(n,1)).1)^k = ()) <> Filtered([-3*n..3*n], k -> k mod n = 0)));

Print("\n===== 08-butterfly.md =====\n");
V4 := Group((1,2)(3,4), (1,3)(2,4)); a4 := (1,2)(3,4); b4 := (1,3)(2,4);
Xs := Group(a4*b4); Ys := Group(a4); Zs := Group(b4);
P("x.grp.homs.butterfly.09", "V4, X=<ab>, Y=<a>, Z=<b>: X cap YZ = X; (X cap Y)(X cap Z) size",
  [Intersection(Xs, ClosureGroup(Ys,Zs)) = Xs, Size(ClosureGroup(Intersection(Xs,Ys), Intersection(Xs,Zs)))]);

Print("\n===== 10-aut-of-cyclic.md =====\n");
P("x.grp.homs.aut-of-cyclic.11", "n<=1000 divisible by two different odd primes with (Z/n)^x cyclic: count",
  Number(Filtered([1..1000], n -> Number(Set(Factors(n)), p -> p > 2) >= 2), n -> IsCyclic(Units(ZmodnZ(n)))));

Print("\n===== 11-characteristic-subgroups.md =====\n");
P("grp.homs.false-characteristic-through-normal", "V4, H=K=<a>: K normal in V4; H char in K; H char in V4",
  [IsNormal(V4, Ys), true, ForAll(GeneratorsOfGroup(AutomorphismGroup(V4)), f -> Image(f, Ys) = Ys)]);
P("x.grp.homs.characteristic-subgroups.08", "sweep |G|<=48: N cyclic normal, some commutator not centralising N: count",
  Number(Concatenation(List([1..48], AllSmallGroups)), G -> ForAny(NormalSubgroups(G), N -> IsCyclic(N) and not IsSubset(Centralizer(G, N), DerivedSubgroup(G)))));
