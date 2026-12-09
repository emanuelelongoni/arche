# linear.g -- GAP 4.12 checks of the concrete claims in lessons/groups/linear/*.md
# Run from this directory with:  timeout 900 gap -q linear.g < /dev/null
# Each line printed starts with a unit id, followed by the values GAP computed.
# The comparison with the lesson text is made by reading the output; see linear-findings.md.
# Conventions (lessons/audit/cas/README.md):
#   * matrices act on column vectors, M*v; a product of matrices is the usual product;
#   * the lesson commutator is [x,y] = x y x^-1 y^-1 (LC below), not GAP's Comm;
#   * the lessons compose permutations right to left: the lesson's s.t is GAP's t*s (LPp, LCp below);
#   * P_w with P_w e_j = e_{w(j)} is PermutationMat(w^-1, n, F);
#   * Moebius maps (lesson 06) are evaluated directly on the points F u {infinity} of P^1(F_q);
#   * plane isometries (lesson 13) are 3x3 affine matrices over the cyclotomics, angles k*pi/24.
# ---------------- common helpers ----------------
SizeScreen([4000, 40]);
P := function(arg) CallFuncList(Print, arg); Print("\n"); end;
# elementary transvection E_ij(c) = I + c e_ij over the ring F (lesson notation)
Eij := function(n, i, j, c, F) local M;
  M := MutableCopyMat(IdentityMat(n, F)); M[i][j] := M[i][j] + c*One(F); return M; end;
Dg := function(l, F) return DiagonalMat(List(l, x -> x*One(F))); end;
Mat := function(rows, F) return List(rows, r -> List(r, x -> x*One(F))); end;
# lesson commutator [x,y] = x y x^-1 y^-1 (matrices: no order to reverse)
LC := function(x, y) return x*y*x^-1*y^-1; end;
# lesson product of permutations (right to left): LP(s,t) = s t = GAP t*s
LPp := function(l) return Product(Reversed(l)); end;
LCp := function(x, y) return LPp([x, y, x^-1, y^-1]); end;
FGens := q -> BasisVectors(Basis(GF(q)));   # additive generators of F_q over F_p
Ugrp := function(n, q) local g, i, j, c; g := [];
  for i in [1..n] do for j in [i+1..n] do for c in FGens(q) do Add(g, Eij(n,i,j,c,GF(q))); od; od; od;
  if g = [] then return Group([IdentityMat(n, GF(q))]); fi; return Group(g); end;
Tgrp := function(n, q) local g, i, l;  g := [];
  for i in [1..n] do l := List([1..n], k -> One(GF(q))); l[i] := Z(q); Add(g, DiagonalMat(l)); od;
  return Group(g); end;
Bgrp := function(n, q) return ClosureGroup(Ugrp(n,q), GeneratorsOfGroup(Tgrp(n,q))); end;
Lgrp := function(n, q) return Group(List(GeneratorsOfGroup(Bgrp(n,q)), TransposedMat)); end; # lower triangular
# U_{n,k}: entries with j-i >= k
Unk := function(n, k, q) local g, i, j, c; g := [IdentityMat(n, GF(q))];
  for i in [1..n] do for j in [i+k..n] do for c in FGens(q) do Add(g, Eij(n,i,j,c,GF(q))); od; od; od;
  if Length(g) = 1 then return TrivialSubgroup(GL(n,q)); fi; return Group(g); end;
ElOrdStats := G -> Collected(List(AsList(G), Order));
IsScalarMat := M -> IsDiagonalMat(M) and Length(Set(DiagonalOfMat(M))) = 1;
P("===== 01-gl-and-sl.md");
F2 := GF(2); F3 := GF(3);
u := Mat([[1,1],[0,1]],F2); l := Mat([[1,0],[1,1]],F2); s := Mat([[0,1],[1,0]],F2);
r := Mat([[0,1],[1,1]],F2); rp := Mat([[1,1],[1,0]],F2);
P("grp.linear.pair-two-small-matrix-groups: ul=r ", u*l=r, "; lu=r' ", l*u=rp, "; ul(lu)^-1=r' ", u*l*(l*u)^-1=rp,
  "; r'=r^2 ", rp=r^2, "; traces r,r' ", [TraceMat(r), TraceMat(rp)], " orders ", [Order(r),Order(rp)],
  "; #GL2(F2) by enumeration ", Number(Tuples(AsList(F2),4), t -> t[1]*t[4]-t[2]*t[3] <> Zero(F2)));
A := [[1,1],[0,2]]; Ap := [[3,0],[0,1]];
P("grp.linear.pair-two-small-matrix-groups (case 2): AA'=", A*Ap, " A'A=", Ap*A, " (A'A)^-1=", (Ap*A)^-1,
  " AA'(A'A)^-1=", A*Ap*(Ap*A)^-1, " traces ", [TraceMat(A*Ap),TraceMat(Ap*A)], " dets ", [DeterminantMat(A*Ap),DeterminantMat(Ap*A)],
  "; tr E12(1)E21(1) over Q = ", TraceMat(Eij(2,1,2,1,Rationals)*Eij(2,2,1,1,Rationals)));
G := GL(2,2);
P("grp.linear.eg-gl2-f2: |GL2(F2)|=", Size(G), " orders I,u,l,s,r,r' = ", List([One(u),u,l,s,r,rp], Order),
  " SL=GL ", SL(2,2)=G, " |T2|=", Size(Tgrp(2,2)), " B2=U2={I,u} ", AsSet(Bgrp(2,2))=AsSet([One(u),u]),
  " ulu=s ", u*l*u=s, " <u,l>=GL ", Group(u,l)=G, " IdGroup ", IdGroup(G), " (S3=[6,1])");
a:=Indeterminate(Rationals,"a"); b:=Indeterminate(Rationals,"b"); d:=Indeterminate(Rationals,"d");
a2:=Indeterminate(Rationals,"a2"); b2:=Indeterminate(Rationals,"b2"); d2:=Indeterminate(Rationals,"d2"); x:=Indeterminate(Rationals,"x");
g := [[a,b],[0,d]]; gi := [[1/a,-b/(a*d)],[0,1/d]];
P("grp.linear.eg-real-upper-triangular-2x2: product ", g*[[a2,b2],[0,d2]], "; g*ginv=I ", IsOne(g*gi), " ginv*g=I ", IsOne(gi*g));
P("grp.linear.unitriangular-normal-in-triangular (3): g E12(x) g^-1 = ", g*[[1,x],[0,1]]*gi);
P("x.grp.linear.gl-and-sl.04: g u = ", g*[[1,x],[0,1]]);
P("grp.linear.eg-integer-matrices: [[2,1],[1,1]]^-1 = ", [[2,1],[1,1]]^-1, " det ", DeterminantMat([[2,1],[1,1]]), "; [[2,0],[0,1]]^-1 = ", [[2,0],[0,1]]^-1);
e11 := [[1,0],[0,0]]; e12 := [[0,1],[0,0]];
P("grp.linear.false-all-matrices-form-a-group: det e11 = ", DeterminantMat(e11), ", e12^2 = ", e12^2);
P("grp.linear.false-diagonal-normal-in-triangular: E12(1)diag(a,d)E12(1)^-1 = ", [[1,1],[0,1]]*[[a,0],[0,d]]*[[1,-1],[0,1]],
  "; over F3 a=1,d=2: ", Eij(2,1,2,1,F3)*Dg([1,2],F3)*Eij(2,1,2,1,F3)^-1);
res := [];
for n in [1..3] do for q in [2,3,4,5] do
  Add(res, [n, q, IsNormal(Bgrp(n,q), Tgrp(n,q))]); od; od;
P("grp.linear.false-diagonal-normal-in-triangular sweep n<=3,q<=5 [n,q,T normal in B]: ", Filtered(res, t->t[3]), " (normal cases only)");
w0 := Mat([[0,1],[1,0]],Rationals);
P("grp.linear.false-triangular-normal-in-gl: w0 E12(1) w0^-1 = ", w0*Eij(2,1,2,1,Rationals)*w0^-1);
res := [];
for n in [2,3] do for q in [2,3,4] do Add(res, [n,q,IsNormal(GL(n,q), Bgrp(n,q))]); od; od;
P("grp.linear.false-triangular-normal-in-gl sweep n=2,3 q=2,3,4 [n,q,B normal in GL]: ", res);
res := [];
for n in [1..4] do for q in [2,3,4] do if not (n=4 and q=4) then Add(res,[n,q,IsAbelian(Bgrp(n,q))]); fi; od; od;
P("grp.linear.false-triangular-group-always-non-abelian: |B2(F2)|=", Size(Bgrp(2,2)), "; sweep abelian cases [n,q]: ", List(Filtered(res,t->t[3]), t->t{[1,2]}),
  "; F2 n=3: E12E23-E23E12 = ", Eij(3,1,2,1,Rationals)*Eij(3,2,3,1,Rationals)-Eij(3,2,3,1,Rationals)*Eij(3,1,2,1,Rationals));
res := [];
for n in [2..4] do for q in [2,3,4,5] do if n*q<=16 then Add(res,[n,q,IsAbelian(GL(n,q))]); fi; od; od;
P("grp.linear.gl-non-abelian sweep [n,q] abelian?: ", Filtered(res, t->t[3]), " (empty = none abelian)");
res := [];
for n in [1..3] do for q in [2,3,4,5,7] do
  D := Group(List([Z(q)], z -> DiagonalMat(Concatenation([z], List([2..n], k->One(GF(q)))))));
  Add(res, [n,q,Index(GL(n,q),SL(n,q))=q-1, IsNormal(GL(n,q),D), Size(Intersection(D,SL(n,q)))=1 and Size(D)*Size(SL(n,q))=Size(GL(n,q))]); od; od;
P("grp.linear.sl-normal-in-gl sweep [n,q,index=q-1,D normal,D complement]: ", res);
B := Bgrp(2,3); U := Ugrp(2,3); T := Tgrp(2,3); gg := Mat([[1,1],[0,2]],F3); E1 := Eij(2,1,2,1,F3);
P("x.grp.linear.gl-and-sl.03: |B2|,|U2|,|T2| = ", [Size(B),Size(U),Size(T)], "; g E12(1) g^-1 = ", gg*E1*gg^-1, " g^2=I ", gg^2=One(gg),
  "; class of E12(1) in B2 = ", AsSet(ConjugacyClass(B,E1)), " centraliser order ", Size(Centralizer(B,E1)));
h := [[1/2,0],[0,2]];
P("x.grp.linear.gl-and-sl.05(c): h E12(1) h^-1 = ", h*[[1,1],[0,1]]*h^-1);
P("x.grp.linear.gl-and-sl.06: C_GL3(F5)(diag(1,2,3)) = T3: ", Centralizer(GL(3,5), Dg([1,2,3],GF(5))) = Tgrp(3,5),
  "; C_GL4(F7)(diag(1,2,3,4)) = T4: ", Centralizer(GL(4,7), Dg([1,2,3,4],GF(7))) = Tgrp(4,7),
  "; |C_GL3(F3)(diag(1,1,2))| = ", Size(Centralizer(GL(3,3), Dg([1,1,2],F3))));
Z3 := Group(-One(GL(2,3)));
P("x.grp.linear.gl-and-sl.07: -I in SL2(F3) ", -One(GL(2,3)) in SL(2,3), "; diag(2,1) in SL2(F3)*Z: ", Dg([2,1],F3) in ClosureGroup(SL(2,3),Z3),
  "; |SL2(F3)Z| = ", Size(ClosureGroup(SL(2,3),Z3)));
# Ex 9: kappa: A -> A (+) det(A)^-1, into SL_{n+1}
kap := function(A) local n, M; n := Length(A); M := MutableCopyMat(IdentityMat(n+1, DefaultFieldOfMatrix(A)));
  M{[1..n]}{[1..n]} := A; M[n+1][n+1] := DeterminantMat(A)^-1; return M; end;
G := GL(2,3); hom := GroupHomomorphismByFunction(G, SL(3,3), kap);
P("x.grp.linear.gl-and-sl.09: kappa GL2(F3)->SL3(F3) lands in SL ", ForAll(G, A -> kap(A) in SL(3,3)),
  " hom ", ForAll(Tuples(GeneratorsOfGroup(G),2), t -> kap(t[1]*t[2]) = kap(t[1])*kap(t[2])) and ForAll(Tuples(AsList(G){[1..20]},2), t -> kap(t[1]*t[2])=kap(t[1])*kap(t[2])),
  " injective ", Size(Set(List(G, kap))) = Size(G));
# Ex 10: P_w e_j = e_{w(j)}; GAP PermutationMat(w,n) has M[i][i^w]=1, so P_w = PermutationMat(w^-1,n)
Pw := function(w, n, F) return PermutationMat(w^-1, n, F); end;
S4 := SymmetricGroup(4);
P("x.grp.linear.gl-and-sl.10: P_w e_j = e_w(j) ", ForAll(S4, w -> ForAll([1..4], j -> Pw(w,4,F3)*IdentityMat(4,F3)[j] = IdentityMat(4,F3)[j^w])),
  "; P_w P_v = P_(wv) (lesson wv = GAP v*w) ", ForAll(Tuples(AsList(S4),2), t -> Pw(t[1],4,F3)*Pw(t[2],4,F3) = Pw(t[2]*t[1],4,F3)),
  "; det P_w = sign w over F3 ", ForAll(S4, w -> DeterminantMat(Pw(w,4,F3)) = SignPerm(w)*One(F3)),
  "; over F2 all det 1 ", ForAll(S4, w -> IsOne(DeterminantMat(Pw(w,4,F2)))));
y := Indeterminate(Rationals,"y"); x2 := Indeterminate(Rationals,"x2"); y2 := Indeterminate(Rationals,"y2");
mu := function(x,y) return [[x,-y],[y,x]]; end;
P("x.grp.linear.gl-and-sl.11: mu(z)mu(z') = mu(zz') ", mu(x,y)*mu(x2,y2) = mu(x*x2-y*y2, x*y2+y*x2), " det ", DeterminantMat(mu(x,y)));
s3 := Mat([[0,1,0],[1,0,0],[0,0,1]],Rationals);
P("x.grp.linear.gl-and-sl.12: e21^2 = ", [[0,0],[1,0]]^2, "; n=3: s E12(1) s^-1 = E21(1) ", s3*Eij(3,1,2,1,Rationals)*s3^-1 = Eij(3,2,1,1,Rationals));
theta := A -> TransposedMat(A)^-1;
IsInnerOn := function(G) local gens; gens := GeneratorsOfGroup(G);
  return RepresentativeAction(G, gens, List(gens, theta), OnTuples) <> fail; end;
res := [];
for t in [[1,2],[1,3],[2,2],[2,3],[3,2],[2,4],[2,5],[3,3]] do Add(res, [t[1],t[2], IsInnerOn(GL(t[1],t[2]))]); od;
A3 := Mat([[1,1],[1,0]],F3); A2 := Mat([[0,0,1],[1,0,1],[0,1,0]],F2);
P("x.grp.linear.gl-and-sl.14(b): [n,q,theta inner on GL_n(F_q)]: ", res,
  "; F3 A^-1 = ", A3^-1, " tr ", [TraceMat(A3), TraceMat(A3^-1)], "; F2 n=3 A^-1 = ", A2^-1, " tr ", [TraceMat(A2),TraceMat(A2^-1)]);
P("x.grp.linear.gl-and-sl.14(a): theta(B_n)=B_n^- for (2,3),(3,2),(3,3): ",
  List([[2,3],[3,2],[3,3]], t -> Group(List(GeneratorsOfGroup(Bgrp(t[1],t[2])), theta)) = Lgrp(t[1],t[2])),
  "; theta(SL)=SL: ", ForAll([[2,3],[3,3]], t -> ForAll(GeneratorsOfGroup(SL(t[1],t[2])), A -> theta(A) in SL(t[1],t[2]))));
P("x.grp.linear.gl-and-sl.14(c): theta(A)=J A J^-1 on SL2(F_q), q=2,3,4,5,7,8,9: ",
  List([2,3,4,5,7,8,9], q -> ForAll(SL(2,q), A -> theta(A) = Mat([[0,1],[-1,0]],GF(q))*A*Mat([[0,1],[-1,0]],GF(q))^-1)));
res := [];
for t in [[2,2],[3,2],[4,2],[5,2],[2,3],[3,3],[4,3],[2,5],[3,5]] do
  Add(res, [t[1], t[2], Set(List(AsList(Ugrp(t[1],t[2])), Order))]); od;
P("x.grp.linear.gl-and-sl.15: [n,p,set of element orders of U_n(F_p)]: ", res, "; U3(F2) stats ", ElOrdStats(Ugrp(3,2)));
res := [];
for t in [[2,2],[2,3],[2,4],[2,5],[3,2],[3,3],[3,4],[3,5],[4,2],[4,3]] do
  Add(res, [t[1], t[2], Normalizer(GL(t[1],t[2]), Ugrp(t[1],t[2])) = Bgrp(t[1],t[2])]); od;
P("x.grp.linear.gl-and-sl.16 sweep [n,q,N_GL(U)=B]: ", res);
P("===== 02-order-of-gl.md");
F2 := GF(2); F3 := GF(3);
v := [[1,0],[0,1],[1,1]]*One(F2);
rho := g -> PermList(List(v, w -> Position(v, g*w)));   # column action g*v
u := Mat([[1,1],[0,1]],F2); l := Mat([[1,0],[1,1]],F2); s := Mat([[0,1],[1,0]],F2);
r := Mat([[0,1],[1,1]],F2); rp := Mat([[1,1],[1,0]],F2);
P("grp.linear.pair-gl2-f2-and-gl2-f3 (case 1): perms of v1,v2,v3 for I,u,l,s,r,r' = ", List([One(u),u,l,s,r,rp], rho),
  "; all six distinct ", Size(Set(List(GL(2,2), rho)))=6);
P("grp.linear.pair-gl2-f2-and-gl2-f3 (case 2): |GL2(F3)| = ", Size(GL(2,3)), "; matrices with first column e1: ",
  Number(GL(2,3), g -> g*[1,0]*One(F3) = [1,0]*One(F3)), "; second-column choices per first column constant: ",
  Set(List(Filtered(Tuples(AsList(F3),2), c -> c <> [0,0]*One(F3)), c -> Number(Tuples(AsList(F3),2), c2 -> DeterminantMat(TransposedMat([c,c2])) <> Zero(F3)))));
hom := GroupHomomorphismByFunction(GL(2,2), SymmetricGroup(3), rho);
P("grp.linear.eg-gl2-f2-is-s3: rho hom ", ForAll(Tuples(AsList(GL(2,2)),2), t -> rho(t[1]*t[2]) = rho(t[2])*rho(t[1]) ), " (lesson product rho(g)rho(h) = GAP rho(h)*rho(g));",
  " rho(u)rho(l) lesson = ", LPp([rho(u), rho(l)]), " = rho(ul) ", rho(u*l));
OrdGL := function(n,q) return Product([0..n-1], i -> q^n - q^i); end;
res := [];
for t in [[2,2],[2,3],[2,4],[2,5],[3,2],[3,3],[4,2]] do
  Add(res, [t, Size(GL(t[1],t[2])), OrdGL(t[1],t[2]), Collected(FactorsInt(Size(GL(t[1],t[2])))), Size(SL(t[1],t[2]))]); od;
P("grp.linear.eg-small-orders [[n,q],|GL|,formula,factors,|SL|]: ", res);
S4C2 := DirectProduct(SymmetricGroup(4), CyclicGroup(IsPermGroup,2));
P("grp.linear.eg-small-orders: involutions GL2(F3) ", Number(GL(2,3), g -> Order(g)=2), ", S4xC2 ", Number(S4C2, g -> Order(g)=2), "; |A8| = ", Size(AlternatingGroup(8)));
NrSub := function(n,q,k) return Size(Subspaces(GF(q)^n, k)); end;
P("grp.linear.eg-subspace-counts: F2^3 dims1,2 ", [NrSub(3,2,1),NrSub(3,2,2)], "; F3^3 ", [NrSub(3,3,1),NrSub(3,3,2)], "; F2^4 dims 1,2,3 ", List([1..3], k -> NrSub(4,2,k)));
C3C3 := ElementaryAbelianGroup(9);
P("grp.linear.eg-aut-of-small-elementary-abelian: |Aut(C2^2)| ", Size(AutomorphismGroup(ElementaryAbelianGroup(4))), " IdGroup ", IdGroup(AutomorphismGroup(ElementaryAbelianGroup(4))),
  "; |Aut(C3^2)| ", Size(AutomorphismGroup(C3C3)), " generating ordered pairs of C3^2 ", Number(Tuples(AsList(C3C3),2), t -> Subgroup(C3C3,t) = C3C3),
  "; |Aut(C2^3)| ", Size(AutomorphismGroup(ElementaryAbelianGroup(8))), "; |Aut(C5^2)| ", Size(AutomorphismGroup(ElementaryAbelianGroup(25))));
res := [];
for n in [1..4] do for q in [2,3,4,5,7,8,9] do if q^(n*n) <= 10^8 then
  Zs := Group(Z(q)*One(GL(n,q))); SLn := SL(n,q);
  dir := Size(Intersection(SLn, Zs)) = 1 and Size(ClosureGroup(SLn, Zs)) = Size(GL(n,q));
  Add(res, [n, q, Size(Intersection(SLn,Zs)) = Gcd(n,q-1), dir = (Gcd(n,q-1)=1)]); fi; od; od;
P("grp.linear.false-gl-is-sl-times-scalars sweep [n,q,|SL cap Z|=gcd, (direct iff gcd=1)] failures: ", Filtered(res, t -> not (t[3] and t[4])), " out of ", Length(res), " pairs");
P("grp.linear.false-gl-is-sl-times-scalars: |SL2(F3)Z| = ", Size(ClosureGroup(SL(2,3), Group(-One(GL(2,3))))),
  "; GL2(F4) direct? ", Size(Intersection(SL(2,4),Group(Z(4)*One(GL(2,4)))))=1, "; GL3(F4),GL3(F7) |SL cap Z| ", [Size(Intersection(SL(3,4),Group(Z(4)*One(GL(3,4))))), Size(Intersection(SL(3,7),Group(Z(7)*One(GL(3,7)))))]);
P("grp.linear.false-gl-isomorphic-to-sl-times-units: IdGroup GL2(F3) ", IdGroup(GL(2,3)), " SL2(F3)xC2 ", IdGroup(DirectProduct(SL(2,3),CyclicGroup(2))),
  " centres ", [Size(Centre(GL(2,3))), Size(Centre(DirectProduct(SL(2,3),CyclicGroup(2))))]);
ActL := function(v, g) return g^-1*v; end;  # right action realising the lesson's left action v -> g v
NzPairs := function(n,q) local V; V := Filtered(AsList(GF(q)^n), w -> not IsZero(w)); return Filtered(Tuples(V,2), t -> t[1] <> t[2]); end;
OnT := function(t, g) return List(t, w -> ActL(w,g)); end;
P("grp.linear.false-transitive-on-pairs-of-vectors: orbits of GL2(F3) on ordered pairs of distinct non-zero vectors: ", Length(Orbits(GL(2,3), NzPairs(2,3), OnT)),
  "; over F2 n=2,3,4: ", List([2,3,4], n -> Length(Orbits(GL(n,2), NzPairs(n,2), OnT))));
NzTriples := function(n,q) local V; V := Filtered(AsList(GF(q)^n), w -> not IsZero(w)); return Filtered(Tuples(V,3), t -> Size(Set(t))=3); end;
P("grp.linear.false-transitive-on-pairs-of-vectors: orbits on triples of distinct non-zero vectors over F2, n=2,3: ", List([2,3], n -> Length(Orbits(GL(n,2), NzTriples(n,2), OnT))));
P("grp.linear.false-subspaces-counted-by-binomials: lines of F2^2 ", NrSub(2,2,1), " vs Binomial(2,1)=", Binomial(2,1));
P("grp.linear.false-order-of-gl-without-the-power-of-q: false formula n=2,q=2: ", Product([1..2], i -> 2^i-1), "; equals [GL:U] for n<=4,q<=4: ",
  ForAll([2..4], n -> ForAll([2,3,4], q -> Product([1..n], i -> q^i-1) = OrdGL(n,q)/q^(n*(n-1)/2) and Size(Ugrp(n,q)) = q^(n*(n-1)/2))));
NrGLZm := function(n, m) local R; R := ZmodnZ(m);
  return Number(Tuples(AsList(R), n*n), t -> IsUnit(R, DeterminantMat(List([0..n-1], i -> t{[i*n+1..i*n+n]})))); end;
P("grp.linear.false-order-formula-over-z-mod-m: |GL1(Z/4)| ", NrGLZm(1,4), " formula ", 4-1, "; |GL2(Z/4)| ", NrGLZm(2,4), " formula ", (16-1)*(16-4));
P("x.grp.linear.order-of-gl.01: ", List([[2,7],[3,4],[4,3]], t -> [t, Size(GL(t[1],t[2])), Collected(FactorsInt(Size(GL(t[1],t[2])))), Size(SL(t[1],t[2])), Collected(FactorsInt(Size(SL(t[1],t[2]))))]));
G := GL(3,3); e1 := [1,0,0]*One(F3);
Sa := Filtered(G, g -> g*e1 = e1); Sb := Filtered(G, g -> g*e1 in [e1, -e1]);
Sc := Filtered(G, g -> IsZero(g[3][1]) and IsZero(g[3][2]));
P("x.grp.linear.order-of-gl.02: |Stab(e1)| ", Size(Sa), " shape (first col e1) ok; |Stab(<e1>)| ", Size(Sb), " |Stab(<e1,e2>)| ", Size(Sc),
  "; 11232/432,11232/864 = ", [11232/432, 11232/864], "; nonzero vectors/lines/planes ", [26, NrSub(3,3,1), NrSub(3,3,2)]);
w := Z(4);
P("x.grp.linear.order-of-gl.03: (c) GL2(F4)=SL2xZ: SL cap Z ", Size(Intersection(SL(2,4),Group(w*One(GL(2,4))))), " |SL Z| ", Size(ClosureGroup(SL(2,4),Group(w*One(GL(2,4))))),
  "; (d) w^3=1 ", IsOne(w^3), " wI in SL3(F4) ", w*One(GL(3,4)) in SL(3,4));
P("x.grp.linear.order-of-gl.04: #(b,d) with ad-bc=1 per first column (q=2,3,4,5): ", List([2,3,4,5], q -> Set(List(Filtered(Tuples(AsList(GF(q)),2), c->not IsZero(c)),
  c -> Number(Tuples(AsList(GF(q)),2), bd -> IsOne(c[1]*bd[2]-bd[1]*c[2]))))));
Sing := q -> Number(Tuples(AsList(GF(q)),4), t -> IsZero(t[1]*t[4]-t[2]*t[3]));
ZeroRow := q -> Number(Tuples(AsList(GF(q)),4), t -> (IsZero(t[1]) and IsZero(t[2])) or (IsZero(t[3]) and IsZero(t[4])));
P("x.grp.linear.order-of-gl.05: [q, singular, q^3+q^2-q, zero-row, missed=(q^2-1)(q-1)]: ", List([2,3,4,5], q -> [q, Sing(q), q^3+q^2-q, ZeroRow(q), Sing(q)-ZeroRow(q), (q^2-1)*(q-1)]),
  "; [[1,1],[1,1]] det ", DeterminantMat([[1,1],[1,1]]));
RankCounts := function(n,q) return Collected(List(Tuples(AsList(GF(q)), n*n), t -> RankMat(List([0..n-1], i -> t{[i*n+1..i*n+n]})))); end;
P("x.grp.linear.order-of-gl.06: (a) 2x2 rank counts q=2,3,4: ", List([2,3,4], q -> [q, RankCounts(2,q), [1,(q+1)*(q^2-1),(q^2-1)*(q^2-q)]]), "; (b) 3x3 over F2: ", RankCounts(3,2));
Flags3 := function(q) local L, Pl; L := Subspaces(GF(q)^3,1); Pl := Subspaces(GF(q)^3,2);
  return Number(Cartesian(AsList(L),AsList(Pl)), t -> IsSubset(t[2],t[1])); end;
P("x.grp.linear.order-of-gl.07: (a) planes of F_q^4 q=2,3,4: ", List([2,3,4], q -> [NrSub(4,q,2), (q^2+1)*(q^2+q+1)]),
  "; (b) flags in F_q^3 q=2,3: ", List([2,3], q -> [Flags3(q), (q^2+q+1)*(q+1)]),
  "; (c) [GL:B] vs prod (q^i-1)/(q-1), n=2..4 q=2,3: ", List([2..4], n -> List([2,3], q -> [Index(GL(n,q),Bgrp(n,q)), Product([1..n], i -> (q^i-1)/(q-1))])));
NrSubOrder := function(G, m) return Sum(Filtered(ConjugacyClassesSubgroups(G), c -> Size(Representative(c))=m), Size); end;
P("x.grp.linear.order-of-gl.09: (a) ", NrSubOrder(ElementaryAbelianGroup(8),4), " (b) ", NrSub(4,3,2), " [subspaces], ", NrSubOrder(ElementaryAbelianGroup(81),9), " [subgroups]",
  " (c) ", Sum(ConjugacyClassesSubgroups(ElementaryAbelianGroup(16)), Size));
G := GL(2,3); V := AsList(F3^2); Fix := g -> Number(V, x -> g*x = x);
A := Mat([[1,0],[0,2]],F3); C := Mat([[0,2],[1,0]],F3);
P("x.grp.linear.order-of-gl.10: (a) diag(1,2) order ", Order(A), " fixes ", Fix(A), "; involutions fixing exactly 3: ", Number(G, g -> Order(g)=2 and Fix(g)=3),
  "; (b) order-3 elements fixing only 0: ", Number(G, g -> Order(g)=3 and Fix(g)=1), "; (c) C order ", Order(C), " fixes ", Fix(C));
P("x.grp.linear.order-of-gl.11: line B gives (q^2-1)(q^2-2) for q=2,3: ", [(4-1)*(4-2), (9-1)*(9-2)]);
Compl := function(n,k,q) local W, U; W := Subspace(GF(q)^n, IdentityMat(n,GF(q)){[1..k]});
  return Number(Subspaces(GF(q)^n, n-k), U -> Dimension(Intersection(U,W)) = 0); end;
P("x.grp.linear.order-of-gl.12: complements of a plane in F3^4: ", Compl(4,2,3), "; sweep [n,k,q,count,q^(k(n-k))]: ", List([[3,1,2],[3,2,2],[4,2,2],[3,1,3],[4,1,3],[3,1,4]], t -> [t, Compl(t[1],t[2],t[3]), t[3]^(t[2]*(t[1]-t[2]))]));
P("x.grp.linear.order-of-gl.13: |GL2(Z/m)| m=4,6,9: ", List([4,6,9], m -> NrGLZm(2,m)), "; field formula ", List([4,6,9], m -> (m^2-1)*(m^2-m)));
FirstN := function(m) local n; n := 1; while not ForAny(ConjugacyClasses(GL(n,2)), c -> Order(Representative(c)) = m) do n := n+1; od; return n; end;
Cm := Mat([[0,0,1],[1,0,1],[0,1,0]],F2); Dm := Mat([[0,0,0,1],[1,0,0,1],[0,1,0,1],[0,0,1,1]],F2);
P("x.grp.linear.order-of-gl.14: least n with order 7: ", FirstN(7), ", order 5: ", FirstN(5), "; orders of C, D: ", [Order(Cm), Order(Dm)]);
P("x.grp.linear.order-of-gl.15: [q, #classes GL2(F_q), q^2-1, #commuting pairs, (q^2-1)|G|]: ",
  List([2,3,4,5,7], q -> [q, NrConjugacyClasses(GL(2,q)), q^2-1, Sum(ConjugacyClasses(GL(2,q)), c -> Size(c)*Size(Centralizer(GL(2,q),Representative(c)))), (q^2-1)*Size(GL(2,q))]),
  "; q=2 direct count ", Number(Tuples(AsList(GL(2,2)),2), t -> t[1]*t[2]=t[2]*t[1]), "; q=3 fraction ", 384/48^2);
SylInfo := function(q) local G, S, Cl, V, fx; G := GL(2,q); S := SylowSubgroup(G, SmallestRootInt(q));
  Cl := AsList(ConjugacyClassSubgroups(G, S)); V := AsList(GF(q)^2);
  fx := List(Cl, H -> Filtered(V, x -> ForAll(GeneratorsOfGroup(H), g -> g*x = x)));
  return [q, Length(Cl), q+1, ForAll(fx, f -> Length(f) = q), Size(Set(fx)) = Length(Cl), Size(Ugrp(2,q)) = q]; end;
P("x.grp.linear.order-of-gl.16: [q, n_p(GL2), q+1, fixed vectors form a line (q of them), lines distinct, |U2|=q]: ", List([2,3,4,5,7,8,9], SylInfo));
Invs := q -> Number(ConjugacyClasses(GL(2,q)), c -> Order(Representative(c))=2);
P("x.grp.linear.order-of-gl.17: [q, involutions, formula, #classes of involutions]: ", List([2,3,4,5,7,8,9], q -> [q, Sum(Filtered(ConjugacyClasses(GL(2,q)), c -> Order(Representative(c))=2), Size),
(function() if IsOddInt(q) then return q^2+q+1; else return q^2-1; fi; end)(), Invs(q)]),
  "; involutions of SL2(F_q) q odd = 1: ", List([3,5,7,9], q -> Number(ConjugacyClasses(SL(2,q)), c -> Order(Representative(c))=2 )));
Pn := function(n,q) return OrdGL(n,q)/q^(n*n); end;
P("x.grp.linear.order-of-gl.18: P_n(2) n=1..5,7: ", List([1,2,3,4,5,7], n -> Float(Pn(n,2))), "; P_50(2) ~ ", Float(Pn(50,2)), "; 1-x-x^2+x^5 at x=1/2 = ", 1-1/2-1/4+1/32, "; P_3(2) = ", Pn(3,2));
qq := Indeterminate(Rationals,"q");
GB := function(n,k) return Product([0..k-1], i -> (qq^(n-i)-1)/(qq^(i+1)-1)); end;
Parts := function(n,k) return Filtered(Tuples([0..n-k],k), l -> ForAll([1..k-1], i -> l[i] >= l[i+1])); end;
P("x.grp.linear.order-of-gl.19: Gaussian = sum over lambda for all 0<=k<=n<=7: ", ForAll([0..7], n -> ForAll([0..n], k -> GB(n,k)*qq^0 = Sum(Parts(n,k), lam -> qq^Sum(lam)) + 0*qq)),
  "; n=4,k=2: ", Sum(Parts(4,2), lam -> qq^Sum(lam)));
P("===== 03-centres-and-projective-groups.md");
F3 := GF(3);
P("grp.linear.pair-centres-of-sl2-f3-and-sl3-f3: Z(SL2(F3)) = ", AsSet(Centre(SL(2,3))), "; |SL3(F3)| ", Size(SL(3,3)), " |Z(SL3(F3))| ", Size(Centre(SL(3,3))),
  "; |Z(SL2(F5))| ", Size(Centre(SL(2,5))), "; cube roots of 1 in F7: ", Filtered([1..6], a -> a^3 mod 7 = 1), " |Z(SL3(F7))| ", Size(Centre(SL(3,7))));
P("grp.linear.pair-centres-of-sl2-f3-and-sl3-f3: matrices of M2(F3) commuting with u and l: ", Number(Tuples(AsList(F3),4), t -> ForAll([Eij(2,1,2,1,F3),Eij(2,2,1,1,F3)], e -> [[t[1],t[2]],[t[3],t[4]]]*e = e*[[t[1],t[2]],[t[3],t[4]]])), " (3 scalars expected)");
res := [];
for n in [2..4] do for q in [2,3,4,5,7,8,9] do if Size(GL(n,q)) < 10^9 then
  Add(res, [n,q, Size(Centre(GL(n,q))) = q-1, Size(Centre(SL(n,q))) = Gcd(n,q-1), IsCyclic(Centre(SL(n,q))),
            ForAll(Centre(GL(n,q)), IsScalarMat)]); fi; od; od;
P("grp.linear.centre-of-gl sweep [n,q,|Z(GL)|=q-1,|Z(SL)|=gcd,cyclic,scalar] failures: ", Filtered(res, t -> not ForAll(t{[3..6]}, x->x)), " of ", Length(res));
res := [];
for n in [2..4] do for q in [2,3,4,5,7,8,9] do if Size(GL(n,q)) < 10^9 then
  PG := PGL(n,q); PS := PSL(n,q);  # permutation groups on points of P^{n-1}
  Add(res, [n,q, Size(PG) = Size(SL(n,q)), Size(PS) = Size(SL(n,q))/Gcd(n,q-1), Index(PG,PS) = Gcd(n,q-1), Size(Centre(PG)) = 1, Size(Centre(PS)) = 1, (PS = PG) = ((q-1) mod n = 0 or Gcd(n,q-1)=1)]); fi; od; od;
P("grp.linear.projective-groups / psl-inside-pgl / projective-groups-centreless sweep [n,q,|PGL|=|SL|,|PSL|,index=gcd,Z(PGL)=1,Z(PSL)=1] failures: ", Filtered(res, t -> not ForAll(t{[3..7]}, x->x)), " of ", Length(res));
res := [];
for n in [2..4] do for q in [2,3,4,5,7,8,9] do if Size(GL(n,q)) < 10^9 then
  Add(res, [n, q, Size(Centre(SL(n,q))) = Size(Centre(GL(n,q))), (q-1) mod n = 0]); fi; od; od;
P("grp.linear.psl-inside-pgl (1): Z(SL)=Z(GL) iff (q-1)|n -- lesson says 'q-1 divides n'; [n,q,Z(SL)=Z(GL),(q-1)|n]: ", Filtered(res, t -> t[3] <> ((t[1] mod (t[2]-1)) = 0)), " (mismatches; empty = agree)");
ScalarsN := function(n,q) return Filtered(AsList(GF(q)), a -> not IsZero(a) and IsOne(a^n)); end;
P("grp.linear.eg-centres-of-small-special-linear-groups: a with a^n=1: SL2(F5) ", List(ScalarsN(2,5), IntFFE), " SL3(F4) ", ScalarsN(3,4), " SL3(F7) ", List(ScalarsN(3,7),IntFFE),
  " SL4(F5) ", List(ScalarsN(4,5),IntFFE), " SL4(F3) ", List(ScalarsN(4,3),IntFFE), " SL6(F7) ", List(ScalarsN(6,7),IntFFE),
  "; centre orders computed SL2(5),SL3(4),SL3(7),SL4(5),SL4(3): ", List([[2,5],[3,4],[3,7],[4,5],[4,3]], t -> Size(Centre(SL(t[1],t[2])))));
P("grp.linear.eg-orders-of-small-projective-groups: q=2,3,4,5,7,8,9,11 |PGL2| ", List([2,3,4,5,7,8,9,11], q -> Size(PGL(2,q))), " |PSL2| ", List([2,3,4,5,7,8,9,11], q -> Size(PSL(2,q))),
  "; |PSL3(2)|,|PGL3(2)| ", [Size(PSL(3,2)), Size(PGL(3,2))]);
G := GL(2,3); S := SL(2,3);
autos := Set(List(G, g -> List(GeneratorsOfGroup(S), x -> g*x*g^-1)));
inn := Set(List(S, g -> List(GeneratorsOfGroup(S), x -> g*x*g^-1)));
P("grp.linear.eg-inner-automorphisms-of-gl: GL2(F3) induces ", Length(autos), " automorphisms of SL2(F3), inner ", Length(inn));
P("grp.linear.false-psl-equals-pgl: |PSL2(3)|,|PGL2(3)| ", [Size(PSL(2,3)),Size(PGL(2,3))], "; diag(2,1) in SL2(F3)*scalars: ", Dg([2,1],F3) in ClosureGroup(SL(2,3), -One(GL(2,3))));
tr0 := Filtered(GL(2,3), g -> IsZero(TraceMat(g)));
P("grp.linear.false-sl-isomorphic-to-pgl: involutions SL2(F3) ", Number(SL(2,3), g->Order(g)=2), ", PGL2(F3) ", Number(PGL(2,3), g -> Order(g)=2),
  "; invertible trace-0 in GL2(F3): ", Length(tr0), " with g^2=I ", Number(tr0, g -> IsOne(g^2)), " with g^2=-I ", Number(tr0, g -> IsOne(-g^2)),
  "; centres ", [Size(Centre(SL(2,3))), Size(Centre(PGL(2,3)))], " IdGroups ", [IdGroup(SL(2,3)), IdGroup(PGL(2,3))]);
PC := DirectProduct(PSL(2,3), CyclicGroup(IsPermGroup,2));
y := Mat([[0,2],[1,0]],F3);
P("grp.linear.false-sl-is-psl-times-centre: involutions in PSL2(3)xC2 ", Number(PC, g -> Order(g)=2), "; y^2 = -I ", IsOne(-y^2), "; subgroups of order 12 in SL2(F3): ",
  Number(ConjugacyClassesSubgroups(SL(2,3)), c -> Size(Representative(c))=12));
res := [];
for t in [[2,3],[2,5],[2,7],[3,4],[3,7],[2,9]] do
  Add(res, [t, Gcd(t[1],t[2]-1), Size(Centre(PGL(t[1],t[2]))), Size(Centre(DirectProduct(PSL(t[1],t[2]),CyclicGroup(IsPermGroup,Gcd(t[1],t[2]-1)))))]); od;
P("grp.linear.false-pgl-is-psl-times-cyclic [[n,q],d,|Z(PGL)|,|Z(PSL x C_d)|]: ", res);
P("grp.linear.false-centre-of-sl-has-order-n: |Z(SL2(F2))|, |Z(SL3(F3))| = ", [Size(Centre(SL(2,2))), Size(Centre(SL(3,3)))]);
P("x.grp.linear.centres-and-projective-groups.01: [n,q,|GL|,|Z(GL)|,|Z(SL)|,|PGL|,|PSL|]: ", List([[2,2],[2,3],[2,4],[2,5],[3,2],[3,3],[3,4]], t ->
  [t[1],t[2],Size(GL(t[1],t[2])),Size(Centre(GL(t[1],t[2]))),Size(Centre(SL(t[1],t[2]))),Size(PGL(t[1],t[2])),Size(PSL(t[1],t[2]))]));
P("x.grp.linear.centres-and-projective-groups.03: (a) PSL2(8)=PGL2(8) ", PSL(2,8)=PGL(2,8), " (b) PSL3(7)=PGL3(7) ", PSL(3,7)=PGL(3,7), " index ", Index(PGL(3,7),PSL(3,7)),
  " (c) |Z(SL3(F5))| ", Size(Centre(SL(3,5))), " (d) index PSL4(5) in PGL4(5) ", Size(SL(4,5))/(Size(SL(4,5))/Gcd(4,4)),
  " (e) SL2(4)~PGL2(4) ", IdGroup(SL(2,4)) = IdGroup(PGL(2,4)), " (f) SL2(5)~PGL2(5) ", IdGroup(SL(2,5)) = IdGroup(PGL(2,5)));
P("x.grp.linear.centres-and-projective-groups.03(d) direct: [PGL4(F5):PSL4(F5)] via perm groups = ", Index(PGL(4,5), PSL(4,5)));
i9 := First(AsList(GF(9)), a -> a^2 = -One(GF(9)));
P("x.grp.linear.centres-and-projective-groups.05: a^4=1 in F13 ", Filtered([1..12], a -> a^4 mod 13 = 1), " F7 ", Filtered([1..6], a -> a^4 mod 7 = 1),
  " F8 ", Number(AsList(GF(8)), a -> IsOne(a^4)), " F9 ", Set(Filtered(AsList(GF(9)), a -> IsOne(a^4))) = Set([One(GF(9)), -One(GF(9)), i9, -i9]),
  "; gcd formula q=2..13: ", ForAll([2,3,4,5,7,8,9,11,13], q -> ForAll([1..12], n -> Number(AsList(GF(q)), a -> IsOne(a^n)) = Gcd(n,q-1))),
  "; |Z(SL4(F9))| ", Size(Centre(SL(4,9))));
Pw := function(w, n, F) return PermutationMat(w^-1, n, F); end;
CommPerm := function(n,q) return Centralizer(GL(n,q), Group(List(GeneratorsOfGroup(SymmetricGroup(n)), w -> Pw(w,n,GF(q))))); end;
P("x.grp.linear.centres-and-projective-groups.06: (a) |C_GL2(F_q)(E12(1))| q=2,3,4,5,7 ", List([2,3,4,5,7], q -> [Size(Centralizer(GL(2,q),Eij(2,1,2,1,GF(q)))), q*(q-1)]),
  "; (c) |commutant of perm matrices| [n,q,size,formula]: ", List([[3,2],[3,3],[3,4],[4,2],[4,3],[2,3],[2,5]], t -> [t[1],t[2],Size(CommPerm(t[1],t[2])),
     (function(n,q) if n mod SmallestRootInt(q) = 0 then return q*(q-1); else return (q-1)^2; fi; end)(t[1],t[2])]),
  "; GL3(F2) set = {I}: ", Size(CommPerm(3,2)) = 1);
res := [];
for t in [[2,3],[2,4],[2,5],[3,3],[3,4],[3,5],[4,3]] do
  c := PermutationMat(CycleFromList([1..t[1]])^-1, t[1], GF(t[2]));
  Add(res, [t, ForAll(Centralizer(Centralizer(GL(t[1],t[2]), Tgrp(t[1],t[2])), c), IsScalarMat)]); od;
P("x.grp.linear.centres-and-projective-groups.07: (b) |F|>=3 commutant of T_n and P_c scalar: ", res, "; F2: P_c not scalar commutes with T_n={I}: ", Size(Tgrp(3,2)));
res := [];
for t in [[2,3],[2,4],[2,5],[3,3],[3,4],[3,5]] do Add(res, [t, ForAll(Centre(Bgrp(t[1],t[2])), IsScalarMat) and Size(Centre(Bgrp(t[1],t[2]))) = t[2]-1]); od;
P("x.grp.linear.centres-and-projective-groups.10: (a) Z(B_n)=scalars ", res, "; (b) B2(F2) abelian ", IsAbelian(Bgrp(2,2)), " Z(B3(F2)) = {I,E13(1)} ", AsSet(Centre(Bgrp(3,2))) = AsSet([One(GL(3,2)), Eij(3,1,3,1,GF(2))]));
P("x.grp.linear.centres-and-projective-groups.11: S3, H=<(1,2)>: Z(H)=H ", Centre(Group((1,2)))=Group((1,2)), " |Z(S3)| ", Size(Centre(SymmetricGroup(3))));
P("x.grp.linear.centres-and-projective-groups.14: PGL2(F3)~S4 ", IdGroup(PGL(2,3)) = IdGroup(SymmetricGroup(4)), " PSL2(F3)~A4 ", IdGroup(PSL(2,3)) = IdGroup(AlternatingGroup(4)), " |P^1(F3)| ", Length(NormedRowVectors(GF(3)^2)));
res := [];
for t in [[2,3],[2,5],[3,4],[4,3]] do
  d := Gcd(t[1],t[2]-1); SLg := SL(t[1],t[2]); PS := PSL(t[1],t[2]); PG := PGL(t[1],t[2]); PC := DirectProduct(PS, CyclicGroup(IsPermGroup,d));
  Add(res, [t, d, [Size(Centre(SLg)), Size(Centre(PG)), Size(Centre(PC))], [IsPerfect(SLg), IsPerfect(PC)],
    [Number(ConjugacyClasses(SLg), c -> Order(Representative(c))=2), Sum(Filtered(ConjugacyClasses(PC), c -> Order(Representative(c))=2), Size)]]); od;
P("x.grp.linear.centres-and-projective-groups.15: [[n,q],d,[|Z(SL)|,|Z(PGL)|,|Z(PSL x Cd)|],[SL perfect, PSLxCd perfect],[#inv classes SL, #inv PSLxCd]]: ", res);
P("x.grp.linear.centres-and-projective-groups.15: d values for nq<=12: ", List(Filtered(Cartesian([2..6],[2,3,4,5]), t -> t[1]*t[2] <= 12), t -> [t, Gcd(t[1],t[2]-1)]),
  "; SL2(F3) element orders ", Set(List(SL(2,3),Order)), " subgroups of order 2: ", Number(ConjugacyClassesSubgroups(SL(2,3)), c -> Size(Representative(c))=2));
res := [];
for n in [2..4] do for q in [2,3,4,5,7,8,9] do if Size(GL(n,q)) < 10^9 then
  Add(res, [n,q, IsPerfect(SL(n,q)), AbelianInvariants(PGL(n,q)), Gcd(n,q-1)]); fi; od; od;
P("grp.linear.sl-perfect / x.grp.linear.centres-and-projective-groups.16: non-perfect SL_n(q): ", List(Filtered(res, t -> not t[3]), t -> t{[1,2]}),
  "; PGL_n(q)/PGL' = C_d fails at: ", List(Filtered(res, t -> Product(t[4]) <> t[5] or Length(t[4]) > 1), t -> [t[1],t[2],t[4],t[5]]));
P("x.grp.linear.centres-and-projective-groups.16(c): (1 2 3) = [(1 2),(1 3)] lesson convention: ", LCp((1,2),(1,3)) = (1,2,3));
P("grp.linear.centraliser-of-elementary-matrices: all matrices (not only invertible) commuting with every E_ij(1) are scalar, n=2 q=2,3,5; n=3 q=2,3: ",
  List([[2,2],[2,3],[2,5],[3,2],[3,3]], t -> (function(n,q) local F, Es; F := GF(q); Es := Concatenation(List([1..n], i -> List(Filtered([1..n], j -> j <> i), j -> Eij(n,i,j,1,F))));
    return ForAll(Tuples(AsList(F), n*n), v -> (function(A) return not ForAll(Es, e -> A*e = e*A) or IsScalarMat(A) and true or IsZero(A); end)(List([1..n], i -> v{[(i-1)*n+1..i*n]}))); end)(t[1],t[2])));
P("grp.linear.kernel-on-lines: kernel of GL_n(q) on points of P^{n-1} = scalars, (n,q) in (2,3),(2,4),(3,2),(3,3),(2,5): ",
  List([[2,3],[2,4],[3,2],[3,3],[2,5]], t -> Size(Kernel(ActionHomomorphism(GL(t[1],t[2]), NormedRowVectors(GF(t[2])^t[1]), OnLines))) = t[2]-1));
P("grp.linear.eg-diagonal-matrices-not-central: q=3,5: diag(t,1)E12(1) has (1,2) entry t, E12(1)diag(t,1) has 1: ",
  ForAll([3,5], q -> ForAll(Filtered(AsList(GF(q)), t -> not IsZero(t) and not IsOne(t)), t -> (Dg([t,1],GF(q))*Eij(2,1,2,1,GF(q)))[1][2] = t and (Eij(2,1,2,1,GF(q))*Dg([t,1],GF(q)))[1][2] = One(GF(q)))), "; T_n(F2) trivial: ", Size(Tgrp(3,2)));
P("x.grp.linear.centres-and-projective-groups.13: (c) over F_q, Z(SL_n) trivial iff PSL_n = PGL_n (as images in PGL), n=2..4, q<=9: ",
  ForAll(Filtered(Cartesian([2..4],[2,3,4,5,7,8,9]), t -> Size(GL(t[1],t[2])) < 10^8), t -> (Size(Centre(SL(t[1],t[2]))) = 1) = (Size(PSL(t[1],t[2])) = Size(PGL(t[1],t[2])))));
P("x.grp.linear.centres-and-projective-groups.08: (F_q part only) [q, |PGL2(q)|/|PSL2(q)|, gcd(2,q-1)], q<=16: ", List([2,3,4,5,7,8,9,11,13,16], q -> [q, Size(PGL(2,q))/Size(PSL(2,q)), Gcd(2,q-1)]));
P("===== 04-transvections.md");
F5 := GF(5); F7 := GF(7); F3 := GF(3); F2 := GF(2);
e := function(i,j,c,F) return Eij(2,i,j,c,F); end;
A := Dg([2,3],F5);
P("grp.linear.pair-diagonal-over-f5-and-euclid-over-z: E21(3)E12(2)E21(1)A = E12(1): ", e(2,1,3,F5)*e(1,2,2,F5)*e(2,1,1,F5)*A = e(1,2,1,F5),
  "; A = E21(4)E12(3)E21(2)E12(1): ", A = e(2,1,4,F5)*e(1,2,3,F5)*e(2,1,2,F5)*e(1,2,1,F5));
EZ := function(i,j,c) local M; M := IdentityMat(2); M := MutableCopyMat(M); M[i][j] := c; return M; end;
B := [[8,3],[5,2]];
P("grp.linear.pair-diagonal-over-f5-and-euclid-over-z: E21(-2)E12(-1)E21(-1)E12(-1)B = I: ", EZ(2,1,-2)*EZ(1,2,-1)*EZ(2,1,-1)*EZ(1,2,-1)*B = IdentityMat(2),
  "; B = E12(1)E21(1)E12(1)E21(2): ", B = EZ(1,2,1)*EZ(2,1,1)*EZ(1,2,1)*EZ(2,1,2), "; intermediate rows: ", [EZ(1,2,-1)*B, EZ(2,1,-1)*EZ(1,2,-1)*B, EZ(1,2,-1)*EZ(2,1,-1)*EZ(1,2,-1)*B]);
# relations sweep
bad := [];
for n in [2..4] do for q in [2,3,4,5] do F := GF(q);
  for i in [1..n] do for j in [1..n] do if i<>j then for k in [1..n] do for l in [1..n] do if k<>l then for a in AsList(F) do for b in AsList(F) do
    if i=k and j=l and Eij(n,i,j,a,F)*Eij(n,i,j,b,F) <> Eij(n,i,j,a+b,F) then Add(bad,[1,n,q]); fi;
    if j=k and i<>l and LC(Eij(n,i,j,a,F),Eij(n,j,l,b,F)) <> Eij(n,i,l,a*b,F) then Add(bad,[2,n,q]); fi;
    if j<>k and i<>l and Eij(n,i,j,a,F)*Eij(n,k,l,b,F) <> Eij(n,k,l,b,F)*Eij(n,i,j,a,F) then Add(bad,[3,n,q]); fi;
  od; od; fi; od; od; fi; od; od;
  for d in Tuples(Filtered(AsList(F), x -> not IsZero(x)), n) do D := DiagonalMat(d);
    for i in [1..n] do for j in [1..n] do if i<>j then for a in AsList(F) do
      if D*Eij(n,i,j,a,F)*D^-1 <> Eij(n,i,j,d[i]/d[j]*a,F) or LC(D,Eij(n,i,j,a,F)) <> Eij(n,i,j,(d[i]/d[j]-1)*a,F) then Add(bad,[4,n,q]); fi; od; fi; od; od; od;
od; od;
P("grp.linear.elementary-matrix-relations sweep n=2..4, q=2..5 (lesson commutator xyx^-1y^-1): failures ", Set(bad));
P("grp.linear.eg-quarter-turn-as-three-transvections: over Z ", EZ(1,2,1)*EZ(2,1,-1)*EZ(1,2,1), " square ", (EZ(1,2,1)*EZ(2,1,-1)*EZ(1,2,1))^2,
  "; general a, q<=9: ", ForAll([2,3,4,5,7,8,9], q -> ForAll(Filtered(AsList(GF(q)), x -> not IsZero(x)), a -> e(1,2,a,GF(q))*e(2,1,-a^-1,GF(q))*e(1,2,a,GF(q)) = [[0,a],[-a^-1,0]]*One(GF(q)))),
  "; F2: equals swap ", e(1,2,1,F2)*e(2,1,1,F2)*e(1,2,1,F2) = Mat([[0,1],[1,0]],F2));
P("grp.linear.eg-diagonal-matrix-as-transvections: diag(a,1/a) = E21(-1)E12(1-1/a)E21(a)E12(1/a^2-1/a) for all a, q<=13: ",
  ForAll([2,3,4,5,7,8,9,11,13], q -> ForAll(Filtered(AsList(GF(q)), x -> not IsZero(x)), a -> Dg([a,a^-1],GF(q)) = e(2,1,-1,GF(q))*e(1,2,1-a^-1,GF(q))*e(2,1,a,GF(q))*e(1,2,a^-2-a^-1,GF(q)))),
  "; reduction E21(-a)E12((1-a)/a)E21(1)A = E12(a^-2-a^-1): ", ForAll([3,5,7,9], q -> ForAll(Filtered(AsList(GF(q)), x -> not IsZero(x)), a -> e(2,1,-a,GF(q))*e(1,2,(1-a)/a,GF(q))*e(2,1,1,GF(q))*Dg([a,a^-1],GF(q)) = e(1,2,a^-2-a^-1,GF(q)))),
  "; a=2 in F5 gives (4,3,2,1): ", [-One(F5), 1-2^-1*One(F5), 2*One(F5), (2^-2-2^-1)*One(F5)]);
A3 := Mat([[0,1,1],[1,1,0],[1,0,0]],F2); E3 := function(i,j) return Eij(3,i,j,1,F2); end;
P("grp.linear.eg-reduce-a-matrix-in-sl3-f2: det ", DeterminantMat(A3), "; E31E21E12 A E13E23 = I: ", IsOne(E3(3,1)*E3(2,1)*E3(1,2)*A3*E3(1,3)*E3(2,3)),
  "; A = E12E21E31E23E13: ", A3 = E3(1,2)*E3(2,1)*E3(3,1)*E3(2,3)*E3(1,3), "; after step 2 ", E3(1,2)*A3, " after step 3 ", E3(3,1)*E3(2,1)*E3(1,2)*A3);
IsTransv := g -> not IsOne(g) and RankMat(g - One(g)) = 1 and IsZero((g - One(g))^2);
NrTransv := function(n,q) return Number(SL(n,q), IsTransv); end;
P("grp.linear.eg-counting-transvections: [n,q,count,formula]: ", List([[2,2],[2,3],[2,4],[2,5],[3,2],[3,3],[4,2],[2,7],[3,4]], t -> [t[1],t[2],NrTransv(t[1],t[2]), (t[2]^t[1]-1)*(t[2]^(t[1]-1)-1)/(t[2]-1)]),
  "; SL3(F2): involutions = transvections ", Filtered(SL(3,2), g -> Order(g)=2) = Filtered(SL(3,2), IsTransv), "; SL2(F2) ", Filtered(SL(2,2), g -> Order(g)=2) = Filtered(SL(2,2), IsTransv));
A7 := [[7,5],[4,3]];
P("grp.linear.eg-euclid-on-a-matrix-of-sl2-z: E21(-1)E12(1)E12(-3)E21(-1)E12(-1)A = I ", EZ(2,1,-1)*EZ(1,2,1)*EZ(1,2,-3)*EZ(2,1,-1)*EZ(1,2,-1)*A7 = IdentityMat(2),
  "; A = E12(1)E21(1)E12(2)E21(1) ", A7 = EZ(1,2,1)*EZ(2,1,1)*EZ(1,2,2)*EZ(2,1,1),
  "; same five on -A give -I ", EZ(2,1,-1)*EZ(1,2,1)*EZ(1,2,-3)*EZ(2,1,-1)*EZ(1,2,-1)*(-A7) = -IdentityMat(2),
  "; E12(-2)(-A) ", EZ(1,2,-2)*(-A7), " then E21(4): ", EZ(2,1,4)*EZ(1,2,-2)*(-A7),
  "; E21(5)[[-1,0],[5,-1]] = ", EZ(2,1,5)*[[-1,0],[5,-1]]);
x := e(1,2,1,F2); y := e(2,1,1,F2); r := x*y;
P("grp.linear.false-sl2-always-perfect W1: r ", r, " r^2 ", r^2, " r^3=I ", IsOne(r^3), " [x,y]=r^2 ", LC(x,y) = r^2, " |SL2(2)'| index ", Index(SL(2,2), DerivedSubgroup(SL(2,2))));
bi := Mat([[0,-1],[1,0]],F3); bj := Mat([[1,1],[1,-1]],F3); bk := bi*bj;
Q := Group(bi,bj); S := SL(2,3);
P("grp.linear.false-sl2-always-perfect W2: i^2=j^2=-I ", IsOne(-bi^2) and IsOne(-bj^2), " ji=-ij ", bj*bi = -bi*bj, " k ", bk, " |Q| ", Size(Q),
  " trace0 det1 count ", Number(S, g -> IsZero(TraceMat(g))), " Q = {+-I} u trace0 ", AsSet(Q) = AsSet(Filtered(S, g -> IsZero(TraceMat(g)) or IsScalarMat(g))),
  " [E12(1),E21(1)] = i ", LC(e(1,2,1,F3),e(2,1,1,F3)) = bi, " E12(1) i E12(1)^-1 = j ", e(1,2,1,F3)*bi*e(1,2,1,F3)^-1 = bj, " SL2(3)'=Q ", DerivedSubgroup(S) = Q, " index ", Index(S, DerivedSubgroup(S)));
P("grp.linear.false-transvections-conjugate-in-sl2: E12(1)~E12(-1) in SL2(F3) ", IsConjugate(S, e(1,2,1,F3), e(1,2,-1,F3)), " |C(E12(1))| ", Size(Centralizer(S, e(1,2,1,F3))),
  " class size ", Size(ConjugacyClass(S, e(1,2,1,F3))), " #transv ", NrTransv(2,3));
r0 := [[1,1],[0,1]]*[[1,0],[1,1]];
P("grp.linear.false-product-of-transvections-is-a-transvection: F2 r order ", Order(r), " transv ", IsTransv(r), "; over Z product ", r0, " trace ", TraceMat(r0), " charpoly ", CharacteristicPolynomial(r0));
J := Mat([[1,1,0],[0,1,1],[0,0,1]],F2); g3 := Mat([[1,0,0],[0,0,1],[0,1,1]],F2);
P("grp.linear.false-unipotent-is-a-transvection: J order ", Order(J), " (J-I)^2 ", (J-One(J))^2, " (J-I)^3=0 ", IsZero((J-One(J))^3), " fixed space dim ", 3 - RankMat(J - One(J)),
  " transv ", IsTransv(J), "; g order ", Order(g3), " charpoly ", Factors(CharacteristicPolynomial(g3)), " det ", DeterminantMat(g3), " (g-I) nilpotent ", IsZero((g3-One(g3))^3));
H4 := Group(e(1,2,1,GF(4)), e(2,1,1,GF(4)));
P("grp.linear.false-two-transvections-generate-sl2: |<E12(1),E21(1)>| in SL2(F4) ", Size(H4), " of ", Size(SL(2,4)), " E12(w) in it ", e(1,2,Z(4),GF(4)) in H4);
P("grp.linear.false-derived-subgroup-of-gl2-f2: |GL2(2)'| ", Size(DerivedSubgroup(GL(2,2))), "; GL'=SL sweep n=2..4,q<=9 failures: ",
  Filtered(Filtered(Cartesian([2..4],[2,3,4,5,7,8,9]), t -> Size(GL(t[1],t[2])) < 10^8), t -> DerivedSubgroup(GL(t[1],t[2])) <> SL(t[1],t[2])),
  "; GL2(3)'=SL2(3) ", DerivedSubgroup(GL(2,3)) = SL(2,3));
P("grp.linear.false-transvections-generate-gl: det diag(2,1) in F3 ", DeterminantMat(Dg([2,1],F3)), "; <transvections of GL2(3)> = SL2(3) ", Group(Filtered(GL(2,3), IsTransv)) = SL(2,3));
res := [];
for t in [[2,3],[2,5],[2,7],[2,9],[2,4],[2,8],[3,2],[3,3],[3,4],[4,2],[4,3]] do
  cl := Filtered(ConjugacyClasses(SL(t[1],t[2])), c -> IsTransv(Representative(c)));
  Add(res, [t, List(cl, Size)]); od;
P("grp.linear.transvections-conjugate: SL-classes of transvections [n,q] sizes: ", res);
res := [];
nz := 0; sq := 0;
for q in [3,4,5,7,8,9,11] do F := GF(q); nz := Filtered(AsList(F), x -> not IsZero(x)); sq := Set(List(nz, x -> x^2));
  Add(res, ForAll(nz, c -> ForAll(nz, c2 -> IsConjugate(SL(2,q), e(1,2,c,F), e(1,2,c2,F)) = (c2/c in sq)))); od;
P("grp.linear.conjugacy-of-transvections (2): E12(c)~E12(c') iff c'/c square, q=3..11: ", res);
res := [];
for m in [2..12] do R := ZmodnZ(m); G := Group([[1,1],[0,1]]*One(R), [[1,0],[1,1]]*One(R));
  Add(res, [m, Size(G), m^3*Product(Set(Factors(m)), p -> (1 - 1/p^2)), Number(Tuples(AsList(R),4), t -> IsOne(t[1]*t[4]-t[2]*t[3]))]); od;
P("grp.linear.sl2-over-the-integers (2): [m, |<E12(1),E21(1)> mod m|, m^3 prod(1-1/p^2), |SL2(Z/m)| by count]: ", res);
# Exercises
A71 := Mat([[3,2],[5,6]],F7);
P("x.grp.linear.transvections.01: (a) det ", DeterminantMat(A71), " A = E12(6)E21(5)E12(1) ", A71 = e(1,2,6,F7)*e(2,1,5,F7)*e(1,2,1,F7), " E21(2)E12(1)A=E12(1) ", e(2,1,2,F7)*e(1,2,1,F7)*A71 = e(1,2,1,F7),
  "; (b) [[4,7],[1,2]] = E12(3)E21(1)E12(1) ", [[4,7],[1,2]] = EZ(1,2,3)*EZ(2,1,1)*EZ(1,2,1), " E21(-1)E12(1)E12(-4)A = E12(1) ", EZ(2,1,-1)*EZ(1,2,1)*EZ(1,2,-4)*[[4,7],[1,2]] = EZ(1,2,1));
T3 := Filtered(SL(2,3), IsTransv); prods2 := Set(Concatenation([One(S)], T3, List(Cartesian(T3,T3), p -> p[1]*p[2])));
prods3 := Set(List(Cartesian(T3,T3,T3), p -> p[1]*p[2]*p[3]));
P("x.grp.linear.transvections.02: (a) sweep q<=9 g in SL2, g<>I, (g-I)^2=0 => transv: ", ForAll([2,3,4,5,7,8,9], q -> ForAll(SL(2,q), g -> IsOne(g) or not IsZero((g-One(g))^2) or IsTransv(g))),
  " (b) E12(1)E21(1) transv over F_q q<=9: ", List([2,3,4,5,7,8,9], q -> IsTransv(e(1,2,1,GF(q))*e(2,1,1,GF(q)))),
  " (c) -I among products of <=2 transvections in SL2(3): ", -One(S) in prods2, ", of 3: ", -One(S) in prods3, " (d) not CAS");
P("x.grp.linear.transvections.03: (a) ", List([[2,4],[2,5],[3,3],[4,2]], t -> NrTransv(t[1],t[2])), " (b) |C_SL2(q)(E12(1))| q=2..9 [q,size]: ",
  List([2,3,4,5,7,8,9], q -> [q, Size(Centralizer(SL(2,q), e(1,2,1,GF(q))))]), " (c) class sizes: ", List([2,3,4,5,7,8,9], q -> Size(ConjugacyClass(SL(2,q), e(1,2,1,GF(q))))));
P("x.grp.linear.transvections.04: sweep q<=9, g in SL2(q)\\{I}: transv iff tr=2: ", ForAll([2,3,4,5,7,8,9], q -> ForAll(SL(2,q), g -> IsOne(g) or IsTransv(g) = (TraceMat(g) = 2*One(GF(q))))),
  "; X witness: det diag(2,1/2)=1 trace ", 2+1/2, "; Y witness: E12(1)-I nonzero, square 0 ", not IsZero(e(1,2,1,F3)-One(F3)), IsZero((e(1,2,1,F3)-One(F3)*IdentityMat(2))^2));
P("x.grp.linear.transvections.05: E12(1)E21(-1)E12(1) over Q = ", EZ(1,2,1)*EZ(2,1,-1)*EZ(1,2,1), " (Omega, not swap); det swap ", DeterminantMat([[0,1],[1,0]]),
  "; repaired steps sweep q in {3,5,7}: all A in SL2 with a<>0: E21(-c/a)A rows (a,b),(0,1/a), then *E12(-b/a) = diag(a,1/a): ",
  ForAll([3,5,7], q -> ForAll(SL(2,q), g -> IsZero(g[1][1]) or (e(2,1,-g[2][1]/g[1][1],GF(q))*g*e(1,2,-g[1][2]/g[1][1],GF(q)) = Dg([g[1][1], g[1][1]^-1],GF(q))))));
P("x.grp.linear.transvections.07: [q, #SL-classes of transvections, E12(1)~E12(-1)]: ", List([7,8,13], q -> [q, Number(ConjugacyClasses(SL(2,q)), c -> IsTransv(Representative(c))), IsConjugate(SL(2,q), e(1,2,1,GF(q)), e(1,2,-1,GF(q)))]),
  "; squares in F7* ", Set(List([1..6], a -> a^2 mod 7)), " 5^2 mod 13 ", 25 mod 13);
res := [];
for n in [2,3,4] do for q in [2,3,4,5] do if Size(SL(n,q)) < 10^8 then
  Add(res, [n,q, Group(Concatenation(Concatenation(List([1..n-1], i -> List(FGens(q), c -> Eij(n,i,i+1,c,GF(q))))), Concatenation(List([1..n-1], i -> List(FGens(q), c -> Eij(n,i+1,i,c,GF(q))))))) = SL(n,q),
    ClosureGroup(Ugrp(n,q), List(GeneratorsOfGroup(Ugrp(n,q)), TransposedMat)) = SL(n,q)]); fi; od; od;
P("x.grp.linear.transvections.08: adjacent E_{i,i+1}(a),E_{i+1,i}(a) generate SL; U and lower U generate SL [n,q,..]: ", res);
P("x.grp.linear.transvections.09: (a) <E12(1),E21(1)> = SL2(p) p<=13: ", List([2,3,5,7,11,13], p -> Group(e(1,2,1,GF(p)), e(2,1,1,GF(p))) = SL(2,p)),
  " (b) orders in SL2(4), SL2(9): ", List([4,9], q -> [Size(Group(e(1,2,1,GF(q)), e(2,1,1,GF(q)))), Size(SL(2,q))]), " index formula p(p^2+1) for p=2,3: ", [2*5, 3*10]);
NHom := function(G, m) return Product(AbelianInvariants(G), a -> Gcd(a, m)); end;
NrBetween := function(n,q) local hom; hom := NaturalHomomorphismByNormalSubgroup(GL(n,q), SL(n,q)); return Length(AllSubgroups(Image(hom))); end;
P("x.grp.linear.transvections.11: (a) #NHom(GL2(7),C4), (GL2(4),C6), (GL2(3),C6), (GL2(2),C4): ", [NHom(GL(2,7),4), NHom(GL(2,4),6), NHom(GL(2,3),6), NHom(GL(2,2),4)],
  " (b) # SL<=H<=GL for GL2(7), GL3(2): ", [NrBetween(2,7), NrBetween(3,2)]);
P("x.grp.linear.transvections.12: GL2(F2) has a nontrivial hom to C2: ", NHom(GL(2,2),2) = 2, "; GL_n(q)/GL' cyclic of order q-1 except (2,2), n<=3,q<=7: ",
  List(Filtered(Cartesian([1..3],[2,3,4,5,7]), t -> AbelianInvariants(GL(t[1],t[2])) <> AbelianInvariants(CyclicGroup(t[2]-1)) and not (t[2]=2 and AbelianInvariants(GL(t[1],t[2])) = [])), t -> t));
P("x.grp.linear.transvections.13: (c) normal closure of E12(1) in SL2(q) is SL2(q), q<=11: ", List([2,3,4,5,7,8,9,11], q -> NormalClosure(SL(2,q), Group(e(1,2,1,GF(q)))) = SL(2,q)),
  "; (b) n=3: ", List([2,3,4], q -> NormalClosure(SL(3,q), Group(Eij(3,1,2,1,GF(q)))) = SL(3,q)),
  "; Omega E12(b) Omega^-1 = E21(-b) q=5: ", ForAll(AsList(F5), b -> Mat([[0,1],[-1,0]],F5)*e(1,2,b,F5)*Mat([[0,1],[-1,0]],F5)^-1 = e(2,1,-b,F5)));
P3 := PermutationMat((1,2,3)^-1, 3, F2);
inv := Filtered(SL(3,2), g -> Order(g) = 2);
P("x.grp.linear.transvections.14: P e1=e2: ", P3*[1,0,0]*One(F2) = [0,1,0]*One(F2), " |<E12(1),P>| ", Size(Group(E3(1,2), P3)), " P E12 P^-1 = E23 ", P3*E3(1,2)*P3^-1 = E3(2,3), " P E23 P^-1 = E31 ", P3*E3(2,3)*P3^-1 = E3(3,1),
  " commutators [E12,E23]=E13 ", LC(E3(1,2),E3(2,3)) = E3(1,3), " [E23,E31]=E21 ", LC(E3(2,3),E3(3,1)) = E3(2,1), " [E31,E12]=E32 ", LC(E3(3,1),E3(1,2)) = E3(3,2),
  "; (b) max |<s,t>| over involutions ", Maximum(List(Cartesian([inv[1]], inv), p -> Size(Group(p[1],p[2])))), " (one class of involutions: ", Number(ConjugacyClasses(SL(3,2)), c -> Order(Representative(c))=2), ") max element order in GL3(2) ", Maximum(List(GL(3,2), Order)));
res := [];
p := 0; syl := 0;
for q in [2,3,4,5,7,8,9] do p := SmallestRootInt(q); G := SL(2,q); syl := ConjugacyClassSubgroups(G, SylowSubgroup(G,p));
  Add(res, [q, Size(syl), q+1, Set(List(syl, U -> Number(U, IsTransv))), Filtered(G, g -> Order(g) = p) = Filtered(G, IsTransv)]); od;
P("x.grp.linear.transvections.15: [q, #Sylow p, q+1, transv per Sylow, elements of order p = transvections]: ", res);
M16 := [[7,10],[30,43]];
P("x.grp.linear.transvections.16: (a) E21(4)E12(3)E21(2)E12(1) over Z ", EZ(2,1,4)*EZ(1,2,3)*EZ(2,1,2)*EZ(1,2,1), " det ", DeterminantMat(M16), " mod 5 ", M16 mod 5,
  "; [[2,5],[5,13]] det ", DeterminantMat([[2,5],[5,13]]), " mod 5 ", [[2,5],[5,13]] mod 5, " (b) 2 mod 5 in {1,4}: ", 2 in [1,4]);
# Ex 17 BFS
BFSLen := function(G, gens) local els, dist, frontier, d, new, g, s, h, pos;
  els := AsSSortedList(G); dist := List(els, x -> -1); dist[Position(els, One(G))] := 0; frontier := [One(G)]; d := 0;
  while frontier <> [] do d := d+1; new := [];
    for g in frontier do for s in gens do h := g*s; pos := Position(els, h); if dist[pos] = -1 then dist[pos] := d; Add(new, h); fi; od; od;
    frontier := new; od;
  return [els, dist]; end;
LeFormula := function(g) local a,b,c,d,o; o := One(g[1][1]); a := g[1][1]; b := g[1][2]; c := g[2][1]; d := g[2][2];
  if IsOne(g) then return 0; fi;
  if IsOne(a) and IsOne(d) and (IsZero(b) <> IsZero(c)) then return 1; fi;
  if not IsZero(b) and not IsZero(c) and (IsOne(a) or IsOne(d)) then return 2; fi;
  if IsZero(b) and IsZero(c) then return 4; fi; return 3; end;
res := []; res2 := []; bl := 0; be := 0;
for q in [2,3,4,5,7,8,9] do G := SL(2,q); F := GF(q);
  bl := BFSLen(G, Filtered(G, IsTransv));
  be := BFSLen(G, Concatenation(List(Filtered(AsList(F), x -> not IsZero(x)), c -> [e(1,2,c,F), e(2,1,c,F)])));
  Add(res, [q, Collected(bl[2]), ForAll([1..Length(bl[1])], k -> bl[2][k] = (function(g) if IsOne(g) then return 0; elif IsTransv(g) then return 1; elif IsOne(-g) then return 3; else return 2; fi; end)(bl[1][k]))]);
  Add(res2, [q, Collected(be[2]), ForAll([1..Length(be[1])], k -> be[2][k] = LeFormula(be[1][k])), [1, 2*(q-1), 2*(q-1)^2, q-2]]); od;
P("x.grp.linear.transvections.17: (a,b) ell [q, counts, conjecture holds]: ", res);
P("x.grp.linear.transvections.17: (c) ell_e [q, counts, conjecture holds, formula 0,1,2,4]: ", res2);
P("x.grp.linear.transvections.17: ell_e=4 elements SL2(5): ", Filtered(BFSLen(SL(2,5), Concatenation(List([1..4], c -> [e(1,2,c,F5), e(2,1,c,F5)])))[1], g -> LeFormula(g)=4));
TT := 0; Tset := 0; V := 0; pairs := 0; Bset := 0; Cset := 0;
# transvection-properties: build every t_{u,f} = I + u f (u a non-zero column, f a non-zero row form with f(u) = 0)
# and compare the set with (b) fixed space a hyperplane H and (g-I)v in H, and with (c) rank(g-I)=1, (g-I)^2=0.
res := [];
for t in [[2,2],[2,3],[2,4],[2,5],[3,2],[3,3]] do n := t[1]; q := t[2]; p := SmallestRootInt(q);
  V := Filtered(AsList(GF(q)^n), v -> not IsZero(v));
  pairs := Filtered(Cartesian(V, V), uf -> IsZero(uf[2]*uf[1]));
  TT := List(pairs, uf -> IdentityMat(n, GF(q)) + TransposedMat([uf[1]])*[uf[2]]);
  Tset := Set(TT);
  Bset := Set(Filtered(GL(n,q), g -> not IsOne(g) and Length(NullspaceMat(TransposedMat(g - One(g)))) = n-1
            and ForAll(V, v -> IsZero((g - One(g)) * ((g - One(g)) * v)))));
  Cset := Set(Filtered(GL(n,q), g -> not IsOne(g) and RankMat(g - One(g)) = 1 and IsZero((g - One(g))^2)));
  Add(res, [t, Tset = Bset, Tset = Cset,
    ForAll(Tset, g -> Number(TT, h -> h = g) = q-1),
    ForAll(Tset, g -> IsOne(DeterminantMat(g)) and Order(g) = p),
    ForAll(pairs, uf -> ForAll(Filtered(V, f -> IsZero(f*uf[1]) and f <> -uf[2]), f -> (IdentityMat(n,GF(q)) + TransposedMat([uf[1]])*[uf[2]]) * (IdentityMat(n,GF(q)) + TransposedMat([uf[1]])*[f]) = IdentityMat(n,GF(q)) + TransposedMat([uf[1]])*[uf[2]+f])),
    Group(Concatenation(List(Filtered(Cartesian([1..n],[1..n]), ij -> ij[1] <> ij[2]), ij -> List(FGens(q), c -> Eij(n,ij[1],ij[2],c,GF(q)))))) = SL(n,q),
    Group(Tset) = SL(n,q)]); od;
P("grp.linear.transvection-properties / transvections-generate: [[n,q], {I+uf} = (b) set, {I+uf} = (c) set, each transvection from exactly q-1 pairs (u,f), det 1 and order p, (I+uf)(I+uf') = I+u(f+f'), E_ij(c) generate SL, transvections generate SL]: ", res);
P("grp.linear.row-reduction-in-gl: GL_n(q) = <E_ij(c), diag(1,..,1,d)>, (n,q) = (2,3),(2,5),(3,3),(2,4): ", List([[2,3],[2,5],[3,3],[2,4]], t -> ClosureGroup(SL(t[1],t[2]), [Dg(Concatenation(List([1..t[1]-1], i -> 1), [0]) + Concatenation(List([1..t[1]-1], i -> 0), [1]) * Z(t[2]), GF(t[2]))]) = GL(t[1],t[2])));
P("grp.linear.eg-row-swap-not-a-product-of-transvections: det diag(-1,1), det swap over F3: ", [DeterminantMat(Dg([-1,1],GF(3))), DeterminantMat(Mat([[0,1],[1,0]],GF(3)))], "; char 2 swap = Omega: ", Mat([[0,1],[1,0]],GF(2)) = Mat([[0,1],[-1,0]],GF(2)));
P("x.grp.linear.transvections.10: exists a in F* with a^2<>1 exactly when |F|>3, q<=9: ", List([2,3,4,5,7,8,9], q -> [q, ForAny(Filtered(AsList(GF(q)), a -> not IsZero(a)), a -> not IsOne(a^2))]),
  "; [D,E12(x)] = E12((a^2-1)x) and [D,E21(x)] = E21((a^-2-1)x), q=5,7: ", ForAll([5,7], q -> ForAll(Filtered(AsList(GF(q)), a -> not IsZero(a)), a -> ForAll(AsList(GF(q)), x -> LC(Dg([a,a^-1],GF(q)), e(1,2,x,GF(q))) = e(1,2,(a^2-1)*x,GF(q)) and LC(Dg([a,a^-1],GF(q)), e(2,1,x,GF(q))) = e(2,1,(a^-2-1)*x,GF(q))))));
P("===== 05-unitriangular-and-heisenberg.md");
HM := function(a,b,c,R) return [[1,a,c],[0,1,b],[0,0,1]]*One(R); end;
HT := M -> [M[1][2], M[2][3], M[1][3]];
F2 := GF(2); F3 := GF(3); F5 := GF(5);
P("grp.linear.pair-heisenberg-over-f2-and-f3: U3(F2) orders ", ElOrdStats(Ugrp(3,2)), " E12E23 ", HT(Eij(3,1,2,1,F2)*Eij(3,2,3,1,F2)), " E23E12 ", HT(Eij(3,2,3,1,F2)*Eij(3,1,2,1,F2)),
  "; U3(F3) orders ", ElOrdStats(Ugrp(3,3)), "; predictions: U3(F5) orders ", ElOrdStats(Ugrp(3,5)), " U4(F3) orders ", ElOrdStats(Ugrp(4,3)),
  "; centres of order p: ", [Size(Centre(Ugrp(3,2))), Size(Centre(Ugrp(3,3)))], " commutators in centre: ", ForAll([2,3], p -> IsSubset(Centre(Ugrp(3,p)), DerivedSubgroup(Ugrp(3,p)))));
res := [];
for n in [2..4] do for q in [2,3,4] do B := Bgrp(n,q);
  for k in [1..n] do Uk := Unk(n,k,q); Add(res, [n,q,k, Size(Uk) = q^((n-k)*(n-k+1)/2) or (k>=n and Size(Uk)=1), IsNormal(B,Uk)]); od; od; od;
P("grp.linear.superdiagonal-filtration sweep n=2..4,q=2..4 [order formula, normal in B] failures: ", Filtered(res, t -> not (t[4] and t[5])), " of ", Length(res));
lcs := 0; ucs := 0; ds := 0; ab := 0; mx := 0; iso := 0; Up := 0;
res := [];
for t in [[2,2],[3,2],[4,2],[5,2],[2,3],[3,3],[4,3],[3,4],[3,5]] do n := t[1]; q := t[2]; U := Ugrp(n,q);
  iso := IsomorphismPcGroup(U); Up := Image(iso);
  lcs := List(LowerCentralSeries(Up), s -> PreImage(iso, s)); ucs := List(UpperCentralSeries(Up), s -> PreImage(iso, s));
  ok1 := ForAll([1..n], k -> (k <= Length(lcs) and lcs[k] = Unk(n,k,q)) or (k > Length(lcs) and Size(Unk(n,k,q)) = 1));
  ok2 := Length(ucs) = n and ForAll([0..n-1], k -> ucs[Length(ucs)-k] = Unk(n,n-k,q));
  ok3 := DerivedSubgroup(U) = Unk(n,2,q) and NilpotencyClassOfGroup(Up) = n-1;
  ok4 := ForAll([1..n-1], i -> ForAll([1..n-1], j -> ClosureGroup(Unk(n,i+j,q), [])  = CommutatorSubgroup(Unk(n,i,q), Unk(n,j,q))));
  Add(res, [t, ok1, ok2, ok3, ok4]); od;
P("grp.linear.unitriangular-group sweep [n,q] [gamma_k=U_nk, Z_k=U_{n,n-k}, U'=U_n2 & class n-1, [U_i,U_j]=U_{i+j}]: ", res);
PowF := function(a,b,c,k,R) return HM(k*a, k*b, k*c + Binomial(k,2)*a*b, R); end;
res := [];
for m in [4,6,0] do if m = 0 then R := Integers; rng := [-2..2]; else R := ZmodnZ(m); rng := [0..m-1]; fi;
  ok := true;
  for t in Tuples(rng, 6) do g := HM(t[1],t[2],t[3],R); h := HM(t[4],t[5],t[6],R);
    if g*h <> HM(t[1]+t[4], t[2]+t[5], t[3]+t[6]+t[1]*t[5], R) then ok := false; fi;
    if g*HM(-t[1],-t[2],-t[3]+t[1]*t[2],R) <> One(g) then ok := false; fi;
    if LC(g,h) <> HM(0,0,t[1]*t[5]-t[4]*t[2],R) then ok := false; fi; od;
  for t in Tuples(rng,3) do for k in [0..9] do if HM(t[1],t[2],t[3],R)^k <> PowF(t[1],t[2],t[3],k,R) then ok := false; fi; od; od;
  Add(res, [m, ok]); od;
P("grp.linear.heisenberg-group / heisenberg-over-prime-fields (1): product, inverse, commutator, power formula over Z/4, Z/6, Z (entries -2..2): ", res,
  "; Z(H)=H' over Z/4, Z/6: ", List([4,6], m -> (function(G) return Centre(G) = DerivedSubgroup(G) and Size(Centre(G)) = m; end)(Group(HM(1,0,0,ZmodnZ(m)), HM(0,1,0,ZmodnZ(m))))));
P("grp.linear.heisenberg-over-prime-fields: p=2,3,5,7 [|H|,|Z|,abelian,exponent]: ", List([2,3,5,7], p -> [Size(Ugrp(3,p)), Size(Centre(Ugrp(3,p))), IsAbelian(Ugrp(3,p)), Exponent(Ugrp(3,p))]),
  "; H(F2) ~ D4: ", IdGroup(Ugrp(3,2)) = IdGroup(DihedralGroup(8)));
pts := List([[0,0],[0,1],[1,0],[1,1]], v -> [v[1],v[2],1]*One(F2));
ActPt := function(M) return PermList(List(pts, v -> Position(pts, M*v))); end;
r := HM(1,1,0,F2); s := HM(1,0,0,F2);
P("grp.linear.eg-heisenberg-over-f2-is-d4: points order 00,01,10,11; r=(1,1,0) acts as ", ActPt(r), " (expect (1,2,3,4)); s=(1,0,0) ", ActPt(s), " (expect (2,4)); r^2 = ", HT(r^2), " acts ", ActPt(r^2),
  "; r^3 = ", HT(r^3), "; (1,0,1) ", ActPt(HM(1,0,1,F2)), " (0,1,0) ", ActPt(HM(0,1,0,F2)), " (0,1,1) ", ActPt(HM(0,1,1,F2)),
  "; faithful & image = D4 of square 1-2-3-4: ", Group(List(Ugrp(3,2), ActPt)) = Group((1,2,3,4),(1,3)), " |image| ", Size(Group(List(Ugrp(3,2), ActPt))));
H3 := Ugrp(3,3);
s9 := Filtered(List(ConjugacyClassesSubgroups(H3), Elements), l -> Size(Representative(l)) = 9);
P("grp.linear.eg-heisenberg-over-f3: (1,0,0)(0,1,0) ", HT(HM(1,0,0,F3)*HM(0,1,0,F3)), " reversed ", HT(HM(0,1,0,F3)*HM(1,0,0,F3)), "; subgroups of order 9: ", Sum(s9, Length),
  " all contain Z, are C3xC3: ", ForAll(Concatenation(s9), S -> IsSubset(S, Centre(H3)) and IdGroup(S) = [9,2]), "; groups of order 27 with exponent 3 non-abelian: ", Filtered([1..5], i -> not IsAbelian(SmallGroup(27,i)) and Exponent(SmallGroup(27,i)) = 3), " IdGroup H(F3) ", IdGroup(H3));
U4 := Ugrp(4,2);
P("grp.linear.eg-u4-over-f2: |U4|,|U42|,|U43| ", [Size(U4), Size(Unk(4,2,2)), Size(Unk(4,3,2))], " LCS orders ", List(LowerCentralSeries(U4), Size), " UCS orders ", List(UpperCentralSeries(U4), Size),
  " derived series ", List(DerivedSeriesOfGroup(U4), Size), " U42 ~ C2^3 ", IdGroup(Unk(4,2,2)) = [8,5], " exponent ", Exponent(U4), " order stats ", ElOrdStats(U4));
J := function(n, F) local M, i; M := MutableCopyMat(IdentityMat(n, F)); for i in [1..n-1] do M[i][i+1] := One(F); od; return M; end;
P("grp.linear.eg-orders-of-jordan-blocks: J3/F2 order ", Order(J(3,F2)), " J3^2 = I+e13 ", J(3,F2)^2 = Eij(3,1,3,1,F2), "; J5/F3 order ", Order(J(5,F3)), " J5^3 - I = e14+e25 ",
  J(5,F3)^3 - One(J(5,F3)) = Eij(5,1,4,1,F3) + Eij(5,2,5,1,F3) - 2*One(J(5,F3)), " N^5 = 0 ", IsZero((J(5,F3)-One(J(5,F3)))^5));
x := HM(1,0,0,Integers); y := HM(0,1,0,Integers); z := HM(0,0,1,Integers);
P("grp.linear.eg-heisenberg-over-z / heisenberg-over-the-integers: xy ", HT(x*y), " yx ", HT(y*x), " [x,y]=z ", LC(x,y) = z, " [x^m,y^k] = z^(mk) for |m|,|k|<=4 ", ForAll(Cartesian([-4..4],[-4..4]), t -> LC(x^t[1],y^t[2]) = z^(t[1]*t[2])),
  "; x^a y^b z^c = (a,b,c+ab) for |a|,|b|,|c|<=3: ", ForAll(Tuples([-3..3],3), t -> x^t[1]*y^t[2]*z^t[3] = HM(t[1],t[2],t[3]+t[1]*t[2],Integers)),
  "; [x,[x,y]]=[y,[x,y]]=I ", IsOne(LC(x,LC(x,y))) and IsOne(LC(y,LC(x,y))));
res := [];
for t in [[2,2],[3,2],[4,2],[2,3],[3,3],[4,3],[2,4],[3,4],[2,5],[3,5]] do n := t[1]; q := t[2]; U := Ugrp(n,q); B := Bgrp(n,q);
  ds := DerivedSeriesOfGroup(U); dl := Length(ds) - 1; dB := Length(DerivedSeriesOfGroup(B)) - 1;
  Add(res, [t, ForAll([0..dl], d -> ds[d+1] = Unk(n, 2^d, q)), dl = First([0..10], d -> 2^d >= n), DerivedSubgroup(B) = U, dB]); od;
P("grp.linear.triangular-group-solvable sweep [[n,q], U^(d)=U_{n,2^d}, derived length formula, B'=U, dl(B)]: ", res);
res := [];
for t in [[2,2],[2,3],[3,2],[2,4],[3,3],[2,5],[4,2]] do n := t[1]; q := t[2]; p := SmallestRootInt(q); G := GL(n,q); S := SylowSubgroup(G,p);
  fixed := Filtered(NormedRowVectors(GF(q)^n), v -> ForAll(GeneratorsOfGroup(S), g -> g*v = v));
  Add(res, [t, Length(fixed) > 0, IsConjugate(G, S, Ugrp(n,q))]); od;
c3 := Mat([[0,1],[1,1]],F2);
P("grp.linear.p-subgroups-fix-a-vector: Sylow p of GL_n(q) [[n,q], fixes a vector (column action on transposed ok), conjugate to U]: ", res,
  "; GL2(F2) C3 moves all nonzero vectors: ", ForAll(NormedRowVectors(F2^2), v -> c3*v <> v), " order ", Order(c3));
p := 0;
P("grp.linear.false-heisenberg-over-f2-is-q8: involutions H(F2) ", Number(Ugrp(3,2), g -> Order(g)=2), " Q8 ", Number(QuaternionGroup(8), g -> Order(g)=2),
  "; squares (a,b,c)^2 = (0,0,ab): ", ForAll(Ugrp(3,2), g -> HT(g^2) = [0, 0, g[1][2]*g[2][3]]*One(F2)));
Aff := function(u,t,m) return function(x) return (u*x + t) mod m; end; end;
M27 := Filtered(Cartesian([0..8],[0..8]), ut -> ut[1] mod 3 = 1);
permOf := ut -> PermList(List([0..8], x -> ((ut[1]*x + ut[2]) mod 9) + 1));
GM := Group(List(M27, permOf));
P("grp.linear.false-heisenberg-is-the-only-non-abelian-group-of-order-p-cubed: p=3 |M| ", Size(GM), " (", Length(M27), " maps) abelian ", IsAbelian(GM), " max order ", Maximum(List(GM, Order)),
  " IdGroup ", IdGroup(GM), "; (1+p)x then x+1 vs other order: ", [ (4*1 + 1) mod 9, (4*(1+1)) mod 9 ], " at x=1 (expect (1+p)x+1 = 5, (1+p)x+(1+p) = 8)",
  "; p=5: |M|, max order ", (function() local L; L := Filtered(Cartesian([0..24],[0..24]), ut -> ut[1] mod 5 = 1); return [Size(Group(List(L, ut -> PermList(List([0..24], x -> ((ut[1]*x+ut[2]) mod 25)+1))))), 25]; end)());
P("grp.linear.false-unipotent-matrices-have-finite-order: E12(1)^k = E12(k) over Q for k<=20: ", ForAll([1..20], k -> EZ(1,2,1)^k = EZ(1,2,k)), " charpoly ", CharacteristicPolynomial(EZ(1,2,1)));
i0 := [[E(4),0],[0,-E(4)]]; j0 := [[0,1],[-1,0]]; Q := Group(i0,j0);
evs := Filtered(Cartesian(List([1..2], k -> [0,1,-1,E(4),-E(4)])), v -> v <> [0,0]);
P("grp.linear.false-nilpotent-linear-groups-are-triangularisable: W1 g^3=I ", IsOne(c3^3), " g^2 ", c3^2, " eigenvectors over F2 ", Filtered(NormedRowVectors(F2^2), v -> c3*v in [v, 0*v]),
  " charpoly roots in F4 ", RootsOfUPol(GF(4), CharacteristicPolynomial(c3*One(GF(4)))),
  "; W2: i0^4=I ", IsOne(i0^4), " i0^2=j0^2=-I ", -i0^2 = One(i0) and -j0^2 = One(j0), " j0 i0 j0^-1 = i0^-1 ", j0*i0*j0^-1 = i0^-1, " |Q| ", Size(Q), " #order2 ", Number(Q, g -> Order(g)=2),
  " IdGroup ", IdGroup(Q), " common eigenvector among small vectors: ", Filtered(evs, v -> ForAll([i0,j0], g -> RankMat([g*v, v]) = 1)));
P("grp.linear.false-derived-subgroup-of-triangular-always-unitriangular: B3(F2)=U3(F2) ", Bgrp(3,2) = Ugrp(3,2), " |B3(F2)'| ", Size(DerivedSubgroup(Bgrp(3,2))), " = centre ", DerivedSubgroup(Bgrp(3,2)) = Centre(Bgrp(3,2)), " |B2(F2)| ", Size(Bgrp(2,2)), " B_n(F2)'=U_n? n=2..4 ", List([2..4], n -> DerivedSubgroup(Bgrp(n,2)) = Ugrp(n,2)));
# exercises
x := HM(1,2,3,F5); y := HM(4,0,1,F5);
P("x.grp.linear.unitriangular-and-heisenberg.01: (a) xy ", List(HT(x*y),IntFFE), " yx ", List(HT(y*x),IntFFE), " x^-1 ", List(HT(x^-1),IntFFE), " [x,y] ", List(HT(LC(x,y)),IntFFE),
  " xyx^-1 ", List(HT(x*y*x^-1),IntFFE), " x^3 ", List(HT(x^3),IntFFE), " ord ", Order(x),
  "; (b) over Z x^-1 ", HT(HM(1,2,3,Integers)^-1), " [x,y] ", HT(LC(HM(1,2,3,Integers), HM(4,0,1,Integers))),
  "; (c) (1,2,0)^2 ", List(HT(HM(1,2,0,F3)^2),IntFFE), " ^3 ", List(HT(HM(1,2,0,F3)^3),IntFFE));
H4 := Group(HM(1,0,0,ZmodnZ(4)), HM(0,1,0,ZmodnZ(4)));
P("x.grp.linear.unitriangular-and-heisenberg.02: (a) |U3(Z/4)| ", Size(H4), " orders ", ElOrdStats(H4), " (b) U4(F2) ", ElOrdStats(Ugrp(4,2)));
res := [];
for t in [[2,2],[2,3],[3,2],[3,3],[2,4],[4,2],[3,4]] do Add(res, [t, IsNormal(GL(t[1],t[2]), Ugrp(t[1],t[2])), Set(Filtered(Bgrp(t[1],t[2]), g -> IsOne(g) or (IsPrimePowerInt(Order(g)) and SmallestRootInt(Order(g)) = SmallestRootInt(t[2])))) = AsSSortedList(Ugrp(t[1],t[2]))]); od;
P("x.grp.linear.unitriangular-and-heisenberg.03: (a) U_n normal in GL? (b) p-power-order elements of B = U [[n,q],(a),(b)]: ", res,
  "; l u l^-1 rows (n=2,q=5): ", Eij(2,2,1,1,F5)*Eij(2,1,2,1,F5)*Eij(2,2,1,1,F5)^-1,
  "; (c) every element of H(F_q)' a single commutator q<=9: ", List([2,3,4,5,7,8,9], q -> (function(G) local cs; cs := Set(List(Cartesian(AsList(G),AsList(G)), p -> LC(p[1],p[2]))); return Set(cs) = AsSSortedList(DerivedSubgroup(G)); end)(Ugrp(3,q))));
res := [];
for q in [2,3,4,5] do U := Ugrp(3,q); iso := IsomorphismPcGroup(U); Up := Image(iso);
  ab := Filtered(Concatenation(List(ConjugacyClassesSubgroups(Up), Elements)), IsAbelian);
  mx := Maximum(List(ab, Size)); Add(res, [q, mx, Number(ab, S -> Size(S) = mx), q+1]); od;
blk := q -> Group(Concatenation(List([[1,3],[1,4],[2,3],[2,4]], ij -> List(FGens(q), c -> Eij(4,ij[1],ij[2],c,GF(q))))));
P("x.grp.linear.unitriangular-and-heisenberg.04: (a) [q, max abelian order, # of that order, q+1]: ", res, "; (b) block subgroup [q, order, abelian]: ", List([2,3,4], q -> [q, Size(blk(q)), IsAbelian(blk(q)), IsSubset(Ugrp(4,q), blk(q))]));
P("x.grp.linear.unitriangular-and-heisenberg.05: derived series orders B2(q) q=3,4,5 ", List([3,4,5], q -> List(DerivedSeriesOfGroup(Bgrp(2,q)), Size)), " B3(q) q=3,4,5 ", List([3,4,5], q -> List(DerivedSeriesOfGroup(Bgrp(3,q)), Size)),
  " B3(2) ", List(DerivedSeriesOfGroup(Bgrp(3,2)), Size), "; formulas q=3: ", [3*4, 3, 1], [27*8, 27, 3, 1]);
P("x.grp.linear.unitriangular-and-heisenberg.06: [q, #classes, q^2+q-1, sizes]: ", List([2,3,4,5,7], q -> [q, Length(ConjugacyClasses(Ugrp(3,q))), q^2+q-1, Collected(List(ConjugacyClasses(Ugrp(3,q)), Size))]));
iq := Eij(4,1,3,1,F2)+Eij(4,3,4,1,F2)-One(F2)*IdentityMat(4); jq := Eij(4,1,2,1,F2)+Eij(4,2,4,1,F2)+Eij(4,3,4,1,F2)-2*One(F2)*IdentityMat(4);
P("x.grp.linear.unitriangular-and-heisenberg.07: i,j as given generate ", IdGroup(Group(iq,jq)), " (Q8 = [8,4]); i^2=j^2=I+e14 ", iq^2 = Eij(4,1,4,1,F2) and jq^2 = Eij(4,1,4,1,F2),
  " ij ", iq*jq, "; U3(F2) has no Q8: ", IdGroup(Ugrp(3,2)), "; U3(F2) has C4 via (1,1,0): ", Order(HM(1,1,0,F2)));
res := [];
for m in [2,3,4,5] do N := m^3; R := ZmodnZ(N); XX := HM(m,0,0,R); YY := HM(0,m,0,R); K := Group(XX,YY);
  L := Filtered(Tuples([0..N-1],3), t -> ForAll(t, a -> a mod m = 0));
  Kdesc := Filtered(L, t -> t[3] mod m^2 = 0);
  Add(res, [m, Size(K), Length(Kdesc), Set(List(K, HT)) = Set(List(Kdesc, t -> t*One(R))), Length(L)/Size(K), HT(HM(0,1,0,R)*XX*HM(0,1,0,R)^-1) = [m,0,-m]*One(R), HT(LC(XX,YY)) = [0,0,m^2]*One(R)]); od;
P("x.grp.linear.unitriangular-and-heisenberg.10 (in H(Z/m^3)): [m, |K|, |K desc|, K = desc, [L:K], yXy^-1=(m,0,-m), [X,Y]=(0,0,m^2)]: ", res);
P("x.grp.linear.unitriangular-and-heisenberg.11: |Aut H(F_p)| p=2,3,5: ", List([2,3,5], p -> Size(AutomorphismGroup(Image(IsomorphismPcGroup(Ugrp(3,p)))))), " formula p^3(p-1)^2(p+1) ", List([2,3,5], p -> p^3*(p-1)^2*(p+1)),
  "; |Inn| ", List([2,3,5], p -> Size(Ugrp(3,p))/p));
res := [];
for t in [[3,2],[3,3],[3,5],[4,2],[4,3],[4,5]] do U := Ugrp(t[1],t[2]); st := ElOrdStats(U);
  Add(res, [t, Number(U, g -> Order(g) = t[2]), Size(U), Number(U, g -> IsOne(g^t[2]))]); od;
P("x.grp.linear.unitriangular-and-heisenberg.12: [[n,p], #order p, |U|, #g^p=1]: ", res, "; conj2 counts: U3(F2) order4 ", Number(Ugrp(3,2), g -> Order(g)=4), " formula ", 1^2*2^(3-2),
  " U4(F3) order 9 ", Number(Ugrp(4,3), g -> Order(g)=9), " formula ", 2^3*3^(6-3), "; 513 = 27*19 ", 27*19);
P("x.grp.linear.unitriangular-and-heisenberg.13: commute iff ab'=a'b, q<=5: ", ForAll([2,3,4,5], q -> ForAll(Cartesian(AsList(Ugrp(3,q)), AsList(Ugrp(3,q))), pr -> (pr[1]*pr[2] = pr[2]*pr[1]) = IsZero(pr[1][1][2]*pr[2][2][3] - pr[2][1][2]*pr[1][2][3]))));
P("x.grp.linear.unitriangular-and-heisenberg.14: (c) column vectors fixed by U_n(F_q) = <e1>: ", List([[2,2],[3,2],[3,3],[4,2],[4,3]], t -> Filtered(NormedRowVectors(GF(t[2])^t[1]), v -> ForAll(GeneratorsOfGroup(Ugrp(t[1],t[2])), g -> g*v = v))));
P("x.grp.linear.unitriangular-and-heisenberg.15: (a) U3(F_p) vs C_p^3 order stats p=3,5,7: ", List([3,5,7], p -> ElOrdStats(Ugrp(3,p)) = ElOrdStats(ElementaryAbelianGroup(p^3))),
  " (b) subgroups of order p^2 contain Z and normal p=2,3,5: ", List([2,3,5], p -> (function(U) local up, ss; up := Image(IsomorphismPcGroup(U)); ss := Filtered(Concatenation(List(ConjugacyClassesSubgroups(up), Elements)), S -> Size(S) = p^2); return ForAll(ss, S -> IsSubset(S, Centre(up)) and IsNormal(up, S)); end)(Ugrp(3,p))),
  " (c) max element order H(F_p) p=2,3,5: ", List([2,3,5], p -> Maximum(List(Ugrp(3,p), Order))));
P("x.grp.linear.unitriangular-and-heisenberg.16: (a) J4,J5,J9 over F2: ", List([4,5,9], n -> Order(J(n,F2))), " J4,J10 over F3: ", List([4,10], n -> Order(J(n,F3))),
  "; (b) exponent U_n(F_p): p=2 n=2..5 ", List([2..5], n -> Exponent(Ugrp(n,2))), " p=3 n=2..4 ", List([2..4], n -> Exponent(Ugrp(n,3))),
  "; J_n order = least p^e >= n, n<=30, p=2,3,5: ", ForAll([2,3,5], p -> ForAll([2..30], n -> Order(J(n,GF(p))) = p^First([0..10], e -> p^e >= n))));
P("grp.linear.false-unitriangular-has-exponent-p: (1,1,0) in U3(F2) order ", Order(HM(1,1,0,GF(2))), "; J4 over F3 order ", Order(J(4,GF(3))), "; exponent of U_n(F_p) = p exactly when n<=p, p=2,3, n<=4: ",
  List([2,3], p -> List([2..4], n -> Exponent(Ugrp(n,p)) = p)));
P("grp.linear.orders-of-unipotent-matrices: unipotent g in GL3(F2), GL3(F3), GL2(F5): order = least p^m with (g-I)^(p^m)=0 and g^(p^k) = I+(g-I)^(p^k): ",
  List([[3,2],[3,3],[2,5]], t -> (function(n,q) local p; p := SmallestRootInt(q); return ForAll(Filtered(GL(n,q), g -> IsZero((g-One(g))^n)), g ->
     Order(g) = p^First([0..5], m -> IsZero((g-One(g))^(p^m))) and ForAll([0..2], k -> g^(p^k) = One(g) + (g-One(g))^(p^k))); end)(t[1],t[2])),
  "; unipotent iff charpoly (t-1)^n, GL3(F2): ", ForAll(GL(3,2), g -> IsZero((g-One(g))^3) = (CharacteristicPolynomial(g) = (Indeterminate(GF(2))-1)^3)));
P("x.grp.linear.unitriangular-and-heisenberg.09 (line H witness): n=4 over Z, x=E12(1), y=E23(1)E34(1): B = y-I ", Eij(4,2,3,1,Integers)*Eij(4,3,4,1,Integers) - IdentityMat(4), " AB-BA ",
  (Eij(4,1,2,1,Integers)-IdentityMat(4))*(Eij(4,2,3,1,Integers)*Eij(4,3,4,1,Integers)-IdentityMat(4)) - (Eij(4,2,3,1,Integers)*Eij(4,3,4,1,Integers)-IdentityMat(4))*(Eij(4,1,2,1,Integers)-IdentityMat(4)),
  " [x,y] = E13(1): ", LC(Eij(4,1,2,1,Integers), Eij(4,2,3,1,Integers)*Eij(4,3,4,1,Integers)) = Eij(4,1,3,1,Integers),
  "; x.08 witness N=e12+e23 over F2: N^2=e13 ", Mat([[0,1,0],[0,0,1],[0,0,0]],GF(2))^2 = Mat([[0,0,1],[0,0,0],[0,0,0]],GF(2)), " order of I+N ", Order(Mat([[1,1,0],[0,1,1],[0,0,1]],GF(2))));
P("===== 06-projective-line.md");
Pts := function(q) local F; F := GF(q);
  if IsPrimeInt(q) then return Concatenation(List([0..q-1], i -> i*One(F)), [infinity]); fi;
  return Concatenation([Zero(F)], List([0..q-2], i -> Z(q)^i), [infinity]); end;
MAct := function(A, z) local a,b,c,d; a := A[1][1]; b := A[1][2]; c := A[2][1]; d := A[2][2];
  if z = infinity then if IsZero(c) then return infinity; else return a/c; fi; fi;
  if IsZero(c*z+d) then return infinity; fi; return (a*z+b)/(c*z+d); end;
PermOf := function(A, pts) return PermList(List(pts, z -> Position(pts, MAct(A, z)))); end;
PGLp := function(q) local pts; pts := Pts(q); return Group(List(GeneratorsOfGroup(GL(2,q)), A -> PermOf(A, pts))); end;
PSLp := function(q) local pts; pts := Pts(q); return Group(List(GeneratorsOfGroup(SL(2,q)), A -> PermOf(A, pts))); end;
Lab := function(z) if z = infinity then return "inf"; elif IsPrimeInt(Characteristic(z)) and DegreeFFE(z) = 1 then return IntFFE(z); else return z; fi; end;
CycL := function(p, pts) return List(Filtered(Cycles(p, [1..Length(pts)]), c -> Length(c) > 1), c -> List(c, i -> Lab(pts[i]))); end;
NFix := function(p, n) return Number([1..n], i -> i^p = i); end;
F3 := GF(3); F4 := GF(4); F5 := GF(5); F7 := GF(7); w := Z(4); G := 0; n := 0; pts := 0; F := 0; bad := 0; els := 0; pch := 0; c := 0; inv := 0; pts2 := 0; off := 0; stabs := 0; fpf := 0; Gb := 0;
p3 := Pts(3); p4 := Pts(4);
P("grp.linear.pair-four-points-and-five-points: F3 z+1 ", CycL(PermOf(Mat([[1,1],[0,1]],F3),p3),p3), " 2z ", CycL(PermOf(Mat([[2,0],[0,1]],F3),p3),p3), " 1-z ", CycL(PermOf(Mat([[-1,1],[0,1]],F3),p3),p3),
  "; |PGL2(3)| on 4 points ", Size(PGLp(3)), " = S4 ", PGLp(3) = SymmetricGroup(4),
  "; F4 |PGL2(4)| ", Size(PGLp(4)), " transpositions in it ", Number(PGLp(4), g -> NrMovedPoints(g) = 2), " z+1 sends w to ", MAct(Mat([[1,1],[0,1]],F4), w) = w^2,
  "; ordered triples 24, 60: ", [4*3*2, 5*4*3]);
res := [];
for q in [2,3,4,5,7,8,9,11] do G := PGLp(q); n := q+1;
  Add(res, [q, Size(G) = (q+1)*q*(q-1), Size(Stabilizer(G, [n, 1, 2], OnTuples)) = 1, IsTransitive(G, Arrangements([1..n],3), OnTuples)]); od;
P("grp.linear.pgl2-sharply-three-transitive sweep [q, order, trivial triple-stabiliser, transitive on triples]: ", res);
NormMat := function(t) local z1,z2,z3,o; z1 := t[1]; z2 := t[2]; z3 := t[3]; o := One(First(t, z -> z <> infinity));
  if z1 = infinity then return [[1, -z2],[0, z3-z2]]*o; fi;
  if z2 = infinity then return [[0, z3-z1],[1, -z1]]*o; fi;
  if z3 = infinity then return [[1, -z2],[1, -z1]]*o; fi;
  return [[z3-z1, -z2*(z3-z1)],[z3-z2, -z1*(z3-z2)]]*o; end;
P("grp.linear.pgl2-sharply-three-transitive (2): formula sends (z1,z2,z3) to (inf,0,1), all triples over F7, F4, F9: ",
  List([7,4,9], q -> ForAll(Arrangements(Pts(q),3), t -> List(t, z -> MAct(NormMat(t), z)) = [infinity, Zero(GF(q)), One(GF(q))])));
res := [];
for q in [3,4,5,7,8] do G := PGLp(q); n := q+1;
  Add(res, [q, Size(Stabilizer(G,n)) = q*(q-1), Size(Stabilizer(G,[n,1],OnTuples)) = q-1, IsCyclic(Stabilizer(G,[n,1],OnTuples)),
    Set(Stabilizer(G,n)) = Set(Concatenation(List(Filtered(AsList(GF(q)), a -> not IsZero(a)), a -> List(AsList(GF(q)), b -> PermOf([[a,b],[0,1]]*One(GF(q)), Pts(q))))))]); od;
P("grp.linear.stabilisers-on-the-line [q, |G_inf|=q(q-1), |G_inf,0|=q-1, cyclic, G_inf = affine maps]: ", res);
Sq := function(q) return Set(List(Filtered(AsList(GF(q)), a -> not IsZero(a)), a -> a^2)); end;
T := 0; orbs := 0;
res := [];
for q in [3,4,5,7,8,9,11] do G := PSLp(q); n := q+1; pts := Pts(q);
  orbs := Orbits(G, Arrangements([1..n],3), OnTuples);
  T := [n,1,2]; ok := ForAll(Arrangements([1..n],3), T2 -> (T2 in First(orbs, o -> T in o)) = (DeterminantMat(Inverse(NormMat(pts{T2}))*NormMat(pts{T})) in Sq(q)));
  Add(res, [q, IsTransitive(G, Arrangements([1..n],2), OnTuples), List(orbs, Length), ok]); od;
P("grp.linear.psl2-two-transitive [q, 2-transitive, orbit sizes on triples, delta criterion]: ", res);
CR := function(z1,z2,z3,z4) return MAct(NormMat([z1,z2,z3]), z4); end;
res := [];
for q in [3,4,5,7,8,9] do G := PGLp(q); n := q+1; pts := Pts(q);
  quads := Arrangements([1..n],4); orbs := Orbits(G, quads, OnTuples);
  Add(res, [q, Length(orbs), q-2, ForAll(orbs, o -> Length(Set(List(o, Q -> CR(pts[Q[1]],pts[Q[2]],pts[Q[3]],pts[Q[4]])))) = 1),
    Length(Set(List(orbs, o -> CR(pts[o[1][1]],pts[o[1][2]],pts[o[1][3]],pts[o[1][4]])))) = Length(orbs), IsTransitive(G, quads, OnTuples)]); od;
P("grp.linear.cross-ratio [q, #orbits on quadruples, q-2, cr constant on orbits, distinct across, 4-transitive]: ", res,
  "; affine formula = definition over F7: ", ForAll(Arrangements(List([0..6], i -> i*One(F7)),4), Q -> CR(Q[1],Q[2],Q[3],Q[4]) = (Q[4]-Q[2])*(Q[3]-Q[1])/((Q[4]-Q[1])*(Q[3]-Q[2]))));
res := [];
for q in [2,3,4,5,7,8,9,11] do F := GF(q); pts := Pts(q);
  bad := Filtered(GL(2,q), A -> not IsScalarMat(A) and (function(A) local nf, nr, t, d, D; nf := Number(pts, z -> MAct(A,z) = z);
    nr := Length(Set(RootsOfUPol(F, CharacteristicPolynomial(A)))); if nf > 2 or nf <> nr then return true; fi;
    if q mod 2 = 1 then D := TraceMat(A)^2 - 4*DeterminantMat(A);
      if IsZero(D) then return nf <> 1; elif D in Sq(q) then return nf <> 2; else return nf <> 0; fi; fi; return false; end)(A));
  Add(res, [q, Length(bad)]); od;
P("grp.linear.fixed-points-of-mobius-maps sweep [q, #non-scalar A violating (<=2 fixed points, #fixed = #distinct roots, Delta rule)]: ", res);
F2 := GF(2); p2 := Pts(2);
P("grp.linear.eg-lines-over-f2-and-f3: F2 z+1 ", CycL(PermOf(Mat([[1,1],[0,1]],F2),p2),p2), " 1/z ", CycL(PermOf(Mat([[0,1],[1,0]],F2),p2),p2), " z/(z+1) ", CycL(PermOf(Mat([[1,0],[1,1]],F2),p2),p2),
  " 1/(z+1) ", CycL(PermOf(Mat([[0,1],[1,1]],F2),p2),p2), " (z+1)/z ", CycL(PermOf(Mat([[1,1],[1,0]],F2),p2),p2),
  "; F3: counts by #fixed points ", Collected(List(PGLp(3), g -> NFix(g,4))), " 2/z ", CycL(PermOf(Mat([[0,2],[1,0]],F3),p3),p3), " (z+1)/(2z+1) ", CycL(PermOf(Mat([[1,1],[2,1]],F3),p3),p3),
  " cycle types of fixed-point-free: ", Collected(List(Filtered(PGLp(3), g -> NFix(g,4) = 0), g -> CycleLengths(g,[1..4]))));
p5 := Pts(5);
P("grp.linear.eg-cycle-types-on-p1-f5: [map, Delta, cycles, order]: ", List([[[1,1],[0,1]],[[2,0],[0,1]],[[0,-1],[1,0]],[[0,1],[1,1]]], r -> (function(A) return [IntFFE(TraceMat(A)^2 - 4*DeterminantMat(A)), CycL(PermOf(A,p5),p5), Order(PermOf(A,p5))]; end)(Mat(r,F5))));
# six values of the cross-ratio, as rational functions
Rq := PolynomialRing(Rationals, ["z1","z2","z3","z4"]); zz := IndeterminatesOfPolynomialRing(Rq);
crR := Q -> (Q[4]-Q[2])*(Q[3]-Q[1])/((Q[4]-Q[1])*(Q[3]-Q[2]));
lam := crR(zz);
reord := function(sig, Q) return List([1..4], i -> Q[i^(sig^-1)]); end;
tab := [[(), lam], [(1,2), 1/lam], [(2,3), 1-lam], [(1,3), lam/(lam-1)], [(1,2,3), 1/(1-lam)], [(1,3,2), (lam-1)/lam]];
V4 := Group((1,2)(3,4),(1,3)(2,4));
P("grp.linear.eg-six-values-of-the-cross-ratio: (1,2,3) puts z3,z1,z2 first: ", reord((1,2,3), zz) = [zz[3],zz[1],zz[2],zz[4]],
  "; table rows hold on whole coset {v*sigma : v in V4} (lesson sigma o v): ", List(tab, t -> ForAll(V4, v -> crR(reord(v*t[1], zz)) = t[2])),
  "; f_{sigma tau} = f_sigma o f_tau (lesson sigma tau = GAP tau*sigma): ", ForAll(SymmetricGroup(4), s -> ForAll(SymmetricGroup(4), t -> crR(reord(t*s, zz)) = crR(reord(s, reord(t, zz))))));
sq := List(Pts(4), z -> MAct(Mat([[1,0],[0,1]],F4), z)); 
sqperm := PermList(List(p4, z -> Position(p4, (function(z) if z = infinity then return z; fi; return z^2; end)(z))));
P("grp.linear.eg-squaring-is-not-mobius: F4 squaring ", CycL(sqperm,p4), " in PGL2(4): ", sqperm in PGLp(4), "; F5 squares of 1,4: ", [1^2 mod 5, 4^2 mod 5], "; real cube fixes 0,1,-1: ", List([0,1,-1], x -> x^3));
P("grp.linear.false-psl2-three-transitive: |PSL2(3)| ", Size(PSLp(3)), " only g with (0,1,inf)->(0,2,inf) in PGL2(3): ", Number(PGLp(3), g -> OnTuples([1,2,4],g) = [1,3,4]), " det diag(2,1) square? ", DeterminantMat(Dg([2,1],F3)) in Sq(3),
  "; |PSL2(q)| = half of triples q odd: ", List([3,5,7,9], q -> 2*Size(PSLp(q)) = (q+1)*q*(q-1)));
P("grp.linear.false-pgl2-four-transitive: cr(inf,0,1,w) = w ", CR(infinity, Zero(F4), One(F4), w) = w, " cr(inf,0,1,w^2) = w^2 ", CR(infinity, Zero(F4), One(F4), w^2) = w^2, " 120 quadruples vs 60 ");
P("grp.linear.false-every-mobius-map-has-a-fixed-point: F2 1/(z+1) ", CycL(PermOf(Mat([[0,1],[1,1]],F2),p2),p2), " charpoly roots in F2 ", RootsOfUPol(F2, CharacteristicPolynomial(Mat([[0,1],[1,1]],F2))));
P("grp.linear.false-fixing-a-point-means-diagonalisable: z+1 fixes only inf over F5: ", Filtered(p5, z -> MAct(Mat([[1,1],[0,1]],F5),z) = z), "; nu*[[1,1],[0,1]] not diagonalisable (min poly degree 2) over F5: ", ForAll([1..4], nu -> Degree(MinimalPolynomial(GF(5), nu*Mat([[1,1],[0,1]],F5))) = 2));
P("grp.linear.false-three-fixed-lines-means-identity-matrix: -I in GL2(3) fixes all points ", ForAll(p3, z -> MAct(-One(GL(2,3)), z) = z), "; matrices of GL2(q) fixing 0,1,inf = scalars, q=3,4,5: ", List([3,4,5], q -> ForAll(Filtered(GL(2,q), A -> ForAll([Zero(GF(q)), One(GF(q)), infinity], z -> MAct(A,z) = z)), IsScalarMat)));
# exercises
p7 := Pts(7);
P("x.grp.linear.projective-line.01: (a) images ", List(p5, z -> Lab(MAct(Mat([[1,2],[1,0]],F5), z))), " cycles ", CycL(PermOf(Mat([[1,2],[1,0]],F5),p5),p5), " order ", Order(PermOf(Mat([[1,2],[1,0]],F5),p5)),
  " (b) images ", List(p7, z -> Lab(MAct(Mat([[0,1],[6,1]],F7), z))), " cycles ", CycL(PermOf(Mat([[0,1],[6,1]],F7),p7),p7), " order ", Order(PermOf(Mat([[0,1],[6,1]],F7),p7)));
P("x.grp.linear.projective-line.02: (a) (0z+5)/(z+5) on 0,1,2: ", List([0,1,2], i -> Lab(MAct(Mat([[0,5],[1,5]],F7), i*One(F7)))), " (0,1,3,1): ", List([0,1,2], i -> Lab(MAct(Mat([[0,1],[3,1]],F7), i*One(F7)))),
  " (b) (1+z)/(1-z) on -1,0,1,3: ", List([-1,0,3], x -> (1+x)/(1-x)), " and 1 -> inf (denominator 0)");
P("x.grp.linear.projective-line.05: (a) 2 square in F5 ", 2*One(F5) in Sq(5), " in F7 ", 2*One(F7) in Sq(7), "; det-1 matrices acting as 2z over F7: ", List(Filtered(SL(2,7), A -> PermOf(A,p7) = PermOf(Mat([[2,0],[0,1]],F7),p7)), A -> List(A, r -> List(r, IntFFE))),
  " (b) PSL orbits on triples q=4,5,7: ", List([4,5,7], q -> List(Orbits(PSLp(q), Arrangements([1..q+1],3), OnTuples), Length)));
G7 := PGLp(7); inf7 := 8; zero7 := 1;
St0inf := Stabilizer(G7, [zero7, inf7], OnTuples); SetSt := Stabilizer(G7, [zero7, inf7], OnSets);
r7 := PermOf(Mat([[3,0],[0,1]],F7),p7); s7 := PermOf(Mat([[0,1],[1,0]],F7),p7);
P("x.grp.linear.projective-line.06: (a) |G_inf| ", Size(Stabilizer(G7, inf7)), " (b) |G_0,inf| ", Size(St0inf), " cyclic ", IsCyclic(St0inf), " generated by 3z ", Group(r7) = St0inf, " by 5z ", Group(PermOf(Mat([[5,0],[0,1]],F7),p7)) = St0inf,
  " (c) |set-stab| ", Size(SetSt), " ~ D6 ", IdGroup(SetSt) = IdGroup(DihedralGroup(12)), " srs^-1 = r^-1 ", s7*r7*s7^-1 = r7^-1, " = <r,s> ", Group(r7,s7) = SetSt);
A7 := Mat([[0,1],[-1,1]],F5);
P("x.grp.linear.projective-line.07: (a) -1/z over F7 fixed points ", Filtered(p7, z -> MAct(Mat([[0,-1],[1,0]],F7),z) = z), " (b) [[0,1],[-1,1]]^3 over Q = ", [[0,1],[-1,1]]^3,
  " (c) over F5: cycles ", CycL(PermOf(A7,p5),p5), " order ", Order(PermOf(A7,p5)), "; elements of order 3 in PGL2(5) with a fixed point: ", Number(PGLp(5), g -> Order(g) = 3 and NFix(g,6) > 0));
res := [];
for q in [2,3,4,5,7,8,9,11,13,16] do G := PGLp(q); pch := SmallestRootInt(q); els := AsList(G);
  Add(res, [q, ForAll(Filtered(els, g -> Order(g) = pch), g -> NFix(g, q+1) = 1),
    Filtered(Set(List(Filtered(els, g -> Order(g) > 1 and (q+1) mod Order(g) = 0 and NFix(g,q+1) > 0), Order)), x -> true)]); od;
P("x.grp.linear.projective-line.08: [q, (a) order-p elements fix exactly 1 point, (b) orders>1 dividing q+1 that occur with a fixed point]: ", res);
res := [];
for q in [2,3,4,5,7,8,9,11] do G := PGLp(q); c := Collected(List(G, g -> NFix(g,q+1)));
  Add(res, [q, c, [(q+1)*q*(q-2)/2, q^2-1, q^2*(q-1)/2], Sum(G, g -> NFix(g,q+1))/Size(G), Sum(G, g -> NFix(g,q+1)^2)/Size(G)]); od;
P("x.grp.linear.projective-line.09: [q, #by fixed points, formula (2,1,0), avg, avg sq]: ", res);
res := [];
for q in [3,5,7,9,11] do G := PGLp(q); inv := Filtered(G, g -> Order(g) = 2);
  Add(res, [q, Length(inv), q^2, Collected(List(inv, g -> NFix(g,q+1))), [q*(q+1)/2, q*(q-1)/2],
    ForAll(GL(2,q), A -> IsScalarMat(A) or (Order(PermOf(A,Pts(q))) = 2) = IsZero(TraceMat(A)))]); od;
P("x.grp.linear.projective-line.10: [q, #involutions, q^2, by fixed points, formula (2,0), trace-0 criterion]: ", res);
l := 0; ch := 0; o := 0; pred := 0; nv := 0;
crv := CR(0*One(F7), One(F7), 2*One(F7), 3*One(F7));
SixVals := l -> Set([l, 1/l, 1-l, 1/(1-l), (l-1)/l, l/(l-1)]);
res := [];
for q in [4,5,7,8,9,11,13] do G := PGLp(q); pts := Pts(q); ch := Characteristic(GF(q)); o := One(GF(q));
  Add(res, [q, ForAll(Combinations([1..q+1],4), Q -> (function(Q) local l, pred, nv;
     l := CR(pts[Q[1]],pts[Q[2]],pts[Q[3]],pts[Q[4]]); nv := Length(SixVals(l));
     if ch = 3 and l = -o then pred := 24; elif IsZero(l^2 - l + o) then pred := 12; elif ch <> 2 and ch <> 3 and l in [-o, 2*o, 1/(2*o)] then pred := 8; else pred := 4; fi;
     return Size(Stabilizer(G, Q, OnSets)) = pred and pred = 24/nv; end)(Q))]); od;
P("x.grp.linear.projective-line.11: (a) cr(0,1,2,3) in F7 = ", Lab(crv), " six values ", List(SixVals(crv), Lab), "; (c) set-stabiliser order = 24/#values = predicted (8,12,24,4) for all 4-sets: ", res);
P("x.grp.linear.projective-line.12: F7, all ordered quadruples: exactly one element swaps z1<->z2, z3<->z4, and it is an involution: ",
  ForAll(Arrangements([1..8],4), Q -> (function(Q) local L; L := Filtered(G7, g -> Q[1]^g = Q[2] and Q[2]^g = Q[1] and Q[3]^g = Q[4] and Q[4]^g = Q[3]); return Length(L) = 1 and Order(L[1]) = 2; end)(Q)));
P("x.grp.linear.projective-line.15: [q, PGL all even, PSL all even]: ", List([2,3,4,5,7,8,9,11], q -> [q, ForAll(GeneratorsOfGroup(PGLp(q)), g -> SignPerm(g) = 1), ForAll(GeneratorsOfGroup(PSLp(q)), g -> SignPerm(g) = 1)]));
P("x.grp.linear.projective-line.16: (a) PGL2(7) [order, cycle type, count]: ", Collected(List(G7, g -> [Order(g), Collected(CycleLengths(g,[1..8]))])),
  "; (b,c) non-fixed cycles all of length = order, q<=13: ", List([2,3,4,5,7,8,9,11,13], q -> ForAll(PGLp(q), g -> ForAll(CycleLengths(g,[1..q+1]), l -> l = 1 or l = Order(g)))));
res := [];
for q in [2,3,4,5,7] do pts2 := Pts(q^2); Gb := Group(List(GeneratorsOfGroup(GL(2,q)), A -> PermOf(A*One(GF(q^2)), pts2)));
  off := Filtered([1..Length(pts2)], i -> pts2[i] <> infinity and not pts2[i] in GF(q));
  stabs := List(off, i -> Stabilizer(Gb, i)); fpf := Filtered(Gb, g -> ForAll([1..Length(pts2)], i -> not (pts2[i] = infinity or pts2[i] in GF(q)) or i^g <> i));
  Add(res, [q, Set(List(stabs, S -> [Size(S), IsCyclic(S)])), Set(List(Filtered(fpf, g -> not IsOne(g)), g -> (q+1) mod Order(g) = 0)), Length(fpf), Length(Set(stabs))]); od;
P("x.grp.linear.projective-line.17: [q, {[|Stab z|, cyclic]} for z off F_q, fixed-point-free orders divide q+1, #fpf, #distinct stabilisers]: ", res);
H := PGLp(5);
P("x.grp.linear.projective-line.18: |H| ", Size(H), " index in S6 ", 720/Size(H), " transitive ", IsTransitive(H,[1..6]), " 2z odd ", SignPerm(PermOf(Mat([[2,0],[0,1]],F5),p5)) = -1, " |H cap A6| ", Size(Intersection(H, AlternatingGroup(6))),
  " = PSL image ", Intersection(H, AlternatingGroup(6)) = PSLp(5));
P("grp.linear.eg-real-mobius-maps: (az+b)/(cz+d) = translate by a/c o dilate by (ad-bc)/c^2 o j o translate by d/c, j = -1/z, as maps on P^1(F7), all A in GL2(7) with c<>0: ",
  ForAll(Filtered(GL(2,7), A -> not IsZero(A[2][1])), A -> (function(a,b,c,d) return PermOf(A,p7) = PermOf([[1,a/c],[0,1]]*[[(a*d-b*c)/c^2,0],[0,1]]*[[0,-1],[1,0]]*[[1,d/c],[0,1]]*One(F7), p7); end)(A[1][1],A[1][2],A[2][1],A[2][2])));
P("===== 13-plane-isometries.md (angles k*pi/24, exact cyclotomics; affine 3x3 matrices, column vectors (x1,x2,1))");
Cs := k -> (E(48)^k + E(48)^-k)/2;  Sn := k -> (E(48)^k - E(48)^-k)/(2*E(4));
Rot := k -> [[Cs(k), -Sn(k), 0], [Sn(k), Cs(k), 0], [0, 0, 1]];
Ref := k -> [[Cs(2*k), Sn(2*k), 0], [Sn(2*k), -Cs(2*k), 0], [0, 0, 1]];
Tr := a -> [[1, 0, a[1]], [0, 1, a[2]], [0, 0, 1]];
Ap := function(M, x) local v; v := M*[x[1], x[2], 1]; return [v[1], v[2]]; end;
Lin := M -> [[M[1][1], M[1][2]], [M[2][1], M[2][2]]];
rho := 0; w := 0; gg := 0; M := 0; c := 0; I3 := IdentityMat(3); Kg := [0..47]; Kf := [0..95];
f := Tr([1,0])*Rot(12); g := Tr([2,0])*Ref(12);
P("grp.linear.pair-quarter-turn-and-mirror-off-the-origin: f(0),f(e1),f(e2) ", List([[0,0],[1,0],[0,1]], x -> Ap(f,x)), " f(1/2,1/2) ", Ap(f,[1/2,1/2]),
  " det(I-Rot(pi/2)) ", DeterminantMat(IdentityMat(2) - Lin(Rot(12))), "; g(0),g(e1),g(e2) ", List([[0,0],[1,0],[0,1]], x -> Ap(g,x)), " g(x)=(2-x1,x2) on grid: ",
  ForAll(Cartesian([-2..2],[-2..2]), x -> Ap(g,x) = [2-x[1], x[2]]), " Ref(pi/2) rows ", Lin(Ref(12)));
P("grp.linear.o2-rotations-and-reflections: Rot(k)=Rot(k') iff k-k' = 0 mod 48 (2pi) over 0..95: ", ForAll(Kf, k -> ForAll(Kf, l -> (Rot(k) = Rot(l)) = ((k-l) mod 48 = 0))),
  "; Ref(k)=Ref(k') iff k-k' = 0 mod 24 (pi): ", ForAll(Kf, k -> ForAll(Kf, l -> (Ref(k) = Ref(l)) = ((k-l) mod 24 = 0))),
  "; dets ", Set(List(Kg, k -> DeterminantMat(Lin(Rot(k))))), Set(List(Kg, k -> DeterminantMat(Lin(Ref(k))))),
  "; orthonormal columns ", ForAll(Kg, k -> Lin(Rot(k))*TransposedMat(Lin(Rot(k))) = IdentityMat(2) and Lin(Ref(k))*TransposedMat(Lin(Ref(k))) = IdentityMat(2)),
  "; Rot(t)^-1 = Rot(-t), Ref^2 = I ", ForAll(Kg, k -> Rot(k)*Rot(-k) = I3 and Ref(k)^2 = I3));
P("grp.linear.rotation-reflection-rules: R1 ", ForAll(Kg, a -> ForAll(Kg, b -> Rot(a)*Rot(b) = Rot(a+b))), " R2 ", ForAll(Kg, p -> ForAll(Kg, q -> Ref(p)*Ref(q) = Rot(2*(p-q)))),
  " R3 ", ForAll(Kg, p -> ForAll(Kg, t -> Ref(p)*Rot(t)*Ref(p) = Rot(-t))), " (all angles k*pi/24, k=0..47); non-abelian: Rot(12)Ref(0) <> Ref(0)Rot(12) ", Rot(12)*Ref(0) <> Ref(0)*Rot(12));
Gs := Concatenation(List(Kg, Rot), List([0..23], Ref));
P("grp.linear.translations-normal-in-euclidean-group (1) / euclidean-group-decomposition (product rule): s t_a s^-1 = t_{s(a)} for all 72 grid elements s of O2 and a in {-2..2}^2: ", ForAll(Gs, s -> ForAll(Cartesian([-2..2],[-2..2]), a -> s*Tr(a)*s^-1 = Tr(Ap(s,a)))),
  "; (t_a s)(t_b r) = t_{a+s(b)} sr: ", ForAll(Gs{[1,5,13,50,60]}, s -> ForAll(Gs{[2,7,55]}, r -> ForAll([[1,0],[1,2]], a -> ForAll([[0,1],[-1,3]], b -> Tr(a)*s*Tr(b)*r = Tr(a + Ap(s,b))*s*r)))));
P("grp.linear.eg-rotation-about-another-point: t_c Rot t_-c = t_{c-Rot c} Rot (grid): ", ForAll(Kg, k -> ForAll([[1/2,1/2],[1,-2],[0,3]], c -> Tr(c)*Rot(k)*Tr(-c) = Tr(c - Ap(Rot(k),c))*Rot(k))),
  "; c=(1/2,1/2), pi/2: translation part ", List([1,2], i -> (Tr([1/2,1/2])*Rot(12)*Tr([-1/2,-1/2]))[i][3]), " equals f ", Tr([1/2,1/2])*Rot(12)*Tr([-1/2,-1/2]) = f,
  "; det(I-Rot)=2-2cos ", ForAll(Kg, k -> DeterminantMat(IdentityMat(2) - Lin(Rot(k))) = 2 - 2*Cs(k)));
uu := k -> [Cs(k), Sn(k)]; vv := k -> [-Sn(k), Cs(k)];
P("grp.linear.eg-reflection-in-a-line-off-the-origin: t_(1,0) Ref(pi/2) t_(-1,0) = t_(2,0) Ref(pi/2) ", Tr([1,0])*Ref(12)*Tr([-1,0]) = Tr([2,0])*Ref(12), " = g ", Tr([1,0])*Ref(12)*Tr([-1,0]) = g,
  "; c - Ref(phi)c = 2 beta v_phi for c = alpha u + beta v (grid, alpha,beta in {-1,1/2,2}): ", ForAll(Kg, k -> ForAll(Cartesian([-1,1/2,2],[-1,1/2,2]), ab -> (function(c) return c - Ap(Ref(k), c) = 2*ab[2]*vv(k); end)(ab[1]*uu(k) + ab[2]*vv(k)))));
Q := [[1,1],[-1,1],[-1,-1],[1,-1]];
symQ := Filtered(Gs, s -> Set(List(Q, x -> Ap(s,x))) = Set(Q));
GQ := Group(List(symQ, s -> PermList(List(Q, x -> Position(Q, Ap(s,x))))));
P("grp.linear.eg-symmetries-of-the-square-in-o2: grid elements of O2 permuting Q: ", Length(symQ), " = Rot(k pi/2), Ref(k pi/4): ", Set(symQ) = Set(Concatenation(List([0..3], k -> Rot(12*k)), List([0..3], k -> Ref(6*k)))),
  " group on corners ~ D4 ", IdGroup(GQ) = IdGroup(DihedralGroup(8)), " r^k f = Ref(k pi/4) ", ForAll([0..3], k -> Rot(12*k)*Ref(0) = Ref(6*k)),
  "; n-gon, n in {3,4,6,8,12}: symmetries in grid = Rot(2pi k/n) u Ref(pi k/n): ", List([3,4,6,8,12], n -> (function(n) local C; C := List([0..n-1], k -> Ap(Rot(48*k/n), [1,0]));
     return Set(Filtered(Gs, s -> Set(List(C, x -> Ap(s,x))) = Set(C))) = Set(Concatenation(List([0..n-1], k -> Rot(48*k/n)), List([0..n-1], k -> Ref(24*k/n)))); end)(n)));
res := true;
for k in [0,3,8,12,17,30] do for be in [0,1/2,1] do for la in [1,-2] do
  rho := Tr(2*be*vv(k))*Ref(k); w := la*uu(k); gg := Tr(w)*rho;
  if not (gg = Tr(la*uu(k) + 2*be*vv(k))*Ref(k) and gg = rho*Tr(w) and gg^2 = Tr(2*w) and rho = Tr(be*vv(k))*Ref(k)*Tr(-be*vv(k))
     and ForAll([-1,0,2], xi -> Ap(gg, xi*uu(k) + be*vv(k)) = xi*uu(k) + be*vv(k) + w)) then res := false; fi; od; od; od;
P("grp.linear.eg-glide-reflection: decomposition, commuting, square t_2w, axis slides by w (sampled phi, beta, lambda): ", res, "; phi=0, lambda=1, mu=0: ", List([[0,0],[1,2]], x -> Ap(Tr([1,0])*Ref(0), x)),
  "; no fixed point: g(x)-x has u-component lambda (symbolic), not CAS-checked beyond samples");
P("grp.linear.false-every-isometry-is-linear: t_(1,0)(0) = ", Ap(Tr([1,0]),[0,0]));
P("grp.linear.false-two-points-determine-an-isometry: Ref(0) fixes 0,e1,2e1 and sends e2 to ", List([[0,0],[1,0],[2,0],[0,1]], x -> Ap(Ref(0),x)));
P("grp.linear.false-product-of-reflections-is-a-reflection: Ref(0)Ref(pi/4) = ", Lin(Ref(0)*Ref(6)), " = Rot(-pi/2) ", Ref(0)*Ref(6) = Rot(-12));
P("grp.linear.false-euclidean-group-is-a-direct-product: Rot(pi)t_e1 = t_-e1 Rot(pi) ", Rot(24)*Tr([1,0]) = Tr([-1,0])*Rot(24), " and t_e1 Rot(pi) (0) = ", Ap(Tr([1,0])*Rot(24),[0,0]));
P("grp.linear.false-length-preserving-map-is-orthogonal: fold e2,-e2 -> ", [[0,AbsInt(1)],[0,AbsInt(-1)]]);
P("x.grp.linear.plane-isometries.03: (a) Ref(p)Rot(t) = Ref(p - t/2), Rot(t)Ref(p) = Ref(p + t/2) (grid, t even multiples): ", ForAll(Kg, p -> ForAll([0,2..46], t -> Ref(p)*Rot(t) = Ref(p - t/2) and Rot(t)*Ref(p) = Ref(p + t/2))),
  " (b) phi=theta=pi/2: ", [Ref(12)*Rot(12) = Ref(6), Rot(12)*Ref(12) = Ref(18), Ref(6) = Ref(18)], " equal for every phi iff theta multiple of pi: ", ForAll([0,2..94], t -> ForAll(Kg, p -> Ref(p)*Rot(t) = Rot(t)*Ref(p)) = (t mod 24 = 0)),
  " (c) Ref(pi/3)Ref(pi/12) = Rot(pi/2): ", Ref(8)*Ref(2) = Rot(12));
P("x.grp.linear.plane-isometries.04: (a) Ref(t+pi/4)Rot(t) = Ref(t/2+pi/4), t = 2j*pi/24: ", ForAll([0,2..94], t -> Ref(t+6)*Rot(t) = Ref(t/2+6)),
  " (b) Rot(t)Ref(t+pi/4) = Ref(t/2+pi/4) holds exactly for t multiple of pi: ", ForAll([0,2..94], t -> (Rot(t)*Ref(t+6) = Ref(t/2+6)) = (t mod 24 = 0)), " witness t=pi/2: Ref(0) e1 ", Ap(Rot(12)*Ref(18), [1,0]), " Ref(pi/2) e1 ", Ap(Ref(12),[1,0]),
  " (c) t=0 vs t=pi/2 products differ ", Ref(6)*Rot(0) <> Ref(18)*Rot(12));
P("x.grp.linear.plane-isometries.05: (a) h = t_a Rot(pi) t_-a, h(0) = 2a for a=(1,2): ", Ap(Tr([1,2])*Rot(24)*Tr([-1,-2]), [0,0]));
P("x.grp.linear.plane-isometries.08: conjugates of Rot(t) by grid O2 = {Rot(t),Rot(-t)}: ", ForAll(Kg, t -> Set(List(Gs, s -> s*Rot(t)*s^-1)) = Set([Rot(t), Rot(-t)])),
  "; conjugates of Ref(0) by grid O2 = all 24 grid reflections Ref(k pi/24): ", Set(List(Gs, s -> s*Ref(0)*s^-1)) = Set(List([0..23], Ref)),
  "; singleton classes: ", Filtered(Kg, t -> Rot(t) = Rot(-t)), " (k pi/24); D4 reflection classes: ", Number(ConjugacyClasses(DihedralGroup(IsPermGroup,8)), c -> Order(Representative(c)) = 2 and Size(c) = 2));
P("x.grp.linear.plane-isometries.09: elements of the grid O2 commuting with all grid elements: ", Number(Gs, s -> ForAll(Gs, r -> r*s = s*r)), " = {I,-I} ", Set(Filtered(Gs, s -> ForAll(Gs, r -> r*s = s*r))) = Set([I3, Rot(24)]));
h := Rot(12)*g;
P("x.grp.linear.plane-isometries.10: h = t_(0,2) Ref(3pi/4) ", h = Tr([0,2])*Ref(18), " h(x) = (-x2, 2-x1) on grid ", ForAll(Cartesian([-3..3],[-3..3]), x -> Ap(h,x) = [-x[2], 2-x[1]]), " fixed points: x1=-x2 and x2=2-x1 inconsistent: ",
  RankMat([[1,1],[1,1]]) < RankMat([[1,1,0],[1,1,2]]), " h^2 = t_(-2,2) ", h^2 = Tr([-2,2]));
P("x.grp.linear.plane-isometries.11: (a) refl in x1=1/2 is t_(1,0)Ref(pi/2) ", Tr([1/2,0])*Ref(12)*Tr([-1/2,0]) = Tr([1,0])*Ref(12), " composite (x1=0 first) ", Tr([1,0])*Ref(12)*Ref(12) = Tr([1,0]), " other order ", Ref(12)*Tr([1,0])*Ref(12) = Tr([-1,0]));
P("x.grp.linear.plane-isometries.12: (a) Rot(pi) order 2 det ", DeterminantMat(Lin(Rot(24))), " (c) half turn about e1 after half turn about 0 = t_2e1 ", (Tr([1,0])*Rot(24)*Tr([-1,0]))*Rot(24) = Tr([2,0]),
  "; rotation -t about d after t about c = translation by (I-Rot(-t))(d-c), grid t, c=(1,0), d=(0,2): ", ForAll(Kg, t -> (Tr([0,2])*Rot(-t)*Tr([0,-2]))*(Tr([1,0])*Rot(t)*Tr([-1,0])) = Tr((IdentityMat(2) - Lin(Rot(-t)))*([0,2]-[1,0]))));
P("x.grp.linear.plane-isometries.13: (b) r(x)=-x, s(x)=1-x as 2x2 affine: s r = x+1 ", [[-1,1],[0,1]]*[[-1,0],[0,1]] = [[1,1],[0,1]]);
res := true;
for k in Kg do for a in [[1,0],[0,1],[2,-1]] do
  M := IdentityMat(2) - Lin(Rot(k)); if k <> 0 then c := M^-1*a; if Ap(Tr(a)*Rot(k), c) <> c or Tr(a)*Rot(k) <> Tr(c)*Rot(k)*Tr(-c) then res := false; fi; fi; od; od;
P("x.grp.linear.plane-isometries.14: (a) unique fixed point c=(I-Rot)^-1 a and f = rotation about c (grid, 3 vectors a): ", res,
  "; (c) t_a Ref(phi), a = lambda u + mu v: lambda=0 fixes the line beta = mu/2: ", ForAll([0,5,12,31], k -> ForAll([-1,0,3], al -> Ap(Tr(2*vv(k))*Ref(k), al*uu(k) + vv(k)) = al*uu(k) + vv(k))));
P("x.grp.linear.plane-isometries.16: (c) half turns about 0 and e1 compose to t_2e1: ", (Tr([1,0])*Rot(24)*Tr([-1,0]))*Rot(24) = Tr([2,0]));
QUIT;
