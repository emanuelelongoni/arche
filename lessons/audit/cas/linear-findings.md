# linear: findings

Cluster: `lessons/groups/linear/`, lessons 01 to 06 and 13. GAP 4.12 with the SmallGroups library. The code is `linear.g` in this directory. Run it with `timeout 900 gap -q linear.g < /dev/null`. A full run took between 70 and 270 seconds (the last run took 207 s) of wall time, on a machine shared with other GAP runs, and ended normally with no GAP error. While reading the file GAP may print "Syntax warning: Unbound global variable" notes; they come from function bodies that use a global name bound later and do not affect the values. Every check prints the unit id, a short label and the values GAP computed. The values were compared with the lesson text after GAP printed them. In the tables below the GAP values are cut at 260 characters; the full values are in the output of `linear.g`.

**Summary.** No discrepancy found in 221 claims across 210 units of the seven lessons. Every lesson script in `checks/*.py` runs and exits 0. The script comparison below found no place where a script and its lesson disagree. No typo or wrong id was noticed.

| Lesson | Claims checked | Units with a check | Units not examined | Discrepancies |
|---|---|---|---|---|
| 01-gl-and-sl.md | 28 | 23 | 16 | 0 |
| 02-order-of-gl.md | 33 | 29 | 17 | 0 |
| 03-centres-and-projective-groups.md | 31 | 28 | 12 | 0 |
| 04-transvections.md | 40 | 39 | 10 | 0 |
| 05-unitriangular-and-heisenberg.md | 34 | 36 | 13 | 0 |
| 06-projective-line.md | 31 | 30 | 15 | 0 |
| 13-plane-isometries.md | 24 | 25 | 17 | 0 |
| total | 221 | 210 | 100 | 0 |

**What the counts mean.**

- A "claim" is one printed line. Many lines hold several numbers or a whole table, and some lines are finite sweeps of a general theorem; such a line states its range. A few lines carry two unit ids separated by `/`; both units are counted as checked.
- "Units not examined" counts every unit with no line of its own: definitions, general proofs, `prove` exercises, statements about infinite fields ($\mathbb{R}$, $\mathbb{C}$, $\mathbb{Q}$, $\mathbb{Z}$) that have no finite instance to compute, and the `order-lines` and `fill-step` exercises whose point is the order of an argument, not a computation. Each lesson's section names them. The concrete numbers inside proofs (priority (d)) were taken where a theorem or example states them; proofs were not read line by line for further numbers.
- Some theorems are not given a line of their own because their content is the numbers in the examples that follow (for example `grp.linear.order-of-gl` in lesson 02, whose formula is compared with `Size(GL(n,q))` on the line `grp.linear.eg-small-orders`). They are counted as not examined.

## False alarms (bugs in the checking code, not in the lessons)

Several of my own tests failed on first run and were corrected after re-reading the lesson. In every case the lesson was right and the test was wrong:

- `x.grp.linear.transvections.04`: the first version divided by 2 to compare traces, which fails in characteristic 2; it now compares the trace with `2*One(GF(q))`.
- `x.grp.linear.transvections.08`: a nested list was passed to `Group`; fixed with `Concatenation`.
- Lesson 05 series checks: the helper for a trivial group returned a group whose identity was stored compressed over $\mathbb{F}_2$, so it compared unequal to a series term over $\mathbb{F}_4$; it now returns `TrivialSubgroup(GL(n,q))`.
- `x.grp.linear.unitriangular-and-heisenberg.03` (b): a comparison of unsorted lists; fixed with `Set`.
- Lesson 06: a normalising helper mixed integers with finite-field elements; fixed by multiplying by `One`.
- `x.grp.linear.plane-isometries.08`: my comparison set used angles $k\pi/48$ instead of the grid reflections $\mathrm{Ref}(k\pi/24)$.
- `x.grp.linear.projective-line.17`: my count of fixed-point-free elements included the identity.
- `grp.linear.eg-real-mobius-maps`: an earlier version also accepted the opposite sign of the dilation; it was removed, and only the lesson's own decomposition is tested.
- `grp.linear.transvection-properties`: an earlier version compared two forms of the same predicate; it now builds every $I + uf$ with $f(u) = 0$ and compares that set with conditions (b) and (c).

## Conventions used

- **Matrices act on column vectors**, $Mv$. GAP's matrix product is the usual product, so a lesson product of matrices is the same product in GAP. Where GAP acts on row vectors (`OnLines`, `NormedRowVectors`), the code either acts with the transposed group or only uses facts that do not depend on the side (kernels, orbit sizes).
- **Commutator.** All seven lessons, and the scripts `transvections.py` and `unitriangular_and_heisenberg.py`, use $[x, y] = xyx^{-1}y^{-1}$. The code uses `LC(x,y) := x*y*x^-1*y^-1`, never GAP's `Comm`.
- **Permutations** compose right to left in the lessons: the lesson's $\sigma\tau$ is GAP's `t*s` (`LPp`, `LCp`). The permutation matrix $P_w$ with $P_w e_j = e_{w(j)}$ is `PermutationMat(w^-1, n, F)`.
- **Lesson 06.** Möbius maps $z \mapsto (az+b)/(cz+d)$ are evaluated directly on the points $\mathbb{F}_q \cup \lbrace\infty\rbrace$ of $P^1(\mathbb{F}_q)$ (`MAct`, `PermOf`), not through GAP's action on row vectors, so no transpose is involved. A reordering $\sigma$ of a quadruple puts $z_{\sigma^{-1}(i)}$ in place $i$; the lesson's $\sigma \circ v$ is GAP's `v*s`.
- **Lesson 13.** Plane isometries are $3 \times 3$ affine matrices acting on columns $(x_1, x_2, 1)$, with exact cyclotomic entries. Angles are restricted to the grid $k\pi/24$: `Rot(k)` is rotation by $k\pi/24$ and `Ref(k)` is reflection in the line at angle $k\pi/24$ (matrix entries $\cos 2\varphi$, $\sin 2\varphi$).
- **Isomorphism types** are identified with `IdGroup`, never with `StructureDescription` alone.

## Computations dropped or limited

- No computation was dropped for time. The ranges are limited so that the whole file runs in a few minutes: matrix-group sweeps cover $n \le 4$ (sometimes $n \le 5$ for $U_n$) and $q \le 9$ to $16$, with $|GL_n(q)| < 10^8$ or $10^9$ where stated on the line; the $P^1$ sweeps of lesson 06 cover $q \le 11$ or $13$ (Exercise 8 to $q \le 16$); `x.grp.linear.transvections.17` was swept for $q \le 9$; `sl2-over-the-integers` for $m \le 12$; the Jordan block orders for $n \le 30$, $p \in \lbrace 2,3,5\rbrace$. A sweep finding no failure is evidence over its range only.
- **Infinite fields and rings.** Claims over $\mathbb{Z}$ or $\mathbb{Q}$ were checked where they are identities of explicit integer or rational matrices (for example the Euclid reductions in lesson 04, the Heisenberg formulas over $\mathbb{Z}$ with entries in $\lbrace -3, \dots, 3\rbrace$, the symbolic product of upper triangular matrices in lesson 01 over a polynomial ring). Statements about all of $\mathbb{R}$, $\mathbb{C}$ or $\mathbb{Q}$ (for example Exercise 2 and the infinite parts of Exercise 8 of lesson 03) are not CAS-checkable. For `grp.linear.eg-real-mobius-maps` only the field identity was checked, on $P^1(\mathbb{F}_7)$.
- **Lesson 13** works on the angle grid $k\pi/24$ and on sampled points and vectors. Its statements about all angles and all points of $\mathbb{R}^2$ are checked only on that grid and those samples.

## The lesson scripts

All seven scripts in `lessons/groups/linear/checks/` were run with `python3 -I` after the claims had been taken. Each exits 0, within 3 to 16 seconds. Every unit whose `check=` marker includes `script` is named in its script's output. The "Script." paragraphs of the lessons were compared with the GAP output; examples: $PSL_2(\mathbb{F}_3)$ has 3 involutions; in Exercise 4.14 the lesson says each pair of involutions of $GL_3(\mathbb{F}_2)$ generates at most 14 elements, and GAP finds the maximum is 8, consistent with the bound; the element orders of $GL_3(\mathbb{F}_2)$ are $\lbrace 1, 2, 3, 4, 7\rbrace$. No script disagreement was found. This was a targeted comparison, not a line-by-line audit of every script.

## 01-gl-and-sl.md

Checked: 28 claims in 23 units. Not examined: 16 units (3 definition, 2 example, 4 exercise, 7 proof). No discrepancy found in 28 claims.

Units without a check: `grp.linear.general-linear-group`, `grp.linear.special-linear-group`, `grp.linear.triangular-and-diagonal-groups`, `grp.linear.general-linear-group.proof-check-the-axioms`, `grp.linear.gl-non-abelian.proof-two-transvections`, `grp.linear.special-linear-group.proof-subgroup-test`, `grp.linear.sl-normal-in-gl.proof-kernel-of-determinant`, `grp.linear.triangular-and-diagonal-groups.proof-stabilise-the-standard-flag`, `grp.linear.unitriangular-normal-in-triangular.proof-conjugation-formula`, `grp.linear.unitriangular-normal-in-triangular.proof-kernel-of-the-diagonal`, `grp.linear.eg-rectangular-matrices-under-addition`, `grp.linear.eg-sl-n-real-is-normal-of-infinite-index`, `x.grp.linear.gl-and-sl.01`, `x.grp.linear.gl-and-sl.02`, `x.grp.linear.gl-and-sl.08`, `x.grp.linear.gl-and-sl.13`.

The line `grp.linear.sl-normal-in-gl` prints `D normal` = false for $n \ge 2$, $q \ne 2$: this is part 3 of the theorem, which says $D$ is not normal there. Not CAS-checkable, beyond definitions and proofs: `eg-rectangular-matrices-under-addition` and `eg-sl-n-real-is-normal-of-infinite-index` (real matrices), `x.grp.linear.gl-and-sl.01` (true-false about real diagonal matrices: an infinite field), `.02` and `.08` (prove), `.13` (order-lines; its rejected line G is the false statement checked on `grp.linear.false-diagonal-normal-in-triangular`).

| Unit | Claim (as labelled in the output) | GAP | Verdict |
|---|---|---|---|
| grp.linear.pair-two-small-matrix-groups | as printed | `ul=r true; lu=r' true; ul(lu)^-1=r' true; r'=r^2 true; traces r,r' [ Z(2)^0, Z(2)^0 ] orders [ 3, 3 ]; #GL2(F2) by enumeration 6` | agrees |
| grp.linear.pair-two-small-matrix-groups | `(case 2)` | `AA'=[ [ 3, 1 ], [ 0, 2 ] ] A'A=[ [ 3, 3 ], [ 0, 2 ] ] (A'A)^-1=[ [ 1/3, -1/2 ], [ 0, 1/2 ] ] AA'(A'A)^-1=[ [ 1, -1 ], [ 0, 1 ] ] traces [ 5, 5 ] dets [ 6, 6 ]; tr E12(1)E21(1) over Q = 3` | agrees |
| grp.linear.eg-gl2-f2 | as printed | `\|GL2(F2)\|=6 orders I,u,l,s,r,r' = [ 1, 2, 2, 2, 3, 3 ] SL=GL true \|T2\|=1 B2=U2={I,u} true ulu=s true <u,l>=GL true IdGroup [ 6, 1 ] (S3=[6,1])` | agrees |
| grp.linear.eg-real-upper-triangular-2x2 | as printed | `product [ [ a*a2, a*b2+b*d2 ], [ 0, d*d2 ] ]; g*ginv=I true ginv*g=I true` | agrees |
| grp.linear.unitriangular-normal-in-triangular | `(3)` | `g E12(x) g^-1 = [ [ 1, a*x/d ], [ 0, 1 ] ]` | agrees |
| x.grp.linear.gl-and-sl.04 | as printed | `g u = [ [ a, a*x+b ], [ 0, d ] ]` | agrees |
| grp.linear.eg-integer-matrices | as printed | `[[2,1],[1,1]]^-1 = [ [ 1, -1 ], [ -1, 2 ] ] det 1; [[2,0],[0,1]]^-1 = [ [ 1/2, 0 ], [ 0, 1 ] ]` | agrees |
| grp.linear.false-all-matrices-form-a-group | as printed | `det e11 = 0, e12^2 = [ [ 0, 0 ], [ 0, 0 ] ]` | agrees |
| grp.linear.false-diagonal-normal-in-triangular | as printed | `E12(1)diag(a,d)E12(1)^-1 = [ [ a, -a+d ], [ 0, d ] ]; over F3 a=1,d=2: [ [ Z(3)^0, Z(3)^0 ], [ 0*Z(3), Z(3) ] ]` | agrees |
| grp.linear.false-diagonal-normal-in-triangular | `sweep n<=3,q<=5 [n,q,T normal in B]` | `[ [ 1, 2, true ], [ 1, 3, true ], [ 1, 4, true ], [ 1, 5, true ], [ 2, 2, true ], [ 3, 2, true ] ] (normal cases only)` | agrees |
| grp.linear.false-triangular-normal-in-gl | as printed | `w0 E12(1) w0^-1 = [ [ 1, 0 ], [ 1, 1 ] ]` | agrees |
| grp.linear.false-triangular-normal-in-gl | `sweep n=2,3 q=2,3,4 [n,q,B normal in GL]` | `[ [ 2, 2, false ], [ 2, 3, false ], [ 2, 4, false ], [ 3, 2, false ], [ 3, 3, false ], [ 3, 4, false ] ]` | agrees |
| grp.linear.false-triangular-group-always-non-abelian | as printed | `\|B2(F2)\|=2; sweep abelian cases [n,q]: [ [ 1, 2 ], [ 1, 3 ], [ 1, 4 ], [ 2, 2 ] ]; F2 n=3: E12E23-E23E12 = [ [ 0, 0, 1 ], [ 0, 0, 0 ], [ 0, 0, 0 ] ]` | agrees |
| grp.linear.gl-non-abelian | `sweep [n,q] abelian?` | `[  ] (empty = none abelian)` | agrees |
| grp.linear.sl-normal-in-gl | `sweep [n,q,index=q-1,D normal,D complement]` | `[ [ 1, 2, true, true, true ], [ 1, 3, true, true, true ], [ 1, 4, true, true, true ], [ 1, 5, true, true, true ], [ 1, 7, true, true, true ], [ 2, 2, true, true, true ], [ 2, 3, true, false, true ], [ 2, 4, true, false, true ], [ 2, 5, true, false, true ], ...` | agrees |
| x.grp.linear.gl-and-sl.03 | as printed | `\|B2\|,\|U2\|,\|T2\| = [ 12, 3, 4 ]; g E12(1) g^-1 = [ [ Z(3)^0, Z(3) ], [ 0*Z(3), Z(3)^0 ] ] g^2=I true; class of E12(1) in B2 = [ [ [ Z(3)^0, Z(3)^0 ], [ 0*Z(3), Z(3)^0 ] ], [ [ Z(3)^0, Z(3) ], [ 0*Z(3), Z(3)^0 ] ] ] centraliser order 6` | agrees |
| x.grp.linear.gl-and-sl.05(c) | as printed | `h E12(1) h^-1 = [ [ 1, 1/4 ], [ 0, 1 ] ]` | agrees |
| x.grp.linear.gl-and-sl.06 | as printed | `C_GL3(F5)(diag(1,2,3)) = T3: true; C_GL4(F7)(diag(1,2,3,4)) = T4: true; \|C_GL3(F3)(diag(1,1,2))\| = 96` | agrees |
| x.grp.linear.gl-and-sl.07 | as printed | `-I in SL2(F3) true; diag(2,1) in SL2(F3)*Z: false; \|SL2(F3)Z\| = 24` | agrees |
| x.grp.linear.gl-and-sl.09 | as printed | `kappa GL2(F3)->SL3(F3) lands in SL true hom true injective true` | agrees |
| x.grp.linear.gl-and-sl.10 | as printed | `P_w e_j = e_w(j) true; P_w P_v = P_(wv) (lesson wv = GAP v*w) true; det P_w = sign w over F3 true; over F2 all det 1 true` | agrees |
| x.grp.linear.gl-and-sl.11 | as printed | `mu(z)mu(z') = mu(zz') true det x^2+y^2` | agrees |
| x.grp.linear.gl-and-sl.12 | as printed | `e21^2 = [ [ 0, 0 ], [ 0, 0 ] ]; n=3: s E12(1) s^-1 = E21(1) true` | agrees |
| x.grp.linear.gl-and-sl.14(b) | as printed | `[n,q,theta inner on GL_n(F_q)]: [ [ 1, 2, true ], [ 1, 3, true ], [ 2, 2, true ], [ 2, 3, false ], [ 3, 2, false ], [ 2, 4, false ], [ 2, 5, false ], [ 3, 3, false ] ]; F3 A^-1 = [ [ 0*Z(3), Z(3)^0 ], [ Z(3)^0, Z(3) ] ] tr [ Z(3)^0, Z(3) ]; F2 n=3 A^-1 = [ ...` | agrees |
| x.grp.linear.gl-and-sl.14(a) | as printed | `theta(B_n)=B_n^- for (2,3),(3,2),(3,3): [ true, true, true ]; theta(SL)=SL: true` | agrees |
| x.grp.linear.gl-and-sl.14(c) | as printed | `theta(A)=J A J^-1 on SL2(F_q), q=2,3,4,5,7,8,9: [ true, true, true, true, true, true, true ]` | agrees |
| x.grp.linear.gl-and-sl.15 | as printed | `[n,p,set of element orders of U_n(F_p)]: [ [ 2, 2, [ 1, 2 ] ], [ 3, 2, [ 1, 2, 4 ] ], [ 4, 2, [ 1, 2, 4 ] ], [ 5, 2, [ 1, 2, 4, 8 ] ], [ 2, 3, [ 1, 3 ] ], [ 3, 3, [ 1, 3 ] ], [ 4, 3, [ 1, 3, 9 ] ], [ 2, 5, [ 1, 5 ] ], [ 3, 5, [ 1, 5 ] ] ]; U3(F2) stats [ [ ...` | agrees |
| x.grp.linear.gl-and-sl.16 | `sweep [n,q,N_GL(U)=B]` | `[ [ 2, 2, true ], [ 2, 3, true ], [ 2, 4, true ], [ 2, 5, true ], [ 3, 2, true ], [ 3, 3, true ], [ 3, 4, true ], [ 3, 5, true ], [ 4, 2, true ], [ 4, 3, true ] ]` | agrees |

### Discrepancies

None found.

## 02-order-of-gl.md

Checked: 33 claims in 29 units. Not examined: 17 units (1 exercise, 10 proof, 6 theorem). No discrepancy found in 33 claims.

Units without a check: `grp.linear.regular-action-on-bases`, `grp.linear.count-independent-tuples`, `grp.linear.order-of-gl`, `grp.linear.order-of-sl`, `grp.linear.counting-subspaces`, `grp.linear.aut-of-elementary-abelian`, `grp.linear.regular-action-on-bases.proof-matrix-with-given-columns`, `grp.linear.count-independent-tuples.proof-avoid-the-span`, `grp.linear.order-of-gl.proof-count-ordered-bases`, `grp.linear.order-of-gl.proof-orbit-stabiliser-on-non-zero-vectors`, `grp.linear.order-of-sl.proof-index-of-the-kernel`, `grp.linear.order-of-sl.proof-last-column-on-an-affine-hyperplane`, `grp.linear.counting-subspaces.proof-count-independent-tuples-two-ways`, `grp.linear.counting-subspaces.proof-orbit-stabiliser-with-a-block-triangular-stabiliser`, `grp.linear.aut-of-elementary-abelian.proof-additive-maps-are-linear-over-the-prime-field`, `grp.linear.aut-of-elementary-abelian.proof-images-of-a-generating-tuple`, `x.grp.linear.order-of-gl.08`.

The theorems `regular-action-on-bases`, `count-independent-tuples`, `order-of-gl`, `order-of-sl`, `counting-subspaces` and `aut-of-elementary-abelian` have no line of their own; their formulas are compared with GAP on the lines `eg-small-orders`, `eg-subspace-counts`, `eg-aut-of-small-elementary-abelian` and the exercise lines. `x.grp.linear.order-of-gl.08` is a prove exercise.

| Unit | Claim (as labelled in the output) | GAP | Verdict |
|---|---|---|---|
| grp.linear.pair-gl2-f2-and-gl2-f3 | `(case 1)` | `perms of v1,v2,v3 for I,u,l,s,r,r' = [ (), (2,3), (1,3), (1,2), (1,2,3), (1,3,2) ]; all six distinct true` | agrees |
| grp.linear.pair-gl2-f2-and-gl2-f3 | `(case 2)` | `\|GL2(F3)\| = 48; matrices with first column e1: 6; second-column choices per first column constant: [ 6 ]` | agrees |
| grp.linear.eg-gl2-f2-is-s3 | as printed | `rho hom true (lesson product rho(g)rho(h) = GAP rho(h)*rho(g)); rho(u)rho(l) lesson = (1,2,3) = rho(ul) (1,2,3)` | agrees |
| grp.linear.eg-small-orders | `[[n,q],\|GL\|,formula,factors,\|SL\|]` | `[ [ [ 2, 2 ], 6, 6, [ [ 2, 1 ], [ 3, 1 ] ], 6 ], [ [ 2, 3 ], 48, 48, [ [ 2, 4 ], [ 3, 1 ] ], 24 ], [ [ 2, 4 ], 180, 180, [ [ 2, 2 ], [ 3, 2 ], [ 5, 1 ] ], 60 ], [ [ 2, 5 ], 480, 480, [ [ 2, 5 ], [ 3, 1 ], [ 5, 1 ] ], 120 ], [ [ 3, 2 ], 168, 168, [ [ 2, 3 ],...` | agrees |
| grp.linear.eg-small-orders | as printed | `involutions GL2(F3) 13, S4xC2 19; \|A8\| = 20160` | agrees |
| grp.linear.eg-subspace-counts | as printed | `F2^3 dims1,2 [ 7, 7 ]; F3^3 [ 13, 13 ]; F2^4 dims 1,2,3 [ 15, 35, 15 ]` | agrees |
| grp.linear.eg-aut-of-small-elementary-abelian | as printed | `\|Aut(C2^2)\| 6 IdGroup [ 6, 1 ]; \|Aut(C3^2)\| 48 generating ordered pairs of C3^2 48; \|Aut(C2^3)\| 168; \|Aut(C5^2)\| 480` | agrees |
| grp.linear.false-gl-is-sl-times-scalars | `sweep [n,q,\|SL cap Z\|=gcd, (direct iff gcd=1)] failures` | `[  ] out of 21 pairs` | agrees |
| grp.linear.false-gl-is-sl-times-scalars | as printed | `\|SL2(F3)Z\| = 24; GL2(F4) direct? true; GL3(F4),GL3(F7) \|SL cap Z\| [ 3, 3 ]` | agrees |
| grp.linear.false-gl-isomorphic-to-sl-times-units | as printed | `IdGroup GL2(F3) [ 48, 29 ] SL2(F3)xC2 [ 48, 32 ] centres [ 2, 4 ]` | agrees |
| grp.linear.false-transitive-on-pairs-of-vectors | as printed | `orbits of GL2(F3) on ordered pairs of distinct non-zero vectors: 2; over F2 n=2,3,4: [ 1, 1, 1 ]` | agrees |
| grp.linear.false-transitive-on-pairs-of-vectors | as printed | `orbits on triples of distinct non-zero vectors over F2, n=2,3: [ 1, 2 ]` | agrees |
| grp.linear.false-subspaces-counted-by-binomials | as printed | `lines of F2^2 3 vs Binomial(2,1)=2` | agrees |
| grp.linear.false-order-of-gl-without-the-power-of-q | as printed | `false formula n=2,q=2: 3; equals [GL:U] for n<=4,q<=4: true` | agrees |
| grp.linear.false-order-formula-over-z-mod-m | as printed | `\|GL1(Z/4)\| 2 formula 3; \|GL2(Z/4)\| 96 formula 180` | agrees |
| x.grp.linear.order-of-gl.01 | as printed | `[ [ [ 2, 7 ], 2016, [ [ 2, 5 ], [ 3, 2 ], [ 7, 1 ] ], 336, [ [ 2, 4 ], [ 3, 1 ], [ 7, 1 ] ] ], [ [ 3, 4 ], 181440, [ [ 2, 6 ], [ 3, 4 ], [ 5, 1 ], [ 7, 1 ] ], 60480, [ [ 2, 6 ], [ 3, 3 ], [ 5, 1 ], [ 7, 1 ] ] ], [ [ 4, 3 ], 24261120, [ [ 2, 9 ], [ 3, 6 ], [...` | agrees |
| x.grp.linear.order-of-gl.02 | as printed | `\|Stab(e1)\| 432 shape (first col e1) ok; \|Stab(<e1>)\| 864 \|Stab(<e1,e2>)\| 864; 11232/432,11232/864 = [ 26, 13 ]; nonzero vectors/lines/planes [ 26, 13, 13 ]` | agrees |
| x.grp.linear.order-of-gl.03 | as printed | `(c) GL2(F4)=SL2xZ: SL cap Z 1 \|SL Z\| 180; (d) w^3=1 true wI in SL3(F4) true` | agrees |
| x.grp.linear.order-of-gl.04 | as printed | `#(b,d) with ad-bc=1 per first column (q=2,3,4,5): [ [ 2 ], [ 3 ], [ 4 ], [ 5 ] ]` | agrees |
| x.grp.linear.order-of-gl.05 | as printed | `[q, singular, q^3+q^2-q, zero-row, missed=(q^2-1)(q-1)]: [ [ 2, 10, 10, 7, 3, 3 ], [ 3, 33, 33, 17, 16, 16 ], [ 4, 76, 76, 31, 45, 45 ], [ 5, 145, 145, 49, 96, 96 ] ]; [[1,1],[1,1]] det 0` | agrees |
| x.grp.linear.order-of-gl.06 | as printed | `(a) 2x2 rank counts q=2,3,4: [ [ 2, [ [ 0, 1 ], [ 1, 9 ], [ 2, 6 ] ], [ 1, 9, 6 ] ], [ 3, [ [ 0, 1 ], [ 1, 32 ], [ 2, 48 ] ], [ 1, 32, 48 ] ], [ 4, [ [ 0, 1 ], [ 1, 75 ], [ 2, 180 ] ], [ 1, 75, 180 ] ] ]; (b) 3x3 over F2: [ [ 0, 1 ], [ 1, 49 ], [ 2, 294 ], ...` | agrees |
| x.grp.linear.order-of-gl.07 | as printed | `(a) planes of F_q^4 q=2,3,4: [ [ 35, 35 ], [ 130, 130 ], [ 357, 357 ] ]; (b) flags in F_q^3 q=2,3: [ [ 21, 21 ], [ 52, 52 ] ]; (c) [GL:B] vs prod (q^i-1)/(q-1), n=2..4 q=2,3: [ [ [ 3, 3 ], [ 4, 4 ] ], [ [ 21, 21 ], [ 52, 52 ] ], [ [ 315, 315 ], [ 2080, 2080...` | agrees |
| x.grp.linear.order-of-gl.09 | as printed | `(a) 7 (b) 130 [subspaces], 130 [subgroups] (c) 67` | agrees |
| x.grp.linear.order-of-gl.10 | as printed | `(a) diag(1,2) order 2 fixes 3; involutions fixing exactly 3: 12; (b) order-3 elements fixing only 0: 0; (c) C order 4 fixes 1` | agrees |
| x.grp.linear.order-of-gl.11 | as printed | `line B gives (q^2-1)(q^2-2) for q=2,3: [ 6, 56 ]` | agrees |
| x.grp.linear.order-of-gl.12 | as printed | `complements of a plane in F3^4: 81; sweep [n,k,q,count,q^(k(n-k))]: [ [ [ 3, 1, 2 ], 4, 4 ], [ [ 3, 2, 2 ], 4, 4 ], [ [ 4, 2, 2 ], 16, 16 ], [ [ 3, 1, 3 ], 9, 9 ], [ [ 4, 1, 3 ], 27, 27 ], [ [ 3, 1, 4 ], 16, 16 ] ]` | agrees |
| x.grp.linear.order-of-gl.13 | as printed | `\|GL2(Z/m)\| m=4,6,9: [ 96, 288, 3888 ]; field formula [ 180, 1050, 5760 ]` | agrees |
| x.grp.linear.order-of-gl.14 | as printed | `least n with order 7: 3, order 5: 4; orders of C, D: [ 7, 5 ]` | agrees |
| x.grp.linear.order-of-gl.15 | as printed | `[q, #classes GL2(F_q), q^2-1, #commuting pairs, (q^2-1)\|G\|]: [ [ 2, 3, 3, 18, 18 ], [ 3, 8, 8, 384, 384 ], [ 4, 15, 15, 2700, 2700 ], [ 5, 24, 24, 11520, 11520 ], [ 7, 48, 48, 96768, 96768 ] ]; q=2 direct count 18; q=3 fraction 1/6` | agrees |
| x.grp.linear.order-of-gl.16 | as printed | `[q, n_p(GL2), q+1, fixed vectors form a line (q of them), lines distinct, \|U2\|=q]: [ [ 2, 3, 3, true, true, true ], [ 3, 4, 4, true, true, true ], [ 4, 5, 5, true, true, true ], [ 5, 6, 6, true, true, true ], [ 7, 8, 8, true, true, true ], [ 8, 9, 9, true, ...` | agrees |
| x.grp.linear.order-of-gl.17 | as printed | `[q, involutions, formula, #classes of involutions]: [ [ 2, 3, 3, 1 ], [ 3, 13, 13, 2 ], [ 4, 15, 15, 1 ], [ 5, 31, 31, 2 ], [ 7, 57, 57, 2 ], [ 8, 63, 63, 1 ], [ 9, 91, 91, 2 ] ]; involutions of SL2(F_q) q odd = 1: [ 1, 1, 1, 1 ]` | agrees |
| x.grp.linear.order-of-gl.18 | as printed | `P_n(2) n=1..5,7: [ 0.5, 0.375, 0.328125, 0.3076171875, 0.298004150390625, 0.2910560555756092 ]; P_50(2) ~ 0.2887880950866027; 1-x-x^2+x^5 at x=1/2 = 9/32; P_3(2) = 21/64` | agrees |
| x.grp.linear.order-of-gl.19 | as printed | `Gaussian = sum over lambda for all 0<=k<=n<=7: true; n=4,k=2: q^4+q^3+2*q^2+q+1` | agrees |

### Discrepancies

None found.

## 03-centres-and-projective-groups.md

Checked: 31 claims in 28 units. Not examined: 12 units (1 example, 4 exercise, 7 proof). No discrepancy found in 31 claims.

Units without a check: `grp.linear.centraliser-of-elementary-matrices.proof-compare-entries`, `grp.linear.centre-of-gl.proof-commute-with-elementary-matrices`, `grp.linear.centre-of-gl.proof-a-central-matrix-preserves-every-line`, `grp.linear.kernel-on-lines.proof-eigenvectors-with-different-eigenvalues-add-badly`, `grp.linear.psl-inside-pgl.proof-determinant-modulo-nth-powers`, `grp.linear.projective-groups-centreless.proof-a-scalar-multiple-of-a-unipotent-matrix`, `grp.linear.projective-groups-centreless.proof-move-a-point-off-its-image`, `grp.linear.eg-real-and-complex-projective-groups`, `x.grp.linear.centres-and-projective-groups.02`, `x.grp.linear.centres-and-projective-groups.04`, `x.grp.linear.centres-and-projective-groups.09`, `x.grp.linear.centres-and-projective-groups.12`.

On the line `grp.linear.sl-perfect / x.grp.linear.centres-and-projective-groups.16`, the non-perfect cases $(2,2)$ and $(2,3)$ are the two the lesson excludes, and the abelianisation of $PGL_n(\mathbb{F}_q)$ differs from $C_d$ only at $(2,2)$, which part (c) of the exercise names. Not CAS-checkable: `eg-real-and-complex-projective-groups` and `x.grp.linear.centres-and-projective-groups.02` (centres over $\mathbb{R}$, $\mathbb{C}$, $\mathbb{Q}$). For `.08` only the $\mathbb{F}_q$ part was computed; the $\mathbb{R}$, $\mathbb{C}$, $\mathbb{Q}$ parts are not CAS-checkable. `.04` (fill-step: a symbolic equation in $u$, $v$), `.09` (prove) and `.12` (order-lines) were not examined. `.13` (a) and (b) are about $\mathbb{Q}$ and $\mathbb{C}$; only part (c) was swept. `grp.linear.sl-perfect`, a lesson 04 unit, is checked on the line it shares with `.16` here.

| Unit | Claim (as labelled in the output) | GAP | Verdict |
|---|---|---|---|
| grp.linear.pair-centres-of-sl2-f3-and-sl3-f3 | as printed | `Z(SL2(F3)) = [ [ [ Z(3)^0, 0*Z(3) ], [ 0*Z(3), Z(3)^0 ] ], [ [ Z(3), 0*Z(3) ], [ 0*Z(3), Z(3) ] ] ]; \|SL3(F3)\| 5616 \|Z(SL3(F3))\| 1; \|Z(SL2(F5))\| 2; cube roots of 1 in F7: [ 1, 2, 4 ] \|Z(SL3(F7))\| 3` | agrees |
| grp.linear.pair-centres-of-sl2-f3-and-sl3-f3 | as printed | `matrices of M2(F3) commuting with u and l: 3 (3 scalars expected)` | agrees |
| grp.linear.centre-of-gl | `sweep [n,q,\|Z(GL)\|=q-1,\|Z(SL)\|=gcd,cyclic,scalar] failures` | `[  ] of 16` | agrees |
| grp.linear.projective-groups | `/ psl-inside-pgl / projective-groups-centreless sweep [n,q,\|PGL\|=\|SL\|,\|PSL\|,index=gcd,Z(PGL)=1,Z(PSL)=1] failures` | `[  ] of 16` | agrees |
| grp.linear.psl-inside-pgl | `(1)` | `Z(SL)=Z(GL) iff (q-1)\|n -- lesson says 'q-1 divides n'; [n,q,Z(SL)=Z(GL),(q-1)\|n]: [  ] (mismatches; empty = agree)` | agrees |
| grp.linear.eg-centres-of-small-special-linear-groups | as printed | `a with a^n=1: SL2(F5) [ 1, 4 ] SL3(F4) [ Z(2)^0, Z(2^2), Z(2^2)^2 ] SL3(F7) [ 1, 2, 4 ] SL4(F5) [ 1, 2, 4, 3 ] SL4(F3) [ 1, 2 ] SL6(F7) [ 1, 3, 2, 6, 4, 5 ]; centre orders computed SL2(5),SL3(4),SL3(7),SL4(5),SL4(3): [ 2, 3, 3, 4, 2 ]` | agrees |
| grp.linear.eg-orders-of-small-projective-groups | as printed | `q=2,3,4,5,7,8,9,11 \|PGL2\| [ 6, 24, 60, 120, 336, 504, 720, 1320 ] \|PSL2\| [ 6, 12, 60, 60, 168, 504, 360, 660 ]; \|PSL3(2)\|,\|PGL3(2)\| [ 168, 168 ]` | agrees |
| grp.linear.eg-inner-automorphisms-of-gl | as printed | `GL2(F3) induces 24 automorphisms of SL2(F3), inner 12` | agrees |
| grp.linear.false-psl-equals-pgl | as printed | `\|PSL2(3)\|,\|PGL2(3)\| [ 12, 24 ]; diag(2,1) in SL2(F3)*scalars: false` | agrees |
| grp.linear.false-sl-isomorphic-to-pgl | as printed | `involutions SL2(F3) 1, PGL2(F3) 9; invertible trace-0 in GL2(F3): 18 with g^2=I 12 with g^2=-I 6; centres [ 2, 1 ] IdGroups [ [ 24, 3 ], [ 24, 12 ] ]` | agrees |
| grp.linear.false-sl-is-psl-times-centre | as printed | `involutions in PSL2(3)xC2 7; y^2 = -I true; subgroups of order 12 in SL2(F3): 0` | agrees |
| grp.linear.false-pgl-is-psl-times-cyclic | `[[n,q],d,\|Z(PGL)\|,\|Z(PSL x C_d)\|]` | `[ [ [ 2, 3 ], 2, 1, 2 ], [ [ 2, 5 ], 2, 1, 2 ], [ [ 2, 7 ], 2, 1, 2 ], [ [ 3, 4 ], 3, 1, 3 ], [ [ 3, 7 ], 3, 1, 3 ], [ [ 2, 9 ], 2, 1, 2 ] ]` | agrees |
| grp.linear.false-centre-of-sl-has-order-n | as printed | `\|Z(SL2(F2))\|, \|Z(SL3(F3))\| = [ 1, 1 ]` | agrees |
| x.grp.linear.centres-and-projective-groups.01 | as printed | `[n,q,\|GL\|,\|Z(GL)\|,\|Z(SL)\|,\|PGL\|,\|PSL\|]: [ [ 2, 2, 6, 1, 1, 6, 6 ], [ 2, 3, 48, 2, 2, 24, 12 ], [ 2, 4, 180, 3, 1, 60, 60 ], [ 2, 5, 480, 4, 2, 120, 60 ], [ 3, 2, 168, 1, 1, 168, 168 ], [ 3, 3, 11232, 2, 1, 5616, 5616 ], [ 3, 4, 181440, 3, 3, 60480, 20160 ] ]` | agrees |
| x.grp.linear.centres-and-projective-groups.03 | as printed | `(a) PSL2(8)=PGL2(8) true (b) PSL3(7)=PGL3(7) false index 3 (c) \|Z(SL3(F5))\| 1 (d) index PSL4(5) in PGL4(5) 4 (e) SL2(4)~PGL2(4) true (f) SL2(5)~PGL2(5) false` | agrees |
| x.grp.linear.centres-and-projective-groups.03(d) | `direct` | `[PGL4(F5):PSL4(F5)] via perm groups = 4` | agrees |
| x.grp.linear.centres-and-projective-groups.05 | as printed | `a^4=1 in F13 [ 1, 5, 8, 12 ] F7 [ 1, 6 ] F8 1 F9 true; gcd formula q=2..13: true; \|Z(SL4(F9))\| 4` | agrees |
| x.grp.linear.centres-and-projective-groups.06 | as printed | `(a) \|C_GL2(F_q)(E12(1))\| q=2,3,4,5,7 [ [ 2, 2 ], [ 6, 6 ], [ 12, 12 ], [ 20, 20 ], [ 42, 42 ] ]; (c) \|commutant of perm matrices\| [n,q,size,formula]: [ [ 3, 2, 1, 1 ], [ 3, 3, 6, 6 ], [ 3, 4, 9, 9 ], [ 4, 2, 2, 2 ], [ 4, 3, 4, 4 ], [ 2, 3, 4, 4 ], [ 2, 5, 1...` | agrees |
| x.grp.linear.centres-and-projective-groups.07 | as printed | `(b) \|F\|>=3 commutant of T_n and P_c scalar: [ [ [ 2, 3 ], true ], [ [ 2, 4 ], true ], [ [ 2, 5 ], true ], [ [ 3, 3 ], true ], [ [ 3, 4 ], true ], [ [ 3, 5 ], true ], [ [ 4, 3 ], true ] ]; F2: P_c not scalar commutes with T_n={I}: 1` | agrees |
| x.grp.linear.centres-and-projective-groups.10 | as printed | `(a) Z(B_n)=scalars [ [ [ 2, 3 ], true ], [ [ 2, 4 ], true ], [ [ 2, 5 ], true ], [ [ 3, 3 ], true ], [ [ 3, 4 ], true ], [ [ 3, 5 ], true ] ]; (b) B2(F2) abelian true Z(B3(F2)) = {I,E13(1)} true` | agrees |
| x.grp.linear.centres-and-projective-groups.11 | as printed | `S3, H=<(1,2)>: Z(H)=H true \|Z(S3)\| 1` | agrees |
| x.grp.linear.centres-and-projective-groups.14 | as printed | `PGL2(F3)~S4 true PSL2(F3)~A4 true \|P^1(F3)\| 4` | agrees |
| x.grp.linear.centres-and-projective-groups.15 | as printed | `[[n,q],d,[\|Z(SL)\|,\|Z(PGL)\|,\|Z(PSL x Cd)\|],[SL perfect, PSLxCd perfect],[#inv classes SL, #inv PSLxCd]]: [ [ [ 2, 3 ], 2, [ 2, 1, 2 ], [ false, false ], [ 1, 7 ] ], [ [ 2, 5 ], 2, [ 2, 1, 2 ], [ true, false ], [ 1, 31 ] ], [ [ 3, 4 ], 3, [ 3, 1, 3 ], [ true,...` | agrees |
| x.grp.linear.centres-and-projective-groups.15 | as printed | `d values for nq<=12: [ [ [ 2, 2 ], 1 ], [ [ 2, 3 ], 2 ], [ [ 2, 4 ], 1 ], [ [ 2, 5 ], 2 ], [ [ 3, 2 ], 1 ], [ [ 3, 3 ], 1 ], [ [ 3, 4 ], 3 ], [ [ 4, 2 ], 1 ], [ [ 4, 3 ], 2 ], [ [ 5, 2 ], 1 ], [ [ 6, 2 ], 1 ] ]; SL2(F3) element orders [ 1, 2, 3, 4, 6 ] subg...` | agrees |
| grp.linear.sl-perfect | `/ x.grp.linear.centres-and-projective-groups.16` | `non-perfect SL_n(q): [ [ 2, 2 ], [ 2, 3 ] ]; PGL_n(q)/PGL' = C_d fails at: [ [ 2, 2, [ 2 ], 1 ] ]` | agrees |
| x.grp.linear.centres-and-projective-groups.16(c) | as printed | `(1 2 3) = [(1 2),(1 3)] lesson convention: true` | agrees |
| grp.linear.centraliser-of-elementary-matrices | as printed | `all matrices (not only invertible) commuting with every E_ij(1) are scalar, n=2 q=2,3,5; n=3 q=2,3: [ true, true, true, true, true ]` | agrees |
| grp.linear.kernel-on-lines | as printed | `kernel of GL_n(q) on points of P^{n-1} = scalars, (n,q) in (2,3),(2,4),(3,2),(3,3),(2,5): [ true, true, true, true, true ]` | agrees |
| grp.linear.eg-diagonal-matrices-not-central | as printed | `q=3,5: diag(t,1)E12(1) has (1,2) entry t, E12(1)diag(t,1) has 1: true; T_n(F2) trivial: 1` | agrees |
| x.grp.linear.centres-and-projective-groups.13 | as printed | `(c) over F_q, Z(SL_n) trivial iff PSL_n = PGL_n (as images in PGL), n=2..4, q<=9: true` | agrees |
| x.grp.linear.centres-and-projective-groups.08 | as printed | `(F_q part only) [q, \|PGL2(q)\|/\|PSL2(q)\|, gcd(2,q-1)], q<=16: [ [ 2, 1, 1 ], [ 3, 2, 2 ], [ 4, 1, 1 ], [ 5, 2, 2 ], [ 7, 2, 2 ], [ 8, 1, 1 ], [ 9, 2, 2 ], [ 11, 2, 2 ], [ 13, 2, 2 ], [ 16, 1, 1 ] ]` | agrees |

### Discrepancies

None found.

## 04-transvections.md

Checked: 40 claims in 39 units. Not examined: 10 units (1 exercise, 9 proof). No discrepancy found in 40 claims.

Units without a check: `grp.linear.transvection-properties.proof-adapted-basis`, `grp.linear.conjugacy-of-transvections.proof-carry-the-vector-and-the-form`, `grp.linear.elementary-matrix-relations.proof-multiply-matrix-units`, `grp.linear.transvections-generate.proof-row-reduce-without-swaps-or-scalings`, `grp.linear.transvections-generate.proof-move-a-vector-and-induct-on-dimension`, `grp.linear.row-reduction-in-gl.proof-divide-by-the-determinant-matrix`, `grp.linear.transvections-conjugate.proof-adapt-a-basis-to-the-transvection`, `grp.linear.sl-perfect.proof-a-transvection-is-a-commutator`, `grp.linear.sl2-over-the-integers.proof-euclidean-algorithm-on-a-column`, `x.grp.linear.transvections.06`.

`grp.linear.sl-perfect` is checked on a line printed in the lesson 03 block (`grp.linear.sl-perfect / x.grp.linear.centres-and-projective-groups.16`: the non-perfect $SL_n(\mathbb{F}_q)$ for $n \le 4$, $q \le 9$ are exactly $(2,2)$ and $(2,3)$); it is counted here. `x.grp.linear.transvections.06` is a prove exercise. `x.grp.linear.transvections.10` is a fill-step exercise; the computations in its steps were checked. Two lines print a non-empty failure list, `[ [ 2, 2 ] ]` (`false-derived-subgroup-of-gl2-f2`, `x.grp.linear.transvections.12`): $(n, q) = (2, 2)$ is the exception the lesson itself names, so these agree.

| Unit | Claim (as labelled in the output) | GAP | Verdict |
|---|---|---|---|
| grp.linear.pair-diagonal-over-f5-and-euclid-over-z | as printed | `E21(3)E12(2)E21(1)A = E12(1): true; A = E21(4)E12(3)E21(2)E12(1): true` | agrees |
| grp.linear.pair-diagonal-over-f5-and-euclid-over-z | as printed | `E21(-2)E12(-1)E21(-1)E12(-1)B = I: true; B = E12(1)E21(1)E12(1)E21(2): true; intermediate rows: [ [ [ 3, 1 ], [ 5, 2 ] ], [ [ 3, 1 ], [ 2, 1 ] ], [ [ 1, 0 ], [ 2, 1 ] ] ]` | agrees |
| grp.linear.elementary-matrix-relations | `sweep n=2..4, q=2..5 (lesson commutator xyx^-1y^-1)` | `failures [  ]` | agrees |
| grp.linear.eg-quarter-turn-as-three-transvections | as printed | `over Z [ [ 0, 1 ], [ -1, 0 ] ] square [ [ -1, 0 ], [ 0, -1 ] ]; general a, q<=9: true; F2: equals swap true` | agrees |
| grp.linear.eg-diagonal-matrix-as-transvections | as printed | `diag(a,1/a) = E21(-1)E12(1-1/a)E21(a)E12(1/a^2-1/a) for all a, q<=13: true; reduction E21(-a)E12((1-a)/a)E21(1)A = E12(a^-2-a^-1): true; a=2 in F5 gives (4,3,2,1): [ Z(5)^2, Z(5)^3, Z(5), Z(5)^0 ]` | agrees |
| grp.linear.eg-reduce-a-matrix-in-sl3-f2 | as printed | `det Z(2)^0; E31E21E12 A E13E23 = I: true; A = E12E21E31E23E13: true; after step 2 [ [ Z(2)^0, 0*Z(2), Z(2)^0 ], [ Z(2)^0, Z(2)^0, 0*Z(2) ], [ Z(2)^0, 0*Z(2), 0*Z(2) ] ] after step 3 [ [ Z(2)^0, 0*Z(2), Z(2)^0 ], [ 0*Z(2), Z(2)^0, Z(2)^0 ], [ 0*Z(2), 0*Z(2),...` | agrees |
| grp.linear.eg-counting-transvections | as printed | `[n,q,count,formula]: [ [ 2, 2, 3, 3 ], [ 2, 3, 8, 8 ], [ 2, 4, 15, 15 ], [ 2, 5, 24, 24 ], [ 3, 2, 21, 21 ], [ 3, 3, 104, 104 ], [ 4, 2, 105, 105 ], [ 2, 7, 48, 48 ], [ 3, 4, 315, 315 ] ]; SL3(F2): involutions = transvections true; SL2(F2) true` | agrees |
| grp.linear.eg-euclid-on-a-matrix-of-sl2-z | as printed | `E21(-1)E12(1)E12(-3)E21(-1)E12(-1)A = I true; A = E12(1)E21(1)E12(2)E21(1) true; same five on -A give -I true; E12(-2)(-A) [ [ 1, 1 ], [ -4, -3 ] ] then E21(4): [ [ 1, 1 ], [ 0, 1 ] ]; E21(5)[[-1,0],[5,-1]] = [ [ -1, 0 ], [ 0, -1 ] ]` | agrees |
| grp.linear.false-sl2-always-perfect | `W1` | `r [ [ 0*Z(2), Z(2)^0 ], [ Z(2)^0, Z(2)^0 ] ] r^2 [ [ Z(2)^0, Z(2)^0 ], [ Z(2)^0, 0*Z(2) ] ] r^3=I true [x,y]=r^2 true \|SL2(2)'\| index 2` | agrees |
| grp.linear.false-sl2-always-perfect | `W2` | `i^2=j^2=-I true ji=-ij true k [ [ Z(3), Z(3)^0 ], [ Z(3)^0, Z(3)^0 ] ] \|Q\| 8 trace0 det1 count 6 Q = {+-I} u trace0 true [E12(1),E21(1)] = i true E12(1) i E12(1)^-1 = j true SL2(3)'=Q true index 3` | agrees |
| grp.linear.false-transvections-conjugate-in-sl2 | as printed | `E12(1)~E12(-1) in SL2(F3) false \|C(E12(1))\| 6 class size 4 #transv 8` | agrees |
| grp.linear.false-product-of-transvections-is-a-transvection | as printed | `F2 r order 3 transv false; over Z product [ [ 2, 1 ], [ 1, 1 ] ] trace 3 charpoly a^2-3*a+1` | agrees |
| grp.linear.false-unipotent-is-a-transvection | as printed | `J order 4 (J-I)^2 [ [ 0*Z(2), 0*Z(2), Z(2)^0 ], [ 0*Z(2), 0*Z(2), 0*Z(2) ], [ 0*Z(2), 0*Z(2), 0*Z(2) ] ] (J-I)^3=0 true fixed space dim 1 transv false; g order 3 charpoly [ x_1+Z(2)^0, x_1^2+x_1+Z(2)^0 ] det Z(2)^0 (g-I) nilpotent false` | agrees |
| grp.linear.false-two-transvections-generate-sl2 | as printed | `\|<E12(1),E21(1)>\| in SL2(F4) 6 of 60 E12(w) in it false` | agrees |
| grp.linear.false-derived-subgroup-of-gl2-f2 | as printed | `\|GL2(2)'\| 3; GL'=SL sweep n=2..4,q<=9 failures: [ [ 2, 2 ] ]; GL2(3)'=SL2(3) true` | agrees |
| grp.linear.false-transvections-generate-gl | as printed | `det diag(2,1) in F3 Z(3); <transvections of GL2(3)> = SL2(3) true` | agrees |
| grp.linear.transvections-conjugate | as printed | `SL-classes of transvections [n,q] sizes: [ [ [ 2, 3 ], [ 4, 4 ] ], [ [ 2, 5 ], [ 12, 12 ] ], [ [ 2, 7 ], [ 24, 24 ] ], [ [ 2, 9 ], [ 40, 40 ] ], [ [ 2, 4 ], [ 15 ] ], [ [ 2, 8 ], [ 63 ] ], [ [ 3, 2 ], [ 21 ] ], [ [ 3, 3 ], [ 104 ] ], [ [ 3, 4 ], [ 315 ] ], ...` | agrees |
| grp.linear.conjugacy-of-transvections | `(2)` | `E12(c)~E12(c') iff c'/c square, q=3..11: [ true, true, true, true, true, true, true ]` | agrees |
| grp.linear.sl2-over-the-integers | `(2)` | `[m, \|<E12(1),E21(1)> mod m\|, m^3 prod(1-1/p^2), \|SL2(Z/m)\| by count]: [ [ 2, 6, 6, 6 ], [ 3, 24, 24, 24 ], [ 4, 48, 48, 48 ], [ 5, 120, 120, 120 ], [ 6, 144, 144, 144 ], [ 7, 336, 336, 336 ], [ 8, 384, 384, 384 ], [ 9, 648, 648, 648 ], [ 10, 720, 720, 720 ]...` | agrees |
| x.grp.linear.transvections.01 | as printed | `(a) det Z(7)^0 A = E12(6)E21(5)E12(1) true E21(2)E12(1)A=E12(1) true; (b) [[4,7],[1,2]] = E12(3)E21(1)E12(1) true E21(-1)E12(1)E12(-4)A = E12(1) true` | agrees |
| x.grp.linear.transvections.02 | as printed | `(a) sweep q<=9 g in SL2, g<>I, (g-I)^2=0 => transv: true (b) E12(1)E21(1) transv over F_q q<=9: [ false, false, false, false, false, false, false ] (c) -I among products of <=2 transvections in SL2(3): false, of 3: true (d) not CAS` | agrees |
| x.grp.linear.transvections.03 | as printed | `(a) [ 15, 24, 104, 105 ] (b) \|C_SL2(q)(E12(1))\| q=2..9 [q,size]: [ [ 2, 2 ], [ 3, 6 ], [ 4, 4 ], [ 5, 10 ], [ 7, 14 ], [ 8, 8 ], [ 9, 18 ] ] (c) class sizes: [ 3, 4, 15, 12, 24, 63, 40 ]` | agrees |
| x.grp.linear.transvections.04 | as printed | `sweep q<=9, g in SL2(q)\{I}: transv iff tr=2: true; X witness: det diag(2,1/2)=1 trace 5/2; Y witness: E12(1)-I nonzero, square 0 truetrue` | agrees |
| x.grp.linear.transvections.05 | as printed | `E12(1)E21(-1)E12(1) over Q = [ [ 0, 1 ], [ -1, 0 ] ] (Omega, not swap); det swap -1; repaired steps sweep q in {3,5,7}: all A in SL2 with a<>0: E21(-c/a)A rows (a,b),(0,1/a), then *E12(-b/a) = diag(a,1/a): true` | agrees |
| x.grp.linear.transvections.07 | as printed | `[q, #SL-classes of transvections, E12(1)~E12(-1)]: [ [ 7, 2, false ], [ 8, 1, true ], [ 13, 2, true ] ]; squares in F7* [ 1, 2, 4 ] 5^2 mod 13 12` | agrees |
| x.grp.linear.transvections.08 | as printed | `adjacent E_{i,i+1}(a),E_{i+1,i}(a) generate SL; U and lower U generate SL [n,q,..]: [ [ 2, 2, true, true ], [ 2, 3, true, true ], [ 2, 4, true, true ], [ 2, 5, true, true ], [ 3, 2, true, true ], [ 3, 3, true, true ], [ 3, 4, true, true ], [ 3, 5, true, tru...` | agrees |
| x.grp.linear.transvections.09 | as printed | `(a) <E12(1),E21(1)> = SL2(p) p<=13: [ true, true, true, true, true, true ] (b) orders in SL2(4), SL2(9): [ [ 6, 60 ], [ 24, 720 ] ] index formula p(p^2+1) for p=2,3: [ 10, 30 ]` | agrees |
| x.grp.linear.transvections.11 | as printed | `(a) #NHom(GL2(7),C4), (GL2(4),C6), (GL2(3),C6), (GL2(2),C4): [ 2, 3, 2, 2 ] (b) # SL<=H<=GL for GL2(7), GL3(2): [ 4, 1 ]` | agrees |
| x.grp.linear.transvections.12 | as printed | `GL2(F2) has a nontrivial hom to C2: true; GL_n(q)/GL' cyclic of order q-1 except (2,2), n<=3,q<=7: [ [ 2, 2 ] ]` | agrees |
| x.grp.linear.transvections.13 | as printed | `(c) normal closure of E12(1) in SL2(q) is SL2(q), q<=11: [ true, true, true, true, true, true, true, true ]; (b) n=3: [ true, true, true ]; Omega E12(b) Omega^-1 = E21(-b) q=5: true` | agrees |
| x.grp.linear.transvections.14 | as printed | `P e1=e2: true \|<E12(1),P>\| 168 P E12 P^-1 = E23 true P E23 P^-1 = E31 true commutators [E12,E23]=E13 true [E23,E31]=E21 true [E31,E12]=E32 true; (b) max \|<s,t>\| over involutions 8 (one class of involutions: 1) max element order in GL3(2) 7` | agrees |
| x.grp.linear.transvections.15 | as printed | `[q, #Sylow p, q+1, transv per Sylow, elements of order p = transvections]: [ [ 2, 3, 3, [ 1 ], true ], [ 3, 4, 4, [ 2 ], true ], [ 4, 5, 5, [ 3 ], true ], [ 5, 6, 6, [ 4 ], true ], [ 7, 8, 8, [ 6 ], true ], [ 8, 9, 9, [ 7 ], true ], [ 9, 10, 10, [ 8 ], true...` | agrees |
| x.grp.linear.transvections.16 | as printed | `(a) E21(4)E12(3)E21(2)E12(1) over Z [ [ 7, 10 ], [ 30, 43 ] ] det 1 mod 5 [ [ 2, 0 ], [ 0, 3 ] ]; [[2,5],[5,13]] det 1 mod 5 [ [ 2, 0 ], [ 0, 3 ] ] (b) 2 mod 5 in {1,4}: false` | agrees |
| x.grp.linear.transvections.17 | as printed | `(a,b) ell [q, counts, conjecture holds]: [ [ 2, [ [ 0, 1 ], [ 1, 3 ], [ 2, 2 ] ], true ], [ 3, [ [ 0, 1 ], [ 1, 8 ], [ 2, 14 ], [ 3, 1 ] ], true ], [ 4, [ [ 0, 1 ], [ 1, 15 ], [ 2, 44 ] ], true ], [ 5, [ [ 0, 1 ], [ 1, 24 ], [ 2, 94 ], [ 3, 1 ] ], true ], [...` | agrees |
| x.grp.linear.transvections.17 | as printed | `(c) ell_e [q, counts, conjecture holds, formula 0,1,2,4]: [ [ 2, [ [ 0, 1 ], [ 1, 2 ], [ 2, 2 ], [ 3, 1 ] ], true, [ 1, 2, 2, 0 ] ], [ 3, [ [ 0, 1 ], [ 1, 4 ], [ 2, 8 ], [ 3, 10 ], [ 4, 1 ] ], true, [ 1, 4, 8, 1 ] ], [ 4, [ [ 0, 1 ], [ 1, 6 ], [ 2, 18 ], [ ...` | agrees |
| x.grp.linear.transvections.17 | as printed | `ell_e=4 elements SL2(5): [ [ [ Z(5), 0*Z(5) ], [ 0*Z(5), Z(5)^3 ] ], [ [ Z(5)^2, 0*Z(5) ], [ 0*Z(5), Z(5)^2 ] ], [ [ Z(5)^3, 0*Z(5) ], [ 0*Z(5), Z(5) ] ] ]` | agrees |
| grp.linear.transvection-properties | `/ transvections-generate` | `[[n,q], {I+uf} = (b) set, {I+uf} = (c) set, each transvection from exactly q-1 pairs (u,f), det 1 and order p, (I+uf)(I+uf') = I+u(f+f'), E_ij(c) generate SL, transvections generate SL]: [ [ [ 2, 2 ], true, true, true, true, true, true, true ], [ [ 2, 3 ], ...` | agrees |
| grp.linear.row-reduction-in-gl | as printed | `GL_n(q) = <E_ij(c), diag(1,..,1,d)>, (n,q) = (2,3),(2,5),(3,3),(2,4): [ true, true, true, true ]` | agrees |
| grp.linear.eg-row-swap-not-a-product-of-transvections | as printed | `det diag(-1,1), det swap over F3: [ Z(3), Z(3) ]; char 2 swap = Omega: true` | agrees |
| x.grp.linear.transvections.10 | as printed | `exists a in F* with a^2<>1 exactly when \|F\|>3, q<=9: [ [ 2, false ], [ 3, false ], [ 4, true ], [ 5, true ], [ 7, true ], [ 8, true ], [ 9, true ] ]; [D,E12(x)] = E12((a^2-1)x) and [D,E21(x)] = E21((a^-2-1)x), q=5,7: true` | agrees |

### Discrepancies

None found.

## 05-unitriangular-and-heisenberg.md

Checked: 34 claims in 36 units. Not examined: 13 units (1 definition, 1 example, 11 proof). No discrepancy found in 34 claims.

Units without a check: `grp.linear.unipotent-matrix`, `grp.linear.superdiagonal-filtration.proof-multiply-levels`, `grp.linear.heisenberg-group.proof-multiply-triples`, `grp.linear.unitriangular-group.proof-powers-of-the-strictly-upper-triangular-matrices`, `grp.linear.unitriangular-group.proof-stabilise-the-standard-flag`, `grp.linear.heisenberg-over-prime-fields.proof-power-formula-by-induction`, `grp.linear.heisenberg-over-prime-fields.proof-split-off-a-central-commutator`, `grp.linear.orders-of-unipotent-matrices.proof-binomial-theorem-in-characteristic-p`, `grp.linear.p-subgroups-fix-a-vector.proof-fixed-point-congruence-on-a-finite-invariant-subspace`, `grp.linear.p-subgroups-fix-a-vector.proof-conjugate-into-a-sylow-subgroup`, `grp.linear.triangular-group-solvable.proof-diagonal-commutators-and-levels`, `grp.linear.heisenberg-over-the-integers.proof-normal-form-in-the-presented-group`, `grp.linear.eg-unitriangular-over-q`.

Values that read as failures but agree with the lesson: `triangular-group-solvable` prints `B'=U` false for $q = 2$, the exception stated in part 3 of the theorem; on `x.grp.linear.unitriangular-and-heisenberg.11` the formula $p^3(p-1)^2(p+1)$ gives 24 at $p = 2$ while GAP gives 8, and the lesson states that formula for odd $p$ only, with $|\mathrm{Aut}(H(\mathbb{F}_2))| = 8$ in part (d). `x.grp.linear.unitriangular-and-heisenberg.08` (find-flaw) is checked on the `.09` line: its witness $N = e_{12} + e_{23}$ over $\mathbb{F}_2$ has $N^2 = e_{13}$ and $I + N$ has order 4. Not CAS-checkable: `eg-unitriangular-over-q` (over $\mathbb{Q}$). `x.grp.linear.unitriangular-and-heisenberg.09` is an order-lines exercise; only its rejected line H (an explicit $4 \times 4$ computation) was checked.

| Unit | Claim (as labelled in the output) | GAP | Verdict |
|---|---|---|---|
| grp.linear.pair-heisenberg-over-f2-and-f3 | as printed | `U3(F2) orders [ [ 1, 1 ], [ 2, 5 ], [ 4, 2 ] ] E12E23 [ Z(2)^0, Z(2)^0, Z(2)^0 ] E23E12 [ Z(2)^0, Z(2)^0, 0*Z(2) ]; U3(F3) orders [ [ 1, 1 ], [ 3, 26 ] ]; predictions: U3(F5) orders [ [ 1, 1 ], [ 5, 124 ] ] U4(F3) orders [ [ 1, 1 ], [ 3, 512 ], [ 9, 216 ] ]...` | agrees |
| grp.linear.superdiagonal-filtration | `sweep n=2..4,q=2..4 [order formula, normal in B] failures` | `[  ] of 27` | agrees |
| grp.linear.unitriangular-group | `sweep [n,q] [gamma_k=U_nk, Z_k=U_{n,n-k}, U'=U_n2 & class n-1, [U_i,U_j]=U_{i+j}]` | `[ [ [ 2, 2 ], true, true, true, true ], [ [ 3, 2 ], true, true, true, true ], [ [ 4, 2 ], true, true, true, true ], [ [ 5, 2 ], true, true, true, true ], [ [ 2, 3 ], true, true, true, true ], [ [ 3, 3 ], true, true, true, true ], [ [ 4, 3 ], true, true, tru...` | agrees |
| grp.linear.heisenberg-group | `/ heisenberg-over-prime-fields (1)` | `product, inverse, commutator, power formula over Z/4, Z/6, Z (entries -2..2): [ [ 4, true ], [ 6, true ], [ 0, true ] ]; Z(H)=H' over Z/4, Z/6: [ true, true ]` | agrees |
| grp.linear.heisenberg-over-prime-fields | as printed | `p=2,3,5,7 [\|H\|,\|Z\|,abelian,exponent]: [ [ 8, 2, false, 4 ], [ 27, 3, false, 3 ], [ 125, 5, false, 5 ], [ 343, 7, false, 7 ] ]; H(F2) ~ D4: true` | agrees |
| grp.linear.eg-heisenberg-over-f2-is-d4 | as printed | `points order 00,01,10,11; r=(1,1,0) acts as (1,2,3,4) (expect (1,2,3,4)); s=(1,0,0) (2,4) (expect (2,4)); r^2 = [ 0*Z(2), 0*Z(2), Z(2)^0 ] acts (1,3)(2,4); r^3 = [ Z(2)^0, Z(2)^0, Z(2)^0 ]; (1,0,1) (1,3) (0,1,0) (1,2)(3,4) (0,1,1) (1,4)(2,3); faithful & ima...` | agrees |
| grp.linear.eg-heisenberg-over-f3 | as printed | `(1,0,0)(0,1,0) [ Z(3)^0, Z(3)^0, Z(3)^0 ] reversed [ Z(3)^0, Z(3)^0, 0*Z(3) ]; subgroups of order 9: 4 all contain Z, are C3xC3: true; groups of order 27 with exponent 3 non-abelian: [ 3 ] IdGroup H(F3) [ 27, 3 ]` | agrees |
| grp.linear.eg-u4-over-f2 | as printed | `\|U4\|,\|U42\|,\|U43\| [ 64, 8, 2 ] LCS orders [ 64, 8, 2, 1 ] UCS orders [ 64, 8, 2, 1 ] derived series [ 64, 8, 1 ] U42 ~ C2^3 true exponent 4 order stats [ [ 1, 1 ], [ 2, 27 ], [ 4, 36 ] ]` | agrees |
| grp.linear.eg-orders-of-jordan-blocks | as printed | `J3/F2 order 4 J3^2 = I+e13 true; J5/F3 order 9 J5^3 - I = e14+e25 true N^5 = 0 true` | agrees |
| grp.linear.eg-heisenberg-over-z | `/ heisenberg-over-the-integers` | `xy [ 1, 1, 1 ] yx [ 1, 1, 0 ] [x,y]=z true [x^m,y^k] = z^(mk) for \|m\|,\|k\|<=4 true; x^a y^b z^c = (a,b,c+ab) for \|a\|,\|b\|,\|c\|<=3: true; [x,[x,y]]=[y,[x,y]]=I true` | agrees |
| grp.linear.triangular-group-solvable | `sweep [[n,q], U^(d)=U_{n,2^d}, derived length formula, B'=U, dl(B)]` | `[ [ [ 2, 2 ], true, true, false, 1 ], [ [ 3, 2 ], true, true, false, 2 ], [ [ 4, 2 ], true, true, false, 2 ], [ [ 2, 3 ], true, true, true, 2 ], [ [ 3, 3 ], true, true, true, 3 ], [ [ 4, 3 ], true, true, true, 3 ], [ [ 2, 4 ], true, true, true, 2 ], [ [ 3, ...` | agrees |
| grp.linear.p-subgroups-fix-a-vector | as printed | `Sylow p of GL_n(q) [[n,q], fixes a vector (column action on transposed ok), conjugate to U]: [ [ [ 2, 2 ], true, true ], [ [ 2, 3 ], true, true ], [ [ 3, 2 ], true, true ], [ [ 2, 4 ], true, true ], [ [ 3, 3 ], true, true ], [ [ 2, 5 ], true, true ], [ [ 4,...` | agrees |
| grp.linear.false-heisenberg-over-f2-is-q8 | as printed | `involutions H(F2) 5 Q8 1; squares (a,b,c)^2 = (0,0,ab): true` | agrees |
| grp.linear.false-heisenberg-is-the-only-non-abelian-group-of-order-p-cubed | as printed | `p=3 \|M\| 27 (27 maps) abelian false max order 9 IdGroup [ 27, 4 ]; (1+p)x then x+1 vs other order: [ 5, 8 ] at x=1 (expect (1+p)x+1 = 5, (1+p)x+(1+p) = 8); p=5: \|M\|, max order [ 125, 25 ]` | agrees |
| grp.linear.false-unipotent-matrices-have-finite-order | as printed | `E12(1)^k = E12(k) over Q for k<=20: true charpoly a^2-2*a+1` | agrees |
| grp.linear.false-nilpotent-linear-groups-are-triangularisable | as printed | `W1 g^3=I true g^2 [ [ Z(2)^0, Z(2)^0 ], [ Z(2)^0, 0*Z(2) ] ] eigenvectors over F2 [  ] charpoly roots in F4 [ Z(2^2), Z(2^2)^2 ]; W2: i0^4=I true i0^2=j0^2=-I true j0 i0 j0^-1 = i0^-1 true \|Q\| 8 #order2 1 IdGroup [ 8, 4 ] common eigenvector among small vect...` | agrees |
| grp.linear.false-derived-subgroup-of-triangular-always-unitriangular | as printed | `B3(F2)=U3(F2) true \|B3(F2)'\| 2 = centre true \|B2(F2)\| 2 B_n(F2)'=U_n? n=2..4 [ false, false, false ]` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.01 | as printed | `(a) xy [ 0, 2, 4 ] yx [ 0, 2, 2 ] x^-1 [ 4, 3, 4 ] [x,y] [ 0, 0, 2 ] xyx^-1 [ 4, 0, 3 ] x^3 [ 3, 1, 0 ] ord 5; (b) over Z x^-1 [ -1, -2, -1 ] [x,y] [ 0, 0, -8 ]; (c) (1,2,0)^2 [ 2, 1, 2 ] ^3 [ 0, 0, 0 ]` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.02 | as printed | `(a) \|U3(Z/4)\| 64 orders [ [ 1, 1 ], [ 2, 7 ], [ 4, 40 ], [ 8, 16 ] ] (b) U4(F2) [ [ 1, 1 ], [ 2, 27 ], [ 4, 36 ] ]` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.03 | as printed | `(a) U_n normal in GL? (b) p-power-order elements of B = U [[n,q],(a),(b)]: [ [ [ 2, 2 ], false, true ], [ [ 2, 3 ], false, true ], [ [ 3, 2 ], false, true ], [ [ 3, 3 ], false, true ], [ [ 2, 4 ], false, true ], [ [ 4, 2 ], false, true ], [ [ 3, 4 ], false,...` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.04 | as printed | `(a) [q, max abelian order, # of that order, q+1]: [ [ 2, 4, 3, 3 ], [ 3, 9, 4, 4 ], [ 4, 16, 5, 5 ], [ 5, 25, 6, 6 ] ]; (b) block subgroup [q, order, abelian]: [ [ 2, 16, true, true ], [ 3, 81, true, true ], [ 4, 256, true, true ] ]` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.05 | as printed | `derived series orders B2(q) q=3,4,5 [ [ 12, 3, 1 ], [ 36, 4, 1 ], [ 80, 5, 1 ] ] B3(q) q=3,4,5 [ [ 216, 27, 3, 1 ], [ 1728, 64, 4, 1 ], [ 8000, 125, 5, 1 ] ] B3(2) [ 8, 2, 1 ]; formulas q=3: [ 12, 3, 1 ][ 216, 27, 3, 1 ]` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.06 | as printed | `[q, #classes, q^2+q-1, sizes]: [ [ 2, 5, 5, [ [ 1, 2 ], [ 2, 3 ] ] ], [ 3, 11, 11, [ [ 1, 3 ], [ 3, 8 ] ] ], [ 4, 19, 19, [ [ 1, 4 ], [ 4, 15 ] ] ], [ 5, 29, 29, [ [ 1, 5 ], [ 5, 24 ] ] ], [ 7, 55, 55, [ [ 1, 7 ], [ 7, 48 ] ] ] ]` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.07 | as printed | `i,j as given generate [ 8, 4 ] (Q8 = [8,4]); i^2=j^2=I+e14 true ij [ [ Z(2)^0, Z(2)^0, Z(2)^0, Z(2)^0 ], [ 0*Z(2), Z(2)^0, 0*Z(2), Z(2)^0 ], [ 0*Z(2), 0*Z(2), Z(2)^0, 0*Z(2) ], [ 0*Z(2), 0*Z(2), 0*Z(2), Z(2)^0 ] ]; U3(F2) has no Q8: [ 8, 3 ]; U3(F2) has C4 ...` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.10 | `(in H(Z/m^3))` | `[m, \|K\|, \|K desc\|, K = desc, [L:K], yXy^-1=(m,0,-m), [X,Y]=(0,0,m^2)]: [ [ 2, 32, 32, true, 2, true, true ], [ 3, 243, 243, true, 3, true, true ], [ 4, 1024, 1024, true, 4, true, true ], [ 5, 3125, 3125, true, 5, true, true ] ]` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.11 | as printed | `\|Aut H(F_p)\| p=2,3,5: [ 8, 432, 12000 ] formula p^3(p-1)^2(p+1) [ 24, 432, 12000 ]; \|Inn\| [ 4, 9, 25 ]` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.12 | as printed | `[[n,p], #order p, \|U\|, #g^p=1]: [ [ [ 3, 2 ], 5, 8, 6 ], [ [ 3, 3 ], 26, 27, 27 ], [ [ 3, 5 ], 124, 125, 125 ], [ [ 4, 2 ], 27, 64, 28 ], [ [ 4, 3 ], 512, 729, 513 ], [ [ 4, 5 ], 15624, 15625, 15625 ] ]; conj2 counts: U3(F2) order4 2 formula 2 U4(F3) order ...` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.13 | as printed | `commute iff ab'=a'b, q<=5: true` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.14 | as printed | `(c) column vectors fixed by U_n(F_q) = <e1>: [ [ [ Z(2)^0, 0*Z(2) ] ], [ [ Z(2)^0, 0*Z(2), 0*Z(2) ] ], [ [ Z(3)^0, 0*Z(3), 0*Z(3) ] ], [ [ Z(2)^0, 0*Z(2), 0*Z(2), 0*Z(2) ] ], [ [ Z(3)^0, 0*Z(3), 0*Z(3), 0*Z(3) ] ] ]` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.15 | as printed | `(a) U3(F_p) vs C_p^3 order stats p=3,5,7: [ true, true, true ] (b) subgroups of order p^2 contain Z and normal p=2,3,5: [ true, true, true ] (c) max element order H(F_p) p=2,3,5: [ 4, 3, 5 ]` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.16 | as printed | `(a) J4,J5,J9 over F2: [ 4, 8, 16 ] J4,J10 over F3: [ 9, 27 ]; (b) exponent U_n(F_p): p=2 n=2..5 [ 2, 4, 4, 8 ] p=3 n=2..4 [ 3, 3, 9 ]; J_n order = least p^e >= n, n<=30, p=2,3,5: true` | agrees |
| grp.linear.false-unitriangular-has-exponent-p | as printed | `(1,1,0) in U3(F2) order 4; J4 over F3 order 9; exponent of U_n(F_p) = p exactly when n<=p, p=2,3, n<=4: [ [ true, false, false ], [ true, true, false ] ]` | agrees |
| grp.linear.orders-of-unipotent-matrices | as printed | `unipotent g in GL3(F2), GL3(F3), GL2(F5): order = least p^m with (g-I)^(p^m)=0 and g^(p^k) = I+(g-I)^(p^k): [ true, true, true ]; unipotent iff charpoly (t-1)^n, GL3(F2): true` | agrees |
| x.grp.linear.unitriangular-and-heisenberg.09 | `(line H witness)` | `n=4 over Z, x=E12(1), y=E23(1)E34(1): B = y-I [ [ 0, 0, 0, 0 ], [ 0, 0, 1, 1 ], [ 0, 0, 0, 1 ], [ 0, 0, 0, 0 ] ] AB-BA [ [ 0, 0, 1, 1 ], [ 0, 0, 0, 0 ], [ 0, 0, 0, 0 ], [ 0, 0, 0, 0 ] ] [x,y] = E13(1): true; x.08 witness N=e12+e23 over F2: N^2=e13 true orde...` | agrees |

### Discrepancies

None found.

## 06-projective-line.md

Checked: 31 claims in 30 units. Not examined: 15 units (1 definition, 4 exercise, 10 proof). No discrepancy found in 31 claims.

Units without a check: `grp.linear.projective-line-action`, `grp.linear.projective-line-action.proof-lines-in-coordinates`, `grp.linear.pgl2-sharply-three-transitive.proof-send-three-points-to-zero-one-infinity`, `grp.linear.pgl2-sharply-three-transitive.proof-rescale-a-basis-to-hit-the-third-line`, `grp.linear.stabilisers-on-the-line.proof-solve-for-the-entries`, `grp.linear.stabilisers-on-the-line.proof-count-and-compare`, `grp.linear.psl2-two-transitive.proof-determinant-of-the-normalising-map`, `grp.linear.psl2-two-transitive.proof-translations-and-an-inversion`, `grp.linear.cross-ratio.proof-normalise-three-of-the-four-points`, `grp.linear.fixed-points-of-mobius-maps.proof-fixed-points-are-eigenlines`, `grp.linear.fixed-points-of-mobius-maps.proof-fixed-points-are-roots-of-a-quadratic`, `x.grp.linear.projective-line.03`, `x.grp.linear.projective-line.04`, `x.grp.linear.projective-line.13`, `x.grp.linear.projective-line.14`.

Not examined: `x.grp.linear.projective-line.03` (fill-step: an algebraic step), `.04` (prove), `.13` (find-flaw: a symbolic step about $\langle \delta^{-1}u_1 + u_2\rangle$), `.14` (order-lines). `eg-real-mobius-maps` is about $\mathbb{R}$; only the field identity it rests on was checked, over $\mathbb{F}_7$.

| Unit | Claim (as labelled in the output) | GAP | Verdict |
|---|---|---|---|
| grp.linear.pair-four-points-and-five-points | as printed | `F3 z+1 [ [ 0, 1, 2 ] ] 2z [ [ 1, 2 ] ] 1-z [ [ 0, 1 ] ]; \|PGL2(3)\| on 4 points 24 = S4 true; F4 \|PGL2(4)\| 60 transpositions in it 0 z+1 sends w to true; ordered triples 24, 60: [ 24, 60 ]` | agrees |
| grp.linear.pgl2-sharply-three-transitive | `sweep [q, order, trivial triple-stabiliser, transitive on triples]` | `[ [ 2, true, true, true ], [ 3, true, true, true ], [ 4, true, true, true ], [ 5, true, true, true ], [ 7, true, true, true ], [ 8, true, true, true ], [ 9, true, true, true ], [ 11, true, true, true ] ]` | agrees |
| grp.linear.pgl2-sharply-three-transitive | `(2)` | `formula sends (z1,z2,z3) to (inf,0,1), all triples over F7, F4, F9: [ true, true, true ]` | agrees |
| grp.linear.stabilisers-on-the-line | `[q, \|G_inf\|=q(q-1), \|G_inf,0\|=q-1, cyclic, G_inf = affine maps]` | `[ [ 3, true, true, true, true ], [ 4, true, true, true, true ], [ 5, true, true, true, true ], [ 7, true, true, true, true ], [ 8, true, true, true, true ] ]` | agrees |
| grp.linear.psl2-two-transitive | `[q, 2-transitive, orbit sizes on triples, delta criterion]` | `[ [ 3, true, [ 12, 12 ], true ], [ 4, true, [ 60 ], true ], [ 5, true, [ 60, 60 ], true ], [ 7, true, [ 168, 168 ], true ], [ 8, true, [ 504 ], true ], [ 9, true, [ 360, 360 ], true ], [ 11, true, [ 660, 660 ], true ] ]` | agrees |
| grp.linear.cross-ratio | `[q, #orbits on quadruples, q-2, cr constant on orbits, distinct across, 4-transitive]` | `[ [ 3, 1, 1, true, true, true ], [ 4, 2, 2, true, true, false ], [ 5, 3, 3, true, true, false ], [ 7, 5, 5, true, true, false ], [ 8, 6, 6, true, true, false ], [ 9, 7, 7, true, true, false ] ]; affine formula = definition over F7: true` | agrees |
| grp.linear.fixed-points-of-mobius-maps | `sweep [q, #non-scalar A violating (<=2 fixed points, #fixed = #distinct roots, Delta rule)]` | `[ [ 2, 0 ], [ 3, 0 ], [ 4, 0 ], [ 5, 0 ], [ 7, 0 ], [ 8, 0 ], [ 9, 0 ], [ 11, 0 ] ]` | agrees |
| grp.linear.eg-lines-over-f2-and-f3 | as printed | `F2 z+1 [ [ 0, 1 ] ] 1/z [ [ 0, "inf" ] ] z/(z+1) [ [ 1, "inf" ] ] 1/(z+1) [ [ 0, 1, "inf" ] ] (z+1)/z [ [ 0, "inf", 1 ] ]; F3: counts by #fixed points [ [ 0, 9 ], [ 1, 8 ], [ 2, 6 ], [ 4, 1 ] ] 2/z [ [ 0, "inf" ], [ 1, 2 ] ] (z+1)/(2z+1) [ [ 0, 1, "inf", 2 ...` | agrees |
| grp.linear.eg-cycle-types-on-p1-f5 | as printed | `[map, Delta, cycles, order]: [ [ 0, [ [ 0, 1, 2, 3, 4 ] ], 5 ], [ 1, [ [ 1, 2, 4, 3 ] ], 4 ], [ 1, [ [ 0, "inf" ], [ 1, 4 ] ], 2 ], [ 0, [ [ 0, 1, 3, 4, "inf" ] ], 5 ] ]` | agrees |
| grp.linear.eg-six-values-of-the-cross-ratio | as printed | `(1,2,3) puts z3,z1,z2 first: true; table rows hold on whole coset {v*sigma : v in V4} (lesson sigma o v): [ true, true, true, true, true, true ]; f_{sigma tau} = f_sigma o f_tau (lesson sigma tau = GAP tau*sigma): true` | agrees |
| grp.linear.eg-squaring-is-not-mobius | as printed | `F4 squaring [ [ Z(2^2), Z(2^2)^2 ] ] in PGL2(4): false; F5 squares of 1,4: [ 1, 1 ]; real cube fixes 0,1,-1: [ 0, 1, -1 ]` | agrees |
| grp.linear.false-psl2-three-transitive | as printed | `\|PSL2(3)\| 12 only g with (0,1,inf)->(0,2,inf) in PGL2(3): 1 det diag(2,1) square? false; \|PSL2(q)\| = half of triples q odd: [ true, true, true, true ]` | agrees |
| grp.linear.false-pgl2-four-transitive | as printed | `cr(inf,0,1,w) = w true cr(inf,0,1,w^2) = w^2 true 120 quadruples vs 60 ` | agrees |
| grp.linear.false-every-mobius-map-has-a-fixed-point | as printed | `F2 1/(z+1) [ [ 0, 1, "inf" ] ] charpoly roots in F2 [  ]` | agrees |
| grp.linear.false-fixing-a-point-means-diagonalisable | as printed | `z+1 fixes only inf over F5: [ infinity ]; nu*[[1,1],[0,1]] not diagonalisable (min poly degree 2) over F5: true` | agrees |
| grp.linear.false-three-fixed-lines-means-identity-matrix | as printed | `-I in GL2(3) fixes all points true; matrices of GL2(q) fixing 0,1,inf = scalars, q=3,4,5: [ true, true, true ]` | agrees |
| x.grp.linear.projective-line.01 | as printed | `(a) images [ "inf", 3, 2, 0, 4, 1 ] cycles [ [ 0, "inf", 1, 3 ] ] order 4 (b) images [ 1, "inf", 6, 3, 2, 5, 4, 0 ] cycles [ [ 0, 1, "inf" ], [ 2, 6, 4 ] ] order 3` | agrees |
| x.grp.linear.projective-line.02 | as printed | `(a) (0z+5)/(z+5) on 0,1,2: [ 1, 2, "inf" ] (0,1,3,1): [ 1, 2, "inf" ] (b) (1+z)/(1-z) on -1,0,1,3: [ 0, 1, -2 ] and 1 -> inf (denominator 0)` | agrees |
| x.grp.linear.projective-line.05 | as printed | `(a) 2 square in F5 false in F7 true; det-1 matrices acting as 2z over F7: [ [ [ 4, 0 ], [ 0, 2 ] ], [ [ 3, 0 ], [ 0, 5 ] ] ] (b) PSL orbits on triples q=4,5,7: [ [ 60 ], [ 60, 60 ], [ 168, 168 ] ]` | agrees |
| x.grp.linear.projective-line.06 | as printed | `(a) \|G_inf\| 42 (b) \|G_0,inf\| 6 cyclic true generated by 3z true by 5z true (c) \|set-stab\| 12 ~ D6 true srs^-1 = r^-1 true = <r,s> true` | agrees |
| x.grp.linear.projective-line.07 | as printed | `(a) -1/z over F7 fixed points [  ] (b) [[0,1],[-1,1]]^3 over Q = [ [ -1, 0 ], [ 0, -1 ] ] (c) over F5: cycles [ [ 0, 1, "inf" ], [ 2, 4, 3 ] ] order 3; elements of order 3 in PGL2(5) with a fixed point: 0` | agrees |
| x.grp.linear.projective-line.08 | as printed | `[q, (a) order-p elements fix exactly 1 point, (b) orders>1 dividing q+1 that occur with a fixed point]: [ [ 2, true, [  ] ], [ 3, true, [ 2 ] ], [ 4, true, [  ] ], [ 5, true, [ 2 ] ], [ 7, true, [ 2 ] ], [ 8, true, [  ] ], [ 9, true, [ 2 ] ], [ 11, true, [ ...` | agrees |
| x.grp.linear.projective-line.09 | as printed | `[q, #by fixed points, formula (2,1,0), avg, avg sq]: [ [ 2, [ [ 0, 2 ], [ 1, 3 ], [ 3, 1 ] ], [ 0, 3, 2 ], 1, 2 ], [ 3, [ [ 0, 9 ], [ 1, 8 ], [ 2, 6 ], [ 4, 1 ] ], [ 6, 8, 9 ], 1, 2 ], [ 4, [ [ 0, 24 ], [ 1, 15 ], [ 2, 20 ], [ 5, 1 ] ], [ 20, 15, 24 ], 1, 2...` | agrees |
| x.grp.linear.projective-line.10 | as printed | `[q, #involutions, q^2, by fixed points, formula (2,0), trace-0 criterion]: [ [ 3, 9, 9, [ [ 0, 3 ], [ 2, 6 ] ], [ 6, 3 ], true ], [ 5, 25, 25, [ [ 0, 10 ], [ 2, 15 ] ], [ 15, 10 ], true ], [ 7, 49, 49, [ [ 0, 21 ], [ 2, 28 ] ], [ 28, 21 ], true ], [ 9, 81, ...` | agrees |
| x.grp.linear.projective-line.11 | as printed | `(a) cr(0,1,2,3) in F7 = 6 six values [ 2, 6, 4 ]; (c) set-stabiliser order = 24/#values = predicted (8,12,24,4) for all 4-sets: [ [ 4, true ], [ 5, true ], [ 7, true ], [ 8, true ], [ 9, true ], [ 11, true ], [ 13, true ] ]` | agrees |
| x.grp.linear.projective-line.12 | as printed | `F7, all ordered quadruples: exactly one element swaps z1<->z2, z3<->z4, and it is an involution: true` | agrees |
| x.grp.linear.projective-line.15 | as printed | `[q, PGL all even, PSL all even]: [ [ 2, false, false ], [ 3, false, true ], [ 4, true, true ], [ 5, false, true ], [ 7, false, true ], [ 8, true, true ], [ 9, false, true ], [ 11, false, true ] ]` | agrees |
| x.grp.linear.projective-line.16 | as printed | `(a) PGL2(7) [order, cycle type, count]: [ [ [ 1, [ [ 1, 8 ] ] ], 1 ], [ [ 2, [ [ 1, 2 ], [ 2, 3 ] ] ], 28 ], [ [ 2, [ [ 2, 4 ] ] ], 21 ], [ [ 3, [ [ 1, 2 ], [ 3, 2 ] ] ], 56 ], [ [ 4, [ [ 4, 2 ] ] ], 42 ], [ [ 6, [ [ 1, 2 ], [ 6, 1 ] ] ], 56 ], [ [ 7, [ [ 1...` | agrees |
| x.grp.linear.projective-line.17 | as printed | `[q, {[\|Stab z\|, cyclic]} for z off F_q, fixed-point-free orders divide q+1, #fpf, #distinct stabilisers]: [ [ 2, [ [ 3, true ] ], [ true ], 2, 1 ], [ 3, [ [ 4, true ] ], [ true ], 9, 3 ], [ 4, [ [ 5, true ] ], [ true ], 24, 6 ], [ 5, [ [ 6, true ] ], [ true...` | agrees |
| x.grp.linear.projective-line.18 | as printed | `\|H\| 120 index in S6 6 transitive true 2z odd true \|H cap A6\| 60 = PSL image true` | agrees |
| grp.linear.eg-real-mobius-maps | as printed | `(az+b)/(cz+d) = translate by a/c o dilate by (ad-bc)/c^2 o j o translate by d/c, j = -1/z, as maps on P^1(F7), all A in GL2(7) with c<>0: true` | agrees |

### Discrepancies

None found.

## 13-plane-isometries.md

Checked: 24 claims in 25 units. Not examined: 17 units (1 definition, 5 exercise, 9 proof, 2 theorem). No discrepancy found in 24 claims.

Units without a check: `grp.linear.plane-isometry`, `grp.linear.right-angle-by-distance`, `grp.linear.isometry-determined-by-three-points`, `grp.linear.right-angle-by-distance.proof-expand-the-squared-distance`, `grp.linear.isometry-determined-by-three-points.proof-distances-to-three-points`, `grp.linear.o2-rotations-and-reflections.proof-follow-the-basis-vectors`, `grp.linear.o2-rotations-and-reflections.proof-inner-products-are-preserved`, `grp.linear.rotation-reflection-rules.proof-multiply-the-matrices`, `grp.linear.rotation-reflection-rules.proof-work-in-the-complex-numbers`, `grp.linear.euclidean-group-decomposition.proof-translate-back-to-the-origin`, `grp.linear.translations-normal-in-euclidean-group.proof-conjugation-formula`, `grp.linear.translations-normal-in-euclidean-group.proof-kernel-of-the-linear-part`, `x.grp.linear.plane-isometries.01`, `x.grp.linear.plane-isometries.02`, `x.grp.linear.plane-isometries.06`, `x.grp.linear.plane-isometries.07`, `x.grp.linear.plane-isometries.15`.

Not CAS-checkable: the theorems `right-angle-by-distance` and `isometry-determined-by-three-points` (statements about all of $\mathbb{R}^2$; their witnesses for the false statements are checked), `x.grp.linear.plane-isometries.06` and `.15` (prove), `.01` (find-flaw; its witness $\mathrm{Ref}(0)$ is the line `false-two-points-determine-an-isometry`), `.02` (fill-step: a symbolic identity), `.07` (order-lines). `euclidean-group-decomposition` shares a line with `translations-normal-in-euclidean-group` (the product rule $(t_a s)(t_b r) = t_{a+s(b)} sr$ on the grid). Everything in this lesson is checked on the angle grid $k\pi/24$ and on sampled points only.

| Unit | Claim (as labelled in the output) | GAP | Verdict |
|---|---|---|---|
| grp.linear.pair-quarter-turn-and-mirror-off-the-origin | as printed | `f(0),f(e1),f(e2) [ [ 1, 0 ], [ 1, 1 ], [ 0, 0 ] ] f(1/2,1/2) [ 1/2, 1/2 ] det(I-Rot(pi/2)) 2; g(0),g(e1),g(e2) [ [ 2, 0 ], [ 1, 0 ], [ 2, 1 ] ] g(x)=(2-x1,x2) on grid: true Ref(pi/2) rows [ [ -1, 0 ], [ 0, 1 ] ]` | agrees |
| grp.linear.o2-rotations-and-reflections | as printed | `Rot(k)=Rot(k') iff k-k' = 0 mod 48 (2pi) over 0..95: true; Ref(k)=Ref(k') iff k-k' = 0 mod 24 (pi): true; dets [ 1 ][ -1 ]; orthonormal columns true; Rot(t)^-1 = Rot(-t), Ref^2 = I true` | agrees |
| grp.linear.rotation-reflection-rules | as printed | `R1 true R2 true R3 true (all angles k*pi/24, k=0..47); non-abelian: Rot(12)Ref(0) <> Ref(0)Rot(12) true` | agrees |
| grp.linear.translations-normal-in-euclidean-group | `(1) / euclidean-group-decomposition (product rule)` | `s t_a s^-1 = t_{s(a)} for all 72 grid elements s of O2 and a in {-2..2}^2: true; (t_a s)(t_b r) = t_{a+s(b)} sr: true` | agrees |
| grp.linear.eg-rotation-about-another-point | as printed | `t_c Rot t_-c = t_{c-Rot c} Rot (grid): true; c=(1/2,1/2), pi/2: translation part [ 1, 0 ] equals f true; det(I-Rot)=2-2cos true` | agrees |
| grp.linear.eg-reflection-in-a-line-off-the-origin | as printed | `t_(1,0) Ref(pi/2) t_(-1,0) = t_(2,0) Ref(pi/2) true = g true; c - Ref(phi)c = 2 beta v_phi for c = alpha u + beta v (grid, alpha,beta in {-1,1/2,2}): true` | agrees |
| grp.linear.eg-symmetries-of-the-square-in-o2 | as printed | `grid elements of O2 permuting Q: 8 = Rot(k pi/2), Ref(k pi/4): true group on corners ~ D4 true r^k f = Ref(k pi/4) true; n-gon, n in {3,4,6,8,12}: symmetries in grid = Rot(2pi k/n) u Ref(pi k/n): [ true, true, true, true, true ]` | agrees |
| grp.linear.eg-glide-reflection | as printed | `decomposition, commuting, square t_2w, axis slides by w (sampled phi, beta, lambda): true; phi=0, lambda=1, mu=0: [ [ 1, 0 ], [ 2, -2 ] ]; no fixed point: g(x)-x has u-component lambda (symbolic), not CAS-checked beyond samples` | agrees |
| grp.linear.false-every-isometry-is-linear | as printed | `t_(1,0)(0) = [ 1, 0 ]` | agrees |
| grp.linear.false-two-points-determine-an-isometry | as printed | `Ref(0) fixes 0,e1,2e1 and sends e2 to [ [ 0, 0 ], [ 1, 0 ], [ 2, 0 ], [ 0, -1 ] ]` | agrees |
| grp.linear.false-product-of-reflections-is-a-reflection | as printed | `Ref(0)Ref(pi/4) = [ [ 0, 1 ], [ -1, 0 ] ] = Rot(-pi/2) true` | agrees |
| grp.linear.false-euclidean-group-is-a-direct-product | as printed | `Rot(pi)t_e1 = t_-e1 Rot(pi) true and t_e1 Rot(pi) (0) = [ 1, 0 ]` | agrees |
| grp.linear.false-length-preserving-map-is-orthogonal | as printed | `fold e2,-e2 -> [ [ 0, 1 ], [ 0, 1 ] ]` | agrees |
| x.grp.linear.plane-isometries.03 | as printed | `(a) Ref(p)Rot(t) = Ref(p - t/2), Rot(t)Ref(p) = Ref(p + t/2) (grid, t even multiples): true (b) phi=theta=pi/2: [ true, true, false ] equal for every phi iff theta multiple of pi: true (c) Ref(pi/3)Ref(pi/12) = Rot(pi/2): true` | agrees |
| x.grp.linear.plane-isometries.04 | as printed | `(a) Ref(t+pi/4)Rot(t) = Ref(t/2+pi/4), t = 2j*pi/24: true (b) Rot(t)Ref(t+pi/4) = Ref(t/2+pi/4) holds exactly for t multiple of pi: true witness t=pi/2: Ref(0) e1 [ 1, 0 ] Ref(pi/2) e1 [ -1, 0 ] (c) t=0 vs t=pi/2 products differ true` | agrees |
| x.grp.linear.plane-isometries.05 | as printed | `(a) h = t_a Rot(pi) t_-a, h(0) = 2a for a=(1,2): [ 2, 4 ]` | agrees |
| x.grp.linear.plane-isometries.08 | as printed | `conjugates of Rot(t) by grid O2 = {Rot(t),Rot(-t)}: true; conjugates of Ref(0) by grid O2 = all 24 grid reflections Ref(k pi/24): true; singleton classes: [ 0, 24 ] (k pi/24); D4 reflection classes: 2` | agrees |
| x.grp.linear.plane-isometries.09 | as printed | `elements of the grid O2 commuting with all grid elements: 2 = {I,-I} true` | agrees |
| x.grp.linear.plane-isometries.10 | as printed | `h = t_(0,2) Ref(3pi/4) true h(x) = (-x2, 2-x1) on grid true fixed points: x1=-x2 and x2=2-x1 inconsistent: true h^2 = t_(-2,2) true` | agrees |
| x.grp.linear.plane-isometries.11 | as printed | `(a) refl in x1=1/2 is t_(1,0)Ref(pi/2) true composite (x1=0 first) true other order true` | agrees |
| x.grp.linear.plane-isometries.12 | as printed | `(a) Rot(pi) order 2 det 1 (c) half turn about e1 after half turn about 0 = t_2e1 true; rotation -t about d after t about c = translation by (I-Rot(-t))(d-c), grid t, c=(1,0), d=(0,2): true` | agrees |
| x.grp.linear.plane-isometries.13 | as printed | `(b) r(x)=-x, s(x)=1-x as 2x2 affine: s r = x+1 true` | agrees |
| x.grp.linear.plane-isometries.14 | as printed | `(a) unique fixed point c=(I-Rot)^-1 a and f = rotation about c (grid, 3 vectors a): true; (c) t_a Ref(phi), a = lambda u + mu v: lambda=0 fixes the line beta = mu/2: true` | agrees |
| x.grp.linear.plane-isometries.16 | as printed | `(c) half turns about 0 and e1 compose to t_2e1: true` | agrees |

### Discrepancies

None found.
