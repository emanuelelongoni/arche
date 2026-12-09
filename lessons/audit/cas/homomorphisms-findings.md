# homomorphisms: findings

Cluster: `lessons/groups/homomorphisms/`, lessons 01 to 12. GAP 4.12 with the SmallGroups library. The code is `homomorphisms.g` in this directory. Run it with `timeout 900 gap -q homomorphisms.g < /dev/null`. Each line of its output is `unit id | what was computed = value`.

The last full run took 8 min 20 s of wall time on a shared machine. GAP printed 10 "unbound global variable" syntax warnings, for functions that refer to globals assigned later, and some `#I` notes from `AllEndomorphisms`. Neither is an error. The checks at the end of the file, under "supplementary checks", were added after a review of coverage. They cover units that the first pass had missed.

How the claims were taken. Every claim below was read from the lesson text first. GAP computed and printed the value, and the value was then compared with the text. The tables list every printed line. "agrees" means the printed value is the value the lesson states, or, for a sweep, that the sweep found no counterexample in the range given. A sweep is evidence over a finite range, not a proof.

Conventions used, as in `README.md`:
- Products of permutations follow the lessons, right to left. The helper `L(a,b,c)` in the code returns `c*b*a`.
- The lesson's g x g^-1 for permutations is GAP's `x^g`, written `L(g,x,g^-1)` in the code. For the matrix group Q8 it is `g*x*g^-1`.
- D_n has order 2n and is `DihedralGroup(2*n)`.

What "not CAS-checkable" counts. A unit is counted there when no line of the output carries its id. These are:
- proofs and general theorems, apart from the sweeps listed;
- definitions;
- `prove` and `explore` exercises;
- claims about infinite groups (Z, Q, R, the circle, Prüfer groups, Aut(Q), GL_n(R)) beyond finite instances;
- find-flaw and order-lines parts whose point is an argument, not a computation.

A unit that the code covers only through a sweep row named by another unit id is also counted there.


## 01-homomorphisms.md

Checked: 50 claims in 22 units. No discrepancy found in 50 claims. Not CAS-checkable: 20 of the lesson's 42 units. Of these, 17 are general proofs, theorems, definitions or prove/explore exercises (2 definition, 1 exercise/prove, 8 proof, 6 theorem), and 3 are units of other kinds, listed below with the reason.

Units of other kinds not checked:

- `grp.homs.eg-standard-maps` (example): infinite groups (R, C^x, GL_2(R), Z).
- `grp.homs.false-injective-endo-onto` (false-statement): witness is doubling on Z, an infinite group.
- `x.grp.homs.homomorphisms.03` (exercise/fill-step): fill-step in a general proof; no computation.

Sweeps:
- Ex2(b): groups of order at most 12.
- Ex16: groups of order at most 48.
- Ex9(c): endomorphisms of all groups of order at most 12.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.homs.eg-homomorphisms-out-of-s3 | sign is hom on all 36 pairs | `true` | agrees |
| grp.homs.eg-homomorphisms-out-of-s3 | kernel of sign = A3 | `true` | agrees |
| grp.homs.eg-homomorphisms-out-of-s3 | conj by (12) hom | `true` | agrees |
| grp.homs.eg-homomorphisms-out-of-s3 | conj by (12) bijective | `true` | agrees |
| grp.homs.eg-homomorphisms-out-of-s3 | odd fibre = (12)A3 = A3(12) = transpositions | `[ true, true, true ]` | agrees |
| grp.homs.eg-other-structures | x->3x on Z/6 preserves + | `true` | agrees |
| grp.homs.eg-other-structures | x->3x on Z/6 preserves * | `true` | agrees |
| grp.homs.eg-other-structures | image of 1 | `3` | agrees |
| grp.homs.false-monoid-map-preserves-identity | const 0 on ({0,1},*) preserves products, f(1) | `[ true, 0 ]` | agrees |
| grp.homs.false-identity-and-inverses-suffice | Z/5 cube: f(0), f(-x)=-f(x), f(2), f(1)+f(1) | `[ 0, true, 3, 2 ]` | agrees |
| grp.homs.false-hom-preserves-order | Z/4->Z/2 hom; order of 1 in Z/4, image order | `[ true, 4, 2 ]` | agrees |
| grp.homs.false-trivial-kernel-without-hom | g only 0->0, g(1)=g(2), is hom? | `[ [ 0 ], true, false ]` | agrees |
| grp.homs.false-trivial-kernel-without-hom | order-2 source: any map with f(x)<>f(e) is injective | `true` | agrees |
| grp.homs.false-trivial-kernel-without-hom | Z/3->Z/2 map 0->0,1,2->1 is hom? | `false` | agrees |
| grp.homs.false-trivial-kernel-monoid | max-monoid map is monoid hom | `true` | agrees |
| grp.homs.false-trivial-kernel-monoid | 1 has no inverse in ({0,1,2},max) | `true` | agrees |
| x.grp.homs.homomorphisms.01 | (a) hom, ker, im | `[ true, [ 0, 4, 8 ], [ 0, 3, 6, 9 ] ]` | agrees |
| x.grp.homs.homomorphisms.01 | (b) hom? | `false` | agrees |
| x.grp.homs.homomorphisms.01 | (c) hom?; sigma tau (lesson) ; gamma(sigma tau) | `[ false, (1,3,2), (1,2,3) ]` | agrees |
| x.grp.homs.homomorphisms.01 | (d) hom, bijective | `[ true, 6 ]` | agrees |
| x.grp.homs.homomorphisms.01 | (e) hom, ker, im | `[ true, [ 0, 3 ], [ (), (1,2,3), (1,3,2) ] ]` | agrees |
| x.grp.homs.homomorphisms.02 | (a) inversion hom on S3? | `false` | agrees |
| x.grp.homs.homomorphisms.02 | (a) ab, ba for a=(12),b=(13) lesson order | `[ (1,3,2), (1,2,3) ]` | agrees |
| x.grp.homs.homomorphisms.02 | (b) sweep: x->gx hom only for g=e (groups order<=12) | `true` | agrees |
| x.grp.homs.homomorphisms.02 | (d) ker A3 abelian, im abelian, S3 abelian | `[ true, true, false ]` | agrees |
| x.grp.homs.homomorphisms.04 | Z/4->Z/2: n, m | `[ 4, 2 ]` | agrees |
| x.grp.homs.homomorphisms.05 | (12)(13), (13)(12) lesson order | `[ (1,3,2), (1,2,3) ]` | agrees |
| x.grp.homs.homomorphisms.06 | (b) Z/2 -> 2x2 matrices preserves products; image contains identity? | `[ true, false ]` | agrees |
| x.grp.homs.homomorphisms.07 | (b) xy,yx,xz,zx,yz,zy (lesson order) | `[ true, true, true, true, true, true ]` | agrees |
| x.grp.homs.homomorphisms.07 | (a) order of (1234) | `4` | agrees |
| x.grp.homs.homomorphisms.07 | (c) element orders of S4 | `[ 1, 2, 3, 4 ]` | agrees |
| x.grp.homs.homomorphisms.07 | (c) # injective homs C8->S4 | `0` | agrees |
| x.grp.homs.homomorphisms.08 | \|GL(2,3)\|, \|SL(2,3)\|, \|GL(2,2)\|, dets in GL(2,2) | `[ 48, 24, 6, [ Z(2)^0 ] ]` | agrees |
| x.grp.homs.homomorphisms.10 | (d) sgn on A3 trivial | `true` | agrees |
| x.grp.homs.homomorphisms.12 | # homs S3->Z3 among 3^6 maps; S3->Z2 among 2^6 | `[ 1, 2 ]` | agrees |
| x.grp.homs.homomorphisms.12 | (b) transpositions generate S3; (12)(13) lesson | `[ true, (1,3,2), (1,2,3) ]` | agrees |
| x.grp.homs.homomorphisms.13 | (c) # nontrivial homs order 15 -> order 8 (all pairs) | `0` | agrees |
| x.grp.homs.homomorphisms.14 | (b) k in [0..11] with p_k hom on S3 | `[ 0, 1, 6, 7 ]` | agrees |
| x.grp.homs.homomorphisms.14 | (b) table rows k=2,3,4: [p(tu), p(t)p(u)] | `[ [ (1,2,3), () ], [ (), (1,3,2) ], [ (1,3,2), () ] ]` | agrees |
| x.grp.homs.homomorphisms.14 | (b) tu | `(1,3,2)` | agrees |
| x.grp.homs.homomorphisms.14 | (d) D4: exponent, k in [0..7] hom | `[ 4, [ 0, 1, 4, 5 ] ]` | agrees |
| x.grp.homs.homomorphisms.14 | (d) Q8: exponent, k in [0..7] hom | `[ 4, [ 0, 1, 4, 5 ] ]` | agrees |
| x.grp.homs.homomorphisms.14 | (d) M: associative, nonabelian | `[ true, true ]` | agrees |
| x.grp.homs.homomorphisms.14 | (d) M: exponent, ord a, ord b, bab^-1, a^4 | `[ 9, 9, 3, [ 4, 0 ], [ 4, 0 ] ]` | agrees |
| x.grp.homs.homomorphisms.14 | (d) M: p_3 hom, p_3(a) | `[ true, [ 3, 0 ] ]` | agrees |
| x.grp.homs.homomorphisms.15 | (c) hom, idempotent, ker, im | `[ true, true, true, [ (), (1,2) ] ]` | agrees |
| x.grp.homs.homomorphisms.16 | sweep order<=48: counterexamples | `[ ]` | agrees |
| grp.homs.pair-reduction-and-determinant | Case 1: n in [-20..20] with n mod 6 = 2 | `[ -16, -10, -4, 2, 8, 14, 20 ]` | agrees |
| grp.homs.pair-reduction-and-determinant | Case 2: det(AB) = det A det B on random rational 2x2 matrices (100 pairs): failures | `0` | agrees |
| x.grp.homs.homomorphisms.09 | (c) groups of order <=12: an endomorphism that is injective but not surjective, or surjective but not injective: count | `0` | agrees |

### Discrepancies

None found.


## 02-isomorphisms.md

Checked: 43 claims in 22 units. No discrepancy found in 43 claims. Not CAS-checkable: 19 of the lesson's 41 units. Of these, 16 are general proofs, theorems, definitions or prove/explore exercises (1 definition, 4 exercise/prove, 7 proof, 4 theorem), and 3 are units of other kinds, listed below with the reason.

Units of other kinds not checked:

- `x.grp.homs.isomorphisms.03` (exercise/fill-step): fill-step in a general proof; no computation.
- `x.grp.homs.isomorphisms.09` (exercise/true-false): infinite groups (R, Q, C^x).
- `x.grp.homs.isomorphisms.15` (exercise/order-lines): order-lines proof that Z and Q are not isomorphic; infinite groups.

Sweeps:
- Ex16: order profiles of all groups of order at most 15.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.homs.pair-triangle-and-powers-of-two | permutations of e,r,r2,s,sr,sr2 | `[ (), (1,2,3), (1,3,2), (2,3), (1,3), (1,2) ]` | agrees |
| grp.homs.pair-triangle-and-powers-of-two | (123)(23) lesson order | `(1,2)` | agrees |
| grp.homs.pair-triangle-and-powers-of-two | table rows (entry = name of xy, first y then x) | `[ [ "e", "r", "r2", "s", "sr", "sr2" ], [ "r", "r2", "e", "sr2", "s", "sr" ], [ "r2", "e", "r", "sr", "sr2", "s" ], [ "s", "sr", "sr2", "e", "r", "r2" ], [ "sr", "sr2", "s", "r2", "e", "r" ], [ "sr2", "s", "sr", "r", "r2", "e" ] ]` | agrees |
| grp.homs.pair-triangle-and-powers-of-two | Case 2: 2^k mod 5 for k=0..3; k->2^k hom Z/4->U | `[ [ 1, 2, 4, 3 ], true ]` | agrees |
| grp.homs.pair-triangle-and-powers-of-two | U table in order 1,2,4,3 | `[ [ 1, 2, 4, 3 ], [ 2, 4, 3, 1 ], [ 4, 3, 1, 2 ], [ 3, 1, 2, 4 ] ]` | agrees |
| grp.homs.d3-is-s3 | n=3..8: \|<rotation,reflection>\| = 2n, and < n! | `[ [ 3, 6, 6 ], [ 4, 8, 24 ], [ 5, 10, 120 ], [ 6, 12, 720 ], [ 7, 14, 5040 ], [ 8, 16, 40320 ] ]` | agrees |
| grp.homs.false-dn-is-sn | (12) in corner image of D4? | `false` | agrees |
| grp.homs.eg-telling-groups-apart | #ord2 in C4,V4,D4,Q8; \|Z(D4)\|,\|Z(Q8)\|; C6 abelian, S3 abelian | `[ 1, 3, 5, 1, 2, 2, true, false ]` | agrees |
| grp.homs.eg-quaternion-by-conditions | \|<a,b\|a^4,b^2=a^2,bab^-1=a^-1>\| (no order condition), Id, Id(Q8) | `[ 8, [ 8, 4 ], [ 8, 4 ] ]` | agrees |
| grp.homs.eg-quaternion-by-conditions | C2 a=b=c satisfies | `true` | agrees |
| grp.homs.eg-quaternion-by-conditions | Q8 generators satisfy relations, orders | `[ 4, 4, true, true ]` | agrees |
| grp.homs.eg-quaternion-by-conditions | product formula holds for all i,j,k,l; 8 distinct a^i b^j | `[ true, 8 ]` | agrees |
| grp.homs.eg-r-mod-z-as-interval | 7/10 (+) 6/10; elements of order 2 among k/1000 | `[ 3/10, [ 1/2 ] ]` | agrees |
| grp.homs.false-same-order-isomorphic | # groups of order 1,2,3,5,7 ; order 4 | `[ 1, 1, 1, 2, 1, 1 ]` | agrees |
| grp.homs.false-same-order-profile-isomorphic | \|H\|, profile H, profile C3^3, H abelian | `[ 27, [ [ 1, 1 ], [ 3, 26 ] ], [ [ 1, 1 ], [ 3, 26 ] ], false ]` | agrees |
| grp.homs.false-same-order-profile-isomorphic | [1,0,0][0,1,0]=[1,1,1]? [0,1,0][1,0,0]=[1,1,0]? | `[ true, true ]` | agrees |
| grp.homs.false-bijection-is-isomorphism | # bijections of Z/4 fixing 0; # homs among them; beta(1+1), beta(1)+beta(1) | `[ 6, 2, 1, 0 ]` | agrees |
| grp.homs.false-hom-carries-centre | Z(S3); (12)(13), (13)(12) lesson | `[ 1, (1,3,2), (1,2,3) ]` | agrees |
| x.grp.homs.isomorphisms.01 | counts of orders 1,2,4,8 for C8,C4xC2,C2^3,D4,Q8 | `[ [ 1, 1, 2, 4 ], [ 1, 3, 4, 0 ], [ 1, 7, 0, 0 ], [ 1, 5, 2, 0 ], [ 1, 1, 6, 0 ] ]` | agrees |
| x.grp.homs.isomorphisms.01 | IdGroups distinct | `5` | agrees |
| x.grp.homs.isomorphisms.04 | units mod 8,10,12: elements, structure | `[ [ [ 1, 3, 5, 7 ], "C2 x C2" ], [ [ 1, 3, 7, 9 ], "C4" ], [ [ 1, 5, 7, 11 ], "C2 x C2" ] ]` | agrees |
| x.grp.homs.isomorphisms.04 | 3*5,3*7,5*7 mod 8; powers of 3 mod 10; 5*7 mod 12 | `[ [ 7, 5, 3 ], [ 3, 9, 7, 1 ], 11 ]` | agrees |
| x.grp.homs.isomorphisms.05 | #groups order 5, 6; #nonabelian order 8; #abelian order 4 | `[ 1, 2, 2, 2 ]` | agrees |
| x.grp.homs.isomorphisms.06 | (23)(132), (123)(23), (23)(123), lesson order | `[ (1,2), (1,2), (1,3) ]` | agrees |
| x.grp.homs.isomorphisms.07 | # pairs (rho,tau) satisfying relation and generating; # automorphisms of S3 | `[ 6, 6 ]` | agrees |
| x.grp.homs.isomorphisms.08 | (c) \|Z(C2xS3)\|; Z(S3) trivial | `[ 2, 1 ]` | agrees |
| x.grp.homs.isomorphisms.10 | Klein subgroups of S4: count, which normal | `[ 4, [ [ [ (1,4)(2,3), (1,3)(2,4) ], true ], [ [ (3,4), (1,2)(3,4) ], false ], [ [ (1,4), (1,4)(2,3) ], false ], [ [ (2,4), (1,3)(2,4) ], false ] ] ]` | agrees |
| x.grp.homs.isomorphisms.10 | (2 3)(1 2)(2 3)^-1 lesson | `(1,3)` | agrees |
| x.grp.homs.isomorphisms.10 | normal subgroup orders of S4 | `[ 24, 12, 4, 1 ]` | agrees |
| x.grp.homs.isomorphisms.10 | (12)(34)*(13)(24) lesson | `(1,4)(2,3)` | agrees |
| x.grp.homs.isomorphisms.11 | D4 subgroups by order; Q8; # each | `[ [ [ 1, 1 ], [ 2, 5 ], [ 4, 3 ], [ 8, 1 ] ], [ [ 1, 1 ], [ 2, 1 ], [ 4, 3 ], [ 8, 1 ] ], 10, 6 ]` | agrees |
| x.grp.homs.isomorphisms.11 | D4 order-4 subgroups cyclic? | `[ false, true, false ]` | agrees |
| x.grp.homs.isomorphisms.12 | (d) 16/9 - 1/9 | `5/3` | agrees |
| x.grp.homs.isomorphisms.16 | G3 associative; \|G3\| | `[ true, 16 ]` | agrees |
| x.grp.homs.isomorphisms.16 | profiles G1,G2,G3 | `[ [ [ 1, 1 ], [ 2, 3 ], [ 4, 12 ] ], [ [ 1, 1 ], [ 2, 3 ], [ 4, 12 ] ], [ [ 1, 1 ], [ 2, 3 ], [ 4, 12 ] ] ]` | agrees |
| x.grp.homs.isomorphisms.16 | abelian G1,G2,G3; #squares; \|Z\| | `[ [ true, false, false ], [ 4, 2, 3 ], [ 16, 4, 4 ] ]` | agrees |
| x.grp.homs.isomorphisms.16 | (1,0)(0,1), (0,1)(1,0); IdGroups | `[ [ 1, 1 ], [ 3, 1 ], [ [ 16, 2 ], [ 16, 12 ], [ 16, 4 ] ] ]` | agrees |
| x.grp.homs.isomorphisms.16 | orders <=15 with two non-isomorphic groups of equal order profile | `[ ]` | agrees |
| x.grp.homs.isomorphisms.16 | orders <=15 with >1 group | `[ 4, 6, 8, 9, 10, 12, 14 ]` | agrees |
| x.grp.homs.isomorphisms.16 | order 12: [StructureDescription, #ord2, exponent] | `[ [ "C3 : C4", 1, 12 ], [ "C12", 1, 12 ], [ "A4", 3, 6 ], [ "D12", 7, 6 ], [ "C6 x C2", 3, 6 ] ]` | agrees |
| x.grp.homs.isomorphisms.16 | order 12: # elements of order 12 and of order 6 | `[ [ "C3 : C4", 0, 2 ], [ "C12", 4, 2 ], [ "A4", 0, 0 ], [ "D12", 0, 2 ], [ "C6 x C2", 0, 6 ] ]` | agrees |
| grp.homs.eg-embedding-onto-image | C2 -> S3, c -> (12): hom, injective, image; S3 -> S4 fixing 4: hom, injective, image = stabiliser of 4, its size | `[ true, true, [ (), (1,2) ], true, true, true, 6 ]` | agrees |
| grp.homs.false-monotone-bijection-inverse-monotone | on {p,q}: identity preserves <=_1 into <=_2; inverse preserves <=_2 into <=_1 | `[ true, false ]` | agrees |

### Discrepancies

None found.


## 03-maps-from-cyclic.md

Checked: 33 claims in 22 units. No discrepancy found in 33 claims. Not CAS-checkable: 15 of the lesson's 37 units. Of these, 14 are general proofs, theorems, definitions or prove/explore exercises (2 exercise/prove, 8 proof, 4 theorem), and 1 are units of other kinds, listed below with the reason.

Units of other kinds not checked:

- `x.grp.homs.maps-from-cyclic.03` (exercise/fill-step): fill-step in a general proof; no computation.

Sweeps:
- Hom-count symmetry: groups of order at most 5.
- Ex11: |G| at most 30 and n at most 40.
- Ex12(c), Frobenius: |G| at most 40.
- Ex13(b): m and n at most 12.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.homs.pair-z-and-c4-into-s3 | # homs C4->S3; solutions of x^4=e in S3 | `[ 4, [ (), (2,3), (1,2), (1,3) ] ]` | agrees |
| grp.homs.eg-one-element-many-exponents | c^2 under exponents 2,8,14,-4 in C4 (as exponent mod 4): h=c^2 ; h=c | `[ [ 0, 0, 0, 0 ], [ 2, 0, 2, 0 ] ]` | agrees |
| grp.homs.eg-c4-into-q8 | A^2=B^2=C^2=-I, AB=C, BC=A, CA=B, BA=-C, CB=-A, AC=-B | `[ true, true, true, true, true, true, true, true, true ]` | agrees |
| grp.homs.eg-c4-into-q8 | \|<A,B>\|, Id; #homs C4->Q8; #injective; #cyclic subgroups of order 4; #homs C2->Q8 | `[ 8, [ 8, 4 ], 8, 6, 3, 2 ]` | agrees |
| grp.homs.eg-c4-into-q8 | powers of B: B^2=-I, B^3=-B | `[ true, true ]` | agrees |
| grp.homs.eg-v4-into-q8 | # homs V4->Q8; # injective | `[ 4, 0 ]` | agrees |
| grp.homs.eg-endomorphisms-of-c6 | k: [\|image\|, \|kernel\|] of p_k | `[ [ 0, 1, 6 ], [ 1, 6, 1 ], [ 2, 3, 2 ], [ 3, 2, 3 ], [ 4, 3, 2 ], [ 5, 6, 1 ] ]` | agrees |
| grp.homs.eg-endomorphisms-of-c6 | #endomorphisms of C6; 25,6,16 mod 6 | `[ 6, [ 1, 0, 4 ] ]` | agrees |
| grp.homs.false-two-generators-free-choice | (12)(13), (13)(12) lesson, order of (12)(13) | `[ (1,3,2), (1,2,3), 3 ]` | agrees |
| grp.homs.false-hom-count-symmetric | \|Hom(C2,S3)\|, \|Hom(S3,C2)\| | `[ 4, 2 ]` | agrees |
| grp.homs.false-hom-count-symmetric | groups of order<=5: # asymmetric pairs | `0` | agrees |
| grp.homs.false-maps-agreeing-on-generators | t is hom? | `false` | agrees |
| x.grp.homs.maps-from-cyclic.01 | C6->C4 [\|im\|,\|ker\|]; C4->C6 | `[ [ [ 1, 6 ], [ 2, 3 ] ], [ [ 1, 4 ], [ 2, 2 ] ] ]` | agrees |
| x.grp.homs.maps-from-cyclic.01 | C6->C4 images of a (exponent t, 0<=t<4, with 4\|6t); C4->C6 (6\|4t) | `[ [ 0, 2 ], [ 0, 3 ] ]` | agrees |
| x.grp.homs.maps-from-cyclic.04 | # homs C4->S4, # injective, # distinct images | `[ 16, 6, 13 ]` | agrees |
| x.grp.homs.maps-from-cyclic.06 | (a) <3,4> in Z/12 = whole; (b) gcd(6,10) | `[ 12, 2 ]` | agrees |
| x.grp.homs.maps-from-cyclic.07 | (b) # homs C4->C2 with c^2 -> nontrivial | `0` | agrees |
| x.grp.homs.maps-from-cyclic.08 | # homs C12->C18, # injective, image-order counts | `[ 6, 0, [ [ 1, 1 ], [ 2, 1 ], [ 3, 2 ], [ 6, 2 ] ] ]` | agrees |
| x.grp.homs.maps-from-cyclic.08 | j -> order of image 18/gcd(18,3j) | `[ 1, 6, 3, 2, 3, 6 ]` | agrees |
| x.grp.homs.maps-from-cyclic.09 | g((13)), k((12)), k((13)), (12)(13), g((132)), k((12)(13)), k((12))k((13)) | `[ (2,3), (), (1,3,2), (1,3,2), (1,2,3), (1,2,3), (1,3,2) ]` | agrees |
| x.grp.homs.maps-from-cyclic.09 | k hom? | `false` | agrees |
| x.grp.homs.maps-from-cyclic.10 | homs from C2,C3,C6 to A4: [total, injective] | `[ [ 4, 3 ], [ 9, 8 ], [ 12, 0 ] ]` | agrees |
| x.grp.homs.maps-from-cyclic.11 | sweep \|G\|<=30, n<=40: failures | `0` | agrees |
| x.grp.homs.maps-from-cyclic.12 | (a) #homs C_n->S3, n=1..12 | `[ 1, 4, 3, 4, 1, 6, 1, 4, 3, 4, 1, 6 ]` | agrees |
| x.grp.homs.maps-from-cyclic.12 | (c) Q8 n=1,2,4; A4 n=1,2,3,6 | `[ [ 1, 2, 8 ], [ 1, 4, 9, 12 ] ]` | agrees |
| x.grp.homs.maps-from-cyclic.12 | (c) Frobenius sweep \|G\|<=40, n \| \|G\|: failures of gcd \| count | `0` | agrees |
| x.grp.homs.maps-from-cyclic.13 | (b) Hom(C_m,C_n) evaluation set cyclic of order gcd, m,n<=12: failures | `0` | agrees |
| x.grp.homs.maps-from-cyclic.13 | (c) (12)(13) lesson, its order | `[ (1,3,2), 3 ]` | agrees |
| x.grp.homs.maps-from-cyclic.15 | (c) commuting pairs S3,Q8,A4; \|G\| k(G) | `[ [ 18, 40, 48 ], [ 18, 40, 48 ] ]` | agrees |
| x.grp.homs.maps-from-cyclic.15 | (d) commuting triples in S3 | `48` | agrees |
| grp.homs.false-generator-image-arbitrary | homs C2 -> C3 sending the generator to a generator: count; \|Hom(C2,C3)\| | `[ 0, 1 ]` | agrees |
| x.grp.homs.maps-from-cyclic.05 | instance n=2, H=C3, h=c: c^0, c^2 (images of a^0 = a^2), equal? | `[ (), (1,3,2), false ]` | agrees |
| grp.homs.false-hom-extends-from-subgroup | finite range: integers F1 in [-1000..1000] with 2*F1 = 1 | `[ ]` | agrees |

### Discrepancies

None found.


## 04-kernels-and-projections.md

Checked: 31 claims in 21 units. No discrepancy found in 31 claims. Not CAS-checkable: 19 of the lesson's 40 units. Of these, 17 are general proofs, theorems, definitions or prove/explore exercises (1 definition, 2 exercise/prove, 8 proof, 6 theorem), and 2 are units of other kinds, listed below with the reason.

Units of other kinds not checked:

- `x.grp.homs.kernels-and-projections.04` (exercise/fill-step): fill-step in a general proof; no computation.
- `x.grp.homs.kernels-and-projections.05` (exercise/order-lines): order-lines of a general proof; no computation.

Sweeps:
- Ex10 and Ex15(c): |G| at most 24.
- Ex15, the surjection part: |G| at most 16.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.homs.pair-projections-of-z-and-d4 | \|D4\|, s r s^-1 = r^-1 (lesson), r^2 central | `[ 8, true, true ]` | agrees |
| grp.homs.pair-projections-of-z-and-d4 | cosets rN, sN, rsN (lesson rs) | `[ [ (1,2,3,4), (1,4,3,2) ], [ (2,4), (1,3) ], [ (1,2)(3,4), (1,4)(2,3) ] ]` | agrees |
| grp.homs.pair-projections-of-z-and-d4 | preimage of <rN> equals <r> | `true` | agrees |
| grp.homs.pair-projections-of-z-and-d4 | Z: residues mod 6 in {0,2,4} are the evens | `true` | agrees |
| grp.homs.eg-reduction-mod-12 | f(9Z) mod 12; preimage generator gcd(9,12) | `[ [ 0, 3, 6, 9 ], 3 ]` | agrees |
| grp.homs.eg-reduction-mod-12 | subgroups of Z/12 orders | `[ 1, 2, 3, 4, 6, 12 ]` | agrees |
| grp.homs.eg-sign-on-s3 | ker sgn = A3; sgn^-1(sgn(T)) = S3 = T A3 | `[ true, true ]` | agrees |
| grp.homs.false-every-subgroup-is-a-kernel | (13)(12)(13)^-1 lesson; T normal? | `[ (2,3), false ]` | agrees |
| grp.homs.false-image-of-intersection | fV hom; ker = <ab>; f(A cap B), f(A), f(B) sizes | `[ true, true, 1, 2, 2 ]` | agrees |
| grp.homs.false-preimage-of-image | \|f^-1(f(<a>))\| | `4` | agrees |
| grp.homs.false-union-of-cosets-is-subgroup | {0,1} subgroup of Z/4? | `false` | agrees |
| x.grp.homs.kernels-and-projections.01 | (a) subgroup generators d of Z/18; (b) f(mZ) for m=8,12,15 and gcd | `[ [ 1, 2, 3, 6, 9, 18 ], [ [ [ 0, 2, 4, 6, 8, 10, 12, 14, 16 ], 2 ], [ [ 0, 6, 12 ], 6 ], [ [ 0, 3, 6, 9, 12, 15 ], 3 ] ] ]` | agrees |
| x.grp.homs.kernels-and-projections.02 | # subgroups; # distinct images; [\|A\|,\|pi(A)\|,contains N] | `[ 10, 5, [ [ 1, 1, false ], [ 2, 1, true ], [ 2, 2, false ], [ 2, 2, false ], [ 2, 2, false ], [ 2, 2, false ], [ 4, 2, true ], [ 4, 2, true ], [ 4, 2, true ], [ 8, 4, true ] ] ]` | agrees |
| x.grp.homs.kernels-and-projections.02 | images of <s>,<r^2 s>,V equal; <rs>,<r^3 s>,W equal (lesson products) | `[ true, true ]` | agrees |
| x.grp.homs.kernels-and-projections.02 | the 5 maximal-in-row subgroups = those containing N | `5` | agrees |
| x.grp.homs.kernels-and-projections.03 | \|Q8/Z\|, exponent of Q8/Z, # subgroups of Q8, # normal | `[ 4, 2, 6, 6 ]` | agrees |
| x.grp.homs.kernels-and-projections.06 | sgn(S3\{e}), {1,-1}\{1} | `[ [ -1, 1 ], [ -1 ] ]` | agrees |
| x.grp.homs.kernels-and-projections.07 | f^-1(L) for inclusion of <(12)>, L=<(13)> | `Group( () )` | agrees |
| x.grp.homs.kernels-and-projections.08 | (a) f hom; f(S3) normal? | `[ true, false ]` | agrees |
| x.grp.homs.kernels-and-projections.08 | (b) V normal in D4; r s r^-1 (lesson) = r^2 s; <s> normal in D4 | `[ true, true, false ]` | agrees |
| x.grp.homs.kernels-and-projections.09 | (d) N_S3(<(13)>) = <(13)> | `true` | agrees |
| x.grp.homs.kernels-and-projections.10 | sweep \|G\|<=24 over normal K and A>=K: A/K normal in G/K iff A normal: failures | `0` | agrees |
| x.grp.homs.kernels-and-projections.13 | (a) \|N u rN u sN\|; (d) # unions, # that are subgroups | `[ 6, 16, 5 ]` | agrees |
| x.grp.homs.kernels-and-projections.14 | gcd(lcm(a,b),n) = lcm(gcd(a,n),gcd(b,n)) for a,b,n in 1..40: failures | `0` | agrees |
| x.grp.homs.kernels-and-projections.15 | (b) S3 sgn, S4 sgn, D4/Z, Q8/Z, Z4->Z2, Z6->Z3, Z6->Z2 | `[ false, false, false, true, true, true, true ]` | agrees |
| x.grp.homs.kernels-and-projections.15 | (c) sufficiency sweep \|G\|<=24: chain-condition K but not int-preserving | `0` | agrees |
| x.grp.homs.kernels-and-projections.15 | (c) Z6->Z3: <2> vs kernel <3>: neither contains other | `true` | agrees |
| x.grp.homs.kernels-and-projections.15 | what-else sweep \|G\|<=16 (surjections): failures of f^-1(LM)=f^-1(L)f^-1(M) | `0` | agrees |
| grp.homs.false-image-of-normal-is-normal | T=<(12)>: T normal in T; T normal in S3; (13)(12)(13)^-1 lesson | `[ true, false, (2,3) ]` | agrees |
| grp.homs.false-normal-image-means-normal | sign on S3 (as C2=<(1,2)>), A=T: sgn hom; image; image normal in C2; T normal in S3; sgn^-1(sgn(T)) = S3 | `[ true, [ (), (1,2) ], true, false, true ]` | agrees |
| grp.homs.false-normal-preimage-means-normal | inclusion T -> S3, L=T: preimage = T; normal in T; L normal in S3 | `[ true, true, false ]` | agrees |

### Discrepancies

None found.


## 05-first-isomorphism.md

Checked: 42 claims in 24 units. No discrepancy found in 42 claims. Not CAS-checkable: 21 of the lesson's 45 units. Of these, 15 are general proofs, theorems, definitions or prove/explore exercises (1 definition, 1 exercise/prove, 9 proof, 4 theorem), and 6 are units of other kinds, listed below with the reason.

Units of other kinds not checked:

- `grp.homs.eg-circle-as-quotient` (example): infinite groups (R, the circle).
- `grp.homs.eg-define-on-the-group-not-the-cosets` (example): method; its instance is Z x Z, an infinite group.
- `x.grp.homs.first-isomorphism.08` (exercise/order-lines): order-lines of a general proof; no computation.
- `x.grp.homs.first-isomorphism.09` (exercise/find-flaw): find-flaw in a general argument; no computation.
- `x.grp.homs.first-isomorphism.10` (exercise/fill-step): fill-step in a general proof; no computation.
- `x.grp.homs.first-isomorphism.17` (exercise/example-hunt): the groups asked for are infinite, as the lesson says.

Sweeps:
- Ex11: |G| at most 24. Reduced from 32, where the Aut(G) computations did not finish in the time allowed; orders 25 to 32 were not checked.
- Ex12: |G| at most 48.
- Ex15: |G| at most 15. Reduced from 16, where enumerating the endomorphisms did not finish; order 16 was not checked.
- Ex18: a and b at most 12 in absolute value.
- False-statement witnesses: minimal witnesses searched among all groups of order at most 8.
- Kernel of k -> a^k: n from 1 to 30, on the integers from -3n to 3n.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.homs.eg-quotients-by-surjections | S_n/A_n order for n=2..6 | `[ 2, 2, 2, 2, 2 ]` | agrees |
| grp.homs.eg-reduction-z12-to-z4 | Z/12->Z/4 hom, kernel, image | `[ true, [ 0, 4, 8 ], [ 0, 1, 2, 3 ] ]` | agrees |
| grp.homs.eg-homs-out-of-cn | \|Hom(C4,S3)\|, \|Hom(C6,C4)\| | `[ 4, 2 ]` | agrees |
| grp.homs.false-any-rule-on-cosets | x+mZ -> x+nZ well-defined iff n\|m (m,n<=30): failures | `0` | agrees |
| grp.homs.false-any-rule-on-cosets | f(6) in Z/4 | `2` | agrees |
| grp.homs.false-quotient-is-codomain | Z/2->Z/4 x->2x: hom, kernel, image | `[ true, [ 0 ], [ 0, 2 ] ]` | agrees |
| grp.homs.false-quotient-embeds | groups of order<=8 with a quotient not iso to a subgroup | `[ [ [ 8, 4 ], "Q8" ] ]` | agrees |
| grp.homs.false-quotient-embeds | Q8/Z(Q8) Id; # ord-2 elements of Q8, V4 | `[ [ 4, 2 ], 1, 3 ]` | agrees |
| grp.homs.false-kernel-times-image | groups of order<=4 failing G = K x G/K for some normal K | `[ [ 4, 1 ] ]` | agrees |
| grp.homs.false-kernel-times-image | C4 squaring: ker, im sizes | `[ 2, 2 ]` | agrees |
| grp.homs.false-iso-subgroups-iso-quotients | witness orders <=8 (IdGroups) | `[ [ 8, 2 ] ]` | agrees |
| grp.homs.false-iso-subgroups-iso-quotients | C4xC2: orders of a,b; G/<a^2> , G/<b> | `[ 4, 2, "C2 x C2", "C4" ]` | agrees |
| grp.homs.false-iso-quotients-iso-kernels | witness orders <=8 (IdGroups) | `[ [ 8, 2 ], [ 8, 3 ] ]` | agrees |
| grp.homs.false-iso-quotients-iso-kernels | C4xC2: <(a,e)> and <(a^2,e),(e,b)>: structures | `[ "C4", "C2 x C2" ]` | agrees |
| x.grp.homs.first-isomorphism.01 | (b) \|SL(2,p)\| vs p(p^2-1), p=2,3,5,7 | `[ [ 6, 6 ], [ 24, 24 ], [ 120, 120 ], [ 336, 336 ] ]` | agrees |
| x.grp.homs.first-isomorphism.02 | (a) ker, im of 3x on Z/12; cosets | `[ [ 0, 4, 8 ], [ 0, 3, 6, 9 ], [ [ [ 0, 4, 8 ], 0 ], [ [ 1, 5, 9 ], 3 ], [ [ 2, 6, 10 ], 6 ], [ [ 3, 7, 11 ], 9 ] ] ]` | agrees |
| x.grp.homs.first-isomorphism.02 | (b) \|im h\|, all equal parity?, kernel generator | `[ 12, true, 12 ]` | agrees |
| x.grp.homs.first-isomorphism.02 | (c) \|ker d\| (diagonal), \|im d\| | `[ 4, 4 ]` | agrees |
| x.grp.homs.first-isomorphism.03 | (a)-(e) [well-defined, kernel, image] | `[ [ true, [ 0, 5 ], [ 0, 1, 2, 3, 4 ] ], [ false, [ 0 ], [ 0, 1, 2, 3, 4 ] ], [ true, [ 0 ], [ 0, 2, 4, 6, 8 ] ], [ true, [ 0, 3 ], [ 0, 3, 6 ] ], [ false, [ 0 ], [ 0, 1, 2, 4, 6, 8 ] ] ]` | agrees |
| x.grp.homs.first-isomorphism.03 | general rule: well-defined iff n \| cm (m,n<=20,c<=20): failures | `0` | agrees |
| x.grp.homs.first-isomorphism.04 | (d) orders of normal subgroups of S3; (13)(12)(13)^-1 | `[ [ 6, 3, 1 ], (2,3) ]` | agrees |
| x.grp.homs.first-isomorphism.04 | (c) C3: id and inversion distinct homs with same kernel and image | `[ true, true ]` | agrees |
| x.grp.homs.first-isomorphism.05 | (a) F(r), F(s), F(r^2), F(rs); rs (lesson) | `[ [ -1, -1 ], [ 1, -1 ], [ 1, 1 ], [ -1, 1 ], (1,2)(3,4) ]` | agrees |
| x.grp.homs.first-isomorphism.05 | (b) hom, kernel, image size; (c) D4/Z | `[ true, [ (), (1,3)(2,4) ], 4, "C2 x C2" ]` | agrees |
| x.grp.homs.first-isomorphism.06 | homomorphic images (IdGroup) of S3, D4, Q8 | `[ [ [ 1, 1 ], [ 2, 1 ], [ 6, 1 ] ], [ [ 1, 1 ], [ 2, 1 ], [ 4, 2 ], [ 8, 3 ] ], [ [ 1, 1 ], [ 2, 1 ], [ 4, 2 ], [ 8, 4 ] ] ]` | agrees |
| x.grp.homs.first-isomorphism.06 | D4, Q8 quotient lists minus themselves equal | `true` | agrees |
| x.grp.homs.first-isomorphism.07 | \|Hom(S3,C6)\|, \|Hom(D4,C4)\|, \|Hom(A4,C6)\| | `[ 2, 4, 3 ]` | agrees |
| x.grp.homs.first-isomorphism.07 | normal subgroup orders of A4 | `[ 12, 4, 1 ]` | agrees |
| x.grp.homs.first-isomorphism.11 | (b) automorphisms of C4xC2 sending a^2 to b | `0` | agrees |
| x.grp.homs.first-isomorphism.11 | (a) sweep \|G\|<=24: N normal, alpha a generator of Aut(G) => G/N iso G/alpha(N): failures | `0` | agrees |
| x.grp.homs.first-isomorphism.12 | (b) sweep \|G\|<=48: normal N with gcd(\|N\|,[G:N])=1 not unique of its order: failures | `0` | agrees |
| x.grp.homs.first-isomorphism.13 | (c) Z/mn ~ Z/m x Z/n for coprime m,n<=20: failures | `0` | agrees |
| x.grp.homs.first-isomorphism.14 | n=2..6: normal N of S_n with abelian quotient: orders | `[ [ 2, 1 ], [ 6, 3 ], [ 24, 12 ], [ 120, 60 ], [ 720, 360 ] ]` | agrees |
| x.grp.homs.first-isomorphism.15 | (c) f idempotent hom on S3; K x I abelian, S3 abelian | `[ true, true, true, false ]` | agrees |
| x.grp.homs.first-isomorphism.15 | (a) sweep \|G\|<=15: idempotent endos give unique k*i decompositions: failures | `0` | agrees |
| x.grp.homs.first-isomorphism.18 | (a) invariants for (2,3),(0,3),(2,2),(4,6) | `[ [ 0 ], [ 0, 3 ], [ 0, 2 ], [ 0, 2 ] ]` | agrees |
| x.grp.homs.first-isomorphism.18 | (b) conjecture Z x Z/gcd for 0<=\|a\|,\|b\|<=12: failures | `0` | agrees |
| x.grp.homs.first-isomorphism.18 | (what else) \|Z^2/<(a,b),(c,e)>\| = \|ae-bc\| for entries in -4..4, det<>0: failures | `0` | agrees |
| x.grp.homs.first-isomorphism.18 | (a) f(1,1)=3-2; (b) test f(4,6) = (3*4-2*6, (-4+6) mod 2) | `[ 1, [ 0, 0 ] ]` | agrees |
| grp.homs.pair-determinant-and-winding | det X, X', Y; det(X^-1 X'); det XY, det X'Y | `[ 3, 3, -2, 1, -6, -6 ]` | agrees |
| grp.homs.pair-determinant-and-winding | winding: e(k) = E(12)^k: e(3) = i, e(6) = -1, e(9) = -i, e(39) = e(3), e(3)e(6) = e(9) | `[ true, true, true, true, true ]` | agrees |
| grp.homs.eg-cyclic-groups-as-quotients-of-z | n=1..30: kernel of k -> a^k on [-3n..3n] for a of order n is the multiples of n: failures | `0` | agrees |

### Discrepancies

None found.


## 06-second-isomorphism.md

Checked: 37 claims in 23 units. No discrepancy found in 37 claims. Not CAS-checkable: 12 of the lesson's 35 units. Of these, 11 are general proofs, theorems, definitions or prove/explore exercises (7 proof, 4 theorem), and 1 are units of other kinds, listed below with the reason.

Units of other kinds not checked:

- `x.grp.homs.second-isomorphism.03` (exercise/fill-step): fill-step in a general proof; no computation.

Sweeps:
- gcd times lcm: a and b at most 60.
- Ex8: S_n for n at most 7.
- Ex9: |G| at most 32.
- Ex12: S_n for n at most 5.
- Ex13: |G| at most 48.
- Ex14 and Ex16(d), Ore's theorem: |G| at most 24.
- Ex16(c): a, b and c at most 30.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.homs.pair-s4-and-integers | \|H cap V\|, \|HV\|, V normal | `[ 1, 24, true ]` | agrees |
| grp.homs.pair-s4-and-integers | (1234)V (lesson left coset); elements fixing 4 | `[ [ (2,4), (1,2,3,4), (1,3), (1,4,3,2) ], [ (1,3) ] ]` | agrees |
| grp.homs.pair-s4-and-integers | S4/V4 Id vs S3; each coset meets H once | `[ true, true ]` | agrees |
| grp.homs.pair-s4-and-integers | Z: 4Z+6Z gen, 4Z cap 6Z gen; map 4k+12Z -> 4k+6Z on k=0,1,2 | `[ 2, 12, [ 0, 4, 2 ] ]` | agrees |
| grp.homs.eg-s4-modulo-v4 | rows S3, <(1234)>, A4, D: [\|H\|, \|H cap V\|, \|HV\|, \|HV/V\|] | `[ [ 6, 1, 24, 6 ], [ 4, 2, 8, 2 ], [ 12, 4, 12, 3 ], [ 8, 4, 8, 2 ] ]` | agrees |
| grp.homs.eg-s4-modulo-v4 | <(1234)>V = D; A4/V cyclic; <(12)> cap V | `[ true, true, 1 ]` | agrees |
| grp.homs.eg-dihedral-quotients | D6 order, s r s^-1 = r^-1, <r^2> normal | `[ 12, true, true ]` | agrees |
| grp.homs.eg-dihedral-quotients | H = {e,r^3,s,r^3 s}: size, Klein, H cap N, \|HN\|, D6/<r^2> | `[ 4, true, 1, 12, "C2 x C2" ]` | agrees |
| grp.homs.eg-dihedral-quotients | D_n/<r> order 2 for n=3..8 | `[ 2, 2, 2, 2, 2, 2 ]` | agrees |
| grp.homs.eg-gcd-and-lcm | a=12,b=18: d, m, b/d, m/a; gcd*lcm=ab sweep a,b<=60 failures | `[ 6, 36, 3, 3, 0 ]` | agrees |
| grp.homs.eg-quotients-are-not-fractions | C4xC2: <a> cyclic, <a^2,b> #ord2; G/<a^2>, G/<b>; <a>/<a^2>, <a^2,b>/<a^2> | `[ true, 3, "C2 x C2", "C4", 2, 2 ]` | agrees |
| grp.homs.false-product-of-subgroups-is-subgroup | HN (lesson products), size; (13)(12) lesson; nonabelian groups of order <6 | `[ [ (), (1,2), (1,3,2), (1,3) ], 4, (1,2,3), 0 ]` | agrees |
| grp.homs.false-product-of-subgroups-is-subgroup | (12)^-1 (13) (12) lesson | `(2,3)` | agrees |
| grp.homs.false-hn-over-n-is-h | C4: \|HN/N\|, \|H\| | `[ 2, 4 ]` | agrees |
| grp.homs.false-diamond-other-side | (13)H, (123)H (lesson left cosets of H=<(12)>); (13)(13), (123)(13); (123)(12)(123)^-1 | `[ [ (1,2,3), (1,3) ], [ (1,2,3), (1,3) ], (), (2,3), (2,3) ]` | agrees |
| grp.homs.false-diamond-other-side | (23)H | `[ (2,3), (1,3,2) ]` | agrees |
| x.grp.homs.second-isomorphism.01 | 10Z+15Z, 10Z cap 15Z, orders; images of 0,10,20 mod 15 | `[ 5, 30, 3, 3, [ 0, 10, 5 ] ]` | agrees |
| x.grp.homs.second-isomorphism.02 | <s>: \|H cap N\|, HN, r^2 s lesson; <r>: \|HN/N\| | `[ 1, [ (), (2,4), (1,3), (1,3)(2,4) ], (1,3), 2 ]` | agrees |
| x.grp.homs.second-isomorphism.04 | (14)(12)(14)^-1 lesson; H normal in S4 | `[ (2,4), false ]` | agrees |
| x.grp.homs.second-isomorphism.05 | (1234)^2 | `(1,3)(2,4)` | agrees |
| x.grp.homs.second-isomorphism.06 | A3 normalised by <(12)>; <(12)> normalised by A3 | `[ true, false ]` | agrees |
| x.grp.homs.second-isomorphism.07 | rows: [\|H cap V\|, \|HV\|, \|HV/V\|] | `[ [ 1, 8, 2 ], [ 1, 12, 3 ], [ 2, 8, 2 ], [ 1, 24, 6 ] ]` | agrees |
| x.grp.homs.second-isomorphism.07 | HV1 = <(1324),(12)>; = stabiliser of {{1,2},{3,4}}; row3 same; row2 = A4; row4 = S4 | `[ true, true, true, true, true ]` | agrees |
| x.grp.homs.second-isomorphism.07 | (12)V lesson; r^2, s r s^-1 (r=(1324),s=(12)); D stabilises {{1,3},{2,4}}; # subgroups of order 8 in S4 | `[ [ (3,4), (1,2), (1,3,2,4), (1,4,2,3) ], (1,2)(3,4), (1,4,2,3), true, 3 ]` | agrees |
| x.grp.homs.second-isomorphism.08 | odd-order permutations are even, S_n n<=7: failures | `0` | agrees |
| x.grp.homs.second-isomorphism.09 | every order-8 subgroup of S4 contains V | `true` | agrees |
| x.grp.homs.second-isomorphism.09 | sweep \|G\|<=32: [G:H] coprime \|N\| => N<=H: failures | `0` | agrees |
| x.grp.homs.second-isomorphism.10 | V4: <b>N = <ab>N = V4, both meet N trivially | `[ 4, 4, 1, 1 ]` | agrees |
| x.grp.homs.second-isomorphism.11 | Z(D6) = <r^3>; D6/Z ~ S3; <r^2,s> order, meets Z | `[ true, true, 6, 1 ]` | agrees |
| x.grp.homs.second-isomorphism.12 | subgroups of S_n (n<=5) with an odd element: half even: failures | `0` | agrees |
| x.grp.homs.second-isomorphism.13 | sweep \|G\|<=48: P Sylow, N normal: P cap N Sylow in N, PN/N Sylow in G/N: failures | `0` | agrees |
| x.grp.homs.second-isomorphism.14 | finite: \|HK/K\| = \|H\| forces H cap K = 1 (sweep \|G\|<=24): failures | `0` | agrees |
| x.grp.homs.second-isomorphism.15 | S3: transposition subgroups complements of A3; (123)<(12)>(123)^-1 lesson | `[ true, Group( [ (2,3) ] ) ]` | agrees |
| x.grp.homs.second-isomorphism.16 | (b) (2,2,2): gcd*lcm, abc; (4,6,10): gcd, lcm, prod, abc | `[ 4, 8, 2, 60, 120, 240 ]` | agrees |
| x.grp.homs.second-isomorphism.16 | (c) formula lcm(a,b,c)gcd(a,b)gcd(b,c)gcd(c,a) = abc gcd(a,b,c) for a,b,c<=30: failures; (4,6,10) both sides | `[ 0, 480, 480 ]` | agrees |
| x.grp.homs.second-isomorphism.16 | (d) V4: (A cap B)C, (AC) cap (BC) sizes | `[ 2, 4 ]` | agrees |
| x.grp.homs.second-isomorphism.16 | (d) Ore: groups of order<=24, distributive lattice iff cyclic: failures | `0` | agrees |

### Discrepancies

None found.


## 07-correspondence.md

Checked: 41 claims in 26 units. No discrepancy found in 41 claims. Not CAS-checkable: 19 of the lesson's 45 units. Of these, 16 are general proofs, theorems, definitions or prove/explore exercises (2 definition, 2 exercise/prove, 8 proof, 4 theorem), and 3 are units of other kinds, listed below with the reason.

Units of other kinds not checked:

- `x.grp.homs.correspondence.06` (exercise/order-lines): order-lines of a general proof; no computation.
- `x.grp.homs.correspondence.07` (exercise/fill-step): fill-step in a general proof; no computation.
- `x.grp.homs.correspondence.18` (exercise/true-false): the witness is an infinite group of integer sequences.

Sweeps:
- Quotients of Z/n: n at most 30.
- Abelian groups having subgroups of every order: |G| at most 64.
- Minimal witness for the false third theorem: |G| at most 12.
- Ex4(c) and Ex10(a): |G| at most 24.
- Ex13 and Ex17: |G| at most 32.
- Ex15: |G| at most 48.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.homs.pair-integers-mod-12-and-d4-mod-half-turn | Case 1: divisors of 12; \|Z12/<4>\|, order of class of 1 | `[ [ 1, 2, 3, 4, 6, 12 ], 4, 4 ]` | agrees |
| grp.homs.pair-integers-mod-12-and-d4-mod-half-turn | Case 2: # subgroups of D4, # containing N, D4/N Id, # subgroups of D4/N | `[ 10, 5, [ 4, 2 ], 5 ]` | agrees |
| grp.homs.pair-integers-mod-12-and-d4-mod-half-turn | Case 2: (rs)^2 lesson = e; \|D4/<r>\| | `[ true, 2 ]` | agrees |
| grp.homs.eg-third-theorem-in-the-integers | quotients of Z/n are Z/d for d\|n (n<=30): failures | `0` | agrees |
| grp.homs.eg-chain-in-s4 | V4, A4 normal; \|S4/V4\|, \|A4/V4\|; normal subgroups of S4 containing V4 (orders); # normal subgroups of S3 | `[ true, true, 6, 3, [ 24, 12, 4 ], 3 ]` | agrees |
| grp.homs.eg-cancellation-and-the-third-theorem | (a) C4 vs V4 as extension pieces; (b) C4xC2 / <a^2>, / <b> | `[ "C4", "C2 x C2", "C2 x C2", "C4" ]` | agrees |
| grp.homs.eg-induct-through-a-normal-subgroup-of-prime-order | A4: normal subgroups of order 2 or 3; subgroup orders | `[ 0, [ 1, 2, 3, 4, 12 ] ]` | agrees |
| grp.homs.eg-induct-through-a-normal-subgroup-of-prime-order | conj by (123): (12)(34)->, (14)(23)->, (13)(24)-> (lesson g x g^-1); (12)(34) conj (123) | `[ (1,4)(2,3), (1,3)(2,4), (1,2)(3,4), (1,4,2) ]` | agrees |
| grp.homs.eg-induct-through-a-normal-subgroup-of-prime-order | abelian groups \|G\|<=64 have subgroups of every order dividing \|G\|: failures | `0` | agrees |
| grp.homs.false-correspondence-all-subgroups | D4: <s>N = <r^2 s>N = {e,r^2,s,r^2 s} | `[ true, true ]` | agrees |
| grp.homs.false-index-below-n | C4, H=1, N=<a^2>: [G:H], [G/N:HN/N] | `[ 4, 2 ]` | agrees |
| grp.homs.false-normal-upstairs-from-relative | (13)(12)(13)^-1; (34)(123)(34)^-1; <(123)> normal in S3-fix-4; normal in S4 | `[ (2,3), (1,2,4), true, false ]` | agrees |
| grp.homs.false-third-without-containment | C6: N=<a^3>, M=<a^2>: \|MN\|, \|G/M\| | `[ 6, 2 ]` | agrees |
| grp.homs.false-third-without-normal-middle | D6: N=Z, M={e,r^3,s,r^3 s}: \|M\|, M normal?, M/N normal in D6/N?, [D6:M], r s r^-1 (lesson) in M?, r s r^-1 = r^2 s? | `[ 4, false, false, 3, false, true ]` | agrees |
| grp.homs.false-third-without-normal-middle | witness with N nontrivial: smallest \|G\| (sweep <=12) having N<M, N normal, M/N not normal in G/N | `12` | agrees |
| grp.homs.false-third-without-normal-bottom | M normal in D4, N normal in M, N normal in D4; rN (lesson); r*r, (rs)*r (lesson); r s r^-1 | `[ true, true, false, [ (1,2)(3,4), (1,2,3,4) ], (1,3)(2,4), (2,4), true ]` | agrees |
| grp.homs.false-third-without-normal-bottom | smallest order with N normal in M normal in G, N not normal in G | `8` | agrees |
| grp.homs.false-correspondence-without-surjectivity | inclusion <r> -> D4: preimages of <r>, D4 | `[ true, true ]` | agrees |
| x.grp.homs.correspondence.01 | subgroups containing <12> in Z36: [order, image order] | `[ [ 3, 1 ], [ 6, 2 ], [ 9, 3 ], [ 12, 4 ], [ 18, 6 ], [ 36, 12 ] ]` | agrees |
| x.grp.homs.correspondence.02 | \|G/H\|, \|K/H\|, (G/H)/(K/H) structure | `[ 16, 4, "C4" ]` | agrees |
| x.grp.homs.correspondence.03 | (b) D4: <s> < {e,r^2,s,r^2 s}; images equal | `[ true, true ]` | agrees |
| x.grp.homs.correspondence.04 | (b) V4/N cyclic, V4 cyclic; (d) S3: A3 abelian, S3/A3 abelian, S3 abelian | `[ true, false, true, true, false ]` | agrees |
| x.grp.homs.correspondence.04 | (c) sweep \|G\|<=24: N<=H, H/N normal in G/N => H normal: failures (same as lesson 4 Ex10 sweep) | `see x.grp.homs.kernels-and-projections.10` | agrees |
| x.grp.homs.correspondence.05 | subgroups of S4 containing V4: [index, normal] | `[ [ 6, true ], [ 3, false ], [ 3, false ], [ 3, false ], [ 2, true ], [ 1, true ] ]` | agrees |
| x.grp.homs.correspondence.05 | V u (12)V elements (lesson left coset); (132)^-1(123) lesson | `[ [ (), (3,4), (1,2), (1,2)(3,4), (1,3)(2,4), (1,3,2,4), (1,4,2,3), (1,4)(2,3) ], (1,3,2) ]` | agrees |
| x.grp.homs.correspondence.05 | the three order-8 subgroups are V u tV for t=(12),(13),(14) | `true` | agrees |
| x.grp.homs.correspondence.08 | C6: a^3 in M=<a^2>? | `false` | agrees |
| x.grp.homs.correspondence.09 | (c) number of subgroups of groups of order 4 | `[ 3, 5 ]` | agrees |
| x.grp.homs.correspondence.10 | (a) sweep \|G\|<=24: N_{G/N}(H/N) = N_G(H)/N: failures | `0` | agrees |
| x.grp.homs.correspondence.10 | (b) Z(S3), S3/A3 abelian; (c) C_S3((123)); D4: \|C(r)N/N\|, \|D4/N\| abelian? | `[ 1, true, true, 2, true ]` | agrees |
| x.grp.homs.correspondence.11 | C4xC2, N=<b>: G/N cyclic; # subgroups of order 4; V4: # order-2 subgroups | `[ true, 3, 3 ]` | agrees |
| x.grp.homs.correspondence.13 | s(C8), s(C2), s(C4); s(V4), s(C2), s(C2) | `[ 4, 2, 3, 5 ]` | agrees |
| x.grp.homs.correspondence.13 | sweep \|G\|<=32: s(G) >= s(N)+s(G/N)-1 with equality iff chain condition: failures | `0` | agrees |
| x.grp.homs.correspondence.15 | C8xC2, N=<b>: subgroups containing N (orders), chain?, G cyclic? | `[ [ 2, 4, 8, 16 ], false ]` | agrees |
| x.grp.homs.correspondence.15 | sweep \|G\|<=48 (candidates for G/N): groups whose 4 subgroups form a chain but which are not cyclic of order p^3: count | `0` | agrees |
| x.grp.homs.correspondence.16 | A4: missing divisors of 12 as subgroup orders | `[ 6 ]` | agrees |
| x.grp.homs.correspondence.17 | p-groups \|G\|<=32 (p^n): chain of normal subgroups of each order p^k exists (normal subgroup of every order): failures | `0` | agrees |
| x.grp.homs.correspondence.17 | D4: <s> normal? | `false` | agrees |
| x.grp.homs.correspondence.19 | (b) n=12: [k, # subgroups of D_12 containing <r^k>, tau(k)+sigma(k)] | `[ [ 1, 2, 2 ], [ 2, 5, 5 ], [ 3, 6, 6 ], [ 4, 10, 10 ], [ 6, 16, 16 ], [ 12, 34, 34 ] ]` | agrees |
| x.grp.homs.correspondence.19 | (c) # subgroups of D_n for n=1..12 vs tau(n)+sigma(n) | `[ [ 2, 2 ], [ 5, 5 ], [ 6, 6 ], [ 10, 10 ], [ 8, 8 ], [ 16, 16 ], [ 10, 10 ], [ 19, 19 ], [ 16, 16 ], [ 22, 22 ], [ 14, 14 ], [ 34, 34 ] ]` | agrees |
| x.grp.homs.correspondence.19 | (a) n=12: [k, \|D/N_k\|, order of image of r, of s] | `[ [ 1, 2, 1, 2 ], [ 2, 4, 2, 2 ], [ 3, 6, 3, 2 ], [ 4, 8, 4, 2 ], [ 6, 12, 6, 2 ], [ 12, 24, 12, 2 ] ]` | agrees |

### Discrepancies

None found.


## 08-butterfly.md

Checked: 48 claims in 25 units. No discrepancy found in 48 claims. Not CAS-checkable: 12 of the lesson's 37 units. Of these, 11 are general proofs, theorems, definitions or prove/explore exercises (1 definition, 2 exercise/prove, 7 proof, 1 theorem), and 1 are units of other kinds, listed below with the reason.

Units of other kinds not checked:

- `x.grp.homs.butterfly.10` (exercise/fill-step): fill-step in a general proof; no computation.

Sweeps:
- gcd/lcm form of the butterfly: a dividing a' and b dividing b', both at most 60, 68121 cases.
- Every butterfly configuration (A0 normal in A, B0 normal in B) in all groups of order at most 12: 12484 configurations. In S4: 8649 configurations.
- Ex12 without normality in S4: 22500 configurations.
- Dedekind law over all subgroups of S4.
- Ex16's weaker lemma in S4.
- Reduced for time: Ex6(b) to |G| at most 15, from 24, where it ran for minutes. Ex11 and Ex13 to |G| at most 16. Orders above these were not checked.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.homs.pair-butterflies-in-z-and-s4 | Case 1 [C,A0capB,AcapB0]; [C,K,L,L0,R,R0]; orders; \|A/A0\|,\|B/B0\| | `[ [ 6, 24, 12 ], [ 6, 12, 2, 4, 6, 12 ], [ 2, 2, 2 ], [ 4, 4 ] ]` | agrees |
| grp.homs.pair-butterflies-in-z-and-s4 | Case 2: \|A\|, V normal in A, B0 normal in B; C; A0capB; AcapB0 | `[ 8, true, true, [ (), (1,3) ], [ () ], [ () ] ]` | agrees |
| grp.homs.pair-butterflies-in-z-and-s4 | Case 2: L=A? L0=V? R=B? R0=B0? sizes C,K,L,L0,R,R0 | `[ true, true, true, true, [ 2, 1, 8, 4, 6, 3 ] ]` | agrees |
| grp.homs.pair-butterflies-in-z-and-s4 | (13) outside V and outside B0; 6 outside 4Z and 12Z | `[ true, true, true, true ]` | agrees |
| grp.homs.eg-butterfly-sign-in-s4 | C=B? A0capB, AcapB0=B0? K=B0? L=S4? L0=A4? R=B? R0=B0? | `[ true, [ () ], true, true, true, true, true, true ]` | agrees |
| grp.homs.eg-butterfly-sign-in-s4 | (12) odd: SignPerm | `-1` | agrees |
| grp.homs.eg-butterfly-two-sylows-in-s4 | \|P\|,\|Q\|, PcapQ=V, Z(P), Z(Q), Q listed | `[ 8, 8, true, true, true, true ]` | agrees |
| grp.homs.eg-butterfly-two-sylows-in-s4 | first: C=V? A0capB=A0? AcapB0; K=A0? L=V? L0=A0? R=V? R0=A0? | `[ true, true, [ () ], true, true, true, true, true ]` | agrees |
| grp.homs.eg-butterfly-two-sylows-in-s4 | second: AcapB0=B0? K=V=C? L0=V=L? R0=V=R? | `[ true, true, true, true ]` | agrees |
| grp.homs.eg-butterfly-gcd-lcm / x.grp.homs.butterfly.15(b,d) | a\|a'<=60, b\|b'<=60: #cases, identity failures, v_p rule failures, triviality-criterion failures | `[ 68121, 0, 0, 0 ]` | agrees |
| grp.homs.eg-butterfly-gcd-lcm | case (2,8,3,12) three numbers | `[ 2, 2, 2 ]` | agrees |
| grp.homs.false-butterfly-without-normality | W1: (12) normal in S3? L; \|L\|; L subgroup? | `[ false, [ (), (1,2), (1,3,2), (1,3) ], 4, false ]` | agrees |
| grp.homs.false-butterfly-without-normality | W2: L=S3? L0=A0? (13)(12)(13)^-1 lesson; L0 normal in L? K=A0? K normal in C? | `[ true, true, (2,3), false, true, false ]` | agrees |
| grp.homs.false-intersection-distributes | X cap YZ = X? \|(XcapY)(XcapZ)\| | `[ true, 1 ]` | agrees |
| grp.homs.false-intersection-distributes | Dedekind law (Z<=X) over all subgroups of S4: failures | `0` | agrees |
| grp.homs.false-butterfly-denominator | K; A0capB0; \|C/(A0capB0)\|; wing orders | `[ 12, 24, 4, [ 2, 2, 2 ] ]` | agrees |
| grp.homs.false-wing-is-whole-quotient | \|A/A0\|,\|B/B0\| case 1; \|S4/V\|, \|S3/A3\| | `[ 4, 4, 6, 2 ]` | agrees |
| grp.homs.false-lower-wing-normal-in-a | C, K, L0, L; K normal in S3? | `[ [ (), (1,2) ], [ (), (1,2) ], [ (), (1,2) ], [ (), (1,2) ], false ]` | agrees |
| x.grp.homs.butterfly.01 | [C,K,L,L0,R,R0]; orders; \|A/A0\|,\|B/B0\|; A0capB, AcapB0 | `[ [ 30, 60, 6, 12, 10, 20 ], [ 2, 2, 2 ], [ 12, 4 ], 180, 120 ]` | agrees |
| x.grp.homs.butterfly.02 | (a) C=T,K=e,L=A4,L0=V,R=T,R0=e; sizes | `[ true, true, true, true, true, true, [ 3, 1, 12, 4, 3, 1 ] ]` | agrees |
| x.grp.homs.butterfly.02 | (b) C=K=T, L=L0=A4, R=R0=T | `[ true, true, true ]` | agrees |
| x.grp.homs.butterfly.02 | (c) A0 normal in A4? conj (123) lesson; B=V: C=L=R=V, K=L0=R0=A0, all subgroups | `[ false, (1,4)(2,3), true, true, true ]` | agrees |
| x.grp.homs.butterfly.03 | \|D6\|, s r s^-1 = r^-1 (lesson) | `[ 12, true ]` | agrees |
| x.grp.homs.butterfly.03 | A0 normal; B subgroup and abelian | `[ true, true, true ]` | agrees |
| x.grp.homs.butterfly.03 | (a) C=B, K={e,s}, L=D6, L0={e,r2,r4,s,r2s,r4s}, R=B, R0={e,s} | `[ true, true, true, true, true, true ]` | agrees |
| x.grp.homs.butterfly.03 | (a) r^3 L0 = r L0 (lesson cosets), r^3 notin L0 | `[ true, true ]` | agrees |
| x.grp.homs.butterfly.03 | (b) C=B, K={e,r3}, L=D6, L0=<r>, R=B, R0={e,r3}; sL0 = 6 reflections | `[ true, true, true, true, true, true, true ]` | agrees |
| x.grp.homs.butterfly.04 | d for [C,K,L,L0,R,R0]; orders; g^2 notin L0,K,R0 | `[ [ 2, 6, 1, 3, 2, 6 ], [ 3, 3, 3 ], [ true, true, true ] ]` | agrees |
| x.grp.homs.butterfly.05 | (b) \|A0(AcapB)\|, \|B0(AcapB)\| | `[ 8, 6 ]` | agrees |
| x.grp.homs.butterfly.06 | (a) C=K=V, L0=L=V; V in A0 or B0? | `[ true, true, false ]` | agrees |
| x.grp.homs.butterfly.06 | (c) A0(A cap B0) = <(12)> normal in S3? conj | `[ false, (2,3) ]` | agrees |
| x.grp.homs.butterfly.07 | K; K normal in A? in B? conj by (14), by (12) (lesson) | `[ [ (), (1,3) ], false, false, (3,4), (2,3) ]` | agrees |
| x.grp.homs.butterfly.07 | # configurations with K normal in neither A nor B: S3, D4, S4 | `[ 0, 0, 300 ]` | agrees |
| x.grp.homs.butterfly.08 | (14)(23) in C cap L0; in B0? | `[ true, false ]` | agrees |
| grp.homs.butterfly-normality / butterfly-body-meets-wings / butterfly | all configurations in groups of order <=12: [# configs, # failures] | `[ 12484, 0 ]` | agrees |
| grp.homs.butterfly (sweep) | all configurations in S4: [# configs, # failures] | `[ 8649, 0 ]` | agrees |
| x.grp.homs.butterfly.12 | S4, all A0<=A, B0<=B (no normality): # configs, ratio failures | `[ 22500, 0 ]` | agrees |
| x.grp.homs.butterfly.06 | (b) sweep \|G\|<=15, A,A0,B,B0 normal: # configs, # failures | `[ 9044, 0 ]` | agrees |
| x.grp.homs.butterfly.11 / 13 | sweep \|G\|<=16: six subgroups as stated: failures (Ex11, Ex13) | `[ 0, 0 ]` | agrees |
| x.grp.homs.butterfly.15 | (a) wing orders for the five tuples; table lcm and gcd columns | `[ [ [ 2, 2, 2 ], 6, 24, 12, 12 ], [ [ 4, 4, 4 ], 2, 8, 16, 8 ], [ [ 9, 9, 9 ], 1, 9, 27, 9 ], [ [ 3, 3, 3 ], 6, 36, 54, 18 ], [ [ 2, 2, 2 ], 30, 180, 120, 60 ] ]` | agrees |
| x.grp.homs.butterfly.16 | (b) B0 normal in Q? conj by (1243) lesson; C; K; L; L0; R; R0 | `[ false, (2,3), [ (), (1,4)(2,3) ], [ () ], [ (), (1,4)(2,3) ], [ () ], [ (), (2,3), (1,4), (1,4)(2,3) ], [ (), (1,4) ] ]` | agrees |
| x.grp.homs.butterfly.16 | (b) coset (14)(23)B0 lesson | `[ (2,3), (1,4)(2,3) ]` | agrees |
| x.grp.homs.butterfly.16 | weak lemma in S4: # configs with C normalising A0,B0; # of those not butterfly configs; # failures | `[ 12729, 4080, 0 ]` | agrees |
| x.grp.homs.butterfly.16 | (c) A=B0=<(12)>, A0=B=e: C, K, K subset of C? | `[ [ () ], [ (), (1,2) ], false ]` | agrees |
| x.grp.homs.butterfly.17 | (a) C=B, K=e, L=S4, L0=V, R=B, R0=e; wings nonabelian | `[ true, true, true, true, true, true, true, true ]` | agrees |
| x.grp.homs.butterfly.17 | S4 configs with A<>B, A0<>e, nonabelian body: count; of those with B0<>e | `[ 4, 0 ]` | agrees |
| x.grp.homs.butterfly.17 | (b) subgroups of S4 of order >=6: # copies of S3, D8, A4, S4 | `[ 4, 3, 1, 1 ]` | agrees |
| x.grp.homs.butterfly.09 | V4, X=<ab>, Y=<a>, Z=<b>: X cap YZ = X; (X cap Y)(X cap Z) size | `[ true, 1 ]` | agrees |

### Discrepancies

None found.


## 09-automorphisms.md

Checked: 44 claims in 30 units. No discrepancy found in 44 claims. Not CAS-checkable: 25 of the lesson's 55 units. Of these, 22 are general proofs, theorems, definitions or prove/explore exercises (3 definition, 1 exercise/prove, 14 proof, 4 theorem), and 3 are units of other kinds, listed below with the reason.

Units of other kinds not checked:

- `grp.homs.eg-aut-of-z` (example): infinite group Z.
- `grp.homs.false-fixed-point-free-infinite` (false-statement): witness is an automorphism of Z, an infinite group.
- `x.grp.homs.automorphisms.07` (exercise/order-lines): order-lines of a proof about Aut(Q); infinite group.

Sweeps:
- Inn(G) is never cyclic unless trivial, and |Inn(G)| is never 2: |G| at most 64.
- Inversion and squaring automorphisms: |G| at most 32.
- Fixed-point-free automorphisms, Ex8, Ex9 and Ex13: |G| at most 32, one automorphism per conjugacy class of Aut(G).
- |Aut(D_n)| = n phi(n): n from 3 to 20. The Ex12 table: n from 2 to 8.
- The composition rule for the maps f_{k,j}: n from 3 to 8.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.homs.pair-s3-and-v4 | rows sigma: images of (12),(13),(23) under c_sigma | `[ [ (), [ (1,2), (1,3), (2,3) ] ], [ (1,2), [ (1,2), (2,3), (1,3) ] ], [ (1,3), [ (2,3), (1,3), (1,2) ] ], [ (2,3), [ (1,3), (1,2), (2,3) ] ], [ (1,2,3), [ (2,3), (1,2), (1,3) ] ], [ (1,3,2), [ (1,3), (2,3), (1,2) ] ] ]` | agrees |
| grp.homs.pair-s3-and-v4 | [\|Aut\|,\|Inn\|,\|Out\|] S3, V4; Aut(S3), Aut(V4) iso S3 | `[ [ 6, 6, 1 ], [ 6, 1, 6 ], [ 6, 1 ], [ 6, 1 ] ]` | agrees |
| grp.homs.aut-of-v4 / aut-of-s3 | Aut(V4) acts faithfully and fully on the 3 involutions; all autos of S3 inner | `[ 6, true ]` | agrees |
| grp.homs.aut-of-v4.proof-linear-algebra | \|Aut(C2^3)\| and \|GL(3,2)\|, 7*6*4 | `[ 168, 168, 168 ]` | agrees |
| grp.homs.inn-not-cyclic / x.grp.homs.automorphisms.10(b) | \|G\|<=64: G/Z cyclic but G nonabelian, or \|Inn\|=2: count | `0` | agrees |
| grp.homs.inversion-automorphism / x.grp.homs.automorphisms.15(a) | \|G\|<=32: inversion hom iff abelian, squaring hom iff abelian, squaring auto iff abelian odd: failures | `0` | agrees |
| x.grp.homs.automorphisms.02 | (c) min \|Inn(G)\| over nonabelian \|G\|<=32 | `4` | agrees |
| grp.homs.fixed-point-free-automorphism | \|G\|<=32: part 1 failures, part 2 failures | `[ 0, 0 ]` | agrees |
| x.grp.homs.automorphisms.13 | \|G\|<=32: automorphism inverting >3/4 of G with G nonabelian: count | `0` | agrees |
| x.grp.homs.automorphisms.08 | \|G\|<=32: Aut cyclic but G nonabelian: count | `0` | agrees |
| x.grp.homs.automorphisms.09 | \|G\|<=32: orders of groups with trivial Aut | `[ 1, 2 ]` | agrees |
| grp.homs.eg-aut-of-d4 | s r s^-1 = r^-1; classes = expected; Z = {e,r^2}; \|Aut\|,\|Inn\|,\|Out\| | `[ true, true, true, [ 8, 4, 2 ] ]` | agrees |
| grp.homs.eg-aut-of-d4 | tau hom & bijective; tau(s)=rs; tau(s) conj to s?; tau^2 = c_r | `[ true, true, true, false, true ]` | agrees |
| grp.homs.eg-aut-of-d4 | Aut(D4) iso D4 | `true` | agrees |
| grp.homs.eg-out-small-groups | [\|Aut\|,\|Inn\|,\|Out\|] for C2,C3,C4,V4,C5,C6,S3,D4,Q8,D5 | `[ [ 1, 1, 1 ], [ 2, 1, 2 ], [ 2, 1, 2 ], [ 6, 1, 6 ], [ 4, 1, 4 ], [ 2, 1, 2 ], [ 6, 6, 1 ], [ 8, 4, 2 ], [ 24, 4, 6 ], [ 20, 10, 2 ] ]` | agrees |
| grp.homs.eg-out-small-groups | Id of Out(Q8) and Aut(V4) (S3 = [6,1]) | `[ [ 6, 1 ], [ 6, 1 ] ]` | agrees |
| grp.homs.eg-out-small-groups | elements of order n in C_n, n=2..6 (exponents k) | `[ [ 1 ], [ 1, 2 ], [ 1, 3 ], [ 1, 2, 3, 4 ], [ 1, 5 ] ]` | agrees |
| grp.homs.eg-fixed-point-free | f(c)=a; fixed points; x^-1 f(x) for e,a,b,c = [e,c,a,b]; f^2 = id? | `[ true, 1, true, false ]` | agrees |
| grp.homs.eg-fixed-point-free | C5 inversion: fixed points | `1` | agrees |
| grp.homs.false-every-automorphism-inner | C3: inversion inner? | `false` | agrees |
| grp.homs.false-aut-of-abelian-is-abelian | fg(a) (lesson f after g), gf(a): expect c, b | `[ true, true ]` | agrees |
| grp.homs.false-aut-of-abelian-is-abelian | power maps on V4 k=1..4 distinct count | `2` | agrees |
| grp.homs.false-same-aut-same-group | Id Aut of C3,C4,C6; Aut(V4) iso Aut(S3) | `[ [ [ 2, 1 ], [ 2, 1 ], [ 2, 1 ] ], true ]` | agrees |
| grp.homs.false-automorphism-extends | W subgroup iso V4; autos of D4 with f(r^2)=s: count; all fix r^2 | `[ true, 0, true ]` | agrees |
| grp.homs.false-fixed-point-free-any-order | f(f(a)) = c; f(a) = a^-1? | `[ true, false ]` | agrees |
| grp.homs.false-aut-of-product | \|Aut(C2xC2)\|; \|Aut(C6)\| vs \|Aut C2\|*\|Aut C3\| | `[ 6, 2, 2 ]` | agrees |
| grp.homs.false-centreless-means-complete / x.grp.homs.automorphisms.05 | D5: s r s^-1=r^-1; \|Z\|; \|Aut\|; r->r^2,s->s is auto?, inner?; classes of rotations | `[ true, 1, 20, true, false, [ [ 1, 4 ], [ 2, 3 ] ] ]` | agrees |
| grp.homs.false-aut-not-cyclic | Aut(C3) Id; Out(D4) order | `[ [ 2, 1 ], 2 ]` | agrees |
| x.grp.homs.automorphisms.01 | relations i^2=j^2=k^2=-1, jk=i, ki=j, ji=-k | `[ true, true, true, true, true, true ]` | agrees |
| x.grp.homs.automorphisms.01 | c_g on i,j,k for g = i,j,k (signs); kernel; \|Inn\|; Inn elementary abelian | `[ [ [ "+", "-", "-" ], [ "-", "+", "-" ], [ "-", "-", "+" ] ], 2, 4, [ 4, 2 ] ]` | agrees |
| x.grp.homs.automorphisms.02 | (d) autos of S3 fixing (12): count; c_(12)((13)) | `[ 2, (2,3) ]` | agrees |
| x.grp.homs.automorphisms.04 | \|Aut\|, abelian?, fixed by all = {0, 2a}?, Aut iso D4 | `[ 8, false, true, true ]` | agrees |
| x.grp.homs.automorphisms.04 | alpha beta(a) = (1,1); beta alpha(a) = (3,1) | `[ true, true ]` | agrees |
| x.grp.homs.automorphisms.06 | rho auto, rho(k)=i, order 3, inner? | `[ true, true, 3, false ]` | agrees |
| x.grp.homs.automorphisms.10 | (a) Inn(D4), Inn(Q8), Inn(S3), Inn(S3xC2) Ids | `[ [ 4, 2 ], [ 4, 2 ], [ 6, 1 ], [ 6, 1 ] ]` | agrees |
| x.grp.homs.automorphisms.10 | # involutions D4, Q8 | `[ 5, 1 ]` | agrees |
| x.grp.homs.automorphisms.11 | \|Aut(Q8)\|; Out Id; # order-4 elements | `[ 24, [ 6, 1 ], 6 ]` | agrees |
| x.grp.homs.automorphisms.12 | n=2..8: [\|Aut D_n\|, \|Out D_n\|, n*phi(n), phi(n)/2 or phi(n)] | `[ [ 6, 6, 2, 1 ], [ 6, 1, 6, 1 ], [ 8, 2, 8, 2 ], [ 20, 2, 20, 2 ], [ 12, 2, 12, 2 ], [ 42, 3, 42, 3 ], [ 32, 4, 32, 4 ] ]` | agrees |
| x.grp.homs.automorphisms.12 | n=3..20: \|Aut D_n\| = n phi(n) failures | `0` | agrees |
| x.grp.homs.automorphisms.12 | n=3..8: f_{k,j} are automorphisms and compose as stated: failures | `0` | agrees |
| x.grp.homs.automorphisms.13 | D4: # x with x = x^-1 | `6` | agrees |
| x.grp.homs.automorphisms.14 | \|Aut\| of C4, C2xC2, C6, C2xC3 | `[ 2, 6, 2, 2 ]` | agrees |
| x.grp.homs.automorphisms.15 | (b) assoc; (1,0,0)(0,1,0), (0,1,0)(1,0,0); square formula; cube trivial | `[ true, [ 1, 1, 1 ], [ 1, 1, 0 ], true, true ]` | agrees |
| x.grp.homs.automorphisms.15 | (c) V4 inversion = identity | `true` | agrees |

### Discrepancies

None found.


## 10-aut-of-cyclic.md

Checked: 43 claims in 35 units. No discrepancy found in 43 claims. Not CAS-checkable: 14 of the lesson's 49 units. Of these, 14 are general proofs, theorems, definitions or prove/explore exercises (1 exercise/prove, 12 proof, 1 theorem), and 0 are units of other kinds, listed below with the reason.

Sweeps (among others; each output row names its range):
- Odd primes p below 40.
- Ex13: n at most 2000.
- Ex18 and the cyclicity criterion for (Z/n)^x: n at most 1000.
- Ex8: n at most 10000.
- Ex11: n at most 1000.

These ranges were trimmed for time. The statements are about all n, which is not CAS-checkable.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.homs.pair-c5-and-c8 | mu_2, mu_3, mu_4 on 0..4; powers of 2 mod 5 | `[ [ [ 0, 2, 4, 1, 3 ], [ 0, 3, 1, 4, 2 ], [ 0, 4, 3, 2, 1 ] ], [ 2, 4, 3, 1 ] ]` | agrees |
| grp.homs.pair-c5-and-c8 | mod 8: k with mu_k bijective; squares of 3,5,7; 3*5 mod 8 | `[ [ 1, 3, 5, 7 ], [ 1, 1, 1 ], 7 ]` | agrees |
| grp.homs.pair-c5-and-c8 | solutions of k^2=1 mod 5, mod 8 | `[ [ 1, 4 ], [ 1, 3, 5, 7 ] ]` | agrees |
| grp.homs.primitive-root | powers of 3 mod 7; primitive root mod 8? | `[ [ 3, 2, 6, 4, 5, 1 ], fail ]` | agrees |
| grp.homs.aut-of-cyclic | n<=60: p_k bijective iff gcd(k,n)=1; \|Aut C_n\| = phi(n), abelian: failures | `0` | agrees |
| grp.homs.units-mod-n-decomposition | coprime m,n<=30: reduction is a bijection onto product of units: failures | `0` | agrees |
| grp.homs.powers-near-one / order-of-one-plus-p | p<=13, j<=4, u<=20, k<=4, e<=j+4: failures; 3^2 = 1+2^3 | `[ 0, true ]` | agrees |
| grp.homs.units-mod-odd-prime-power | odd p<40, e<=4: parts 1,2 failures; part 3 failures | `[ 0, 0 ]` | agrees |
| grp.homs.units-mod-power-of-two | units mod 2, mod 4; e=3..11 parts 2,3 failures | `[ [ 1 ], [ 1, 3 ], 0 ]` | agrees |
| grp.homs.cyclic-unit-groups | n<=1000: cyclic iff n in {1,2,4,p^e,2p^e}: failures | `0` | agrees |
| grp.homs.eg-units-table | n=1..20: [phi, abelian invariants (prime powers), least primitive root or fail] | `[ [ 1, 1, [ ], 1 ], [ 2, 1, [ ], 1 ], [ 3, 2, [ 2 ], 2 ], [ 4, 2, [ 2 ], 3 ], [ 5, 4, [ 4 ], 2 ], [ 6, 2, [ 2 ], 5 ], [ 7, 6, [ 2, 3 ], 3 ], [ 8, 4, [ 2, 2 ], fail ], [ 9, 6, [ 2, 3 ], 2 ], [ 10, 4, [ 4 ], 3 ], [ 11, 10, [ 2, 5 ], 2 ], [ 12, 4, [ 2, 2 ], fail ], [ 13, 12, [ 3, 4 ], 2 ], [ 14, 6, [ 2, 3 ], 3 ], [ 15, 8, [ 2, 4 ], fail ], [ 16, 8, [ 2, 4 ], fail ], [ 17, 16, [ 16 ], 3 ], [ 18, 6, [ 2, 3 ], 5 ], [ 19, 18, [ 2, 9 ], 2 ], [ 20, 8, [ 2, 4 ], fail ] ]` | agrees |
| grp.homs.eg-units-table | non-cyclic rows: <u> x <v> internal direct product: [n, ord u, ord v, \|<u><v>\| = phi] | `[ [ 8, 2, 2, true ], [ 12, 2, 2, true ], [ 15, 2, 4, true ], [ 16, 2, 4, true ], [ 20, 2, 4, true ] ]` | agrees |
| grp.homs.eg-units-table | n=15: powers of 2; +-2^i | `[ [ 2, 4, 8, 1 ], [ 1, 2, 4, 8, 14, 13, 11, 7 ] ]` | agrees |
| grp.homs.eg-units-table | non-cyclic n<=20 | `[ 8, 12, 15, 16, 20 ]` | agrees |
| grp.homs.eg-generator-mod-25 | ord 7 mod 5; 7^2 mod 25; ord 7 mod 25; 6^5, ord 6; 42 mod 25, ord 17; 7^4; 12^2,12^4,12^10 mod 25; ord 12 | `[ 4, 24, 4, [ 7776, 7776, 5 ], [ 17, 20 ], [ 2401, 2401 ], [ 19, 11, 24 ], 20 ]` | agrees |
| grp.homs.eg-units-mod-32 | ord 5; powers of 5; negatives; x^2=1; ord 3; 3 = -5^3? | `[ 8, [ 1, 5, 25, 29, 17, 21, 9, 13 ], [ 31, 27, 7, 3, 15, 11, 23, 19 ], [ 1, 15, 17, 31 ], 8, 3 ]` | agrees |
| grp.homs.false-aut-of-cyclic-is-cyclic | least n with Aut(C_n) noncyclic; least odd; elements of order 2 mod 15 | `[ 8, 15, [ 4, 11, 14 ] ]` | agrees |
| grp.homs.false-aut-of-abelian-is-units | \|Aut V4\| vs phi(4) | `[ 6, 2 ]` | agrees |
| grp.homs.false-decomposition-without-coprime | phi(4) vs phi(2)^2; phi(8) vs phi(2)phi(4); 3 mod 2, 3 mod 2 | `[ 2, 1, 4, 2, [ 1, 1 ] ]` | agrees |
| grp.homs.false-primitive-root-lifts | 8: ord mod 3, ord mod 9; g mod 9 with g = 2 mod 3 that fail; powers of 2,5 mod 9; 64 = 7*9+1 | `[ 2, 2, [ 8 ], [ 2, 4, 8, 7, 5, 1 ], [ 5, 7, 8, 4, 2, 1 ], true ]` | agrees |
| grp.homs.false-primitive-root-lifts | least prime p with a primitive root g in [1,p-1] that is not one mod p^2: [p, such g] | `[ 29, [ 14 ] ]` | agrees |
| grp.homs.false-units-of-product-cyclic | max order mod 15; invariants | `[ 4, [ 2, 4 ] ]` | agrees |
| grp.homs.false-two-plus-one-pattern | ord 3 mod 2,4,8 | `[ 1, 2, 2 ]` | agrees |
| x.grp.homs.aut-of-cyclic.01 | units mod 12 and orders; 5*7 mod 12 | `[ [ [ 1, 1 ], [ 5, 2 ], [ 7, 2 ], [ 11, 2 ] ], 11 ]` | agrees |
| x.grp.homs.aut-of-cyclic.02 | orders: 4 mod 243, 6 mod 125, 17 mod 64, 10 mod 81; 17^2 mod 64, 33^2 = 17*64+1 | `[ 81, 25, 4, 9, 33, true ]` | agrees |
| x.grp.homs.aut-of-cyclic.03 | n in 3..2000 with phi(n) odd | `[ ]` | agrees |
| x.grp.homs.aut-of-cyclic.04 | p odd <30, e<=3: x^2=1 mod p^e only +-1: failures; mod 8 solutions | `[ 0, [ 1, 3, 5, 7 ] ]` | agrees |
| x.grp.homs.aut-of-cyclic.05 | least primitive root mod 50, mod 54; 3^4 = 3*25+6; 5^2 mod 9 | `[ 3, 5, true, 7 ]` | agrees |
| x.grp.homs.aut-of-cyclic.06 | e=1..10: ord 2 mod 3^e = 2*3^(e-1): failures; powers of 2 mod 9 | `[ 0, [ 2, 4, 8, 7, 5, 1 ] ]` | agrees |
| x.grp.homs.aut-of-cyclic.07 | (Z/360)^x invariants; phi; # x^2=1; max order; 137 mod 8,9,5 and its order | `[ [ 2, 2, 2, 3, 4 ], 96, 16, 12, [ 1, 2, 2 ], 12 ]` | agrees |
| x.grp.homs.aut-of-cyclic.08 | n<=10000 with phi(n)=8, and invariants | `[ [ 15, [ 2, 4 ] ], [ 16, [ 2, 4 ] ], [ 20, [ 2, 4 ] ], [ 24, [ 2, 2, 2 ] ], [ 30, [ 2, 4 ] ] ]` | agrees |
| x.grp.homs.aut-of-cyclic.09 | (b) n<=40 whose proper divisors all give cyclic units but n not | `[ 8, 12, 15, 20, 21, 28, 33, 35, 39 ]` | agrees |
| x.grp.homs.aut-of-cyclic.09 | (a) n<=500 cyclic with a noncyclic divisor: count | `0` | agrees |
| x.grp.homs.aut-of-cyclic.10 | 9 = 1+2^2*2; e=3..12: ord 3 mod 2^e = 2^(e-2): failures | `[ true, 0 ]` | agrees |
| x.grp.homs.aut-of-cyclic.12 | p odd <60, e<=3: -1 square mod p^e iff p=1 mod 4: failures; -1 square mod 2, mod 4 | `[ 0, true, false ]` | agrees |
| x.grp.homs.aut-of-cyclic.13 | n<=2000 with u^2=1 for all units | `[ 1, 2, 3, 4, 6, 8, 12, 24 ]` | agrees |
| x.grp.homs.aut-of-cyclic.14 | abelian invariants realised as (Z/n)^x for n<=100, \|phi\|<=8: per order | `[ [ 2, [ [ 2 ] ] ], [ 4, [ [ 2, 2 ], [ 4 ] ] ], [ 6, [ [ 2, 3 ] ] ], [ 8, [ [ 2, 2, 2 ], [ 2, 4 ] ] ] ]` | agrees |
| x.grp.homs.aut-of-cyclic.15 | e=3..12: odd squares = 1 mod 8, each with 4 roots: failures | `0` | agrees |
| x.grp.homs.aut-of-cyclic.16 | 3<=n<400: Pi = -1 iff cyclic: failures; Pi mod 8, 105 = 13*8+1; Pi mod 9, 2240 = 249*9-1 | `[ 0, 105, true, 2240, true ]` | agrees |
| x.grp.homs.aut-of-cyclic.18 | (a) s(n) n=1..24 | `[ 1, 1, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 4, 4, 2, 2, 2, 4, 4, 2, 2, 8 ]` | agrees |
| x.grp.homs.aut-of-cyclic.18 | (b,c) formula 2^r t for n<=1000: failures; (d) s(n)<=2 iff cyclic n<=1000: failures | `[ 0, 0 ]` | agrees |
| x.grp.homs.aut-of-cyclic.19 | odd p<50: lift count and total count failures; p=5,g=2: lifts that are primitive roots mod 25; total mod 25 | `[ 0, [ 2, 12, 17, 22 ], 8 ]` | agrees |
| x.grp.homs.aut-of-cyclic.11 | n<=1000 divisible by two different odd primes with (Z/n)^x cyclic: count | `0` | agrees |

### Discrepancies

None found.


## 11-characteristic-subgroups.md

Checked: 36 claims in 28 units. No discrepancy found in 36 claims. Not CAS-checkable: 21 of the lesson's 49 units. Of these, 20 are general proofs, theorems, definitions or prove/explore exercises (2 definition, 2 exercise/prove, 10 proof, 6 theorem), and 1 are units of other kinds, listed below with the reason.

Units of other kinds not checked:

- `grp.homs.false-invariant-means-fixed` (false-statement): witness is in (Q,+), an infinite group.

Sweeps:
- Minimal witnesses: all groups of order at most 8, 12 or 15, as each claim states.
- Normal Hall subgroups are characteristic: |G| at most 32.
- G^n: |G| at most 15.
- Ex6 and Ex12: |G| at most 40. Reduced for time.
- Ex2(d) and Ex5: |G| at most 24.
- Ex13: |G| at most 16, except C2^4. Its 2^16 endomorphisms made the fully-invariant test too slow, so C2^4 was not checked.
- Ex15(c): |G| at most 32.
- Ex16: abelian groups of order at most 64.
- Ex8: |G| at most 48.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.homs.pair-rotations-and-cubes | D4 element orders [e,r,r2,r3,s,rs,r2s,r3s]; cyclic subgroups of order 4 | `[ [ 1, 4, 2, 4, 2, 2, 2, 2 ], 1 ]` | agrees |
| grp.homs.pair-rotations-and-cubes | tau bijective; tau(<s>) = {e,rs}; tau(K1) = K2; tau(K2) = K1; <r> char | `[ true, true, true, true, true ]` | agrees |
| grp.homs.pair-rotations-and-cubes | S3: {x : x^3=e}; (13)(12)(13) lesson | `[ [ (), (1,2,3), (1,3,2) ], (2,3) ]` | agrees |
| grp.homs.eg-six-small-groups | [\|Aut\|, #subs, #normal, #char, #fully inv, orders of char] for V4, C4, S3, D4, Q8, A4 | `[ [ 6, 5, 5, 2, 2, [ 1, 4 ] ], [ 2, 3, 3, 3, 3, [ 1, 2, 4 ] ], [ 6, 6, 3, 3, 3, [ 1, 3, 6 ] ], [ 8, 10, 6, 4, 3, [ 1, 2, 4, 8 ] ], [ 24, 6, 6, 3, 3, [ 1, 2, 8 ] ], [ 24, 10, 3, 3, 3, [ 1, 4, 12 ] ] ]` | agrees |
| grp.homs.eg-six-small-groups | D4: squares = {e,r^2}; A4^3 = V; # subgroups of A4 by order; (12)(34) conj (123) lesson | `[ true, true, [ [ 1, 1 ], [ 2, 3 ], [ 3, 4 ], [ 4, 1 ], [ 12, 1 ] ], (1,4,2) ]` | agrees |
| grp.homs.eg-alternating-four | conj by (123) of (12)(34),(14)(23),(13)(24); C_A4(V); Aut(V) order | `[ [ (1,4)(2,3), (1,3)(2,4), (1,2)(3,4) ], true, 6 ]` | agrees |
| grp.homs.eg-dihedral-and-quaternion | Q8: three cyclic subgroups of order 4 permuted by an automorphism (orbit size) | `3` | agrees |
| grp.homs.eg-n-over-c-in-d4 | rows <r>, Z, <s>, K1: [N=expected, C=expected, \|N/C\|, \|Aut H\|] | `[ [ true, true, 2, 2 ], [ true, true, 1, 1 ], [ true, true, 1, 1 ], [ true, true, 2, 6 ] ]` | agrees |
| grp.homs.false-normal-is-characteristic / x.grp.homs.characteristic-subgroups.14(a) | \|G\|<=8 with a normal non-characteristic subgroup (IdGroups) | `[ [ 4, 2 ], [ 8, 2 ], [ 8, 3 ], [ 8, 4 ], [ 8, 5 ] ]` | agrees |
| grp.homs.false-normality-transitive | \|G\|<=8 with H normal in K normal in G, H not normal in G | `[ [ 8, 3 ] ]` | agrees |
| grp.homs.false-normality-transitive | D4: <s> normal in K1, K1 normal, <s> normal in D4?; r s r^-1 lesson = r^2 s | `[ true, true, false, true ]` | agrees |
| grp.homs.false-normal-in-characteristic | \|G\|<=12 with H normal in K char in G, H not normal in G (IdGroups) | `[ [ 12, 3 ] ]` | agrees |
| grp.homs.false-normal-in-characteristic | A4: V char; (123)<(12)(34)>(123)^-1 lesson | `[ true, (1,4)(2,3) ]` | agrees |
| grp.homs.false-characteristic-is-fully-invariant / x.grp.homs.characteristic-subgroups.14(b) | \|G\|<=15 with a char subgroup not fully invariant (IdGroups) | `[ [ 8, 3 ], [ 12, 4 ] ]` | agrees |
| grp.homs.false-characteristic-is-fully-invariant | phi(r)=phi(s)=s is a hom with kernel K2; phi(<r>) | `[ true, true, [ (), (2,4) ] ]` | agrees |
| grp.homs.false-characteristic-is-fully-invariant | \|G\|<=12 whose centre is not fully invariant (IdGroups); C2xS3 Id | `[ [ [ 12, 4 ] ], [ 12, 4 ] ]` | agrees |
| grp.homs.false-coprime-without-normal | <(12)> normal in S3?; # subgroups of order 2; \|<(12)><(13)>\| (set product); C4: <b^2> char | `[ false, 3, 4, true ]` | agrees |
| grp.homs.false-n-over-c-is-aut | V4 in V4: \|N/C\|, \|Aut V4\| | `[ 1, 6 ]` | agrees |
| grp.homs.normal-hall-characteristic | \|G\|<=32: H normal, gcd(\|H\|,[G:H])=1: H = {g^m=e} and char: failures | `0` | agrees |
| grp.homs.power-subgroup-fully-invariant | \|G\|<=15, n=2,3,4: G^n fully invariant: failures | `0` | agrees |
| x.grp.homs.characteristic-subgroups.06 / 12 | \|G\|<=40: normal of order 2 not central; normal of order p (no smaller prime divides \|G\|) not central | `[ 0, 0 ]` | agrees |
| x.grp.homs.characteristic-subgroups.01 | # x^2=e in D4, Q8, C2xC4; subgroup?; char? | `[ [ 6, false, "-" ], [ 2, true, true ], [ 4, true, true ] ]` | agrees |
| x.grp.homs.characteristic-subgroups.01 | D4 involutions set = {e,r2,s,rs,r2s,r3s} | `true` | agrees |
| x.grp.homs.characteristic-subgroups.02 | (c) Z(D4) char in K1?; (d) \|G\|<=24: H,K char => HcapK, HK char: failures | `[ false, 0 ]` | agrees |
| x.grp.homs.characteristic-subgroups.03 | (a) A3 char S3; (b) <(12)> normal; (e) <r> char in D_n n=3..10; (f) in D_2 | `[ true, false, [ true, true, true, true, true, true, true, true ], false ]` | agrees |
| x.grp.homs.characteristic-subgroups.04 | C2xC4: # subgroups; char ones = {e,<b^2>,Omega,G}; fully inv = same | `[ 8, true, true ]` | agrees |
| x.grp.homs.characteristic-subgroups.05 | \|G\|<=24: intersection of index-n subgroups char: failures | `0` | agrees |
| x.grp.homs.characteristic-subgroups.07 | S4: [\|N\|,\|C\|,\|N/C\|,\|Aut H\|] for V, <(1234)>, <(123)>; N(<(1234)>) = <(1234),(13)>; N(<(123)>) = Sym{1,2,3} | `[ [ [ 24, 4, 6, 6 ], [ 8, 4, 2, 2 ], [ 6, 3, 2, 2 ] ], true, true, true ]` | agrees |
| x.grp.homs.characteristic-subgroups.09 | C2xS3: Z = C2 x 1; psi hom; psi(t) central?; psi(t) commutes with (e,(13))? | `[ true, true, false, false ]` | agrees |
| x.grp.homs.characteristic-subgroups.11 | (a) C2xC2 swap moves C2x1; (b) A x 1 char for all A of order <=8, B of order <=9, coprime orders | `[ true, true ]` | agrees |
| x.grp.homs.characteristic-subgroups.13 | (b) \|G\|<=16 (except C2^4): H char, K/H char => K char: failures | `0` | agrees |
| x.grp.homs.characteristic-subgroups.15 | (a) \|G^2\|, \|G^3\| for S3, D4, Q8, A4, S4; (b) squares form a subgroup? | `[ [ 3, 6, true ], [ 2, 8, true ], [ 2, 8, true ], [ 12, 4, false ], [ 12, 24, true ] ]` | agrees |
| x.grp.homs.characteristic-subgroups.15 | (c) \|G\|<=32, n=2..4: G/G^n has exponent \| n and G^n least such normal: failures | `0` | agrees |
| x.grp.homs.characteristic-subgroups.16 | abelian \|G\|<=64: every subgroup char iff cyclic: failures | `0` | agrees |
| grp.homs.false-characteristic-through-normal | V4, H=K=<a>: K normal in V4; H char in K; H char in V4 | `[ true, true, false ]` | agrees |
| x.grp.homs.characteristic-subgroups.08 | sweep \|G\|<=48: N cyclic normal, some commutator not centralising N: count | `0` | agrees |

### Discrepancies

None found.


## 12-simple-groups.md

Checked: 33 claims in 26 units. No discrepancy found in 33 claims. Not CAS-checkable: 21 of the lesson's 47 units. Of these, 15 are general proofs, theorems, definitions or prove/explore exercises (2 definition, 10 proof, 3 theorem), and 6 are units of other kinds, listed below with the reason.

Units of other kinds not checked:

- `grp.homs.eg-extension-closed-classes` (example): statements about whole classes of groups, some infinite; no single computation.
- `grp.homs.false-every-group-has-maximal-normal` (false-statement): witness is (Q,+), an infinite group.
- `grp.homs.false-closed-class-without-quotients` (false-statement): witness is Z x C2 and the torsion-free class; infinite group.
- `x.grp.homs.simple-groups.07` (exercise/order-lines): order-lines of a general proof about torsion groups; no computation.
- `x.grp.homs.simple-groups.08` (exercise/fill-step): fill-step in a proof about divisible groups; infinite groups.
- `x.grp.homs.simple-groups.09` (exercise/find-flaw): find-flaw; the counterexample group is infinite.

Sweeps, reduced for time from larger first attempts:
- Maximal normal subgroups: |G| at most 40.
- Exactly two maximal subgroups: |G| at most 32.
- Unique maximal subgroup: |G| at most 48.
- Ex3, p-groups: order at most 100.
- Ex10(d): |G| at most 48.
- Ex11: |G| at most 60.
- Ex12: |G| at most 32.
- Ex13: groups of order at most 12.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.homs.pair-z12-and-s4-tops | Z/12: for N=<2>,<3>,<4>: [# subgroups containing N, \|G/N\|, G/N cyclic] | `[ [ 2, 2, true ], [ 2, 3, true ], [ 3, 4, true ] ]` | agrees |
| grp.homs.pair-z12-and-s4-tops | S4: normal subgroup orders; for N=A4,V4,1: [# normal containing N, \|G/N\|]; S4/V4 Id | `[ [ 24, 12, 4, 1 ], [ [ 2, 2 ], [ 3, 6 ], [ 4, 24 ] ], [ 6, 1 ] ]` | agrees |
| grp.homs.maximal-normal-subgroup | \|G\|<=40: M maximal normal iff G/M simple: failures | `0` | agrees |
| grp.homs.two-maximal-normal | \|G\|<=32: parts 1-3 failures | `0` | agrees |
| grp.homs.two-maximal-normal | C4 x C3: M=C4x1, N=1xC3: MN=G; trivial maximal normal in C4? | `[ 12, false ]` | agrees |
| grp.homs.unique-maximal-subgroup | \|G\|<=48: exactly one maximal subgroup iff cyclic of prime-power order >1: failures | `0` | agrees |
| grp.homs.eg-simple-groups-and-non-examples | simple?: S3,S4,S5,S6; D_n n=2..8; Q8; A4; A5; PSL(2,7) order; nonabelian simple \|G\|<60 | `[ [ false, false, false, false ], [ false, false, false, false, false, false, false ], false, false, true, 168, 0 ]` | agrees |
| grp.homs.eg-simple-groups-and-non-examples | PSL(2,2), PSL(2,3) simple?; PSL(2,q) simple for q=4,5,7,8,9 | `[ false, false, [ true, true, true, true, true ] ]` | agrees |
| grp.homs.eg-maximal-normal-in-small-groups | [#normal, orders of maximal normal, Ids of simple quotients] for Z12, S3, D4, Q8, S4, A5 | `[ [ 6, [ 4, 6 ], [ [ 3, 1 ], [ 2, 1 ] ] ], [ 3, [ 3 ], [ [ 2, 1 ] ] ], [ 6, [ 4, 4, 4 ], [ [ 2, 1 ], [ 2, 1 ], [ 2, 1 ] ] ], [ 6, [ 4, 4, 4 ], [ [ 2, 1 ], [ 2, 1 ], [ 2, 1 ] ] ], [ 4, [ 12 ], [ [ 2, 1 ] ] ], [ 2, [ 1 ], [ [ 60, 5 ] ] ] ]` | agrees |
| grp.homs.eg-maximal-normal-in-small-groups | D4 maximal normal = {<r>, <r^2,s>, <r^2,rs>}; pairwise meet = <r^2>; Z12: <2> cap <3> = <6>, quotient order | `[ true, true, true ]` | agrees |
| grp.homs.false-simple-has-no-subgroups | A5 orders of (12)(34),(123),(12345); A4 in A5 simple?; (345)(123)(345)^-1 lesson | `[ [ 2, 3, 5 ], false, (1,2,4) ]` | agrees |
| grp.homs.false-maximal-subgroup-is-normal | <(12)> maximal in S3? normal?; (13)(12)(13)^-1; least order with a non-normal maximal subgroup | `[ true, false, (2,3), 6 ]` | agrees |
| grp.homs.false-extension-determined-by-ends | C4/<c^2>, V4/<a> orders; C4 iso V4?; C6, S3 both have normal C3 with quotient C2 | `[ 2, 2, false, [ true, true ] ]` | agrees |
| grp.homs.false-simple-quotient-unique | C6: orders of maximal normal subgroups and quotient orders | `[ [ 2, 3 ], [ 3, 2 ] ]` | agrees |
| grp.homs.false-closed-class-without-extensions | S3: \|<(12)>A3\|; (12)(13), (13)(12) lesson | `[ 6, (1,3,2), (1,2,3) ]` | agrees |
| grp.homs.false-two-maximal-subgroups-product | S3: \|<(12)><(13)>\| set product | `4` | agrees |
| x.grp.homs.simple-groups.01 | simple: C2,C3,C5,C7; S3 | `[ [ true, true, true, true ], false ]` | agrees |
| x.grp.homs.simple-groups.02 | (a) C36 max normal = <g^2>,<g^3>; (b) D6 normal orders; max normal = {<r>,<r^2,s>,<r^2,rs>}; (c) A4 max normal = V4 | `[ true, [ 1, 2, 3, 6, 6, 6, 12 ], true, true, [ 6, 1 ], [ 4, 2 ] ]` | agrees |
| x.grp.homs.simple-groups.03 | (b) p-groups of order p^k, k>=2, <=100 that are simple: count | `0` | agrees |
| x.grp.homs.simple-groups.04 | (a) least order of witness; (b) least order of nonabelian witness | `[ 4, 6 ]` | agrees |
| x.grp.homs.simple-groups.05 | (a) \|Hom(A5,S4)\|; (b) image sizes of Hom(A5,S5) | `[ 1, [ 1, 60 ] ]` | agrees |
| x.grp.homs.simple-groups.06 | (a) is V4 cyclic?; (c) does every x in C4 have x^2 = e?; (d) is 6 a prime power? | `[ false, false, false ]` | agrees |
| x.grp.homs.simple-groups.10 | (a) S3 max normal count; (b) A5 nonabelian: (123)(12)(45), (12)(45)(123) lesson; (d) finite \|G\|<=48 with exactly two maximal subgroups noncyclic: count; C6 max sub orders | `[ 1, (1,3)(4,5), (2,3)(4,5), 0, [ 3, 2 ] ]` | agrees |
| x.grp.homs.simple-groups.11 | \|G\|<=60: simple iff every nonidentity class generates G: failures | `0` | agrees |
| x.grp.homs.simple-groups.12 | 1<\|G\|<=32: exactly one max normal iff not MN with M,N proper normal: failures | `0` | agrees |
| x.grp.homs.simple-groups.13 | groups of order <=12 with the property (IdGroups); A4 Id; Dic3 = SmallGroup(12,1) | `[ [ [ 12, 1 ], [ 12, 3 ] ], [ 12, 3 ], "C3 : C4" ]` | agrees |
| x.grp.homs.simple-groups.13 | A4: (123) conj of (12)(34) lesson | `(1,4) (2,3)` | agrees |
| x.grp.homs.simple-groups.13 | Dic3 by pairs: Id; normal subgroup orders; property holds | `[ [ 12, 1 ], [ 1, 2, 3, 6, 12 ], true ]` | agrees |
| x.grp.homs.simple-groups.14 | V4: \|G/D\| vs 2^3; C30: three max normal of index 2,3,5 with D trivial | `[ 4, 8, [ [ 2, 3, 5 ], 1 ] ]` | agrees |
| x.grp.homs.simple-groups.15 | (d) O_2 orders for S3, S4, D4, A5 | `[ 1, 4, 8, 1 ]` | agrees |
| x.grp.homs.simple-groups.16 | (a) # maximal normal subgroups of D_n, n=1..12; index 2 always | `[ [ 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3 ], true ]` | agrees |
| x.grp.homs.simple-groups.16 | S_n n=2..6: # maximal normal subgroups | `[ 1, 1, 1, 1, 1 ]` | agrees |
| x.grp.homs.simple-groups.17 | C2xC2 # maximal subgroups; elementary abelian 2^k, k=1..4: # maximal = 2^k-1 | `[ 3, [ [ 1, 1 ], [ 3, 3 ], [ 7, 7 ], [ 15, 15 ] ] ]` | agrees |

### Discrepancies

None found.

## The cluster's checks/*.py, read after the claims were taken

All twelve scripts in `lessons/groups/homomorphisms/checks/` were run with `python3 -I`. Each finished, and none had a failed assertion.

**Coverage of the `script` marker.** 193 units carry `check=attacked,script` and 330 carry `check=attacked`. Every one of the 193 is named in some script's output. Some lines in the output qualify their claim, as "instances only", "witness only", "table only" or "part (d) only". Every unit named on such a line carries `check=attacked` alone, not `script`. So no unit claims more script coverage than it has.

**Values.** The assertions that state a value were compared with the lesson text and with the GAP values above. The pattern was `== <number>`, `== [<numbers>]`, `== (<numbers>)` or `== "<name>"`, read under each unit's heading, in all twelve scripts. Examples that agree:
- `butterfly.py`, x.grp.homs.butterfly.01: (C, A0∩B, A∩B0, K, L, L0, R, R0) = (30, 180, 120, 60, 6, 12, 10, 20).
- `aut_of_cyclic.py`:
  - (29, 14) for the first primitive root that does not lift;
  - witnesses 8, 12, 15;
  - 137 has order 12 mod 360.
- `automorphisms.py`: |Out(D_n)| = φ(n)/2 for odd n and φ(n) for even n.
- `characteristic_subgroups.py`: only witnesses D4 and C2×S3.
- `simple_groups.py`: the table 1, 3, 1, 3, ... for Ex16.
- `maps_from_cyclic.py`:
  - 16 homomorphisms C4 → S4, 6 of them injective, 13 distinct images;
  - |Hom(C_n, S3)| = 1, 4, 3, 4, 1, 6, ...;
  - 18 commuting pairs and 48 commuting triples in S3.
- `isomorphisms.py`: 10 subgroups of D4 and 6 of Q8; 30 subgroups of S4.
- `first_isomorphism.py`:
  - |Hom(S3,C6)| = 2, |Hom(D4,C4)| = 4, |Hom(A4,C6)| = 3;
  - 8 automorphisms of C4×C2, all fixing a^2.
- `kernels_and_projections.py`: 16 unions of cosets of N in D4, 5 of them subgroups.
- `second_isomorphism.py`: (lcm, gcd, product) for (4, 6, 10) = (60, 2, 240), and 480 on both sides.
- `correspondence.py`:
  - subgroups of Z/36 above ⟨12⟩ of orders 36, 18, 12, 9, 6, 3, with images 12, 6, 4, 3, 2, 1;
  - |G/H| = 16 and |K/H| = 4 in Ex2;
  - 2, 5, 6, 10 subgroups of D_1..D_4.

No disagreement between a script and its lesson was found.

Limits of this comparison:
- It covered the assertions that state literal values.
- Assertions that compare two computed sets, and the scripts' helper code, were not reviewed line by line.
- The scripts were not checked to be computing on the same group or elements that the lesson names, beyond the units sampled above.

## Not checked

Ranges dropped because the computation did not finish in the time allowed:
- lesson 05, Ex11 for |G| from 25 to 32;
- lesson 05, Ex15 for |G| = 16;
- lesson 08, Ex6(b) for |G| from 16 to 24;
- lesson 11, Ex13 for C2^4.

Other sweeps were narrowed for time to the ranges stated in each lesson's section. Lesson 01, Ex9(c), on endomorphisms of finite groups, is swept only up to order 12: at order 30 it took over three minutes.
