# cosets: findings

Script: `lessons/audit/cas/cosets.g`. Run: `timeout 900 gap -q cosets.g < /dev/null`. Lessons: `lessons/groups/cosets/01-cosets.md` to `13-quotient-by-centre.md`.

Conventions as in `README.md`: permutations compose right to left (the lesson's product is computed with the helper `M`, so `M(a,b)` is GAP's `b*a`); the lesson's conjugate g x g^-1 is `Cj(g,x)`; `D_n` has order 2n, with r = (1,2,3,4) and s = (2,4) in D_4; matrices multiply as written. GAP's `P^g` is the product g^-1*P*g in GAP's left-to-right order, which under right-to-left composition is the lesson's g P g^-1. One check in lesson 10 was first written with the wrong direction and was corrected before comparison (see Notes).

Each line of the GAP output is one check; one line often covers several numbers or a sweep. "Claims checked" below counts output lines. Sweeps over `AllSmallGroups` give their order range in the Claim column. Verdict "agrees" means the computed value was compared by hand with the lesson text and matched. This is no discrepancy found, not a proof of the lesson.


## 01-cosets.md

Checked: 71 claims in 20 units. Not CAS-checkable: 14 units (listed below the table), plus 19 theorem, proof and definition units, which are general statements. No discrepancy found in 71 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.cosets.pair-residues-and-s3 | (13)(12),(23)(12),(12)(13),(12)(23) | `[ (1,2,3), (1,3,2), (1,3,2), (1,2,3) ]` | agrees |
| grp.cosets.pair-residues-and-s3 | left cosets of <(12)> via (13),(23) | `[ [ (1,2,3), (1,3) ], [ (2,3), (1,3,2) ] ]` | agrees |
| grp.cosets.pair-residues-and-s3 | right cosets of <(12)> via (13),(23) | `[ [ (1,3,2), (1,3) ], [ (2,3), (1,2,3) ] ]` | agrees |
| grp.cosets.pair-residues-and-s3 | (123)H=(13)H, (132)H=(23)H, H(123)=H(23), H(132)=H(13) | `[ true, true, true, true ]` | agrees |
| grp.cosets.pair-residues-and-s3 | Z: 1+3Z=4+3Z=-2+3Z (residues mod 3) | `[ 1, 1, 1 ]` | agrees |
| grp.cosets.eg-cosets-in-s3 | subgroup [ (), (1,2) ] left | `[ [ (), (1,2) ], [ (2,3), (1,3,2) ], [ (1,2,3), (1,3) ] ]` | agrees |
| grp.cosets.eg-cosets-in-s3 | subgroup [ (), (1,2) ] right | `[ [ (), (1,2) ], [ (2,3), (1,2,3) ], [ (1,3,2), (1,3) ] ]` | agrees |
| grp.cosets.eg-cosets-in-s3 | sets that are both left and right cosets | `[ [ (), (1,2) ] ]` | agrees |
| grp.cosets.eg-cosets-in-s3 | subgroup [ (), (1,3) ] left | `[ [ (), (1,3) ], [ (2,3), (1,2,3) ], [ (1,2), (1,3,2) ] ]` | agrees |
| grp.cosets.eg-cosets-in-s3 | subgroup [ (), (1,3) ] right | `[ [ (), (1,3) ], [ (2,3), (1,3,2) ], [ (1,2), (1,2,3) ] ]` | agrees |
| grp.cosets.eg-cosets-in-s3 | sets that are both left and right cosets | `[ [ (), (1,3) ] ]` | agrees |
| grp.cosets.eg-cosets-in-s3 | subgroup [ (), (2,3) ] left | `[ [ (), (2,3) ], [ (1,2), (1,2,3) ], [ (1,3,2), (1,3) ] ]` | agrees |
| grp.cosets.eg-cosets-in-s3 | subgroup [ (), (2,3) ] right | `[ [ (), (2,3) ], [ (1,2), (1,3,2) ], [ (1,2,3), (1,3) ] ]` | agrees |
| grp.cosets.eg-cosets-in-s3 | sets that are both left and right cosets | `[ [ (), (2,3) ] ]` | agrees |
| grp.cosets.eg-cosets-in-s3 | subgroup [ (), (1,2,3), (1,3,2) ] left | `[ [ (), (1,2,3), (1,3,2) ], [ (2,3), (1,2), (1,3) ] ]` | agrees |
| grp.cosets.eg-cosets-in-s3 | subgroup [ (), (1,2,3), (1,3,2) ] right | `[ [ (), (1,2,3), (1,3,2) ], [ (2,3), (1,2), (1,3) ] ]` | agrees |
| grp.cosets.eg-cosets-in-s3 | sets that are both left and right cosets | `[ [ (), (1,2,3), (1,3,2) ], [ (2,3), (1,2), (1,3) ] ]` | agrees |
| grp.cosets.eg-cosets-in-s3 | (12)(13), (13)(12) | `[ (1,3,2), (1,2,3) ]` | agrees |
| grp.cosets.eg-cosets-in-d4 | \|D4\|, sr = r^3 s, s r s^-1 = r^-1 | `[ 8, true, true ]` | agrees |
| grp.cosets.eg-cosets-in-d4 | s r^k = r^-k s for k=0..3 | `[ true, true, true, true ]` | agrees |
| grp.cosets.eg-cosets-in-d4 | sR = reflections {s,rs,r^2s,r^3s} | `true` | agrees |
| grp.cosets.eg-cosets-in-d4 | left cosets of R = right cosets | `true` | agrees |
| grp.cosets.eg-cosets-in-d4 | Hr={r,r^3s}, Hr^2={r^2,r^2s}, Hr^3={r^3,rs} | `[ true, true, true ]` | agrees |
| grp.cosets.eg-cosets-in-d4 | left cosets of <s> that are right cosets (expect H, r^2H) | `[ [ (), (2,4) ], [ (1,3), (1,3)(2,4) ] ]` | agrees |
| grp.cosets.eg-cosets-in-d4 | r^2 commutes with s; r does not | `[ true, false ]` | agrees |
| grp.cosets.false-left-coset-is-right-coset | (13)H, H(13) for H=<(12)> | `[ [ (1,2,3), (1,3) ], [ (1,3,2), (1,3) ] ]` | agrees |
| grp.cosets.false-left-coset-is-right-coset | non-abelian groups of order <= 5 | `[  ]` | agrees |
| grp.cosets.false-left-coset-is-right-coset | (13)(12)(13)^-1 | `(2,3)` | agrees |
| grp.cosets.false-gh-to-hg-well-defined | aH=bH, Ha, Hb, a^-1b, ab^-1 | `[ true, [ (1,3,2), (1,3) ], [ (2,3), (1,2,3) ], (1,2), (2,3) ]` | agrees |
| grp.cosets.false-left-transversal-is-right-transversal | T left transv, right transv; T^-1, T^-1 right transv | `[ true, false, [ (), (1,2,3), (1,3) ], true ]` | agrees |
| grp.cosets.false-same-coset-same-square | aH=bH, a^2, b^2, b^2 in H, a^-1(a^-1 b)b | `[ true, (), (1,3,2), false, (1,3,2) ]` | agrees |
| grp.cosets.false-squares-are-the-product-set | squares, SS | `[ [ () ], [ (), (1,2,3), (1,3,2) ] ]` | agrees |
| grp.cosets.false-squares-are-the-product-set | Z: doubles of {1,2}, S+S | `[ [ 2, 4 ], [ 2, 3, 4 ] ]` | agrees |
| grp.cosets.false-translates-of-any-subset-partition | 1+{-1,0,1}, intersection with S | `[ [ 0, 1, 2 ], [ 0, 1 ] ]` | agrees |
| x.grp.cosets.cosets.01 | (a) cosets of <8> in Z/12 | `[ [ 0, 4, 8 ], [ 1, 5, 9 ], [ 2, 6, 10 ], [ 3, 7, 11 ] ]` | agrees |
| x.grp.cosets.cosets.01 | (b) units mod 15; 4*4 mod 15; cosets of {1,4} | `[ [ 1, 2, 4, 7, 8, 11, 13, 14 ], 1, [ [ 1, 4 ], [ 2, 8 ], [ 7, 13 ], [ 11, 14 ] ] ]` | agrees |
| x.grp.cosets.cosets.01 | (b) is {1,2,4,8} a transversal (distinct cosets count) | `2` | agrees |
| x.grp.cosets.cosets.02 | (a) KH | `[ (), (1,2), (1,2,3), (1,3) ]` | agrees |
| x.grp.cosets.cosets.02 | (b) KH/H and its size | `[ [ [ (), (1,2) ], [ (1,2,3), (1,3) ] ], 2 ]` | agrees |
| x.grp.cosets.cosets.02 | (c) KH closed under products | `false` | agrees |
| x.grp.cosets.cosets.02 | (d) HK; union of left cosets of H?; #left cosets meeting HK; HK = H u H(13) | `[ [ (), (1,2), (1,3,2), (1,3) ], false, 3, true ]` | agrees |
| x.grp.cosets.cosets.03 | (b) aH=bH, a^-1H, b^-1H, equal? | `[ true, [ (1,2,3), (1,3) ], [ (2,3), (1,3,2) ], false ]` | agrees |
| x.grp.cosets.cosets.03 | (d) aH=bH, acH, bcH, (12)(13) | `[ true, [ (1,2,3), (1,3) ], [ (2,3), (1,3,2) ], (1,3,2) ]` | agrees |
| x.grp.cosets.cosets.03 | (a),(c) hold for all G of order<=16, class reps H, a, b in aH, c | `true` | agrees |
| x.grp.cosets.cosets.05 | squares, SS, SSS, cubes, SS subgroup | `[ [ () ], [ (), (1,2,3), (1,3,2) ], [ (2,3), (1,2), (1,3) ], [ (1,2), (1,3) ], true ]` | agrees |
| x.grp.cosets.cosets.05 | (12)(123),(12)(132),(13)(123),(13)(132) | `[ (2,3), (1,3), (1,2), (2,3) ]` | agrees |
| x.grp.cosets.cosets.06 | (a) each order-4 subgroup of Q8: left cosets = right cosets; #cosets | `[ [ true, 2 ], [ true, 2 ], [ true, 2 ] ]` | agrees |
| x.grp.cosets.cosets.06 | (b) left cosets of <(123)> in A4 | `[ [ (2,4,3), (1,2)(3,4), (1,4,3) ], [ (2,3,4), (1,3)(2,4), (1,4,2) ], [ (1,2,4), (1,3,4), (1,4)(2,3) ] ]` | agrees |
| x.grp.cosets.cosets.06 | (b) right cosets | `[ [ (2,3,4), (1,2)(3,4), (1,3,4) ], [ (2,4,3), (1,2,4), (1,3)(2,4) ], [ (1,4,2), (1,4,3), (1,4)(2,3) ] ]` | agrees |
| x.grp.cosets.cosets.06 | (b) number of sets both left and right coset | `1` | agrees |
| x.grp.cosets.cosets.06 | (b) (12)(34)(123), (12)(34)(132), (123)(12)(34), (132)(12)(34) | `[ (2,4,3), (1,4,3), (1,3,4), (2,3,4) ]` | agrees |
| x.grp.cosets.cosets.06 | (b) V4 left and right transversal | `[ true, true ]` | agrees |
| x.grp.cosets.cosets.07 | (a) {e,(13),(132)} LT, RT | `[ true, false ]` | agrees |
| x.grp.cosets.cosets.07 | (b) A3 LT, RT | `[ true, true ]` | agrees |
| x.grp.cosets.cosets.07 | (c) {(12),(123),(132)} LT, RT | `[ true, true ]` | agrees |
| x.grp.cosets.cosets.07 | (d) #left transversals, #also right | `[ 8, 4 ]` | agrees |
| x.grp.cosets.cosets.09 | aH=bH, Ha, Hb, a^-1b, ab^-1, (a^-1b)^-1 = b^-1 a | `[ true, [ (1,3,2), (1,3) ], [ (2,3), (1,2,3) ], (1,2), (2,3), true ]` | agrees |
| x.grp.cosets.cosets.10 | (a) class of (13) under ab^-1 in H, vs left coset | `[ [ (1,3,2), (1,3) ], [ (1,2,3), (1,3) ] ]` | agrees |
| x.grp.cosets.cosets.10 | (c) finite S with SS=S is a subgroup, all subsets of groups of order<=8 | `true` | agrees |
| x.grp.cosets.cosets.14 | (a) S+(TnU), (S+T)n(S+U) | `[ [ 0, 1 ], [ 0, 1, 2 ] ]` | agrees |
| x.grp.cosets.cosets.14 | (b) H(TnU), HT n HU | `[ [ (1,3,2), (1,3) ], [ (), (1,2), (1,3,2), (1,3) ] ]` | agrees |
| x.grp.cosets.cosets.14 | (c) S with S(TnU)=STnSU for all T,U iff \|S\|=1 (S3, C4 exhaustively) | `true` | agrees |
| x.grp.cosets.cosets.15 | S3: orders of subgroups with gH=Hg for all g | `[ 1, 3, 6 ]` | agrees |
| x.grp.cosets.cosets.15 | D4: #subgroups, #with gH=Hg | `[ 10, 6 ]` | agrees |
| x.grp.cosets.cosets.15 | D4: named subgroups qualify: <r^2>, <r>, {e,r^2,s,r^2s}, {e,r^2,rs,r^3s} | `[ [ 2, true ], [ 4, true ], [ 4, true ], [ 4, true ] ]` | agrees |
| x.grp.cosets.cosets.15 | D4: reflection subgroups qualify | `[ false, false, false, false ]` | agrees |
| x.grp.cosets.cosets.20 | (a) r,rs: same left, same right | `[ true, false ]` | agrees |
| x.grp.cosets.cosets.20 | (a) r,r^3s: same left, same right | `[ false, true ]` | agrees |
| x.grp.cosets.cosets.20 | (b) K = {e,r^2,s,r^2s}?, rK = {r,r^3,rs,r^3s}? | `[ true, true ]` | agrees |
| x.grp.cosets.cosets.20 | (b) \|aK/H\| for each left coset aK | `[ 2, 2 ]` | agrees |
| x.grp.cosets.cosets.20 | (b) K = H u r^2H, rK = rH u r^3H | `[ true, true ]` | agrees |

Not CAS-checkable or not checked:

- `grp.cosets.eg-residue-classes` (example): infinite group (Z).
- `grp.cosets.eg-geometric-cosets` (example): geometric, in C^x and R^2.
- `grp.cosets.eg-matrices-of-fixed-determinant` (example): GL_n over R.
- `grp.cosets.eg-odd-integers` (example): infinite (Z).
- `grp.cosets.false-translates-of-a-submonoid-partition` (false-statement): monoid, infinite.
- `x.grp.cosets.cosets.04` (fill-step): fill-step: the missing step is a general argument.
- `x.grp.cosets.cosets.08` (order-lines): order-lines: proof structure, no computation.
- `x.grp.cosets.cosets.11` (compute): C^x, geometric.
- `x.grp.cosets.cosets.12` (prove): prove exercise: a general proof.
- `x.grp.cosets.cosets.13` (prove): prove exercise: a general proof.
- `x.grp.cosets.cosets.16` (prove): prove exercise: a general proof.
- `x.grp.cosets.cosets.17` (explore): explore exercise: open-ended.
- `x.grp.cosets.cosets.18` (prove): prove exercise: a general proof.
- `x.grp.cosets.cosets.19` (prove): prove exercise: a general proof.

### Discrepancies

None.

## 02-lagrange.md

Checked: 35 claims in 17 units. Not CAS-checkable: 11 units (listed below the table), plus 14 theorem, proof and definition units, which are general statements. No discrepancy found in 35 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.cosets.pair-z12-and-a4 | Z/12 subgroup orders | `[ [ 1, 1 ], [ 2, 1 ], [ 3, 1 ], [ 4, 1 ], [ 6, 1 ], [ 12, 1 ] ]` | agrees |
| grp.cosets.pair-z12-and-a4 | Z/12 cosets of {0,4,8} | `[ [ 0, 4, 8 ], [ 1, 5, 9 ], [ 2, 6, 10 ], [ 3, 7, 11 ] ]` | agrees |
| grp.cosets.pair-z12-and-a4 | A4: #subgroups, orders | `[ 10, [ [ 1, 1 ], [ 2, 3 ], [ 3, 4 ], [ 4, 1 ], [ 12, 1 ] ] ]` | agrees |
| grp.cosets.pair-z12-and-a4 | A4: #3-cycles, #double transpositions | `[ 8, 3 ]` | agrees |
| grp.cosets.pair-z12-and-a4 | V, (123)V, (132)V distinct and cover A4 | `[ 3, true ]` | agrees |
| grp.cosets.eg-subgroup-orders-small-groups | S3 | `[ [ 1, 1 ], [ 2, 3 ], [ 3, 1 ], [ 6, 1 ] ]` | agrees |
| grp.cosets.eg-subgroup-orders-small-groups | D4 | `[ [ 1, 1 ], [ 2, 5 ], [ 4, 3 ], [ 8, 1 ] ]` | agrees |
| grp.cosets.eg-subgroup-orders-small-groups | Q8 | `[ [ 1, 1 ], [ 2, 1 ], [ 4, 3 ], [ 8, 1 ] ]` | agrees |
| grp.cosets.eg-subgroup-orders-small-groups | A4 | `[ [ 1, 1 ], [ 2, 3 ], [ 3, 4 ], [ 4, 1 ], [ 12, 1 ] ]` | agrees |
| grp.cosets.eg-order-fifteen | groups of order 15: number, element orders | `[ 1, [ 1, 3, 5, 15 ] ]` | agrees |
| grp.cosets.eg-powers-mod-n | 3^100 mod 7, 7^222 mod 10, phi(10), units mod 10 | `[ 4, 9, 4, [ 1, 3, 7, 9 ], 4, 2 ]` | agrees |
| grp.cosets.eg-units-mod-15 | phi(15), a^8 mod 15 for units, 7*4,11*4 mod 15 | `[ 8, [ 1 ], 13, 14 ]` | agrees |
| grp.cosets.false-converse-of-lagrange | A4 subgroups of order 6 | `0` | agrees |
| grp.cosets.false-converse-of-lagrange | groups of order < 12 missing a subgroup of some divisor order | `[  ]` | agrees |
| grp.cosets.false-converse-of-lagrange | groups of order 12 missing some divisor order | `[ "A4" ]` | agrees |
| grp.cosets.false-element-of-each-divisor-order | element orders in V4; V4 cyclic | `[ [ [ 1, 1 ], [ 2, 3 ] ], false ]` | agrees |
| grp.cosets.false-converse-of-fermat | 341 factors, 2^10 mod 341, 2^340 mod 341 | `[ [ 11, 31 ], 1, 1 ]` | agrees |
| grp.cosets.false-converse-of-fermat | 561 factors, all a coprime: a^560 mod 561 = 1, phi(561), exponent of (Z/561)^x | `[ [ 3, 11, 17 ], true, 320, 80 ]` | agrees |
| grp.cosets.false-euler-without-coprime | 2^2 mod 4, powers of 2 mod 4, phi(6), 2^2 mod 6, 2*units mod 4 | `[ 0, [ 0 ], 2, 4, [ 2, 2 ] ]` | agrees |
| x.grp.cosets.lagrange.01 | (a) divisors of 30 | `[ 1, 2, 3, 5, 6, 10, 15, 30 ]` | agrees |
| x.grp.cosets.lagrange.01 | (b) element orders over all groups of order 30 | `[ 1, 2, 3, 5, 6, 10, 15, 30 ]` | agrees |
| x.grp.cosets.lagrange.01 | (c) order of 2 in Z/30 | `15` | agrees |
| x.grp.cosets.lagrange.02 | (a) 5^2026 mod 13; (b) 3^2026 mod 10; (c) 7^15 mod 40, phi(40), 7^4 mod 40, 7*23 mod 40 | `[ 12, 9, 23, 16, 1, 1, 10, 2 ]` | agrees |
| x.grp.cosets.lagrange.04 | (a) groups of order 6 with element of order 6 | `[ [ "S3", false ], [ "C6", true ] ]` | agrees |
| x.grp.cosets.lagrange.04 | (b) \|R\|,\|W\|, r^2, r^2s, sr^2, element orders of R and W, isomorphic? | `[ 4, 4, (1,3)(2,4), (1,3), (1,3), [ 1, 2, 4 ], [ 1, 2 ], false ]` | agrees |
| x.grp.cosets.lagrange.04 | (c) groups of order 9: #subgroups of order 3 | `[ 1, 4 ]` | agrees |
| x.grp.cosets.lagrange.06 | (a) smallest group with subgroup but no element of order d | `[ [ 4, 2 ], "C2 x C2", 4 ]` | agrees |
| x.grp.cosets.lagrange.06 | (b) non-cyclic groups of order <= 100 with an element of every divisor order | `[  ]` | agrees |
| x.grp.cosets.lagrange.07 | \|D5\|, #subgroups, orders, s r s | `[ 10, 8, [ [ 1, 1 ], [ 2, 5 ], [ 5, 1 ], [ 10, 1 ] ], (1,5,4,3,2), true ]` | agrees |
| x.grp.cosets.lagrange.07 | D_p has p+3 subgroups, p = 3,5,7,11,13 | `[ [ 3, 6 ], [ 5, 8 ], [ 7, 10 ], [ 11, 14 ], [ 13, 16 ] ]` | agrees |
| x.grp.cosets.lagrange.08 | max element order in A4, V4 | `[ 3, 2 ]` | agrees |
| x.grp.cosets.lagrange.09 | (b) \|H\|, \|K\|, H n K | `[ 4, 6, [ (), (1,2) ] ]` | agrees |
| x.grp.cosets.lagrange.09 | (a),(c) sweep over groups of order <= 60 (\|H\|=6,\|K\|=10 => \|HnK\| in {1,2}; coprime => trivial) | `true` | agrees |
| x.grp.cosets.lagrange.14 | (a) 341 factors, 2^340 mod 341; (b) 3^340 mod 341; 3^5 mod 31; 3^10 mod 31 | `[ [ 11, 31 ], 1, 56, 26, 25 ]` | agrees |
| x.grp.cosets.lagrange.14 | (c) #a coprime with a^340=1 mod 341, phi(341), #x^10=1 mod 31 | `[ 100, 300, 10 ]` | agrees |

Not CAS-checkable or not checked:

- `grp.cosets.false-proper-subgroup-is-smaller` (false-statement): infinite groups.
- `x.grp.cosets.lagrange.03` (fill-step): fill-step: the missing step is a general argument.
- `x.grp.cosets.lagrange.05` (order-lines): order-lines: proof structure, no computation.
- `x.grp.cosets.lagrange.10` (prove): prove exercise: a general proof.
- `x.grp.cosets.lagrange.11` (prove): prove exercise: a general proof.
- `x.grp.cosets.lagrange.12` (prove): prove exercise: a general proof.
- `x.grp.cosets.lagrange.13` (prove): prove exercise: a general proof.
- `x.grp.cosets.lagrange.15` (prove): prove exercise: a general proof.
- `x.grp.cosets.lagrange.16` (prove): prove exercise: a general proof.
- `x.grp.cosets.lagrange.17` (true-false): infinite groups (Q, R^x).
- `x.grp.cosets.lagrange.18` (explore): explore exercise: open-ended.

### Discrepancies

None.

## 03-index.md

Checked: 30 claims in 15 units. Not CAS-checkable: 13 units (listed below the table), plus 13 theorem, proof and definition units, which are general statements. No discrepancy found in 30 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.cosets.pair-two-towers-of-index-six | Z: classes mod 6 inside even / odd | `[ [ 0, 2, 4 ], [ 1, 3, 5 ] ]` | agrees |
| grp.cosets.pair-two-towers-of-index-six | [S4:A4],[A4:V4],[S4:V4] | `[ 2, 3, 6 ]` | agrees |
| grp.cosets.pair-two-towers-of-index-six | A4 = V u (123)V u (132)V; (12)A4 = (12)V u (23)V u (13)V | `[ true, true ]` | agrees |
| grp.cosets.pair-two-towers-of-index-six | (12)(123), (12)(132) | `[ (2,3), (1,3) ]` | agrees |
| grp.cosets.eg-familiar-indices | \|GL2(3)\|, \|SL2(3)\|, [GL_n(q):SL_n(q)] for (2,3),(2,5),(3,4) | `[ 48, 24, [ 2, 4, 3 ] ]` | agrees |
| grp.cosets.eg-lattice-index | \|det [[2,1],[1,3]]\|, Smith form, residues of y-3x on (k,0) | `[ 5, [ [ 1, 0 ], [ 0, 5 ] ], [ 0, 2, 4, 1, 3 ], 0, 0 ]` | agrees |
| grp.cosets.eg-transversals-v4-a4-s4 | products s t, = Stab(4)?, left transversal of V in S4? | `[ [ (), (1,2,3), (1,3,2), (1,2), (2,3), (1,3) ], true, 6 ]` | agrees |
| grp.cosets.false-same-index-isomorphic | D4: [D4:R], [D4:W], W elements, isomorphic? | `[ 2, 2, [ (), (2,4), (1,3), (1,3)(2,4) ], false ]` | agrees |
| grp.cosets.false-same-index-isomorphic | #groups of order < 8, witnesses among them | `[ 9, [  ] ]` | agrees |
| grp.cosets.false-maximal-has-prime-index | A4: [A4:P], subgroups strictly containing P | `[ 4, [ 12 ] ]` | agrees |
| grp.cosets.false-maximal-has-prime-index | #groups of order < 12; those with a maximal subgroup of non-prime index | `[ 19, [  ] ]` | agrees |
| grp.cosets.false-maximal-has-prime-index | indices of maximal subgroups over groups of order <12 | `[ 2, 3, 5, 7, 11 ]` | agrees |
| grp.cosets.false-tower-without-containment | [G:K], [G:H][H:HnK] | `[ 3, 6 ]` | agrees |
| grp.cosets.false-index-power-lands | g^3 in H; least k with g^k in H | `[ false, 2 ]` | agrees |
| x.grp.cosets.index.01 | (a) [S4:<(1234)>]; (b) [2Z:10Z]; (d) [GL2(5):SL2(5)]; (e) \|GL2(3)\|/3 | `[ 6, 5, 4, 16 ]` | agrees |
| x.grp.cosets.index.01 | (e) \|U\|, [GL2(3):U], \|GL2(3)\| = 8*6 | `[ 3, 16, 48 ]` | agrees |
| x.grp.cosets.index.02 | (b) [S5:A4 fixing 5] | `10` | agrees |
| x.grp.cosets.index.02 | (d) divisors of 35 | `[ 1, 5, 7, 35 ]` | agrees |
| x.grp.cosets.index.08 | maximal subgroups of S4: orders (classes and counts) | `[ [ 6, 4 ], [ 8, 3 ], [ 12, 1 ] ]` | agrees |
| x.grp.cosets.index.08 | (a) Stab(4) maximal? index | `[ true, 4 ]` | agrees |
| x.grp.cosets.index.08 | (b) <(1234)> maximal?, \|<(1234),(13)>\| | `[ false, 8 ]` | agrees |
| x.grp.cosets.index.09 | s r s^-1 = r^-1; \|H\|; H = {r^i, r^i s : i even} | `[ true, 6, true ]` | agrees |
| x.grp.cosets.index.09 | (a) S={e,rs} left transv of H in D6; T={e,r^2s,r^4} left transv of K in H | `[ true, true ]` | agrees |
| x.grp.cosets.index.09 | (b) products st named; left transversal of K in D6 | `[ [ "r^0", "r^2s", "r^4", "r^1s", "r^5", "r^3s" ], true ]` | agrees |
| x.grp.cosets.index.12 | (b) # index-2 subgroups of Z x Z | `3` | agrees |
| x.grp.cosets.index.12 | (c) # index-2 subgroups of Q8, all cyclic? | `[ 3, true ]` | agrees |
| x.grp.cosets.index.12 | (c) number of distinct squares in Q8 (expect 2: 1 and -1) | `2` | agrees |
| x.grp.cosets.index.13 | least k with g^k in H; g^4 in H, for (124),(12)(34),(1234) | `[ [ 3, false ], [ 2, true ], [ 4, true ] ]` | agrees |
| x.grp.cosets.index.15 | (a) S left transversal; products ts; # distinct | `[ true, (1,3,2), (1,3), 4 ]` | agrees |
| x.grp.cosets.index.15 | (b) products ts (t in H) give G once each iff S right transversal: groups <=12, class reps H, all left transversals | `[ true, 2610 ]` | agrees |

Not CAS-checkable or not checked:

- `grp.cosets.eg-infinite-index` (example): infinite groups.
- `grp.cosets.false-proper-subgroup-infinite-index` (false-statement): infinite groups.
- `x.grp.cosets.index.03` (true-false): infinite groups (Z, Z x Z).
- `x.grp.cosets.index.04` (order-lines): order-lines: proof structure, no computation.
- `x.grp.cosets.index.05` (find-flaw): flawed step concerns infinite groups (6Z <= 2Z <= Z).
- `x.grp.cosets.index.06` (example-hunt): infinite groups.
- `x.grp.cosets.index.07` (prove): prove exercise: a general proof.
- `x.grp.cosets.index.10` (prove): prove exercise: a general proof.
- `x.grp.cosets.index.11` (prove): prove exercise: a general proof.
- `x.grp.cosets.index.14` (fill-step): fill-step: the missing step is a general argument.
- `x.grp.cosets.index.16` (prove): prove exercise: a general proof.
- `x.grp.cosets.index.17` (explore): explore exercise: open-ended.
- `x.grp.cosets.index.18` (prove): prove exercise: a general proof.

### Discrepancies

None.

## 04-product-of-subgroups.md

Checked: 31 claims in 20 units. Not CAS-checkable: 10 units (listed below the table), plus 17 theorem, proof and definition units, which are general statements. No discrepancy found in 31 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.cosets.pair-two-products-in-s3 | Case1: (12)(13), HK, KH, \|HK\|, (132)^2 in HK | `[ (1,3,2), [ (), (1,2), (1,3,2), (1,3) ], [ (), (1,2), (1,2,3), (1,3) ], 4, false ]` | agrees |
| grp.cosets.pair-two-products-in-s3 | Case2: (12)(123), (12)(132), \|HK\|, HK=KH | `[ (2,3), (1,3), 6, true ]` | agrees |
| grp.cosets.eg-products-in-s3 | #subgroups; non-permuting pairs (orders) | `[ 6, [ [ 2, 2 ], [ 2, 2 ], [ 2, 2 ] ] ]` | agrees |
| grp.cosets.eg-products-in-s3 | \|T_i T_j\| (i<>j), T_i A3 = S3 | `[ [ 4 ], true ]` | agrees |
| grp.cosets.eg-factorisations-of-s4 | \|D\|, elements of D, D n S | `[ 8, [ (), (2,4), (1,2)(3,4), (1,2,3,4), (1,3), (1,3)(2,4), (1,4,3,2), (1,4)(2,3) ], [ (), (1,3) ] ]` | agrees |
| grp.cosets.eg-factorisations-of-s4 | \|DS\|, \|A4<(12)>\|, \|V S\|, \|V n S\| | `[ 24, 24, 24, 1 ]` | agrees |
| grp.cosets.eg-order-twenty | groups of order 20: max # subgroups of order 5 | `1` | agrees |
| grp.cosets.eg-a5-as-a-product | \|A\|, \|A n C\|, \|AC\|, \|CA\|, c^k(5) | `[ 12, 1, 60, 60, [ 1, 2, 3, 4 ] ]` | agrees |
| grp.cosets.false-product-is-subgroup | (13)(12), in HK? | `[ (1,2,3), false ]` | agrees |
| grp.cosets.false-product-size-divides-means-subgroup | HK = {e,s,sr,r}?, r^2 in HK, KH = {e,s,sr,r^3}?, sr*s | `[ true, false, true, true ]` | agrees |
| grp.cosets.false-product-size-divides-means-subgroup | witnesses of order < 8 | `[  ]` | agrees |
| grp.cosets.false-product-size-divides-means-subgroup | S3: sizes of non-subgroup products | `[ 4 ]` | agrees |
| grp.cosets.false-permuting-means-commuting | A3<(12)> = <(12)>A3 = S3; (12)(123), (123)(12), (132)(12) | `[ 6, true, (2,3), (1,3), (2,3) ]` | agrees |
| grp.cosets.false-factorisation-needs-normal-factor | D normal?, S normal?, S^(34) = Stab(3)?, (12)(13)(12)^-1 | `[ false, false, true, (2,3), false ]` | agrees |
| grp.cosets.false-order-of-product-divides | orders of (12),(13),(12)(13) | `[ 2, 2, 3 ]` | agrees |
| grp.cosets.false-product-formula-for-subsets | \|ST\|*\|SnT\|, \|S\|\|T\|, #ways for e, a, a^2 | `[ 6, 4, [ 1, 2, 1 ] ]` | agrees |
| x.grp.cosets.product-of-subgroups.01 | (a) HK = KH = {e,s,sr^2,r^2}?, subgroup | `[ true, true, true ]` | agrees |
| x.grp.cosets.product-of-subgroups.01 | (b) HK={e,s,sr,r}, KH={e,s,sr,r^3}, r^2 notin HK | `[ true, true, true ]` | agrees |
| x.grp.cosets.product-of-subgroups.02 | smallest group with non-subgroup HK | `[ 6, "S3" ]` | agrees |
| x.grp.cosets.product-of-subgroups.04 | (a) gcd(4,6), lcm, [2Z:6Z], [4Z:12Z]; (b) gcd(4,10), lcm, [2Z:10Z], [4Z:20Z] | `[ 2, 12, 3, 3, 2, 20, 5, 5 ]` | agrees |
| x.grp.cosets.product-of-subgroups.05 | \|HK\|, HnK, HK = {sigma(1)<>4}, KH = {sigma(4)<>1}, (124) in HK, in KH | `[ 18, [ (), (2,3) ], true, true, true, false ]` | agrees |
| x.grp.cosets.product-of-subgroups.06 | (a) sweep groups <= 24: HK subgroup => \|hk\| divides \|H\|\|K\| | `true` | agrees |
| x.grp.cosets.product-of-subgroups.06 | (b) \|(12)(13)\| | `3` | agrees |
| x.grp.cosets.product-of-subgroups.07 | (b) products hkl in listed order; \|HKL\|; pairs permute? | `[ [ (), (2,3), (1,3), (1,3,2), (1,2), (1,2,3), (1,3,2), (1,3) ], 6, [ false, false, false ] ]` | agrees |
| x.grp.cosets.product-of-subgroups.07 | (b) lesson's listed products (13)(23),(12)(23),(12)(13),(12)(13)(23) | `[ (1,3,2), (1,2,3), (1,3,2), (1,3) ]` | agrees |
| x.grp.cosets.product-of-subgroups.08 | x=(13), y=(12): xy, in HK? | `[ (1,2,3), false ]` | agrees |
| x.grp.cosets.product-of-subgroups.12 | all groups of order 36 (H 12, K 18) and 24 (H 8, K 12): [n, \|HnK\|, \|HK\|] | `[ [ 24, 4, 24 ], [ 36, 6, 36 ] ]` | agrees |
| x.grp.cosets.product-of-subgroups.12 | (b) S4: Sylow 2 n A4 = V4 | `true` | agrees |
| x.grp.cosets.product-of-subgroups.15 | (a) Q8: all pairs permute | `true` | agrees |
| x.grp.cosets.product-of-subgroups.15 | (b) D4 non-permuting pairs: count, generators | `[ 4, [ [ [ (), (2,4) ], [ (), (1,2)(3,4) ] ], [ [ (), (2,4) ], [ (), (1,4)(2,3) ] ], [ [ (), (1,2)(3,4) ], [ (), (1,3) ] ], [ [ (), (1,3) ], [ (), (1,4)(2,3)...` | agrees |
| x.grp.cosets.product-of-subgroups.15 | (b) lesson's pairs {e,sr^a},{e,sr^(a+1)} fail to permute | `[ true, true, true, true ]` | agrees |

Not CAS-checkable or not checked:

- `x.grp.cosets.product-of-subgroups.03` (fill-step): fill-step: the missing step is a general argument.
- `x.grp.cosets.product-of-subgroups.09` (order-lines): order-lines: proof structure, no computation.
- `x.grp.cosets.product-of-subgroups.10` (prove): prove exercise: a general proof.
- `x.grp.cosets.product-of-subgroups.11` (prove): prove exercise: a general proof.
- `x.grp.cosets.product-of-subgroups.13` (prove): prove exercise: a general proof.
- `x.grp.cosets.product-of-subgroups.14` (prove): prove exercise: a general proof.
- `x.grp.cosets.product-of-subgroups.16` (prove): prove exercise: a general proof.
- `x.grp.cosets.product-of-subgroups.17` (prove): prove exercise: a general proof.
- `x.grp.cosets.product-of-subgroups.18` (explore): explore exercise: open-ended.
- `x.grp.cosets.product-of-subgroups.19` (explore): explore exercise: open-ended.

### Discrepancies

None.

## 05-poincare.md

Checked: 33 claims in 17 units. Not CAS-checkable: 10 units (listed below the table), plus 17 theorem, proof and definition units, which are general statements. No discrepancy found in 33 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.cosets.pair-4z-6z-and-3z-4z | Case 1 pairs (r mod 4, r mod 6), #distinct, (0,1) hit? | `[ [ [ 0, 0 ], [ 1, 1 ], [ 2, 2 ], [ 3, 3 ], [ 0, 4 ], [ 1, 5 ], [ 2, 0 ], [ 3, 1 ], [ 0, 2 ], [ 1, 3 ], [ 2, 4 ], [ 3, 5 ] ], 12, false ]` | agrees |
| grp.cosets.pair-4z-6z-and-3z-4z | Case 2 pairs (r mod 3, r mod 4), #distinct | `[ [ [ 0, 0 ], [ 1, 1 ], [ 2, 2 ], [ 0, 3 ], [ 1, 0 ], [ 2, 1 ], [ 0, 2 ], [ 1, 3 ], [ 2, 0 ], [ 0, 1 ], [ 1, 2 ], [ 2, 3 ] ], 12 ]` | agrees |
| grp.cosets.pair-4z-6z-and-3z-4z | Case 1: hit pairs = same parity pairs | `true` | agrees |
| grp.cosets.eg-lcm-and-gcd-in-z | m n = lcm*gcd for m,n in 1..30 | `true` | agrees |
| grp.cosets.eg-s4-dihedral-meets-others | [S4:D], D n A4 = V4, [S4:DnA4], \|DnT\|, [S4:DnT], \|DA4\|, \|DT\| | `[ 3, true, 6, 2, 12, 24, 24 ]` | agrees |
| grp.cosets.eg-simultaneous-congruences | x=1 mod 4, x=3 mod 6 in [0..35]; x=1 mod 4, x=2 mod 6 | `[ [ 9, 21, 33 ], [  ] ]` | agrees |
| grp.cosets.false-index-of-intersection-is-product | lcm(4,6), 4*6 | `[ 12, 24 ]` | agrees |
| grp.cosets.false-index-of-intersection-is-lcm | S3: [G:HnK], lcm(3,3), \|HK\| | `[ 6, 3, 4 ]` | agrees |
| grp.cosets.false-index-of-intersection-is-lcm | V4, two order-2 subgroups: \|HK\|, [V4:HnK] | `[ 4, 4 ]` | agrees |
| grp.cosets.false-index-of-intersection-divides-product | S3: 9 mod 6 | `3` | agrees |
| grp.cosets.false-index-of-intersection-divides-product | abelian witnesses of order <= 60 | `[  ]` | agrees |
| grp.cosets.false-converse-of-coprime-indices | V4: \|HK\| for two order-2 subgroups, indices | `[ 4, 2, 2 ]` | agrees |
| grp.cosets.false-pairwise-products-give-three-subgroup-divisibility | \|G\|,\|A\|,\|B\|,\|C\| | `[ 36, 12, 6, 12 ]` | agrees |
| grp.cosets.false-pairwise-products-give-three-subgroup-divisibility | \|AnB\|,\|BnC\|,\|AnC\|; \|AB\|,\|BC\|,\|CA\| | `[ 2, 2, 4, 36, 36, 36 ]` | agrees |
| grp.cosets.false-pairwise-products-give-three-subgroup-divisibility | \|AnBnC\|, 54 mod 36, \|(AnB)C\| | `[ 1, 18, 24 ]` | agrees |
| x.grp.cosets.poincare.01 | (a) lcm(6,10), gcd, lcm(6,35), gcd | `[ 30, 2, 210, 1 ]` | agrees |
| x.grp.cosets.poincare.01 | (b) all groups of order 30, \|H\|=10, \|K\|=6: [\|HnK\|,\|HK\|] | `[ [ 2, 30 ] ]` | agrees |
| x.grp.cosets.poincare.01 | (b) D15: \|<r^3,s>\|, \|<r^5,s>\|, intersection | `[ 10, 6, 2 ]` | agrees |
| x.grp.cosets.poincare.02 | (a) A4,T | `[ 2, 4, [ (), (1,2,3), (1,3,2) ], 8, 8, true ]` | agrees |
| x.grp.cosets.poincare.02 | (b) R,T | `[ 6, 4, [ () ], 24, 24, true ]` | agrees |
| x.grp.cosets.poincare.02 | (c) D,D' | `[ 3, 3, [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], 6, 9, false ]` | agrees |
| x.grp.cosets.poincare.02 | (d) R,A4 | `[ 6, 2, [ (), (1,3)(2,4) ], 12, 12, true ]` | agrees |
| x.grp.cosets.poincare.02 | (c) elements of D', \|DD'\| | `[ [ (), (2,3), (1,2)(3,4), (1,2,4,3), (1,3,4,2), (1,3)(2,4), (1,4), (1,4)(2,3) ], 16 ]` | agrees |
| x.grp.cosets.poincare.03 | indices of H,K,L; HnK,HnL,KnL; HnKnL (all contain 2Z^2, index = 4/#residues) | `[ 2, 2, 2, 4, 4, 4, 4 ]` | agrees |
| x.grp.cosets.poincare.03 | (c) (HnK)+L residues = L? | `true` | agrees |
| x.grp.cosets.poincare.04 | (d) lcm(4,6) | `12` | agrees |
| x.grp.cosets.poincare.04 | (a) and Poincare bound, all subgroup pairs in groups of order <= 24 (first subgroup up to conjugacy) | `true` | agrees |
| x.grp.cosets.poincare.05 | realised (a) [3,3,9], (b) [2,3,3], (c) [2,2,4], (d) [3,3,6], (e) [2,4,6], (f) [3,3,3,H<>K] in groups <= 24 | `[ true, false, true, true, false, false ]` | agrees |
| x.grp.cosets.poincare.05 | (d) S3 <(12)>,<(13)>: [G:HnK] | `6` | agrees |
| x.grp.cosets.poincare.06 | line X false: D n A4 = V4 (indices 3, 2) | `[ true, 3, 2 ]` | agrees |
| x.grp.cosets.poincare.07 | S3: [G:HnK]=6, 9 mod 6, \|HK\| | `[ 6, 3, 4 ]` | agrees |
| x.grp.cosets.poincare.09 | (a) solutions in [0..35]; (b) solutions; (c) residues b with a solution | `[ [ 29 ], [  ], [ 2, 5, 8, 11 ] ]` | agrees |
| x.grp.cosets.poincare.09 | (a) 5,17,29 mod 9; #pairs hit (x mod 9, x mod 12) | `[ [ 5, 8, 2 ], 36 ]` | agrees |

Not CAS-checkable or not checked:

- `grp.cosets.false-infinite-intersection-finite-index` (false-statement): infinitely many subgroups.
- `grp.cosets.false-equality-criterion-infinite-index` (false-statement): infinite index.
- `x.grp.cosets.poincare.08` (fill-step): fill-step: the missing step is a general argument.
- `x.grp.cosets.poincare.10` (prove): prove exercise: a general proof.
- `x.grp.cosets.poincare.11` (prove): prove exercise: a general proof.
- `x.grp.cosets.poincare.12` (prove): prove exercise: a general proof.
- `x.grp.cosets.poincare.13` (explore): explore exercise: open-ended.
- `x.grp.cosets.poincare.14` (prove): prove exercise: a general proof.
- `x.grp.cosets.poincare.15` (explore): explore exercise: open-ended.
- `x.grp.cosets.poincare.16` (prove): prove exercise: a general proof.

### Discrepancies

None.

## 06-dedekind-law.md

Checked: 29 claims in 15 units. Not CAS-checkable: 7 units (listed below the table), plus 13 theorem, proof and definition units, which are general statements. No discrepancy found in 29 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.cosets.pair-multiples-and-dihedral-in-s4 | Z: lcm(18,4), gcd(24,36), gcd(24,18), lcm(6,4) | `[ 36, 12, 6, 12 ]` | agrees |
| grp.cosets.pair-multiples-and-dihedral-in-s4 | \|L\|, HK = {x(1) in {1,3}}, \|HK\|, (13)(23), (132)(13) | `[ 8, true, 12, (1,3,2), (1,2) ]` | agrees |
| grp.cosets.pair-multiples-and-dihedral-in-s4 | KnL, H(KnL), HK n L, subgroup? | `[ [ (), (2,4) ], [ (), (2,4), (1,3), (1,3)(2,4) ], [ (), (2,4), (1,3), (1,3)(2,4) ], true ]` | agrees |
| grp.cosets.eg-gcd-lcm-law-in-z | identity for all a,b,c <= 60 with c\|a; (24,18,4) sides; (2,1,3) sides | `[ true, [ 12, 12 ], [ 1, 3 ] ]` | agrees |
| grp.cosets.eg-pentagon-in-d4 | r^2, sr, sr^2 | `[ (1,3)(2,4), (1,4)(2,3), (1,3) ]` | agrees |
| grp.cosets.eg-pentagon-in-d4 | \|KnH\|, \|KnL\|, \|<H,K>\|, \|<L,K>\|, s*sr | `[ 1, 1, 8, 8, true ]` | agrees |
| grp.cosets.eg-pentagon-in-d4 | HK={e,s,sr,r}, HK n L = H, KH = {e,sr,s,r^3}, (sr)s | `[ true, true, true, true ]` | agrees |
| grp.cosets.eg-restrict-a-factorisation-of-s4 | \|VnT\|, \|VT\|, A4 n T, A4 = V<(123)>, Dsq n T, Dsq = V{e,(13)} | `[ 1, 24, [ (), (1,2,3), (1,3,2) ], true, [ (), (1,3) ], true ]` | agrees |
| grp.cosets.false-dedekind-without-containment | S3: H(KnL), HK n L | `[ [ (), (1,2) ], [ () ] ]` | agrees |
| grp.cosets.false-dedekind-without-containment | V4: HK n L, H(KnL) | `[ true, true ]` | agrees |
| grp.cosets.false-distributive-law-for-products | V4: \|H(KnL)\|, \|HK n HL\|, b = a*c | `[ 2, 4, true ]` | agrees |
| grp.cosets.false-cancellation-without-containment | V4: H=<a>,L=<b>,K=<c>: HnK=LnK, HK=LK | `[ true, true ]` | agrees |
| grp.cosets.false-modular-law-for-joins | \|<H,KnL>\|, \|<H,K> n L\| | `[ 2, 4 ]` | agrees |
| grp.cosets.false-modular-law-for-joins | x.grp.cosets.dedekind-law.12: smallest group with a witness | `[ 8, "D8" ]` | agrees |
| x.grp.cosets.dedekind-law.01 | (a) lcm(45,6), gcd(60,90), gcd(60,45), lcm(15,6); (b) lcm(45,9), lcm(15,9) | `[ 90, 30, 15, 30, 45, 45 ]` | agrees |
| x.grp.cosets.dedekind-law.03 | (a) KnL, H(KnL) | `[ [ (), (1,2,3), (1,3,2) ], [ (), (2,4,3), (1,2)(3,4), (1,2,3), (1,3,2), (1,4,3) ] ]` | agrees |
| x.grp.cosets.dedekind-law.03 | (a) (12)(34)(123), (12)(34)(132) | `[ (2,4,3), (1,4,3) ]` | agrees |
| x.grp.cosets.dedekind-law.03 | (b) HK = {x(4) in {3,4}}, \|HK\|, HK n L = H(KnL) | `[ true, 12, true ]` | agrees |
| x.grp.cosets.dedekind-law.03 | (c) (123)(243), in set?; (13),(34) in HK, (13)(34) sends 4 to | `[ (1,2,4), false, true, true, 1 ]` | agrees |
| x.grp.cosets.dedekind-law.04 | (a),(d) hold for all triples in groups of order <= 12 | `[ true, true ]` | agrees |
| x.grp.cosets.dedekind-law.04 | (e) D4: H(KnL) with L=D4 = {e,s,sr,r}, r^2 in it | `[ true, false ]` | agrees |
| x.grp.cosets.dedekind-law.06 | \|<H,K>\|, \|HK\| in pentagon | `[ 8, 4 ]` | agrees |
| x.grp.cosets.dedekind-law.07 | (a) H=V, L=A4 | `[ 24, 8, 1, 3, 3 ]` | agrees |
| x.grp.cosets.dedekind-law.07 | (b) H=A4, L=S4 | `[ 24, 24, 2, 2, 2 ]` | agrees |
| x.grp.cosets.dedekind-law.11 | (a) failures in groups <= 24 | `[  ]` | agrees |
| x.grp.cosets.dedekind-law.11 | (b) failures in groups <= 24 (IdGroup) | `[ [ 6, 1 ], [ 10, 1 ], [ 12, 1 ], [ 12, 3 ], [ 12, 4 ], [ 14, 1 ], [ 18, 1 ], [ 18, 3 ], [ 18, 4 ], [ 20, 1 ], [ 20, 3 ], [ 20, 4 ], [ 21, 1 ], [ 22, 1 ], [ ...` | agrees |
| x.grp.cosets.dedekind-law.11 | (b) named groups: S3, A4, D6, C3xS3, S4 ids | `[ [ 6, 1 ], [ 12, 3 ], [ 12, 4 ], [ 18, 3 ], [ 24, 12 ] ]` | agrees |
| x.grp.cosets.dedekind-law.11 | (b) S3 witness: \|HN\|, \|KN\|, HK n N | `[ 6, 6, [ (), (1,3,2) ] ]` | agrees |
| x.grp.cosets.dedekind-law.12 | smallest order with H <= L, K and <H, K n L> <> <H,K> n L (sweep orders 1..8) | `8` | agrees |

Not CAS-checkable or not checked:

- `x.grp.cosets.dedekind-law.02` (fill-step): fill-step: the missing step is a general argument.
- `x.grp.cosets.dedekind-law.05` (order-lines): order-lines: proof structure, no computation.
- `x.grp.cosets.dedekind-law.08` (prove): prove exercise: a general proof.
- `x.grp.cosets.dedekind-law.09` (prove): prove exercise: a general proof.
- `x.grp.cosets.dedekind-law.10` (prove): prove exercise: a general proof.
- `x.grp.cosets.dedekind-law.13` (explore): explore exercise: open-ended.
- `x.grp.cosets.dedekind-law.14` (explore): explore exercise: open-ended.

### Discrepancies

None.

## 07-conjugation.md

Checked: 44 claims in 21 units. Not CAS-checkable: 10 units (listed below the table), plus 17 theorem, proof and definition units, which are general statements. No discrepancy found in 44 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.cosets.pair-square-reflection-and-relabelled-cycle | r s r^-1, r^2, r^2 s r^-2 | `[ (1,3), (1,3)(2,4), (2,4) ]` | agrees |
| grp.cosets.pair-square-reflection-and-relabelled-cycle | sigma=(124): sigma(1..4); sigma c sigma^-1 for c=(123) | `[ [ 2, 4, 3, 1 ], (2,4,3) ]` | agrees |
| grp.cosets.eg-classes-of-small-groups | S3 classes | `[ [ () ], [ (2,3), (1,2), (1,3) ], [ (1,2,3), (1,3,2) ] ]` | agrees |
| grp.cosets.eg-classes-of-small-groups | D4 classes | `[ [ () ], [ (2,4), (1,3) ], [ (1,2)(3,4), (1,4)(2,3) ], [ (1,2,3,4), (1,4,3,2) ], [ (1,3)(2,4) ] ]` | agrees |
| grp.cosets.eg-classes-of-small-groups | D4: rs, r^3s, r^2s | `[ (1,2)(3,4), (1,4)(2,3), (1,3) ]` | agrees |
| grp.cosets.eg-classes-of-small-groups | Q8 class sizes | `[ [ 1, 2 ], [ 2, 3 ] ]` | agrees |
| grp.cosets.eg-classes-of-small-groups | A4 classes | `[ [ () ], [ (2,3,4), (1,2,4), (1,3,2), (1,4,3) ], [ (2,4,3), (1,2,3), (1,3,4), (1,4,2) ], [ (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ] ]` | agrees |
| grp.cosets.eg-classes-of-small-groups | A4: each 3-cycle's inverse in the other class | `true` | agrees |
| grp.cosets.eg-similar-matrices | Q^-1 A Q, Q diag(1,2) Q^-1 | `[ [ [ 1, 0 ], [ 0, 2 ] ], [ [ 1, 1 ], [ 0, 2 ] ] ]` | agrees |
| grp.cosets.eg-similar-matrices | det, trace, char poly invariant under 4 choices of P | `true` | agrees |
| grp.cosets.eg-similar-matrices | P [[1,1],[0,1]] P^-1 | `[ [ 1, 0 ], [ 1, 1 ] ]` | agrees |
| grp.cosets.eg-conjugate-subgroups-s3-d4 | S3: (13)H(13)^-1, (23)H(23)^-1; #classes of subgroups and sizes | `[ [ (), (2,3) ], [ (), (1,3) ], [ 1, 3, 1, 1 ] ]` | agrees |
| grp.cosets.eg-conjugate-subgroups-s3-d4 | D4: conjugates of <s>, of <rs>; sizes of classes of subgroups (with orders) | `[ true, true, [ [ 1, 1 ], [ 2, 1 ], [ 2, 2 ], [ 2, 2 ], [ 4, 1 ], [ 4, 1 ], [ 4, 1 ], [ 8, 1 ] ] ]` | agrees |
| grp.cosets.eg-conjugate-subgroups-s3-d4 | S4: sigma St(i) sigma^-1 = St(sigma(i)) for all sigma, i | `true` | agrees |
| grp.cosets.eg-classes-of-dn | three conjugation rules for 3 <= n <= 12 | `true` | agrees |
| grp.cosets.eg-affine-group-of-q | a t a^-1, a^-1 t a, a t^m a^-1 for m=-3..3 | `[ [ 1, 2 ], [ 1, 1/2 ], [ [ 1, -6 ], [ 1, -4 ], [ 1, -2 ], [ 1, 0 ], [ 1, 2 ], [ 1, 4 ], [ 1, 6 ] ] ]` | agrees |
| grp.cosets.false-same-order-conjugate | D4: order s, order r^2, class of r^2 | `[ 2, 2, [ (1,3)(2,4) ] ]` | agrees |
| grp.cosets.false-same-order-subgroups-conjugate | D4: conjugates of <r^2> | `[ [ (), (1,3)(2,4) ] ]` | agrees |
| grp.cosets.false-conjugate-in-subgroup | (23)(123)(23)^-1; class of (123) in A3 | `[ (1,3,2), [ (1,2,3) ] ]` | agrees |
| grp.cosets.false-element-conjugate-to-inverse | A4 class of (123); contains (132)?; S4 elements conjugating (123) to (132) | `[ [ (2,4,3), (1,2,3), (1,3,4), (1,4,2) ], false, [ (2,3), (1,2), (1,3) ] ]` | agrees |
| grp.cosets.false-conjugate-twice-by-gh | h(gxg^-1)h^-1, gh, (gh)x(gh)^-1, hg, (hg)x(hg)^-1 | `[ (2,3), (1,3,2), (1,3), (1,2,3), (2,3) ]` | agrees |
| grp.cosets.false-conjugate-into-is-equal | a^-1 t a is q -> q + 1/2 | `[ 1, 1/2 ]` | agrees |
| x.grp.cosets.conjugation.01 | (a) (12)(34) (134) ..^-1; (b) (123) (12)(34) ..^-1 | `[ (2,4,3), (1,4)(2,3) ]` | agrees |
| x.grp.cosets.conjugation.01 | (c) r s r^-1 = r^2 s, s r s^-1 = r^3 | `[ true, true, (1,3) ]` | agrees |
| x.grp.cosets.conjugation.01 | (d) Q8 check relations jk=i, ki=j; i j i^-1 = -j; j i j^-1 = -i | `[ true, true, true, true, 8 ]` | agrees |
| x.grp.cosets.conjugation.01 | (e) P A P^-1 | `[ [ 1, 1 ], [ 0, 2 ] ]` | agrees |
| x.grp.cosets.conjugation.02 | classes of D5 | `[ [ "r^0" ], [ "r^0s", "r^1s", "r^2s", "r^3s", "r^4s" ], [ "r^1", "r^4" ], [ "r^2", "r^3" ] ]` | agrees |
| x.grp.cosets.conjugation.02 | classes of D6 | `[ [ "r^0" ], [ "r^0s", "r^2s", "r^4s" ], [ "r^1s", "r^3s", "r^5s" ], [ "r^1", "r^5" ], [ "r^2", "r^4" ], [ "r^3" ] ]` | agrees |
| x.grp.cosets.conjugation.02 | #classes of D_n, n=3..14, vs (n+3)/2 odd, (n+6)/2 even | `[ [ 3, 3, 3 ], [ 4, 5, 5 ], [ 5, 4, 4 ], [ 6, 6, 6 ], [ 7, 5, 5 ], [ 8, 7, 7 ], [ 9, 6, 6 ], [ 10, 8, 8 ], [ 11, 7, 7 ], [ 12, 9, 9 ], [ 13, 8, 8 ], [ 14, 10...` | agrees |
| x.grp.cosets.conjugation.05 | order of <a,x>; a x a^-1 = x^2; a^-k x a^k = x^(4^k), k=0..6 | `[ 21, true, [ true, true, true, true, true, true, true ] ]` | agrees |
| x.grp.cosets.conjugation.05 | affine Q: t=-1 example: a x a^-1 for a: q->-q, x: q->q+1 | `[ 1, -1 ]` | agrees |
| x.grp.cosets.conjugation.07 | (ab)^-1, abc, acb | `[ (1,2,3), (), (1,2,3) ]` | agrees |
| x.grp.cosets.conjugation.07 | abc conjugate to bca in all groups of order <= 10 | `true` | agrees |
| x.grp.cosets.conjugation.08 | (a) A4 classes of subgroups: [order, size] | `[ [ 1, 1 ], [ 2, 3 ], [ 3, 4 ], [ 4, 1 ], [ 12, 1 ] ]` | agrees |
| x.grp.cosets.conjugation.08 | (a) (123) conj of (12)(34); (132) conj | `[ (1,4)(2,3), (1,3)(2,4) ]` | agrees |
| x.grp.cosets.conjugation.08 | (b) <(12)>~<(34)>, <(12)(34)>~<(13)(24)>, <(12)>~<(12)(34)> in S4 | `[ true, true, false, (3,4), (1,3)(2,4) ]` | agrees |
| x.grp.cosets.conjugation.09 | (a) every element of D_n conjugate to inverse, n=3..12 | `true` | agrees |
| x.grp.cosets.conjugation.09 | (b) (123)~(132) in A4; (c) (12)~(12)(34) in S4 | `[ false, false ]` | agrees |
| x.grp.cosets.conjugation.11 | (13){e,(12)}(13)^-1 | `[ (), (2,3) ]` | agrees |
| x.grp.cosets.conjugation.17 | (b) P [[1,1],[0,1]] P | `[ [ 1, 0 ], [ 1, 1 ] ]` | agrees |
| x.grp.cosets.conjugation.17 | (c) I central; (d) dets 2, 3 | `[ 2, 3 ]` | agrees |
| x.grp.cosets.conjugation.17 | (e) class sizes of GL2(F2) | `[ [ 1, 1 ], [ 2, 1 ], [ 3, 1 ] ]` | agrees |
| x.grp.cosets.conjugation.17 | (e) Q [[0,1],[1,0]] Q^-1 = [[1,0],[1,1]]; S [[0,1],[1,1]] S^-1 = [[1,1],[1,0]]; orders of listed elements | `[ true, true, [ 2, 2, 2, 3, 3 ] ]` | agrees |
| x.grp.cosets.conjugation.10 | a t^k a^-1 = translation by 2k (k=-5..5) | `true` | agrees |

Not CAS-checkable or not checked:

- `x.grp.cosets.conjugation.03` (fill-step): fill-step: the missing step is a general argument.
- `x.grp.cosets.conjugation.04` (prove): prove exercise: a general proof.
- `x.grp.cosets.conjugation.06` (explore): explore exercise: open-ended.
- `x.grp.cosets.conjugation.12` (prove): prove exercise: a general proof.
- `x.grp.cosets.conjugation.13` (prove): prove exercise: a general proof.
- `x.grp.cosets.conjugation.14` (prove): prove exercise: a general proof.
- `x.grp.cosets.conjugation.15` (prove): prove exercise: a general proof.
- `x.grp.cosets.conjugation.16` (prove): prove exercise: a general proof.
- `x.grp.cosets.conjugation.18` (prove): prove exercise: a general proof.
- `x.grp.cosets.conjugation.19` (prove): prove exercise: a general proof.

### Discrepancies

None.

## 08-normal-subgroups.md

Checked: 32 claims in 19 units. Not CAS-checkable: 13 units (listed below the table), plus 13 theorem, proof and definition units, which are general statements. No discrepancy found in 32 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.cosets.pair-rotations-and-a-reflection-in-d4 | rs, r^2s, r^3s, sr = r^3 s | `[ (1,2)(3,4), (1,3), (1,4)(2,3), true ]` | agrees |
| grp.cosets.pair-rotations-and-a-reflection-in-d4 | R: left cosets = right cosets; RR, R(sR), (sR)R, (sR)(sR); sRs^-1 = R | `[ true, true, true, true, true, true ]` | agrees |
| grp.cosets.pair-rotations-and-a-reflection-in-d4 | H=<s>: left cosets gH and right Hg for g = e, r, r^2, r^3 | `[ [ [ (), (2,4) ], [ (), (2,4) ] ], [ [ (1,2)(3,4), (1,2,3,4) ], [ (1,2,3,4), (1,4)(2,3) ] ], [ [ (1,3), (1,3)(2,4) ], [ (1,3), (1,3)(2,4) ] ], [ [ (1,4,3,2)...` | agrees |
| grp.cosets.pair-rotations-and-a-reflection-in-d4 | (rH)(rH) = {e,r^2,s,r^2s}?, r s r^-1 = r^2 s | `[ true, true ]` | agrees |
| grp.cosets.eg-normal-subgroups | A_n normal in S_n, n=3,4,5; rotations normal in D_n, n=3..12; SL2(3) normal in GL2(3); V4 normal in S4 | `[ [ true, true, true ], true, true, true ]` | agrees |
| grp.cosets.eg-normal-subgroups | g t_b g^-1 = t_(alpha b) for (alpha,beta,b) = (2,3,1), (-1/2,5,3), (7,-1,-2/3) | `[ true, true, true ]` | agrees |
| grp.cosets.eg-not-normal | r s r^-1 in <s>?; (14)(12)(14)^-1; St(4)^(14) = St(1) | `[ (1,3), false, (2,4), true ]` | agrees |
| grp.cosets.eg-not-normal | w u w^-1 | `[ [ 1, 0 ], [ 1, 1 ] ]` | agrees |
| grp.cosets.eg-normal-subgroups-of-s4 | S4 class sizes; possible sums; those dividing 24 | `[ [ [ 1, 1 ], [ 3, 1 ], [ 6, 2 ], [ 8, 1 ] ], [ 1, 4, 7, 9, 10, 12, 13, 15, 16, 18, 21, 24 ], [ 1, 4, 12, 24 ] ]` | agrees |
| grp.cosets.eg-normal-subgroups-of-s4 | #subgroups of S4, orders of normal subgroups | `[ 30, [ 1, 4, 12, 24 ] ]` | agrees |
| grp.cosets.eg-product-of-cosets-in-s3 | aH, four products, \|(aH)(aH)\|, (aA3)(aA3) = A3 | `[ [ (1,2,3), (1,3) ], [ (), (1,2), (2,3), (1,3,2) ], 4, true ]` | agrees |
| grp.cosets.false-every-subgroup-normal | (13)(12)(13)^-1; smallest non-normal subgroup's group order | `[ (2,3), 6 ]` | agrees |
| grp.cosets.false-normal-means-elementwise-commuting | (12)(123), (123)(12), (132)(12) | `[ (2,3), (1,3), (2,3) ]` | agrees |
| grp.cosets.false-all-subgroups-normal-implies-abelian | Q8: #subgroups, all normal, abelian; D4 all normal?; smallest non-abelian group with all subgroups normal | `[ 6, true, false, false, [ 8, 4 ], "Q8" ]` | agrees |
| grp.cosets.false-one-sided-containment | g^-1 t g for g: q->2q, t: q->q+1 | `[ 1, 1/2 ]` | agrees |
| grp.cosets.false-generator-test-without-inverses | a b a^-1, a^-1 b a | `[ [ 1, 2 ], [ 1, 1/2 ] ]` | agrees |
| grp.cosets.false-generator-test-without-inverses | on -3..5: sigma (2 3) sigma^-1 = (3 4); sigma^-1 (0 1) sigma = (-1 0) | `[ true, true ]` | agrees |
| grp.cosets.false-union-of-classes-is-normal-subgroup | D6: class of s = {s, sr^2, sr^4}?; {e} u class closed?; s*sr^2 = r^2 | `[ true, false, true, true, true ]` | agrees |
| x.grp.cosets.normal-subgroups.01 | S3: orders of normal subgroups; #subgroups | `[ [ 1, 3, 6 ], 6 ]` | agrees |
| x.grp.cosets.normal-subgroups.02 | (a) D4 normal subgroups: generators listed in lesson normal? | `[ true, true, true, true, true, true ]` | agrees |
| x.grp.cosets.normal-subgroups.02 | (a) reflection subgroups normal?; #normal subgroups | `[ [ false, false, false, false ], 6 ]` | agrees |
| x.grp.cosets.normal-subgroups.02 | (b) Q8 #normal subgroups | `6` | agrees |
| x.grp.cosets.normal-subgroups.03 | (d) normal subgroups of order 2 central, groups <= 24 | `true` | agrees |
| x.grp.cosets.normal-subgroups.03 | (c) (123) commutes with (12)? | `false` | agrees |
| x.grp.cosets.normal-subgroups.07 | A4 class sizes; sums; dividing 12; normal subgroups' orders | `[ [ [ 1, 1 ], [ 3, 1 ], [ 4, 2 ] ], [ 1, 4, 5, 8, 9, 12 ], [ 1, 4, 12 ], [ 1, 4, 12 ] ]` | agrees |
| x.grp.cosets.normal-subgroups.09 | (b) P X P^-1; (c); (e) P X P^-1 and X X^T | `[ [ [ 1, 1 ], [ 0, 2 ] ], [ [ 1, 0 ], [ 1, 1 ] ], [ [ 0, -2 ], [ 1/2, 0 ] ], [ [ 1, 0 ], [ 0, 1 ] ] ]` | agrees |
| x.grp.cosets.normal-subgroups.09 | (a),(d) in GL2(3)/GL3(2) instances: scalars normal, SL normal; diagonal, upper triangular normal? | `[ true, true, false, false ]` | agrees |
| x.grp.cosets.normal-subgroups.15 | a b a^-1 = b^2, a^-1 b a not a translation by an integer | `[ true, [ 1, 1/2 ] ]` | agrees |
| x.grp.cosets.normal-subgroups.16 | (a) H*(13)H | `[ (2,3), (1,2,3), (1,3,2), (1,3) ]` | agrees |
| x.grp.cosets.normal-subgroups.16 | (b) #pairs (X,Y) with XY a left coset; all have Y = H? | `[ 3, true ]` | agrees |
| x.grp.cosets.normal-subgroups.21 | (a) condition iff normal; (c) HnK normal in K: groups <= 24 | `[ true, true ]` | agrees |
| x.grp.cosets.normal-subgroups.21 | (b) (13)(12)(34)(13)^-1, in K?, K normal in S4? | `[ (1,4)(2,3), false, false ]` | agrees |

Not CAS-checkable or not checked:

- `x.grp.cosets.normal-subgroups.04` (fill-step): fill-step: the missing step is a general argument.
- `x.grp.cosets.normal-subgroups.05` (order-lines): order-lines: proof structure, no computation.
- `x.grp.cosets.normal-subgroups.06` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-subgroups.08` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-subgroups.10` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-subgroups.11` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-subgroups.12` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-subgroups.13` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-subgroups.14` (example-hunt): permutations of Z, infinite.
- `x.grp.cosets.normal-subgroups.17` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-subgroups.18` (explore): explore exercise: open-ended.
- `x.grp.cosets.normal-subgroups.19` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-subgroups.20` (prove): prove exercise: a general proof.

### Discrepancies

None.

## 09-normal-calculus.md

Checked: 46 claims in 21 units. Not CAS-checkable: 10 units (listed below the table), plus 19 theorem, proof and definition units, which are general statements. No discrepancy found in 46 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.cosets.pair-reflection-in-d4-and-double-transposition-in-a4 | Case1: V abelian, K normal in V, V normal in D4, r s r^-1, in K? | `[ true, true, true, (1,3), false, true ]` | agrees |
| grp.cosets.pair-reflection-in-d4-and-double-transposition-in-a4 | Case2: K normal in V4, V4 normal in A4, (123)(12)(34)(123)^-1 | `[ true, true, (1,4)(2,3) ]` | agrees |
| grp.cosets.eg-hn-in-s4 | \|HnN\|, \|HN\|, (12)*each of V4 | `[ 1, 8, [ (3,4), (1,3,2,4), (1,4,2,3) ] ]` | agrees |
| grp.cosets.eg-hn-in-s4 | rho^2, order rho, HN = <rho,(12)>, rho (12) rho^-1, HN normal in S4 | `[ (1,2)(3,4), 4, true, (3,4), false ]` | agrees |
| grp.cosets.eg-hn-in-s4 | <(12)>V4, <(13)>V4, <(14)>V4 distinct and all subgroups of order 8 | `[ 3, true ]` | agrees |
| grp.cosets.eg-element-of-order-fifteen | \|G\|, (48)(57) conj of (45678), P,Q normal, order of (123)(45678), abelian | `[ 30, (4,8,7,6,5), true, true, 15, false ]` | agrees |
| grp.cosets.eg-d4-product-of-normal-abelian | R,V normal & abelian; \|RnV\|; \|RV\|; rs; sr = r^3 s | `[ true, true, true, true, 2, 8, (1,2)(3,4), (1,4)(2,3), true ]` | agrees |
| grp.cosets.eg-normal-subgroup-lattices | D4, Q8, S4: normal subgroup orders; modular law on all triples | `[ [ [ 1, 2, 4, 4, 4, 8 ], true ], [ [ 1, 2, 4, 4, 4, 8 ], true ], [ [ 1, 4, 12, 24 ], true ] ]` | agrees |
| grp.cosets.eg-normal-subgroup-lattices | D4: R n (VV') = R, (RnV)(RnV') = Z; pairwise intersections of order-4 normal subgroups | `[ true, 2, [ [ (), (1,3)(2,4) ], [ (), (1,3)(2,4) ], [ (), (1,3)(2,4) ] ] ]` | agrees |
| grp.cosets.eg-normal-subgroup-lattices | S4 normal subgroups form a chain | `true` | agrees |
| grp.cosets.false-normality-transitive | groups of order <= 16 with K normal in N normal in G, K not normal in G | `[ [ 8, 3 ], [ 12, 3 ], [ 16, 3 ], [ 16, 4 ], [ 16, 6 ], [ 16, 7 ], [ 16, 8 ], [ 16, 9 ], [ 16, 11 ], [ 16, 13 ] ]` | agrees |
| grp.cosets.false-normality-transitive | order-8 witnesses (D4 = [8,3]) | `[ [ 8, 3 ] ]` | agrees |
| grp.cosets.false-disjoint-subgroups-commute | (12)(123), (123)(12), c = n m n^-1 m^-1, (12)(23) | `[ (2,3), (1,3), (1,2,3), (1,2,3) ]` | agrees |
| grp.cosets.false-disjoint-subgroups-commute | pieces: n m n^-1, m n^-1 m^-1 | `[ (1,3,2), (2,3) ]` | agrees |
| grp.cosets.false-intersection-with-normal-is-normal | S4: <(1234)> n A4; normal?; conj by (12) | `[ [ (), (1,3)(2,4) ], false, (1,4)(2,3) ]` | agrees |
| grp.cosets.false-permutable-is-normal | \|G\|, order a, order b, b a b^-1 = a^5, B normal?, a b a^-1 = a^4 b | `[ 16, 8, 2, true, false, true, [ 16, 6 ] ]` | agrees |
| grp.cosets.false-permutable-is-normal | B permutes with every subgroup; all pairs of subgroups permute | `[ true, true ]` | agrees |
| grp.cosets.false-permutable-is-normal | groups of order < 16 with a permutable non-normal subgroup | `[  ]` | agrees |
| grp.cosets.false-permutable-is-normal | permutable = normal in S3, D4, Q8, A4, S4 | `[ true, true, true, true, true ]` | agrees |
| grp.cosets.false-permutable-is-normal | non-abelian groups of order < 16 (count) | `8` | agrees |
| grp.cosets.false-normal-product-has-normal-factor | D4: HK = V?, HK normal, H normal, K normal, r(r^2s)r^-1 = s | `[ true, true, false, false, true ]` | agrees |
| grp.cosets.false-normal-product-has-normal-factor | S4: \|DS\|, D normal, S normal | `[ 24, false, false ]` | agrees |
| grp.cosets.false-normal-product-has-normal-factor | witnesses of order < 8 | `[  ]` | agrees |
| x.grp.cosets.normal-calculus.01 | (a) | `[ true, 1, 12, 12 ]` | agrees |
| x.grp.cosets.normal-calculus.01 | (b) | `[ true, 1, 12, 12 ]` | agrees |
| x.grp.cosets.normal-calculus.01 | (c) | `[ true, 2, 24, 24 ]` | agrees |
| x.grp.cosets.normal-calculus.01 | (d) | `[ true, 1, 24, 24 ]` | agrees |
| x.grp.cosets.normal-calculus.01 | (b) H = {e,r^3,s,r^3s} is a subgroup of order 4 | `4` | agrees |
| x.grp.cosets.normal-calculus.02 | (b),(d) hold in groups of order <= 24 | `[ true, true ]` | agrees |
| x.grp.cosets.normal-calculus.02 | (f) rho (12) rho^-1, H normal in HN? | `[ (3,4), false ]` | agrees |
| x.grp.cosets.normal-calculus.03 | D6 normal subgroups (orders); listed ones normal | `[ [ 1, 2, 3, 6, 6, 6, 12 ], [ true, true, true, true, true ] ]` | agrees |
| x.grp.cosets.normal-calculus.03 | (a) proper inclusions among A,B,R,P,P' | `[ [ "A", "R", true ], [ "B", "R", true ], [ "B", "P", true ], [ "B", "P'", true ] ]` | agrees |
| x.grp.cosets.normal-calculus.03 | (b) B(AnP), BA n P; (c) R n PP', (RnP)(RnP') | `[ true, true, 6, 3 ]` | agrees |
| x.grp.cosets.normal-calculus.03 | modular law on all triples of normal subgroups of D6 | `true` | agrees |
| x.grp.cosets.normal-calculus.04 | (a) (13)(12)(34)(13)^-1; (b) all K' with K' normal in N normal in S4, K' not normal | `[ (1,4)(2,3), [ [ (), (1,2)(3,4) ], [ (), (1,3)(2,4) ], [ (), (1,4)(2,3) ] ] ]` | agrees |
| x.grp.cosets.normal-calculus.05 | class of s in N = {s}; r s r^-1 in N | `[ [ (2,4) ], true ]` | agrees |
| x.grp.cosets.normal-calculus.10 | line E: V4 generated by (12)(34),(13)(24) cyclic? | `false` | agrees |
| x.grp.cosets.normal-calculus.12 | (b) <s><rs>, <rs><s>; s*rs, rs*s; (c) Q8 all permutable | `[ [ (), (2,4), (1,2)(3,4), (1,4,3,2) ], [ (), (2,4), (1,2)(3,4), (1,2,3,4) ], true, true, true ]` | agrees |
| x.grp.cosets.normal-calculus.12 | (d) permutable of prime index => normal, groups <= 24 | `true` | agrees |
| x.grp.cosets.normal-calculus.13 | (a) smallest non-abelian G = NM with N,M abelian normal | `[ 8, "D8" ]` | agrees |
| x.grp.cosets.normal-calculus.13 | (b) sweep groups <= 32 | `true` | agrees |
| x.grp.cosets.normal-calculus.14 | orders of minimal / maximal normal subgroups: D4, Q8, A4, S4, D6 | `[ [ [ 2 ], [ 4, 4, 4 ] ], [ [ 2 ], [ 4, 4, 4 ] ], [ [ 4 ], [ 4 ] ], [ [ 4 ], [ 12 ] ], [ [ 2, 3 ], [ 6, 6, 6 ] ] ]` | agrees |
| x.grp.cosets.normal-calculus.14 | D4 minimal normal = <r^2>; D6 minimal = <r^3>,<r^2> | `[ true, true ]` | agrees |
| x.grp.cosets.normal-calculus.17 | (a) Q8 x C4 Hamiltonian?; (b) Q8 x C_n Hamiltonian for n=1..8 | `[ false, [ [ 1, true ], [ 2, true ], [ 3, true ], [ 4, false ], [ 5, true ], [ 6, true ], [ 7, true ], [ 8, false ] ] ]` | agrees |
| x.grp.cosets.normal-calculus.17 | (a) <(i,c)> normal in Q8 x C4?; conj by (j,e) in X? | `[ false, false ]` | agrees |
| x.grp.cosets.normal-calculus.21 | (b) subgroups of cyclic normal subgroups normal: groups <= 24 | `true` | agrees |

Not CAS-checkable or not checked:

- `x.grp.cosets.normal-calculus.06` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-calculus.07` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-calculus.08` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-calculus.09` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-calculus.11` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-calculus.15` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-calculus.16` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-calculus.18` (explore): explore exercise: open-ended.
- `x.grp.cosets.normal-calculus.19` (prove): prove exercise: a general proof.
- `x.grp.cosets.normal-calculus.20` (prove): prove exercise: a general proof.

### Discrepancies

None.

## 10-index-two.md

Checked: 53 claims in 19 units. Not CAS-checkable: 14 units (listed below the table), plus 20 theorem, proof and definition units, which are general statements. No discrepancy found in 53 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.cosets.pair-rotations-in-d4-and-even-permutations-in-s3 | r^2, r^3, rs, r^2s, r^3s (lesson products) | `[ (1,3)(2,4), (1,4,3,2), (1,2)(3,4), (1,3), (1,4)(2,3) ]` | agrees |
| grp.cosets.pair-rotations-in-d4-and-even-permutations-in-s3 | sR = F, Rs = F, s.rs = r^3, all squares in R | `[ true, true, true, true ]` | agrees |
| grp.cosets.pair-rotations-in-d4-and-even-permutations-in-s3 | S3: (12)(123), (12)(132), (12)A3 = T = A3(12), (12)(13), squares in A3 | `[ (2,3), (1,3), true, true, (1,3,2), true ]` | agrees |
| grp.cosets.pair-rotations-in-d4-and-even-permutations-in-s3 | parity table holds in both cases (inside/outside product rule) | `[ true, true ]` | agrees |
| grp.cosets.eg-standard-index-two | D_n, n=3..10: rotations <r> has index 2 and is normal | `[ [ 2, true ], [ 2, true ], [ 2, true ], [ 2, true ], [ 2, true ], [ 2, true ], [ 2, true ], [ 2, true ] ]` | agrees |
| grp.cosets.eg-standard-index-two | A_n index 2 in S_n, n=2..6 | `[ 2, 2, 2, 2, 2 ]` | agrees |
| grp.cosets.eg-index-two-in-v4-d4-q8 | C2 x C2: #index2, pairwise meets = D, \|D\|, D = squares, each outside D in exactly one, each = both-or-neither | `[ 3, true, 1, true, true, true ]` | agrees |
| grp.cosets.eg-index-two-in-v4-d4-q8 | D8: #index2, pairwise meets = D, \|D\|, D = squares, each outside D in exactly one, each = both-or-neither | `[ 3, true, 2, true, true, true ]` | agrees |
| grp.cosets.eg-index-two-in-v4-d4-q8 | Q8: #index2, pairwise meets = D, \|D\|, D = squares, each outside D in exactly one, each = both-or-neither | `[ 3, true, 2, true, true, true ]` | agrees |
| grp.cosets.eg-index-two-in-v4-d4-q8 | D4: index-2 subgroups are <r>, {e,r^2,s,r^2s}, {e,r^2,rs,r^3s} | `true` | agrees |
| grp.cosets.false-index-three-normal | gK, Kg, g(12)g^-1, normal? | `[ [ (1,2,3), (1,3) ], [ (1,3,2), (1,3) ], (2,3), false ]` | agrees |
| grp.cosets.false-index-three-normal | smallest order with a non-normal subgroup of index 3 (sweep orders 1..30) | `6` | agrees |
| grp.cosets.false-index-three-normal | (13)^3 in K? | `false` | agrees |
| grp.cosets.false-index-three-meets-subgroup | [S3:H], \|K n H\|, [K:KnH] | `[ 3, 1, 2 ]` | agrees |
| grp.cosets.false-even-order-has-index-two | A4 #index2 subgroups; #3-cycles; smallest even order with a group lacking index 2 (to 30) | `[ 0, 8, 12, [ [ 12, 3 ] ] ]` | agrees |
| grp.cosets.false-index-two-unique | V4 count; orders 1..3 max count | `[ 3, 1 ]` | agrees |
| grp.cosets.false-index-two-unique | no group up to order 32 has exactly 2 index-2 subgroups; counts seen | `[ 0, 1, 3, 7, 15, 31 ]` | agrees |
| grp.cosets.false-index-two-splits-off | C4: orders outside H={0,2}; C4 iso C2xC2? | `[ [ 4, 4 ], false ]` | agrees |
| grp.cosets.false-index-two-splits-off | groups of order <4 with index-2 subgroup | `[ [ 2, 1 ] ]` | agrees |
| grp.cosets.false-index-two-splits-off | S3 abelian?, A3xC2 abelian? | `[ false, true ]` | agrees |
| grp.cosets.false-contains-squares-means-index-two | C2^k, k=1..5: index of {e}; all squares e | `[ [ 2, true ], [ 4, true ], [ 8, true ], [ 16, true ], [ 32, true ] ]` | agrees |
| grp.cosets.false-contains-squares-means-index-two | sweep orders 1..32: index of square subgroup Q0 is a power of 2; #index-2 subgroups = 2^k-1 where [G:Q0]=2^k (Ex 20) | `true` | agrees |
| grp.cosets.false-contains-squares-means-index-two | smallest order with a proper subgroup containing all squares, index <> 2 | `4` | agrees |
| x.grp.cosets.index-two.01 | a D: K n A4, [K : K n A4] | `[ [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], 2 ]` | agrees |
| x.grp.cosets.index-two.01 | b <(123)>: K n A4, [K : K n A4] | `[ [ (), (1,2,3), (1,3,2) ], 1 ]` | agrees |
| x.grp.cosets.index-two.01 | c Stab(4): K n A4, [K : K n A4] | `[ [ (), (1,2,3), (1,3,2) ], 2 ]` | agrees |
| x.grp.cosets.index-two.01 | d <(1234)>: K n A4, [K : K n A4] | `[ [ (), (1,3)(2,4) ], 2 ]` | agrees |
| x.grp.cosets.index-two.01 | e V: K n A4, [K : K n A4] | `[ [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], 1 ]` | agrees |
| x.grp.cosets.index-two.01 | f <(12),(34)>: K n A4, [K : K n A4] | `[ [ (), (1,2)(3,4) ], 2 ]` | agrees |
| x.grp.cosets.index-two.01 | (a) D equals the listed 8 elements | `true` | agrees |
| x.grp.cosets.index-two.02 | sweep orders 1..32: every index-2 subgroup contains all squares | `true` | agrees |
| x.grp.cosets.index-two.03 | (a) sweep 1..32: elements outside index-2 subgroup have even order | `true` | agrees |
| x.grp.cosets.index-two.03 | (d) sweep 1..32: odd-order subgroups lie in every index-2 subgroup | `true` | agrees |
| x.grp.cosets.index-two.03 | (e) (12) in A3? | `false` | agrees |
| x.grp.cosets.index-two.05 | D_n, n=3..16: number of index-2 subgroups | `[ [ 3, 1 ], [ 4, 3 ], [ 5, 1 ], [ 6, 3 ], [ 7, 1 ], [ 8, 3 ], [ 9, 1 ], [ 10, 3 ], [ 11, 1 ], [ 12, 3 ], [ 13, 1 ], [ 14, 3 ], [ 15, 1 ], [ 16, 3 ] ]` | agrees |
| x.grp.cosets.index-two.05 | D_n even n=4..16: index-2 subgroups = <r>, <r^2,s>, <r^2,rs> | `[ true, true, true, true, true, true, true ]` | agrees |
| x.grp.cosets.index-two.06 | (a) Z4xZ2, (b) S4, (c) A4xC2: number of index-2 subgroups | `[ 3, 1, 1 ]` | agrees |
| x.grp.cosets.index-two.06 | (a) the three in Z4xZ2 (as subsets of Z/4 x Z/2) | `true` | agrees |
| x.grp.cosets.index-two.06 | (b) (1234)^2, (1324)^2, (1243)^2 (lesson products) | `[ (1,3)(2,4), (1,2)(3,4), (1,4)(2,3) ]` | agrees |
| x.grp.cosets.index-two.08 | S3,H=A3,S=S3: S n H = A3 (line D false)?, \|S\| divides \|H\| (line G)? | `[ true, false ]` | agrees |
| x.grp.cosets.index-two.08 | sweep 1..32: [G:H]=2, S not in H => \|S n H\| = \|S\|/2 | `true` | agrees |
| x.grp.cosets.index-two.09 | gH, Hg, G\H for H=<(12)>, g=(13) | `[ [ (1,2,3), (1,3) ], [ (1,3,2), (1,3) ], [ (2,3), (1,2,3), (1,3,2), (1,3) ] ]` | agrees |
| x.grp.cosets.index-two.14 | (a) \|P\|, index, normal?, r s r^-1 = r^2 s?, #conjugates, conjugates by e,r,r^2 as listed | `[ 4, 3, false, true, 3, true ]` | agrees |
| x.grp.cosets.index-two.14 | (a) groups of order 12 with a non-normal index-3 subgroup | `[ "C3 : C4", "D12" ]` | agrees |
| x.grp.cosets.index-two.14 | (b) \|Stab(4)\|, index, normal?, (34)(123)(34) | `[ 6, 4, false, (1,2,4) ]` | agrees |
| x.grp.cosets.index-two.14 | (c) \|SL(2,3)\|, order histogram [1,2,3,4,6], #trace0, #index2, # with trace 1 / -1 | `[ 24, [ 1, 1, 8, 6, 8 ], 6, 0, 9, 9 ]` | agrees |
| x.grp.cosets.index-two.14 | (c) elements of order 6 = -x for x of order 3 | `true` | agrees |
| x.grp.cosets.index-two.14 | groups of order 24 with no index-2 subgroup | `[ "SL(2,3)" ]` | agrees |
| x.grp.cosets.index-two.15 | (a) [D4:K], [K:H], H normal in D4?, r s r^-1 = r^2 s | `[ 2, 2, false, true ]` | agrees |
| x.grp.cosets.index-two.15 | (b),(c) sweep 1..32: index-2 subgroups contain all order-3 elements; groups with index 2 have an involution | `[ true, true ]` | agrees |
| x.grp.cosets.index-two.15 | (d) S3: #index2, #involutions | `[ 1, 3 ]` | agrees |
| x.grp.cosets.index-two.22 | (a) model Z/60: [K : K n 2Z] for K = 3Z, 4Z, 10Z, 15Z; \|K n H\| relative to <z^6>, <z^30> | `[ [ 2, 1, 1, 2 ], true, true ]` | agrees |
| x.grp.cosets.index-two.22 | (b) parity of a+b on (a,0), (a,a), (a,2a): in H iff a even / always / iff a even | `[ true, true, true ]` | agrees |

Not CAS-checkable or not checked:

- `grp.cosets.eg-cut-in-half-without-counting` (example): infinite groups Z and Z x Z (the same numbers are checked in a finite model of Z/60 under Exercise 22).
- `grp.cosets.eg-every-element-a-square` (example): the group C^x, infinite.
- `x.grp.cosets.index-two.04` (prove): prove exercise: a general proof.
- `x.grp.cosets.index-two.07` (compute): infinite groups R^x, O_2, R and Q^x.
- `x.grp.cosets.index-two.10` (prove): prove exercise: a general proof.
- `x.grp.cosets.index-two.11` (prove): prove exercise: a general proof.
- `x.grp.cosets.index-two.12` (prove): prove exercise: a general proof.
- `x.grp.cosets.index-two.13` (prove): prove exercise: a general proof.
- `x.grp.cosets.index-two.16` (prove): prove exercise: a general proof.
- `x.grp.cosets.index-two.17` (prove): prove exercise: a general proof.
- `x.grp.cosets.index-two.18` (explore): explore exercise: open-ended.
- `x.grp.cosets.index-two.19` (prove): prove exercise: a general proof.
- `x.grp.cosets.index-two.20` (prove): prove exercise: a general proof.
- `x.grp.cosets.index-two.21` (explore): explore exercise: open-ended.

### Discrepancies

None.

## 11-quotient-group.md

Checked: 37 claims in 28 units. Not CAS-checkable: 11 units (listed below the table), plus 18 theorem, proof and definition units, which are general statements. No discrepancy found in 37 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.cosets.pair-residues-quaternions-and-s3 | Case 1: (2+5), (8-1), (14+11) mod 6 | `[ 1, 1, 1 ]` | agrees |
| grp.cosets.pair-residues-quaternions-and-s3 | Case 2: ij, (-i)j, i(-j), (-i)(-j) all in kZ; every square in Z; i*i = -1, i*(-i) = 1 | `[ true, true, true, true ]` | agrees |
| grp.cosets.pair-residues-quaternions-and-s3 | Case 2: Q8 cosets of {1,-1} multiply through representatives (well defined) | `true` | agrees |
| grp.cosets.pair-residues-quaternions-and-s3 | Case 3: (13)(12), (23)(12), (13)H, (2 3)H, (13)(13), (123)(123), H(13) | `[ (1,2,3), (1,3,2), [ (1,2,3), (1,3) ], [ (2,3), (1,3,2) ], (), (1,3,2), [ (1,3,2), (1,3) ] ]` | agrees |
| grp.cosets.eg-residues-and-circle | orders in Q/Z: 3/8, 1/n (n=1..10) = denominator | `[ 8, [ 1, 2, 3, 4, 5, 6, 7, 8, 9, 10 ] ]` | agrees |
| grp.cosets.eg-quotients-by-centre-d4-q8 | Z(D4) = <r^2>; cosets rZ, sZ, rsZ; D4/Z, Q8/Z ids; #order-2 elements D4, Q8 | `[ true, [ (1,2,3,4), (1,4,3,2) ], [ (2,4), (1,3) ], [ (1,2)(3,4), (1,4)(2,3) ], [ 4, 2 ], [ 4, 2 ], 5, 1 ]` | agrees |
| grp.cosets.eg-a4-s4-mod-v4 | V normal in S4, A4/V id, S4/V id, (12)(123), (123)(12), (13)^-1(23)= (13)(23), in V? | `[ true, [ 3, 1 ], [ 6, 1 ], "S3", (2,3), (1,3), (1,3,2), false ]` | agrees |
| grp.cosets.eg-gl-mod-sl | \|GL(2,3)\|, \|SL(2,3)\|, index; GL/SL id = C2 | `[ 48, 24, 2, [ 2, 1 ] ]` | agrees |
| grp.cosets.eg-integer-matrices-mod-even | 2x2 matrices over GF(2) under addition: count; every A has A+A = 0 | `[ 16, true ]` | agrees |
| grp.cosets.eg-squaring-on-residues | 3^2, 5^2; a^2 = a mod 2 (a in -20..20); a^2 mod 4 depends only on a mod 2; 1,3 mod 4 | `[ 9, 25, true, true, [ 1, 3 ] ]` | agrees |
| grp.cosets.eg-partition-of-multiplicative-integers | 0*2, 1*2 | `[ 0, 2 ]` | agrees |
| grp.cosets.eg-reflection-subgroup-of-d4 | sr = r^3 s; rH, r^2H, r^3H; rs, r^3s; e*r in rH, s*r in r^3H; r s r^-1 = r^2 s | `[ true, [ (1,2)(3,4), (1,2,3,4) ], [ (1,3), (1,3)(2,4) ], [ (1,4,3,2), (1,4)(2,3) ], (1,2)(3,4), (1,4)(2,3), true, true, true ]` | agrees |
| grp.cosets.false-quotient-by-any-subgroup | (13)H = (123)H; (13)(13)H; (123)(123)H = (132)H = (23)H | `[ true, [ (), (1,2) ], true, true ]` | agrees |
| grp.cosets.false-quotient-is-a-subgroup | groups of order <= 16 with a quotient not isomorphic to any subgroup | `[ [ [ 8, 4 ], false ], [ [ 12, 1 ], false ], [ [ 16, 3 ], false ], [ [ 16, 4 ], false ], [ [ 16, 9 ], false ], [ [ 16, 12 ], false ], [ [ 16, 13 ], false ] ]` | agrees |
| grp.cosets.false-quotient-is-a-subgroup | S4/V iso Stab(4), D4/Z iso {e,r^2,s,r^2s} | `[ true, true ]` | agrees |
| grp.cosets.false-abelian-by-abelian | S3: A3 abelian, S3/A3 abelian, S3 abelian; smallest non-abelian order | `[ true, true, false, 6 ]` | agrees |
| grp.cosets.false-isomorphic-normal-subgroups-isomorphic-quotients | Z4xZ2: G/<(2,0)>, G/<(0,1)> ids | `[ [ 4, 2 ], [ 4, 1 ] ]` | agrees |
| grp.cosets.false-isomorphic-normal-subgroups-isomorphic-quotients | witness orders <= 16 (isomorphic normal subgroups, non-isomorphic quotients) | `[ [ 8, 2 ], [ 16, 3 ], [ 16, 4 ], [ 16, 5 ], [ 16, 6 ], [ 16, 10 ], [ 16, 11 ], [ 16, 12 ] ]` | agrees |
| grp.cosets.false-same-pieces-same-group | C4 vs V4, C6 vs S3, D4 vs Q8: N ids, G/N ids, G ids | `[ [ true, true, false ], [ true, true, false ], [ true, true, false ] ]` | agrees |
| x.grp.cosets.quotient-group.01 | \|H\|, orders of 2+H, 3+H, 5+H, quotient cyclic?, table (a+b mod 4) | `[ 3, [ 2, 4, 4 ], true, true ]` | agrees |
| x.grp.cosets.quotient-group.02 | (a) orders of (1,1),(3,3),(2,0),(3,1) mod <(2,2)> (fail = none up to 1000); (b) 5/12, 3/2, 3/4 | `[ [ 2, 2, fail, fail ], [ 12, 2, 4 ] ]` | agrees |
| x.grp.cosets.quotient-group.03 | (a) \|U\|, H, cosets of H, U/H id | `[ 8, [ 1, 4 ], [ [ 1, 4 ], [ 2, 8 ], [ 7, 13 ], [ 11, 14 ] ], [ 4, 2 ] ]` | agrees |
| x.grp.cosets.quotient-group.03 | (b) D6/<r^3> structure | `S3` | agrees |
| x.grp.cosets.quotient-group.04 | (c) V4 cyclic?; (b) S3 witness as before | `[ false ]` | agrees |
| x.grp.cosets.quotient-group.04 | (a) sweep <= 32: quotients of abelian groups abelian; (c) groups <= 32 with cyclic N and cyclic G/N but G not cyclic exist | `[ true, 4 ]` | agrees |
| x.grp.cosets.quotient-group.05 | eH = hH; b^-1 h b; in H?; bH; hb; hb in bH? | `[ true, (1,3)(2,4), false, [ (1,2,3), (1,3,4) ], (2,4,3), false ]` | agrees |
| x.grp.cosets.quotient-group.06 | hb, bh for h=(12), b=(13) | `[ (1,3,2), (1,2,3) ]` | agrees |
| x.grp.cosets.quotient-group.07 | line Q false: S3/{e} abelian? | `false` | agrees |
| x.grp.cosets.quotient-group.08 | (a) (13)^3 in <(12)>? (13)^2; (b),(c) sweep <= 48 | `[ false, (), true, true ]` | agrees |
| x.grp.cosets.quotient-group.12 | S3 = <(12),(13)>; A3 generated by its elements of order <=2? | `[ true, false ]` | agrees |
| x.grp.cosets.quotient-group.12 | sweep <= 32: groups generated by involutions have quotients generated by involutions | `true` | agrees |
| x.grp.cosets.quotient-group.13 | Q8 #order-2; Q8/{+-1} #order-2; Q8 has a V4 subgroup? | `[ 1, 3, false ]` | agrees |
| x.grp.cosets.quotient-group.14 | Z4xZ2: subgroups of order 2 and quotient ids | `[ [ 4, 2 ], [ 4, 1 ], [ 4, 1 ] ]` | agrees |
| x.grp.cosets.quotient-group.15 | abelian invariants of Z^2/<(2,0),(0,3)> and Z^2/<(2,0),(0,2)> | `[ [ 2, 3 ], [ 2, 2 ] ]` | agrees |
| x.grp.cosets.quotient-group.20 | #subgroups of D4/Z, #subgroups of D4 containing Z, their orders | `[ 5, 5, [ 2, 4, 4, 4, 8 ], [ 1, 2, 2, 2, 4 ] ]` | agrees |
| x.grp.cosets.quotient-group.20 | subgroups of D4 containing Z are Z, <r>, {e,r^2,s,r^2s}, {e,r^2,rs,r^3s}, D4 | `true` | agrees |
| x.grp.cosets.quotient-group.22 | no finite G (order <= 32) with G/N iso G for N nontrivial | `true` | agrees |

Not CAS-checkable or not checked:

- `grp.cosets.false-compatible-partition-in-a-monoid` (false-statement): monoid N, infinite.
- `x.grp.cosets.quotient-group.09` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-group.10` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-group.11` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-group.16` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-group.17` (explore): explore exercise: open-ended.
- `x.grp.cosets.quotient-group.18` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-group.19` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-group.21` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-group.23` (explore): explore exercise: open-ended.
- `x.grp.cosets.quotient-group.24` (prove): prove exercise: a general proof.

### Discrepancies

None.

## 12-centre-and-centralisers.md

Checked: 31 claims in 23 units. Not CAS-checkable: 11 units (listed below the table), plus 17 theorem, proof and definition units, which are general statements. No discrepancy found in 31 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.cosets.pair-d4-commuting-with-r-and-with-s | rs sends 2 to; C(r) = <r>; class of r; C(s) = {e,r^2,s,r^2s}; class of s; \|C\|*\|Cl\| | `[ 1, true, [ (1,2,3,4), (1,4,3,2) ], true, true, [ 8, 8, 8 ] ]` | agrees |
| grp.cosets.pair-d4-commuting-with-r-and-with-s | C(r) n C(s) = {e, r^2}; reflections = conjugators sending r to r^3 = s<r> | `[ true, true ]` | agrees |
| grp.cosets.eg-centres-of-small-groups | C_S3((12)), C_S3((123)) = A3, Z(S3), Z(D4), C_Q8(i) size, Z(Q8) size | `[ [ (), (1,2) ], true, 1, [ (), (1,3)(2,4) ], 4, 2 ]` | agrees |
| grp.cosets.eg-centre-of-dn | n=3..14: Z(D_n) = {e} (n odd), {e, r^(n/2)} (n even) | `true` | agrees |
| grp.cosets.eg-centralisers-in-s3-d4-q8 | per element [\|Cl\|, \|C\|]: S3, D4, Q8 | `[ [ [ [ 1, 6 ], 1 ], [ [ 2, 3 ], 2 ], [ [ 3, 2 ], 3 ] ], [ [ [ 1, 8 ], 2 ], [ [ 2, 4 ], 6 ] ], [ [ [ 1, 8 ], 2 ], [ [ 2, 4 ], 6 ] ] ]` | agrees |
| grp.cosets.eg-centralisers-in-s3-d4-q8 | D4: C(rs) = {e,r^2,rs,r^3s}; S3 nontrivial: C(x) = <x>; Q8: C(i) = {+-1,+-i} | `[ true, true, true ]` | agrees |
| grp.cosets.eg-centraliser-of-diagonal-matrix | GL(2,q), q=3,5,7, D=diag(1,2): centraliser = diagonal matrices (count (q-1)^2); GL(3,5) diag(1,2,3): size 64, all diagonal | `[ [ [ 4, 4 ], [ 16, 16 ], [ 36, 36 ] ], [ 64, true ] ]` | agrees |
| grp.cosets.eg-maximal-abelian-subgroups-of-d4 | maximal abelian subgroups of D4 = R, V1, V2; pairwise meet Z; C(<s>) = V1 | `[ true, true, true ]` | agrees |
| grp.cosets.false-centraliser-is-normal | C_S3((12)), (13)(12)(13)^-1, normal?, (13)C((12))(13)^-1 = C((23)); smallest order with non-normal centraliser | `[ [ (), (1,2) ], (2,3), false, true, 6 ]` | agrees |
| grp.cosets.false-centraliser-is-abelian | \|C_S4(x)\|, = listed 8, abelian?, (12)(13)(24), (13)(24)(12), (1324)^2, C iso D4 | `[ 8, true, false, (1,3,2,4), (1,4,2,3), (1,2)(3,4), true ]` | agrees |
| grp.cosets.false-centraliser-is-abelian | S3, D4, Q8: every non-central element has abelian centraliser | `[ true, true, true ]` | agrees |
| grp.cosets.false-normal-abelian-is-central | A3 abelian, normal, in Z(S3)?; (12)(123), (123)(12) | `[ true, true, false, (2,3), (1,3) ]` | agrees |
| grp.cosets.false-normal-abelian-is-central | sweep <= 32: normal subgroups of order 2 are central | `true` | agrees |
| grp.cosets.false-centre-of-subgroup-in-centre | \|Z(A3)\|, \|Z(S3)\|; sweep <= 24: Z(G) n H subset Z(H) | `[ 3, 1, true ]` | agrees |
| grp.cosets.false-centre-of-quotient | \|Z(S3/A3)\|, image of Z(S3); \|Z(D4/Z)\|, image size | `[ 2, 1, 4, 1 ]` | agrees |
| grp.cosets.false-commuting-with-a-non-generating-set | s commutes with s, r^2; central?; \|<s, r^2>\| | `[ true, false, 4 ]` | agrees |
| x.grp.cosets.centre-and-centralisers.01 | (a) Z(A4); ab, ba; \|C_A4(a)\|; aba^-1; <a,b> = A4 | `[ 1, (1,3,4), (2,4,3), 3, (1,4)(2,3), true ]` | agrees |
| x.grp.cosets.centre-and-centralisers.01 | (b) Z(S4); \|C(t)\|, C(t), C(c) = <c>, c^2, c^3, c^2 t c^-2 | `[ 1, 4, [ (), (3,4), (1,2), (1,2)(3,4) ], true, (1,3)(2,4), (1,4,3,2), (3,4) ]` | agrees |
| x.grp.cosets.centre-and-centralisers.02 | A4 per element: C(x) = <x> for 3-cycles, C = V for involutions; classes of 3-cycles as listed | `[ true, true, true, [ (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], true ]` | agrees |
| x.grp.cosets.centre-and-centralisers.02 | conjugates of (12)(34) by (123), (132) (lesson g x g^-1); (123) conj by V\{e} | `[ (1,4)(2,3), (1,3)(2,4), [ (1,4,2), (1,3,4), (2,4,3) ] ]` | agrees |
| x.grp.cosets.centre-and-centralisers.03 | p=2,3,5: product formula; \|UT3\|; \|Z\|; Z = {M(0,b,0)}; non-abelian | `[ [ true, 8, 2, true, false ], [ true, 27, 3, true, false ], [ true, 125, 5, true, false ] ]` | agrees |
| x.grp.cosets.centre-and-centralisers.04 | q=2,3,5,7: \|Z(GL2)\| = q-1 and scalar; \|Z(SL2)\| | `[ [ 2, 1, true, 1 ], [ 3, 2, true, 2 ], [ 5, 4, true, 2 ], [ 7, 6, true, 2 ] ]` | agrees |
| x.grp.cosets.centre-and-centralisers.05 | q=3,5,7: sizes of C(D), C(U), C(J); abelian; expected (q-1)^2, q(q-1), #{a^2+b^2<>0} | `[ [ 3, [ 4, 6, 8 ], [ true, true, true ], [ 4, 6, 8 ], true, true ], [ 5, [ 16, 20, 16 ], [ true, true, true ], [ 16, 20, 16 ], true, true ], [ 7, [ 36, 42, ...` | agrees |
| x.grp.cosets.centre-and-centralisers.05 | F5: det(I+2J) | `0*Z(5)` | agrees |
| x.grp.cosets.centre-and-centralisers.07 | (b) C_D4(r^2) = D4; (d) C_A4((12)(34)) = V, <Z(A4),g> order; (d) groups of order <= 8 nonabelian where (d) holds | `[ true, true, 2, [ true, true, true, false ] ]` | agrees |
| x.grp.cosets.centre-and-centralisers.07 | (a) sweep <= 32 non-abelian: Z(G) <> C_G(g) for all g | `true` | agrees |
| x.grp.cosets.centre-and-centralisers.08 | (a),(b),(d) sweep <= 32; (c) C_D4(r) size, C_D4(r^2) size | `[ true, 4, 8 ]` | agrees |
| x.grp.cosets.centre-and-centralisers.11 | \|Z(S3xC4)\|, cyclic; \|Z(D4xQ8)\|, cyclic; sweep: Z(GxH) = Z(G)xZ(H) sizes for G,H of order <= 8 | `[ 4, true, 4, false, true ]` | agrees |
| x.grp.cosets.centre-and-centralisers.12 | (13)(12)(13)^-1; commutes with (12)? | `[ (2,3), false ]` | agrees |
| x.grp.cosets.centre-and-centralisers.20 | (a) S3 maximal abelian orders; smallest order with max abelian subgroups of two orders; (b) Q8 maximal abelian (orders); S4: <(123)>, <(1234)> self-centralising | `[ [ 2, 2, 2, 3 ], 6, [ 4, 4, 4 ], [ true, true ] ]` | agrees |
| x.grp.cosets.centre-and-centralisers.21 | C_S4((123)) = <(123)>; C_S5((123)) = <(123)(45)>, order, cyclic; #3-cycles in S4, S5 | `[ true, true, 6, true, 8, 20 ]` | agrees |

Not CAS-checkable or not checked:

- `x.grp.cosets.centre-and-centralisers.06` (fill-step): fill-step: the missing step is a general argument.
- `x.grp.cosets.centre-and-centralisers.09` (prove): prove exercise: a general proof.
- `x.grp.cosets.centre-and-centralisers.10` (prove): prove exercise: a general proof.
- `x.grp.cosets.centre-and-centralisers.13` (order-lines): order-lines: proof structure, no computation.
- `x.grp.cosets.centre-and-centralisers.14` (prove): prove exercise: a general proof.
- `x.grp.cosets.centre-and-centralisers.15` (prove): prove exercise: a general proof.
- `x.grp.cosets.centre-and-centralisers.16` (explore): explore exercise: open-ended.
- `x.grp.cosets.centre-and-centralisers.17` (prove): prove exercise: a general proof.
- `x.grp.cosets.centre-and-centralisers.18` (prove): prove exercise: a general proof.
- `x.grp.cosets.centre-and-centralisers.19` (prove): prove exercise: a general proof.
- `x.grp.cosets.centre-and-centralisers.22` (prove): prove exercise: a general proof.

### Discrepancies

None.

## 13-quotient-by-centre.md

Checked: 22 claims in 20 units. Not CAS-checkable: 9 units (listed below the table), plus 14 theorem, proof and definition units, which are general statements. No discrepancy found in 22 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.cosets.pair-d4-and-q8-central-quotients | D4: Z; <Z,g> = C(g) and abelian of order 4 for all g outside Z; listed subgroups; squares in Z; D4/Z id | `[ [ (), (1,3)(2,4) ], true, true, true, [ 4, 2 ] ]` | agrees |
| grp.cosets.pair-d4-and-q8-central-quotients | Q8: \|Z\|; <Z,u> = C(u), abelian, order 4; squares in Z; Q8/Z id; S3/Z(S3) id | `[ 2, true, true, [ 4, 2 ], true ]` | agrees |
| grp.cosets.eg-commuting-fractions | [order, \|Z\|, classes, commuting pairs, fraction] for S3, D4, Q8; S3 bound n(n+z)/2 | `[ [ [ 6, 1, 3, 18, 1/2 ], [ 8, 2, 5, 40, 5/8 ], [ 8, 2, 5, 40, 5/8 ] ], 21 ]` | agrees |
| grp.cosets.eg-orders-6-10-15 | non-abelian groups of order 6, 10: centre sizes; order 15 groups cyclic; order 8 non-abelian centres; centres of A4, D6; sweep pq<=100: non-abelian => trivial centre | `[ [ 1, 1 ], true, [ 2, 2 ], [ 1, 2 ], true ]` | agrees |
| grp.cosets.eg-unitriangular | p=2,3,5: \|U\|, \|Z\|, U/Z abelian invariants, classes = p^2+p-1; p=2 iso D4 | `[ [ 8, 2, [ 2, 2 ], true, true ], [ 27, 3, [ 3, 3 ], true, true ], [ 125, 5, [ 5, 5 ], true, true ] ]` | agrees |
| grp.cosets.false-abelian-central-quotient | D4/Z, Q8/Z abelian; smallest order non-abelian with G/Z abelian; [r,s] = r s r^-1 s^-1; [i,j] = -1 | `[ true, true, 8, true ]` | agrees |
| grp.cosets.false-abelian-central-quotient | [i,j] = i j i^-1 j^-1 = -1 (the element of order 2) | `true` | agrees |
| grp.cosets.false-cyclic-over-abelian-normal | A3 abelian normal, S3/A3 cyclic, (12)(123), (123)(12) | `[ true, true, true, (2,3), (1,3) ]` | agrees |
| grp.cosets.false-central-quotient-has-trivial-centre | \|Z(D4/Z)\|, \|Z(Q8/Z)\|; smallest order with Z(G/Z(G)) nontrivial; [r,g] in {e,r^2} for all g | `[ 4, 4, 8, true ]` | agrees |
| grp.cosets.false-periodic-outside-a-proper-subgroup | affine model: rho_b o rho_b = id (b=-3..3); rho_1 o rho_0 = t+1; rho_0 o rho_1 = t-1 | `[ true, [ 1, 1 ], [ 1, -1 ] ]` | agrees |
| x.grp.cosets.quotient-by-centre.01 | [order, \|Z\|, classes, commuting pairs, fraction] A4, D5, S4 | `[ [ 12, 1, 4, 48, 1/3 ], [ 10, 1, 4, 40, 2/5 ], [ 24, 1, 5, 120, 5/24 ] ]` | agrees |
| x.grp.cosets.quotient-by-centre.02 | (a),(e) sweep <= 64: G/Z(G) cyclic => trivial; (b) D4/Z id; (c) S3/Z iso S3; (d) C4/<2> cyclic, Z(C4)=C4 | `[ true, [ 4, 2 ], true, [ true, true ] ]` | agrees |
| x.grp.cosets.quotient-by-centre.03 | orders 21,12,16,30: divisors d with n/d neither 1 nor prime (the answer); centre orders that occur in non-abelian groups | `[ [ 21, [ 1 ], [ 1 ] ], [ 12, [ 1, 2, 3 ], [ 1, 2 ] ], [ 16, [ 1, 2, 4 ], [ 2, 4 ] ], [ 30, [ 1, 2, 3, 5 ], [ 1, 3, 5 ] ] ]` | agrees |
| x.grp.cosets.quotient-by-centre.04 | Z(D6) = {e,r^3}; cosets as listed; D6/Z abelian?, id; r^5 s in rsZ? | `[ true, true, false, true, false, true ]` | agrees |
| x.grp.cosets.quotient-by-centre.05 | V4 cyclic?; D4 = <Z, r, s>; sweep <= 32: G = <Z, x, y> with xy=yx => abelian | `[ false, true, true ]` | agrees |
| x.grp.cosets.quotient-by-centre.06 | rsZ = srZ; rsZ; rs = sr? | `[ true, [ (1,2)(3,4), (1,4)(2,3) ], false ]` | agrees |
| x.grp.cosets.quotient-by-centre.07 | D4 commuting pairs; S3 commuting pairs; sweep <= 32 non-abelian: pairs <= 5/8 \|G\|^2 | `[ 40, 18, true ]` | agrees |
| x.grp.cosets.quotient-by-centre.10 | non-abelian order 6: \|Z\|, centraliser orders of x<>e, class sizes | `[ [ 1, [ 2, 3 ], [ 1, 2, 3 ] ] ]` | agrees |
| x.grp.cosets.quotient-by-centre.11 | sweep <= 64: [G:Z(G)] = 2 occurs?; (c) [D4 : Z(D4)] | `[ false, 4 ]` | agrees |
| x.grp.cosets.quotient-by-centre.12 | (a) smallest non-abelian G with G/Z abelian: ids at that order | `[ [ 8, 3 ], [ 8, 4 ] ]` | agrees |
| x.grp.cosets.quotient-by-centre.13 | n=3..30: n with commuting fraction 5/8; class count formula holds | `[ [ 4 ], true ]` | agrees |
| x.grp.cosets.quotient-by-centre.18 | n <= 24 with a group of commuting fraction 5/8; D4xC2, D4xC3 fractions | `[ [ 8, 16, 24 ], [ 5/8, 5/8 ] ]` | agrees |

Not CAS-checkable or not checked:

- `x.grp.cosets.quotient-by-centre.08` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-by-centre.09` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-by-centre.14` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-by-centre.15` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-by-centre.16` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-by-centre.17` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-by-centre.19` (explore): explore exercise: open-ended.
- `x.grp.cosets.quotient-by-centre.20` (prove): prove exercise: a general proof.
- `x.grp.cosets.quotient-by-centre.21` (explore): explore exercise: open-ended.

### Discrepancies

None.

## Notes

### The conjugation row of README.md (since corrected)

The conventions table in `README.md` says that the lesson's $g x g^{-1}$ is GAP's `x^(g^-1)`. With right-to-left composition it is GAP's `x^g`: GAP's `x^g` is `g^-1*x*g`, which applies $g^{-1}$, then $x$, then $g$, and that is the map $g \circ x \circ g^{-1}$. A minimal check against lesson 12, Exercise 2 ("$(1\,2\,3)$ conjugates $(1\,2)(3\,4)$ to $(1\,4)(2\,3)$"):

```gap
g := (1,2,3); x := (1,2)(3,4);
x^g;                                               # (1,4)(2,3), as the lesson says
x^(g^-1);                                          # (1,3)(2,4)
PermList(List([1..4], i -> ((i^(g^-1))^x)^g));     # pointwise g(x(g^-1(i))): (1,4)(2,3)
```

`cosets.g` computes the lesson's conjugate as `Cj(g,x) = M(g,x,g^-1)`, which is `g^-1*x*g = x^g`. One check, the conjugates of $P$ in lesson 10, Exercise 14(a), was first written as `P^(r^-j)`, following the README row, and disagreed with the lesson. Rewritten as `P^(r^j)`, it agrees. The lesson is right. This was an error in the README, not in the lesson; the README has since been corrected (for permutations the lesson's conjugate is `x^g`, and for pc, fp and matrix groups it is `x^(g^-1)`). In `cosets.g` the reversing helpers `M`, `Cj`, `LC`, `RC` are applied to non-permutation groups ($Q_8$ as a pc group) only in class sets and in sweeps over all $g$, where the order of multiplication does not matter. Products of named quaternions and of matrices are computed with GAP's `*` directly.

### Runtime and ranges

The full run takes about 5 minutes on this machine. Sweeps over `AllSmallGroups` stop at the order given in each Claim (between 8 and 100, mostly 16 to 64). Some earlier, larger sweeps were cut down to stay within the time limit.

### Check scripts

The claims were taken from the lesson text first. Only then were the 13 scripts in `lessons/groups/cosets/checks/` read. All of them run with `python3 -I` and exit 0. Where a lesson states what its script checks, I compared that statement with the script, and the ranges and counts agree:
- 03: the 19 groups of order less than 12, with the 9 of order less than 8 among them (`index.py`).
- 05: the seven small groups (`poincare.py`).
- 06: 7626 triples in 8 groups (`dedekind_law.py`, which prints the count).
- 07 and 08: the ranges $3 \le n \le 12$ and $3 \le n \le 8$.
- 09: $Q_8 \times C_n$ for $n \le 8$ and $Q_8 \times C_2 \times C_2$; $n \le 12$; $3 \le n \le 16$.
- 10: the 24 groups of order at most 12, with counts per order equal to GAP's `NrSmallGroups`.
- 12: $3 \le n \le 12$ and $3 \le n \le 20$.
- 13: $3 \le n \le 30$; fifteen groups for the $5/8$ bound; seventeen for the $(p^2+p-1)/p^3$ bound (16 distinct groups in the loop, plus the group of order 21); the order-21 group with trivial centre.

No script disagreement was found. I did not compare every one of the 7,596 lines of assertions with the text.

### Units counted as checked but only partly checked

A unit counts as checked when at least one output line carries its id. The following were checked only in part:
- `x.grp.cosets.index-two.03`: parts (a), (d) and (e); (b) and (c) are about infinite groups.
- `x.grp.cosets.index-two.22`: a finite model in Z/60, and a parity check on a window of integers.
- `x.grp.cosets.quotient-group.02`: parts (a) and (b), by integer arithmetic on a window; (c) is irrational.
- `x.grp.cosets.quotient-group.12`: the finite witness only.
- `x.grp.cosets.quotient-group.22`: the finite part only.
- `x.grp.cosets.quotient-by-centre.12`: part (a) only.
- `grp.cosets.false-periodic-outside-a-proper-subgroup`: affine maps of Z on a window.
- `grp.cosets.eg-standard-index-two`: items 1 and 2 for small n only.
- `grp.cosets.eg-residues-and-circle` and `grp.cosets.eg-squaring-on-residues`: integer and rational arithmetic only.

The same holds for some units of lessons 01 to 08 whose infinite parts were left out (see the per-lesson tables).


## Summary

No discrepancy in any lesson. Total: 494 claims (output lines) in 255 units, no discrepancy found. 143 pair, example, false-statement and exercise units were not CAS-checkable or not checked (reasons listed per lesson).

