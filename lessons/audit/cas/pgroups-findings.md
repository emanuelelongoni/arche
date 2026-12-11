# pgroups: findings

Cluster: `lessons/groups/pgroups/`, lessons 01 to 10. The GAP code is `pgroups.g` in this directory. Run it with `timeout 900 gap -q pgroups.g < /dev/null`. The last full run exited normally and printed no GAP error. It used 222 s of CPU time and 5 min 55 s of wall time on a shared 4-core machine; under a load of about 8, an earlier run took 7 min 5 s of wall time. (The word "errors" appears in two output lines. They are labels of the Hamming-code checks in lesson 06, not GAP errors.)

**Summary.** No discrepancy was found in any of the ten lessons. Every value GAP printed agrees with the lesson text, read under the lesson's own conventions. All ten `checks/*.py` scripts exit with code 0. No script disagrees with its lesson on any value compared.

**How to read the counts.**

- *Claims* is the number of check lines GAP prints for the lesson, plus a few rows that point to a line printed under another unit. Each line was compared with the text by hand. Many lines carry several values, and a sweep line stands for many groups, so this undercounts the values compared.
- *Units* counts the units with at least one value that GAP recomputed. A theorem counts only if it was swept over small groups.
- *Not CAS-checkable* counts:
  - proofs, whose concrete numbers were recomputed under the theorem, example or exercise they serve;
  - `prove` exercises;
  - argument-structure exercises: `fill-step`, `order-lines` and `find-flaw` exercises whose point is a logical step, with no computation to redo;
  - definitions;
  - units about infinite groups;
  - one general structural statement (lesson 06).
- For a `prove` or `explore` exercise with a concrete part, only the concrete values were recomputed. Those exercises are counted among the checked units.
- In the tables the Claim column gives the quantity as the GAP label names it. The lesson states the value shown, so the verdict "agrees" means the two values are equal.
- Rows marked `SWEEP` list the counterexamples, as `IdGroup`s, among the swept p-groups. `[  ]` means none.

**Sweep ranges.**

- By default the `SWEEP` lines run over all 128 groups of order 2 to 2^5, 3 to 3^4, 5 to 5^3, 7 to 7^3, 11, 11^2, 11^3, 13, 13^2 and 13^3.
- Sweeps over all groups, not only p-groups, run up to order 60 or 100 by default. Each line prints its range.
- `echo 'BIG := true; Read("pgroups.g");' | gap -q` adds order 2^6 (395 p-groups in all) and extends the other ranges, as each lesson's notes record.
- The BIG setting was not run end to end on the final `pgroups.g`. It was run piece by piece on scratch copies of the lesson blocks before the final assembly: lessons 01 to 05, 06, 07, and 08 to 10 with the lesson 01 supplement. Together these took about 20 minutes of CPU. Every sweep and range they contained gave no counterexample; the lesson notes quote the values. The header's figure of about 25 minutes for a full BIG run is an estimate.
- Nine checks were added in the last revision, for theorems that had no check of their own. They were run only in the default range, not with BIG:
  - `p-group-iff-prime-power-order`, over all groups of order up to 60;
  - `normal-of-order-p-central`;
  - `abelian-subgroups-of-every-order`;
  - `central-chain`;
  - `normal-subgroups-around-a-normal-subgroup`;
  - `subgroups-subnormal`;
  - `elementary-abelian-classification`;
  - `linear-code-distance-is-weight`, over all subspaces of GF(2)^5 and GF(3)^3;
  - `counting-elements-of-order-p`, over all groups of order up to 60.

**Conventions, as in `README.md`.**

- $D_n$ has order $2n$ and is `DihedralGroup(2*n)`.
- `StructureDescription` names $D_4$ "D8" and $SD_{16}$ "QD16"; GAP names these groups by their order. These names appear in the GAP column and are not discrepancies.
- The lessons' commutator is $[x, y] = x y x^{-1} y^{-1}$, computed as `LC(x, y)` where the side matters. GAP's `Comm` is $x^{-1} y^{-1} x y$.
- The Heisenberg group $H_p$ is built as $UT(3, p)$. The lesson's triple $(a, b, c)$ is the matrix with $a$ and $b$ just above the diagonal and $c$ in the corner.
- Groups given by matrices or presentations are conjugated as `g*x*g^-1`. The permutation-group values compared (class sizes, normalisers, subgroup counts, orders) do not depend on the order in which permutations are composed.

**Not checked.**

- Lesson 03, x.normal-meets-centre.18: the upper bound $p^6$ was not tested directly. The test is a sweep of the 2328 groups of order 2^7, and it was dropped because `NormalSubgroups` over all of them did not finish in 10 minutes. The bound rests on the p-parts of the automorphism-group orders, which GAP recomputed (see the lesson 03 notes).
- The units about infinite groups (lessons 01, 05, 06, 07 and 08), listed in each section.

**Script cross-check.**

- The `checks/*.py` scripts were read only after the claims had been taken. All ten were run, and each exited with code 0.
- The numeric assertions in these scripts were compared with the lessons and with GAP: `centre.py`, `order_p_squared.py`, `normal_meets_centre.py`, `subgroups_of_every_order.py`, `frattini_and_burnside_basis.py`, `counting_subgroups.py`, `class_two_and_order_p_cubed.py` and `order_p_cubed.py`. They all match.
- So were the assertions in `normalisers_grow.py` and `elementary_abelian.py`. These cover:
  - the normaliser chains in $D_4$, $D_8$ and $H_3$;
  - the numbers of maximal subgroups of the groups of order 8 (1, 3, 7, 3, 3);
  - the 19 groups of order below 12 and the 9 groups of order below 8;
  - the subgroup tables of $C_p^n$ ([1,3,1], [1,4,1], [1,7,7,1]);
  - $|GL_3(\mathbb{F}_2)| = 168$;
  - $\lvert\mathrm{Aut}(C_4 \times C_2)\rvert = 8$ and its characteristic subgroups of orders 1, 2, 4, 8;
  - the sizes of $\Omega_1$ and $A^p$ for $C_4 \times C_2$, $C_9 \times C_3$, $C_8$ and $C_8 \times C_2 \times C_2$.
- No script disagreement was found.

## 01-centre.md

Checked: 61 claims in 23 units. Not CAS-checkable: 18 units (8 proofs, 6 prove exercises, 2 argument-structure exercises, 1 definition, 1 infinite-group unit).

Not CAS-checkable, other than proofs and exercises: `grp.pgroups.p-group` (definition), `grp.pgroups.eg-infinite-p-groups` (example).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.pgroups.pair-dihedral-and-heisenberg | D4 class sizes | [ 1, 1, 2, 2, 2 ] | agrees |
| grp.pgroups.pair-dihedral-and-heisenberg | D4 \|Z\| | 2 | agrees |
| grp.pgroups.pair-dihedral-and-heisenberg | \|H3\|, H3 class sizes |  [ 27, [ 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3 ] ] | agrees |
| grp.pgroups.eg-heisenberg-class-equation | p=2 [\|Z\|, k, p^2+p-1, [G:Z]] | [ 2, 5, 5, 4 ] | agrees |
| grp.pgroups.eg-heisenberg-class-equation | p=3 [\|Z\|, k, p^2+p-1, [G:Z]] | [ 3, 11, 11, 9 ] | agrees |
| grp.pgroups.eg-heisenberg-class-equation | p=5 [\|Z\|, k, p^2+p-1, [G:Z]] | [ 5, 29, 29, 25 ] | agrees |
| grp.pgroups.eg-heisenberg-class-equation | p=7 [\|Z\|, k, p^2+p-1, [G:Z]] | [ 7, 55, 55, 49 ] | agrees |
| grp.pgroups.eg-c2-times-d4 | class sizes | [ 1, 1, 1, 1, 2, 2, 2, 2, 2, 2 ] | agrees |
| grp.pgroups.eg-c2-times-d4 | \|Z\|, Z cyclic?, k, bound 8+4-2 | [ 4, false, 10, 10 ] | agrees |
| grp.pgroups.eg-unitriangular-centre | n=2 p=2 [\|U\|, p^(n(n-1)/2), \|Z\|] | [ 2, 2, 2 ] | agrees |
| grp.pgroups.centre-nontrivial | = {I + a E_1n}? | true | agrees |
| grp.pgroups.eg-unitriangular-centre | n=3 p=2 [\|U\|, p^(n(n-1)/2), \|Z\|] | [ 8, 8, 2 ] | agrees |
| grp.pgroups.centre-nontrivial | = {I + a E_1n}? | true | agrees |
| grp.pgroups.eg-unitriangular-centre | n=4 p=2 [\|U\|, p^(n(n-1)/2), \|Z\|] | [ 64, 64, 2 ] | agrees |
| grp.pgroups.centre-nontrivial | = {I + a E_1n}? | true | agrees |
| grp.pgroups.eg-unitriangular-centre | n=5 p=2 [\|U\|, p^(n(n-1)/2), \|Z\|] | [ 1024, 1024, 2 ] | agrees |
| grp.pgroups.centre-nontrivial | = {I + a E_1n}? | true | agrees |
| grp.pgroups.eg-unitriangular-centre | n=2 p=3 [\|U\|, p^(n(n-1)/2), \|Z\|] | [ 3, 3, 3 ] | agrees |
| grp.pgroups.centre-nontrivial | = {I + a E_1n}? | true | agrees |
| grp.pgroups.eg-unitriangular-centre | n=3 p=3 [\|U\|, p^(n(n-1)/2), \|Z\|] | [ 27, 27, 3 ] | agrees |
| grp.pgroups.centre-nontrivial | = {I + a E_1n}? | true | agrees |
| grp.pgroups.eg-unitriangular-centre | n=4 p=3 [\|U\|, p^(n(n-1)/2), \|Z\|] | [ 729, 729, 3 ] | agrees |
| grp.pgroups.centre-nontrivial | = {I + a E_1n}? | true | agrees |
| grp.pgroups.eg-unitriangular-centre | n=2 p=5 [\|U\|, p^(n(n-1)/2), \|Z\|] | [ 5, 5, 5 ] | agrees |
| grp.pgroups.centre-nontrivial | = {I + a E_1n}? | true | agrees |
| grp.pgroups.eg-unitriangular-centre | n=3 p=5 [\|U\|, p^(n(n-1)/2), \|Z\|] | [ 125, 125, 5 ] | agrees |
| grp.pgroups.centre-nontrivial | = {I + a E_1n}? | true | agrees |
| grp.pgroups.eg-unitriangular-centre | n=4 p=5 [\|U\|, p^(n(n-1)/2), \|Z\|] | [ 15625, 15625, 5 ] | agrees |
| grp.pgroups.centre-nontrivial | = {I + a E_1n}? | true | agrees |
| grp.pgroups.eg-two-primes-centreless | S3, A4 class sizes | [ [ 1, 2, 3 ], [ 1, 3, 4, 4 ] ] | agrees |
| grp.pgroups.false-infinite-p-group-has-centre | finite analogue \|Z(C2 wr C2^2)\|, \|Z(C3 wr C3)\| | [ 2, 3 ] | agrees |
| grp.pgroups.false-prime-power-class-sizes | S3 class sizes, \|Z\| | [ [ 1, 2, 3 ], 1 ] | agrees |
| grp.pgroups.false-centre-of-order-p | \|Z(C2xD4)\|, \|Z(C3xH3)\|, \|C3xH3\| | [ 4, 9, 81 ] | agrees |
| grp.pgroups.false-centre-of-order-p | nonabelian groups of order p^3 (p=2,3,5) with \|Z\|<>p | [  ] | agrees |
| grp.pgroups.false-central-quotient-centreless | D4/Z(D4) id (V4=[4,2]) | [ 4, 2 ] | agrees |
| x.grp.pgroups.centre.01 | (a) Q8 class sizes, \|Z\| | [ [ 1, 1, 2, 2, 2 ], 2 ] | agrees |
| x.grp.pgroups.centre.01 | (b) D8 (order 16) class sizes, \|Z\| | [ [ 1, 1, 2, 2, 2, 4, 4 ], 2 ] | agrees |
| x.grp.pgroups.centre.02 | realised by some group of that order? (a..f) |  [ [  ], [  ], [  ], [ [ 8, 3 ], [ 8, 4 ] ], [  ], [ [ 16, 3 ], [ 16, 4 ], [ 16, 6 ], [ 16, 11 ], [ 16, 12 ], [ 16, 13 ] ] ] | agrees |
| x.grp.pgroups.centre.03 | (a) Z(V4) cyclic?, Z(C2xD4) cyclic? | [ false, false ] | agrees |
| x.grp.pgroups.centre.03 | (b) C3xD4 order, class sizes | [ 24, [ 1, 2 ] ] | agrees |
| x.grp.pgroups.centre.13 | orders of centres among groups of order 16 | [ 2, 4, 16 ] | agrees |
| x.grp.pgroups.centre.13 | orders of centres among groups of order 81 | [ 3, 9, 81 ] | agrees |
| x.grp.pgroups.centre.13 | orders of centres among groups of order 625 | [ 5, 25, 625 ] | agrees |
| x.grp.pgroups.centre.13 | \|Z(D8)\| | 2 | agrees |
| x.grp.pgroups.centre.13 | m=1 construction p=2 [order J, \|G\|, \|Z(G)\|] | [ 4, 32, 2 ] | agrees |
| x.grp.pgroups.centre.13 | m=1 construction p=3 [order J, \|G\|, \|Z(G)\|] | [ 3, 81, 3 ] | agrees |
| x.grp.pgroups.centre.13 | m=1 construction p=5 [order J, \|G\|, \|Z(G)\|] | [ 5, 625, 5 ] | agrees |
| x.grp.pgroups.centre.14 | nonabelian order 8 [\|Z\|, set of noncentral class sizes, k] |  [ [ 2, [ 2 ], 5 ], [ 2, [ 2 ], 5 ] ] | agrees |
| x.grp.pgroups.centre.14 | nonabelian order 27 [\|Z\|, set of noncentral class sizes, k] |  [ [ 3, [ 3 ], 11 ], [ 3, [ 3 ], 11 ] ] | agrees |
| x.grp.pgroups.centre.14 | nonabelian order 125 [\|Z\|, set of noncentral class sizes, k] |  [ [ 5, [ 5 ], 29 ], [ 5, [ 5 ], 29 ] ] | agrees |
| x.grp.pgroups.centre.10 | S3 noncentral class sizes (step 4 flaw) | [ 2, 3 ] | agrees |
| x.grp.pgroups.centre.16 | p=2 min degree of faithful perm rep of CpxCp, 2p | [ 4, 4 ] | agrees |
| x.grp.pgroups.centre.16 | p=3 min degree of faithful perm rep of CpxCp, 2p | [ 6, 6 ] | agrees |
| x.grp.pgroups.centre.17 | (a) cp for D4,Q8,D8,C2xD4,H3,S3 |  [ 5/8, 5/8, 7/16, 5/8, 11/27, 1/2 ] | agrees |
| grp.pgroups.centre-nontrivial | sweep: p divides \|Z(G)\| | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.class-sizes-powers-of-p | sweep: noncentral class sizes p^k, 1<=k<=n-2 | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.centre-index-at-least-p-squared | sweep: nonabelian => [G:Z]>=p^2 | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.class-number-congruence | sweep: (1): k(G) = 1 mod p-1 | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.class-number-congruence | sweep: (2): nonabelian => k <= p^(n-1)+p^(n-2)-p^(n-3), equality iff [G:Z]=p^2 | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.centre.15 | sweep: #central elements of order p = -1 mod p | counterexamples among the 128 swept p-groups: [  ] x.centre.15(b) sweep all groups of order 2.. 100, each prime p \| \|G\|: #elements of order p = -1 mod p : co... | agrees |
| grp.pgroups.p-group-iff-prime-power-order | groups of order <= 60 where 'every element order is a power of one and the same prime' <> '\|G\| is a prime power' | [  ] | agrees |

Sweeps: default range as in the header; with `BIG := true` the two order-2..200 sweeps and the odd orders up to 999 were also run: no counterexample, maximum commuting probability 5/8 (all orders <= 200) and 11/27 (odd orders <= 999).

### Discrepancies

None: no discrepancy found in 61 claims.

## 02-order-p-squared.md

Checked: 44 claims in 25 units. Not CAS-checkable: 12 units (7 proofs, 3 prove exercises, 2 argument-structure exercises).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.pgroups.pair-c9-and-c3-by-c3 | C9, C3xC3 element orders |  [ [ [ 1, 1 ], [ 3, 2 ], [ 9, 6 ] ], [ [ 1, 1 ], [ 3, 8 ] ] ] | agrees |
| grp.pgroups.pair-c9-and-c3-by-c3 | #subgroups order 3 in C9, C3xC3 | [ 1, 4 ] | agrees |
| grp.pgroups.pair-c9-and-c3-by-c3 | #elements of order 2 in C4, V4 | [ 1, 3 ] | agrees |
| grp.pgroups.order-p-squared | + classification: groups of order p^2 (p<=13): [p^2, NrSmallGroups, all abelian?] | [ [ 4, 2, true ], [ 9, 2, true ], [ 25, 2, true ], [ 49, 2, true ], [ 121, 2, true ], [ 169, 2, true ] ] | agrees |
| grp.pgroups.order-p-squared-classification | per group of order p^2, [cyclic?, #elements of order p] | [ [ [ true, 1 ], [ false, 3 ] ], [ [ true, 2 ], [ false, 8 ] ], [ [ true, 4 ], [ false, 24 ] ], [ [ true, 6 ], [ false, 48 ] ] ] | agrees |
| grp.pgroups.subgroups-of-order-p-squared-group | [p, #subgroups C_{p^2}, #subgroups CpxCp, p+3, #order-p subgroups CpxCp] | [ [ 2, 3, 5, 5, 3 ], [ 3, 3, 6, 6, 4 ], [ 5, 3, 8, 8, 6 ], [ 7, 3, 10, 10, 8 ] ] | agrees |
| grp.pgroups.eg-order-p-squared-small-orders | C4 [element orders, #subgroups of order p] |  [ [ [ 1, 1 ], [ 2, 1 ], [ 4, 2 ] ], 1 ] | agrees |
| grp.pgroups.eg-order-p-squared-small-orders | C2 x C2 [element orders, #subgroups of order p] | [ [ [ 1, 1 ], [ 2, 3 ] ], 3 ] | agrees |
| grp.pgroups.eg-order-p-squared-small-orders | C9 [element orders, #subgroups of order p] |  [ [ [ 1, 1 ], [ 3, 2 ], [ 9, 6 ] ], 1 ] | agrees |
| grp.pgroups.eg-order-p-squared-small-orders | C3 x C3 [element orders, #subgroups of order p] | [ [ [ 1, 1 ], [ 3, 8 ] ], 4 ] | agrees |
| grp.pgroups.eg-order-p-squared-small-orders | C25 [element orders, #subgroups of order p] |  [ [ [ 1, 1 ], [ 5, 4 ], [ 25, 20 ] ], 1 ] | agrees |
| grp.pgroups.eg-order-p-squared-small-orders | C5 x C5 [element orders, #subgroups of order p] | [ [ [ 1, 1 ], [ 5, 24 ] ], 6 ] | agrees |
| grp.pgroups.eg-order-p-squared-d4-central-quotient | [D4/Z id, \|C(s)\|] |  [ [ 4, 2 ], [ 4, 4, 4, 4 ] ] | agrees |
| grp.pgroups.false-order-p-cubed-abelian | H3 [abelian?, \|Z\|, exponent] | [ false, 3, 3 ] | agrees |
| grp.pgroups.false-abelian-central-quotient | D4: [D4/Z abelian?, D4 abelian?] |  [ true, false ] | agrees |
| grp.pgroups.false-order-two-primes-abelian | S3 abelian? | false | agrees |
| grp.pgroups.false-square-order-abelian | least square order with a nonabelian group | 16 | agrees |
| grp.pgroups.false-square-order-abelian | \|Z(D8)\|, \|Z(S3xS3)\|, D8/Z(D8) id (D4=[8,3]) |  [ 2, 1, [ 8, 3 ] ] | agrees |
| x.grp.pgroups.order-p-squared.01 | element orders C9, C3^2, C25, C5^2 |  [ [ [ 1, 1 ], [ 3, 2 ], [ 9, 6 ] ], [ [ 1, 1 ], [ 3, 8 ] ], [ [ 1, 1 ], [ 5, 4 ], [ 25, 20 ] ], [ [ 1, 1 ], [ 5, 24 ] ] ] | agrees |
| x.grp.pgroups.order-p-squared.01 | NrSmallGroups(9), (25) | [ 2, 2 ] | agrees |
| x.grp.pgroups.order-p-squared.04 | (a) V4 has element of order 4? | false | agrees |
| x.grp.pgroups.order-p-squared.04 | (b) #nontrivial proper subgroups of C4 | 1 | agrees |
| x.grp.pgroups.order-p-squared.04 | (d) minimal faithful degree of C9, C4, V4 | [ 9, 4, 4 ] | agrees |
| x.grp.pgroups.order-p-squared.06 | #subgroups C9, C3^2, C25, C5^2 | [ 3, 6, 3, 8 ] | agrees |
| x.grp.pgroups.order-p-squared.08 | #Hom (a) C3^2->C3 (b) C9->C3^2 (c) C3^2->C9 (d) C9->C9 |  [ 9, 9, 9, 9 ] | agrees |
| x.grp.pgroups.order-p-squared.08 | #injective in (b), #surjective in (c) | [ 0, 0 ] | agrees |
| x.grp.pgroups.order-p-squared.08 | p=2: #Hom V4->C2, C4->V4, V4->C4, C4->C4; inj in (b); surj in (c) | [ 4, 4, 4, 4, 0, 0 ] | agrees |
| x.grp.pgroups.order-p-squared.09 | central quotients occurring for \|G\|<=100 that are C5, C4 (expect none) | [  ] | agrees |
| x.grp.pgroups.order-p-squared.09 | (b) D4/Z, Q8/Z; (c) H3/Z (C3^2=[9,2]); (e) \|C2xD4\|, \|Z\| | [ [ 4, 2 ], [ 4, 2 ], [ 9, 2 ], 16, 4 ] | agrees |
| x.grp.pgroups.order-p-squared.11 | (c) D8: \|C(s)\| for reflections s | [ 4 ] | agrees |
| x.grp.pgroups.order-p-squared.11 | (c) groups of order 16,81 with a noncentral centraliser of order <> p^3 (IdGroup) | [ [ 16, 7 ], [ 16, 8 ], [ 16, 9 ], [ 81, 7 ], [ 81, 8 ], [ 81, 9 ], [ 81, 10 ] ] | agrees |
| x.grp.pgroups.order-p-squared.11 | sweep: (d): \|G\|=p^4, \|Z\|=p^2 => noncentral centralisers of order p^3 | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.centraliser-sandwich | sweep: (order p^3 part): nonabelian \|G\|=p^3 => \|Z\|=p, noncentral \|C(x)\|=p^2 | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.order-p-squared.13 | orders of centres for groups of order 16 and the examples C16, C2xD4, D8 | [ [ 2, 4, 16 ], 16, 4, 2 ] | agrees |
| x.grp.pgroups.order-p-squared.14 | min faithful degree [C3^2, C9, C5^2, C25] |  [ 6, 9, 10, 25 ] | agrees |
| x.grp.pgroups.order-p-squared.15 | \|Aut(V4)\|, \|Aut(C3^2)\|, \|Aut(C4)\|, \|Aut(C9)\|, \|Aut(C25)\|, orbits of Aut(C9) on C9\{e} | [ 6, 48, 2, 6, 20, 2 ] | agrees |
| x.grp.pgroups.order-p-squared.16 | (a) n<=30 with every group abelian |  [ 1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29 ] | agrees |
| x.grp.pgroups.order-p-squared.16 | (c) n=45, 75 all abelian? | [ true, false ] | agrees |
| x.grp.pgroups.order-p-squared.16 | corrected rule vs truth, n<=2000 with the library available: mismatches | [  ] | agrees |
| x.grp.pgroups.order-p-squared.17 | D4: k, #subgroups of order 4 | [ 5, 3 ] | agrees |
| x.grp.pgroups.order-p-squared.17 | sweep: nonabelian p^3: p+1 subgroups of order p^2, all abelian normal containing Z | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.order-p-squared.07 | find-flaw: the flawed step is (4); witness D_4, with D_4/Z abelian and D_4 not abelian: see the row "false-abelian-central-quotient" ([true, false]) | (see the rows named) | agrees |
| grp.pgroups.false-order-p-squared-cyclic | witness C_p x C_p not cyclic, every non-identity element of order p: see the row "order-p-squared-classification" (per group of order p^2: [cyclic?, #elements of order p]), p <= 13 | (see the rows named) | agrees |
| grp.pgroups.eg-order-p-squared-lines-in-the-plane | p+1 subgroups of order p in C_p x C_p: see the row "subgroups-of-order-p-squared-group", p <= 13 | (see the rows named) | agrees |

With `BIG := true` the sweep in x.order-p-squared.09 was run up to order 200: no counterexample.

### Discrepancies

None: no discrepancy found in 44 claims.

## 03-normal-meets-centre.md

Checked: 53 claims in 30 units. Not CAS-checkable: 13 units (8 proofs, 3 prove exercises, 2 argument-structure exercises).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.pgroups.pair-normal-subgroups-of-d4-and-heisenberg | D4: #normal subgroups, their orders, all nontrivial contain Z? |  [ 6, [ 1, 2, 4, 4, 4, 8 ], true ] | agrees |
| grp.pgroups.pair-normal-subgroups-of-d4-and-heisenberg | D4: #subgroups of order 2, #normal ones | [ 5, 1 ] | agrees |
| grp.pgroups.pair-normal-subgroups-of-d4-and-heisenberg | H3: class sizes, exponent | [ [ 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3 ], 3 ] | agrees |
| grp.pgroups.pair-normal-subgroups-of-d4-and-heisenberg | H3: #subgroups of order 3, #normal, #order 9, #normal order 9 containing Z | [ 13, 1, 4, 4 ] | agrees |
| grp.pgroups.eg-normal-subgroups-of-q8-and-d8 | Q8: #subgroups, #normal, all nontrivial contain -1? | [ 6, 6, true ] | agrees |
| grp.pgroups.eg-normal-subgroups-of-q8-and-d8 | D8: class sizes, normal subgroup orders, #normal of order 4, all nontrivial normal contain Z |  [ [ 1, 1, 2, 2, 2, 4, 4 ], [ 1, 2, 4, 8, 8, 8, 16 ], 1, true ] | agrees |
| grp.pgroups.eg-maximal-normal-abelian-subgroups-of-d4 | [id, self-centralising?] for each MNA | [ [ [ 4, 2 ], true ], [ [ 4, 2 ], true ], [ [ 4, 1 ], true ] ] | agrees |
| grp.pgroups.eg-maximal-normal-abelian-subgroups-of-d4 | \|Aut(C4)\|, \|Aut(V4)\| | [ 2, 6 ] | agrees |
| grp.pgroups.eg-self-centralising-not-normal-in-d8 | A=<s,r^4>: [id, C(A)=A, normal?, index of C(A)] | [ [ 4, 2 ], true, false, 4 ] | agrees |
| grp.pgroups.false-every-subgroup-meets-centre | \|<s> cap Z(D4)\| | 1 | agrees |
| grp.pgroups.false-normal-comparable-with-centre | C2xD4, N=1x<r>: [normal, \|N cap Z\|, N<=Z, Z<=N] | [ true, 2, false, false ] | agrees |
| grp.pgroups.false-normal-comparable-with-centre | C3xH3, N=1x{(0,b,c)}: [normal, \|N cap Z\|, N<=Z, Z<=N] | [ true, 3, false, false ] | agrees |
| grp.pgroups.false-normal-comparable-with-centre | groups of order p^k<=p^3 (p<=5) with a normal N neither <=Z nor >=Z | [  ] | agrees |
| grp.pgroups.false-normal-of-order-p-squared-central | D4,<r>: [normal, central?, index of C] | [ true, false, 2 ] | agrees |
| grp.pgroups.false-normal-meets-centre-in-general | S3xC2: [\|Z\|, normal A3x1, \|A3x1 cap Z\|] | [ 2, true, 1 ] | agrees |
| grp.pgroups.false-normal-meets-centre-in-general | smallest order of a group with Z<>1 and a normal N<>1 with N cap Z=1 | 12 | agrees |
| grp.pgroups.false-normal-of-prime-order-central | S3: [\|Z\|, A3 normal] | [ 1, true ] | agrees |
| grp.pgroups.false-centraliser-index-in-general | A4,V4: index of C(V4) | 3 | agrees |
| grp.pgroups.false-maximal-normal-abelian-self-centralising-in-general | SL(2,3): normal subgroup ids, MNA ids, \|C(MNA)\| | [ [ [ 1, 1 ], [ 2, 1 ], [ 8, 4 ], [ 24, 3 ] ], [ [ 2, 1 ] ], [ 24 ] ] | agrees |
| grp.pgroups.false-normal-meets-centre-infinite | finite analogue C2 wr C2^2, C3 wr C3: base group meets centre? | [ 1, 1 ] | agrees |
| x.grp.pgroups.normal-meets-centre.01 | C2xD4: #minimal normal subgroups | 3 | agrees |
| x.grp.pgroups.normal-meets-centre.02 | (a) V4, N=C2x1 contains Z? (d) D4 <r>: \|N\|,\|N cap Z\| | [ false, [ 4, 2 ] ] | agrees |
| x.grp.pgroups.normal-meets-centre.04 | H_2: [#normal, p+4, orders, all nontrivial contain Z] | [ 6, 6, [ [ 1, 1 ], [ 2, 1 ], [ 4, 3 ], [ 8, 1 ] ], true ] | agrees |
| x.grp.pgroups.normal-meets-centre.04 | H_3: [#normal, p+4, orders, all nontrivial contain Z] | [ 7, 7, [ [ 1, 1 ], [ 3, 1 ], [ 9, 4 ], [ 27, 1 ] ], true ] | agrees |
| x.grp.pgroups.normal-meets-centre.04 | H_5: [#normal, p+4, orders, all nontrivial contain Z] | [ 9, 9, [ [ 1, 1 ], [ 5, 1 ], [ 25, 6 ], [ 125, 1 ] ], true ] | agrees |
| x.grp.pgroups.normal-meets-centre.07 | D8, N=<r^2>,<r>,<r^2,s>,<r^2,rs>: [C(N) order, induced Aut order, \|Aut N\|] | [ [ 8, 2, 2, [ 4, 1 ] ], [ 8, 2, 4, [ 8, 1 ] ], [ 2, 8, 8, [ 8, 3 ] ], [ 2, 8, 8, [ 8, 3 ] ] ] | agrees |
| x.grp.pgroups.normal-meets-centre.10 | (a)(b)(c) C2xD4 N=1x<s,r^2>: [id, normal, central, index C]; D8 N=<r^2>: same | [ [ [ 4, 2 ], true, false, 2 ], [ [ 4, 1 ], true, false, 2 ] ] | agrees |
| x.grp.pgroups.normal-meets-centre.10 | (d) groups of order 16 with a normal N of order 4, \|C(N)\|=4 | [  ] | agrees |
| grp.pgroups.normal-of-order-p-squared | sweep: normal N of order p^2 => abelian, [G:C(N)] in {1,p}, =1 iff N<=Z | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.normal-meets-centre.12 | groups of order p^4 (p=2,3,5) with normal A of order p^2, C(A)=A (bound p^3 says none) | [  ] | agrees |
| x.grp.pgroups.normal-meets-centre.12 | H_2 A={(0,b,c)}: [\|A\|, normal, C(A)=A] |  [ 4, true, true ] | agrees |
| x.grp.pgroups.normal-meets-centre.12 | H_3 A={(0,b,c)}: [\|A\|, normal, C(A)=A] |  [ 9, true, true ] | agrees |
| x.grp.pgroups.normal-meets-centre.12 | H_5 A={(0,b,c)}: [\|A\|, normal, C(A)=A] |  [ 25, true, true ] | agrees |
| x.grp.pgroups.normal-meets-centre.13 | (c) S4: normal subgroup orders, \|Z\| |  [ [ 24, 12, 4, 1 ], 1 ] | agrees |
| x.grp.pgroups.normal-meets-centre.13 | (d) sweep groups of order <=60: normal subgroups of order q (q smallest prime) that are not central | [  ] | agrees |
| x.grp.pgroups.normal-meets-centre.13 | sweep: (b): exactly one minimal normal subgroup => Z cyclic | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.normal-meets-centre.16 | (a) order 8 nonabelian: all maximal abelian normal? | [ true, true ] | agrees |
| x.grp.pgroups.normal-meets-centre.16 | (b) Q16: non-normal maximal abelian subgroups (ids) | [ [ 4, 1 ], [ 4, 1 ], [ 4, 1 ], [ 4, 1 ] ] | agrees |
| x.grp.pgroups.normal-meets-centre.16 | groups of order 16 with a non-normal maximal abelian subgroup [id, \|Z\|] | [ [ [ 16, 7 ], 2 ], [ [ 16, 8 ], 2 ], [ [ 16, 9 ], 2 ] ] | agrees |
| x.grp.pgroups.normal-meets-centre.16 | #elements of order 2 in D8, Q16 | [ 9, 1 ] | agrees |
| x.grp.pgroups.normal-meets-centre.18 | UT4(2) A=last column: [\|U\|, \|A\|, normal, abelian, C(A)=A] | [ 64, 8, true, true, true ] | agrees |
| x.grp.pgroups.normal-meets-centre.18 | UT4(3) A=last column: [\|U\|, \|A\|, normal, abelian, C(A)=A] | [ 729, 27, true, true, true ] | agrees |
| x.grp.pgroups.normal-meets-centre.18 | \|Aut\| of C8, C4xC2, C2^3; C27, C9xC3, C3^3 |  [ 4, 8, 168, 18, 108, 11232 ] | agrees |
| x.grp.pgroups.normal-meets-centre.08 | (c) #minimal normal subgroups: C2^3, C3^3, C4xC2, C9xC3 | [ 7, 13, 3, 4 ] | agrees |
| x.grp.pgroups.normal-meets-centre.15 | (c) min faithful degree Q8, D4 | [ 8, 4 ] | agrees |
| x.grp.pgroups.normal-meets-centre.17 | (a) H3: k_G(N) by \|N\|; D4: k_G(N) by \|N\| |  [ [ [ [ 1, 1 ], 1 ], [ [ 3, 3 ], 1 ], [ [ 9, 5 ], 4 ], [ [ 27, 11 ], 1 ] ], [ [ [ 1, 1 ], 1 ], [ [ 2, 2 ], 1 ], [ [ 4, 3 ], 3 ], [ [ 8, 5 ], 1 ] ] ] | agrees |
| x.grp.pgroups.normal-meets-centre.17 | (b) H5: k_G(N) by \|N\| |  [ [ [ 1, 1 ], 1 ], [ [ 5, 5 ], 1 ], [ [ 25, 9 ], 6 ], [ [ 125, 29 ], 1 ] ] | agrees |
| x.grp.pgroups.normal-meets-centre.17 | sweep: (b),(c): k_G(N)=1 mod p-1; k_G(N) <= \|N cap Z\| + (\|N\|-\|N cap Z\|)/p | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.normal-meets-centre | sweep: p divides \|N cap Z\| for normal N<>1 | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.minimal-normal-order-p | sweep: minimal normal subgroups = subgroups of order p of Z | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.maximal-normal-abelian-self-centralising | sweep: each MNA A has C(A)=A; and normal A with C(A)=A is MNA | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.normal-of-order-p-central | sweep: every normal subgroup of order p lies in Z(G) | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.normal-meets-centre.09 | find-flaw: the flawed step is (1); the claim is false, witness <s> in D_4 meets Z(D_4) trivially: see the row "false-every-subgroup-meets-centre" (\|<s> cap Z(D4)\| = 1) | (see the rows named) | agrees |

With `BIG := true`: x.normal-meets-centre.13 (d) up to order 100, no counterexample; 12 groups of order 64 have a normal self-centralising subgroup of order 8, so the order p^6 is attained at p = 2 by groups other than UT_4(2) as well.

Not checked: the upper bound in x.normal-meets-centre.18, that no group of order p^7 has a maximal normal abelian subgroup of order p^3. The direct test is a sweep of the 2328 groups of order 2^7, and it was dropped because NormalSubgroups over all of them did not finish in 10 minutes. Every group of order at most 2^6 meets the bound trivially. The bound rests only on the p-parts of the automorphism-group orders, which GAP gave as |Aut| = 4, 8, 168 for C8, C4xC2, C2^3 and 18, 108, 11232 for C27, C9xC3, C3^3, matching the lesson's p^2, p^3, p^3.

### Discrepancies

None: no discrepancy found in 53 claims.

## 04-subgroups-of-every-order.md

Checked: 37 claims in 26 units. Not CAS-checkable: 13 units (7 proofs, 4 prove exercises, 2 argument-structure exercises).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.pgroups.pair-d4-q8-and-a4 | D4: normal subgroups by order; Q8: all subgroups normal? |  [ [ [ 1, 1 ], [ 2, 1 ], [ 4, 3 ], [ 8, 1 ] ], true ] | agrees |
| grp.pgroups.pair-d4-q8-and-a4 | A4: \|Z\|, subgroup orders, normal subgroup orders |  [ 1, [ 1, 2, 3, 4, 12 ], [ 12, 4, 1 ] ] | agrees |
| grp.pgroups.pair-d4-q8-and-a4 | D4/<r^2> id (V4=[4,2]) | [ 4, 2 ] | agrees |
| grp.pgroups.eg-chains-in-three-groups | D8: <r^d> normal for d=4,2,1; Z(D8)=<r^4> |  [ [ true, true, true ], true ] | agrees |
| grp.pgroups.eg-chains-in-three-groups | UT4(2): \|U\|, \|Z\| | [ 64, 2 ] | agrees |
| grp.pgroups.eg-chains-in-three-groups | UT4(2) chain: orders, all normal, C = centre |  [ [ 1, 2, 4, 8, 16, 32, 64 ], true, true ] | agrees |
| grp.pgroups.eg-chains-in-three-groups | UT4(2) chain is central (each [G_{i+1},G] <= G_i) | true | agrees |
| grp.pgroups.eg-proof-b-in-c2-x-d4 | normal subgroups by order; #normal of order 8 containing Z; C2xD4/Z id | [ [ [ 1, 1 ], [ 2, 3 ], [ 4, 7 ], [ 8, 7 ], [ 16, 1 ] ], 3, [ 4, 2 ] ] | agrees |
| grp.pgroups.eg-s4-has-every-order | subgroup orders of S4, normal subgroup orders |  [ [ 1, 2, 3, 4, 6, 8, 12, 24 ], [ 24, 12, 4, 1 ] ] | agrees |
| grp.pgroups.eg-s4-has-every-order | <(1,2,3,4),(1,3)> id (D4=[8,3]) | [ 8, 3 ] | agrees |
| grp.pgroups.eg-chain-not-normal-in-d4, grp.pgroups.false-every-subgroup-normal | / false-every-subgroup-normal: <s> normal in D4? | false | agrees |
| grp.pgroups.false-converse-of-lagrange | A4 has subgroup of order 6? | false | agrees |
| grp.pgroups.false-unique-subgroup-of-each-order | V4 #subgroups order 2; D4 #normal order 4 | [ 3, 3 ] | agrees |
| grp.pgroups.false-normal-subgroup-inside-any-subgroup | D4xD4, H=<s>x<s>: [\|H\|, \|H cap Z\|, #normal subgroups of order 2 of G inside H] | [ 4, 1, 0 ] | agrees |
| grp.pgroups.false-characteristic-subgroup-of-every-order | orders of characteristic subgroups of V4, Q8 | [ [ 1, 4 ], [ 1, 2, 8 ] ] | agrees |
| x.grp.pgroups.subgroups-of-every-order.01 | normal subgroups by order: C4xC2, D4, Q8 |  [ [ [ 1, 1 ], [ 2, 3 ], [ 4, 3 ], [ 8, 1 ] ], [ [ 1, 1 ], [ 2, 1 ], [ 4, 3 ], [ 8, 1 ] ], [ [ 1, 1 ], [ 2, 1 ], [ 4, 3 ], [ 8, 1 ] ] ] | agrees |
| x.grp.pgroups.subgroups-of-every-order.02 | H3: \|Z\|, #normal of order 3, B={(a,0,c)} normal? | [ 3, 1, true ] | agrees |
| x.grp.pgroups.subgroups-of-every-order.04 | (b) all groups of order 32 have normal subgroup of order 16? | true | agrees |
| x.grp.pgroups.subgroups-of-every-order.04 | (c) groups of order 48 whose Sylow 2-subgroup (order 16) has no subgroup of order 8 | [  ] | agrees |
| x.grp.pgroups.subgroups-of-every-order.04 | (e) C6: normal subgroup orders | [ 1, 2, 3, 6 ] | agrees |
| x.grp.pgroups.subgroups-of-every-order.05 | missing subgroup orders S3, A4, S4, D6, A5 |  [ [  ], [ 6 ], [  ], [  ], [ 15, 20, 30 ] ] | agrees |
| x.grp.pgroups.subgroups-of-every-order.06 | #normal subgroups of order 2 occurring among groups of order 16 | [ [ 1, 6 ], [ 3, 6 ], [ 7, 1 ], [ 15, 1 ] ] | agrees |
| x.grp.pgroups.subgroups-of-every-order.06 | #normal order 2: D8, C16, C4xC4, C2xD4 |  [ 1, 1, 3, 3 ] | agrees |
| x.grp.pgroups.subgroups-of-every-order.07 | A4: #normal subgroups of order 2 | 0 | agrees |
| x.grp.pgroups.subgroups-of-every-order.11 | p-groups of order <=16 (and 27) that are witnesses | [ [ 16, 7 ], [ 16, 8 ] ] | agrees |
| x.grp.pgroups.subgroups-of-every-order.11 | D8 is a witness with <s>? | true | agrees |
| x.grp.pgroups.subgroups-of-every-order.16 | C2xD4: \|Z\|, #normal order 8 containing Z, #normal order 8, (1xD4) normal & not containing Z, #order 8 not containing Z |  [ 4, 3, 7, true, 4 ] | agrees |
| x.grp.pgroups.subgroups-of-every-order.13 | (a) normal subgroups by order for groups of order 8 [id, counts] | [ [ [ 8, 1 ], [ [ 1, 1 ], [ 2, 1 ], [ 4, 1 ], [ 8, 1 ] ] ], [ [ 8, 2 ], [ [ 1, 1 ], [ 2, 3 ], [ 4, 3 ], [ 8, 1 ] ] ], [ [ 8, 3 ], [ [ 1, 1 ], [ 2, 1 ], [ 4, ... | agrees |
| x.grp.pgroups.subgroups-of-every-order.13 | (b) groups of order 27 [id, structure, counts] | [ [ [ 27, 1 ], "C27", [ [ 1, 1 ], [ 3, 1 ], [ 9, 1 ], [ 27, 1 ] ] ], [ [ 27, 2 ], "C9 x C3", [ [ 1, 1 ], [ 3, 4 ], [ 9, 4 ], [ 27, 1 ] ] ], [ [ 27, 3 ], "(C3... | agrees |
| x.grp.pgroups.subgroups-of-every-order.13 | sweep: conjecture: #normal subgroups of order p^k = 1 mod p for each k | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.subgroups-of-every-order | sweep: / x.14: a normal subgroup of each order p^k; exactly n+1 normal subgroups iff cyclic | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.quotients-of-every-order | sweep: (2) and x.15: d(G) <= n; d(G) <= n-1 unless elementary abelian | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.subgroups-of-every-order.10 | sweep: nonabelian p^3: 1 normal subgroup of order p, p+1 of order p^2, every subgroup of order p^2 normal | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.abelian-subgroups-of-every-order | sweep: (abelian swept groups only; others pass trivially): subgroups of every order p^m | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.central-chain | sweep: ChiefSeries has \|G_i\| = p^i and [G_{i+1}, G] <= G_i | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.normal-subgroups-around-a-normal-subgroup, grp.pgroups.central-chain | sweep: (3): for every normal N, a chain as in central-chain passing through N | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.subgroups-of-every-order.17 | find-flaw: the flawed step is (3); witness M = <s>, normal in N = {e, r^2, s, r^2 s}, not normal in D_4: see the row "eg-chain-not-normal-in-d4 / false-every-subgroup-normal" (<s> normal in D4? false) | (see the rows named) | agrees |

### Discrepancies

None: no discrepancy found in 37 claims.

## 05-normalisers-grow.md

Checked: 34 claims in 27 units. Not CAS-checkable: 14 units (8 proofs, 2 prove exercises, 2 argument-structure exercises, 2 infinite-group units).

Not CAS-checkable, other than proofs and exercises: `grp.pgroups.false-normalisers-grow-in-infinite-p-groups` (false-statement), `grp.pgroups.false-infinite-p-group-onto-c-p` (false-statement).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.pgroups.pair-dihedral-normaliser-chains | D4: normaliser chain of <s> | [ 2, 4, 8 ] | agrees |
| grp.pgroups.pair-dihedral-normaliser-chains | D8: normaliser chain of <s>; N(<s>) normal in D8? |  [ [ 2, 4, 8, 16 ], false ] | agrees |
| grp.pgroups.pair-dihedral-normaliser-chains | D8: N(<s>) = <s,r^4>, N(<s,r^4>) = <s,r^2> | [ true, true ] | agrees |
| grp.pgroups.pair-dihedral-normaliser-chains | S3: \|N(<(1,2)>)\| | 2 | agrees |
| grp.pgroups.eg-normaliser-chain-in-heisenberg | chain of <(1,0,0)>; N = {(a,0,c)}? |  [ [ 3, 9, 27 ], true ] | agrees |
| grp.pgroups.eg-maximal-subgroups-of-small-groups | #maximal subgroups of groups of order 8 [id, #] | [ [ [ 8, 1 ], 1 ], [ [ 8, 2 ], 3 ], [ [ 8, 3 ], 3 ], [ [ 8, 4 ], 3 ], [ [ 8, 5 ], 7 ] ] | agrees |
| grp.pgroups.eg-s3-in-s4 | K=Stab(4): [maximal?, \|N(K)\|, index] | [ true, 6, 4 ] | agrees |
| grp.pgroups.false-normalisers-grow-in-general, grp.pgroups.false-maximal-subgroups-normal-in-general | / false-maximal-subgroups-normal-in-general: <(1,2)> maximal in S3, normal? | [ true, false ] | agrees |
| grp.pgroups.false-maximal-subgroups-prime-index | <(1,2,3)> maximal in A4? index |  [ true, 4 ] | agrees |
| grp.pgroups.false-maximal-subgroups-prime-index | groups of order <12 with a maximal subgroup of non-prime index; number of such groups checked | [ [  ], 19 ] | agrees |
| grp.pgroups.false-index-p-squared-normal | <s> in D4 index, normal | [ 4, false ] | agrees |
| grp.pgroups.false-normality-transitive | groups of order <8 with K<\|N<\|G, K not normal; #groups checked; D4 is witness? | [ [  ], 9, true ] | agrees |
| grp.pgroups.false-normaliser-grows-by-p | D4xC2, H=<(s,e)>: [\|N(H)\|, [N(H):H], normal?] |  [ 8, 4, false ] | agrees |
| x.grp.pgroups.normalisers-grow.01 | D4: Collected [\|H\|, \|N(H)\|] over all subgroups; Q8: all normal |  [ [ [ [ 1, 8 ], 1 ], [ [ 2, 4 ], 4 ], [ [ 2, 8 ], 1 ], [ [ 4, 8 ], 3 ], [ [ 8, 8 ], 1 ] ], true, 10 ] | agrees |
| x.grp.pgroups.normalisers-grow.02 | (b) D4: N(<s>) = N(<r^2 s>)? | true | agrees |
| x.grp.pgroups.normalisers-grow.02 | (c) D8: N(<s>) normal? | false | agrees |
| x.grp.pgroups.normalisers-grow.02 | (d) sweep groups of order <=60: p-subgroup H with p \| [G:H] and N(H)=H | [  ] | agrees |
| x.grp.pgroups.normalisers-grow.03 | #maximal subgroups C4xC2, C2^3, H3; H3 maximal contain Z? | [ 3, 7, 4, true ] | agrees |
| x.grp.pgroups.normalisers-grow.06 | (a) D16 (order 32): chain of <s>; (b) D4xC2: chain of <(s,e)> | [ [ 2, 4, 8, 16, 32 ], [ 2, 8, 16 ] ] | agrees |
| x.grp.pgroups.normalisers-grow.07 | (b) groups of order 8 with every subgroup of order 2 normal | [ "C8", "C4 x C2", "Q8", "C2 x C2 x C2" ] | agrees |
| x.grp.pgroups.normalisers-grow.08 | S4, K=Stab(4): orbit lengths of K on cosets of K |  [ 1, 3 ] | agrees |
| x.grp.pgroups.normalisers-grow.10 | SD16 check: StructureDescription(SmallGroup(16,8)) | QD16 | agrees |
| x.grp.pgroups.normalisers-grow.10 | (a)(b) groups of order 16 with max normaliser-chain length [id, structure, steps] |  [ [ [ 16, 7 ], "D16", 3 ], [ [ 16, 8 ], "QD16", 3 ] ] | agrees |
| x.grp.pgroups.normalisers-grow.10 | (a) SD16 chain of <y> (y of order 2 with y x y^-1 = x^3) | [ 2, 4, 8, 16 ] | agrees |
| x.grp.pgroups.normalisers-grow.14 | (c) S4: subgroup generated by normal 2-subgroups (order) | 4 | agrees |
| x.grp.pgroups.normalisers-grow.15 | (c) D4: #non-normal subgroups of order 2 | 4 | agrees |
| x.grp.pgroups.normalisers-grow.16 | (a)(b) chain of <s> in D_n (order 2n), n=4,8,16,3,6,12,10: [n, orders] | [ [ 4, [ 2, 4, 8 ] ], [ 8, [ 2, 4, 8, 16 ] ], [ 16, [ 2, 4, 8, 16, 32 ] ], [ 3, [ 2 ] ], [ 6, [ 2, 4 ] ], [ 12, [ 2, 4, 8 ] ], [ 10, [ 2, 4 ] ] ] | agrees |
| x.grp.pgroups.normalisers-grow.17 | (c) C6: every maximal subgroup normal | true | agrees |
| grp.pgroups.normalisers-grow | sweep: H<G => H<N(H) | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.maximal-subgroups, grp.pgroups.homomorphism-onto-c-p | sweep: / homomorphism-onto-c-p: maximal <=> index p, maximal subgroups normal | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.normalisers-grow.12 | sweep: union of conjugates of a proper subgroup has <= \|G\|/p elements | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.normalisers-grow.13 | sweep: two distinct maximal subgroups meet in a normal subgroup with quotient CpxCp | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.normalisers-grow.15 | sweep: #non-normal subgroups of each order divisible by p | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.subgroups-subnormal | sweep: every subgroup (class representatives) is subnormal | counterexamples among the 128 swept p-groups: [  ] | agrees |

With `BIG := true` the sweep in x.normalisers-grow.02 (d) was run up to order 100: no counterexample.

### Discrepancies

None: no discrepancy found in 34 claims.

## 06-elementary-abelian.md

Checked: 48 claims in 34 units. Not CAS-checkable: 18 units (12 proofs, 2 prove exercises, 1 argument-structure exercise, 1 definition, 1 infinite-group unit, 1 general statement).

Not CAS-checkable, other than proofs and exercises: `grp.pgroups.elementary-abelian` (theorem), `grp.pgroups.linear-code` (definition), `grp.pgroups.false-omega-and-quotient-same-order-infinite` (false-statement).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.pgroups.pair-planes-over-f2-and-f3 | V4: \|Aut\|, #subgroups of order 2, Aut acts on the 3 lines as S3? |  [ 6, 3, 6 ] | agrees |
| grp.pgroups.pair-planes-over-f2-and-f3 | C3^2: \|Aut\|, #lines, image of Aut on lines (order), kernel order |  [ 48, 4, 24, 2 ] | agrees |
| grp.pgroups.elementary-abelian-automorphisms | \|GL(n,p)\| = prod(p^n-p^i) for n<=4,p<=5 (and \|Aut(C_p^n)\| for p^n<=81) |  [ true, [ [ [ 2, 2 ], true ], [ [ 2, 3 ], true ], [ [ 2, 4 ], true ], [ [ 3, 2 ], true ], [ [ 3, 3 ], true ], [ [ 3, 4 ], true ], [ [ 5, 2 ], true ] ] ] | agrees |
| grp.pgroups.elementary-abelian-subgroup-count | subgroup counts of C_p^n match Gaussian binomials, and =1 mod p (p^n<=3^4, 2^5, 5^3, 7^2) |  [ [ [ 2, 2 ], true, true ], [ [ 2, 3 ], true, true ], [ [ 2, 4 ], true, true ], [ [ 2, 5 ], true, true ], [ [ 3, 2 ], true, true ], [ [ 3, 3 ], true, true ]... | agrees |
| grp.pgroups.elementary-abelian-complements | (2): characteristic subgroups of C_p^n are trivial and whole (orders), for C2^3, C3^2, C2^4 |  [ [ 1, 8 ], [ 1, 9 ], [ 1, 16 ] ] | agrees |
| grp.pgroups.omega-and-p-th-powers | sweep: on abelian swept groups: \|Omega1\|*\|A^p\| = \|A\|, Omega1 = p^d, Omega1 elementary abelian | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.eg-small-elementary-abelian-counts | V4, C3^2, C2^3 |  [ [ [ 1, 1 ], [ 2, 3 ], [ 4, 1 ] ], [ [ 1, 1 ], [ 3, 4 ], [ 9, 1 ] ], [ [ 1, 1 ], [ 2, 7 ], [ 4, 7 ], [ 8, 1 ] ] ] | agrees |
| grp.pgroups.eg-gl-over-f2 | Aut(V4) id (S3=[6,1]); \|Aut(C2^3)\| | [ [ 6, 1 ], 168 ] | agrees |
| grp.pgroups.eg-c4-times-c2-not-elementary | \|Aut\|, #characteristic subgroups and orders; #subgroups of order 4 | [ 8, [ 1, 2, 4, 8 ], 3 ] | agrees |
| grp.pgroups.eg-c4-times-c2-not-elementary | #complements of each subgroup of order 2 [in 2A?, #complements] | [ [ true, 0 ], [ false, 2 ], [ false, 2 ] ] | agrees |
| grp.pgroups.eg-omega-and-p-th-powers | [\|Omega1\|, \|A^p\|, \|A/A^p\|]: C4xC2, C9xC3, C8 |  [ [ 4, 2, 4 ], [ 9, 3, 9 ], [ 2, 4, 2 ] ] | agrees |
| grp.pgroups.hamming-code | r=2 [n, #codewords, 2^(n-r), min nonzero weight] | [ 3, 2, 2, 3 ] | agrees |
| grp.pgroups.hamming-code | r=3 [n, #codewords, 2^(n-r), min nonzero weight] |  [ 7, 16, 16, 3 ] | agrees |
| grp.pgroups.hamming-code | r=4 [n, #codewords, 2^(n-r), min nonzero weight] |  [ 15, 2048, 2048, 3 ] | agrees |
| grp.pgroups.hamming-code | r=5: #codewords by rank of check matrix = 2^(31-rank), rank |  [ 67108864, 67108864, 5 ] | agrees |
| grp.pgroups.hamming-code | (3) single errors in H3 all decoded: syndrome of e_i is i in binary | true | agrees |
| grp.pgroups.eg-hamming-code-h3 | encode 1011 -> c, c in code?, syndrome of 0110111 |  [ "0110011", true, [ Z(2)^0, 0*Z(2), Z(2)^0 ] ] | agrees |
| grp.pgroups.false-exponent-p-abelian | H3 exponent, abelian; smallest order of a nonabelian group of exponent p (p=2,3) | [ 3, false, fail, 27 ] | agrees |
| grp.pgroups.false-automorphisms-preserve-factors | #diagonal (factor-preserving) automorphisms of C_p^2 vs \|Aut\|, p=2,3 | [ [ 1, 6 ], [ 4, 48 ] ] | agrees |
| grp.pgroups.false-subgroups-of-product-are-products | #subgroups of C_p^2 that are products, total, p=2,3,5 | [ [ 4, 5 ], [ 4, 6 ], [ 4, 8 ] ] | agrees |
| grp.pgroups.false-hamming-corrects-two-errors | 1100000 syndrome, decoded word; all 2-error patterns decode wrongly? | [ [ 0*Z(2), Z(2)^0, Z(2)^0 ], "1110000", true, true ] | agrees |
| x.grp.pgroups.elementary-abelian.01 | subgroup counts C2^3, C2^4, C3^2, C3^3; totals C2^4, C3^3 |  [ [ [ [ 1, 1 ], [ 2, 7 ], [ 4, 7 ], [ 8, 1 ] ], [ [ 1, 1 ], [ 2, 15 ], [ 4, 35 ], [ 8, 15 ], [ 16, 1 ] ], [ [ 1, 1 ], [ 3, 4 ], [ 9, 1 ] ], [ [ 1, 1 ], [ 3,... | agrees |
| x.grp.pgroups.elementary-abelian.02 | \|GL2(p)\| p=2,3,5; \|GL3(2)\|; GL2(2) id; \|Z(GL(n,p))\| for (2,2),(3,2),(3,3),(5,2); GL(2,p) abelian? |  [ [ 6, 48, 480 ], 168, [ 6, 1 ], [ 1, 2, 2, 4 ], [ false, false ] ] | agrees |
| x.grp.pgroups.elementary-abelian.03 | [\|Omega1\|, \|pA\|, \|A/pA\|]: C8xC2xC2, C4xC4, C9xC9xC3; C4xC4 Omega1 = 2A? | [ [ 8, 4, 8 ], [ 4, 4, 4 ], [ 27, 9, 27 ], true ] | agrees |
| x.grp.pgroups.elementary-abelian.06 | (b) C4xC2 has a subgroup without complement?; (d) C4: N=<2>, N, G/N elementary, G not | [ true, false ] | agrees |
| x.grp.pgroups.elementary-abelian.08 | #complements: line in C_p^2, line in C_p^3, plane in C_p^3 for p=2,3 (formula p^(k(n-k))) | [ [ [ 2, 2 ], [ 4, 4 ], [ 4, 4 ] ], [ [ 3, 3 ], [ 9, 9 ], [ 9, 9 ] ] ] | agrees |
| x.grp.pgroups.elementary-abelian.08 | C2^4, plane: #complements vs 2^4 | [ 16, 16 ] | agrees |
| x.grp.pgroups.elementary-abelian.09 | (a) C4xC2, C9xC3: characteristic subgroups of order p; \|Aut(C9xC3)\| | [ 1, 1, 108 ] | agrees |
| x.grp.pgroups.elementary-abelian.09 | (b) characteristic subgroups of order p in C4xC4, C9xC9, C8xC8 | [ 0, 0, 0 ] | agrees |
| x.grp.pgroups.elementary-abelian.10 | p=2 (m,n)=(3,2),(2,3): [#hom, #onto, #1-1] |  [ [ 64, 42, 0 ], [ 64, 0, 42 ] ] | agrees |
| x.grp.pgroups.elementary-abelian.11 | flawed count for p=2,3, true count p=2,3 |  [ [ 21, 312 ], [ 7, 13 ], 0 ] | agrees |
| x.grp.pgroups.elementary-abelian.12 | sweep abelian groups of order <=60 except 64: every subgroup a direct factor <=> product of elementary abelian (squarefree exponent) | [  ] | agrees |
| x.grp.pgroups.elementary-abelian.13 | sweep groups of order <=40: Aut transitive on nonidentity <=> elementary abelian | [  ] | agrees |
| x.grp.pgroups.elementary-abelian.14 | (b) V in A4 minimal normal? | true | agrees |
| x.grp.pgroups.elementary-abelian.15 | 1011011 [syndrome, corrected, message] |  [ "111", "1011010", "1010" ] | agrees |
| x.grp.pgroups.elementary-abelian.15 | 0101100 [syndrome, corrected, message] |  [ "011", "0111100", "1100" ] | agrees |
| x.grp.pgroups.elementary-abelian.15 | 1101001 [syndrome, corrected, message] |  [ "000", "1101001", "0001" ] | agrees |
| x.grp.pgroups.elementary-abelian.16 | H3 weight distribution; weight-3 supports |  [ [ [ 0, 1 ], [ 3, 7 ], [ 4, 7 ], [ 7, 1 ] ], [ [ 1, 2, 3 ], [ 1, 4, 5 ], [ 1, 6, 7 ], [ 2, 4, 6 ], [ 2, 5, 7 ], [ 3, 4, 7 ], [ 3, 5, 6 ] ] ] | agrees |
| x.grp.pgroups.elementary-abelian.16 | H3 codewords of weight 3 and 4 as strings |  [ [ "0010110", "0011001", "0100101", "0101010", "1000011", "1001100", "1110000" ], [ "0001111", "0110011", "0111100", "1010101", "1011010", "1100110", "1101... | agrees |
| x.grp.pgroups.elementary-abelian.17 | perfect: \|H_r\| * (n+1) = 2^n for r=2,3,4 |  [ true, true, true ] | agrees |
| x.grp.pgroups.elementary-abelian.18 | (d) 1110000 in H3?; (e) extended H3 min distance |  [ true, 4 ] | agrees |
| x.grp.pgroups.elementary-abelian.19 | S(2,0..6), S(3,0..4), S(5,0..3) |  [ [ 1, 2, 5, 16, 67, 374, 2825 ], [ 1, 2, 6, 28, 212 ], [ 1, 2, 8, 64 ] ] | agrees |
| x.grp.pgroups.elementary-abelian.19 | S(p,n) from AllSubgroups for C2^4, C3^3 | [ 67, 28 ] | agrees |
| x.grp.pgroups.elementary-abelian.19 | conjecture 'odd iff n=0 or (p=2, n even)' counterexamples p<=13, n<=12 | [  ] | agrees |
| x.grp.pgroups.elementary-abelian.19 | recursion S(p,n+1)=2S(p,n)+(p^n-1)S(p,n-1) failures p<=7, n<=8 | [  ] | agrees |
| grp.pgroups.elementary-abelian-classification | sweep: elementary abelian swept groups are C_p^n (IdGroup) with n = log_p \|E\| | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.linear-code-distance-is-weight | subspaces C of GF(2)^5 and GF(3)^3 of dim >= 1 with min weight <> min distance | [ 0, 0 ] | agrees |
| grp.pgroups.false-characteristic-line | witness V_4: Aut(V_4) = S_3 permutes the three lines transitively, see the rows "pair V4" and "eg-gl-over-f2"; no characteristic subgroup other than 0 and E, see the row "elementary-abelian-complements (2)" | (see the rows named) | agrees |

With `BIG := true`: x.elementary-abelian.12 up to order 100 (except 64) and x.elementary-abelian.13 up to order 63, no counterexample.

### Discrepancies

None: no discrepancy found in 48 claims.

## 07-frattini-and-burnside-basis.md

Checked: 33 claims in 26 units. Not CAS-checkable: 16 units (9 proofs, 3 prove exercises, 2 argument-structure exercises, 1 definition, 1 infinite-group unit).

Not CAS-checkable, other than proofs and exercises: `grp.pgroups.rank-of-p-group` (definition), `grp.pgroups.false-burnside-basis-infinite` (false-statement).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.pgroups.pair-d4-and-c4-times-c2 | D4, C4xC2: [\|Phi\|, Phi = <r^2>, G/Phi id, #maximal, #ordered generating pairs] | [ [ 2, true, [ 4, 2 ], 3, 24 ], [ 2, true, [ 4, 2 ], 3, 24 ] ] | agrees |
| grp.pgroups.pair-d4-and-c4-times-c2 | D4: set of commutators | true | agrees |
| grp.pgroups.frattini-of-p-group | sweep: (1)-(3): Phi = G^p G', G/Phi elementary abelian, and N normal: G/N elem. ab. <=> Phi<=N | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.maximal-subgroup-count, grp.pgroups.cyclic-iff-one-maximal | sweep: #maximal = (p^d-1)/(p-1); cyclic-iff-one-maximal: cyclic <=> <=1 maximal <=> G/G' cyclic <=> d<=1 | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.burnside-basis | sweep: (2): minimal generating set size (MinimalGeneratingSet) = d | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.frattini-of-subgroups-and-quotients | sweep: (2): Phi(H) <= Phi(G) for all subgroups H (class reps) | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.frattini-of-subgroups-and-quotients | sweep: (1): Phi(G/N) = Phi(G)N/N for normal N | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.frattini-of-subgroups-and-quotients | sweep: (3): p=2 => Phi = <squares> | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.eg-frattini-of-small-p-groups | [name, \|Phi\|, d, #maximal]: C8, C4xC2, C2^3, D4, Q8, D8, Q16, H3 | [ [ "C8", 4, 1, 1 ], [ "C4xC2", 2, 2, 3 ], [ "C2^3", 1, 3, 7 ], [ "D4", 2, 2, 3 ], [ "Q8", 2, 2, 3 ], [ "D8", 4, 2, 3 ], [ "Q16", 4, 2, 3 ], [ "H3", 3, 2, 4 ] ] | agrees |
| grp.pgroups.eg-frattini-of-small-p-groups | H3 Phi = Z = G'; Q16: two maximal subgroups are Q8 | [ true, [ [ [ 8, 1 ], 1 ], [ [ 8, 4 ], 2 ] ] ] | agrees |
| grp.pgroups.eg-generating-pairs-of-d4 | #ordered generating pairs, #elements in some minimal generating set | [ 24, 6 ] | agrees |
| grp.pgroups.eg-minimal-generating-sets-of-s3 | [\|Phi(S3)\|, sizes of minimal generating sets with <=3 elements, count] | [ 1, [ [ 2, 9 ] ] ] | agrees |
| grp.pgroups.false-minimal-generating-sets-same-size | C6 minimal generating sets (as residues), Phi(C6) | [ [ [ 1 ], [ 2, 3 ], [ 3, 4 ], [ 5 ] ], 1 ] | agrees |
| grp.pgroups.false-frattini-of-subgroup-in-general | \|Phi(S4)\|, \|Phi(D)\| for D=<(1,2,3,4),(1,3)>, Phi(D) = <(1,3)(2,4)>?; F20: \|Phi(F20)\|, \|Phi(C4)\| |  [ 1, 2, true, 1, "C5 : C4", 2 ] | agrees |
| grp.pgroups.false-rank-monotone | witness G [order, IdGroup, d(G), \|Phi\|] |  [ 16, [ 16, 3 ], 2, 4 ] | agrees |
| grp.pgroups.false-rank-monotone | H=<a^2,b,c> [order, elementary abelian, d(H)] |  [ 8, true, 3 ] | agrees |
| grp.pgroups.false-rank-monotone | groups of order 8 with d(H)>d(G); groups of order 16 that are witnesses | [ [  ], [ [ 16, 3 ] ] ] | agrees |
| grp.pgroups.false-frattini-is-p-th-powers | H3: [exponent, \|Phi\|] | [ 3, 3 ] | agrees |
| grp.pgroups.false-frattini-inside-centre | D8 [\|Phi\|, \|Z\|, Phi<=Z]; groups of order p^3 or less (p<=5) with Phi not in Z | [ [ 4, 2, false ], [  ] ] | agrees |
| grp.pgroups.false-cyclic-iff-one-maximal-in-general | #maximal subgroups of C6; S3/S3' cyclic? | [ 2, true ] | agrees |
| x.grp.pgroups.frattini-and-burnside-basis.01 | [\|Phi\|, d, #maximal]: C4xC4, C8xC2, C9xC3, C2xD4 | [ [ 4, 2, 3 ], [ 4, 2, 3 ], [ 3, 2, 4 ], [ 2, 3, 7 ] ] | agrees |
| x.grp.pgroups.frattini-and-burnside-basis.02 | generating pairs Q8, C3^2, H3 (brute force) and triples C2xD4 (formula and brute force) | [ 24, 48, 432, 1344, 1344 ] | agrees |
| x.grp.pgroups.frattini-and-burnside-basis.03 | proportions of generating pairs: V4, C4xC2, D4, Q8; C3^2, C9xC3, H3 | [ 3/8, 3/8, 3/8, 3/8, 16/27, 16/27, 16/27 ] | agrees |
| x.grp.pgroups.frattini-and-burnside-basis.04 | sweep: (a),(c): d(G/N) <= d(G); d(G/G') = d(G) | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.frattini-and-burnside-basis.04 | (b) C2xD4: Z<=Phi?; (d) C4: trivial subgroup contains Phi? | [ false, false ] | agrees |
| x.grp.pgroups.frattini-and-burnside-basis.06 | sweep: nonabelian order p^3 => Phi = Z = G' of order p, d = 2 | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.frattini-and-burnside-basis.07 | (a) Q16: Phi<=Z?, \|Phi\|, \|Z\|; (b) C2xD4 Z<=Phi?; least orders of p-groups (p=2) with Phi not<=Z and nonabelian with Z not<=Phi | [ false, 4, 2, false, 16, 16 ] | agrees |
| x.grp.pgroups.frattini-and-burnside-basis.10 | C6, p=2: \|2A\|, \|<3>\| | [ 3, 2 ] | agrees |
| x.grp.pgroups.frattini-and-burnside-basis.11 | sweep: d=2 => p+1 maximal, pairwise meeting in Phi, union = G | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.frattini-and-burnside-basis.14 | groups of order 4..32, 9..81 with Phi<>1 and \|Aut\|<=50000: [#checked, #skipped (\|Aut\| too big), failures of \|A\| divides \|Phi\|^d] | [ 87, 0, [  ] ] | agrees |
| x.grp.pgroups.frattini-and-burnside-basis.15 | sweep: all maximal subgroups cyclic <=> cyclic, CpxCp or Q8 | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.frattini-and-burnside-basis.16 | (b) C2xD4: <(0,r),(0,s)> order; (c) S3: <(1,2)> order | [ 8, 2 ] | agrees |
| x.grp.pgroups.frattini-and-burnside-basis.16 | sweep: (a): elements generating G/G' generate G (checked via G' <= Phi) | counterexamples among the 128 swept p-groups: [  ] | agrees |

x.frattini-and-burnside-basis.14 skips groups whose automorphism group has order above 50000; in the default range none was skipped (the row prints the count).

### Discrepancies

None: no discrepancy found in 33 claims.

## 08-counting-subgroups.md

Checked: 39 claims in 26 units. Not CAS-checkable: 14 units (7 proofs, 4 prove exercises, 2 argument-structure exercises, 1 infinite-group unit).

Not CAS-checkable, other than proofs and exercises: `grp.pgroups.eg-infinite-abelian-2-groups` (example).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.pgroups.pair-subgroup-counts-of-d4-and-q8 | D4, Q8: s_k and nu_k | [ [ 1, 5, 3, 1 ], [ 1, 1, 3, 1 ], [ 1, 1, 3, 1 ], [ 1, 1, 3, 1 ] ] | agrees |
| grp.pgroups.counting-subgroups, grp.pgroups.counting-normal-subgroups | sweep: and counting-normal-subgroups: s_k = nu_k = 1 mod p for all k | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.counting-subgroups-containing | sweep: for each subgroup H (class reps) and k, #subgroups of order p^k containing H = 1 mod p | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.maximal-subgroups-containing-a-subgroup | sweep: H<G lies in (p^(d-w)-1)/(p-1) maximal subgroups, w = log\|HPhi/Phi\| | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.eg-subgroup-counts-of-order-8 | [structure, s_k, nu_k] |  [ [ "C8", [ 1, 1, 1, 1 ], [ 1, 1, 1, 1 ] ], [ "C4 x C2", [ 1, 3, 3, 1 ], [ 1, 3, 3, 1 ] ], [ "D8", [ 1, 5, 3, 1 ], [ 1, 1, 3, 1 ] ], [ "Q8", [ 1, 1, 3, 1 ],... | agrees |
| grp.pgroups.eg-double-count-in-d4 | sum over maximal M of s_1(M); sum over H of #maximal containing H | [ 7, 7 ] | agrees |
| grp.pgroups.eg-gaussian-binomial-congruence | s_k of C2^4, C3^4, C5^3 (Gaussian binomials) | [ [ 1, 15, 35, 15, 1 ], [ 1, 40, 130, 40, 1 ], [ 1, 31, 31, 1 ], [ 1, 15, 35, 15, 1 ] ] | agrees |
| grp.pgroups.eg-orders-that-are-not-prime-powers | S4 subgroups of orders 6,2,4,8,3; A4 of orders 6,2,4,3 | [ [ 4, 9, 7, 3, 4 ], [ 0, 3, 1, 4 ] ] | agrees |
| grp.pgroups.eg-orders-that-are-not-prime-powers | S3 s_1 (p=2), nu_1 | [ 3, 0 ] | agrees |
| grp.pgroups.false-count-mod-p-squared | s_1(V4) mod 4; s_1(C_p^2) mod p^2 for p=3,5 |  [ 3, 4, 6 ] | agrees |
| grp.pgroups.false-cyclic-subgroup-count | C4xC2 #cyclic subgroups of order 4; counts over its 3 maximal subgroups | [ 2, [ 1, 0, 1 ] ] | agrees |
| grp.pgroups.false-subgroups-of-given-type-count | D4 #subgroups iso V4, iso C4 | [ 2, 1 ] | agrees |
| grp.pgroups.false-unique-subgroup-of-order-p-cyclic | Q8 s_1, cyclic? | [ 1, false ] | agrees |
| x.grp.pgroups.counting-subgroups.01 | s_k: D8, Q16, C4xC4, He3 |  [ [ 1, 9, 5, 3, 1 ], [ 1, 1, 5, 3, 1 ], [ 1, 3, 7, 3, 1 ], [ 1, 13, 4, 1 ] ] | agrees |
| x.grp.pgroups.counting-subgroups.02 | #x^2=e in D_n (order 2n) n=3..10: [n, count] |  [ [ 3, 4 ], [ 4, 6 ], [ 5, 6 ], [ 6, 8 ], [ 7, 8 ], [ 8, 10 ], [ 9, 10 ], [ 10, 12 ] ] | agrees |
| x.grp.pgroups.counting-subgroups.02 | #x^2=e in Q8, S4; #x^3=e in A4, S4; #subgroups of order 2 in S4, of order 3 in A4,S4 | [ 2, 10, 9, 9, 9, 4, 4 ] | agrees |
| x.grp.pgroups.counting-subgroups.02 | sweep all groups of order <=100, p \| \|G\|: #solutions of x^p=e divisible by p; #subgroups of order p = 1 mod p (failures) | [  ] | agrees |
| x.grp.pgroups.counting-subgroups.03 | set of s_1 values over all swept p-groups, by prime (looking for 2 or, for odd p, 3) |  [ [ 2, [ 1, 3, 5, 7, 9, 11, 15, 17, 19, 23, 31 ] ], [ 3, [ 1, 4, 13, 22, 31, 40 ] ], [ 5, [ 1, 6, 31 ] ], [ 7, [ 1, 8, 57 ] ] ] | agrees |
| x.grp.pgroups.counting-subgroups.03 | s_1: C_p^2 (p=2,3,5), Q8, V4, C4xC2 |  [ [ 3, 4, 6 ], 1, 3, 3 ] | agrees |
| x.grp.pgroups.counting-subgroups.04 | sweep: total number of subgroups = n+1 mod p | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.counting-subgroups.04 | total subgroups D4, Q8, He3 | [ 10, 6, 19 ] | agrees |
| x.grp.pgroups.counting-subgroups.06 | p=3 M_{p^3}: [order, #elements of order p, #subgroups order p]; He_p: same | [ 27, 8, 4, 26, 13 ] | agrees |
| x.grp.pgroups.counting-subgroups.06 | p=5 M_{p^3}: [order, #elements of order p, #subgroups order p]; He_p: same | [ 125, 24, 6, 124, 31 ] | agrees |
| x.grp.pgroups.counting-subgroups.06 | (c) p=2: M_8 id, He_2 id, #elements of order 2 in D4, s_1(D4) | [ [ 8, 3 ], [ 8, 3 ], 5, 5 ] | agrees |
| x.grp.pgroups.counting-subgroups.09 | D4: formula value (p-1)/(p^(d-1)-1) * sum s_1(M) vs s_1 | [ 7, 5 ] | agrees |
| x.grp.pgroups.counting-subgroups.10 | (a) D4: abelian subgroups of order 8; (D4xD4)/<(r^2,r^2)>: [order, \|Z\|, #abelian subgroups of order 16, IdGroup] |  [ 0, [ 32, 2, 0, [ 32, 49 ] ] ] | agrees |
| x.grp.pgroups.counting-subgroups.10 | groups of order 16: #abelian subgroups of order 8 (all odd?) | [ 1, 3, 3, 3, 3, 3, 1, 1, 1, 7, 3, 3, 3, 15 ] | agrees |
| x.grp.pgroups.counting-subgroups.10 | groups of order <=64 (2-groups) and 27,81 with an even number of abelian subgroups of order p^k, k<n: least order | 32 | agrees |
| x.grp.pgroups.counting-subgroups.10 | sweep: (b): exactly one subgroup of index p => cyclic | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.counting-subgroups.11 | sweep: noncyclic => >= p+1 maximal; >= p+1 subgroups of order p unless generalised quaternion | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.counting-subgroups.12 | (b) C4xC4 c_2 (#cyclic subgroups of order 4); C4xC2 c_2 | [ 6, 2 ] | agrees |
| x.grp.pgroups.counting-subgroups.12 | (a) sweep groups of order <=60: #elements of order p^k = (p^k-p^(k-1)) c_k (failures) | [  ] | agrees |
| x.grp.pgroups.counting-subgroups.16 | (a) s_k for C9xC3, C3^3, He3, C9:C3 (=[27,4]), C3^4, C9xC9, He3xC3, C3wrC3 (IdGroup) |  [ [ [ 27, 2 ], [ 4, 4 ] ], [ [ 27, 5 ], [ 13, 13 ] ], [ [ 27, 3 ], [ 13, 4 ] ], [ [ 27, 4 ], [ 4, 4 ] ], [ [ 81, 15 ], [ 40, 130, 40 ] ], [ [ 81, 2 ], [ 4, ... | agrees |
| x.grp.pgroups.counting-subgroups.16 | SmallGroup(27,4) is C9:C3 with x->x^4? | true | agrees |
| x.grp.pgroups.counting-subgroups.16 | (b) Kulakoff-type sweep: noncyclic p-groups, p odd, orders [ 9, 27, 81, 25, 125, 49, 343 ]: s_k = 1+p mod p^2 for 0<k<n (failures) | [  ] | agrees |
| x.grp.pgroups.counting-subgroups.16 | (d) s_1 mod 4 for D4, Q8 | [ 1, 1 ] | agrees |
| x.grp.pgroups.counting-subgroups.17 | sweep: exactly one subgroup of order p^k for some 1<k<n => cyclic | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.counting-subgroups.18 | Frobenius sweep: groups of order <=60, every prime power q \| \|G\|: #subgroups of order q = 1 mod p (failures) | [  ] | agrees |
| grp.pgroups.counting-elements-of-order-p | groups of order <= 60 and primes p \| \|G\| failing #{x^p=e} = 0, #order p = -1, #subgroups of order p = 1 (mod p) | [  ] | agrees |

With `BIG := true`: x.counting-subgroups.02 up to order 200, x.counting-subgroups.12 (a) and .18 up to order 100, and the Kulakoff-type sweep of .16 (b) including orders 243 and 625: no counterexample.

### Discrepancies

None: no discrepancy found in 39 claims.

## 09-class-two-and-order-p-cubed.md

Checked: 35 claims in 28 units. Not CAS-checkable: 14 units (9 proofs, 3 prove exercises, 2 argument-structure exercises).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.pgroups.pair-d4-and-q8-commutators-and-squares | D8: [G'=Z, \|Z\|, G/Z id, class sizes, #pairs with [x,y]<>e, squares (collected), (xy)^2 = x^2 y^2 [y,x] for all] |  [ true, 2, [ 4, 2 ], [ 1, 1, 2, 2, 2 ], 24, [ [ true, 6 ], [ false, 2 ] ], true ] | agrees |
| grp.pgroups.pair-d4-and-q8-commutators-and-squares | Q8: [G'=Z, \|Z\|, G/Z id, class sizes, #pairs with [x,y]<>e, squares (collected), (xy)^2 = x^2 y^2 [y,x] for all] |  [ true, 2, [ 4, 2 ], [ 1, 1, 2, 2, 2 ], 24, [ [ true, 2 ], [ false, 6 ] ], true ] | agrees |
| grp.pgroups.class-two-identities | sweep: (all 4 parts, m=-3..5) on p-groups of class <= 2 with \|G\|<=64 or 81 | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.class-two-commutator-pairing | sweep: (3): class<=2 => [x,y]=e for all y iff x in Z (trivially true: checks G'<=Z groups have well-defined pairing on G/Z) | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.non-abelian-order-p-cubed-shape | sweep: Z=G'=Phi order p, G/Z elementary of order p^2, p+1 maximal (abelian, normal, contain Z), C(x)=<x>Z, k=p^2+p-1 | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.p-th-power-map-class-two | sweep: (2),(3): p odd, G'<=Z, exp(G')\|p => x->x^p homomorphism; for nonabelian p^3 the kernel has order p^2 or p^3 | counterexamples among the 128 swept p-groups: [  ] | agrees |
| grp.pgroups.central-quotient-of-order-p-squared | [G:Z], \|G'\|, every element of G' a commutator, noncentral class = xG': C2xD4, D4xC3, H3xC3 |  [ [ 4, 2, true, true ], [ 4, 2, true, true ], [ 9, 3, true, true ] ] | agrees |
| grp.pgroups.central-quotient-of-order-p-squared | sweep: groups of order <=60 (all, not only p-groups) with [G:Z]=p^2: failures of G/Z=CpxCp, \|G'\|=p, classes = xG' | [  ] | agrees |
| grp.pgroups.eg-commutator-pairing-in-d4-and-heisenberg | D4: [r^a s^b, r^c s^d] = r^(2(ad-bc)) | true | agrees |
| grp.pgroups.eg-commutator-pairing-in-d4-and-heisenberg | H_3, H_5: [(a,b,c),(a',b',c')] = (0,0,ab'-a'b) |  [ true, true ] | agrees |
| grp.pgroups.eg-heisenberg-27-classes-and-maximal-subgroups | class equation, k, #maximal, all maximal C3xC3 containing Z, class of (a,b,c) = {(a,b,t)} | [ [ 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3 ], 11, 4, true, true ] | agrees |
| grp.pgroups.eg-d8-commutators-not-central | [r,s], central?, \|Z(D8)\|, \|D8'\|, (sr)^2, s^2 r^2 [r,s] | [ true, false, 2, 4, true, true ] | agrees |
| grp.pgroups.eg-cubing-maps-of-order-27 | H3 all cubes trivial; C9:C3: image of cubing = Z?, #solutions of g^3=e, #elements of order 9 | [ true, true, 9, 18 ] | agrees |
| grp.pgroups.false-p-th-power-map-homomorphism | D4: s^2, (sr)^2, (s*sr)^2=r^2; Q8 (ij)^2 vs i^2 j^2 | [ true, true, true, [ true, true ] ] | agrees |
| grp.pgroups.false-elements-of-order-p-form-subgroup | groups of order 8 failing; least 3-group order with a failure; failing groups of order 81 |  [ [ [ 8, 3 ] ], 81, [ [ 81, 7 ], [ 81, 9 ] ], [ 81, 7 ] ] | agrees |
| grp.pgroups.false-elements-of-order-p-form-subgroup, grp.pgroups.false-p-th-power-map-without-central-commutators | / false-p-th-power-map-without-central-commutators: C3wrC3 [\|G'\|, G'<=Z, exp(G'), \|Z\|, exists t (top) and e in base of order 3 with (te) of order 9] | [ 9, false, 3, 3, true ] | agrees |
| grp.pgroups.false-commutator-multiplicative | D8: [ss, r] vs [s,r][s,r]; GAP-convention Comm(s,r)^2 | [ true, true, true ] | agrees |
| grp.pgroups.false-shape-determines-group | #elements of order 2 in D4, Q8; exponents of H_p and the other nonabelian p^3 (p=3,5) | [ 5, 1, [ 3, 9, 5, 25 ] ] | agrees |
| grp.pgroups.false-p-th-power-map-without-exponent-p | HZ9 [order, G'<=Z, order of [x,y], (xy)^3 = x^3 y^3?, (xy)^3 entries, x^3y^3 entries] |  [ 729, true, 9, false, [ [ 1, 3, 6 ], [ 0, 1, 3 ], [ 0, 0, 1 ] ], [ [ 1, 3, 0 ], [ 0, 1, 3 ], [ 0, 0, 1 ] ] ] | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.01 | Q8: #pairs with [x,y]=-1, Q8' order |  [ 24, 2 ] | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.03 | H5 (a)..(f) as [a,b,k] in x^a y^b c^k |  [ [ 0, 0, 1 ], [ 0, 0, 0 ], [ 1, 1, 4 ], [ 1, 3, 4 ], [ 0, 0, 0 ], [ 3, 2, 4 ] ] | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.04 | (a) nonabelian p^3 (p=2,3,5): every element of G' a commutator; (b) H3: cubes = {e}; (c) C2xD4 \|G'\|, \|Z\| |  [ true, true, 2, 4 ] | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.05 | (a) groups of order 8 where squaring is a hom; (b) all groups of order 27 cubing hom? |  [ [ [ 8, 1 ], [ 8, 2 ], [ 8, 5 ] ], true ] | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.07 | nonabelian p^3: #pairs with [g,h]=z^w for w=0 and w<>0 (all w): p=2, 3 ; formula p^5+p^4-p^3, p^5-p^3 |  [ [ 2, [ [ [ <identity> of ..., 40 ], [ f3, 24 ] ], [ [ <identity> of ..., 40 ], [ f3, 24 ] ] ], [ 40, 24 ] ], [ 3, [ [ [ <identity> of ..., 297 ], [ f3, 21... | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.08 | groups of order 16: [id, nonabelian, G'<=Z] | [ [ [ 16, 1 ], "C16", false, true ], [ [ 16, 2 ], "C4 x C4", false, true ], [ [ 16, 3 ], "(C4 x C2) : C2", true, true ], [ [ 16, 4 ], "C4 : C4", true, true ]... | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.09 | D4: solutions of x^2=e count, form a subgroup? | [ 6, false ] | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.12 | (b),(c) (D4xD4)/N: [order, \|G'\|, \|Z\|, [G:Z]] | [ 32, 2, 2, 16 ] | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.12 | sweep: \|G'\|=p => [G:Z] an even power of p (>=p^2) | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.16 | groups of order 16 with \|G'\|=\|Z\|=2 | [  ] | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.13 | nonabelian p^3, p=2,3,5: set of n mod p^2 (0<=n<p^2) with x->x^n a hom | [ [ [ 8, 3 ], [ 0, 1 ] ], [ [ 8, 4 ], [ 0, 1 ] ], [ [ 27, 3 ], [ 0, 1, 3, 4, 6, 7 ] ], [ [ 27, 4 ], [ 0, 1, 3, 4, 6, 7 ] ], [ [ 125, 3 ], [ 0, 1, 5, 6, 10, 1... | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.13 | D4: (s*sr)^3 = r^3 and s^3 (sr)^3 = r |  [ true, true ] | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.14 | G_{r,t} for (1,0),(3,0),(5,0),(7,0),(7,4): [order, structure, \|G'\|, G'<=Z, n in 0..7 with x->x^n hom] |  [ [ 16, "C8 x C2", 1, true, [ 0, 1, 2, 3, 4, 5, 6, 7 ] ], [ 16, "QD16", 4, false, [ 0, 1 ] ], [ 16, "C8 : C2", 2, true, [ 0, 1, 4, 5 ] ], [ 16, "D16", 4, fa... | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.14 | (c) M16: image and kernel of x->x^4 [\|image\|, image=G', #kernel] | [ 2, true, 8 ] | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.17 | sweep: (b): nonabelian p^3 has p^2 inner automorphisms | counterexamples among the 128 swept p-groups: [  ] | agrees |
| x.grp.pgroups.class-two-and-order-p-cubed.17 | (c) nonabelian p^3 (p=2,3): every automorphism acting trivially on G/Z is inner (failures) | [  ] | agrees |

With `BIG := true` the central-quotient sweep was run up to order 100: no counterexample.

### Discrepancies

None: no discrepancy found in 35 claims.

## 10-order-p-cubed.md

Checked: 92 claims in 36 units. Not CAS-checkable: 10 units (10 proofs).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.pgroups.pair-unitriangular-over-f3-and-f2 | (1,0,0)(0,1,0) over F3 | [ 1, 1, 1 ] | agrees |
| grp.pgroups.pair-unitriangular-over-f3-and-f2 | (0,1,0)(1,0,0) over F3 | [ 1, 1, 0 ] | agrees |
| grp.pgroups.pair-unitriangular-over-f3-and-f2 | H3 element orders | [ [ 1, 1 ], [ 3, 26 ] ] | agrees |
| grp.pgroups.pair-unitriangular-over-f3-and-f2 | H2 element orders | [ [ 1, 1 ], [ 2, 5 ], [ 4, 2 ] ] | agrees |
| grp.pgroups.pair-unitriangular-over-f3-and-f2 | H2 elements of order 4 (a,b,c) | [ [ 1, 1, 0 ], [ 1, 1, 1 ] ] | agrees |
| grp.pgroups.pair-unitriangular-over-f3-and-f2 | (1,1,0)^2 over F2 | [ 0, 0, 1 ] | agrees |
| grp.pgroups.pair-unitriangular-over-f3-and-f2 | v*u (v=(1,0,0),u=(1,1,0)) | [ 0, 1, 1 ] | agrees |
| grp.pgroups.pair-unitriangular-over-f3-and-f2 | (0,1,1)*v | [ 1, 1, 1 ] | agrees |
| grp.pgroups.pair-unitriangular-over-f3-and-f2 | v u v^-1 = u^-1 | true | agrees |
| grp.pgroups.pair-unitriangular-over-f3-and-f2 | IdGroup(H2) (D4=[8,3]) | [ 8, 3 ] | agrees |
| grp.pgroups.pair-unitriangular-over-f3-and-f2 | centre of H_p = {(0,0,c)}, p=2,3,5 | [ true, true, true ] | agrees |
| grp.pgroups.pair-unitriangular-over-f3-and-f2 | non-abelian order 8 with exponent 2 | [  ] | agrees |
| grp.pgroups.order-p-cubed-models | X^aY^bZ^c=(a,b,ab+c) for all a,b,c, p=3,5 | true | agrees |
| grp.pgroups.order-p-cubed-models | [X,Y] p=3 | [ 0, 0, 1 ] | agrees |
| grp.pgroups.order-p-cubed-models | XYX^-1 p=3 | [ 0, 1, 1 ] | agrees |
| grp.pgroups.order-p-cubed-models | (1+p)^p mod p^2, p=2,3,5,7 | [ 1, 1, 1, 1 ] | agrees |
| grp.pgroups.order-p-cubed-models | IdGroup(C_{p^2}x\|C_p) p=2,3,5 |  [ [ 8, 3 ], [ 27, 4 ], [ 125, 4 ] ] | agrees |
| grp.pgroups.order-p-cubed-models | IdGroup(H_p) p=2,3,5 | [ [ 8, 3 ], [ 27, 3 ], [ 125, 3 ] ] | agrees |
| grp.pgroups.order-p-cubed | NrSmallGroups(p^3) p=2,3,5,7,11 | [ 5, 5, 5, 5, 5 ] | agrees |
| grp.pgroups.order-p-cubed, grp.pgroups.abelian-order-p-cubed | abelian-order-p-cubed: abelian / non-abelian counts p=2,3,5,7 | [ [ 3, 2 ], [ 3, 2 ], [ 3, 2 ], [ 3, 2 ] ] | agrees |
| grp.pgroups.order-p-cubed, grp.pgroups.non-abelian-order-p-cubed-odd | non-abelian-order-p-cubed-odd: exponents of nonabelian p=3,5,7 (H_p, semidirect) | [ [ 3, 9 ], [ 5, 25 ], [ 7, 49 ] ] | agrees |
| grp.pgroups.order-p-cubed | D4, Q8 exponent and #involutions | [ 4, 5, 4, 1 ] | agrees |
| grp.pgroups.heisenberg-recognition | product rule p=2,3,5 | [ true, true, true ] | agrees |
| grp.pgroups.heisenberg-recognition | normal form unique p=2,3 | [ true, true ] | agrees |
| grp.pgroups.omega-of-order-p-cubed | p=3,5,7 [id, \|K\|, K subgroup, exp, Z<=K, Id K] |  [ [ [ 27, 3 ], 27, true, 3, true, [ 27, 3 ] ], [ [ 27, 4 ], 9, true, 9, true, [ 9, 2 ] ], [ [ 125, 3 ], 125, true, 5, true, [ 125, 3 ] ], [ [ 125, 4 ], 25, ... | agrees |
| grp.pgroups.omega-of-order-p-cubed | D4: #{g^2=e}, generate | [ 6, 8 ] | agrees |
| grp.pgroups.order-p-cubed-invariants | p=3 computed |  [ [ 27, 27, 2, 6, 1, 1 ], [ 9, 27, 8, 18, 4, 4 ], [ 3, 27, 26, 0, 13, 13 ], [ 3, 3, 26, 0, 13, 4 ], [ 9, 3, 8, 18, 4, 4 ] ] | agrees |
| grp.pgroups.order-p-cubed-invariants | p=3 equals table | true | agrees |
| grp.pgroups.order-p-cubed-invariants | p=5 computed |  [ [ 125, 125, 4, 20, 1, 1 ], [ 25, 125, 24, 100, 6, 6 ], [ 5, 125, 124, 0, 31, 31 ], [ 5, 5, 124, 0, 31, 6 ], [ 25, 5, 24, 100, 6, 6 ] ] | agrees |
| grp.pgroups.order-p-cubed-invariants | p=5 equals table | true | agrees |
| grp.pgroups.order-p-cubed-invariants | p=7 computed |  [ [ 343, 343, 6, 42, 1, 1 ], [ 49, 343, 48, 294, 8, 8 ], [ 7, 343, 342, 0, 57, 57 ], [ 7, 7, 342, 0, 57, 8 ], [ 49, 7, 48, 294, 8, 8 ] ] | agrees |
| grp.pgroups.order-p-cubed-invariants | p=7 equals table | true | agrees |
| grp.pgroups.order-p-cubed-invariants | C_{p^3} elements of order p^3, p=3,5 | [ 18, 100 ] | agrees |
| grp.pgroups.order-p-cubed-invariants, grp.pgroups.eg-groups-of-order-8 | p=2 / eg-groups-of-order-8 [ord2,ord4,ord8,sub2,sub4,exp,\|Z\|] | [ [ 1, 2, 4, 1, 1, 8, 8 ], [ 3, 4, 0, 3, 3, 4, 8 ], [ 7, 0, 0, 7, 7, 2, 8 ], [ 5, 2, 0, 5, 3, 4, 2 ], [ 1, 6, 0, 1, 3, 4, 2 ] ] | agrees |
| grp.pgroups.eg-groups-of-order-8 | order statistics pairwise distinct | true | agrees |
| grp.pgroups.eg-groups-of-order-27 | computed | [ [ 27, 27, 2, 6, 18, 1, 1, 1, 27 ], [ 9, 27, 8, 18, 0, 4, 4, 3, 27 ], [ 3, 27, 26, 0, 0, 13, 13, 0, 27 ], [ 3, 3, 26, 0, 0, 13, 4, 0, 11 ], [ 9, 3, 8, 18, 0... | agrees |
| grp.pgroups.eg-groups-of-order-27 | equals table | true | agrees |
| grp.pgroups.eg-groups-of-order-27 | models are the 5 SmallGroups | true | agrees |
| grp.pgroups.eg-groups-of-order-8 | models are the 5 SmallGroups | true | agrees |
| grp.pgroups.eg-recipes-coincide-at-p-equals-2 | IdGroup H2, C4x\|C2 | [ [ 8, 3 ], [ 8, 3 ] ] | agrees |
| grp.pgroups.eg-recipes-coincide-at-p-equals-2 | 1+p mod 4 at p=2 | 3 | agrees |
| grp.pgroups.false-heisenberg-exponent-p-for-all-p | Exponent(H_p) p=2,3,5,7 |  [ 4, 3, 5, 7 ] | agrees |
| grp.pgroups.false-order-statistics-determine-p-cubed | OrdStat equal pairs p=3,5,7 |  [ [ true, true ], [ true, true ], [ true, true ] ] | agrees |
| grp.pgroups.false-order-statistics-determine-p-cubed | M16 vs C8xC2 OrdStat equal | true | agrees |
| grp.pgroups.false-q8-is-split | subgroups of Q8 with a complement (orders) | [ 1, 8 ] | agrees |
| grp.pgroups.false-q8-is-split | subgroups of order 4 cyclic | [ true, true, true ] | agrees |
| grp.pgroups.false-odd-analogue-of-q8 | nonabelian p^3 with nontrivial normal complemented subgroup, p=3,5 | [ [ true, true ], [ true, true ] ] | agrees |
| grp.pgroups.false-odd-analogue-of-q8 | N={(0,b,c)} meets <X> trivially, p=3 | 1 | agrees |
| grp.pgroups.false-p-minus-1-modular-groups | 49 mod 9 | 4 | agrees |
| grp.pgroups.false-p-minus-1-modular-groups | IdGroup of G_k, p=3,5,7 |  [ [ [ 27, 4 ], [ 27, 4 ] ], [ [ 125, 4 ], [ 125, 4 ], [ 125, 4 ], [ 125, 4 ] ] , [ [ 343, 4 ], [ 343, 4 ], [ 343, 4 ], [ 343, 4 ], [ 343, 4 ], [ 343, 4 ] ] ] | agrees |
| grp.pgroups.false-omega-subgroup-beyond-order-p-cubed | \|<s,t>\|, IdGroup | [ 81, [ 81, 7 ] ] | agrees |
| grp.pgroups.false-omega-subgroup-beyond-order-p-cubed | IdGroup(C3 wr C3) | [ 81, 7 ] | agrees |
| grp.pgroups.false-omega-subgroup-beyond-order-p-cubed | lesson's st (t first) = GAP t*s, order | [ (1,4,7,2,5,8,3,6,9), 9, 9 ] | agrees |
| grp.pgroups.false-omega-subgroup-beyond-order-p-cubed | images of 1 under successive t*s |  [ 1, 4, 7, 2, 5, 8, 3, 6, 9, 1 ] | agrees |
| grp.pgroups.false-omega-subgroup-beyond-order-p-cubed | nilpotency class of C3 wr C3 | 3 | agrees |
| grp.pgroups.false-omega-subgroup-beyond-order-p-cubed | odd p-groups of order <81 where {g^p=e} not a subgroup | [  ] | agrees |
| grp.pgroups.false-omega-subgroup-beyond-order-p-cubed | groups of order 81 where {g^3=e} not a subgroup | [ [ 81, 7 ], [ 81, 9 ] ] | agrees |
| grp.pgroups.c-p-squared-by-c-p-recognition | [\|x\|, \|y\|, yxy^-1=x^(1+p), y not in <x>, normal form x^a y^b unique], p=2,3,5 |  [ [ 4, 2, true, true, true ], [ 9, 3, true, true, true ], [ 25, 5, true, true, true ] ] | agrees |
| x.grp.pgroups.order-p-cubed.01 | counts of orders 1,2,4,8 |  [ [ 1, 1, 2, 4 ], [ 1, 3, 4, 0 ], [ 1, 7, 0, 0 ], [ 1, 5, 2, 0 ], [ 1, 1, 6, 0 ] ] | agrees |
| x.grp.pgroups.order-p-cubed.02 | order 125 [exp,\|Z\|,o5,o25,o125,s5,s25,classes] |  [ [ 125, 125, 4, 20, 100, 1, 1, 125 ], [ 25, 125, 24, 100, 0, 6, 6, 125 ], [ 5, 125, 124, 0, 0, 31, 31, 125 ], [ 5, 5, 124, 0, 0, 31, 6, 29 ], [ 25, 5, 24, ... | agrees |
| x.grp.pgroups.order-p-cubed.02 | models are the 5 SmallGroups of 125 | true | agrees |
| x.grp.pgroups.order-p-cubed.03 | orders in H2 by (a,b,c) |  [ [ [ 0, 0, 0 ], 1 ], [ [ 0, 1, 0 ], 2 ], [ [ 0, 0, 1 ], 2 ], [ [ 0, 1, 1 ], 2 ], [ [ 1, 0, 0 ], 2 ], [ [ 1, 1, 0 ], 4 ], [ [ 1, 0, 1 ], 2 ], [ [ 1, 1, 1 ],... | agrees |
| x.grp.pgroups.order-p-cubed.04 | groups of order p^3 not a nontrivial semidirect product, p=2,3,5 | [ [ [ 8, 1 ], [ 8, 4 ] ], [ [ 27, 1 ] ], [ [ 125, 1 ] ] ] | agrees |
| x.grp.pgroups.order-p-cubed.04 | every group of order p^3 has abelian subgroup of index p, p=2,3,5,7 | [ true, true, true, true ] | agrees |
| x.grp.pgroups.order-p-cubed.05 | OrdStat C_{p^2}xC_p = semidirect, abelian?, p=3,5,7 |  [ [ true, false ], [ true, false ], [ true, false ] ] | agrees |
| x.grp.pgroups.order-p-cubed.06 | units of order p mod p^2 = {1+kp}, p=3,5,7 |  [ true, true, true ] | agrees |
| x.grp.pgroups.order-p-cubed.07 | \|A_p\|, IdGroup, Id(C_{p^2}x\|C_p), p=2,3,5 |  [ [ 8, [ 8, 3 ], [ 8, 3 ] ], [ 27, [ 27, 4 ], [ 27, 4 ] ], [ 125, [ 125, 4 ], [ 125, 4 ] ] ] | agrees |
| x.grp.pgroups.order-p-cubed.07 | \|Aff(Z/p^2)\|, p^3(p-1), Sylow id, p=2,3,5 |  [ [ 8, 8, [ 8, 3 ] ], [ 54, 54, [ 27, 4 ] ], [ 500, 500, [ 125, 4 ] ] ] | agrees |
| x.grp.pgroups.order-p-cubed.07 | Sylow of GL3(p) id vs H_p, p=2,3,5 |  [ [ [ 8, 3 ], [ 8, 3 ] ], [ [ 27, 3 ], [ 27, 3 ] ], [ [ 125, 3 ], [ 125, 3 ] ] ] | agrees |
| x.grp.pgroups.order-p-cubed.07 | \|GL3(p)\| = p^3(p^3-1)(p^2-1)(p-1), p=2,3,5 |  [ true, true, true ] | agrees |
| x.grp.pgroups.order-p-cubed.08 | D4: s, s*r involutions and their product has order 4 |  [ 2, 2, 4 ] | agrees |
| x.grp.pgroups.order-p-cubed.08 | Q8: {x^2=e} size | 2 | agrees |
| x.grp.pgroups.order-p-cubed.09 | #generators of C_{p^2} p=2,3,5 | [ 2, 6, 20 ] | agrees |
| x.grp.pgroups.order-p-cubed.09 | line I false: semidirect has elements of order p outside N=<x>, p=3,5 | [ 6, 20 ] | agrees |
| x.grp.pgroups.order-p-cubed.10 | [#sub p, #sub p^2] for H_p, semidirect p=3,5,7; D4; Q8 |  [ [ [ 13, 4, 4, 4 ], [ 31, 6, 6, 6 ], [ 57, 8, 8, 8 ] ], [ 5, 3 ], [ 1, 3 ] ] | agrees |
| x.grp.pgroups.order-p-cubed.11 | #sub of order p in such groups, p=2,3,5 |  [ [ [ [ 8, 2 ], 3 ], [ [ 8, 3 ], 5 ] ], [ [ [ 27, 2 ], 4 ], [ [ 27, 4 ], 4 ] ] , [ [ [ 125, 2 ], 6 ], [ [ 125, 4 ], 6 ] ] ] | agrees |
| x.grp.pgroups.order-p-cubed.12 | odd prime-power orders <= 27 with a same-statistics pair |  [ 27 ] | agrees |
| x.grp.pgroups.order-p-cubed.12 | pairs at 27 |  [ [ [ 27, 2 ], [ 27, 4 ] ], [ [ 27, 3 ], [ 27, 5 ] ] ] | agrees |
| x.grp.pgroups.order-p-cubed.13 | \|Aut\| C_{p^3}, C_{p^2}xC_p, C_p^3 vs formulas, p=2,3,5 |  [ [ [ 4, 4 ], [ 8, 8 ], [ 168, 168 ] ], [ [ 18, 18 ], [ 108, 108 ], [ 11232, 11232 ] ], [ [ 100, 100 ], [ 2000, 2000 ], [ 1488000, 1488000 ] ] ] | agrees |
| x.grp.pgroups.order-p-cubed.13 | Aut(C4xC2) id (D4=[8,3]) | [ 8, 3 ] | agrees |
| x.grp.pgroups.order-p-cubed.14 | X(0,b,c)X^-1 for p=3 (b,c)-> |  [ [ [ 0, 0 ], [ 0, 0, 0 ] ], [ [ 0, 1 ], [ 0, 0, 1 ] ], [ [ 0, 2 ], [ 0, 0, 2 ] ], [ [ 1, 0 ], [ 0, 1, 1 ] ], [ [ 1, 1 ], [ 0, 1, 2 ] ], [ [ 1, 2 ], [ 0, 1,... | agrees |
| x.grp.pgroups.order-p-cubed.14 | N iso C_p x C_p, p=2,3 | [ [ 4, 2 ], [ 9, 2 ] ] | agrees |
| x.grp.pgroups.order-p-cubed.15 | 1+r for p=2 mod 4; sum mod p^2 p=3,5,7 | [ 0, [ 3, 5, 7 ] ] | agrees |
| x.grp.pgroups.order-p-cubed.16 | p=3,5: \|<order-p elements>\| in the 5 models |  [ [ 3, 9, 27, 27, 9 ], [ 5, 25, 125, 125, 25 ] ] | agrees |
| x.grp.pgroups.order-p-cubed.16 | p=2 | [ 2, 4, 8, 8, 2 ] | agrees |
| x.grp.pgroups.order-p-cubed.16 | all proper subgroups abelian, p^3, p=2,3,5 |  [ true, true, true ] | agrees |
| x.grp.pgroups.order-p-cubed.16 | groups of order p^3 generated by two elements of order p, p=2,3,5 | [ [ [ 8, 3 ] ], [ [ 27, 3 ] ], [ [ 125, 3 ] ] ] | agrees |
| x.grp.pgroups.order-p-cubed.16 | M16 three subgroups of order 8 abelian; C_pxH_p has nonabelian proper subgroup | [ [ true, true, true ], [ 16, 6 ] ] | agrees |
| x.grp.pgroups.order-p-cubed.17 | \|Aut(H_p)\| vs p^2(p^2-1)(p^2-p), p=2,3,5 |  [ [ 8, 24 ], [ 432, 432 ], [ 12000, 12000 ] ] | agrees |
| x.grp.pgroups.order-p-cubed.17 | non-commuting ordered pairs in H_p, p=2,3 | [ 24, 432 ] | agrees |
| x.grp.pgroups.order-p-cubed.17 | D4: pairs (u,v) both of order 2 with uv of order 4 | 8 | agrees |
| x.grp.pgroups.order-p-cubed.18 | b^2 for b outside <a> in D4, Q8 | [ [ 1 ], [ 3 ] ] | agrees |

### Discrepancies

None: no discrepancy found in 92 claims.
