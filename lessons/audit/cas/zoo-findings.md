# zoo: findings

Cluster: `lessons/groups/zoo/`, lessons 01 to 14 (655 units). The GAP code is `zoo.g` in this directory. Run it with `timeout 900 gap -q zoo.g < /dev/null`. The last full run took 4 min 12 s wall time and 2 min 20 s CPU time on a shared machine, and exited with code 0. While GAP reads the file it prints three "Unbound global variable" syntax warnings for the loop variable `n` inside a function in one lesson 08 line; `n` is bound by the loop before the line runs, so they do no harm.

**Summary.** No discrepancy was found in any of the fourteen lessons: no discrepancy found in 751 claims, over 440 units. No `checks/*.py` script disagrees with its lesson on any value compared.

| Lesson | Claims | Units with a computed value | Units not CAS-checkable | Discrepancies |
|---|---|---|---|---|
| 01-cyclic-groups-and-integers.md | 67 | 28 | 21 | 0 |
| 02-klein-four-and-elementary-abelian.md | 50 | 34 | 16 | 0 |
| 03-symmetric-group-s3.md | 49 | 31 | 15 | 0 |
| 04-dihedral-groups.md | 62 | 34 | 11 | 0 |
| 05-dihedral-subgroups-and-centre.md | 56 | 33 | 11 | 0 |
| 06-dihedral-group-of-order-8.md | 51 | 30 | 13 | 0 |
| 07-quaternion-group.md | 48 | 29 | 12 | 0 |
| 08-dicyclic-groups.md | 51 | 33 | 12 | 0 |
| 09-alternating-group-a4.md | 72 | 35 | 14 | 0 |
| 10-symmetric-group-s4.md | 57 | 31 | 10 | 0 |
| 11-a5-and-s5.md | 60 | 35 | 12 | 0 |
| 12-small-nonabelian-semidirect-products.md | 55 | 34 | 9 | 0 |
| 13-matrix-groups-over-small-fields.md | 54 | 38 | 15 | 0 |
| 14-rationals-and-pruefer-groups.md | 19 | 15 | 44 | 0 |
| **Total** | **751** | **440** | **215** | **0** |

**How to read the counts.**

- *Claims* is the number of check lines GAP prints for the lesson (`unit id | what is computed | value`). Each line was compared by hand with the lesson text. Many lines carry several values, and many are sweeps over a range of $n$, so this is a lower bound on the values compared.
- *Units with a computed value* counts the units that have at least one such line.
- *Not CAS-checkable* counts every other unit, including the few that were not taken: definitions; all proofs (their concrete numbers are usually printed under the theorem they prove); `prove` exercises; units about infinite groups ($\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{Q}/\mathbb{Z}$, the circle, plane isometries); purely logical `order-lines` and `fill-step` exercises. Each lesson section names the non-proof units in this column and why.
- In the tables, `grp.zoo.` is dropped from unit ids and `x.grp.zoo.<lesson-slug>.n` is written `Ex n`. The Claim column is the label GAP prints, which says what was computed; the lesson text it was compared against is the unit of that row. Long values are cut with "...", and the full values are in the output of `zoo.g`.

**Conventions, as in `README.md`.**

- The lesson's $D_n$ (order $2n$) is GAP's `DihedralGroup(2*n)`; $\mathrm{Dic}_n$ (order $4n$) is `QuaternionGroup(4*n)` or the presentation $\langle a, b \mid a^{2n}, b^2 a^{-n}, b^{-1} a b a \rangle$.
- Permutations compose right to left in the lessons: the lesson's product $\sigma\tau$ is GAP's `tau*sigma`, computed by the helper `RL([sigma, tau])`. The lesson's $g x g^{-1}$ for permutations is GAP's `x^g`; the lesson commutator $x y x^{-1} y^{-1}$ is `RL([x, y, x^-1, y^-1])`.
- Matrix groups, pc groups and finitely presented groups use GAP's product directly. Matrices act on column vectors in lesson 13; where GAP's action is on row vectors (`OnLines`), the induced permutation representation was compared with this in mind.
- Cycle types are compared as sorted lists (`CT`), since GAP's `CycleLengths` does not sort.

**Sweeps.** A sweep over `AllSmallGroups` or over a range of $n$ is evidence for a general statement, not a proof of it. Each sweep's range is fixed in its line of `zoo.g`, and is printed in its label where it fits. The ranges are:

- order-by-order sweeps of `AllSmallGroups`: Dedekind-type statement (every subgroup normal, tested through cyclic subgroups) to order 64; exponent 2 implies abelian to 64; "a normal subgroup of the smallest prime order is central" to 60; "an index-2 subgroup contains all squares" to 48; the converse sweep of lesson 01 to 60; the 2-group sweep of lesson 07 to 32 (and $p$-groups of odd orders up to 243, abelian 2-groups up to 128); the sweep of lesson 08 (a cyclic subgroup of odd order and index 2 with an inverting element outside gives a dihedral group) to 60; $|a| = 2n$, $|b| = 4$ in a group of order $4n$ forces $b^2 = a^n$ to 48; smallest counterexamples in lessons 09 and 10 to 24 and 48; the statements on pairs of involutions and the dihedral presentation in lesson 04 to 60, 48 and 40; "a group of even order has an odd number of involutions" over even orders to 100; the smallest odd order of a non-abelian group in lesson 12 to 75; the regular-representation sign rule of lesson 03 to 30; the quotient and normality-chain statements of lessons 01 and 07 over all groups of order less than 8;
- families: $C_n$ for $n \le 40$ (subgroups, quotients, generators), $U_n$ cyclicity to $n \le 1000$; $D_n$ to $n \le 24$ or 30 (subgroup and normal-subgroup counts, centre, conjugacy of subgroups); $\mathrm{Dic}_n$ to $n \le 16$ (orders, subgroups, normal subgroups) and $|\mathrm{Aut}(\mathrm{Dic}_n)|$ to $n \le 12$; $C_p^n$ with $p^n \le 243$ (Gaussian binomials); $SL_2(\mathbb{F}_p)$ for odd primes $p \le 31$.

**Script disagreements.** The 14 `checks/*.py` scripts were read only after the claims had been taken. What was done:

- All 14 scripts run and exit 0.
- Every unit whose marker lists `script` and that has a computed value here also appears, as passing, in its script's output.
- Literal expected values in the scripts were spot-checked against the GAP output for these units: the 156 subgroups and 19 conjugacy classes of subgroups of $S_5$ (lesson 11); the 55 subgroups of $GL_2(\mathbb{F}_3)$ (lesson 13); the element-order profiles of the groups of order 16 built from $C_8 \rtimes C_2$ (lesson 12); lesson 01 Exercise 7 including its case $n = 1$. The scripts hold about 3000 assertion lines in all; they were not compared one by one.
- Some scripts report that they check instances only (the Heisenberg groups for $p = 2, 3, 5$; lesson 12 Exercise 15 for $p \le 13$) or arithmetic only (lesson 12 Exercise 5). The lessons do not claim the scripts do more.
- Script-marked units with no GAP line here, other than proofs: `grp.zoo.z`, `z-subgroups`, `z-automorphisms`, `false-no-group-is-isomorphic-to-a-proper-subgroup` and Exercise 14 of lesson 01 (all about $\mathbb{Z}$); Exercise 3 of lesson 03 (prove); Exercise 8 of lesson 07 (order-lines); the definitions `dic3` and `gl2-f3`. Script-marked proofs were not taken; their numbers are printed under the theorems they prove.
- No disagreement between a script and its lesson was found.

**Vacuity.** For four sweeps whose hypothesis is a filter, the number of instances that pass the filter was counted, to make sure the sweep is not empty: the inverting-element sweep of lesson 08 (183 elements $x$ with an inverting element outside $\langle x \rangle$, orders up to 60); lesson 08 Exercise 6 (55 groups of order $4n \le 48$ with elements of orders $2n$ and $4$); the central-subgroup sweep of lesson 12 (300 normal subgroups of the smallest prime order in non-abelian groups of order up to 60); the index-2 sweep of lesson 09 (825 subgroups of index 2, orders up to 48).

**Not checked, with reasons.**

- No computation was dropped because it did not finish in the final file. To keep the run under 10 minutes, the sweeps listed above were cut from wider ranges tried earlier (for example the central-subgroup sweep from 100 to 60). One early version of a helper for the scalar matrices in lesson 13 enumerated all of $GL_4(\mathbb{F}_3)$ and did not finish; it was replaced by a construction from the units of the field, so nothing was lost.
- Units about infinite groups are counted under "not CAS-checkable"; lesson 14 is mostly of this kind.

## 01-cyclic-groups-and-integers.md

Checked: 67 claims in 28 units. Not CAS-checkable: 21 units (1 definition, 1 exercise/order-lines, 2 exercise/prove, 1 exercise/true-false, 1 false-statement, 13 proof, 2 theorem).

Not taken, with reasons: the definition of $\mathbb{Z}$; the theorems `z-subgroups` and `z-automorphisms` and the false statement `false-no-group-is-isomorphic-to-a-proper-subgroup` (witness $\mathbb{Z} \cong 2\mathbb{Z}$), all about the infinite group $\mathbb{Z}$; Exercise 14 ($\mathbb{Z} \times \mathbb{Z}$ is not cyclic, infinite); Exercise 6 (order-lines about subgroups of $\mathbb{Z}$, purely logical); Exercises 10 and 12 (prove); all proofs.

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-subgroups-of-z12-and-z | `subgroups of Z/12: number, orders` | `[ 6, [ 1, 2, 3, 4, 6, 12 ] ]` | agrees |
| pair-subgroups-of-z12-and-z | `<k> for k=0..11 as sets of exponents` | `[ [ 0 ], [ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11 ], [ 0, 2, 4, 6, 8, 10 ], [ 0, 3, 6, 9 ], [ 0, 4, 8 ], [ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11 ], [ 0, 6 ], [ 0, 1, 2, 3...` | agrees |
| pair-subgroups-of-z12-and-z | `order of <k>, k=0..11` | `[ 1, 12, 6, 4, 3, 12, 2, 12, 3, 4, 6, 12 ]` | agrees |
| pair-subgroups-of-z12-and-z | `{0,6}<{0,3,6,9}, {0,6}<{0,2,..,10}, {0,3,6,9} not< {0,2,..}` | `[ true, true, false ]` | agrees |
| pair-subgroups-of-z12-and-z | `gcd(4,6), gcd(9,12), lcm(4,6)` | `[ 2, 3, 12 ]` | agrees |
| pair-subgroups-of-z12-and-z | `inclusion = divisibility of orders in Z/12` | `true` | agrees |
| cn | `n<=40: order of k = n/gcd(k,n) (in C_n)` | `true` | agrees |
| cn | `n<=40: one subgroup of each order d\|n, nr subgroups = nr divisors` | `true` | agrees |
| cn | `n<=40: \|Aut(C_n)\| = phi(n)` | `true` | agrees |
| cn-generators | `sum phi(d), d\|n = n for n<=500` | `true` | agrees |
| cn-generators | `n<=40: elements of order d = phi(d)` | `true` | agrees |
| order-two-forced | `NumberSmallGroups(2), (3)` | `[ 1, 1 ]` | agrees |
| cn-automorphisms | `n=1: U_n, Aut, generators of U_n` | `[ [ 0 ], "1", [ ] ]` | agrees |
| cn-automorphisms | `n=2: U_n, Aut, generators of U_n` | `[ [ 1 ], "1", [ 1 ] ]` | agrees |
| cn-automorphisms | `n=3: U_n, Aut, generators of U_n` | `[ [ 1, 2 ], "C2", [ 2 ] ]` | agrees |
| cn-automorphisms | `n=4: U_n, Aut, generators of U_n` | `[ [ 1, 3 ], "C2", [ 3 ] ]` | agrees |
| cn-automorphisms | `n=5: U_n, Aut, generators of U_n` | `[ [ 1, 2, 3, 4 ], "C4", [ 2, 3 ] ]` | agrees |
| cn-automorphisms | `n=6: U_n, Aut, generators of U_n` | `[ [ 1, 5 ], "C2", [ 5 ] ]` | agrees |
| cn-automorphisms | `n=7: U_n, Aut, generators of U_n` | `[ [ 1, 2, 3, 4, 5, 6 ], "C6", [ 3, 5 ] ]` | agrees |
| cn-automorphisms | `n=8: U_n, Aut, generators of U_n` | `[ [ 1, 3, 5, 7 ], "C2 x C2", [ ] ]` | agrees |
| cn-automorphisms | `n=9: U_n, Aut, generators of U_n` | `[ [ 1, 2, 4, 5, 7, 8 ], "C6", [ 2, 5 ] ]` | agrees |
| cn-automorphisms | `n=10: U_n, Aut, generators of U_n` | `[ [ 1, 3, 7, 9 ], "C4", [ 3, 7 ] ]` | agrees |
| cn-automorphisms | `n=11: U_n, Aut, generators of U_n` | `[ [ 1, 2, 3, 4, 5, 6, 7, 8, 9, 10 ], "C10", [ 2, 6, 7, 8 ] ]` | agrees |
| cn-automorphisms | `n=12: U_n, Aut, generators of U_n` | `[ [ 1, 5, 7, 11 ], "C2 x C2", [ ] ]` | agrees |
| cn-automorphisms | `2 mod 5, 3 mod 7, 2 mod 9, 3 mod 10, 2 mod 11 orders` | `[ 4, 6, 6, 4, 10 ]` | agrees |
| eg-groups-of-order-two | `(-1)^2, (1,2)^2, 2*2 mod 3` | `[ 1, (), 1 ]` | agrees |
| eg-z6 | `orders of 0..5 in Z/6` | `[ 1, 6, 3, 2, 3, 6 ]` | agrees |
| eg-z6 | `subgroups of C6 by order, Aut(C6)` | `[ [ 1, 2, 3, 6 ], "C2" ]` | agrees |
| eg-z6 | `cosets of {0,3}` | `[ [ 0, 3 ], [ 1, 4 ], [ 2, 5 ] ]` | agrees |
| eg-roots-of-unity | `exponents k of primitive 12th roots E(12)^k` | `[ 1, 5, 7, 11 ]` | agrees |
| false-isomorphic-quotients-give-isomorphic-subgroups | `orders of a,b; \|H\|,\|K\|; H, K; \|G/H\|,\|G/K\|` | `[ 4, 2, 4, 4, "C4", "C2 x C2", 2, 2 ]` | agrees |
| false-isomorphic-quotients-give-isomorphic-subgroups | `sweep \|G\|<8: normal H,K, G/H~G/K => H~K` | `true` | agrees |
| false-isomorphic-quotients-give-isomorphic-subgroups | `order 8: a witness exists in SmallGroup(8,2)=C4xC2` | `[ 8, 2 ]` | agrees |
| false-isomorphic-subgroups-give-isomorphic-quotients | `\|H\|,\|K\|, G/H, G/K` | `[ 2, 2, "C2 x C2", "C4" ]` | agrees |
| false-isomorphic-subgroups-give-isomorphic-quotients | `sweep \|G\|<8: normal H~K => G/H~G/K` | `true` | agrees |
| false-aut-of-cyclic-is-cyclic | `U_8, squares mod 8, Aut(C8)` | `[ [ 1, 3, 5, 7 ], [ 1, 1, 1, 1 ], "C2 x C2" ]` | agrees |
| false-aut-of-cyclic-is-cyclic | `n<=13 with Aut(C_n) not cyclic` | `[ 8, 12 ]` | agrees |
| false-aut-of-cyclic-is-cyclic | `n<=7: Aut cyclic` | `true` | agrees |
| false-residues-form-a-group-under-multiplication | `2*2 mod 4; n<=30 where {1..n-1} closed with inverses mod n` | `[ 0, [ 2, 3, 5, 7, 11, 13, 17, 19, 23, 29 ] ]` | agrees |
| false-abelian-one-subgroup-per-divisor | `subgroups of order 2 in C2xC2` | `3` | agrees |
| false-abelian-one-subgroup-per-divisor | `groups of order <4 all cyclic` | `true` | agrees |
| false-abelian-one-subgroup-per-divisor | `converse sweep \|G\|<=60: at most one subgroup of each order => cyclic` | `true` | agrees |
| Ex 01 | `(a) ord 12, <12>; (b) ord 10; (c) generators; (d) order 6` | `[ 3, [ 0, 6, 12 ], 9, [ 1, 5, 7, 11, 13, 17 ], [ 3, 15 ], 6 ]` | agrees |
| Ex 02 | `n<=30: self-inverse elements = {0} or {0,n/2}` | `true` | agrees |
| Ex 03 | `NumberSmallGroups(3)` | `1` | agrees |
| Ex 04 | `C4xC6 cyclic?, exponent, max element order` | `[ false, 12, 12 ]` | agrees |
| Ex 05 | `odd n<=15 with U_n not cyclic` | `[ 15 ]` | agrees |
| Ex 05 | `U_15, its elements of order 2` | `[ [ 1, 2, 4, 7, 8, 11, 13, 14 ], [ 4, 11, 14 ] ]` | agrees |
| Ex 05 | `phi(3,5,7,9,11,13)` | `[ 2, 4, 6, 6, 10, 12 ]` | agrees |
| Ex 05 | `OrderMod 2 mod 3,5,9,11,13; 3 mod 7` | `[ [ 2, 4, 6, 10, 12 ], 6 ]` | agrees |
| Ex 05 | `powers of 2 mod 13` | `[ 2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7, 1 ]` | agrees |
| Ex 07 | `n=3,m=2: psi(2+2), psi(2)+psi(2)` | `[ 1, 0 ]` | agrees |
| Ex 07 | `n=1: every r_m is a hom (lesson's parenthesis), m<=20` | `true` | agrees |
| Ex 07 | `2<=n<=20, m<=20: r_m is a hom Z/n->Z/m iff m\|n` | `true` | agrees |
| Ex 08 | `m,n<=30 coprime: (1,1) has order mn` | `true` | agrees |
| Ex 09 | `n,d<=30: #{x in Z/n: dx=0} = gcd(d,n)` | `true` | agrees |
| Ex 11 | `homs Z/12->Z/18: images of 1` | `[ 0, 3, 6, 9, 12, 15 ]` | agrees |
| Ex 11 | `GAP count of homs C12->C18` | `6` | agrees |
| Ex 11 | `m,n<=15: #homs = gcd(m,n)` | `true` | agrees |
| Ex 13 | `(a) n<=20 with Aut(C_n) not cyclic` | `[ 8, 12, 15, 16, 20 ]` | agrees |
| Ex 13 | `(b) U_21 cyclic?` | `false` | agrees |
| Ex 13 | `(b) conjecture (1,2,4,p^k,2p^k) agrees with U_n cyclic for n<=1000` | `true` | agrees |
| Ex 15 | `C_n, n<=60: G/H~G/K => H~K and H~K => G/H~G/K` | `true` | agrees |
| Ex 16 | `isomorphisms C4->mu4: generators of mu4 = E(4)^k with k` | `[ 1, 3 ]` | agrees |
| zn-is-a-group | `n=1..30: (Z/n, r_n(a+b)) associative, identity 0, inverse of k is n-k (k>=1), generated by 1 of order n` | `true` | agrees |
| cn-quotients | `n=1..40, d\|n: C_n/H_d cyclic of order n/d, generated by the image of a generator` | `true` | agrees |
| cn-subgroup-lattice | `n=1..40: H_d = <n/d> has order d; #subgroups = tau(n); H_d in H_d' iff d\|d'; H_d = {x : dx = 0}` | `true` | agrees |

### Discrepancies

None.

## 02-klein-four-and-elementary-abelian.md

Checked: 50 claims in 34 units. Not CAS-checkable: 16 units (1 definition, 1 exercise/fill-step, 1 exercise/order-lines, 13 proof).

Not taken, with reasons: the definition of an elementary abelian group; Exercise 7 (order-lines for "a group is not a union of two proper subgroups", purely logical) and Exercise 8 (fill-step: an induction on repeated sums, no computation); all proofs.

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-rectangle-and-units-mod-8 | `h*v = t, v*h = t, h^2, t^2 = I` | `[ true, true, true, true ]` | agrees |
| pair-rectangle-and-units-mod-8 | `rectangle group` | `C2 x C2` | agrees |
| pair-rectangle-and-units-mod-8 | `table of U_8 rows 3,5,7` | `[ [ 3, 1, 7, 5 ], [ 5, 7, 1, 3 ], [ 7, 5, 3, 1 ] ]` | agrees |
| pair-rectangle-and-units-mod-8 | `isomorphisms V4 -> V4 (matchings of h,v,t)` | `6` | agrees |
| v4 | `order stats, centre, #classes, #subgroups, #normal, Aut` | `[ [ [ 1, 1 ], [ 2, 3 ] ], 4, 4, 5, 5, "S3" ]` | agrees |
| v4 | `D_2 = DihedralGroup(4) ~ V4` | `true` | agrees |
| v4-realisations | `K, U_8, U_12 (as unit groups), rectangle` | `[ [ 4, 2 ], [ 4, 2 ], [ 4, 2 ], [ 4, 2 ], [ 4, 2 ] ]` | agrees |
| v4-characterisation | `groups of order 4` | `[ "C4", "C2 x C2" ]` | agrees |
| v4-subgroup-lattice | `subgroup orders; all normal; quotients by order-2` | `[ [ 1, 2, 2, 2, 4 ], true, [ "C2", "C2", "C2" ] ]` | agrees |
| v4-subgroup-lattice | `union of the three order-2 subgroups = V4` | `4` | agrees |
| v4-automorphisms | `Aut(V4) action on the 3 involutions` | `S3` | agrees |
| v4-automorphisms | `\|GL(2,2)\|` | `6` | agrees |
| elementary-abelian-subgroup-count | `C_p^n, p^n<=243: subgroups of order p^k = Gaussian binomial` | `true` | agrees |
| elementary-abelian-automorphisms | `\|Aut(C_p^n)\| = product formula, small cases` | `[ [ 6, 6 ], [ 168, 168 ], [ 20160, 20160 ], [ 48, 48 ], [ 11232, 11232 ], [ 480, 480 ] ]` | agrees |
| binary-words-hamming-weight | `n<=6: wt(u+v)=wt u+wt v-2wt(u^v), triangle inequality` | `true` | agrees |
| eg-binary-words-errors | `u xor v, positions, wt u, wt v, u and v, wt(u and v)` | `[ [ 0, 1, 1, 0, 0, 1, 0 ], [ 2, 3, 6 ], 4, 5, [ 1, 0, 0, 1, 0, 0, 1 ], 3 ]` | agrees |
| eg-subgroups-of-c2-cubed | `subgroups by order, total` | `[ [ [ 1, 1 ], [ 2, 7 ], [ 4, 7 ], [ 8, 1 ] ], 16 ]` | agrees |
| eg-subgroups-of-c2-cubed | `each order-4 contains 3 of order 2; each order-2 lies in 3 of order 4` | `[ [ 3 ], [ 3 ] ]` | agrees |
| eg-v4-normal-in-s4 | `K normal in S4, in A4; <(12)(34)> normal in S4; (2 3) conjugate of (12)(34)` | `[ true, true, false, (1,3)(2,4) ]` | agrees |
| false-abelian-group-has-abelian-automorphism-group | `Aut(V4) abelian?` | `false` | agrees |
| false-all-proper-subgroups-cyclic-means-cyclic | `proper subgroups of V4 cyclic; V4 cyclic` | `[ true, false ]` | agrees |
| false-subgroups-of-abelian-groups-are-characteristic | `characteristic subgroups of V4 (orders)` | `[ 1, 4 ]` | agrees |
| false-exponent-p-implies-abelian | `p=2: \|UT3(F_p)\|, exponent, abelian?, xy = I+E12+E23+E13, yx = I+E12+E23` | `[ 8, 4, false, true, true ]` | agrees |
| false-exponent-p-implies-abelian | `p=3: \|UT3(F_p)\|, exponent, abelian?, xy = I+E12+E23+E13, yx = I+E12+E23` | `[ 27, 3, false, true, true ]` | agrees |
| false-exponent-p-implies-abelian | `p=5: \|UT3(F_p)\|, exponent, abelian?, xy = I+E12+E23+E13, yx = I+E12+E23` | `[ 125, 5, false, true, true ]` | agrees |
| false-exponent-p-implies-abelian | `p=7: \|UT3(F_p)\|, exponent, abelian?, xy = I+E12+E23+E13, yx = I+E12+E23` | `[ 343, 7, false, true, true ]` | agrees |
| false-exponent-p-implies-abelian | `p=2: (I+E12+E23)^2 = I+E13` | `true` | agrees |
| false-no-group-is-a-union-of-proper-subgroups | `V4 = union of its order-2 subgroups` | `true` | agrees |
| false-hamming-weight-is-a-homomorphism | `wt(1 xor 1), wt 1 + wt 1` | `[ 0, 2 ]` | agrees |
| Ex 01 | `(a) U5 (b) U10 (c) U12 (d) <i> (e) rotations of square (f) rhombus` | `[ "C4", "C4", "C2 x C2", 4, "C4", "C2 x C2" ]` | agrees |
| Ex 02 | `p=2,3,5,7: subgroup counts by order in C_p x C_p` | `[ [ [ 1, 1 ], [ 2, 3 ], [ 4, 1 ] ], [ [ 1, 1 ], [ 3, 4 ], [ 9, 1 ] ], [ [ 1, 1 ], [ 5, 6 ], [ 25, 1 ] ], [ [ 1, 1 ], [ 7, 8 ], [ 49, 1 ] ] ]` | agrees |
| Ex 02 | `p=3 order-3 subgroups = lines spanned by (1,0),(1,1),(1,2),(0,1)` | `true` | agrees |
| Ex 03 | `V4 Hasse: maximal subgroups of each order-2 subgroup is {e}; maximal subgroups of V4 are the three` | `[ [ 2, 2, 2 ] ]` | agrees |
| Ex 04 | `(a) all order 4 abelian (b) C2^3 has C4 (c) C2xC4 elem ab (d) quotients of V4 elem ab` | `[ true, false, false, true ]` | agrees |
| Ex 05 | `D4, Q8, C8: union of three proper subgroups?` | `[ true, true, false ]` | agrees |
| Ex 05 | `order 8 groups that are such a union` | `[ [ "C8", false ], [ "C4 x C2", true ], [ "D8", true ], [ "Q8", true ], [ "C2 x C2 x C2", true ] ]` | agrees |
| Ex 05 | `D4 = <r> u {e,r2,s,r2s} u {e,r2,rs,r3s}, each a subgroup` | `[ 8, true, true ]` | agrees |
| Ex 06 | `subgroups of order 4 in C2^3` | `7` | agrees |
| Ex 09 | `\|Aut\| C3xC3, C2^3, C5xC5` | `[ 48, 168, 480 ]` | agrees |
| Ex 10 | `V4 subgroups in C2xC4, C2^3, C4xC4` | `[ 1, 7, 1 ]` | agrees |
| Ex 11 | `n<=10 where weight = 0 mod 4 words form a subgroup` | `[ 1, 2, 3, 4 ]` | agrees |
| Ex 12 | `sweep \|G\|<=64: exponent 2 => elementary abelian 2-group` | `true` | agrees |
| Ex 13 | `V4 subgroups of S4: number, normal ones, {e,(12),(34),(12)(34)} among them and not normal` | `[ 4, 1, true, false ]` | agrees |
| Ex 14 | `normal subgroups of S4 of order 4; S4/K` | `[ 1, "S3" ]` | agrees |
| Ex 15 | `C_p^n small: #index-p = #order-p = (p^n-1)/(p-1)` | `[ [ 7, 7, 7 ], [ 15, 15, 15 ], [ 4, 4, 4 ], [ 13, 13, 13 ], [ 6, 6, 6 ] ]` | agrees |
| Ex 16 | `(a) n=0..5: subgroups of C2^n by order, s_n` | `[ [ [ 1 ], 1 ], [ [ 1, 1 ], 2 ], [ [ 1, 3, 1 ], 5 ], [ [ 1, 7, 7, 1 ], 16 ], [ [ 1, 15, 35, 15, 1 ], 67 ], [ [ 1, 31, 155, 155, 31, 1 ], 374 ] ]` | agrees |
| Ex 16 | `(a) GAP count for n=4,5` | `[ [ [ 1, 1 ], [ 2, 15 ], [ 4, 35 ], [ 8, 15 ], [ 16, 1 ] ], 374 ]` | agrees |
| Ex 16 | `(b) Pascal rule and recurrence s_{n+1}=2s_n+(p^n-1)s_{n-1}, p in {2,3,5,7}, n<=8` | `true` | agrees |
| elementary-abelian-subgroups-are-subspaces | `C_p^n, (p,n) in (2,1..4),(3,1..3),(5,1..2): every subgroup closed under scalar mult (x -> x^m); subgroup orders p^k` | `true` | agrees |
| eg-subsets-under-symmetric-difference | `n=0..5: subsets closed under symmetric difference, each self-inverse, associative, \|A+B\| = \|A\|+\|B\|-2\|A cap B\|` | `[ true, true, true, true, true, true ]` | agrees |

### Discrepancies

None.

## 03-symmetric-group-s3.md

Checked: 49 claims in 31 units. Not CAS-checkable: 15 units (2 exercise/prove, 13 proof).

Not taken: Exercises 1 and 3 (prove) and all proofs.

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-triangle-and-binary-plane | `matrices -> permutations (claim (123),(132),(23),(13),(12))` | `[ (1,2,3), (1,3,2), (2,3), (1,3), (1,2) ]` | agrees |
| pair-triangle-and-binary-plane | `sigma1 sigma2 = (23)(13) (claim (1,2,3))` | `(1,2,3)` | agrees |
| pair-triangle-and-binary-plane | `Q*R = [[0,1],[1,1]]` | `true` | agrees |
| pair-triangle-and-binary-plane | `triangle: rotation by 1/3 turn on corners at angles 90,210,330` | `(1,2,3)` | agrees |
| pair-triangle-and-binary-plane | `\|GL(2,2)\|, number of det-1 matrices over F2` | `[ 6, 6 ]` | agrees |
| s3 | `a^2, ab, a^2 b (lesson products)` | `[ (1,3,2), (1,3), (2,3) ]` | agrees |
| s3 | `b a b^-1 = a^-1; ba = a^2 b` | `[ true, true ]` | agrees |
| s3 | `table rows (row*col, right to left)` | `[ [ (), (1,2,3), (1,3,2), (1,2), (1,3), (2,3) ], [ (1,2,3), (1,3,2), (), (1,3), (2,3), (1,2) ], [ (1,3,2), (), (1,2,3), (2,3), (1,2), (1,3) ], [ (1,2), (2,3), (1,3), (...` | agrees |
| s3 | `(12)(13), (13)(12)` | `[ (1,3,2), (1,2,3) ]` | agrees |
| s3 | `orders, exponent, #subgroups, normal orders, class sizes, centre, derived, Aut` | `[ [ [ 1, 1 ], [ 2, 3 ], [ 3, 2 ] ], 6, 6, [ 6, 3, 1 ], [ 1, 2, 3 ], 1, 3, "S3" ]` | agrees |
| s3 | `(1,2,3) = (13)(12)` | `(1,2,3)` | agrees |
| s3-realisations | `D_3 = DihedralGroup(6) ~ S3; GL(2,2) ~ S3; action of GL(2,2) on nonzero vectors faithful` | `[ true, true, 6 ]` | agrees |
| s3-subgroup-lattice | `subgroup orders; normal; order-2 subgroups conjugate` | `[ [ 1, 2, 2, 2, 3, 6 ], [ 1, 3, 6 ], 3 ]` | agrees |
| s3-classes-and-centre | `classes (reps, sizes); centre; derived; abelianisation` | `[ [ [ (), 1 ], [ (1,2), 3 ], [ (1,2,3), 2 ] ], 1, true, "C2" ]` | agrees |
| s3-automorphisms | `\|Aut\|, \|Inn\|` | `[ 6, 6 ]` | agrees |
| s3-product-of-reflection-subgroups | `HK, KH for <(12)>,<(13)> (lesson products)` | `[ [ (), (1,2), (1,3,2), (1,3) ], [ (), (1,2), (1,2,3), (1,3) ] ]` | agrees |
| s3-product-of-reflection-subgroups | `all pairs of distinct transposition subgroups: \|HK\|=4, not subgroup, HK<>KH` | `true` | agrees |
| s3-exponent | `exponent; exponents up to 30` | `[ 6, [ 6, 12, 18, 24, 30 ] ]` | agrees |
| s3-times-c2 | `\|Z(S3xC2)\|, S3xC2 ~ D6 (DihedralGroup(12))` | `[ 2, true ]` | agrees |
| eg-look-in-symmetric-groups-first | `smallest non-abelian order` | `6` | agrees |
| eg-sign-and-the-quotient | `signs of els, quotient sizes by normal subgroups` | `[ [ 1, 1, 1, -1, -1, -1 ], [ "1", "C2", "S3" ] ]` | agrees |
| eg-s3-inside-s4 | `subgroups of S4 of order 6: number, all S3, all point stabilisers, one class` | `[ 4, true, true, 4 ]` | agrees |
| false-product-of-subgroups-is-a-subgroup | `k1 h2 = (13)(12) in HK?` | `false` | agrees |
| false-every-subgroup-is-normal | `conjugate of (12) by (23), all groups of order <6 abelian` | `[ (1,3), true ]` | agrees |
| false-order-of-a-product-divides-lcm | `xy, yx, Order(xy) for x=(12), y=(13)` | `[ (1,3,2), (1,2,3), 3 ]` | agrees |
| false-exponent-is-an-element-order | `centraliser of a; element orders` | `[ 3, [ 1, 2, 3 ] ]` | agrees |
| false-centreless-factor-gives-centreless-product | `\|G\|, Z(H), Z(K), H~S3, K~S3, \|H cap K\|, \|HK\|, \|Z(G)\|, H,K normal` | `[ 12, 1, 1, "S3", 3, 12, 2, true ]` | agrees |
| false-centreless-factor-gives-centreless-product | `(e,c) = (t,e)(t,c) for each transposition t` | `true` | agrees |
| false-all-proper-subgroups-abelian-implies-abelian | `proper subgroups of S3 cyclic; <(12),(13)>` | `[ true, 6 ]` | agrees |
| Ex 02 | `orders of e,(12),(13),(23),(123),(132); (12)^3; exponent` | `[ [ 1, 2, 2, 2, 3, 3 ], (1,2), 6 ]` | agrees |
| Ex 04 | `S1S2, S2S1 (claims {e,s1,s2,rho}, {e,s1,s2,rho^2})` | `[ true, true ]` | agrees |
| Ex 05 | `fixed nonzero vector index of P, Q, R (claims 3,1,2); U^2` | `[ [ [ 3 ], [ 1 ], [ 2 ] ], true ]` | agrees |
| Ex 05 | `subgroups of GL(2,2): orders; normal orders; order 3 subgroup = {I,U,U^2}` | `[ [ 1, 2, 2, 2, 3, 6 ], [ 1, 3, 6 ], true ]` | agrees |
| Ex 06 | `(a) {g: g^2=e} subgroup (b) C3 quotient (c) homs S3->C3 all trivial (d) <order 3> = S3 (e) <order 2> = S3` | `[ false, false, 1, 3, 6 ]` | agrees |
| Ex 07 | `\|D6\|; H = r^2-subgroup + corner reflections; K = + side reflections` | `[ 12, true, true ]` | agrees |
| Ex 07 | `Refl(0) fixes w0 and w3; Refl(1) fixes no vertex` | `[ [ 1, 4 ], [ ] ]` | agrees |
| Ex 07 | `Z(H), Z(K), \|HK\|, Z(D6)` | `[ 1, 1, 12, true ]` | agrees |
| Ex 08 | `elements of order 3, of order 2 (choices for alpha(a), alpha(b))` | `[ 2, 3 ]` | agrees |
| Ex 09 | `permutations z with z(12)z^-1=(12) fix 3` | `true` | agrees |
| Ex 10 | `non-abelian groups of order 6` | `[ "S3" ]` | agrees |
| Ex 11 | `orbit sizes under conjugation; stabiliser orders` | `[ [ 1, 1, 1, 3 ], [ [ 1, 6 ], [ 2, 2 ], [ 2, 2 ], [ 2, 2 ], [ 3, 6 ], [ 6, 6 ] ] ]` | agrees |
| Ex 11 | `normaliser of <(i j)> is itself` | `true` | agrees |
| Ex 12 | `(a) lambda_a, lambda_b (claims (1,2,3)(4,5,6), (1,4)(2,6)(3,5))` | `[ (1,2,3)(4,5,6), (1,4)(2,6)(3,5) ]` | agrees |
| Ex 12 | `(b) cycle types of lambda_g` | `[ [ 1, 1, 1, 1, 1, 1 ], [ 3, 3 ], [ 3, 3 ], [ 2, 2, 2 ], [ 2, 2, 2 ], [ 2, 2, 2 ] ]` | agrees |
| Ex 12 | `(c) image inside A6? signs` | `[ 1, 1, 1, -1, -1, -1 ]` | agrees |
| Ex 12 | `(c) sweep \|G\|<=30: lambda_g odd iff \|g\| even and \|G\|/\|g\| odd` | `true` | agrees |
| Ex 13 | `(a) #Hom(S3,S3) (b) #Hom(S3,C6)` | `[ 10, 2 ]` | agrees |
| Ex 14 | `subgroups of S3xC2 isomorphic to S3` | `2` | agrees |
| Ex 15 | `\|Aut(S3xC2)\|, \|Inn\|` | `[ 12, 6 ]` | agrees |

### Discrepancies

None.

## 04-dihedral-groups.md

Checked: 62 claims in 34 units. Not CAS-checkable: 11 units (1 definition, 10 proof).

Not taken: the definition of $D_n$ and all proofs.

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-pentagon-and-hexagon | `pentagon x->c-x for c=0,2,4,1,3 equals listed cycles` | `[ true, true, true, true, true ]` | agrees |
| pair-pentagon-and-hexagon | `pentagon: fixed label of x->c-x, c=0,2,4,1,3 (claim 0,1,2,3,4)` | `[ [ 0 ], [ 1 ], [ 2 ], [ 3 ], [ 4 ] ]` | agrees |
| pair-pentagon-and-hexagon | `hexagon x->c-x, c=0..5 equals listed cycles` | `[ true, true, true, true, true, true ]` | agrees |
| pair-pentagon-and-hexagon | `hexagon: number of fixed labels of x->c-x, c=0..5` | `[ 2, 0, 2, 0, 2, 0 ]` | agrees |
| pair-pentagon-and-hexagon | `\|<x->x+1, x->-x>\| for n=5,6` | `[ 10, 12 ]` | agrees |
| pair-pentagon-and-hexagon | `(x->c-x) after (x->c'-x) = x->x+(c-c'), n=5,6` | `true` | agrees |
| dn-order | `n=3..12: label maps x->+-x+b form a group of order 2n; \|DihedralGroup(2n)\|` | `true` | agrees |
| dn-order | `n=3..10: permutations of Z/n preserving adjacency = 2n` | `[ 6, 8, 10, 12, 14, 16 ]` | agrees |
| dn-vertex-labelling | `n=3..14: sigma = prod_{2<=j<n/2+1} (j, n+2-j) on numbers 1..n` | `true` | agrees |
| dn-vertex-labelling | `sigma for n=3,4,5,6` | `[ (2,3), (2,4), (2,5)(3,4), (2,6)(3,5) ]` | agrees |
| dn-vertex-labelling | `n=3..14: fixed numbers of sigma, nr of transpositions` | `[ [ 3, [ 1 ], 1 ], [ 4, [ 1, 3 ], 1 ], [ 5, [ 1 ], 2 ], [ 6, [ 1, 4 ], 2 ], [ 7, [ 1 ], 3 ], [ 8, [ 1, 5 ], 3 ], [ 9, [ 1 ], 4 ], [ 10, [ 1, 6 ], 4 ], [ 11, [ 1 ], 5 ]...` | agrees |
| dn-vertex-labelling | `pi_{sigma rho^k}(x) = -x-k, n=3..12` | `true` | agrees |
| dn-normal-form | `n=3..12: ord rho, ord sigma, sigma rho sigma = rho^-1, 2n distinct normal forms` | `true` | agrees |
| dn-normal-form | `n=3..10: product rule (s^a r^k)(s^b r^l) = s^(a+b) r^((-1)^b k + l)` | `true` | agrees |
| dn-normal-form | `n=1..12: S R^k = [[-cos,-sin],[-sin,cos]], det -1, fixes u_k=(-sin(th/2),cos(th/2)); R^k v_0 = v_k` | `true` | agrees |
| dn-normal-form | `n=1: R = I, M_1 order; n=2: R = -I, M_2 order and exponent` | `[ true, 2, true, 4, 2 ]` | agrees |
| dn-normal-form | `n=3..12: \|<R,S>\| = 2n` | `[ 6, 8, 10, 12, 14, 16, 18, 20, 22, 24 ]` | agrees |
| dn-presentation-rotation-reflection | `\|<a,b` | `a^n, b^2, baba>\|, n=1..12, and ~ D_n \| [ [ 2, true ], [ 4, true ], [ 6, true ], [ 8, true ], [ 10, true ], [ 12, true ], [ 14, true ], [ 16, true ], [ 18, true ], [ ...` | agrees |
| dn-presentation-rotation-reflection | `part 4 sweep \|G\|<=60: r of order n>=3, s involution, srs=r^-1 => s notin <r> and \|<r,s>\|=2n` | `true` | agrees |
| dn-two-involutions | `sweep \|G\|<=60: involutions x,y => \|<x,y>\| = 2 ord(xy), <x,y> ~ D_ord(xy)` | `true` | agrees |
| dn-presentation-w-z | `n=1..12: \|<w,z\|w^2,z^n,(wz)^2>\|, \|<x,y\|x^2,y^2,(xy)^n>\|` | `[ [ 2, 2 ], [ 4, 4 ], [ 6, 6 ], [ 8, 8 ], [ 10, 10 ], [ 12, 12 ], [ 14, 14 ], [ 16, 16 ], [ 18, 18 ], [ 20, 20 ], [ 22, 22 ], [ 24, 24 ] ]` | agrees |
| dn-minimal-generating-sets | `n=1..12: D_n cyclic only for n=1` | `[ 1 ]` | agrees |
| dn-minimal-generating-sets | `n=3..12: <sigma rho^i, sigma rho^j> has order 2n/gcd(j-i,n) and is D_{n/d}` | `true` | agrees |
| dn-axis-convention | `n=3..12: [n, k even: (fixed vertices, swapped edges), k odd: (...)]` | `[ [ 3, [ 1, 1 ], [ 1, 1 ] ], [ 4, [ 2, 0 ], [ 0, 2 ] ], [ 5, [ 1, 1 ], [ 1, 1 ] ], [ 6, [ 2, 0 ], [ 0, 2 ] ], [ 7, [ 1, 1 ], [ 1, 1 ] ], [ 8, [ 2, 0 ], [ 0, 2 ] ], [ 9...` | agrees |
| dn-axis-convention | `n=3..12, all k: tau rho tau = rho^-1, <rho,tau> = D_n, rho^j->rho^j, s rho^j -> tau rho^j is an automorphism` | `true` | agrees |
| eg-pentagon-as-permutations | `rho^k k=2..4; sigma rho^k k=1..4` | `[ [ (1,3,5,2,4), (1,4,2,5,3), (1,5,4,3,2) ], [ (1,5)(2,4), (1,4)(2,3), (1,3)(4,5), (1,2)(3,5) ] ]` | agrees |
| eg-pentagon-as-permutations | `fixed numbers of sigma rho^k, k=0..4 (claim 1,3,5,2,4)` | `[ [ 1 ], [ 3 ], [ 5 ], [ 2 ], [ 4 ] ]` | agrees |
| eg-pentagon-as-permutations | `sigma rho sigma; \|<rho,sigma>\|; sigma = Sig(5)` | `[ (1,5,4,3,2), 10, true ]` | agrees |
| eg-triangle-is-s3 | `D3 in S3 all; 2n < n! for n=4..10` | `[ 6, (2,3), true ]` | agrees |
| eg-d1-and-d2 | `D1, D2 abelian; D_n abelian for n=3..12` | `[ true, true, [ ] ]` | agrees |
| eg-d1-and-d2 | `number of maps x->+-x+b of Z/n for n=1,2` | `[ 1, 2 ]` | agrees |
| eg-hexagon-two-reflections | `\|<s, s rho^j>\| j=1,2,3; <s,s rho^2> = {e,r^2,r^4,s,s r^2,s r^4}; <s, s rho^3> ~ V4` | `[ [ 12, 6, 4 ], true, "C2 x C2" ]` | agrees |
| eg-hexagon-two-reflections | `fixed vertices of sigma, sigma rho` | `[ 2, 0 ]` | agrees |
| eg-hexagon-two-reflections | `pairs of distinct reflections: total, generating` | `[ 15, 6 ]` | agrees |
| false-relations-force-the-order | `(c) D3 with r=rho: r^6=e, order` | `[ true, 6 ]` | agrees |
| false-relations-force-the-order | `(d) C2 with r=s=t: srs = r^-1, order 2 <> 4` | `[ true ]` | agrees |
| false-order-and-two-orders-give-dihedral | `(a) C6 generated by order 3 and order 2; (b) involutions in Q8, D4` | `[ true, 1, 5 ]` | agrees |
| false-every-vertex-permutation-is-a-symmetry | `\|S4\|, \|D4\| on square, transposition (0 1) in D4` | `[ 24, 8, false ]` | agrees |
| false-two-reflections-always-generate-dn | `<sigma, sigma rho^2> in D4: order; product` | `[ 4, true ]` | agrees |
| false-two-reflections-always-generate-dn | `prime n: any two distinct reflections generate, n=3,5,7,11,13` | `true` | agrees |
| false-group-generated-by-involutions-is-abelian | `sigma*(sigma rho) = rho, (sigma rho)*sigma = rho^-1 in D3` | `[ true, true ]` | agrees |
| Ex 01 | `(a)-(e)` | `[ [ "sigma rho", 4 ], [ "rho", 2 ], [ "sigma rho", 2 ], [ "sigma rho", 4 ], [ "rho", 1 ] ]` | agrees |
| Ex 02 | `rho, sigma, sigma rho, rho sigma` | `[ (1,2,3,4,5,6,7,8), (2,8)(3,7)(4,6), (1,8)(2,7)(3,6)(4,5), (1,2)(3,8)(4,7)(5,6) ]` | agrees |
| Ex 02 | `fixed vertices of sigma, sigma rho, rho sigma` | `[ [ 1, 5 ], [ ], [ ] ]` | agrees |
| Ex 02 | `edges {i,i+1} with ends exchanged (numbers 1..8)` | `[ [ ], [ [ 4, 5 ], [ 8, 1 ] ], [ [ 1, 2 ], [ 5, 6 ] ] ]` | agrees |
| Ex 03 | `n=3..14: (a) rho sigma reflection (b) rho sigma = sigma rho (c) (rho^2 sigma)^2=e (d) sigma rho^k sigma = rho^-k (e) 3 reflections -> reflection (f...` | `[ [ true, [ ], true, true, true, [ 3, 5, 7, 9, 11, 13 ] ] ]` | agrees |
| Ex 04 | `s r^(k+1) s = (s r^k s)(s r s), n=3..10 in D_n` | `true` | agrees |
| Ex 05 | `n=2: distinct maps x->x+k, x->-x-k of Z/2` | `2` | agrees |
| Ex 06 | `m=2..8: beta (x->1-x) = rho alpha, alpha = rho^-1 beta; <rho,alpha> = <rho,beta> of order 4m` | `true` | agrees |
| Ex 07 | `(a) order 4 groups with such generators: V4 count, C4 count; (b) order 3` | `[ 6, 0, 0 ]` | agrees |
| Ex 07 | `(a) a V4 pair with r,s distinct involutions` | `true` | agrees |
| Ex 08 | `V4 with n=6 (r,s distinct involutions): s notin <r>, \|G\| = 4 <> 12` | `true` | agrees |
| Ex 09 | `sweep \|G\|<=40: involutions x<>y => x notin <xy>` | `true` | agrees |
| Ex 10 | `n=3..24: [n, number of even elements of D_n on vertices]` | `[ [ 3, 3 ], [ 4, 4 ], [ 5, 10 ], [ 6, 6 ], [ 7, 7 ], [ 8, 8 ], [ 9, 18 ], [ 10, 10 ], [ 11, 11 ], [ 12, 12 ], [ 13, 26 ], [ 14, 14 ], [ 15, 15 ], [ 16, 16 ], [ 17, 34 ...` | agrees |
| Ex 11 | `n=1: <w,z\|w^2,z,(wz)^2> order; D_1 order` | `[ 2, 2 ]` | agrees |
| Ex 12 | `m=1..12: D_2m ~ D_m x C2 ?` | `[ [ 1, true ], [ 2, false ], [ 3, true ], [ 4, false ], [ 5, true ], [ 6, false ], [ 7, true ], [ 8, false ], [ 9, true ], [ 10, false ], [ 11, true ], [ 12, false ] ]` | agrees |
| Ex 13 | `(b) D3..D6 generating 2-subsets; (c) 3/2 n phi(n) for n=3..10 vs count` | `[ [ 9, 12, 30, 18 ], true ]` | agrees |
| Ex 13 | `(a) rotation rho^a with reflection generates iff gcd(a,n)=1, n=3..10` | `true` | agrees |
| Ex 14 | `(a) <r,s> in S8: order, ~ D15, s r s = r^-1` | `[ 30, true, true ]` | agrees |
| Ex 14 | `(b) element orders in S7 include 15?` | `false` | agrees |
| Ex 15 | `p odd prime <= 47: non-cyclic groups of order 2p are D_p` | `true` | agrees |
| Ex 16 | `sweep \|G\|<=48 (GAP product): involutions x,y, m=ord(xy): m odd => g x g^-1 = y for g=(xy)^((m-1)/2); m even => z=(xy)^(m/2) involution, commutes ...` | `true` | agrees |

### Discrepancies

None.

## 05-dihedral-subgroups-and-centre.md

Checked: 56 claims in 33 units. Not CAS-checkable: 11 units (11 proof).

Not taken: all proofs.

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-d5-and-d6 | `-2j mod 5, j=0..4; -2j mod 6` | `[ [ 0, 3, 1, 4, 2 ], [ 0, 2, 4 ] ]` | agrees |
| pair-d5-and-d6 | `D5 classes` | `[ [ [ "rho", 0 ] ], [ [ "rho", 1 ], [ "rho", 4 ] ], [ [ "rho", 2 ], [ "rho", 3 ] ], [ [ "sigma rho", 0 ], [ "sigma rho", 1 ], [ "sigma rho", 2 ], [ "sigma rho", 3 ], [...` | agrees |
| pair-d5-and-d6 | `D5: #subgroups, #normal, \|Z\|` | `[ 8, 3, 1 ]` | agrees |
| pair-d5-and-d6 | `D6 classes` | `[ [ [ "rho", 0 ] ], [ [ "rho", 1 ], [ "rho", 5 ] ], [ [ "rho", 2 ], [ "rho", 4 ] ], [ [ "rho", 3 ] ], [ [ "sigma rho", 0 ], [ "sigma rho", 2 ], [ "sigma rho", 4 ] ], [...` | agrees |
| pair-d5-and-d6 | `D6: subgroups by order; #normal; centre = <r^3>` | `[ [ [ 1, 1 ], [ 2, 7 ], [ 3, 1 ], [ 4, 3 ], [ 6, 3 ], [ 12, 1 ] ], 7, true ]` | agrees |
| pair-d5-and-d6 | `D6 order-4 subgroups = {e,r^3,sr^k,sr^(k+3)}, k=0,1,2` | `true` | agrees |
| pair-d5-and-d6 | `D6 order-6 subgroups = <r>, <r^2,s>, <r^2,sr>; normal ones` | `[ true, [ 1, 2, 3, 6, 12 ] ]` | agrees |
| pair-d5-and-d6 | `normal subgroups of D6 = listed seven` | `true` | agrees |
| dn-centre | `n=1..16: \|Z(D_n)\|; n>=3 even: Z = <r^(n/2)>` | `[ [ 2, 4, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2 ], true ]` | agrees |
| dn-centre | `n=3..12: r^k commutes with s iff r^2k=e` | `true` | agrees |
| dn-involutions | `n=1..20, m=1..2n: #elements of order m matches the case formula` | `true` | agrees |
| dn-conjugacy-classes | `n=3..20: class sizes = claimed class equation; #classes = (n+3)/2 or (n+6)/2` | `true` | agrees |
| dn-conjugacy-classes | `n=3..14: class of r^k = {r^k, r^-k}; centralisers of r^k and s r^k as claimed` | `true` | agrees |
| dn-subgroups | `n=3..16: subgroups = {R_d} u {H_{d,k}, 0<=k<d}, pairwise distinct; \|H_{d,k}\| = 2n/d, ~D_{n/d}; H = <s r^k, s r^(k+d)>` | `true` | agrees |
| dn-subgroup-count | `n=1..24: #subgroups = tau+sigma; for d\|n, #subgroups of order 2n/d with reflections = d` | `true` | agrees |
| dn-normal-subgroups | `n=1..24: #normal = tau+1 (odd), tau+3 (even)` | `true` | agrees |
| dn-normal-subgroups | `n=3..16 even: normal subgroups with reflections = H_{2,0}, H_{2,1}, D_n` | `true` | agrees |
| dn-derived-subgroup-and-quotients | `n=3..16: D_n/<r^d> ~ D_d for d\|n; derived = <r^2>; abelianisation` | `true` | agrees |
| dn-derived-subgroup-and-quotients | `abelianisation n=1..12` | `[ "C2", "C2 x C2", "C2", "C2 x C2", "C2", "C2 x C2", "C2", "C2 x C2", "C2", "C2 x C2", "C2", "C2 x C2" ]` | agrees |
| dn-automorphisms | `n=3..16: \|Aut(D_n)\| = n phi(n); Aut(D_n) ~ affine group of Z/n (Hol(C_n))` | `true` | agrees |
| dn-automorphisms | `n=3..10: alpha_{a,b} defined by r->r^a, s->s r^b is an automorphism; composition law` | `true` | agrees |
| dn-automorphisms | `n=5,6,8: alpha_{a,b} o alpha_{a',b'} = alpha_{aa', b+ab'} and s r^k -> s r^(b+ak)` | `true` | agrees |
| dn-automorphisms | `\|Aut(D2)\|` | `6` | agrees |
| eg-small-n-table | `n=1..12: subgroups, normal, classes, \|Z\|, \|Aut\|` | `[ [ 1, 2, 2, 2, 2, 1 ], [ 2, 5, 5, 4, 4, 6 ], [ 3, 6, 3, 3, 1, 6 ], [ 4, 10, 6, 5, 2, 8 ], [ 5, 8, 3, 4, 1, 20 ], [ 6, 16, 7, 6, 2, 12 ], [ 7, 10, 3, 5, 1, 42 ], [ 8, ...` | agrees |
| eg-subgroups-of-d4 | `#subgroups, #normal, H20 = {e,r2,s,sr2}, H21 = {e,r2,sr,sr3}, normal order-2 subgroups` | `[ 10, 6, true, true, [ true ] ]` | agrees |
| eg-subgroups-of-d4 | `r (s r^k) r^-1 = s r^(k-2)` | `true` | agrees |
| false-all-reflections-are-conjugate | `class of s in D4; fixed vertices of s, s r^2, s r, s r^3` | `[ true, [ 2, 2, 0, 0 ] ]` | agrees |
| false-group-of-even-order-has-a-central-involution | `D_n, n=3..15 odd: involutions in one class, trivial centre` | `true` | agrees |
| false-group-of-even-order-has-a-central-involution | `sweep even \|G\|<=100: number of involutions odd` | `true` | agrees |
| false-normal-subgroups-of-dn-lie-in-the-rotations | `H20 normal in D4, contains s; odd n: normal subgroups with a reflection = D_n only (n=3..15)` | `[ true, true ]` | agrees |
| false-normal-subgroups-of-dn-lie-in-the-rotations | `normal closure of <s> in D_n, n even 4..16 = <r^2,s>` | `true` | agrees |
| false-subgroups-of-equal-order-are-conjugate | `<r^3> and <s> conjugate in D6; <s>, <sr> in D4; odd n: same order => conjugate (n=3..15)` | `[ false, false, true ]` | agrees |
| false-dn-splits-off-its-centre | `n even 2..24: D_n ~ C2 x D_{n/2}?` | `[ [ 2, true ], [ 4, false ], [ 6, true ], [ 8, false ], [ 10, true ], [ 12, false ], [ 14, true ], [ 16, false ], [ 18, true ], [ 20, false ], [ 22, true ], [ 24, fals...` | agrees |
| false-dn-splits-off-its-centre | `D4 has element of order 4; exponent of C2xV4` | `[ true, 2 ]` | agrees |
| false-dn-splits-off-its-centre | `n even: <r^2,s> meets Z only in e iff n = 2 mod 4 (n=4..24)` | `[ [ 4, 2 ], [ 6, 1 ], [ 8, 2 ], [ 10, 1 ], [ 12, 2 ], [ 14, 1 ], [ 16, 2 ], [ 18, 1 ], [ 20, 2 ], [ 22, 1 ], [ 24, 2 ] ]` | agrees |
| false-n-two-follows-the-pattern | `\|Z(D2)\|, \|Aut(D2)\|, 2*phi(2)` | `[ 4, 6, 2 ]` | agrees |
| Ex 01 | `order statistics of D_12; rotations of order 3,4,6,12` | `[ [ [ 1, 1 ], [ 2, 13 ], [ 3, 2 ], [ 4, 2 ], [ 6, 2 ], [ 12, 4 ] ], [ [ 4, 8 ], [ 3, 9 ], [ 2, 10 ], [ 1, 5, 7, 11 ] ] ]` | agrees |
| Ex 02 | `D6: central involutions; D5: central involutions` | `[ [ (1,4)(2,5)(3,6) ], [ ] ]` | agrees |
| Ex 03 | `D8 classes` | `[ [ [ "rho", 0 ] ], [ [ "rho", 1 ], [ "rho", 7 ] ], [ [ "rho", 2 ], [ "rho", 6 ] ], [ [ "rho", 3 ], [ "rho", 5 ] ], [ [ "rho", 4 ] ], [ [ "sigma rho", 0 ], [ "sigma rh...` | agrees |
| Ex 03 | `D8 class equation` | `[ 1, 1, 2, 2, 2, 4, 4 ]` | agrees |
| Ex 04 | `#subgroups, #order 4, #cyclic order 4, normal order-4 = <r^3>, #normal` | `[ 34, 7, 1, [ true ], 9 ]` | agrees |
| Ex 05 | `(a) odd n=3..15: order-2 subgroups self-normalising; (b) 4\|n (4,8,12,16): order-4 subgroups all conjugate?` | `[ true, [ false, false, false, false ] ]` | agrees |
| Ex 06 | `n=1..40 with a normal V4 in D_n` | `[ 2, 4 ]` | agrees |
| Ex 07 | `n=6: tau+n*tau vs tau+sigma; n<=50 where they agree` | `[ 28, 16, [ 1 ] ]` | agrees |
| Ex 08 | `n odd 3..15: r(s r^k)r^-1 = s r^(k-2); (s r^k)(s r^(k-2)) = r^-2` | `true` | agrees |
| Ex 09 | `n=3..12: s r^-1 s = r; r s r^-1 s^-1 = r^2` | `true` | agrees |
| Ex 10 | `n=1..30: odd-order subgroups of D_n cyclic and normal` | `true` | agrees |
| Ex 11 | `m odd 1..15: D_2m ~ C2 x D_m` | `true` | agrees |
| Ex 12 | `n=1..16: \|Inn(D_n)\|; n with Aut = Inn` | `[ [ 1, 1, 6, 4, 10, 6, 14, 8, 18, 10, 22, 12, 26, 14, 30, 16 ], [ 1, 3 ] ]` | agrees |
| Ex 13 | `n=3..16: <r> characteristic; n=2: <r> characteristic?` | `[ true, false ]` | agrees |
| Ex 14 | `\|Aut(D_n)\|, n=3,5,6,8,12` | `[ 6, 20, 12, 32, 48 ]` | agrees |
| Ex 14 | `Aut(D5) ~ affine group of Z/5; sharply 2-transitive` | `[ true, true ]` | agrees |
| Ex 15 | `n=1..24: every quotient trivial, C2 or D_d with d\|n` | `true` | agrees |
| Ex 16 | `(a) n=1..8: classes of subgroups` | `[ 2, 5, 4, 8, 4, 10, 4, 11 ]` | agrees |
| Ex 16 | `(b) n=1..30: formula 2tau(n) (+ tau(n/2) for n even)` | `true` | agrees |
| Ex 16 | `(c) n=1..30 where subgroups of equal order are conjugate` | `[ 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29 ]` | agrees |

### Discrepancies

None.

## 06-dihedral-group-of-order-8.md

Checked: 51 claims in 30 units. Not CAS-checkable: 13 units (1 example, 12 proof).

Not taken: `eg-isometries-of-the-plane` (the infinite group of plane isometries) and all proofs.

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-matrices-and-unitriangular | `\|M\|, #X^2=I, squares in {I,-I}, closed group order` | `[ 8, 6, true, 8 ]` | agrees |
| pair-matrices-and-unitriangular | `product rule U(a,b,c)U(a',b',c') = U(a+a',b+b',c+c'+ab'); inverse; square` | `[ true, true, true ]` | agrees |
| pair-matrices-and-unitriangular | `#x^2=e in T; U(1,0,0)U(0,1,0) = U(1,1,1); U(0,1,0)U(1,0,0) = U(1,1,0)` | `[ 6, true, true ]` | agrees |
| pair-matrices-and-unitriangular | `#solutions of x^2=e in the 5 groups of order 8` | `[ [ "C8", 2 ], [ "C4 x C2", 4 ], [ "D8", 6 ], [ "Q8", 2 ], [ "C2 x C2 x C2", 8 ] ]` | agrees |
| pair-matrices-and-unitriangular | `M ~ D4, T ~ D4; [[0,-1],[1,0]] and diag(-1,1) commute?` | `[ true, true, false ]` | agrees |
| d4 | `R, S as corner permutations (claims (1,2,3,4), (1,2)(3,4))` | `[ (1,2,3,4), (1,2)(3,4) ]` | agrees |
| d4 | `r^2, r^3, rs, r^2 s, r^3 s (lesson products)` | `[ (1,3)(2,4), (1,4,3,2), (1,3), (1,4)(2,3), (2,4) ]` | agrees |
| d4 | `orders of e,r,r2,r3,s,rs,r2s,r3s` | `[ 1, 4, 2, 4, 2, 2, 2, 2 ]` | agrees |
| d4 | `s r s^-1 = r^-1, sr = r^3 s, rs = s r^3; product rule` | `[ true, true, true, true ]` | agrees |
| d4 | `fixed corners of rs, r^3 s; dets of R^i S` | `[ [ 2, 4 ], [ 1, 3 ], [ -1, -1, -1, -1 ] ]` | agrees |
| d4-fixes-the-centre-of-the-square | `symmetries of the 4 corners preserving distance = 8; induced perms = <r,s>` | `8` | agrees |
| d4-recognition | `groups of order 8 with a of order 4, b notin <a>, b^2=e, bab^-1=a^-1: ids; non-abelian ones` | `[ [ 3 ], [ 3, 4 ] ]` | agrees |
| d4-recognition | `non-abelian order 8 with b^2=e outside <a>: Q8 has none` | `false` | agrees |
| d4-realisations | `P Sylow-2 of S4; order-8 subgroups of S4 all ~ D4` | `[ true, true ]` | agrees |
| d4-realisations | `T: U(1,1,0) order 4, U(1,0,0) order 2, s r s^-1 = r^-1` | `[ 4, 2, true ]` | agrees |
| d4-realisations | `C4 x\| C2 pairs: (1,0) order, (0,1)(1,0)(0,1) = (1,0)^-1 = (3,0); associative` | `[ [ 3, 0 ], true ]` | agrees |
| d4-elements-and-classes | `order stats; classes; centre; centralisers of r, s, rs` | `[ [ [ 1, 1 ], [ 2, 5 ], [ 4, 2 ] ], true, true, true, true, true ]` | agrees |
| d4-elements-and-classes | `fixed corners of s, r^2 s` | `[ [ ], [ ] ]` | agrees |
| d4-subgroup-lattice | `subgroups by order; normal subgroups = {e},Z,C,K1,K2,D4` | `[ [ [ 1, 1 ], [ 2, 5 ], [ 4, 3 ], [ 8, 1 ] ], true ]` | agrees |
| d4-subgroup-lattice | `covering pairs; Z covered by; <s> covered by` | `[ 15, [ true, true, true ], [ true ] ]` | agrees |
| d4-quotient-by-centre | `D4/Z, derived, quotients by normal subgroups` | `[ "C2 x C2", true, [ [ 1, "D8" ], [ 2, "C2 x C2" ], [ 4, "C2" ], [ 4, "C2" ], [ 4, "C2" ], [ 8, "1" ] ] ]` | agrees |
| d4-normality-not-transitive | `<s> normal in K1, K1 normal in D4, <s> normal in D4` | `[ true, true, false ]` | agrees |
| d4-automorphisms | `pairs (a in {r,r3}, b reflection) giving automorphisms; \|Aut(D4)\|` | `[ 8, 8 ]` | agrees |
| d4-automorphisms | `ord alpha, ord beta, beta alpha beta^-1 = alpha^-1, Aut ~ D4` | `[ 4, 2, true, true ]` | agrees |
| d4-automorphisms | `inner automorphisms: conj by r = alpha^2, by s = beta, by rs = alpha^2 beta (lesson g x g^-1 = x^g)` | `[ true, true, true ]` | agrees |
| d4-automorphisms | `\|Inn\|, Inn ~ V4, alpha swaps K1,K2` | `[ 4, "C2 x C2", true ]` | agrees |
| eg-quotient-by-the-half-turn | `s r^2 s^-1 = r^2; (sr)^2 = e; cosets; rs N = sr N` | `[ true, true, [ [ (), (1,3)(2,4) ], [ (2,4), (1,3) ], [ (1,2)(3,4), (1,4)(2,3) ], [ (1,2,3,4), (1,4,3,2) ] ], true ]` | agrees |
| false-normal-in-normal-is-normal | `sweep \|G\|<8 (all chains K normal in H normal in G => K normal in G); order 8 groups with a witness` | `[ true, [ 3 ] ]` | agrees |
| false-normal-in-normal-is-normal | `conj of s by r (lesson r s r^-1)` | `true` | agrees |
| false-quotient-by-centre-has-trivial-centre | `\|Z(D4/Z)\|; r s r^-1 s^-1` | `[ 4, true ]` | agrees |
| false-normal-subgroups-of-equal-order-are-isomorphic | `C and K1 normal, iso types` | `[ true, "C4", "C2 x C2" ]` | agrees |
| false-aut-isomorphic-to-g-means-all-inner | `Aut(D4) ~ D4, \|Inn\|, alpha inner?` | `[ true, 4, false ]` | agrees |
| false-involutions-are-conjugate | `r^2 ~ s?; s ~ rs?; class of r^2` | `[ false, false, 1 ]` | agrees |
| Ex 01 | `8 maps distinct; ord s, ord r; rs = s r^3` | `[ 8, 2, 4, true ]` | agrees |
| Ex 02 | `(a) Z(P) = <r^2>; (b) Z(T) = {I, U(0,0,1)}` | `[ true, true ]` | agrees |
| Ex 03 | `(a) D4 internal direct product of proper nontrivial subgroups; (b) proper subgroups abelian; (c) # order 4 in D4, Q8` | `[ false, true, [ 2, 6 ] ]` | agrees |
| Ex 04 | `P = <(1234),(13)> = <r,s>; rs = (1,3); subgroups` | `[ true, (1,3), true ]` | agrees |
| Ex 04 | `normal in P (orders); K1' = double transpositions normal in S4; other order-4 not` | `[ [ 1, 2, 4, 4, 4, 8 ], true, [ false, false ] ]` | agrees |
| Ex 04 | `conj of (13) by r = (2,4)` | `(2,4)` | agrees |
| Ex 05 | `s r^2 s^-1 = r^-2 (as element); r^-2 = r^2` | `[ true, true ]` | agrees |
| Ex 06 | `order of rZ in D4/Z; D4/Z cyclic?` | `[ 2, false ]` | agrees |
| Ex 07 | `g^2 in Z for all g; s r^-1 s^-1 = r; rs<>sr` | `[ true, true, true ]` | agrees |
| Ex 08 | `automorphisms fixing r: number; inner ones (images of s)` | `[ 4, [ (1,2)(3,4), (1,4)(2,3) ] ]` | agrees |
| Ex 09 | `P normal in S4; #conjugates; normaliser = P` | `[ false, 3, true ]` | agrees |
| Ex 10 | `#Hom(D4,C2), #Hom(D4,S3)` | `[ 4, 10 ]` | agrees |
| Ex 11 | `(a) kernel on diagonals = K2; on mid-lines = K1` | `[ true, true ]` | agrees |
| Ex 11 | `(b) combined kernel = Z, image order` | `[ true, 4 ]` | agrees |
| Ex 11 | `(c) action on sides faithful; smallest degree of faithful perm rep of D4` | `[ 8, 4 ]` | agrees |
| Ex 12 | `Z, <r> characteristic; K1, K2 characteristic` | `[ true, true, false, false ]` | agrees |
| Ex 13 | `groups of order <8 with K norm H norm G, K not normal in G` | `0` | agrees |
| Ex 14 | `groups of order 8 with exactly 5 involutions` | `[ "D8" ]` | agrees |

### Discrepancies

None.

## 07-quaternion-group.md

Checked: 48 claims in 29 units. Not CAS-checkable: 12 units (1 exercise/fill-step, 1 exercise/order-lines, 10 proof).

Not taken, with reasons: Exercise 7 (fill-step, a Lagrange count with no computation beyond $5 > 4$) and Exercise 8 (order-lines; its numerical point, that $Q_8$ embeds in no $S_n$ with $n < 8$, is covered by the line for `q8-minimal-permutation-degree`); all proofs.

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-q8-and-d4 | `A^2,B^2,C^2; AB, BA; \|<A,B>\| = 8 = set of 8` | `[ [ "-I", "-I", "-I" ], "C", "-C", 8, true ]` | agrees |
| pair-q8-and-d4 | `centre, #X^2=I, central quotient` | `[ [ "I", "-I" ], 2, "C2 x C2" ]` | agrees |
| pair-q8-and-d4 | `D4 with s=(2,4): centre, #x^2=e, cosets of centre` | `[ true, 6, "C2 x C2" ]` | agrees |
| q8 | `dets; 8 distinct` | `[ [ 1, 1, 1, 1, 1, 1, 1, 1 ], 8 ]` | agrees |
| q8-multiplication | `ABC; AB,BC,CA; BA,CB,AC` | `[ "-I", [ "C", "A", "B" ], [ "-C", "-A", "-B" ] ]` | agrees |
| q8-multiplication | `table rows (row * column)` | `[ [ "I", "-I", "A", "-A", "B", "-B", "C", "-C" ], [ "-I", "I", "-A", "A", "-B", "B", "-C", "C" ], [ "A", "-A", "-I", "I", "C", "-C", "-B", "B" ], [ "-A", "A", "I", "-I...` | agrees |
| q8-multiplication | `inverses` | `[ "I", "-I", "-A", "A", "-B", "B", "-C", "C" ]` | agrees |
| q8-generators | `pairs of A,B,C generate; order-4 x, y notin <x> generate` | `[ [ 8, 8, 8 ], true ]` | agrees |
| q8-generators | `orders` | `[ 1, 2, 4, 4, 4, 4, 4, 4 ]` | agrees |
| q8-generators | `\|<a,b` | `a^4, a^2 b^-2, b a b^-1 a>\|, ~ Q8 \| [ 8, true ]` | agrees |
| q8-generators | `a^m b^n distinct (m<4, n<2) in matrix model` | `8` | agrees |
| q8-subgroup-lattice | `subgroup orders; order-4 subgroups = <A>,<B>,<C>; -I in all nontrivial` | `[ [ 1, 2, 4, 4, 4, 8 ], true, true ]` | agrees |
| q8-hamiltonian | `all subgroups normal; abelian; g x g^-1 in {x, x^-1}` | `[ true, false, true ]` | agrees |
| q8-classes-and-centre | `classes; commutators x y x^-1 y^-1; A B A^-1 B^-1; Q8/Z` | `[ [ [ "-A", "A" ], [ "-B", "B" ], [ "-C", "C" ], [ "-I" ], [ "I" ] ], [ "-I", "I" ], "-I", "C2 x C2" ]` | agrees |
| q8-versus-d4 | `class sizes Q8, D4; involutions; #subgroups` | `[ [ 1, 1, 2, 2, 2 ], [ 1, 1, 2, 2, 2 ], 1, 5, 6, 10 ]` | agrees |
| q8-automorphisms | `\|Aut\|, pairs (x,y) order 4 with y<>+-x, all give automorphisms; Inn ~ V4; Aut ~ S4` | `[ 24, 24, "C2 x C2", true ]` | agrees |
| q8-automorphisms | `inner automorphisms (images of A,B,C)` | `[ [ "-A", "-B", "C" ], [ "-A", "B", "-C" ], [ "A", "-B", "-C" ], [ "A", "B", "C" ] ]` | agrees |
| q8-automorphisms | `action of Aut on {<A>,<B>,<C>}: image size, kernel = Inn` | `[ 6, true ]` | agrees |
| q8-minimal-permutation-degree | `core-free subgroups of Q8 (orders); smallest faithful degree; regular rep in S8` | `[ [ 1 ], 8 ]` | agrees |
| eg-q8-centre | `AC, CA` | `[ "-B", "B" ]` | agrees |
| eg-q8-hasse-diagram | `Q8/Z ~ V4 lattice: subgroups containing Z` | `5` | agrees |
| false-all-subgroups-normal-implies-abelian | `B A B^-1 = -A = A^-1; Dedekind sweep \|G\|<=64: non-abelian Hamiltonian => contains Q8` | `[ "-A", true, true ]` | agrees |
| false-class-equation-determines-the-group | `S3 vs C6 class sizes, D4 vs abelian order 8` | `[ [ 1, 2, 3 ], [ 1, 1, 1, 1, 1, 1 ] ]` | agrees |
| false-every-quotient-is-isomorphic-to-a-subgroup | `Q8 has a V4 subgroup?; Sn/An ~ <(12)>` | `[ false ]` | agrees |
| false-unique-subgroup-of-order-p-means-cyclic | `sweep p-groups of orders 3,5,7,9,25,27,49,81,125,243 and abelian 2-groups <=128: unique subgroup of order p => cyclic; Q8 order-2 subgroups` | `[ true, true, 1 ]` | agrees |
| false-unique-subgroup-of-order-p-means-cyclic | `2-groups <=32 with unique subgroup of order 2` | `[ "C2", "C4", "C8", "Q8", "C16", "Q16", "C32", "Q32" ]` | agrees |
| false-nonabelian-group-is-a-semidirect-product | `Q8: normal N<>1 with a complement?` | `false` | agrees |
| false-nonabelian-group-is-a-semidirect-product | `A4 = V4 x\| C3, S3, D_n split` | `[ true ]` | agrees |
| Ex 01 | `ij,jk,ki,ji,kj,ik in matrix model (i,j,k = A,B,C)` | `[ "C", "A", "B", "-C", "-A", "-B" ]` | agrees |
| Ex 01 | `presented group <i,j,k,m` | `m^2, m central, i^2=j^2=k^2=ijk=m> has order 8 \| 8` | agrees |
| Ex 02 | `#x^2=I, #x^2=-I, #x^4=I, orders` | `[ 2, 6, 8, [ [ 1, 1 ], [ 2, 1 ], [ 4, 6 ] ] ]` | agrees |
| Ex 03 | `intersections and joins of order-4 pairs; distributive?` | `[ [ [ 2, 8 ], [ 2, 8 ], [ 2, 8 ] ], false ]` | agrees |
| Ex 04 | `(c) non-abelian order 8 with all subgroups normal` | `[ "Q8" ]` | agrees |
| Ex 05 | `Q8/Z, D4/Z; Z central order 2` | `[ "C2 x C2", "C2 x C2", 2, 2 ]` | agrees |
| Ex 06 | `<A> generated by A and by -A (two generators)` | `true` | agrees |
| Ex 09 | `quotients by normal subgroups` | `[ [ 1, "Q8" ], [ 2, "C2 x C2" ], [ 4, "C2" ], [ 4, "C2" ], [ 4, "C2" ], [ 8, "1" ] ]` | agrees |
| Ex 10 | `(a) #A->B, inner among them` | `[ 4, 0 ]` | agrees |
| Ex 10 | `(b) fixing A: images of B; group cyclic of order 4; inner ones (images of B)` | `[ [ "B", "-B", "C", "-C" ], true, [ "B", "-B" ] ]` | agrees |
| Ex 10 | `(b) generator: B -> C has order 4` | `4` | agrees |
| Ex 10 | `(c) A->B, B->C: exists, C ->, order` | `[ true, "A", 3 ]` | agrees |
| Ex 11 | `Q8xC2 Hamiltonian; Q8xC4 Hamiltonian; Hamiltonian groups of order 16` | `[ true, false, [ "C2 x Q8" ] ]` | agrees |
| Ex 11 | `<(i,1)> normal in Q8xC4?` | `false` | agrees |
| Ex 12 | `(a) S8 (b) S7 (c) GL(2,3) (d) A8: contains Q8` | `[ true, false, true, true ]` | agrees |
| Ex 13 | `non-abelian order 8 with exactly one involution` | `[ "Q8" ]` | agrees |
| Ex 14 | `(a) w i w^-1 = j, w j w^-1 = k, w k w^-1 = i, w^3 = -1` | `[ true, true, true, true ]` | agrees |
| Ex 14 | `(b) T closed under products; \|T\|` | `[ true, 24 ]` | agrees |
| Ex 14 | `(c) order counts of T; T ~ SL(2,3); Q8 normal, T/Q8` | `[ [ [ 1, 1 ], [ 2, 1 ], [ 3, 8 ], [ 4, 6 ], [ 6, 8 ] ], true, "C3" ]` | agrees |
| Ex 14 | `(c) traces in SL(2,3): counts of 0,1,2; involutions in S4, C2xA4` | `[ [ [ 0, 6 ], [ 1, 9 ], [ 2, 9 ] ], 9, 7 ]` | agrees |

### Discrepancies

None.

## 08-dicyclic-groups.md

Checked: 51 claims in 33 units. Not CAS-checkable: 12 units (2 definition, 10 proof).

Not taken: the definitions of $\mathrm{Dic}_n$ and $\mathrm{Dic}_3$, and all proofs. (The definition's consequences are covered by `dicn-uniqueness`, `dicn-existence` and the data sheet.)

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-eight-and-twelve-matrices | `n=2: ord A, B^2=-I, B^-1=-B, BA = A^-1 B, \|<A,B>\|, A^k B zero diagonal, (A^k B)^2 = -I, #order 2` | `[ 4, true, true, true, 8, true, true, 1 ]` | agrees |
| pair-eight-and-twelve-matrices | `n=3: ord A, B^2=-I, B^-1=-B, BA = A^-1 B, \|<A,B>\|, A^k B zero diagonal, (A^k B)^2 = -I, #order 2` | `[ 6, true, true, true, 12, true, true, 1 ]` | agrees |
| pair-eight-and-twelve-matrices | `n=2: AB, A^2 B, A^3 B, BA` | `[ [ [ 0, -E(4) ], [ -E(4), 0 ] ], [ [ 0, 1 ], [ -1, 0 ] ], [ [ 0, E(4) ], [ E(4), 0 ] ], true, [ [ 0, E(4) ], [ E(4), 0 ] ] ]` | agrees |
| pair-eight-and-twelve-matrices | `zeta = 1/2 + sqrt3/2 i = E(6)?; zeta^3, zeta^6` | `[ true, -1, 1 ]` | agrees |
| pair-eight-and-twelve-matrices | `involutions in D4, D6` | `[ 5, 7 ]` | agrees |
| dicn-uniqueness | `n=1..12: \|Dic_n\| from presentation = 4n; normal forms distinct; <a> index 2; <a> cap <b> = {e,b^2}; product rule` | `[ true, true, true, true, true, true, true, true, true, true, true, true ]` | agrees |
| dicn-uniqueness | `n=2..12: Dic_n ~ QuaternionGroup(4n) (GAP's dicyclic group)` | `true` | agrees |
| dicn-existence | `n=1..10: \|K\| = 8n; n>=2: Z(K) = {e,a^n,b^2,a^n b^2} ~ V4; n=1 abelian; K/<a^n b^2> ~ Dic_n with orders of aN, bN` | `[ true, true, true, true, true, true, true, true, true, true ]` | agrees |
| dicn-matrix-model | `n=1..12: <A,B> with zeta=E(2n): order 4n, ord A = 2n, ord B = 4, BAB^-1 = A^-1, ~ Dic_n; same with B^-1` | `true` | agrees |
| dicn-element-orders | `n=1..16: (a^i b)^2 = a^n, (a^i b)^-1 = a^(i+n) b; one involution; order counts` | `true` | agrees |
| dicn-element-orders | `n=1: order counts (C4)` | `[ [ 1, 1 ], [ 2, 1 ], [ 4, 2 ] ]` | agrees |
| dicn-element-orders | `n=2..16: non-abelian, Z = <a^n>, G/Z ~ D_n (n>=3), V4 (n=2)` | `true` | agrees |
| dicn-classes | `n=2..16: classes as listed; n+3 classes` | `true` | agrees |
| dicn-small-and-odd-cases | `n=1: cyclic, generated by b, a = b^2; n=2: ~ Q8` | `[ true, true ]` | agrees |
| dicn-small-and-odd-cases | `n odd 1..15: c=a^2 order n, <c> normal, <c> cap <b> = e, semidirect; converse pair (c^((n+1)/2) b^2, b) standard with a^2 = c` | `true` | agrees |
| dicn-small-and-odd-cases | `n odd 1..15: groups of order 4n = <c,b>, \|c\|=n, \|b\|=4, bcb^-1=c^-1 are Dic_n (sweep SmallGroups)` | `true` | agrees |
| dicn-small-and-odd-cases | `n=1..12: no two subgroups of even order meeting trivially` | `true` | agrees |
| dic3-data-sheet | `orders of a^i (i=0..5), a^i b` | `[ [ 1, 6, 3, 2, 3, 6 ], [ 4, 4, 4, 4, 4, 4 ], [ [ 1, 1 ], [ 2, 1 ], [ 3, 2 ], [ 4, 6 ], [ 6, 2 ] ] ]` | agrees |
| dic3-data-sheet | `classes` | `[ [ [ 0, 0 ] ], [ [ 0, 1 ], [ 2, 1 ], [ 4, 1 ] ], [ [ 1, 0 ], [ 5, 0 ] ], [ [ 1, 1 ], [ 3, 1 ], [ 5, 1 ] ], [ [ 2, 0 ], [ 4, 0 ] ], [ [ 3, 0 ] ] ]` | agrees |
| dic3-data-sheet | `centre = <a^3>, G/Z, derived = <a^2>, G/G', #subgroups, order-4 subgroups = <b>,<ab>,<a^2 b>, conjugate, normal` | `[ true, "S3", true, "C4", 8, true, 3, true ]` | agrees |
| dic3-data-sheet | `non-abelian groups of order 12; Dic3 ~ D6? A4?` | `[ [ "C3 : C4", "A4", "D12" ], false, false ]` | agrees |
| dic3-power-formula | `\|c\|=3, bc = c^2 b, normal forms c^i b^j distinct; power formula m=1..12` | `[ 3, true, 12, true ]` | agrees |
| dic3-power-formula | `(a^i b)^(2k) = a^(3k), (a^i b)^(2k+1) = a^(i+3k) b` | `true` | agrees |
| generalised-quaternion-groups | `n=1..12: abelian subgroups cyclic; abelian subgroups not in <a> are <a^i b> of order 4` | `true` | agrees |
| generalised-quaternion-groups | `Q_2^k, k=3..7: order counts vs 1,1,2^(k-1)+2, 2^(i-1)` | `[ [ [ [ 1, 1 ], [ 2, 1 ], [ 4, 6 ] ], [ [ 1, 1 ], [ 2, 1 ], [ 4, 6 ] ] ], [ [ [ 1, 1 ], [ 2, 1 ], [ 4, 10 ], [ 8, 4 ] ], [ [ 1, 1 ], [ 2, 1 ], [ 4, 10 ], [ 8, 4 ] ] ],...` | agrees |
| eg-quaternion-group-is-dicyclic | `abab = a^2, a^2 = b^2 = (ab)^2` | `[ true, true, true ]` | agrees |
| eg-quaternion-group-is-dicyclic | `A^4 = I, Bi^2 = A^2 = -I, Bi A = A^3 Bi, <A,Bi> = 8 matrices of case 1` | `[ true, true, true, true, true ]` | agrees |
| eg-three-quotients-of-a-group-of-order-16 | `Z(K), quotients by <a^2 b^2>, <b^2>, <a^2>: orders of aN, bN, group` | `[ 4, [ [ 4, 4, "Q8" ], [ 4, 2, "D8" ], [ 2, 4, "C4 x C2" ] ] ]` | agrees |
| false-inverting-element-outside-cyclic-index-two-means-dihedral | `involutions Dic3, D6; sweep \|G\|<=60: cyclic index-2 subgroup <x> of odd order with inverting element outside => dihedral` | `[ 1, 7, true ]` | agrees |
| false-dropping-a-relation-keeps-the-order | `n=1..8: K satisfies \|a\|=2n, \|b\|=4, bab^-1=a^-1, \|K\| = 8n, a^n <> b^2; K(1) ~ C2xC4` | `[ true, "C4 x C2" ]` | agrees |
| false-dicyclic-is-always-cn-by-c4 | `Q8: subgroups of orders 2 and 4 meeting trivially?; Dic_n ~ C_n x\| C4 for n=1..10 (has normal C_n with C4 complement)` | `[ false, [ true, false, true, false, true, false, true, false, true, false ] ]` | agrees |
| false-unique-involution-means-cyclic-or-two-group | `Dic_n, n=2..16: non-abelian, one involution; Sylow-2 of Dic3, Dic6` | `[ true, "C4", "Q8" ]` | agrees |
| false-same-class-sizes-means-isomorphic | `class sizes Dic3, D6; involutions` | `[ [ 1, 1, 2, 2, 3, 3 ], [ 1, 1, 2, 2, 3, 3 ], 1, 7 ]` | agrees |
| Ex 01 | `orders a^i, a^i b in Dic3` | `[ [ 1, 6, 3, 2, 3, 6 ], [ 4, 4, 4, 4, 4, 4 ], 1 ]` | agrees |
| Ex 02 | `(a)-(d) in Dic5` | `[ [ 1, 0 ], [ 2, 1 ], [ 6, 0 ], [ 7, 0 ] ]` | agrees |
| Ex 03 | `n=2..12: # order 4 in Dic_n vs 2n` | `[ [ 2, 6, 4 ], [ 3, 6, 6 ], [ 4, 10, 8 ], [ 5, 10, 10 ], [ 6, 14, 12 ], [ 7, 14, 14 ], [ 8, 18, 16 ], [ 9, 18, 18 ], [ 10, 22, 20 ], [ 11, 22, 22 ], [ 12, 26, 24 ] ]` | agrees |
| Ex 04 | `n even 2..12: \|<a^2,b>\| = 2n, dicyclic` | `true` | agrees |
| Ex 05 | `n=1..10: centre of K = {e,a^n,a^n b^2,b^2} of order 4` | `[ false, true, true, true, true, true, true, true, true, true ]` | agrees |
| Ex 06 | `sweep \|G\|=4n<=48: \|a\|=2n, \|b\|=4 => b^2 = a^n` | `true` | agrees |
| Ex 07 | `n=2..12: a^n is a power of a^2 iff n even` | `[ [ 2, true ], [ 3, false ], [ 4, true ], [ 5, false ], [ 6, true ], [ 7, false ], [ 8, true ], [ 9, false ], [ 10, true ], [ 11, false ], [ 12, true ] ]` | agrees |
| Ex 08 | `Q16 classes; class equation; \|Z\|, \|G'\|` | `[ [ [ [ 0, 0 ] ], [ [ 0, 1 ], [ 2, 1 ], [ 4, 1 ], [ 6, 1 ] ], [ [ 1, 0 ], [ 7, 0 ] ], [ [ 1, 1 ], [ 3, 1 ], [ 5, 1 ], [ 7, 1 ] ], [ [ 2, 0 ], [ 6, 0 ] ], [ [ 3, 0 ], [...` | agrees |
| Ex 09 | `(d) \|<a,b` | `a^n = b^2, bab^-1 = a^-1>\|, n=1..12 \| [ 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48 ]` | agrees |
| Ex 10 | `n=1..24: normal cyclic C of odd part order m, dicyclic Q of order 2^(s+2), C cap Q = 1; Dic6 ~ C3 x\| Q8` | `[ true, "C3 : Q8" ]` | agrees |
| Ex 11 | `non-abelian groups with exactly one involution: order 20; order 18` | `[ [ true ], 0 ]` | agrees |
| Ex 12 | `\|Aut(Dic_n)\| vs 2n phi(2n), n=2..12` | `[ [ 2, 24, 8 ], [ 3, 12, 12 ], [ 4, 32, 32 ], [ 5, 40, 40 ], [ 6, 48, 48 ], [ 7, 84, 84 ], [ 8, 128, 128 ], [ 9, 108, 108 ], [ 10, 160, 160 ], [ 11, 220, 220 ], [ 12, ...` | agrees |
| Ex 12 | `Q8: cyclic subgroups of order 4` | `3` | agrees |
| Ex 13 | `smallest transitive faithful degree of Dic3; S6 has a subgroup ~ Dic3?; S7 has a subgroup ~ Dic3?` | `[ 12, false, true ]` | agrees |
| Ex 14 | `C3xQ8: not cyclic, has cyclic subgroup of index 2, one involution, ~ Dic6?` | `[ false, true, 1, false ]` | agrees |
| Ex 15 | `n=1..10: K/<a^n b^2> ~ Dic_n, K/<b^2> ~ D_2n (V4 for n=1), K/<a^n> ~ C_n x\| C4; involution counts of the three` | `[ [ 1, true, [ [ 1, 3, 1, true ] ] ], [ 2, true, [ [ 1, 5, 3, false ] ] ], [ 3, true, [ [ 1, 7, 1, true ] ] ], [ 4, true, [ [ 1, 9, 3, false ] ] ], [ 5, true, [ [ 1, 1...` | agrees |
| Ex 16 | `n=1..16: #subgroups = tau(2n)+sigma(n); all cyclic or dicyclic; #normal (n>=2) = tau(2n)+1 or +3` | `[ [ true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true ], true, [ true, true, true, true, true, true, true, true, true, tru...` | agrees |
| Ex 16 | `Q16: #subgroups, #normal` | `[ 11, 7 ]` | agrees |

### Discrepancies

None.

## 09-alternating-group-a4.md

Checked: 72 claims in 35 units. Not CAS-checkable: 14 units (14 proof).

Not taken: all proofs.

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-cycle-types-and-tetrahedron-axes | `even perms by cycle type` | `[ [ [ 1, 1, 1, 1 ], 1 ], [ [ 1, 3 ], 8 ], [ [ 2, 2 ], 3 ] ]` | agrees |
| pair-cycle-types-and-tetrahedron-axes | `pairwise squared distances of the vertices` | `[ 8 ]` | agrees |
| pair-cycle-types-and-tetrahedron-axes | `number of rotations of tetrahedron (among signed perm matrices)` | `12` | agrees |
| pair-cycle-types-and-tetrahedron-axes | `half turn about x gives` | `(1,2)(3,4)` | agrees |
| pair-cycle-types-and-tetrahedron-axes | `half turns about y,z give` | `[ (1,3)(2,4), (1,4)(2,3) ]` | agrees |
| pair-cycle-types-and-tetrahedron-axes | `(x,y,z)->(z,x,y) gives (v1 fixed, v2->v3->v4)` | `(2,3,4)` | agrees |
| pair-cycle-types-and-tetrahedron-axes | `image of rho = A4; rho hom (M*N -> rho(M) after rho(N))` | `[ true, true ]` | agrees |
| a4-tetrahedron | `\|T\| over all linear maps fixed by vertex images; T = TRot` | `[ 12, true ]` | agrees |
| a4 | `order; order stats; exponent` | `[ 12, [ [ 1, 1 ], [ 2, 3 ], [ 3, 8 ] ], 6 ]` | agrees |
| a4 | `class sizes; centre size` | `[ [ 1, 3, 4, 4 ], 1 ]` | agrees |
| a4 | `nr subgroups; subgroup orders` | `[ 10, [ [ 1, 1 ], [ 2, 3 ], [ 3, 4 ], [ 4, 1 ], [ 12, 1 ] ] ]` | agrees |
| a4 | `normal subgroup orders` | `[ 1, 4, 12 ]` | agrees |
| a4 | `derived subgroup = V; A4/V` | `[ true, "C3" ]` | agrees |
| a4 | `\|Aut\|, Aut ~ S4, \|Inn\|` | `[ 24, true, 12 ]` | agrees |
| a4 | `V Klein: product of two distinct of a,b,c is the third` | `[ true, true, true, true ]` | agrees |
| a4 | `P4 = {e,x,x^2}` | `true` | agrees |
| a4-elements-and-classes | `classes of A4 as sets equal {e},{a,b,c},K,K'` | `true` | agrees |
| a4-elements-and-classes | `K' = inverses of K; each of K,K' has one 3-cycle fixing each point` | `[ true, true ]` | agrees |
| a4-elements-and-classes | `C(a) = V; C(x) = P4; Z trivial` | `[ true, true, true ]` | agrees |
| index-two-subgroup-contains-squares | `sweep \|G\|<=48: every index-2 subgroup contains all squares` | `true` | agrees |
| a4-subgroup-lattice | `P1..P4 generators` | `[ true, true, true, true ]` | agrees |
| a4-subgroup-lattice | `maximal subgroup orders` | `[ 3, 3, 3, 3, 4 ]` | agrees |
| a4-subgroup-lattice | `subgroups of order 6` | `0` | agrees |
| a4-subgroup-lattice | `each order-2 subgroup is contained only in V and A4 (among larger)` | `[ 2, 2, 2 ]` | agrees |
| a4-derived-subgroup-and-quotient | `V meet P4 trivial; \|V P4\| = 12` | `[ 1, 12 ]` | agrees |
| a4-derived-subgroup-and-quotient | `x a x^-1, x c x^-1, x b x^-1 (lesson) = c, b, a` | `true` | agrees |
| a4-derived-subgroup-and-quotient | `computed x a x^-1, x c x^-1, x b x^-1` | `[ (1,4)(2,3), (1,3)(2,4), (1,2)(3,4) ]` | agrees |
| a4-unique-subgroup-of-order-12-in-s4 | `subgroups of order 12 in S4` | `1` | agrees |
| a4-generators-and-presentation | `3-cycle + double transposition always generate A4` | `true` | agrees |
| a4-generators-and-presentation | `two 3-cycles generate A4 unless equal or inverse` | `true` | agrees |
| a4-generators-and-presentation | `xy (RL); x^3, y^2, (xy)^3` | `[ (1,3,4), (), (), () ]` | agrees |
| a4-generators-and-presentation | `\|<X,Y\|X^3,Y^2,(XY)^3>\|` | `12` | agrees |
| a4-generators-and-presentation | `X->x, Y->y extends to an isomorphism (RL: GAP image of word w is reversed)` | `true` | agrees |
| a4-automorphisms | `S4 -> Aut(A4) by conjugation injective; \|Aut\|` | `[ 24, 24 ]` | agrees |
| a4-automorphisms | `gamma_(12)((123))` | `(1,3,2)` | agrees |
| a4-automorphisms | `odd g swaps K and K': all transpositions` | `true` | agrees |
| eg-a4-as-psl2-f3 | `\|GL2(F3)\|, \|SL2(F3)\|, number of lines` | `[ 48, 24, 4 ]` | agrees |
| eg-a4-as-psl2-f3 | `kernel of action on lines; image = A4` | `[ true, true ]` | agrees |
| eg-a4-as-psl2-f3 | `PSL2(F3) ~ A4` | `true` | agrees |
| eg-order-statistics-of-order-12 | `SmallGroup(12,i): name, counts of orders 1,2,3,4,6,12` | `[ [ "C3 : C4", [ 1, 1, 2, 6, 2, 0 ] ], [ "C12", [ 1, 1, 2, 2, 2, 4 ] ], [ "A4", [ 1, 3, 8, 0, 0, 0 ] ], [ "D12", [ 1, 7, 2, 0, 2, 0 ] ], [ "C6 x C2", [ 1, 3, 2, 0, 6, ...` | agrees |
| eg-order-statistics-of-order-12 | `groups of order 12 with >1 subgroup of order 3` | `[ "A4" ]` | agrees |
| false-subgroup-of-every-divisor-order | `smallest order of group lacking a subgroup of some divisor order (sweep <=24)` | `12` | agrees |
| false-subgroup-of-every-divisor-order | `in A4 an order-2 and order-3 element always generate A4` | `true` | agrees |
| false-conjugate-in-sn-means-conjugate-in-an | `x, x^-1 conjugate in A4? in S4?` | `[ false, true ]` | agrees |
| false-conjugate-in-sn-means-conjugate-in-an | `(2 3) x (2 3)^-1` | `(1,3,2)` | agrees |
| false-conjugate-in-sn-means-conjugate-in-an | `conjugators x->x^-1 in S4: all odd; = (23)<x>` | `[ true, true ]` | agrees |
| false-even-order-group-has-index-two-subgroup | `A4 index-2 subgroups; squares of A4 = e + 3-cycles` | `[ 0, true ]` | agrees |
| false-even-order-group-has-index-two-subgroup | `smallest even order with a group lacking index 2 subgroup (sweep <=24)` | `12` | agrees |
| false-a4-normality-is-transitive | `<a> normal in V, V normal in A4, <a> normal in A4?; x<a>x^-1 = <c>` | `[ true, true, false, true ]` | agrees |
| false-a4-maximal-subgroups-have-prime-index | `P4 maximal? index; conjugates` | `[ true, 4, 4 ]` | agrees |
| false-a4-two-relations-suffice | `X^3, Y^2 identity; Y*XYX^-1 (as affine matrix)` | `[ true, true, [ [ 1, 0, 3 ], [ 0, 1, E(12)^7-E(12)^11 ], [ 0, 0, 1 ] ] ]` | agrees |
| false-a4-two-relations-suffice | `it is a translation by 2((1,0)-q), q = X(1,0)` | `[ true, true ]` | agrees |
| Ex 01 | `orders stat; exponent; element of order exponent?` | `[ [ [ 1, 1 ], [ 2, 3 ], [ 3, 8 ] ], 6, false ]` | agrees |
| Ex 02 | `(c) elements of order 2` | `3` | agrees |
| Ex 03 | `subgroups by order 1,2,3,4,6,12` | `[ 1, 3, 4, 1, 0, 1 ]` | agrees |
| Ex 03 | `listed subgroup element sets match` | `true` | agrees |
| Ex 04 | `(a) normal orders; (b) proper normals generate; (c) <V,(123)>` | `[ [ 1, 4, 12 ], 4, 12 ]` | agrees |
| Ex 05 | `size of {g : order` | `3}; closed?; (1 2 3)(1 2 4) RL \| [ 9, false, (1,3)(2,4) ]` | agrees |
| Ex 06 | `each non-identity element in exactly one maximal subgroup` | `true` | agrees |
| Ex 07 | `(a) <(123),(124)>; (b) <(123),(12)(34)>; (c) max \|<s,t>\| for s,t order 2; (d) <(123),(132)>` | `[ 12, 12, 4, 3 ]` | agrees |
| Ex 08 | `D = V; is some commutator of two 3-cycles a 3-cycle? (line F)` | `[ true, false ]` | agrees |
| Ex 09 | `homs A4 -> C2 count` | `1` | agrees |
| Ex 10 | `n3(A4); n3 over groups of order 12` | `[ 4, [ 1, 1, 4, 1, 1 ] ]` | agrees |
| Ex 11 | `per subgroup: [order, normaliser order, nr conjugates]` | `[ [ 1, 12, 1 ], [ 2, 4, 3 ], [ 3, 3, 4 ], [ 4, 12, 1 ], [ 12, 12, 1 ] ]` | agrees |
| Ex 11 | `N(<a>) = V; N(P_i) = P_i; classes of subgroups` | `[ true, true, 5 ]` | agrees |
| Ex 12 | `(a) every aut maps classes onto classes; (b) every aut fixes each class` | `[ true, false ]` | agrees |
| Ex 13 | `homs A4 -> C6, S3, C2` | `[ 3, 3, 1 ]` | agrees |
| Ex 14 | `[index, number of classes of subgroups of that index]` | `[ [ 1, 1 ], [ 3, 1 ], [ 4, 1 ], [ 6, 1 ], [ 12, 1 ] ]` | agrees |
| Ex 15 | `groups of order 12 with >1 subgroup of order 3 are A4` | `[ [ 12, 3 ] ]` | agrees |
| Ex 16 | `n=1..9: A_n has index 2 subgroup?` | `[ false, false, false, false, false, false, false, false, false ]` | agrees |
| Ex 16 | `n=1..7: number of index 2 subgroups of S_n` | `[ 0, 1, 1, 1, 1, 1, 1 ]` | agrees |
| a4-normal-subgroups | `orders of normal subgroups of A4; the order-4 one is V` | `[ [ 12, 4, 1 ], true ]` | agrees |

### Discrepancies

None.

## 10-symmetric-group-s4.md

Checked: 57 claims in 31 units. Not CAS-checkable: 10 units (10 proof).

Not taken: all proofs.

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-diagonals-and-pairings | `number of cube rotations; distinct diagonal perms; image = S4` | `[ 24, 24, true ]` | agrees |
| pair-diagonals-and-pairings | `quarter (-y,x,z); half (-x,-y,z); third (z,x,y); edge half (-x,z,y)` | `[ (1,2,4,3), (1,4)(2,3), (2,3,4), (1,2) ]` | agrees |
| pair-diagonals-and-pairings | `hom: ActDiag(M*N) = ActDiag(M) after ActDiag(N)` | `true` | agrees |
| pair-diagonals-and-pairings | `kinds: [trace, perm cycle type, #fixed diagonals] collected` | `[ [ [ -1, [ 1, 1, 2 ], 2 ], 6 ], [ [ -1, [ 2, 2 ], 0 ], 3 ], [ [ 0, [ 1, 3 ], 1 ], 8 ], [ [ 1, [ 4 ], 0 ], 6 ], [ [ 3, [ 1, 1, 1, 1 ], 4 ], 1 ] ]` | agrees |
| pair-diagonals-and-pairings | `(1 2 3) on splittings: Pi3->?, Pi1->?, Pi2->? (as indices)` | `[ 1, 2, 3 ]` | agrees |
| pair-diagonals-and-pairings | `action on splittings by cycle type: [type, perm on splittings, #fixed]` | `[ [ [ 1, 1, 1, 1 ], [ 1, 1, 1 ] ], [ [ 1, 1, 2 ], [ 1, 2 ] ], [ [ 1, 3 ], [ 3 ] ], [ [ 2, 2 ], [ 1, 1, 1 ] ], [ [ 4 ], [ 1, 2 ] ] ]` | agrees |
| pair-diagonals-and-pairings | `examples: (14)(23), (12), (1234), (123) on splittings` | `[ (), (1,2), (1,3), (1,2,3) ]` | agrees |
| pair-diagonals-and-pairings | `kernel = {e} + double transpositions; each of 6 perms hit by 4` | `[ true, [ [ 4, 6 ] ] ]` | agrees |
| s4 | `order; class sizes; order stats; exponent; \|Z\|` | `[ 24, [ 1, 3, 6, 6, 8 ], [ [ 1, 1 ], [ 2, 9 ], [ 3, 8 ], [ 4, 6 ] ], 12, 1 ]` | agrees |
| s4 | `#subgroups; #classes of subgroups; orders present` | `[ 30, 11, [ 1, 2, 3, 4, 6, 8, 12, 24 ] ]` | agrees |
| s4 | `subgroups of order 6 = point stabilisers, all ~S3; normal orders; derived = A4` | `[ true, true, [ 1, 4, 12, 24 ], true ]` | agrees |
| s4 | `Sylow: #order 8, ~D8; #order 3; \|Aut\|, all inner` | `[ 3, [ "D8", "D8", "D8" ], 4, 24, 24 ]` | agrees |
| s4 | `v1 v2 (RL) and lesson's step-by-step; v2 v3; v3 v1` | `[ true, true, true ]` | agrees |
| s4-cycle-types | `[cycle type, number, order, sign]` | `[ [ [ [ 1, 1, 1, 1 ], 1, 1 ], 1 ], [ [ [ 1, 1, 2 ], 2, -1 ], 6 ], [ [ [ 1, 3 ], 3, 1 ], 8 ], [ [ [ 2, 2 ], 2, 1 ], 3 ], [ [ [ 4 ], 4, -1 ], 6 ] ]` | agrees |
| s4-cycle-types | `centraliser orders of e,(12),(12)(34),(123),(1234)` | `[ 24, 4, 8, 3, 4 ]` | agrees |
| s4-cycle-types | `centralisers as listed` | `[ true, true, true, true ]` | agrees |
| s4-subgroups-of-order-6 | `#order 6, conjugate, cyclic?` | `[ 4, true, false ]` | agrees |
| s4-normal-series | `normal subgroups = 1,V,A4,S4; quotients` | `[ true, "C2 x C2", "C3", "C2" ]` | agrees |
| s4-quotient-by-v4 | `phi surjective; kernel V` | `[ true, true ]` | agrees |
| s4-quotient-by-v4 | `G_x cap V = 1, G_x V = S4 for all x` | `true` | agrees |
| s4-quotient-by-v4 | `sigma in G4: phi(sigma)(Pi_k) = Pi_sigma(k); sigma v_k sigma^-1 = v_sigma(k)` | `true` | agrees |
| s4-cube | `diagonal action injective hom onto S4` | `[ true, true ]` | agrees |
| s4-sylow-subgroups | `P_k = stabiliser of Pi_k = C(v_k); order 8; contain V; pairwise meet V; ~D8` | `[ [ true, true, true ], [ 8, 8, 8 ], true, true, [ "D8", "D8", "D8" ], true ]` | agrees |
| s4-sylow-subgroups | `P3 as listed; = V u (12)V` | `[ true, true ]` | agrees |
| s4-sylow-subgroups | `P3 preserves square 1-3-2-4 (adjacent pairs)` | `true` | agrees |
| s4-sylow-subgroups | `4 subgroups of order 3; <3-cycle fixing x> in G_x` | `[ 4, true ]` | agrees |
| s4-subgroups | `subgroups by order 1,2,3,4,6,8,12,24` | `[ 1, 9, 4, 7, 4, 3, 1, 1 ]` | agrees |
| s4-subgroups | `classes: [order, SD, conjugates, normal]` | `[ [ 1, "1", 1, true ], [ 2, "C2", 3, false ], [ 2, "C2", 6, false ], [ 3, "C3", 4, false ], [ 4, "C2 x C2", 1, true ], [ 4, "C2 x C2", 3, false ], [ 4, "C4", 3, false ...` | agrees |
| s4-subgroups | `listed reps lie in distinct classes` | `11` | agrees |
| eg-s4-series | `derived series sizes; [ (123),(124) ] lesson commutator xyx^-1y^-1` | `[ [ 24, 12, 4, 1 ], (1,2)(3,4) ]` | agrees |
| eg-s4-series | `composition series 1<<v1><V<A4<S4: each normal in next; <v1> conjugates in S4` | `[ true, true, true, true, true, [ 24, 12, 4, 2, 1 ] ]` | agrees |
| eg-s4-series | `V minimal normal in S4` | `true` | agrees |
| eg-s4-semidirect | `G4 -> Aut(V) by conjugation is bijective; S4 ~ AGL(2,2)` | `[ true, true ]` | agrees |
| false-permutations-of-equal-order-are-conjugate | `(12),(12)(34): orders, conjugate?, centraliser orders` | `[ 2, 2, false, 4, 8 ]` | agrees |
| false-isomorphic-subgroups-are-conjugate | `V ~ K ~ V4, conjugate?; <(12)>,<(12)(34)> conjugate?; Aut(S4) all inner` | `[ "C2 x C2", "C2 x C2", false, false, true ]` | agrees |
| false-normal-subgroups-of-sn-have-index-at-most-two | `n=3..6: nontrivial proper normal subgroup orders of S_n` | `[ [ 3 ], [ 12, 4 ], [ 60 ], [ 360 ] ]` | agrees |
| false-involutions-in-sn-are-transpositions | `S4: involutions, transpositions; n with only transpositions (n=1..6)` | `[ 9, 6, [ 2, 3 ] ]` | agrees |
| false-subgroups-of-every-order-means-nilpotent | `S4 has subgroups of all divisor orders; nilpotent?; A4 order 6?; sweep <=48 smallest such non-nilpotent` | `[ true, false, 0, 6 ]` | agrees |
| Ex 01 | `elements of order 3` | `[ (2,3,4), (2,4,3), (1,2,3), (1,2,4), (1,3,2), (1,3,4), (1,4,2), (1,4,3) ]` | agrees |
| Ex 02 | `sigma^2 = e, sigma <> e` | `[ (3,4), (2,3), (2,4), (1,2), (1,2)(3,4), (1,3), (1,3)(2,4), (1,4), (1,4)(2,3) ]` | agrees |
| Ex 03 | `every non-identity element is a cycle or two disjoint transpositions` | `true` | agrees |
| Ex 04 | `(b) G4 cap V; \|G4 V\|` | `[ 1, 24, true ]` | agrees |
| Ex 05 | `(a) order 6? (b) all order-4 normal? (c) all order-12 normal? (d) order-3 elements generate S4? (e) product of two order 4 never order 4?` | `[ false, false, true, false, true ]` | agrees |
| Ex 06 | `subgroups of order 6 = G_x; G4 elements` | `[ true, true ]` | agrees |
| Ex 07 | `all pairs (K,H): K normal in H normal in S4, K not normal in S4; = (<v_k>, V)` | `[ 3, true ]` | agrees |
| Ex 08 | `(-x,z,y) acts as; rotations acting as (12)(34)` | `[ (1,2), [ [ [ 1, 0, 0 ], [ 0, -1, 0 ], [ 0, 0, -1 ] ] ] ]` | agrees |
| Ex 08 | `(0,1,1) is midpoint of (-1,1,1)-(1,1,1); axis fixed by the matrix` | `[ [ 0, 1, 1 ], [ 0, 1, 1 ] ]` | agrees |
| Ex 09 | `N(<(123)>) = G4; conjugates; N(<(1234)>) = P2 as listed; conjugates` | `[ true, 4, true, true, 3 ]` | agrees |
| Ex 10 | `(C) lesson commutator (12)(13)(12)^-1(13)^-1 = ((12)(13))^2 = (123)` | `[ (1,2,3), (1,2,3) ]` | agrees |
| Ex 10 | `(F) every transposition a commutator?; (G) every element of A4 a commutator in S4?` | `[ false, true ]` | agrees |
| Ex 10 | `orders of A..E with E last and C before D` | `12` | agrees |
| Ex 11 | `n2; normal orders; (12) conj by (23) in P3?` | `[ 3, [ 1, 4, 12, 24 ], (1,3), false ]` | agrees |
| Ex 12 | `homs S4 -> S3; surjective` | `[ 10, 6 ]` | agrees |
| Ex 13 | `SL(2,3) ~ S4?; \|Z(SL(2,3))\|; #involutions` | `[ false, 2, 1 ]` | agrees |
| Ex 14 | `index-2 subgroups of S4` | `1` | agrees |
| Ex 15 | `(c) #pair splittings, #triple splittings, kernel sizes` | `[ 15, 10, 1, 1 ]` | agrees |
| Ex 15 | `(a)/(b) n=2..7: n where S_n has a homomorphism to S_m (m<n) with image of size > 2` | `[ 4 ]` | agrees |

### Discrepancies

None.

## 11-a5-and-s5.md

Checked: 60 claims in 35 units. Not CAS-checkable: 12 units (12 proof).

Not taken: all proofs.

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-class-sums-in-a4-and-a5 | `A4: class sizes, sums, sums dividing 12` | `[ [ 1, 3, 4, 4 ], [ 1, 4, 5, 8, 9, 12 ], [ 1, 4, 12 ] ]` | agrees |
| pair-class-sums-in-a4-and-a5 | `A5: class sizes, sums, sums dividing 60` | `[ [ 1, 12, 12, 15, 20 ], [ 1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60 ], [ 1, 60 ] ]` | agrees |
| pair-class-sums-in-a4-and-a5 | `S5: e + double transpositions + 5-cycles: size; subgroup?` | `[ 40, false ]` | agrees |
| a5 | `order; generated by (123),(12345); any order-3 with any order-5 generates` | `[ 60, 60, true ]` | agrees |
| a5 | `class sizes; order stats; exponent; \|Z\|; normal; derived = A5` | `[ [ 1, 12, 12, 15, 20 ], [ [ 1, 1 ], [ 2, 15 ], [ 3, 20 ], [ 5, 24 ] ], 30, 1, [ 60, 1 ], true ]` | agrees |
| a5 | `#subgroups; [order, #classes of that order]` | `[ 59, [ [ 1, 1 ], [ 2, 1 ], [ 3, 1 ], [ 4, 1 ], [ 5, 1 ], [ 6, 1 ], [ 10, 1 ], [ 12, 1 ], [ 60, 1 ] ] ]` | agrees |
| a5 | `maximal subgroups (order, SD) collected` | `[ [ [ 6, "S3" ], 10 ], [ [ 10, "D10" ], 6 ], [ [ 12, "A4" ], 5 ] ]` | agrees |
| a5 | `Sylow: #order 4 (SD), #order 3, #order 5` | `[ 5, [ "C2 x C2" ], 10, 6 ]` | agrees |
| a5 | `\|Aut(A5)\|, Aut ~ S5, PSL(2,5) ~ A5; simple groups of order 60 / below 60` | `[ 120, true, true, [ [ 60, 5 ] ], [ ] ]` | agrees |
| s5 | `generated by (12),(12345); class sizes; order stats; exponent; \|Z\|` | `[ 120, [ 1, 10, 15, 20, 20, 24, 30 ], [ [ 1, 1 ], [ 2, 25 ], [ 3, 20 ], [ 4, 30 ], [ 5, 24 ], [ 6, 20 ] ], 60, 1 ]` | agrees |
| s5 | `normal orders; derived = A5; S5/A5` | `[ [ 1, 60, 120 ], true, "C2" ]` | agrees |
| s5 | `#subgroups, #classes; counts by order 1,2,3,4,5,6,8,10,12,20,24,60,120` | `[ 156, 19, [ 1, 25, 10, 35, 6, 30, 15, 6, 15, 6, 5, 1, 1 ] ]` | agrees |
| s5 | `divisors of 120 that are not subgroup orders` | `[ 15, 30, 40 ]` | agrees |
| s5 | `maximal subgroups by order (count)` | `[ [ 12, 10 ], [ 20, 6 ], [ 24, 5 ], [ 60, 1 ] ]` | agrees |
| s5 | `maximal of order 12 = stabilisers of 2-sets` | `true` | agrees |
| s5 | `Sylow: order 8, 3, 5; \|Aut\|, all inner` | `[ 15, 10, 6, 120, 120 ]` | agrees |
| s5 | `order 20: each = normaliser of a Sylow 5, transitive; order 24 = point stabilisers ~ S4` | `[ true, true, true ]` | agrees |
| s5-classes | `[cycle type, order, sign, centraliser order]: number` | `[ [ [ [ 1, 1, 1, 1, 1 ], 1, 1, 120 ], 1 ], [ [ [ 1, 1, 1, 2 ], 2, -1, 12 ], 10 ], [ [ [ 1, 1, 3 ], 3, 1, 6 ], 20 ], [ [ [ 1, 2, 2 ], 2, 1, 8 ], 15 ], [ [ [ 1, 4 ], 4, ...` | agrees |
| s5-classes | `centralisers: (12) = <(12)> x Sym{3,4,5}; (12)(34) = <(12),(34),(13)(24)>; (123) = <(123),(45)>; others cyclic` | `[ true, true, 8, true, true ]` | agrees |
| a5-classes | `class of x and of x^2 in A5: sizes; x^2` | `[ 12, 12, (1,3,5,2,4) ]` | agrees |
| a5-classes | `centralisers in A5 of (12)(34), (123), x` | `[ true, true, true ]` | agrees |
| a5-classes | `x conj in A5 to x^4, x^2, x^3?; (2354) x (2354)^-1 = x^2?; all such sigma odd` | `[ true, false, false, true, true ]` | agrees |
| a5-missing-subgroup-orders | `subgroups of order 15, 20, 30` | `[ 0, 0, 0 ]` | agrees |
| a5-subgroups | `counts by order 1,2,3,4,5,6,10,12,60; one class per order` | `[ [ 1, 15, 10, 5, 6, 10, 6, 5, 1 ], true ]` | agrees |
| a5-subgroups | `order 4: identity + double transpositions fixing i; order 6: <(a b p),(a b)(q r)> = N(<(abp)>); order 10 = N(P5); order 12 = point stabilisers` | `[ true, true, true, true, true ]` | agrees |
| a5-automorphisms | `S5 -> Aut(A5) by conjugation: image size; (12) inner?` | `[ 120, false ]` | agrees |
| s5-normal-subgroups-and-subgroups | `index-2 subgroups; #order 20; N(<(12345)>) = <(12345),(1243)>` | `[ 1, 6, true ]` | agrees |
| s5-normal-subgroups-and-subgroups | `(12345) = i->i+1, (1243) = i->2i (labels mod 5, 5 for 0); group = affine maps` | `[ true, true, true ]` | agrees |
| eg-a5-generated-by-orders-three-and-five | `(123)(345) RL; <(123),(345)>; <(12345),(25)(34)>; <(123),(234)>` | `[ (1,2,3,4,5), 60, 10, 12 ]` | agrees |
| eg-s5-series | `derived series sizes S5; A5 solvable?; composition series of S5 sizes; S4 derived series` | `[ [ 120, 60 ], false, [ 120, 60, 1 ], [ 24, 12, 4, 1 ] ]` | agrees |
| a5-icosahedron | `phi^2 = phi+1; 12 vertices; each has 5 neighbours (edge^2 = 4); all pairwise distances` | `[ true, 12, [ 5 ], 3 ]` | agrees |
| a5-icosahedron | `\|G\| (all rotations preserving vertices; candidates from images of an edge); kinds by trace` | `[ 60, 60, [ [ "fifth", 12 ], [ "half", 15 ], [ "id", 1 ], [ "third", 20 ], [ "two-fifths", 12 ] ] ]` | agrees |
| a5-icosahedron | `#edges, #edge axes, #perpendicular triples, partition of axes` | `[ 30, 15, 5, true ]` | agrees |
| a5-icosahedron | `action on triples: hom (RL), injective, image = A5` | `[ true, 60, true ]` | agrees |
| a5-icosahedron | `#faces; each triple: #face centres c with \|c.u\| equal for the 3 axis vectors u (cube corners)` | `[ 20, [ 8, 8, 8, 8, 8 ] ]` | agrees |
| eg-icosahedron-classes-by-angle | `classes of G: [size, trace kinds]` | `[ [ 1, [ "id" ] ], [ 20, [ "third" ] ], [ 12, [ "fifth" ] ], [ 12, [ "two-fifths" ] ], [ 15, [ "half" ] ] ]` | agrees |
| Ex 15 | `kind -> [cycle type on triples, #fixed triples]` | `[ [ "fifth", [ 5 ], 0 ], [ "half", [ 1, 2, 2 ], 1 ], [ "id", [ 1, 1, 1, 1, 1 ], 5 ], [ "third", [ 1, 1, 3 ], 2 ], [ "two-fifths", [ 5 ], 0 ] ]` | agrees |
| false-simple-groups-have-prime-order | `A5 simple; orders of proper nontrivial subgroups; any normal?` | `[ true, [ 2, 3, 4, 5, 6, 10, 12 ] ]` | agrees |
| false-derived-subgroup-is-always-proper | `ab (RL); aba^-1b^-1 (RL) = (ab)^2; A5' = A5` | `[ (1,3,2), (1,2,3), (1,2,3), true ]` | agrees |
| false-five-cycles-form-one-class-in-a5 | `x, x^2 conjugate in A5?; C_S5(x) = <x> has no odd element` | `[ false, true ]` | agrees |
| false-all-proper-subgroups-solvable-means-solvable | `all proper subgroups of A5 solvable; A5 solvable?` | `[ true, false ]` | agrees |
| false-automorphisms-fix-each-class | `(12) x (12)^-1; lies in class of x^2 in A5?` | `[ (1,3,4,5,2), true, false ]` | agrees |
| Ex 01 | `C_S5((12)(34)); those in A5` | `[ [ (), (3,4), (1,2), (1,2)(3,4), (1,3)(2,4), (1,3,2,4), (1,4,2,3), (1,4)(2,3) ], [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ] ]` | agrees |
| Ex 02 | `#sigma^k = e, k=2,3,4,6` | `[ 26, 21, 56, 66 ]` | agrees |
| Ex 03 | `(a) A5 order 6 (b) S5 order 6 (c) A5 order 4 (d) involutions of A5 fix exactly one point` | `[ false, true, false, true ]` | agrees |
| Ex 04 | `conjugate to x in A5: (13254),(12354),(24153),(12435)` | `[ true, false, true, false ]` | agrees |
| Ex 05 | `(a) every element of A5 a square in A5 (b) in S5` | `[ false, true ]` | agrees |
| Ex 06 | `H elements as listed; ~S3; fixes no point; conjugate to Sym{1,2,3}?` | `[ true, "S3", true, false ]` | agrees |
| Ex 07 | `class sizes S5; N (size 40) closed?; normal subgroups of order 40` | `[ [ 1, 10, 15, 20, 20, 24, 30 ], false, 0 ]` | agrees |
| Ex 08 | `A: (123)(345), (345)(123) (RL); F: every element of A5 a square in A5?; E: \|A5/A5'\|` | `[ (1,2,3,4,5), (1,2,4,5,3), false, 1 ]` | agrees |
| Ex 09 | `#perms preserving {1,2},{3,4,5}; #even; A5 subgroups of order 12 with no fixed point` | `[ 12, 6, 0 ]` | agrees |
| Ex 10 | `15 double transpositions generate A5` | `true` | agrees |
| Ex 11 | `A5: subgroups of index 2,3,4; number of all homs A5 -> S4` | `[ [ 0, 0, 0 ], 1 ]` | agrees |
| Ex 12 | `orders of subgroups of S5` | `[ 1, 2, 3, 4, 5, 6, 8, 10, 12, 20, 24, 60, 120 ]` | agrees |
| Ex 13 | `#homs A5 -> S5, S5 -> A5` | `[ 121, 16 ]` | agrees |
| Ex 14 | `#order 24 in S5; = point stabilisers; ~S4` | `[ 5, true, [ "S4" ] ]` | agrees |
| Ex 16 | `transitive; faithful; stabiliser order; image fixes a point?; conjugate in S6 to point stabiliser?` | `[ true, true, 20, false, false ]` | agrees |
| Ex 16 | `image of (12): cycle type; image of 3-cycle; image of 5-cycle; image of A5 in A6, transitive` | `[ [ 2, 2, 2 ], [ 3, 3 ], [ 1, 5 ], true, true ]` | agrees |
| Ex 16 | `involutions of N(<x>): all double transpositions, 5 of them` | `[ [ [ [ 1, 2, 2 ], 5 ] ] ]` | agrees |
| a5-normal-subgroups | `A5: orders of normal subgroups; derived subgroup order; kernels of homs A5 -> S5 (sizes)` | `[ [ 60, 1 ], 60, [ 1, 60 ] ]` | agrees |

### Discrepancies

None.

## 12-small-nonabelian-semidirect-products.md

Checked: 55 claims in 34 units. Not CAS-checkable: 9 units (9 proof).

Not taken: all proofs. The Heisenberg-group statements for a general odd prime $p$ were computed for $p = 3, 5$ only (and $p = 2$ for contrast).

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-affine-maps-mod-7-and-mod-5 | `case 1: m^-1 = x->4x; m t m^-1 = t^2; \|<t,m>\| = 21; elements = {cx+k : c in {1,2,4}}` | `[ true, true, 21, true, true ]` | agrees |
| pair-affine-maps-mod-7-and-mod-5 | `case 2: 20 maps closed; m_c t_s m_c^-1 = t_cs; m_2 cycles t1->t2->t4->t3` | `[ 20, true, [ 2, 4, 3, 1 ] ]` | agrees |
| pair-affine-maps-mod-7-and-mod-5 | `F1: f_{c,k} f_{c',k'} = f_{cc', ck'+k} (p=5,7)` | `true` | agrees |
| c7-c3 | `a = (0..6) i.e. GAP (1,...,7); b = (1 2 4)(3 6 5) i.e. GAP (2,3,5)(4,7,6)` | `[ true, true ]` | agrees |
| c7-c3 | `\|G\|; ord a, ord b; b a b^-1 = a^2; non-abelian groups of order 21 ~ G` | `[ 21, 7, 3, true, [ true ] ]` | agrees |
| f20 | `t = (0 1 2 3 4) -> GAP (1,2,3,4,5); m = (1 2 4 3) -> GAP (2,3,5,4); m acts on T with order 4; holomorph of C5` | `[ true, true, 4, true ]` | agrees |
| affine-group-of-fp | `p=2..13: p(p-1) distinct; inverse formula; F3; F4; fixed point and order of c<>1 maps` | `[ [ 2, true, true, true, true, true ], [ 3, true, true, true, true, true ], [ 5, true, true, true, true, true ], [ 7, true, true, true, true, true ], [ 11, true, true,...` | agrees |
| affine-group-of-fp | `p=5,7,11,13: G_U for each d` | `p-1: order pd, nonabelian iff d>1; T normal, quotient ~ F_p^x \| [ true, true, true, true ]` | agrees |
| c7-c3-data-sheet | `ba = a^2 b; orders: a^i (i<>0), a^i b, a^i b^2` | `[ true, [ 7 ], [ 3 ], [ 3 ] ]` | agrees |
| c7-c3-data-sheet | `order stats; class sizes; Z; derived = <a>, quotient; #subgroups; #normal` | `[ [ [ 1, 1 ], [ 3, 14 ], [ 7, 6 ] ], [ 1, 3, 3, 7, 7 ], 1, true, "C3", 10, 3 ]` | agrees |
| c7-c3-data-sheet | `classes as listed` | `true` | agrees |
| c7-c3-data-sheet | `order-3 subgroups = <a^i b> = point stabilisers` | `[ true, true ]` | agrees |
| f20-data-sheet | `f_{2^j,k} = t^k m^j; orders by multiplier c=1(k<>0),2,3,4` | `[ true, [ [ 5 ], [ 4 ], [ 4 ], [ 2 ] ] ]` | agrees |
| f20-data-sheet | `order stats; class sizes; classes = T\e and multiplier classes; Z; derived = T; quotient` | `[ [ [ 1, 1 ], [ 2, 5 ], [ 4, 10 ], [ 5, 4 ] ], [ 1, 4, 5, 5, 5 ], true, 1, true, "C4" ]` | agrees |
| f20-data-sheet | `#subgroups; by order; order-4 all cyclic = point stabilisers; D ~ D5; normal subgroups = 1,T,D,F20` | `[ 14, [ [ 1, 1 ], [ 2, 5 ], [ 4, 5 ], [ 5, 1 ], [ 10, 1 ], [ 20, 1 ] ], true, true, "D10", true, true ]` | agrees |
| f20-not-dicyclic | `\|Z(F20)\|, \|Z(Dic5)\|, involutions F20, Dic5; F20 ~ Dic5?` | `[ 1, 2, 5, 1, false ]` | agrees |
| heisenberg-p | `p=2,3,5: H1 product rule; inverse; group order; conj of U(0,b,c) by U(1,0,0) = U(0,b,c+b)` | `[ [ 2, true, true, 8, true, true ], [ 3, true, true, 27, true, true ], [ 5, true, true, 125, true, true ] ]` | agrees |
| heisenberg-p | `H_2 ~ D4` | `true` | agrees |
| heisenberg-p-data-sheet | `p=2,3,5: [x,y] = U(0,0,ab'-a'b); Z = Z0; H' = Z0; H/Z ~ Cp^2; #classes = p^2+p-1; class of x not in Z0 = xZ0` | `[ [ [ 2, true, true, true, true, true, true ] ], [ [ 3, true, true, true, true, true, true ] ], [ [ 5, true, true, true, true, true, true ] ] ]` | agrees |
| heisenberg-p-exponent | `p=2,3,5,7: power formula n=0..2p` | `true` | agrees |
| heisenberg-p-exponent | `p=3,5,7 exponent p; p=2: order-4 elements, others` | `[ [ 3, 5, 7 ], [ [ 1, 1, 0 ], [ 1, 1, 1 ] ], [ [ 1, 1 ], [ 2, 5 ], [ 4, 2 ] ] ]` | agrees |
| eg-order-21-in-s7 | `(1 2 4)(5 3 6) = b; ba (RL) = (0 2 6)(1 4 3) -> GAP (1,3,7)(2,5,4); a^2 b (RL)` | `[ true, (1,3,7)(2,5,4), true, true, [ 2, 2 ] ]` | agrees |
| eg-order-21-in-s7 | `fixed point of ba; order` | `[ [ 5 ], 3 ]` | agrees |
| eg-order-21-in-s7 | `LR: ba = first b then a = GAP b*a; a^2 b LR = GAP a^2*b; as maps; equal?; ab LR = b a^2 LR?` | `[ (1,2,4)(3,6,5), [ 2, 1 ], (1,5,6)(2,7,3), [ 2, 4 ], false, true, true ]` | agrees |
| eg-order-21-in-s7 | `LR maps as listed: (0 1 3)(2 5 4) and (0 4 5)(1 6 2)` | `[ true, true ]` | agrees |
| eg-dihedral-inside-affine-group | `p=3..13 odd: G_{+-1} ~ D_p; s r s^-1 = r^-1; reflections x->-x+k fix k/2` | `[ [ true, true, true ], [ true, true, true ], [ true, true, true ], [ true, true, true ], [ true, true, true ] ]` | agrees |
| eg-dihedral-inside-affine-group | `p=5: D order stats; p=7: \|D7\|, \|Aff(F7)\|, D7 cap G21` | `[ [ [ 1, 1 ], [ 2, 5 ], [ 5, 4 ] ], 14, 42, true ]` | agrees |
| eg-heisenberg-and-elementary-abelian | `H3 and C3^3: order stats; #classes` | `[ [ [ 1, 1 ], [ 3, 26 ] ], [ [ 1, 1 ], [ 3, 26 ] ], 11, 27 ]` | agrees |
| eg-heisenberg-and-elementary-abelian | `order 16: pairs of non-isomorphic groups with the same order statistics exist` | `true` | agrees |
| false-odd-order-groups-are-abelian | `ab = f_{2,1}, ba = f_{2,2} (RL); smallest odd order of a non-abelian group (sweep <= 75)` | `[ [ 2, 1 ], [ 2, 2 ], true, 21 ]` | agrees |
| false-exponent-p-means-abelian | `U(1,0,0)U(0,1,0), U(0,1,0)U(1,0,0) in H3; exponent` | `[ [ 1, 1, 1 ], [ 1, 1, 0 ], 3 ]` | agrees |
| false-exponent-p-means-abelian | `groups with x^2 = e for all x are abelian (sweep 2-groups <= 64)` | `true` | agrees |
| false-nontrivial-semidirect-products-of-same-factors-are-isomorphic | `C7 x\| C3 via 2 and via 4 isomorphic?; C5 x\| C4 via 2, via 3, via 4: IdGroups` | `[ true, [ [ 20, 3 ], [ 20, 3 ], [ 20, 1 ] ], [ 20, 3 ], [ 20, 1 ] ]` | agrees |
| false-nontrivial-semidirect-products-of-same-factors-are-isomorphic | `C8 x\| C2 via 3, 5, 7: order counts 1,2,4,8 and SD` | `[ [ 3, [ 1, 5, 6, 4 ], "QD16" ], [ 5, [ 1, 3, 4, 8 ], "C8 : C2" ], [ 7, [ 1, 9, 2, 4 ], "D16" ] ]` | agrees |
| false-faithful-action-gives-trivial-centre | `\|Z(D4)\|, r^2 central; \|Z(H_p)\| p=2,3,5; \|Z(S3)\|, \|Z(G21)\|, \|Z(F20)\|` | `[ 2, [ 2, 3, 5 ], 1, 1, 1 ]` | agrees |
| false-normal-subgroup-of-prime-order-is-central | `<a> normal in G21, central?; T normal in F20, central?; image of G21 in Aut(<a>)` | `[ true, false, true, false, [ 1, 2, 4 ] ]` | agrees |
| false-normal-subgroup-of-prime-order-is-central | `sweep \|G\| <= 60: normal subgroup of order the smallest prime divisor is central` | `true` | agrees |
| Ex 01 | `(a) a^3 b a^5 b^2 (b) (ab)^3 (c) b^2 a b as [i,j]` | `[ [ 6, 0 ], [ 0, 0 ], [ 4, 0 ] ]` | agrees |
| Ex 02 | `(a) fixed points (b) f^2, f^3, f^4 as [c,k]; order (c) s with f = t_s m_2 t_s^-1` | `[ [ 2 ], [ [ 4, 4 ], [ 3, 1 ], [ 1, 0 ] ], 4, [ 2 ] ]` | agrees |
| Ex 03 | `xy, yx, x^-1, y^-1, [x,y]; xy = [x,y] yx` | `[ [ 0, 1, 0 ], [ 0, 1, 2 ], [ 2, 0, 1 ], [ 1, 2, 2 ], [ 0, 0, 1 ], true ]` | agrees |
| Ex 04 | `(a) a~a^2 (b) a~a^-1 (c) b~b^2 in G21` | `[ true, false, false ]` | agrees |
| Ex 05 | `smallest odd order of a non-abelian group (sweep <= 75)` | `21` | agrees |
| Ex 06 | `F20 has subgroup ~ (a) D5 (b) C10 (c) V4` | `[ true, false, false ]` | agrees |
| Ex 07 | `(a) g in G21 with g a g^-1 = a^-1? (b) (1 6)(2 5)(3 4) -> GAP (2,7)(3,6)(4,5) works, = x->-x (c) \|N_S7(<a>)\|, = affine maps` | `[ false, true, true, 42, true ]` | agrees |
| Ex 08 | `p=3,5: U^n U = U((n+1)a,(n+1)b, nc + C(n,2)ab + c + nab)` | `true` | agrees |
| Ex 09 | `C: x U(0,1,0) and U(0,1,0) x for x=U(1,2,0) (p=3); D: U(0,b,c)U(1,0,0), U(1,0,0)U(0,b,c) for b=1,c=2` | `[ [ 1, 0, 1 ], [ 1, 0, 0 ], [ 1, 1, 2 ], [ 1, 1, 0 ] ]` | agrees |
| Ex 10 | `Aut(Z/5) cyclic of order 4 gen by 2; F20 ~ Dic5?` | `[ true, 4, false ]` | agrees |
| Ex 11 | `<a,b` | `a^7, b^3, b a b^-1 = a^4> order; ~ G21 (b a b^-1 written as GAP word b*a*b^-1 in an abstract group) \| true` | agrees |
| Ex 12 | `F20 sharply 2-transitive on F5` | `[ true, true ]` | agrees |
| Ex 13 | `H3: subgroups by order 1,3,9,27; total; #normal; normal = 1, Z, order 9, H3` | `[ [ 1, 13, 4, 1 ], 19, 7, [ [ 1, 1 ], [ 3, 1 ], [ 9, 4 ], [ 27, 1 ] ] ]` | agrees |
| Ex 14 | `\|N_S5(<(0 1 2 3 4)>)\|; = F20` | `[ 20, true ]` | agrees |
| Ex 15 | `(a) #classes for (5,1),(5,2),(5,4),(7,2),(7,3),(7,6)` | `[ 5, 4, 5, 5, 5, 7 ]` | agrees |
| Ex 15 | `(b) formula (p-1)/d + d and class sizes, p <= 31` | `true` | agrees |
| Ex 15 | `(d) p=5,7,13: d giving fewest classes` | `[ [ 5, [ 2 ] ], [ 7, [ 2, 3 ] ], [ 13, [ 3, 4 ] ] ]` | agrees |
| Ex 16 | `p=3,5,7: non-abelian groups of order p^3 with exponent p are ~ H_p` | `[ [ true ], [ true ], [ true ] ]` | agrees |

### Discrepancies

None.

## 13-matrix-groups-over-small-fields.md

Checked: 54 claims in 38 units. Not CAS-checkable: 15 units (1 definition, 14 proof).

Not taken: the definition of $GL_2(\mathbb{F}_3)$ and all proofs. Exercise 14's conjecture ($u \sim u^{-1}$ in $SL_2(\mathbb{F}_p)$ iff $p \equiv 1 \bmod 4$) was swept over odd primes $p \le 31$; its proof is not CAS-checkable.

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-four-lines-and-seven-vectors | `case 1: 8 nonzero vectors, 4 lines; matrices fixing every line = +-I; u acts as (2 3 4)` | `[ 8, 4, true, (2,3,4) ]` | agrees |
| pair-four-lines-and-seven-vectors | `case 1: u(1,1) = -(1,-1); u(1,-1) = (0,-1)` | `[ true, true ]` | agrees |
| pair-four-lines-and-seven-vectors | `case 2: \|GL3(F2)\| = 7*6*4; fixing all 7 vectors = I only; image in S7 order; preserves the 7 planes {v,w,v+w}` | `[ 168, 168, 1, 168, true, 7 ]` | agrees |
| pair-four-lines-and-seven-vectors | `GL2(F3)/{+-I} ~ S4 via pi; pi hom (RL)` | `[ 24, true ]` | agrees |
| sl2-f3 | `\|GL2(F3)\| = (9-1)(9-3); \|SL2(F3)\|; index; c = ab; dets` | `[ 48, 48, 24, 2, true, true ]` | agrees |
| psl2-f7 | `\|SL2(F7)\| = (49-1)(49-7)/6; centre = {+-I}; \|PSL2(F7)\|` | `[ 336, 336, true, 168 ]` | agrees |
| psl2-f7 | `kernel of projective action = {+-I}; \|image\|; det of named matrices` | `[ true, 168, [ Z(7)^0, Z(7)^0, Z(7)^0 ] ]` | agrees |
| two-by-two-normal-form | `p=2,3,5: same trace and det, non-scalar => conjugate in GL; \|C_GL(g)\| = #(al,be) with det != 0; \|C_SL(g)\| formula when det 1` | `[ true, true, true ]` | agrees |
| sl2-trace-count | `p=2..13: #SL2 with trace s = p^2-p, p^2, p^2+p by #roots of x^2-sx+1` | `true` | agrees |
| sl2-f3-data-sheet | `[trace, order]: count` | `[ [ [ -1, 1 ], 1 ], [ [ -1, 3 ], 8 ], [ [ 0, 4 ], 6 ], [ [ 1, 2 ], 1 ], [ [ 1, 6 ], 8 ] ]` | agrees |
| sl2-f3-data-sheet | `order stats; class sizes; centre; derived = Q; quotient; central quotient` | `[ [ [ 1, 1 ], [ 2, 1 ], [ 3, 8 ], [ 4, 6 ], [ 6, 8 ] ], [ 1, 1, 4, 4, 4, 4, 6 ], true, true, "C3", "A4" ]` | agrees |
| sl2-f3-data-sheet | `class of u as listed; class of u^-1 = inverses` | `[ true, true, [ 4, 4, 4, 4, 6 ], 4 ]` | agrees |
| sl2-f3-data-sheet | `#subgroups; by order; order-6 all cyclic; order-4 = <a>,<b>,<c>; normal = 1, Z, Q, G` | `[ 15, [ [ 1, 1 ], [ 2, 1 ], [ 3, 4 ], [ 4, 3 ], [ 6, 4 ], [ 8, 1 ], [ 24, 1 ] ], true, true, true ]` | agrees |
| sl2-f3-quaternion-subgroup | `elements of order` | `4 = Q; Q ~ Q8; only subgroup of order 8; A->a,B->b,C->c respects BA=-C etc. \| [ true, true, 1, [ true, true, true, true, true, true, true ] ]` | agrees |
| sl2-f3-not-s4 | `#order 3 subgroups SL, S4; involutions; centre sizes; ~?` | `[ 4, 4, 1, 9, 2, false ]` | agrees |
| sl2-f3-no-subgroup-of-order-12 | `subgroups of order 12` | `0` | agrees |
| gl2-f3-data-sheet | `per class rep d,u,-u,a,h,h^-1: [charpoly, size, order, det, pi cycle type]` | `[ [ x^2-Z(3)^0, 12, 2, -1, [ 1, 1, 2 ] ], [ x^2+x+Z(3)^0, 8, 3, 1, [ 1, 3 ] ], [ x^2-x+Z(3)^0, 8, 6, 1, [ 1, 3 ] ], [ x^2+Z(3)^0, 6, 4, 1, [ 2, 2 ] ], [ x^2-x-Z(3)^0, ...` | agrees |
| gl2-f3-data-sheet | `non-scalar conjugate iff same charpoly; order stats; class sizes; centre; derived = SL` | `[ true, [ [ 1, 1 ], [ 2, 13 ], [ 3, 8 ], [ 4, 6 ], [ 6, 8 ], [ 8, 12 ] ], [ 1, 1, 6, 6, 6, 8, 8, 12 ], 2, true ]` | agrees |
| gl2-f3-data-sheet | `normal subgroups = 1, Z, Q, SL, G; #subgroups; by order; #containing -I` | `[ true, 55, [ [ 1, 1 ], [ 2, 13 ], [ 3, 4 ], [ 4, 9 ], [ 6, 12 ], [ 8, 7 ], [ 12, 4 ], [ 16, 3 ], [ 24, 1 ], [ 48, 1 ] ], 30 ]` | agrees |
| gl2-f3-acts-on-four-lines | `kernel {+-I}; image S4; pi(SL) = A4; pi(Q) = V` | `[ true, true, true, true ]` | agrees |
| gl2-f3-not-a-direct-product | `\|Z(GL)\|, \|Z(SLxC2)\|; order-8 elements in GL, SLxC2, S4xC2; GL ~ either?` | `[ 2, 4, 12, 0, 0, false ]` | agrees |
| psl2-f7-classes-and-simplicity | `classes of PSL2(7): [size, order, trace^2 mod 7 of preimages]` | `[ [ 1, 1, [ 4 ] ], [ 21, 2, [ 0 ] ], [ 24, 7, [ 4 ] ], [ 24, 7, [ 4 ] ], [ 42, 4, [ 2 ] ], [ 56, 3, [ 1 ] ] ]` | agrees |
| psl2-f7-classes-and-simplicity | `reps: tr 1 elt order 3; tr 3 elt order 4; t order 7; t, t^-1 in distinct classes; t,t^2,t^4 vs t^3,t^5,t^6` | `[ 3, 4, 7, false, [ true, true, false, true, false, false ] ]` | agrees |
| psl2-f7-classes-and-simplicity | `order stats; simple; class sums dividing 168` | `[ [ [ 1, 1 ], [ 2, 21 ], [ 3, 56 ], [ 4, 42 ], [ 7, 48 ] ], true, [ 1, 168 ] ]` | agrees |
| psl2-f7-presentation | `\|P\|; relations hold for t,m,w; tau->t, mu->m, omega->w bijective` | `[ 168, [ (), (), true, (), (), () ], true ]` | agrees |
| psl2-f7-presentation | `normal forms tau^i mu^j and tau^i mu^j omega tau^k distinct and exhaustive` | `168` | agrees |
| psl2-f7-fano-model | `t->T, m->M, w->W extends to an isomorphism; GL3(F2) simple; order stats` | `[ true, true, [ [ 1, 1 ], [ 2, 21 ], [ 3, 56 ], [ 4, 42 ], [ 7, 48 ] ] ]` | agrees |
| psl2-f7-fano-model | `T,M,W satisfy the relations` | `[ true, true, true, true, true, true ]` | agrees |
| eg-sl2-f3-as-q8-by-c3 | `tr r, det r, order r; r a r^-1 = b, r b r^-1 = c, r c r^-1 = a; Q<r> = G; Z(Q8 x C3)` | `[ true, 3, true, true, true, 24, 6 ]` | agrees |
| false-order-24-with-four-subgroups-of-order-three-is-s4 | `N(<u>) = {+-I,+-u,+-u^-1}; intersection of normalisers of order-3 subgroups; image of the action` | `[ true, true, 12 ]` | agrees |
| false-gl-is-sl-times-scalars | `GL2(F3): det(-I); SL.scalars order; GL3(F3) = SL x scalars?; (n,q) sweep vs gcd(n,q-1)=1` | `[ Z(3)^0, 24, true, true ]` | agrees |
| false-simple-groups-are-cyclic-or-alternating | `168 = n!/2 for some n?; orders of non-abelian simple groups <= 200 (SimpleGroupsIterator)` | `[ false, [ 60, 168 ] ]` | agrees |
| false-elements-of-simple-groups-are-conjugate-to-their-inverses | `t ~ t^-1 in PSL2(7)?; (2 5)(3 4) (12345) (2 5)(3 4)^-1 = (12345)^-1; every element of A5 conj to inverse; sqrt(-1) in F7? F5?` | `[ false, true, true, false, true ]` | agrees |
| false-elements-of-simple-groups-are-conjugate-to-their-inverses | `p=3,5,7,11,13: u ~ u^-1 in SL2(p)? (Ex 14 conjecture p = 1 mod 4)` | `[ [ 3, false, 3 ], [ 5, true, 1 ], [ 7, false, 3 ], [ 11, false, 3 ], [ 13, true, 1 ] ]` | agrees |
| Ex 14 | `odd primes p<=31: u ~ u^-1 in SL2(p) iff p = 1 mod 4` | `true` | agrees |
| false-psl2-always-simple | `PSL2(3): class sizes; simple?; ~A4; PSL2(2) order, normal subgroup of order 3; PSL2(q) simple for q=4,5,7,8,9,11` | `[ [ 1, 3, 4, 4 ], false, true, 6, true, [ true, true, true, true, true, true ] ]` | agrees |
| false-psl2-always-simple | `PSL2(3): image of Q is the normal subgroup of order 4` | `true` | agrees |
| Ex 01 | `A1..A4: [order, det]` | `[ [ 8, -1 ], [ 2, -1 ], [ 6, 1 ], [ 8, -1 ] ]` | agrees |
| Ex 02 | `det 1, trace 0 over F3: = +-a, +-b, +-c; squares` | `[ true, true ]` | agrees |
| Ex 03 | `(a) GL order 8 (b) SL order 8 (c) every order-4 element of GL has det 1` | `[ true, false, true ]` | agrees |
| Ex 04 | `diag(x,y) fixing L3 forces x=y` | `true` | agrees |
| Ex 05 | `C_GL(u) = C_SL(u) = {+-I,+-u,+-u^-1}; class sizes; u ~ u^-1 in GL (by d), in SL` | `[ true, true, 8, 4, true, false ]` | agrees |
| Ex 06 | `non-abelian groups of order 24 with one involution, not SL2(3)` | `[ "C3 : C8", "C3 : Q8", "C3 x Q8" ]` | agrees |
| Ex 06 | `Q8xC3, Dic6, C3 x\| C8 in that list (IdGroups)` | `[ [ 24, 11 ], [ 24, 4 ], [ [ 24, 1 ] ] ]` | agrees |
| Ex 07 | `p=3,5,7,11: involutions of SL2(p); V4 subgroups` | `[ [ 3, true, 0 ], [ 5, true, 0 ], [ 7, true, 0 ], [ 11, true, 0 ] ]` | agrees |
| Ex 08 | `lines: -I = a^2; x = (x^2)^2 for order-3 x; -x has order 6` | `[ true, true ]` | agrees |
| Ex 09 | `H generated by order-3 elements: order; contains -I?; SL2(3) ~ A4 x C2?` | `[ 24, true, false ]` | agrees |
| Ex 10 | `#Sylow 3, #Sylow 2; <u> Sylow 3; described set of 16 is a subgroup (a Sylow 2)` | `[ 4, 3, true, 16, true, 8, 8 ]` | agrees |
| Ex 11 | `PSL2(7): (a) index 2 (b) index 7 (c) embeds in A7 (d) embeds in S6` | `[ false, true, true, false ]` | agrees |
| Ex 12 | `PSL2(7): #Sylow 7; #order 7; #Sylow 3` | `[ 8, 48, 28 ]` | agrees |
| Ex 13 | `#involutions of GL3(F2); = {I + v f : v, f nonzero, fv = 0}` | `[ 21, true ]` | agrees |
| Ex 15 | `PSL2(7): #order 3, normaliser order; #order 7, normaliser order; N(<t>) = <t,m> = upper triangular images` | `[ 28, [ 6 ], 8, [ 21 ], true, true ]` | agrees |
| Ex 16 | `PSL2(7): subgroups of order 14, 28, 56, 84` | `[ 0, 0, 0, 0 ]` | agrees |
| Ex 17 | `GL2(F3) contains D4? Q8? C2^3?; monomial matrices form D4` | `[ true, true, false, true ]` | agrees |

### Discrepancies

None.

## 14-rationals-and-pruefer-groups.md

Checked: 19 claims in 15 units. Not CAS-checkable: 44 units (2 definition, 1 example, 1 exercise/example-hunt, 1 exercise/explore, 1 exercise/fill-step, 1 exercise/order-lines, 6 exercise/prove, 1 exercise/true-false, 6 false-statement, 16 proof, 8 theorem).

Not CAS-checkable: the lesson is about the infinite groups $\mathbb{Q}$, $\mathbb{Q}/\mathbb{Z}$, the circle and the Prüfer groups. Only finite windows were computed: finite cyclic layers $L_m$ of the Prüfer group, finite sets of fractions, roots of unity of bounded order. The ten theorems about subgroups of $\mathbb{Q}$ and the circle, the example of non-cyclic subgroups, the six false statements (all with infinite witnesses), the two definitions, Exercises 5, 7, 11, 15, 16, 17 (prove), 6 (explore), 9 (example-hunt for infinite groups), 10 (true-false about $\mathbb{Q}$), 12 (order-lines) and 13 (fill-step), and all proofs were not taken.

| Unit | Claim (as printed by GAP) | GAP | Verdict |
|---|---|---|---|
| pair-dyadic-rationals-and-two-power-roots | `3/8 + 5/16; \|W_k\| = 2^k (k=0..6) as 2^k-th roots of unity; i*(1+i)/sqrt2 = (-1+i)/sqrt2; W3 = W2 + (+-1+-i)/sqrt2` | `[ 11/16, [ 1, 2, 4, 8, 16, 32, 64 ], true, true ]` | agrees |
| pair-dyadic-rationals-and-two-power-roots | `A_k index 2 in A_{k+1}: j/2^(k+1) in A_k iff j even (k=0..5, \|j\|<=40)` | `true` | agrees |
| q-subgroup-denominators | `<2/3>: z_S, D_S, numerators for 3 (window \|k\|<=15), N_1 subset of 2Z` | `[ 2, [ 1, 3 ], [ -28, -26, -22, -20, -16, -14, -10, -8, -4, -2, 2, 4, 8, 10, 14, 16, 20, 22, 26, 28 ], true ]` | agrees |
| eg-three-small-subgroups | `<6/5>: z, D; <1/2>: z, D; <1/2,1/3> = <1/6> (gcd of generators); 1/3 in <2/3>?` | `[ 6, [ 1, 5 ], 1, [ 1, 2 ], true, false ]` | agrees |
| eg-three-small-subgroups | `<a/b> reduced, a>0: z = a and D = divisors of b (1<=a,b<=12)` | `true` | agrees |
| q-subgroup-exponent-sequence | `<2/3> = S_{2,M} with m_3 = 1: {2a/d : d` | `3} = <2/3> (window) \| true` | agrees |
| q-mod-z-torsion | `order of a/b in Q/Z is b (b<=30); {x : nx = 0} has n elements (n<=30)` | `[ true, true ]` | agrees |
| roots-of-unity-cyclic | `n<=30: order of zeta_n^k = n/gcd(k,n); mu_d <= mu_n iff d\|n (d,n<=20)` | `[ true, true ]` | agrees |
| pruefer-group-subgroups | `p=2,3,5, m<=4: #elements of order p^m in L_m = p^m - p^(m-1); subgroups of C_{p^m} form a chain of m+1` | `true` | agrees |
| pruefer-group-subgroups | `finite shadow of P/L_n ~ P: L_m / L_n ~ C_{p^(m-n)} (p=2,3; n<m<=5)` | `true` | agrees |
| false-doubling-always-shrinks | `Z[1/2] window: a/2^k = 2 * a/2^(k+1); 1/3 in Z[1/2]?` | `[ true, false ]` | agrees |
| Ex 01 | `(a) <2/3,6/5> = <2/15>: 2/15 = 2(2/3) - 6/5, 2/3 = 5(2/15), 6/5 = 9(2/15); gcd formula` | `[ 2/15, 5, 9, 2/15 ]` | agrees |
| Ex 01 | `(b) z, D; (c) 4/5, 1/15, 2/9 in S` | `[ 2, [ 1, 3, 5, 15 ], [ true, false, false ] ]` | agrees |
| Ex 02 | `(a) ord 15/36 (b) order-12 elements (c) subgroup of order 4 (d) ord 7/12+5/18` | `[ 12, [ 1/12, 5/12, 7/12, 11/12 ], [ 0, 1/4, 1/2, 3/4 ], 31/36, 36 ]` | agrees |
| Ex 03 | `(a) squarefree-denominator window closed under +, -; 1/6+1/10 (b) 1/2+1/3 and its denominator a prime power?` | `[ true, 4/15, 5/6, false ]` | agrees |
| Ex 04 | `(a) order-9 elements (b) # order 27 (c) # 27x = 0 and order counts (d) primitive 9th roots = roots of x^6+x^3+1 (e) p^m - p^(m-1)` | `[ [ 1, 2, 4, 5, 7, 8 ], 18, [ 27, [ 1, 2, 6, 18 ] ], true, true ]` | agrees |
| Ex 08 | `S = Z[1/2]: z = 1, z/2 not an integer, 1/2 in S; 2S = S on a window` | `[ false, true ]` | agrees |
| Ex 14 | `1/4 + 2/3 + 1/5 = 7/60 mod 1; number of (x2,x3,x5) with x2 in L(2^4), x3 in L(3^3), x5 in L(5^2) summing to 7/60` | `[ true, 1 ]` | agrees |
| Ex 18 | `(b) subgroups of C2 x C2 not a chain; (d) every element of L_m (p=2,3, m<=5) has finite order p-power` | `[ true, true ]` | agrees |

### Discrepancies

None.
