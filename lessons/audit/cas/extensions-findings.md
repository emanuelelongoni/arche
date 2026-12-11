# extensions: findings

Cluster: `lessons/groups/extensions/`, lessons 01 to 09. GAP 4.12 with the SmallGroups library. The code is `extensions.g` in this directory. Run it with `timeout 900 gap -q extensions.g < /dev/null`. One full run took 6 minutes 16 seconds of wall time (5 minutes 13 seconds of CPU time, on a machine shared with other GAP runs) and ended normally, with no GAP error.

- While reading the file GAP prints 58 "Syntax warning: Unbound global variable" notes. They come from function bodies that use a global name bound later, and they do not affect the values.
- GAP prints `#I` notes from `QuaternionGroup` when it is called with an order that is not a power of 2 (the generalised quaternion groups $Q_{4m}$ of lesson 09); they are advice only.
- Lines starting `#time` print GAP's CPU time in milliseconds at the end of each lesson's block.
- Each lesson's block starts by restoring a small common set of names ($S_4$, $A_4$, $V_4$, $D_4$, $Q_8$, the product helper), so a block can also be run alone after the header.
- Almost every check prints the unit id, then a short label and the computed values. The values were compared with the lesson text after GAP printed them.

**Summary.** No discrepancy found in 303 claims across 191 units of the nine lessons. Every lesson script in `checks/*.py` runs and passes. The script comparison found no place where a script and its lesson disagree. It was a targeted comparison, not a line-by-line audit of every script. No typo (doubled word, wrong unit id) was noticed in passing.

| Lesson | Claims checked | Units with a check | Units not examined | Discrepancies |
|---|---|---|---|---|
| 01-extension-problem.md | 38 | 22 | 16 | 0 |
| 02-split-extensions.md | 28 | 16 | 16 | 0 |
| 03-factor-sets.md | 32 | 19 | 13 | 0 |
| 04-central-extensions.md | 45 | 23 | 12 | 0 |
| 05-derivations-and-schur-zassenhaus.md | 47 | 23 | 15 | 0 |
| 06-transfer.md | 28 | 22 | 9 | 0 |
| 07-schur-centre-finite-index.md | 31 | 18 | 15 | 0 |
| 08-burnside-normal-complement.md | 26 | 24 | 14 | 0 |
| 09-all-sylow-cyclic.md | 28 | 24 | 17 | 0 |
| total | 303 | 191 | 127 | 0 |

**What the counts mean.**

- A "claim" is one printed line. Many lines hold several numbers or a whole table. Some lines are finite sweeps of a general theorem; such a line states its range.
- A line printed under one unit's id counts toward that unit even when it also bears on a neighbour (for example, the groups $G_2, G_3, G_4$ of lesson 07 are printed under exercise 16 and also carry the witness of `grp.extensions.false-commutators-fill-the-derived-subgroup`). Lines without a unit id are shown as "(theorem sweep)" and count toward no unit.
- "Not examined" counts every unit with no line of its own. In each lesson section they are split into:
  - not CAS-checkable: definitions, `proof` units and `prove` exercises, and units about infinite groups only (for example the witnesses over $\mathbb{Z} \oplus T$ in lesson 02 and the two infinite false statements of lesson 05);
  - not examined: theorems with no line under their own id (several are covered by an unlabelled "(theorem sweep)" line of the same lesson; the section says which), and `fill-step`, `order-lines` and `find-flaw` exercises without a line, which were not read for computations. The concrete numbers inside proofs (priority (d) of the brief) were not checked line by line.
- A sweep finding no failure is evidence over its range only.

## Conventions used

- **Composition.** The lessons compose right to left. The code writes the lesson's product of a list as `LP(l) = Product(Reversed(l))`, so the lesson's $\sigma\tau$ is GAP's `t*s`.
- **Conjugation of permutations.** The lesson's $g x g^{-1}$ is GAP's `x^g`. In lesson 08 a first draft used `x^(g^-1)`; with `x^g` the values $(1\,4)(2\,3)$ and $(1\,3)(2\,4)$ match the lesson.
- **Commutators.** The lessons write $[a,b] = a b a^{-1} b^{-1}$. For permutations the code uses `LCP(a,b) = LP([a,b,a^-1,b^-1])`; for pc, matrix and finitely presented groups `LC(a,b) = a*b*a^-1*b^-1`.
- **Abstract groups.** Sweeps over `AllSmallGroups` use GAP's own product. Every statement swept is unchanged when a group is replaced by its opposite group, which is isomorphic to it.
- **Dihedral groups.** $D_n$ has order $2n$: `DihedralGroup(IsPermGroup, 2*n)`, or $r = (1\,2\,\dots\,n)$ and a reflection where a lesson names elements.
- **Left actions on coordinates.** Where a lesson lets $S_3$ act on the left on coordinates of a module, the code uses `PermutationMat(x^-1)` so that the action law holds with GAP's product.
- **Transfer.** The transfer is computed by hand from a left transversal, with the lesson's product order; lesson 06 also prints the product in the opposite order for the false statement whose point is the order of the factors.
- **Infinite groups.** The infinite Heisenberg groups $H_m$ and the groups $\mathbb{Z} \times K$ are replaced by finite quotients (for $H_m$: $a, b$ mod $N$ and $c$ mod $m$, built as a regular permutation group; for $\mathbb{Z}$: $C_{12}$ or a similar cyclic group). The checks print only quantities that the lesson's argument shows are the same in the quotient (centre index, commutators, derived subgroup). The groups $G_d$ of lesson 07 are built as regular permutation groups for $d \le 4$; for $d = 5$ the lesson's commutator formula is evaluated directly.
- **GAP pitfalls met.** Each call to `CyclicGroup` (non-permutation) or `SmallGroup` builds a new family, so each such group is built once and passed into a function. `Factors(1) = [1]`, so primes are filtered with `IsPrimeInt`. The groups of order 512 are not in the installed library; ranges use `SmallGroupsAvailable`.

## Computations dropped or limited

All ranges below are those of the final run.

| Lesson | Check | Range |
|---|---|---|
| 01 | counting classes of extensions on a middle group | $\lvert N \rvert \lvert Q \rvert \le 16$, 118 cases |
| 02 | exercise 5 (a), (b) sweep | orders $\le 24$ (a first version to 32 was too slow) |
| 02 | exercise 9 | $n \le 60$ |
| 02 | exercise 10 | $p$-groups of order $\le 81$ except 64; 381 subgroups |
| 02 | exercise 13 | abelian groups of order $\le 32$ (first version to 64 too slow); 907 pairs |
| 04 | exercise 1 | orders $\le 32$ |
| 04 | exercise 2 (b) | orders $\le 63$ |
| 04 | exercise 8 | orders $8, 12, \dots, 40$ |
| 04 | exercise 13 | orders $\le 100$, plus a separate loop over order 64 |
| 05 | `complements-and-h1` | orders $\le 24$; 406 cases |
| 05 | Schur–Zassenhaus | orders $\le 60$; 720 cases (573 with central kernel) |
| 05 | exercise 7 | orders $\le 60$; 321 cases |
| 05 | exercise 12 | orders $\le 100$ except 64, 96 |
| 05 | exercise 15 (Gaschütz) | orders $\le 24$ |
| 06 | transfer theorems | all proper subgroup classes of groups of order $\le 24$; 659 pairs |
| 07 | theorems | orders $\le 80$ except 64; 456 groups |
| 07 | exercises 4, 6, 12, 13 | orders $\le 100$ except 64 |
| 07 | exercise 9 | orders $\le 60$ except 32 |
| 08 | theorems | orders $\le 60$ |
| 08 | transfer sweep | orders $\le 40$ except 32 |
| 08 | exercise 3 | orders $\le 60$ |
| 08 | exercise 6 | $4m$, $m$ odd, $m \le 49$ |
| 08 | exercise 8 | odd $n \le 495$ with $3 \parallel n$ and fewer than 60 groups |
| 08 | exercises 11 to 13 | orders $\le 200$ except 64, 128, 192 |
| 08 | simple groups | order $\le 10^5$ (31 groups); exercise 15 to 20000 |
| 09 | main sweep of Z-groups | orders $\le 200$ except 64, 128, 192 (406 Z-groups) |
| 09 | admissible triples | $mn \le 200$ (489 triples) |
| 09 | cyclic numbers | $N \le 2000$ where the library is available (1663 orders) |
| 09 | square-free orders | $N \le 300$ |
| 09 | exercise 14 | odd orders $\le 399$ except 243 |
| 09 | exercise 15 | $pq \le 200$; $pqs \le 2000$ (194 orders) |

- **Infinite groups.** Statements about $\mathbb{Z}$, $\mathbb{Q}$, $D_\infty$, free groups and $\mathbb{Z} \oplus T$ were checked only through finite models or not at all; the units concerned are listed as not examined.
- **Searches with no witness in range.** In lesson 08, searches for an odd-order witness of `false-smallest-prime-abelian-sylow` (odd orders $\le 199$) and an odd-prime witness of `false-self-normalising-sylow-suffices` (orders $\le 220$) found none. The lesson states only lower bounds for such witnesses (45 and 108), not that one exists in the range, so this is consistent with the text.

## Lesson scripts

All nine scripts in `lessons/groups/extensions/checks/` were run and pass. Every unit marked `check=...script` is named in its script. No script comment flags a disagreement with the lesson. One place was read closely: in `all_sylow_cyclic.py` the table `centres[(5,4,2)] == 2` is keyed by $(m, n, \text{order of } r)$, and with that reading it agrees with the lesson's table of Z-groups and with GAP.

## 01-extension-problem.md

Checked: no discrepancy found in 38 claims in 22 units. Not examined: 16 units.

Not CAS-checkable: 10 units (definitions, proofs, `prove` exercises 11, 15, 16). Not examined: the theorems `equivalence-is-isomorphism`, `outer-action` and `twisted-classes` (general statements, not swept under their own id), fill-step 02, order-lines 07 and find-flaw 08.

Units without a line of their own:

- `grp.extensions.extension` [definition]
- `grp.extensions.equivalence-is-isomorphism` [theorem]
- `grp.extensions.outer-action` [theorem]
- `grp.extensions.twisted-classes` [theorem]
- `grp.extensions.extension-problem` [definition]
- `grp.extensions.equivalence-is-isomorphism.proof-chase-kernel-and-image` [proof]
- `grp.extensions.equivalence-is-isomorphism.proof-injective-and-equal-orders` [proof]
- `grp.extensions.outer-action.proof-conjugate-and-pull-back` [proof]
- `grp.extensions.twisted-classes.proof-read-off-the-twist` [proof]
- `grp.extensions.count-classes-on-a-middle-group.proof-free-action-and-cosets` [proof]
- `x.grp.extensions.extension-problem.02` [exercise/fill-step]
- `x.grp.extensions.extension-problem.07` [exercise/order-lines]
- `x.grp.extensions.extension-problem.08` [exercise/find-flaw]
- `x.grp.extensions.extension-problem.11` [exercise/prove]
- `x.grp.extensions.extension-problem.15` [exercise/prove]
- `x.grp.extensions.extension-problem.16` [exercise/prove]

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.extensions.pair-two-ways-to-differ |  | lesson (1 2)(1 2 3)(1 2)^-1 = (1,3,2); (1 2 3)^-1 = (1,3,2); each transposition t gives [ (1,3,2), (1,3,2), (1,3,2) ]; C6 ~ S3? false; C4 ~ V4? false; squares in C4 of 1,3: [ 2, 2 ]; exponent of V4 2 | agrees |
| grp.extensions.eg-extensions-of-c2-by-c2 | (C2 by C2) | total classes 2; per middle group [ [ "C4", 1 ], [ "C2 x C2", 1 ] ]; self-equivalences [ [ "C4", [ 2 ] ], [ "C2 x C2", [ 2 ] ] ]; index formula agrees: true | agrees |
| grp.extensions.eg-c9-two-ways | (C3 by C3) | total classes 3; per middle group [ [ "C9", 2 ], [ "C3 x C3", 1 ] ]; self-equivalences [ [ "C9", [ 3, 3 ] ], [ "C3 x C3", [ 3 ] ] ]; index formula agrees: true | agrees |
| grp.extensions.eg-c9-two-ways |  | u in (Z/9)^* with u=1 mod 3 and -u=1 mod 3: [  ] | agrees |
| grp.extensions.eg-outer-action |  | \|Aut(A4)\| = 24, \|Inn(A4)\| = 12; lesson (1 2)(1 2 3)(1 2)^-1 = (1,3,2); (123),(132) conjugate in A4? false; conjugates of (1 2 3) by V (lesson v x v^-1 = x^v) [ (2,4,3), (1,2,3), (1,3,4), (1,4,2) ]; class of (1 2 3) in A4 [ (2,4,3), (1,2,3), (1,3,4), (1,4,2) ]; V*<(123)> = A4? true; element orders S4 [ 1, 2, 3, 4 ] A4xC2 [ 1, 2, 3, 6 ] | agrees |
| grp.extensions.eg-outer-action | (D4) | K = {e,r^2,s,r^2 s} = true, normal true; r r^2 r^-1 = r^2? true; r s r^-1 = r^2 s? true ; r (r^2 s) r^-1 = s? true | agrees |
| grp.extensions.false-kernel-and-quotient-determine-group |  | numbers of groups of orders 1..4: [ 1, 1, 1, 2 ]; C4, V4 have normal C2 with quotient C2: [ true, true ] | agrees |
| grp.extensions.false-kernel-and-quotient-determine-group |  | orders <= 9 with a witness: [ 4, 6, 8, 9 ] | agrees |
| grp.extensions.false-isomorphic-middle-groups-equivalent | (V4 by C2) | total classes 7; per middle group [ [ "C4 x C2", 3 ], [ "D8", 3 ], [ "C2 x C2 x C2", 1 ] ]; self-equivalences [ [ "C4 x C2", [ 4, 4, 4 ] ], [ "D8", [ 2, 2, 2 ] ], [ "C2 x C2 x C2", [ 4 ] ] ]; index formula agrees: true | agrees |
| grp.extensions.false-isomorphic-middle-groups-equivalent |  | max classes on one middle group over all N,Q with \|N\|\|Q\|<=7: 1 | agrees |
| grp.extensions.false-isomorphic-middle-groups-equivalent |  | C4xC2 elements of order<=2 form K ~ C2 x C2, outside squares [ (1,3)(2,4) ] (x^2=(1,3)(2,4)); image of Stab_Aut(K) in Sym(K\{e}) has order 2; every automorphism fixes x^2: true | agrees |
| (theorem sweep) | (C2 by C3) | total classes 1; per middle group [ [ "C6", 1 ] ]; self-equivalences [ [ "C6", [ 1 ] ] ]; index formula agrees: true | agrees |
| (theorem sweep) | (C3 by C2) | total classes 2; per middle group [ [ "S3", 1 ], [ "C6", 1 ] ]; self-equivalences [ [ "S3", [ 3 ] ], [ "C6", [ 1 ] ] ]; index formula agrees: true | agrees |
| (theorem sweep) | S3 normal subgroups of order 2 | 0 | agrees |
| grp.extensions.false-isomorphic-kernels-isomorphic-quotients |  | C4xC2/<(2,0)> = C2 x C2, C4xC2/<(0,1)> = C4; dual: <(1,0)>=C4 quotient C2, {0,(2,0),(0,1),(2,1)}=C2 x C2 quotient C2 | agrees |
| (theorem sweep) | orders <= 12 with a witness | statement [ 8 ], dual [ 8, 12 ] | agrees |
| grp.extensions.false-five-lemma-kernel-into-kernel |  | theta(n),theta(t),theta(tn) = [ (), (3,4), (3,4) ] injective false; pi o theta = pi (t-coordinate kept): true | agrees |
| grp.extensions.false-five-lemma-without-quotient |  | theta(n),theta(t),theta(tn) = [ (1,2), (), (1,2) ] injective false; theta(t) in iota(N)? true | agrees |
| grp.extensions.false-lifts-give-an-action |  | (1 2 3)^2 = (1,3,2), central in S3? false; c_(132) moves 3 elements | agrees |
| x.grp.extensions.extension-problem.01 |  | (a) s r s^-1 = r^-1? true (b) Q8 (pc): j i j^-1 = i^-1? true (Q8 generators orders [ 4, 4 ], <i> normal true) (c) C4xC2 abelian true; involutions D4 5 Q8 1; squares of elements of Q8 outside <i>: [ (1,3)(2,4)(5,7)(6,8) ] (-1 = (1,3)(2,4)(5,7)(6,8)) | agrees |
| x.grp.extensions.extension-problem.03 |  |  | agrees |
| x.grp.extensions.extension-problem.03 | C8 | [ [ "C2", "C4" ], [ "C4", "C2" ] ] | agrees |
| x.grp.extensions.extension-problem.03 | C4 x C2 | [ [ "C2", "C2 x C2" ], [ "C2", "C4" ], [ "C2 x C2", "C2" ], [ "C4", "C2" ] ] | agrees |
| x.grp.extensions.extension-problem.03 | D8 | [ [ "C2", "C2 x C2" ], [ "C2 x C2", "C2" ], [ "C4", "C2" ] ] | agrees |
| x.grp.extensions.extension-problem.03 | Q8 | [ [ "C2", "C2 x C2" ], [ "C4", "C2" ] ] | agrees |
| x.grp.extensions.extension-problem.03 | C2 x C2 x C2 | [ [ "C2", "C2 x C2" ], [ "C2 x C2", "C2" ] ] | agrees |
| x.grp.extensions.extension-problem.04 |  | self-equivalences of the extensions of C3 by C3 on C9: [ 3, 3 ]; homs C3->C3: 3; u in Z/9 with u=1 mod 3: [ 1, 4, 7 ] | agrees |
| x.grp.extensions.extension-problem.05 |  | conjugation by r on (r^2, s, r^2 s) gives true (r^2 fixed, s<->r^2 s): through iota q fixes a, swaps b,c; through iota' q fixes b, swaps a,c | agrees |
| x.grp.extensions.extension-problem.06 |  | least order 6; S3: A3 nilpotent true, S3 nilpotent false, Z(S3) = 1 | agrees |
| x.grp.extensions.extension-problem.09 | (n<=60 only; arithmetic) | n with -x=x mod n for all x: [ 1, 2 ] | agrees |
| x.grp.extensions.extension-problem.10 |  | \|Aut(C2)\| = 1; C4 ~ C2xC2? false | agrees |
| x.grp.extensions.extension-problem.12 | (C2 by C4) | total classes 2; per middle group [ [ "C8", 1 ], [ "C4 x C2", 1 ] ]; self-equivalences [ [ "C8", [ 2 ] ], [ "C4 x C2", [ 2 ] ] ]; index formula agrees: true | agrees |
| x.grp.extensions.extension-problem.13 | (V4 by C2) | total classes 7; per middle group [ [ "C4 x C2", 3 ], [ "D8", 3 ], [ "C2 x C2 x C2", 1 ] ]; self-equivalences [ [ "C4 x C2", [ 4, 4, 4 ] ], [ "D8", [ 2, 2, 2 ] ], [ "C2 x C2 x C2", [ 4 ] ] ]; index formula agrees: true | agrees |
| x.grp.extensions.extension-problem.14 | (C2 by C2) | total classes 2; per middle group [ [ "C4", 1 ], [ "C2 x C2", 1 ] ]; self-equivalences [ [ "C4", [ 2 ] ], [ "C2 x C2", [ 2 ] ] ]; index formula agrees: true | agrees |
| x.grp.extensions.extension-problem.14 | (C3 by C3) | total classes 3; per middle group [ [ "C9", 2 ], [ "C3 x C3", 1 ] ]; self-equivalences [ [ "C9", [ 3, 3 ] ], [ "C3 x C3", [ 3 ] ] ]; index formula agrees: true | agrees |
| x.grp.extensions.extension-problem.14 | (C5 by C5) | total classes 5; per middle group [ [ "C25", 4 ], [ "C5 x C5", 1 ] ]; self-equivalences [ [ "C25", [ 5, 5, 5, 5 ] ], [ "C5 x C5", [ 5 ] ] ]; index formula agrees: true | agrees |
| x.grp.extensions.extension-problem.17 | (remark) | \|Out(C2)\| = 1; classes of C2 by C2 = 2 | agrees |
| grp.extensions.count-classes-on-a-middle-group |  | sweep over all N,Q with \|N\|\|Q\| <= 16, \|N\|,\|Q\| >= 2: 118 (N,Q,G) cases, index formula <> orbit count in 0 | agrees |

### Discrepancies

None found.

## 02-split-extensions.md

Checked: no discrepancy found in 28 claims in 16 units. Not examined: 16 units.

Not CAS-checkable: 7 units (definitions, proofs, `prove` exercise 11), and the units about infinite groups only: `eg-z-squared-over-z`, `false-abstract-product-means-split` (witness $\mathbb{Z} \oplus T$ with $T$ a countable sum of copies of $\mathbb{Z}/2$) and `free-quotient-splits` (free groups). Not examined: the theorems `split-iff-complement` and `retraction-gives-direct-product`, the general example `eg-standard-split`, fill-step 02, find-flaw 07 and order-lines 08. The finite-abelian form of `false-abstract-product-means-split` is the content of exercise 13, which is swept.

Units without a line of their own:

- `grp.extensions.section` [definition]
- `grp.extensions.split-extension` [definition]
- `grp.extensions.split-iff-complement` [theorem]
- `grp.extensions.retraction-gives-direct-product` [theorem]
- `grp.extensions.free-quotient-splits` [theorem]
- `grp.extensions.split-iff-complement.proof-image-of-the-section` [proof]
- `grp.extensions.retraction-gives-direct-product.proof-kernel-of-the-retraction` [proof]
- `grp.extensions.retraction-gives-direct-product.proof-map-into-the-product` [proof]
- `grp.extensions.free-quotient-splits.proof-lift-a-basis` [proof]
- `grp.extensions.eg-standard-split` [example]
- `grp.extensions.eg-z-squared-over-z` [example]
- `grp.extensions.false-abstract-product-means-split` [false-statement]
- `x.grp.extensions.split-extensions.02` [exercise/fill-step]
- `x.grp.extensions.split-extensions.07` [exercise/find-flaw]
- `x.grp.extensions.split-extensions.08` [exercise/order-lines]
- `x.grp.extensions.split-extensions.11` [exercise/prove]

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.extensions.pair-d4-and-q8-over-c4 |  | complements of <r> in D4: 4; complements of <i> in Q8: 0; orders of elements of Q8 outside <i>: [ 4 ]; every g outside <r> inverts r: true | agrees |
| grp.extensions.eg-s4-over-v4 |  | V normal true; complements of V: 4, equal to the point stabilisers: true, conjugacy classes 1, normal ones 0; H4 ~ S3 | agrees |
| grp.extensions.eg-s3-times-c2 |  | complements of S3 x 0: 4, normal ones 1; conjugation by (1 2) moves 4 of 6 elements of S3 | agrees |
| grp.extensions.false-every-extension-splits |  | complements of {0,2} in C4: 0; least order of (G,N) with N normal without a complement: 4 | agrees |
| grp.extensions.false-split-means-direct |  | complements of A3 in S3: 3; least order of (G,N) with N complemented but no normal complement: 6 | agrees |
| grp.extensions.false-complement-passes-down |  | C4xC2: complements of <(1,0)> 2, of <(2,0)> 0; subgroups of order 4: 3, all contain (2,0): true; D4: complements of <r> 4, of <r^2> 0; r^2 in all three subgroups of order 4: true | agrees |
| (theorem sweep) | least order of a witness (N proper normal, complemented; M <= N normal, not) | [ 8, [ 8, 2 ] ] | agrees |
| grp.extensions.false-free-abelian-quotient-splits |  | product formula on a grid: true; (XZ^a)^-1 (YZ^b)^-1 (XZ^a)(YZ^b) = Z for a,b in [-3..3]: true | agrees |
| x.grp.extensions.split-extensions.01 |  | (a) [ 4, 2, 0 ] (b) [ 9, 3, 3 ] (c) [ 16, 4, 2 ]  [sections, normalised, homomorphic] | agrees |
| x.grp.extensions.split-extensions.03 |  | D4: [ [ 1, "1", 1 ], [ 2, "C2", 0 ], [ 4, "C2 x C2", 2 ], [ 4, "C2 x C2", 2 ], [ 4, "C4", 4 ], [ 8, "D8", 1 ] ]; Q8: [ [ 1, 1 ], [ 2, 0 ], [ 4, 0 ], [ 4, 0 ], [ 4, 0 ], [ 8, 1 ] ]; conjugacy classes of complements of <r>: [ [ [ (), (2,4) ], [ (), (1,3) ] ], [ [ (), (1,2)(3,4) ], [ (), (1,4)(2,3) ] ] ] | agrees |
| x.grp.extensions.split-extensions.04 |  | (a) S_n, n=2..7, A_n complemented: [ true, true, true, true, true, true ]; (b) SL complemented in GL_n(q) for (n,q) in (1,2),(2,2),(2,3),(2,4),(2,5),(3,2),(3,3): [ true, true, true, true, true, true, true ]; diag(a,1) section is a homomorphism with det = a in GL(2,5): true | agrees |
| x.grp.extensions.split-extensions.05 |  | (c) V4 complements of <a>: [ [ (), (3,4) ], [ (), (1,2)(3,4) ] ] conjugate? false; (d) H=<(1,1)>: N meet H = [ (), (1,3)(2,4) ], complements in H: 0 | agrees |
| (theorem sweep) | sweep of (a) and (b) over all groups of order <= 24 | 487 complemented normal subgroups, failures 0 | agrees |
| x.grp.extensions.split-extensions.06 |  | \|SL(2,3)\| = 24, \|GL(2,3)\| = 48, centre {I,-I}: true, quotient A4, complements 0, involutions 1, kernel of action on the 4 lines 2; C2 x A4 involutions 7 | agrees |
| x.grp.extensions.split-extensions.09 |  | sweep n <= 60 (subgroup of order d in C_n complemented iff gcd(d,n/d)=1): failures 0 | agrees |
| x.grp.extensions.split-extensions.10 |  | sweep over p-groups of order <= 81 except 64 (p^k for p=2,3,5,7): 381 normal subgroups of order p, failures 0; Phi(D4) = <r^2>: true; Phi(C4xC2) = <(2,0)>: true | agrees |
| x.grp.extensions.split-extensions.12 |  | n, \|Z(D_n)\|, complements of Z(D_n), D_n ~ C2 x D_{n/2}: | agrees |
| x.grp.extensions.split-extensions.12 | n=3 | \|Z\|=1 complements 1 normal 1 false | agrees |
| x.grp.extensions.split-extensions.12 | n=4 | \|Z\|=2 complements 0 normal 0 false | agrees |
| x.grp.extensions.split-extensions.12 | n=5 | \|Z\|=1 complements 1 normal 1 false | agrees |
| x.grp.extensions.split-extensions.12 | n=6 | \|Z\|=2 complements 2 normal 2 true | agrees |
| x.grp.extensions.split-extensions.12 | n=7 | \|Z\|=1 complements 1 normal 1 false | agrees |
| x.grp.extensions.split-extensions.12 | n=8 | \|Z\|=2 complements 0 normal 0 false | agrees |
| x.grp.extensions.split-extensions.12 | n=9 | \|Z\|=1 complements 1 normal 1 false | agrees |
| x.grp.extensions.split-extensions.12 | n=10 | \|Z\|=2 complements 2 normal 2 true | agrees |
| x.grp.extensions.split-extensions.12 | n=11 | \|Z\|=1 complements 1 normal 1 false | agrees |
| x.grp.extensions.split-extensions.12 | n=12 | \|Z\|=2 complements 0 normal 0 false | agrees |
| x.grp.extensions.split-extensions.13 |  | sweep over abelian groups of order <= 32: 907 (G,N) with G ~ N x G/N, without complement: 0 | agrees |

### Discrepancies

None found.

## 03-factor-sets.md

Checked: no discrepancy found in 32 claims in 19 units. Not examined: 13 units.

Not CAS-checkable: 8 units (the definition, proofs, `prove` exercise 05). Not examined: the theorems `factor-set`, `group-from-cocycle` and `split-iff-class-zero`, fill-step 07 and order-lines 09.

Units without a line of their own:

- `grp.extensions.two-cocycle` [definition]
- `grp.extensions.factor-set` [theorem]
- `grp.extensions.group-from-cocycle` [theorem]
- `grp.extensions.split-iff-class-zero` [theorem]
- `grp.extensions.two-cocycle.proof-everything-is-additive` [proof]
- `grp.extensions.factor-set.proof-associativity-is-the-cocycle-identity` [proof]
- `grp.extensions.group-from-cocycle.proof-expand-both-bracketings` [proof]
- `grp.extensions.split-iff-class-zero.proof-correct-the-section` [proof]
- `grp.extensions.h2-of-cyclic.proof-nth-power-of-a-lift` [proof]
- `grp.extensions.h2-of-cyclic.proof-reduce-to-the-carry-cocycle` [proof]
- `x.grp.extensions.factor-sets.05` [exercise/prove]
- `x.grp.extensions.factor-sets.07` [exercise/fill-step]
- `x.grp.extensions.factor-sets.09` [exercise/order-lines]

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.extensions.pair-carry-and-quaternion-signs |  | carry f(x,y) = s(x)+s(y)-s(x+y mod 10) on digits: values [ 0, 10 ], f=10 iff x+y>=10: true; carry identity f(y,z)+f(x,y+z)=f(x,y)+f(x+y,z): see next line | agrees |
| grp.extensions.pair-carry-and-quaternion-signs | carry cocycle identity on Z/10 | true | agrees |
| grp.extensions.pair-carry-and-quaternion-signs | Q8 | i^2=j^2=k^2=-1 true, ji=-k true, jk=i true, kj=-i true, ki=j true, ik=-j true | agrees |
| grp.extensions.pair-carry-and-quaternion-signs | sign table f(x,y) (rows x = 1,i,j,k) | [ [ "+", "+", "+", "+" ], [ "+", "-", "+", "-" ], [ "+", "-", "-", "+" ], [ "+", "+", "-", "-" ] ] | agrees |
| grp.extensions.eg-inverting-cyclic-index-two |  | m, H^2(C2, Z/m sign), groups of the carry classes a in A^Q, involution counts: | agrees |
| grp.extensions.eg-inverting-cyclic-index-two | [ 3, [  ], "S3", 3 ] |  | agrees |
| grp.extensions.eg-inverting-cyclic-index-two | [ 4, [ 2 ], "D8", 5, "Q8", true, 1 ] |  | agrees |
| grp.extensions.eg-inverting-cyclic-index-two | [ 5, [  ], "D10", 5 ] |  | agrees |
| grp.extensions.eg-inverting-cyclic-index-two | [ 6, [ 2 ], "D12", 7, "C3 | C4", true, 1 ] | agrees |
| grp.extensions.eg-inverting-cyclic-index-two | [ 7, [  ], "D14", 7 ] |  | agrees |
| grp.extensions.eg-inverting-cyclic-index-two | [ 8, [ 2 ], "D16", 9, "Q16", true, 1 ] |  | agrees |
| grp.extensions.eg-inverting-cyclic-index-two | [ 9, [  ], "D18", 9 ] |  | agrees |
| grp.extensions.eg-inverting-cyclic-index-two | [ 10, [ 2 ], "D20", 11, "C5 | C4", true, 1 ] | agrees |
| grp.extensions.eg-inverting-cyclic-index-two | [ 11, [  ], "D22", 11 ] |  | agrees |
| grp.extensions.eg-inverting-cyclic-index-two | [ 12, [ 2 ], "D24", 13, "C3 | Q8", true, 1 ] | agrees |
| grp.extensions.false-any-function-is-a-factor-set |  | ((0,t)(0,t))(0,t) = [ [ 1 ], (1,2) ], (0,t)((0,t)(0,t)) = [ [ 2 ], (1,2) ]; associative? false; values v of f(t,t) giving a cocycle: [ 0 ] | agrees |
| grp.extensions.false-nonzero-factor-set-means-nonsplit |  | Z/6: f_s(t,t)=1+1-0 = 2, f_s'(t,t) = 0, {0,3} complement of {0,2,4}: true, (dc)(t,t) with c(t)=4: 2; A=Q=C2: coboundaries 2c(t) for c(t) in Z/2: [ 0 ] | agrees |
| grp.extensions.false-classes-count-groups |  | C3 by C3 (trivial action): [ 3, true, [ [ "C3 x C3", 1 ], [ "C9", 2 ] ] ]; V4 by C2 trivial: [ 4, true, [ [ "C2 x C2 x C2", 1 ], [ "C4 x C2", 3 ] ] ]; C2 by V4: [ 8, true, [ [ "C2 x C2 x C2", 1 ], [ "C4 x C2", 3 ], [ "D8", 3 ], [ "Q8", 1 ] ] ]; orders < 8: C2 by C2 [ [ 2, true, [ [ "C2 x C2", 1 ], [ "C4", 1 ] ] ] ], C3 by C2 [ [ 1, true, [ [ "C6", 1 ] ] ], [ 1, false, [ [ "S3", 1 ] ] ] ], C2 by C3 [ [ 1, true, [ [ "C6", 1 ] ] ] ] | agrees |
| grp.extensions.false-h2-ignores-the-action |  | H^2(C2, V4) trivial [ 2, 2 ], swap [  ]; extensions of V4 by C2 per action: [ [ 1, false, [ [ "D8", 1 ] ] ], [ 4, true, [ [ "C2 x C2 x C2", 1 ], [ "C4 x C2", 3 ] ] ], [ 1, false, [ [ "D8", 1 ] ] ], [ 1, false, [ [ "D8", 1 ] ] ] ] | agrees |
| x.grp.extensions.factor-sets.01 |  | pairs (x,y) in order [ [ 0, 0 ], [ 0, 1 ], [ 0, 2 ], [ 1, 0 ], [ 1, 1 ], [ 1, 2 ], [ 2, 0 ], [ 2, 1 ], [ 2, 2 ] ]; (a) f_s [ 0, 0, 0, 0, 0, 3, 0, 3, 3 ] (b) f_s' [ 0, 0, 0, 0, 6, 6, 0, 6, 0 ] (c) c=s'-s [ 0, 3, 0 ] dc [ 0, 0, 0, 0, 6, 3, 0, 3, 6 ] (d) f(t,t)+f(t^2,t): [ 3, 3 ] | agrees |
| x.grp.extensions.factor-sets.02 |  | (a) H^2 [ 2 ] groups [ "C4 x C2", "C8" ]; (b) H^2 [ 2 ] groups [ "D8", "Q8" ]; (c) H^2 [ 2, 2 ] groups [ "C2 x C2 x C2", "C4 x C2", "C4 x C2", "C4 x C2" ]; (d) H^2 [  ] group D8; elements of order 2 in Aut(V4): 3 | agrees |
| x.grp.extensions.factor-sets.03 |  | H^2(C2, Z) trivial [ 2 ], sign [  ] (0 means Z) | agrees |
| x.grp.extensions.factor-sets.04 |  | H^2(C2,-): V4 swap [  ], Z/8 by 3 [  ], Z/8 by 5 [  ], Z/2 [ 2 ], Z/4 by 1 [ 2 ], Z/4 by -1 [ 2 ] | agrees |
| x.grp.extensions.factor-sets.06 |  | f(t,t)=1 on Z/4 with inversion a cocycle? false; t.f(t,t) + f(t,e) = 3 vs f(t,t)+f(e,t) = 1; values v allowed: [ 0, 2 ]; groups for u^2=2, 0: Q8, D8 | agrees |
| x.grp.extensions.factor-sets.08 |  | (a) f_a + f_b = f_{a+b} on C3 (pointwise): true; groups of f_0, f_1, f_2: [ "C3 x C3", "C9", "C9" ]; (c) p=2,3,5: H^2(Cp,Cp) [ [ 2 ], [ 3 ], [ 5 ] ], groups of f_a: [ [ "C2 x C2", "C4" ], [ "C3 x C3", "C9", "C9" ], [ "C5 x C5", "C25", "C25", "C25", "C25" ] ] | agrees |
| x.grp.extensions.factor-sets.10 |  | \|H^2(V4,Z/2)\| invariants [ 2, 2, 2 ]; Q8 sign table is a cocycle: true, f(i,j), f(j,i) = [ 0, 1 ], symmetric cocycles in its class: 0 | agrees |
| x.grp.extensions.factor-sets.11 |  | 2^3 mod 7 = 1; f(t,t^2) = 1, f(t^2,t) = 4, t.4 = 1; all 7 normalised cocycles satisfy f(x,x^-1) = x.f(x^-1,x): true; some has f(x,x^-1) <> f(x^-1,x): true | agrees |
| x.grp.extensions.factor-sets.12 |  | H^2(C6, Z) [ 6 ]; Z^2/<(k,-6)> for k=0..5: [ [ 0, 2, 3 ], [ 0 ], [ 0, 2 ], [ 0, 3 ], [ 0, 2 ], [ 0 ] ] (rank-1 free part implicit; gcd [ 6, 1, 2, 3, 2, 1 ]) | agrees |
| grp.extensions.h2-of-cyclic | + x.grp.extensions.factor-sets.13 | sweep n<=6, m<=10, every action of C_n on Z/m: 91 modules; H^2 <> A^Q/N(A) or \|K\|/\|(t-1)A\| <> \|A^Q\|/\|N(A)\| in 0; \|H^2(C2, Z/m, -1)\| m=3..12: [ 1, 2, 1, 2, 1, 2, 1, 2, 1, 2 ] | agrees |
| grp.extensions.h2-of-cyclic | item 3 | carry cocycles f_a, a in A^Q, C_n on Z/m, n<=6, m<=8: 228 cases; group of wrong order or (splits <> a in N(A)) in 0 | agrees |
| x.grp.extensions.factor-sets.14 |  | groups of order 16 with an element of order 8: 6 [ "C16", "C8 x C2", "C8 : C2", "D16", "QD16", "Q16" ]; [abelian, involutions]: [ [ true, 1 ], [ true, 3 ], [ false, 3 ], [ false, 9 ], [ false, 5 ], [ false, 1 ] ]; H^2(C2, Z/8, lambda) for lambda=1,3,5,7: [ [ 2 ], [  ], [  ], [ 2 ] ] | agrees |
| x.grp.extensions.factor-sets.15 |  | groups of order 12 with normal C3 and quotient C4: [ "C3 : C4", "C12" ], each has a C4 subgroup: [ true, true ]; H^2(C4, Z/3) trivial, inversion: [  ][  ] | agrees |

### Discrepancies

None found.

## 04-central-extensions.md

Checked: no discrepancy found in 45 claims in 23 units. Not examined: 12 units.

Not CAS-checkable: 8 units (the definition, proofs). Not examined: the theorems `split-central-is-direct`, `central-extensions-of-cyclic` and `commutator-pairing` (some of their content enters the exercise sweeps, not under their own id), and order-lines 09.

Units without a line of their own:

- `grp.extensions.central-extension` [definition]
- `grp.extensions.split-central-is-direct` [theorem]
- `grp.extensions.central-extensions-of-cyclic` [theorem]
- `grp.extensions.commutator-pairing` [theorem]
- `grp.extensions.split-central-is-direct.proof-complement-is-normal` [proof]
- `grp.extensions.split-central-is-direct.proof-multiply-in-coordinates` [proof]
- `grp.extensions.central-extensions-of-cyclic.proof-one-lift-and-its-powers` [proof]
- `grp.extensions.commutator-pairing.proof-change-lifts-by-central-elements` [proof]
- `grp.extensions.commutator-pairing.proof-read-off-the-factor-set` [proof]
- `grp.extensions.central-extensions-of-c2-by-v4.proof-squares-of-lifts-form-a-quadratic-form` [proof]
- `grp.extensions.central-extensions-of-c2-by-v4.proof-enumerate-the-cocycles` [proof]
- `x.grp.extensions.central-extensions.09` [exercise/order-lines]

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.extensions.pair-q8-and-c4xc2-over-c2 |  | C4xC2/<(2,0)> = C2 x C2, doubles of lifts of (1,0),(0,1),(1,1): [ [ false, false ], [ true, true ], [ false, false ] ], complements of <(2,0)>: 0, elements of order 2 outside K: 2; Q8: lesson [g,h] = g h g^-1 h^-1: [i,j] = -1 true, [j,k] = -1 true, [k,i] = -1 true, [-i,j] = [i,j] true, [i,-i] = 1 true, complements of Z(Q8): 0 | agrees |
| grp.extensions.central-extensions-of-c2-by-v4 | (by extensions) | [ 8, true, [ [ "C2 x C2 x C2", 1 ], [ "C4 x C2", 3 ], [ "D8", 3 ], [ "Q8", 1 ] ] ] | agrees |
| grp.extensions.central-extensions-of-c2-by-v4 | normalised cocycles | 16, all bilinear: true; coboundaries (as tables over Vel^2): 2 = {0, x1y2+x2y1}: true; b -> (b(x,x)) takes 8 values, each twice: true | agrees |
| grp.extensions.central-extensions-of-c2-by-v4 | form (values at e1,e2,e1+e2) -> middle group: |  | agrees |
| grp.extensions.central-extensions-of-c2-by-v4 | [ 0, 0, 0 ] C2 x C2 x C2 elements of order 4 | 0 | agrees |
| grp.extensions.central-extensions-of-c2-by-v4 | [ 0, 0, 1 ] D8 elements of order 4 | 2 | agrees |
| grp.extensions.central-extensions-of-c2-by-v4 | [ 0, 1, 0 ] D8 elements of order 4 | 2 | agrees |
| grp.extensions.central-extensions-of-c2-by-v4 | [ 0, 1, 1 ] C4 x C2 elements of order 4 | 4 | agrees |
| grp.extensions.central-extensions-of-c2-by-v4 | [ 1, 0, 0 ] D8 elements of order 4 | 2 | agrees |
| grp.extensions.central-extensions-of-c2-by-v4 | [ 1, 0, 1 ] C4 x C2 elements of order 4 | 4 | agrees |
| grp.extensions.central-extensions-of-c2-by-v4 | [ 1, 1, 0 ] C4 x C2 elements of order 4 | 4 | agrees |
| grp.extensions.central-extensions-of-c2-by-v4 | [ 1, 1, 1 ] Q8 elements of order 4 | 6 | agrees |
| grp.extensions.central-extensions-of-c2-by-v4 | (Vel order of V4 perm elements | [ (), (3,4), (1,2), (1,2)(3,4) ]) | agrees |
| grp.extensions.eg-groups-over-their-centres |  | non-abelian groups of order 8: [ [ "D8", 2, "C2 x C2" ], [ "Q8", 2, "C2 x C2" ] ]; Z(D4) = {e, r^2}: true; Z(Q8) = {1,-1}: true; \|Z(S3)\| = 1 | agrees |
| grp.extensions.eg-cyclic-by-cyclic | and central-extensions-of-cyclic | (m, n): [#central classes, gcd, middle groups equal to Z^2/<(m,0),(-k,n)>]: | agrees |
| grp.extensions.eg-cyclic-by-cyclic | [ 2, 2 ] | 2 2 [ [ "C2 x C2", 1 ], [ "C4", 1 ] ] predicted [ [ "C2 x C2", 1 ], [ "C4", 1 ] ] | agrees |
| grp.extensions.eg-cyclic-by-cyclic | [ 2, 3 ] | 1 1 [ [ "C6", 1 ] ] predicted [ [ "C6", 1 ] ] | agrees |
| grp.extensions.eg-cyclic-by-cyclic | [ 2, 4 ] | 2 2 [ [ "C4 x C2", 1 ], [ "C8", 1 ] ] predicted [ [ "C4 x C2", 1 ], [ "C8", 1 ] ] | agrees |
| grp.extensions.eg-cyclic-by-cyclic | [ 3, 2 ] | 1 1 [ [ "C6", 1 ] ] predicted [ [ "C6", 1 ] ] | agrees |
| grp.extensions.eg-cyclic-by-cyclic | [ 3, 3 ] | 3 3 [ [ "C3 x C3", 1 ], [ "C9", 2 ] ] predicted [ [ "C3 x C3", 1 ], [ "C9", 2 ] ] | agrees |
| grp.extensions.eg-cyclic-by-cyclic | [ 6, 4 ] | 2 2 [ [ "C12 x C2", 1 ], [ "C24", 1 ] ] predicted [ [ "C12 x C2", 1 ], [ "C24", 1 ] ] | agrees |
| grp.extensions.eg-cyclic-by-cyclic | sweep 2<=m,n<=6 | lines where count <> gcd or groups differ from the formula: 0 | agrees |
| grp.extensions.false-central-with-abelian-quotient-is-abelian |  | least order of a non-abelian G with central K, G/K abelian: 8 | agrees |
| grp.extensions.false-pairing-determines-class |  | D4, lifts r, s, rs: q = [ true, false, false ]; Q8 lifts i, j, k: q = [ true, true, true ]; C2 by C2 central classes: [ 2, true, [ [ "C2 x C2", 1 ], [ "C4", 1 ] ] ] | agrees |
| grp.extensions.false-abelian-by-abelian-central-or-split |  | Q8 over <i>: central false, complements 0, j i j^-1 = -i true; least order of (G,N), N, G/N abelian, N not central, N not complemented: 8; extensions of C4 by C2 per action: [ [ 2, true, [ [ "C4 x C2", 1 ], [ "C8", 1 ] ] ], [ 2, false, [ [ "D8", 1 ], [ "Q8", 1 ] ] ] ] | agrees |
| grp.extensions.false-squares-of-lifts-additive |  | Q8 q(e1),q(e2),q(e1+e2) = [ true, true, true ]; D4 (r->e1, s->e2) = [ true, false, false ] | agrees |
| grp.extensions.false-commutator-of-lifts-without-centrality |  | lesson [s,e] = e, [s,r] = s r s^-1 r^-1 = (1,3)(2,4) (r^2 = (1,3)(2,4)); C2xS3: lesson [(1 2),(1 3)] = (1,2,3) order 3 | agrees |
| x.grp.extensions.central-extensions.01 |  | (gh)^2 = [h,g] g^2 h^2 when [h,g] commutes with g: sweep over groups of order <= 32: failures 0 | agrees |
| x.grp.extensions.central-extensions.02 |  | (a) central classes C3 by C2: [ 1, true, [ [ "C6", 1 ] ] ]; (b) normal subgroups of order 2 central, groups of order <= 63: true; (c) C2 x S3 abelian? false | agrees |
| x.grp.extensions.central-extensions.03 | p=2 | \|H\| = 8, Z(H) = {M(0,0,c)}: true, product rule: true, [g,h] = gh(hg)^-1 = M(0,0,ab'-a'b): true, exponent 4 | agrees |
| x.grp.extensions.central-extensions.03 | p=3 | \|H\| = 27, Z(H) = {M(0,0,c)}: true, product rule: true, [g,h] = gh(hg)^-1 = M(0,0,ab'-a'b): true, exponent 3 | agrees |
| x.grp.extensions.central-extensions.03 | p=5 | \|H\| = 125, Z(H) = {M(0,0,c)}: true, product rule: true, [g,h] = gh(hg)^-1 = M(0,0,ab'-a'b): true, exponent 5 | agrees |
| x.grp.extensions.central-extensions.03 | p=7 | \|H\| = 343, Z(H) = {M(0,0,c)}: true, product rule: true, [g,h] = gh(hg)^-1 = M(0,0,ab'-a'b): true, exponent 7 | agrees |
| x.grp.extensions.central-extensions.04 |  | D4 lifts: (a) r->e1, s->e2: q at (r, s, rs) = [ true, false, false ]; (b) r->e2, s->e1: q at (e1,e2,e1+e2) = (s, r, rs) [ false, true, false ]; r->e1+e2, s->e1: e2 is the coset of rs: q at (s, rs, r) [ false, false, true ]; Q8: every element outside the centre has order 4: true | agrees |
| x.grp.extensions.central-extensions.05 |  | central extensions of C6 by C4: [ 2, true, [ [ "C12 x C2", 1 ], [ "C24", 1 ] ] ]; C24 ~ Z^2/<(6,0),(-1,4)>: [ 1, 24 ] | agrees |
| x.grp.extensions.central-extensions.06 |  | (a) SL(2,3): centre 2, quotient A4, complements 0; central extensions of C2 by A4: [ 2, true, [ [ "C2 x A4", 1 ], [ "SL(2,3)", 1 ] ] ]; (b) central extensions of C5 by C6: [ 1, true, [ [ "C30", 1 ] ] ]; (c) see Exercise 3, p=3: exponent 3, non-abelian; central ext C3 by C3^2 groups: [ [ "(C3 x C3) : C3", 2 ], [ "C3 x C3 x C3", 1 ], [ "C9 : C3", 16 ], [ "C9 x C3", 8 ] ] | agrees |
| x.grp.extensions.central-extensions.07 |  | SmallGroup(12,1) = C3 : C4, \|Z\| = 2, quotient S3, involutions 1, complements of Z 0; central extensions of C2 by S3: [ 2, true, [ [ "C3 : C4", 1 ], [ "D12", 1 ] ] ] | agrees |
| x.grp.extensions.central-extensions.08 |  | sweep non-abelian G of order <= 40 (orders divisible by 4) with central K, G/K ~ V4: witnesses 0; S3 x C2 example: g=((1 2),0), h=(e,1): [ true, true, true, "C2 x C2", false, false ] | agrees |
| x.grp.extensions.central-extensions.10 |  | Q8/Z(Q8) = C2 x C2 | agrees |
| x.grp.extensions.central-extensions.11 |  | groups G of order 8k <= 64 (and 96) with G/Z(G) ~ Q8: 0 | agrees |
| x.grp.extensions.central-extensions.12 |  | non-abelian groups of order p^3, p=2,3,5,7: [\|Z\|, G/Z, G'=Z]: [ [ [ 2, "C2 x C2", true ] ], [ [ 3, "C3 x C3", true ] ], [ [ 5, "C5 x C5", true ] ], [ [ 7, "C7 x C7", true ] ] ] | agrees |
| x.grp.extensions.central-extensions.13 |  | groups of order <= 100 with G/Z(G) ~ Cp x Cp: 103, \|G'\| <> p in 0 | agrees |
| x.grp.extensions.central-extensions.14 | (b) | classes 8, abelian middle group in 4 | agrees |
| x.grp.extensions.central-extensions.15 |  | p=3 central ext of C3 by C3^2: [ 27, true, [ [ "(C3 x C3) : C3", 2 ], [ "C3 x C3 x C3", 1 ], [ "C9 : C3", 16 ], [ "C9 x C3", 8 ] ] ]; p=2: [ [ "C2 x C2 x C2", 1 ], [ "C4 x C2", 3 ], [ "D8", 3 ], [ "Q8", 1 ] ] | agrees |
| x.grp.extensions.central-extensions.15 | (groups of order 27 | [ [ "C27", 27 ], [ "C9 x C3", 9 ], [ "(C3 x C3) : C3", 3 ], [ "C9 : C3", 9 ], [ "C3 x C3 x C3", 3 ] ]) | agrees |

### Discrepancies

None found.

## 05-derivations-and-schur-zassenhaus.md

Checked: no discrepancy found in 47 claims in 23 units. Not examined: 15 units.

Not CAS-checkable: 10 units (the definition, proofs, `prove` exercise 10), and the two false statements about infinite groups, `false-divisible-kernel-kills-h1` and `false-coprime-without-finiteness`. Not examined: the theorem `order-kills-cohomology` under its own id, fill-step 03 and order-lines 09.

Units without a line of their own:

- `grp.extensions.derivation` [definition]
- `grp.extensions.order-kills-cohomology` [theorem]
- `grp.extensions.derivation.proof-check-the-identities` [proof]
- `grp.extensions.complements-and-h1.proof-correct-a-homomorphic-section` [proof]
- `grp.extensions.h1-of-cyclic.proof-value-at-the-generator` [proof]
- `grp.extensions.order-kills-cohomology.proof-sum-the-cocycle-over-one-variable` [proof]
- `grp.extensions.schur-zassenhaus-abelian-kernel.proof-average-the-factor-set` [proof]
- `grp.extensions.schur-zassenhaus-abelian-kernel.proof-act-on-classes-of-transversals` [proof]
- `grp.extensions.central-coprime-is-direct.proof-split-and-the-complement-is-normal` [proof]
- `grp.extensions.central-coprime-is-direct.proof-transfer-into-the-kernel` [proof]
- `grp.extensions.false-divisible-kernel-kills-h1` [false-statement]
- `grp.extensions.false-coprime-without-finiteness` [false-statement]
- `x.grp.extensions.derivations-and-schur-zassenhaus.03` [exercise/fill-step]
- `x.grp.extensions.derivations-and-schur-zassenhaus.09` [exercise/order-lines]
- `x.grp.extensions.derivations-and-schur-zassenhaus.10` [exercise/prove]

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.extensions.pair-reflections-in-d3-and-d4 |  | n=3: complements of R 3, classes [ 3 ]; classes under conjugation by R alone: 1 | agrees |
| grp.extensions.pair-reflections-in-d3-and-d4 |  | n=4: complements of R 4, classes [ 2, 2 ]; classes under conjugation by R alone: 2 | agrees |
| grp.extensions.complements-and-h1 |  | sweep over all groups of order <= 24, abelian normal A with a complement: 406 cases; some class size <> [A:A^Q] or A-classes <> G-classes in 0 | agrees |
| grp.extensions.h1-of-cyclic | + order-kills-cohomology | sweep C_n on Z/m, n<=6, m<=10, all actions: 91 modules; \|H^1\| <> \|ker N/(1-t)A\|, or exponent of H^1,H^2 not dividing n, or coprime and nonzero, in 0 | agrees |
| grp.extensions.h1-of-cyclic | non-cyclic Q | H^1, H^2 of V4 on F2 [ 2, 2 ][ 2, 2, 2 ], S3 on Z/3 by sign [ 3 ][ 3 ], S3 on Z/2 [ 2 ][ 2 ], S3 on Z/5 by sign [  ][  ] | agrees |
| grp.extensions.schur-zassenhaus-abelian-kernel |  | sweep over all groups of order <= 60: 720 abelian normal Hall subgroups; not (one class, = subgroups of order [G:A], conjugate by A) in 0 | agrees |
| grp.extensions.central-coprime-is-direct |  | same range, central ones: 573; not (one normal complement = {g : g^\|Q\| = e}) in 0 | agrees |
| grp.extensions.eg-averaging-in-a4 |  | coset (1 2 3)V = [ (2,4,3), (1,2,3), (1,3,4), (1,4,2) ], (1 3 2)V = [ (2,3,4), (1,2,4), (1,3,2), (1,4,3) ] | agrees |
| grp.extensions.eg-averaging-in-a4 | f(t,t), f(t,t^2), f(t^2,t), f(t^2,t^2) = [ (1,4)(2,3), (1,3)(2,4), (1,4)(2,3), (1,3)(2,4) ]; (1 2 3)^2 (1 2 4)^-1 = (1,4)(2,3); c(t) = f(t,t)f(t,t^2) = (1,2)(3,4), c(t^2) = (1,2)(3,4); s'(t) = (2,4,3), s'(t^2) = (2,3,4); subgroup = Stab(1) | true; composed left to right instead (GAP products): s'(t) = (1,3,4) ... stabiliser of [ 2 ] | agrees |
| grp.extensions.eg-averaging-in-a4 | complements of V in A4 | 4, classes 1 | agrees |
| grp.extensions.eg-frobenius-group-of-order-21 |  | H^1(C3, Z/7, t->2) = [  ], SmallGroup(21,1) = C7 : C3, complements of C7: 7, classes 1, Sylow 3-subgroups 7 | agrees |
| grp.extensions.false-complements-are-conjugate |  | V4, complements of <a>: 2 in 2 classes; least order with two classes: [ 4, [ 4, 2 ] ] | agrees |
| grp.extensions.false-conjugate-complements-need-coprime |  | D4, A = {e,r^2,s,r^2 s}: complements [ [ (), (1,4)(2,3) ], [ (), (1,2)(3,4) ] ] classes 1; least order with A abelian normal, complemented, one class, not coprime: [ 8, [ 8, 3 ] ] | agrees |
| grp.extensions.false-h1-counts-complements |  | S3, A3: complements 3, H^1(C2, Z/3 sign) = [  ] (\|Z^1\| = \|H^1\|*[A:A^Q] = 1*3) | agrees |
| grp.extensions.false-hall-subgroup-has-complement |  | A5 subgroups of order 15: 0 | agrees |
| grp.extensions.false-hall-subgroup-has-complement | groups of order < 60 | 1033 Hall orders d occurring; n/d not a subgroup order in 0 | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.01 |  | m, H^1(C2, Z/m sign), complements of R in D_m, classes: | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.01 | [ 2, [ 2 ], 2, 2, 2 ]  [m, H^1, \|H^1\|*\|B^1\|, complements, classes] |  | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.01 | [ 3, [  ], 3, 3, 1 ]  [m, H^1, \|H^1\|*\|B^1\|, complements, classes] |  | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.01 | [ 4, [ 2 ], 4, 4, 2 ]  [m, H^1, \|H^1\|*\|B^1\|, complements, classes] |  | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.01 | [ 5, [  ], 5, 5, 1 ]  [m, H^1, \|H^1\|*\|B^1\|, complements, classes] |  | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.01 | [ 6, [ 2 ], 6, 6, 2 ]  [m, H^1, \|H^1\|*\|B^1\|, complements, classes] |  | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.01 | [ 7, [  ], 7, 7, 1 ]  [m, H^1, \|H^1\|*\|B^1\|, complements, classes] |  | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.01 | [ 8, [ 2 ], 8, 8, 2 ]  [m, H^1, \|H^1\|*\|B^1\|, complements, classes] |  | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.01 | [ 9, [  ], 9, 9, 1 ]  [m, H^1, \|H^1\|*\|B^1\|, complements, classes] |  | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.01 | [ 10, [ 2 ], 10, 10, 2 ]  [m, H^1, \|H^1\|*\|B^1\|, complements, classes] |  | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.01 | [ 11, [  ], 11, 11, 1 ]  [m, H^1, \|H^1\|*\|B^1\|, complements, classes] |  | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.01 | [ 12, [ 2 ], 12, 12, 2 ]  [m, H^1, \|H^1\|*\|B^1\|, complements, classes] |  | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.02 |  | d(t)=1 on Z/3 sign: d(t^2) = d(t) + t.d(t) = 0 = d(e)=0; d(t^-1) = 1, -d(t) = 2 | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.04 |  | S4: complements of V 4 = point stabilisers true, classes 1; A4: complements [ [ (), (2,3,4), (2,4,3) ], [ (), (1,2,3), (1,3,2) ], [ (), (1,2,4), (1,4,2) ], [ (), (1,3,4), (1,4,3) ] ], classes 1; C_V(H4) = [ () ] | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.05 |  | [ [ "C3 : C4", 3, 1, "C4" ], [ "C12", 1, 1, "C4" ], [ "D12", 3, 1, "C2 x C2" ], [ "C6 x C2", 1, 1, "C2 x C2" ] ] | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.06 |  | p, complements of a subgroup of order p in Cp x Cp, classes: [ [ 2, 2, 2 ], [ 3, 3, 3 ], [ 5, 5, 5 ], [ 7, 7, 7 ] ] | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.07 |  | sweep orders <= 60: 321 normal abelian Sylow subgroups; subgroups of order [G:P] in more than one class: 0 | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.08 |  | b in {0,2} with 2b = 2 in Z/4: [  ] | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.11 |  | H^1(S3, W) = [ 3 ], H^2(S3, W) = [  ]; H^1(C2, Z sign) = [ 2 ], H^2 = [  ] | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.11 | W x\| S3 | order 54, complements of W 9, classes 3, class sizes [ 3, 3, 3 ] | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.12 |  | sweep orders <= 100 except 64, 96: 255 groups with gcd(\|Z\|,[G:Z])=1; failures 0; S3 x C5: \|Z\| 5; D4/Z(D4) centre order 4 | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.13 |  | groups of order 20: [ [ "C5 : C4", 1, "C4" ], [ "C20", 1, "C4" ], [ "C5 : C4", 5, "C4" ], [ "D20", 11, "C2 x C2" ], [ "C10 x C2", 3, "C2 x C2" ] ] | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.14 |  | p=2 block size k=1: \|G\|=2, complements 1, classes 1, G ~ C2, exponent 2 | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.14 |  | p=2 block size k=2: \|G\|=8, complements 2, classes 1, G ~ D8, exponent 4 | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.14 |  | p=3 block size k=1: \|G\|=3, complements 1, classes 1, G ~ C3, exponent 3 | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.14 |  | p=3 block size k=2: \|G\|=27, complements 9, classes 3, G ~ (C3 x C3) : C3, exponent 3 | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.14 |  | p=3 block size k=3: \|G\|=81, complements 9, classes 1, G ~ (C3 x C3 x C3) : C3, exponent 9 | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.14 |  | p=5 block size k=1: \|G\|=5, complements 1, classes 1, G ~ C5, exponent 5 | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.14 |  | p=5 block size k=2: \|G\|=125, complements 25, classes 5, G ~ (C5 x C5) : C5, exponent 5 | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.14 |  | p=5 block size k=3: \|G\|=625, complements 125, classes 5, G ~ ((C5 x C5) : C5) : C5, exponent 5 | agrees |
| x.grp.extensions.derivations-and-schur-zassenhaus.15 |  | sweep all groups of order <= 24: 1268 triples (A, H) with A complemented in H, gcd(\|A\|,[G:H])=1; A not complemented in G: 0 | agrees |

### Discrepancies

None found.

## 06-transfer.md

Checked: no discrepancy found in 28 claims in 22 units. Not examined: 9 units.

Not CAS-checkable: 5 units (proofs). The theorems `transfer-cycle-formula` and `transfer-into-central-subgroup` have no line under their own id but are swept on the line labelled `grp.extensions.transfer` (659 pairs, all five tests with 0 failures); they are still counted as not examined. Not examined: fill-step 08 and order-lines 09.

Units without a line of their own:

- `grp.extensions.transfer-cycle-formula` [theorem]
- `grp.extensions.transfer-into-central-subgroup` [theorem]
- `grp.extensions.transfer.proof-change-the-transversal-and-reindex` [proof]
- `grp.extensions.transfer.proof-monomial-matrices` [proof]
- `grp.extensions.transfer-cycle-formula.proof-telescope-along-each-cycle` [proof]
- `grp.extensions.transfer-cycle-formula.proof-choose-the-transversal-along-the-cycles` [proof]
- `grp.extensions.transfer-into-central-subgroup.proof-conjugates-of-central-elements` [proof]
- `x.grp.extensions.transfer.08` [exercise/fill-step]
- `x.grp.extensions.transfer.09` [exercise/order-lines]

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.extensions.pair-gauss-lemma-and-sign-of-s3 |  | mod 7, factors for g=3: [ 1, -1, 1 ], g=2: [ 1, -1, -1 ]; V(g) for g=1..6: [ 1, 1, -1, 1, -1, -1 ]; squares mod 7: [ 1, 2, 4 ] | agrees |
| grp.extensions.pair-gauss-lemma-and-sign-of-s3 | S3, H=<(1 2)>, transversal e,(1 3),(2 3) | cosets [ [ (), (1,2) ], [ (1,2,3), (1,3) ], [ (2,3), (1,3,2) ] ]; factors of (1 2): [ (1,2), (1,2), (1,2) ], of (1 2 3): [ (1,2), (), (1,2) ]; V on S3: [ [ (), () ], [ (2,3), (1,2) ], [ (1,2), (1,2) ], [ (1,2,3), () ], [ (1,3,2), () ], [ (1,3), (1,2) ] ] | agrees |
| grp.extensions.transfer | / transfer-cycle-formula / transfer-into-central-subgroup / x.grp.extensions.transfer.06 | sweep over all proper subgroup classes H of all groups of order <= 24: 659 pairs; failures [transversal-dependence, not a homomorphism, cycle formula, central power map, V_R <> V] = [ 0, 0, 0, 0, 0 ] | agrees |
| grp.extensions.eg-transfer-from-the-integers | (arithmetic, n<=10, \|a\|<=20) | sum of factors = na: true | agrees |
| grp.extensions.eg-transfer-from-s4-to-d4 |  | H' = [ (), (1,3)(2,4) ], \|H/H'\| = 4; lesson (2 3)(1 2)(2 3) = (1,3); V((1 2)) = (1 3)H': true; V even -> trivial, odd -> (1 3)H': true; cycle type of (1 2) on cosets: [ 2, 1 ] | agrees |
| grp.extensions.false-transfer-without-abelianising |  | n=1, t=(1 3): lesson t^-1 (1 2) t = (2,3); S4/D4 transversal e,(2 3),(3 4), g=(1 2 3): factors [ (1,3), (1,2)(3,4), (1,2,3,4) ], product in order (1,3)(2,4), opposite order () | agrees |
| grp.extensions.false-transfer-restricts-to-projection |  | C4: V(2) = () (identity of H) vs c4^2 = (1,3)(2,4); V4, H=<(1,2)>: V((1,2)) = (); least order of (G,H) with V\|_H <> quotient map: 4 | agrees |
| grp.extensions.false-power-map-with-abelian-subgroup |  | (1 2)^2 (1 3)^2 = (), lesson (1 2)(1 3) = (1,3,2), its square (1,2,3); factors of (1 2 3), transversal e,(1 2): [ (1,2,3), (1,3,2) ]; V on S3 -> A3 trivial: true | agrees |
| x.grp.extensions.transfer.01 |  | V on (1, i, j, k, -1, -i, -j, -k) = [ (), (), (1,3)(2,4)(5,7)(6,8), (1,3)(2,4)(5,7)(6,8), (), (), (1,3)(2,4)(5,7)(6,8), (1,3)(2,4)(5,7)(6,8) ] (1=(), -1=(1,3)(2,4)(5,7)(6,8)); factors of i: [ (1,5,3,7)(2,8,4,6), (1,7,3,5)(2,6,4,8) ] (-i = (1,7,3,5)(2,6,4,8)); to Z(Q8): [ () ] | agrees |
| x.grp.extensions.transfer.02 |  | V(g^k) = g^(3k) for all k: true; kernel = <g^4>: [ 0, 4, 8 ] | agrees |
| x.grp.extensions.transfer.03 |  | K = [ (), (2,4), (1,3), (1,3)(2,4) ]; V(r), V(s), V(rs) = [ (1,3)(2,4), (1,3)(2,4), () ] (r^2 = (1,3)(2,4)); kernel [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ] | agrees |
| x.grp.extensions.transfer.04 |  | A5 -> A4/A4' (A4 = Stab(5)): image [ <identity> of ... ], \|A4/A4'\| = 3 | agrees |
| x.grp.extensions.transfer.05 |  | S3, A3: lesson t^-1 g t = (1,3,2), V((1 2 3)) = (), g^2 = (1,3,2); sweep index 2, orders <= 32, V(g) = g^2 H' for g outside H: failures 0 | agrees |
| x.grp.extensions.transfer.07 |  | sweep orders <= 24, proper subgroups: injective transfers 0 | agrees |
| x.grp.extensions.transfer.10 |  | lesson a t = (2,4,3), t a = (1,3,4), t^-1 a t = (1,3)(2,4), t a t^-1 = (1,4)(2,3); factors of a, transversal e, t, t^2: [ (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ]; V(a) = (); product of the three involutions () | agrees |
| x.grp.extensions.transfer.11 |  | S4 -> V4 on V4: [ (), (), (), () ]; with the transversal Stab(4): [ (), (), (), () ] | agrees |
| x.grp.extensions.transfer.12 |  | odd p < 60: (-1)^mu(g) = g^((p-1)/2) mod p = [g is a square] for all g: true; p=7: mu(2) = 2, mu(3) = 1 | agrees |
| x.grp.extensions.transfer.13 |  | sweep orders <= 16, all K <= H (H up to conjugacy): 1970 pairs, V_GK <> Vbar o V_GH in 0 | agrees |
| x.grp.extensions.transfer.14 |  | sweep orders <= 100 except 64, 96: 349 central Sylow subgroups, without a normal complement: 0; S3 x C5: V = g^6 true, kernel ~ S3 | agrees |
| x.grp.extensions.transfer.15 |  | groups of order 2m, m odd, 2m <= 198, without a normal subgroup of index 2: 0 | agrees |
| x.grp.extensions.transfer.16 |  | n, V((1 2)) as a sign, V = sign^n on S_n: | agrees |
| x.grp.extensions.transfer.16 | n=3 | \|H/H'\| = 2, V((1 2)) -> -1, V = sign^n on generators: true | agrees |
| x.grp.extensions.transfer.16 | n=4 | \|H/H'\| = 2, V((1 2)) -> 1, V = sign^n on generators: true | agrees |
| x.grp.extensions.transfer.16 | n=5 | \|H/H'\| = 2, V((1 2)) -> -1, V = sign^n on generators: true | agrees |
| x.grp.extensions.transfer.16 | n=6 | \|H/H'\| = 2, V((1 2)) -> 1, V = sign^n on generators: true | agrees |
| x.grp.extensions.transfer.16 | n=7 | \|H/H'\| = 2, V((1 2)) -> -1, V = sign^n on generators: true | agrees |
| x.grp.extensions.transfer.16 | A_n point stabiliser abelianisation orders n=5..8 | [ 3, 1, 1, 1 ] | agrees |
| x.grp.extensions.transfer.17 |  | even orders <= 200 except 64, 128, 192: 455 groups with cyclic Sylow 2-subgroup; no normal subgroup of index 2, or odd-order elements not a subgroup of index 2^a: 0 | agrees |

### Discrepancies

None found.

## 07-schur-centre-finite-index.md

Checked: no discrepancy found in 31 claims in 18 units. Not examined: 15 units.

Not CAS-checkable: 8 units (proofs, `prove` exercises 03 and 15). The theorems `commutators-depend-on-cosets`, `derived-exponent-divides-index`, `commutator-power-shortens`, `schur-centre-finite-index` and `finite-derived-finitely-generated` are about possibly infinite groups; the finite cases are swept on unlabelled "(theorem sweep)" lines (orders $\le 80$ except 64), and they are counted as not examined. True-false exercise 14 is about infinite groups (part (b) uses the infinite witness of `false-converse-of-schur`) and is not CAS-checkable. The witness of `grp.extensions.false-commutators-fill-the-derived-subgroup` has no line under its own id, but every number in it ($\lvert G_4 \rvert = 1024$, $n = 16$, $\lvert G_4' \rvert = 64$, $Z(G_4) = G_4'$, 36 commutators, $(0, e_{12} + e_{34})$ not a commutator and equal to $[(e_1,0),(e_2,0)][(e_3,0),(e_4,0)]$) is on the $G_4$ line below, with no discrepancy.

Units without a line of their own:

- `grp.extensions.commutators-depend-on-cosets` [theorem]
- `grp.extensions.derived-exponent-divides-index` [theorem]
- `grp.extensions.commutator-power-shortens` [theorem]
- `grp.extensions.schur-centre-finite-index` [theorem]
- `grp.extensions.finite-derived-finitely-generated` [theorem]
- `grp.extensions.commutators-depend-on-cosets.proof-cancel-central-factors` [proof]
- `grp.extensions.derived-exponent-divides-index.proof-transfer-is-the-power-map` [proof]
- `grp.extensions.commutator-power-shortens.proof-conjugate-the-central-power` [proof]
- `grp.extensions.schur-centre-finite-index.proof-transfer-and-finite-generation` [proof]
- `grp.extensions.schur-centre-finite-index.proof-bounded-commutator-length` [proof]
- `grp.extensions.finite-derived-finitely-generated.proof-classes-of-generators` [proof]
- `grp.extensions.false-commutators-fill-the-derived-subgroup` [false-statement]
- `x.grp.extensions.schur-centre-finite-index.03` [exercise/prove]
- `x.grp.extensions.schur-centre-finite-index.14` [exercise/true-false]
- `x.grp.extensions.schur-centre-finite-index.15` [exercise/prove]

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.extensions.pair-z-times-s3-and-heisenberg-mod-squares | case 1 (C12 x S3 as a model) | \|Z\|/12 = 1, index 6, commutators 3, G' order 3, commutators = G': true; lesson [(1 2),(1 2 3)] = (1,2,3), [(1 2 3),(1 2)] = (1,3,2) | agrees |
| grp.extensions.pair-z-times-s3-and-heisenberg-mod-squares | case 2 (H_2 with a,b mod 2) | centre = {a,b even}: true, index 4, commutators 2, \|G'\| 2, commutator of (a,b,c),(a',b',c') = (0,0,ab'-a'b): true | agrees |
| grp.extensions.pair-z-times-s3-and-heisenberg-mod-squares | case 2 (H_2 with a,b mod 4) | centre = {a,b even}: true, index 4, commutators 2, \|G'\| 2, commutator of (a,b,c),(a',b',c') = (0,0,ab'-a'b): true | agrees |
| grp.extensions.pair-z-times-s3-and-heisenberg-mod-squares | case 2 (H_2 with a,b mod 6) | centre = {a,b even}: true, index 4, commutators 2, \|G'\| 2, commutator of (a,b,c),(a',b',c') = (0,0,ab'-a'b): true | agrees |
| grp.extensions.eg-exponent-in-small-groups |  | [G, n, commutators, G', \|G'\|, exp G'] = [ [ "S3", 6, 3, "C3", 3, 3 ], [ "D4", 4, 2, "C2", 2, 2 ], [ "Q8", 4, 2, "C2", 2, 2 ], [ "A4", 12, 4, "C2 x C2", 4, 2 ], [ "SL(2,3)", 12, 8, "Q8", 8, 4 ] ]; exp \| n and #comm <= (n-1)^2+1 in every row: true; Z(D4) = [ (), (1,3)(2,4) ] | agrees |
| (theorem sweep) | theorems of lesson 07, all groups of order <= 80 except 64 (456 groups) | failures of [#comm <= (n-1)^2+1, exp G' \| n, depends on cosets, [G:Z] <= \|G'\|^k with k = rank, c^(n+1) identity and c^n central] = [ 0, 0, 0, 0, 0 ] | agrees |
| grp.extensions.false-abelian-subgroup-of-finite-index-suffices |  | [s, r^t] = r^(-2t) for t in -5..5: true; [s,r] = r^-2: true, [s,r^2] = r^-4: true; s r has order 2: true and r = s * (s r): true | agrees |
| grp.extensions.false-converse-of-schur | , 1 places | \|G\| 8, \|Z\| 2, \|G'\| 2, index 4, max class size 2, inverse (a,b,c+a.b): true, exponent 4, IdGroup [ 8, 3 ] = D8: true, x1 y1 has order 4 | agrees |
| grp.extensions.false-converse-of-schur | , 2 places | \|G\| 32, \|Z\| 2, \|G'\| 2, index 16, max class size 2, inverse (a,b,c+a.b): true, exponent 4, IdGroup [ 32, 49 ] | agrees |
| grp.extensions.false-converse-of-schur | , 3 places | \|G\| 128, \|Z\| 2, \|G'\| 2, index 64, max class size 2, inverse (a,b,c+a.b): true, exponent 4, IdGroup [ 128, 2326 ] | agrees |
| grp.extensions.false-central-by-finite-is-finite-times-abelian |  | (a,b,c)^k = (ka, kb, ...) for k in 1..6, \|a\|,\|b\| <= 3: true; [(1,0,c),(0,1,c')] third coordinate mod 2 = [ [ 1, 1 ], [ 1, 1 ] ] | agrees |
| x.grp.extensions.schur-centre-finite-index.16 (also the witness of `grp.extensions.false-commutators-fill-the-derived-subgroup`) | G_2 | [\|G\|, n, \|G'\|, #commutators, Z = G'] (+ for d=4: (0,e12+e34) in G', is a commutator, = [(e1,0),(e2,0)][(e3,0),(e4,0)]) = [ 8, 4, 2, 2, true ] | agrees |
| x.grp.extensions.schur-centre-finite-index.16 (also the witness of `grp.extensions.false-commutators-fill-the-derived-subgroup`) | G_3 | [\|G\|, n, \|G'\|, #commutators, Z = G'] (+ for d=4: (0,e12+e34) in G', is a commutator, = [(e1,0),(e2,0)][(e3,0),(e4,0)]) = [ 64, 8, 8, 8, true ] | agrees |
| x.grp.extensions.schur-centre-finite-index.16 (also the witness of `grp.extensions.false-commutators-fill-the-derived-subgroup`) | G_4 | [\|G\|, n, \|G'\|, #commutators, Z = G'] (+ for d=4: (0,e12+e34) in G', is a commutator, = [(e1,0),(e2,0)][(e3,0),(e4,0)]) = [ 1024, 16, 64, 36, true, [ true, false, true ] ] | agrees |
| x.grp.extensions.schur-centre-finite-index.16 |  | d=5 (by the commutator formula): commutators 156, \|G'\| = 2^10; 1 + planes (2^d-1)(2^d-2)/6 for d=2..5: [ 2, 8, 36, 156 ]; n^((d-1)/2) = 2^(d(d-1)/2): [ [ 4, 2 ], [ 8, 8 ], [ 16, 64 ], [ 32, 1024 ] ] | agrees |
| x.grp.extensions.schur-centre-finite-index.01 | (C4 as a model of Z) | Q8 part: index 4, commutators 2, \|G'\| 2, exp 2; A4 part: index 12, commutators 4, G' C2 x C2, exp 2; Q8 [i,j] = -1: true; lesson [(1 2 3),(1 2 4)] = (1,2)(3,4) | agrees |
| x.grp.extensions.schur-centre-finite-index.02 | m=2 (a,b mod m) | index 4, centre = {m\|a, m\|b}: true, commutators 2, G' cyclic of order 2: true | agrees |
| x.grp.extensions.schur-centre-finite-index.02 | m=3 (a,b mod m) | index 9, centre = {m\|a, m\|b}: true, commutators 3, G' cyclic of order 3: true | agrees |
| x.grp.extensions.schur-centre-finite-index.02 | m=4 (a,b mod m) | index 16, centre = {m\|a, m\|b}: true, commutators 4, G' cyclic of order 4: true | agrees |
| x.grp.extensions.schur-centre-finite-index.02 | m=5 (a,b mod m) | index 25, centre = {m\|a, m\|b}: true, commutators 5, G' cyclic of order 5: true | agrees |
| x.grp.extensions.schur-centre-finite-index.02 | m=6 (a,b mod m) | index 36, centre = {m\|a, m\|b}: true, commutators 6, G' cyclic of order 6: true | agrees |
| x.grp.extensions.schur-centre-finite-index.04 |  | groups of order <= 100 (not 64) with [G:Z] = 4: 62, \|G'\| <> 2: 0 | agrees |
| x.grp.extensions.schur-centre-finite-index.05 |  | SL(2,3) index 12, \|G'\| 8, exp G' 4; det a, b = [ Z(3)^0, Z(3)^0 ], ab = a^-1 b^-1: true, ab = [[1,-1],[-1,-1]]: true, [a,b] = (ab)^2 = -I: true | agrees |
| x.grp.extensions.schur-centre-finite-index.06 |  | groups of order <= 100 (not 64) with [G:Z] a prime power > 1: 143, G' not a p-group for that p: 0 | agrees |
| x.grp.extensions.schur-centre-finite-index.07 |  | [s, (p,q)] = (q-p, p-q) for \|p\|,\|q\| <= 4: true, s (1,0) s^-1 = (0,1): true, (1,1) commutes with s: true | agrees |
| x.grp.extensions.schur-centre-finite-index.08 |  | D_infinity s(k) = -k and sr(k) = -k-1 have order 2: [ true, true ] (ss*rr is the matrix of k -> -(k+1) acting on columns: [ [ -1, -1 ], [ 0, 1 ] ]) | agrees |
| x.grp.extensions.schur-centre-finite-index.09 |  | steps 1-4 on generator pairs, groups of order <= 60 except 32: failures 0 | agrees |
| x.grp.extensions.schur-centre-finite-index.10 |  | S3, H = A3: Z(H) = A3: true, D = H n Z(S3) = [ () ] | agrees |
| x.grp.extensions.schur-centre-finite-index.11 | (H_2 with a,b mod 8) | k with g -> g^k a homomorphism, k = 0..15: [ 0, 1, 4, 5, 8, 9, 12, 13 ]; x^2 y^2 = [ 2, 2, 0 ], (xy)^2 = [ 2, 2, 1 ]; r(r-1)/2 for r = 0..3: [ 0, 0, 1, 3 ] | agrees |
| x.grp.extensions.schur-centre-finite-index.12 |  | groups of order <= 100 (not 64), G/Z abelian non-trivial: 94, exp G' not dividing exp G/Z: 0 | agrees |
| x.grp.extensions.schur-centre-finite-index.13 |  | groups of order <= 100 (not 64) with G/Z of order 6 (so ~ S3): 44, G' not C3: 0; those of order <= 12: [ "S3", "C3 : C4", "D12" ]; dicyclic 12: \|Z\| 2, G/Z S3 | agrees |

### Discrepancies

None found.

## 08-burnside-normal-complement.md

Checked: no discrepancy found in 26 claims in 24 units. Not examined: 14 units.

Not CAS-checkable: 9 units (the definition, proofs). The theorems `burnside-fusion`, `focal-subgroup`, `burnside-normal-complement` and `cyclic-sylow-smallest-prime` are swept on the two unlabelled "(theorem sweep)" lines (pairs $(G, p)$ with $\lvert G \rvert \le 60$, and an explicit transfer for $\lvert G \rvert \le 40$ except 32); they are counted as not examined. Not examined: order-lines 02.

Units without a line of their own:

- `grp.extensions.normal-p-complement` [definition]
- `grp.extensions.burnside-fusion` [theorem]
- `grp.extensions.focal-subgroup` [theorem]
- `grp.extensions.burnside-normal-complement` [theorem]
- `grp.extensions.cyclic-sylow-smallest-prime` [theorem]
- `grp.extensions.normal-p-complement.proof-orders-in-the-quotient` [proof]
- `grp.extensions.burnside-fusion.proof-two-sylows-in-a-centraliser` [proof]
- `grp.extensions.focal-subgroup.proof-transfer-modulo-fusion` [proof]
- `grp.extensions.burnside-normal-complement.proof-transfer-is-a-power-map-on-p` [proof]
- `grp.extensions.burnside-normal-complement.proof-focal-subgroup-is-trivial` [proof]
- `grp.extensions.cyclic-sylow-smallest-prime.proof-no-room-in-the-automorphism-group` [proof]
- `grp.extensions.cyclic-sylow-smallest-prime.proof-sign-of-the-regular-representation` [proof]
- `grp.extensions.simple-group-order-restriction.proof-normaliser-in-gl2` [proof]
- `x.grp.extensions.burnside-normal-complement.02` [exercise/order-lines]

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.extensions.pair-s3-at-2-and-a4-at-3 |  | S3, p=2: \|N(P)\| 2, p'-elements form normal A3: true; A4, p=3: \|N(P)\| 3, 3'-elements = V4: true, HasNPC true; A4, p=2: odd-order elements 9, HasNPC false, (1 2)(3 4) conjugated by (1 2 3) (lesson g x g^-1 = x^g in GAP): (1,4)(2,3) | agrees |
| (theorem sweep) | theorems of lesson 08, (G,p) with \|G\| <= 60 (545 pairs) | failures of [Burnside, N=C => P abelian, converse for abelian P, cyclic Sylow at smallest prime, focal = P n G' >= P', Ex16 P n G' = P n N'] = [ 0, 0, 0, 0, 0, 0 ] | agrees |
| (theorem sweep) | focal-subgroup part 4 and Burnside part 1 via an explicit transfer, (G,p) with \|G\| <= 40 except 32, P not all of G | 178 pairs, failures 0 | agrees |
| grp.extensions.eg-transfer-in-a4-at-3 |  | V((1 2 3)) = image of (1,2,3); kernel = V4: true; cosets fixed by x among V4 transversal: 1 (in GAP product t^-1 x t; the lesson's t^-1 x t is the same test up to the anti-isomorphism) | agrees |
| grp.extensions.eg-two-simple-groups-against-the-bound |  | A5: \|N(V4)\| 12, N = A4 fixing 5: true, C(V4) = V4: true; G168: order 168, simple true, Sylow 2 D8, ~ GL(3,2): true; normal p-complements: A5 [ false, false, false ], G168 [ false, false, false ] | agrees |
| grp.extensions.simple-group-order-restriction |  | non-abelian simple groups of order <= 10^5: 31, failing the restriction: [  ] | agrees |
| grp.extensions.false-abelian-sylow-suffices |  | S3 p=3: abelian P true, NPC false; least order with abelian Sylow and no NPC: [ 6, [ 6, 1 ] ] | agrees |
| grp.extensions.false-smallest-prime-abelian-sylow |  | A4 p=2 NPC false; least order (smallest prime, abelian Sylow, no NPC): [ 12, [ 12, 3 ] ]; least odd order: fail | agrees |
| grp.extensions.false-self-normalising-sylow-suffices |  | S4: N(P) = P true, NPC false; least order with some N(P)=P and no NPC: [ 24, [ 24, 12 ] ]; least odd p: fail; C6 at 2: hypothesis true | agrees |
| grp.extensions.false-fusion-in-the-centraliser |  | C_A4(V4) = V4: true, involutions conjugate in A4: true; lesson conjugation by (1 2 3), (1 3 2) of (1 2)(3 4): [ (1,4)(2,3), (1,3)(2,4) ] | agrees |
| grp.extensions.false-subgroup-not-sylow |  | C4, Q of order 2: complements 0; least order of (G, p-subgroup Q central in N(Q), no normal complement to Q): [ 4, [ 4, 1 ] ] | agrees |
| x.grp.extensions.burnside-normal-complement.01 |  | [group, p, P, \|N(P)\|, P central in N(P), NPC, \|NPC\|] = [ [ "C12", 2, "C4", 12, true, true, 3 ], [ "C12", 3, "C3", 12, true, true, 4 ], [ "C2xC6", 2, "C2 x C2", 12, true, true, 3 ], [ "C2xC6", 3, "C3", 12, true, true, 4 ], [ "A4", 2, "C2 x C2", 12, false, false, 12 ], [ "A4", 3, "C3", 3, true, true, 4 ], [ "D6", 2, "C2 x C2", 4, true, true, 3 ], [ "D6", 3, "C3", 12, false, false, 12 ], [ "Dic3", 2, "C4", 4, true, true, 3 ], [ "Dic3", 3, "C3", 12, false, false, 12 ] ] | agrees |
| x.grp.extensions.burnside-normal-complement.03 |  | (a) D4 at 2: NPC true, hypothesis false; D4 x C3: NPC true, hypothesis false; (b) subgroups containing a Sylow p-subgroup, groups of order <= 60, when hypothesis holds: 1238, without NPC: 0 | agrees |
| x.grp.extensions.burnside-normal-complement.04 |  | Foc(P) = [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ] = P n A4: true, P' = [ (), (1,3)(2,4) ], \|P/P'\| 4, transfer image order 2; Foc(Q) = Q: true, transfer to Q trivial: true | agrees |
| x.grp.extensions.burnside-normal-complement.05 |  | numbers excluded by the restriction: [ 30, 105, 140, 220, 1001 ]; groups of order 200 with normal Sylow 5: true; 300 divides 360: false | agrees |
| x.grp.extensions.burnside-normal-complement.06 |  | groups of order 4m, m odd <= 49: (a) cyclic Sylow 2: 124, without normal subgroup of index 4: 0; (b) V4 Sylow: 132, without: 20, first [ [ 12, 3 ], [ 36, 3 ], [ 36, 11 ] ] (A4 = [12,3]); C5:C4 = SmallGroup(20,3): cyclic Sylow true, NPC C5 true | agrees |
| x.grp.extensions.burnside-normal-complement.07 |  | transfer A4 -> V4 trivial: true, Foc(V4) = V4: true, (1 2 3) commutes with (1 2)(3 4): false | agrees |
| x.grp.extensions.burnside-normal-complement.08 |  | non-abelian group of order 21: N(P3) = P3: true, NPC = Sylow 7: true; odd orders <= 495 with 3 \|\| n and fewer than 60 groups: orders with a group without NPC at 3: 0 | agrees |
| x.grp.extensions.burnside-normal-complement.09 |  | groups of order 396: 30, simple: 0, divisors of 36 that are 1 mod 11: [ 1, 12 ], groups of order 33 all cyclic: true | agrees |
| x.grp.extensions.burnside-normal-complement.10 |  | S4, x=(1 3)(2 4), y=(1 2)(3 4) in P: [ true, true ], conjugate in N(P)=P: false; least order with fusion not controlled by N(P): [ 24, [ 24, 12 ] ] | agrees |
| x.grp.extensions.burnside-normal-complement.11 | (a) | groups of order <= 200 except 64,128,192, failures of Z n G' n P <= P': 0; (c) SL(2,3): -I in Z n G': true, G' Q8 | agrees |
| x.grp.extensions.burnside-normal-complement.12 |  | NPC for all p <=> nilpotent, same range: failures 0 | agrees |
| x.grp.extensions.burnside-normal-complement.13 |  | groups with V4 Sylow 2-subgroup, same range: 132, not exactly one of (i),(ii): 0; first with (ii): [ [ 12, 3 ], [ 36, 3 ], [ 36, 11 ], [ 60, 5 ] ]; D6 (i): true, A5 (ii): true | agrees |
| x.grp.extensions.burnside-normal-complement.14 |  | S3 x C3 p=3: P abelian true, hypothesis false, normal subgroup of index 3 true, NPC false, \|Foc\| 3, transfer image 3 | agrees |
| x.grp.extensions.burnside-normal-complement.15 |  | A5: [p, P, \|N\|, \|C\|, P abelian, N = C] = [ [ 2, "C2 x C2", 12, 4, true, false ], [ 3, "C3", 6, 3, true, false ], [ 5, "C5", 10, 5, true, false ] ]; N((1 2 3)) = listed six: true, (2 5)(3 4) inverts (1 2 3 4 5): true; simple groups <= 10^5 with some Sylow in Z(N(P)): 0 (of 18 simple groups of order <= 20000) | agrees |
| x.grp.extensions.burnside-normal-complement.16 |  | A5 p=2: N' = P true | agrees |

### Discrepancies

None found.

## 09-all-sylow-cyclic.md

Checked: no discrepancy found in 28 claims in 24 units. Not examined: 17 units.

Not CAS-checkable: 12 units (proofs, `prove` exercises 08, 09, 10, 16). The theorems `z-group-is-solvable`, `cyclic-sylow-in-or-out-of-derived` and `all-sylow-cyclic` are swept on the unlabelled main sweep line (406 Z-groups of order $\le 200$ except 64, 128, 192); they are counted as not examined. Not examined: fill-step 12 and order-lines 13.

Units without a line of their own:

- `grp.extensions.z-group-is-solvable` [theorem]
- `grp.extensions.cyclic-sylow-in-or-out-of-derived` [theorem]
- `grp.extensions.all-sylow-cyclic` [theorem]
- `grp.extensions.coprime-automorphism-of-cyclic-p-group.proof-kernel-of-reduction-is-a-p-group` [proof]
- `grp.extensions.z-group-is-solvable.proof-normal-complement-for-the-smallest-prime` [proof]
- `grp.extensions.cyclic-sylow-in-or-out-of-derived.proof-coprime-automorphisms-of-a-cyclic-p-group` [proof]
- `grp.extensions.all-sylow-cyclic.proof-each-sylow-in-or-out-of-derived` [proof]
- `grp.extensions.all-sylow-cyclic.proof-one-prime-at-a-time-in-a-quotient` [proof]
- `grp.extensions.z-group-converse.proof-compute-the-derived-subgroup` [proof]
- `grp.extensions.z-group-isomorphism.proof-change-the-generator-of-the-complement` [proof]
- `grp.extensions.cyclic-numbers.proof-read-off-the-structure-theorem` [proof]
- `x.grp.extensions.all-sylow-cyclic.08` [exercise/prove]
- `x.grp.extensions.all-sylow-cyclic.09` [exercise/prove]
- `x.grp.extensions.all-sylow-cyclic.10` [exercise/prove]
- `x.grp.extensions.all-sylow-cyclic.12` [exercise/fill-step]
- `x.grp.extensions.all-sylow-cyclic.13` [exercise/order-lines]
- `x.grp.extensions.all-sylow-cyclic.16` [exercise/prove]

| Unit | Claim (as computed) | GAP | Verdict |
|---|---|---|---|
| grp.extensions.pair-s3-and-f20 |  | S3: Z-group true, lesson [b,a] = (1,2,3), b a b^-1 = (1,3,2), n2 = 3; F20 (affine maps, row action, so GAP product = composition left to right): \|G\| 20, Z-group true, \|G'\| 5, G/G' C4, composition b o t o b^-1 = t^2: true, n2 = 5, ~ G(5,4,2): true, b^2 fixes only e in T: 1 | agrees |
| grp.extensions.metacyclic-group |  | D_k = G(k,2,-1) for k = 3..10: true; \|G(m,n,r)\| = mn and a^r relation for admissible-or-not triples with mn <= 60: true | agrees |
| grp.extensions.coprime-automorphism-of-cyclic-p-group |  | units k <> 1 of order prime to p, cyclic p-groups up to order 125: 52, failures 0; for p = 2, \|Aut C_{2^e}\| is a power of 2: true | agrees |
| (theorem sweep) | lesson 09 theorems, all groups of order <= 200 except 64, 128, 192 | Z-groups 406; failures of [in-or-out and N=C criterion, solvable, G' and G/G' cyclic coprime with m odd, ~ G(m,n,r) admissible, Ex5(a)+(c), Ex9 largest prime Sylow normal, Ex10/Ex16 one class of subgroups per divisor, Ex13 G' abelian] = [ 0, 0, 0, 0, 0, 0, 0, 0 ] | agrees |
| grp.extensions.z-group-isomorphism |  | orders N <= 200 (except 64,128,192) where #Z-groups <> #triples (m,n,H): [  ] | agrees |
| grp.extensions.z-group-converse | + Ex 8 | admissible triples with mn <= 200: 489, failures 0; isomorphism criterion (same <r>) failures: 0 | agrees |
| grp.extensions.cyclic-numbers |  | N <= 2000 with (all groups cyclic) <> (gcd(N, phi(N)) = 1): [  ] (orders with the library available: 1663); square-free N <= 300 with a non-Z-group: [  ] | agrees |
| grp.extensions.eg-in-or-out-in-s4-and-a4 |  | S4 p=3: \|N\| 6, N = Sym{1,2,3}: true, C = P: true, P <= A4 true; A4: \|N\| 3, P n A4' = 1 | agrees |
| grp.extensions.eg-small-z-groups |  | non-abelian Z-groups of order <= 30 [N, m, n, ord r, structure, \|Z\|]: 15 groups: [ [ 6, 3, 2, 2, "S3", 1 ], [ 10, 5, 2, 2, "D10", 1 ], [ 12, 3, 4, 2, "C3 : C4", 2 ], [ 14, 7, 2, 2, "D14", 1 ], [ 18, 9, 2, 2, "D18", 1 ], [ 20, 5, 4, 2, "C5 : C4", 2 ], [ 20, 5, 4, 4, "C5 : C4", 1 ], [ 21, 7, 3, 3, "C7 : C3", 1 ], [ 22, 11, 2, 2, "D22", 1 ], [ 24, 3, 8, 2, "C3 : C8", 4 ], [ 26, 13, 2, 2, "D26", 1 ], [ 28, 7, 4, 2, "C7 : C4", 2 ], [ 30, 3, 10, 2, "C5 x S3", 5 ], [ 30, 5, 6, 2, "C3 x D10", 3 ], [ 30, 15, 2, 2, "D30", 1 ] ] | agrees |
| grp.extensions.eg-small-z-groups | Z-groups of order 24 | [ "C3 : C8", "C24" ]; dicyclic rows have one involution: [ 1, 1, 1 ] | agrees |
| grp.extensions.false-cyclic-derived-and-quotient-suffice |  | C3 x S3: G' C3, G/G' C6, Z-group false, ~ G(3,6,2): true; least order: [ 18, [ 18, 3 ] ] | agrees |
| grp.extensions.false-abelian-sylows-mean-solvable |  | A5 Sylows [ "C2 x C2", "C3", "C5" ]; least non-solvable order with all Sylows abelian: [ 60, [ 60, 5 ] ] | agrees |
| grp.extensions.false-m-and-n-determine-the-group |  | G(5,4,4): \|Z\| 2, ~ Dic5: true; G(5,4,2): \|Z\| 1; least N with two non-isomorphic Z-groups with the same (m,n): 20 | agrees |
| grp.extensions.false-in-or-out-without-cyclic |  | D4 P n G' order 2; S4: P n A4 C2 x C2; C3 x S3 at 3: P n G' 3; least order (any P): [ 8, [ 8, 3 ] ], least with P abelian: [ 18, [ 18, 3 ] ] | agrees |
| grp.extensions.false-every-abelian-subgroup-cyclic-suffices |  | Q8: true, Z-group false; least: [ 8, [ 8, 4 ] ]; SL(2,5): all abelian subgroups cyclic true, solvable false | agrees |
| grp.extensions.false-converse-without-fixed-point-condition |  | G(15,2,4): \|G'\| 5, ~ C3 x D5 true, ~ G(5,6,4) true, Z-group true; least mn with r^n=1, gcd(m,n)=1, r<>1 mod m and G' <> <a>: 30 | agrees |
| x.grp.extensions.all-sylow-cyclic.01 |  | [name, Z-group, m, n, ord r] = [ [ "D5", true, 5, 2, 2 ], [ "D6", false ], [ "Q8", false ], [ "Dic3", true, 3, 4, 2 ], [ "A4", false ], [ "F20", true, 5, 4, 4 ], [ "C2xC10", false ], [ "S4", false ], [ "C7:C3", true, 7, 3, 3 ] ] | agrees |
| x.grp.extensions.all-sylow-cyclic.02 |  | N, all cyclic, gcd(N,phi(N)), phi(N): [ [ 255, true, 1, 128 ], [ 1001, true, 1, 720 ], [ 21, false, 3, 12 ], [ 175, false, 5, 120 ] ]; C5xC5xC7 non-cyclic true | agrees |
| x.grp.extensions.all-sylow-cyclic.03 |  | order 30: 4 groups (4 in the library): [ [ 1, 30, 0, [ 30, 4 ], "C30" ], [ 3, 10, 2, [ 30, 1 ], "C5 x S3" ], [ 5, 6, 4, [ 30, 2 ], "C3 x D10" ], [ 15, 2, 14, [ 30, 3 ], "D30" ] ] | agrees |
| x.grp.extensions.all-sylow-cyclic.03 |  | order 42: 6 groups (6 in the library): [ [ 1, 42, 0, [ 42, 6 ], "C42" ], [ 3, 14, 2, [ 42, 3 ], "C7 x S3" ], [ 7, 6, 2, [ 42, 2 ], "C2 x (C7 : C3)" ], [ 7, 6, 3, [ 42, 1 ], "C7 : C6" ], [ 7, 6, 6, [ 42, 4 ], "C3 x D14" ], [ 21, 2, 20, [ 42, 5 ], "D42" ] ] | agrees |
| x.grp.extensions.all-sylow-cyclic.03 | names | G(7,6,3) ~ AGL(1,7): true, G(7,6,2) ~ (C7:C3) x C2: true, G(7,6,6) ~ D7 x C3: true, G(3,14,2) ~ S3 x C7: true, G(3,10,2) ~ S3 x C5: true, G(5,6,4) ~ D5 x C3: true | agrees |
| x.grp.extensions.all-sylow-cyclic.04 |  | (a) Q8 metacyclic true; (b) Q8: cyclic normal N with cyclic quotient and a complement: false; (c) Z-groups of order <= 200 (sweep above) are ~ G(m,n,r), hence metacyclic; (d) V4 metacyclic true, Z-group false | agrees |
| x.grp.extensions.all-sylow-cyclic.05 |  | (b) S3 Sylow 2 normal false; (d) S3 normal subgroup of order 2 false; (e) C4: complement of C2 false, Dic3: complement of Z false; Z-groups of order <= 100 with a normal subgroup without complement: 81 | agrees |
| x.grp.extensions.all-sylow-cyclic.06 |  | all groups of order <= 100 except 64: normal Sylow p, p not dividing \|G'\|, not central: 0 | agrees |
| x.grp.extensions.all-sylow-cyclic.07 |  | least odd order of a non-abelian Z-group: 21; G(7,3,2): \|Z\| 1, 2^3 mod 7 = 1 | agrees |
| x.grp.extensions.all-sylow-cyclic.11 |  | G(3,6,2): G' C3, G/G' C6, order of 2 mod 3 2 | agrees |
| x.grp.extensions.all-sylow-cyclic.14 |  | odd orders <= 399 except 243: groups with all abelian subgroups cyclic 248, not Z-groups 0 | agrees |
| x.grp.extensions.all-sylow-cyclic.15 |  | (a) pq <= 200: formula 1+[p\|q-1] vs library failures: 0; (b) pqs <= 2000: 194 orders, formula vs library failures: [  ]; values 30, 42, 273, 182: [ [ 4, 4 ], [ 6, 6 ], [ 5, 5 ], [ 4, 4 ] ] | agrees |

### Discrepancies

None found.
