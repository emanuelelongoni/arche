# permutations: findings

Cluster: `lessons/groups/permutations/`, lessons 01 to 09. GAP 4.12 with the SmallGroups library. The code is `permutations.g` in this directory. Run it with `timeout 900 gap -q permutations.g < /dev/null`. A full foreground run of that command took 75 seconds and ended normally. An earlier foreground run stopped with "Terminated" after 14 seconds. That is probably explained by another agent's `pkill -f gap` at about that time. Three later full runs did not repeat it. Each check prints `unit id | what was computed | GAP value`. The values were compared with the lesson text after GAP printed them.

**Summary.** No discrepancy found in 677 claims across 363 units of the nine lessons. Every lesson script in `checks/*.py` runs and passes. The script comparison below found no place where a script and its lesson disagree. It was a targeted comparison, not a line-by-line audit of every script.

| Lesson | Claims checked | Units with a check | Units not CAS-checkable | Discrepancies |
|---|---|---|---|---|
| 01-cycles.md | 99 | 32 | 19 | 0 |
| 02-order-and-cycle-type.md | 81 | 42 | 4 | 0 |
| 03-conjugacy.md | 87 | 42 | 13 | 0 |
| 04-generators-of-sn.md | 79 | 46 | 4 | 0 |
| 05-sign.md | 66 | 39 | 13 | 0 |
| 06-alternating-group.md | 81 | 42 | 10 | 0 |
| 07-cayley.md | 63 | 41 | 15 | 0 |
| 08-class-splitting.md | 68 | 40 | 10 | 0 |
| 09-s4-and-a4.md | 53 | 39 | 5 | 0 |
| total | 677 | 363 | 93 | 0 |

A "claim" is one printed line. Some lines are one number or one permutation. Others are a finite sweep, for example of a theorem over all $n \le 8$ or over all groups of order at most 40. The label says which. Concrete computations inside proofs (identities such as $(x\,u)(a\,x) = (a\,u)(u\,x)$, relabellings, class sizes and normaliser orders) are checked under the proof's own id, often as a sweep over all choices of the points. "Not CAS-checkable" counts the proof units whose argument is general and holds no concrete computation beyond those checked elsewhere (the proof sections of all nine lessons were extracted with grep and read through for such lines), the `prove`, `explore`, `order-lines` and `fill-step` exercises whose point is an argument rather than a computation, the definitions, and the examples about infinite groups. Each lesson's section lists them. Several of these units still got a finite sweep, under their own id or under the theorem they use. One example: the claim of the `fill-step` exercise `x.grp.permutations.cayley.07` is swept under `grp.permutations.order-twice-odd`, for all groups of order $4k+2 \le 50$.

One check was corrected during the run. The first draft of the check for `grp.permutations.sign.proof-identity-is-not-an-odd-product` swapped the two expected 3-cycles $(a\,u\,x)$ and $(a\,x\,u)$ and printed `false`. It was rewritten against the lesson text, cases 3 and 4, and then printed `true`. The lesson was right, so this is not a lesson discrepancy.

Rows where GAP prints `false` or `fail` were each compared with the lesson: they are false-statement witnesses or exercise parts whose answer is "no".

## Conventions used, and one correction to the README table

- **Composition.** The lessons compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. The code writes the lesson's product of a list `L` as `RL(L) = Product(Reversed(L))`, so the lesson's $\sigma\tau$ is GAP's `t*s`. In GAP `i^p` is the image of `i` under `p`, as in the lessons. One-line notation is `PermList`.
- **Conjugation. The README's row is wrong for permutations.** The README says that the lesson's $g x g^{-1}$ is GAP's `x^(g^-1)`. That holds when GAP multiplies in the same order as the lesson. With permutations composed right to left, the lesson's $g x g^{-1}$ is GAP's `g^-1*x*g`, which is `x^g`. This also matches the relabelling rule the lessons use: conjugating by $g$ applies $g$ to the entries of each cycle. Reproduction:
  ```
  g := (1,2,3); x := (1,2)(3,4);
  # lesson: g x g^-1 relabels x by g, giving (2 3)(1 4)
  x^g;        # (1,4)(2,3)   agrees with the lesson
  x^(g^-1);   # (1,3)(2,4)   does not
  ```
  The code uses `LConj(g, x) := RL([g, x, g^-1])`. Using the README's rule, a first draft reported false disagreements in exercise 01.05(e). They vanished under the correct translation. This is not a lesson discrepancy. The README table should say so for permutation groups.
- **Commutator.** Lesson 06 defines $[x, y] = x y x^{-1} y^{-1}$, computed right to left. The code uses `RL([x, y, x^-1, y^-1])`, not GAP's `Comm`.
- **Maps on $\mathbb{Z}/n$.** The residues are shifted to the points $1, \dots, n$. One exception is the multiplication maps $m_k$ of exercise 08.18, where the lesson names the residue $0$ as the point $p$. The code follows the lesson there.
- **Abstract groups.** In the sweeps over `AllSmallGroups`, GAP's own product is used. Each statement swept (cycle type of a translation, the subgroup $K$ of even translations, centralisers of the regular representations, and so on) is unchanged when a group is replaced by its opposite group, which is isomorphic to it.

## Computations dropped or replaced

- **Exercise 05.18 (the 15-puzzle).** The state space is too large for a breadth-first search here. Only the parity argument's ingredients were checked, on the 2×2 and 2×3 puzzles: 12 and 360 reachable states, and the tile permutations are even.
- **Exercise 02.21(b).** A search of all of $S_{10}$ was replaced by the cycle types of the powers of one 10-cycle. This is legitimate because all 10-cycles are conjugate.
- Nothing else was dropped. No computation hit the time limit.

## Scripts (`checks/*.py`)

These were read only after the claims had been taken and checked. All nine scripts compose right to left, `compose(s, t)[i] = s[t[i]]`, and conjugate as $g x g^{-1}$, which matches the lessons. Each script was run with `python3 -I` and passed. What was compared:

- Every assertion against a literal value (`assert ... == [...]`, `{...}` or `(...)`) was found with grep. Its value was compared with the GAP output above. None disagrees.
- Every unit a lesson marks `check=...,script` is named in its script, and each script prints `ok` for the units it checks. No marked unit is missing.
- The reverse does not hold, by design. Several scripts also report units that are not marked `script`. Examples are the general theorems of lessons 01, 03, 04 and 08, and exercises 08.13, 08.15 and 08.18 to 08.20. Lessons 06 and 08 say why: the script checks those units only on instances, and that does not earn the mark. This is not a mathematical disagreement.
- Each sentence in a lesson body that says what its script checks was matched with the code in the script. There are eight outside the attack reports: 03 line 917, 04 lines 116 and 444, 07 lines 423, 432, 450 and 746, and 08 line 332. Each has a matching assertion.
- Not done: a full reading of each script's logic against each sentence of its lesson.

Some script checks are narrower than the lesson's claim. Examples are "instances $n \le 6$" for `x.grp.permutations.alternating-group.05` and `.12`, and "not a full check" for `x.grp.permutations.s4-and-a4.16`. The scripts say so themselves. The GAP sweeps here cover those claims over larger ranges.
## 01-cycles.md

Checked: 99 claims in 32 units. Not CAS-checkable: 19 units (prove/explore exercises, general arguments, definitions, infinite groups; the proofs listed below were read for concrete computations and hold none beyond those checked elsewhere). No discrepancy found in 99 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.permutations.pair-cycles-two-loop-pictures | sigma | (1,3,6)(2,5) | agrees |
| grp.permutations.pair-cycles-two-loop-pictures | claim (1,3,6)(2,5) | true | agrees |
| grp.permutations.pair-cycles-two-loop-pictures | doubling mod 7, cycles 0-based (1 2 4)(3 6 5) | true | agrees |
| grp.permutations.eg-cycles-s3-and-s4-by-shape | S4 shape counts | [ [ [ 1, 1, 1, 1 ], 1 ], [ [ 2, 1, 1 ], 6 ], [ [ 2, 2 ], 3 ], [ [ 3, 1 ], 8 ], [ [ 4 ], 6 ] ] | agrees |
| grp.permutations.eg-cycles-s3-and-s4-by-shape | listed 4-cycles are exactly the 4-cycles | true | agrees |
| grp.permutations.eg-cycles-s3-and-s4-by-shape | listed 3-cycles | true | agrees |
| grp.permutations.eg-cycles-products-right-to-left | (123)(234) | (1,2)(3,4) | agrees |
| grp.permutations.eg-cycles-products-right-to-left | (234)(123) | (1,3)(2,4) | agrees |
| grp.permutations.eg-cycles-products-right-to-left | (153)(526) | (1,5,2,6,3) | agrees |
| grp.permutations.eg-cycles-products-right-to-left | two-line 5,4,3,2,6,1 | (1,5,6)(2,4) | agrees |
| grp.permutations.eg-cycles-products-right-to-left | (123)(124)(425) | (1,3) (2,5) | agrees |
| grp.permutations.eg-cycles-products-right-to-left | (351)(354)(452) | (1,3) (2,5) | agrees |
| grp.permutations.eg-cycles-products-right-to-left | left-to-right first word (claim (1,2,3,5,4)) | (1,2,3,5,4) | agrees |
| grp.permutations.eg-cycles-products-right-to-left | left-to-right second word (claim (1,2,4,3,5)) | (1,2,4,3,5) | agrees |
| grp.permutations.eg-cycles-names-and-inverses | (123)=(231)=(312) | true | agrees |
| grp.permutations.eg-cycles-names-and-inverses | ((135)(24))^-1 | (1,5,3)(2,4) | agrees |
| grp.permutations.eg-cycles-names-and-inverses | one-line 3 1 2 | (1,3,2) | agrees |
| grp.permutations.eg-cycles-names-and-inverses | cycle (3 1 2) | (1,2,3) | agrees |
| grp.permutations.eg-cycles-names-and-inverses | number of spellings of a k-cycle, k=2..6 in S6 (count tuples/count cycles) | [ 2, 3, 4, 5, 6 ] | agrees |
| grp.permutations.eg-cycles-out-shuffle-of-8 | out-shuffle 8, claim (1 2 4)(3 6 5) 0-based | true | agrees |
| grp.permutations.eg-cycles-out-shuffle-of-8 | order | 3 | agrees |
| grp.permutations.eg-cycles-doubling-mod-6 | doubling mod 6 images | [ 0, 2, 4, 0, 2, 4 ] | agrees |
| grp.permutations.false-cycles-commute | (12)(23) | (1,2,3) | agrees |
| grp.permutations.false-cycles-commute | (23)(12) | (1,3,2) | agrees |
| grp.permutations.false-commuting-means-disjoint | uv, vu | [ (1,4)(2,3), (1,4)(2,3) ] | agrees |
| grp.permutations.false-commuting-means-disjoint | v in <u>, u in <v> | [ false, false ] | agrees |
| grp.permutations.false-commuting-means-disjoint | supports | [ [ 1, 2, 3, 4 ], [ 1, 2, 3, 4 ] ] | agrees |
| grp.permutations.false-product-of-cycles-is-its-decomposition | (12)(13) | (1,3,2) | agrees |
| grp.permutations.false-product-of-cycles-is-its-decomposition | (13)(12), (12)(23) | [ (1,2,3), (1,2,3) ] | agrees |
| x.grp.permutations.cycles.01 | (a) claim (1,4,3)(2,6)(5,7) | (1,4,3)(2,6)(5,7) | agrees |
| x.grp.permutations.cycles.01 | (b) one-line of (152)(37), claim 5 1 7 4 2 6 3 | [ 5, 1, 7, 4, 2, 6, 3 ] | agrees |
| x.grp.permutations.cycles.01 | (c) word 2413 claim (1,2,4,3); cycle (2413) claim (1,3,2,4) | [ (1,2,4,3), (1,3,2,4) ] | agrees |
| x.grp.permutations.cycles.02 | (a) claim (1,2)(3,4,5) | (1,2)(3,4,5) | agrees |
| x.grp.permutations.cycles.02 | (b) claim (1,4)(2,3,5) | (1,4)(2,3,5) | agrees |
| x.grp.permutations.cycles.02 | (c) left-to-right of (a) word equals (b) | true | agrees |
| x.grp.permutations.cycles.02 | (d) claim (1,4,3,2) | (1,4,3,2) | agrees |
| x.grp.permutations.cycles.02 | (e) claims (1,2,4)(3,5) and (1,2)(3,5,4) | [ (1,2,4)(3,5), (1,2)(3,5,4) ] | agrees |
| x.grp.permutations.cycles.02 | (e) wrong order (1432)(254) claim (1,4)(2,5,3) | (1,4)(2,5,3) | agrees |
| x.grp.permutations.cycles.03 | (12)(23) claim (1,2,3) | (1,2,3) | agrees |
| x.grp.permutations.cycles.04 | (a) (1324)=(2413) | true | agrees |
| x.grp.permutations.cycles.05 | (c) (123)(12) claim (1,3) | (1,3) | agrees |
| x.grp.permutations.cycles.05 | (d) ((12)(345))^2 claim (3,5,4) | (3,5,4) | agrees |
| x.grp.permutations.cycles.05 | (a),(b),(e) hold for all pairs in S5 | true | agrees |
| x.grp.permutations.cycles.06 | S5 shape counts | [ [ [ 1, 1, 1, 1, 1 ], 1 ], [ [ 2, 1, 1, 1 ], 10 ], [ [ 2, 2, 1 ], 15 ], [ [ 3, 1, 1 ], 20 ], [ [ 3, 2 ], 20 ], [ [ 4, 1 ], 30 ], [ [ 5 ], 24 ] ] | agrees |
| x.grp.permutations.cycles.07 | k-cycles in S_n vs n!/(k(n-k)!), n=2..7 | true | agrees |
| x.grp.permutations.cycles.08 | (a) x = tau sigma^-1, claim (1,2,4,3,5) | (1,2,4,3,5) | agrees |
| x.grp.permutations.cycles.08 | (b) x = sigma^-1 tau, claim (1,5,2,4,3) | (1,5,2,4,3) | agrees |
| x.grp.permutations.cycles.08 | (c) claim (1,4)(2,5) | (1,4)(2,5) | agrees |
| x.grp.permutations.cycles.08 | (c) check sigma x tau = rho | true | agrees |
| x.grp.permutations.cycles.08 | inverses claim (1,3,2)(4,5), (1,4)(2,3,5) | [ (1,3,2)(4,5), (1,4)(2,3,5) ] | agrees |
| x.grp.permutations.cycles.08 | (a) solutions by search | [ (1,2,4,3,5) ] | agrees |
| x.grp.permutations.cycles.08 | (b) solutions by search | [ (1,5,2,4,3) ] | agrees |
| x.grp.permutations.cycles.09 | line H witness: orbit of 1 under (12)(34) | [ 1, 2 ] | agrees |
| x.grp.permutations.cycles.11 | c=(12), d=(23): cd(2), dc(2) | [ 3, 1 ] | agrees |
| x.grp.permutations.cycles.12 | (a) -x mod 9 claim (1 8)(2 7)(3 6)(4 5) | true | agrees |
| x.grp.permutations.cycles.12 | (b) 3x+1 mod 8 claim (0 1 4 5)(2 7 6 3) | true | agrees |
| x.grp.permutations.cycles.12 | (c) 2x mod 9 claim (1 2 4 8 7 5)(3 6) | true | agrees |
| x.grp.permutations.cycles.12 | (d) n=7, n=8 | [ (1,7)(2,6)(3,5), (1,8)(2,7)(3,6)(4,5) ] | agrees |
| x.grp.permutations.cycles.12 | (e) 4x+3 mod 10 is a permutation? | fail | agrees |
| x.grp.permutations.cycles.13 | (a) (123)(345) | (1,2,3,4,5) | agrees |
| x.grp.permutations.cycles.13 | (b) (123)(34) | (1,2,3,4) | agrees |
| x.grp.permutations.cycles.13 | (c) orders of products of two transpositions in S6 | [ 1, 2, 3 ] | agrees |
| x.grp.permutations.cycles.14 | \|C(12)\| in S_n vs 2(n-2)!, n=3..7 | [ [ 2, 2 ], [ 4, 4 ], [ 12, 12 ], [ 48, 48 ], [ 240, 240 ] ] | agrees |
| x.grp.permutations.cycles.14 | \|C((12),(23))\| vs (n-3)! | [ [ 1, 1 ], [ 1, 1 ], [ 2, 2 ], [ 6, 6 ], [ 24, 24 ] ] | agrees |
| x.grp.permutations.cycles.14 | C((12),(23)) in S6 = pointwise stabiliser of 1,2,3 | true | agrees |
| x.grp.permutations.cycles.15 | \|H_A\| = k!(n-k)!, n=6, k=1..6 | [ [ 120, 120 ], [ 48, 48 ], [ 36, 36 ], [ 48, 48 ], [ 120, 120 ], [ 720, 720 ] ] | agrees |
| x.grp.permutations.cycles.15 | (c) index of pointwise stabiliser vs n!/(n-k)!, n=6 | [ [ 6, 6 ], [ 30, 30 ], [ 120, 120 ], [ 360, 360 ], [ 720, 720 ], [ 720, 720 ] ] | agrees |
| x.grp.permutations.cycles.16 | (b) the eight | [ (), (1,2,3,4), (1,3)(2,4), (1,4,3,2), (2,4), (1,2)(3,4), (1,3), (1,4)(2,3) ] | agrees |
| x.grp.permutations.cycles.16 | (b) claim list equal | true | agrees |
| x.grp.permutations.cycles.16 | (b) edge-preserving perms = list; is group; index; (1,2) in it | [ true, true, 3, false ] | agrees |
| x.grp.permutations.cycles.17 | cycle type of lambda_g on S3 for g=(123) | [ 3, 3 ] | agrees |
| x.grp.permutations.cycles.17 | sweep: lambda_g is \|G\|/m m-cycles, all groups of order <= 30 | true | agrees |
| x.grp.permutations.cycles.19 | (a) interleave formula, out, 2m=6 | true | agrees |
| x.grp.permutations.cycles.19 | (a) interleave formula, in, 2m=6 | true | agrees |
| x.grp.permutations.cycles.19 | (a) interleave formula, out, 2m=8 | true | agrees |
| x.grp.permutations.cycles.19 | (a) interleave formula, in, 2m=8 | true | agrees |
| x.grp.permutations.cycles.19 | (a) interleave formula, out, 2m=10 | true | agrees |
| x.grp.permutations.cycles.19 | (a) interleave formula, in, 2m=10 | true | agrees |
| x.grp.permutations.cycles.19 | (a) interleave formula, out, 2m=52 | true | agrees |
| x.grp.permutations.cycles.19 | (a) interleave formula, in, 2m=52 | true | agrees |
| x.grp.permutations.cycles.19 | (b) out 6,8,10 (0-based shifted by +1) | [ (2,3,5,4), (2,3,5)(4,7,6), (2,3,5,9,8,6)(4,7) ] | agrees |
| x.grp.permutations.cycles.19 | (b) claims out | [ true, true, true ] | agrees |
| x.grp.permutations.cycles.19 | (b) in 6,8,10 | [ (1,2,4)(3,6,5), (1,2,4,8,7,5)(3,6), ( 1, 2, 4, 8, 5,10, 9, 7, 3, 6) ] | agrees |
| x.grp.permutations.cycles.19 | (b) claims in | [ true, true, true ] | agrees |
| x.grp.permutations.cycles.19 | (d) orders out 8, in 8 | [ 3, 6 ] | agrees |
| x.grp.permutations.cycles.19 | 52 cards out-shuffle order, claim 8 | [ 8, 8 ] | agrees |
| x.grp.permutations.cycles.20 | N(3,k), N(4,k) | [ [ 2, 2, 2 ], [ 6, 6, 6, 6 ] ] | agrees |
| x.grp.permutations.cycles.20 | N(n,k)=(n-1)! for n<=7 | true | agrees |
| x.grp.permutations.cycles.20 | P(1,2 same cycle) in S6, claim 1/2 | 1/2 | agrees |
| x.grp.permutations.cycles.21 | (12)(35)*(25)(34) claim (1,2,3,4,5) | (1,2,3,4,5) | agrees |
| x.grp.permutations.cycles.21 | every element of S6 a product of two involutions | true | agrees |
| x.grp.permutations.cycles.22 | orders n! for n=0..6 | [ 1, 1, 2, 6, 24, 120, 720 ] | agrees |
| x.grp.permutations.cycles.23 | (a) claim (1,6)(2,4)(5,8) | (1,6)(2,4)(5,8) | agrees |
| x.grp.permutations.cycles.23 | (b) claim (1,5,8,3)(2,6,4,7) | (1,5,8,3) (2,6,4,7) | agrees |
| x.grp.permutations.cycles.23 | (c) claims (1,4,2)(3,5), (1,3,4,5,2) | [ (1,4,2)(3,5), (1,3,4,5,2) ] | agrees |
| x.grp.permutations.cycles.23 | (d) sigma^2, sigma^3, sigma tau, tau sigma; claims (1,2,4),(3,5),(1,5)(2,4,3),(1,5,4)(2,3) | [ (1,2,4), (3,5), (1,5)(2,4,3), (1,5,4)(2,3) ] | agrees |
| grp.permutations.sn-nonabelian.proof-two-transpositions-sharing-a-point | (12)(13), (13)(12) lesson product; claim (1 3 2), (1 2 3) | [ (1,3,2), (1,2,3) ] | agrees |
| grp.permutations.sn-nonabelian.proof-two-transpositions-sharing-a-point | (x y)(x z) sends x to z, (x z)(x y) sends x to y, all distinct x,y,z in 1..6 | true | agrees |
| grp.permutations.order-of-sn.proof-cosets-of-the-point-stabiliser | T_i = {sigma: sigma(n)=i} has (n-1)! elements and equals h Stab(n) for any h in T_i (lesson product), n=2..6 | true | agrees |

Not CAS-checkable, by kind:

- definition: grp.permutations.symmetric-group, grp.permutations.cycle
- exercise (fill-step): x.grp.permutations.cycles.10
- exercise (prove): x.grp.permutations.cycles.18
- false-statement: grp.permutations.false-infinite-decomposition
- proof: grp.permutations.symmetric-group.proof-check-the-axioms, grp.permutations.order-of-sn.proof-choose-images-one-at-a-time, grp.permutations.sym-depends-only-on-cardinality.proof-relabel, grp.permutations.orbits-of-a-permutation.proof-least-return-time, grp.permutations.disjoint-permutations-commute.proof-check-pointwise, grp.permutations.disjoint-permutations-commute.proof-conjugation-fixes-the-labels, grp.permutations.cycle-decomposition.proof-orbits-of-the-cyclic-subgroup, grp.permutations.cycle-decomposition.proof-induction-on-support
- theorem: grp.permutations.order-of-sn, grp.permutations.sym-depends-only-on-cardinality, grp.permutations.orbits-of-a-permutation, grp.permutations.disjoint-permutations-commute, grp.permutations.cycle-decomposition, grp.permutations.sn-nonabelian

### Discrepancies

None.

## 02-order-and-cycle-type.md

Checked: 81 claims in 42 units. Not CAS-checkable: 4 units (prove/explore exercises, general arguments, definitions, infinite groups; the proofs listed below were read for concrete computations and hold none beyond those checked elsewhere). No discrepancy found in 81 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.permutations.pair-order-powers-return | sigma^2..^6; claims (1,3,2),(4,5),(1,2,3),(1,3,2)(4,5),() | [ (1,3,2), (4,5), (1,2,3), (1,3,2)(4,5), () ] | agrees |
| grp.permutations.pair-order-powers-return | tau^2..^4; claims (1,3)(2,4),(1,4,3,2)(5,6),() | [ (1,3)(2,4), (1,4,3,2)(5,6), () ] | agrees |
| grp.permutations.cycle-type | type of (1739)(25)(48)(6 11 10) in S12, claim [4,3,2,2,1] | [ 4, 3, 2, 2, 1 ] | agrees |
| grp.permutations.power-of-a-cycle | part 2 sweep: c^m has gcd(k,m) cycles of length k/gcd, k=2..12, m=-30..30 | true | agrees |
| grp.permutations.count-by-cycle-type | formula vs count, all types n<=8 | true | agrees |
| grp.permutations.squares-in-sn | criterion vs actual squares, n<=8 | true | agrees |
| grp.permutations.landau-function | g(1..12), claim [1,2,3,4,6,6,12,15,20,30,30,60] | [ 1, 2, 3, 4, 6, 6, 12, 15, 20, 30, 30, 60 ] | agrees |
| grp.permutations.landau-function | g(n) via max element order in S_n, n<=9 | [ 1, 2, 3, 4, 6, 6, 12, 15, 20 ] | agrees |
| grp.permutations.eg-order-landau-table | lcm of listed partitions | [ 1, 2, 3, 4, 6, 6, 6, 12, 15, 20, 30, 30, 30, 60 ] | agrees |
| grp.permutations.eg-order-landau-table | n with g(n)>n, n<=40 | [ 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40 ] | agrees |
| grp.permutations.eg-order-census-s4-s5 | S4 types | [ [ [ 1, 1, 1, 1 ], 1 ], [ [ 2, 1, 1 ], 6 ], [ [ 2, 2 ], 3 ], [ [ 3, 1 ], 8 ], [ [ 4 ], 6 ] ] | agrees |
| grp.permutations.eg-order-census-s4-s5 | S4 orders, claim 1:1,2:9,3:8,4:6 | [ [ 1, 1 ], [ 2, 9 ], [ 3, 8 ], [ 4, 6 ] ] | agrees |
| grp.permutations.eg-order-census-s4-s5 | S5 orders, claim 1,25,20,30,24,20 for 1..6 | [ [ 1, 1 ], [ 2, 25 ], [ 3, 20 ], [ 4, 30 ], [ 5, 24 ], [ 6, 20 ] ] | agrees |
| grp.permutations.eg-order-powers-of-a-6-cycle | c^2..c^6; claims (135)(246),(14)(25)(36),(153)(264),(165432),() | [ (1,3,5)(2,4,6), (1,4)(2,5)(3,6), (1,5,3)(2,6,4), (1,6,5,4,3,2), () ] | agrees |
| grp.permutations.eg-order-square-roots | square roots of (12)(34) in S4, claim (1,3,2,4),(1,4,2,3) | [ (1,4,2,3), (1,3,2,4) ] | agrees |
| grp.permutations.eg-order-square-roots | (12)(34)(56) square in S8? | false | agrees |
| grp.permutations.eg-order-square-roots | ((1324)(5768))^2 claim (12)(34)(56)(78) | (1,2)(3,4)(5,6)(7,8) | agrees |
| grp.permutations.eg-order-square-roots | squares in S4 by type | [ [ [ 1, 1, 1, 1 ], 1 ], [ [ 2, 2 ], 3 ], [ [ 3, 1 ], 8 ] ] | agrees |
| grp.permutations.eg-order-no-element-of-order-6-in-s4 | element orders in S4 | [ 1, 2, 3, 4 ] | agrees |
| grp.permutations.false-order-is-product-of-lengths | order (12)(34) | 2 | agrees |
| grp.permutations.false-order-at-most-n | order (123)(45); max orders S1..S6 | [ 6, [ 1, 2, 3, 4, 6, 6 ] ] | agrees |
| grp.permutations.false-lcm-for-overlapping-cycles | (12)(23), (123)(345) and orders | [ (1,2,3), 3, (1,2,3,4,5), 5 ] | agrees |
| grp.permutations.false-same-order-same-type | orders (12),(12)(34) | [ 2, 2 ] | agrees |
| grp.permutations.false-same-order-same-type | n<=3: order determines type? | [ true, true, true, false ] | agrees |
| grp.permutations.false-power-of-a-cycle-is-a-cycle | (1234)^2 | (1,3)(2,4) | agrees |
| grp.permutations.false-every-permutation-is-a-square | squares in S2 | [ () ] | agrees |
| x.grp.permutations.order-and-cycle-type.01 | (a) claim (1,3,5)(2,7)(4,8), order 6 | [ (1,3,5)(2,7)(4,8), 6 ] | agrees |
| x.grp.permutations.order-and-cycle-type.01 | (b) claim (1,2,3,4,5), 5 | [ (1,2,3,4,5), 5 ] | agrees |
| x.grp.permutations.order-and-cycle-type.01 | (c) claim (1,2,3,4,5,6), 6 | [ (1,2,3,4,5,6), 6 ] | agrees |
| x.grp.permutations.order-and-cycle-type.01 | (d) claim (1,3,9,5,4)(2,6,7,10,8), 5 | [ ( 1, 3, 9, 5, 4)( 2, 6, 7,10, 8), 5 ] | agrees |
| x.grp.permutations.order-and-cycle-type.02 | (a) powers of (1324); claims (12)(34),(1423),() | [ (1,2)(3,4), (1,4,2,3), () ] | agrees |
| x.grp.permutations.order-and-cycle-type.02 | (b) powers of (14253); claims (12345),(15432),(13524),() | [ (1,2,3,4,5), (1,5,4,3,2), (1,3,5,2,4), () ] | agrees |
| x.grp.permutations.order-and-cycle-type.03 | (a) 3-cycles S5, 4-cycles S6, 7-cycles S7; claim 20,90,720 | [ 20, 90, 720 ] | agrees |
| x.grp.permutations.order-and-cycle-type.03 | (b) 2^3 in S6, 2^4 in S8; claim 15,105 | [ 15, 105 ] | agrees |
| x.grp.permutations.order-and-cycle-type.03 | (b) (2r)!/(2^r r!) = (2r-1)!! for r<=8 | true | agrees |
| x.grp.permutations.order-and-cycle-type.03 | (c) 3^2, 1^2 2^2 in S6; claim 40,45 | [ 40, 45 ] | agrees |
| x.grp.permutations.order-and-cycle-type.04 | S6 orders; claim 1:1,2:75,3:80,4:180,5:144,6:240 | [ [ 1, 1 ], [ 2, 75 ], [ 3, 80 ], [ 4, 180 ], [ 5, 144 ], [ 6, 240 ] ] | agrees |
| x.grp.permutations.order-and-cycle-type.04 | S6 types | [ [ [ 1, 1, 1, 1, 1, 1 ], 1 ], [ [ 2, 1, 1, 1, 1 ], 15 ], [ [ 2, 2, 1, 1 ], 45 ], [ [ 2, 2, 2 ], 15 ], [ [ 3, 1, 1, 1 ], 40 ], [ [ 3, 2, 1 ], 120 ], [ [ 3, 3 ], 40 ], [ [ 4, 1, 1 ], 90 ], [ [ 4, 2 ], 90 ], [ [ 5, 1 ], 14 ... | agrees |
| x.grp.permutations.order-and-cycle-type.05 | (a) sigma^12=sigma^18=e => sigma^6=e, in S9 by orders | true | agrees |
| x.grp.permutations.order-and-cycle-type.05 | (b) types of order-10 elements in S7 | [ [ 5, 2 ] ] | agrees |
| x.grp.permutations.order-and-cycle-type.05 | (c) all sigma in S6: type(sigma^5)=type(sigma)? | false | agrees |
| x.grp.permutations.order-and-cycle-type.05 | (d) all sigma in S6: type(sigma^7)=type(sigma)? | true | agrees |
| x.grp.permutations.order-and-cycle-type.05 | (e) order-4 elements have a 4-cycle, n<=10 | true | agrees |
| x.grp.permutations.order-and-cycle-type.05 | (f) (123)(45) order | 6 | agrees |
| x.grp.permutations.order-and-cycle-type.05 | (g) sweep n<=8, m=1..30 | true | agrees |
| x.grp.permutations.order-and-cycle-type.06 | min n for m=6,10,12,15,30,9; claim 5,7,7,8,10,9 | [ 5, 7, 7, 8, 10, 9 ] | agrees |
| x.grp.permutations.order-and-cycle-type.06 | orders of given elements | [ 6, 10, 12, 15, 30, 9 ] | agrees |
| x.grp.permutations.order-and-cycle-type.07 | g(10), order of (12345)(678)(9 10) | [ 30, 30 ] | agrees |
| x.grp.permutations.order-and-cycle-type.08 | (d) formula vs count, n<=8, p in {2,3,5,7} | true | agrees |
| x.grp.permutations.order-and-cycle-type.08 | S6 order 3, S7 order 7; claim 80, 720 | [ 80, 720 ] | agrees |
| x.grp.permutations.order-and-cycle-type.09 | (b) number of k-cycles among powers = phi(k), k=2..15 | true | agrees |
| x.grp.permutations.order-and-cycle-type.10 | commute; \|s\|,\|t\|, st, \|st\|; claim true,6,3,(4,5),2 | [ true, 6, 3, (4,5), 2 ] | agrees |
| x.grp.permutations.order-and-cycle-type.10 | s^2 t^2, s^2; claim (), (1,3,2) | [ (), (1,3,2) ] | agrees |
| x.grp.permutations.order-and-cycle-type.10 | sweep: commuting pairs in S6: \|st\| divides lcm | true | agrees |
| x.grp.permutations.order-and-cycle-type.11 | n-cycles in S_n = (n-1)!, n=2..7 | true | agrees |
| x.grp.permutations.order-and-cycle-type.12 | claim: sigma^m n-cycle => sigma n-cycle, n<=7, m=-10..10 | true | agrees |
| x.grp.permutations.order-and-cycle-type.12 | (i) counterexample (123)(45) in S6: order, type | [ 6, [ 3, 2, 1 ] ] | agrees |
| x.grp.permutations.order-and-cycle-type.13 | sigma^-1, sigma^100, sigma^-100 | [ ( 1, 7, 6, 5, 4, 3, 2)( 8,11,10, 9)(12,14,13), ( 1, 3, 5, 7, 2, 4, 6)(12,13,14), ( 1, 6, 4, 2, 7, 5, 3)(12,14,13) ] | agrees |
| x.grp.permutations.order-and-cycle-type.13 | claims | [ true, true, true ] | agrees |
| x.grp.permutations.order-and-cycle-type.13 | least m>0 with sigma^m = sigma^100, claim 16 | 16 | agrees |
| x.grp.permutations.order-and-cycle-type.14 | (a) t_1..t_8, claim 1,2,4,10,26,76,232,(764) | [ 1, 2, 4, 10, 26, 76, 232, 764 ] | agrees |
| x.grp.permutations.order-and-cycle-type.14 | (b) formula t_n n<=10 | [ 1, 2, 4, 10, 26, 76, 232, 764, 2620, 9496 ] | agrees |
| x.grp.permutations.order-and-cycle-type.15 | exponent S4, S7; claim 12, 420 | [ 12, 420 ] | agrees |
| x.grp.permutations.order-and-cycle-type.15 | exponent S_n = lcm(1..n), n<=9 | true | agrees |
| x.grp.permutations.order-and-cycle-type.16 | 52-card out-shuffle type, claim 8^6 2^1 1^2; order 8 | [ [ [ 1, 2 ], [ 2, 1 ], [ 8, 6 ] ], 8 ] | agrees |
| x.grp.permutations.order-and-cycle-type.16 | cycle (17 34) present (positions+1: 18,35) | true | agrees |
| x.grp.permutations.order-and-cycle-type.17 | (a) orders S4 | [ 1, 2, 3, 4 ] | agrees |
| x.grp.permutations.order-and-cycle-type.17 | (b) cyclic subgroups order 3,4 in S4, 5 in S5; claim 4,3,6 | [ 4, 3, 6 ] | agrees |
| x.grp.permutations.order-and-cycle-type.18 | cube criterion vs actual cubes, n<=9 | true | agrees |
| x.grp.permutations.order-and-cycle-type.18 | prime p=5 analogue, n<=10 | true | agrees |
| x.grp.permutations.order-and-cycle-type.19 | (b) roots of (12)(34), (12)(34)(56)(78), (123)(456), e in S6; claim 2,12,4,76 | [ 2, 12, 4, 76 ] | agrees |
| x.grp.permutations.order-and-cycle-type.19 | (b) listed roots of (123)(456) | true | agrees |
| x.grp.permutations.order-and-cycle-type.19 | (a) formula vs count over all classes, n<=8 | true | agrees |
| x.grp.permutations.order-and-cycle-type.20 | n<=40 with g(n)>n, claim 5 and all n>=7 | [ 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40 ] | agrees |
| x.grp.permutations.order-and-cycle-type.21 | (a) tau^5 claim (12)(34)(56)(78)(9 10) | ( 1, 2)( 3, 4)( 5, 6)( 7, 8)( 9,10) | agrees |
| x.grp.permutations.order-and-cycle-type.21 | (b) types of powers of a 10-cycle (all 10-cycles are conjugate, so this decides it) | [ [ 1, 1, 1, 1, 1, 1, 1, 1, 1, 1 ], [ 2, 2, 2, 2, 2 ], [ 5, 5 ], [ 10 ] ] | agrees |
| grp.permutations.order-from-cycle-type.proof-which-powers-fix-a-point | comparison: x,y,z commute, orders 2, pairwise trivial intersections, xyz | [ true, [ 2, 2, 2 ], true, () ] | agrees |
| grp.permutations.order-from-cycle-type.proof-which-powers-fix-a-point | x=(1234)(56): x^2, \|x*x^2\|, lcm(4,2) | [ (1,3)(2,4), 4, 4 ] | agrees |
| grp.permutations.count-by-cycle-type.proof-fill-a-template-and-divide | #k-cycles in S_n = binom(n,k)(k-1)! = n!/(k (n-k)!), n<=8 | true | agrees |
| grp.permutations.squares-in-sn.proof-square-each-cycle-then-interleave | (c^u)^2 = c with u=(L+1)/2 and c^u an L-cycle, odd L<=15 | true | agrees |
| grp.permutations.power-of-a-cycle.proof-model-the-cycle-as-addition-mod-k | c^m = product of the cycles (a_x a_{x+m} ...), x=0..d-1, k<=12, 1<=m<=2k | true | agrees |

Not CAS-checkable, by kind:

- proof: grp.permutations.power-of-a-cycle.proof-sigma-permutes-the-cycles-of-its-power, grp.permutations.order-from-cycle-type.proof-power-the-cycles-separately, grp.permutations.count-by-cycle-type.proof-choose-the-cycles-in-turn
- theorem: grp.permutations.order-from-cycle-type

### Discrepancies

None.

## 03-conjugacy.md

Checked: 87 claims in 42 units. Not CAS-checkable: 13 units (prove/explore exercises, general arguments, definitions, infinite groups; the proofs listed below were read for concrete computations and hold none beyond those checked elsewhere). No discrepancy found in 87 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.permutations.pair-conjugacy-relabel-two-ways | sigma=(14)(253) one-line, claim 4,5,2,1,3 | [ 4, 5, 2, 1, 3 ] | agrees |
| grp.permutations.pair-conjugacy-relabel-two-ways | sigma tau sigma^-1, claim (1,3)(2,4,5) | (1,3)(2,4,5) | agrees |
| grp.permutations.pair-conjugacy-relabel-two-ways | (12) tau (12), claim (1,3,2)(4,5) | (1,3,2)(4,5) | agrees |
| grp.permutations.conjugation-relabels | relabelling formula, all sigma in S6 and all cycles of S6 tested on all k-cycles | true | agrees |
| grp.permutations.conjugation-relabels | part 2 for non-disjoint products: words of two 3-cycles in S5, all sigma in S5 | true | agrees |
| grp.permutations.number-of-classes-of-sn | classes S1..S8, claim 1,2,3,5,7,11,15,22 | [ 1, 2, 3, 5, 7, 11, 15, 22 ] | agrees |
| grp.permutations.number-of-classes-of-sn | p(1..8) | [ 1, 2, 3, 5, 7, 11, 15, 22 ] | agrees |
| grp.permutations.centraliser-of-permutation | \|C(tau)\| = prod i^m_i m_i!, all classes n<=9 | true | agrees |
| grp.permutations.centraliser-distinct-cycle-lengths | distinct lengths: C = <cycles>, abelian, odd lengths => C in A_n; n<=9 | true | agrees |
| grp.permutations.centraliser-of-n-cycle | C(n-cycle)=<.>, n=1..9; C((n-1)-cycle)=<.>, n=3..9 | [ true, true ] | agrees |
| grp.permutations.centre-of-sn | \|Z(S_n)\|, n=1..8 | [ 1, 2, 1, 1, 1, 1, 1, 1 ] | agrees |
| grp.permutations.conjugate-to-coprime-powers | sigma^k conj sigma for gcd(k,\|sigma\|)=1, S7 classes, k=-12..12 | true | agrees |
| grp.permutations.eg-conjugacy-classes-of-s4 | S4 [type, order, \|C\|, \|class\|] | [ [ [ 1, 1, 1, 1 ], 1, 24, 1 ], [ [ 2, 1, 1 ], 2, 4, 6 ], [ [ 2, 2 ], 2, 8, 3 ], [ [ 3, 1 ], 3, 3, 8 ], [ [ 4 ], 4, 4, 6 ] ] | agrees |
| grp.permutations.eg-conjugacy-all-conjugators | conjugators | [ (2,4,3), (2,4,5,3), (1,2)(3,4), (1,2)(3,4,5), (1,4,3), (1,4,5,3) ] | agrees |
| grp.permutations.eg-conjugacy-all-conjugators | equal to listed six | true | agrees |
| grp.permutations.eg-conjugacy-centraliser-of-double-transposition | C((12)(34)) in S4 | [ 8, [ (), (3,4), (1,2), (1,2)(3,4), (1,3)(2,4), (1,3,2,4), (1,4,2,3), (1,4)(2,3) ], [ 8, 3 ], [ 8, 3 ] ] | agrees |
| grp.permutations.eg-conjugacy-centraliser-of-double-transposition | (12)(1324)(12)^-1, claim (1,4,2,3) = (1324)^-1 | [ (1,4,2,3), (1,4,2,3) ] | agrees |
| grp.permutations.eg-conjugacy-centraliser-of-double-transposition | C = <(1324),(12)> | true | agrees |
| grp.permutations.eg-conjugacy-centraliser-of-two-3-cycles | \|C\|=18, w in C, nonabelian, w(123)w^-1 | [ 18, true, false, (4,5,6) ] | agrees |
| grp.permutations.eg-conjugacy-centraliser-of-two-3-cycles | C = R u Rw | true | agrees |
| grp.permutations.eg-conjugacy-centraliser-3-4-in-s7 | \|C\|, C=<s>, s^4, s^9, class size; claims 12,true,(123),(4567),420 | [ 12, true, (1,2,3), (4,5,6,7), 420 ] | agrees |
| grp.permutations.eg-conjugacy-equal-class-sizes-in-s6 | class (12) and (12)(34)(56) in S6: sizes, centralisers, conjugate? | [ 15, 15, 48, 48, false ] | agrees |
| grp.permutations.false-conjugation-by-the-inverse | sigma tau sigma^-1 (claim (2,3)); relabel by sigma^-1 (claim (1,3)); sigma^-1 tau sigma (claim (1,3)) | [ (2,3), [ 3, 1 ], (1,3) ] | agrees |
| grp.permutations.false-same-order-conjugate | (12),(12)(34) conjugate in S4? | false | agrees |
| grp.permutations.false-same-order-conjugate | smallest n where two non-conjugate elements share an order | 4 | agrees |
| grp.permutations.false-same-type-conjugate-in-a-subgroup | (123),(132) conjugate in H? in S3? by (23)? | [ false, true, (1,3,2) ] | agrees |
| grp.permutations.false-centraliser-of-a-cycle-is-cyclic | C_S4((12)), claim {e,(12),(34),(12)(34)} | [ (), (3,4), (1,2), (1,2)(3,4) ] | agrees |
| grp.permutations.false-centraliser-of-a-cycle-is-cyclic | \|C_S6((1234))\|, (56) in it; claim 8, true | [ 8, true ] | agrees |
| grp.permutations.false-centraliser-of-a-cycle-is-cyclic | n<=3: every k-cycle (k>=2) has cyclic centraliser = <c> | true | agrees |
| grp.permutations.false-conjugator-is-unique | conjugators of (123) to itself in S3 | [ (), (1,2,3), (1,3,2) ] | agrees |
| grp.permutations.false-centre-trivial-for-all-n | Z(S2) | true | agrees |
| grp.permutations.false-conjugacy-class-size-ignores-repeats | class of (12) in S4 (claim 6, formula 12), centraliser (claim 4) | [ 6, 12, 4 ] | agrees |
| x.grp.permutations.conjugacy.01 | (a) claim (1,4,2,5,3) | (1,4,2,5,3) | agrees |
| x.grp.permutations.conjugacy.01 | (b) claim (1,5,4,2,3) | (1,5,4,2,3) | agrees |
| x.grp.permutations.conjugacy.01 | (c) claim (1,5)(2,3,4) | (1,5)(2,3,4) | agrees |
| x.grp.permutations.conjugacy.01 | remark: (a)=(b) iff sigma^2 commutes with alpha (sweep S5 pairs) | true | agrees |
| x.grp.permutations.conjugacy.02 | n=3: (a),(b),(c) match claims; commute? | [ true, true, true, [ false, false, false ] ] | agrees |
| x.grp.permutations.conjugacy.02 | n=4: (a),(b),(c) match claims; commute? | [ true, true, true, [ false, false, false ] ] | agrees |
| x.grp.permutations.conjugacy.02 | n=5: (a),(b),(c) match claims; commute? | [ true, true, true, [ false, false, false ] ] | agrees |
| x.grp.permutations.conjugacy.02 | n=6: (a),(b),(c) match claims; commute? | [ true, true, true, [ false, false, false ] ] | agrees |
| x.grp.permutations.conjugacy.02 | n=7: (a),(b),(c) match claims; commute? | [ true, true, true, [ false, false, false ] ] | agrees |
| x.grp.permutations.conjugacy.02 | n=8: (a),(b),(c) match claims; commute? | [ true, true, true, [ false, false, false ] ] | agrees |
| x.grp.permutations.conjugacy.03 | (a) sigma tau sigma^-1 = mu | true | agrees |
| x.grp.permutations.conjugacy.03 | (b) sigma^-1 tau sigma, claim (2,5,3,1,4) | (1,4,2,5,3) | agrees |
| x.grp.permutations.conjugacy.03 | (c) number, claim 10 | 10 | agrees |
| x.grp.permutations.conjugacy.03 | (c) those fixing 6,7 | [ (2,5,3,4), (1,2), (1,3)(2,4,5), (1,4,3,5), (1,5,4)(2,3) ] | agrees |
| x.grp.permutations.conjugacy.03 | (c) equal to listed | true | agrees |
| x.grp.permutations.conjugacy.04 | S5 [type, order, \|C\|, \|class\|] | [ [ [ 1, 1, 1, 1, 1 ], 1, 120, 1 ], [ [ 2, 1, 1, 1 ], 2, 12, 10 ], [ [ 2, 2, 1 ], 2, 8, 15 ], [ [ 3, 1, 1 ], 3, 6, 20 ], [ [ 3, 2 ], 6, 6, 20 ], [ [ 4, 1 ], 4, 4, 30 ], [ [ 5 ], 5, 5, 24 ] ] | agrees |
| x.grp.permutations.conjugacy.05 | \|C\|: (12) in S5, (12)(34)(56) in S6, 6-cycle in S6, (123)(456)(789) in S9; claim 12,48,6,162 | [ 12, 48, 6, 162 ] | agrees |
| x.grp.permutations.conjugacy.06 | \|D\|; (a)..(e); claim 8; T,F,F,F,T | [ 8, true, false, false, false, true ] | agrees |
| x.grp.permutations.conjugacy.06 | (a) r(12)(34)r^-1, claim (1,4)(2,3) | (1,4) (2,3) | agrees |
| x.grp.permutations.conjugacy.06 | (d) conjugators (123)->(132) in S4, claim (23),(13),(12) | [ (2,3), (1,2), (1,3) ] | agrees |
| x.grp.permutations.conjugacy.06 | (d) (23)(123), claim (1,3) | (1,3) | agrees |
| x.grp.permutations.conjugacy.06 | (e) (132)(12)(34)(132)^-1, claim (1,3)(2,4) | (1,3)(2,4) | agrees |
| x.grp.permutations.conjugacy.07 | unmoved points of a 3-cycle in S4; conjugators (123)->(132) all odd | [ 1, true ] | agrees |
| x.grp.permutations.conjugacy.07 | 3-cycles conjugate in A5 (all pairs) | true | agrees |
| x.grp.permutations.conjugacy.08 | line B direction: rule sigma(b_i)=a_i conjugates rho to tau (Exercise 1 data) | true | agrees |
| x.grp.permutations.conjugacy.11 | (b) \|C(k-cycle)\| = k(n-k)!, n<=8 | true | agrees |
| x.grp.permutations.conjugacy.12 | (a) (12) in S2 conj to its square? | false | agrees |
| x.grp.permutations.conjugacy.12 | (b),(c) sweep S7: conj(sigma,sigma^k) => gcd(k,\|sigma\|)=1, k=-10..10; conj(sigma,sigma^2) iff odd order | [ true, true ] | agrees |
| x.grp.permutations.conjugacy.12 | (d) (12)(34),(13)(24) commute; (23) conjugates | [ true, (1,3)(2,4) ] | agrees |
| x.grp.permutations.conjugacy.13 | commuting proportion S3,S4,S5; claim 1/2, 5/24, 7/120 | [ 1/2, 5/24, 7/120 ] | agrees |
| x.grp.permutations.conjugacy.14 | (a) conjugates, \|N\|, N = <(1234),(13)>; claim 3, 8, true | [ 3, 8, true ] | agrees |
| x.grp.permutations.conjugacy.14 | (b) conjugates, \|N\|, (2354) in N, order; claim 6, 20, true, 4 | [ 6, 20, true, 4 ] | agrees |
| x.grp.permutations.conjugacy.14 | (b) relabel (12345) by (2354), claim (1,3,5,2,4) = (12345)^2 | [ (1,3,5,2,4), (1,3,5,2,4) ] | agrees |
| x.grp.permutations.conjugacy.14 | (a) (13) relabels (1234), claim (1,4,3,2) | (1,4,3,2) | agrees |
| x.grp.permutations.conjugacy.15 | (a) V normal; (b) {e,(12)(34)} normal?; (c) <(1234)> normal?; (d) e+3-cycles a subgroup? | [ true, false, false, 12 ] | agrees |
| x.grp.permutations.conjugacy.15 | (a) (12)(34)*(13)(24), (b) relabel by (23), (c) relabel (1234) by (12) | [ (1,4)(2,3), (1,3)(2,4), (1,3,4,2) ] | agrees |
| x.grp.permutations.conjugacy.16 | n=1..5: self-centralising types other than n, (n-1,1) | [ [ ], [ ], [ ], [ ], [ [ 3, 2 ] ] ] | agrees |
| x.grp.permutations.conjugacy.16 | criterion (distinct pairwise coprime parts) vs computation, n<=9 | true | agrees |
| x.grp.permutations.conjugacy.16 | examples: (123)(4567) in S7,S8; (123)(45) in S6; (123)(456789) in S9 | [ true, true, true, false ] | agrees |
| x.grp.permutations.conjugacy.17 | S3 [type, size] sorted | [ [ 1, [ 1, 1, 1 ] ], [ 2, [ 3 ] ], [ 3, [ 2, 1 ] ] ] | agrees |
| x.grp.permutations.conjugacy.17 | S4 [type, size] sorted | [ [ 1, [ 1, 1, 1, 1 ] ], [ 3, [ 2, 2 ] ], [ 6, [ 2, 1, 1 ] ], [ 6, [ 4 ] ], [ 8, [ 3, 1 ] ] ] | agrees |
| x.grp.permutations.conjugacy.17 | S5 [type, size] sorted | [ [ 1, [ 1, 1, 1, 1, 1 ] ], [ 10, [ 2, 1, 1, 1 ] ], [ 15, [ 2, 2, 1 ] ], [ 20, [ 3, 1, 1 ] ], [ 20, [ 3, 2 ] ], [ 24, [ 5 ] ], [ 30, [ 4, 1 ] ] ] | agrees |
| x.grp.permutations.conjugacy.17 | S6 [type, size] sorted | [ [ 1, [ 1, 1, 1, 1, 1, 1 ] ], [ 15, [ 2, 1, 1, 1, 1 ] ], [ 15, [ 2, 2, 2 ] ], [ 40, [ 3, 1, 1, 1 ] ], [ 40, [ 3, 3 ] ], [ 45, [ 2, 2, 1, 1 ] ], [ 90, [ 4, 1, 1 ] ], [ 90, [ 4, 2 ] ], [ 120, [ 3, 2, 1 ] ], [ 120, [ 6 ] ] ... | agrees |
| x.grp.permutations.conjugacy.17 | S7 [type, size] sorted | [ [ 1, [ 1, 1, 1, 1, 1, 1, 1 ] ], [ 21, [ 2, 1, 1, 1, 1, 1 ] ], [ 70, [ 3, 1, 1, 1, 1 ] ], [ 105, [ 2, 2, 1, 1, 1 ] ], [ 105, [ 2, 2, 2, 1 ] ], [ 210, [ 3, 2, 2 ] ], [ 210, [ 4, 1, 1, 1 ] ], [ 280, [ 3, 3, 1 ] ], [ 420,  ... | agrees |
| x.grp.permutations.conjugacy.17 | (b) largest class is (n-1,1), uniquely, n=3..12 | true | agrees |
| x.grp.permutations.conjugacy.17 | (c) smallest non-identity class types, n=3..12 | [ [ [ 3 ] ], [ [ 2, 2 ] ], [ [ 2, 1, 1, 1 ] ], [ [ 2, 1, 1, 1, 1 ], [ 2, 2, 2 ] ], [ [ 2, 1, 1, 1, 1, 1 ] ], [ [ 2, 1, 1, 1, 1, 1, 1 ] ], [ [ 2, 1, 1, 1, 1, 1, 1, 1 ] ], [ [ 2, 1, 1, 1, 1, 1, 1, 1, 1 ] ], [ [ 2, 1, 1, 1, ... | agrees |
| x.grp.permutations.conjugacy.18 | example: s for (1234) is (2,4); s(1234)s = inverse | [ true, true ] | agrees |
| x.grp.permutations.conjugacy.20 | (a) formula checked n=2..7, all k (mismatches printed above if any) | done | agrees |
| x.grp.permutations.conjugacy.20 | (b) conjugates in S7, \|N\|; claim 126, 40 | [ 126, 40 ] | agrees |
| x.grp.permutations.conjugacy.21 | (a) every element of S4,S5,S6 a product of two involutions | [ true, true, true ] | agrees |
| x.grp.permutations.conjugacy.21 | (b) S3: elements that are products of two involutions | [ (), (1,2,3), (1,3,2) ] | agrees |
| x.grp.permutations.conjugacy.21 | (c) (123) product of two commuting involutions in S6? | false | agrees |
| x.grp.permutations.conjugacy.22 | class sizes; claim 420, 1260, 15120 | [ 420, 1260, 15120 ] | agrees |
| grp.permutations.centre-of-sn.proof-classes-of-size-one | i^m m! <= (im)!, equality exactly for i=1 or (i,m)=(2,1); i,m<=10 | true | agrees |
| grp.permutations.centre-of-sn.proof-conjugate-by-a-transposition | rho=(b c), b=sigma(a): rho sigma rho^-1 differs from sigma, all sigma<>e in S5 | true | agrees |

Not CAS-checkable, by kind:

- exercise (fill-step): x.grp.permutations.conjugacy.09
- exercise (prove): x.grp.permutations.conjugacy.10, x.grp.permutations.conjugacy.19
- proof: grp.permutations.conjugation-relabels.proof-chase-one-point, grp.permutations.conjugacy-is-cycle-type.proof-align-and-read-off, grp.permutations.number-of-classes-of-sn.proof-classes-match-partitions, grp.permutations.centraliser-of-permutation.proof-count-the-self-alignments, grp.permutations.centraliser-of-permutation.proof-divide-by-the-class-size, grp.permutations.centraliser-distinct-cycle-lengths.proof-no-cycles-to-shuffle, grp.permutations.centraliser-of-n-cycle.proof-follow-one-point-round-the-cycle, grp.permutations.centraliser-of-n-cycle.proof-count-the-n-cycles, grp.permutations.conjugate-to-coprime-powers.proof-same-cycle-type
- theorem: grp.permutations.conjugacy-is-cycle-type

### Discrepancies

None.

## 04-generators-of-sn.md

Checked: 79 claims in 46 units. Not CAS-checkable: 4 units (prove/explore exercises, general arguments, definitions, infinite groups; the proofs listed below were read for concrete computations and hold none beyond those checked elsewhere). No discrepancy found in 79 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.permutations.pair-generators-sorting-and-splitting | row 3142 = (1,3,4,2) | (1,3,4,2) | agrees |
| grp.permutations.pair-generators-sorting-and-splitting | sigma s1 s3 s2 = e; sigma = s2 s3 s1 | [ (), true ] | agrees |
| grp.permutations.pair-generators-sorting-and-splitting | inversions of 3142, claim 3 | 3 | agrees |
| grp.permutations.pair-generators-sorting-and-splitting | (1234) = (14)(13)(12) = (12)(23)(34) = (12)(13)(34)(14)(24) | [ (1,2,3,4), (1,2,3,4), (1,2,3,4) ] | agrees |
| grp.permutations.pair-generators-sorting-and-splitting | (1234) a product of exactly m transpositions, m=0..5 | [ false, false, false, true, false, true ] | agrees |
| grp.permutations.cycle-as-transpositions | both formulas for k=2..8 | true | agrees |
| grp.permutations.generators-of-sn | (i)-(iv) generate S_n, n=2..8 | true | agrees |
| grp.permutations.generators-of-sn | (v) <(1 k), (2..n)> = S_n, n=3..8, 2<=k<=n | true | agrees |
| grp.permutations.transposition-graph | part 1 sweep: all 1024 sets of transpositions in S5, <T> = perms preserving components | true | agrees |
| grp.permutations.transposition-and-n-cycle | part 1: <(a b), rho> = S_n iff gcd(b-a,n)=1, n=2..9 | true | agrees |
| grp.permutations.transposition-and-n-cycle | part 2: any transposition and any p-cycle generate S_p, p=2,3,5,7 | true | agrees |
| grp.permutations.transposition-merges-or-splits | both displayed formulas, r,s = 0..3 | true | agrees |
| grp.permutations.transposition-merges-or-splits | cycle count changes by +-1 for sigma(ab) and (ab)sigma, all of S6 | true | agrees |
| grp.permutations.minimal-transposition-length | word length in transpositions = n - c(sigma), n<=6 | true | agrees |
| grp.permutations.adjacent-length-is-inversions | word length in adjacent transpositions = inv, n<=6; unique max = reversal | true | agrees |
| grp.permutations.eg-generators-splitting-cycles | (1536) = (16)(13)(15) | true | agrees |
| grp.permutations.eg-generators-splitting-cycles | three factorisations of (12345) | [ (1,2,3,4,5), (1,2,3,4,5), (1,2,3,4,5) ] | agrees |
| grp.permutations.eg-generators-not-unique | (23)(12)(23) = (13); (12)(13), (13)(12) | [ (1,3), (1,3,2), (1,2,3) ] | agrees |
| grp.permutations.eg-generators-not-unique | two transpositions commute iff equal or disjoint (S6) | true | agrees |
| grp.permutations.eg-generators-square | \|H\|, elements; (13)rho, rho(13), rho(13)rho^-1 | [ 8, (1,2)(3,4), (1,4)(2,3), (2,4) ] | agrees |
| grp.permutations.eg-generators-square | H = edge-preserving perms of square 1-2-3-4 | true | agrees |
| grp.permutations.eg-generators-transposition-and-shorter-cycle | delta^j (12) delta^-j, j=1..3, claim (13),(14),(15); \|<(12),delta>\| | [ [ (1,3), (1,4), (1,5) ], 120 ] | agrees |
| grp.permutations.eg-generators-six-cycle | orders with (12),(13),(14); claim 720,72,24 | [ 720, 72, 24 ] | agrees |
| grp.permutations.eg-generators-six-cycle | (13) by rho^2, rho^4; claim (35),(15) | [ (3,5), (1,5) ] | agrees |
| grp.permutations.eg-generators-six-cycle | rho^3, claim (14)(25)(36) | (1,4) (2,5)(3,6) | agrees |
| grp.permutations.eg-generators-redundant-set | S4: dropping any s_i from {s1,s2,s3} fails; <(12),(1234)>=S4 | [ [ 6, 4, 6 ], 24 ] | agrees |
| grp.permutations.false-any-transposition-with-an-n-cycle | \|<(13),(1234)>\|; smallest n with a non-generating transposition+n-cycle pair | [ 8, 4 ] | agrees |
| grp.permutations.false-any-n-minus-one-transpositions | \|<(12),(13),(23)>\| in S4; smallest n with n-1 non-generating transpositions | [ 6, 4 ] | agrees |
| grp.permutations.false-number-of-transpositions-is-determined | (13)(12), (12)(23), (23)(12)(23)(12); claim (123) each | [ (1,2,3), (1,2,3), (1,2,3) ] | agrees |
| grp.permutations.false-two-involutions-generate-sn | max \|<x,y>\| for involutions in S3, S4, S5 | [ 6, 8, 12 ] | agrees |
| x.grp.permutations.generators-of-sn.01 | (a) (16)(12)(14)(35) = sigma | true | agrees |
| x.grp.permutations.generators-of-sn.01 | (b) (16)(12)(14)(13)(15)(13) = sigma | true | agrees |
| x.grp.permutations.generators-of-sn.01 | (c) least number, claim 4 | 4 | agrees |
| x.grp.permutations.generators-of-sn.02 | delta(1k)delta^-1 for n=3..7: (1 k+1) for k<n, (12) for k=n | true | agrees |
| x.grp.permutations.generators-of-sn.02 | check n=4, k=4: claim (1,2) | (1,2) | agrees |
| x.grp.permutations.generators-of-sn.03 | least generating set size: S1 trivial, S2 cyclic, S3..S6 non-cyclic | [ 1, true, [ false, false, false, false ] ] | agrees |
| x.grp.permutations.generators-of-sn.04 | (a) inv, claim 6 | 6 | agrees |
| x.grp.permutations.generators-of-sn.04 | (b) sigma = s2 s3 s4 s1 s2 s1; adjacent length | [ true, 6 ] | agrees |
| x.grp.permutations.generators-of-sn.04 | (c) cycle form, claim (1,4,5,2,3); (13)(12)(15)(14) = sigma; transposition length | [ (1,4,5,2,3), true, 4 ] | agrees |
| x.grp.permutations.generators-of-sn.04 | (d) reversal of 5: cycles, inv, transposition length | [ (1,5)(2,4), 10, 2 ] | agrees |
| x.grp.permutations.generators-of-sn.05 | (a) braid relation and order of s_i s_{i+1}, n=6 | true | agrees |
| x.grp.permutations.generators-of-sn.05 | (b) (i j) product formula and adjacent length 2(j-i)-1, n=7 | true | agrees |
| x.grp.permutations.generators-of-sn.06 | orders; claim 24,8,24,4,120,10 | [ 24, 8, 24, 4, 120, 10 ] | agrees |
| x.grp.permutations.generators-of-sn.07 | generating (n-1)-sets of transpositions, n=3,4,5; claim 3,16,(125) | [ 3, 16, 125 ] | agrees |
| x.grp.permutations.generators-of-sn.08 | (a)..(e); claim T,T,F,T,F | [ true, true, false, true, false ] | agrees |
| x.grp.permutations.generators-of-sn.08 | (e) order, claim 12 | 12 | agrees |
| x.grp.permutations.generators-of-sn.09 | orders m of sigma in S5 with <(12),sigma>=S5 | [ 4, 5, 6 ] | agrees |
| x.grp.permutations.generators-of-sn.09 | examples (2345),(12345),(13)(245) generate with (12); orders | [ [ 4, 120 ], [ 5, 120 ], [ 6, 120 ] ] | agrees |
| x.grp.permutations.generators-of-sn.09 | every 5-cycle with (12) generates S5 | true | agrees |
| x.grp.permutations.generators-of-sn.09 | m=6: sigma^3, sigma^4, relabelled (12) by (245),(254); claim (13),(245),(14),(15) | [ (1,3), (2,4,5), (1,4), (1,5) ] | agrees |
| x.grp.permutations.generators-of-sn.10 | line Y false: rho(12) <> (12)rho for n=3..6 | [ true, true, true, true ] | agrees |
| x.grp.permutations.generators-of-sn.11 | f(1234)f^-1 with f=(23), claim (1,3,2,4); \|<(12),(1324)>\|; \|H\| | [ (1,3,2,4), 8, 8 ] | agrees |
| x.grp.permutations.generators-of-sn.13 | (1k) = delta^(k-2) (12) delta^(n-k+1), n=3..8 | true | agrees |
| x.grp.permutations.generators-of-sn.14 | abelianisation of S_n has order 2, n=2..7 | [ 2, 2, 2, 2, 2, 2 ] | agrees |
| x.grp.permutations.generators-of-sn.15 | (a) \|<(15),rho>\|, \|<(16),rho>\|; claim 72, 720 | [ 72, 720 ] | agrees |
| x.grp.permutations.generators-of-sn.15 | (b) number of tau with <tau,rho>=S6; claim 6 | 6 | agrees |
| x.grp.permutations.generators-of-sn.15 | (c) \|<(13),rho8>\|, \|<(15),rho8>\|; claim 1152, 64 | [ 1152, 64 ] | agrees |
| x.grp.permutations.generators-of-sn.16 | max \|<x,y>\| over involutions x,y in S6 (claim < 720) | 12 | agrees |
| x.grp.permutations.generators-of-sn.17 | psi_3..psi_6; claim (12),(13),(14)(23),(15)(24) | [ (1,2), (1,3), (1,4)(2,3), (1,5)(2,4) ] | agrees |
| x.grp.permutations.generators-of-sn.17 | <psi_3..psi_n> = S_{n-1}, n=3..9 | true | agrees |
| x.grp.permutations.generators-of-sn.17 | psi_{k+1} psi_k = (1..k), k=3..8 | true | agrees |
| x.grp.permutations.generators-of-sn.18 | t_2...t_n normal form is a bijection onto S_n, n<=6 | true | agrees |
| x.grp.permutations.generators-of-sn.19 | (a) 2x2 reachable, claim 12 | 12 | agrees |
| x.grp.permutations.generators-of-sn.19 | (b) with gap in cell 4 | [ [ 1, 2, 3, 0 ], [ 2, 3, 1, 0 ], [ 3, 1, 2, 0 ] ] | agrees |
| x.grp.permutations.generators-of-sn.19 | (d) 2x3 reachable, claim 360; with gap back in place, claim 60 | [ 360, 60 ] | agrees |
| x.grp.permutations.generators-of-sn.19 | (d) reachable tile permutations (gap home) are the even ones | true | agrees |
| x.grp.permutations.generators-of-sn.20 | (a) ordered pairs of transpositions with product (123); claim 3 | [ [ (1,2), (2,3) ], [ (1,3), (1,2) ], [ (2,3), (1,3) ] ] | agrees |
| x.grp.permutations.generators-of-sn.20 | (b) factorisations of length n-1 of (1..n), n=3,4,5; claim 3,16,125 | [ 3, 16, 125 ] | agrees |
| x.grp.permutations.generators-of-sn.21 | (a) alpha, beta, factorisation of beta | [ (1,6)(2,4)(5,8), (1,5,8,3)(2,6,4,7), true ] | agrees |
| x.grp.permutations.generators-of-sn.21 | (b) 8 - c; claim 3, 6 | [ 3, 6 ] | agrees |
| x.grp.permutations.generators-of-sn.21 | (c) inversions; claim 15, 16 | [ 15, 16 ] | agrees |
| grp.permutations.cycle-as-transpositions.proof-peel-off-the-last-point | (a1..ak) = (a1 ak)(a1 a_{k-1})...(a1 a2) and = (a1..a_{k-1})(a_{k-1} a_k), all arrangements of k points in 1..6, k=2..6 | true | agrees |
| grp.permutations.generators-of-sn.proof-split-each-cycle | (1a)(1b)(1a) = (a b); s_k(1k)s_k = (1 k+1); n<=8 | [ true, true ] | agrees |
| grp.permutations.generators-of-sn.proof-sort-by-adjacent-swaps | (1k)(1 k+1)(1k) = (k k+1), k=2..7 | true | agrees |
| grp.permutations.generators-of-sn.proof-fill-the-cosets-of-a-point-stabiliser | h_j=(1j)(1n) sends n to j, h_1=(1n), n=3..8 | true | agrees |
| grp.permutations.generators-of-sn.proof-conjugate-up-from-two-generators | rho^j (12) rho^-j = (1+j 2+j), j<=n-2; delta^j (1k) delta^-j = (1 delta^j(k)); n=3..8 | true | agrees |
| grp.permutations.transposition-graph.proof-conjugate-along-a-path | (b c)(a b)(b c) = (a c), distinct a,b,c in 1..6 | true | agrees |
| grp.permutations.transposition-and-n-cycle.proof-relabel-to-adjacent-or-find-blocks | (12) does not preserve the residue classes mod d, d\|n, 1<d<n, n<=12 | true | agrees |
| grp.permutations.transposition-merges-or-splits.proof-cut-or-join-the-cycles | gamma(a b) split/join formulas, 0<=r,s<=4 | true | agrees |

Not CAS-checkable, by kind:

- exercise (fill-step): x.grp.permutations.generators-of-sn.12
- proof: grp.permutations.cycle-as-transpositions.proof-follow-each-point, grp.permutations.minimal-transposition-length.proof-count-cycles-step-by-step, grp.permutations.adjacent-length-is-inversions.proof-each-adjacent-swap-moves-the-inversion-count-by-one

### Discrepancies

None.

## 05-sign.md

Checked: 66 claims in 39 units. Not CAS-checkable: 13 units (prove/explore exercises, general arguments, definitions, infinite groups; the proofs listed below were read for concrete computations and hold none beyond those checked elsewhere). No discrepancy found in 66 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.permutations.pair-sign-words-in-s3-and-s4 | S3 words: e = (12)(13)(12)(23); (123) = (12)(13)(23)(12); (12) = (13)(23)(13) | [ (), (1,2,3), (1,2) ] | agrees |
| grp.permutations.pair-sign-words-in-s3-and-s4 | S4 words: (1234) = (12)(13)(34)(14)(24); (12)(34) = (12)(13)(34)(14) | [ (1,2,3,4), (1,2)(3,4) ] | agrees |
| grp.permutations.pair-sign-words-in-s3-and-s4 | S3: lengths 1..5 at which each element occurs | [ [ (), [ 2, 4 ] ], [ (2,3), [ 1, 3, 5 ] ], [ (1,2), [ 1, 3, 5 ] ], [ (1,2,3), [ 2, 4 ] ], [ (1,3,2), [ 2, 4 ] ], [ (1,3), [ 1, 3, 5 ] ] ] | agrees |
| grp.permutations.pair-sign-words-in-s3-and-s4 | S4: all 24 reached; every element's lengths have one parity | [ 24, true ] | agrees |
| grp.permutations.pair-sign-words-in-s3-and-s4 | S4: lengths of (1234), e, (12)(34) | [ [ 3, 5 ], [ 2, 4 ], [ 2, 4 ] ] | agrees |
| grp.permutations.pair-sign-words-in-s3-and-s4 | search sizes 3+..+243, 6+..+7776 | [ 363, 9330 ] | agrees |
| grp.permutations.even-and-odd | (134) = (14)(13) | true | agrees |
| grp.permutations.sign-of-a-cycle | sign of k-cycle = (-1)^(k-1), k=1..9 | true | agrees |
| grp.permutations.sign-formulas | three formulas agree with SignPerm, n<=7 | true | agrees |
| grp.permutations.sign | Proof D: sigma . Delta = sgn(sigma) Delta, n=2..4 | true | agrees |
| grp.permutations.sign | action order: sigma.(tau.f) = (sigma tau).f for f = x1+2x2+3x3+4x4, S4 | true | agrees |
| grp.permutations.sign-is-unique | #Hom(S_n, C_2) = 2 and #Hom(S_n, C_2xC_2) = 4, n=2..5 | [ [ 2, 4 ], [ 2, 4 ], [ 2, 4 ], [ 2, 4 ] ] | agrees |
| grp.permutations.eg-sign-s3-by-inversions | [perm, row, inv, sign] for S3 | [ [ (), [ 1 .. 3 ], 0, 1 ], [ (1,2), [ 2, 1, 3 ], 1, -1 ], [ (2,3), [ 1, 3, 2 ], 1, -1 ], [ (1,2,3), [ 2, 3, 1 ], 2, 1 ], [ (1,3,2), [ 3, 1, 2 ], 2, 1 ], [ (1,3), [ 3, 2, 1 ], 3, -1 ] ] | agrees |
| grp.permutations.eg-sign-s3-by-inversions | (13) = (12)(23)(12) | true | agrees |
| grp.permutations.eg-sign-by-cycle-type | S5 [type, number, sign] | [ [ [ 1, 1, 1, 1, 1 ], 1, 1 ], [ [ 2, 1, 1, 1 ], 10, -1 ], [ [ 2, 2, 1 ], 15, 1 ], [ [ 3, 1, 1 ], 20, 1 ], [ [ 3, 2 ], 20, -1 ], [ [ 4, 1 ], 30, -1 ], [ [ 5 ], 24, 1 ] ] | agrees |
| grp.permutations.eg-sign-by-cycle-type | S6 [type, number, sign] | [ [ [ 1, 1, 1, 1, 1, 1 ], 1, 1 ], [ [ 2, 1, 1, 1, 1 ], 15, -1 ], [ [ 2, 2, 1, 1 ], 45, 1 ], [ [ 2, 2, 2 ], 15, -1 ], [ [ 3, 1, 1, 1 ], 40, 1 ], [ [ 3, 2, 1 ], 120, -1 ], [ [ 3, 3 ], 40, 1 ], [ [ 4, 1, 1 ], 90, -1 ], [ [  ... | agrees |
| grp.permutations.eg-sign-by-cycle-type | even counts S5, S6; claim 60, 360 | [ 60, 360 ] | agrees |
| grp.permutations.eg-sign-difference-product-n3 | (12).Delta = -Delta, (123).Delta = Delta | [ true, true ] | agrees |
| grp.permutations.eg-sign-difference-product-n3 | (123).Delta displayed form (x3-x2)(x1-x2)(x1-x3) | true | agrees |
| grp.permutations.eg-sign-reversal | n, inv(w_n), floor(n/2), sign, n=1..12 | [ [ 1, 0, 0, 1 ], [ 2, 1, 1, -1 ], [ 3, 3, 1, -1 ], [ 4, 6, 2, 1 ], [ 5, 10, 2, 1 ], [ 6, 15, 3, -1 ], [ 7, 21, 3, -1 ], [ 8, 28, 4, 1 ], [ 9, 36, 4, 1 ], [ 10, 45, 5, -1 ], [ 11, 55, 5, -1 ], [ 12, 66, 6, 1 ] ] | agrees |
| grp.permutations.eg-sign-quarter-turn | sign of a 4-cycle on 8 points, on 12, of two 4-cycles on 20 | [ -1, -1, 1 ] | agrees |
| grp.permutations.eg-sign-permutation-matrices | P_sigma P_tau = P_(sigma tau) and det P_sigma = sgn, S4 | true | agrees |
| grp.permutations.false-even-order-means-odd | (12)(34): order, sign | [ 2, 1 ] | agrees |
| grp.permutations.false-even-order-means-odd | S3: even order <=> odd | true | agrees |
| grp.permutations.false-even-length-cycle-is-even | signs of (12), (1234) | [ -1, -1 ] | agrees |
| grp.permutations.false-sign-is-parity-of-cycle-count | (-1)^c(e) in S3, S1 | [ -1, -1 ] | agrees |
| grp.permutations.false-every-even-permutation-is-a-square | (1234)(56): sign, square? | [ 1, false ] | agrees |
| grp.permutations.false-every-even-permutation-is-a-square | types of even non-squares in S_n, n<=7 | [ [ ], [ ], [ ], [ ], [ ], [ [ 4, 2 ] ], [ [ 4, 2, 1 ] ] ] | agrees |
| grp.permutations.false-every-even-permutation-is-a-square | (ab)(cd) = (acbd)^2: (1324)^2 | (1,2)(3,4) | agrees |
| grp.permutations.false-parity-for-any-generating-set | (132)(132), (123)(132), (123)^3, (123)^4 | [ (1,2,3), (), (), (1,2,3) ] | agrees |
| grp.permutations.false-every-hom-from-sn-factors-through-the-sign | sgn(e)=sgn((123)) but images differ | [ true, true ] | agrees |
| x.grp.permutations.sign.01 | inv, cycles, n-c, sign; claim 13, (1,5,4)(3,8,6,7), 5, -1 | [ 13, (1,5,4)(3,8,6,7), 5, -1 ] | agrees |
| x.grp.permutations.sign.01 | (c) (14)(15)(37)(36)(38) = sigma | true | agrees |
| x.grp.permutations.sign.02 | even types in S7 with counts | [ [ [ 1, 1, 1, 1, 1, 1, 1 ], 1 ], [ [ 2, 2, 1, 1, 1 ], 105 ], [ [ 3, 1, 1, 1, 1 ], 70 ], [ [ 3, 2, 2 ], 210 ], [ [ 3, 3, 1 ], 280 ], [ [ 4, 2, 1 ], 630 ], [ [ 5, 1, 1 ], 504 ], [ [ 7 ], 720 ] ] | agrees |
| x.grp.permutations.sign.02 | number even in S7, claim 2520 | 2520 | agrees |
| x.grp.permutations.sign.03 | (a)-(e) over S5 (a,b,d,e as for-all; c: all products of two odd are odd?) | [ true, true, false, true, true ] | agrees |
| x.grp.permutations.sign.03 | (c) (12)(23) | (1,2,3) | agrees |
| x.grp.permutations.sign.05 | inv((12)(12)) vs 1+1 | [ 0, 2 ] | agrees |
| x.grp.permutations.sign.05 | inv(st) = inv(s)+inv(t) mod 2, S5 | true | agrees |
| x.grp.permutations.sign.06 | (b) e = (123)(132) = (123)^3 | [ (), () ] | agrees |
| x.grp.permutations.sign.07 | (a) (12).Delta_4 = -Delta_4 | true | agrees |
| x.grp.permutations.sign.07 | (b),(c) number of negated factors = 2(b-a)-1 = inv((a b)), and (ab).Delta = -Delta, n=5 | true | agrees |
| x.grp.permutations.sign.08 | (a) x+1 mod 10, (b) -x mod 11, -x mod 12, (c) 3x mod 7, (d) 2x+1 mod 9; claim odd,odd,odd,odd,even | [ -1, -1, -1, -1, 1 ] | agrees |
| x.grp.permutations.sign.08 | (d) cycles 0-based (0 1 3 7 6 4)(2 5) | true | agrees |
| x.grp.permutations.sign.09 | (a) least n even order 6, claim 7; (d) least n even order 4, claim 6 | [ 7, 6 ] | agrees |
| x.grp.permutations.sign.09 | examples: (123)(45)(67), (123)(45), (1234)(56): [order, sign] | [ [ 6, 1 ], [ 6, -1 ], [ 4, 1 ] ] | agrees |
| x.grp.permutations.sign.10 | 52-card out-shuffle sign, claim -1; c, claim 9 | [ -1, 9 ] | agrees |
| x.grp.permutations.sign.10 | powers of 2 mod 51 claim 2,4,8,16,32,13,26,1 | [ 2, 4, 8, 16, 32, 13, 26, 1 ] | agrees |
| x.grp.permutations.sign.11 | inv(s^-1)=inv(s), inv(s w)=N-inv(s)=inv(w s), n<=6 | true | agrees |
| x.grp.permutations.sign.11 | row of s w = row of s reversed; row of w s = n+1-entries (S5) | true | agrees |
| x.grp.permutations.sign.12 | subgroups of S5 with an odd element: exactly half even (all classes of subgroups) | true | agrees |
| x.grp.permutations.sign.15 | sigma.(tau.f), (sigma tau).f, (tau sigma).f | [ 3*x_1+x_2+2*x_3, 3*x_1+x_2+2*x_3, 2*x_1+3*x_2+x_3 ] | agrees |
| x.grp.permutations.sign.15 | sigma tau, tau sigma; claim (1,2,3), (1,3,2) | [ (1,2,3), (1,3,2) ] | agrees |
| x.grp.permutations.sign.16 | #Hom(S_n, C12), #Hom(S_n, C2xC2), #Hom(S_n, Q8), n=2..5; claim 2,4,2 | [ [ 2, 4, 2 ], [ 2, 4, 2 ], [ 2, 4, 2 ], [ 2, 4, 2 ] ] | agrees |
| x.grp.permutations.sign.16 | #Hom(S4, C_m), m=1..12; claim 2 for even m, 1 for odd | [ 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2 ] | agrees |
| x.grp.permutations.sign.17 | (a) (12)^(2) cycle type in S6: transpositions count, claim n-2 = 4 | 4 | agrees |
| x.grp.permutations.sign.17 | (c),(d) sgn(sigma^(k)) = sgn(sigma)^binom(n-2,k-1), n=2..7, 1<=k<=n-1 | true | agrees |
| x.grp.permutations.sign.19 | (b) g fixed by A3, not by (12); g = (e1 e2 - 3 e3 - Delta)/2 | [ true, false, true ] | agrees |
| x.grp.permutations.sign.19 | Delta^2 = discriminant formula | true | agrees |
| x.grp.permutations.sign.20 | sum sgn x^c = x(x-1)...(x-n+1), n=1..7 | true | agrees |
| x.grp.permutations.sign.20 | sum x^c = x(x+1)...(x+n-1), n=1..7 | true | agrees |
| x.grp.permutations.sign.21 | mu_a even iff a is a square mod p, odd p <= 31 | true | agrees |
| grp.permutations.sign.proof-identity-is-not-an-odd-product | cases 3 and 4: [(x u)(a x) = (a u)(u x), = (a u x); (a u)(a x) = (a x)(x u), = (a x u)], all distinct a,x,u in 1..5 | true | agrees |
| grp.permutations.sign.proof-count-inversions | (a b) = s_a..s_{b-2} s_{b-1} s_{b-2}..s_a, 2(b-a)-1 factors, n<=9 | true | agrees |
| grp.permutations.sign-of-a-cycle.proof-count-the-inversions-of-a-standard-cycle | inv((1..k)) in S_n = k-1, k<=n<=9 | true | agrees |
| grp.permutations.sign.proof-act-on-the-difference-product | row of (12) has one inversion; pi(12)pi^-1 = (a b) when pi(1)=a, pi(2)=b, S5 | [ 1, true ] | agrees |

Not CAS-checkable, by kind:

- definition: grp.permutations.inversions
- exercise (fill-step): x.grp.permutations.sign.14
- exercise (order-lines): x.grp.permutations.sign.13
- exercise (prove): x.grp.permutations.sign.04, x.grp.permutations.sign.18
- proof: grp.permutations.parity-reduces-to-the-identity.proof-reverse-one-factorisation, grp.permutations.sign.proof-count-cycles, grp.permutations.sign-of-a-cycle.proof-write-the-cycle-as-transpositions, grp.permutations.sign-formulas.proof-evaluate-on-a-cycle, grp.permutations.sign-on-a-finite-set.proof-transport-by-a-numbering, grp.permutations.sign-is-unique.proof-transpositions-are-conjugate-and-generate
- theorem: grp.permutations.parity-reduces-to-the-identity, grp.permutations.sign-on-a-finite-set

### Discrepancies

None.

## 06-alternating-group.md

Checked: 81 claims in 42 units. Not CAS-checkable: 10 units (prove/explore exercises, general arguments, definitions, infinite groups; the proofs listed below were read for concrete computations and hold none beyond those checked elsewhere). No discrepancy found in 81 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.permutations.pair-alternating-halves-of-s3-and-s4 | S3 left (12)*[e,(123),(132)] | [ (1,2), (2,3), (1,3) ] | agrees |
| grp.permutations.pair-alternating-halves-of-s3-and-s4 | S3 right [e,(123),(132)]*(12) | [ (1,2), (1,3), (2,3) ] | agrees |
| grp.permutations.pair-alternating-halves-of-s3-and-s4 | S4 table (12)sigma, sigma in given order | [ (1,2), (3,4), (1,3,2,4), (1,4,2,3), (1,2,3,4), (1,2,4,3), (2,3), (1,3), (2,4), (1,4), (1,3,4,2), (1,4,3,2) ] | agrees |
| grp.permutations.pair-alternating-halves-of-s3-and-s4 | S4 table products = odd half, each once | true | agrees |
| grp.permutations.pair-alternating-halves-of-s3-and-s4 | #even S3, S4 | [ 3, 12 ] | agrees |
| grp.permutations.an-generated-by-3-cycles | n=3..7: 3-cycles generate A_n | [ true, true, true, true, true ] | agrees |
| grp.permutations.an-generated-by-3-cycles | n=3..7: max #3-cycles needed (claim <= n-2) | [ [ 3, 1 ], [ 4, 2 ], [ 5, 2 ], [ 6, 3 ], [ 7, 3 ] ] | agrees |
| grp.permutations.smaller-generating-sets-of-an | part1 (1 2 i) gen A_n, n=3..9 | [ true, true, true, true, true, true, true ] | agrees |
| grp.permutations.smaller-generating-sets-of-an | part2 (i i+1 i+2) gen A_n, n=3..9 | [ true, true, true, true, true, true, true ] | agrees |
| grp.permutations.smaller-generating-sets-of-an | part3 double transps gen A_n, n=5..8 | [ true, true, true, true ] | agrees |
| grp.permutations.unique-subgroup-of-index-two | n=1..6: #index-2 subgroups of S_n | [ 0, 1, 1, 1, 1, 1 ] | agrees |
| grp.permutations.an-has-no-subgroup-of-index-two | n=1..7: #index-2 subgroups of A_n | [ 0, 0, 0, 0, 0, 0, 0 ] | agrees |
| grp.permutations.an-has-no-subgroup-of-index-two | A4 subgroups of order 6 | 0 | agrees |
| grp.permutations.three-cycles-conjugate-in-an | n=3..7: #A_n classes of 3-cycles | [ 2, 2, 1, 1, 1 ] | agrees |
| grp.permutations.commutators-in-sn | [(a b),(a c)]=(a b c) for all distinct a,b,c in 1..6 | true | agrees |
| grp.permutations.commutators-in-sn | n=1..6: derived subgroup of S_n = A_n | [ true, true, true, true, true, true ] | agrees |
| grp.permutations.commutators-in-sn.proof-sign-kills-commutators-and-one-explicit-commutator | (a b)(a c) = (a c b), (1 3 2)^2 | [ (1,3,2), (1,2,3) ] | agrees |
| grp.permutations.eg-alternating-a3-and-a4 | A3 elements | [ (), (1,2,3), (1,3,2) ] | agrees |
| grp.permutations.eg-alternating-a3-and-a4 | A4 shapes | [ [ [ 1, 1, 1, 1 ], 1 ], [ [ 2, 2 ], 3 ], [ [ 3, 1 ], 8 ] ] | agrees |
| grp.permutations.eg-alternating-a3-and-a4 | (123)(124), (124)(123) | [ (1,3)(2,4), (1,4)(2,3) ] | agrees |
| grp.permutations.eg-alternating-a5-by-type | A5 shapes | [ [ [ 1, 1, 1, 1, 1 ], 1 ], [ [ 2, 2, 1 ], 15 ], [ [ 3, 1, 1 ], 20 ], [ [ 5 ], 24 ] ] | agrees |
| grp.permutations.eg-alternating-a5-by-type | odd S5 shapes | [ [ [ 2, 1, 1, 1 ], 10 ], [ [ 3, 2 ], 20 ], [ [ 4, 1 ], 30 ] ] | agrees |
| grp.permutations.eg-alternating-products-of-3-cycles | (123)(345) | (1,2,3,4,5) | agrees |
| grp.permutations.eg-alternating-products-of-3-cycles | r=1..5: product formula | [ true, true, true, true, true ] | agrees |
| grp.permutations.eg-alternating-products-of-3-cycles | (132)(134) | (1,2)(3,4) | agrees |
| grp.permutations.eg-alternating-dihedral-in-s4 | \|D\|, even part, odd part | [ 8, [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], [ (2,4), (1,2,3,4), (1,3), (1,4,3,2) ] ] | agrees |
| grp.permutations.eg-alternating-sn-inside-an-plus-2 | n=3 image | [ (), (2,3)(4,5), (1,2)(4,5), (1,2,3), (1,3,2), (1,3)(4,5) ] | agrees |
| grp.permutations.eg-alternating-sn-inside-an-plus-2 | n=2..5 phi hom, injective, even | [ true, true, true, true ] | agrees |
| grp.permutations.eg-alternating-a4-not-generated-by-involutions | order-2 elts of A4; group they generate size; (12)(34)*(13)(24) | [ [ (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], 4, (1,4)(2,3) ] | agrees |
| grp.permutations.false-odd-permutations-form-a-subgroup | (12)(12) in S2 | () | agrees |
| grp.permutations.false-3-cycles-conjugate-in-every-an | S3 conjugators (123)->(132) | [ (2,3), (1,2), (1,3) ] | agrees |
| grp.permutations.false-3-cycles-conjugate-in-every-an | S4 conjugators (123)->(132) | [ (2,3), (1,2), (1,3) ] | agrees |
| grp.permutations.false-3-cycles-conjugate-in-every-an | S4 centraliser of (123) | [ (), (1,2,3), (1,3,2) ] | agrees |
| grp.permutations.false-double-transpositions-generate-a4 | group gen by double transps in S4, size | 4 | agrees |
| grp.permutations.false-k-cycles-generate-an | 4-cycles of S4: sign, group size | [ [ -1 ], 24 ] | agrees |
| grp.permutations.false-at-most-one-subgroup-of-index-two | V4: #index-2 subgroups | 3 | agrees |
| grp.permutations.false-alternating-odd-subgroup-contains-a-transposition | <(1234)> elements, signs, any transposition | [ [ (), (1,2,3,4), (1,3)(2,4), (1,4,3,2) ], [ 1, -1, 1, -1 ], false ] | agrees |
| x.grp.permutations.alternating-group.01 | (a)-(e) signs | [ -1, 1, -1, 1, -1 ] | agrees |
| x.grp.permutations.alternating-group.01 | (c) perm, (d) perm, (e) product | [ (1,3,2)(4,7,6,5), (1,8)(2,7)(3,6)(4,5), (1,2)(3,4,5) ] | agrees |
| x.grp.permutations.alternating-group.02 | A6 shapes | [ [ [ 1, 1, 1, 1, 1, 1 ], 1 ], [ [ 2, 2, 1, 1 ], 45 ], [ [ 3, 1, 1, 1 ], 40 ], [ [ 3, 3 ], 40 ], [ [ 4, 2 ], 90 ], [ [ 5, 1 ], 144 ] ] | agrees |
| x.grp.permutations.alternating-group.02 | #partitions of 6, #even types | [ 11, 6 ] | agrees |
| x.grp.permutations.alternating-group.03 | (c) (12)(23); (d) odd perms of S2 with e: closed under products, equal to S2 | [ (1,2,3), true, true ] | agrees |
| x.grp.permutations.alternating-group.03 | (f) sweep S5: any product of three 3-cycles odd? | false | agrees |
| x.grp.permutations.alternating-group.05 | (c) A4 has no index-2 subgroup; (d) sweep: all subgroups of S5 of order 2k k odd containing odd perm: even = odd-order | [ 0, true ] | agrees |
| x.grp.permutations.alternating-group.05 | (b) sweep S6: odd-order subgroups lie in A6 | true | agrees |
| x.grp.permutations.alternating-group.06 | (a) (134)(152)(156) = sigma | true | agrees |
| x.grp.permutations.alternating-group.06 | (b) (124)(123)^-1(125)^-1(126)(125)^-1 = sigma | true | agrees |
| x.grp.permutations.alternating-group.06 | (c) (123)(345)(456) = sigma | true | agrees |
| x.grp.permutations.alternating-group.06 | (1234)=(14)(13)(12); (14)(13); (12)(56)=(152)(156); identity (1ij) | [ true, (1,3,4), true, true ] | agrees |
| x.grp.permutations.alternating-group.07 | line H: rho=(m n) makes rho*sigma odd; line D rho=(m n k) works: sweep n=4,5 | [ true, true ] | agrees |
| x.grp.permutations.alternating-group.08 | rho(m)=n for each case, n=4..9 | [ true, true, true, true, true, true ] | agrees |
| x.grp.permutations.alternating-group.08 | (1 2 n)^-1 = (1 n 2), n=4 | true | agrees |
| x.grp.permutations.alternating-group.09 | S4 conjugators (123)->(132) and signs | [ [ (2,3), -1 ], [ (1,2), -1 ], [ (1,3), -1 ] ] | agrees |
| x.grp.permutations.alternating-group.10 | n=4,5: \|<P_n>\|, = A_n | [ [ 4, false ], [ 60, true ] ] | agrees |
| x.grp.permutations.alternating-group.10 | (12)(34)*(12)(45) | (3,4,5) | agrees |
| x.grp.permutations.alternating-group.11 | m-cycles gen A_n (m odd) / S_n (m even), 2<=m<=n<=7 | true | agrees |
| x.grp.permutations.alternating-group.11 | m=3..7: sigma*t*sigma^-1*t^-1 with sigma=(1..m), t=(12); (23)(12) | [ (1,3,2), (1,3,2), (1,3,2), (1,3,2), (1,3,2), (1,3,2) ] | agrees |
| x.grp.permutations.alternating-group.12 | n=1..7 A_n abelian; \|Z(A_n)\| | [ [ true, 1 ], [ true, 1 ], [ true, 3 ], [ false, 1 ], [ false, 1 ], [ false, 1 ], [ false, 1 ] ] | agrees |
| x.grp.permutations.alternating-group.13 | (a) n=5,6: every 3-cycle a commutator in A_n | [ true, true ] | agrees |
| x.grp.permutations.alternating-group.13 | (a) recipe x=(ab)(de), y=(ac)(de) gives (abc), all 5-arrangements | true | agrees |
| x.grp.permutations.alternating-group.13 | (b) set of commutators in A4 | [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ] | agrees |
| x.grp.permutations.alternating-group.13 | (b) [(123),(124)]; conj by (123),(132) | [ (1,2)(3,4), (1,4)(2,3), (1,3)(2,4) ] | agrees |
| x.grp.permutations.alternating-group.14 | least m for S2, S3, C4, S4 | [ 4, 5, 6, 6 ] | agrees |
| x.grp.permutations.alternating-group.14 | (1234)(56) order, sign | [ 4, 1 ] | agrees |
| x.grp.permutations.alternating-group.15 | n=3..20 with D <= A_n | [ 5, 9, 13, 17 ] | agrees |
| x.grp.permutations.alternating-group.15 | n=3..12: \|Dn\|, #even, rotations even k, reflection signs by #fixed pts | [ [ 3, 6, 3, [ 0, 1, 2 ], [ [ 1, -1 ] ] ], [ 4, 8, 4, [ 0, 2 ], [ [ 0, 1 ], [ 2, -1 ] ] ], [ 5, 10, 10, [ 0, 1, 2, 3, 4 ], [ [ 1, 1 ] ] ], [ 6, 12, 6, [ 0, 2, 4 ], [ [ 0, -1 ], [ 2, 1 ] ] ], [ 7, 14, 7, [ 0, 1, 2, 3, 4,  ... | agrees |
| x.grp.permutations.alternating-group.16 | n=1..16: A_n has element of order n | [ 1, 3, 5, 7, 9, 10, 11, 12, 13, 14, 15 ] | agrees |
| x.grp.permutations.alternating-group.16 | (12345)(67)(89) order, sign | [ 10, 1 ] | agrees |
| x.grp.permutations.alternating-group.17 | n=3..10 generation | [ [ 3, true ], [ 4, true ], [ 5, true ], [ 6, true ], [ 7, true ], [ 8, true ], [ 9, true ], [ 10, true ] ] | agrees |
| x.grp.permutations.alternating-group.17 | even n=4..10: (123),(1..n) gen S_n | [ true, true, true, true ] | agrees |
| x.grp.permutations.alternating-group.17 | (b) conjugation u^-1 (1 2 j) u = (1 2 j+1)^-1, j=3..8 | [ true, true, true, true, true, true ] | agrees |
| x.grp.permutations.alternating-group.18 | n=3..6: transitive groups gen by 3-cycles = A_n (every set of 1, 2 or 3 three-cycles) | [ true, true, true, true ] | agrees |
| x.grp.permutations.alternating-group.18 | Case 2 computation t s^-1 with t=(a x y), s=(b x y): a,x,y,b=1,4,5,2 | (1,4,2) | agrees |
| x.grp.permutations.alternating-group.19 | (c) n=1..6 squares generate A_n | [ true, true, true, true, true, true ] | agrees |
| x.grp.permutations.alternating-group.19 | (d) K, H, K cap A4 | [ 4, [ (), (1,2)(3,4) ] ] | agrees |
| x.grp.permutations.alternating-group.19 | (e) A5 subgroups of order 30; (b) normal subgroups of S_n (n=2..6) with a transposition = S_n | [ 0, true ] | agrees |
| grp.permutations.an-generated-by-3-cycles.proof-pair-up-transpositions | (a b)(a c) = (a c b); (a b)(c d) = (a c b)(a c d), all distinct points in 1..5 | [ true, true ] | agrees |
| grp.permutations.smaller-generating-sets-of-an.proof-express-each-3-cycle | part 1 conjugations: (12i)(12j)(12i)^-1 = (2 i j); (12i)(2 j i)(12i)^-1 = (1 i j); (1 i 2)(1 j k)(1 i 2)^-1 = (i j k); distinct i,j,k in 3..7 | true | agrees |
| grp.permutations.smaller-generating-sets-of-an.proof-express-each-3-cycle | part 2: c2^-1 = (2 4 3), c2^-1 c1 c2 = (1 4 2) = (1 2 4)^-1; c_{k-1} (1 2 k) c_{k-1}^-1 = (1 2 k+1), k=4..8; part 3: (ab)(cd)(ab)(de) = (cde), all distinct in 1 ... | [ (2,4,3), (1,4,2), true, true, true ] | agrees |
| grp.permutations.an-has-no-subgroup-of-index-two.proof-3-cycles-are-squares-of-even-elements | (a b c) = (a c b)^2, distinct in 1..6 | true | agrees |
| grp.permutations.three-cycles-conjugate-in-an.proof-repair-the-parity-with-a-spare-transposition | every 3-cycle y of S5 is sigma (123) sigma^-1 for some sigma with sigma or sigma(45) even, and then that even element also carries (123) to y | true | agrees |

Not CAS-checkable, by kind:

- exercise (prove): x.grp.permutations.alternating-group.04
- proof: grp.permutations.alternating-group.proof-kernel-of-the-sign, grp.permutations.alternating-group.proof-multiply-by-a-transposition, grp.permutations.subgroup-half-even.proof-restrict-the-sign, grp.permutations.subgroup-half-even.proof-multiply-by-an-odd-element, grp.permutations.an-generated-by-3-cycles.proof-fix-a-point-and-induct, grp.permutations.unique-subgroup-of-index-two.proof-index-two-contains-every-square, grp.permutations.unique-subgroup-of-index-two.proof-the-quotient-map-is-the-sign
- theorem: grp.permutations.alternating-group, grp.permutations.subgroup-half-even

### Discrepancies

None.

## 07-cayley.md

Checked: 63 claims in 41 units. Not CAS-checkable: 15 units (prove/explore exercises, general arguments, definitions, infinite groups; the proofs listed below were read for concrete computations and hold none beyond those checked elsewhere). No discrepancy found in 63 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.permutations.pair-cayley-tables-of-c4-and-v4 | C4 rows lambda(a^k) | [ (), (1,2,3,4), (1,3)(2,4), (1,4,3,2) ] | agrees |
| grp.permutations.pair-cayley-tables-of-c4-and-v4 | V4 rows lambda(e,a,b,c) | [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ] | agrees |
| grp.permutations.pair-cayley-tables-of-c4-and-v4 | (1234)(1234); (12)(34)*(13)(24) | [ (1,3)(2,4), (1,4)(2,3) ] | agrees |
| grp.permutations.cayley | lambda, rho (lesson composition) injective homs: all groups order 1..16 | true | agrees |
| grp.permutations.regular-representation | rho without inverse reverses products: S3 non-hom witness exists | [ false, true ] | agrees |
| grp.permutations.regular-representations-centralise | parts 1,2,3, iota: all groups order 1..12 | [ [ true, true, true, true ] ] | agrees |
| grp.permutations.cycle-type-of-a-translation | parts 1-3: all groups order 1..40 | true | agrees |
| grp.permutations.cycle-type-of-a-translation | part 1 cycles are right cosets <g>x: all groups order <= 24 | true | agrees |
| grp.permutations.order-twice-odd | K normal index 2 when an element of order 2^a exists: all groups order 2..48 except 32 | true | agrees |
| grp.permutations.order-twice-odd | order 4k+2 <= 50: every lambda(involution) is 2k+1 transpositions, odd | true | agrees |
| grp.permutations.minimal-degree | MinDeg C_{p^k} for 2,3,4,5,7,8,9,16,25,27 | [ [ 2, 2 ], [ 3, 3 ], [ 4, 4 ], [ 5, 5 ], [ 7, 7 ], [ 8, 8 ], [ 9, 9 ], [ 16, 16 ], [ 25, 25 ], [ 27, 27 ] ] | agrees |
| grp.permutations.embeds-in-alternating-and-linear-groups | orders 2..10: lambda then phi lands in A_{n+2}, injective | true | agrees |
| grp.permutations.coherent-table-is-coset | (a)<=>(b)<=>(c)<=>(d): all nonempty row sets in S3, and all of size <= 4 in S4 | [ true, true ] | agrees |
| grp.permutations.coherent-table-is-coset | converse: every subgroup H of S4, rows h r for r=(1,2): coherent with transition set H | true | agrees |
| grp.permutations.eg-cayley-small-groups | C3 lambda(a), lambda(a^2) | [ (1,2,3), (1,3,2) ] | agrees |
| grp.permutations.eg-cayley-small-groups | c(12) lesson product | (1,3) | agrees |
| grp.permutations.eg-cayley-small-groups | S3 table lambda(g), shape, sign | [ [ (), (), [ 1, 1, 1, 1, 1, 1 ], 1 ], [ (1,2,3), (1,2,3)(4,5,6), [ 3, 3 ], 1 ], [ (1,3,2), (1,3,2)(4,6,5), [ 3, 3 ], 1 ], [ (1,2), (1,4)(2,6)(3,5), [ 2, 2, 2 ], -1 ], [ (1,3), (1,5)(2,4)(3,6), [ 2, 2, 2 ], -1 ], [ (2,3) ... | agrees |
| grp.permutations.eg-cayley-quaternion | basis check i*j = k | true | agrees |
| grp.permutations.eg-cayley-quaternion | lambda(i), lambda(j), lambda(k), lambda(-1) | [ (1,2,5,6)(3,4,7,8), (1,3,5,7)(2,8,6,4), (1,4,5,8)(2,3,6,7), (1,5)(2,6)(3,7)(4,8) ] | agrees |
| grp.permutations.eg-cayley-quaternion | lambda(i)lambda(j)=lambda(k), lambda(i)^2=lambda(-1), all even | [ true, true, true ] | agrees |
| grp.permutations.eg-cayley-klein-four-in-s4 | f(a,1)f(a,b); images distinct; f is a hom on all 16 pairs (C2xC2 as pairs mod 2); \|image group\| | [ (1,3)(2,4), 4, true, 4 ] | agrees |
| grp.permutations.eg-cayley-search-in-symmetric-groups | A4 order, #6-subsets that are subgroups | [ 12, 0 ] | agrees |
| grp.permutations.eg-cayley-minimal-degrees | \|<(1234),(24)>\|, MinDeg D8, MinDeg Q8 | [ 8, 4, 8 ] | agrees |
| grp.permutations.eg-cayley-conjugation-not-faithful | \|Z\| for S3, V4, D4, Q8 | [ 1, 4, 2, 2 ] | agrees |
| grp.permutations.eg-cayley-tables-of-arrangements | coherent table A1 (a,b,c=1,2,3) | [ (), (1,2,3), (1,3,2) ] | agrees |
| grp.permutations.eg-cayley-tables-of-arrangements | incoherent table A1, A2, A3 | [ [ (), (1,2), (1,2,3) ], [ (), (1,3,2), (1,3) ], [ (), (1,2), (1,3) ] ] | agrees |
| grp.permutations.eg-cayley-tables-of-arrangements | S3 multiplication table transition set = lambda(S3) | true | agrees |
| grp.permutations.false-cayley-degree-is-least | order of (12)(345); n=2..5 does n divide (n-1)! | [ 6, [ false, false, false, false ] ] | agrees |
| grp.permutations.false-cayley-degree-is-least | least order of a group with MinDeg < order | 6 | agrees |
| grp.permutations.false-right-multiplication-is-a-homomorphism | gh, hg for g=(12), h=(13) | [ (1,3,2), (1,2,3) ] | agrees |
| grp.permutations.false-order-four-times-odd | A4 element orders; all lambda even; #subgroups of order 6 | [ [ 1, 2, 3 ], true, 0 ] | agrees |
| grp.permutations.false-regular-image-is-normal | (12)(1234)(12)^-1 | (1,3,4,2) | agrees |
| grp.permutations.false-regular-image-is-normal | orders 1..4: is lambda(G) normal in S_n | [ [ true ], [ true ], [ true ], [ false, true ] ] | agrees |
| grp.permutations.false-isomorphic-subgroups-of-sn-are-conjugate | <(12)>, <(12)(34)> conjugate in S4 | false | agrees |
| x.grp.permutations.cayley.01 | C6 lambda(a^k), sign | [ [ (), 1 ], [ (1,2,3,4,5,6), -1 ], [ (1,3,5)(2,4,6), 1 ], [ (1,4)(2,5)(3,6), -1 ], [ (1,5,3)(2,6,4), 1 ], [ (1,6,5,4,3,2), -1 ] ] | agrees |
| x.grp.permutations.cayley.02 | relation s r = r^-1 s (lesson product) | true | agrees |
| x.grp.permutations.cayley.02 | distinct labels; lambda(r), lambda(s), signs | [ 8, (1,2,3,4)(5,6,7,8), (1,5)(2,8)(3,7)(4,6), 1, 1 ] | agrees |
| x.grp.permutations.cayley.03 | (a) odd orders 1..99: all lambda even | true | agrees |
| x.grp.permutations.cayley.03 | (b) order 8 groups: [IdGroup, all even] | [ [ [ 8, 1 ], "C8", false ], [ [ 8, 2 ], "C4 x C2", true ], [ [ 8, 3 ], "D8", true ], [ [ 8, 4 ], "Q8", true ], [ [ 8, 5 ], "C2 x C2 x C2", true ] ] | agrees |
| x.grp.permutations.cayley.04 | (a) all-even for C2,C4,V4,S3,C8,D4,Q8,A4,S4 | [ false, false, true, false, false, true, true, true, true ] | agrees |
| x.grp.permutations.cayley.04 | (b/c) conjecture: odd lambda exists iff a>=1 and element of order 2^a, orders 1..64 except 32,64 | true | agrees |
| x.grp.permutations.cayley.05 | C6 K; S3 K; D5,D7 K = rotations | [ [ 0, 2, 4 ], [ (), (1,2,3), (1,3,2) ], [ true, true ] ] | agrees |
| x.grp.permutations.cayley.06 | orders 2m, m odd, 3..49: no simple group; C2 simple | [ true, true ] | agrees |
| x.grp.permutations.cayley.08 | phi(g)=x->xg: phi(gh)=phi(h)phi(g) in S3, and != phi(g)phi(h) | [ true, false ] | agrees |
| x.grp.permutations.cayley.10 | MinDeg C4, V4, S3, D4, C6, C2^3 | [ 4, 4, 3, 4, 5, 6 ] | agrees |
| x.grp.permutations.cayley.10 | S4 element orders; \|<(12),(34),(56)>\| | [ [ 1, 2, 3, 4 ], 8 ] | agrees |
| x.grp.permutations.cayley.11 | lambda(G) cap rho(G) = lambda(Z(G)); equality iff abelian: orders 1..16 | true | agrees |
| x.grp.permutations.cayley.12 | \|N_{S6}(lambda(S3))\| | 36 | agrees |
| x.grp.permutations.cayley.13 | #distinct c(g) for S3, D4, Q8, V4, C6 | [ 6, 4, 4, 1, 1 ] | agrees |
| x.grp.permutations.cayley.14 | Table1 A1, A2, coherent | [ [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], true ] | agrees |
| x.grp.permutations.cayley.14 | Table2 A1, A2, coherent; (ab)(ac)(bd) | [ [ (), (1,2), (1,3)(2,4), (1,4)(2,3) ], [ (), (1,2), (1,3,2,4), (1,4,2,3) ], false, (1,3,2,4) ] | agrees |
| x.grp.permutations.cayley.15 | (a) #Latin squares of order 4 (as row sets), all coherent | [ 24, true ] | agrees |
| x.grp.permutations.cayley.15 | (b) Latin?, pi_12, its order, coherent? | [ true, [ (), (1,2)(3,4,5), (1,3,5,2,4), (1,4,3,2,5), (1,5,4,2,3) ], (1,2)(3,4,5), 6, false ] | agrees |
| x.grp.permutations.cayley.15 | (b) columns | [ [ 1, 2, 3, 4, 5 ], [ 2, 1, 4, 5, 3 ], [ 3, 4, 5, 2, 1 ], [ 4, 5, 1, 3, 2 ], [ 5, 3, 2, 1, 4 ] ] | agrees |
| x.grp.permutations.cayley.16 | \|<t,u>\|, abelian, u = x->2x, u t u^-1, = t^2 | [ 21, false, true, (1,3,5,7,2,4,6), true ] | agrees |
| x.grp.permutations.cayley.17 | (a) lambda with labels (1,1),(a,1),(1,b),(a,b) | [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ] | agrees |
| x.grp.permutations.cayley.17 | (b) #subgroups of S4 iso to V4, # fixed-point-free (semiregular) | [ 4, [ Group( [ (1,4)(2,3), (1,3)(2,4) ] ) ] ] | agrees |
| x.grp.permutations.cayley.18 | C2^3 generated by 2 elements?; S_m=<(12),(1..m)> m=3..8 | [ false, [ true, true, true, true, true, true ] ] | agrees |
| x.grp.permutations.cayley.19 | (a) lambda(S3) ~ T in S6; (b) lambda ~ rho; iota; iota conj | [ false, true, (2,3), true ] | agrees |
| x.grp.permutations.cayley.20 | unique normal subgroup of order m: orders 1..60 except 32 | true | agrees |
| x.grp.permutations.cayley.20 | Dic3 = SmallGroup(12,1): has order-4 elt, normal subgroups of order 3; A4 normal subgroups of order 3 | [ "C3 : C4", true, 1, 0 ] | agrees |
| x.grp.permutations.cayley.21 | binom(6,3), 3^9, #groups of order 3 | [ 20, 19683, 1 ] | agrees |
| grp.permutations.embeds-in-alternating-and-linear-groups.proof-double-the-points | delta(sigma)=sigma sigma' on 2n points is an injective hom into A_{2n}, n=2..5 | true | agrees |

Not CAS-checkable, by kind:

- definition: grp.permutations.faithful-representation, grp.permutations.coherent-table
- example: grp.permutations.eg-cayley-numbers-and-matrices, grp.permutations.eg-cayley-integers
- exercise (fill-step): x.grp.permutations.cayley.07
- exercise (order-lines): x.grp.permutations.cayley.09
- proof: grp.permutations.cayley.proof-left-multiplication, grp.permutations.cayley.proof-right-translation-by-inverses, grp.permutations.regular-representations-centralise.proof-a-map-commuting-with-left-translations-is-a-right-translation, grp.permutations.regular-representations-centralise.proof-conjugate-by-inversion, grp.permutations.cycle-type-of-a-translation.proof-cycles-are-right-cosets, grp.permutations.cycle-type-of-a-translation.proof-every-point-returns-after-m-steps, grp.permutations.order-twice-odd.proof-sign-of-the-regular-representation, grp.permutations.embeds-in-alternating-and-linear-groups.proof-pad-with-a-transposition-and-use-permutation-matrices, grp.permutations.coherent-table-is-coset.proof-transition-sets-are-translates

### Discrepancies

None.

## 08-class-splitting.md

Checked: 68 claims in 40 units. Not CAS-checkable: 10 units (prove/explore exercises, general arguments, definitions, infinite groups; the proofs listed below were read for concrete computations and hold none beyond those checked elsewhere). No discrepancy found in 68 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.permutations.pair-splitting-3-cycles-in-a4-and-a5 | S4 conjugators (123)->(132), signs | [ [ (2,3), -1 ], [ (1,2), -1 ], [ (1,3), -1 ] ] | agrees |
| grp.permutations.pair-splitting-3-cycles-in-a4-and-a5 | (23)(123), (23)(132); \|C_S4(x)\| | [ (1,3), (1,2), 3 ] | agrees |
| grp.permutations.pair-splitting-3-cycles-in-a4-and-a5 | x conj by e,(12)(34),(13)(24),(14)(23) | [ (1,2,3), (1,4,2), (1,3,4), (2,4,3) ] | agrees |
| grp.permutations.pair-splitting-3-cycles-in-a4-and-a5 | A4-class of (123); its size | [ [ (2,4,3), (1,2,3), (1,3,4), (1,4,2) ], 4 ] | agrees |
| grp.permutations.pair-splitting-3-cycles-in-a4-and-a5 | C_S5(x); S5 conjugators x->y with signs | [ [ (), (4,5), (1,2,3), (1,2,3)(4,5), (1,3,2), (1,3,2)(4,5) ], [ [ (2,3), -1 ], [ (2,3)(4,5), 1 ], [ (1,2), -1 ], [ (1,2)(4,5), 1 ], [ (1,3), -1 ], [ (1,3)(4,5), 1 ] ] ] | agrees |
| grp.permutations.splitting-by-centraliser | parts 1-4, at-most-two, criterion, half-size formula: n=2..8 | [ true, true, true, true, true, true, true ] | agrees |
| grp.permutations.conjugators-of-one-parity | part 4 / S3 example: odd g with g(123)g^-1=(123); (23) carries (123)->(132) and back | [ [ ], (1,3,2), (1,2,3) ] | agrees |
| grp.permutations.class-splitting-in-an | recipe: swap of two equal odd cycles commutes and is odd; (1 4)(2 5)(3 6) with (123)(456) | [ true, -1 ] | agrees |
| grp.permutations.classes-of-a5 | A5 class sizes with reps | [ [ (), 1 ], [ (1,2)(3,4), 15 ], [ (1,2,3), 20 ], [ (1,2,3,4,5), 12 ], [ (1,2,3,5,4), 12 ] ] | agrees |
| grp.permutations.classes-of-a5 | x~x^4, x~x^2, x~x^3, x^2~x^3 in A5 | [ true, false, false, true ] | agrees |
| grp.permutations.classes-of-small-an | A3 | [ [ [ 1, 1, 1 ], [ 1 ] ], [ [ 3 ], [ 1, 1 ] ] ] | agrees |
| grp.permutations.classes-of-small-an | A4 | [ [ [ 1, 1, 1, 1 ], [ 1 ] ], [ [ 2, 2 ], [ 3 ] ], [ [ 3, 1 ], [ 4, 4 ] ] ] | agrees |
| grp.permutations.classes-of-small-an | A6 | [ [ [ 1, 1, 1, 1, 1, 1 ], [ 1 ] ], [ [ 2, 2, 1, 1 ], [ 45 ] ], [ [ 3, 1, 1, 1 ], [ 40 ] ], [ [ 3, 3 ], [ 40 ] ], [ [ 4, 2 ], [ 90 ] ], [ [ 5, 1 ], [ 72, 72 ] ] ] | agrees |
| grp.permutations.classes-of-small-an | A7 | [ [ [ 1, 1, 1, 1, 1, 1, 1 ], [ 1 ] ], [ [ 2, 2, 1, 1, 1 ], [ 105 ] ], [ [ 3, 1, 1, 1, 1 ], [ 70 ] ], [ [ 3, 2, 2 ], [ 210 ] ], [ [ 3, 3, 1 ], [ 280 ] ], [ [ 4, 2, 1 ], [ 630 ] ], [ [ 5, 1, 1 ], [ 504 ] ], [ [ 7 ], [ 360, ... | agrees |
| grp.permutations.number-of-classes-of-an | n=2..8: e(n), d(n), e+d, #classes A_n | [ [ 2, 1, 0, 1, 1 ], [ 3, 2, 1, 3, 3 ], [ 4, 3, 1, 4, 4 ], [ 5, 4, 1, 5, 5 ], [ 6, 6, 1, 7, 7 ], [ 7, 8, 1, 9, 9 ], [ 8, 12, 2, 14, 14 ] ] | agrees |
| grp.permutations.number-of-classes-of-an | n=9..12: e+d = #classes A_n | [ true, true, true, true ] | agrees |
| grp.permutations.conjugate-to-inverse-in-an | parts 1-2: n=2..10 | [ true, true, true, true, true, true, true, true, true ] | agrees |
| grp.permutations.eg-class-splitting-a3-and-subgroup-conjugacy | A3 classes; (23)(123)(23)^-1 | [ [ [ () ], [ (1,2,3) ], [ (1,3,2) ] ], (1,3,2) ] | agrees |
| grp.permutations.eg-class-splitting-a4 | A4 classes | [ [ () ], [ (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], [ (2,4,3), (1,2,3), (1,3,4), (1,4,2) ], [ (2,3,4), (1,2,4), (1,3,2), (1,4,3) ] ] | agrees |
| grp.permutations.eg-class-splitting-a4 | (12) commutes with (12)(34); (12)(123)(12)^-1; image of half 1 under (12) | [ true, (1,3,2), [ (2,3,4), (1,2,4), (1,3,2), (1,4,3) ] ] | agrees |
| grp.permutations.eg-class-splitting-distinct-odd-types | n=1..10 partitions into distinct odd parts | [ [ 1, [ [ 1 ] ] ], [ 2, [ ] ], [ 3, [ [ 3 ] ] ], [ 4, [ [ 3, 1 ] ] ], [ 5, [ [ 5 ] ] ], [ 6, [ [ 5, 1 ] ] ], [ 7, [ [ 7 ] ] ], [ 8, [ [ 5, 3 ], [ 7, 1 ] ] ], [ 9, [ [ 5, 3, 1 ], [ 9 ] ] ], [ 10, [ [ 7, 3 ], [ 9, 1 ] ] ] ... | agrees |
| grp.permutations.eg-class-splitting-which-5-cycles | A5 class of x = {(1 a b c d): a..d even rearrangement of 2..5} | true | agrees |
| grp.permutations.eg-class-splitting-which-5-cycles | (12354) in class of x; x^2; rearrangement 3,5,2,4 as perm | [ false, (1,3,5,2,4), (2,3,5,4) ] | agrees |
| grp.permutations.eg-class-splitting-classes-that-stay-whole | n=3..8: 3-cycle class splits?; A6 type 3,3 class size; w commutes with y, w odd | [ [ true, true, false, false, false, false ], 40, true ] | agrees |
| grp.permutations.false-same-type-conjugate-in-an | S4 conjugators (123)->(132) | [ (2,3), (1,2), (1,3) ] | agrees |
| grp.permutations.false-every-class-splits | (132) on (12)(34), (123) on (12)(34) | [ (1,3)(2,4), (1,4)(2,3) ] | agrees |
| grp.permutations.false-splits-iff-all-cycles-odd | A5 class of (123) size; A6 class of (123)(456) size | [ 20, 40 ] | agrees |
| grp.permutations.false-5-cycle-conjugate-to-all-powers | x^2; (2354) carries x->x^2; sign; all conjugators odd | [ (1,3,5,2,4), true, -1, true ] | agrees |
| grp.permutations.false-odd-conjugator-means-not-conjugate-in-an | (23)(45) carries (123)->(132) | (1,3,2) | agrees |
| grp.permutations.false-split-means-not-conjugate-to-inverse | (25)(34) carries x->x^-1; sign | [ true, 1 ] | agrees |
| x.grp.permutations.class-splitting.01 | n=8, n=9 split types with \|S_n class\|, half | [ [ [ [ 5, 3 ], 2688, 1344 ], [ [ 7, 1 ], 5760, 2880 ] ], [ [ [ 5, 3, 1 ], 24192, 12096 ], [ [ 9 ], 40320, 20160 ] ] ] | agrees |
| x.grp.permutations.class-splitting.01 | A8/A9 direct: split classes sizes | [ [ [ [ 5, 3 ], [ 1344, 1344 ] ], [ [ 7, 1 ], [ 2880, 2880 ] ] ], [ [ [ 5, 3, 1 ], [ 12096, 12096 ] ], [ [ 9 ], [ 20160, 20160 ] ] ] ] | agrees |
| x.grp.permutations.class-splitting.02 | sigma with sigma y sigma^-1 = x, signs | [ [ (4,5), -1 ], [ (1,2,3,4), -1 ], [ (1,3,5)(2,4), -1 ], [ (1,4,3)(2,5), -1 ], [ (1,5,3,2), -1 ] ] | agrees |
| x.grp.permutations.class-splitting.02 | (45)y | (1,2,3,4) | agrees |
| x.grp.permutations.class-splitting.03 | (a) (23)(45) on (123); (b) A6 conj (12345),(21345); (c) A7 class of (123)(456) = S7 class?; (d) A9 (12345)(678) splits?; (e) n=3..11 odd: #A_n classes of n-cycl ... | [ (1,3,2), false, true, true, [ 2, 2, 2, 2, 2 ], false ] | agrees |
| x.grp.permutations.class-splitting.04 | for e,(12)(34),(123),(12345): \|C_S5\|, odd in C, \|C_A5\|, \|A5 class\|, product | [ [ 120, true, 60, 1, 60 ], [ 8, true, 4, 15, 60 ], [ 6, true, 3, 20, 60 ], [ 5, false, 5, 12, 60 ] ] | agrees |
| x.grp.permutations.class-splitting.04 | C_A5((12)(34)); C_S5((12)(34)) | [ [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], [ (), (3,4), (1,2), (1,2)(3,4), (1,3)(2,4), (1,3,2,4), (1,4,2,3), (1,4)(2,3) ] ] | agrees |
| x.grp.permutations.class-splitting.05 | n=2..8 #classes A_n, p(n-1) | [ [ 2, 1, 1 ], [ 3, 3, 2 ], [ 4, 4, 3 ], [ 5, 5, 5 ], [ 6, 7, 7 ], [ 7, 9, 11 ], [ 8, 14, 15 ] ] | agrees |
| x.grp.permutations.class-splitting.05 | even partitions of 8 | [ [ 1, 1, 1, 1, 1, 1, 1, 1 ], [ 2, 2, 1, 1, 1, 1 ], [ 2, 2, 2, 2 ], [ 3, 1, 1, 1, 1, 1 ], [ 3, 2, 2, 1 ], [ 3, 3, 1, 1 ], [ 4, 2, 1, 1 ], [ 4, 4 ], [ 5, 1, 1, 1 ], [ 5, 3 ], [ 6, 2 ], [ 7, 1 ] ] | agrees |
| x.grp.permutations.class-splitting.06 | (a) A6 conj?; (b) A7 conj? and (45)(67) works; (c) A6 conj? and (14)(2536) works, sign; (d) A8 conj to inverse?; (23)(58)(67) works | [ false, true, true, true, true, 1, false, true, 15 ] | agrees |
| x.grp.permutations.class-splitting.07 | (a) (13)(24) on (12), (13)(24)(12) lesson product; (b) signs of conjugators (123)->(132); (c) conjugators (123)->(134) | [ (3,4), (1,4,2,3), [ -1, -1, -1 ], [ [ (2,3,4), 1 ], [ (1,3)(2,4), 1 ], [ (1,4,2), 1 ] ] ] | agrees |
| x.grp.permutations.class-splitting.07 | (d) shapes x in S4 whose centraliser has an odd element | [ [ 1, 1, 1, 1 ], [ 2, 1, 1 ], [ 2, 2 ], [ 4 ] ] | agrees |
| x.grp.permutations.class-splitting.08 | n=5..9: elements of A_n not conjugate to inverse exist? | [ [ 5, false ], [ 6, false ], [ 7, true ], [ 8, true ], [ 9, true ] ] | agrees |
| x.grp.permutations.class-splitting.08 | (27)(36)(45) on (1..7) = inverse; sign | [ true, -1 ] | agrees |
| x.grp.permutations.class-splitting.09 | \|C_S5((123))\|, (45) in it; # A5 classes of 3-cycles | [ 6, true, 20 ] | agrees |
| x.grp.permutations.class-splitting.12 | (a) #order-3 elements of A6, A6 classes of them sizes | [ 80, [ 40, 40 ] ] | agrees |
| x.grp.permutations.class-splitting.12 | (b) C_A6((123)) = C_A6((123)(456)) = <(123),(456)>; \|C_S6\| each | [ true, true, 18, 18 ] | agrees |
| x.grp.permutations.class-splitting.13 | (b),(c),(d) sweep n=2..9 | [ true, true, true, true, true, true, true, true ] | agrees |
| x.grp.permutations.class-splitting.13 | (a) witness: x5 split and x^-1 in A5 class; (e) (123)^3 in A4 | [ true, () ] | agrees |
| x.grp.permutations.class-splitting.13 | (e) is there a sweep counterexample n<=9 (x split, x^3 not split)? | [ false, true, true, false, false, false, true, true ] | agrees |
| x.grp.permutations.class-splitting.14 | sweep all groups order <= 32 (except 32), index-2 subgroups | true | agrees |
| x.grp.permutations.class-splitting.15 | (a) D_n n=3..10: class of r^k splits in R iff n does not divide 2k | true | agrees |
| x.grp.permutations.class-splitting.15 | (b) Q8: H=<i> for i of order 4: G-classes in H with #H-pieces | [ [ 1, 1 ], [ 2, 2 ], [ 1, 1 ] ] | agrees |
| x.grp.permutations.class-splitting.16 | (a) 1+subset sums of 15,20,12,12; normal subgroups of A5; (b) sums for A4; normal subgroups of A4 sizes | [ [ 1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60 ], [ 60, 1 ], [ 1, 4, 5, 8, 9, 12 ], [ 12, 4, 1 ] ] | agrees |
| x.grp.permutations.class-splitting.17 | sweep all groups order <= 30, all normal H | true | agrees |
| x.grp.permutations.class-splitting.18 | x as i->i+1 is (1 2 ... p); m_k x m_k^-1 = x^k, p=5,7 | [ true, true ] | agrees |
| x.grp.permutations.class-splitting.18 | p=5 m_2,m_3,m_4; p=7 m_2..m_6 | [ [ (1,2,4,3), (1,3,4,2), (1,4)(2,3) ], [ (1,2,4)(3,6,5), (1,3,2,6,4,5), (1,4,2)(3,5,6), (1,5,4,6,2,3), (1,6)(2,5)(3,4) ] ] | agrees |
| x.grp.permutations.class-splitting.18 | (b) k with x^k ~ x in A_p, p=5,7 | [ [ 1, 4 ], [ 1, 2, 4 ] ] | agrees |
| x.grp.permutations.class-splitting.18 | (c) \|N_S5\|, \|N_A5\|, \|N_S7\|, \|N_A7\| of <x> | [ 20, 10, 42, 21 ] | agrees |
| x.grp.permutations.class-splitting.18 | (d) rule: x^k ~ x in A_p iff k square mod p, odd primes p<=13; \|N_Ap\| = p(p-1)/2 | [ [ 3, true, true ], [ 5, true, true ], [ 7, true, true ], [ 11, true, true ], [ 13, true, true ] ] | agrees |
| x.grp.permutations.class-splitting.19 | n=1..10 d(n), s(n) | [ [ 1, 0, 1, 1, 1, 1, 1, 2, 2, 2 ], [ 1, 0, 1, 1, 1, 1, 1, 2, 2, 2 ] ] | agrees |
| x.grp.permutations.class-splitting.19 | self-transposed partitions of 8, 9 | [ [ [ 3, 3, 2 ], [ 4, 2, 1, 1 ] ], [ [ 3, 3, 3 ], [ 5, 1, 1, 1, 1 ] ] ] | agrees |
| x.grp.permutations.class-splitting.19 | d(n)=s(n) for n=1..30 | true | agrees |
| x.grp.permutations.class-splitting.20 | (a) sweep n=2..6: S_n-conjugate x,y in A_n are A_{n+2}-conjugate; (b) (123),(132) conjugate in A4 | [ true, false ] | agrees |
| grp.permutations.classes-of-a5.proof-apply-the-criterion-type-by-type | g=(25)(34): g x g^-1 = x^4, sign; sigma=(2354): sigma x sigma^-1 = x^2, sign; \|N_S5(<x>)\|, \|N_A5(<x>)\| | [ true, 1, true, -1, 20, 10 ] | agrees |
| grp.permutations.classes-of-small-an.proof-test-each-even-cycle-type | #partitions of 6, 7 and odd types of 6; counts 45, 40 | [ 11, 15, [ [ 2, 1, 1, 1, 1 ], [ 2, 2, 2 ], [ 3, 2, 1 ], [ 4, 1, 1 ], [ 6 ] ], 45, 40, 7 ] | agrees |
| grp.permutations.conjugate-to-inverse-in-an.proof-sign-of-the-cycle-reversing-permutation | sign of the reversing permutation of a k-cycle = (-1)^((k-1)/2), odd k<=13 | true | agrees |
| grp.permutations.classes-of-small-an.proof-test-each-even-cycle-type | S_n class sizes of types 3 (n=3), 3,1 (n=4), 5,1 (n=6), 7 (n=7); #even types n=3,4,6,7; #classes of A_n | [ 2, 8, 144, 720, [ 2, 3, 6, 8 ], [ 3, 4, 7, 9 ] ] | agrees |

Not CAS-checkable, by kind:

- definition: grp.permutations.conjugate-by-even-or-odd
- exercise (fill-step): x.grp.permutations.class-splitting.11
- exercise (order-lines): x.grp.permutations.class-splitting.10
- proof: grp.permutations.conjugators-of-one-parity.proof-cosets-of-the-centraliser, grp.permutations.at-most-two-classes.proof-two-odd-conjugations-make-an-even-one, grp.permutations.splitting-by-centraliser.proof-repair-the-conjugator-with-an-odd-centralising-element, grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, grp.permutations.class-splitting-in-an.proof-exhibit-an-odd-centralising-element-or-count, grp.permutations.number-of-classes-of-an.proof-count-split-types-twice
- theorem: grp.permutations.at-most-two-classes

### Discrepancies

None.

## 09-s4-and-a4.md

Checked: 53 claims in 39 units. Not CAS-checkable: 5 units (prove/explore exercises, general arguments, definitions, infinite groups; the proofs listed below were read for concrete computations and hold none beyond those checked elsewhere). No discrepancy found in 53 claims.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.permutations.pair-pairings-and-double-transpositions | Case 1 rows: images of pi1,pi2,pi3 (indices) | [ [ 1, 3, 2 ], [ 3, 1, 2 ], [ 3, 2, 1 ], [ 1, 2, 3 ], [ 1, 2, 3 ], [ 1, 2, 3 ] ] | agrees |
| grp.permutations.pair-pairings-and-double-transpositions | Case 2 rows: images of d1,d2,d3 (indices) | [ [ 1, 3, 2 ], [ 3, 1, 2 ], [ 3, 2, 1 ], [ 1, 2, 3 ], [ 1, 2, 3 ], [ 1, 2, 3 ] ] | agrees |
| grp.permutations.pair-pairings-and-double-transpositions | tables agree for all of S4; elements fixing all pairings | [ true, [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ] ] | agrees |
| grp.permutations.pair-pairings-and-double-transpositions | (123) on d1; phi hom (lesson composition); image size | [ (1,4)(2,3), true, 6 ] | agrees |
| grp.permutations.klein-four-in-s4 | V: size, abelian, exponent 2, d_i d_j = d_k, normal in S4, in A4, nonidentity moves all, regular | [ 4, true, true, true, true, true, true, true ] | agrees |
| grp.permutations.normal-subgroups-of-s4 | normal subgroup orders of S4, A4; V among them | [ [ 24, 12, 4, 1 ], [ 12, 4, 1 ], true, true ] | agrees |
| grp.permutations.a4-not-simple | A_n simple, n=3..8 | [ true, false, true, true, true, true ] | agrees |
| grp.permutations.s4-modulo-v4 | 1: S cap V; each sigma = v s uniquely | [ 1, true ] | agrees |
| grp.permutations.s4-modulo-v4 | 2: kernel of phi = V, onto; S -> S4/V iso; 3: A4/V cyclic order 3 gen by (123)V | [ true, true, true, true, 3 ] | agrees |
| grp.permutations.a4-no-subgroup-of-order-6 | #subgroups of A4 of order 6 | 0 | agrees |
| grp.permutations.subgroups-of-a4 | A4 subgroups count by order; normal ones | [ [ [ 1, 1 ], [ 2, 3 ], [ 3, 4 ], [ 4, 1 ], [ 12, 1 ] ], [ 1, 4, 12 ] ] | agrees |
| grp.permutations.subgroups-of-a4 | <3-cycle fixing k> = even perms fixing k, k=1..4 | true | agrees |
| grp.permutations.normal-iff-union-of-classes | sweep groups order <= 24: H normal iff union of classes | true | agrees |
| grp.permutations.eg-cosets-of-v-in-s4 | rows s*v for v=e,d1,d2,d3 (lesson product), and pairing action | [ [ [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], () ], [ [ (1,2), (3,4), (1,3,2,4), (1,4,2,3) ], (2,3) ], [ [ (1,3), (1,2,3,4), (2,4), (1,4,3,2) ], (1,3) ], [ [ (2,3), (1,3,4,2), (1,2,4,3), (1,4) ], (1,2) ], [ [ (1,2,3),  ... | agrees |
| grp.permutations.eg-cosets-of-v-in-s4 | (12)(13); each row constant action | [ (1,3,2), true ] | agrees |
| grp.permutations.eg-cosets-of-v-in-s4 | two 3-cycle cosets are A4 classes | [ true, true ] | agrees |
| grp.permutations.eg-subgroups-of-s4-by-order | S4 subgroups by order; total | [ [ [ 1, 1 ], [ 2, 9 ], [ 3, 4 ], [ 4, 7 ], [ 6, 4 ], [ 8, 3 ], [ 12, 1 ], [ 24, 1 ] ], 30 ] | agrees |
| grp.permutations.eg-subgroups-of-s4-by-order | order-2 by type; order-4 by structure; order 6 = point stabilisers; order 8 = pairing stabilisers | [ [ [ [ 2, 1, 1 ], 6 ], [ [ 2, 2 ], 3 ] ], [ [ [ true, false ], 3 ], [ [ false, true ], 1 ], [ [ false, false ], 3 ] ], true, true ] | agrees |
| grp.permutations.eg-subgroups-of-s4-by-order | groups of order < 12 all full; order 12 full ones | [ true, [ [ "C3 : C4", true ], [ "C12", true ], [ "A4", false ], [ "D12", true ], [ "C6 x C2", true ] ] ] | agrees |
| grp.permutations.false-every-klein-four-in-s4-is-normal | W size, iso V4, normal?; (13)(12)(13)^-1 | [ 4, true, false, (2,3) ] | agrees |
| grp.permutations.false-normal-in-normal-in-a4 | K normal in V, V normal in A4, K normal in A4/S4; (123)d1(123)^-1 | [ true, true, false, false, (1,4)(2,3) ] | agrees |
| grp.permutations.false-sn-maps-onto-s-n-minus-1 | normal subgroup orders of S5; # 5-cycles; any epimorphism S5->S4 | [ [ 120, 60, 1 ], 24, 0 ] | agrees |
| grp.permutations.false-even-order-has-index-two-subgroup | smallest even order with a group lacking index-2 subgroup; squares of A4 | [ 12, 9 ] | agrees |
| grp.permutations.false-union-of-classes-of-right-size-is-a-subgroup | \|U\|, (12)(34)*(12345) lesson product, in U, U subgroup | [ 40, (2,4,5), false, false ] | agrees |
| x.grp.permutations.s4-and-a4.01 | S4 shapes; #classes; A4 shapes | [ [ [ [ 1, 1, 1, 1 ], 1 ], [ [ 2, 1, 1 ], 6 ], [ [ 2, 2 ], 3 ], [ [ 3, 1 ], 8 ], [ [ 4 ], 6 ] ], 5, [ [ [ 1, 1, 1, 1 ], 1 ], [ [ 2, 2 ], 3 ], [ [ 3, 1 ], 8 ] ] ] | agrees |
| x.grp.permutations.s4-and-a4.02 | (a) conj of d1,d2,d3 by (12), by (1234) | [ [ (1,2)(3,4), (1,4)(2,3), (1,3)(2,4) ], [ (1,4)(2,3), (1,3)(2,4), (1,2)(3,4) ] ] | agrees |
| x.grp.permutations.s4-and-a4.02 | (b) (123)d1,(123)d2,(123)d3; cosets of V in A4 | [ [ (1,3,4), (2,4,3), (1,4,2) ], [ [ (), (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], [ (2,3,4), (1,2,4), (1,3,2), (1,4,3) ], [ (2,4,3), (1,2,3), (1,3,4), (1,4,2) ] ] ] | agrees |
| x.grp.permutations.s4-and-a4.03 | (a) normal closure of d1 = V; (b) of (123),(12),(1234) sizes; (c) in A4 | [ true, [ 12, 24, 24 ], true, (1,4)(2,3) ] | agrees |
| x.grp.permutations.s4-and-a4.04 | #normal subgroups of S3, D4; sizes of D4 normal subgroups; D4 class sizes | [ 3, 6, [ 1, 2, 4, 4, 4, 8 ], [ 1, 1, 2, 2, 2 ] ] | agrees |
| x.grp.permutations.s4-and-a4.05 | (a) normal order 8 in S4; (b) V index 3 in A4; (c) all order-3 normal?; (12)(34)(123)(12)(34)^-1; (d) \|Z(A4)\|; (e) pairs of 3-cycles generating different subgro ... | [ false, 3, false, (1,4,2), 1, true, true ] | agrees |
| x.grp.permutations.s4-and-a4.06 | (a) phi of (13),(1234),(24),(142) as perms of indices | [ (1,3), (1,3), (1,3), (1,3,2) ] | agrees |
| x.grp.permutations.s4-and-a4.06 | (b) subgroups containing V: orders, and their images | [ [ 4, [ () ] ], [ 8, [ (), (2,3) ] ], [ 8, [ (), (1,2) ] ], [ 8, [ (), (1,3) ] ], [ 12, [ (), (1,2,3), (1,3,2) ] ], [ 24, [ (), (2,3), (1,2), (1,2,3), (1,3,2), (1,3) ] ] ] | agrees |
| x.grp.permutations.s4-and-a4.07 | orbit of pi1 size; \|P\|; P = V cup (12)V; elements | [ 3, 8, true, [ (), (3,4), (1,2), (1,2)(3,4), (1,3)(2,4), (1,3,2,4), (1,4,2,3), (1,4)(2,3) ] ] | agrees |
| x.grp.permutations.s4-and-a4.08 | S4 class sizes; subset sums of 3,6,6,8; S4 has subgroup order 6; (24)(12)(24)^-1 | [ [ 1, 6, 3, 8, 6 ], [ 0, 3, 6, 8, 9, 11, 12, 14, 15, 17, 20, 23 ], true, (1,4) ] | agrees |
| x.grp.permutations.s4-and-a4.10 | (a) order-6 subgroups containing d1; (b) W not normal; (c) # order-12 subgroups; (d) H<>V with H cap A4 = V | [ 0, true, 1, [ 8 ], 3 ] | agrees |
| x.grp.permutations.s4-and-a4.11 | #Hom S4->C2, S4->C3, A4->C3, A4->C2, S4->S3 | [ 2, 1, 3, 1, 10 ] | agrees |
| x.grp.permutations.s4-and-a4.12 | S4 classes of subgroups: [order, \|N\|, class size] | [ [ 1, 24, 1 ], [ 2, 8, 3 ], [ 2, 4, 6 ], [ 3, 6, 4 ], [ 4, 24, 1 ], [ 4, 8, 3 ], [ 4, 8, 3 ], [ 6, 6, 4 ], [ 8, 8, 3 ], [ 12, 24, 1 ], [ 24, 24, 1 ] ] | agrees |
| x.grp.permutations.s4-and-a4.12 | normaliser checks: N(<(12)>)=W; N(<d1>)=stab pi1; N(<(123)>)=Stab(4); N(<(1234)>)=stab pi2; N(W)=stab pi1 | [ true, true, true, true, true ] | agrees |
| x.grp.permutations.s4-and-a4.12 | relabelled (1234) by d1,d2,d3,(13) | [ (1,4,3,2), (1,2,3,4), (1,4,3,2), (1,4,3,2) ] | agrees |
| x.grp.permutations.s4-and-a4.12 | A4 classes of subgroups: [order, \|N\|, class size] | [ [ 1, 12, 1 ], [ 2, 4, 3 ], [ 3, 3, 4 ], [ 4, 12, 1 ], [ 12, 12, 1 ] ] | agrees |
| x.grp.permutations.s4-and-a4.13 | order-8 subgroups = pairing stabilisers, intersection = V | [ true, true ] | agrees |
| x.grp.permutations.s4-and-a4.14 | \|Aut(V4)\|, iso S3; c_sigma kernel = V; Centralizer(S4,V) = V; c_(12), c_(123) on d-indices | [ 6, true, true, true, (2,3), (1,3,2) ] | agrees |
| x.grp.permutations.s4-and-a4.15 | order counts [1,2,3,4,6,12] for all groups of order 12 | [ [ "C3 : C4", [ 1, 1, 2, 6, 2, 0 ] ], [ "C12", [ 1, 1, 2, 2, 2, 4 ] ], [ "A4", [ 1, 3, 8, 0, 0, 0 ] ], [ "D12", [ 1, 7, 2, 0, 2, 0 ] ], [ "C6 x C2", [ 1, 3, 2, 0, 6, 0 ] ] ] | agrees |
| x.grp.permutations.s4-and-a4.16 | (b) subgroup orders of S4, A4; (c) see eg-subgroups; (d) SL(2,3) order counts and subgroup orders | [ [ 1, 2, 3, 4, 6, 8, 12, 24 ], [ 1, 2, 3, 4, 12 ], [ 1, 1, 8, 6, 8, 0 ], [ 1, 2, 3, 4, 6, 8, 24 ], [ [ 1, 1 ], [ 2, 1 ], [ 3, 8 ], [ 4, 6 ], [ 6, 8 ] ] ] | agrees |
| grp.permutations.klein-four-in-s4.proof-a-whole-class-closed-under-products | d1 d2, d2 d1, d1 d3, d3 d1, d2 d3, d3 d2 (lesson product) | [ (1,4)(2,3), (1,4)(2,3), (1,3)(2,4), (1,3)(2,4), (1,2)(3,4), (1,2)(3,4) ] | agrees |
| grp.permutations.normal-subgroups-of-s4.proof-what-a-normal-subgroup-is-forced-to-contain | (1234)(1243) lesson product; claim (1 3 2) | (1,3,2) | agrees |
| grp.permutations.s4-modulo-v4.proof-permute-the-three-pairings | phi((12)), phi((123)) on pairing indices; orders | [ (2,3), (1,3,2), 2, 3 ] | agrees |
| grp.permutations.s4-modulo-v4.proof-s3-is-a-complement | A = Stab(4) cap A4; A cap V; \|VA\| | [ [ (), (1,2,3), (1,3,2) ], 1, 12 ] | agrees |
| grp.permutations.a4-no-subgroup-of-order-6.proof-index-two-contains-every-square | #distinct squares in A4 (with e); each 3-cycle (abc) = (acb)^2 | [ 9, true ] | agrees |
| grp.permutations.a4-no-subgroup-of-order-6.proof-intersect-with-the-klein-four-group | (123) d1 (123)^-1 | (1,4)(2,3) | agrees |
| grp.permutations.a4-no-subgroup-of-order-6.proof-neither-group-of-order-6-fits | (12)(13), (13)(12); elements of order 2 in A4 commute pairwise | [ (1,3,2), (1,2,3), true ] | agrees |
| grp.permutations.subgroups-of-a4.proof-go-through-the-possible-orders | #3-cycles in A4 / 2 = #subgroups of order 3; total subgroups | [ 4, 10 ] | agrees |
| grp.permutations.normal-subgroups-of-s4.proof-add-up-class-sizes | S4 class sizes; subset sums of 3,6,6,8; 1+sums dividing 24; A4 class sizes; 1+subset sums of 3,4,4; those dividing 12 | [ [ 1, 3, 6, 6, 8 ], [ 0, 3, 6, 8, 9, 11, 12, 14, 15, 17, 20, 23 ], [ 1, 4, 12, 24 ], [ 1, 3, 4, 4 ], [ 1, 4, 5, 8, 9, 12 ], [ 1, 4, 12 ] ] | agrees |

Not CAS-checkable, by kind:

- exercise (order-lines): x.grp.permutations.s4-and-a4.09
- proof: grp.permutations.normal-iff-union-of-classes.proof-unwind-the-definition, grp.permutations.klein-four-in-s4.proof-kernel-of-a-map-to-s3, grp.permutations.a4-not-simple.proof-v-is-a-proper-normal-subgroup, grp.permutations.a4-no-subgroup-of-order-6.proof-add-up-class-sizes

### Discrepancies

None.
