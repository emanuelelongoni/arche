# nilpotent: findings

Cluster: `lessons/groups/nilpotent/`, lessons 01 to 08. GAP 4.12 with the SmallGroups library. The code is `nilpotent.g` in this directory. Run it from this directory with `timeout 900 gap -q nilpotent.g < /dev/null`.

**The run.** A full run of that command took 7 minutes 53 seconds of wall time (5 minutes 51 seconds of CPU time, on a machine shared with other GAP runs). It ended normally, with no GAP error.

- While reading the file, GAP prints 45 "Syntax warning: Unbound global variable" notes. They come from function bodies that use a global name bound later, and they do not affect the values.
- Lines starting `#time` give GAP's runtime in milliseconds. The counter restarts at lessons 05, 06, 07 and 08.
- Every check line starts with the unit id it belongs to, then a short label and the computed values. Two lines start with `conventions`; they test the commutator rules on $S_4$ and are counted under lessons 01 and 04.
- The values were compared with the lesson text after GAP printed them.

**Summary.** No discrepancy was found in 339 claims across 218 units of the eight lessons. All eight lesson scripts in `checks/*.py` run with exit code 0. The script comparison below found no place where a script and its lesson disagree.

| Lesson | Claims checked | Units with a check | Not CAS-checkable | Not examined | Discrepancies |
|---|---|---|---|---|---|
| 01-central-series.md | 44 | 25 | 8 | 16 | 0 |
| 02-nilpotent-groups.md | 39 | 26 | 5 | 14 | 0 |
| 03-p-groups-nilpotent.md | 48 | 23 | 6 | 16 | 0 |
| 04-commutator-calculus.md | 50 | 30 | 4 | 15 | 0 |
| 05-normaliser-condition.md | 29 | 32 | 6 | 13 | 0 |
| 06-finite-characterisation.md | 47 | 26 | 6 | 14 | 0 |
| 07-class-two.md | 47 | 28 | 3 | 12 | 0 |
| 08-stability-groups.md | 35 | 28 | 2 | 13 | 0 |
| total | 339 | 218 | 40 | 113 | 0 |

**What the counts mean.**

- **Claim.** A claim is one printed line. Many lines hold several numbers or a whole table. Some lines are finite sweeps of a general theorem; such a line states its range.
- **The Claim column.** It shows the label GAP printed: the text of the line up to its first `:` or `?`. The GAP column shows the rest of the line. Where the line has no such label, the Claim column says `(whole line)`. A few very long lines are cut in the table; the full line is in the output of `nilpotent.g`.
- **Verdict.** "agrees" means the printed values were read against the lesson's own statement: the **Answer** line of an exercise, or the numbers in the text of an example, pair or false statement.
  - The values were first compared on runs of each lesson's section alone.
  - The id lines of the final full run were then diffed against those runs. They differ only where a range was cut or a line was added or corrected on purpose; these are listed below.
  - For every `compute`, `true-false` and `example-hunt` exercise, the lesson's **Answer** line was read once more beside the GAP lines of the final run.
- **Units with a check.** A unit counts as checked when a printed line names its id. That may be the first token of the line, or an id after a `/` on a sweep line, where the prefix `grp.nilpotent.` is sometimes left out.
  - In lesson 05 one sweep line names five theorems. So lesson 05 has more units with a check than lines.
  - In lesson 07, exercises 15 and 17 (the largest abelian subgroup, and the number of classes, of the extraspecial group) are printed on the five lines of `grp.nilpotent.eg-extraspecial-from-a-dot-product`. Their table rows re-read those lines and are not counted again as claims.
- **Not CAS-checkable.** These are:
  - definitions;
  - `prove` exercises;
  - one general example (`grp.nilpotent.eg-abelian-is-class-one`);
  - the units about infinite groups. Those are the true-false exercises `x.grp.nilpotent.central-series.09`, `x.grp.nilpotent.p-groups-nilpotent.11` and `x.grp.nilpotent.normaliser-condition.12`, and the false statements `grp.nilpotent.false-infinite-p-groups-nilpotent`, `grp.nilpotent.false-normaliser-condition-implies-nilpotent` and `grp.nilpotent.false-coprime-commuting-in-infinite-groups`. They use $\prod D_{2^k}$, a wreath product with the Prüfer group, $D_\infty$ and the locally dihedral $2$-group.
- **Not examined.** These are proofs, theorems not swept under their own id, and the `fill-step`, `order-lines` and `find-flaw` exercises.
  - The concrete numbers inside proofs (priority (d)) were checked only where a line names the proof.
  - The `fill-step`, `order-lines` and `find-flaw` exercises without a line were not read for computations.
  - Several theorems of lesson 06 are covered in substance by the sweep line `grp.nilpotent.finite-characterisation sweep`, but are counted as not examined. They are `direct-product-of-sylows`, `coprime-orders-commute`, `converse-of-lagrange` and `p-nilpotent-for-all-p`.
- **Theorem sweeps.** A sweep finding no failure is evidence over its range only. The ranges are on each line and under "Computations dropped or limited".

**Outside `nilpotent.g`: priority (e).** The three `find-flaw` exercises without a line, and the identity-type `fill-step` exercises, were read for concrete computations. Those found were checked with a standalone snippet using the same helpers and the lessons' product. They are not in `nilpotent.g` and are not counted. GAP gives:

- `x.grp.nilpotent.nilpotent-groups.09`: $[A_3, S_3] = A_3$.
- `x.grp.nilpotent.class-two.08`: in $D_4$, $G' = \langle r^2 \rangle$ has order 2, $(rs)^2 = e$, and $r^2 s^2 = r^2 \ne e$.
- `x.grp.nilpotent.central-series.05`:
  - $[x, gh] = [x, h][x, g]^h$ holds for all triples of $S_4$;
  - in $D_8$, for $x \in Z_2$, $[x, gh] = [x, h][x, g] = [x, g][x, h]$.
- `x.grp.nilpotent.class-two.09`:
  - $[xw, y] = [x, y]^w [w, y]$ holds for all triples of $S_4$;
  - in $D_8$, $[r, s] = r^{-2}$ and $[r, s]^s = r^2 \ne r^{-2}$.

All agree with the lessons. Three of these exercises have no concrete computation to check:

- `x.grp.nilpotent.commutator-calculus.05`;
- `x.grp.nilpotent.stability-groups.12`, which cites P. Hall's bound without proof;
- `x.grp.nilpotent.stability-groups.08`.

The `order-lines` exercises and the other `fill-step` exercises were not read for computations.

**Typos.** A search for doubled words in the eight lessons found none. No other typo was noticed in passing.

**Outside `nilpotent.g`: the finite quotients in exercise 05.12.** The last remark of `x.grp.nilpotent.normaliser-condition.12` makes two claims about the finite quotients of $D_\infty$:

- the quotients $D_{2^k}$ satisfy both properties;
- $D_3 = S_3$ fails both, through the images of $\langle s \rangle$ and $\langle r^3, s \rangle$.

A standalone snippet checked $D_n$ for $n = 3, 4, 8, 16$. It gives:

- for $n = 3$: $N(\langle s \rangle) = \langle s \rangle$, and the image of $M$ is maximal and not normal;
- for $n = 4, 8, 16$: every maximal subgroup is normal, and every proper subgroup is properly contained in its normaliser.

This agrees with the remark. It is not in `nilpotent.g` and is not counted.

## Conventions used

- **Commutators.** All eight lessons define $[x, y] = x^{-1} y^{-1} x y$, $x^y = y^{-1} x y$ and left-normed $[x, y, z] = [[x, y], z]$. This was read in each lesson's conventions paragraph. For groups not given by permutations it is GAP's `Comm(x, y)` and `x^y`.
- **Composition.** The lessons compose permutations right to left. The code writes the lesson's product as `LP(x, y, ...) = Product(Reversed([x, y, ...]))`, so the lesson's $xy$ is GAP's `y*x`.
  - For permutations the lesson's commutator is `LComm(x, y) = LP(x^-1, y^-1, x, y)`, and its conjugate $x^y$ is `LX(x, y) = LP(y^-1, x, y)`.
  - The lines labelled `conventions (C1)-(C4)` and `(C1)-(C6)` test the lessons' commutator rules on all pairs and triples of $S_4$ with this product.
  - Subgroup-level objects (commutator subgroups, the two central series, centres) do not depend on the order of composition.
- **Groups with GAP's own product.** Matrices (the Heisenberg groups $H(p)$, $U_n(\mathbb{F}_q)$, $SL(2,3)$), finitely presented groups and SmallGroups use GAP's own product.
- **Dihedral groups.** $D_n$ has order $2n$. It is built as permutations of $n$ points, with $r = (1\,2\,\dots\,n)$ and $s$ a reflection, so that $r$ and $s$ are the lesson's elements.
- **Lesson 08.** Lesson 08 writes inner automorphisms as $c_g(x) = g x g^{-1}$. Stability groups are computed by filtering `AutomorphismGroup` of a permutation copy of the group.
- **Generalised Heisenberg groups (lesson 07).** They are built as the right regular permutation group of the set $A \times W$ with the lesson's product, so that GAP's product is the group product.

## Computations dropped or limited

- **Order 128 and order 2401** were not swept. In lesson 03, exercise 14 for $p = 7$ needs the groups of order $7^4$; it was not done.
- **Lesson 02:** the theorem sweeps (`central-quotient-criterion`, `normal-meets-centre`, `closure-properties`, `nilpotent-implies-solvable`) cover the groups of order at most 63 (319 groups). A version up to 64 took about 90 seconds of CPU time and was cut so that the full run fits the time limit.
- **Lesson 04:**
  - The sweep of exercise 9 (a), (b) is limited to groups of order at most 16. A version up to 32 did not finish in reasonable time and was dropped.
  - The sweep of exercise 15 covers orders up to 32 (it went up to 64 in a slower version).
- **Lesson 05:**
  - The sweep of exercise 3 (c) covers nilpotent groups of order at most 32.
  - In exercise 10, order 64 is left out of the bound-and-self-centralising sweep. In its place one line counts the groups of order 64 with no abelian normal subgroup of order at least 8; GAP finds none.
- **Lesson 06:** the main sweep covers orders 2 to 100 except 64 (780 groups). The coprime-commute test inside it covers orders up to 63.
- **Lesson 08:** the stability-group sweep covers the groups of order at most 32 with $\lvert \mathrm{Aut}(G) \rvert \le 400$ (126 groups). Without the cap it took more than two minutes.
- **Wider ranges in earlier runs.** Before the cuts, other runs printed wider sweeps, all with 0 failures. These results are not part of the counts above, and the current file does not reproduce them. They were:
  - an earlier full run, which ran out of the 900-second limit in lesson 08 on the same shared machine:
    - the lesson 02 sweeps over the 586 groups of order at most 64;
    - the exercise 04.15 sweep up to order 64;
    - the lesson 06 sweep over all 1047 groups of order 2 to 100, with the coprime-commute test up to 64;
  - the separate runs of lessons 05 and 08:
    - exercise 05.3 (c) over 46480 pairs, with nilpotent groups up to order 64;
    - the lesson 05 abelian-normal sweep over 1273 subgroups, including order 64; the least order of a maximal abelian normal subgroup in a group of order 64 was 8;
    - the lesson 08 stability-group sweep over 137 groups, with $\lvert \mathrm{Aut} \rvert \le 2000$.
- **Infinite groups:** not checked. These are $D_\infty$, the Prüfer group, the locally dihedral $2$-group, infinite products, and the infinite cases of theorems stated "finite or not".

## Notes on the GAP code

These were bugs in the test code, found and fixed. None is a discrepancy in a lesson.

- **Hall–Witt sweep.** A first sweep of the Hall–Witt identity on permutations used GAP's `Product` instead of the lesson's product `LP`, and reported failures. With `LP` there are none.
- **`IsomorphismPermGroup(SL(2,3))`.** `Image(iso)` without a second argument returned a group of order 48, and the first version of the $SL(2,3)$ line in the pair of lesson 06 printed values for that group. The code now uses `Image(iso, H)`, which gives order 24 and the values the lesson states.
- **A clobbered helper.** In the first assembled file, lesson 03 assigned the name `CS`, which the helpers use for `CommutatorSubgroup`. Lesson 04 then failed. The variable was renamed.
- **SmallGroup families.** Elements from two calls of `SmallGroup` or of a presentation builder are never mixed.

## Scripts (`checks/*.py`)

The scripts were read only after the claims had been taken and checked. All eight scripts run with `python3` and exit with code 0. What was compared:

- **Conventions.** `central_series.py` was read for its conventions. It computes with the lessons' commutator $x^{-1}y^{-1}xy$ and right-to-left composition of permutations. The other seven scripts were not read for conventions; they were compared through their output only.
- **Literal values.** Literal assertions were found with grep and compared with the GAP output. None disagrees. Examples from `central_series.py`:
  - the upper and lower series of $D_4$, $S_3$, $Q_8$, $D_8$, $A_4$, $S_4$ and $D_6$;
  - the lower series sizes $128, 32, \dots$ of a dihedral group of order 128;
  - the series sizes $[1,4,16,16]$ and $[16,2,1,1]$ of $C_2 \times D_4$;
  - $\lvert SL(2,5) \rvert = 120$ and $\lvert GL(2,5) \rvert = 480$;
  - the dicyclic group of order 12.

  The other seven scripts were only spot-checked: a few of their asserted values were compared with the GAP lines here. None disagrees.
- **Coverage.** Every unit that a lesson marks `check=...,script` has an `ok` line in its script's output.
- **Not done:** a full reading of each script's logic against each sentence of its lesson.

## 01-central-series.md

Checked: 44 claims in 25 units. Not CAS-checkable: 8 units (3 definitions, 4 prove exercises, 1 true-false exercise on infinite products). Not examined: 16 units. No discrepancy found in 44 claims.

Units without a check (not CAS-checkable and not examined together): `grp.nilpotent.central-modulo-n`, `grp.nilpotent.central-series-definition`, `grp.nilpotent.upper-central-series`, `grp.nilpotent.lower-central-series`, `grp.nilpotent.series-terms-characteristic`, `grp.nilpotent.series-of-products`, `grp.nilpotent.central-modulo-n.proof-compare-cosets`, `grp.nilpotent.central-series-definition.proof-conjugate-by-commutators`, `grp.nilpotent.upper-central-series.proof-preimage-of-a-centre`, `grp.nilpotent.lower-central-series.proof-commutators-with-a-normal-subgroup`, `grp.nilpotent.central-series.proof-squeeze-any-central-series`, `grp.nilpotent.lower-centralises-upper.proof-induct-through-the-centre`, `grp.nilpotent.central-series.proof-pair-the-two-series`, `grp.nilpotent.series-terms-characteristic.proof-defined-by-words-and-by-centres`, `grp.nilpotent.series-of-products.proof-componentwise-commutators`, `grp.nilpotent.grun-lemma.proof-commutator-map-is-a-homomorphism`, `grp.nilpotent.grun-lemma.proof-centralise-the-derived-subgroup`, `x.grp.nilpotent.central-series.05`, `x.grp.nilpotent.central-series.06`, `x.grp.nilpotent.central-series.08`, `x.grp.nilpotent.central-series.09`, `x.grp.nilpotent.central-series.11`, `x.grp.nilpotent.central-series.15`, `x.grp.nilpotent.central-series.16`

| Unit | Claim (label printed) | GAP | Verdict |
|---|---|---|---|
| (conventions) | `conventions (C1)-(C4) on S4 (lesson product)` | `true true` | agrees |
| grp.nilpotent.pair-d4-and-s3 | `D4` | `Z sizes [ 1, 2, 8, 8 ] Z1=<r^2>? true gamma sizes [ 8, 2, 1, 1 ] gamma2=<r^2>? true [r,s]=r^2? true` | agrees |
| grp.nilpotent.pair-d4-and-s3 | `S3` | `Z sizes [ 1, 1, 1, 1 ] gamma sizes [ 6, 3, 3, 3 ] [(123),(12)] = (1,2,3) (12)(123)(12)^-1 = (1,3,2)` | agrees |
| grp.nilpotent.eg-series-of-small-p-groups | `Q8` | `Z sizes [ 1, 2, 8, 8 ] gamma sizes [ 8, 2, 1 ] Z1=gamma2? true` | agrees |
| grp.nilpotent.eg-series-of-small-p-groups | `D8(16)` | `Z sizes [ 1, 2, 4, 16, 16 ] Z1=<r^4> true Z2=<r^2> true gamma sizes [ 16, 4, 2, 1 ] gamma2=<r^2> true gamma3=<r^4> true [r^k,r^j s]=r^-2k all j,k: true [r^-1,s]=r^2: true [r^j s, r]=r^2 all j: true` | agrees |
| grp.nilpotent.eg-series-of-small-p-groups | `H(2)` | `order 8 product and commutator formula true Z sizes [ 1, 2, 8, 8 ] gamma sizes [ 8, 2, 1 ] Z1=gamma2 true` | agrees |
| grp.nilpotent.eg-series-of-small-p-groups | `H(3)` | `order 27 product and commutator formula true Z sizes [ 1, 3, 27, 27 ] gamma sizes [ 27, 3, 1 ] Z1=gamma2 true` | agrees |
| grp.nilpotent.eg-series-of-small-p-groups | `H(5)` | `order 125 product and commutator formula true Z sizes [ 1, 5, 125, 125 ] gamma sizes [ 125, 5, 1 ] Z1=gamma2 true` | agrees |
| grp.nilpotent.eg-series-of-small-p-groups | `H(7)` | `order 343 product and commutator formula true Z sizes [ 1, 7, 343, 343 ] gamma sizes [ 343, 7, 1 ] Z1=gamma2 true` | agrees |
| grp.nilpotent.eg-where-the-series-stall | `A4` | `Z sizes [ 1, 1, 1, 1 ] gamma [ 12, 4, 4, 4 ] gamma2=V4 true [(12)(34),(123)]=(1,4)(2,3)` | agrees |
| grp.nilpotent.eg-where-the-series-stall | `S4` | `Z sizes [ 1, 1, 1, 1 ] gamma [ 24, 12, 12, 12 ] gamma2=A4 true` | agrees |
| grp.nilpotent.eg-where-the-series-stall | `D6` | `Z sizes [ 1, 2, 2, 2 ] Z1=<r^3> true gamma [ 12, 3, 3, 3 ] gamma2=<r^2> true [r,s]=r^-2 true [r^2,s]=r^2 true D6/<r^3> S3` | agrees |
| grp.nilpotent.eg-abelian-factors-not-central | `[A3,S3]=A3 true [V4,A4]=V4 true chains central` | `falsefalse` | agrees |
| grp.nilpotent.eg-image-of-the-upper-series | `D4/<r^2>` | `C2 x C2 abelian true` | agrees |
| grp.nilpotent.eg-series-that-never-stop | `D_{2^k} k=1..5` | `Z_i sizes [ [ 1, 4, 4 ], [ 1, 2, 8, 8 ], [ 1, 2, 4, 16, 16 ], [ 1, 2, 4, 8, 32, 32 ], [ 1, 2, 4, 8, 16, 64, 64 ] ]` | agrees |
| grp.nilpotent.false-upper-equals-lower | `C2xD4` | `Z sizes [ 1, 4, 16, 16 ] gamma [ 16, 2, 1 ]` | agrees |
| grp.nilpotent.false-upper-equals-lower | `nilpotent groups of order <=16 with Z_i <> gamma_{c+1-i}` | `[ [ 16, 3 ], [ 16, 4 ], [ 16, 6 ], [ 16, 11 ], [ 16, 12 ], [ 16, 13 ] ] C2xD4 = [ 16, 11 ]` | agrees |
| grp.nilpotent.false-upper-series-reaches-1-or-g | `D6` | `Z sizes [ 1, 2, 2, 2 ] D6 ~ C2xS3: true C3:C4 (12,1) Z sizes [ 1, 2, 2, 2 ]` | agrees |
| grp.nilpotent.false-upper-series-reaches-1-or-g | `groups of order <=12 whose upper series ends strictly between` | `[ [ 12, 1 ], [ 12, 4 ] ]` | agrees |
| grp.nilpotent.false-lower-series-reaches-g-or-1 | `groups of order <=6 whose lower series ends strictly between` | `[ [ 6, 1 ] ] S3 gamma [ 6, 3, 3 ]` | agrees |
| grp.nilpotent.false-perfect-has-trivial-centre | `SL(2,5)` | `order 120 perfect true \|Z\| 2 \|GL(2,5)\| 480 [d,t_b]=t_2b true [d^-1,u_b]=u_2b true centraliser of t1,u1 in GL2 = scalars: 4` | agrees |
| grp.nilpotent.false-perfect-has-trivial-centre | `perfect groups of order 2..119 with non-trivial centre` | `[  ]` | agrees |
| grp.nilpotent.false-centre-is-fully-invariant | `phi is hom` | `true Z(C2xS3)=C2x1 true phi(Z) in Z? false image 2` | agrees |
| grp.nilpotent.false-grun-without-perfect | `D4 Z sizes [ 1, 2, 8 ] kernel of g->[r,g] = <r>` | `true` | agrees |
| x.grp.nilpotent.central-series.01 | `b^-1 a b = a^-1` | `true b^-1=(2,3)(4,7,6,5) \|G\|=12 Z_i [ [ () ], [ (), (4,6)(5,7) ], [ (), (4,6)(5,7) ], [ (), (4,6)(5,7) ], [ (), (4,6)(5,7) ] ] gamma [ 12, 3, 3, 3 ] gamma2=<a> true [a,b]=a true b^2=(4,6)(5,7) id [ 12, 1 ]` | agrees |
| x.grp.nilpotent.central-series.02 | `(whole line)` | `(a) false (b) true (c) false (d) false (e) true (f) false` | agrees |
| x.grp.nilpotent.central-series.03 | `(d) S3` | `\|Z\|=1 \|S3'\|=3` | agrees |
| x.grp.nilpotent.central-series.04 | `(a) S3/A3 works` | `true (b) groups of order <=8 with N<=Z(G) and strict: [ [ 8, 3 ], [ 8, 4 ] ] D4=[ 8, 3 ]` | agrees |
| x.grp.nilpotent.central-series.07 | `groups of order <=8 with Z2 non-abelian` | `[ [ 8, 3 ], [ 8, 4 ] ] D8: Z2/Z1 cyclic true Z2(D8) abelian true` | agrees |
| x.grp.nilpotent.central-series.10 | `(a) D8 Z2/Z1 order 2 (c) nilpotent groups of class>=2, order<=100` | `399 with G/Z_{c-1} cyclic: 0; C2 class 1 cyclic ok` | agrees |
| x.grp.nilpotent.central-series.12 | `n=1..40` | `n where the stated series fail: [  ]` | agrees |
| x.grp.nilpotent.central-series.12 | `(spot) D12` | `Z sizes [ 1, 2, 4, 4, 4 ] gamma sizes [ 24, 6, 3, 3, 3 ] D16 Z sizes [ 1, 2, 4, 8, 32, 32 ]` | agrees |
| x.grp.nilpotent.central-series.13 | `SL(2,3)` | `\|G/G'\|=3 \|Z\|=2 Z sizes [ 1, 2, 2, 2 ]` | agrees |
| x.grp.nilpotent.central-series.13 | `(d) groups of order <=100 with gcd(\|G/G'\|,\|Z\|)=1` | `78 with Z2<>Z1: 0` | agrees |
| x.grp.nilpotent.central-series.14 | `groups of order <=24 with 1<Z1<Z2=Z3<>G` | `[ [ [ 24, 4 ], "C3 : Q8" ], [ [ 24, 6 ], "D24" ], [ [ 24, 8 ], "(C6 x C2) : C2" ] ]` | agrees |
| x.grp.nilpotent.central-series.14 | `D12 true [ 24, 6 ] Dic6 (24,4) C3 ` | `Q8 D12: Z1=<r^6> true Z2=<r^3> true` | agrees |
| x.grp.nilpotent.central-series.14 | `(whole line)` | `C3:D4 order 24 id [ 24, 8 ] Ex14 property true` | agrees |
| x.grp.nilpotent.central-series.17 | `(whole line)` | `(a) S3 false D4 true Q8 true D8 true C2xD4 false D4xD4 true \|Z1(D4xD4)\| 4` | agrees |
| x.grp.nilpotent.central-series.17 | `(c) D4xD8` | `false \|Z1\| 4 \|gamma3\| 2` | agrees |
| x.grp.nilpotent.central-series.17 | `order p^3 non-abelian, p=2,3,5,7` | `[ [ true, true ], [ true, true ], [ true, true ], [ true, true ] ] D_{2^a} a=1..5: [ true, true, true, true, true ]` | agrees |
| x.grp.nilpotent.central-series.17 | `(b) claim swept over order <=64, failures` | `[  ]` | agrees |
| grp.nilpotent.central-series | `(2) Z_c=G iff gamma_{c+1}=1, 1048 groups of order <=100` | `failures 0` | agrees |
| grp.nilpotent.lower-centralises-upper | `[gamma_i,Z_i]=1 and [gamma_i,Z_j]<=Z_{j-i}` | `failures 0 0` | agrees |
| grp.nilpotent.grun-lemma | `perfect => Z2=Z1` | `failures 0 (SL(2,5): true)` | agrees |

### Discrepancies

None found.

## 02-nilpotent-groups.md

Checked: 39 claims in 26 units. Not CAS-checkable: 5 units (1 definition, 3 prove exercises, 1 general example). Not examined: 14 units. No discrepancy found in 39 claims.

Units without a check (not CAS-checkable and not examined together): `grp.nilpotent.nilpotent-group`, `grp.nilpotent.class-via-inner-automorphisms`, `grp.nilpotent.closure-properties.proof-lower-series-is-functorial`, `grp.nilpotent.closure-properties.proof-intersect-and-push-a-central-series`, `grp.nilpotent.central-quotient-criterion.proof-pull-back-a-central-series`, `grp.nilpotent.central-quotient-criterion.proof-push-the-lower-series-into-n`, `grp.nilpotent.normal-meets-centre.proof-commute-down-with-g`, `grp.nilpotent.normal-meets-centre.proof-first-upper-term-meeting-n`, `grp.nilpotent.nilpotent-implies-solvable.proof-central-factors-are-abelian`, `grp.nilpotent.nilpotent-implies-solvable.proof-compare-derived-and-lower-series`, `grp.nilpotent.class-via-inner-automorphisms.proof-through-the-central-quotient`, `grp.nilpotent.class-via-inner-automorphisms.proof-compose-conjugations`, `grp.nilpotent.eg-abelian-is-class-one`, `x.grp.nilpotent.nilpotent-groups.03`, `x.grp.nilpotent.nilpotent-groups.09`, `x.grp.nilpotent.nilpotent-groups.10`, `x.grp.nilpotent.nilpotent-groups.11`, `x.grp.nilpotent.nilpotent-groups.12`, `x.grp.nilpotent.nilpotent-groups.14`

| Unit | Claim (label printed) | GAP | Verdict |
|---|---|---|---|
| grp.nilpotent.pair-q8-and-s3 | `Q8` | `Z sizes [ 1, 2, 8, 8 ] gamma [ 8, 2, 1 ] Q8/Z C2 x C2 S3: Z [ 1, 1, 1, 1 ] gamma [ 6, 3, 3, 3 ] [(12),(123)]=(1,3,2) [(123),(12)]=(1,2,3)` | agrees |
| grp.nilpotent.eg-groups-of-order-8-and-16 | `(whole line)` | `D4 class 2 Z(D4) true D8 class 3` | agrees |
| grp.nilpotent.eg-groups-of-order-8-and-16 | `D8 [r^a,g] = r^-2a or e` | `true [y,r]=r^2 for y outside <r>: true` | agrees |
| grp.nilpotent.eg-groups-of-order-8-and-16 | `SD16` | `order 16 \|a\|=8 conj formula true [y,a]=a^(1-u) true Z sizes [ 1, 2, 4, 16 ] gamma [ 16, 4, 2, 1 ] Z1=<a^4> true gamma2=<a^2> true class 3` | agrees |
| grp.nilpotent.eg-groups-of-order-8-and-16 | `Q16` | `order 16 \|a\|=8 conj formula true [y,a]=a^(1-u) true Z sizes [ 1, 2, 4, 16 ] gamma [ 16, 4, 2, 1 ] Z1=<a^4> true gamma2=<a^2> true class 3` | agrees |
| grp.nilpotent.eg-groups-of-order-8-and-16 | `involutions D8, SD16, Q16` | `9 5 1 ids [ 16, 7 ][ 16, 8 ][ 16, 9 ]` | agrees |
| grp.nilpotent.eg-s3-a4-s4-three-ways | `derived series sizes [ [ 6, 3, 1 ], [ 12, 4, 1 ], [ 24, 12, ` | `4, 1 ] ] centres [ 1, 1, 1 ] gamma [ [ 6, 3, 3, 3 ], [ 12, 4, 4, 4 ], [ 24, 12, 12, 12 ] ] [(123),(12)(34)]=(1,4)(2,3) [(12)(34),(123)]=(1,4)(2,3) #Syl: S3 p=2 3 A4 p=3 4 S4 p=2 3 S4 p=3 4` | agrees |
| grp.nilpotent.eg-product-of-classes | `D4xQ8xC5` | `order 320 class 2 gamma sizes [ 320, 4, 1 ]` | agrees |
| grp.nilpotent.eg-direct-sum-of-dihedral-2-groups | `iterated [r,s,...,s] = r^((-2)^j)` | `true classes of D_{2^k}, k=1..6: [ 1, 2, 3, 4, 5, 6 ] derived lengths [ 1, 2, 2, 2, 2, 2 ]` | agrees |
| grp.nilpotent.false-extension-closed | `(whole line)` | `S3 nilpotent false A3, S3/A3 abelian truetrue` | agrees |
| grp.nilpotent.false-solvable-implies-nilpotent | `non-nilpotent groups of order <=6` | `[ [ 6, 1 ] ] S3 solvable true` | agrees |
| grp.nilpotent.false-proper-subgroups-nilpotent | `(whole line)` | `S3 subgroup orders [ 1, 2, 3, 6 ] normal subgroup orders [ 6, 3, 1 ]` | agrees |
| grp.nilpotent.false-normal-meets-centre-converse | `SL(2,3)` | `order 24 \|Z\| 2 -I central true normal subgroup orders [ 1, 2, 8, 24 ] all non-trivial contain -I true Q ~ Q8 true Q = elements of order 1,2,4 true Z(G/Z) 1 gamma [ 24, 8, 8, 8 ] gamma2=gamma3=Q true` | agrees |
| grp.nilpotent.false-normal-meets-centre-converse | `/ x.grp.nilpotent.nilpotent-groups.16 non-nilpotent groups o` | `f order <=24 with every normal subgroup meeting Z: [ [ 24, 3 ] ] SL(2,3) = [ 24, 3 ]` | agrees |
| grp.nilpotent.false-class-equals-derived-length | `D8` | `class 3 derived length 2; non-trivial groups of order <=100 with class <=2 and derived length <> class: [  ]` | agrees |
| grp.nilpotent.false-generated-by-nilpotent-subgroups | `(whole line)` | `S3 = <(12),(123)> true` | agrees |
| grp.nilpotent.false-every-subgroup-meets-centre | `D4` | `<s> meet Z = Group( () ) [s,r]=true r^2 in <s>? false` | agrees |
| x.grp.nilpotent.nilpotent-groups.01 | `(whole line)` | `(a) 1 (b) 2 (c) 2 (d) not nilpotent (e) 3 (f) not nilpotent <r^2,s> in D6 ~ S3` | agrees |
| x.grp.nilpotent.nilpotent-groups.02 | `(whole line)` | `(a) C2xD8 class 3 sub 3 quotient 3; C3xD8 3 3` | agrees |
| x.grp.nilpotent.nilpotent-groups.02 | `(whole line)` | `(b) D8 max class of proper subgroups 2 of proper quotients by non-trivial N 2` | agrees |
| x.grp.nilpotent.nilpotent-groups.02 | `(c) normal N <> D8 with abelian quotient` | `4 equal to <r^2>,<r>,<r^2,s>,<r^2,rs>: true` | agrees |
| x.grp.nilpotent.nilpotent-groups.04 | `(a) C2xD8 vs D8` | `3 3 (b) finite shadow D4^3 class 2` | agrees |
| x.grp.nilpotent.nilpotent-groups.04 | `(d) class-2 groups of order <=100 with non-abelian G'` | `[  ]` | agrees |
| x.grp.nilpotent.nilpotent-groups.05 | `(d) S3 sign kernel = A3, Z(S3) trivial` | `1 kernel of sign = A3: true` | agrees |
| x.grp.nilpotent.nilpotent-groups.06 | `non-nilpotent groups of order <=12 with \|Z\|` | `[ [ [ 6, 1 ], "S3", 1 ], [ [ 10, 1 ], "D10", 1 ], [ [ 12, 1 ], "C3 : C4", 2 ], [ [ 12, 3 ], "A4", 1 ], [ [ 12, 4 ], "D12", 2 ] ] Dic3 id [ 12, 1 ] Dic3 proper subgroups all cyclic true Dic3/Z S3 Z(Dic3)=<a^3> true` | agrees |
| x.grp.nilpotent.nilpotent-groups.07 | `(a) groups of order 16 with G/Z ~ D4` | `[ [ [ 16, 7 ], "D16", 3 ], [ [ 16, 8 ], "QD16", 3 ], [ [ 16, 9 ], "Q16", 3 ] ] D8, SD16, Q16 ids [ 16, 7 ][ 16, 8 ][ 16, 9 ]` | agrees |
| x.grp.nilpotent.nilpotent-groups.07 | `(b) groups of order <=100 with G/Z(G) non-trivial cyclic` | `0` | agrees |
| x.grp.nilpotent.nilpotent-groups.07 | `(c) groups of order 8k<=96 with G/Z ~ Q8` | `[  ]` | agrees |
| x.grp.nilpotent.nilpotent-groups.07 | `(c) remark` | `groups of order 16k<=96 with G/Z ~ Q16: [  ] V4 capable (D4/Z) [ 4, 2 ]` | agrees |
| x.grp.nilpotent.nilpotent-groups.08 | `nilpotent groups of order <=200 with cyclic G/G' and G not cyclic` | `[  ] S3/S3' C2` | agrees |
| x.grp.nilpotent.nilpotent-groups.15 | `nilpotent groups of square-free order <=200 that are not cyclic` | `[  ]` | agrees |
| x.grp.nilpotent.nilpotent-groups.13 | `classes of D_n, n=1..8,12,16` | `[ 1, 1, "no", 2, "no", "no", "no", 3, "no", 4 ]` | agrees |
| x.grp.nilpotent.nilpotent-groups.13 | `classes of Dic_n, n=1..8,12,16` | `[ 1, 2, "no", 3, "no", "no", "no", 4, "no", 5 ] Dic orders [ 4, 8, 16 ] Dic1,2,4 ids [ "C4", "Q8", "Q16" ]` | agrees |
| x.grp.nilpotent.nilpotent-groups.13 | `classes of SD16, SD32, SD64` | `[ 3, 4, 5 ] orders [ 16, 32, 64 ]` | agrees |
| x.grp.nilpotent.nilpotent-groups.13 | `modular group of order 16 (u=5)` | `order 16 class 2 ; C12:C2 u=7: order 24 class 2` | agrees |
| x.grp.nilpotent.nilpotent-groups.13 | `(d) rule gamma_i = <a^((u-1)^(i-1))>, i=2..6, Dic_3..16, SD16..128, M16, C12:C2` | `true` | agrees |
| grp.nilpotent.central-quotient-criterion | `class(G/Z)=c-1, 319 groups of order <=63` | `failures 0; G nilpotent iff G/Z: failures 0` | agrees |
| grp.nilpotent.normal-meets-centre | `(whole line)` | `failures 0; grp.nilpotent.closure-properties (quotients) failures 0` | agrees |
| grp.nilpotent.nilpotent-implies-solvable | `G^(i) <= gamma_{i+1}` | `failures 0` | agrees |

### Discrepancies

None found.

## 03-p-groups-nilpotent.md

Checked: 48 claims in 23 units. Not CAS-checkable: 6 units (1 definition, 3 prove exercises, 1 false statement and 1 true-false exercise on infinite groups). Not examined: 16 units. No discrepancy found in 48 claims.

Units without a check (not CAS-checkable and not examined together): `grp.nilpotent.unitriangular-nilpotent`, `grp.nilpotent.maximal-class`, `grp.nilpotent.dihedral-nilpotent`, `grp.nilpotent.p-groups-nilpotent.proof-induct-on-order-through-the-centre`, `grp.nilpotent.p-groups-nilpotent.proof-upper-series-cannot-stall`, `grp.nilpotent.p-groups-nilpotent.proof-embed-in-unitriangular-matrices`, `grp.nilpotent.class-bound-for-p-groups.proof-top-factor-is-not-cyclic`, `grp.nilpotent.class-bound-for-p-groups.proof-abelianisation-is-not-cyclic`, `grp.nilpotent.unitriangular-nilpotent.proof-powers-of-the-strictly-upper-ideal`, `grp.nilpotent.unitriangular-nilpotent.proof-delete-a-corner-and-induct`, `grp.nilpotent.maximal-class-series.proof-count-both-series-then-induct`, `grp.nilpotent.dihedral-nilpotent.proof-commutators-with-the-cyclic-subgroup`, `grp.nilpotent.dihedral-nilpotent.proof-peel-off-the-centre`, `grp.nilpotent.chief-factors-central.proof-minimal-normal-meets-centre`, `grp.nilpotent.chief-factors-central.proof-commute-the-factor-down`, `grp.nilpotent.false-infinite-p-groups-nilpotent`, `x.grp.nilpotent.p-groups-nilpotent.04`, `x.grp.nilpotent.p-groups-nilpotent.07`, `x.grp.nilpotent.p-groups-nilpotent.08`, `x.grp.nilpotent.p-groups-nilpotent.11`, `x.grp.nilpotent.p-groups-nilpotent.12`, `x.grp.nilpotent.p-groups-nilpotent.16`

| Unit | Claim (label printed) | GAP | Verdict |
|---|---|---|---|
| grp.nilpotent.pair-d8-and-c2-x-d4 | `D8` | `Z [ 1, 2, 4, 16, 16 ] gamma [ 16, 4, 2, 1 ] [r,s]=r^-2 true; C2xD4: Z [ 1, 4, 16, 16 ] gamma [ 16, 2, 1 ] Z = C2 x <r^2> true` | agrees |
| grp.nilpotent.eg-two-groups-of-maximal-class | `SD16` | `[a,x]=a^(u-1) true x^2 1 gamma = <a^2>,<a^4>,1: [ true, true, 1 ] Z1,Z2 [ true, true ] [G:G'] 4` | agrees |
| grp.nilpotent.eg-two-groups-of-maximal-class | `Q16` | `[a,x]=a^(u-1) true x^2 2 gamma = <a^2>,<a^4>,1: [ true, true, 1 ] Z1,Z2 [ true, true ] [G:G'] 4` | agrees |
| grp.nilpotent.eg-two-groups-of-maximal-class | `D8 normal subgroups` | `7 orders [ 1, 2, 4, 8, 8, 8, 16 ] index-2: true index>=4 are gamma_2..4: true` | agrees |
| grp.nilpotent.eg-two-groups-of-maximal-class | `order 32` | `D16 4 SD32 4 Q32 4` | agrees |
| grp.nilpotent.eg-order-p-cubed | `p=2` | `classes [ 1, 1, 2, 2, 1 ] non-abelian: \|Z\| [ 2, 2 ] G'=Z [ true, true ]` | agrees |
| grp.nilpotent.eg-order-p-cubed | `p=3` | `classes [ 1, 1, 2, 2, 1 ] non-abelian: \|Z\| [ 3, 3 ] G'=Z [ true, true ]` | agrees |
| grp.nilpotent.eg-order-p-cubed | `p=5` | `classes [ 1, 1, 2, 2, 1 ] non-abelian: \|Z\| [ 5, 5 ] G'=Z [ true, true ]` | agrees |
| grp.nilpotent.eg-order-p-cubed | `p=7` | `classes [ 1, 1, 2, 2, 1 ] non-abelian: \|Z\| [ 7, 7 ] G'=Z [ true, true ]` | agrees |
| grp.nilpotent.eg-order-p-cubed | `p=3` | `exponent of U3(Fp) 3 affine x->(1+kp)x+b: order 27 C9 : C3 exponent 9 non-abelian true ids U3,Aff [ 27, 3 ][ 27, 4 ]` | agrees |
| grp.nilpotent.eg-order-p-cubed | `p=5` | `exponent of U3(Fp) 5 affine x->(1+kp)x+b: order 125 C25 : C5 exponent 25 non-abelian true ids U3,Aff [ 125, 3 ][ 125, 4 ]` | agrees |
| grp.nilpotent.eg-order-p-cubed | `p=7` | `exponent of U3(Fp) 7 affine x->(1+kp)x+b: order 343 C49 : C7 exponent 49 non-abelian true ids U3,Aff [ 343, 3 ][ 343, 4 ]` | agrees |
| grp.nilpotent.eg-order-sixteen-by-class | `classes` | `[ 1, 1, 2, 2, 1, 2, 3, 3, 3, 1, 2, 2, 2, 1 ] counts 1,2,3: [ 5, 6, 3 ]` | agrees |
| grp.nilpotent.eg-order-sixteen-by-class | `class 3 <=> \|Z\|=2 <=> \|G'\|=4` | `true class 2 => \|Z\|=4, \|G'\|=2: true class-3 ids [ [ 16, 7 ], [ 16, 8 ], [ 16, 9 ] ]` | agrees |
| grp.nilpotent.eg-order-sixteen-by-class | `named class-2 groups (order, class, \|Z\|, \|G'\|, id)` | `[ [ 16, 2, 4, 2, [ 16, 11 ] ], [ 16, 2, 4, 2, [ 16, 12 ] ], [ 16, 2, 4, 2, [ 16, 6 ] ], [ 16, 2, 4, 2, [ 16, 4 ] ], [ 16, 2, 4, 2, [ 16, 3 ] ], [ 16, 2, 4, 2, [ 16, 13 ] ] ]` | agrees |
| grp.nilpotent.eg-unitriangular-small | `p=2` | `U3 order 8 gamma2=U(2)=Z true class 2; U4 order 64 gamma sizes [ 64, 8, 2, 1 ] gamma_k = U(k): [ true, true ] Z_k = U(4-k): [ true, true ] Z sizes [ 1, 2, 8, 64 ] class 3` | agrees |
| grp.nilpotent.eg-unitriangular-small | `p=3` | `U3 order 27 gamma2=U(2)=Z true class 2; U4 order 729 gamma sizes [ 729, 27, 3, 1 ] gamma_k = U(k): [ true, true ] Z_k = U(4-k): [ true, true ] Z sizes [ 1, 3, 27, 729 ] class 3` | agrees |
| grp.nilpotent.false-non-abelian-p-group-has-maximal-class | `C2xD4` | `\|Z\| 4 class 2` | agrees |
| grp.nilpotent.false-upper-terms-have-order-p-to-the-i | `(whole line)` | `Q8 Z sizes [ 1, 2, 8 ] C3xC3 \|Z1\| 9` | agrees |
| grp.nilpotent.false-prime-power-element-orders | `(whole line)` | `S3 orders [ 1, 2, 3 ] nilpotent false; A5 orders [ 1, 2, 3, 5 ] nilpotent false` | agrees |
| grp.nilpotent.false-all-dihedral-nilpotent | `(whole line)` | `D3 \|Z\| 1 D6 Z [ 1, 2, 2, 2 ] gamma [ 12, 3, 3 ] gamma2=<r^2> true` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.01 | `(a) order 8 [SD, \|Z\|, Z sizes, class]` | `[ [ "C8", 8, [ 1, 8 ], 1 ], [ "C4 x C2", 8, [ 1, 8 ], 1 ], [ "D8", 2, [ 1, 2, 8 ], 2 ], [ "Q8", 2, [ 1, 2, 8 ], 2 ], [ "C2 x C2 x C2", 8, [ 1, 8 ], 1 ] ]` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.01 | `(b) p=3,5,7 class counts [class1, class2]` | `[ [ 3, 2 ], [ 3, 2 ], [ 3, 2 ] ]` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.02 | `(\|Z\|, \|G'\|, class)` | `M16 [ 4, 2, 2 ] C4:C4 [ 4, 2, 2 ] Q8xC2 [ 4, 2, 2 ] SD16 [ 2, 4, 3 ] Q16 [ 2, 4, 3 ] matrices [ 4, 2, 2 ] \|matrix group\| 16; M16: s^-1 r s = r^5 (maps composed right to left): true Z(M16)=<r^2> true SD16a is SD16: true C4:C4 Z = <a^2,b^2> true [X,Z] = -I true` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.03 | `(a) max class order 32` | `4 (b) classes of groups of order 32 with \|Z\|=2: [ [ 2, 2 ], [ 3, 5 ], [ 4, 3 ] ]` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.03 | `(b) E = <X(x)I, Z(x)I, I(x)X, I(x)Z>` | `order 32 \|Z\| 2 class 2 E' = {+-I} 2 id [ 32, 49 ] ~ D4oD4 (32,49): true` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.05 | `order-64 group` | `order 64 \|Z\| 8 class 2 ; D8 index of Z 8 class 3` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.05 | `sweep over p-groups of order 8..243 (not 128)` | `failures [  ]` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.06 | `C2xS3` | `\|Z\| 2 nilpotent false` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.09 | `U3(F2)` | `D8 pairs 8 given x,y ok true x^2 = 1+e13 true elements of order 8: 0 involutions 5 Q8 subgroup false` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.10 | `(a) #classes of non-abelian p^3, p=2,3,5,7` | `[ [ 5, 5 ], [ 11, 11 ], [ 29, 29 ], [ 55, 55 ] ] formula [ 5, 11, 29, 55 ]` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.10 | `(b) #classes of maximal-class p^4, p=2,3,5` | `[ [ 7, 7, 7 ], [ 17, 17, 17, 17 ], [ 49, 49, 49, 49 ] ] formula [ 7, 17, 49 ]` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.13 | `(b) Sylow p of S_{p^2}, p=2` | `order 8 = p^(p+1) true class 2` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.13 | `(b) Sylow p of S_{p^2}, p=3` | `order 81 = p^(p+1) true class 3` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.13 | `(b) Sylow p of S_{p^2}, p=5` | `order 15625 = p^(p+1) true class 5` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.13 | `(c) largest class with an abelian subgroup of index p` | `p=2, n=2..6: [ 1, 2, 3, 4, 5 ] p=3, n=2..5: [ 1, 2, 3, 4 ] p=5, n=2..4: [ 1, 2, 3 ]` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.13 | `(c) G_k (p=3), k=1..5` | `orders [ 9, 27, 81, 243, 729 ] classes [ 1, 2, 3, 4, 5 ]` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.13 | `(c) P/gamma_n(P), p=3, n=2..p+1` | `orders [ 9, 27, 81 ] classes [ 1, 2, 3 ] has abelian max subgroup [ true, true, true ]` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.13 | `(c) P/gamma_n(P), p=5, n=2..p+1` | `orders [ 25, 125, 625, 3125, 15625 ] classes [ 1, 2, 3, 4, 5 ] has abelian max subgroup [ true, true, true, true, true ]` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.14 | `groups of order p^4 with \|Z\|=p, classes, p=2,3,5 (2401 not in library)` | `[ [ [ 3, 3 ] ], [ [ 3, 4 ] ], [ [ 3, 4 ] ] ]` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.15 | `U_3(F_2)` | `Z_k = U^(n-k), k=0..n-1: [ true, true, true ] gamma_k = U^(k): [ true, true, true ] class 2` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.15 | `U_4(F_2)` | `Z_k = U^(n-k), k=0..n-1: [ true, true, true, true ] gamma_k = U^(k): [ true, true, true, true ] class 3` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.15 | `U_4(F_3)` | `Z_k = U^(n-k), k=0..n-1: [ true, true, true, true ] gamma_k = U^(k): [ true, true, true, true ] class 3` | agrees |
| x.grp.nilpotent.p-groups-nilpotent.15 | `U_5(F_2)` | `Z_k = U^(n-k), k=0..n-1: [ true, true, true, true, true ] gamma_k = U^(k): [ true, true, true, true, true ] class 4` | agrees |
| grp.nilpotent.p-groups-nilpotent | `\|Z_i\| >= p^i and strict increase, 439 p-groups of orders 4..243 (not 128)` | `failures 0` | agrees |
| grp.nilpotent.class-bound-for-p-groups | `[G:Z_{c-1}] >= p^2 and c <= n-1` | `failures 0` | agrees |
| grp.nilpotent.maximal-class-series | `statements 1-4 on 25 groups of maximal class` | `failures 0` | agrees |
| grp.nilpotent.chief-factors-central | `nilpotent <=> chief series central, factors prime, 1048 groups of order <=100` | `failures 0` | agrees |

### Discrepancies

None found.

## 04-commutator-calculus.md

Checked: 50 claims in 30 units. Not CAS-checkable: 4 units (4 prove exercises). Not examined: 15 units. No discrepancy found in 50 claims.

Units without a check (not CAS-checkable and not examined together): `grp.nilpotent.commutator-subgroup-basics`, `grp.nilpotent.commutator-of-normal-products`, `grp.nilpotent.lower-factors-from-generators`, `grp.nilpotent.commutator-subgroup-basics.proof-generators-go-to-generators`, `grp.nilpotent.commutator-of-normal-products.proof-expand-the-commutator`, `grp.nilpotent.commutator-of-normal-products.proof-centralise-in-the-quotient`, `grp.nilpotent.hall-witt.proof-three-words-that-telescope`, `grp.nilpotent.three-subgroups-lemma.proof-hall-witt-modulo-n`, `grp.nilpotent.three-subgroups-lemma.proof-conjugate-in-two-orders`, `grp.nilpotent.commutators-of-series-terms.proof-induct-with-three-subgroups`, `grp.nilpotent.commutators-of-series-terms.proof-commutator-map-constant-on-classes`, `grp.nilpotent.lower-against-upper.proof-induct-with-three-subgroups`, `grp.nilpotent.derived-length-bound.proof-square-the-index`, `grp.nilpotent.lower-factors-from-generators.proof-commutators-are-bilinear-modulo-the-next-term`, `x.grp.nilpotent.commutator-calculus.02`, `x.grp.nilpotent.commutator-calculus.05`, `x.grp.nilpotent.commutator-calculus.08`, `x.grp.nilpotent.commutator-calculus.10`, `x.grp.nilpotent.commutator-calculus.18`

| Unit | Claim (label printed) | GAP | Verdict |
|---|---|---|---|
| (conventions) | `conventions (C1)-(C6) on S4, lesson product` | `true true` | agrees |
| grp.nilpotent.pair-d8-and-unitriangular-five | `D8` | `[r^k,s]=r^-2k true gamma sizes [ 16, 4, 2, 1, 1 ] [g1,g2]=g3 true [g1,g3] 1 [g2,g2] 1 [g2,g3] 1` | agrees |
| grp.nilpotent.pair-d8-and-unitriangular-five | `U5(F2)` | `order 1024 gamma sizes [ 1024, 64, 8, 2, 1, 1 ] gamma_k = depth>=k: [ true, true, true, true, true ] [1+e13,1+e35] = 1+e15 true [g2,g2]=g4 true [g1,g2]=g3 true [g1,g3]=g4 true [g2,g3] 1` | agrees |
| grp.nilpotent.pair-d8-and-unitriangular-five | `D16` | `gamma sizes [ 32, 8, 4, 2, 1 ] gamma2 cyclic true \|[g2,g2]\| 1 \|gamma4\| 2` | agrees |
| grp.nilpotent.hall-witt | `all triples of S4 (lesson product) true; all triples of D8, ` | `H(3), SL(2,3) (GAP product, ^ is y^-1 x y) true` | agrees |
| grp.nilpotent.eg-hall-witt-in-s4 | `[x,y]=(1,2,3) [x,y^-1,z]=(1,3,4) factors [ (1,4,3), (1,2,4),` | `(1,3,2) ] product () [y,z]=(1,3,4) [y,z,x]=(1,4,2) [z,x]=(1,4,2) [z,x,y]=(1,2,3)` | agrees |
| grp.nilpotent.eg-hall-witt-in-s4 | `u,v,w = [ (1,4,2,3), (1,2,3,4), (1,3,4,2) ] u^-1v, v^-1w, w^-1u = factors` | `true unconjugated [ (1,3,4), (1,4,2), (1,2,3) ] product (1,3)(2,4) (13)(24)? true` | agrees |
| grp.nilpotent.eg-jacobi-in-class-three | `(*) on all 111 groups of order <=32 with gamma4=1` | `failures 0; D8 instance [r,s,s]=true [s,s,r]=() [s,r,s]=true` | agrees |
| grp.nilpotent.eg-second-term-of-unitriangular-five | `q=2` | `class 4 derived series sizes [ 1024, 64, 2, 1 ] U''=gamma4 true [1+te13,1+e35]=1+te15 true` | agrees |
| grp.nilpotent.eg-second-term-of-unitriangular-five | `q=3` | `class 4 derived series sizes [ 59049, 729, 3, 1 ] U''=gamma4 true [1+te13,1+e35]=1+te15 true` | agrees |
| grp.nilpotent.eg-second-term-of-unitriangular-five | `(whole line)` | `D16 derived length 2 class 4` | agrees |
| grp.nilpotent.eg-factors-of-unitriangular-four | `[x1,x2]=1+e13 true [x2,x3]=1+e24 true [x1,x3]=e true w=1+e14` | `true [y2,x1]=w^-1 true others e true [x1,x2,x3],[x2,x3,x1],[x3,x1,x2] = w, w^-1, e: [ true, true, true ] [1+a e12, 1+b e23] = 1+ab e13 (a,b in -3..3): true` | agrees |
| grp.nilpotent.false-commutators-form-a-subgroup | `S3` | `commutator set [ (), (1,2,3) ] [H,K]=A3 true [(13),(12)]=(1,3,2)` | agrees |
| grp.nilpotent.false-commutators-form-a-subgroup | `S4` | `commutator set [ (), (1,3)(2,4), (1,4)(2,3) ] [H,K]=V4 true` | agrees |
| grp.nilpotent.false-commutators-form-a-subgroup | `non-abelian groups of order <6` | `[  ]` | agrees |
| grp.nilpotent.false-commutator-of-product-without-normality | `HK [ (), (2,3), (1,4), (1,4)(2,3) ] \|HK\|=\|H\|\|K\| true [H,L]=[` | `(), (1,2)(3,4) ] [K,L]=<(124)> true \|[H,L][K,L]\| set 6 subgroup? false (123) in set? false [(23),(12)]=(1,2,3) [HK,L]=A4 true conj of (12)(34) by (14): (1,3)(2,4)` | agrees |
| grp.nilpotent.false-commutator-of-product-without-normality | `triples of subgroups of S3 with HK a subgroup and [HK,L] <> [H,L][K,L] (as sets)` | `0; [<(12)>,<(13)>] = A3 true` | agrees |
| grp.nilpotent.false-commutator-of-subgroups-associative | `[[T1,T1],S3] 1 [T1,[T1,S3]] 3 normal` | `[[S3,S3],A3] 1 [S3,[S3,A3]] 3 elements [[x,x],z]=() [x,[y,z]]=(1,3,2) [y,z]=(1,2,3)` | agrees |
| grp.nilpotent.false-three-subgroups-without-normality | `[(12),(14)(23)]=(1,2)(3,4) [(12)(34),(23)]=(1,4)(2,3) [H,K,L` | `]=N true [K,L,H] 1 [(23),(12)]=(1,2,3) [L,H]=<(123)> true [(123),(14)(23)]=(1,3)(2,4) [(132),(14)(23)]=(1,2)(3,4) [L,H,K]=V4 true N^(12) = <(13)(24)> true` | agrees |
| grp.nilpotent.false-three-subgroups-without-normality | `witness exists in S3, D4, Q8, D5, D6, A4` | `[ false, false, false, false, false, false ] S4: true` | agrees |
| grp.nilpotent.false-jacobi-without-conjugates | `S4` | `[x,x,z]=() [x,z,x]=(1,4,2) [z,x,x]=(1,3,2) product (1,3)(2,4); transpositions: (1,3)(2,4)` | agrees |
| grp.nilpotent.false-jacobi-without-conjugates | `S3 inverses dropped` | `[y,z]=(1,2,3) [y,z,x]=(1,2,3) [z,x]=(1,3,2) [z,x,y]=(1,3,2) 3rd factor (1,2,3) product (1,3,2)` | agrees |
| grp.nilpotent.false-jacobi-without-conjugates | `/ x.grp.nilpotent.commutator-calculus.11 groups of order <=2` | `4 where [x,y,z][y,z,x][z,x,y] <> e for some triple: [ [ 24, 3 ], [ 24, 12 ] ]; groups of order <=6 where the variant without inverses fails: [ [ 6, 1 ] ]` | agrees |
| grp.nilpotent.false-jacobi-without-conjugates | `gamma4 meet G'' in S4` | `4` | agrees |
| grp.nilpotent.false-series-commutator-equality | `S3` | `gamma4 3 [g2,g2] 1; D16: [g2,g2] 1 gamma4 2; D8 gamma4 1` | agrees |
| grp.nilpotent.false-derived-length-equals-log-class | `D16 gamma sizes [ 32, 8, 4, 2, 1 ] class 4 derived length 2;` | `D_{2^c} c=2..6 class/derived length [ [ 2, 2 ], [ 3, 2 ], [ 4, 2 ], [ 5, 2 ], [ 6, 2 ] ]` | agrees |
| x.grp.nilpotent.commutator-calculus.01 | `(a) factors [ (1,4,2), (1,3,4), (1,2,3) ] product () z^-1=(1` | `,4,3,2) [x,y]=(1,3,2) [y,z^-1]=(2,3,4) [z,x]=(1,2,4)` | agrees |
| x.grp.nilpotent.commutator-calculus.01 | `(b) for sample z` | `all three factors identity true` | agrees |
| x.grp.nilpotent.commutator-calculus.03 | `identity on all triples of S4 (lesson product)` | `true and of SL(2,3) (matrix product): true` | agrees |
| x.grp.nilpotent.commutator-calculus.04 | `(a) S3 [g2,g2] 1 gamma4 3 (c) [V4,<(12)>] = <(12)(34)> true ` | `normal in S4 false conj by (123): (1,3)(2,4)` | agrees |
| x.grp.nilpotent.commutator-calculus.04 | `(b) [Z2,G']=1 and (d) gamma4=1 => G' abelian, 1048 groups of order <=100` | `failures [ 0, 0 ]` | agrees |
| x.grp.nilpotent.commutator-calculus.06 | `u=(1423), v=(1234) commute` | `false u=(1,4,2,3) v=(1,2,3,4)` | agrees |
| x.grp.nilpotent.commutator-calculus.07 | `S3 commutator set of <(12)>,<(13)>` | `[ (), (1,2,3) ]; S4 set for <(12)(34)>,<(123)>: [ (), (1,3)(2,4), (1,4)(2,3) ]` | agrees |
| x.grp.nilpotent.commutator-calculus.09 | `(c) alpha fixes V4 true g^-1 alpha(g) in V4 for all g true a` | `lpha((123)) = (1,4,2) [V4,S4]=V4 true (123)^-1 (142) in V4 true` | agrees |
| x.grp.nilpotent.commutator-calculus.09 | `(a) A abelian, (b) g^-1 a(g) in [N,G] for g in G'` | `357 pairs (G,N), \|G\|<=16: failures [ 0, 0 ]` | agrees |
| x.grp.nilpotent.commutator-calculus.12 | `(a) \|gamma_i/gamma_{i+1}\| for D_{2^k}, k=2..5` | `[ [ 4, 2, 1 ], [ 4, 2, 2, 1 ], [ 4, 2, 2, 2, 1 ], [ 4, 2, 2, 2, 2, 1 ] ] [r,s,...,s] (i-1 s) = r^((-2)^(i-1)) generating: true` | agrees |
| x.grp.nilpotent.commutator-calculus.12 | `(b) Heisenberg over Z` | `[x,y]=1+e13 true x^a y^b w^(c-ab) = 1+a e12+b e23+c e13 (a,b,c in -2..2): true` | agrees |
| x.grp.nilpotent.commutator-calculus.13 | `(b) groups of order <=100 with cyclic G/G'` | `253 with gamma3 <> G': 0; S3 gamma [ 6, 3, 3, 3 ]` | agrees |
| x.grp.nilpotent.commutator-calculus.14 | `(a) nilpotent groups of order 2..200 with a prime of \|G\| not dividing \|G/G'\|` | `0` | agrees |
| x.grp.nilpotent.commutator-calculus.15 | `[x,y] = 1+e13+e14-e24` | `true [x,y,x] = 1+2e14: true [x^n,y] = [x,y]^n [x,y,x]^(n(n-1)/2), n=1..8: true [x,y^n] = [x,y]^n [x,y,y]^(n(n-1)/2): true` | agrees |
| x.grp.nilpotent.commutator-calculus.15 | `sweep order <=32` | `(a) failures 0 (c) formulas n=1..5 failures 0; (b) D8: [s^2,r]=() [s,r]^2=(1,5)(2,6)(3,7)(4,8) r^4 (1,5)(2,6)(3,7)(4,8)` | agrees |
| x.grp.nilpotent.commutator-calculus.16 | `(a) #subgroups 6 pairs with [H,K]=1` | `15 with [H,K]=A3: 21` | agrees |
| x.grp.nilpotent.commutator-calculus.16 | `(b) triples with [[H,K],L] <> [H,[K,L]]` | `50` | agrees |
| x.grp.nilpotent.commutator-calculus.16 | `(c) S4 normal triples` | `64 inclusion holds for all: true (S4,S4,A4): [ 4, 12, 12 ]` | agrees |
| x.grp.nilpotent.commutator-calculus.16 | `(whole line)` | `(d) [H,K,L]=V4 true [K,L,H] = <(14)(23)> true [L,H,K] 1` | agrees |
| x.grp.nilpotent.commutator-calculus.17 | `(a) U_{c+1}(F2), c=1..6` | `[class, derived length, floor(log2 c)+1] [ [ 1, 1, 1 ], [ 2, 2, 2 ], [ 3, 2, 2 ], [ 4, 3, 3 ], [ 5, 3, 3 ], [ 6, 3, 3 ] ]` | agrees |
| x.grp.nilpotent.commutator-calculus.17 | `(b) D_{2^c} and D_{2^c} x C2, c=2..5` | `[class, derived length] [ [ 2, 2, 2, 2 ], [ 3, 2, 3, 2 ], [ 4, 2, 4, 2 ], [ 5, 2, 5, 2 ] ]` | agrees |
| grp.nilpotent.commutators-of-series-terms | `[g_i,g_j]<=g_{i+j}, i,j<=3, 586 groups of order <=64` | `failures 0` | agrees |
| grp.nilpotent.lower-against-upper | `[g_i,Z_j]<=Z_{j-i}` | `failures 0; grp.nilpotent.derived-length-bound G^(k)<=g_{2^k}, k<=2: failures 0 derived length bound: failures 0` | agrees |
| grp.nilpotent.three-subgroups-lemma | `all triples of subgroups and normal N in S3, A4, D4, Q8, D6` | `failures 0` | agrees |

### Discrepancies

None found.

## 05-normaliser-condition.md

Checked: 29 claims in 32 units. Not CAS-checkable: 6 units (4 prove exercises, 1 false statement and 1 true-false exercise on infinite groups). Not examined: 13 units. No discrepancy found in 29 claims.

Units without a check (not CAS-checkable and not examined together): `grp.nilpotent.generators-modulo-derived`, `grp.nilpotent.normaliser-condition.proof-first-upper-term-outside-h`, `grp.nilpotent.normaliser-condition.proof-last-lower-term-outside-h`, `grp.nilpotent.normaliser-condition.proof-induct-through-the-centre`, `grp.nilpotent.subgroups-subnormal.proof-multiply-by-the-upper-series`, `grp.nilpotent.subgroups-subnormal.proof-multiply-by-the-lower-series`, `grp.nilpotent.maximal-subgroups-normal.proof-normaliser-of-a-maximal-subgroup`, `grp.nilpotent.maximal-subgroups-normal.proof-supplement-the-derived-subgroup`, `grp.nilpotent.no-proper-supplement-of-derived.proof-lower-series-inside-h-gamma`, `grp.nilpotent.no-proper-supplement-of-derived.proof-subnormal-chain-to-a-normal-subgroup`, `grp.nilpotent.generators-modulo-derived.proof-apply-to-the-generated-subgroup`, `grp.nilpotent.powers-land-in-subgroups-of-finite-index.proof-climb-the-subnormal-chain`, `grp.nilpotent.false-normaliser-condition-implies-nilpotent`, `x.grp.nilpotent.normaliser-condition.04`, `x.grp.nilpotent.normaliser-condition.08`, `x.grp.nilpotent.normaliser-condition.11`, `x.grp.nilpotent.normaliser-condition.12`, `x.grp.nilpotent.normaliser-condition.13`, `x.grp.nilpotent.normaliser-condition.15`

| Unit | Claim (label printed) | GAP | Verdict |
|---|---|---|---|
| grp.nilpotent.pair-d8-and-s3-normalisers | `D8` | `tower [ 2, 4, 8, 16 ] N1 = <s,r^4> true N2 = <s,r^2> true Z1 = <r^4> true Z2 = <r^2> true N_i = H Z_i (i=1,2,3): [ true, true, true ] [s,r^2] = r^4 true s^(r^j) = r^-2j s, s^(r^j s) = r^2j s (j=0..7): true class 3; S3: N(<(12)>) = <(12)> true \|Z(S3)\| 1` | agrees |
| grp.nilpotent.eg-normaliser-towers-in-d4 | `#subgroups 10 #normal 6 non-normal` | `[tower, defect, N(H) = H Z] [ [ [ 2, 4, 8 ], 2, true ], [ [ 2, 4, 8 ], 2, true ], [ [ 2, 4, 8 ], 2, true ], [ [ 2, 4, 8 ], 2, true ] ] s^r = r^2 s true class 2` | agrees |
| grp.nilpotent.eg-maximal-subgroups-of-order-eight | `[id, #maximal, all index 2 and normal and contain G']` | `[ [ [ 8, 1 ], 1, true ], [ [ 8, 2 ], 3, true ], [ [ 8, 3 ], 3, true ], [ [ 8, 4 ], 3, true ], [ [ 8, 5 ], 7, true ] ] D4 maximal = <r>,<r^2,s>,<r^2,rs>: true` | agrees |
| grp.nilpotent.eg-maximal-abelian-normal-in-d4-and-q8 | `D4` | `abelian normal orders [ 1, 2, 4, 4, 4 ] maximal: [ 4, 4, 4 ] self-centralising true; Q8 maximal: [ 4, 4, 4 ] self-centralising true` | agrees |
| grp.nilpotent.eg-maximal-abelian-normal-in-heisenberg | `U3(F_p), p=2,3,5,7` | `[#maximal abelian normal, orders, self-centralising] [ [ 3, [ 4 ], true ], [ 4, [ 9 ], true ], [ 6, [ 25 ], true ], [ 8, [ 49 ], true ] ] U3(F2) = D4 [ 8, 3 ]` | agrees |
| grp.nilpotent.eg-self-normalising-sylow-subgroups | `(whole line)` | `S3 N(P2)=P2 true A4 N(P3) = P3 true n3(A4) 4 V4 normal true` | agrees |
| grp.nilpotent.eg-s4-maximal-subgroup-of-index-four | `subgroups of order 12 [ true ] T maximal true normal false N` | `(T)=T true index 4 S4' = A4 true [(12),(13)] = (1,2,3) T^(34) = Stab(3) true (14) in T false; S3 <(12)> maximal of index 3, normal false` | agrees |
| grp.nilpotent.false-subgroups-of-nilpotent-normal | `(whole line)` | `<s> normal in D4 false <s> normal in <s,r^2> true <s,r^2> normal true` | agrees |
| grp.nilpotent.false-normaliser-condition-in-solvable | `(whole line)` | `S3 solvable true gamma [ 6, 3, 3 ]` | agrees |
| grp.nilpotent.false-defect-at-most-two | `D8 <s>` | `N(N(H)) = <s,r^2> true <> D8 true defect 3 closure series [ true, true ]; groups of order 8 with N(N(H)) = G for all H: [ true, true, true, true, true ]` | agrees |
| grp.nilpotent.false-maximal-abelian-subgroup-normal | `D8 <s,r^4>` | `abelian true C(A) = A true normal false s^r = r^6 s true; order <=8 groups with a non-normal maximal abelian subgroup: [ [ 6, 1 ] ]` | agrees |
| grp.nilpotent.false-supplement-of-derived-without-nilpotent | `S3` | `\|<(12)> A3\| 6 normal closure of <(12)> 6 gamma3 = A3 true` | agrees |
| grp.nilpotent.false-powers-without-subnormality | `(whole line)` | `(13)^3 in <(12)> false core of <(12)> 1` | agrees |
| grp.nilpotent.false-maximal-abelian-normal-self-centralising-in-any-group | `A5 normal subgroups [ 60, 1 ]; SL(2,3) normal subgroup ids [` | `[ 1, 1 ], [ 2, 1 ], [ 8, 4 ], [ 24, 3 ] ] maximal abelian normal [ [ 2, true, 24 ] ] SL/Z = A4 [ 12, 3 ]` | agrees |
| x.grp.nilpotent.normaliser-condition.01 | `(a) Q8` | `all subgroups normal true #subgroups 6 (b) A4: <(12)(34)> tower [ 2, 4, 12 ] defect 2 <(123)> tower [ 3, "stuck" ] subnormal false (123) z (123)^-1 = (1,4)(2,3)` | agrees |
| x.grp.nilpotent.normaliser-condition.02 | `#subgroups 19 [order, tower, defect] counts [ [ [ 1, [ 1, 16` | `], 1 ], 1 ], [ [ 2, [ 2, 4, 8, 16 ], 3 ], 8 ], [ [ 2, [ 2, 16 ], 1 ], 1 ], [ [ 4, [ 4, 8, 16 ], 2 ], 4 ], [ [ 4, [ 4, 16 ], 1 ], 1 ], [ [ 8, [ 8, 16 ], 1 ], 3 ], [ [ 16, [ 16 ], 0 ], 1 ] ] defect = tower steps for all true max defect 3` | agrees |
| x.grp.nilpotent.normaliser-condition.03 | `(b) S3 (13)^3 in <(12)>` | `false (d) A4 (124)^4 in <(123)>: false index 4` | agrees |
| x.grp.nilpotent.normaliser-condition.03 | `(c) / grp.nilpotent.powers-land-in-subgroups-of-finite-index` | `3548 pairs (G nilpotent of order <=32, H): failures 0` | agrees |
| x.grp.nilpotent.normaliser-condition.05 | `D8` | `N(Z1) 16 \|Z2\| 4 <s,r^4> contains Z1 and is not normal true` | agrees |
| x.grp.nilpotent.normaliser-condition.06 | `D8` | `<s,r^4> contains Z(D8) true N = <s,r^2> true` | agrees |
| x.grp.nilpotent.normaliser-condition.07 | `(a) rule agrees on all 256 pairs` | `true D8' = <r^2> true (b) U4 rank 3 \|U'\| 8 triples generate iff superdiagonals independent: true` | agrees |
| x.grp.nilpotent.normaliser-condition.09 | `(a) D8` | `<s,r^4> max abelian order 4, <r> abelian order 8: [ true, 4, true ] groups of order <=8 with maximal abelian subgroups of two orders: [ [ 6, 1 ] ] (b) order 8: [id, #abelian subgroups of largest abelian order] [ [ [ 8, 1 ], 1 ], [ [ 8, 2 ], 1 ], [ [ 8, 3 ], 3 ], [ [ 8, 4 ], 3 ], [ [ 8, 5 ], 1 ] ] D8 max abelian subgroups: [ 4, 4, 4, 4, 8 ]` | agrees |
| x.grp.nilpotent.normaliser-condition.10 | `least a with a(a+1)/2 >= n for n = 6, 10, 11` | `[ 3, 4, 5 ]; grp.nilpotent.abelian-normal-self-centralising sweep: 264 maximal abelian normal subgroups of p-groups of order <=81: failures (bound or self-centralising) 0 (order 64 left out); (a) groups of order 64 with no abelian normal subgroup of order >= 8: 0` | agrees |
| x.grp.nilpotent.normaliser-condition.14 | `D_{2^k}, k=1..5` | `[#conjugates of <s>, tower, defect, class] [ [ 1, [ 2, 4 ], 1, 1 ], [ 2, [ 2, 4, 8 ], 2, 2 ], [ 4, [ 2, 4, 8, 16 ], 3, 3 ], [ 8, [ 2, 4, 8, 16, 32 ], 4, 4 ], [ 16, [ 2, 4, 8, 16, 32, 64 ], 5, 5 ] ] tower term j = <s, r^(2^(k-j))> (k=4): true` | agrees |
| x.grp.nilpotent.normaliser-condition.16 | `class 3 Z1 = gamma3 = <1+E14> true Z2 = gamma2 true \|Z2\| 8 x` | `order 4 tower [ 4, 16, 32, 64 ] defect 3 \|K1\| 16 \|K2\| 8 K2 abelian true N(<x>) = {a24=a34=0} true; w: tower [ 2, 16, 32, 64 ] defect 2 \|normal closure\| 8 #conjugates 4` | agrees |
| x.grp.nilpotent.normaliser-condition.16 | `(d) #cyclic subgroups 46 [order, central, defect, tower step` | `s] counts [ [ [ 1, true, 1, 1 ], 1 ], [ [ 2, true, 1, 1 ], 1 ], [ [ 2, false, 2, 2 ], 14 ], [ [ 2, false, 2, 3 ], 12 ], [ [ 4, false, 2, 2 ], 6 ], [ [ 4, false, 3, 3 ], 12 ] ] defect-3 superdiagonals [ [ 0*Z(2), Z(2)^0, Z(2)^0 ], [ Z(2)^0, Z(2)^0, 0*Z(2) ], [ Z(2)^0, Z(2)^0, Z(2)^0 ] ] tower>defect superdiagonals [ [ 2, [ 0*Z(2), 0*Z(2), Z(2)^0 ] ], [ 2, [ Z(2)^0, 0*Z(2), 0*Z(2) ] ], [ 2, [ Z(2)^0, 0*Z(2), Z(2)^0 ] ] ]` | agrees |
| x.grp.nilpotent.normaliser-condition.17 | `(c) core of <(12)> in S3` | `1 conjugates 3` | agrees |
| grp.nilpotent.normaliser-condition | `/ subgroups-subnormal / maximal-subgroups-normal / no-proper` | `-supplement-of-derived / abelian-normal-self-centralising: 114 nilpotent groups of order <=32: failures [N(H)=H, defect>c or not subnormal, tower>c steps, maximal not normal of prime index containing G', HG'=G with H proper, HZ_i not normal in HZ_(i+1), max abelian normal not self-centralising] [ 0, 0, 0, 0, 0, 0, 0 ]` | agrees |
| grp.nilpotent.abelian-normal-self-centralising.proof-central-element-of-the-quotient | `remark` | `automorphisms of C3xC3 mapping <(1,2,3)> to itself: 12 invertible upper triangular 2x2 over F3: 12` | agrees |

### Discrepancies

None found.

## 06-finite-characterisation.md

Checked: 47 claims in 26 units. Not CAS-checkable: 6 units (5 prove exercises, 1 false statement on infinite groups). Not examined: 14 units. No discrepancy found in 47 claims.

Units without a check (not CAS-checkable and not examined together): `grp.nilpotent.direct-product-of-sylows`, `grp.nilpotent.coprime-orders-commute`, `grp.nilpotent.subgroups-split-over-primes`, `grp.nilpotent.converse-of-lagrange`, `grp.nilpotent.p-nilpotent-for-all-p`, `grp.nilpotent.direct-product-of-sylows.proof-normal-subgroups-of-coprime-order-commute`, `grp.nilpotent.finite-characterisation.proof-cycle-through-sylow-normalisers`, `grp.nilpotent.finite-characterisation.proof-frattini-argument-on-a-maximal-subgroup`, `grp.nilpotent.coprime-orders-commute.proof-sylow-subgroups-centralise-each-other`, `grp.nilpotent.coprime-orders-commute.proof-central-commutator-of-coprime-order`, `grp.nilpotent.subgroups-split-over-primes.proof-primary-components-of-each-element`, `grp.nilpotent.converse-of-lagrange.proof-one-prime-at-a-time`, `grp.nilpotent.p-nilpotent-for-all-p.proof-intersect-the-complements`, `grp.nilpotent.false-coprime-commuting-in-infinite-groups`, `x.grp.nilpotent.finite-characterisation.06`, `x.grp.nilpotent.finite-characterisation.07`, `x.grp.nilpotent.finite-characterisation.10`, `x.grp.nilpotent.finite-characterisation.12`, `x.grp.nilpotent.finite-characterisation.13`, `x.grp.nilpotent.finite-characterisation.17`

| Unit | Claim (label printed) | GAP | Verdict |
|---|---|---|---|
| grp.nilpotent.pair-c3-x-d4-and-s4 | `C3xD4 order counts [ [ 1, 1 ], [ 2, 5 ], [ 3, 2 ], [ 4, 2 ],` | `[ 6, 10 ], [ 12, 4 ] ] n2,n3 [ 1, 1 ] 2-elements form subgroup of order 8 #2-elements 8 #3-elements 3 nilpotent true` | agrees |
| grp.nilpotent.pair-c3-x-d4-and-s4 | `S4` | `n2,n3 [ 3, 4 ] #2-power elements 16 \|Z\| 1 tu=(2,4,3) ut=(1,3,4) (13)=r^2 s: true <(1234),(13)> = <r,s>: true Sylow 3 cyclic of order 3: true` | agrees |
| grp.nilpotent.pair-c3-x-d4-and-s4 | `SL(2,3)` | `#2-elements 8 subgroup true id [ 8, 4 ] (Q8=[8,4]) nilpotent false` | agrees |
| grp.nilpotent.eg-four-nilpotent-groups-split | `[#subgroups, #normal]` | `[ [ 20, 12 ], [ 12, 12 ], [ 4, 4 ], [ 9, 9 ] ] cyclic: [ false, false, true, true ] factors D4,Q8,C2xC2: [ [ 10, 6 ], [ 6, 6 ], [ 5, 5 ] ] D4 subgroups by order [ [ 1, 1 ], [ 2, 5 ], [ 4, 3 ], [ 8, 1 ] ]` | agrees |
| grp.nilpotent.eg-four-nilpotent-groups-split | `every subgroup of C3xD4 is (K meet C3)(K meet D4)` | `true` | agrees |
| grp.nilpotent.eg-four-groups-against-seven-conditions | `\|G\|=6 H order 2` | `self-normalising true maximal true index 3 subnormal false [n2,n3] [ 3, 1 ] pair commutes false orders [ 2, 3 ]` | agrees |
| grp.nilpotent.eg-four-groups-against-seven-conditions | `\|G\|=12 H order 3` | `self-normalising true maximal true index 4 subnormal false [n2,n3] [ 1, 4 ] pair commutes false orders [ 2, 3 ]` | agrees |
| grp.nilpotent.eg-four-groups-against-seven-conditions | `\|G\|=12 H order 4` | `self-normalising true maximal true index 3 subnormal false [n2,n3] [ 3, 1 ] pair commutes false orders [ 2, 3 ]` | agrees |
| grp.nilpotent.eg-four-groups-against-seven-conditions | `\|G\|=24 H order 6` | `self-normalising true maximal true index 4 subnormal false [n2,n3] [ 3, 4 ] pair commutes false orders [ 2, 3 ]` | agrees |
| grp.nilpotent.eg-four-groups-against-seven-conditions | `\|G\|=24 H order 8` | `self-normalising true maximal true index 3 subnormal false [n2,n3] [ 3, 4 ] pair commutes false orders [ 2, 3 ]` | agrees |
| grp.nilpotent.eg-four-groups-against-seven-conditions | `products (12)(123)=(2,3) (123)(12)=(1,3) s r^2 s^-1 = r^-2` | `true; normal Sylow subgroups of A4, D6: [ [ true, false ], [ false, true ] ] normal Sylow 3 of D6 = <r^2>: true; each of S3, A4, D6, S4 satisfies none of: all Sylow normal / coprime commute / all maximal normal: [ [ false, false, false ], [ false, false, false ], [ false, false, false ], [ false, false, false ] ]` | agrees |
| grp.nilpotent.eg-p-elements-in-a4-and-s4 | `[\|G_p\|, subgroup?, \|G_p'\|, subgroup?] for p=2,3` | `[ [ [ 4, true, 9, false ], [ 9, false, 4, true ] ], [ [ 16, false, 9, false ], [ 9, false, 16, false ] ], [ [ 8, true, 3, true ], [ 3, true, 8, true ] ] ] A4 G_2 = V4 true` | agrees |
| grp.nilpotent.eg-normal-subgroups-of-order-72 | `orders of the 12 products [ 1, 2, 3, 4, 6, 8, 9, 12, 18, 24,` | `36, 72 ] all normal true divisors of 72 [ 1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72 ] <c^3> x <r> order 12 cyclic true` | agrees |
| grp.nilpotent.eg-a4-has-no-subgroup-of-order-6 | `(whole line)` | `subgroup orders of A4 [ 1, 2, 3, 4, 12 ] #3-cycles 8` | agrees |
| grp.nilpotent.false-one-normal-sylow | `S3 n3,n2 [ 1, 3 ] 2'-elements [ (), (1,2,3), (1,3,2) ] subgr` | `oup true [(12),(123)] = (1,3,2) \|Z\| 1` | agrees |
| grp.nilpotent.false-converse-of-lagrange-implies-nilpotent | `subgroup orders S3 [ 1, 2, 3, 6 ] S4 [ 1, 2, 3, 4, 6, 8, 12,` | `24 ] divisors 24 [ 1, 2, 3, 4, 6, 8, 12, 24 ] \|T\| 6` | agrees |
| grp.nilpotent.false-prime-index-maximal-subgroups | `S3 maximal subgroups [index, normal]` | `[ [ 2, true, 1 ], [ 3, false, 3 ] ]` | agrees |
| grp.nilpotent.false-subgroup-of-product-is-product | `(whole line)` | `C2xC2 #subgroups 5 diagonal meets factors trivially true` | agrees |
| grp.nilpotent.false-cyclic-sylows-nilpotent | `S3 Sylows cyclic true; A4 Sylows abelian true ids [ [ 4, 2 ]` | `, [ 3, 1 ] ] nilpotent [ false, false ]` | agrees |
| grp.nilpotent.false-commuting-for-one-pair-of-primes | `S3xC5 order-5 elements central true count 4 all order-2 commute with order-3` | `false nilpotent false` | agrees |
| x.grp.nilpotent.finite-characterisation.01 | `ids order 12 [ [ 12, 2 ], [ 12, 5 ], [ 12, 3 ], [ 12, 4 ], [` | `12, 1 ] ] nilpotent [ true, true, false, false, false ]; order 20 ids [ [ 20, 2 ], [ 20, 5 ], [ 20, 4 ], [ 20, 1 ], [ 20, 3 ] ] nilpotent [ true, true, false, false, false ]` | agrees |
| x.grp.nilpotent.finite-characterisation.01 | `Sylow 2 of C12, C2xC6, C20, C2xC10` | `[ [ 4, 1 ], [ 4, 2 ], [ 4, 1 ], [ 4, 2 ] ] Dic3 b,a orders [ 4, 3 ] commute false F20 maps: 2*(x+1) = 2x+2 and 2x+1 differ: true 2 has order 4 mod 5 4` | agrees |
| x.grp.nilpotent.finite-characterisation.02 | `C3xD4 [ [ 1, 1 ], [ 2, 5 ], [ 3, 2 ], [ 4, 2 ], [ 6, 10 ], [` | `12, 4 ] ] C5xQ8 [ [ 1, 1 ], [ 2, 1 ], [ 4, 6 ], [ 5, 4 ], [ 10, 4 ], [ 20, 24 ] ] C9xD4 [ [ 1, 1 ], [ 2, 5 ], [ 3, 2 ], [ 4, 2 ], [ 6, 10 ], [ 9, 6 ], [ 12, 4 ], [ 18, 30 ], [ 36, 12 ] ]` | agrees |
| x.grp.nilpotent.finite-characterisation.03 | `(a) S3 n3,n2 [ 1, 3 ] A4 n2,n3 [ 1, 4 ]; (b) groups of order` | `<=100 with exactly one non-normal Sylow prime: 433 failures of G=NQ: 0` | agrees |
| x.grp.nilpotent.finite-characterisation.04 | `(b) S3 \|(12)(123)\| = 2; (a),(c) nilpotent groups of order <=64` | `failures [ 0, 0 ]` | agrees |
| x.grp.nilpotent.finite-characterisation.05 | `groups of order <=24 with the property` | `[ [ 12, 1 ], [ 20, 1 ], [ 24, 1 ], [ 24, 3 ], [ 24, 4 ], [ 24, 7 ] ] Dic3 id [ 12, 1 ] Dic3 has it true Dic3 order counts [ [ 1, 1 ], [ 2, 1 ], [ 3, 2 ], [ 4, 6 ], [ 6, 2 ] ] non-nilpotent groups of order <12: [ [ 6, 1 ], [ 10, 1 ] ]` | agrees |
| x.grp.nilpotent.finite-characterisation.08 | `\|Z\| 6 \|G'\| 2 \|Phi\| 2 \|Aut\| 16 Z = C3 x <r^2> true G' = Phi =` | `<r^2> true [r,s] = r^-2 true maximal subgroups (index): [ 2, 2, 2, 3 ] \|Aut D4\| 8` | agrees |
| x.grp.nilpotent.finite-characterisation.09 | `Q8` | `[i,j] = i^2 true i^2 central involution true <i> meet <j> order 2 both normal true; S3 (12),(123) commute false` | agrees |
| x.grp.nilpotent.finite-characterisation.11 | `#elements of order 12 4 residues u mod 12 with x^u = D4-component for all x` | `[ 9 ]` | agrees |
| x.grp.nilpotent.finite-characterisation.14 | `(a),(b) nilpotent groups of order <=200` | `failures [ 0, 0 ] (c) S3 Sylows cyclic, abelian? true false` | agrees |
| x.grp.nilpotent.finite-characterisation.15 | `(whole line)` | `gamma sizes [ 432, 12, 2, 1, 1 ] class 3 derived length 2 \|UT(3,3)\| 27` | agrees |
| x.grp.nilpotent.finite-characterisation.16 | `minimal non-nilpotent groups of order <=24` | `10 [ [ [ 6, 1 ], "S3" ], [ [ 10, 1 ], "D10" ], [ [ 12, 1 ], "C3 : C4" ], [ [ 12, 3 ], "A4" ], [ [ 14, 1 ], "D14" ], [ [ 20, 1 ], "C5 : C4" ], [ [ 21, 1 ], "C7 : C3" ], [ [ 22, 1 ], "D22" ], [ [ 24, 1 ], "C3 : C8" ], [ [ 24, 3 ], "SL(2,3)" ] ]` | agrees |
| x.grp.nilpotent.finite-characterisation.16 | `[ 6, 1 ] S3 [p, normal, Sylow, n_p, cyclic]` | `[ [ 2, false, "C2", 3, true ], [ 3, true, "C3", 1, true ] ] index-q subgroup of non-normal Sylow central: [ true ] proper quotients nilpotent or min: true` | agrees |
| x.grp.nilpotent.finite-characterisation.16 | `[ 10, 1 ] D10 [p, normal, Sylow, n_p, cyclic]` | `[ [ 2, false, "C2", 5, true ], [ 5, true, "C5", 1, true ] ] index-q subgroup of non-normal Sylow central: [ true ] proper quotients nilpotent or min: true` | agrees |
| x.grp.nilpotent.finite-characterisation.16 | `[ 12, 1 ] C3 ` | `C4 [p, normal, Sylow, n_p, cyclic]: [ [ 2, false, "C4", 3, true ], [ 3, true, "C3", 1, true ] ] index-q subgroup of non-normal Sylow central: [ true ] proper quotients nilpotent or min: true` | agrees |
| x.grp.nilpotent.finite-characterisation.16 | `[ 12, 3 ] A4 [p, normal, Sylow, n_p, cyclic]` | `[ [ 2, true, "C2 x C2", 1, false ], [ 3, false, "C3", 4, true ] ] index-q subgroup of non-normal Sylow central: [ true ] proper quotients nilpotent or min: true` | agrees |
| x.grp.nilpotent.finite-characterisation.16 | `[ 14, 1 ] D14 [p, normal, Sylow, n_p, cyclic]` | `[ [ 2, false, "C2", 7, true ], [ 7, true, "C7", 1, true ] ] index-q subgroup of non-normal Sylow central: [ true ] proper quotients nilpotent or min: true` | agrees |
| x.grp.nilpotent.finite-characterisation.16 | `[ 20, 1 ] C5 ` | `C4 [p, normal, Sylow, n_p, cyclic]: [ [ 2, false, "C4", 5, true ], [ 5, true, "C5", 1, true ] ] index-q subgroup of non-normal Sylow central: [ true ] proper quotients nilpotent or min: true` | agrees |
| x.grp.nilpotent.finite-characterisation.16 | `[ 21, 1 ] C7 ` | `C3 [p, normal, Sylow, n_p, cyclic]: [ [ 3, false, "C3", 7, true ], [ 7, true, "C7", 1, true ] ] index-q subgroup of non-normal Sylow central: [ true ] proper quotients nilpotent or min: true` | agrees |
| x.grp.nilpotent.finite-characterisation.16 | `[ 22, 1 ] D22 [p, normal, Sylow, n_p, cyclic]` | `[ [ 2, false, "C2", 11, true ], [ 11, true, "C11", 1, true ] ] index-q subgroup of non-normal Sylow central: [ true ] proper quotients nilpotent or min: true` | agrees |
| x.grp.nilpotent.finite-characterisation.16 | `[ 24, 1 ] C3 ` | `C8 [p, normal, Sylow, n_p, cyclic]: [ [ 2, false, "C8", 3, true ], [ 3, true, "C3", 1, true ] ] index-q subgroup of non-normal Sylow central: [ true ] proper quotients nilpotent or min: true` | agrees |
| x.grp.nilpotent.finite-characterisation.16 | `[ 24, 3 ] SL(2,3) [p, normal, Sylow, n_p, cyclic]` | `[ [ 2, true, "Q8", 1, false ], [ 3, false, "C3", 4, true ] ] index-q subgroup of non-normal Sylow central: [ true ] proper quotients nilpotent or min: true` | agrees |
| x.grp.nilpotent.finite-characterisation.16 | `D6, D9, C3xS3, D10, F20, S4, C2xA4 minimal` | `[ false, false, false, false, false, false, false ]` | agrees |
| x.grp.nilpotent.finite-characterisation.16 | `(c) conjecture tested on minimal non-nilpotent groups of order <=200` | `75 groups, failures 0` | agrees |
| x.grp.nilpotent.finite-characterisation.18 | `nilpotent groups of orders 24, 72, 200, 500` | `[ 5, 10, 10, 10 ] order 72: [ [ [ 8, 1 ], [ 9, 1 ] ], [ [ 8, 1 ], [ 9, 2 ] ], [ [ 8, 2 ], [ 9, 1 ] ], [ [ 8, 2 ], [ 9, 2 ] ], [ [ 8, 3 ], [ 9, 1 ] ], [ [ 8, 3 ], [ 9, 2 ] ], [ [ 8, 4 ], [ 9, 1 ] ], [ [ 8, 4 ], [ 9, 2 ] ], [ [ 8, 5 ], [ 9, 1 ] ], [ [ 8, 5 ], [ 9, 2 ] ] ]` | agrees |
| x.grp.nilpotent.finite-characterisation.19 | `\|GL(2,3)\| 48 \|SL(2,3)\| 24 subgroups of order 12` | `0 #order 3 8 n3 4 w^2 = -I true u,v order 3 [ 3, 3 ]; groups of order 24 with no subgroup of order 12: [ [ 24, 3 ] ] SL(2,3) id [ 24, 3 ]` | agrees |
| grp.nilpotent.finite-characterisation | `sweep, 780 groups of order 2..100 except 64` | `nilpotent<>[all Sylow normal, coprime commute (order <=63), maximal normal, G_p subgroups, (nilpotent => normal subgroup of each divisor order), G_p' subgroups] failures [ 0, 0, 0, 0, 0, 0 ]` | agrees |

### Discrepancies

None found.

## 07-class-two.md

Checked: 47 claims in 28 units. Not CAS-checkable: 3 units (1 definition, 2 prove exercises). Not examined: 12 units. No discrepancy found in 47 claims.

Units without a check (not CAS-checkable and not examined together): `grp.nilpotent.alternating-pairing`, `grp.nilpotent.generalised-heisenberg`, `grp.nilpotent.class-two-identities.proof-induct-on-n-moving-one-factor`, `grp.nilpotent.class-two-identities.proof-count-the-inversions`, `grp.nilpotent.class-two-commutator-pairing.proof-read-off-the-identities`, `grp.nilpotent.power-map-in-class-two.proof-read-off-the-power-formula`, `grp.nilpotent.generalised-heisenberg.proof-check-the-axioms`, `grp.nilpotent.centre-index-square.proof-split-off-hyperbolic-pairs`, `grp.nilpotent.centre-index-square.proof-maximal-abelian-subgroup-is-lagrangian`, `grp.nilpotent.dedekind-groups.proof-power-automorphisms-commute`, `x.grp.nilpotent.class-two.06`, `x.grp.nilpotent.class-two.07`, `x.grp.nilpotent.class-two.08`, `x.grp.nilpotent.class-two.09`, `x.grp.nilpotent.class-two.10`

| Unit | Claim (label printed) | GAP | Verdict |
|---|---|---|---|
| grp.nilpotent.pair-d4-and-order-27 | `D4` | `c=[s,r]=r^2 true correction factors n=1..4 = c^(n(n-1)/2): [ (), (1,3)(2,4), (1,3)(2,4), () ] true` | agrees |
| grp.nilpotent.pair-d4-and-order-27 | `M27` | `\|G\| 27 \|x\|,\|y\| [ 9, 3 ] c = translation by 3: true central true xy = z->4z+1: true (xy)^2 = 7z+5: true factors n=1..6 as powers of c: [ 0, 1, 0, 0, 1, 0 ] class 2` | agrees |
| grp.nilpotent.eg-pairing-in-small-groups | `\|G\|=8 Z=G' true \|Z\| 2 G/Z [ 2, 2 ] #{x^2=e} 6 #squares 2 #cu` | `bes 8 #{x^3=e} 1 squaring endo false cubing endo false exponent 4` | agrees |
| grp.nilpotent.eg-pairing-in-small-groups | `\|G\|=8 Z=G' true \|Z\| 2 G/Z [ 2, 2 ] #{x^2=e} 2 #squares 2 #cu` | `bes 8 #{x^3=e} 1 squaring endo false cubing endo false exponent 4` | agrees |
| grp.nilpotent.eg-pairing-in-small-groups | `\|G\|=27 Z=G' true \|Z\| 3 G/Z [ 3, 3 ] #{x^2=e} 1 #squares 27 #` | `cubes 1 #{x^3=e} 27 squaring endo false cubing endo true exponent 3` | agrees |
| grp.nilpotent.eg-pairing-in-small-groups | `\|G\|=27 Z=G' true \|Z\| 3 G/Z [ 3, 3 ] #{x^2=e} 1 #squares 27 #` | `cubes 3 #{x^3=e} 9 squaring endo false cubing endo true exponent 9` | agrees |
| grp.nilpotent.eg-pairing-in-small-groups | `Q8` | `(ij)^2 = -1, i^2 j^2 = 1: true true M27 cube image = Z: true` | agrees |
| grp.nilpotent.eg-heisenberg-over-rings | `(a,b,c)^n = (na, nb, nc + n(n-1)/2 ab) over Z, a,b,c in -2..2, n in -4..5` | `true; H(F2): 5 involutions, (1,1,0)^2=(0,0,1), id [ 8, 3 ] #inv 5 true; H(F_p) exponent p for p=3,5,7: [ 3, 5, 7 ]` | agrees |
| grp.nilpotent.eg-heisenberg-over-rings | `H(Z/n), n=2..8` | `[\|G\|, \|Z\|, \|G'\|, G' cyclic, G/Z invariants]: [ [ 8, 2, 2, true, [ 2, 2 ] ], [ 27, 3, 3, true, [ 3, 3 ] ], [ 64, 4, 4, true, [ 4, 4 ] ], [ 125, 5, 5, true, [ 5, 5 ] ], [ 216, 6, 6, true, [ 2, 2, 3, 3 ] ], [ 343, 7, 7, true, [ 7, 7 ] ], [ 512, 8, 8, true, [ 8, 8 ] ] ]` | agrees |
| grp.nilpotent.eg-extraspecial-from-a-dot-product | `p=2 n=1` | `\|G\| 8 \|Z\| 2 Z=G'=Phi true class 2 G/Z elementary [ 2, 2 ] exponent 4 largest abelian subgroup (Ex 15) 4 #classes (Ex 17) 5 formula 5` | agrees |
| grp.nilpotent.eg-extraspecial-from-a-dot-product | `p=3 n=1` | `\|G\| 27 \|Z\| 3 Z=G'=Phi true class 2 G/Z elementary [ 3, 3 ] exponent 3 largest abelian subgroup (Ex 15) 9 #classes (Ex 17) 11 formula 11` | agrees |
| grp.nilpotent.eg-extraspecial-from-a-dot-product | `p=2 n=2` | `\|G\| 32 \|Z\| 2 Z=G'=Phi true class 2 G/Z elementary [ 2, 2, 2, 2 ] exponent 4 largest abelian subgroup (Ex 15) 8 #classes (Ex 17) 17 formula 17` | agrees |
| grp.nilpotent.eg-extraspecial-from-a-dot-product | `p=3 n=2` | `\|G\| 243 \|Z\| 3 Z=G'=Phi true class 2 G/Z elementary [ 3, 3, 3, 3 ] exponent 3 largest abelian subgroup (Ex 15) 27 #classes (Ex 17) 83 formula 83` | agrees |
| grp.nilpotent.eg-extraspecial-from-a-dot-product | `p=5 n=1` | `\|G\| 125 \|Z\| 5 Z=G'=Phi true class 2 G/Z elementary [ 5, 5 ] exponent 5 largest abelian subgroup (Ex 15) 25 #classes (Ex 17) 29 formula 29` | agrees |
| grp.nilpotent.eg-centre-larger-than-derived | `id [ 16, 4 ] \|Z\| 4 \|G'\| 2 G/Z [ 2, 2 ] [a,b] true Z = <a^2,b^2> / <a^2>` | `[ true, false ] G'=<a^2>/<a^4> [ true, false ]` | agrees |
| grp.nilpotent.eg-centre-larger-than-derived | `id [ 16, 6 ] \|Z\| 4 \|G'\| 2 G/Z [ 2, 2 ] [a,b] true Z = <a^2,b^2> / <a^2>` | `[ true, true ] G'=<a^2>/<a^4> [ false, true ]` | agrees |
| grp.nilpotent.eg-d8-not-bilinear | `[r,s]=r^-2 true central false [rs,s]=r^2 true [r,s][s,s]=r^-` | `2 true r^2<>r^-2 true (rs)^2=e true r^2 s^2 [s,r] = r^4: true [r,s]^s = r^2: true class 3` | agrees |
| grp.nilpotent.false-power-of-product-in-class-two | `D4` | `(rs)^2 () r^2 s^2 (1,3)(2,4) = r^2 true` | agrees |
| grp.nilpotent.false-elements-of-order-p-form-subgroup | `p-groups of order <=81 where {x^p=e} is not a subgroup` | `[ [ [ 8, 3 ], 2 ], [ [ 16, 7 ], 3 ], [ [ 16, 8 ], 3 ], [ [ 16, 11 ], 2 ], [ [ 16, 13 ], 2 ], [ [ 32, 6 ], 3 ], [ [ 32, 7 ], 3 ], [ [ 32, 9 ], 3 ], [ [ 32, 11 ], 3 ], [ [ 32, 18 ], 4 ], [ [ 32, 19 ], 4 ], [ [ 32, 25 ], 2 ], [ [ 32, 27 ], 2 ], [ [ 32, 28 ], 2 ], [ [ 32, 30 ], 2 ], [ [ 32, 31 ], 2 ], [ [ 32, 34 ], 2 ], [ [ 32, 38 ], 2 ], [ [ 32, 39 ], 3 ], [ [ 32, 40 ], 3 ], [ [ 32, 42 ], 3 ], [ [ 32, 43 ], 3 ], [ [ 32, 44 ], 3 ], [ [ 32, 46 ], 2 ], [ [ 32, 48 ], 2 ], [ [ 32, 49 ], 2 ], [ [ 32, 50 ], 2 ], [ [ 64, 6 ], 3 ], [ [ 64, 8 ], 3 ], [ [ 64, 10 ], 3 ], [ [ 64, 12 ], 3 ], [ [ 64, 31 ], 3 ], [ [ 64, 32 ], 4 ], [ [ 64, 33 ], 4 ], [ [ 64, 34 ], 4 ], [ [ 64, 35 ], 4 ], [ [ 64, 36 ], 4 ], [ [  ... (cut here; full line in the GAP output)` | agrees |
| grp.nilpotent.false-elements-of-order-p-form-subgroup | `C3 wr C3` | `\|G\| 81 #{x^3=e} 45 class 3 exponent of G' 3 id [ 81, 7 ]; C5 wr C5: \|G\| 15625 #{x^5=e} 5625 formula 5625; D4: s, rs order 2, s.rs order 4` | agrees |
| grp.nilpotent.false-derived-equals-centre-in-class-two | `class-2 groups of order <=16 with G'<>Z` | `[ [ 16, 3 ], [ 16, 4 ], [ 16, 6 ], [ 16, 11 ], [ 16, 12 ], [ 16, 13 ] ] ids C2xD4, C4:C4, M16: [ [ 16, 11 ], [ 16, 4 ], [ 16, 6 ] ]` | agrees |
| grp.nilpotent.false-centre-index-square-in-class-two | `class-2 groups of order <=32 with non-square [G:Z] (id, index, G' invariants)` | `[ [ [ 32, 27 ], 8, [ 2, 2 ] ], [ [ 32, 28 ], 8, [ 2, 2 ] ], [ [ 32, 29 ], 8, [ 2, 2 ] ], [ [ 32, 30 ], 8, [ 2, 2 ] ], [ [ 32, 31 ], 8, [ 2, 2 ] ], [ [ 32, 32 ], 8, [ 2, 2 ] ], [ [ 32, 33 ], 8, [ 2, 2 ] ], [ [ 32, 34 ], 8, [ 2, 2 ] ], [ [ 32, 35 ], 8, [ 2, 2 ] ] ]` | agrees |
| grp.nilpotent.false-centre-index-square-in-class-two | `witness p=2` | `\|G\| 32 \|Z\| 4 [G:Z] 8 G'=Z true G' invariants [ 2, 2 ] class 2 id [ 32, 27 ]` | agrees |
| grp.nilpotent.false-centre-index-square-in-class-two | `witness p=3` | `\|G\| 243 \|Z\| 9 [G:Z] 27 G'=Z true G' invariants [ 3, 3 ] class 2 id [ 243, 37 ]` | agrees |
| grp.nilpotent.false-centre-index-square-in-class-two | `S3` | `G' cyclic true \|Z\| 1` | agrees |
| grp.nilpotent.false-derived-elements-are-commutators-in-class-two | `F2` | `\|G\| 1024 class 2 \|G'\| 64 \|Z\| 64 G/Z [ 2, 2, 2, 2 ] #commutators 36 (0,e12+e34) in G' true is a commutator false = [e1,e2][e3,e4] true` | agrees |
| x.grp.nilpotent.class-two.01 | `[i,j]=-1 true [i^3,j]=-1 true (ij)^2=-1 true i^2j^2=1 true n in 1..8 with (ij)^n=i^n j^n` | `[ 1, 4, 5, 8 ]` | agrees |
| x.grp.nilpotent.class-two.02 | `[x,y]=(0,0,1) true [y,x]=(0,0,-1) true x^n y^n = (n,n,n^2), ` | `(xy)^n = (n,n,n(n+1)/2), n=-6..6: true` | agrees |
| x.grp.nilpotent.class-two.03 | `p=3` | `H(F_p) [\|image\|, \|kernel\|] [ 1, 27 ] M_{p^3} (\|G\|=27) [ 3, 9 ] image = Z = translations by multiples of p: true` | agrees |
| x.grp.nilpotent.class-two.03 | `p=5` | `H(F_p) [\|image\|, \|kernel\|] [ 1, 125 ] M_{p^3} (\|G\|=125) [ 5, 25 ] image = Z = translations by multiples of p: true` | agrees |
| x.grp.nilpotent.class-two.03 | `p=7` | `H(F_p) [\|image\|, \|kernel\|] [ 1, 343 ] M_{p^3} (\|G\|=343) [ 7, 49 ] image = Z = translations by multiples of p: true` | agrees |
| x.grp.nilpotent.class-two.04 | `(a) class<=2 groups of order <=200, p in 3,5,7` | `subgroup generated by {x^p=e} with an element of order not dividing p: 0; (b) D4 = <s, rs> true orders [ 2, 2, 4 ]` | agrees |
| x.grp.nilpotent.class-two.05 | `H(Z/4)` | `\|G\| 64 G/Z [ 4, 4 ] \|G'\| 4; groups of order <=100 with G/Z = C4xC4 [id, \|G'\|]: [ [ [ 64, 18 ], 4 ], [ [ 64, 19 ], 4 ], [ [ 64, 28 ], 4 ] ]` | agrees |
| x.grp.nilpotent.class-two.11 | `p=2 d=2` | `\|G'\| 2 = p^(d(d-1)/2) true G/Z [ 2, 2 ] Z=G' true class 2` | agrees |
| x.grp.nilpotent.class-two.11 | `p=2 d=3` | `\|G'\| 8 = p^(d(d-1)/2) true G/Z [ 2, 2, 2 ] Z=G' true class 2` | agrees |
| x.grp.nilpotent.class-two.11 | `p=3 d=2` | `\|G'\| 3 = p^(d(d-1)/2) true G/Z [ 3, 3 ] Z=G' true class 2` | agrees |
| x.grp.nilpotent.class-two.11 | `p=3 d=3` | `\|G'\| 27 = p^(d(d-1)/2) true G/Z [ 3, 3, 3 ] Z=G' true class 2` | agrees |
| x.grp.nilpotent.class-two.11 | `p=2 d=4` | `\|G'\| 64 = p^(d(d-1)/2) true G/Z [ 2, 2, 2, 2 ] Z=G' true class 2` | agrees |
| x.grp.nilpotent.class-two.11 | `bound \|G'\| <= p^(d(d-1)/2)` | `class-2 groups of order <=100 with G/Z elementary abelian: 208 failures 0` | agrees |
| x.grp.nilpotent.class-two.12 | `(a) class-2 groups of order <=64 with d(G/Z)<=3` | `127 with a non-commutator in G': 0` | agrees |
| x.grp.nilpotent.class-two.13 | `every subgroup normal` | `Q8xC2 true Q8xC3 true Q8xC4 false <(i,c)> normal false (i,c)^(j,e) = (-i,c) true` | agrees |
| grp.nilpotent.dedekind-groups | `non-abelian Dedekind groups of order <=100` | `[ [ 8, 4 ], [ 16, 12 ], [ 24, 11 ], [ 32, 47 ], [ 40, 11 ], [ 48, 46 ], [ 56, 10 ], [ 64, 262 ], [ 72, 11 ], [ 72, 38 ], [ 80, 47 ], [ 88, 10 ], [ 96, 222 ] ] structure [ "Q8", "C2 x Q8", "C3 x Q8", "C2 x C2 x Q8", "C5 x Q8", "C6 x Q8", "C7 x Q8", "C2 x C2 x C2 x Q8", "C9 x Q8", "C3 x C3 x Q8", "C10 x Q8", "C11 x Q8", "C2 x C6 x Q8" ] with class > 2: 0; D4 <s> normal false` | agrees |
| x.grp.nilpotent.class-two.14 | `n in 0..9 with x->x^n an endomorphism` | `D4 [ 0, 1, 4, 5, 8, 9 ] Q8 [ 0, 1, 4, 5, 8, 9 ] H(F3) [ 0, 1, 3, 4, 6, 7, 9 ] M27 [ 0, 1, 3, 4, 6, 7, 9 ]; S3, n in 0..6: [ 0, 1, 6 ]; M27 n=3,6 maps trivial? [ false, false ]` | agrees |
| x.grp.nilpotent.class-two.16 | `(whole line)` | `p=3 \|Aut(H(F_p))\| 432 formula p^3(p-1)^2(p+1) 432` | agrees |
| x.grp.nilpotent.class-two.16 | `(whole line)` | `p=5 \|Aut(H(F_p))\| 12000 formula p^3(p-1)^2(p+1) 12000` | agrees |
| grp.nilpotent.class-two-identities | `/ power-map-in-class-two / class-two-commutator-pairing(5)` | `class<=2 groups of order <=32: 93 failures [identity 1, identities 2-3 (n=-3..6), power map n=0..12, part 5 n=1..12] [ 0, 0, 0, 0 ]` | agrees |
| grp.nilpotent.centre-index-square | `class-2 groups with G' cyclic, order <=100` | `117 failures [square index, even multiplicities, (order<=32) max abelian M >= Z with [G:Z]=[M:Z]^2] [ 0, 0, 0 ]` | agrees |
| x.grp.nilpotent.class-two.15 | `largest abelian subgroup = p^(n+1), read from the 5 lines of` | `eg-extraspecial-from-a-dot-product: (p,n) -> order: (2,1) -> 4, (3,1) -> 9, (2,2) -> 8, (3,2) -> 27, (5,1) -> 25` | agrees |
| x.grp.nilpotent.class-two.17 | `number of classes = p^(2n)+p-1, read from the same 5 lines` | `(p,n) -> [count, formula]: (2,1) -> [5, 5], (3,1) -> [11, 11], (2,2) -> [17, 17], (3,2) -> [83, 83], (5,1) -> [29, 29]` | agrees |

### Discrepancies

None found.

## 08-stability-groups.md

Checked: 35 claims in 28 units. Not CAS-checkable: 2 units (1 definition, 1 prove exercise). Not examined: 13 units. No discrepancy found in 35 claims.

Units without a check (not CAS-checkable and not examined together): `grp.nilpotent.stability-group`, `grp.nilpotent.stability-group-of-two-steps`, `grp.nilpotent.action-on-frattini-quotient`, `grp.nilpotent.stability-group.proof-induct-up-from-the-bottom-term`, `grp.nilpotent.stability-group-nilpotent.proof-three-subgroups-in-the-holomorph`, `grp.nilpotent.stability-group-nilpotent.proof-filter-by-depth`, `grp.nilpotent.stability-group-of-two-steps.proof-record-the-displacement`, `grp.nilpotent.stability-group-coprime.proof-induct-on-the-length-and-take-powers`, `grp.nilpotent.central-automorphisms.proof-commuting-with-conjugation`, `grp.nilpotent.action-on-frattini-quotient.proof-count-lifts-of-a-basis`, `grp.nilpotent.action-on-frattini-quotient.proof-fixed-points-in-each-coset-of-phi`, `x.grp.nilpotent.stability-groups.05`, `x.grp.nilpotent.stability-groups.08`, `x.grp.nilpotent.stability-groups.10`, `x.grp.nilpotent.stability-groups.12`

| Unit | Claim (label printed) | GAP | Verdict |
|---|---|---|---|
| grp.nilpotent.eg-stability-group-of-a-flag | `/ pair n=2 p=2` | `\|St\| 2 = p^(n(n-1)/2) true = upper unitriangular true class 1` | agrees |
| grp.nilpotent.eg-stability-group-of-a-flag | `/ pair n=3 p=2` | `\|St\| 8 = p^(n(n-1)/2) true = upper unitriangular true class 2` | agrees |
| grp.nilpotent.eg-stability-group-of-a-flag | `/ pair n=4 p=2` | `\|St\| 64 = p^(n(n-1)/2) true = upper unitriangular true class 3` | agrees |
| grp.nilpotent.eg-stability-group-of-a-flag | `/ pair n=2 p=3` | `\|St\| 3 = p^(n(n-1)/2) true = upper unitriangular true class 1` | agrees |
| grp.nilpotent.eg-stability-group-of-a-flag | `/ pair n=3 p=3` | `\|St\| 27 = p^(n(n-1)/2) true = upper unitriangular true class 2` | agrees |
| grp.nilpotent.pair-unitriangular-and-inner-d4 | `D4 > Z > 1` | `\|St\| 4 = Inn(D4) true abelian true images of (r,s): [ [ true, true ], [ true, false ], [ false, true ], [ false, false ] ] c_r(s) = r^2 s true Inn(D4) id [ 4, 2 ]` | agrees |
| grp.nilpotent.eg-two-step-stability-groups | `D4>Z>1` | `\|St\| 4 \|Hom(D4/Z,Z)\| 4; A4>V4>1: \|St\| 4 = inner by V4 true #maps 64 #crossed homs 4 \|Hom(C3,V4)\| 1` | agrees |
| grp.nilpotent.eg-central-automorphisms-of-small-groups | `\|Aut_c\|, = Inn, \|Hom(G/G',Z)\|` | `D4 [ 4, true, 4 ] Q8 [ 4, true, 4 ]; C2xC2, C3xC3: \|Aut_c\| [ 6, 48 ] \|Hom(G,G)\| [ 16, 81 ] #f in M2(Fp) with 1+f invertible [ 6, 48 ]; S3: \|Aut\| 6 all inner 6 \|Aut_c\| 1` | agrees |
| grp.nilpotent.eg-q8-on-its-frattini-quotient | `Phi = Z true tau bijective true order 3 tau(k)=i true tau(-1` | `)=-1 true \|Aut\| 24 \|K\| 4 K = Inn true image order 6 swap i<->j automorphism true` | agrees |
| grp.nilpotent.eg-aut-of-c2-x-c4 | `\|Aut\| 8 abelian false class 2 Omega,Phi orders [ 4, 2 ] Phi ` | `= <2x> true all automorphisms stabilise G>Omega>Phi>1: true ab(x)=x+y, ba(x)=3x+y: [ [ true, true ] ]` | agrees |
| grp.nilpotent.false-trivial-on-n-and-quotient-is-trivial | `C4 inversion` | `fixes x^2 true in St(C4>C2>1) true; C2xC2 map in St(G > C2x0 > 0) true not identity true bijective true` | agrees |
| grp.nilpotent.false-trivial-on-centre-coprime | `(whole line)` | `tau fixes Z(Q8) elementwise true order 3 stabilises Q8>Z>1 false` | agrees |
| grp.nilpotent.false-series-preserving-is-nilpotent | `Aut(C2xC2) [ 6, 1 ] nilpotent false; C2^3 > <e1> > 0 preserving` | `order 24 nilpotent false id [ 24, 12 ]` | agrees |
| grp.nilpotent.false-stability-group-abelian | `U3(F2)` | `order 8 abelian false #order4 2 #order2 5 id [ 8, 3 ] (D4 = [8,3]) A2 = 1+cE13 = G' true` | agrees |
| grp.nilpotent.false-trivial-on-frattini-quotient | `C4 inversion in K` | `true; inner automorphisms of D4 in K: true` | agrees |
| grp.nilpotent.false-two-steps-are-homomorphisms | `S3>A3>1` | `\|St\| 3 = inner by A3 true \|Hom(C2,C3)\| 1 #crossed homs 3` | agrees |
| grp.nilpotent.false-central-automorphisms-homomorphic-to-hom | `C3` | `inversion central, f_a(g) = g^-1 a(g) = g: true` | agrees |
| x.grp.nilpotent.stability-groups.01 | `(a)-(e) [order, id]` | `[ [ 2, [ 2, 1 ] ], [ 2, [ 2, 1 ] ], [ 4, [ 4, 2 ] ], [ 8, [ 8, 3 ] ], [ 4, [ 4, 2 ] ] ] (d) St = Aut(D4) true` | agrees |
| x.grp.nilpotent.stability-groups.02 | `(whole line)` | `\|St(H>H'>1)\| 9 inner 9 \|Inn\| 9 H' = Z true` | agrees |
| x.grp.nilpotent.stability-groups.03 | `(whole line)` | `(b) x->x^3 on C11 has order 5 OrderMod(3,11) 5 (d) Aut(C2xC2) abelian false` | agrees |
| x.grp.nilpotent.stability-groups.04 | `\|St(D4>N>1)\| 4 images of s are r^k s` | `[ 0, 1, 2, 3 ] fix r true cyclic true \|Hom(C2,C4)\| 2 #crossed 4` | agrees |
| x.grp.nilpotent.stability-groups.06 | `non-abelian groups of order <=16 with a central non-inner automorphism` | `[ [ 12, 1 ], [ 12, 4 ], [ 16, 3 ], [ 16, 4 ], [ 16, 6 ], [ 16, 7 ], [ 16, 8 ], [ 16, 9 ], [ 16, 11 ], [ 16, 12 ], [ 16, 13 ] ]; D6 beta: bijective true central true inner false; Dic3 c->c, t->t^-1: bijective true central true inner false \|Z(A4)\| 1` | agrees |
| x.grp.nilpotent.stability-groups.07 | `[d, \|Aut\|, bound, \|K\|, \|image\|]` | `[ [ 1, 4, 4, 4, 1 ], [ 2, 8, 24, 4, 2 ], [ 3, 168, 168, 1, 168 ], [ 2, 8, 24, 4, 2 ], [ 2, 24, 24, 4, 6 ], [ 2, 16, 96, 8, 2 ] ]` | agrees |
| x.grp.nilpotent.stability-groups.09 | `p=2 dims [ 3, 1, 0 ]` | `\|St\| 4 formula 4` | agrees |
| x.grp.nilpotent.stability-groups.09 | `p=2 dims [ 3, 2, 0 ]` | `\|St\| 4 formula 4` | agrees |
| x.grp.nilpotent.stability-groups.09 | `p=2 dims [ 4, 2, 0 ]` | `\|St\| 16 formula 16` | agrees |
| x.grp.nilpotent.stability-groups.09 | `p=2 dims [ 4, 3, 1, 0 ]` | `\|St\| 32 formula 32` | agrees |
| x.grp.nilpotent.stability-groups.09 | `p=3 dims [ 3, 1, 0 ]` | `\|St\| 9 formula 9` | agrees |
| x.grp.nilpotent.stability-groups.09 | `p=2 dims [ 4, 2, 1, 0 ]` | `\|St\| 32 formula 32` | agrees |
| x.grp.nilpotent.stability-groups.11 | `(c) \|G\| 21 id [ 21, 1 ] [x,y] = x^3 true G' = <x> true alpha` | `automorphism true order 2 identity on G/G' true gamma3 = gamma2 true` | agrees |
| grp.nilpotent.stability-group-nilpotent | `/ stability-group-coprime / central-automorphisms sweep over` | `the nilpotent groups (and the others for Aut_c) of order <=32 with \|Aut\| <= 400 (126 groups), chain = lower central series: failures [subgroup, class <= steps-1, primes of \|St\| divide \|G\|, normal in Aut, Ex 11(b), Aut_c = C(Inn) and \|Aut_c\| <= \|Hom(G/G',Z)\|] [ 0, 0, 0, 0, 0, 0 ]` | agrees |
| x.grp.nilpotent.stability-groups.13 | `Sylow p of GL(n,p), (n,p) in (2,2),(3,2),(4,2),(2,3),(3,3),(2,5)` | `[order, p^(n(n-1)/2), class] [ [ 2, 2, 1 ], [ 8, 8, 2 ], [ 64, 64, 3 ], [ 3, 3, 1 ], [ 27, 27, 2 ], [ 5, 5, 1 ] ]` | agrees |
| x.grp.nilpotent.stability-groups.14 | `\|Aut(C_2^a x C_2^b)\| for (a,b) = (1,2),(1,3),(2,3),(1,4),(2,4)` | `[ 8, 16, 128, 32, 256 ] 2-groups: [ true, true, true, true, true ]; a=b=1,2,3: [\|Aut\|, 3 divides] [ [ 6, true ], [ 96, true ], [ 1536, true ] ] matrix [[0,-1],[1,-1]] order mod 2^a (a=1..4): [ 3, 3, 3, 3 ]` | agrees |
| x.grp.nilpotent.stability-groups.15 | `(c) -I and diag(1,-1) are = I mod 2 with order 2` | `[ 2, 2 ] \|GL(2,3)\| 48` | agrees |
| grp.nilpotent.stability-group-coprime.proof-fixed-points-in-each-coset | `comparison` | `z = a(e4) - e4 = e3 true a^2(e4) = e4 + 2e3 + e2 true <> e4 + 2e3 true` | agrees |

### Discrepancies

None found.
