# series: findings

Cluster: `lessons/groups/series/`, lessons 01 to 07. The GAP code is `series.g` in this directory; run it with `timeout 900 gap -q series.g < /dev/null`. The last full run took 193 s of CPU time (3 min 38 s of wall time on a shared machine) and exited with code 0. Lines that end in `[n s]` took more than 3 s; lines that start with `[t]` print the running CPU time in milliseconds.

**Summary.** No discrepancy was found in any of the seven lessons. No `checks/*.py` script disagrees with its lesson on any value compared. Every value GAP printed agrees with the lesson text once the lesson's conventions are applied.

**How to read the counts.**

- *Claims* is the number of check lines GAP prints for the lesson (249 in all). Each line was compared with the text by hand. Most lines carry several values, so this is a lower bound on the values compared.
- *Units* counts the units with at least one value that GAP recomputed.
- *Not CAS-checkable* counts definitions, general theorems that were not swept, all proofs, `prove` exercises whose only content is the proof, order-lines and fill-step exercises whose point is logical, and units about infinite groups ($\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{Q}/\mathbb{Z}$, $D_\infty$, $\mathrm{FAlt}(\mathbb{N})$, vector spaces in general).
- Units skipped because they are trivial are named separately as "not checked, trivial".
- For `explore` exercises and for `prove` exercises with a concrete instance, only the concrete values were recomputed.

**Unit ids.** In the tables, `eg-x` and `false-x` stand for `grp.series.eg-x` and `grp.series.false-x`, `Ex n` for `x.grp.series.<lesson-slug>.n`, and `pair` for the lesson's pair unit.

**Conventions, as in `README.md`.**

- The lesson's $D_n$ has order $2n$. `Dn(n)` builds it on $n$ points with $r = (1, \dots, n)$ and $s$ the reflection fixing $1$; for $n = 4$ this is $r = (1,2,3,4)$, $s = (2,4)$.
- Lessons compose permutations right to left, so the lesson's product $xy$ is GAP's `y*x` (helper `LP`), and the lesson's $g x g^{-1}$ is GAP's `x^g` (helper `LConj`).
- Composition factors are named by `IdGroup`: `[2,1]` is $C_2$, `[4,2]` is $V_4$, `[60,5]` is $A_5$.
- The number of composition series $c(G)$ is counted by recursion over `MaximalNormalSubgroups` (`NrCompSeries`). "Exactly one composition series" is tested by `UniqueCS` (one maximal normal subgroup at every step), which avoids the exponential count.
- Defects are computed from the normal closure series (`NCSeries`, `Defect`; `fail` means not subnormal).
- In lesson 04 the grid term $H_{i,j} = H_{i+1}(H_i \cap K_j)$ is formed with `ClosureGroup`.
- In lesson 07, $W$-subgroups are the subgroups mapped into themselves by every given endomorphism (`WSubs`); vector-space examples are computed with `Subspaces` over $\mathbb{F}_p$.

**Sweeps.** A sweep over `AllSmallGroups` is evidence for a general statement, not a proof of it. The range of each sweep is in its lesson's table. Several sweeps were first run over a wider range and then cut to keep `series.g` short; the wider runs, made during this audit and not part of `series.g`, also found no failure:

- lesson 01, Exercise 8 and the coprime-index theorem: orders 1 to 48 (4924 cases);
- lesson 03, Exercise 13: orders 1 to 20 (107855 cases); Exercise 15: orders 2 to 40;
- lesson 05, Exercise 2(a) and Exercise 14: orders 1 to 48;
- lesson 06, part 2 of `composition-factors-of-abelian-and-dihedral-groups`: orders 2 to 200;
- lesson 04, Exercise 13, the search beyond the lesson for a smaller example: orders 1 to 40 (none found; the lesson does not claim one).

**Script disagreements.** The seven `checks/*.py` scripts were read only after the claims had been taken. All of them run and pass. In all seven, every `assert` with a literal expected value (a count, a list of orders, a list of factor names) was compared with the GAP output. Examples of the values compared (for example $c(D_n)$ for $n = 1, 2, 3, 4, 6, 8, 12, 16$, the counts $315$, $186$, $108$, $9$, the numbers $14$ and $[4, 5, 5]$ for $S_3 \times S_3$, the pair $(12, C_{12}, A_4)$ of lesson 06 Exercise 6) were compared with the GAP output, and none disagrees. Every unit marked `check=...script` in a lesson is reported `ok` by its script. The scripts also report `ok` for some units that are not marked `script`, often with a note such as "instances only" (for example lesson 05 Exercises 15 to 17, lesson 07 Exercise 17). This is the safe direction and is not counted as a disagreement.

**Typos and ids noticed in passing.** None wrong. A search for doubled words found only doubled letters inside formulas. Every `[[...]]` reference in the seven lessons (other than `tech.*`) was resolved against all unit ids under `lessons/groups/`. The 36 that do not resolve there are all planned: each appears in a cluster's `plan.yaml` or in `lessons/blueprint/*.yaml`. Examples are `grp.series.chief-series`, `grp.series.chain-conditions`, `grp.series.fitting-lemma`, `grp.series.krull-remak-schmidt` and `grp.zoo.infinite-dihedral`. They are forward references, not wrong ids.

**Not checked, with reasons.**

- Lesson 06, Exercise 14: groups whose composition factors are $A_5, A_5$ have order 3600, which the SmallGroups library does not enumerate. Only $|\mathrm{Aut}(A_5)| = 120$ and the counts $24$ and $20$ of elements of orders $5$ and $3$ in $A_5$ were computed.
- Lesson 06, `false-same-order-same-composition-factors`: the lesson leaves the fact that $PSL_3(\mathbb{F}_4)$ has no element of order 15 to the cluster on linear groups. GAP gives the element orders $1, 2, 3, 4, 5, 7$, which agrees.
- Two computations did not finish in the first runs and were replaced by equivalent tests:
  - lesson 06, Exercise 5(d): counting $c(G \times H)$ directly for all pairs of non-trivial groups of order at most 8 did not finish (for $C_2^3 \times C_2^3 \cong C_2^6$ the count is $1 \cdot 3 \cdot 7 \cdot 15 \cdot 31 \cdot 63 = 615195$, and the recursion visits every series). It was replaced by "$G \times H$ has at least two maximal normal subgroups", which is equivalent to $c(G \times H) \ge 2$ for finite groups.
  - lesson 06, `false-unique-composition-series-implies-cyclic`, the sweep over abelian groups to order 200: counting with `NrCompSeries` did not finish. It was replaced by `UniqueCS`, which decides $c(G) = 1$ without counting.
- No other computation was dropped.

## 01-subnormal-series.md

Checked: 41 claims in 22 units. Not CAS-checkable: 13 units (2 definitions, `normal-closure-series` as a general theorem, 5 proofs, Ex 3 fill-step, Ex 6 and Ex 11 prove, Ex 9 order-lines, Ex 13 on $D_\infty$).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | $rsr^{-1} = r^2 s = (1\,3)$; normal closure series of $\langle s \rangle$ in $D_4$ has orders $8, 4, 2$, defect 2; $\langle (1\,2) \rangle$ is not subnormal in $S_3$ | `[8,4,2]`, defect 2; `fail` | agrees |
| eg-series-of-s4, eg-equivalent-series | factors $C_2, C_3, C_2, C_2$; not a normal series; the equivalent series of $C_6$ and $D_4$ | recomputed | agrees |
| eg-subnormal-subgroups-of-d4 | 10 subgroups, 6 normal, 4 of defect 2; every subgroup of $Q_8$ normal | 10, 6, 4; true | agrees |
| eg-subnormal-sylow | in $D_6$ the Sylow 2-subgroup $\{e, s, r^3, r^3 s\}$ is not subnormal, normal closure $D_6$ | recomputed | agrees |
| false-every-subgroup-subnormal | least witness $S_3$, order 6 | no witness below order 6 | agrees |
| false-subnormal-defect-at-most-two | defect 3 for $\langle s \rangle$ in $D_8$; none above 2 below order 16 | max defect 2 for orders 1..15; 2 groups of order 16 with defect 3 | agrees |
| false-image-of-subnormal-is-subnormal, false-coprime-normal-without-subnormal, false-subnormal-prime-power-index-normal | witnesses meet the hypotheses and fail the conclusion | recomputed | agrees |
| `subnormal-closure-properties` part 3, Wielandt join | intersection defect at most the larger defect; join of subnormal subgroups subnormal | sweep orders 1..30, 16195 cases, no failure | agrees |
| `subnormal-coprime-index-normal`, Ex 8(a),(c) | a subnormal subgroup of index coprime to its order is normal; the true-false answers of 8(a),(c) | sweep orders 1..24 (class representatives), 666 cases, no failure | agrees |
| Ex 1 | orders $24, 4, 2$, defect 2; $\langle(1\,2\,3)\rangle$-series not subnormal; $(1\,2\,3)$ conjugated by $(1\,2)(3\,4)$ is $(1\,4\,2)$ | recomputed | agrees |
| Ex 7(a),(c) | subnormal in $G$ implies subnormal in every $K$ between; conjugates keep the defect | sweep orders 1..24, subgroup class representatives: true | agrees |
| Ex 2, Ex 7(b), Ex 8(b) | $|HK| = 4$, $s \cdot rs = r^3$, $r^2 \notin HK$; the join is $D_4$ | recomputed | agrees |
| Ex 4 | only $D_4$ = SmallGroup(8,3) among orders at most 8 | `[8,[3]]` | agrees |
| Ex 5 | subnormal subgroups: $S_4$ 7, $A_4$ 6, $D_6$ 7 (all normal, 16 subgroups), $Q_8$ all | recomputed | agrees |
| Ex 10 | $\langle s \rangle$ has defect $k$ in $D_{2^k}$, $k = 1..6$; p-group sweep | `[1..6]`; 3226 cases, no failure | agrees |
| Ex 12 | series for $n = 4, 6, 8, 12$; conjecture (defect finite iff $n = 2^k$) | agrees for $n = 2..64$ | agrees |
| Ex 14 | subnormal subgroups of $S_5$ are $1, A_5, S_5$ | recomputed | agrees |
| Ex 15 | all subgroups subnormal iff nilpotent | sweep orders 1..63, no mismatch | agrees |

### Discrepancies

None. No discrepancy was found in 41 claims.

## 02-series-and-refinements.md

Checked: 43 claims in 22 units. Not CAS-checkable: 19 units (definition, 4 general theorems, 6 proofs, `false-every-series-has-an-unrefinable-refinement` and `false-series-class-passes-to-quotients-without-quotient-closure` on $\mathbb{Z}$, Ex 7, 11, 12, 16 prove, Ex 8 fill-step, Ex 9 order-lines). Parts not checked: Ex 14(b), whose witness is $\mathbb{Q}$; Ex 6(a) and 6(b), trivial (a bijection of isomorphic factors matches trivial factors with trivial ones; a chain of normal subgroups of $G$ is a normal series).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair, eg-series-of-z12 | the two chains of $\mathbb{Z}/12$ and their factors; 8 series, the refinement relation and equivalence classes | recomputed | agrees |
| eg-normal-and-subnormal-series-of-d4, eg-series-induced-from-s4, eg-splicing-in-s4, eg-classes-of-groups | induced orders $8, 4, 4, 1$ and $6, 3, 1, 1$; $(1\,2)(3\,4)$ conjugated by $(1\,3)$ is $(1\,4)(2\,3)$ | recomputed | agrees |
| false-factors-determine-the-group | least order with two groups sharing a factor list is 4 | `[4,6,8]` up to order 8 | agrees |
| false-subnormal-series-is-normal-series | least order 8 | `[8]` | agrees |
| false-normal-series-class-closed-under-extensions | $A_4$ has no normal series with cyclic factors | false | agrees |
| false-equivalent-series-have-isomorphic-terms, false-induced-series-has-the-same-length, false-series-class-passes-to-subgroups-without-subgroup-closure | witnesses | recomputed | agrees |
| Ex 1 | $V_4$ 4 series (4 normal), $S_3$ 2/2, $D_4$ 12/8 | recomputed | agrees |
| Ex 2 | (a),(d),(e) subnormal with the stated factor orders; (b),(c) not | recomputed | agrees |
| Ex 3 | induced orders $4, 2, 2, 1, 1$ and $6, 3, 1, 1, 1$ | recomputed | agrees |
| Ex 4, Ex 5 | the four groups of order 30; groups with factors $C_4, C_2$ and $C_2, C_4$ from the top | recomputed | agrees |
| Ex 6(c), Ex 10 | the inserted term breaks normality; the spliced series is not normal | recomputed | agrees |
| Ex 6(d) | refinements of a series with abelian factors have abelian factors | sweep orders 1..12, all pairs of subnormal series: true | agrees |
| Ex 14(a),(c) | (a) prime-order factors pass to subgroups and quotients; (c) $N$ and $G/N$ cyclic gives a normal series with cyclic factors | sweep orders 1..48; (c) tested as `IsSupersolvableGroup`: true | agrees |
| Ex 13 | chief factors of $p$-groups have order $p$ | sweep over all groups of orders 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 49, 81: true | agrees |
| Ex 15 | $c(1..12) = 1,1,1,2,1,3,1,4,2,3,1,8$; recursion; $2^{k-1}$; squarefree $1, 3, 13, 75$; $c(12) = c(18) = c(20) = 8$, $c(36) = c(100) = 26$; the conjecture on exponent multisets; the inequality | recursion to 60, conjecture to 2000, inequality to 500 | agrees |

### Discrepancies

None. No discrepancy was found in 43 claims.

## 03-composition-series.md

Checked: 38 claims in 23 units. Not CAS-checkable: 22 units (definition, 5 general theorems, 9 proofs, eg-infinite-simple-group, eg-groups-without-composition-series, false-every-group-has-a-composition-series and false-subgroups-inherit-composition-series on infinite groups, Ex 14 and 16 on infinite groups, Ex 9 order-lines). Parts not checked: Ex 6(b), whose witness is infinite, and Ex 6(c), which is about infinite groups (every finite group satisfies it).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | refined chain of $\mathbb{Z}/12$, factors $C_2, C_2, C_3$ | recomputed | agrees |
| eg-cyclic-groups, `composition-series-of-cyclic-groups` | $c(C_6) = 2$, $c(C_{12}) = 3$, $c(C_8) = 1$; the multinomial formula | formula holds for $n \le 200$ | agrees |
| eg-s3-a4-s4, eg-s5 | $c = 1, 3, 3, 1$ for $S_3, A_4, S_4, S_5$; the normal subgroups and factors | recomputed | agrees |
| false-composition-series-is-unique, false-unrefinable-series-is-a-composition-series | $V_4$ has 3; counts for orders 1..4 | recomputed | agrees |
| false-maximal-normal-subgroup-is-a-maximal-subgroup, false-length-is-the-number-of-prime-factors | least order 60 in both | `[60]` for orders up to 60 | agrees |
| Ex 1, 2, 3 | $V_4$ 3, $C_{30}$ 6; $D_4$ 7, $Q_8$ 3, $D_6$ 4 with the second terms stated; $S_4$ 3 of 3 through $V_4$; $D_6 > \langle r \rangle > Z > 1$ | recomputed | agrees |
| Ex 4 | all five groups of order 12 have factors $C_2, C_2, C_3$; $S_5$ and $A_5 \times C_2$ have centres 1 and 2; 3 groups of order 120 with factors $C_2, A_5$ | recomputed | agrees |
| Ex 5 | $(1\,3)(1\,2)(1\,3) = (2\,3)$ | recomputed | agrees |
| Ex 7, Ex 8 | $S_3$; $S_5, S_6, S_7$ have one each | recomputed | agrees |
| Ex 10 | abelian groups: maximal normal = prime index | sweep orders up to 100 | agrees |
| Ex 11, Ex 12 | $c(C_{72}) = 10$; $c(C_p \times C_p) = p + 1$; $p$-groups have length $n$ | recomputed; $p$-group sweep to 243 except 64, 128 | agrees |
| Ex 6(a),(d) | quotients have composition series of length $l(G) - l(N)$; $l(G \times G) = 2\,l(G)$ | sweep orders 1..30: true | agrees |
| Ex 13 | the statement of the exercise for every composition series, normal subgroup and index | sweep orders 1..12, 1929 cases, no failure | agrees |
| Ex 15, Ex 17 | the three bottom terms of $S_4$; sweep orders 2..30; $n \in \{4, 8, 16\}$ for $n \le 24$ | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 38 claims.

## 04-schreier-refinement.md

Checked: 31 claims in 16 units. Not CAS-checkable: 20 units (definition, 4 general theorems, 7 proofs, eg-grid-in-z, Ex 4, 5, 6, 8, 11, 14 prove, Ex 15 order-lines). Not checked, trivial: Ex 7 (its witness is the $V_4$ pair of `false-two-series-have-a-common-refinement`, which is checked).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | grids for $\mathbb{Z}/12$ and $S_4$ | term orders and factors recomputed | agrees |
| eg-grid-in-d4 | $H^*$ orders $8,8,8,4,2,1,1$, $K^*$ orders $8,8,4,4,2,1,1$ | recomputed | agrees |
| eg-unrefinable-chains-in-s4 | maximal chains with index multisets $\{2,2,2,3\}$ and $\{2,3,4\}$ | 44 chains, these two multisets | agrees |
| false-two-series-have-a-common-refinement, false-equivalent-refinements-match-in-order | $V_4$ and $\mathbb{Z}/6$ witnesses | recomputed | agrees |
| false-grid-refinements-have-no-repetitions | least order 4 | `[4,6,8]` up to order 8 | agrees |
| false-maximal-chains-of-subgroups-have-equal-length | $A_4$ is the only group of order at most 12 with two lengths; the 19 groups of order below 12 are supersolvable | recomputed | agrees |
| false-isomorphic-factors-are-projective | projectivity classes in $C_4$; in $V_4$ the quotients of order 2 form one class | recomputed | agrees |
| Ex 1, 2, 3, 9, 10 | grids and cells; $A_5 > A_4 > 1$ not subnormal | recomputed | agrees |
| Ex 12 | condition matches for $N < 49$; least $N$ is 24 with $\{4, 6\}$; (b); the cell-order formula for $N \le 24$ | recomputed | agrees |
| Ex 13 | $A_5$ has 59 subgroups; index multisets $[2,2,3,5]$, $[2,3,10]$, $[2,5,6]$, $[3,4,5]$ | recomputed | agrees |
| Ex 16 | refinements with 2 and 3 strict steps; modular law gives 2 against 4 | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 31 claims.

## 05-jordan-holder.md

Checked: 33 claims in 23 units. Not CAS-checkable: 25 units (6 theorems, the definition, 12 proofs, eg-integers-no-composition-series, Ex 7 order-lines, Ex 8 fill-step, Ex 9, 12, 13 prove). Not checked, trivial: false-unrefinable-series-are-equivalent (its witness is $C_2$).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | $c(C_{12}) = 3$; $D_4$ has 7 series with 5 distinct third terms; $c(C_8) = 1$ | recomputed | agrees |
| eg-composition-factors-of-standard-groups | factors of $D_n$, $Q_8$, $S_3$, $A_4$, $S_4$, $S_5$; $C_2 \times A_5$ with 4 normal subgroups, 2 series | recomputed | agrees |
| eg-diamonds-in-d4-and-c6, eg-c60-and-a5, eg-groups-of-order-8 | $c(C_{60}) = 12$; involution counts 1, 3, 5, 1, 7 | recomputed | agrees |
| false-same-composition-factors-implies-isomorphic, false-every-order-of-factors-occurs | least order 4; only $S_3$ among orders at most 8 misses an ordering | recomputed | agrees |
| false-subgroup-factors-among-group-factors, false-composition-length-monotone | all groups of order below 60 solvable; $A_5$ and $\langle(1\,2)(3\,4)\rangle$; sweep orders 1..40 | recomputed | agrees |
| false-all-factors-c2-implies-abelian, false-same-length-series-are-equivalent | $D_4$, $Q_8$; $C_4 \times C_2$, $D_4$, $Q_8$; 9 groups of order at most 7 | recomputed | agrees |
| Ex 1, 3, 4, 5 | factor lists; the bijections $(2,0,1)$ and $(0,2,1)$, $(2,0,1)$; $GL_2(\mathbb{F}_3)$ of order 48, factors $C_2^4, C_3$; $\{C_6, S_3\}$, $\{C_4, V_4\}$, $S_5$ and $C_2 \times A_5$ | recomputed | agrees |
| Ex 2 | (b) witness $C_2 \times C_4$; (a) sweep orders 1..30 | recomputed | agrees |
| Ex 6, 10, 11 | the diamond in $C_6$; $l(A_5) = 1$ against $\Omega(60) = 4$; verdicts, with sweep to 60 for (c) | recomputed | agrees |
| Ex 14 | subgroups and quotients of supersolvable groups are supersolvable | sweep orders 1..32 | agrees |
| Ex 15, 16 | instances; $S_3 \times S_3$; sweep orders 1..32 | recomputed | agrees |
| Ex 17 | the $n < 60$ with $\gcd(n, \varphi(n)) = 1$; uniqueness criterion | list identical; criterion holds for $n \le 200$ | agrees |

### Discrepancies

None. No discrepancy was found in 33 claims.

## 06-composition-factors-in-practice.md

Checked: 38 claims in 28 units. Not CAS-checkable: 11 units (the definition `extension-problem`, 10 proofs). Exercise 14 is checked only in part (see "Not checked").

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | $SL_2(\mathbb{F}_3)$: trace counts 6, 9, 9 with the stated orders; one involution; one maximal normal subgroup $Q$; 3 series, all ending in the centre; $S_4$: 3 series, 9 involutions | recomputed | agrees |
| composition-factors-of-symmetric-groups | lengths and $c(S_n)$, $c(A_n)$ for $n \le 7$; $A_n$ simple for $n = 5..8$ | recomputed | agrees |
| composition-factors-of-abelian-and-dihedral-groups | solvable groups have factors $C_p$ over the primes of the order | sweep orders 2..120 | agrees |
| counting-composition-series | $c(C_2^n) = 1, 3, 21, 315, 9765$; $c(C_3^n) = 1, 4, 52$; the coprime product formula | 67 pairs, holds | agrees |
| unique-composition-series, groups-with-given-small-factors | (c) iff unique series, orders 1..40; number of groups of order $pq$; the five groups of order 12 | recomputed | agrees |
| eg-flags-in-c2-cubed, eg-three-groups-with-factors-c2-and-a5 | 7 lines, 7 planes, 21 series, $168/8$; $c = 2, 1, 1$, involutions 31, 25, 1 | recomputed | agrees |
| five false statements | $n = 4$ and $n = 2$; least order 60; $S_3$; $C_4$ and $V_4$, order-12 counts 3, 4, 2, 9; $S_3 \times S_3$ has 14 with maximal normal subgroups carrying 5, 5, 4 | recomputed | agrees |
| Ex 1, 2, 3, 15 | factor lists; $GL_2(\mathbb{F}_4)$: 180, centre 3, factors $C_3, A_5$, 2 series; the counts of Ex 3; $315, 186, 108, 4$ | recomputed | agrees |
| Ex 4, 5, 6 | $2p + 1$; the four verdicts; $C_{12}$ and $A_4$ at order 12; $D_9$ at order 18, the others 5 and 4; $C_5 \rtimes C_4$ | recomputed | agrees |
| Ex 7, 8, 9, 10, 11 | $A_4$; groups of order $p^2$; sweeps for (c) of Ex 5, Ex 7, Ex 10 and Ex 11 | recomputed | agrees |
| Ex 12 | $c(D_n)$ for $n = 1..8$ is $1, 3, 1, 7, 1, 4, 1, 15$; $c(D_{12}) = 11$, $c(D_{16}) = 31$; recursion and closed formula for $n \le 48$; $c(D_n) = 1$ exactly for odd prime powers | recomputed | agrees |
| Ex 13, 14 | $c(S_n \times C_2) = 4$ for $n = 5, 6$; $|\mathrm{Aut}(A_5)| = 120$ | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 38 claims.

## 07-groups-with-operators.md

Checked: 25 claims in 22 units. Not CAS-checkable: 19 units (2 definitions, 4 general theorems, 7 proofs, false-abelian-with-operator-composition-series-is-finite on $\mathbb{Q}$, Ex 3, 4, 5 prove, Ex 11 fill-step, Ex 14 order-lines). Parts of Ex 6: (c) and (e) are checked by their witnesses, (b) by the `special-cases-of-operators` sweep; (a) and (d) are not checked, trivial (each follows from the definitions in one line); (f) has the witness $\mathbb{Q}$.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair | $V_4$ has 5 subgroups, 3 series; $t a t^{-1} = c$, $t c t^{-1} = b$, $t b t^{-1} = a$; only $1$ and $V_4$ are $A_4$-invariant | recomputed | agrees |
| eg-v4-under-conjugation | $S_4$-invariant: $1$, $V_4$; in $D_4$, $K$ has invariant subgroups $1$, $\langle r^2 \rangle$, $K$; one series; trivial action on both factors | recomputed | agrees |
| eg-modules | $\mathbb{Z}/12$: every subgroup is a $\mathbb{Z}$-subgroup; $\mathbb{F}_2^2$ under the 16 matrices has 2 invariant subspaces of 5 | recomputed | agrees |
| eg-chief-series-of-s4 | one chief series $S_4 > A_4 > V_4 > 1$; three composition series ending in $\langle a \rangle$, $\langle b \rangle$, $\langle c \rangle$ | recomputed | agrees |
| eg-maps-that-are-not-operators | $(xy)^2 = (1\,2\,3)$; $\mu$ preserves $A$ and $B$ but not $AB$, and is not additive | recomputed | agrees |
| false-operator-simple-means-simple | $V_4$ least; $c_t$ alone suffices; $C_4$ has a fully invariant subgroup of order 2 | among orders up to 8 only $V_4$ and $C_2^3$ are $\mathrm{End}$-simple and not simple | agrees |
| false-every-subgroup-is-admissible | $\tau$-subgroups $0$, diagonal, whole group; kernel of $p$ moved by $\tau$; every subgroup of $C_1..C_4$ fully invariant | recomputed | agrees |
| false-operator-length-equals-composition-length | lengths 1, 2 and 3, 4 | recomputed | agrees |
| false-isomorphic-operator-groups-are-operator-isomorphic | the identity on $C_2$ is not a $W$-map; $w$ trivial on $G/A$, identity on $G/B$; $A$, $B$ not $W$-simple | recomputed | agrees |
| `special-cases-of-operators` | fully invariant $\subseteq$ characteristic $\subseteq$ normal; Inn-subgroups = normal | sweep orders 1..12 | agrees |
| Ex 1 | (a) $1$, $\langle c \rangle$, $V_4$; (b) the six normal subgroups; (c) six of eight, excluding $\langle (1,0) \rangle$, $\langle (1,1) \rangle$ | recomputed | agrees |
| Ex 2 | one series in (a), (b), (c); two in (d); $A_4$ and $S_4$ induce 3 and 6 permutations of $\{a, b, c\}$; the actions on the factors | recomputed | agrees |
| Ex 6(c), 7(b), 12(c), 13 | $D_4$ witness; $S_3$ squaring; $A_3$ inverted, submodules $0$, $N$; $A_4$ witness | recomputed | agrees |
| Ex 8 | $T$ cycles the 7 non-zero vectors, characteristic polynomial $X^3 + X + 1$; only $C_2^3$ among order 8 | recomputed | agrees |
| Ex 9 | 36 endomorphisms, 8 automorphisms; fully invariant $1$, $\langle r^2 \rangle$, $D_4$; characteristic adds $\langle r \rangle$; the two maps; (b) order 4 with $V_4$; only $D_4$ at order 8 | recomputed | agrees |
| Ex 10(c) | invariant lines 1, 0, 2 over $\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{F}_5$; eigenvectors $(1,3)$, $(1,2)$; line $(1,1)$ over $\mathbb{F}_2$ | recomputed | agrees |
| Ex 15 | $p = 3$: four $\tau$-subgroups, two series, actions crosswise; $p = 2$: three, one series, identity on both factors | recomputed | agrees |
| Ex 16, Ex 17 | chief length at most composition length (orders 1..100), equality iff a composition series is normal (orders 1..24); chief factors of $p$-groups of order $p$ and central (to 243 except 64, 128) | sweeps | agrees |

### Discrepancies

None. No discrepancy was found in 25 claims.
