# foundations: findings

Cluster: `lessons/groups/foundations/`, lessons 01 to 12. The GAP code is `foundations.g` in this directory; run it with `timeout 900 gap -q foundations.g < /dev/null`. The last full run took 136 s and exited with code 0. While GAP reads the file it prints a few "Unbound global variable" syntax warnings. They come from helpers that are defined further down the file, and they do no harm.

**Summary.** No discrepancy was found in any of the twelve lessons. No `checks/*.py` script disagrees with its lesson on any value compared. Every value GAP printed agrees with the lesson text once the lesson's own conventions are applied.

**How to read the counts.**

- *Claims* is the number of check lines GAP prints for the lesson. Each line was compared with the text by hand.
  - Many lines carry several values, so this is a lower bound on the values compared.
- *Units* counts the units with at least one value that GAP recomputed.
- *Not CAS-checkable* counts these units:
  - definitions;
  - general theorems that were not swept, and all proofs;
  - `prove` exercises;
  - units about infinite groups or sets, such as $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{R}$, $\mathbb{N}$ or the dyadic rationals;
  - purely logical steps.
- Units skipped because they are trivial are named separately as "not checked: trivial".
- For an `explore` exercise, only its concrete values were recomputed.

**Unit ids.** Unit ids are shortened in the tables:

- `false-x` and `eg-x` stand for `grp.foundations.false-x` and `grp.foundations.eg-x`;
- `Ex n` stands for `x.grp.foundations.<lesson-slug>.n`;
- `pair` is the lesson's pair unit.

**Conventions, as in `README.md`.**

- Lessons compose right to left, so the lesson's product $xy$ is GAP's `y*x`; the helper is `LP(x, y)`.
- The lesson's $D_n$ is GAP's `DihedralGroup(2*n)`.
- Maps of $\{1, \dots, n\}$ are value lists composed by `Comp`.
- Affine maps $x \mapsto ux + v \bmod p$ are built by `Aff`.

**Sweeps.** A sweep over `AllSmallGroups` is evidence for a general statement, not a proof of it. The range of each sweep is given in its lesson's table.

**Script disagreements.** The 12 `checks/*.py` scripts were read only after the claims had been taken. All of them run and pass.

- Their literal expected values were compared with the GAP output. So were the lessons' descriptions of what each script checks. For example:
  - lesson 08: the irredundant generating sets of $C_1, \dots, C_5$ and $V_4$;
  - lesson 10: the order-preserving bijections of all tables on at most 4 elements;
  - lesson 09: the five-prime search for $k = 5$. GAP repeated this search independently and found the same two solutions, $n = 6$ and $n = 15$.
- No disagreement was found.

**Not checked, with reasons.**

- **Lesson 09, Exercise 15, orders 65 to 200.** Orders with $\Omega(n) \ge 3$ were skipped. The reason is that a group of such an order has a chain of subgroups of length at least 3. GAP checked that directly only for $n \le 64$; above 64 the skip rests on this argument, not on a computation.
- **Run time.** No computation was dropped for running too long. To keep the run short, though:
  - the modular-law sweep in lesson 09 was limited to abelian groups of order at most 16;
  - the chain-lattice test in lesson 09 Exercise 13 was replaced by a necessary condition, swept to order 64.

## 01-binary-operations.md

Checked: 68 claims in 23 units. Not CAS-checkable: 29 units (prove/explore exercises, general proofs, infinite groups).

Not checked, trivial: `false-closed-subset`.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair; eg-maps, eg-cross, eg-square-then-multiply, eg-subtraction | operation tables, compositions, failures of associativity and commutativity | values recomputed | agrees |
| eg-table-without-neutral, eg-closure-reals (finite part) | no neutral element; closure facts | recomputed | agrees |
| false-comm-assoc, false-left-neutral, false-one-sided, false-powers, false-inverses-agree-without-associativity | each witness meets the hypotheses and fails the conclusion. For example, `false-inverses`: $u$ has two-sided inverses 2 and 3, and associativity fails at (2,2,3). | recomputed | agrees |
| Ex 1, 2, 3, 4, 5, 8, 9, 10, 12, 16, 17 | compute and true-false answers. Ex 16 covers all 16 operations on a 2-element set: associativity, commutativity and the neutral element. | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 68 claims.

## 02-group-axioms.md

Checked: 61 claims in 22 units. Not CAS-checkable: 20 units (prove/explore exercises, general proofs, infinite groups).

Not checked, trivial: `false-every-monoid`.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair; eg-residues, eg-bijections, eg-invertible-matrices, eg-circle (finite subgroups), eg-symdiff, eg-abstract-concrete | group tables, inverses, orders | recomputed | agrees |
| false-finite-set, false-coprime, false-units-without-assoc | witnesses meet the hypotheses and fail the conclusion | recomputed | agrees |
| Ex 1, 2, 3, 4(d), 6, 7, 8, 9, 11, 14, 15, 16 | answers | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 61 claims.

## 03-first-consequences.md

Checked: 54 claims in 19 units. Not CAS-checkable: 31 units (prove/explore exercises, general proofs, infinite groups such as $\mathbb{N}$ in `false-cancellative-monoid` and the second witness of `false-one-sided-division`).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair; eg-reversal, eg-table-no-identity, eg-relation-fifth-power | stated values | recomputed | agrees |
| eg-tables-order-<=4 | the group tables of order at most 4, up to relabelling | enumerated | agrees |
| false-left-identity-right-inv, false-one-sided-division (finite witness), false-one-sided-cancellation, false-inverse-of-product, false-square-of-product, false-latin-square | witnesses meet the hypotheses and fail the conclusion | recomputed | agrees |
| Ex 1, 2, 4, 6, 7 (witness), 10, 12, 13 | answers | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 54 claims.

## 04-order-of-element.md

Checked: 35 claims in 18 units. Not CAS-checkable: 28 units (prove/explore exercises, general proofs, infinite groups such as the 0-1 sequences, the nonzero reals and the torsion/free examples).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair; eg-residues-12, eg-units-15, eg-conjugation-congruence | element orders | recomputed | agrees |
| eg-quarter-turn-shear | the quarter turn has order 4; the shear has infinite order | shear powers checked for $\lvert m \rvert \le 20$ | agrees |
| false-order-of-power, false-kth-power, false-div-by-4 | witnesses | recomputed | agrees |
| Ex 1, 2, 3, 4, 5, 7, 9, 10, 13 (finite part), 15 | answers | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 35 claims.

## 05-exponents.md

Checked: 39 claims in 29 units. Not CAS-checkable: 17 units (prove/explore exercises, general proofs).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair; eg-multiples-z12, eg-relation-b31, eg-power-laws-s3 | the multiples in $\mathbb{Z}/12$ (6 distinct subgroups); power laws in $S_3$ | recomputed | agrees |
| false-involutions-commute, false-commuting-powers, false-one-exponent-law, false-two-consecutive, false-cube-law-abelian, false-cube-law-one-pair, false-commuting-transitive | witnesses | recomputed | agrees |
| theorems: cube law, three consecutive exponents, square law, exponent two | the stated general facts | sweep of all groups of order $\le 60$, 0 failures | agrees |
| Ex 1, 2, 4, 6, 8, 9 (line D), 10, 14, 15, 16, 17 (minimal order, by sweep), 18, 19(c), 20 | answers | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 39 claims.

## 06-order-of-power.md

Checked: 39 claims in 31 units. Not CAS-checkable: 18 units (prove/explore exercises, general proofs, powers of 2 in $\mathbb{Q}$).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair; eg-order-100, eg-translation-8-mod-12, eg-cycles-s3 | orders of powers | recomputed | agrees |
| false-order-of-power-is-quotient, false-order-of-root, false-same-order-same-power, false-order-product-lcm, false-product-finite-orders (finite part), false-element-of-group-order, false-power-of-size-monoid, false-every-involution-central, false-central-involution-unique, false-element-only-inverse-central, false-solutions-count-gcd | witnesses | recomputed | agrees |
| theorems: order divides group order, a unique involution is central, roots of the identity | general facts | sweep of order $\le 64$, 0 failures | agrees |
| Ex 1, 2, 3, 4, 6, 7, 8, 14, 15, 16, 17, 19, 20 | answers | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 39 claims.

## 07-subgroups.md

Checked: 31 claims in 19 units. Not CAS-checkable: 33 units (prove/explore exercises, general proofs, subgroups of $\mathbb{Q}$, $\mathbb{R}$ and matrices, the chain of roots of unity).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair; eg-small-groups, eg-sixth-root, eg-finite-matrix-groups, eg-rotation-scaling (finite part) | subgroup lists and orders | recomputed | agrees |
| false-group-needs-ambient-identity, false-union, false-never-union-of-three, false-squares-subgroup | witnesses | recomputed | agrees |
| Ex 1 (g, h), 2, 3, 5, 10, 11, 12, 15 (claim swept), 17, 18 | answers | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 31 claims.

## 08-generated-subgroup.md

Checked: 43 claims in 21 units. Not CAS-checkable: 35 units (prove/explore exercises, general proofs, dyadic rationals, subgroups of finitely generated groups, countable groups, Ex 6, Ex 8).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair; eg-two-generator-groups, eg-units-mod-8, eg-three-cycles-of-s3, eg-words-name-elements-many-ways | generated subgroups | recomputed | agrees |
| eg-orders-four-and-three-generate-infinite | the stated $SL_2(\mathbb{Z})$ matrices have orders 4 and 3, and their product has infinite order | identities checked | agrees |
| false-irredundant-sets-same-size, false-join-is-product-set, false-two-involutions-small, false-property-of-generators, false-finitely-generated-abelian-is-cyclic | witnesses | recomputed | agrees |
| Ex 7 | the counts 20, 8, 4 | recomputed | agrees |
| Ex 14 | the non-generators: $\{0,2\}$ in $\mathbb{Z}_4$, $\{0\}$ in $\mathbb{Z}_6$, $\{e, r^2\}$ in $D_4$ | recomputed | agrees |
| Ex 17 | the claim about pairs of involutions | sweep of order $\le 60$, 0 failures | agrees |
| Ex 1, 2, 3, 4 (a, b, d, f), 5, 20 | answers | recomputed | agrees |

### Discrepancies

None. No discrepancy was found in 43 claims.

## 09-subgroup-lattice.md

Checked: 29 claims in 16 units. Not CAS-checkable: 41 units (prove/explore exercises, general proofs, subgroups of $\mathbb{Z}$ and $\mathbb{R}^3$, infinite-group witnesses, Ex 5, Ex 10).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair; eg-diagrams-of-z8-and-q8 | lattices; $D_4$ has 10 subgroups | recomputed | agrees |
| false-lattice-determines-group, false-lattice-distributive (with smallest), false-maximal-subgroups-same-order (none below order 6) | witnesses and minimality | recomputed | agrees |
| Ex 1, 2, 3, 4, 6 (a, c), 9, 11 (b, c, d), 14 (b, c, d) | answers, including Frattini subgroups | recomputed | agrees |
| Ex 13 | no non-cyclic group of order $\le 64$ has all its cyclic subgroups comparable | sweep: none | agrees |
| Ex 15 | no group has a chain of length $k = 5$ as stated; $k = 6$ gives [10, 1] and [25, 2]; five-prime search gives $n = 6, 15$ | sweep to order 200 with the skip noted above | agrees |
| Ex 19 | longest chain equals $\Omega(n)$; $A_6$ has longest chain 5 | sweep of orders 2..64 | agrees |
| modular law | the stated law | sweep of abelian groups of order $\le 16$ | agrees |

### Discrepancies

None. No discrepancy was found in 29 claims.

## 10-cyclic-groups.md

Checked: 30 claims in 21 units. Not CAS-checkable: 30 units (prove/explore exercises, general proofs, infinite cyclic groups, Ex 9, 10, 15).

Not checked, trivial: `false-product-respecting-map-keeps-orders`.

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair; eg-standard-cyclic-groups (finite), eg-cyclic-groups-matched-by-exponents, eg-cyclic-or-not-units-mod-5-and-15, eg-generators-of-c5-and-c4, eg-exponent-arithmetic-in-c6, eg-groups-that-are-not-cyclic (finite) | stated values | recomputed | agrees |
| false-abelian-is-cyclic, false-same-order-isomorphic, false-cyclic-unique-generator, false-two-generators-not-cyclic | witnesses | recomputed | agrees |
| false-order-preserving-bijection | none for tables of order $\le 4$; 20 for $\mathbb{Z}/5$ | enumerated | agrees |
| Ex 1, 2, 3, 5, 6, 7, 8, 11, 19 | answers; the conjecture about when the group of units is cyclic | conjecture checked for $n \le 300$ | agrees |

### Discrepancies

None. No discrepancy was found in 30 claims.

## 11-subgroups-of-cyclic.md

Checked: 24 claims in 19 units. Not CAS-checkable: 27 units (prove/explore exercises, general proofs, infinite-group witnesses, Ex 4).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair; eg-subgroups-of-c24, eg-subgroups-of-c30-and-prime-powers, eg-roots-of-unity-inside-roots-of-unity, eg-subgroup-of-order-4-mod-13 | subgroup lists | recomputed | agrees |
| false-power-subgroup-order, false-all-proper-subgroups-cyclic, false-one-subgroup-per-order-abelian, false-no-proper-subgroups-implies-prime-order | witnesses | recomputed | agrees |
| Ex 1, 2, 3 (b, d), 5 (line 4), 6, 7, 8, 9, 13 (a, c) | answers | recomputed | agrees |
| Ex 15 | the lattice-isomorphism criterion | swept for $m, n \le 60$ | agrees |

### Discrepancies

None. No discrepancy was found in 24 claims.

## 12-generators-and-totient.md

Checked: 29 claims in 25 units. Not CAS-checkable: 17 units (general proofs).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| pair; eg-units-mod-19-by-order, eg-q8-and-a4-by-cyclic-subgroups, eg-totient-values | stated values | recomputed | agrees |
| false-totient-multiplicative-always, false-phi-d-elements-in-any-group, false-totient-injective, false-prime-power-formula-for-any-base, false-elements-of-order-d-count-divides-order | witnesses | recomputed | agrees |
| theorem elements-of-order-d-multiple-of-phi | the stated general fact | sweep of order $\le 100$, 0 failures | agrees |
| Ex 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 15, 16, 17 | answers, including Möbius values and sums over primitive roots | recomputed | agrees |
| Ex 5 | the stated nonexistence | sweep of order $\le 100$: none | agrees |
| Ex 13 | the stated search | $n \le 10000$ | agrees |

### Discrepancies

None. No discrepancy was found in 29 claims.
