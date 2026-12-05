# Cluster grp.cosets: cosets, index and normal subgroups

Status: in progress

## Default route

The route follows `lessons/blueprint/grp.cosets.yaml` (written "as far as written" when this session began; lessons beyond the thirteenth were not yet planned).

1. `01-cosets.md`: left and right cosets, and how they partition the group.
2. `02-lagrange.md`: Lagrange's theorem and its corollaries (orders of elements, prime order, Fermat and Euler).
3. `03-index.md`: the index of a subgroup and the tower law.
4. `04-product-of-subgroups.md`: the product set HK, its size, and when it is a subgroup.
5. `05-poincare.md`: intersections of subgroups of finite index.
6. `06-dedekind-law.md`: Dedekind's modular law.
7. `07-conjugation.md`: conjugation of elements and of subgroups.
8. `08-normal-subgroups.md`: normal subgroups and their equivalent descriptions.
9. `09-normal-calculus.md`: working with normal subgroups; normality is not transitive.
10. `10-index-two.md`: subgroups of index 2.
11. `11-quotient-group.md`: quotient groups.
12. `12-centre-and-centralisers.md`: the centre and centralisers.
13. `13-quotient-by-centre.md`: when the quotient by the centre is cyclic.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|
| `01-cosets.md` | 20 | 16 | 0 | none |
| `02-lagrange.md` | 18 | 15 | 0 | none |
| `03-index.md` | 18 | 18 | 0 | none |
| `04-product-of-subgroups.md` | 19 | 15 | 0 | none |
| `05-poincare.md` | 16 | 19 | 0 | none |
| `06-dedekind-law.md` | 14 | 25 | 0 | none |
| `07-conjugation.md` | 19 | 37 | 0 | none |
| `08-normal-subgroups.md` | 21 | 21 | 0 | none |
| `09-normal-calculus.md` | 21 | 17 | 0 | none |
| `10-index-two.md` | 22 | 24 | 0 | none |
| `11-quotient-group.md` | 24 | 28 | 0 | none |
| `12-centre-and-centralisers.md` | 22 | 23 | 0 | none |
| `13-quotient-by-centre.md` | 21 | 0 | 0 | none (not yet attacked) |

## Second run (5 December 2026)

The first run was cut off on 4 December. In the second run every subagent (writers, attackers, fixers, checkers) runs on the one model named for the run. Lessons 01, 06 and 07, pushed before their attack, are attacked, fixed and attacked again; lesson 03, attacked once, gets a second round on its changed units and those with `error` or `gap` objections. The lessons not yet written follow the blueprint in route order, two lessons in the loop at a time. `coverage.yaml` maps each item number of the session's private must-cover list to the units covering it.

## Departures from the blueprint

- `08-normal-subgroups.md`: adds `grp.cosets.move-past-normal` (moving an element past a normal subgroup), the false statement `grp.cosets.false-generator-test-without-inverses`, and a second proof of the generator test by induction on word length. The generator test is stated with its weakest hypotheses: the inverse checks may be dropped when every generator of G has finite order, when N is finite or when [G:N] is finite. The example hunt for g H g^{-1} strictly inside H uses permutations of Z rather than lesson 7's affine maps.
- `09-normal-calculus.md`: defines `grp.cosets.permutable-subgroups`, which the blueprint places in lesson 04; lesson 04 only cites it, so the definition lives here. Adds the theorem `grp.cosets.maximal-permutable-normal` (a maximal subgroup that permutes with every subgroup is normal; no finiteness needed), four examples, second proofs of the normal lattice and of the cyclic-normal-subgroup theorem, and a proof by hand for the group of order 16 that is the smallest witness of `grp.cosets.false-permutable-is-normal`. The exercise theme on g n g^{-1} n^{-1} lying in N is not set here.
- `10-index-two.md`: adds the definition `grp.cosets.index-two-subgroup`, the theorem `grp.cosets.index-two-largest-proper`, second and third proofs of the parity rule, of the squares theorem and of the meeting theorem, two examples and three false statements (`false-index-three-meets-subgroup`, `false-index-two-splits-off`, `false-contains-squares-means-index-two`). The parity map becomes parts 4 and 5 of `grp.cosets.index-two-parity`: subgroups of index 2 correspond to homomorphisms onto {1, -1}. The blueprint's A_4 example is folded into `false-even-order-has-index-two`. Three technique ids the blueprint cites are not registered; the lesson describes those moves in words and they are proposed in `proposals.yaml`.
- `11-quotient-group.md`: adds the definitions `grp.cosets.compatible-partition` and `grp.cosets.inherited-property`, the theorem `grp.cosets.compatible-partition-is-normal-cosets` (a partition of a group compatible with multiplication is the partition into cosets of a normal subgroup) with its proof, a second proof of the well-definedness theorem through compatible partitions, the false statement `grp.cosets.false-compatible-partition-in-a-monoid`, and eight examples. `grp.cosets.quotient-inherits` also covers periodic groups, exponent and finiteness; part 1 of `grp.cosets.lifting-from-quotient` is stated without normality. The A_4/V_4 table and GL_n/SL_n are examples rather than exercises; the theme on isomorphic quotients by non-isomorphic normal subgroups is only pointed to.
- `12-centre-and-centralisers.md`: defines `grp.cosets.centraliser` (lesson 07 only cited it) and adds the theorem `grp.cosets.centre-from-generators` (the centre is the set of elements commuting with a generating set) with two proofs, a second proof that a centraliser is a subgroup, and the false statement `grp.cosets.false-commuting-with-a-non-generating-set`. The centre of D_n is its own example. Two results owned by lesson 13 (the index of the centre is never prime; counting commuting pairs) appear here as exercises that point forward. A normal subgroup of order 2 being central is cited from lesson 08. The maximal abelian subgroups of S_4 are only remarked on.
- `13-quotient-by-centre.md`: adds the lemma `grp.cosets.commutator-powers` (it defines [x, y] = x y x^{-1} y^{-1}), the theorem `grp.cosets.periodic-outside-centre` (if every element outside a proper centre has finite order, the group is periodic), a second proof of `grp.cosets.central-quotient-not-prime` through a centraliser, and the false statement `grp.cosets.false-periodic-outside-a-proper-subgroup` (witness: the infinite dihedral group). The shuffled-lines exercise proves a neighbouring claim rather than the main theorem. The commuting-fraction example covers S_3, D_4 and Q_8; A_4, D_5 and S_4 are in Exercise 1. One exercise quotes, as unproved, a criterion for which abelian groups are central quotients.

- When this session began the blueprint was not in the checkout, so a planning subagent wrote a fallback route, `plan.yaml`. The blueprint arrived before any lesson was started, and the route above follows the blueprint. `plan.yaml` is kept only as the fallback for lessons the blueprint has not yet planned; no id in it has been used.
- The prompt asked for attackers, and writers of lessons marked hard, on a stronger model. That model's allowance was exhausted at about 18:15 UTC and does not return before this session's deadline, so from then on every attacker and writer runs on the session's own model. Attacks are still by a fresh agent, given only the lesson file.
