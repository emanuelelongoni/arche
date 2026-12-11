# Writer's doubts: `12-mixed-sheet`

Written by the writer of the lesson on 9 December 2026, before any attack. These are the units the writer was least sure of; nothing here has been checked.

## Least sure of

- `x.grp.extensions.mixed-sheet.19` (central extensions of C_2 by S_3): the longest argument on the sheet. Check Step 1 (the choice w = w_0^4 and that the only involution of C is z), Step 2 (that (uc)^2 = u^2 for every c in C), and Step 6 (that θ(w^j u^l) = w'^j u'^l is a homomorphism: it rests on the product rule (w^j u^l)(w^m u^n) = w^{j + (-1)^l m} u^{l+n}, and that θ ∘ ι = ι' because z = u^2). The script confirms |H^2(S_3, C_2)| = 2 independently, but not the proof.
- `x.grp.extensions.mixed-sheet.23` (level 4, explore): part (c). The claim covers both shapes of the Sylow subgroup for the smaller prime (order ℓ and order ℓ^2); check the three orders of Aut(R), the step "m divides ℓ + 1 and m > ℓ, so m = ℓ + 1", and the recognition of A_4 through the action on four Sylow 3-subgroups (it avoids citing the planned unit `grp.classification.order-12`, which is not written). The script tests 37 groups of ten orders, not the proof.
- `x.grp.extensions.mixed-sheet.14` (d): no group has G/Z(G) isomorphic to Dic_3. The argument needs only that u and c = a u^2 generate and u^2 = c^3; the script asserts those two facts and not the non-existence.
- `x.grp.extensions.mixed-sheet.17`: the identification of the non-split class for inversion with G(8, 2, 5) through b = a u^2, and the name "modular group of order 16"; that an abelian group of order 16 with largest element order 8 is C_8 × C_2; that G(4, 4, 3) has exponent 4.
- `x.grp.extensions.mixed-sheet.09` (d): the count of Sylow 7-subgroups allows 15, and the solution goes through the structure theorem. It uses that m is odd (part 3 of `grp.extensions.all-sylow-cyclic`) and that 7 divides exactly one of m, n. The remark on the largest prime of any square-free order is proved in one line and not tested. Marked `none` because the statements are about all groups of order 210 and the script reaches them only through the structure theorem.
- `x.grp.extensions.mixed-sheet.20` (order 132): the dichotomy "all fixed or one orbit" for a group of order 11 on 11 elements, and that G = KP centralises P in the first case. Five instances tested.
- `x.grp.extensions.mixed-sheet.21` (Maschke by a derivation): the sign conventions. The lesson on derivations uses d(xy) = d(x) + x·d(y) and principal derivations a − x·a; the solution uses d(g) = T_0 − g·T_0 with n T_0 = Σ d(y). The identity (1/n) Σ ρ(y)(id − sq)ρ(y)^-1 = id − s'q in (d). One instance tested (S_3 on Q^3).
- `x.grp.extensions.mixed-sheet.22`: tested on finite groups only, where the statement is empty; the proof for infinite groups is unchecked. Step 2 uses [H : H ∩ D] ≤ [G : D].
- `x.grp.extensions.mixed-sheet.13`, Solution B: "the two solutions have different ideas" is the writer's judgment; both rest on the transfer. The orders of normalisers and centralisers in A_5 quoted in the remarks are asserted by the script.
- `x.grp.extensions.mixed-sheet.12` (order-lines, rule-marked): the order E, C, H, A, G, D is meant to be forced. Line B is rejected although its first half is true; a checker should decide whether the answer is unambiguous. The remark on Z-groups reads Z(G) ∩ G' = {e} off `x.grp.extensions.all-sylow-cyclic.08` (a).
- `x.grp.extensions.mixed-sheet.04`: the first count of classes uses fact 1 of `grp.extensions.character-table-facts`, which the cluster proves only in an exercise (`x.grp.extensions.characters.14`); the solution says so. The degrees do not depend on it.
- `x.grp.extensions.mixed-sheet.18`: the table of F_20 is completed by the sum of squares alone, without fact 1. Check the fixed-point counts of the permutation character.
- `x.grp.extensions.mixed-sheet.08` and `.16`: "homomorphism from G to G" excludes the identity map by asking for a map that is not injective; 16 (c) uses G' ≤ Z(G) from G/Z(G) abelian and the two commutator theorems of the cluster on solvable groups, whose sign conventions ([y, x] in the power formula) were read from their statements.
- `x.grp.extensions.mixed-sheet.01` (e): the witness is the lesson's own example `grp.extensions.eg-c9-two-ways` in different notation; it is a part of a true-false item, not a new exercise.
- Technique tags that fit loosely: `tech.rule-out-a-complement-by-element-orders` in 1 (f) (the argument is by squares, not orders); `tech.split-with-a-section` in 2 (b); `tech.use-the-transfer` in 8, 20 and 22 (used through a cited theorem); `tech.let-the-group-act` in 18.
- "Where else" pointers to units the writer did not reread in full are described from their titles or statements: `grp.sylow.mersenne-order`, `grp.linear.heisenberg-over-prime-fields`, `grp.nilpotent.direct-product-of-sylows`, `grp.extensions.twisted-classes`, `grp.cosets.normal-coprime-index-unique`, `x.grp.extensions.transfer.03`, `x.grp.extensions.transfer.17`, `x.grp.extensions.schur-centre-finite-index.11`, `x.grp.extensions.representations-and-maschke.16`, `x.grp.extensions.characters.05` and `.13`, `x.grp.extensions.derivations-and-schur-zassenhaus.01`, `x.grp.extensions.factor-sets.01`, `x.grp.extensions.split-extensions.07`. A checker should confirm that each says what the pointer claims.

General claims that the script tests only on instances (all marked `none`): Exercises 6, 9, 10, 12, 13, 14 (d), 15, 16, 20, 21, 22, 23. The list of instances is in the lesson's check record.

## Departures from the plan

- Thirteen exercises beyond the plan's ten ideas; all ten ideas are used.
- The idea on a cyclic Sylow 2-subgroup is generalised to the smallest prime, with uniqueness (Exercise 6). The idea on complements adds G(5, 4, 4) (Exercise 3). The two ideas on power maps have extra parts (Exercises 8 and 16).
- No pair, as planned; no statement, proof, example or false-statement unit.
- More techniques and more `assumes` entries than the plan lists.

## Overlaps and ids

- No new id outside the namespace `x.grp.extensions.mixed-sheet.NN`.
- `grp.classification.order-12` is planned and not written; it is cited once in Exercise 19 for the list of five groups, and no proof step rests on it.
- Wanted and not citable (said in words instead): a unit that A_4 is the only subgroup of index 2 of S_4; a unit that two normal subgroups with trivial intersection commute elementwise (tried `grp.homs.internal-direct-product`); a unit identifying GL_2(F_2) with S_3 (tried `grp.linear.gl2-f2-is-s3`); a unit for the modular group of order 16 and for the abelian groups of order 16 (tried `grp.classification.order-16`); also tried and not found: `grp.actions.orbit-sizes-divide`, `grp.abelian.cyclic-iff-sylow-cyclic`, `grp.pgroups.order-p-squared-abelian` (used `grp.pgroups.order-p-squared`), `grp.cosets.coprime-order-lifting`, `grp.pgroups.heisenberg` (used `grp.linear.heisenberg-over-prime-fields`).
- **Exercise 12 has the same statement as `x.grp.solvable.derived-subgroup.08`** (a prove exercise in the cluster on solvable groups; the first half is `grp.solvable.normal-subgroup-without-commutators-central`). Found after writing. Here the form is order-lines with two distractors, and the solution applies the result to Z-groups; the solution says where the statement comes from. A checker may prefer to replace it.
- Exercise 15 and Exercise 23 (d) both give solvability of groups of order p^2 q; the sheet says so in both places.
- Exercise 20 (order 132) is near `x.grp.extensions.burnside-normal-complement.09` (order 396 is not simple) and near the order 132 item of the mixed sheet of the cluster on solvable groups; the statement here is stronger (the Sylow 11-subgroup is normal) and the method is different.
