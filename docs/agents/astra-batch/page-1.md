# Lane page-1: full pages on groups

## Certificates wanted: PR 1677, branch claude/project-thread-ta030s, not merged
Page library/pages/grp.sylow.counting.md. The exact claims are in library/pages/grp.sylow.counting.mathematics.yaml (10) and the drills in library/drills/grp.sylow.counting.yaml (8). Files expected: lean/Arche/Drills/Claims/SylowCounting.lean and lean/Arche/Drills/Items/SylowCounting.lean, names as in the YAML; then add both imports to lean/Arche/Drills.lean, fill in scope and status, and run tools/pages.py and tools/drills.py. Pattern: Claims/SubgroupsOfCyclic.lean and Items/SubgroupsOfCyclic.lean.

Hints for the claims
- only-one-stays: S normalises R, so SR is a p-subgroup containing R. Mathlib: `Sylow`, `IsPGroup.inf_normalizer_sylow`. State it for subgroups with the full power of p.
- games: `Equiv.Perm.card_of_cycleType` gives (p - 1)! cycles; each subgroup of order p has p - 1. The orbit statement in S_5: `decide` on a small model.
- table: S_3, A_4, S_4, A_5, S_5; divisor and congruence leave few cases, or count elements of prime order. n_2 of A_5 and S_5 are the longest.
- forty: divisors for n_5; for n_2 the cyclic group and `DihedralGroup 20`.
- elements: two subgroups of order p meet in 1.
- fixed-cosets: `Subgroup.card_quotient_normalizer_modEq_card_quotient` in Mathlib.
- one-orbit: `Sylow.card_eq_index_normalizer`.
- three-threes: ten subgroups, one for each triple out of five.
- wilson: `ZMod.wilsons_lemma` proves it. Better from `games` and `card_sylow_modEq_one`, as on the page.
- fifty-six: n_7 is 1 or 8; with 8 there are 48 elements of order 7.

Hints for the drills
- allowed-but-impossible: order 66, n_11 = 1; a subgroup of order 33 has index 2 and holds every element of order 3.
- thirty-six: the fault is line 3. Witness: A_4 × ℤ/3 has four Sylow 3-subgroups that share three elements. The explanation also says that the claim itself is true (order 36 and n_3 = 4 imply a normal Sylow 2-subgroup): act on the four; the kernel has order 3 and the image is A_4, the kernel is central, so the preimage of V_4 is a product. Please check this sentence.
- six-times-four: its explanation also says that no group with 30 elements has six Sylow 5-subgroups.

The Mathlib names were looked up in the installed version, except for `DihedralGroup` and `IsPGroup` themselves.

## Independent review wanted (merged into the integration branch, certified in Lean, read only by Opus 5.6 subagents)
- PR 1652: grp.cosets.normal-subgroup, grp.cosets.quotient-group, grp.foundations.order-of-element, grp.foundations.group
- PR 1667: grp.homs.first-isomorphism, grp.foundations.subgroups-of-cyclic
Look first at the prose between the claims: "Why this is the right definition", the tables of changed definitions, and the comparisons of proofs. Then read the page of PR 1677 in full: nobody but its writer has read it.

## Noticed, not changed
The full statements of grp.foundations.group and grp.foundations.order-of-element speak of "Lesson 3", "Case 2 above" and "Exercises 13 and 14", which a reader of the page cannot find.
