# Writer's doubts: `08-minimal-normal-subgroups`

Written by the writer of the lesson on 9 December 2026, before any attack. These are the units the writer was least sure of; nothing here has been checked.

## Least sure of

- `grp.series.minimal-normal-subgroup.proof-intersect-conjugates-of-a-maximal-normal-subgroup` (Proof C): not in the plan, worked out by the writer. The delicate steps are Step 3 (a shortest list with trivial intersection gives D_(j-1) K_j = N; the case j = 1 is treated apart) and Step 4 (surjectivity by induction, with z = x d = y_j k^(-1)). It proves part 1 only.
- `grp.series.minimal-normal-subgroup.proof-largest-direct-product-of-conjugates` (Proof A): Step 3 applies "inside, or meeting only in e" inside the group N, where the conjugate T is minimal normal; Step 5 needs Step 4 first. Check that criterion (iii) of `grp.products.internal-product-of-many` is applied in the group P with the T_j normal in P.
- `grp.series.characteristically-simple-group`, (ii) implies (i), Case 1: the automorphism theta exchanging two factors is defined by coordinates and asserted to be a homomorphism because products are coordinatewise; this is brief.
- `grp.series.socle`, part 4: the argument that a direct product of direct products is direct (unique factorisation, then commuting) is terse. The sentence after the proof about infinite groups and restricted direct products is stated without proof.
- `grp.series.direct-factors-and-normality`, part 4: Z(N) as the internal direct product of the Z(S_j) is justified in one line.
- `x.grp.series.minimal-normal-subgroups.07`: the answers 12, 36, 56 depend on the bound |G| >= |N| |H| and on the least order of an irreducible subgroup of GL_2(F_2), GL_2(F_3), GL_3(F_2). The script checks only that subgroups of order at most 6 of GL_3(F_2) (found as two-generated subgroups) and cyclic subgroups of order at most 3 of GL_2(F_3) are reducible, and the two witnesses; it does not search all groups of order below 36 or 56. The orbit-sum argument for m = 8 is the writer's own.
- `grp.series.false-minimal-normal-subgroup-is-simple` and `grp.series.false-socle-is-a-minimal-normal-subgroup`: the "least order" claims are proofs; the script checks only the five groups of order 8 and a few small cyclic groups.
- `x.grp.series.minimal-normal-subgroups.14`: rated level 4, perhaps only level 3. The order 28800 rests on |Aut(A_5)| = 120 from `grp.zoo.a5-automorphisms` and is not recomputed. The wreath product lesson is not written, so "this is the wreath product" is by the usual definition only. The conjugation formula for P_sigma was checked by hand only.
- `x.grp.series.minimal-normal-subgroups.15`: Soc(G x H) = Soc(G) x Soc(H) is claimed for all groups, finite or not; the script tests three finite instances.
- `x.grp.series.minimal-normal-subgroups.13`: the pattern for D_n and C_n is tested for n up to 30 only; the proof relies on `grp.zoo.dn-normal-subgroups`.
- `x.grp.series.minimal-normal-subgroups.12`: the intended order S, P, T, Q is meant to be forced by the phrase "has just been shown" in line P; a checker should confirm no other order is defensible. The closing remark (and the "Where else" remark about the socle) that only abelian minimal normal subgroups can be left out of the direct product is argued in one sentence.
- `x.grp.series.minimal-normal-subgroups.06`: general claim about S x T for all simple S, T; the script tests C_6, A_5 x C_3, A_5 x C_2, A_5 x A_5 and C_p x C_p for p = 2, 3, 5.
- `grp.series.eg-groups-without-minimal-normal-subgroups` and `grp.series.false-characteristically-simple-is-a-product-of-simple-groups`: infinite groups, argued in the text only. The infinite dihedral lesson is not written; the normal form r^i, r^i s is restated and assumed.
- `grp.series.normal-subgroups-of-products-of-simple-groups`: proved for possibly infinite simple factors; the script tests only A_5 x A_5.
- Technique tags: several solutions say "no registry technique" where the plan expected one; "Where else" pointers to unwritten lessons (chief series, Krull-Remak-Schmidt, wreath product, A_n simple) describe them from the blueprint only.

## Departures from the plan

- Definitions are folded into the plan's theorem units (`grp.series.minimal-normal-subgroup`, `grp.series.characteristically-simple-group`, `grp.series.socle`); no definition units.
- Added units: lemmas `grp.series.minimal-normal-subgroup-exists` and `grp.series.direct-factors-and-normality` with proofs; `grp.series.normal-subgroups-of-products-of-simple-groups.proof-centralisers-of-the-missing-factors`; Proof C of the structure theorem; false statements `grp.series.false-characteristically-simple-normal-subgroup-is-minimal-normal` and `grp.series.false-factors-of-an-abelian-minimal-normal-subgroup-are-permuted`; examples under the writer's own `eg-` ids.
- The plan's two proofs of the structure theorem are called one idea; Proof B is said to give part 1 only.
- The abelian case is cited from `grp.solvable.abelian-minimal-normal-prime-exponent` and `grp.solvable.minimal-normal-irreducible-action`; the plan's exercise theme on the simple module over F_p is not set.
- The structure theorem is stated for a finite minimal normal subgroup of an arbitrary group.
- Exercise 8 drops "trivial centre" (it follows); Exercise 14 does Aut(S^k) for k factors, not only k = 2.
- None of the plan's five technique ids is in the registry. Used instead: `tech.pass-through-a-characteristic-subgroup`, `tech.trap-a-commutator-in-two-normal-subgroups`, `tech.choose-an-extremal-object`, `tech.commutate-to-shrink-support`, `tech.do-linear-algebra-over-fp`. Proposed: `tech.maximal-direct-product-of-conjugates`. In `proposals.yaml` the line `techniques: []` became a one-entry list.

## Overlaps and ids

- Overlap with `lessons/groups/solvable/06-minimal-normal-and-maximal-subgroups.md`: the abelian case, the irreducible action, and V_4 in A_4 and S_4. Its Proof B of `grp.solvable.minimal-normal-elementary-abelian` cites this lesson's structure theorem, so this lesson never cites that unit in a proof (only in Connections).
- Overlap with `grp.pgroups.minimal-normal-order-p` (cited, and reproved in Exercise 3(b)) and with `grp.cosets.disjoint-normals-commute` and `grp.products.normal-trivial-intersection-commute` (the commuting half of `grp.series.minimal-normal-subgroups-commute` is the former, cited).
- `assumes` lists ids that are planned but not written, whose content is restated in words where used: `grp.cosets.normal-closure`, `grp.actions.kernel-of-action`, `grp.zoo.infinite-dihedral`, `grp.permutations.normal-subgroups-of-sn`, `grp.permutations.an-simple`; `grp.products.wreath-product` and `grp.cosets.core` are referred to by name.
- Wanted but not citable: a unit for the fact that N/(A ∩ B) is isomorphic to N/A x N/B when AB = N (proved inline in Proof C); a unit for the additive group Q being torsion-free with multiplications as automorphisms (argued inline); a registry technique for "sum over an orbit to get a fixed vector" and one for telling subgroups apart by an invariant under automorphisms.
