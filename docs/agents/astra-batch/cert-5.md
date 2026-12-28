# Hints from lane cert-5: p-groups, nilpotent groups, solvable groups, series

Written on 26 December 2026 by Opus 5.6. Of 425 proofs without a certificate, 234 have one now; 191 remain, listed at the end. None of the 191 was tried, so nothing is known to be out of reach. All Lean paths lie under `lean/Arche/Lessons/`.

## Reviewing the 234: where to look first

The final statement of each certificate was read beside its claim by the session that briefed the subagents; the Lean proofs were not read line by line, and there has been no independent review.

- `GroupSeries/Defs.lean` carries every certificate on series: series are indexed from G down to 1, factors, refinement, equivalence, chief factors, operators, chain conditions, supersolvable. An error there would touch many claims.
- Hall subgroups: `IsHall` in `Solvable/ClimbAChiefSeries.lean`.
- Extraspecial groups: `CentralProducts.IsExtraspecial`; iterated central products are `IsIterated`, first used for `grp.pgroups.extraspecial-central-product-decomposition` and `grp.pgroups.extraspecial-classification`.
- `grp.pgroups.generalised-quaternion-properties`: a five-part conjunction, the longest statement of the lane.
- `grp.solvable.hall-converse.proof-minimal-counterexample-from-burnside`: Burnside's theorem is not a hypothesis; it comes from `Characters/Paqb.lean`.
- `grp.solvable.minimal-normal-elementary-abelian.proof-product-of-simple-groups` and `grp.series.chief-factor-structure` take the structure of finite minimal normal subgroups from TauCeti (`Subgroup.IsMinimalNormal.exists_mulEquiv_pi`).
- `grp.pgroups.maximal-subgroup-count` uses `Drills/Claims/Dimensions.lean` for the count of subspaces.

## Texts corrected; please check the new sentences

No theorem was false. False or unsupported sentences:

- `grp.nilpotent.class-via-inner-automorphisms.proof-compose-conjugations`: a wrong commutator of inverses.
- `grp.nilpotent.dihedral-nilpotent.proof-commutators-with-the-cyclic-subgroup`, `grp.nilpotent.dihedral-nilpotent.proof-peel-off-the-centre` and its comparison: false for D_1 and D_2.
- `grp.pgroups.cyclic-maximal-subgroup.proof-distinct-by-involutions-and-centre`: the centre settles three comparisons, not one.
- `grp.pgroups.elementary-abelian-subgroup-count.proof-count-independent-tuples`: the congruence was claimed and not proved.
- `grp.pgroups.elementary-abelian-subgroup-count.proof-split-by-a-hyperplane.comparison`: said that the formula does not show the congruence.
- `grp.pgroups.coprime-automorphism-faithful-on-frattini-quotient.proof-fixed-point-in-each-coset.comparison`: fixed points reach only the cosets that the group maps to themselves.
- `grp.nilpotent.centre-index-square.proof-maximal-abelian-subgroup-is-lagrangian.comparison`: "alternating" was missing.
- `grp.nilpotent.no-proper-supplement-of-derived.proof-subnormal-chain-to-a-normal-subgroup.comparison`: the first proof does use a quotient.
- `grp.nilpotent.grun-lemma.proof-centralise-the-derived-subgroup`: the last two assertions were not derived.
- `grp.nilpotent.frattini-of-normal-subgroup.proof-dedekind-law-in-the-normal-subgroup`, `grp.nilpotent.frattini-supplement.proof-put-h-inside-a-maximal-subgroup`: cited a preamble that no longer exists.
- `grp.solvable.hall-converse`: said that the library states Burnside's theorem without proof.
- `grp.cosets.dedekind-group`: sent the reader to a proof that is not there.

Notation or convention now stated: `grp.pgroups.counting-subgroups`, `grp.pgroups.counting-normal-subgroups`, `grp.pgroups.aut-of-cyclic-and-rank-two-p-groups`, `grp.nilpotent.lower-centralises-upper.proof-induct-through-the-centre`, `grp.nilpotent.lower-factors-from-generators.proof-commutators-are-bilinear-modulo-the-next-term`, `grp.nilpotent.lower-against-upper.proof-induct-with-three-subgroups`, `grp.nilpotent.grun-lemma.proof-commutator-map-is-a-homomorphism`, `grp.nilpotent.class-two-identities.proof-induct-on-n-moving-one-factor`, `grp.nilpotent.commutator-subgroup-basics.proof-generators-go-to-generators`, `grp.nilpotent.commutator-of-normal-products.proof-expand-the-commutator`, `grp.nilpotent.commutators-of-series-terms.proof-commutator-map-constant-on-classes`, `grp.nilpotent.central-series.proof-pair-the-two-series.comparison`.

Seen and left: `grp.nilpotent.eg-d8-not-bilinear` uses "Rule (C4)" and its commutator convention without stating them; `grp.pgroups.burnside-basis` says that one of its proofs gives half of part 4, but it gives both halves.

## What saves time

- Read `proves:` first: many proofs prove a narrower atom than their name says.
- `grp.solvable.commutator` and Mathlib have [a,b] = aba^-1b^-1; most nilpotent atoms compute with a^-1b^-1ab. `Nilpotent/CommutatorSubgroupBasics.lean` has `rcomm` and its rules. The labels (C1) to (C4) do not mean the same in every atom.
- Atoms number the lower central series from 1; `gamma` in the Nilpotent folder does so, Mathlib starts at 0.
- `Group.rank` is the least number of generators; `frattini` with `IsCoatom` works for infinite groups.
- `GroupSeries/RemakDecompositionTools.lean`: `exchange` is all of part 2 of `grp.series.exchange-property`; `exchange_one` is narrower than part 1; `exists_sum` and `exists_bijective` cover `grp.series.sum-of-several-normal-endomorphisms` except independence of the order. `GroupSeries/NormalEndomorphismDichotomy.lean` has the part of Fitting's lemma it needs.
- `GroupSeries/ChiefJordanHolder.lean` defines `GIso` and `GEquivalent` for chief series; `OperatorJordanHolder.lean` has all four parts with operators.
- `Solvable/SupersolvableChiefFactors.lean` (`exists_insert_normal`, `exists_chief_refinement`, `exists_chief_through`), `Solvable/ChiefFactorsOfSolvable.lean` (`isChief_iff`, `exists_chief`), `Solvable/ClosureByAbelianSeries.lean` (`solvable_iff`), `Solvable/HallInduction.lean`.
- `PGroups/CyclicIndexNormalForm.lean` (`IsPair`, normal form), `PGroups/CyclicIndexModels.lean` (`Modular`, `Semidihedral`), `PGroups/ExtraspecialSymplecticForm.lean` and `PGroups/SymplecticFamilies.lean`, `PGroups/CountingSubspaces.lean`, `PGroups/FrattiniQuotient.lean`.
- Lean's `decide` on groups of order 8 to 24 is quick when the statement is about single elements; argue by orders beyond that.

## The proofs that remain

### pgroups (45)

- `grp.pgroups.non-abelian-order-p-cubed-odd.proof-extend-a-normal-subgroup-of-order-p-squared`
- `grp.pgroups.non-abelian-order-p-cubed-odd.proof-kernel-of-the-p-th-power-map`
- `grp.pgroups.non-abelian-order-p-cubed-shape.proof-centre-then-quotient`
- `grp.pgroups.non-abelian-order-p-cubed-shape.proof-classes-by-counting-commuting-pairs`
- `grp.pgroups.non-abelian-order-p-cubed-shape.proof-classes-from-centraliser-orders`
- `grp.pgroups.normal-abelian-subgroup-bound.proof-count-generator-images-along-an-invariant-chain`
- `grp.pgroups.normal-meets-centre.proof-induction-through-central-quotient`
- `grp.pgroups.normal-of-order-p-central.proof-automorphisms-of-c-p`
- `grp.pgroups.normal-of-order-p-central.proof-intersection-is-everything`
- `grp.pgroups.normal-of-order-p-squared.proof-class-inside-a-coset`
- `grp.pgroups.normal-of-order-p-squared.proof-p-part-of-the-automorphism-group`
- `grp.pgroups.normal-subgroups-around-a-normal-subgroup.proof-central-element-inside-n`
- `grp.pgroups.normalisers-grow.proof-centre-induction`
- `grp.pgroups.normalisers-grow.proof-h-acts-on-its-own-cosets`
- `grp.pgroups.odd-non-cyclic-has-normal-rank-two.proof-elements-of-order-p-in-a-normal-subgroup-of-order-p-cubed`
- `grp.pgroups.omega-and-p-th-powers.proof-kernel-and-image-of-the-p-th-power-map`
- `grp.pgroups.omega-of-order-p-cubed.proof-kernel-of-a-homomorphism-into-the-centre`
- `grp.pgroups.order-of-aut-divides.proof-free-action-on-all-generating-tuples`
- `grp.pgroups.order-of-aut-divides.proof-kernel-times-image`
- `grp.pgroups.order-p-cubed-invariants.proof-count-in-each-model`
- `grp.pgroups.order-p-cubed.proof-case-p-equals-2-by-an-element-of-order-4`
- `grp.pgroups.order-p-cubed.proof-distinct-by-exponent-and-commutativity`
- `grp.pgroups.order-p-fourth-abelian-subgroup.proof-centralise-a-normal-subgroup-of-order-p-squared`
- `grp.pgroups.order-p-squared-classification.proof-distinct-by-elements-of-order-p`
- `grp.pgroups.order-p-squared-classification.proof-split-by-largest-element-order`
- `grp.pgroups.order-p-squared.proof-centraliser-too-big`
- `grp.pgroups.order-p-squared.proof-quotient-by-centre-cyclic`
- `grp.pgroups.order-p-squared.proof-two-normal-subgroups-of-order-p`
- `grp.pgroups.outer-automorphism-of-p-power-order.proof-abelian-case-only`
- `grp.pgroups.p-group-iff-prime-power-order.proof-minimal-counterexample`
- `grp.pgroups.p-th-power-map-class-two.proof-binomial-exponent-divisible-by-p`
- `grp.pgroups.quotients-of-every-order.proof-adjoin-outside-elements`
- `grp.pgroups.quotients-of-every-order.proof-along-the-central-chain`
- `grp.pgroups.subgroups-of-every-order.proof-conjugation-fixes-a-subgroup`
- `grp.pgroups.subgroups-of-every-order.proof-quotient-by-central-element`
- `grp.pgroups.subgroups-of-every-order.proof-through-the-whole-centre`
- `grp.pgroups.subgroups-of-order-p-squared-group.proof-count-elements-of-order-p`
- `grp.pgroups.subgroups-subnormal.proof-climb-inside-the-normaliser`
- `grp.pgroups.subgroups-subnormal.proof-descend-through-a-maximal-subgroup`
- `grp.pgroups.two-groups-of-maximal-class-data.proof-square-the-outside-elements`
- `grp.pgroups.unique-subgroup-of-order-p-with-cyclic-maximal-subgroup.proof-count-subgroups-of-order-p-on-the-list`
- `grp.pgroups.unique-subgroup-of-order-p.proof-maximal-normal-abelian-subgroup`
- `grp.pgroups.unique-subgroup-of-order-p.proof-normal-rank-two-for-odd-p`
- `grp.pgroups.units-mod-prime-power.proof-binomial-expansion-of-1-plus-p`
- `grp.pgroups.units-mod-prime-power.proof-solve-x-squared-equals-one`

### nilpotent (31)

- `grp.nilpotent.normal-meets-centre.proof-commute-down-with-g`
- `grp.nilpotent.normal-meets-centre.proof-first-upper-term-meeting-n`
- `grp.nilpotent.normaliser-condition.proof-first-upper-term-outside-h`
- `grp.nilpotent.normaliser-condition.proof-induct-through-the-centre`
- `grp.nilpotent.normaliser-condition.proof-last-lower-term-outside-h`
- `grp.nilpotent.p-groups-nilpotent.proof-embed-in-unitriangular-matrices`
- `grp.nilpotent.p-groups-nilpotent.proof-induct-on-order-through-the-centre`
- `grp.nilpotent.p-groups-nilpotent.proof-upper-series-cannot-stall`
- `grp.nilpotent.p-nilpotent-for-all-p.proof-intersect-the-complements`
- `grp.nilpotent.power-map-in-class-two.proof-read-off-the-power-formula`
- `grp.nilpotent.powers-land-in-subgroups-of-finite-index.proof-climb-the-subnormal-chain`
- `grp.nilpotent.primes-of-frattini-quotient.proof-complement-a-sylow-subgroup-inside-phi`
- `grp.nilpotent.series-of-products.proof-componentwise-commutators`
- `grp.nilpotent.series-terms-characteristic.proof-defined-by-words-and-by-centres`
- `grp.nilpotent.stability-group-coprime.proof-fixed-points-in-each-coset`
- `grp.nilpotent.stability-group-coprime.proof-induct-on-the-length-and-take-powers`
- `grp.nilpotent.stability-group-nilpotent.proof-filter-by-depth`
- `grp.nilpotent.stability-group-nilpotent.proof-three-subgroups-in-the-holomorph`
- `grp.nilpotent.stability-group-of-two-steps.proof-record-the-displacement`
- `grp.nilpotent.stability-group.proof-induct-up-from-the-bottom-term`
- `grp.nilpotent.subgroups-split-over-primes.proof-primary-components-of-each-element`
- `grp.nilpotent.subgroups-subnormal.proof-multiply-by-the-lower-series`
- `grp.nilpotent.subgroups-subnormal.proof-multiply-by-the-upper-series`
- `grp.nilpotent.three-subgroups-lemma.proof-conjugate-in-two-orders`
- `grp.nilpotent.three-subgroups-lemma.proof-hall-witt-modulo-n`
- `grp.nilpotent.two-generator-criterion.proof-coprime-elements-commute`
- `grp.nilpotent.unitriangular-nilpotent.proof-delete-a-corner-and-induct`
- `grp.nilpotent.unitriangular-nilpotent.proof-powers-of-the-strictly-upper-ideal`
- `grp.nilpotent.unitriangular-over-integers.proof-eliminate-entries-and-use-the-first-superdiagonal`
- `grp.nilpotent.upper-central-series.proof-preimage-of-a-centre`
- `grp.nilpotent.wielandt-derived-in-frattini.proof-maximal-subgroups-contain-the-derived-subgroup`

### solvable (35)

- `grp.solvable.normal-hall-subgroup-unique.proof-orders-in-the-quotient`
- `grp.solvable.normal-subgroup-without-commutators-central.proof-the-commutator-lies-in-n`
- `grp.solvable.odd-order-equivalent-forms.proof-apply-the-reduction`
- `grp.solvable.order-below-60-solvable.proof-composition-factors-have-smaller-order`
- `grp.solvable.order-below-60-solvable.proof-minimal-counterexample-is-simple`
- `grp.solvable.orders-pq-p2q-pqr-solvable.proof-normal-sylow-and-small-quotient`
- `grp.solvable.p-groups-solvable.proof-chain-of-normal-subgroups-of-every-order`
- `grp.solvable.p-groups-solvable.proof-induct-through-the-centre`
- `grp.solvable.p-groups-supersolvable.proof-induct-through-the-centre`
- `grp.solvable.p-groups-supersolvable.proof-minimal-normal-subgroups-are-central`
- `grp.solvable.power-of-product-with-central-commutator.proof-move-the-xs-to-the-front`
- `grp.solvable.products-of-solvable-groups.proof-by-extensions`
- `grp.solvable.products-of-solvable-groups.proof-componentwise-commutators`
- `grp.solvable.schur-zassenhaus-abelian-case.proof-act-on-classes-of-transversals`
- `grp.solvable.schur-zassenhaus-abelian-case.proof-average-a-section`
- `grp.solvable.schur-zassenhaus-conjugacy.proof-reduce-to-abelian-or-to-sylow`
- `grp.solvable.schur-zassenhaus.proof-reduce-to-abelian-by-frattini-argument`
- `grp.solvable.smallest-nonsolvable-group.proof-reduce-to-a-simple-group-of-order-60`
- `grp.solvable.sn-not-solvable.proof-an-is-a-simple-composition-factor`
- `grp.solvable.sn-not-solvable.proof-derived-series-stalls-at-an`
- `grp.solvable.sn-not-solvable.proof-three-cycles-survive-abelian-quotients`
- `grp.solvable.solvable-equivalent-definitions.proof-derived-series-descends-fastest`
- `grp.solvable.solvable-equivalent-definitions.proof-refine-abelian-factors-to-prime-order`
- `grp.solvable.solvable-orders-reduce-to-simple.proof-induct-on-the-order`
- `grp.solvable.solvable-radical.proof-largest-order`
- `grp.solvable.solvable-residual.proof-chain-stabilises`
- `grp.solvable.supersolvable-maximal-subgroups-prime-index.proof-index-of-a-chief-factor`
- `grp.solvable.supersolvable-maximal-subgroups-prime-index.proof-supplement-by-a-term-of-the-series`
- `grp.solvable.supersolvable-subgroups-of-every-order.proof-normal-subgroup-of-prime-order-and-schur-zassenhaus`
- `grp.solvable.supersolvable-subgroups-of-every-order.proof-sylow-tower-and-a-complement`
- `grp.solvable.supersolvable-sylow-tower.proof-induct-from-the-largest-prime`
- `grp.solvable.supersolvable-sylow-tower.proof-swap-neighbouring-factors`
- `grp.solvable.sylow-systems-exist.proof-intersect-p-complements`
- `grp.solvable.triangular-matrices-solvable.proof-filtration-by-superdiagonals`
- `grp.solvable.triangular-matrices-solvable.proof-induct-on-the-size-through-the-last-column`

### series (80)

- `grp.series.abelian-composition-series.proof-simple-abelian-is-cyclic-of-prime-order`
- `grp.series.abelian-or-centreless-minimal-normal.proof-elements-of-order-p-form-a-characteristic-subgroup`
- `grp.series.arithmetic-from-jordan-holder.proof-composition-series-of-a-cyclic-group`
- `grp.series.butterfly-grid.proof-apply-the-butterfly-lemma-in-each-cell`
- `grp.series.cancellation-and-roots.proof-compare-remak-decompositions`
- `grp.series.cancellation-and-roots.proof-count-homomorphisms`
- `grp.series.central-automorphism.proof-apply-the-automorphism-to-a-conjugate`
- `grp.series.chain-conditions-closure.proof-count-generators`
- `grp.series.chain-conditions-closure.proof-intersection-and-image-determine-the-subgroup`
- `grp.series.characteristic-series.proof-operators-are-all-automorphisms`
- `grp.series.characteristically-simple-group.proof-largest-direct-product-of-automorphic-images`
- `grp.series.completely-reducible-groups.proof-maximal-direct-product-of-simple-normal-subgroups`
- `grp.series.completely-reducible-groups.proof-split-off-a-minimal-normal-subgroup`
- `grp.series.composition-factors-of-abelian-and-dihedral-groups.proof-add-up-along-the-series`
- `grp.series.composition-factors-of-abelian-and-dihedral-groups.proof-prime-order-factors-and-the-order-formula`
- `grp.series.composition-factors-of-products.proof-product-of-two-series`
- `grp.series.composition-factors-of-products.proof-series-through-a-direct-factor`
- `grp.series.composition-factors-of-symmetric-groups.proof-normal-subgroups-of-sn`
- `grp.series.composition-factors-of-symmetric-groups.proof-simple-subgroup-of-index-two-and-trivial-centre`
- `grp.series.composition-series-through-a-normal-subgroup.proof-refine-until-the-length-bound`
- `grp.series.composition-series-through-a-normal-subgroup.proof-splice-composition-series-of-the-factors`
- `grp.series.counting-composition-series.proof-flags-and-shuffles`
- `grp.series.counting-composition-series.proof-sum-over-maximal-normal-subgroups`
- `grp.series.decomposition-of-dihedral-groups.proof-centre-and-abelian-quotient-of-a-product`
- `grp.series.decomposition-of-dihedral-groups.proof-inspect-the-normal-subgroups`
- `grp.series.decomposition-of-dihedral-groups.proof-one-normal-subgroup-inside-all-others`
- `grp.series.dimension-from-jordan-holder.proof-exchange-lemma`
- `grp.series.dimension-from-jordan-holder.proof-flag-of-spans`
- `grp.series.direct-decomposition-exists.proof-extremal-direct-factor`
- `grp.series.direct-decomposition-exists.proof-keep-splitting-until-a-chain-condition-objects`
- `grp.series.direct-factors-and-idempotents.proof-projection-onto-a-factor`
- `grp.series.direct-factors-and-normality.proof-other-factors-commute`
- `grp.series.direct-factors-compose.proof-check-the-three-conditions`
- `grp.series.endomorphism-chains-stabilise.proof-apply-the-chain-conditions-to-kernels-and-images`
- `grp.series.endomorphisms-under-chain-conditions.proof-kernels-of-powers-increase`
- `grp.series.endomorphisms-under-chain-conditions.proof-largest-kernel-with-the-same-quotient`
- `grp.series.equivalence-ignores-trivial-factors.proof-isomorphisms-preserve-triviality`
- `grp.series.exchange-property.proof-composite-of-projections-is-an-automorphism`
- `grp.series.fitting-decomposition-of-a-linear-map.proof-ranks-of-powers-stabilise`
- `grp.series.fitting-decomposition-of-a-linear-map.proof-vector-space-as-an-operator-group`
- `grp.series.fitting-lemma-with-operators.proof-kernels-and-images-are-admissible`
- `grp.series.fitting-lemma.proof-count-orders-in-a-finite-group`
- `grp.series.fitting-lemma.proof-stabilise-then-split`
- `grp.series.groups-with-given-small-factors.proof-act-on-the-bottom-term`
- `grp.series.groups-with-given-small-factors.proof-order-and-a-normal-subgroup-of-prime-index`
- `grp.series.indecomposability-criteria.proof-both-factors-lie-in-the-one-maximal-normal-subgroup`
- `grp.series.indecomposability-criteria.proof-factors-meet-trivially`
- `grp.series.krull-remak-schmidt-for-finite-abelian-groups.proof-count-elements-killed-by-prime-powers`
- `grp.series.krull-remak-schmidt-for-finite-abelian-groups.proof-specialise-the-general-theorem`
- `grp.series.krull-remak-schmidt.proof-exchange-one-factor-at-a-time`
- `grp.series.length-additive.proof-composition-series-through-n`
- `grp.series.length-additive.proof-cut-a-composition-series-by-n`
- `grp.series.length-inequalities.proof-length-is-strictly-monotone`
- `grp.series.length-inequalities.proof-refine-and-count`
- `grp.series.max-and-min-are-independent.proof-subgroups-of-z-and-of-the-prufer-group`
- `grp.series.max-iff-subgroups-finitely-generated.proof-add-generators-one-at-a-time`
- `grp.series.max-iff-subgroups-finitely-generated.proof-largest-finitely-generated-subgroup`
- `grp.series.maximal-normal-subgroup.proof-take-a-largest-proper-normal-subgroup`
- `grp.series.minimal-normal-is-characteristically-simple.proof-characteristic-in-normal-is-normal`
- `grp.series.minimal-normal-subgroup-exists.proof-least-order-and-transport`
- `grp.series.minimal-normal-subgroup.proof-intersect-conjugates-of-a-maximal-normal-subgroup`
- `grp.series.minimal-normal-subgroup.proof-largest-direct-product-of-conjugates`
- `grp.series.minimal-normal-subgroup.proof-through-characteristically-simple`
- `grp.series.socle.proof-add-minimal-normal-subgroups-one-at-a-time`
- `grp.series.special-cases-of-operators.proof-unwind-admissibility`
- `grp.series.splicing-series.proof-correspondence-theorem`
- `grp.series.subnormal-closure-properties.proof-intersect-and-project`
- `grp.series.subnormal-coprime-index-normal.proof-largest-normal-pi-subgroup`
- `grp.series.subnormal-coprime-index-normal.proof-only-subgroup-of-its-order`
- `grp.series.subnormal-times-normal.proof-project-to-the-quotient-and-pull-back`
- `grp.series.sum-of-endomorphisms.proof-expand-the-product`
- `grp.series.sum-of-nilpotent-normal-endomorphisms.proof-commuting-nilpotents-and-the-binomial-theorem`
- `grp.series.sum-of-nilpotent-normal-endomorphisms.proof-kernel-of-one-summand-is-fixed-by-the-other`
- `grp.series.sum-of-several-normal-endomorphisms.proof-add-one-summand-at-a-time`
- `grp.series.two-maximal-normal-subgroups.proof-embed-in-the-product-of-quotients`
- `grp.series.two-maximal-normal-subgroups.proof-product-is-normal-and-larger`
- `grp.series.unique-composition-series.proof-first-step-is-forced`
- `grp.series.unique-composition-series.proof-subnormal-subgroups-form-a-chain`
- `grp.series.unique-decomposition-without-central-automorphisms.proof-centralisers-of-complementary-factors`
- `grp.series.unique-decomposition-without-central-automorphisms.proof-no-homomorphisms-to-the-centre`

