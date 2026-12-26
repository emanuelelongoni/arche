# Lane cert-3: what waits for Astra (foundations, cosets, order, homomorphisms)

Written on 25 December 2026 by Opus 5.6, thread "Certify proofs on foundations of groups".

## State

- No certificate is missing: all 414 proofs without one now have one (PR 1705, merged into `claude/inquiry-uniform-fibres`, not online). With the older ones, 554 of 554 proofs of these four clusters are certified.
- `tools/lean_accept.py` accepted all 414: they compile, and use only `propext`, `Classical.choice` and `Quot.sound`.
- The work is by Opus 5.6 and has had no independent review. What remains for Astra is that review.
- Lean: `lean/Arche/Lessons/GroupProofs/{Foundations,Cosets,Order,Homomorphisms}/`. Imports: `lean/Arche/Lessons/Index/Cert_3.lean`. Scopes stand in the field `lean:` of each proof atom.

## Review, in this order

1. **Order (97) and homomorphisms (79): compare each Lean statement with the claim (`proves:`).** Only the subagent that wrote the certificate has compared all of them; the briefing session read 16. List at the end.
2. **Certificates with a judgment call:**
   - `grp.order.zorn-equivalents.proof-round-of-implications`, file `Order/ChoiceEquivalents.lean`: excluded middle is a visible premise `em`, because Lean derives it from choice; the theorem avoids `Classical.choice`.
   - `grp.order.every-set-a-group.proof-multiply-into-a-well-ordered-part`: the same, with maps and operations stated as graphs; Hartogs' lemma is proved in the file.
   - `grp.order.maximal-subgroup-exists.proof-enumerate-a-countable-group`: "In ZF" holds for the lemma `core`; the listed theorem restates it with Mathlib's notions and uses choice.
   - `grp.homs.d3-is-s3` (both): D_n is defined as the isometries that keep the set of corners.
   - `grp.order.ore-locally-cyclic` (three proofs): finite and infinite cyclic groups treated together through the index; the structure theorem is TauCeti's.
   - `grp.foundations.cyclic-by-counting` and `units-mod-prime-cyclic`: Mathlib supplies the root bound and the counting criterion, as the prose cites them.
3. **Foundations (149) and cosets (89):** a second Opus 5.6 subagent compared all of them and changed no Lean statement, only scope texts. A sample is enough.

## Sentences corrected in PR 1705 (please check the new wording)

`grp.foundations.`: at-most-phi-elements-of-order-d (remark), cyclic-classification (remark), isomorphism-preserves-order (remark), totient-sum, three-consecutive-powers.proof-compare-consecutive-identities (last remark), laws-of-exponents.proof-shift-the-exponent-by-one (idea and last remark), coprime-factorisation.proof-bezout-split, order-of-commuting-product.proof-raise-to-kill-one-factor. `grp.cosets.`: disjoint-normals-commute.proof-commutator-lies-in-both, power-lands-in-finite-index.proof-pigeonhole-on-cosets (**a new paragraph of proof**). `grp.order.`: convex-sets (remark on dimension), knaster-tarski.proof-meet-of-the-pre-fixed-points (punctuation).

## Still imprecise, not corrected

- `grp.foundations.generator-test.proof-a-proper-divisor-divides-a-maximal-one`: after the end mark stand paragraphs that belong to the theorem on units modulo p.
- `grp.order.finite-index-sublattice` (both proofs), `grp.order.height-and-levels.proof-peel-off-the-maximal-elements`: "statement 1", "statement 3", "statement 4" are numbers of the parent atom, not of the atom in `proves:`.
- `grp.foundations.cayley-table` ends with a dangling "Then:".
- `grp.foundations.cyclic-by-counting`: "uses even fewer" bounds; for n prime the lists agree, so "uses only some of them" is safe.
- `grp.foundations.generated-by-commuting.proof-centralise-twice`: the "in particular" for finite S is not derived in the prose (insert zero powers). The Lean proves it.
- A change elsewhere has replaced names such as "Proof B above" by descriptions. In the two atoms of ours where we met it, the new reference was wrong or pointed to nothing. A search for "proof above" in `library/atoms` is worth while.

## What saves time

- Mathlib's `Set.ncard`, `Nat.card`, `Subgroup.index` and `orderOf` are 0 for infinite: state infinite cases with `Set.encard`, cardinals or `IsOfFinOrder`.
- Two proofs of one claim: put the claim into one `def ... : Prop` and prove it twice.
- Useful files to import: `Foundations/IntegerLattice` (subgroups of Z), `Foundations/LatticeOfCyclicGroup` and `Order/CyclicSubgroupsAsDivisors` (subgroups of a cyclic group), `Order/OreDistributive`, `Homomorphisms/UniqueMaximalSubgroup` (`exists_maximal_above`, by Zorn), `Order/ChoiceEquivalents`.
- `Nat.card_zpowers`, `orderOf_dvd_iff_pow_eq_one`, `zpow_eq_zpow_iff_modEq`, `Subgroup.relIndex_mul_index`, `Subgroup.isCoatom`-style statements with `IsCoatom`, `QuotientGroup.quotientInfEquivProdNormalQuotient` do most of the routine work.

## Order: 97 certificates not compared a second time

- `grp.order.abelian-maximal-subgroup-criterion.proof-simple-abelian-quotient`
- `grp.order.acc-iff-maximal-condition.proof-keep-choosing-a-larger-element`
- `grp.order.algebraic-closure-operator.proof-finite-subsets-form-a-directed-family`
- `grp.order.basis-exists.proof-maximal-independent-set`
- `grp.order.basis-exists.proof-well-order-and-keep-what-is-new`
- `grp.order.boolean-subgroup-lattice.proof-atoms-have-distinct-prime-orders`
- `grp.order.boolean-subgroup-lattice.proof-distributive-so-cyclic-then-divisors`
- `grp.order.bourbaki-witt.proof-iterate-through-the-ordinals`
- `grp.order.bourbaki-witt.proof-the-least-tower-is-a-chain`
- `grp.order.canonical-factorisation.proof-send-each-value-to-its-fibre`
- `grp.order.chain-length-bound.proof-indices-multiply`
- `grp.order.closure-operator.proof-closed-sets-and-back`
- `grp.order.complete-lattice.proof-join-is-the-meet-of-the-upper-bounds`
- `grp.order.conjugates-form-antichain.proof-iterate-until-the-identity`
- `grp.order.conjugates-form-antichain.proof-same-size-or-same-index`
- `grp.order.equivalence-from-subset.proof-match-axiom-with-axiom`
- `grp.order.equivalence-and-partition.proof-fibres-of-a-surjection`
- `grp.order.counting-by-classes.proof-disjoint-union`
- `grp.order.covering-and-hasse.proof-longest-chain-is-saturated`
- `grp.order.covering-and-hasse.proof-split-the-interval`
- `grp.order.down-set-embedding.proof-membership-is-the-order`
- `grp.order.convex-sets.proof-segments-and-combinations`
- `grp.order.diamond-isomorphism.proof-modular-law-twice`
- `grp.order.diamond-isomorphism.proof-second-isomorphism-and-correspondence`
- `grp.order.distributive-lattice.proof-expand-and-absorb`
- `grp.order.every-set-a-group.proof-finite-subsets-under-symmetric-difference`
- `grp.order.every-set-a-group.proof-multiply-into-a-well-ordered-part`
- `grp.order.finite-index-sublattice.proof-intersect-the-finitely-many-conjugates`
- `grp.order.finite-index-sublattice.proof-kernel-of-the-action-on-cosets`
- `grp.order.finite-lattice-is-complete.proof-induct-on-the-number-of-elements-joined`
- `grp.order.finite-monotone-bijection.proof-count-comparable-pairs`
- `grp.order.finite-monotone-bijection.proof-inverse-is-a-power`
- `grp.order.finite-poset-has-maximal.proof-climb-until-stuck`
- `grp.order.finite-poset-has-maximal.proof-induct-on-size`
- `grp.order.finitely-many-subgroups.proof-finite-union-of-finite-cyclic-subgroups`
- `grp.order.galois-closure.proof-apply-the-maps-three-times`
- `grp.order.galois-closure.proof-compare-the-upper-bounds`
- `grp.order.generated-from-below.proof-least-fixed-point-of-one-round`
- `grp.order.generated-from-below.proof-the-union-of-the-stages-is-closed`
- `grp.order.hausdorff-maximality.proof-fixed-point-on-the-poset-of-chains`
- `grp.order.hausdorff-maximality.proof-zorn-on-the-poset-of-chains`
- `grp.order.height-and-levels.proof-heights-rise-along-the-order`
- `grp.order.height-and-levels.proof-peel-off-the-maximal-elements`
- `grp.order.image-and-preimage.proof-indicators-and-adjunction`
- `grp.order.inductive-properties-of-subgroups.proof-zorn-on-subgroups-with-the-property`
- `grp.order.intersection-structure.proof-infima-are-intersections`
- `grp.order.isomorphism-invariants.proof-transport-the-defining-property`
- `grp.order.join-of-subgroups.proof-alternating-words-collapse`
- `grp.order.knaster-tarski.proof-iterate-from-the-bottom`
- `grp.order.knaster-tarski.proof-meet-of-the-pre-fixed-points`
- `grp.order.lattice-inequalities.proof-test-against-the-bound`
- `grp.order.lattice.proof-order-to-operations-and-back`
- `grp.order.m3-n5-criterion.proof-a-modular-failure-spans-a-diamond`
- `grp.order.map-between-quotients.proof-compose-then-factor`
- `grp.order.maximal-and-greatest.proof-antisymmetry-twice`
- `grp.order.maximal-normal-subgroup-exists.proof-chain-of-proper-normal-subgroups`
- `grp.order.maximal-subgroup-exists.proof-avoid-the-last-generator`
- `grp.order.maximal-subgroup-exists.proof-chain-of-proper-subgroups`
- `grp.order.maximal-subgroup-exists.proof-enumerate-a-countable-group`
- `grp.order.modular-chain-lengths.proof-induct-across-a-diamond`
- `grp.order.modular-chain-lengths.proof-measure-both-sides-of-the-diamond`
- `grp.order.modular-chain-lengths.proof-push-the-chain-above-the-first-cover`
- `grp.order.modular-lattice.proof-count-with-the-product-formula`
- `grp.order.modular-lattice.proof-dedekind-law-for-products`
- `grp.order.multiset-as-orbit.proof-match-the-fibres`
- `grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form`
- `grp.order.normal-subgroup-lattice.proof-conjugate-each-factor`
- `grp.order.normal-subgroup-lattice.proof-fixed-points-of-lattice-automorphisms`
- `grp.order.one-maximal-subgroup.proof-an-element-outside-generates`
- `grp.order.order-isomorphism.proof-embedding-is-injective`
- `grp.order.ore-locally-cyclic.proof-ab-is-central-then-a-klein-quotient`
- `grp.order.ore-locally-cyclic.proof-finite-case-through-the-primary-parts`
- `grp.order.ore-locally-cyclic.proof-reduce-to-a-cyclic-subgroup`
- `grp.order.pentagon-criterion.proof-a-failing-triple-spans-a-pentagon`
- `grp.order.preorder-quotient.proof-descend-to-classes`
- `grp.order.preorder-quotient.proof-principal-down-sets`
- `grp.order.product-empty-cases.proof-count-the-choice-functions`
- `grp.order.product-of-coprime-lattices.proof-a-power-isolates-each-coordinate`
- `grp.order.product-of-coprime-lattices.proof-no-common-quotient`
- `grp.order.subgroup-lattice.proof-build-the-join-from-words`
- `grp.order.subgroup-lattice.proof-subgroups-are-intersection-closed`
- `grp.order.subgroups-form-a-chain.proof-any-two-elements-lie-in-one-cyclic-subgroup`
- `grp.order.subgroups-of-cyclic-as-divisors.proof-one-subgroup-of-each-order`
- `grp.order.subgroups-of-cyclic-as-divisors.proof-pull-back-from-the-integers`
- `grp.order.sublattice-and-homomorphism.proof-order-is-encoded-by-meet`
- `grp.order.supremum.proof-two-least-upper-bounds-agree`
- `grp.order.union-of-chain-of-subgroups.proof-two-elements-in-one-member`
- `grp.order.well-founded-induction.proof-minimal-counterexample`
- `grp.order.well-defined-map.proof-compose-with-a-section`
- `grp.order.well-defined-operation.proof-product-relation`
- `grp.order.zorn-equivalents.proof-round-of-implications`
- `grp.order.zorn-for-set-families.proof-union-is-the-upper-bound`
- `grp.order.tukey-finite-character.proof-finite-subsets-sit-in-one-member`
- `grp.order.zorn.proof-bound-of-a-maximal-chain`
- `grp.order.well-ordering-theorem.proof-zorn-on-well-ordered-subsets`
- `grp.order.zorn.proof-transfinite-climb`
- `grp.order.well-ordering-theorem.proof-choose-the-next-element`

## Homomorphisms: 79 certificates not compared a second time

- `grp.homs.aut-of-cyclic.proof-filter-the-power-maps`
- `grp.homs.aut-of-cyclic.proof-generators-to-generators`
- `grp.homs.aut-of-s3.proof-generator-images`
- `grp.homs.aut-of-s3.proof-permute-transpositions`
- `grp.homs.aut-of-v4.proof-by-the-table`
- `grp.homs.aut-of-v4.proof-linear-algebra`
- `grp.homs.automorphism-group.proof-subgroup-of-sym`
- `grp.homs.automorphisms-permute-classes.proof-push-through-f`
- `grp.homs.butterfly-body-meets-wings.proof-chase-elements`
- `grp.homs.butterfly-body-meets-wings.proof-dedekind`
- `grp.homs.butterfly-normality.proof-conjugate-by-hand`
- `grp.homs.butterfly-normality.proof-kernels-and-preimages`
- `grp.homs.butterfly.proof-diamond`
- `grp.homs.butterfly.proof-kill-a0-first`
- `grp.homs.butterfly.proof-wing-to-wing`
- `grp.homs.centre-characteristic.proof-kernel-of-conjugation`
- `grp.homs.centre-characteristic.proof-push-the-property`
- `grp.homs.characteristic-equivalent-forms.proof-apply-to-the-inverse`
- `grp.homs.characteristic-implies-normal.proof-conjugations-are-automorphisms`
- `grp.homs.characteristic-in-normal.proof-restrict-a-conjugation`
- `grp.homs.characteristic-transitive.proof-restrict-to-the-middle`
- `grp.homs.circle-models.proof-explicit-maps`
- `grp.homs.conjugation-automorphism.proof-compute`
- `grp.homs.counting-homs-from-cyclic.proof-read-off`
- `grp.homs.cyclic-unit-groups.proof-coprime-cyclic-factors`
- `grp.homs.cyclic-unit-groups.proof-count-involutions`
- `grp.homs.d3-is-s3.proof-faithful-action-and-count`
- `grp.homs.d3-is-s3.proof-normal-form-and-relation`
- `grp.homs.determined-on-generators.proof-equaliser-subgroup`
- `grp.homs.determined-on-generators.proof-evaluate-words`
- `grp.homs.extension-closed-class.proof-quotient-of-semidirect-product`
- `grp.homs.extension-closed-class.proof-second-isomorphism`
- `grp.homs.fixed-point-free-automorphism.proof-fibres-of-phi`
- `grp.homs.fixed-point-free-automorphism.proof-injective-then-count`
- `grp.homs.homs-between-cyclic.proof-solve-the-congruence`
- `grp.homs.homs-between-cyclic.proof-unique-subgroup`
- `grp.homs.homs-from-cyclic.proof-exponents-agree`
- `grp.homs.homs-from-cyclic.proof-factor-through-z-mod-n`
- `grp.homs.homs-from-cyclic.proof-graph-subgroup`
- `grp.homs.homs-from-cyclic.proof-normal-form`
- `grp.homs.homs-from-simple.proof-the-kernel-is-normal`
- `grp.homs.image-preimage-set-rules.proof-chase-elements`
- `grp.homs.inn-not-cyclic.proof-inside-inn`
- `grp.homs.inn-not-cyclic.proof-through-central-quotient`
- `grp.homs.inner-automorphisms.proof-cosets-of-centre`
- `grp.homs.inner-automorphisms.proof-first-isomorphism`
- `grp.homs.inverse-of-isomorphism.proof-pull-back-through-f`
- `grp.homs.inversion-automorphism.proof-cancel`
- `grp.homs.isomorphism-equivalence.proof-identity-inverse-composite`
- `grp.homs.isomorphism-invariants.proof-divisibility-both-ways`
- `grp.homs.isomorphism-invariants.proof-transport-each-property`
- `grp.homs.maximal-normal-subgroup.proof-correspondence-of-normal-subgroups`
- `grp.homs.n-over-c.proof-first-isomorphism`
- `grp.homs.normal-hall-characteristic.proof-image-in-the-quotient`
- `grp.homs.normal-hall-characteristic.proof-order-in-the-quotient`
- `grp.homs.order-of-image-coprime.proof`
- `grp.homs.order-of-image-element.proof-count-fibres`
- `grp.homs.order-of-image-element.proof-powers`
- `grp.homs.order-of-image-finite-codomain.proof`
- `grp.homs.order-of-image-finite-domain.proof`
- `grp.homs.order-of-image-index.proof`
- `grp.homs.order-of-one-plus-p.proof-read-off-the-exponent`
- `grp.homs.outer-automorphism-group.proof-quotient-by-normal`
- `grp.homs.power-subgroup-fully-invariant.proof-generators-to-generators`
- `grp.homs.powers-near-one.proof-binomial-induction`
- `grp.homs.quotient-of-product.proof-map-on-cosets`
- `grp.homs.quotient-of-product.proof-surjection-onto-the-product`
- `grp.homs.short-exact-sequence.proof-kernel-and-first-isomorphism`
- `grp.homs.simple-abelian.proof-name-a-subgroup`
- `grp.homs.simple-abelian.proof-power-maps`
- `grp.homs.two-maximal-normal.proof-image-contains-both-factors`
- `grp.homs.two-maximal-normal.proof-solve-for-an-element`
- `grp.homs.unique-maximal-subgroup.proof-normal-then-correspondence`
- `grp.homs.units-mod-n-decomposition.proof-injective-then-count`
- `grp.homs.units-mod-n-decomposition.proof-build-the-preimage`
- `grp.homs.units-mod-odd-prime-power.proof-coprime-orders`
- `grp.homs.units-mod-odd-prime-power.proof-lift-a-generator`
- `grp.homs.units-mod-power-of-two.proof-repeated-squaring`
- `grp.homs.units-mod-power-of-two.proof-split-off-minus-one`

