# Lane cert-1 (zoo, classification, sylow, actions): what waits for Astra

Written by Opus 5.6, 25 December 2026. Of 388 proofs without a certificate, 157 are certified and merged into `claude/inquiry-uniform-fibres` (all of sylow and actions, not online). The 231 below are open: 63 in classification, 168 in zoo. Nobody has started them.

## 1. Certificates needed

The full claims stand in `library/atoms/<cluster>/<id>.yaml`. The statement is in the field `proves`; where its name differs from the id of the proof, it is given below, and it is often narrower than the id suggests. Brief that worked: `/mnt/project-files/courses/cert-1/brief.md`. Folder: `lean/Arche/Lessons/Catalogue/Classification/` and `.../Zoo/`. Attach with `python3 tools/lean_accept.py <list> --attach CatalogueSmallGroups`.

Order: classification first, from batch C09 (twist) to C01, then the orders. The tables up to 7, 15 and 31 (`order-up-to-7`, `order-up-to-15`, `orders-16-to-31`) only assemble the others, so they come last.

What saves time:
- `Mathlib.GroupTheory.Sylow` with `Mathlib.Tactic` is enough for most files. Such a file compiles in seconds; `import Mathlib` doubles the memory, and so does any file that imports one of the files on the solids in `Lessons/Zoo`.
- Lemmas that exist: `Catalogue/Sylow/SharedS03` (orders p²q, pqr, Mersenne orders, index below p, normal complement, intersection of two Sylow subgroups), `SharedS04` (order 15, order 12 and A4), `SharedS04AlternatingFive` (Sylow numbers of A5), `SharedS05` (counting elements of prime order), `SharedS06` (presented groups, affine groups and semidirect products of order pq), and `Developments/SylowSimpleOrdersWhatANumberForbids/Shared` (what a Sylow number allows, embedding in a symmetric or alternating group).
- Mathlib's reflection `sr a` acts as i ↦ -a - i. The product `sr i * sr j` is `r (j - i)`.
- Mathlib's `QuaternionGroup n` is the dicyclic group of order 4n. `DihedralGroup n` has order 2n, and `DihedralGroup 0` is infinite.
- Mathlib's "transitive" allows the empty set; the library's definition does not. Add "non-empty" where it matters.
- "Every group of order n" needs a universe: `G : Type*` in the theorem, or a definition with an explicit universe, as in `SharedS06.Classification`.
- `decide` settles finite checks in groups of up to about 24 elements; for larger ones use `decide +kernel`, which adds no axiom. `native_decide` is refused.
- Two proofs of one statement need two theorems. Put the statement into one definition.
- In a scope write no "Proof A": the edit lint refuses it.
- When a concrete model is the subject (matrices, isometries, a presentation), the theorem must be about that model or contain the isomorphism with it.

### Batch C01: classification, cyclic-orders to faithful-c4-on-cp-unique (8)

Look first at: `Lessons/Classification/SplitData`, `Lessons/Products/SemidirectIsomorphismCriterion`, `InternalSemidirectProducts`.

- `grp.classification.cyclic-orders.proof-minimal-counterexample`
- `grp.classification.cyclic-orders.proof-normal-complement` proves `grp.classification.coprime-totient-implies-cyclic`
- `grp.classification.dic3-two-presentations.proof-maps-normal-form-and-model`
- `grp.classification.dic3-two-presentations.proof-tietze-and-twist-criterion`
- `grp.classification.dihedral-from-inverting-involution.proof-rotations-and-one-flip`
- `grp.classification.dihedral-or-quaternion-from-index-two-relations.proof-compare-the-normal-forms`
- `grp.classification.faithful-c4-on-cp-unique.proof-isomorphism-criterion`
- `grp.classification.faithful-c4-on-cp-unique.proof-replace-b-by-b-cubed`

### Batch C02: classification, gnu-doubling to normal-sylow-subgroups-of-order-twelve-by-counting (9)

Look first at: `Catalogue/Sylow/SharedS03` (`normal_complement`, `exists_intersection`, `normal_intersection`: enough for orders 120 and 180), `Lessons/PGroups/Order16Models`.

- `grp.classification.gnu-doubling.proof-cancellation`
- `grp.classification.gnu-doubling.proof-count-homomorphisms`
- `grp.classification.largest-order-dichotomy.proof-index-two`
- `grp.classification.no-simple-of-order-120.proof-index-three-in-a6`
- `grp.classification.no-simple-of-order-120.proof-too-many-five-cycles`
- `grp.classification.no-simple-of-order-180.proof-sylow-3-intersection`
- `grp.classification.nonabelian-order-8.proof-branch-of-the-tree`
- `grp.classification.nonabelian-order-8.proof-through-the-centre`
- `grp.classification.normal-sylow-subgroups-of-order-twelve-by-counting.proof-count-order-three-elements`

### Batch C03: classification, order-12-five-distinct to order-12 (6)

Look first at: `Catalogue/Sylow/OrderTwelve` (n2 = 1 or n3 = 1, and A4), `Lessons/Products/SemidirectOrderTwelve`.

- `grp.classification.order-12-five-distinct.proof-order-statistics`
- `grp.classification.order-12-five-distinct.proof-three-questions` proves `grp.classification.five-order-twelve-models-are-pairwise-nonisomorphic`
- `grp.classification.order-12-normal-sylow.proof-act-on-sylow-3-subgroups`
- `grp.classification.order-12-normal-sylow.proof-v4-by-c3`
- `grp.classification.order-12.proof-element-of-order-6` proves `grp.classification.order-twelve-completeness-of-the-list`
- `grp.classification.order-12.proof-normal-sylow-3`

### Batch C04: classification, order-18-model-invariants to order-2p (7)

Look first at: `Lessons/Products/OrderPCubed` for order 27; `Catalogue/Sylow/OrderTwicePrime` for order 2p.

- `grp.classification.order-18-model-invariants.proof-evaluate-centres-and-squares`
- `grp.classification.order-18.proof-canonical-forms`
- `grp.classification.order-18.proof-fixed-and-inverted-parts`
- `grp.classification.order-27.proof-centre-and-cube-map`
- `grp.classification.order-27.proof-twist-for-exponent-nine` proves `grp.classification.order-27-nonabelian-with-element-of-order-nine`
- `grp.classification.order-2p.proof-count-involutions`
- `grp.classification.order-2p.proof-twist-is-plus-or-minus-one`

### Batch C05: classification, order-30 to order-4p (8)

Look first at: `Catalogue/Sylow/OrderThirty` (cyclic normal subgroup of order 15), `OrderPSquaredQ`.

- `grp.classification.order-30.proof-by-counting`
- `grp.classification.order-30.proof-through-twice-odd`
- `grp.classification.order-4.proof-fill-the-table`
- `grp.classification.order-4.proof-largest-order`
- `grp.classification.order-4p-by-twist.proof-exhibit-a-pair`
- `grp.classification.order-4p-distinct.proof-centre-and-sylow-2`
- `grp.classification.order-4p.proof-centraliser-of-p`
- `grp.classification.order-4p.proof-semidirect-cases`

### Batch C06: classification, order-6 to order-complete-on-cyclic (6)

- `grp.classification.order-6.proof-coset-action`
- `grp.classification.order-6.proof-largest-order`
- `grp.classification.order-8.proof-abelian-then-centre`
- `grp.classification.order-8.proof-largest-element-order`
- `grp.classification.order-complete-on-cyclic.proof-map-the-generator`
- `grp.classification.order-complete-on-cyclic.proof-quotient-of-the-integers` proves `grp.classification.cyclic-group-standard-quotient`

### Batch C07: classification, order-p-squared-q-scheme to s4-index-two-is-a4 (8)

Look first at: `Catalogue/Sylow/OrderPSquaredQ`; the table up to 15 needs the certificates of orders 8 and 12 first.

- `grp.classification.order-p-squared-q-scheme.proof-conjugate-the-complement`
- `grp.classification.order-statistics-complete-up-to-15.proof-abelian-subgroup-test` proves `grp.classification.order-statistics-distinguish-the-models-up-to-fifteen`
- `grp.classification.order-statistics-complete-up-to-15.proof-compare-rows`
- `grp.classification.order-statistics-distinguish-the-models-up-to-fifteen.proof-compare-model-rows`
- `grp.classification.order-up-to-15.proof-assemble`
- `grp.classification.order-up-to-7.proof-assemble`
- `grp.classification.orders-16-to-31.proof-assemble`
- `grp.classification.s4-index-two-is-a4.proof-three-cycles-are-squares`

### Batch C08: classification, simple-order-filters to twice-odd-with-cyclic-half (6)

Look first at: `Catalogue/Sylow/NoSimpleGroupBelowSixty`, `SimpleOfOrder168`, `SimpleOfOrderSixty`, `OrderTwiceOdd`; `Lessons/SmallSimple`.

- `grp.classification.simple-order-filters.proof-from-earlier-results`
- `grp.classification.simple-up-to-200.proof-sieve-then-hand-cases`
- `grp.classification.solutions-of-x-to-the-d-in-abelian.proof-subgroup-test`
- `grp.classification.standard-invariants.proof-carry-across`
- `grp.classification.twice-odd-index-two.proof-regular-representation`
- `grp.classification.twice-odd-with-cyclic-half.proof-twist-then-model`

### Batch C09: classification, twist-congruence to twist-up-to-generator-change (5)

Look first at: `Catalogue/Sylow/OrderPQ`, `OrderPQPresentation`, `OrderPQAffine`: the twist t with t^p = 1 modulo q is treated there in full.

- `grp.classification.twist-congruence.proof-conjugate-repeatedly`
- `grp.classification.twist-congruence.proof-homomorphism-to-units` proves `grp.classification.twist-is-unit-and-has-order-dividing-conjugator-order`
- `grp.classification.twist-determines-the-group.proof-normal-form`
- `grp.classification.twist-up-to-generator-change.proof-act-on-cosets-of-b` proves `grp.classification.pq-nontrivial-twists-give-isomorphic-groups`
- `grp.classification.twist-up-to-generator-change.proof-replace-b-by-a-power`

### Batch Z01: zoo, a4-automorphisms to a4-subgroup-lattice (10)

Look first at: `lean/Arche/Drills/Claims/AlternatingFour`, Mathlib `GroupTheory/SpecificGroups/Alternating` (the four-group of A4 and its normality), `Catalogue/Sylow/OrderTwelve`.

- `grp.zoo.a4-automorphisms.proof-act-on-the-four-subgroups-of-order-three`
- `grp.zoo.a4-automorphisms.proof-conjugation-by-s4`
- `grp.zoo.a4-derived-subgroup-and-quotient.proof-quotient-of-order-three`
- `grp.zoo.a4-elements-and-classes.proof-centraliser-of-a-three-cycle`
- `grp.zoo.a4-elements-and-classes.proof-conjugate-by-the-four-group`
- `grp.zoo.a4-generators-and-presentation.proof-normal-four-subgroup-bounds-the-order`
- `grp.zoo.a4-normal-subgroups.proof-run-through-the-lattice`
- `grp.zoo.a4-normal-subgroups.proof-unions-of-classes`
- `grp.zoo.a4-subgroup-lattice.proof-class-sizes-cannot-sum-to-six` proves `grp.zoo.a4-has-no-subgroup-of-order-six`
- `grp.zoo.a4-subgroup-lattice.proof-index-two-contains-all-squares`

### Batch Z02: zoo, a4-unique-subgroup-of-order-12-in-s4 to a5-subgroups (9)

Look first at: `Catalogue/Sylow/SharedS04AlternatingFive` (orders, Sylow numbers and point stabiliser of A5), `Lessons/Permutations/AutOfSn`, `ClassSplitting`, `AlternatingSimple`.

- `grp.zoo.a4-unique-subgroup-of-order-12-in-s4.proof-squares-of-four-cycles`
- `grp.zoo.a5-automorphisms.proof-act-on-the-point-stabilisers`
- `grp.zoo.a5-classes.proof-centraliser-orders`
- `grp.zoo.a5-classes.proof-split-the-classes-of-s5` proves `grp.zoo.a5-class-sizes-by-splitting`
- `grp.zoo.a5-missing-subgroup-orders.proof-act-on-the-cosets`
- `grp.zoo.a5-missing-subgroup-orders.proof-element-orders-and-normalisers`
- `grp.zoo.a5-normal-subgroups.proof-class-sizes-and-lagrange`
- `grp.zoo.a5-normal-subgroups.proof-reach-a-three-cycle`
- `grp.zoo.a5-subgroups.proof-sort-by-order`

### Batch Z03: zoo, affine-group-of-fp to cn-automorphisms (8)

Look first at: `Lessons/Linear/AffineTranslations`, `Catalogue/Sylow/AffineMapsOfOrderPQ` for affine maps modulo q; Mathlib `IsCyclic`, `ZMod.unitOfCoprime`.

- `grp.zoo.affine-group-of-fp.proof-compose-affine-maps`
- `grp.zoo.binary-words-hamming-weight.proof-count-overlapping-ones`
- `grp.zoo.binary-words-hamming-weight.proof-sum-of-coordinates-is-linear` proves `grp.zoo.binary-word-parity-kernel`
- `grp.zoo.c7-c3-data-sheet.proof-centralisers-and-sylow` proves `grp.zoo.nonabelian-order-21-numerical-data`
- `grp.zoo.c7-c3-data-sheet.proof-conjugate-the-translation`
- `grp.zoo.circle-finite-subgroups.proof-killed-by-n-means-denominator-n`
- `grp.zoo.circle.proof-exponential-map` proves `grp.zoo.circle-exponential-isomorphism`
- `grp.zoo.cn-automorphisms.proof-image-of-a-generator`

### Batch Z04: zoo, cn-generators to d4-automorphisms (8)

- `grp.zoo.cn-generators.proof-bezout`
- `grp.zoo.cn-generators.proof-order-of-a-power`
- `grp.zoo.cn-quotients.proof-image-of-a-generator`
- `grp.zoo.cn-quotients.proof-reduce-modulo-the-index` proves `grp.zoo.finite-cyclic-quotient-by-reduction`
- `grp.zoo.cn-subgroup-lattice.proof-least-positive-element`
- `grp.zoo.cn-subgroup-lattice.proof-pull-back-to-the-integers` proves `grp.zoo.cyclic-subgroup-divisor-correspondence`
- `grp.zoo.d4-automorphisms.proof-conjugate-inside-the-octagon-group` proves `grp.zoo.square-automorphism-group-dihedral`
- `grp.zoo.d4-automorphisms.proof-count-generator-images`

### Batch Z05: zoo, d4-elements-and-classes to d4-subgroup-lattice (10)

Look first at: `Catalogue/Sylow/DihedralGroups` for normal forms in `DihedralGroup n`; finite claims about D4 by `decide`.

- `grp.zoo.d4-elements-and-classes.proof-centraliser-index` proves `grp.zoo.square-conjugacy-classes-and-centre`
- `grp.zoo.d4-elements-and-classes.proof-conjugate-by-the-generators`
- `grp.zoo.d4-fixes-the-centre-of-the-square.proof-opposite-corners-are-farthest`
- `grp.zoo.d4-normality-not-transitive.proof-conjugate-by-the-quarter-turn`
- `grp.zoo.d4-quotient-by-centre.proof-every-square-is-central`
- `grp.zoo.d4-quotient-by-centre.proof-not-cyclic-so-klein` proves `grp.zoo.square-central-quotient-klein`
- `grp.zoo.d4-realisations.proof-find-the-generators`
- `grp.zoo.d4-recognition.proof-match-the-multiplication-rules`
- `grp.zoo.d4-subgroup-lattice.proof-list-by-order`
- `grp.zoo.d4-subgroup-lattice.proof-specialise-the-dihedral-list`

### Batch Z06: zoo, dic3-data-sheet to dicn-small-and-odd-cases (8)

Look first at: Mathlib `GroupTheory/SpecificGroups/Quaternion`: `QuaternionGroup n` is the dicyclic group of order 4n.

- `grp.zoo.dic3-data-sheet.proof-read-off-the-normal-form`
- `grp.zoo.dic3-power-formula.proof-induct-on-the-exponent`
- `grp.zoo.dicn-classes.proof-conjugate-the-normal-forms`
- `grp.zoo.dicn-element-orders.proof-square-an-element-outside-the-cyclic-part`
- `grp.zoo.dicn-existence.proof-quotient-of-a-semidirect-product`
- `grp.zoo.dicn-matrix-model.proof-check-the-relations-on-matrices`
- `grp.zoo.dicn-small-and-odd-cases.proof-split-off-the-odd-part` proves `grp.zoo.dicyclic-small-and-odd-models`
- `grp.zoo.dicn-small-and-odd-cases.proof-two-involutions-would-be-needed` proves `grp.zoo.dicyclic-even-subgroups-intersect`

### Batch Z07: zoo, dicn-uniqueness to dn-conjugacy-classes (7)

- `grp.zoo.dicn-uniqueness.proof-normal-form-and-forced-products`
- `grp.zoo.dn-automorphisms.proof-images-of-the-two-generators`
- `grp.zoo.dn-axis-convention.proof-solve-for-fixed-vertices`
- `grp.zoo.dn-centre.proof-commute-with-both-generators`
- `grp.zoo.dn-centre.proof-read-off-the-singleton-classes` proves `grp.zoo.dihedral-centre-polygon-case`
- `grp.zoo.dn-conjugacy-classes.proof-centralisers-and-class-sizes`
- `grp.zoo.dn-conjugacy-classes.proof-conjugate-the-normal-form`

### Batch Z08: zoo, dn-derived-subgroup-and-quotients to dn-order (8)

Look first at: `Catalogue/Sylow/DihedralGroups`; `Lessons/Next/N11Portraits/PolygonGroup` for the symmetry group of the polygon.

- `grp.zoo.dn-derived-subgroup-and-quotients.proof-one-commutator-and-a-small-quotient`
- `grp.zoo.dn-involutions.proof-orders-in-the-normal-form`
- `grp.zoo.dn-minimal-generating-sets.proof-subgroup-generated-by-two-reflections`
- `grp.zoo.dn-normal-form.proof-coset-of-the-rotations`
- `grp.zoo.dn-normal-subgroups.proof-test-the-list-on-generators`
- `grp.zoo.dn-normal-subgroups.proof-unions-of-classes`
- `grp.zoo.dn-order.proof-adjacent-vertices`
- `grp.zoo.dn-order.proof-orbit-and-stabiliser-of-a-vertex` proves `grp.zoo.polygon-symmetry-count`

### Batch Z09: zoo, dn-presentation-rotation-reflection to elementary-abelian-automorphisms (8)

- `grp.zoo.dn-presentation-rotation-reflection.proof-map-onto-the-polygon-group` proves `grp.zoo.dihedral-presentation-and-images`
- `grp.zoo.dn-presentation-rotation-reflection.proof-normal-form-bounds-the-order` proves `grp.zoo.dihedral-generator-recognition`
- `grp.zoo.dn-presentation-w-z.proof-substitute-generators`
- `grp.zoo.dn-subgroup-count.proof-sum-over-divisors`
- `grp.zoo.dn-subgroups.proof-intersect-with-the-rotations`
- `grp.zoo.dn-two-involutions.proof-product-plays-the-rotation`
- `grp.zoo.dn-vertex-labelling.proof-read-off-the-labels`
- `grp.zoo.elementary-abelian-automorphisms.proof-additive-maps-are-linear`

### Batch Z10: zoo, elementary-abelian-subgroup-count to gl2-f3-acts-on-four-lines (9)

- `grp.zoo.elementary-abelian-subgroup-count.proof-count-lines-by-nonzero-vectors` proves `grp.zoo.elementary-abelian-line-count`
- `grp.zoo.elementary-abelian-subgroup-count.proof-count-ordered-bases`
- `grp.zoo.elementary-abelian-subgroups-are-subspaces.proof-multiples-are-sums`
- `grp.zoo.euclidean-plane-classification.proof-split-by-orientation-and-fixed-points`
- `grp.zoo.f20-data-sheet.proof-fixed-points-of-affine-maps`
- `grp.zoo.f20-not-dicyclic.proof-compare-centres` proves `grp.zoo.f20-dic5-centres-distinguish`
- `grp.zoo.f20-not-dicyclic.proof-count-involutions` proves `grp.zoo.f20-dic5-involutions-distinguish`
- `grp.zoo.generalised-quaternion-groups.proof-an-abelian-subgroup-meets-the-cyclic-part-in-the-centre`
- `grp.zoo.gl2-f3-acts-on-four-lines.proof-kernel-is-the-scalars`

### Batch Z11: zoo, gl2-f3-data-sheet to order-two-forced (9)

Look first at: `Lessons/Linear/ConjugacyClassesOfGL2`, `InvolutionsAndQuaternionsInSL2`, `BinaryTetrahedral`.

- `grp.zoo.gl2-f3-data-sheet.proof-normal-forms-and-the-map-to-s4`
- `grp.zoo.gl2-f3-not-a-direct-product.proof-centre-and-elements-of-order-eight`
- `grp.zoo.heisenberg-p-data-sheet.proof-commutators-land-in-the-corner`
- `grp.zoo.heisenberg-p-exponent.proof-induct-with-a-central-commutator`
- `grp.zoo.heisenberg-p-exponent.proof-one-plus-nilpotent-binomial`
- `grp.zoo.index-two-subgroup-contains-squares.proof-two-cosets-only`
- `grp.zoo.infinite-dihedral-models.proof-normalise-the-reflection-centres`
- `grp.zoo.order-two-forced.proof-fill-the-table`
- `grp.zoo.order-two-forced.proof-order-divides-two`

### Batch Z12: zoo, pruefer-group-subgroups to q-ascending-union (6)

Look first at: `Lessons/SmallSimple/OneSixtyEight`; the rationals: Mathlib `Subgroup` of `Multiplicative ℚ` or `AddSubgroup ℚ`.

- `grp.zoo.pruefer-group-subgroups.proof-largest-order-present`
- `grp.zoo.pruefer-group-subgroups.proof-pull-back-to-the-rationals` proves `grp.zoo.pruefer-proper-subgroups-are-layers`
- `grp.zoo.psl2-f7-classes-and-simplicity.proof-class-sizes-and-lagrange`
- `grp.zoo.psl2-f7-fano-model.proof-check-relations-on-generators`
- `grp.zoo.psl2-f7-presentation.proof-normal-form-and-count`
- `grp.zoo.q-ascending-union.proof-every-denominator-divides-a-factorial`

### Batch Z13: zoo, q-divisibility-consequences to q8-automorphisms (11)

- `grp.zoo.q-divisibility-consequences.proof-divide-by-the-index`
- `grp.zoo.q-finitely-generated-subgroups-cyclic.proof-common-denominator`
- `grp.zoo.q-finitely-generated-subgroups-cyclic.proof-two-generators-then-induct` proves `grp.zoo.q-finitely-generated-cyclic-by-pairwise-gcd`
- `grp.zoo.q-mod-z-torsion.proof-clear-the-denominator`
- `grp.zoo.q-no-minimal-or-maximal-subgroup.proof-shrink-by-doubling-and-divide-by-the-index`
- `grp.zoo.q-not-finitely-generated.proof-a-prime-missing-from-the-denominators`
- `grp.zoo.q-not-finitely-generated.proof-halve-the-generator` proves `grp.zoo.q-is-not-finitely-generated`
- `grp.zoo.q-subgroup-classification.proof-rescale-then-read-off-one-prime-at-a-time`
- `grp.zoo.q-subgroup-invariants.proof-least-positive-integer-and-division`
- `grp.zoo.q8-automorphisms.proof-conjugation-inside-gl2-f3` proves `grp.zoo.quaternion-eight-automorphism-group-s4`
- `grp.zoo.q8-automorphisms.proof-count-ordered-generating-pairs`

### Batch Z14: zoo, q8-classes-and-centre to roots-of-unity-cyclic (10)

Look first at: Mathlib `QuaternionGroup 2`; `Lessons/Products/QuaternionNoProduct`.

- `grp.zoo.q8-classes-and-centre.proof-conjugate-by-the-generators`
- `grp.zoo.q8-generators.proof-normal-form-from-the-relations`
- `grp.zoo.q8-hamiltonian.proof-conjugates-are-the-element-or-its-inverse`
- `grp.zoo.q8-hamiltonian.proof-index-two-or-central`
- `grp.zoo.q8-minimal-permutation-degree.proof-every-nontrivial-stabiliser-contains-minus-one`
- `grp.zoo.q8-multiplication.proof-multiply-the-matrices`
- `grp.zoo.q8-subgroup-lattice.proof-list-by-order`
- `grp.zoo.q8-versus-d4.proof-count-involutions`
- `grp.zoo.roots-of-unity-cyclic.proof-exponential-map-from-z-mod-n`
- `grp.zoo.roots-of-unity-cyclic.proof-roots-of-a-polynomial-in-a-field` proves `grp.zoo.complex-nth-roots-form-cyclic-group`

### Batch Z15: zoo, s3-automorphisms to s3-subgroup-lattice (12)

Look first at: `Catalogue/Actions/NaturalActionOfS3`; Mathlib `Equiv.Perm (Fin 3)` with `decide`.

- `grp.zoo.s3-automorphisms.proof-act-on-the-three-involutions`
- `grp.zoo.s3-automorphisms.proof-count-generator-images`
- `grp.zoo.s3-classes-and-centre.proof-centralisers-of-the-generators` proves `grp.zoo.s3-classes-and-trivial-centre`
- `grp.zoo.s3-classes-and-centre.proof-cycle-types`
- `grp.zoo.s3-exponent.proof-lcm-of-element-orders`
- `grp.zoo.s3-product-of-reflection-subgroups.proof-closure-fails`
- `grp.zoo.s3-product-of-reflection-subgroups.proof-size-four-does-not-divide-six`
- `grp.zoo.s3-realisations.proof-act-on-the-nonzero-vectors` proves `grp.zoo.gl2-f2-on-three-vectors`
- `grp.zoo.s3-realisations.proof-extend-linearly` proves `grp.zoo.gl2-f2-on-three-vectors`
- `grp.zoo.s3-realisations.proof-label-the-vertices` proves `grp.zoo.triangle-symmetries-as-permutations`
- `grp.zoo.s3-subgroup-lattice.proof-count-by-order`
- `grp.zoo.s3-subgroup-lattice.proof-what-two-elements-generate`

### Batch Z16: zoo, s3-times-c2 to s4-subgroups-of-order-6 (8)

Look first at: `Lessons/Permutations/SmallIndexInS4`, `SymmetricNormal`; `Catalogue/Actions/FixedPointsOnClasses`.

- `grp.zoo.s3-times-c2.proof-centre-by-components-and-hexagon`
- `grp.zoo.s4-cycle-types.proof-classes-from-centralisers` proves `grp.zoo.s4-cycle-type-class-sizes`
- `grp.zoo.s4-cycle-types.proof-count-by-choosing-cycles`
- `grp.zoo.s4-normal-series.proof-unions-of-classes`
- `grp.zoo.s4-quotient-by-v4.proof-act-on-the-three-pairings` proves `grp.zoo.s4-action-on-pairings`
- `grp.zoo.s4-quotient-by-v4.proof-point-stabiliser-is-a-complement` proves `grp.zoo.s4-point-stabiliser-complement`
- `grp.zoo.s4-subgroups-of-order-6.proof-normal-three-cycle-subgroup-fixes-a-point`
- `grp.zoo.s4-subgroups-of-order-6.proof-orbit-sizes-divide-six`

### Batch Z17: zoo, s4-subgroups to sl2-f3-data-sheet (6)

Look first at: `Lessons/Permutations/SubgroupOrdersOfSn`, `SymmetricNormal`; `Lessons/Linear/SylowOfSL2`.

- `grp.zoo.s4-subgroups.proof-sort-by-order`
- `grp.zoo.s4-sylow-subgroups.proof-stabilisers-of-the-splittings`
- `grp.zoo.s5-classes.proof-classes-from-centralisers` proves `grp.zoo.s5-class-sizes-by-cycle-type`
- `grp.zoo.s5-classes.proof-count-by-cycle-type`
- `grp.zoo.s5-normal-subgroups-and-subgroups.proof-intersect-with-a5`
- `grp.zoo.sl2-f3-data-sheet.proof-sort-by-trace`

### Batch Z18: zoo, sl2-f3-no-subgroup-of-order-12 to v4-automorphisms (12)

Look first at: `Lessons/Linear/SylowOfSL2ByOneInvolution`, `TwoByTwoNormalForm`.

- `grp.zoo.sl2-f3-no-subgroup-of-order-12.proof-index-two-would-hold-all-elements-of-order-three`
- `grp.zoo.sl2-f3-no-subgroup-of-order-12.proof-push-down-to-a4`
- `grp.zoo.sl2-f3-not-s4.proof-count-involutions`
- `grp.zoo.sl2-f3-quaternion-subgroup.proof-elements-of-order-four-close-up` proves `grp.zoo.sl2-f3-unique-quaternion-sylow`
- `grp.zoo.sl2-f3-quaternion-subgroup.proof-only-one-subgroup-of-order-eight` proves `grp.zoo.sl2-f3-unique-quaternion-sylow`
- `grp.zoo.sl2-trace-count.proof-count-off-diagonal-products`
- `grp.zoo.smallest-equal-order-statistics.proof-distinguish-the-small-groups`
- `grp.zoo.smallest-hamiltonian-group.proof-check-the-nonabelian-candidates`
- `grp.zoo.smallest-nonabelian-group.proof-read-the-small-order-classification`
- `grp.zoo.two-by-two-normal-form.proof-cyclic-vector`
- `grp.zoo.v4-automorphisms.proof-change-of-basis-over-f2`
- `grp.zoo.v4-automorphisms.proof-permute-the-involutions`

### Batch Z19: zoo, v4-characterisation to zn-is-a-group (9)

Look first at: Mathlib `IsKleinFour`; `Lessons/First/W2Closure/OrderFour`.

- `grp.zoo.v4-characterisation.proof-fill-the-table`
- `grp.zoo.v4-characterisation.proof-internal-direct-product`
- `grp.zoo.v4-realisations.proof-check-the-characterisation`
- `grp.zoo.v4-subgroup-lattice.proof-sort-by-order`
- `grp.zoo.v4.proof-read-the-table` proves `grp.zoo.v4-data`
- `grp.zoo.z-automorphisms.proof-image-of-one`
- `grp.zoo.z-subgroups.proof-division-with-remainder`
- `grp.zoo.zn-is-a-group.proof-reduce-from-the-integers`
- `grp.zoo.zn-is-a-group.proof-transport-from-the-quotient`

## 2. Claims found imprecise

All corrected in the same pull request:
- `grp.sylow.order-pq-relation` and `grp.sylow.nonabelian-order-pq-is-affine` did not say that p < q are primes. Read alone, the first is false: in S3 with p = 3, q = 2.
- `grp.sylow.forced-means-normal` used "forced at p", p^a and S without saying what they are. The definition now stands in the statement.
- `grp.sylow.existence.proof-class-equation-induction` listed Cauchy's theorem as a prerequisite, though the text says that only the abelian case is used.
- `grp.actions.orbits-on-pairs`: the closing remark on average and variance had no proof. The proof now has it.
- `grp.sylow.order-pq-presentation.proof-map-onto-the-affine-group`: the comparison said that the proof never mentions a presentation; it does.
- `grp.sylow.containment.proof-enlarge-then-conjugate` cited "(F1)", a label that is not in the atom.

Not corrected: `grp.sylow.existence.proof-maximal-subgroup-index` uses "(F2)" in the same way, but says beside it what is meant.

No text of the open 231 has been read closely, so faults in them are still to be found.

## 3. Review of the 157 certificates

The writer read every theorem next to its page. Nobody independent has. Worth a look first, because the certificate or its route departs most from the prose:
- `grp.sylow.sylow-of-sn` (two proofs): a long structure in `Catalogue/Sylow/SharedS09Blocks`, with blocks and wreath products.
- `grp.sylow.sylow-of-gl` (two proofs): `Catalogue/Sylow/SharedS08Flags`; flags carry both ends, 0 and the whole space.
- `grp.sylow.order-pq` and `order-pq-presentation`: `SharedS06`, `OrderPQPresentation`.
- `grp.sylow.simple-168-first-facts`: the centraliser of P is found by another way than in the prose.
- `grp.actions.rotation-group-orders`, `dodecahedron-is-a5`, `cube-colourings`: about coordinate models; that these are the regular solids is taken as known.
- `grp.actions.finitely-many-groups-with-k-classes`: finiteness is stated through group laws on {0, ..., n-1}.
Remarks of a statement that only point to other pages are mostly left out, and most scopes say so.
