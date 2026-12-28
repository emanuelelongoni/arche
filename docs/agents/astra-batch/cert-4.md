# Lane cert-4: what remains for Astra (linear, permutations, abelian, and 23 proofs outside group theory)

Written on 25 December 2026 by Opus 5.6, thread "Certify proofs on matrix groups, permutations". Paths such as `LinBasics/` lie under `lean/Arche/Lessons/CertFour/`.

## State

- 386 proofs had no certificate. 175 have one now. 211 remain, listed below. None of the 211 was tried, so nothing is known to be out of reach.
- The 175 are Opus 5.6 work and have had no independent review. All final statements were compared with their claims by the writer; the Lean proofs were not read line by line.

## Review of the 175: where to look first

- `grp.abelian.generators-and-invariant-factors` (both proofs): the invariant factor decomposition is given data; its existence is not proved there.
- `grp.permutations.a4-not-simple`: simplicity of A_n for n at least 5 comes from Mathlib, as the claim cites it.
- `grp.permutations.sign-formulas`, `sign`: the sign is defined by factorisations in `PermSign/Shared.lean`; later files use Mathlib's sign through `sgn_eq_sign`.
- `PermCycles/`: `squares-in-sn`, both proofs of `power-of-a-cycle`, and `order-from-cycle-type` by powering the cycles rest on lemmas of `Lessons/Permutations/Cycles.lean` and `OrderAndCycleType.lean`.
- `LinIwasawa/Shared.lean`: "primitive" includes at least two points.
- Each scope line says what is left out or done differently.

## Claims found imprecise (no theorem was false)

Corrected in PR 1676 (merged into claude/inquiry-uniform-fibres); please check the new sentences:

- `grp.linear.two-transitive-action-is-primitive`: the definition of primitive did not ask for two points.
- `grp.linear.primitive-iff-maximal-stabiliser`: transitivity is also used for G·x = X in statement 3.
- `grp.abelian.converse-of-lagrange`: said that both proofs induct on an order; there are three proofs.
- `grp.abelian.finite-subgroup-of-field-cyclic`: said "both proofs"; there are three.

## What saves time

- The rules used: final statement equal to the claim with all its parts; the route of the atom; two proofs of one claim share the statement (a `def` in `Shared.lean`) and not the proof.
- A cloud machine starts without `lean/.lake`: copy `/opt/arche-lean/lean/.lake`, and put `~/.elan/bin` on the path. `import Mathlib` takes about 8 seconds.
- `tools/lean_accept.py <list>` checks, `--attach Cert_four` attaches and imports. Scopes must not say "Proof A" or "Proof B": `tools/lint_atom_edits.py` refuses it.
- Some proofs prove an atom other than their name suggests. Read the field `proves:` first.
- Mathlib's inner product is linear in the second variable, the library's in the first.
- Points 1..n are `Fin n`, 0..n-1. Mathlib's `cycleType` leaves out fixed points; `partition` keeps them.
- `CountGroups.lean` imports `TauCeti.GroupTheory.FiniteAbelian.PGroupClass`, compiled in about 20 seconds.

## The 211 proofs that remain

### LinBruhat (14)

Shared definitions to reuse: `LinBasics/Shared.lean` (GL acting on tuples, frames, subspaces), `LinEuclidean/Monomial.lean` (monomial, diagonal and permutation matrices, wreath product).

- `grp.linear.bn-pair-of-gl.proof-reduce-to-a-two-by-two-block`
- `grp.linear.borel-self-normalising.proof-recover-the-flag-from-the-subgroup`
- `grp.linear.borel-subgroup.proof-read-the-columns-against-the-flag`
- `grp.linear.bruhat-cell-size.proof-count-the-free-entries`
- `grp.linear.bruhat-cell-size.proof-intersect-b-with-its-conjugate`
- `grp.linear.bruhat-gl2.proof-solve-for-the-factors`
- `grp.linear.bruhat-gl2.proof-two-orbits-on-pairs-of-points`
- `grp.linear.bruhat-normal-form.proof-follow-the-row-operations`
- `grp.linear.bruhat.proof-ranks-of-corner-submatrices`
- `grp.linear.bruhat.proof-relative-position-of-two-flags`
- `grp.linear.bruhat.proof-row-reduce-from-the-bottom-keeping-pivots`
- `grp.linear.parabolic-subgroups.proof-a-double-coset-brings-its-simple-reflections`
- `grp.linear.permutation-matrices-and-inversions.proof-swap-two-adjacent-values`
- `grp.linear.row-reduction-in-gl.proof-divide-by-the-determinant-matrix`

### LinFlags (14)

Reuse `LinBasics/Shared.lean`, `LinBasics/OrderByBases.lean` and `Centre.lean` (elementary matrices).

- `grp.linear.centraliser-of-elementary-matrices.proof-compare-entries`
- `grp.linear.elementary-matrix-relations.proof-multiply-matrix-units`
- `grp.linear.flag-action.proof-adapt-a-basis-to-the-flag`
- `grp.linear.flag-action.proof-choose-the-subspaces-one-at-a-time`
- `grp.linear.orders-of-unipotent-matrices.proof-binomial-theorem-in-characteristic-p`
- `grp.linear.p-subgroups-fix-a-vector.proof-conjugate-into-a-sylow-subgroup`
- `grp.linear.p-subgroups-fix-a-vector.proof-fixed-point-congruence-on-a-finite-invariant-subspace`
- `grp.linear.superdiagonal-filtration.proof-multiply-levels`
- `grp.linear.triangular-and-diagonal-groups.proof-stabilise-the-standard-flag`
- `grp.linear.triangular-group-solvable.proof-diagonal-commutators-and-levels`
- `grp.linear.unitriangular-group.proof-powers-of-the-strictly-upper-triangular-matrices`
- `grp.linear.unitriangular-group.proof-stabilise-the-standard-flag`
- `grp.linear.unitriangular-normal-in-triangular.proof-conjugation-formula`
- `grp.linear.unitriangular-normal-in-triangular.proof-kernel-of-the-diagonal`

### LinProjective (17)

Reuse `LinIwasawa/Line.lean`: PGL2 on `OnePoint F`, `sharp` (sharp 3-transitivity), `card_pgl`, `aff`, the determinant modulo squares. It nearly settles the `pgl2-sharply-three-transitive` proofs, but each still needs its own route. `LinBasics/KernelOnLines.lean` has PGL_n on points.

- `grp.linear.affine-line-proper-in-holomorph-of-extension-field.proof-compare-orders`
- `grp.linear.affine-stabiliser-of-zero.proof-evaluate-at-zero`
- `grp.linear.collinear-triples.proof-reduce-to-a-line-or-a-frame-of-a-plane`
- `grp.linear.cross-ratio.proof-normalise-three-of-the-four-points`
- `grp.linear.fano-plane.proof-a-collineation-is-additive`
- `grp.linear.fano-plane.proof-count-ordered-triangles`
- `grp.linear.fixed-points-of-mobius-maps.proof-fixed-points-are-eigenlines`
- `grp.linear.fixed-points-of-mobius-maps.proof-fixed-points-are-roots-of-a-quadratic`
- `grp.linear.pgl2-sharply-three-transitive.proof-rescale-a-basis-to-hit-the-third-line`
- `grp.linear.pgl2-sharply-three-transitive.proof-send-three-points-to-zero-one-infinity`
- `grp.linear.point-stabiliser-structure.proof-read-off-the-first-column`
- `grp.linear.points-and-hyperplanes.proof-eigenlines-of-a-matrix-and-of-its-transpose`
- `grp.linear.projective-frames.proof-count-the-frames-over-a-finite-field`
- `grp.linear.projective-frames.proof-rescale-the-basis-vectors`
- `grp.linear.projective-hyperplane-duality.proof-kernels-of-rows`
- `grp.linear.projective-line-action.proof-lines-in-coordinates`
- `grp.linear.projective-space-action.proof-count-vectors-and-read-off-eigenvectors`

### LinTransvections (16)

Reuse `LinBasics/Centre.lean`, `LinIwasawa/Iwasawa.lean` (the criterion, for `psl-simple.proof-iwasawa-on-projective-space`) and `LinIwasawa/Line.lean`.

- `grp.linear.conjugacy-of-transvections.proof-carry-the-vector-and-the-form`
- `grp.linear.infinite-simple-linear-groups.proof-the-centre-is-finite`
- `grp.linear.normal-subgroups-of-sl-and-gl.proof-lift-through-the-centre-using-perfectness`
- `grp.linear.projective-groups-centreless.proof-a-scalar-multiple-of-a-unipotent-matrix`
- `grp.linear.projective-groups-centreless.proof-move-a-point-off-its-image`
- `grp.linear.psl-inside-pgl.proof-determinant-modulo-nth-powers`
- `grp.linear.psl-simple.proof-a-normal-subgroup-of-sl2-contains-a-transvection`
- `grp.linear.psl-simple.proof-class-sizes-have-no-admissible-union`
- `grp.linear.psl-simple.proof-iwasawa-on-projective-space`
- `grp.linear.sl-perfect.proof-a-transvection-is-a-commutator`
- `grp.linear.sl-two-transitive-on-points.proof-a-point-stabiliser-moves-the-other-points`
- `grp.linear.sl-two-transitive-on-points.proof-extend-to-a-basis-and-fix-the-determinant`
- `grp.linear.transvection-properties.proof-adapted-basis`
- `grp.linear.transvections-conjugate.proof-adapt-a-basis-to-the-transvection`
- `grp.linear.transvections-generate.proof-move-a-vector-and-induct-on-dimension`
- `grp.linear.transvections-generate.proof-row-reduce-without-swaps-or-scalings`

### LinExceptional (14)

Reuse `LinIwasawa/SmallFields.lean` (PGL2 over fields with 2, 3, 4 elements) and `PermSmall/`. Keep `decide` away from groups of order 168 and 360: argue by orders and actions.

- `grp.linear.exceptional-cases-solvable.proof-identify-by-the-action-on-the-line`
- `grp.linear.exceptional-isomorphisms.proof-collect-the-cases`
- `grp.linear.orders-of-simple-psl.proof-evaluate-the-order-formula`
- `grp.linear.psl2-f5-is-a5.proof-act-on-the-five-sylow-2-subgroups`
- `grp.linear.psl2-f5-is-a5.proof-s5-acts-on-its-six-sylow-5-subgroups`
- `grp.linear.psl2-f5-is-a5.proof-simple-group-of-order-60-is-unique`
- `grp.linear.psl2-f7-is-gl3-f2.proof-act-linearly-on-a-space-built-from-the-line`
- `grp.linear.psl2-f7-is-gl3-f2.proof-act-on-the-eight-sylow-7-subgroups`
- `grp.linear.psl2-f9-is-a6.proof-a6-acts-on-ten-points`
- `grp.linear.psl2-f9-is-a6.proof-icosahedral-subgroup-of-index-six`
- `grp.linear.s6-outer-automorphism-from-pgl2-f5.proof-a-transitive-s5-is-not-a-point-stabiliser`
- `grp.linear.s6-outer-automorphism-from-pgl2-f5.proof-a-transposition-moves-every-coset`
- `grp.linear.same-order-not-isomorphic.proof-compare-classes-of-involutions`
- `grp.linear.same-order-not-isomorphic.proof-compare-element-orders`

### PermClasses (20)

Reuse `PermSmall/Shared.lean` (`Table`, `countS`, `DistinctOdd`, splitting of classes) and `lean/Arche/Lessons/Permutations/{Conjugacy,ClassSplitting}.lean`. Mathlib: `Equiv.Perm.isConj_iff_cycleType_eq`, `Equiv.Perm.card_isConj_eq`.

- `grp.permutations.centraliser-distinct-cycle-lengths.proof-no-cycles-to-shuffle`
- `grp.permutations.centraliser-of-n-cycle.proof-count-the-n-cycles`
- `grp.permutations.centraliser-of-n-cycle.proof-follow-one-point-round-the-cycle`
- `grp.permutations.centraliser-of-permutation.proof-count-the-self-alignments`
- `grp.permutations.centraliser-of-permutation.proof-divide-by-the-class-size`
- `grp.permutations.centre-of-sn.proof-classes-of-size-one`
- `grp.permutations.centre-of-sn.proof-conjugate-by-a-transposition`
- `grp.permutations.class-splitting-in-an.proof-exhibit-an-odd-centralising-element-or-count`
- `grp.permutations.conjugacy-is-cycle-type.proof-align-and-read-off`
- `grp.permutations.conjugate-to-coprime-powers.proof-same-cycle-type`
- `grp.permutations.conjugate-to-inverse-in-an.proof-sign-of-the-cycle-reversing-permutation`
- `grp.permutations.conjugation-relabels.proof-chase-one-point`
- `grp.permutations.count-by-cycle-type.proof-choose-the-cycles-in-turn`
- `grp.permutations.count-by-cycle-type.proof-fill-a-template-and-divide`
- `grp.permutations.cycle-type-of-a-translation.proof-cycles-are-right-cosets`
- `grp.permutations.cycle-type-of-a-translation.proof-every-point-returns-after-m-steps`
- `grp.permutations.normal-iff-union-of-classes.proof-unwind-the-definition`
- `grp.permutations.number-of-classes-of-an.proof-count-split-types-twice`
- `grp.permutations.number-of-classes-of-sn.proof-classes-match-partitions`
- `grp.permutations.three-cycles-conjugate-in-an.proof-repair-the-parity-with-a-spare-transposition`

### PermGenerate (21)

Reuse `PermSign/Shared.lean`, `PermSign/IndexTwo.lean`, `lean/Arche/Lessons/Permutations/{AlternatingSimple,FinitaryAlternating}.lean`.

- `grp.permutations.an-generated-by-3-cycles.proof-fix-a-point-and-induct`
- `grp.permutations.an-generated-by-3-cycles.proof-pair-up-transpositions`
- `grp.permutations.an-has-no-subgroup-of-index-two.proof-3-cycles-are-squares-of-even-elements`
- `grp.permutations.an-simple.proof-cases-on-cycle-type-down-to-a-3-cycle`
- `grp.permutations.finitary-alternating-group-infinite.proof-vary-the-third-point`
- `grp.permutations.finitary-alternating-group-simple-from-five.proof-intersect-a-common-finite-stage`
- `grp.permutations.finitary-alternating-group-simple.proof-exhaust-by-finite-alternating-groups`
- `grp.permutations.generators-of-sn.proof-conjugate-up-from-two-generators`
- `grp.permutations.generators-of-sn.proof-fill-the-cosets-of-a-point-stabiliser`
- `grp.permutations.generators-of-sn.proof-sort-by-adjacent-swaps`
- `grp.permutations.generators-of-sn.proof-split-each-cycle`
- `grp.permutations.k-transitive-by-stabilisers.proof-move-the-first-point-then-work-in-its-stabiliser`
- `grp.permutations.normal-subgroup-containing-a-3-cycle.proof-conjugate-then-generate`
- `grp.permutations.normal-subgroups-of-sn.proof-intersect-with-an`
- `grp.permutations.order-of-k-transitive-group.proof-orbit-stabiliser-on-tuples`
- `grp.permutations.prime-degree-with-a-transposition.proof-a-p-cycle-by-cauchy`
- `grp.permutations.small-index-in-an.proof-act-on-the-cosets-and-use-simplicity`
- `grp.permutations.small-index-in-sn.proof-kernel-of-the-coset-action`
- `grp.permutations.smaller-generating-sets-of-an.proof-express-each-3-cycle`
- `grp.permutations.transposition-and-n-cycle.proof-relabel-to-adjacent-or-find-blocks`
- `grp.permutations.transposition-graph.proof-conjugate-along-a-path`

### AbStructure (24)

Reuse `AbFinite/InvariantFactors.lean` (`exists_chain`, `collect`), `AbFinite/CountGroups.lean` (`count`: the number of abelian groups of order n is a product of partition numbers; it does NOT cover all of `number-of-abelian-groups`), `AbDual/Types.lean` (counting layers, `nonempty_mulEquiv`), `AbDual/SizeOfKilledSubgroup.lean`. Several of these proofs must not be closed by Mathlib's structure theorem, since it is the claim.

- `grp.abelian.finite-structure.proof-prime-by-prime`
- `grp.abelian.finitely-generated-invariants-unique.proof-count-layers`
- `grp.abelian.finitely-generated-invariants-unique.proof-torsion-and-rank`
- `grp.abelian.finitely-generated-structure.proof-diagonalise`
- `grp.abelian.finitely-generated-structure.proof-split-off-the-torsion`
- `grp.abelian.invariant-factors.proof-collect-prime-powers`
- `grp.abelian.invariant-factors.proof-split-off-the-exponent`
- `grp.abelian.isomorphism-criterion.proof-cycle-of-implications`
- `grp.abelian.number-of-abelian-groups.proof-choose-a-type-for-each-prime`
- `grp.abelian.p-group-product-of-cyclics.proof-split-off-and-repeat`
- `grp.abelian.power-and-torsion-subgroups.proof-power-map`
- `grp.abelian.primary-component.proof-union-and-surjection`
- `grp.abelian.primary-decomposition-unique.proof-compare-sizes`
- `grp.abelian.primary-decomposition-unique.proof-components-of-a-power`
- `grp.abelian.primary-decomposition.proof-bezout-idempotents`
- `grp.abelian.primary-decomposition.proof-coprime-orders-and-count`
- `grp.abelian.primary-decomposition.proof-split-off-one-prime`
- `grp.abelian.product-of-cyclics-covers.proof-rearrange-factors`
- `grp.abelian.properties-of-sums-of-cyclics.proof-read-off-one-component`
- `grp.abelian.subgroup-and-quotient-types.proof-induct-through-pth-powers`
- `grp.abelian.subgroup-and-quotient-types.proof-kernels-and-images-of-powers`
- `grp.abelian.torsion-primary-decomposition.proof-bezout-on-the-order`
- `grp.abelian.type-of-p-group-unique.proof-count-killed-elements`
- `grp.abelian.type-of-p-group-unique.proof-induct-through-pth-powers`

### AbFree (21)

Mathlib's `Submodule.smithNormalForm` is the claim itself for `smith-normal-form` and `aligned-bases`: do not close the goal with it.

- `grp.abelian.aligned-bases.proof-extremal-homomorphism`
- `grp.abelian.aligned-bases.proof-from-the-smith-form`
- `grp.abelian.bases-and-unimodular-matrices.proof-integer-inverse`
- `grp.abelian.bases-and-unimodular-matrices.proof-primes-and-column-operations`
- `grp.abelian.free-abelian-universal-property.proof-coordinates`
- `grp.abelian.index-is-determinant.proof-from-the-smith-form`
- `grp.abelian.index-is-determinant.proof-triangular-box`
- `grp.abelian.kernel-of-a-surjection-to-z.proof-euclid-on-the-values`
- `grp.abelian.quotient-from-the-diagonal.proof-change-coordinates`
- `grp.abelian.rank-well-defined.proof-count-f-mod-2f`
- `grp.abelian.rank-well-defined.proof-dependence-over-q`
- `grp.abelian.smith-normal-form-unique.proof-from-the-quotient`
- `grp.abelian.smith-normal-form-unique.proof-minors-unchanged`
- `grp.abelian.smith-normal-form.proof-from-aligned-bases`
- `grp.abelian.smith-normal-form.proof-smallest-entry-to-the-corner`
- `grp.abelian.subgroups-of-free-abelian.proof-aligned-bases`
- `grp.abelian.subgroups-of-free-abelian.proof-project-and-split`
- `grp.abelian.subgroups-of-n-generated.proof-aligned-bases`
- `grp.abelian.subgroups-of-n-generated.proof-exponents-of-last-generator`
- `grp.abelian.subgroups-of-n-generated.proof-lift-to-z-n`
- `grp.abelian.surjection-onto-free-splits.proof-lift-a-basis`

### AbInfinite (27)

Reuse `AbDual/ExtendByOneElement.lean` (extending a homomorphism by one element) for the divisible groups.

- `grp.abelian.baer-specker.proof-count-modulo-two`
- `grp.abelian.baer-specker.proof-divisible-element-modulo-a-countable-summand`
- `grp.abelian.divisible-and-reduced-parts.proof-sum-of-all-divisible-subgroups`
- `grp.abelian.divisible-closure.proof-divide-where-you-can`
- `grp.abelian.divisible-group.proof-factor-into-primes`
- `grp.abelian.divisible-p-group-is-sum-of-prufer-groups.proof-basis-of-the-socle`
- `grp.abelian.divisible-structure.proof-split-off-torsion-then-take-bases`
- `grp.abelian.divisible-subgroup-is-summand.proof-extend-the-identity`
- `grp.abelian.divisible-subgroup-is-summand.proof-largest-subgroup-avoiding-d`
- `grp.abelian.embeds-in-divisible.proof-present-inside-a-rational-vector-space`
- `grp.abelian.embeds-in-divisible.proof-separate-points-by-maps-to-q-mod-z`
- `grp.abelian.finitely-generated-subgroups-of-q.proof-common-denominator-and-common-multiple`
- `grp.abelian.homomorphisms-into-divisible-extend.proof-maximal-partial-extension`
- `grp.abelian.prufer-group-from-a-chain-of-roots.proof-map-fractions-to-the-chain`
- `grp.abelian.prufer-group.proof-orders-in-q-mod-z-and-the-exponential`
- `grp.abelian.q-not-sum-of-cyclics.proof-an-element-divisible-by-everything`
- `grp.abelian.q-not-sum-of-cyclics.proof-no-two-summands`
- `grp.abelian.subgroups-of-prufer.proof-largest-order-present`
- `grp.abelian.sum-of-cyclic-groups.proof-match-the-three-forms`
- `grp.abelian.torsion-free-divisible-is-rational-vector-space.proof-unique-division`
- `grp.abelian.torsion-generators-finite.proof-climb-one-generator`
- `grp.abelian.torsion-generators-finite.proof-normal-forms`
- `grp.abelian.torsion-need-not-split.proof-a-complement-would-be-divisible`
- `grp.abelian.torsion-need-not-split.proof-follow-one-element-under-a-retraction`
- `grp.abelian.torsion-subgroup.proof-from-the-structure-theorem`
- `grp.abelian.torsion-subgroup.proof-largest-independent-set`
- `grp.abelian.torsion-subgroup.proof-sums-of-torsion`

### OutsideTopology (12)

The hardest part: Hurewicz, Seifert surfaces, Bott periodicity, characteristic classes. Check first whether Mathlib or TauCeti has the notions; TauCeti has knots as planar diagrams. The combinatorial ones (`trefoil`, `linking`, `unknotting`, `code.moves`) come first.

- `cat.model.quillen-equivalence.proof`
- `top.bundles.bott.proof`
- `top.bundles.characteristic-classes.proof`
- `top.bundles.projective-bundle.proof`
- `top.cells.hurewicz.proof`
- `top.knots.code.deformation.proof`
- `top.knots.code.moves.proof`
- `top.knots.genus-additive.proof`
- `top.knots.linking.proof`
- `top.knots.seifert.proof`
- `top.knots.trefoil.proof`
- `top.knots.unknotting.proof`

### OutsideRest (11)

`john-bound`, `schur-dimension` and `cauchy.rigidity` look the most accessible. For `constructible-zf` and `constructible-gch` look at Foundation. Riemann-Roch, de Rham and Riemann existence lack their foundations in Mathlib as far as I know (not checked).

- `fld.parameter.complex-groups.proof`
- `fld.parameter.riemann-existence.proof`
- `geo.cauchy.rigidity.proof`
- `geo.convex-bodies.john-bound.proof`
- `geo.manifolds.de-rham.proof`
- `geo.riemann-roch.abel.proof`
- `geo.riemann-roch.euler.proof`
- `geo.riemann-roch.jacobian.proof`
- `lin.multilinear.schur-dimension.proof`
- `logic.sets.constructible-gch.proof`
- `logic.sets.constructible-zf.proof`
