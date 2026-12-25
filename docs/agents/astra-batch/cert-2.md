# Lane cert-2 (free, extensions, products): what waits for Astra

Written by Opus 5.6, 25 December 2026. Of 341 proofs without a certificate, 159 are certified (PR 1684, merged into `claude/inquiry-uniform-fibres`, not online). The 182 below are open. Nobody has started them.

## 1. Certificates needed

The full claims stand in `library/atoms/<cluster>/<id>.yaml`; the statement is in the field `proves`, which is sometimes narrower than the id suggests. Brief that worked: `/mnt/project-files/courses/cert-2/brief.md`. Folder: `lean/Arche/Lessons/GroupProofs/<Name>/`. Attach with `python3 tools/lean_accept.py <list> --attach Cert2`.

What saves time:
- Two proofs of one statement need two different main theorems. Put the common statement into a definition or structure in `Shared.lean` of the folder.
- Before writing, grep `lean/Arche/Lessons/Products`, `Free` and `LowDegree`: uncited, partial versions of several claims are there. Most of them import all of Mathlib, and so does any file that imports them.
- Mathlib's `FreeGroup.reduce`, `toWord` and `norm` need `[DecidableEq X]`. Say so in the scope.
- "For every group K" in a universal property needs a universe that contains the groups involved (`max u v w`).
- Remarks inside a statement count as part of it, or the scope says that they are not formalised.
- `lean_accept.py` refuses the words `sorry`, `axiom`, `opaque`, `unsafe`, `admit`, and wants the namespace to equal the path of the file.
- In a scope write no "Proof A": the edit lint refuses it.
- `--attach` wraps the YAML of the atom afresh. If the base branch changed the same atom, take its version and add the `lean:` block again.
- No text of the open 182 has been read closely, so faults in them are still to be found.

The folders named below are under `lean/Arche/Lessons/GroupProofs/`, except `Products/` and `LowDegree/`, which are under `lean/Arche/Lessons/`.

### Job 03: free, universal (10)

Help: `FreeUniversal2` has bases, maps out of a free group, and `Hopfian.finite_subgroups_of_index`.

- `grp.free.cardinality-of-free-group.proof-count-words-by-length`
- `grp.free.every-group-a-quotient.proof-free-on-a-generating-set`
- `grp.free.fg-chain-criterion.proof-generators-land-in-one-member`
- `grp.free.fg-normal-subgroup-finite-index.proof-a-normal-free-factor-is-everything`
- `grp.free.fg-normal-subgroup-finite-index.proof-core-of-a-vertex-transitive-graph`
- `grp.free.fg-quotients-and-extensions.proof-lift-generators-of-the-quotient`
- `grp.free.fg-subgroup-not-fg.proof-dyadic-translations`
- `grp.free.fg-subgroup-not-fg.proof-finitary-permutations-of-the-integers`
- `grp.free.free-group-needs-rank-generators.proof-homs-determined-by-generators`
- `grp.free.free-group-needs-rank-generators.proof-map-onto-an-elementary-abelian-2-group`

### Job 06: free, centralisers (6)

Help: `FreeCentralisers1` proves the part of the theorem on roots that centralisers need (`Shared`, `Centralisers`). TauCeti has ping-pong for a family (`TauCeti.GroupTheory.FreeGroup.PingPong`) and commuting words (`TauCeti.Data.List.Commutation`).

- `grp.free.mobius-action-on-irrationals.proof-read-the-map-off-a-column`
- `grp.free.ping-pong-for-free-products.proof-conjugate-to-start-and-end-in-the-larger-group`
- `grp.free.ping-pong-on-generators.proof-each-letter-lands-in-its-own-set`
- `grp.free.ping-pong.proof-follow-a-point-through-the-word`
- `grp.free.roots-in-free-groups.proof-compare-periodic-words`
- `grp.free.sanov-subgroup.proof-two-regions-of-the-plane`

### Job 08: free, graphs (7)

Help: `FreeUniversal2/Graphs` and `CoreGraphs`: labelled graphs, walks, folded graphs, basis from a spanning tree, coset graph, core. `FreeWords1/Axis` and `FreeWords2/Tree`: the tree of the free group with distance. `FreeGraphs1/SchreierBasis` (`IsSchreier.exists_basis`, `gen_reduced`, `gen_eq_one_iff`) gives most of the theorem on the Schreier basis; the relation between (t, y) and its inverse pair is missing, since only positive letters are treated.

- `grp.free.folding.proof-lift-walks-through-a-fold`
- `grp.free.folding.proof-map-to-the-coset-graph`
- `grp.free.free-action-implies-free.proof-tile-the-tree-by-translates`
- `grp.free.free-group-acts-freely-on-its-tree.proof-left-multiplication-moves-every-word`
- `grp.free.free-product-coset-tree.proof-follow-alternating-syllables`
- `grp.free.kernel-to-z2-infinite-rank.proof-schreier-basis-of-the-grid-transversal`
- `grp.free.nielsen-schreier.proof-nielsen-reduction`

### Job 09: free, graphs (8)

Help: `FreeUniversal2/Graphs` and `CoreGraphs`: labelled graphs, walks, folded graphs, basis from a spanning tree, coset graph, core. `FreeWords1/Axis` and `FreeWords2/Tree`: the tree of the free group with distance. `FreeGraphs1/SchreierBasis` (`IsSchreier.exists_basis`, `gen_reduced`, `gen_eq_one_iff`) gives most of the theorem on the Schreier basis; the relation between (t, y) and its inverse pair is missing, since only positive letters are treated.

- `grp.free.nielsen-schreier.proof-restrict-the-free-action`
- `grp.free.nielsen-schreier.proof-schreier-rewriting`
- `grp.free.orbit-subtree.proof-maximal-subtree-with-distinct-orbits`
- `grp.free.paths-in-the-tree.proof-backtracking-is-an-inverse-pair`
- `grp.free.schreier-basis.proof-the-middle-letter-survives`
- `grp.free.schreier-basis.proof-translates-of-the-transversal-tile-the-tree`
- `grp.free.schreier-index-formula.proof-count-schreier-generators`
- `grp.free.schreier-index-formula.proof-edges-minus-vertices-of-the-coset-graph`

### Job 10: free, graphs (7)

Help: `FreeUniversal2/Graphs` and `CoreGraphs`: labelled graphs, walks, folded graphs, basis from a spanning tree, coset graph, core. `FreeWords1/Axis` and `FreeWords2/Tree`: the tree of the free group with distance. `FreeGraphs1/SchreierBasis` (`IsSchreier.exists_basis`, `gen_reduced`, `gen_eq_one_iff`) gives most of the theorem on the Schreier basis; the relation between (t, y) and its inverse pair is missing, since only positive letters are treated.

- `grp.free.schreier-lemma.proof-cycles-in-the-coset-graph`
- `grp.free.schreier-lemma.proof-rewrite-prefix-by-prefix`
- `grp.free.schreier-transversal.proof-least-word-in-each-coset`
- `grp.free.schreier-transversal.proof-spanning-tree-of-the-coset-graph`
- `grp.free.spanning-tree.proof-one-edge-towards-the-base-for-each-vertex`
- `grp.free.walks-in-a-tree.proof-shortest-closed-walk-is-a-cycle`
- `grp.free.walks-in-folded-graphs.proof-one-step-at-a-time`

### Job 11: free, counting (7)

Help: `FreeUniversal2/Hopfian.finite_subgroups_of_index`: finitely many subgroups of each index.

- `grp.free.coset-count-bound.proof-injective-self-map-of-a-finite-list`
- `grp.free.counting-finite-index-subgroups.proof-count-transitive-actions`
- `grp.free.finite-index-completion.proof-extend-partial-permutations`
- `grp.free.finitely-many-subgroups-of-index-n.proof-count-actions-on-n-points`
- `grp.free.normal-subgroups-by-quotient.proof-epimorphisms-modulo-automorphisms`
- `grp.free.rows-closed-test.proof-evaluate-at-the-identity`
- `grp.free.symmetric-group-presentation.proof-count-cosets-of-the-previous-group`

### Job 13: free, products (8)

Help: `FreeProducts1/Shared` and `TwoFactors`: the group of reduced sequences, G * H, the universal property for two groups and the isomorphism with any free product.

- `grp.free.free-product-presentation.proof-check-the-universal-property-of-the-union`
- `grp.free.free-product-to-direct-product-has-free-kernel.proof-act-on-the-coset-tree`
- `grp.free.free-product-unique.proof-two-induced-maps-compose-to-the-identity`
- `grp.free.infinite-dihedral-as-free-product.proof-compare-presentations`
- `grp.free.infinite-dihedral-as-free-product.proof-reflections-play-ping-pong`
- `grp.free.psl2z-is-free-product.proof-positive-and-negative-numbers`
- `grp.free.psl2z-is-free-product.proof-products-of-two-positive-matrices`
- `grp.free.torsion-in-free-products.proof-cyclically-reduce-the-sequence`

### Job 16: free, presentations (7)

Help: `FreePresentations1/Shared`: moves on words, normal forms, the recognition theorem. `FreePresentations1/Dicyclic` gives order and forms for the dicyclic (quaternion) relators. `FreePresentations2`: dihedral group as isometries, `Elimination`, relators as words.

- `grp.free.generator-elimination.proof-two-tietze-moves`
- `grp.free.heisenberg-presentation.proof-normal-forms-and-matrices`
- `grp.free.homs-out-of-a-presentation.proof-von-dyck-as-a-bijection`
- `grp.free.infinite-dihedral-presentation.proof-alternating-words-and-reflections`
- `grp.free.invariants-from-presentations.proof-count-solutions-of-the-relators`
- `grp.free.metacyclic-by-generators.proof-check-the-formula-directly`
- `grp.free.metacyclic-by-generators.proof-recognise-a-semidirect-product`

### Job 17: free, presentations (6)

Help: `FreePresentations1/Shared`: moves on words, normal forms, the recognition theorem. `FreePresentations1/Dicyclic` gives order and forms for the dicyclic (quaternion) relators. `FreePresentations2`: dihedral group as isometries, `Elimination`, relators as words.

- `grp.free.metacyclic-by-generators.proof-realise-as-maps-of-pairs`
- `grp.free.metacyclic-presentation.proof-collapse-then-semidirect-model`
- `grp.free.model-gives-lower-bound.proof-define-the-map-on-normal-forms`
- `grp.free.multiplication-table-presentation.proof-table-relations-collapse-words-to-letters`
- `grp.free.normal-forms-bound-order.proof-rewrite-every-word`
- `grp.free.polyhedral-presentations.proof-enumerate-cosets-of-a-cyclic-subgroup`

### Job 18: free, presentations (7)

Help: `FreePresentations1/Shared`: moves on words, normal forms, the recognition theorem. `FreePresentations1/Dicyclic` gives order and forms for the dicyclic (quaternion) relators. `FreePresentations2`: dihedral group as isometries, `Elimination`, relators as words.

- `grp.free.positive-deficiency-infinite.proof-rank-of-the-abelianised-presentation`
- `grp.free.positive-deficiency-infinite.proof-solve-linear-equations-over-q`
- `grp.free.presentation-is-largest-model.proof-kernel-contains-the-normal-closure`
- `grp.free.presentation-recognition.proof-surjection-between-sets-of-equal-size`
- `grp.free.product-presentations.proof-inverse-from-the-universal-property`
- `grp.free.product-presentations.proof-normal-forms-and-the-product-as-model`
- `grp.free.quaternion-presentation.proof-act-on-the-normal-forms`

### Job 19: free, presentations (7)

Help: `FreePresentations1/Shared`: moves on words, normal forms, the recognition theorem. `FreePresentations1/Dicyclic` gives order and forms for the dicyclic (quaternion) relators. `FreePresentations2`: dihedral group as isometries, `Elimination`, relators as words.

- `grp.free.quaternion-presentation.proof-model-by-matrices`
- `grp.free.rank.proof-abelianisation-is-free-abelian`
- `grp.free.rank.proof-quotient-by-squares-is-a-vector-space`
- `grp.free.rank.proof-count-homs-to-c2`
- `grp.free.symmetric-group-presentation.proof-one-occurrence-of-the-last-generator`
- `grp.free.tietze-moves-preserve-the-group.proof-kernel-of-the-substitution`
- `grp.free.tietze-moves-preserve-the-group.proof-same-normal-closure-or-inverse-homs`

### Job 20: free, presentations (7)

Help: `FreePresentations1/Shared`: moves on words, normal forms, the recognition theorem. `FreePresentations1/Dicyclic` gives order and forms for the dicyclic (quaternion) relators. `FreePresentations2`: dihedral group as isometries, `Elimination`, relators as words.

- `grp.free.tietze.proof-pass-through-the-union-presentation`
- `grp.free.trefoil-two-presentations.proof-models-in-z-and-s3`
- `grp.free.trefoil-two-presentations.proof-mutually-inverse-homomorphisms`
- `grp.free.trefoil-two-presentations.proof-substitute-and-eliminate`
- `grp.free.triangle-presentation-symmetry.proof-mutually-inverse-homomorphisms`
- `grp.free.von-dyck.proof-define-on-words-and-check-moves`
- `grp.free.von-dyck.proof-factor-through-the-quotient`

### Job 23: extensions, transfer (8)

Help: `ExtensionsTransfer2/Shared` defines the transfer from a finite left transversal; `CycleTelescope.V_eq_mathlib` identifies it with Mathlib's.

- `grp.extensions.burnside-fusion.proof-two-sylows-in-a-centraliser`
- `grp.extensions.burnside-normal-complement.proof-focal-subgroup-is-trivial`
- `grp.extensions.burnside-normal-complement.proof-transfer-is-a-power-map-on-p`
- `grp.extensions.derived-exponent-divides-index.proof-transfer-is-the-power-map`
- `grp.extensions.finite-derived-finitely-generated.proof-classes-of-generators`
- `grp.extensions.focal-subgroup.proof-transfer-modulo-fusion`
- `grp.extensions.normal-p-complement.proof-orders-in-the-quotient`
- `grp.extensions.schur-centre-finite-index.proof-bounded-commutator-length`

### Job 25: extensions, cohomology (7)

Help: `LowDegree/BaerSum` (committed earlier) has Z2, B2, H2, factor sets and the class of an extension. `ExtensionsCohomology2/CyclicQuotient.class_of_splitting` and `CyclicLiftPower.splitting_of_complement` give one direction each of split-iff-class-zero and split-iff-complement.

- `grp.extensions.central-extensions-of-c2-by-v4.proof-squares-of-lifts-form-a-quadratic-form`
- `grp.extensions.complements-and-h1.proof-correct-a-homomorphic-section`
- `grp.extensions.count-classes-on-a-middle-group.proof-free-action-and-cosets`
- `grp.extensions.derivation.proof-check-the-identities`
- `grp.extensions.equivalence-is-isomorphism.proof-chase-kernel-and-image`
- `grp.extensions.equivalence-is-isomorphism.proof-injective-and-equal-orders`
- `grp.extensions.factor-set.proof-associativity-is-the-cocycle-identity`

### Job 27: extensions, cohomology (6)

Help: `LowDegree/BaerSum` (committed earlier) has Z2, B2, H2, factor sets and the class of an extension. `ExtensionsCohomology2/CyclicQuotient.class_of_splitting` and `CyclicLiftPower.splitting_of_complement` give one direction each of split-iff-class-zero and split-iff-complement.

- `grp.extensions.schur-zassenhaus-abelian-kernel.proof-act-on-classes-of-transversals`
- `grp.extensions.schur-zassenhaus-abelian-kernel.proof-average-the-factor-set`
- `grp.extensions.split-iff-class-zero.proof-correct-the-section`
- `grp.extensions.split-iff-complement.proof-image-of-the-section`
- `grp.extensions.twisted-classes.proof-read-off-the-twist`
- `grp.extensions.two-cocycle.proof-everything-is-additive`

### Job 28: extensions, cyclic (8)

Help: `ExtensionsCohomology2/Shared` has the content of the lift and norm formulas (`change_lift`, `lift_power`, `section_card`, `phi_mem`, `phi_coboundary`), without one main theorem. Schur's lemma: `ExtensionsCharacters1/Shared`.

- `grp.extensions.all-sylow-cyclic.proof-each-sylow-in-or-out-of-derived`
- `grp.extensions.all-sylow-cyclic.proof-one-prime-at-a-time-in-a-quotient`
- `grp.extensions.central-coprime-is-direct.proof-split-and-the-complement-is-normal`
- `grp.extensions.central-coprime-is-direct.proof-transfer-into-the-kernel`
- `grp.extensions.central-extensions-of-c2-by-v4.proof-enumerate-the-cocycles`
- `grp.extensions.central-extensions-of-cyclic.proof-one-lift-and-its-powers`
- `grp.extensions.commutator-pairing.proof-change-lifts-by-central-elements`
- `grp.extensions.commutator-pairing.proof-read-off-the-factor-set`

### Job 29: extensions, cyclic (10)

Help: `ExtensionsCohomology2/Shared` has the content of the lift and norm formulas (`change_lift`, `lift_power`, `section_card`, `phi_mem`, `phi_coboundary`), without one main theorem. Schur's lemma: `ExtensionsCharacters1/Shared`.

- `grp.extensions.commutator-power-shortens.proof-conjugate-the-central-power`
- `grp.extensions.commutators-depend-on-cosets.proof-cancel-central-factors`
- `grp.extensions.coprime-automorphism-of-cyclic-p-group.proof-kernel-of-reduction-is-a-p-group`
- `grp.extensions.cyclic-extension-lift-and-norm-formulas.proof-expand-powers-and-telescope`
- `grp.extensions.cyclic-numbers.proof-read-off-the-structure-theorem`
- `grp.extensions.cyclic-sylow-in-or-out-of-derived.proof-coprime-automorphisms-of-a-cyclic-p-group`
- `grp.extensions.cyclic-sylow-smallest-prime.proof-no-room-in-the-automorphism-group`
- `grp.extensions.cyclic-sylow-smallest-prime.proof-sign-of-the-regular-representation`
- `grp.extensions.retraction-gives-direct-product.proof-kernel-of-the-retraction`
- `grp.extensions.retraction-gives-direct-product.proof-map-into-the-product`

### Job 30: extensions, cyclic (7)

Help: `ExtensionsCohomology2/Shared` has the content of the lift and norm formulas (`change_lift`, `lift_power`, `section_card`, `phi_mem`, `phi_coboundary`), without one main theorem. Schur's lemma: `ExtensionsCharacters1/Shared`.

- `grp.extensions.schur-lemma.proof-kernel-and-image-are-invariant`
- `grp.extensions.schur-lemma.proof-subtract-an-eigenvalue`
- `grp.extensions.split-central-is-direct.proof-complement-is-normal`
- `grp.extensions.split-central-is-direct.proof-multiply-in-coordinates`
- `grp.extensions.z-group-converse.proof-compute-the-derived-subgroup`
- `grp.extensions.z-group-is-solvable.proof-normal-complement-for-the-smallest-prime`
- `grp.extensions.z-group-isomorphism.proof-change-the-generator-of-the-complement`

### Job 33: products, semidirect (10)

Help: `Products/Holomorph`, `Products/SemidirectFamilies`, `Products/SemidirectIsomorphismCriterion` hold component lemmas, and some near-complete versions of the claims under comments: read them first. `ProductsSemidirect2/Shared` carries the factors across an isomorphism.

- `grp.products.holomorph-of-cyclic.proof-automorphisms-are-multiplications`
- `grp.products.holomorph-of-elementary-abelian.proof-automorphisms-are-linear`
- `grp.products.inner-action-gives-direct-product.proof-map-out-by-the-universal-property`
- `grp.products.large-symmetric-point-stabiliser-no-normal-complement.proof-classify-normal-subgroups-of-sn`
- `grp.products.point-stabiliser-normal-complement.proof-stabiliser-acts-on-the-complement`
- `grp.products.left-and-right-translations.proof-evaluate-at-the-identity`
- `grp.products.metacyclic-invariants.proof-commutator-of-the-generators`
- `grp.products.normaliser-of-regular-subgroup.proof-identify-the-points-with-the-group`
- `grp.products.point-stabiliser-normal-complement.proof-normal-subgroup-of-order-n`
- `grp.products.regular-normal-subgroup-stabiliser-action.proof-identify-points-with-the-regular-subgroup`

### Job 34: products, semidirect (9)

Help: `Products/Holomorph`, `Products/SemidirectFamilies`, `Products/SemidirectIsomorphismCriterion` hold component lemmas, and some near-complete versions of the claims under comments: read them first. `ProductsSemidirect2/Shared` carries the factors across an isomorphism.

- `grp.products.semidirect-abelian-iff.proof-from-the-centre`
- `grp.products.semidirect-centre.proof-test-on-two-kinds-of-generator`
- `grp.products.semidirect-cyclic-acting-group.proof-change-the-generator`
- `grp.products.semidirect-intermediate-subgroups.proof-dedekind-law`
- `grp.products.semidirect-isomorphism-converse.proof-move-the-complement-back`
- `grp.products.semidirect-isomorphism-criterion.proof-check-the-explicit-map`
- `grp.products.semidirect-iterated.proof-check-the-three-conditions`
- `grp.products.semidirect-relabel-factors.proof-carry-the-twisted-rule`
- `grp.products.unique-nontrivial-action-of-prime.proof-one-subgroup-of-order-p-up-to-conjugacy`

### Job 36: products, crt (7)

Help: `Products/Goursat` (committed earlier) and `ProductsCrt1/Shared`.

- `grp.products.crt.proof-order-of-one-one`
- `grp.products.cyclic-coprime-splitting.proof-bezout-map`
- `grp.products.diagonal-subgroup.proof-goursat-data-of-an-overgroup`
- `grp.products.diagonal-subgroup.proof-shear-to-a-product`
- `grp.products.fibre-product.proof-read-off-the-data`
- `grp.products.goursat.proof-graph-of-an-isomorphism`
- `grp.products.goursat.proof-two-projections-one-quotient`

### Job 37: products, crt (8)

Help: `Products/Goursat` (committed earlier) and `ProductsCrt1/Shared`.

- `grp.products.lcm-equals-product.proof-remove-a-shared-prime`
- `grp.products.order-in-product.proof-intersect-the-kernels`
- `grp.products.order-in-product.proof-kill-both-coordinates`
- `grp.products.product-of-cyclics-cyclic-iff.proof-induction-from-two-factors`
- `grp.products.product-of-cyclics-cyclic-iff.proof-orders-of-elements`
- `grp.products.subdirect-is-fibre-product.proof-compose-with-the-isomorphism`
- `grp.products.subgroups-of-cp-squared.proof-count-generators`
- `grp.products.subgroups-of-cp-squared.proof-graphs-and-one-vertical-line`

### Job 41: products, direct (8)

Help: `Products/DirectProduct` (committed earlier) has partial versions. `ProductsDirect1/KrullRemakSchmidt` proves Krull-Remak-Schmidt for finite groups (`exists_factors`, `exchange`, `types_eq_of_iso`, `iso_of_types_eq`); it also serves `grp.series.krull-remak-schmidt`.

- `grp.products.homs-out-of-product.proof-restrict-to-factors`
- `grp.products.independence-is-finitary.proof-words-are-finite`
- `grp.products.independent-products-nontrivial.proof-isolate-one-factor`
- `grp.products.infinite-direct-product.proof-componentwise-axioms`
- `grp.products.internal-direct-product.proof-two-quotients`
- `grp.products.internal-direct-sum.proof-collect-by-index`
- `grp.products.internal-direct-sum.proof-reduce-to-finitely-many`
- `grp.products.internal-product-of-many.proof-induction-on-factors`

### Job 43: products, direct (7)

Help: `Products/DirectProduct` (committed earlier) has partial versions. `ProductsDirect1/KrullRemakSchmidt` proves Krull-Remak-Schmidt for finite groups (`exists_factors`, `exchange`, `types_eq_of_iso`, `iso_of_types_eq`); it also serves `grp.series.krull-remak-schmidt`.

- `grp.products.quotient-of-internal-product.proof-componentwise-surjection`
- `grp.products.semidirect-isomorphism-criterion.proof-two-relabellings`
- `grp.products.sn-as-semidirect.proof-act-on-the-three-pairings`
- `grp.products.sn-as-semidirect.proof-point-stabiliser-misses-v4`
- `grp.products.sn-as-semidirect.proof-sign-and-centre`
- `grp.products.sn-indecomposable.proof-two-normal-subgroups-must-meet`
- `grp.products.unique-representation-iff-trivial-intersection.proof-move-to-one-side`

## 2. Review wanted: the 159 certificates and five corrected sentences

No independent review has happened. Compare the Lean statements with the prose; I read only a few of them myself. Where a difference is most likely:
- `grp.products.count-semidirect-products` part 2: the certificate keeps the coprime orders, and the text now does so too.
- `grp.free.dihedral-presentation.proof-normal-forms-and-symmetries`: D_n is taken as the symmetries of the vertex set of the polygon.
- `grp.solvable.burnside-paqb.proof-prime-power-class`: the theorem on classes is a hypothesis, as in the statement it proves.
- `grp.extensions.order-kills-cohomology.proof-sum-the-cocycle-over-one-variable`: for the four closing examples only a non-zero class is shown.
- `grp.extensions.complete-reducibility.proof-induct-on-the-dimension`: the induction runs over invariant subspaces of one representation.
- `grp.free.basis-from-spanning-tree`, `conjugates-free-of-infinite-rank`: check that `proves` names the statement the reader expects.

Texts corrected: `grp.solvable.burnside-paqb.proof-prime-power-class`, `grp.extensions.prime-power-class`, `grp.free.conjugates-free-of-infinite-rank` (a relation), `grp.products.count-semidirect-products` part 2, `grp.free.free-group-exists-without-normal-forms.proof-words-modulo-free-equivalence` (list of uses).

Noticed, not changed: eight atoms in `library/atoms/extensions/` cite trace facts as "(T1)", "(T2)", "(T3)"; the atom that states them, `grp.extensions.elementary-trace-identities`, does not carry these labels.
