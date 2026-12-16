# Which factor comes first?

M087 · [#249](https://github.com/emanuelelongoni/arche/issues/249) ·
[Study](../study/factors.html) · [Draft catalogue](../atoms/board-factors/) ·
[Blueprint](../clusters/board-factors.json) · [Lean](../../lean/Arche/Lessons/Factors.lean) ·
[Public import](../../tests/factors.lean)

## Four entries and one question to bring back

* From the [original example](../atoms/series/grp.series.eg-equivalent-series.yaml)
  try the [six squares](../study/factors.html#board). The example names the
  cyclic factors. On the board start with the row through the origin. Which
  coordinates vanish in the first quotient? The two hints separate a
  computation from a choice of map. The definitions and the first
  isomorphism theorem suffice. No counting of all possible series is assumed.
* From [solvability, clause (b)](../atoms/solvable/grp.solvable.solvable-group.yaml)
  try [one repeated term](../study/factors.html#repeat). Read the local
  row convention or follow the link to the diagram. The hints track the
  old gaps and then translate R inside itself. Compare the factors with
  the strict chain and check why its original two factors were simple.
* [The chain test](../study/factors.html#chain) needs only swaps, stabilisers
  and left cosets. Here 0 is a point. The product test uses no group law
  on the coset set. Return to the board and identify precisely what made
  representative choice safe.
* [Start with modules](../study/factors.html#modules) for the general
  comparison. The scalar solution stands alone. For the separate
  [application](../study/factors.html#application), first use the two
  chains there or follow the link to the [board](../study/factors.html#board).
  Identify and match the factors before opening the application answer.
  The optional
  [rational sliders](../study/coordinates.html#desks) change the scalar
  question and the carrier. On return keep only the integer settings.
  No claim about linearity over other rings follows.

These are original Archē tasks. The two middle tasks can be tried without
opening the first solution. Keep the tab open. Native disclosures also
work without scripting, though browser Find can then open an answer.
No automatic grade, learning credit or durable history follows from this visit.

## Reading the old records

The group source is the [archived revision](../migration/revision.json)
at `376511c9`. Below, paths are relative to its `lessons/groups/`.
The keys refer to the unrenumbered [return inventory](../../commission/groups.csv)
at `ca3c72a9`. Only the indicated uses are claimed.

| Unit and occurrence | Reading at the new consumer |
| --- | --- |
| G.series.043 and G.series.040 · series/01-subnormal-series.md 100–128 | [Local normality](../atoms/series/grp.series.subnormal-subgroup.yaml) permits factors. [Refinement](../atoms/series/grp.series.refinement.yaml) retains multiplicities. Apply both meanings of insertion at the repeated term. The original blueprint's subnormal-series label is covered here by the subnormal-subgroup definition. |
| G.series.012 and G.series.011 · series/01-subnormal-series.md 272–278, series/03-composition-series.md 373–382, series/05-jordan-holder.md 432–437 | Compare the first [cyclic example](../atoms/series/grp.series.eg-cyclic-groups.yaml) and second [diamond](../atoms/series/grp.series.eg-diamonds-in-d4-and-c6.yaml). Both exhibit the order swap. The board starts with a product. It requires neither an identification with a cyclic group nor an exhaustive count. |
| G.series.006 and G.series.001 · series/03-composition-series.md 160–171, 209–216 | Use the [definition](../atoms/series/grp.series.composition-series.yaml) at the simplicity check. The [abelian classification](../atoms/series/grp.series.abelian-composition-series.yaml) is stronger and would hide the maps. |
| G.series.005 · series/05-jordan-holder.md 208–210, 376–401 | The [product theorem](../atoms/series/grp.series.composition-factors-of-products.yaml) covers existence and multiplicities for arbitrary groups. [Proof A](../atoms/series/grp.series.composition-factors-of-products.proof-product-of-two-series.yaml) uses projections in its forward step. The board runs that step in both orders with specified lifts. [Proof B](../atoms/series/grp.series.composition-factors-of-products.proof-series-through-a-direct-factor.yaml) uses additivity and splicing. Neither general proof is discharged here. |
| G.series.033 · series/05-jordan-holder.md 183–193, 284–315 | The [full theorem](../atoms/series/grp.series.jordan-holder.yaml) requires only the existence of a composition series. The finite successor is narrower. The coordinate exchange illustrates one step of [proof B](../atoms/series/grp.series.jordan-holder.proof-intersect-two-maximal-normal-subgroups.yaml), without the intersection argument or induction. |
| G.series.039 and G.series.021 · series/01-subnormal-series.md 68–97, 285–293 | The [pair](../atoms/series/grp.series.pair-reflection-in-d4-and-transposition-in-s3.yaml) and [witness](../atoms/series/grp.series.false-every-subgroup-subnormal.witness.yaml) ask about every possible chain. Test just the displayed step here. No normal-closure computation or minimality claim. |
| G.solvable.024 · solvable/03-derived-series.md 146–175, 242–275 | Choose the abelian-series clause in the [definition](../atoms/solvable/grp.solvable.solvable-group.yaml). The [derived-series proof](../atoms/solvable/grp.solvable.solvable-equivalent-definitions.proof-derived-series-descends-fastest.yaml) also treats shortest length. The [finite proof](../atoms/solvable/grp.solvable.solvable-equivalent-definitions.proof-refine-abelian-factors-to-prime-order.yaml) passes from one to every composition series by Jordan–Hölder. Neither argument is required. |
| G.solvable.017 · solvable/03-derived-series.md 165–174 | [Finite successor](../atoms/solvable/grp.solvable.finite-abelian-series-and-prime-order-composition-factors.yaml) of the bundled equivalence. Contrast two prime-order lists with a third abelian series containing a trivial factor. |

Outside M087 the [draft records](../atoms/board-factors/) name capabilities
at the consumer, including separate hint inputs. The following cross-cluster
occurrences locate the inputs and the nearest competing method.

| Units | Original passage and use |
| --- | --- |
| G.foundations.001, .006, .049 | foundations/02-group-axioms.md 115–117, 10-cyclic-groups.md 158–162, 07-subgroups.md 157–174. Commuting addition, cyclic notation and subgroup closure. |
| G.products.010, G.homomorphisms.029, .025, .026, .036 | products/01-direct-product.md 158–172 for projections and the separate group-laws successor. homomorphisms/01-homomorphisms.md 108–131 and 146–151, 02-isomorphisms.md 133–142 and 149–169, 05-first-isomorphism.md 183–199 and 12-simple-groups.md 172–180, 189–196 for additive maps, powers, kernels, isomorphisms, quotient maps and the prime-order direction of part 1. |
| G.actions.037 and G.permutations.007 | actions/02-orbit-stabiliser.md 101–107 and permutations/01-cycles.md 121–131 give the stabiliser subgroup and the swap convention. |
| G.cosets.001, .035, .007, .041 | cosets/08-normal-subgroups.md 173–179, 151–165 for abelian normality and criterion 2. cosets/01-cosets.md 127–145 for the representative test and carrier. cosets/11-quotient-group.md 168–184 for representative independence and quotient operations. |
| G.cosets.037 | cosets/11-quotient-group.md 138–165. The older [comparison](../atoms/cosets/grp.cosets.pair-residues-quaternions-and-s3.yaml) squares two representatives. The fixed right factor here uses just one change, the special test in the following theorem. |

Against local #167 `965f6f91` and #169 `96bcf7e5` the selected bodies
and source locations agree. The seven coset records gain assessments
and in some cases prerequisites or Lean links there. This return takes
no credit for those changes. The additional series records on joins
of subnormals and minimal normal subgroups, and changes to other exercises,
do not supply these tasks. The baseline series and solvable files are
unchanged here. The selected catalogue names resolve directly. No name
in the pending ledger is resolved by this example. Retain #120 and #168.

## Book comparisons

Checked against the corrected reprint of Aluffi, *Algebra, Chapter 0*,
SHA-256 `cf1653d08a957fd1469f7db8c671ea0b7031142b2d64bfdba005b8fccd986d90`
in [the edition inventory](../../commission/editions.json). Each locator
gives physical PDF page, printed page and height in points from the top.
The book supplies context. No printed exercise or proof is credited to M087.

| Work key | Located comparison |
| --- | --- |
| M050 · A.xIII.5.4 | 186 / 163, y 264.9. Only the opening definition of simple module is used. The exercise about a map between simple modules has a different target from the integer-scalar test here. |
| M051 · A.p226-229 | IV §3.1 at 228 / 205, y 473.2 and 533.5, uses *normal* for adjacent normality. Use Archē’s *subnormal* for that condition. Definition 3.1 at 229 / 206, y 91.2 imposes simple factors. Theorem 3.2 at y 366.9 compares any two composition series. Its induction remains outside this return. |
| M051 · A.p234-237 | IV Definition 3.10, 234 / 211, y 493.0 uses derived-series termination. Proposition 3.11 starts at y 595.9 and continues on 235 / 212 at y 91.2 and 109.4 with the abelian-series and solvability clauses for finite groups. We use the existing group definition and exhibit the series. |

## Proof guide

The public file uses `Arche.Factors`. The table records the claims
embedded in the exposition as well as the solutions. The additive
notation is part of the mathematical convention. In Lean, `R` and `C`
are kernels in `ZMod 2 × ZMod 3`, `lower H` is the group H modulo
its own bottom subgroup, and `middle` is R modulo its own top subgroup.

| Consumer | Route and limits |
| --- | --- |
| [Board and drawing](../atoms/board-factors/grp.factors.moves.yaml) | `picture` checks the displayed list exhausts the product, its addition rule and the two membership equations. Hint 1 asks for an addition. Hint 2 suggests a projection. |
| [Step checks and maps](../atoms/board-factors/grp.factors.maps.proof.yaml) | `strict` tests the two unit moves. `readRow` and `readCol` use the quotient-by-kernel theorem with the indicated zero-filled right inverses. `alongRow` and `alongCol` quotient by zero, restrict the other coordinate and check the same lifts in the subgroups. `maps` gives the four rules on all representatives. |
| [Crossing](../atoms/board-factors/grp.factors.cross.proof.yaml) | `primeFactor` transports the order along each map and quotes prime-order simplicity. `cross` composes the first map with the inverse fourth and the second with the inverse third. This is the entire bijection of the two positions. |
| [Solvability](../atoms/board-factors/grp.factors.board.solution.yaml) | `board` checks normality, the two ordered insertions and commutativity on each actual quotient. A one-step series has one gap. The `AbelianSteps` pairs are exactly the two instances of clause (b). For Mathlib's derived-series predicate `bySteps` translates the pair through its subgroup-quotient criterion, using the quotient by zero at the bottom. The import checks both choices. |
| [Repeat](../atoms/board-factors/grp.factors.repeat.solution.yaml) | `repeatRow` retains the three original entries as a sublist. Use the difference criterion in R and quotient induction to make the new quotient a singleton. Test simplicity and commutativity there. The first pair in `maps` identifies the outside factors. The first two conclusions of `cross` certify their simplicity by prime order. |
| [Chain solution](../atoms/board-factors/grp.factors.chain.solution.yaml) and [witness](../atoms/board-factors/grp.factors.arbitrary.witness.yaml) | `obstruction` uses the actual stabiliser K of 0 on Fin 3. It tests h and g, computes the conjugate, contradicts normality and uses `QuotientGroup.eq` on both coset comparisons. Only a quotient set is required. |
| [Simplicity](../atoms/board-factors/grp.factors.simple.proof.yaml) | `scalarTest` uses normality of all subgroups in an abelian group, the order isomorphism `AddSubgroup.toIntSubmodule` by integer-multiple closure, and the same two-extremes criterion both ways. Nontriviality is included in simple order. |
| [Linearity](../atoms/board-factors/grp.factors.linear.proof.yaml) and [scalar solution](../atoms/board-factors/grp.factors.modules.solution.yaml) | `keepMap` uses `AddEquiv.toIntLinearEquiv` (preservation of integer multiples), retaining the original map pointwise. The two parts of the general answer are `scalarTest` and `keepMap`. |
| [Board application](../atoms/board-factors/grp.factors.application.solution.yaml) | `transfer` takes the four proofs and the two isomorphisms from `cross` and applies the two general results. No general theorem about other scalars, module series or nonabelian simple groups is inferred. |

## Replay and relay

Use the [study setup](../study/README.md#reproduce-the-checks) and run
the pinned build separately from any other heavy check.

```sh
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test tests/factors.test.cjs
(cd lean && export LEAN_NUM_THREADS=2 && lake exe cache get && lake build && lake env lean ../tests/factors.lean)
```

On integration base `3e003341` the writer ran the full pinned incremental
build (18,525 jobs) with an isolated clone of the matching dependency
cache. The [import checks](../../tests/factors.lean) passed through
`Arche` with TauCeti's action and Yoneda imports. The eleven reported
axiom lists contained only `propext`, `Classical.choice` and `Quot.sound`
or a subset. The six cases and swaps are Lean computations. No separate
Sage search or general minimality claim. The 251 Python tests on that base passed.

After merging `3daf8321` at `279f32b8`, the graph, anchors and atom
validator passed. The board-factors row reported 20 drafts, 4 proofs,
4 exact targets, 0 legacy targets, 20 records with stated prerequisites
and 2 reasoned links. All five [offline browser tests](../../tests/factors.test.cjs)
passed at 320 pixels with Playwright 1.65.2, as did the incoming seven
quarter-turn browser tests and five Python tests. The merged build
(18,527 jobs), the import checks above, the [action and Yoneda checks](../../tests/two_point_action.lean)
and all 512 declarations generated by `python3 tools/validate_atoms.py --lean-checks`
passed. The generated list checks visibility only.

Independent review of `829fd6f6` found missing setup at the two direct
entries and missing prerequisites for the original simple factors and
the meaning of isomorphism. It also found that the scalar answer gave
away the board matches. The repair after merging `511db51e` retains
`grp.factors.modules` for the general task and moves its last part to
`grp.factors.application`. The latter requires the group matches.
The repeated-term solution now uses both `maps` and `cross`.

The writer checked all eight offline browser tests at 320 pixels,
including direct entry with and without scripts, and ran both validators
and the anchor check. All 22 drafts have stated prerequisites. The four
proof targets remain exact. The mathematical arguments and Lean sources
are unchanged, so the build above was not repeated for this reading
repair. A fresh independent reading and owner acceptance remain open.

* Opening key `M087/M087.q01/two-series/coordinates` covers the board,
  the repeated term and the failed chain. Next take
  `M087/M087.q01/product-step/projection` in G.series.005. Recover the
  general forward step in proof A with arbitrary subgroups, relative
  normality and the map to a factor. Then treat existence in reverse and
  the two routes to multiplicities separately.
* `M087/M087.q02/simple/integer-scalars` covers abelian groups as
  ℤ-modules. Contrast simplicity after restriction of scalars over a
  larger ring next. M087.q03 retains finite length and chain conditions.
* `M087/M087.q04/abelian-series/repeat` covers this solvability witness.
  The general equivalence, shortest length, and the finite prime-order
  refinement proof in G.solvable.024 remain. M087.q05 retains field
  towers and normal series.
* Preserve `M087/G.series.001–085/survey/return` and
  `M087/G.solvable.001–056/survey/return`. All 141 batches remain
  available for the other IDs, arguments and evidence checks.
  No whole batch closes here. The board records are additive. Refresh
  both pending heads and later successors before integration. Inspect
  `python3 tools/work.py coverage --cluster series --unit G.series.005`.
