# Which needle moved?

[Issue 243](https://github.com/emanuelelongoni/arche/issues/243) ·
[Commission 170](https://github.com/emanuelelongoni/arche/issues/170) ·
[Study](../study/dial.html) · [Cluster](../clusters/top-gear.json) ·
[Drafts](../atoms/top-gear/) · [Certificate](../../lean/Arche/Lessons/Gear.lean) ·
[Import test](../../tests/dial.lean)

This guide contains solutions. The opening unit is
`M081/M081.q01/threefold-circle/explicit-lift`. Count the monodromy and
the reconstruction below once, with cross-references from q02 and q03.

## Try it

* [The film](../study/dial.html#lap) shows the whole visible motion. Predict
  the two hidden readings. Keep your guess while choosing the action
  reminder or its short version. The first hint freezes one frame. The second
  proposes a label and asks about speed. Open the solution to compare the
  same film with and without a specified start.
* [The repair](../study/dial.html#repair) gives away the motion in the first
  task. It can be entered directly. The signed log and the orientation are
  given there. Ask whether marking a tooth and choosing a direction do
  the same job. The hints separate undoing a command from changing the
  length of a strip. An answer that draws the strip backwards can be
  checked against the projection at **every** real position.
* [Loops](../study/loops.html) and [marked actions](../study/pointed-action.html#maps)
  are optional visits. Close the new tab and use the resume link. Use
  Space on the route choice and Enter on hints, solutions and evidence.
  Notes stay in the open document until reload. There is no grading,
  persistence guarantee or inference that a reader has mastered a step.

## Claims and joins

The two exercises, diagram and explanations are original. Each
`top.gear.` record locates its own lines in the public reading. The
questions keep both hints and their uses under `task.hints`.
The clockwise convention is local to the changed generator. The old
positive coordinate returns in the reconstruction. A change of hidden
start keeps the visible basepoint [0] fixed throughout.

The namespace is `Arche.Gear`. Each proof's declaration checks the full
conclusion. The adjacent proposition spells out its conjuncts. Lean
uses `Multiplicative ℤ` for the target group of winding and ordinary
integers for the values. The actual fibre is a subtype of the circle.

| Draft and passage | What the certificate checks |
| --- | --- |
| [Dials](../atoms/top-gear/top.gear.dials.yaml), lines 32–43 | `Wheel` has period one. `triple` evaluates the integer scalar action on a representative. `readings` gives the equality criterion. The arrow points from hidden to visible. |
| [Labels](../atoms/top-gear/top.gear.labels.proof.yaml), 97–105 | `fibres` uses `pin` and `onto` to solve the equation, `labels` to compare two names both ways, then `three` to exhibit the three-element bijection at every real representative. |
| [Follow](../atoms/top-gear/top.gear.follow.proof.yaml), 106–112 | `laps` uses `frame` for the projected path, `lift` for continuity, `follow` for projection, initial and final values and uniqueness among **all** continuous lifts with that start. `cycle` checks the three moves. |
| [Two starts](../atoms/top-gear/top.gear.unmarked.witness.yaml), 113–115 | `twoStarts` checks the two projections as maps of the full interval and the inequalities at both ends. The witness refutes the unmarked claim. No prerequisite points to that claim. |
| [Loop classes](../atoms/top-gear/top.gear.motion.proof.yaml), 116–123 | `monodromy` includes `fixedEnds`. The library's quotient action uses exactly that endpoint theorem. `reelEnd` uses the actual lifted path. `byWinding` uses injectivity of winding to replace any class by its reel. `commands` checks the identity, composition in acting order and inversion. The point with label zero and `travel` give nonempty transitivity. |
| [Readings](../atoms/top-gear/top.gear.returns.proof.yaml), 124–130 | `returns` combines `stabiliser`, `logbook`, `winds` and `blur`. The transporter test uses divisibility of n − (j − i), in both directions. Adding three changes winding and preserves the lifted endpoint. [Film solution](../atoms/top-gear/top.gear.lap.solution.yaml) assembles the calculation as `lapAnswer`. |
| [Matching](../atoms/top-gear/top.gear.marked.proof.yaml), 176–186 | The signed log is the translation rule proved in `motion`. `matching` checks every mark. `sameName` descends to actual cosets by `matchTooth`. `marked` uses the preimage i − j and checks the mark and every translate. `shift` subtracts the old mark from the new one. |
| [Direction](../atoms/top-gear/top.gear.generator.proof.yaml), 187–192 | `generatorTest` uses `orientation` for the reverse cycle, recovery of every m by choosing −m and impossibility of making one turn from triples. `motion` evaluates every reversed command. `reversed` checks the stabiliser and trivial action of three. |
| [Rebuild](../atoms/top-gear/top.gear.rebuild.proof.yaml), 193–206 | `reconstruction` uses `draw` to compose translation and rescaling as a homeomorphism. `drawing` gives its formula. `rebuild` checks the covering, the projection for all reals and the integer matching. `strip` recovers the lifted path through every tick, including time one. [Repair solution](../atoms/top-gear/top.gear.repair.solution.yaml) gives `repairAnswer`. |

## Sources and ownership

* Bradley, Bryson and Terilla, *Topology*, supplied 153-page copy,
  SHA-256 `3194751bec834fa34561225a0e73612e5c44e01cc2327376a4fc210449477997`.
  The preface, PDF 2, print x, paragraph beginning with the omitted topics,
  explicitly leaves out covering spaces. The existing
  [source map](../sources/B.p138-141.loops.json) locates §6.2 Definitions
  6.3–4 at PDF 118, print 119, and Definition 6.5 at PDF 119, print 120
  (`B.p118-121.fixed` and `B.p118-121.based`). These supply relative
  endpoints, the composition convention and loop classes. §6.6.2
  Corollary 6.5.3, PDF 135, print 136 (`B.p134-137.circle`) identifies
  the circle group abstractly. The sign and representative come separately
  from Mathlib. These are uses of existing occurrences, with no new book
  exercise, correction or coverage claim.
* [M065](interchange.md) at `a318ccd6` compares two compositions and
  keeps the fibration and lifting passages open. No interchange lemma
  or general fibration hypothesis is needed here. [M078](loops.md) at
  `507d6e5c` supplies [loop conventions](../atoms/top-loops/top.loops.paths.yaml).
  Its four-unit coordinate, cuts and van Kampen hypothesis are local to
  that investigation. [M085](pointed-action.md) at `eaf99446` supplies
  [pointing](../atoms/pointed-action/grp.pointed.pointing.yaml), lines
  73–79, and an [orbit comparison](../atoms/pointed-action/grp.pointed.orbit.yaml),
  lines 97–123. Here the quotient map is built by equality of residues.
* Archived group locations below are relative to `lessons/groups/` at
  [revision](../migration/revision.json) `376511c977fee306c899b705f2258dd47a11c44e`.
  Each file's SHA-256 agrees with the manifest. The
  [baseline batches](../../commission/groups.csv) retain their owners.
  No covering argument was found in the cited coset records, the action
  families or the [tree outline](../atoms/free/grp.free.free-action-implies-free.proof-fundamental-group-of-the-quotient-graph.yaml).
  No marker, alias or pending citation changes target. The slice leaves
  the group branches and reviews untouched.

| Baseline | Location and use |
| --- | --- |
| G.cosets.007, .013 | `cosets/01-cosets.md` 122–126, 355–357 for left cosets and remainder representatives. `cosets/11-quotient-group.md` 402–410 for the ℝ/ℤ turn convention only. |
| G.actions.001, .037, .038, .006 | `actions/01-actions.md` 103–115 for the two laws, `02-orbit-stabiliser.md` 101–107 for a stabiliser, `03-transitive-and-regular.md` 116–118 for transitivity and `04-actions-on-cosets.md` 156–166 for the translation rule only. |
| G.foundations.006, G.zoo.050 | `foundations/10-cyclic-groups.md` 158–162 for an additive generator. Compare `zoo/01-cyclic-groups-and-integers.md` 216–218 on generators of ℤ. Here we explicitly test −1 and 3. |

The following theorem inputs use the [project pins](../../lean/lakefile.toml),
Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`, under `Mathlib/Topology/`.

* `Covering/AddCircle.lean` 53–61 and `Covering/Quotient.lean` 226ff
  give the nonzero integer covering via a unit in ℝ.
  `Homotopy/Lifting.lean` 258–274, 380–403 supplies uniqueness,
  endpoint invariance and monodromy. `liftingTheorem` states the inputs
  explicitly, `covering` specialises at three.
* `Covering/FundamentalGroupCircle.lean` 33–57 and 75ff supplies
  the chosen loop, winding isomorphism and winding of the loop. See
  `unitWinding`. The fundamental group uses composition rightmost first.
* `Instances/AddCircle/Defs.lean` 195–218 and 537–550 supplies the
  representative rules and the rescaling homeomorphism.
  `Algebra/Group/Basic.lean` 54–63 supplies translation, via the additive
  declarations. `rescale` checks both quoted homeomorphisms.

## Reproduction and limits

Use the [browser setup](../study/README.md#reproduce-the-checks)
and the [pinned Lake environment](two-point-action.md). Run the build
and proof jobs one at a time.

```sh
python3 tools/validate.py
python3 tools/validate_atoms.py --report
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests/test_dial.py
export NODE_PATH="$PWD/build/study/node_modules"
ARCHE_EVIDENCE_READING=dial node --test --test-concurrency=1 tests/dial.test.cjs tests/evidence-notes.test.cjs
(cd lean && export LEAN_NUM_THREADS=2 && lake exe cache get && lake build && lake env lean ../tests/dial.lean && lake env lean ../tests/two_point_action.lean)
```

On integrated base `16ae995c` plus this slice, the graph and anchor
checks passed. The catalogue reported 20,172 atoms and the same 64
unresolved citation targets. The row for `top-gear` has 25 drafts,
seven proofs with exact targets, 25 records with prerequisites and
three reasoned links. Both focused Python tests passed on Python
3.13.1. Playwright 1.65.2 under Node 26.3.0 ran four study journeys
at 320 pixels. The evidence check visited all three links at each
question, preserving both notes across six visits per mode, with
and without scripts. The unrelated ring case was excluded by the filter.

The incremental 18,601-job build used an isolated copy of the pinned
cache on Lean 4.37.0-rc1, including TauCeti
`1ecb9b509a56896eaedec5eaeb327d43ce3bf9b4`. Both import tests passed.
The 30 axiom lists in the dial test contained only `propext`,
`Classical.choice` and `Quot.sound`. The finite label checks are Lean
proofs. There was no separate Sage or GAP replay. No unproved
classification assumption enters the reconstruction.

These are writer checks. Independent mathematical and teaching readings
of the proposed revision, an integrated full Python run and owner
acceptance remain separate. The source and key table below preserve
the assignments for continued work.

## Continuing assignments

These keys use [the inquiry order](../../commission/inquiries.csv).
The opening example counts as partial work. It does not consume any
whole book passage, group batch or investigation.

| Key | Disposition and next bounded demand |
| --- | --- |
| M081/M081.q01/threefold-circle/explicit-lift | Here the lift and failure without a start are explicit. Next take `M081/M081.q01/lifting/subdivision`. Prove the quoted general path-lifting theorem with a subdivision subordinate to evenly covered neighbourhoods, then check uniqueness. |
| M081/M081.q02/monodromy/fixed-ends | The calculation uses fixed-end invariance and computes a transitive example. Construct the general homotopy lift on a square and derive the action, with a noncommuting composition check. |
| M081/M081.q03/fibre/change-base | Changing the mark inside one fibre is covered. Build the fibre functor, compare two actual basepoints by transport and track dependence on the connecting path. |
| M081/M081.q04/connected/classification | Only the explicit real quotient model for a single example is recovered. State the local hypotheses and construct both directions of the general pointed and unpointed correspondence. |
| M081/M081.q05/deck/normaliser | Compute deck maps and prove the normaliser formula, including the convention for composition. Compare to the three choices of mark. |
| M081/M081.q06/fields/comparison | Match one finite intermediate covering with a field tower, tracking direction and the limits of the analogy. |
| M081/M081.q07/polygons/construction | Reconcile [straightedge](straightedge.md) before deriving the regular polygon criterion and testing it on a specific polygon. |
| M081/M081.q08/radicals/permutations | Reconcile [cube routes](cube-routes.md) and the solvability catalogue. Supply a concrete insolubility argument with its permutation group and all field hypotheses. |
