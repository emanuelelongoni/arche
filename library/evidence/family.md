# What if the sensor moves?

M064 · [Study](../study/family.html) · [Cluster](../clusters/top-family.json) · [Source map](../sources/B.p102-105.family.json) · [Lean](../../lean/Arche/Lessons/Family.lean) · [Import checks](../../tests/family.lean)

The opening key is `M064/B.p102-105/evaluation/compact-neighbourhood`
under [#227](https://github.com/emanuelelongoni/arche/issues/227).
In Bradley, Bryson and Terilla, *Topology*, §5.6.1, the book proves
splitting first. The reader here first tries an attractive topology
and watches what happens when two inputs move. Evaluation then needs a
neighbourhood of the point. Currying comes afterwards so the reader
can compare where the compact set came from.

## Three entrances

* [Sensor](../study/family.html#diagonal). Read a function as a list
  with one coordinate for each position. The
  [subspace test](../atoms/top-limits/top.limits.quoted-subspace.yaml)
  passes to the ambient product. The
  [indexed product criterion](../atoms/frobenius/fld.frobenius.indexed-product.yaml)
  tests its coordinates, one for each x in X. Only the topology
  result from the Frobenius reading is needed here. Hint 1 asks how the fixed slices differ
  from the diagonal. Hint 2 supplies a formula and requires real
  arithmetic. At the two slices use division away from zero. At the
  diagonal use the [neighbourhood criterion](../atoms/top-family/top.family.at-point.yaml),
  interval basis and density. At the reader use
  [pairing](../atoms/top-limits/top.limits.quoted-product.yaml)
  for a continuous path, then specialise to zero and compose there.
  [The line](../atoms/top-family/top.family.line.yaml)
  lists the quoted real analysis. An alternative example should
  exhibit continuous calibrations, continuity at each fixed sensor and
  discontinuity of t ↦ fₜ(t) at zero. Discontinuity along another
  continuous path of pairs can refute continuity of the reader but
  leaves the requested diagonal test open.
* [Rectangle](../study/family.html#rectangle). The task states the
  subbasis and both hypotheses on X. Its reminder gives the open-set
  vocabulary. Hint 1 needs [inverse images](../atoms/top-limits/top.limits.continuity.yaml).
  Hint 2 supplies the [shrinking theorem](../atoms/top-family/top.family.shrink.yaml).
  At each point of the inverse image we require an open rectangle.
  In particular membership in a compact set need not make that set
  a neighbourhood. The singleton example stands alone. No sensor
  calculation or categorical result gates this argument.
* [Log](../study/family.html#transpose). The optional detour through
  [the point-first reading](../study/evaluation.html#point-first)
  in M020 recovers the family as a set function. Its argument
  [exchanges two inputs](../atoms/cat-exponentials/x.cat.exponentials.log.solution.yaml).
  Our g uses the log order (x, z) and our a is the family called g
  in that reading. Compare the conjoining step with the
  [currying step](../atoms/top-family/top.family.split.proof.yaml).
  The former uses evaluation. Only the latter invokes the
  [Tube Lemma](../atoms/top-family/top.family.tube.yaml).
  [Transfer](../study/family.html#return) gives the spaces afresh.
  The first hint separates the given log from a possible family,
  the second supplies local compactness of the line and points to
  the input order for evaluation. The general negative test stands without the
  earlier ratio. At zero, use [local pairing](../atoms/top-family/top.family.at-point.yaml)
  with the identity. Specialise the continuous reader to (b(0), 0)
  and compose at zero. This step assumes nothing about b elsewhere.
  The optional specialisation uses the ratio’s discontinuity at zero.

In each case lengths of study, success, prior reading and alternative
solutions remain unassessed. The original questions keep their own IDs.
The boxes are private working space on the page. No study history is
recorded. With scripting, answers are absent from Find until requested.
With scripting off, the disclosures work natively and browser search can
expose closed text.

## What each certificate establishes

Use namespace `Arche.MapFamily`. Spaces X, Y, Z may occupy independent
universes. All products use the ordinary topology. `C(X, Y)` has
Mathlib’s compact-open topology unless the induced topology is supplied
explicitly. `MapsTo g K U` means every point of K maps into U.

| Draft argument | Steps and scope |
| --- | --- |
| [Coordinate test](../atoms/top-family/top.family.test.proof.yaml) | `pointwise` induces the topology from the full function space. `pointTest` composes `continuous_induced_rng` and `continuous_pi_iff` in both directions. |
| [Witness](../atoms/top-family/top.family.pointwise.witness.yaml) and [sensor answer](../atoms/top-family/x.top.family.sensor.solution.yaml) | `sensor` splits on t = 0 for each calibration, `fixedSensor` on x = 0 for the family. Lean’s total division agrees with the prescribed origin value by `atOrigin`. `moving` cancels a nonzero denominator. `noRoom` uses an intermediate point on the positive side of an interval, and `jump` pulls back the open ray below one. `pointwiseFails` composes with the path. `pointwiseAnswer` collects the nondiscrete witness, both continuity tests and the negation of the exact claim. |
| [Rectangle](../atoms/top-family/x.top.family.rectangle.solution.yaml) and [evaluation](../atoms/top-family/top.family.evaluate.proof.yaml) | `rectangle` forms the open inverse image, uses `exists_open_between_and_isCompact_closure` on {x}, then `ContinuousMap.isOpen_setOfPred_mapsTo` on the closure. Its conclusion retains openness, membership, compactness, containment and all readings. `evaluate` finishes by the neighbourhood criterion. `singletonTest` tests the missing room. |
| [Other order](../atoms/top-family/top.family.reverse.proof.yaml) and [joining](../atoms/top-family/top.family.join.proof.yaml) | `functionFirst` pairs the projections in reverse. `joinFamily` pairs the first projection with the family after the second projection. Each then applies `evaluate`. |
| [Splitting](../atoms/top-family/top.family.split.proof.yaml) | `rows` fixes z by pairing identity with a constant. `split` uses the subbasis criterion `ContinuousMap.continuous_compactOpen` and the quoted `generalized_tube_lemma` with K and {z}. It retains K ⊆ V and z ∈ W separately, even for empty K. No local or separation hypothesis enters. |
| [Negative test](../atoms/top-family/top.family.detect.proof.yaml) and [practice](../atoms/top-family/x.top.family.transfer.solution.yaml) | `shift` takes rows of addition. `returnToSensor` invokes `split` and `joinFamily`, then doubles and follows the diagonal. `detectJump` applies `functionFirst` to an arbitrary assignment paired with the identity at zero. `failsCompactOpen` specialises this to `sensor`. `transfer` collects both parts. |

Definition 2.7 asks for **some** compact neighbourhood at each point.
Use `WeaklyLocallyCompactSpace` for exactly that assumption.
With `T2Space`, Lean can use the regularity and local compactness
instances for the shrinking theorem. The import checks try dropping
each assumption at this consumer. Rejection means this invocation no
longer works. It establishes no general necessity claim. The proof of
Theorem 2.19 itself, the Tube Lemma, the basic topology tests and
real analysis are inherited results, with their teaching still open.

## Handoff

For [#260](https://github.com/emanuelelongoni/arche/issues/260) use
`M096/M096.q05/exponential-laws/ordinary-products`. Enter once from
[the set reader](../study/evaluation.html#point-first) and once from
[the rectangle](../study/family.html#rectangle). Ask which map needs the
compact neighbourhood before opening either direction of the log. Try
the pointwise failure on the same line and return to the translation
family. The [M020 solution](../atoms/cat-exponentials/x.cat.exponentials.log.solution.yaml)
and the two directions here give concrete inputs for that integration.
Check both inverse equations for continuous maps, naturality and the
reader’s return independently. No homeomorphism of mapping spaces or
adjunction in a convenient category is asserted here. No group
catalogue ID in the crosswalk or pending references supplies this
target. The earlier product and subspace results are reused as quoted
prerequisites. No inherited group work changes.

## Remaining chapter work

The line expanding the inverse image in Theorem 5.5 prints a subset
symbol between a value and U. Here g(x, z) is a point of Y. We use
membership there, retaining inclusion for the image of the whole slice.
The Tube Lemma quotation retains K ⊆ V and z ∈ W as in the
finite-cover construction, since inclusion of rectangles alone would
not determine W if K were empty.

The map records one-based PDF and printed numbers, vertical coordinates
in points, the edition digest, and the origins of each reconstruction.
The chapter 2 uses on pp. 51–52 belong to M061. Here they are quoted.
Chapter 5 starts on PDF 90, with the following page numbered 92.
All six passage surveys stay open. Prefix each proposed route with
`M064/<unit>/`. Preserve the chapter introduction, embedded questions,
diagrams and continuations in each survey.

| Unit | Opening use and next demands |
| --- | --- |
| B.p090-093 | `adjunction/unit` Definitions 5.1 and 5.2, the naturality of the unit and the counit and both triangles are drafted through [exercise 1](../sources/B.x5.1.json) (#370). Reconstruct the two product examples 5.1 and 5.2, the uniqueness claim on 92 at y = 437.2 and the beginning of §5.2. |
| B.p094-097 | `free/universal` Finish the free group example and remark. Treat the two adjoints of forgetful Top, Theorem 5.1 and corollary, adjoint functor theorems, Definition 5.3, Example 5.3 and the start of one-point compactification. |
| B.p098-101 | `compactify/one-point` Complete Theorem 5.2, Stone–Čech and the opening of §5.6. We use its terminology and the evaluation-to-family argument of Lemma 5.1 continuing on 102. Prove the full criterion for arbitrary topologies and both directions with the identity family. |
| B.p102-105 | `uniqueness/identity` Reconcile the end of Lemma 5.1, then prove Lemma 5.2 and Theorem 5.3. Treat the exponential existence discussion, discrete and finite-open comparisons, convergence, Lemma 5.3, Theorem 5.4 and the opening of Lemma 5.4. Definition 5.4, Theorem 5.5 and the evaluation step of Theorem 5.6 are mapped here. The full categorical synthesis is open. |
| B.p106-109 | `quotient/product` Finish Lemma 5.4 and Theorem 5.7. Reconcile Theorem 2.20. Develop Ascoli, Arzelà, Theorem 5.8, Lemmas 5.5–6, the stronger mapping-space law of Theorem 5.9 and the transition to §5.7. |
| B.p110-113 | `convenient/product` Account for Definitions 5.7–9, Example 5.4, Theorems 5.10–14, the corollary and the applications. Justify k-ification and all product changes separately. |

Every numbered exercise starts on PDF 113, printed 114. Exercise 1
is drafted (#370) and the other nine remain open. Coordinates in [the starting ledger](../../commission/starts.csv)
distinguish the ten headings.

| Unit | Next route and demand |
| --- | --- |
| B.x5.1 | Drafted in both directions in [the solution](../atoms/cat-adjoint/x.cat.adjoint.two-definitions.solution.yaml) (#370), which also checks that the two constructions undo each other. Independent review remains. |
| B.x5.2 | `restrictions/equivalence` Unit and counit isomorphism subcategories. |
| B.x5.3 | `reader/ambiguity` Preserve both parts at y = 175.4 and 204.3. They repeat the same request without specifying the mapping topology. Check interpretations separately. The sensor is original practice and settles neither as a compact-open question. |
| B.x5.4 | `equicontinuity/closures` Both Lemmas 5.5 and 5.6. |
| B.x5.5 | `derivative/closedness` Test the compactness claim and retention of differentiability under limits. |
| B.x5.6 | `interval/endpoints` Test the entire affine family and the omitted endpoint. |
| B.x5.7 | `retract/stone-cech` Recover the required retraction. |
| B.x5.8 | `composition/compact-open` Control the intermediate compact neighbourhood for composition. |
| B.x5.9 | `diagonal/products` Check each direction for each specified product and the exact ambient hypotheses. |
| B.x5.10 | `limits/right-adjoint` Complete the dual proof of Theorem 5.1. |

The next small independent demand is
`M064/B.p102-105/uniqueness/identity`. Start with the evaluation criterion
for arbitrary mapping topologies. Test its identity-family direction,
then compare the opens via the continuous identity. Check current
assignments before claiming it.

## Reproduce

Use the [study setup](../study/README.md) with the pinned Lake environment.
All paths below start at the repository root.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/family.test.cjs
python3 tools/source.py B.p102-105.family
python3 tools/source.py top.family.evaluate.proof
python3 tools/work.py coverage --edition B --unit B.p102-105
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/atom-declarations.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean --stdin < ../tests/family.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

The [coverage record](../../commission/coverage/B.p102-105.family.json)
indexes the six proof imports for `76bc7d0e`. The pointwise witness,
singleton example and solutions share the same import tests and remain
outside the count of six. The public tests inspect the hypotheses, product order, topology,
formulae and conclusions. They guard the printed axiom sets of the main declarations
against changes from `propext`, `Classical.choice` and `Quot.sound`. The proofs concern arbitrary spaces and a
real-valued example, with no finite replay. All atoms remain draft.
Formal checks, independent mathematical reconstruction, an assembled
reading and owner acceptance are separate decisions.
