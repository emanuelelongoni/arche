# Can two counters disagree?

[M078 · #240](https://github.com/emanuelelongoni/arche/issues/240)
under [#170](https://github.com/emanuelelongoni/arche/issues/170).
[Reading](../study/loops.html) · [Cluster](../clusters/top-loops.json) ·
[36 drafts](../atoms/top-loops/) · [Source map](../sources/B.p138-141.loops.json) ·
[Proofs](../../lean/Arche/Lessons/Loops.lean) · [Import](../../tests/loops.lean).

Opening key `M078/M078.q01/shared-turn/inclusion-maps`. This guide
contains answers. The related cylinder calculation belongs also to
`M078.q03`. Count it once.

## What to try and why

* [The station](../study/loops.html#wager) starts with two payouts.
  The written attempt is the full problem. The first hint asks what
  remains next to the station. The second uses the continuous
  [cut coordinate](../atoms/top-loops/top.loops.chart.yaml) and
  multiplication of real numbers. Readers familiar with loop classes
  can omit the reminder. In both readings the station, lap orientation
  and path order are fixed before the calculation. U keeps the first
  track and V the second. In the proof each symbol introduced by a
  previous hint is introduced again.
* The [words detour](../study/mirror.html) asks which values a pair of
  names can take. The new tab is optional. Resume the score in the
  original tab. The [binary mapping property](../atoms/free/grp.free.free-product.yaml)
  suffices, without a choice of reduced words. The opener assumes group
  maps, real arithmetic and continuity for products and subspaces. Use
  the reminders for the loop conventions and the exact theorem being
  quoted. Missing the theorem, one can still predict the payout and
  compute the two overlap maps. Stop there before identifying the
  fundamental group of the wedge.
* [The bands](../study/loops.html#bands) supply all the groups, names
  and basepoints afresh through the problem and its gluing reminder.
  The lower painter knows only the height bound in the first hint.
  The second hint requires a product projection. The positive lap is an
  actual loop of the overlap, so the common value on one generator
  now matters. For a different correct proof, check the two inclusion
  maps and the two maps from the pieces to the proposed result. A bare
  isomorphism of three groups cannot settle their pushout.
* [The two cuts](../study/loops.html#cuts) use the interval chart,
  intermediate values and winding. The first hint asks where the sign
  could change. The second supplies the real segment. A path from one
  station to the other in the overlap would have to pass the missing
  point. The composition uses the whole circle and one trip in each
  piece. Taking the two marked points as endpoints of these particular
  arrows requires no theorem about restricting a pushout to a subset
  of objects. The optional groupoid theorem uses
  [functors](../atoms/cat-size/cat.size.functor.yaml) and the
  [groupoid pushout test](../atoms/top-loops/top.loops.functor-span.yaml).
  The return asks whether a path inside the wedge overlap can reach
  the station from any change of tracks.
* The private notes are scratch space in the current tab. Copy a note
  before reloading. Each solution is a worked comparison. No grading
  or history of mastery is inferred. Native disclosures work offline
  with scripts disabled, in which case browser Find can open one.

## Formal route and its boundary

Namespace `Arche.Loops`. Spaces in these applications are small types.
Targets H range over an arbitrary universe. `Z` is the group
`Multiplicative ℤ`, so Lean's group identity 1 represents integer zero
and `lap` represents integer one. Travel rightmost first in products of
loops. The operation `Path.trans` takes the earlier path first.
`inc` and `into` are induced homomorphisms on the indicated subtypes,
using the very same point, without transport along an arbitrary path.

**Quoted input.** The unproved `PointedVanKampen.{u}` premise asks for
a space, two open sets covering it, a point of their intersection,
path connectedness of both sets and their intersection, any group in
universe u, and two homomorphisms agreeing after precomposition with
the actual intersection inclusions. It returns a unique extension
along both inclusions into the whole. `square` checks commutation by
representatives. The premise appears in `wedge`, `score` and `bands`.
It is neither a project axiom nor a formal proof of the quoted
proposition. The groupoid theorem is context for the last exercise.
The demonstration with arrows bypasses it.

| Argument in the reading | What to check in Lean |
| --- | --- |
| [Slide to a core](../atoms/top-loops/top.loops.slide.proof.yaml) | `Slide.join` follows a point. `Slide.connected` and `RingModel.connected` concatenate paths. `Slide.onLoop` applies the slide to a representative in two parameters and checks both endpoints. `Slide.trivial` uses the constant case. `RingModel.equiv` proves both inverse identities using the based homotopy and the strict projection identity. `turns` composes with the pinned winding isomorphism. |
| [Keep the tails and compute both maps](../atoms/top-loops/top.loops.tracks.maps.proof.yaml) | `across` identifies the two antipode representatives, `wedgeOpen` gives the open cover and `uw`, `vw`, `dw` are the station. `shrink_good`, `shrink_cont`, `shrink_zero` preserve the cut and fix the junction. `leftModel`, `rightModel`, `tails` work in the actual subspaces. `wedgeMaps` checks the trivial domain and the two induced maps separately. |
| [Free product](../atoms/top-loops/top.loops.free.proof.yaml) and [score](../atoms/top-loops/x.top.loops.wedge.solution.yaml) | `leftLap`, `rightLap` are the inverse winding coordinates followed by inclusions. `restrict_iff` transports each restriction equation in both directions. `wedge` checks agreement, invokes the quoted theorem and transports existence and uniqueness. `oneDetermines` writes every integer as a power of one turn. `score` gives unique existence for the two values alone and proves the classes distinct. |
| [Measure the bands](../atoms/top-loops/top.loops.drum.maps.proof.yaml) | `bandsOpen`, `centre`, `scaleLow`, `scaleHigh`, `band` and `cylinder` verify each bound, basepoint and height slide. `RingModel.natural` compares the actual projected paths. `bandMaps` checks all four arrows in winding coordinates, on every class. `bands` applies the quoted theorem to these open pieces. |
| [Read the identity span](../atoms/top-loops/top.loops.identify.proof.yaml) and [reject the scores](../atoms/top-loops/top.loops.independent.witness.yaml) | `identify` checks compatibility, the test on 1, the common extension and uniqueness. `conflict` lifts one turn in the overlap, computes both images and excludes the existence of even one combined score. The free comparison uses the defining property, instantiated at identity and zero in `score`. |
| [Trivial prediction](../atoms/top-loops/top.loops.prediction.proof.yaml) and [failure](../atoms/top-loops/top.loops.connected.witness.yaml) | `cutsOpen`, `westSlide`, `eastSlide` use the two cuts and the two representatives of p. `missing`, `disconnected`, `negative`, `stays` and `atPlatform` use intermediate values and an actual contraction of each loop in the negative interval. `platform` and `cutMaps` check the trivial group and both images. `prediction` builds the trivial pushout. `fails` compares winding to the zero homomorphism, which the two restrictions cannot distinguish. |
| [Change trains](../atoms/top-loops/top.loops.turn.proof.yaml) | `firstTrip`, `secondTrip` include the interval bounds and endpoints. `journey` includes the trips into the circle and proves on each half that their composite projects from the same real lift. `AddCircle.windingNumber_eq_div` gives one. |

For the cut chart see `AddCircle.openPartialHomeomorphCoe` with
period 4. For winding see `AddCircle.windingNumberIso` and
`AddCircle.windingNumber_eq_div`. The library also supplies
`FundamentalGroup.map`, `FundamentalGroup.mapOfEq_apply`,
`Path.Homotopic.Quotient.eq`, `intermediate_value_univ` and
`convex_Ioo`. All deformations and open-cover checks above are new.
The wedge is defined as the coordinate axes in the product with the
subspace topology. No identification with a second quotient model
is used.

## Provenance and relay

The supplied Bradley, Bryson and Terilla digest matches the [map](../sources/B.p138-141.loops.json).
In these pages print runs one ahead of physical PDF numbering. The
listed y positions in points locate the starts, measured down from
the top. These are selected occurrences under M065, serving the
M078 investigation. All three passage surveys remain open.

* B.p118-121, PDF 118–119, print 119–120, Definitions 6.3–6.5.
  Fixed ends, all points, then one vertex group. We take the class
  operations as given. The book’s checks on well-definedness and the
  remaining discussion of equivalence are separate.
* B.p134-137, PDF 135, print 136, §6.6.2 Corollary 6.5.3. We use a
  lift computation for the chosen orientation and circumference.
  The preceding based path and fibration route is still owed.
* B.p138-141, PDF 138–141, print 139–142. The all-object theorem on
  138 assumes two open sets covering X. Proposition 6.2 on 139 asks
  for a common point and path connectedness of the intersection.
  Its short argument appeals to equivalence with one-object
  categories. In general one must justify reaching all objects in
  each piece and transporting the compatible data. We check the
  stronger piece hypotheses here and quote the pointed statement.
  On 139–140 the book uses two arcs. Our cuts, coordinates, explicit
  extensions and lift recover the obstruction and expose the missed
  arrows. The explanation on 140 also gives a general normal-closure
  construction. This lesson treats the two concrete spans by their
  mapping properties. Example 6.5 in §6.7.1 begins on PDF 141,
  print 142, y 68.9. Its drawing gives two pieces of circle type
  and a contractible intersection. The book obtains the free product
  of two infinite cyclic groups, then identifies the free group on
  two names. [Our shared result](../atoms/top-loops/top.loops.free.yaml)
  is the free product. The explicit product axes, open sets specified
  by opposite cuts, chart slides, increasing turns and scoring problem
  are Archē’s additions. Matching the diagram point for point, deriving
  the two-name identification and treating the other examples and
  general construction remain open.
* [M049](mirror.md), Aluffi II §3.4, PDF 85, print 62, y 329.2
  (A.p084-087), names the coproduct and points ahead to II.8.7.
  The supplied digest matches M049's [record](../sources/A.p092-095.extension.json).
  Our optional [word choices](../atoms/mirror/grp.mirror.extension.yaml)
  concern maps on two names. Here the inputs are two group maps.
  No credit for the printed exercises or the general presentation
  follows. The [free products example](../atoms/free/grp.free.eg-free-groups-as-free-products.yaml)
  uses reduced sequences. Its normal-form argument is independent.
  The [geometric picture](../atoms/free/grp.free.eg-fundamental-groups-stated-without-proof.yaml)
  uses chronological multiplication and punctured planes. Its
  statements are explicitly unproved and are never prerequisites.
  The [presentation argument](../atoms/free/grp.free.free-product-presentation.yaml)
  concerns disjoint generators and factor relators. M078 adds the
  concrete common-loop agreement test. M063's
  [pushout](topology.md) is in Top, with different test maps. The
  cluster crosswalk and pending ledgers receive no new historical IDs.

| Key | Current disposition and first remaining demand |
| --- | --- |
| M078.q01 | Two circles by actual open sets, conditional on the quoted pointed theorem. Check the choice of product axes against a quotient presentation in a later treatment of general wedges. |
| M078.q02 | The quotient of the free product by a normal closure, its universal property and a leg that is not injective are [drafted](../atoms/cat-pushouts/cat.pushouts.groups.yaml) (#517). Compare the single-word descent in M049. |
| M078.q03 | The cylinder identifies two copies along a whole ℤ. Next use a proper common subgroup, compute the induced maps and test a pair of scores again. |
| M078.q04 | Only a particular two-path composition is checked here. Construct the subdivision argument and prove independence under refinement and homotopy. |
| M078.q05 | The all-object theorem is quoted. Carry the subdivision proof through the two functor restrictions, with uniqueness and actual cover checks. |
| M078.q06 | The pointed theorem is quoted. Justify the passage from groupoid data to compatible based homomorphisms, including what happens outside the base component. |
| M078.q07 | Open. Compute the relation added by attaching one cell. Track the attaching map, conjugates and the kernel. |
| M078.q08 | Open. Compare the existing free-action and coset-tree arguments before assigning a new proof. |

The problem `M078/M078.q02/pushout/normal-closure` asked to build the
quotient for two given homomorphisms, to prove both restrictions and
uniqueness, and to test one noninjective leg. The
[drafted theorem](../atoms/cat-pushouts/cat.pushouts.groups.yaml) does
this (#517). No opening exercise starts were added to
the edition. The M065 interchange argument, the remaining passage
surveys and the five chapter exercises retain their own ownership.

## Replay

Open the HTML directly or use the existing Playwright installation
with Chromium and the following commands at the repository root.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/loops.test.cjs
python3 tools/source.py top.loops.pointed
python3 tools/source.py top.loops.connected.witness
python3 tools/work.py coverage --edition B --passage B.p138-141
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/loops.lean
lake env lean ../tests/two_point_action.lean
```

Writer checks used the pinned toolchain and a local copy of the
matching dependency cache. Axiom reports use only `propext`,
`Quot.sound` and where needed `Classical.choice`. The unproved
pointed input is a binder, so inspect the types too. No separate
finite replay applies. Independent mathematical, source and teaching
review and owner acceptance remain open. No coverage row confers
any of those decisions.

At `0a22d3ed` after merging `b72ec950` the incremental project build
and both TauCeti targets passed (18,535 jobs), as did both public import
tests. The twelve axiom lists have the footprint above. The
[seven scoped import records](../../commission/coverage/B.p138-141.loops.json)
track the proof drafts separately from witnesses and solutions.
The five offline Chromium tests passed at a width of 320 pixels. The
catalogue report for this cluster reads
`| top-loops | 34 | 7 | 7 | 0 | 34 | 0 |`. The graph and anchor checks
passed. The source resolver returned all seven printed locations on
the matching B edition. The report still marks the passage partial.

## Response to the independent reading of `4a5f0e89`

The two cuts now use intermediate values twice, first on the
hypothetically connected overlap and then along a path. Each loop
based at p contracts by the displayed formula. No identification or
contraction of a whole component is required. The return asks a fresh
question about the wedge and leaves its solution closed.

Example 6.5 now points to the shared free product statement. The
resolver matched all eight printed starts against the supplied B
digest. The [circle fact](../atoms/top-loops/top.loops.circle.yaml)
supplies path connectedness independently of the continuous cut
coordinate. The general slide proof takes a continuous slide as data.
The two trips use the subspace test on the actual paths. The optional
functor calculation is a reading of the quoted groupoid theorem.

The coverage digests for `free`, `slide` and `turn` were refreshed
after the citation and prerequisite changes. All seven proof bodies
and target statements match their recorded runs. The Lean source,
public import and Lake pins are byte-identical to `0a22d3ed`.
There was no new Lean run. The graph and catalogue validators, anchor
check, three scoped Python tests and seven offline Chromium tests
passed. The two direct entries to the cuts open only its solution at
320 and 1024 pixels before requesting the optional theorem. The
updated catalogue row is `| top-loops | 36 | 7 | 7 | 0 | 36 | 1 |`.
The changes await a fresh independent reading.
