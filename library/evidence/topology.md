# Which pairs can you tell apart?

The HTML reading described in this note has been retired. It remains in git history.

M063 · Start with the intact challenge · [Cluster](../clusters/top-limits.json) · [Edition map](../sources/B.p079-082.squares.json)

## Scope and entry

B, Bradley, Bryson and Terilla, *Topology*, supplied 153-page copy beginning
at the preface. PDF and print 80–83 and 86. This is Archē’s original route.
The printed sequence goes from coproducts to pullbacks and then pushouts.
Our first trial isolates the extension problem before the pullback trial.
The source notes can be opened separately. Reach the original task at
`x.top.limits.squares` and the transfer at `x.top.limits.gluing`.
These are additions, with no printed exercise numbers.

Assume sets, functions, ordered pairs and equality on inputs. Both starts
bind composition and the names of the spaces. The shorter entry assumes
inverse images and continuity. The longer one offers a detour back to the
prediction. Neither assesses readiness. The first hint uses just direction
of composition. The next asks for an experiment on two points. Try both
trials without general topology. Then stop, or use the following background
for the general proof.

* For pairing, use the product and subspace tests quoted at the reverse
  implication. For descent, assume generated equivalence relations and
  the two open-set rules for disjoint unions and quotient spaces. Quotient
  descent requires agreement on every generating pair.
* The identity hint needs the inverse image of an open under an identity
  function. The transfer hints use representatives and compatible functions.
  The solution invokes the pushout test on both lamp choices. At no point
  need a reader remember a specific trial to define a symbol.
* [Composition](../atoms/cat-products/cat.products.arrows.yaml) supplies
  the elementary convention. Pair codes is
  an optional related route. Compare its two projection equations with
  the equations here, then return to the first prediction. Here a pair
  must also have equal images, and continuity is part of the task.
  The Set product and #246’s group probe have different ambient objects
  and hypotheses. The legacy group occurrences of “pullback” concern
  subgroup inverse images. No exact duplicate appeared in the local
  catalogue, crosswalk, pending ledgers or frozen graph. No frozen node
  supplies an active prerequisite.

## What to inspect

The [public import test](../../tests/topology.lean) checks declarations
from [Arche.TopologyTests](../../lean/Arche/Lessons/TopologyTests.lean).
X, Y, Z and W can inhabit different universes. A Top arrow is represented
by a function together with continuity. The square checks require both
diagram maps continuous and include both legs, equality and continuity
of both composites. For the subspace and quotient tests and the unique
maps the carrier depends only on functions f and g. Their continuity
is unnecessary there. No claim concerns arbitrary diagram shapes.

| Draft and step | Declaration and scope |
| --- | --- |
| [Lamp trial](../atoms/top-limits/top.limits.lamps.yaml) | `pointPreimage` splits into empty and whole by testing the sole point. `pointMap` and `pointInclusions` apply this to every target topology. `lampTopology` specialises to the discrete case. `lampExtension` assigns both values and compares by cases. `brokenLamp` keeps the inclusions and two requests continuous but rules out every continuous extension by the inverse image of {on}. |
| [Elementary record](../atoms/top-limits/top.limits.records.proof.yaml) | `Fog` is the indiscrete pair. `recordLegs` checks both projections for arbitrary source topology using the indiscrete and one-point targets. `brokenRecord` tests the unchanged reading with the open singleton of (0, ★). `elementaryRecord` constructs (a(w), ★) directly, applies `continuous_top` to the explicitly indiscrete candidate and checks both coordinates for uniqueness. The import rejects direct use of the later tests in this proof. |
| [Later comparison](../atoms/top-limits/top.limits.pullback.finest.witness.yaml) | Once the general tests are available, `recordTopology` identifies the subspace topology via coarseness. `pairRecord` specialises the general pairing theorem to arbitrary readings. `pullNotFinest` shows the false inclusion would preserve the record. |
| [Pullback](../atoms/top-limits/top.limits.pullback.yaml) and [test](../atoms/top-limits/top.limits.pullback.test.proof.yaml) | `Pull` is the subtype of matching pairs. `pullLegs` restricts both projections, `pullSquare` records equality pointwise. `pullTest` composes outwards, then quotes `continuous_prodMk` and `continuous_induced_rng` in the reverse implication. |
| [Pair](../atoms/top-limits/top.limits.pullback.factor.proof.yaml) and [compare](../atoms/top-limits/top.limits.pullback.coarsest.proof.yaml) | `pullLift` uses agreement at each input, the test and coordinate equality. `coarsest` applies that test to the identity from a competitor and uses `continuous_id_iff_le`. |
| [Pushout](../atoms/top-limits/top.limits.pushout.yaml) and [test](../atoms/top-limits/top.limits.pushout.test.proof.yaml) | `Seam` lists generating identifications on the tagged sum. `Push` is its `Quot`. `pushLegs` composes both inclusions with the quotient map. `pushSquare` uses `Quot.sound`. `pushTest` composes, then quotes `continuous_sum_dom` and `continuous_coinduced_dom`. |
| [Descend](../atoms/top-limits/top.limits.pushout.factor.proof.yaml) and [compare](../atoms/top-limits/top.limits.pushout.finest.proof.yaml) | `pushDesc` checks agreement, applies `Quot.lift`, tests the restrictions and compares representatives. `finest` applies the test to the identity into a competitor and uses `continuous_id_iff_le`. |
| [Gluing](../atoms/top-limits/x.top.limits.gluing.solution.yaml), [count](../atoms/top-limits/top.limits.gluing.points.proof.yaml) and [failure](../atoms/top-limits/top.limits.pushout.coarsest.witness.yaml) | `plug Z` is used on both sides. `transfer` checks continuity, every open set by `isOpen_coinduced` and `isOpen_sum_iff`, and unique extension of the first lamp. `threePoints` needs nonemptiness only to join the zeros, exhausts the representatives and distinguishes the named classes by the two lamps. `brokenTransfer` rules out any extension from the indiscrete rival. `pushNotCoarsest` excludes the proposed inclusion. |

All three obstructions use `cannotSeparate` with an open set containing
one output but missing another. Lean orders topologies by reverse inclusion
of opens, so ⊥ is discrete and ⊤ indiscrete. The public contracts name the
induced and coinduced topologies explicitly to prevent accidental comparison
of a candidate with itself. They also reject each of the four ill-typed
compositions individually. These checks cover no editorial judgement.

## Reproduce

Open the study page offline. Use the keyboard to
write a prediction, visit inverse images and return. Open each hint and
comparison in turn. Try the gluing challenge before opening its solution.
With scripts enabled, closed answers stay outside browser Find. Without
scripts the native disclosures work but Find can open them. Notes are local
to the open page. No study history or assessment is inferred.

From the root run

```sh
python3 tools/source.py B.p079-082.pullback
python3 tools/source.py top.limits.pushout.finest
python3 tools/work.py coverage --edition B --passage B.p083-086
python3 tools/work.py coverage --edition B --passage B.p079-082 --unit B.p079-082 --part B.p079-082.squares/gluing
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/topology.lean
```

The pinned v4.37.0-rc1 import reported only `propext`, `Classical.choice`
and `Quot.sound` for the printed declarations. These are formal proof checks.
There is no separate computational replay. Independent mathematical and
teaching readings of this revision and owner acceptance remain open.

On 25 Dec 2026 Opus 5.6 rewrote the statements and proofs of the pullback and
pushout tests and factorisations in full sentences and compared them with the
declarations `pullTest`, `pullLift`, `pushTest` and `pushDesc`. The Lean source
is unchanged. `tests/topology.lean` passed again, with the import of
`Arche.Lessons.TopologyTests` in place of the import of `Arche`, which was not
built that day.

## Source reconciliation and M097 handoff

The [map](../sources/B.p079-082.squares.json) preserves the edition digest,
vertical locators and local order. The square diagrams were checked on the
rendered pages. The disagreement and its repair are different records.
Consult the original only with an exact copy using
`python3 tools/source.py B.p079-082.pullback --copy "$PDF"`.
The teaching page works without that copy.

| Start and key | Reading and disposition |
| --- | --- |
| M063/B.p079-082/squares/universal | §4.3.2 p. 80 precedes the two squares. On p. 81 the subspace model and compatibility equation stand. The word “finest” fails the record trial. For u ending at P the two composites need πX and πY. |
| M063/B.p079-082/span/labels | The p. 82 display names the arrow to X by g and the one to Y by f. Keep the subsequent paragraph’s f to X and g to Y throughout the reconstruction. |
| M063/B.p083-086/pushout/universal | Backlink to the p. 82 span. On p. 83 retain the quotient and the compatibility equation. One isolated “pullback” conflicts with the pushout square. The coarsest proposal fails the gluing trial. Only iX and iY can precede a function out of Q in general. |
| M063/B.p083-086/general/squares | §4.4 p. 86 before Theorem 4.1 agrees with the corrected extrema on these shapes. We do not infer a misprint’s cause or claim a proof for all small diagrams. |

For **#268**, preserve these occurrence IDs, the two refuted-claim IDs
and the corrected proof IDs. Link the earlier attempt to the repaired
trials without exposing a solution on first entry. Recheck the attaching
square immediately after the disputed paragraph on p. 83. Its arrows
from the boundary go to X and the disc. Use the two arrows from those
pieces to the result to test maps out. The attaching construction itself
does not state the false extremum. Distinguish correction of a learner’s
route from correction of a later printed claim. Compare Definition 6.6
on PDF 122, printed 123, when specialising to pointed spaces with a
one-point overlap. Then inspect Definitions 6.11–12 on PDF 129, printed
130. The printed endpoints in the mapping path and fibration discussion
need their own check. No later application or pointed-space result is
certified in this slice. Coordinate with M065, M009 and M097.q01–q03.

## Remaining M063 work

All four passage surveys are open. Names below retain the original unit.
The public map is a partial contribution to the block where §4.3.3 begins.
Do not count its continuation a second time. Reconcile the quoted rules
with M060, including the §1.5 summary at PDF 34–35. The general continuity
tests for these four basic constructions are assumed in this lesson.

| Original unit | Next bounded demand, prefixed with M063 and the unit |
| --- | --- |
| B.p075-078 | `cone/components` · reconstruct maps of diagrams and both cone directions, including the indexing diagrams. Carry the uniqueness discussion onto p. 79. |
| B.p079-082 | `unique/triangles` · prove uniqueness up to unique structure-preserving isomorphism. Account for the remaining empty and discrete diagrams, fibre example and union square. |
| B.p083-086 | `attachment/legs` · coordinate the return above. Reconcile the inverse and direct limits, finite support wording on p. 84, equaliser examples and Theorem 4.1 continuing on 87. |
| B.p087-089 | `hom/preservation` · finish the theorem backlink, table, Definition 4.5 and Example 4.2. Preserve each problem and its diagram independently. |

All eight starts remain open, B.x4.1–5 on p. 88 and B.x4.6–8 on p. 89.
Next independent task **M063/B.x4.4/epi/pushout** asks for both directions
of the epimorphism criterion by the displayed square in an arbitrary
category. It needs no topology. Other demands are B.x4.1 embeddings as
limits, B.x4.2 the infinite sphere, B.x4.3 both diagram constructions and
conclusions including the wording “closed”, B.x4.5 preservation by a product
functor, B.x4.6 both poset cases, B.x4.7 the blank cells and B.x4.8 both
implications, the naturality diagram and the representing object.
