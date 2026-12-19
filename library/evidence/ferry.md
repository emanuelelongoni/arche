# Which trains meet the ferry?

[M021 · #184](https://github.com/emanuelelongoni/arche/issues/184)
· [Reading and practice](../study/ferry.html)
· [Cluster](../clusters/cat-pullback.json)
· [Draft atoms](../atoms/cat-pullback/)
· [Proofs](../../lean/Arche/Lessons/Category/Ferry.lean)
· [Public import](../../tests/ferry.lean)

Opening key `M021/S.p206-209/pullback/product-equaliser`.
This guide contains solutions.

## The reading and its limits

An arrival and a sailing have two names but only one slot between
them. The first question asks whether the guard can erase one name.
After changing the timetable, a different concern appears. Can a
list of length zero be exactly what a universal property asks for?

* Start with no history at the table. The first two hints use only
  those three rows. At [the tour](../study/ferry.html#tour), the
  picks are functions. The text defines a function, gives the meaning
  of composition and introduces ordered pairs. The first tour hint
  supplies the [product and pair equality](../atoms/cat-pullback/cat.pullback.pair.yaml).
  The second offers the [matching rows](../study/forks.html#maps)
  in a new tab. Returning to the original tab keeps the attempt.
* [Begin with arrows](../study/ferry.html#corner) to skip the timetable.
  Read composition right to left. The short route assumes both universal
  tests. The guided one gives each test in full and offers the
  [pairing experiment](../study/pair-codes.html). The first square hint
  needs just the types. The second uses product uniqueness. The square
  is described both in words and by its four arrows and equation.
* [Try groups](../study/ferry.html#groups) with the group laws, a
  subgroup test, componentwise operations and homomorphisms. Identity
  preservation drives the first hint. The second uses the product rule.
  The kernel step uses kernel closure and the restricted multiplication.
  These are quoted capabilities, with no power or image computation in
  the argument. Open [the product question](../study/one-probe.html)
  separately. It concerns all pairs of homomorphisms. Here we retain
  only compatible pairs. The optional contrast in [the return](../study/ferry.html#return)
  has a [separate solution](../atoms/cat-pullback/cat.pullback.contrast.solution.yaml)
  using identity preservation. The booking question, its hints and
  [its solution](../atoms/cat-pullback/cat.pullback.return.solution.yaml)
  use functions alone.
* Answers compare reasoning. Notes stay in the tab until reload. No
  grading, persistence across reloads or credit is inferred. Native
  disclosures work without script. Browser Find can then expose closed
  answers. The shared reader script keeps these out of search until opened.

## Which argument is checked?

All short names below are in `Arche.Ferry`. In Lean `a ≫ f` means
first a and then f. The group expression `f.comp a` follows a by f.
The abstract statements use independent universes for objects and
arrows. The concrete tests range over all sets or groups in any one
fixed universe. There is no finite or commutative restriction.

| Reading | Lean route and hypotheses |
| --- | --- |
| [Timetable](../atoms/cat-pullback/cat.pullback.list.solution.yaml) and [collision](../atoms/cat-pullback/cat.pullback.slot.witness.yaml) | `arrival` and `atTime` encode rows and the singleton mark ★ as `PUnit.unit`. `timetable` checks each train at noon, rejects Ash and uses `noTrain` after excluding dusk on each input. `lostTrain` supplies two valid tickets and disproves injectivity on precisely that subtype. `listAnswer` joins these to the general criterion. |
| [Set construction](../atoms/cat-pullback/cat.pullback.agreement.yaml) and [booking](../atoms/cat-pullback/cat.pullback.book.proof.yaml) | `Tickets` stores a pair and its agreement. `agreement` instantiates [M019](forks.md) `Arche.Forks.equaliser` on the two lookups. `book` takes the agreement equation, pairs the picks, checks both projections and uses equality of both entries at every input. |
| [Empty list](../atoms/cat-pullback/cat.pullback.empty.proof.yaml), [fibre](../atoms/cat-pullback/cat.pullback.fibre.proof.yaml) and [empty stages](../atoms/cat-pullback/cat.pullback.stages.proof.yaml) | `noSlot` takes witnesses of a common output to a pair, and a pair to witnesses. `noTrain` uses that criterion with the singleton. `emptyTour` books a compatible tour to exclude any stage, then supplies both empty functions for the converse. `tourAnswer` includes uniqueness for the empty tour. |
| [Cancellation](../atoms/cat-pullback/cat.pullback.cancel.proof.yaml) | `Equalises` states the fork and its unique factorisation through e. `cancel` precomposes with j to give a fork, then compares its two factors. This proves just the monicity clause of Theorem 69. |
| [Construction](../atoms/cat-pullback/cat.pullback.square.proof.yaml) | `everyCorner` picks the product and equalises the two composites. `square` checks both legs commute, pairs via [M017](pair-codes.md) `Arche.PairCodes.Binary`, obtains `fork` by cone compatibility, uses `lift`, checks `va`, `vb` and the diagonal, applies product uniqueness at `forced`, then calls `cancel`. The global conclusion only requires the projections. It supplies the diagonal equation for an arbitrary rival before invoking the local uniqueness result. |
| [Groups](../atoms/cat-pullback/cat.pullback.group.proof.yaml) | `matching` checks identity, multiplication in order and inverse. `permanent` gives the identity pair. `left` and `right` compose the subgroup inclusion with the two coordinate homomorphisms. `groupSquare` checks commutation, membership at each input, multiplication of the paired values, both projections and extensional uniqueness. |
| [Singleton](../atoms/cat-pullback/cat.pullback.kernel.proof.yaml) and [return](../atoms/cat-pullback/cat.pullback.return.solution.yaml) | `kernelSquare` uses a group with at most one element, hence its identity alone. It forces the value of g, proves both paths land there, restricts a to the kernel and uses the singleton target and inclusion for the two equations and uniqueness. `groupAnswer` keeps both group cases. `backAtDusk` contrasts the group witness with the empty list and proves both the exact stage test and the booking promise tomorrow. |

The argument in groups checks the matching subgroup and the pullback
directly. A general theory of equalisers in groups and its relationship
with the kernel as an equaliser remain with M019 and M084. The existing
[product theorem](../atoms/products/grp.products.product-universal-property.yaml)
does not impose a common output. [Topology](../atoms/top-limits/top.limits.pullback.factor.yaml)
asks for a continuous lift. No continuity or group gate applies to the
Set problem. No pending historical citation matched the new targets.

## Source and relay

Use Peter Smith, *Introducing Category Theory*, third edition 3.4a.
The six maps record the digest, section, label, inclusive physical
and printed intervals and heading positions. Physical numbers below
are followed by printed numbers in brackets. Keep Smith’s route
from the cone to examples and then the existence proof available
alongside the question-first order in the preview.

* [M019, 154–155 (136–137)](../sources/S.p153-156.rows.json).
  Definitions 66–67 each have one location pointing to both the
  [general test](../atoms/cat-pullback/cat.pullback.equaliser.yaml) and its
  [Set instance](../atoms/cat-forks/cat.forks.fork.yaml). The other structured
  examples are in [`cat-equaliser-examples`](../clusters/cat-equaliser-examples.json).
  [159–160 (141–142)](../sources/S.p157-160.cancel.json)
  supplies monicity. The epic clause is in
  [an epic equaliser is an isomorphism](../atoms/cat-equalisers/cat.equalisers.epic.yaml),
  and a [problem](../atoms/cat-equalisers/x.cat.equalisers.parallel.yaml)
  sets both parts as (c) and (d) (#502).
* [S.p182-185](../sources/S.p182-185.cones.json) · Definitions 78–79
  on 183–184 (165–166) supply the cone and limit tests. Definition 19*
  is in [`cat.limits.diagram`](../atoms/cat-limits/cat.limits.diagram.yaml) and the
  empty, discrete and parallel examples in
  [`cat.limits.familiar`](../atoms/cat-limits/cat.limits.familiar.yaml). Theorem
  84 begins on 185 and continues into the next block.
* **S.p186-189** · Both proofs of Theorem 84, Definitions 80–81, the
  questions (a)–(e) of §20.4, Theorems 85–87 and Definition 82 are covered by
  the atoms of [smith-limits.md](smith-limits.md).
* [S.p190-193](../sources/S.p190-193.corner.json) · 192–193 (174–175)
  supply the corner, diagonal and Definition 85. Keep the [M076 map](../sources/S.p190-193.cocone.json)
  of Definitions 83–84 distinct. The completion of 87, the
  category of cocones and the examples are covered by the atoms of
  [smith-limits.md](smith-limits.md).
  Theorem 88 with its precise compatibility conditions, and the warning
  about the notation, are now [drafted](smith-pullbacks.md) (#511).
* [S.p194-197](../sources/S.p194-197.tickets.json) · 194 (176) supplies
  the Set square. The factorisation proof here fills in the check.
  195–196 (177–178) give the kernel with the singleton on the other
  side. The general group argument, timetable and empty cases are
  Archē’s. The place
  `M021/S.p194-197/intersection/diagonal` starts on 194 at the two inclusions. That the diagonal of a pullback of
  two monics is their meet is drafted for any category in
  [`cat.receipts.meet`](../atoms/cat-receipts/cat.receipts.meet.yaml) (#363). The
  identification in Set, with disjoint subsets, and both inverse-image
  cases are in
  [`cat.pullback-laws.sets`](../atoms/cat-pullback-laws/cat.pullback-laws.sets.yaml)
  (#511). Theorems 89–91 are [drafted](smith-pullbacks.md) too (#513).
* **S.p198-201** · `M021/S.p198-201/pasting/two-squares`. Both parts of
  92, with the exact assumptions of the part that the book omits, and the
  challenges 93–97 are now [drafted](smith-pullbacks.md) (#511, #512).
* **S.p202-205** · `M021/S.p202-205/pushouts/glue`. The end of 97,
  Definition 86, the union, the tagged quotient, the group remark and the
  image claim on 205 are now [drafted](smith-pullbacks.md) (#511, #517).
  The final use of “pullback” is a slip for the displayed pushout.
* [S.p206-209](../sources/S.p206-209.square.json) · Theorem 98 on
  206 (188) and again with proof on 208–209 (190–191) has one target.
  The closing suggestion about the product of all three objects is
  [drafted](../atoms/cat-complete/cat.complete.corner-of-three.yaml), with
  the condition that the extra coordinate needs. So are Definition 87 and
  Theorems 99, 101 and 102 ([guide](smith-complete.md), #514, #515). The
  introductory remark on exponentials and subobjects is in
  [`cat.limits.common-ground`](../atoms/cat-limits/cat.limits.common-ground.yaml).
* **S.p210-213** · Theorems 99, 99* and 101, with each arrow occurrence,
  the empty diagram and uniqueness, are now [drafted](smith-complete.md)
  (#514). Theorem 100 with the diagonal construction is
  [drafted](../atoms/cat-pullback-laws/cat.pullback-laws.equalisers.yaml)
  (#513).
* **S.p214-215** · Definitions 88–90, Theorems 103–106, the duals and the
  final example of a partial order are now [drafted](smith-complete.md)
  (#514, #515, #516).

The claims, examples and reader questions of these pages that the
[index of Chapters 1 to 26](../index/S/README.md) lists are held by atoms
since issue #466. The surveys under #184 of diagrams, notes and practice are not
recorded as done.

## Reproduce

Open [the study page](../study/ferry.html) directly. From the repository
root with Python dependencies, Node, Playwright and its Chromium installed,
run the following. For private resolution add `--copy "$PDF"` to a
source query using the matching edition.

```sh
node --test tests/ferry.test.cjs
python3 tools/source.py cat.pullback.cancel.proof
python3 tools/source.py S.p194-197.tickets
python3 tools/source.py cat.pullback.square.proof
python3 tools/work.py coverage --edition S --passage S.p194-197 --unit S.p194-197
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/ferry.lean
```

Writer checks at `01642d01` used Lean 4.37.0-rc1, the pinned dependencies
from a private cache copy and the project import. The aggregate and
the import passed. All eighteen printed axiom reports used at most
`propext` and `Quot.sound`. The abstract construction and cancellation
used neither. The coverage records track eight proof imports. The
additional witness, construction and solution declarations are checked
in the same module. The timetable uses exhaustive Lean cases. There
is no separate finite replay. Integration after the subsequent unrelated
merge needs its own build. Independent mathematical, source and teaching
review of the proposed revision and owner acceptance remain open.

The writer also checked the fifteen printed positions against the
matching edition. After merging `afd1b907` the validators and anchor
check passed, as did 243 Python tests. The seven offline Chromium checks
cover keyboard operation at 320 pixels, hints, evidence, two detours and
return to the same attempt. After refining the locators and wording,
the three focused Python tests and all seven browser checks passed again.
The only record without a non-empty prerequisite list is the timetable
itself, which supplies the entire initial context.


## Response to the independent reading of `d320bb39`

The initial rule now makes matching slots necessary and sufficient.
The [collision](../atoms/cat-pullback/cat.pullback.slot.witness.yaml)
uses the equal-output test. The subgroup construction invokes
[criterion 2 implying 1](../atoms/foundations/grp.foundations.subgroup-tests.yaml).
The new elementary pair definition covers both forming and comparing
pairs without the categorical product prerequisite. The Set return
and optional group comparison use separate parts of `backAtDusk`.
Definitions 66 and 67 now have one occurrence each in the existing
M019 map. The Set and general formulations retain separate atom IDs.

The `book` and `noSlot` coverage digests were refreshed for the changed
prerequisite records. Both proof bodies, the Lean module, public import
and pins are unchanged from the recorded run. No new Lean run is
claimed for the editorial repair. A fresh independent reading remains
open.

Repair checks passed for the catalogue and graph validators, anchor check,
eight targeted Python tests and fifteen offline browser scenarios across
M019 and M021. Both definition IDs resolve to the original two locations
in the matching copy. Traversing the stated prerequisites and hints of
the dusk problem and its solution reached no group atom.
