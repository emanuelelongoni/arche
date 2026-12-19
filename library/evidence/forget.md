# Can you swap the labels?

[M024 · #187](https://github.com/emanuelelongoni/arche/issues/187)
· [Study](../study/forget.html)
· [Cluster](../clusters/cat-forget.json)
· [Draft atoms](../atoms/cat-forget/)
· [Lean](../../lean/Arche/Lessons/Category/Forget.lean)
· [Import test](../../tests/forget.lean)

Opening key `M024/S.p270-273/forget/groups`. This guide contains answers.

## Four entrances

1. [Try the switch](../study/forget.html). Assume group notation or use
   the two-entry multiplication rule supplied. First read the same table
   twice. Then take the two inputs to be idle instructions. Keep the
   endpoints fixed for the uniqueness test. A known action permits skipping
   the controller explanation. Only the optional loop note requires the
   action-as-functor convention.
2. [Take a return ticket](../study/forget.html#inverse). Start with an
   arbitrary group homomorphism. The first hint invokes the unique
   preimage, the second the product law for the outward map. The two
   equations in Set already suffice for the reflection argument. This
   task can be done without seeing a failed lift.
3. [Trace the marks](../study/forget.html#marks). The diagram includes
   three identities, two successive resets and one direct reset. Each
   diagram has its paths in text. The first hint uses just a singleton
   probe. The second offers the identity equation, proved by cancellation
   in the solution. Postcomposition explains why carrying the starting
   light is functorial. The four comma hom-sets refer to these two objects
   only. The size convention enters after the calculation.
4. [Translate clocks](../study/forget.html#clock). Read a function on
   arbitrary groups and then specialise to a lamp started one tick ahead.
   The first hint links an optional route for products. The second chooses
   an input in the **target**. The update functions need no algebraic
   properties. The last question requires excluding every possible group
   arrow, even if a particular proposed translation has already failed.
   A reader who tried the switch has seen part of this test before.

The original tab holds editable notes until reload. Follow any of the
three detours in a separate tab and use the resume link on return.
Hints and answers use native disclosures. With scripts enabled the
closed answers are also outside browser Find. Keep alternate solutions
for comparison. The reading supplies no automatic grading or durable
attempt history.

## Reuse and scope

The catalogue, migration crosswalk, pending ledgers and local topic
branches were checked against the mathematics integration line. No
pending name matched this cluster. No inherited status or pin changes.

* [M003](../atoms/actions/grp.actions.two-point-action.yaml) supplies
  exactly the left action of parity on itself. Its
  [translation](../atoms/actions/grp.actions.action-as-functor.proof-read-arrows.yaml)
  starts with an action. Smith F13 starts from a functor. The optional
  note locates the press in that picture, without claiming the converse.
  The old [C₄ witness](../atoms/homomorphisms/grp.homs.false-bijection-is-isomorphism.witness.yaml)
  even fixes the identity. Our table deliberately moves it.
* [M013](../atoms/cat-arrows/cat.arrows.reversible.proof.yaml) supplies
  the preimage and insertion argument. We use its forward calculation
  only, applying it also to an inverse already supplied in Set. Compare
  [the group proof](../atoms/homomorphisms/grp.homs.inverse-of-isomorphism.proof-pull-back-through-f.yaml),
  which compares images using injectivity and has a second part on
  embeddings. We do not change that result. The
  [identity clause](../atoms/homomorphisms/grp.homs.hom-preserves-structure.yaml)
  is separated here so that powers are unnecessary.
* [M014](../atoms/cat-size/cat.size.functor.yaml) includes a convention
  about Cat. The short definition here takes only the functor laws,
  so this question does not require the earlier size argument. The
  [group size proof](../atoms/cat-size/cat.size.groups.proof.yaml) uses
  levels zero and one and goes on to rule out small copies. Here we
  assign universe levels at arbitrary u.
* [M023](../atoms/cat-recursion/cat.recursion.sequence.yaml) supplies
  the Set reading of a start and a step. Keep its two equations, add
  a group law on states and impose the product test on the translation.
  The return needs neither initiality nor an exponential. Its
  [interlude](../atoms/cat-recursion/cat.recursion.interlude.yaml) asks
  what survives a translation. This example tests arrows, with no
  conclusion about preservation of a natural numbers object.

## Follow the proofs

Lean writes f ≫ g for g ∘ f. Names below are in
[Arche.Forget](../../lean/Arche/Lessons/Category/Forget.lean).
Set means the category of types in Type u with its function arrows.
Grp means GrpCat at u. The arrow types at fixed ends and the structured
arrow homs are checked in Type u. The object types are at u + 1.
The singleton in the marks is PUnit at the carrier level. This models
a universe convention and leaves Smith’s pure-set question open.

| Draft and step | Declaration and scope |
| --- | --- |
| [Functor laws](../atoms/cat-forget/cat.forget.laws.proof.yaml) and [faithfulness](../atoms/cat-forget/cat.forget.faithful.proof.yaml) | `tables` and `read` fix both groups. `laws` reads identity and successive values. `faithful` evaluates equal function arrows and uses extensionality at those fixed ends. |
| [Switch](../atoms/cat-forget/cat.forget.switch.solution.yaml) and [witness](../atoms/cat-forget/cat.forget.full.witness.yaml) | [TwoPointAction.toggle](../../lean/Arche/Lessons/Actions/TwoPointAction.lean) checks both states, the press and the action laws. `S` uses ULift to carry these labels into the requested universe. `swap` reads the press permutation downstairs. `switch` checks both values, both round trips and the two products at ee. `missing` contradicts surjectivity exactly there. |
| [Identity](../atoms/cat-forget/cat.forget.unit.proof.yaml) | `idle` assumes only preservation of products by a function on groups. Apply that law at the identity twice, then cancel on the left. |
| [Ticket](../atoms/cat-forget/cat.forget.ticket.solution.yaml) and [reflection](../atoms/cat-forget/cat.forget.conservative.proof.yaml) | `ticket` chooses preimages by surjectivity and forces the other equation by injectivity. `conservative` instead obtains both equations from the given Set isomorphism. Both enter `liftBack`, which uses [RoundTrips.inverseRule](../../lean/Arche/Lessons/Category/RoundTrips.lean) to insert, combine and remove, then `idle` for the identity. It returns the very same function as a Grp arrow and checks both equations. |
| [Paths](../atoms/cat-forget/cat.forget.paths.proof.yaml) and [hom-functor](../atoms/cat-forget/cat.forget.post.proof.yaml) | `reset` checks the product. `diagram` is a functor on Fin 3 built from two arrows. `paths` computes all three forward arrows and both Set paths for every input. `post` reads the identity and composite for the covariant hom from any X by applying Mathlib’s coyoneda at the opposite of X. |
| [Marks](../atoms/cat-forget/cat.forget.marked.proof.yaml), [table](../atoms/cat-forget/cat.forget.routes.proof.yaml) and [solution](../atoms/cat-forget/cat.forget.marks.solution.yaml) | `point` uses StructuredArrow, the comma construction with fixed source. `marks` exhausts functions out of the singleton. `send` includes the triangle. `marked` checks postcomposition, both identity projections and the direct composite. `choices` tests the identity and remaining entry. `carries` evaluates a comma square at ★. `routes` rules out E → P, distinguishes the objects, gives uniqueness in the two P cells and shows the remaining two arrows are distinct and exhaustive. |
| [Transport](../atoms/cat-forget/cat.forget.transport.proof.yaml) and [practice](../atoms/cat-forget/cat.forget.clock.solution.yaml) | `clock` uses `ticket`, returns the start and substitutes the preimage into the tick equation. `phase` uses the swap on both clocks and excludes all product-preserving translations by `idle`. |

## Source and relay

Peter Smith, *Introducing Category Theory*, third edition 3.4a, physical
PDF 254–300, printed 236–282. Each linked map identifies its printed
occurrences by fingerprint, physical and printed interval, local label
and height in points from the top of the opening page. All four exercises
are Archē contributions. All twelve allocation units remain open under
[#187](https://github.com/emanuelelongoni/arche/issues/187) for the
rest of their surveys. Read each remaining key below with prefix `M024/`.

| Allocation and printed pages | Present scope and next demands |
| --- | --- |
| [S.p254-257](../sources/S.p254-257.underlying.json) · 236–239 | Definition 105 and F1 motivate U. Retain the opening analogy, notation, Mon itself, F2–F8, slice and colour examples. `S.p254-257/slice/colours` asks what data dropping a label loses. |
| [S.p258-261](../sources/S.p258-261.action.json) · 240–243 | F13 locates M003. F11 for groups is drafted in the [one-object map](../sources/S.p060-063.one-object.json) for #349. Retain F9–F16, including the general recovery from one-object functors, product and exponential choices and the transition on 262. `S.p258-261/product/paired` is the F15 prompt and answer. |
| S.p262-265 · 244–247 | Resume F16. Retain F17, list action and free monoids, Definition 106, powersets and inverse images, Theorems 129–131 and their notation. `S.p262-265/variance/preimage` checks the composition order. |
| [S.p266-269](../sources/S.p266-269.reflection.json) · 248–251 | Definitions 107–108. Retain Theorem 132 and mixed compositions, the image problem, diagrams, one-sided inverses, requested proofs and the pullback argument in Theorems 133–136. `S.p266-269/image/composites` starts with newly composable arrows. |
| [S.p270-273](../sources/S.p270-273.tests.json) · 252–255 | Definition 109, Mon example and paragraph after Theorem 139 locate the questions. Keep the two-copy caveat, Definition 110, all eight examples including Mon itself, Theorems 137–141 and the topology application through 274. `S.p270-273/collapse/empty` tests the missing function at a singleton and the empty set. |
| [S.p274-277](../sources/S.p274-277.diagram.json) · 256–259 | Definition 112. Resume the topological argument and its evaluation, then Definition 111, concretisability, diagrams and Definition 113 through 278. `S.p274-277/concrete/choice` asks what information the specified functor adds. |
| S.p278-281 · 260–263 | Finish cones. Keep Definitions 114–117 and Theorems 142–146, including Mon, initial objects, small limits and the comparison through 282. `S.p278-281/limits/monoids` starts with terminal, binary product and equaliser. |
| [S.p282-285](../sources/S.p282-285.repair.json) · 264–267 | Both versions of Definition 119 and the identity concern. Keep the preceding comparison, reflection of limits, Theorems 147–148, Top and the general comma construction. `S.p282-285/comma/paste` pastes two general squares and checks the category laws. |
| [S.p286-289](../sources/S.p286-289.points.json) · 268–271 | The fixed-left case of §30.2(c). Preserve the arrow, slice, coslice and fixed-right cases, exact comparison of decorations, terminology and Theorem 149. `S.p286-289/free/initial` needs the word extension and uniqueness proof. |
| [S.p290-293](../sources/S.p290-293.level.json) · 272–275 | Definition 120* and the representation question. Retain the two category accounts, Definition 120, examples, foundations and attributions. `S.p290-293/size/index` compares indexing with literal membership, continuing on 294. |
| [S.p294-297](../sources/S.p294-297.post.json) · 276–279 | Definition 121 and Theorem 150 in Set. Theorem 150 for any locally small category is matched with [`cat.yoneda.hom`](../atoms/cat-yoneda/cat.yoneda.hom.yaml) in the [source matches](source-matches.md). Theorems 151 and 151* are drafted in [`cat.yoneda.contravariant`](../atoms/cat-yoneda/cat.yoneda.contravariant.yaml) (#359), which also answers the question about arrow direction. Finish §31.2 and preserve §31.3 and the blank notation. Theorem 130 for an arbitrary contravariant functor (PDF 264–265) remains. |
| S.p298-300 · 280–282 | Keep points of view, Theorem 152 with the elementwise mediator and uniqueness, the colimit obstruction and the requested proof of Theorem 153. `S.p298-300/dual/opposite` checks the shape category carefully before the transition to M025. |

The next independent slice is `M024/S.p258-261/product/paired`.
Keep the challenge intact before using projections. Specify the choices
of products, check identity and composition in both coordinates, and
compare Smith’s route with the fixed-factor examples. Recheck claims
before assignment.

## Reproduce

Use the [study setup](../study/README.md) with Playwright and Chromium.
No PDF or server is needed to read the lesson.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/forget.test.cjs
python3 tools/source.py cat.forget.full.witness
python3 tools/source.py S.p282-285.repair
python3 tools/work.py coverage --edition S --passage S.p270-273 --unit S.p270-273
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/forget.lean
```

All atoms are drafts. Independent mathematical and teaching readings,
integration and owner acceptance remain open.

## Writer checks

The proof inputs at `0a8ea296`, including integration through
`5472358c`, passed the pinned Lean 4.37.0-rc1 build of Arche and
both TauCeti targets using a private clone of the Lake cache. All
617 declarations generated by `validate_atoms.py --lean-checks`
resolved from the aggregate. The typed importer passed separately.
The six coverage companions index the nine proof imports at this
revision. The solutions, the witness and the optional loop reading
are mapped separately above.

Of sixteen axiom reports, `idle` uses only propext. The reports for
`laws`, `faithful`, `liftBack` and `conservative` use propext and
Quot.sound. The rest add Classical.choice. In particular choosing
preimages in `ticket` is separate from using the equations already
supplied in `conservative`. In a disposable copy of the importer,
claiming fullness and exchanging E and P in the empty hom-set test
each gave a type mismatch. The finite computations are Lean arguments.
No separate computer algebra replay was used.

All nine maps matched the supplied digest, with seventeen printed
positions checked at the start of their respective text blocks.
The offline Chromium checks at 320 pixels cover the two switch
histories, direct task entries, both square paths, all four table
entries, keyboard access to evidence, typed notes across detours
and native solutions with scripts disabled. The prerequisite paths
of all four problems were traced separately. None requires the
older action functor, the size proof, an iterator or a solution.
The clock’s first hint offers a detour to the ticket. Following it
is optional.

## Prerequisite repair

At `1dca9b4a`, after integrating `edeecaea`, the local arrow tests use
[the injectivity and surjectivity definitions](../atoms/cat-cancel/cat.cancel.functions.yaml).
The ticket, its first hint and solution, the clock task and the transport
statement use [the bijection definition](../atoms/cat-quotients/cat.quotients.bijection.yaml).
The earlier group terminology named bijectivity without defining it.
The new links reach only elementary definitions along these two paths.

The transport fingerprint changed because its statement record includes
the prerequisites. The text of the claim, proof record, Lean module,
import test and dependency pins match the check at `0a8ea296`.
The refreshed transport entry carries that import result forward.
There was no new Lean run for this prerequisite repair.
