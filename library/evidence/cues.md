# Did the light change?

[M022 · #185](https://github.com/emanuelelongoni/arche/issues/185)
· [Study](../study/cues.html) · [Cluster](../clusters/cat-cues.json)
· [Draft atoms](../atoms/cat-cues/)
· [Lean](../../lean/Arche/Lessons/Category/Cues.lean)
· [Public import](../../tests/cues.lean)

Opening key `M022/S.p224-227/classifier/set-pullback`.
This guide contains solutions.

## Ways in

Start at the buttons. The two wiring hints assume only the table and
the meaning of a cue. One exchange changes the source and another
changes the arrow with its source fixed. Ask for the lamp before asking
for a bijection. The stronger requirement in the
[printer](../study/cues.html#test) comes from an extra yes on an
otherwise convincing printout. Both hints there ask for a single
lookup. This part takes only the lamp names from the opening data and
reintroduces them on entry.

[Start with arrows](../study/cues.html#square) requires no encounter
with buttons. The short route uses [pullbacks](../atoms/cat-pullback/cat.pullback.corner.yaml).
The guided route supplies the test, the notation for composition,
and the text equivalent of the diagram. Hint 1 uses the universal
property on one request. Hint 2 needs both injection tests.
The [programme](../study/cues.html#programme) gives its own stage and
pair convention. The first hint requires only pairs. The second uses
the square test and membership. For a cue with no entry the student
must still return a value. The solution compares all three wirings
with the same subset. Each assignment has its own note and keeps the
solution closed until requested. No attempt is graded. Notes last
until reload. Without scripts, native disclosures still work but
browser Find can expose a closed answer.

* M021’s [ferry](../study/ferry.html#tour) constructs the set of
  matching pairs for two arbitrary functions. We ask when a **given**
  injection can be the left leg. The new proof uses the universal
  test itself. It has no group or equaliser prerequisite.
* M048’s [quotient question](../study/set-quotients.html#comparison)
  compares maps out of a source by translating outputs. Here the
  triangle translates inputs over a common target. Reuse
  [composition](../atoms/cat-quotients/cat.quotients.triangle.yaml),
  images and bijections. Neither projection theorem is required.
* M059’s [survey](../study/sierpinski.html#file) uses an open singleton.
  Its [test](../atoms/top-sierpinski/top.sierpinski.test.yaml) concerns
  continuity. Only the underlying two-valued writing rule is reused.
  Its Lean `readWrite` takes no topology. No topology prerequisite
  enters the present result. The detours open separately. Close the
  other tab and return to the same notes.

The earlier [monic criterion](../atoms/cat-cancel/cat.cancel.injective.proof.yaml)
justifies using injections in Set. No matching unresolved citation
or archived proof target was found. All new IDs begin `cat.cues.`.

## Proof guide

All short names are in `Arche.Cues`. We use functions, classical
membership and extensionality, with sets in a fixed universe and the
right column of the square in a possibly different universe.
`Pulls` quantifies over the top arrow, commutation, every matching
request, and a unique lift satisfying both equations.

| Reading | Checked argument |
| --- | --- |
| [Wiring](../atoms/cat-cues/cat.cues.wiring.solution.yaml) | `wiring` takes false and true for buttons 1 and 2, and a separate type for the symbols. It checks injectivity and both triangles by cases. The round trips follow by `inverses`. It distinguishes the parallel wirings at false, checks the exchange both ways and computes all three ranges. Equality of arrows of unlike types is never asserted. |
| [Printer](../atoms/cat-cues/cat.cues.stamp.witness.yaml) and [answer](../atoms/cat-cues/cat.cues.printer.solution.yaml) | `collapse` checks two subtype inclusions. `miss` rules out the East translation. `forced` fixes the sole row. Both constant paths commute. `stuck` blocks the East request even on one input, ruling out every proposed row. |
| [Test](../atoms/cat-cues/cat.cues.square.proof.yaml) | `square` uses commutation and a singleton lift. Conversely `entry` and `request` select preimages. The first defines q, the second defines w, called u in the reading. Cancel j in `second` and s on any rival. Lean uses choice to select values, even when forced. |
| [Classifier](../atoms/cat-cues/cat.cues.classifier.proof.yaml) | `marked` uses `Arche.Sierpinski.readWrite` with true for yes. In `classifier` the right map is injective by the singleton law. `accepted` computes its range. Apply `square` both ways and `sameBits` by cases to force the row. |
| [Row comparison](../atoms/cat-cues/cat.cues.same.proof.yaml) and [inverse laws](../atoms/cat-cues/cat.cues.inverses.proof.yaml) | `sameRow` passes from rows to images and chooses a preimage each way. The reverse uses the triangles as membership witnesses. The two injectivity hypotheses are present but unused in this proof. `inverses` uses both injections to cancel the round trips, then the left and right inverse criteria for injectivity and surjectivity. `squareAnswer` assembles the [whole task](../atoms/cat-cues/cat.cues.question.solution.yaml). |
| [Membership](../atoms/cat-cues/cat.cues.dictionary.proof.yaml) and [power](../atoms/cat-cues/cat.cues.power.proof.yaml) | `dictionary` checks injectivity by subtype equality and both membership directions. `power` applies `square` with `relabel` to `programme`, then forces the sets at every cue by extensionality. The commuting equation specifies the relabelled pair at every entry. |
| [Return](../atoms/cat-cues/cat.cues.show.solution.yaml) | `showAnswer` uses `Subtype.range_val` and checks every cue and lamp. Apply `power` to the inclusion. East excludes Dawn and Blackout, leaving Noon alone. `bits` uses `marked` on all three ranges in West, East, Centre order. The public import applies `classifier` to all three actual injections. |

## Source and relay

Use Peter Smith, *Introducing Category Theory*, third edition 3.4a.
Physical pages are followed by printed numbers in brackets. Read
the subobject, classifier and power maps in order for the source
route. The pointwise proof here is an Archē argument. In particular
it does not replace Smith’s equaliser motivation or his categorical
proof by transport of a square.

* [216–219 (198–201)](../sources/S.p216-219.triangles.json).
  Use Definitions 91–92 and the inverse direction of Theorem 107(3)
  in Set. Keep `M022/S.p216-219/order/factorisation` for the
  opening two questions and the argument against a preferred inclusion.
  The image comparison, examples, the mediator’s monicity and uniqueness,
  both relation laws and the full categorical biconditional are covered
  since #518 by the atoms of [smith-subobjects.md](smith-subobjects.md).
* **220–223 (202–205)**. `M022/S.p220-223/images/least` keeps
  Theorem 108 (2). Part (1), Definition 93 and its comparison question,
  the size discussion, Theorem 109 and the Grp, Vect and Top comparisons
  are covered since #518 and #519 by the atoms of
  [smith-subobjects.md](smith-subobjects.md).
  Preserve the alternate conventions for subobjects. Definition 94 and
  Theorem 111 are drafted in [the pullback as a meet](../atoms/cat-receipts/cat.receipts.meet.yaml),
  and Theorem 110 in [the meet of classes](../atoms/cat-receipts/cat.receipts.meet-classes.yaml)
  (#363, [map](../sources/S.p220-223.meet.json)). Smith’s route to 110
  through the uniqueness of pullbacks remains.
* [224–227 (206–209)](../sources/S.p224-227.classifier.json).
  The row rule, Definition 95 and only the first assertion of 112
  are used in Set. **Next independent slice**
  `M022/S.p224-227/extra-yes/strict-superset` starts with the
  question on 226 below the square. For any strict superset, exhibit
  the offending point, prove commutation and show why the pullback
  fails, then handle equality. Our singleton printer changes the mark
  set. Retain Smith’s actual two-valued task. Also keep all three
  categorical arguments of 112, the class convention and Definition 96.
  §24.1’s fork argument with the change of diagram is now
  [a second proof](../atoms/cat-cues/cat.cues.classifier.proof-equaliser.yaml)
  of the Set case, under #357.
* **228–231 (210–213)**. `M022/S.p228-231/negation/pasting`
  keeps Theorem 113, Definition 97, Theorem 114 and the excluded
  examples. Keep all three sketches of 115, checking Set × Set, the
  five graph edges and the start of M₂.
* **232–235 (214–217)**. `M022/S.p232-235/uniqueness/terminal`
  retains the 115 continuation, extra value, points and truth discussion,
  all parts of 116, the terminality proof of 117, the equaliser and
  balance of 118, and Definition 98.
* [236–239 (218–221)](../sources/S.p236-239.power.json).
  Use §25.1(iii) and Definition 99 for Set. Retain
  `M022/S.p236-239/power/points` for Theorem 119, the dual question,
  the full relation–family correspondence from both starting points,
  reversed conventions, the point case both ways, the intact exercise
  120, Theorems 121–122 and the beginning of 121’s proof.
* **240–241 (222–223)**. `M022/S.p240-241/evaluation/pasting`
  keeps the continuation of 121 with the transposed map and uniqueness
  check, and the sketch for the classifier in 122. Supply the
  product-with-one transport and the omitted exponential argument.

All seven surveys remain open under #185, including the diagrams,
informal questions, notes, missing arguments, practice and review.
Reconcile claims and current results before commissioning a successor.

## Reproduce

Open [the study page](../study/cues.html) directly. Run from the
repository root with the Python test dependencies and Node with
Playwright and Chromium available. To resolve a private copy append
`--copy "$PDF"` to a source query. The public version needs no PDF.

```sh
node --test tests/cues.test.cjs
python3 tools/source.py cat.cues.same.proof
python3 tools/source.py S.p236-239.power
python3 tools/work.py coverage --edition S --passage S.p224-227 --unit S.p224-227
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/cues.lean
```

All atoms are drafts. Independent source, proof-route and teaching
review and owner acceptance remain open.

## Writer checks

The proof code and public importer at `f4418982` passed using Lean
4.37.0-rc1, the committed pins and a private copy of the build cache.
The aggregate and both TauCeti targets built, and the twelve axiom
reports use at most `propext`, `Quot.sound` and `Classical.choice`.
The two inverse laws and the membership inclusion use no axioms.
The finite lamp checks are Lean case analyses. There is no separate
computer algebra replay. The six import records cover statements and
their proofs. The same importer checks the applications and witness.

After integrating `3e003341`, the graph and catalogue validators and
anchor check passed. Six offline Chromium scenarios passed at 320 pixels,
including the script-free route, keyboard operation and the return from
another tab. The three source and coverage tests passed. The writer also
checked all eight printed positions and resolved all three maps against
the edition digest. The desk object gives the full initial context and
has an empty prerequisite list. Rebuilding the combined import after
the unrelated merge is left to integration.
