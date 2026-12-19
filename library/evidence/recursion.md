# Which lap are we on?

[M023 · #186](https://github.com/emanuelelongoni/arche/issues/186)
· [Study](../study/recursion.html) · [Cluster](../clusters/cat-recursion.json)
· [Draft atoms](../atoms/cat-recursion/)
· [Lean](../../lean/Arche/Lessons/Category/Recursion.lean)
· [Public import](../../tests/recursion.lean)

Opening key `M023/S.p250-253/recursion/transpose`.
This guide contains solutions.

## Five ways in

* [Paint the platforms](../study/recursion.html). No earlier example
  is assumed. The first hint needs one transition, the second the
  same stop on a new visit. The spare gives a real success before the
  working lamp defeats the universal claim. We test one three-cycle.
  A theorem about all finite sets or all cycles remains separate.
* [Make an adding machine](../study/recursion.html#sum).
  Use ordinary ℕ with recursion and induction. The short route takes
  iteration as known and still gives both equations. The first hint
  freezes a coordinate. The second uses the set of functions as
  states. The solution uses ordinary addition only to compare outputs.
  A fixed update h sees just the previous state. No general scheme
  allowing the index as a second input to h is asserted.
* [Try Smith’s numeral check](../study/recursion.html#numerals).
  Use a terminal object, binary products and just the two equations
  on a given operation. Ask first which input moves, then where to
  insert the advance. The induction is on ordinary numbers outside
  the category. This exercise needs no existence proof, exponential
  or principle for detecting equality by points.
* [Complete Smith’s sketch](../study/recursion.html#arrows).
  Read the diagram as the triangle and square stated immediately
  below it. The first hint uses the sources of two transposes, the
  second the precomposition test. The answer uses both directions
  of the exponential property. Only after the proof do we use the
  preceding calculation for add. This route assumes familiarity with
  [composition](../atoms/cat-products/cat.products.arrows.yaml) and
  [products](../atoms/cat-products/cat.products.binary.yaml).
* [Change the stage](../study/recursion.html#stage).
  The initial triple, lamp order, railway and iterator are supplied.
  The first hint only asks what to save. The second asks for the
  function at one tick. Recovering a classifier or a power object
  is unnecessary. The printing problem is a new application of the
  same row argument, so prior help matters when comparing attempts.

Each problem has a note, two hints and a worked solution. Keep the
original tab open during a detour. The local notes are editable until
reload and no automatic judgement is made. Native disclosures work
without scripts. Browser Find can then expose a closed answer.

## Which arguments are reused?

In [M020](evaluation.md), a function is read at the second entry of a
chart. Here the logbook variables (Z, X, Y) become (ℕ, A, C). The tick
selects a row first, yet the ticket is first in the public record.
[The logbook solution](../atoms/cat-exponentials/x.cat.exponentials.log.solution.yaml)
supplies this exact exchange of inputs. Its value equation is explained
again on the page. It supplies no universal property in another category.

In [M022](cues.md), Noon lights West and East. Use the old printout
in order West, East, Centre, with yes interpreted as on. The
[programme solution](../atoms/cat-cues/cat.cues.show.solution.yaml)
provides the initial data for one return. The new problem supplies its
own triple so the proof can be run before opening that solution.

No equivalent NNO target or outstanding citation was found in the
catalogue, migration crosswalk or pending ledgers at `b72ec950`.
[Two presses](../atoms/actions/grp.actions.two-point-action.yaml)
uses a group law for the swap. We test a map out of a three-cycle.
[Iteration on lattices](../atoms/order/grp.order.fixed-points-by-iteration.yaml)
has extra order hypotheses and asks for extremal fixed points.
Neither argument is a prerequisite. No group records have changed.

## Follow the proofs

The Lean names below are in `Arche.Recursion` unless written in full. Set uses functions
and pairs, with independent universes for the ticket and state types.
The general proof uses Mathlib categories with independent object and
morphism universes. Lean writes f ≫ g for g ∘ f.

| Draft and argument | Public declaration and steps |
| --- | --- |
| [Dial witness](../atoms/cat-recursion/cat.recursion.dial.witness.yaml) and [paint](../atoms/cat-recursion/cat.recursion.paint.solution.yaml) | `dial` checks the three edges of `next` on `Stop`. In `spare`, propagate false and compare all three stops. In `clash`, true at Oak and false at Ash force true at Ivy. Apply the universal demand at Bool, false, Bool.not. Already the small target universe suffices to refute it. |
| [Iterator](../atoms/cat-recursion/cat.recursion.iterator.proof.yaml) | `iterator` constructs v by Nat.rec. Compare an arbitrary rival at zero and apply k to the induction hypothesis. Use function extensionality. This gives the Set interpretation of Definition 102 with ordinary ℕ. The same statement with both arrow equations is `Arche.Lessons.Category.NaturalNumbersObject.ordinary`. |
| [Coded numbers](../atoms/cat-recursion/x.cat.recursion.set-coding.solution.yaml) | `Arche.Lessons.Category.NaturalNumbersObject.coded_naturals` is the conclusion, with the step table in the atom’s scope. `read` turns the triangle and square into equations at elements, `index` inverts the list of codes and `recursion` composes it with the iterator. |
| [Rows](../atoms/cat-recursion/cat.recursion.rows.proof.yaml) | `rows` applies `iterator` at g and H. Use `Arche.Evaluation.logbook` on w to read the swapped chart. Turn b into t, prove the initial and next rows by equality at every ticket, then evaluate the forced equality. The importer also tests empty sets. |
| [Addition](../atoms/cat-recursion/cat.recursion.addition.proof.yaml) and [ticket](../atoms/cat-recursion/cat.recursion.ticket.solution.yaml) | `rows` covers the general part. `addition` takes id and Nat.succ, then for any solution uses induction on the second argument with Nat.add_succ. The calculation applies advance twice to the initial value at 4. |
| [Numeral exercise](../atoms/cat-recursion/cat.recursion.check.solution.yaml) | `num` iterates the actual arrow s from z. `numeralPoint` factors the zero pair through the entrance by terminality, and the next pair through the advance by projection equations. The triangle and square yield the induction. Neither initiality nor an exponential is in its type. |
| [Theorem 128](../atoms/cat-recursion/cat.recursion.parameter.proof.yaml) and [completion](../atoms/cat-recursion/cat.recursion.finish.solution.yaml) | `Iterates` expands Definition 102 and `Reads` is the specified exponential test. `parameter` takes the transposes j and k of g after π₂ and h after ev. Apply the iterator. `chart` is T and `changeInput` compares the two projections. Use `update`, `atZero` and `atStep` to read w. The product braiding swaps N and A. Check `entrance` and `advance`, then `returnZero` and `returnStep` for b. Transpose the rival and force both equations by uniqueness, then force t = w. Undo the swap by prod.symmetry. |
| [Application](../atoms/cat-recursion/cat.recursion.numbers.proof.yaml) | `numbers` specialises `parameter` to identity and successor and applies `numeralPoint`. All product inputs are covered by uniqueness. Numeral inputs are checked separately. |
| [Practice](../atoms/cat-recursion/cat.recursion.stage.solution.yaml) | `stageFor` takes the stated starting triple, applies `rows`, updates each `frame` by three flips and compares Centre at the two Ivy visits. `stage` uses `Arche.Cues.showAnswer` for the supplied old printout. |

The broad assumptions in Smith’s chapter include a classifier and
non-degeneracy. For Theorem 128 we assume binary products, a terminal
object, initiality and just the exponential of C by A. The proof uses
no elimination of an allegedly arbitrary arrow by checking its global
points. We make no minimality or independence claim. The first interlude
is reported as Smith’s framing and leaves a question open for Part II.

## Source and relay

Peter Smith, *Introducing Category Theory*, third edition 3.4a.
Read the three public maps in this order. Each records the fingerprint,
physical PDF interval, printed interval, vertical position in points
from the top of the first physical page and the role of each occurrence.
There are no numbered exercise starts here. The two requests on pages
250 and 251 remain distinct informal prompts. The lamps, railway and
ticket are Archē contributions. The claims and reader questions
of Chapter 26 that the [index of Chapters 1 to 26](../index/S/README.md) lists are
held by atoms. The surveys of notes and diagrams under
[#186](https://github.com/emanuelelongoni/arche/issues/186) are not recorded as done.

* [S.p242-245](../sources/S.p242-245.nno.json), printed 224–227.
  Use Definitions 100–102 for the two equations. The place
  `M023/S.p242-245/sequence/maps` has the opening infinity question,
  the category laws and corollary (C), repetition and stray elements. The requested proof for the explicit set coding is
  [this problem](../atoms/cat-recursion/x.cat.recursion.set-coding.yaml)
  with its [solution](../atoms/cat-recursion/x.cat.recursion.set-coding.solution.yaml)
  (#358), certified in
  [NaturalNumbersObject.lean](../../lean/Arche/Lessons/Category/NaturalNumbersObject.lean).
  The unit also has Theorem 123, the trivial example, Definition 103,
  Theorem 124 with M022’s negation and non-degeneracy, Definition 104,
  the FinSet question and the start of Theorems 125–126 through 247.
* [S.p246-249](../sources/S.p246-249.rules.json), printed 228–231.
  Backlink to the predecessor lemma. The place
  `M023/S.p246-249/induction/subobject` has the Dedekind–Peano
  comparison, both readings of induction, the translated subobject
  diagram and Smith’s exact Theorem 127 proof using Theorem 118.
  Which assumptions each theorem needs is set in
  [a problem](../atoms/cat-numbers/x.cat.numbers.assumptions.yaml). The two rules
  of §26.4(a–b) motivate the ticket. Retain the larger question of
  which primitive recursive functions can be obtained, including
  argument-dependent updates. The (P) application continues on 250.
* [S.p250-253](../sources/S.p250-253.parameter.json), printed 232–235.
  Use §26.4(c–d), the requested numeral calculation and the proof
  sketch through 251. The place `M023/S.p250-253/integers/quotient`
  has §26.5 with the projection question. Preserve `M023/S.p250-253/interlude/functors`
  for the construction inventory, Riehl and Johnstone attributions,
  comparisons of teaching order, footnote 3, notation change and
  the transition to M024. The page carries only the introductory
  checklist and change of subject.

The slice `M023/S.p242-245/sequence/maps` and what follows it up to
Theorems 125 and 126 are covered since #525, in the cluster
[cat-numbers](../clusters/cat-numbers.json). See
[the guide to Chapter 26](smith-numbers.md). The slices
`M023/S.p246-249/induction/subobject` and `M023/S.p250-253/integers/quotient`
are covered there since #526. The question which primitive recursive functions
can be obtained, with updates that depend on the argument, remains open.

## Reproduce

From the checkout root, use the [study setup](../study/README.md)
with Playwright and Chromium. The reading itself works offline.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/recursion.test.cjs
python3 tools/source.py cat.recursion.dial.witness
python3 tools/source.py S.p246-249.rules
python3 tools/source.py S.p250-253.parameter
python3 tools/work.py coverage --edition S --passage S.p250-253 --unit S.p250-253
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/recursion.lean
```

All atoms remain draft. These writer checks leave independent
mathematical and teaching review, integration and owner acceptance open.

## Writer checks

The proof module and public importer at `a2959c08` passed on the
committed Lean 4.37.0-rc1 pins using a private clone of the Lake
cache. The aggregate and both TauCeti targets built. The three
coverage companions index five proof imports. The importer also tests
the witness, all five solutions, the empty-ticket case and the M022
application. The nine axiom reports show only `Quot.sound` for
`dial`, `iterator`, `rows`, `addition` and `stageFor`. The others
add `propext` and `Classical.choice`. The two finite checks are
direct Lean proofs. No separate computer algebra replay was used.

In a disposable copy of the public importer, shifting the expected
sum by one and exchanging the two input points produced type errors
at `addition`, `numbers` and `numeralPoint`. The latter test checks
the order actually certified. It makes no claim that addition fails
to commute.

After merging `9448bec7`, the graph, anchors and atom validator passed.
The importer and all proof inputs were unchanged. Rebuilding the
aggregate including the new sine curve module is left to integration.
The seven offline browser checks use 320 pixels. The three public
source tests cover all five imports and the separate solution IDs.
All eleven printed positions were located in the supplied edition
and all three source records matched its fingerprint.
