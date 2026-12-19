# Can a mirror undo a step?

M049 · [#212](https://github.com/emanuelelongoni/arche/issues/212)
under [#170](https://github.com/emanuelelongoni/arche/issues/170).
Try [the line](../study/mirror.html) or [the clock](../study/mirror.html#clock)
before reading this guide. Opening key
`M049/A.p092-095/extension/word-classes`. The [cluster](../clusters/mirror.json)
has [twelve draft records](../atoms/mirror/).

## Reading and blueprint

The first choice is what two buttons do. The next is what the writer
of an instruction may rub out. Keep these questions separate until the
reader has a reason to compare them.

* Enter with composition, integers and inverses. In a product, apply the
  rightmost permutation first. The first hint follows one position. The
  second uses group multiplication to turn a proposed edit into one
  test. The reminder supplies the word-class convention. A reader who
  already knows it can skip the reminder. In both paths step 1 binds
  all three arrows. The group structure on word classes is quoted.
* Leave a guess in the box. In [M019](../study/forks.html#maps)
  ask why a printer can use the name on a folder. Bring back only
  [independence of representative](../atoms/cat-forks/cat.forks.descent.proof.yaml).
  The word proof checks this on an elementary edit and then checks
  multiplication. The set construction cannot supply that last step.
  Close the extra tab and use the link to resume. No category-theory
  exercise gates this argument.
* Stop after the unique extension, or go on to test one new relation.
  The kernel theorem gives normality. Minimality of normal closure
  and the quotient theorem then turn one test into a unique factor.
  A reader missing these results can compute on the line and clock
  and return for the inference from one word to the quotient. See
  [normal kernels](../atoms/homomorphisms/grp.homs.kernel-normal.yaml),
  [normal closure](../atoms/cosets/grp.cosets.normal-closure.yaml)
  and [the factor rule](../atoms/homomorphisms/grp.homs.quotient-universal-property.yaml).
* Enter the practice directly with residues modulo four. The first
  hint asks for a test word. The second gives it and asks for a sum.
  Follow the proof link for the word and quotient arguments, then
  return to the same settings. Compare (1, 1) and (2, 2). The names
  can coincide in the target even when the map descends. Return to
  the line to locate the effect of order. An optional [next
  question](../study/word-counts.html#lists) changes the relators.
  The board has fresh names for its test words. Keep attempts in
  the open tab or on paper. This page neither grades nor stores a
  durable history. With scripts disabled Find may open native details.

## Inspect the proof route

[Lean source](../../lean/Arche/Lessons/Free/Mirror.lean) ·
[project import](../../lean/Arche/Lessons.lean) ·
[public type checks](../../tests/mirror.lean). In `Arche.Mirror`,
false and true name x and y. A second Boolean records the sign,
true for positive. The target H can be a group in any universe.
`Marked` means agreement on the projected one-letter classes.
No assumption of generation or distinct images is made.

| Draft and step | Declaration and scope |
| --- | --- |
| [Words](../atoms/mirror/grp.mirror.choice.yaml) · make the choice | Mathlib’s `FreeGroup Bool` is the quotient of signed lists by `FreeGroup.Red.Step`. Quote its group structure, `mul_mk`, `mk_eq_of` and `mk_eq_inv_of`. We use no theorem of freeness as an input. |
| [Word proof](../atoms/mirror/grp.mirror.extension.proof.yaml) · join, edits, define | `value` takes the ordered product. `joinWords` uses the product of an appended list. `erasePair` splits both sides at the prefix, then checks both signs. The same equality works backwards. `Quot.lift` in `extend` is the representative test on the generated equivalence. `onWord` and `onName` expose the formulae. |
| Force agreement | `forced` inducts on a spelling of an arbitrary class, using `map_one`, `map_mul`, `map_inv` and both singleton formulae. `extension` gives unique existence for the chosen values alone, plus the evaluation formula on every spelling. |
| [One relation](../atoms/mirror/grp.mirror.descent.proof.yaml) · pull, test, kernel, factor | `pull` uses `forced` on the composite. `necessary` uses `PresentedGroup.one_of_mem`. In `factor`, `Subgroup.normalClosure_le_normal` uses the normal kernel, then `QuotientGroup.lift` supplies the rule on representatives. Uniqueness pulls back along the surjective projection. `descent` gives both existence and unique existence iff the word dies, and equality of the composite for any realisation. |
| [Line](../atoms/mirror/x.grp.mirror.line.solution.yaml) · moves, read, conjugate, transfer | `step` and `mirror` check both inverses. In `line` the local calculation `twice` cancels the middle pair. `traceLine` gives every position of the conjugate, `reflected` applies this to an arbitrary input, and `edit` translates the inverse equation into killing the relator by right cancellation. Use `descent` at this relator. |
| [Clock](../atoms/mirror/x.grp.mirror.clock.solution.yaml) · sum, table, contrast | `setting` wraps the additive group of residues. `reading` proves both the substitution and the cancellation. `doubles` and `allowed` check the four first coordinates with arbitrary second coordinate. `clock` gives existence and uniqueness criteria for every pair and distinguishes the equal pairs. |
| [Failure](../atoms/mirror/grp.mirror.automatic.witness.yaml) | `obstruction` exhibits the free map on (1, 1), both generator values, its nonzero value 2 and failure of any factor. `clock` uses `pull` to exclude even a map specified only on the two names. |

## Printed occurrences and related work

[Public source map](../sources/A.p092-095.extension.json) for Paolo
Aluffi, *Algebra, Chapter 0*, supplied corrected reprint. The copy
matched the recorded SHA-256. Physical and printed locations were
checked against the pages. The line, clock, challenge and solutions
are Archē’s. Only the sample spelling xyy⁻¹x and the indicated
ingredients come from the book.

* II §5.2, PDF 94, printed 71, y 91.2. The objects include an arbitrary
  set function out of A. The arrows preserve that choice. Footnote 21
  explains why allowing all functions matters. Our triangle is the
  two-name mapping problem, including equal images. The preceding
  singleton motivation on 93, the general initial-object discussion,
  uniqueness up to isomorphism and the singleton argument remain open.
* II §5.3, PDF 95, printed 72, y 243.1. Use signed letters and the
  redundant spelling. Proposition 5.2, PDF 96–97, printed 73–74,
  y 613.8, extends by multiplying and ignoring reductions. Aluffi
  chooses the first available cancellation. Our independence check
  uses all inverse-pair edits and proves uniqueness by induction.
  It does not certify the printed construction of a group of reduced
  words. [The proof on reduced words](../atoms/free/grp.free.universal-property.proof-evaluate-words.yaml)
  now has its own certificate for every alphabet, with the group law on
  reduced words quoted. [M086’s map](../sources/A.p096-099.tallies.json) on PDF 99
  concerns Claim 5.4 and additive coordinates, a separate target.
* II §8.2, PDF 122, printed 99, y 453.1. The paragraph encoding the
  pair follows [M086’s normal-generation passage](../sources/A.p120-123.words.json).
  We distinguish a listed word from the normal subgroup it generates.
  The one-word test in an arbitrary group and the line and clock
  examples are ours. [M086](word-counts.md) applies a two-list test
  and then computes abelianisations. Its `tryPair` quotes freeness.
  Our reader proves the two-generator extension from the word model.
  The reports for both later passages retain their own maps and
  [link back](../../tests/test_mirror.py) to this opening, counting
  each draft once.

The [free blueprint](../migration/source/blueprint/grp.free.yaml),
[crosswalk](../migration/crosswalk.json), [archive](../migration/revision.json)
at `376511c9` and [return batches](../../commission/groups.csv) distinguish
these existing claims.

| Batches | Existing scope and decision |
| --- | --- |
| G.free.051, .029, .030 | Reuse [signed words](../atoms/free/grp.free.word.yaml), [free equivalence](../atoms/free/grp.free.free-equivalence.yaml) and the group structure in [construction 1](../atoms/free/grp.free.free-group-exists-without-normal-forms.proof-words-modulo-free-equivalence.yaml), 04-free-group lines 272–287. Its full statement also supplies freeness. Only the group structure is assumed here. |
| G.free.044, .050 | [Reduced words](../atoms/free/grp.free.reduced-words.yaml) and [their group law](../atoms/free/grp.free.reduced-words-form-a-group.yaml) apply to Aluffi’s model. [Evaluate words](../atoms/free/grp.free.universal-property.proof-evaluate-words.yaml), 04-free-group lines 237–255, proves the image clause as well. Uniqueness writes a reduced word as the product of its letters. Keep its ID and evidence separate. |
| G.free.035, .041, .050 | [Restriction](../atoms/free/grp.free.homs-from-a-free-group.yaml) also treats counting and surjectivity. [Presentation](../atoms/free/grp.free.presentation.yaml) and [von Dyck](../atoms/free/grp.free.von-dyck.proof-factor-through-the-quotient.yaml), 08-von-dyck lines 238–255, allow arbitrary sets of relators. Our two-name version uses a single word, surjectivity of π for uniqueness and no image clause. |

No matching pending target or technique link was found. The group
completion branches for #167 at `965f6f91` and #169 at `96bcf7e5`
include distinct work on free-group automorphisms, relations and
indecomposability. No changes to those drafts, #120, #168, the held
work or any pin. The occurrence of `tech.check-well-definedness`
is on the edit step. M019 retains the coequaliser in sets and M086
retains the comparison of presentations with coequalisers in groups.

## Reproduce the checks

Use the [study setup](../study/README.md#reproduce-the-checks). From
the checkout root, with the project’s pinned dependencies, run

```sh
python3 tools/source.py A.p092-095.extension
python3 tools/source.py grp.mirror.extension
python3 tools/source.py grp.mirror.automatic.witness
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/mirror.test.cjs
(cd lean && export LEAN_NUM_THREADS=2 && lake exe cache get && lake build && lake env lean ../tests/mirror.lean && lake env lean ../tests/two_point_action.lean)
python3 tools/work.py coverage --edition A --passage A.p092-095
python3 tools/work.py coverage --edition A --passage A.p096-099
python3 tools/work.py coverage --edition A --passage A.p120-123
```

Writer checks at `32ceef43` on integration `d1b9775f` used an isolated
copy of a matching cache. The pinned Lean 4.37.0-rc1 project built
incrementally (18,515 jobs). Both importer checks passed with the action
and Yoneda modules available. The five printed axiom lists contain
`propext`, `Quot.sound` and, except for `extension`, `Classical.choice`.
The [scoped record](../../commission/coverage/A.p092-095.extension.json)
fingerprints the two proof and statement pairs, Lean module, type checks,
toolchain, manifest and Lake configuration. Each solution and the witness
has its own declaration checked in the same import. The small finite
cases are kernel checked in Lean. No separate Sage replay or claim of
minimality.

The frozen graph and anchor checks passed. The catalogue reports twelve
drafts, two exact proof targets, twelve prerequisite lists and five
reasoned links. The 64 pending citation targets are unrelated. Both
original problems have solutions. The new map leaves the one M086 proof
import on PDF 96–99 and all nine on PDF 120–123 under their existing
owners. All six [offline browser journeys](../../tests/mirror.test.cjs)
passed in Chromium with Playwright 1.65.2 at 320 pixels. The line and
worked solution were also inspected at 360 pixels. These are writer
checks. Independent mathematical and teaching readings of the actual
revision and owner acceptance remain open.

## Continue the assignment

All 169 starting units under M049 retain their stable
`M049/<unit>/survey/source` keys. These are the twenty passage units
`A.p064-067` through `A.p140-141` and all 149 numbered starts
`A.xII.<section>.<number>`. In section order the starts number 15, 19,
9, 18, 10, 16, 14, 25, 18 and 5. The three touched passages are
partial. All other passages and every numbered exercise retain their
survey. This demonstration closes no whole passage or printed exercise.

* Next take `M049/A.xII.5.3/injective/separate`, PDF 101, printed 78,
  y 218.3. Give the complete problem before its hint. Compare the
  injectivity clause in [G.free.032](../atoms/free/grp.free.free-group-unique.proof-two-extensions-compose-to-the-identity.yaml).
  The task quantifies over arbitrary sets and asks for a deduction
  from the mapping property. Separate the chosen map on names from
  j. Make the distinct-pair condition explicit. The typeset hint
  has f(a) ≠ f(b). Its slash and equals sign overlap at x 399.85,
  y 242.5 and plain text extraction loses the slash.
* `M050/A.p190-193/free-module/injectivity` is a later consumer.
  III §6.3, PDF 191, printed 168, invokes II.5.3 for injectivity of
  the map into a free module. Test the separation argument against
  [the permitted zero ring](../sources/A.p142-145.zero-ring.json)
  on two names before transporting it. Keep the printed scope and
  any required repair separate. This cross-reference stays open.
* `M049/A.xII.5.4/reduction/associativity` on PDF 101, y 275.7, asks
  for independence of cancellation order and then associativity.
  The latter step in II §5.3 on PDF 96 points **to** this exercise.
  Reconcile G.free.044’s several routes, including the diamond proof,
  with the author’s leftmost reduction. Retain the length bound,
  stopping convention, identity, inverse and concrete examples under
  `M049/A.p096-099/construction/reduced-words`. The current proof of
  invariance of a value settles neither exercise demand.
* In II §5, retain exercises 1–2 on finality and the trivial candidate,
  5 on the group axioms, 6–8 on coproducts, 9 on the countable sum and
  10 on the quotient and rank comparison. For
  `M049/A.xII.5.6/coproduct/two-inclusions`, compare
  [the free product](../atoms/free/grp.free.free-product.yaml) and
  [the rank-one case](../atoms/free/grp.free.free-group-small-rank.yaml).
  The proposed extension on two names must still be related to a pair
  of homomorphisms from ℤ. Keep the visualisation in Example 5.3 and
  A.xII.8.6, the full abelian argument in II §5.4 and the later
  A.xII.7.13 distinct.
* `M049/A.p120-123/presentation/quotient` retains the general
  quotient argument, concrete examples, word-problem discussion and
  use in A.xII.8.7. Compare [the general solution test](../atoms/free/grp.free.homs-out-of-a-presentation.yaml).
  M086 keeps its own coequaliser and signed-count work. Reuse the
  existing map and fresh backlinks before adding any new occurrence.
