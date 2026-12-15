# Which moves can we undo?

M082 · [Study the ruler](../study/one-way.html) · [Earlier questions](conjugators.md)

Start without a name for the set you want. Save a guess, try the inverse,
then compare the three ways to get equality. A reader who knows the
calculation can [start with the letters](../study/one-way.html#letters).
To come back from [cosets](../study/one-way.html#sides), locate the missing
instruction and try giving the equality test without the word “conjugate”.
The test is for one change throughout that exercise.

The two shorter readings open in a separate tab. Close it to resume.
Each has its own versioned question and saves. The main page has one
voluntary notebook for the two parts of the ruler question. You can add
practice notes there. The additional tasks share the example, so these
records cannot measure independent transfer. Save again to keep a revision.
Private history can be compared, downloaded or discarded in the original
browser profile. With scripts off the questions, graded hints, answers and
return links still work, and notes last only on the page. Browser Find may
open answers without scripts.

## Blueprint for this return

For H ≤ G, being allowed to translate a whole step after changing scale
does not ensure every allowed step is reached. Find what the weaker test
buys, then ask for reversibility. Test the scope again on generators and
on left versus right cosets. This is original Archē work for #244.
It reuses the two scopes and counting argument of #261. The crosswalk
and pending citations retain their previous meanings.

* **Foundations.** The product check uses the inverse of a product in
  the opposite order. The unit calculation needs uniqueness in G, and
  the two composites use the same underlying multiplication. The reminder
  quotes criterion 2 of the subgroup tests. The letter hint assumes that
  words may use inverses, and the proof uses the smallest subgroup
  description. No previous attempt is assumed.
* **Cosets.** Fix H and vary x. The test for x⁻¹ is exactly what supplies
  a preimage. Finiteness applies to H. The universal repair allows every
  change, so the inverse can be tested without an extra hypothesis.
  The last challenge uses one bijection of G on both sides. A left and a
  right coset can overlap without being equal.
* **Entry commitments.** Group laws, images of sets and integer and
  rational arithmetic are assumed. Composition acts right to left.
  For the machine example grant the affine group and its subgroup of
  integer translations. The proof of the finite repair quotes part 2
  of the conjugate subgroup theorem and finite counting. The symmetric
  route quotes that the normaliser is a subgroup. The hints require no
  further facts. Entry readiness is unassessed.

## Exact origins

The [archived group lessons](../migration/revision.json) use inclusive line
numbers at 376511c9. The batches in [groups.csv](../../commission/groups.csv)
use the IDs at ca3c72a9, sorted in byte order within each cluster and grouped by twelves. Each row selects a
part of a batch. It makes no claim about the other IDs. Paths are relative
to `lessons/groups/`.

| Batch | Lesson | Material used |
| --- | --- | --- |
| G.foundations.041, .039, .038 | foundations/01-binary-operations.md 125–129, 153–157, 158–163 | Monoid, invertible element, uniqueness of inverses |
| G.foundations.036, .055 | foundations/02-group-axioms.md 88–114, 136–138 | Group laws, group of units |
| G.foundations.037 | foundations/03-first-consequences.md 98–105 | [Uniqueness of a right inverse](../atoms/foundations/grp.foundations.identity-and-inverse-unique-right-inverse.yaml) |
| G.foundations.038 | foundations/03-first-consequences.md 177–196, 106–112, 197–216 | [Right inverse proof](../atoms/foundations/grp.foundations.identity-and-inverse-unique-right-inverse.proof.yaml), [reverse product order](../atoms/foundations/grp.foundations.inverse-of-product.yaml) and [its proof](../atoms/foundations/grp.foundations.inverse-of-product.proof-check-the-candidate.yaml) |
| G.foundations.049, .050 | foundations/07-subgroups.md 157–174, 180–189, 250–267 | Subgroup, three checks and the criterion proof |
| G.foundations.036, .003 | foundations/08-generated-subgroup.md 141–159, 212–235, 236–255 | Smallest subgroup, words and powers, word description and minimality arguments |
| G.cosets.007 | cosets/01-cosets.md 122–126 | Left and right translates of the same subgroup |
| G.cosets.004 | cosets/07-conjugation.md 163–176, 199–206 | Conjugated subset, equal cardinalities |
| G.cosets.035 | cosets/08-normal-subgroups.md 151–165, 210–247, 270–293 | Normality, finite remark, normaliser as a subgroup |
| G.cosets.036 | cosets/08-normal-subgroups.md 180–191, 270–293 | Generator test and the subgroup argument |
| G.cosets.019 | cosets/08-normal-subgroups.md 418–428 | [Claim with inverse checks omitted](../atoms/cosets/grp.cosets.false-generator-test-without-inverses.yaml) |
| G.cosets.020 | cosets/08-normal-subgroups.md 418–428 | [First counterexample using a dilation and a translation](../atoms/cosets/grp.cosets.false-generator-test-without-inverses.witness.yaml) |
| G.cosets.023, .069 | cosets/08-normal-subgroups.md 409–417, 503–520 | Earlier witness and exercise 4 |

The [cosets blueprint](../migration/source/blueprint/grp.cosets.yaml)
at 351, 357, 364 and 663 asks about generators, containment and the
normaliser. The existing [witness for the set equality](../atoms/cosets/grp.cosets.false-one-sided-normaliser.witness.yaml)
uses a shift. Keep it. The [additional witness](../atoms/cosets/grp.cosets.one-way-dilation.yaml)
takes the rational dilation from the [containment failure](../atoms/cosets/grp.cosets.false-one-sided-containment.witness.yaml)
and checks precisely that the one-sided monoid and the normaliser differ.
The [earlier generator theorem](../atoms/cosets/grp.cosets.normality-on-generators.yaml)
also reduces tests to generators of H and treats further hypotheses.
Here we test the entire H, and ⟨T⟩ may be proper or need not contain H.
In the cyclic example ⟨d⟩ only supplies conjugators. We make the normality
claim in ⟨d,t₁⟩, which contains H. No result here uses the shift, finite
index or a finite-order reduction.

## Formal correspondence

Read [OneWay.lean](../../lean/Arche/Lessons/Cosets/OneWay.lean) in
`Arche.Lessons.Cosets.OneWay`, alongside its [import test](../../tests/one_way.lean).
The five [proof maps](routes/one-way.json) cover the following arguments.
The three exercises have separate full solution imports.

| Passage | Declaration and steps |
| --- | --- |
| Stay inside | `passing` constructs a submonoid, first conjugating by y then by x. `passes` identifies the exact image test. |
| Reach a chosen h | `inverseTest` uses k = x⁻¹hx forward and peels x off any preimage in the converse. |
| Keep the reversible changes | `both` translates the image criterion into Mathlib membership. `reversible` forgets the inverse using uniqueness in G, restores the forced inverse and checks both composites and multiplication. |
| Letters | `symmetricTest` tests each inverse using symmetry, includes T in the normaliser and uses subgroup minimality, then specialises at ⟨T⟩ = G. |
| Move the sets | `sides` multiplies both sets on the right by x⁻¹, uses right multiplication by x as a left inverse and reflects inclusion and equality. |

* `rulerWork` combines the submonoid, inverse and unit arguments with
  `dilation`. The latter imports `rationalAffineConjugationProperWithEqualCountableCardinality`
  from [NormalSubgroups.lean](../../lean/Arche/Lessons/Cosets/NormalSubgroups.lean),
  1128–1272. The affine maps are bundled equivalences of ℚ.
  The source there identifies the nonzero slope convention, computes
  translation powers, doubles m by halving then doubling, evaluates at
  zero and excludes the inverse change. Those computations are local
  steps of the public certificate. Its extra countability conclusions
  play no role.
* `lettersWork` includes `missingLetter`, which uses the failed inverse in
  the cyclic subgroup, adjoins translation through one, checks H lies
  inside K, tests every h with the translation generator, and applies
  putative normality to the inverse change and one step.
* `sideWork` includes `differentSides`, locating t₁d by solving dh = t₁d,
  and `finiteSides`, carrying the counting repair back through both tests.
  The [earlier project import](../../tests/conjugators.lean) checks the
  scopes of the two separate repairs `finiteConjugateInclusionGivesEquality`
  and `exercise04BothContainments`. Only the latter invokes the universal
  assumption at x⁻¹. Both earlier exercises remain available as detours.

The [subgroup reminder](../../lean/Arche/Lessons/Foundations/Subgroups.lean)
quotes `subgroupCriteria`. [GeneratedSubgroup.lean](../../lean/Arche/Lessons/Foundations/GeneratedSubgroup.lean)
gives `closureIsWords` and `closureMinimal`. The latter is the precise
input to the symmetric test. [FirstConsequences.lean](../../lean/Arche/Lessons/Foundations/FirstConsequences.lean)
supplies `inverseProduct` and `rightInverseUnique`. The right inverse
is already enough for the uniqueness step in G.

## Reproduce the reading

Run from the root with Playwright and its Chromium installed as in the
[study guide](../study/README.md). Open the printed HTML files from the
same checkout.

```sh
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/conjugators.test.cjs
before=$(python3 tools/study_revision.py --route one-way)
python3 tools/study_revision.py --route one-way --since "${before%.html}.json"
(cd lean && LEAN_NUM_THREADS=2 lake exe cache get)
LEAN_NUM_THREADS=2 python3 tools/validate_atoms.py --study one-way
(cd lean && LEAN_NUM_THREADS=2 lake env lean ../tests/conjugators.lean)
```

The revision command follows both scoped detours. The tests change an
exercise sentence in an isolated checkout and expect the comparison to
reopen while retaining the unchanged unit proof. A substituted proof of
the unit result fails the catalogue check for symmetric generators.
The dated inspector runs the pinned project build and import test. The
import checks the underlying map on units, the actual affine data, both
coset tests, the failure at one specific point and the symmetric hypothesis.
Removing symmetry must fail. It also checks direct dependencies of the
imported proofs and the two TauCeti imports. Neither the dependency check
nor a successful build evaluates the writing.

### Author checks on the opening revision

On the 84737e25 integration base, the draft adds 18 atoms (17,942
catalogue total, 64 existing unresolved citations). The cosets row is
1,040 atoms, 136 proofs with 136 exact targets, 198 explicit prerequisite
sets and 111 reasoned links. The frozen graph and anchor check passed.
The Python suite passed 179 tests. The conjugators and shared study
browser suites passed 23 tests.

Lean 4.37.0-rc1, the committed Lake manifest and a private copy of
the matching dependency cache gave a successful 18,471-job project
build. The local inspector matched five proof maps. The source and
import checks include the three exercise assemblies. Lean sometimes
lifts a structure field proof into an auxiliary declaration. The test
checks those immediate children as well as direct uses and rejects
missing steps. Both import tests reported only `propext`,
`Classical.choice` and `Quot.sound` across their audited endpoints.
No finite replay or minimality claim is involved.

## Relay

* M082.q02 covers the opening quantified repair at
  `M082/M082.q02/conjugator-test/ruler`. Eighteen draft additions in
  the cosets cluster carry the prefixes `grp.cosets.one-way-` and
  `x.grp.cosets.one-way-`. No inherited ID or status changes. Independent
  mathematical and teaching readings of the exact revision and owner
  acceptance are still open.
* M082.q01 now has one application of the subgroup tests. Compare the
  one-step and three-step criteria next. The transfer exercise varies
  sides, so M082.q03 on representatives of the same left coset remains
  open. M082.q04 on orbits and transporters is separate. All 102
  foundations and 86 cosets batches retain their remaining ID reviews.
  No entire batch is discharged by these selections.
* **Next independent unit** · `M082/M082.q05/descending-chain/conjugate-images`.
  Ask whether a descending chain condition on subgroups of H suffices
  for a single change. Give a learner the iterated images, justify
  every inclusion, recover the original comparison from a stationary
  pair and test the condition against the dilation. This is a new bounded
  investigation with its own exercise and Lean obligations. It is not
  required to apply the two repairs here. Recheck active claims and
  existing outcomes before opening a child of #244.
