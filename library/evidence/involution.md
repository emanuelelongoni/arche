# Can you recover the first move?

[Exercise 7.23](../study/involution.html#question) ·
[Plane](../study/involution.html#plane) ·
[Return](../study/involution.html#return) ·
[Source map](../sources/L.x7.23.json) ·
[Blueprint](../clusters/involution.json) ·
[Lean source](../../lean/Arche/Lessons/Involution.lean) ·
[Public import](../../tests/involution.lean)

## What is being claimed?

In Roman I, *Linear Algebra* 2.2.0, Chapter 7 opens on finite-dimensional
spaces (PDF 277, first sentence). Exercise 23 does not repeat this, so the
problem atom states it. The challenge in the exercises is about linear operators,
independent of an inner product. The formulas below use no bound on
dimension. A line already tests the question in its chapter setting.

| Location | Role |
| --- | --- |
| [Exercise 23](../atoms/swap-field/x.lin.swap.involution.yaml), PDF 304, printed p. 298, y = 633.3 | Between the four idempotent questions in 22 and the two complex matrices. The condition J² = I allows I. Neither field characteristic nor a construction method is specified. |
| [Selected answer 23](../atoms/involution/lin.involution.answer.yaml), PDF 475, printed p. 475, y = 271.1 | Between answers 21 and 25. Same rule and direction. It expands the forward square, asserts injectivity, squares the candidate inverse and sends it back. The first missing justification is cancellation of 2. |
| [Earlier field visit](swap-field.md) · M074, #237 | The same prompt and [surjectivity claim](../atoms/swap-field/lin.swap.recipe.yaml) retain their IDs. The [witness](../atoms/swap-field/lin.swap.recipe.witness.yaml) misses Frobenius. It does not exclude other pairings. |
| [Worked solution](../atoms/involution/x.lin.swap.involution.solution.yaml) · M033, #196 | Keep the unconditional first part. Require 2 ≠ 0 for this bijection. Test the stronger request for any bijection on a scalar line in characteristic two. |

The two printed labels agree. Both locators were checked against the
commissioned edition digest. The exercise number also occurs as a theorem
number elsewhere. That theorem about coefficients is unrelated.

## Reading and review

Enter with [linear maps](../atoms/linear-maps/lin.maps.linear.yaml)
and the [vector laws](../atoms/linear-maps/lin.maps.vector-laws.yaml).
Try the intact task first. The three hints invite composition,
reconstruction and a count on the smallest field. Hint 3 uses the
same scalar calculation as the line witness. Readers who know the
operator calculation can enter at *Try the plane calculation*.
The two-coordinate exercise asks for a fresh choice of parameter.
The second field gets a fresh choice too, so no change of scalar field
for a chosen rational matrix is presumed.

For the other direction, start with the
[field visit](../study/swap-field.html#return), type a prediction,
then open the general exercise. Close its tab and resume the stored
prediction. From the plane solution the return leads to the same field
test. That optional visit requires the four-element field calculation
and the indicated basis for its last step. The general exercise and
plane use neither. The formulas for the plane and the field swap use
different coordinates. Sharing a question about adding the identity
implies no credit for an independent solution.

The selected answer can be opened separately. At the end, return
to the first attempt and mark the first step that uses the field.
An unfamiliar solution needs a reader. There is no automated grading
or claim of assessed prerequisites. Notes stay in the open page.
The [browser checks](../../tests/involution.test.cjs) use local files,
keyboard interaction and an offline context. When JavaScript is off
native disclosures still work, but browser Find may open closed ones.

## Proof map

In `Arche.Involution`, 1 denotes the identity endomorphism in a product of
operators. Scalars act by multiplying outputs. The two field hypotheses
are exactly `(2 : K) ≠ 0` and `(2 : K) = 0`. The two subtypes
`Projections` and `Symmetries` impose only Q² = Q and J² = I.
Lean defines inversion at zero. Only the hypotheses on the inverse laws
justify using the half-sum as an inverse.

| Reading | Lean steps and boundary |
| --- | --- |
| [First square](../atoms/involution/lin.involution.forward.proof.yaml) | `forwardExpansion` distributes the square at an arbitrary vector. `forwardSquare` substitutes Q² = Q. |
| [Exact order](../atoms/involution/lin.involution.order.proof.yaml) | `exactOrder` applies `orderOf_eq_iff` at 2. In the forward direction the square gives I and the first power must differ from I. Conversely any earlier positive exponent m satisfies 1 ≤ m ≤ 1. Substituting m = 1 rules it out because J ≠ I. |
| [Two inverse laws](../atoms/involution/lin.involution.inverse.proof.yaml) | `inverseExpansion` uses the square of the scalar inverse. `inverseSquare` substitutes J² = I and cancels. `leftReturn` and `rightReturn` work on all endomorphisms when 2 ≠ 0. `cancelForward` applies the first return to an equality. `bijection` uses each square and each return on the respective subtypes and gives both formulas. |
| [Failed cancellation](../atoms/involution/lin.involution.injective.witness.yaml) | `doubleZero`, `collapse` and `collision` separate all operators having one value from two distinct idempotents having it. Only the latter needs a nonzero space. |
| [Any proposed pairing](../atoms/involution/lin.involution.unrestricted.witness.yaml) | `scalar`, `scalarSquareAt` and `scalarSquare` reduce to 1. `lineIdempotents` factors and checks both candidates. `lineInvolutions` squares the difference. `lineObstruction` sends two distinct inputs to the only output. `exercise` assembles both cases, with the counterexample on K itself. |
| [Plane](../atoms/involution/x.lin.involution.plane.solution.yaml) | `key` is built from linear coordinate maps. `keyValue` and `planeOrder` compose and track (0,1). `planeSum` adds the input. `planeHalf` checks the proposed Q twice and then doubles and subtracts. `planeTwo` excludes every candidate, evaluates at (0,1) and squares on all pairs. `plane` assembles the task for every nonzero t. The public import specialises to ℚ and `ZMod 2` and checks dimensions one and two. |
| [Two pieces](../atoms/involution/lin.involution.split.proof.yaml) | `forceParts` adds to establish uniqueness. `pieces` checks the sum and both signs. The [failed uniqueness witness](../atoms/involution/lin.involution.all-split.witness.yaml), `twoPiecesFail`, gives two different pairs even for I. |
| [Replacement](../atoms/involution/lin.involution.shift.proof.yaml) | `shiftSquare` and `unshiftSquare` expand in opposite directions. `addTwice` returns both inputs. `shiftOrder` locates zero and applies `exactOrder`. `translation` gives the equivalence and both operator formulas. The [return](../atoms/involution/x.lin.involution.return.solution.yaml) combines this with `pieces` and `twoPiecesFail`. The optional field specialisation retains the [earlier proof map](swap-field.md). |

## Reproduce

From the repository root with the [preview dependencies](../study/README.md)
and pinned Lake environment run

```sh
python3 tools/source.py L.x7.23.answer
python3 tools/source.py lin.involution.unrestricted.witness
python3 tools/work.py coverage --edition L --unit L.x7.23 --part intact
python3 tools/work.py inventory --all
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/involution.test.cjs tests/swap-field.test.cjs
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/involution.lean
lake env lean ../tests/swap_field.lean
```

With a copy, add `--copy "$PDF"` to a source lookup to check the edition.
The import checks statements and named proof dependencies and rejects
axioms outside `propext`, `Classical.choice` and `Quot.sound`.
The build and both public imports first passed at `b7e83df8` with
Lean 4.37.0-rc1 and the pinned dependency cache. Independent review of
`7331f280` found a mismatch in the exact-order argument. The earlier
certificate used divisibility by a prime. The lesson checked the first
power directly. The revised public check rejects the old proof.
The pinned build and involution import passed at `07527a19` after the
repair. The [coverage entry](../../commission/coverage/L.x7.23.json)
records just the exact-order proof. The involution import passed again at
`9ba92bd3`, after the statement named its vector space. The unrestricted task remains
disputed. All atoms remain draft. These replays are author checks.
There is no separate finite replay. Independent recheck of the changed
argument and its uses, teaching review and owner acceptance remain open.

## Relay for M033

`M033/L.x7.23/correspondence/operators` is the exercise and selected
answer here. It consumes one numbered start, no complete passage survey.
The neighbouring exercises and the selected answers are separate work.
The catalogue links from M074 have been followed in both directions.
A text search of the edition found no subsequent explicit reference to
exercise 7.23 by number. Check indirect uses as each passage is read.

Use the 19 keys from `tools/work.py inventory --all` under M033 with
`/survey/source` for the passage surveys. These are starting points
for inspection, including any continuations across page boundaries.

| Physical PDF units | Remaining scope |
| --- | --- |
| L.p277-280, L.p281-284 | The opening programme, polynomial action, submodules, annihilators and the start of the minimal polynomial. |
| L.p285-288, L.p289-292 | Existence, restriction and decomposition formulas, field independence, roots and the diagonalisation test. |
| L.p293-296, L.p297-300 | Primary decomposition, kernels, Cayley–Hamilton and computations. |
| L.p301-304, L.p305-305 | Examples 7.46–47 and the exercise pages. Preserve the continuation of 9 and all of 25. L.x7.1–22 and L.x7.24–25 remain separate starts with every subpart to check. |
| L.p455-458, L.p459-462, L.p463-466 | Selected answers from chapters 1 through 4. Reconcile each with the actual chapter's exercise map. |
| L.p467-470, L.p471-474, L.p475-478 | Continue through answers from chapters 4–9. In chapter 7 compare 1, 3, 5, 7, 11, 13, 15, 17, 19, 21 and 25 on PDF 473–475. The answer to 23 already has its own occurrence. Check the gaps between labels. |
| L.p479-482, L.p483-486 | Later selected answers through chapter 15. Inspect the chapter order and references on 485–486 before classifying. |
| L.p487-490, L.p491-494, L.p495-496 | Symbol and subject indexes. Check conventions and links before any exclusion. |

Next independent unit **M033/L.x7.22/eigenvalues/idempotent** begins on
PDF 304, p. 298, y = 572.3. Keep all four parts together in the prompt.
For (a) classify possible eigenvalues and address realisability, including
the role of dimension. Parts (b) and (c) ask for two different failures of
idempotence and (d) combines their hypotheses. For a second route take
**M033/L.x7.7/diagonalisation/minimal-polynomial**, PDF 303,
p. 297, y = 435.0, with selected answer on PDF 474. Check the route
through the polynomial criterion there before comparing with the
fixed-part calculation. Neither unit has been consumed by this exercise.
