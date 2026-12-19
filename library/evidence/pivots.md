# Who lost the minus sign? · M035 · #198

[Try the question](../study/pivots.html) before reading on.
This guide contains answers. The [blueprint](../clusters/pivots.json)
covers [69 draft atoms](../atoms/pivots/). Begin with fraction
arithmetic. The proofs use fields, finite sums and matrix multiplication.
There is no group theory requirement.

## How to read this family

1. [Sign](../study/pivots.html#sign). A reader may know just the
   diagonal product and use the second hint to get the rules.
   The first hint still leaves the choice of pivot open. Under
   the stated downward procedure an exchange has to come first.
   Either nonzero entry is available. The explanation chooses 1.
2. [Three moves](../study/pivots.html#rules). Start here to derive
   the rules. Take linearity and vanishing on repeated rows as
   separate inputs. Only the latter two moves need vanishing.
   This route works even when a sign is invisible in the field.
   The [inverse condition](../atoms/pivots/lin.pivot.invertible.yaml)
   means AB = BA = I. Only the last pivot problem needs the
   [determinant criterion](../atoms/pivots/lin.pivot.unit.yaml).
3. [Last pivot](../study/pivots.html#last). Revisit the rows with
   one scalar left open. Compare t = 0 with t = 2 and go back to
   the initial prediction. The sign calculation is repeated practice.
   The new demand is to find the point at which a divisor is needed.
4. [Reduced forms](../study/pivots.html#unique). For readers new
   to matrix multiplication the reminder gives both readings of PR.
   Those who know it can go straight to the first differing column.
   The forward coefficients alone suffice at a free column of R.
   The reverse coefficients cover the other case. Try the linked
   [group problem](../atoms/linear/x.grp.linear.order-of-gl.19.yaml)
   to locate this argument inside another subject. Its given
   representative assumption also includes existence.
5. [12.5](../study/pivots.html#swap). Distinguish getting a triangle
   from obtaining the specified factors of the input. Take the
   upward adjustment seriously even after ruling out LU.
6. [12.6](../study/pivots.html#choice). Start directly with the
   factor shapes. Looking back at reduced forms is an extra comparison
   after the two pairs have been found. The two exercises are intact.

Use the six named entry points for a cold start. Keep a note, open a
hint, press Enter on the proof link and return by closing that tab or
dismissing the download. Resume links focus the original text box.
Notes are editable in the open page only. There is no automatic
marking or readiness assessment. With scripts disabled ordinary
disclosures work, though browser Find can open hidden material.

## Source decisions

The six maps use the digest of Steven Roman, *Abstract Algebra*,
vol. 1 *Linear Algebra* 2.2.0. Locations give physical PDF page,
printed folio and initial vertical position in points. I matched the
commission's private copy against the public fingerprint for each map.

| Passage | Location | Use |
| --- | --- | --- |
| [10.1](../sources/L.p377-380.unique.json) | 377–379 / 373–375 / 412.9 | First differing column. Infer the unnumbered opening folio from 374. Roman deletes columns and compares augmented systems. The row combination proof below is our own. |
| [11.11 and 11.15](../sources/L.p385-388.triangle.json) | 387 / 384 / 364.4 and 388 / 385 / 392.3 | Quote the upper triangular case and row linearity. |
| [11.17–19](../sources/L.p389-392.moves.json) | 390 / 387 / 443.4, 536.1, 620.1, then 391 / 388 / 72.9, 294.4 and 392 / 389 / 274.5 | Quote alternation and the invertibility test. Reconstruct the scaling and adjustment calculations. Derive the exchange sign by expanding equal sums. |
| [LU](../sources/L.p401-404.lu.json) | 401 / 398 / 72.6 and 320.3 | Restrict the product convention to square factors. Keep the two directions of adjustment distinct. |
| [12.5](../sources/L.x12.5.json) | 412 / 409 / 326.8 and 481–482 / 481–482 / 637.1 | The answer starts on 481 and continues through the failure of lower triangularity on 482. Both the first-column contradiction and the upward then downward calculation match. We also identify which matrix does have the displayed LU. |
| [12.6](../sources/L.x12.6.json) | 412 / 409 / 391.3 | The selected solutions jump from 5 to 7, with 7 on 482. The two pairs and comparison are original. |

Chapter 11 assumes characteristic different from two at 380, y = 232.7.
The cited row effects agree there. We use row linearity and equal-row
vanishing directly over arbitrary fields as in Mathlib. We never infer
alternation from a sign reversal. The rational family, its parameter,
the finite-field detour and the examples attached to 12.6 are additions.

## Nearby work

* M029 supplies [indexed coefficients](../atoms/coordinates/lin.coords.settings.yaml)
  and M030 the [vector laws](../atoms/linear-maps/lin.maps.vector-laws.yaml).
  We require neither basis extension nor eigenvectors from M031.
  M032's projectors and M034's kernel measurements and normality tests
  solve different problems. M033's [involution](involution.md) also
  tests characteristic two. Its reconstruction problem involves a
  different division. M033 owns the selected answers at L.p479-482.
* At M053 revision `74ef34ae`, `mod.present.reduce` uses input and output
  changes on an integer presentation. No transport of a quotient or
  integer basis is needed here. There is no live prerequisite on that
  branch. The historical crosswalk, pending ledgers and current drafts
  supplied no exact match for our arguments.
* [Determinant laws](../atoms/linear/grp.linear.determinant-laws.yaml)
  bundles the permutation formula, transpose, multiplicativity and
  other facts. Only the four quoted inputs are used here. The
  [Smith argument](../atoms/abelian/grp.abelian.smith-normal-form-unique.proof-minors-unchanged.yaml)
  concerns gcds of integer minors. The [Bruhat proof](../atoms/linear/grp.linear.bruhat.proof-row-reduce-from-the-bottom-keeping-pivots.yaml)
  allows lower rows to change higher rows and also uses columns.
* The [existing exchange witness](../atoms/linear/grp.linear.false-lu-decomposition.witness.yaml)
  uses the same W in Roman 12.5. It allows arbitrary lower triangular L
  and uses invertibility to rule out zero diagonal entries. Our proof
  fixes the diagonal of L to one and reads the first column directly.
  Its equations a = 0 and xa = 1 require no argument about inverses.
  Roman also asks what an upward step can accomplish.
* [Borel and Bruhat 16(b)](../atoms/linear/x.grp.linear.borel-and-bruhat.16.yaml)
  also fixes the diagonal of L to one. Its uniqueness question assumes
  the product belongs to the general linear group, and the
  [solution](../atoms/linear/x.grp.linear.borel-and-bruhat.16.solution.yaml)
  uses inverses of the factors. Our example for 12.6 is singular,
  with two zero rows. The comparison in this lesson concerns the
  uniqueness of its reduced form. Neither group argument is a
  prerequisite or a claim of coverage here.

## Proof guide

[Lean declarations](../../lean/Arche/Lessons/Linear/Pivots.lean)
in `Arche.Pivots` use `Fin` starting at zero. The
[public test](../../tests/pivots.lean) imports the project with
TauCeti's action and Yoneda modules. Matrix unit status means existence
of a two-sided inverse. The quotes used inside the proofs are
`det_updateRow_smul`, `det_updateRow_add`, `det_zero_of_row_eq`,
`det_updateRow_eq_zero`, `det_of_isUpperTriangular` and
`isUnit_iff_isUnit_det` followed by the field unit test.

| Record | What the proof checks |
| --- | --- |
| [Scaling](../atoms/pivots/lin.pivot.scale.proof.yaml) | `scale` applies linearity in one slot with no second index and no restriction on the scalar. |
| [Exchange](../atoms/pivots/lin.pivot.exchange.proof.yaml) | `exchange` fixes the other rows in D. The double, split and expand steps give four terms. Drop the two diagonal terms and solve for the swapped determinant. |
| [Characteristic two](../atoms/pivots/lin.pivot.two.proof.yaml) | `charTwo` uses `CharTwo.neg_one_eq_one` and the exchange rule. |
| [Adjustment](../atoms/pivots/lin.pivot.adjust.proof.yaml) and [rules](../atoms/pivots/x.lin.pivot.rules.solution.yaml) | `adjust` splits off the scaled duplicate at distinct indices. `rules` assembles the three effects for a chosen pair. The sign hint uses the latter two results. |
| [Descent](../atoms/pivots/lin.pivot.clear.proof.yaml) and [opening](../atoms/pivots/x.lin.pivot.sign.solution.yaml) | `clearDown` checks the exchange and both row updates against explicit matrices and threads their determinant effects to the triangular product. `opening` checks the initial obstruction for any multiplier, both bottom rows and both signs at t = 2. |
| [Division](../atoms/pivots/lin.pivot.fall.proof.yaml) and [parameter solution](../atoms/pivots/x.lin.pivot.last.solution.yaml) | `lastPivot` uses the computed determinant for both directions of the unit test, normalises at nonzero t and rules out every scalar at zero. The zero case does not rely on Lean's convention for division by zero. |
| [Free column](../atoms/pivots/lin.pivot.free.proof.yaml) | `freeColumn` needs only R reduced and PR = S. The freeze step fixes the columns of P at all contributing indices. The sum then recovers the disputed column. |
| [Uniqueness](../atoms/pivots/lin.pivot.unique.proof.yaml) and [solution](../atoms/pivots/x.lin.pivot.unique.solution.yaml) | `Leads` encodes an isolated unit column with zeros to the left and a previous start in every higher row. `Reduced` allows zero rows. `uniqueForm` chooses the least bad column. Two pivots there must coincide by the higher-row test. Apply `freeColumn` in the available direction otherwise. The [counting detour](../atoms/pivots/lin.pivot.count.yaml) uses this same result with k rows. |
| [First positions](../atoms/pivots/lin.pivot.first.proof.yaml) | Added for #293 outside the study page. `firstPositions` in [PivotPositions](../../lean/Arche/Lessons/Linear/PivotPositions.lean) takes the least row used by a nonzero combination and shows that no other row reaches its pivot column. It covers the zero row space and reduced matrices with different numbers of rows. |
| [LDU uniqueness](../atoms/pivots/lin.pivot.ldu-unique.proof.yaml) and its family | Added for #294 outside the study page. In [LDU](../../lean/Arche/Lessons/Linear/LDU.lean) `ldu_unique` compares DX = YD′ entry by entry and uses invertibility only to cancel. `unitTriangular` supplies the inverses by cancelling the shifted sums, and `ldu_unique_iff` gives the exact condition on D. |
| [Obstruction](../atoms/pivots/lin.pivot.blocked.proof.yaml) and [12.5](../atoms/pivots/x.lin.pivot.swap.solution.yaml) | `noLU` derives a = 0 and xa = 1. `upwards` checks the row changes, the LU identity for the changed matrix, the undo operation on the left factor, the recovered product and the forbidden entry. |
| [Witness](../atoms/pivots/lin.pivot.only.witness.yaml) and [12.6](../atoms/pivots/x.lin.pivot.choice.solution.yaml) | `invisible` checks every x, including both triangular shapes and the diagonal. `twoPairs` specialises to zero and one and separates the factors at index (2,1) in Lean. |
| [Comparison](../atoms/pivots/lin.pivot.compare.proof.yaml) | `contrast` keeps those pairs, verifies the reduced shape and applies `uniqueForm` to an arbitrary competing reduced matrix with mutual row combinations. |

## Continuing assignment

The opening demands are `M035/L.p389-392/row-rules/two-slots`,
`M035/L.p389-392/sign/last-pivot`, `M035/L.p377-380/unique/row-combinations`,
`M035/L.x12.5/obstruction/first-column` and
`M035/L.x12.6/freedom/zero-row`. All await independent review.
Keep all nine passage surveys open at `M035/<unit>/survey/source`.
This is a map of residuals, not an exhaustive disposition of the blocks.

| Unit | Outstanding reading |
| --- | --- |
| L.p377-380 | Column deletion, four augmented-system cases, existence, the canonical form statement and Chapter 11 conventions. |
| L.p381-384 | Permutation decompositions, parity proofs, the examples and selections. |
| L.p385-388 | Products, 11.9–15 including transpose and proofs of the quoted inputs. |
| L.p389-392 | Pairing proof of alternation, elementary matrices and their products, 11.19 proof, multiplicativity and 11.21. |
| L.p393-396 | Finish 11.21, compare multilinear and cofactor constructions and supply their intermediate steps. |
| L.p397-400 | Other rows and columns, 11.29, exercises, leading principal minors and competing conventions. |
| L.p401-404 | Rectangular LU, multipliers, repeated solves, examples and the test for downward reduction. |
| L.p405-408 | 12.4–7 and part 2 of 12.8, on symmetric matrices. Distinguish general LU and LDU from the algorithm. Example 12.7 is false as printed, as the [map](../sources/L.p405-408.ldu.json) explains. Then the transition to congruence and 12.9. Part 1 of 12.8, uniqueness of the factorisation, is drafted in [`lin.pivot.ldu-unique`](../atoms/pivots/lin.pivot.ldu-unique.yaml) (#294). |
| L.p409-412 | Finish diagonalisation, inertia, spectral applications, principal minor tests, examples and the remaining exercises. |

The eighteen starts are L.x11.1–10 and L.x12.1–8.
Keep all parts of 11.1–10, 12.1–4 and 12.7–8 open under
`M035/<exercise>/solve/source`. For the two mapped tasks retain
independent checking and reconciliation with M033/L.p479-482.
L.p409-412 owns both exercise starts. No survey closes here.

Next independent question · `M035/L.x12.4/minor/direction`.
Inspect physical 412, print 409, around y = 290.6–302.5. Test the
word “any” on an upward adjustment against the leading-minor
convention at 400. Determine the correct direction restriction, prove
the repaired statement and audit its uses in 12.4. The exercise
and theorem share a number. Preserve the baseline start locator
until the line split is reconciled. A second unblocked key is
`M035/L.x11.6/skew/characteristic`. Check both implications away
from characteristic two, exhibit the failed implication over the
two-element field and contrast the hypothesis used in our exchange.
Check claims and successors before assigning either.

## Reproduction

Use the [study setup](../study/README.md). From the repository root run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/pivots.test.cjs
python3 tools/source.py L.x12.5
python3 tools/source.py lin.pivot.exchange.proof
python3 tools/source.py lin.pivot.only.witness
python3 tools/work.py coverage --edition L --passage L.p377-380
python3 tools/work.py coverage --edition L --passage L.p389-392
python3 tools/work.py coverage --edition L --passage L.p409-412 --unit L.x12.5
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests/test_pivots.py
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/pivots.lean
```

Append `--copy "$PDF"` to a source query for a matching private edition.
Public use requires no PDF. The writer used an isolated copy of the
pinned Lake cache. No finite replay or learner assessment is claimed.
Independent mathematical, source and teaching review and owner
acceptance remain open.

## Writer checks

The pinned Lean 4.37.0-rc1 build of Arche and both TauCeti targets
passed on the merged revision `af9e241d` including `013ea0f9`.
The public test passed. All fifteen axiom reports listed only
`propext`, `Classical.choice` and `Quot.sound`.
The four coverage records index the ten proof atoms for
[reduced forms](../../commission/coverage/L.p377-380.unique.json),
[row operations](../../commission/coverage/L.p389-392.moves.json),
[the first-column obstruction](../../commission/coverage/L.x12.5.json)
and [the comparison](../../commission/coverage/L.x12.6.json).
The public import also exercises the six solutions and the witness.

## Response to the review of `52c44a41`

After merging `12c39fac`, the rules question introduces the inverse
condition before asking whether it is needed. The solution binds the
two rows and defines D(u, v) even when both hints are skipped.
The comparisons above now identify the two inherited LU arguments.
The separate definition of invertibility keeps the group theorem and
the determinant criterion out of this question.

The catalogue reported 60 drafts, ten exact proof targets and
60 explicit prerequisite lists. Frozen graph and anchor checks passed.
Ten offline Chromium tests passed at 320 pixels, including direct entry
to every question, the rules solution with both hints closed and
keyboard visits to evidence with scripts on and off. Seven focused
Python tests passed, including the definition-only prerequisite and
the current scope of all ten import fingerprints. The Lean source,
public test and pins did not change. The recorded build at
`af9e241d` stands without a new Lean run for this repair.
The full Python suite and fresh independent reading remain open.
