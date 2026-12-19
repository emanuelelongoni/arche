# How many steps to silence? · M034 · #197

[Try the sealed recorder](../study/channels.html) before reading on.
This guide includes the answers. All [61 atoms](../atoms/channels/) are drafts.

## Opening demands

* `M034/L.p370-373/zero-blocks/coordinates` uses coordinates that exist by
  hypothesis. We need their rule for one tick. We never need to find them.
* `M034/L.p370-373/size-symbol/first-drop` tests the printed convention
  against an actual kernel calculation.
* `M034/L.p370-373/equal-labels/second-kernel` holds both the characteristic
  polynomial and the first nullity fixed.
* `M034/L.p314-317/normal/eigenspaces` constructs an orthonormal eigenbasis
  for a complex normal operator and returns to the seven-slot reading.

## Reading routes and previous work

Try the three problems in order or enter directly. Everything works
from the checkout without a server or a copy of the book. Each question
has two separately addressable hints, a worked answer and an editable
attempt. Keep the tab open. Reloading can lose the notes. When scripts
are disabled browser search can reveal closed disclosures. There is
no grading or inference of mastery.

1. [Sealed recorder](../study/channels.html#report). Read a shift on a
   row of numbers. The long route explains a kernel dimension as a
   count of free coordinates. The short route retains the notation.
   The first hint isolates a row. The second asks what just became
   free. Look for an answer that gives column heights as lengths.
   The diagram checks both readings. The source discrepancy has
   its own disclosure so that it cannot answer the question first.
2. [Two boxes](../study/channels.html#pair). The divider is part of
   each input. A direct entrant gets the full rule and the allowed
   nilpotent polynomial fact. Compare the first two powers, including
   the tempting tie at tick one. The second hint supplies the method
   without the arithmetic. This reuses the counting move.
3. [Normality test](../study/channels.html#normal). Read the first
   dimension and the fourth power without assuming any prior calculation.
   The two hints concern different hypotheses. Open the power argument
   without the spectral proof or try the latter for itself. Come back
   to the initial report and explain which measurement exposes the error.

The entry assumptions include field arithmetic, linearity and finite
coordinates. For the last problem add polynomials, orthogonality and
the definition of the adjoint. The proofs use the stated background
results. Links to the mixing desks, the projection exercise and two
clock problems are optional. Close those tabs to resume the same attempt.

* M029 [basis](../atoms/coordinates/lin.coords.basis.yaml) and M030
  [coordinates](../atoms/linear-maps/lin.maps.coordinates.yaml) supply
  the two descriptions of a vector. No basis extension is needed.
* M031 [Exercise 4.9](../atoms/quarter-turn/lin.turn.answer.yaml)
  distinguishes a real shear from the identity by conjugation. Here
  even the first nullities coincide. Reuse the characteristic and
  minimal polynomial conventions and the eigenvector definition.
* M032 [adjoint](../atoms/rail/lin.rail.adjoint.yaml) and
  [slot rules](../atoms/rail/lin.rail.slots.yaml) agree with the
  [earlier group convention](../atoms/linear/grp.linear.positive-definite-inner-product.yaml).
  M033 [square-zero shift](../atoms/involution/lin.involution.shift.yaml)
  has a characteristic-two hypothesis for its change of variables.
  Our count takes the nilpotent operator directly.
* At the adjoint step use the existing
  [commuting-map technique](../atoms/techniques/tech.eigenspaces-of-commuting-maps-are-invariant.yaml).
  Carrying an eigenspace into itself leaves room for movement within it.
  The self-pairing of the error supplies the stronger scalar conclusion.
  Apply the [eigenvalue theorem](../atoms/linear/grp.linear.eigenvalue-over-algebraically-closed-field.yaml)
  on the missing part and
  [orthogonal decomposition](../atoms/linear/grp.linear.orthogonal-complement-decomposition.yaml)
  to finish. These are quoted results. Their existing proofs have their
  own evidence obligations.
* In the prior catalogue, archived crosswalk and pending ledgers the
  [unipotent blocks](../atoms/linear/grp.linear.eg-orders-of-jordan-blocks.yaml)
  concern group order. The
  [Fitting decomposition](../atoms/series/grp.series.fitting-decomposition-of-a-linear-map.yaml)
  separates the eventual image from the eventual kernel. The
  [abelian count](../atoms/abelian/grp.abelian.subgroup-and-quotient-types.proof-kernels-and-images-of-powers.yaml)
  uses cardinalities for successive torsion subgroups. None supplies the
  recovery proof for the operator here. No historical target was replaced.

## Which words belong to the book?

Steven Roman, *Abstract Algebra*, vol. 1 *Linear Algebra* 2.2.0.
The L fingerprint matched the supplied 496-page edition. The locators
give one-based PDF page, printed page and vertical offset in points.
The chapter conventions on PDF 306 and 340 limit the default fields
to ℝ and ℂ and the relevant spaces to finite dimension.

| Source record | PDF / print / y | Scope |
| --- | --- | --- |
| [Normality](../sources/L.p310-313.normal.json) | 312 / 307 / 640.9 | Operator clause of the definition before Theorem 8.9. |
| [Spectral theorem](../sources/L.p314-317.eigenbasis.json) | 314 / 309 / 404.3 | Theorem 8.11, 2(a) ⇒ 2(c), specialised to ℂ. Archē supplies a proof via eigenspaces. Roman’s argument uses Schur forms. |
| [Two steps](../sources/L.p322-325.orthogonal.json) | 324 / 319 / 490.4 and 325 / 320 / 137.2, 289.6 | Read normality from the introduction to Theorem 8.29. The header does not repeat it. Take part 6 forward only and part 8 over ℂ. For #291 the map also records part 3 and both directions of part 6. |
| [Block convention](../sources/L.p366-369.channels.json) | 368 / 363 / 273.3 and 369 / 364 / 281.9 | Equation (9.62) and Theorem 9.63. Use the reversed chain order giving ones above the diagonal. Splitting permits Jordan form in the cited theorem. Its existence proof remains open here. |
| [Nullities](../sources/L.p370-373.count.json) | 371 / 366 / 411.7 and 372 / 367 / 139.1, 418.9 | Movement before (9.66), sum (9.67) and first difference. We count free coordinates in a linear model instead of expanding a weighted sum. |
| [Notation](../sources/L.p370-373.count.json) | 372 / 367 / 270.9, 606.1 and 373 / 368 / 170.3 | The printed strict comparison, the subtraction and Theorem 9.68. Keep the diagnostic and correction separate. |

**Discrepancy.** The [first definition](../atoms/channels/lin.channels.legend.yaml)
counts sizes below k. The subtraction at the foot of the same page
counts lengths reaching k and ending there. Their conjunction yields
the [literal test](../atoms/channels/lin.channels.literal.yaml).
At k = 1 on rows 4, 2 and 1 we have zero lengths below 1 and one
length equal to 1. The [witness](../atoms/channels/lin.channels.literal.witness.yaml)
checks the first drop equals one. In the
[proposed reading](../atoms/channels/lin.channels.repair.yaml) use exact
sizes for the coefficients of the weighted sum and the subtraction.
Hold the eigenvalue index r fixed. Use k in the block size and range of
Theorem 9.68, leaving m for the number of eigenvalues. The weighted-sum
derivation for all eigenvalues, the index changes on page 367 and
the downstream uses in Example 9.69 and exercises still need their own
reconstruction. The checked repair below concerns blocks at zero.

## Proof correspondence

[Channels.lean](../../lean/Arche/Lessons/Linear/Channels.lean) uses
`Arche.Channels`. The [public import](../../tests/channels.lean)
checks the full project together with the two TauCeti examples.
Numbers in the lesson start at one. A position j corresponds to
Lean index j − 1. Threshold k corresponds to Lean’s k + 1 in the
statements that range over positive thresholds. Empty rows are harmless
in the general formulas for positive sizes. The tasks use positive lengths.

| Consumer | Checked steps |
| --- | --- |
| [Iteration](../atoms/channels/lin.channels.iterate.proof.yaml) | `iterate` works from the one-step rule on a linear equivalence e. The induction moves the output index before invoking the hypothesis. |
| [Dimension](../atoms/channels/lin.channels.count.proof.yaml) | `silent` checks both directions, including retrieving a later entry k positions back. `freeSlots` restricts and pads, proving linearity and both inverse equations. `count` uses invariance of dimension and dimensions of finite products. |
| [Gains](../atoms/channels/lin.channels.rises.proof.yaml) and [drops](../atoms/channels/lin.channels.drops.proof.yaml) | `rises` adds a 0 or 1 contribution for each row. `drops` partitions the indicators and gives an actual filtered cardinality. |
| [Signed form](../atoms/channels/lin.channels.twice.proof.yaml) | `signKernel` treats both parities. `twiceMiddle` bounds the minima and tail counts before rearranging the natural-number differences. |
| [Report](../atoms/channels/x.lin.channels.report.solution.yaml) and [witness](../atoms/channels/lin.channels.literal.witness.yaml) | `recover` checks all positive sizes, using the vanishing fourth power to cover the tail. `tick` is a linear map. `stop` uses the row bound. `totals` specialises the kernel count to identity coordinates. `runningTotals` checks the actual recorder. `firstDrop` compares the two readings of the printed symbol on that operator. |
| [Two boxes](../atoms/channels/x.lin.channels.pair.solution.yaml) and [witness](../atoms/channels/lin.channels.label.witness.yaml) | `first` and `second` use the displayed rows as their types. `polynomial` applies Mathlib’s `IsNilpotent.charpoly_eq_X_pow_finrank` after the power bound. `twins` gives A³ = B² = 0, both polynomials t⁴, first nullities 2 and second nullities 3 and 4. |
| [Splitting](../atoms/channels/lin.channels.power.proof.yaml) | `splitPower` substitutes into the power, invokes `minpoly.dvd` and applies `Polynomial.Splits.of_dvd` to a nonzero split power. |
| [Adjoint](../atoms/channels/lin.channels.adjoint.proof.yaml) and [separation](../atoms/channels/lin.channels.separate.proof.yaml) | Read ⟨x,y⟩ as `inner ℂ y x`. `onEigen` puts the error back in the same eigenspace and tests its inner product with itself. `separate` cancels the nonzero difference of distinct eigenvalues. |
| [Complement](../atoms/channels/lin.channels.fill.proof.yaml) and [basis](../atoms/channels/lin.channels.spectral.proof.yaml) | `fill` checks invariance, applies `Module.End.exists_eigenvalue` over ℂ to a putative nonzero restriction, then uses disjointness. `orthonormal` applies the internal orthogonal sum criterion and takes a subordinate orthonormal basis. |
| [Test](../atoms/channels/x.lin.channels.audit.solution.yaml) | Use `splitPower` before assuming normality. In `returnToReport` choose the basis, take fourth powers on each eigenvector, force each eigenvalue to zero, then use agreement on a basis. The kernel dimension is 7, excluding 3. |
| [Equal norms](../atoms/channels/lin.channels.equal-norms.proof.yaml) and [conjugate eigenvalues](../atoms/channels/lin.channels.conjugate.proof.yaml) | Added for #291 outside the study page. `equalNorms` and `conjugate` in [NormalEigenvectors](../../lean/Arche/Lessons/Linear/NormalEigenvectors.lean) cover real and complex scalars and use `Arche.Lessons.Linear.NormalEigenvectors`. The second applies the first to T − λI and proves both directions, the kernels and the spectrum. |

## Continuing assignment

Keep all 18 passage surveys open as `M034/<unit>/survey/source`.
The survey still needs an itemised account of each occurrence.

| Unit | Outstanding work |
| --- | --- |
| L.p306-309 | Motivation, unitary similarity, 8.1–4, orthonormal coordinates and linear deflation. |
| L.p310-313 | Schur theorem, Example 8.8, triangular normal matrices, 8.9 and Figures 8.3–4. |
| L.p314-317 | Both directions of 8.10–11 on the printed route, real nonsplit case, deflations, 8.12. |
| L.p318-321 | Invariant real planes, 8.17, real Schur forms and the argument through 8.24. |
| L.p322-325 | Quasidiagonal forms, tables, 8.25–28, inspect 8.29 hypotheses. Part 3 without the equality of ranks, and part 6 in both directions, are drafted in [equal norms](../atoms/channels/lin.channels.equal-norms.yaml) and [conjugate eigenvalues](../atoms/channels/lin.channels.conjugate.yaml) (#291). Parts 1, 2, 4, 5 and 7, the ranks in 3 and the printed proof of 8 remain. |
| L.p326-329 | Finish 8.29, special normal operators, 8.30–31 and unitary operators. |
| L.p330-333 | Split and nonsplit characterisations, positive operators and square roots through 8.37. |
| L.p334-337 | Finish square roots, compare unitary similarity over both fields and inspect exercise starts 1–10. |
| L.p338-341 | Finish chapter 8 tasks. Open canonical forms, normal case. The cyclic subspace, the evaluation map at a vector and the quotient by the annihilator are drafted in [the image](../atoms/cyclic-spaces/lin.cyclic.image.yaml) and [the quotient](../atoms/cyclic-spaces/lin.cyclic.quotient.yaml) (#292, [map](../sources/L.p338-341.cyclic.json)). The cyclic basis with the dimension and the companion matrix in Theorem 9.1 remains. |
| L.p342-345 | Cyclic properties, operator modules, isomorphisms and coordinate map. |
| L.p346-349 | Annihilators, primary summands, Lemma 9.12 and witness argument for 9.14. |
| L.p350-353 | Complete cyclic decomposition, 9.28 and examples 9.30–32. |
| L.p354-357 | Elementary divisors and similarity, nonderogatory matrices, companion forms. |
| L.p358-361 | Invariant factors and both versions of rational canonical form. |
| L.p362-365 | Rational examples, invariance, extension of scalars and polynomial matrices. |
| L.p366-369 | Smith reduction, Jordan basis construction, 9.63 including similarity, begin 9.64. |
| L.p370-373 | Finish 9.64, multiplicities, general shifted nullities, trace repairs through the printed derivation and Example 9.69. Inspect exercise 1. |
| L.p374-376 | Inspect exercises 2–22 and the Part IV transition. Check 9.20(b) against the printed basis order. |

Keep all 53 exercise starts and every subpart under their original
`M034/L.x8.1` through `M034/L.x8.31` and `M034/L.x9.1` through
`M034/L.x9.22` keys. These three original tasks consume no numbered
exercise. M033 owns the selected answers on PDF 475–480. Align by
argument before sharing.

**Next independent task** · `M034/L.x8.7/normal/example`, PDF 337,
print 332, y = 603.5. Exhibit a normal operator which is neither
self-adjoint nor unitary. Check all three conditions and compare
the selected response on PDF 477 at y = 78.9.
Another start is `M034/L.x9.21/form/shift`, PDF 375, print 370,
y = 484.5. Read the matrix directly, justify its Jordan form and
check the powers after shifting by the eigenvalue. Check active claims
and successors before opening either follow-up.

## Reproduce

From the repository root, with the [preview dependencies](../study/README.md)
and PyYAML, jsonschema and pytest installed, run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/channels.test.cjs
python3 tools/source.py L.p370-373.count
python3 tools/source.py lin.channels.literal.witness
python3 tools/source.py lin.channels.spectral
python3 tools/work.py coverage --edition L --passage L.p370-373 --unit L.p370-373
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests/test_channels.py
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/channels.lean
```

Writer checks used Lean 4.37.0-rc1 with an isolated clone of the
pinned Lake cache. The build and import passed at `d2681dbe`, including
integration `9c7df140`. All 22 axiom reports listed only `propext`,
`Classical.choice` and `Quot.sound`. The [count](../../commission/coverage/L.p370-373.count.json),
[power](../../commission/coverage/L.p366-369.channels.json),
[orthogonality](../../commission/coverage/L.p322-325.orthogonal.json) and
[basis](../../commission/coverage/L.p314-317.eigenbasis.json) records
scope the twelve proof imports. The public Lean test also covers
all solutions and both witnesses. No finite replay is claimed.

The writer checked all five source maps against the supplied edition.
The catalogue reported 57 drafts and 12 exact proof targets. Frozen
graph and anchor checks passed. Five Python tests cover provenance,
prerequisites and proof records. Eight offline Chromium tests at 320
pixels exercise the tasks and return from evidence with notes intact.

Independent mathematical, source and teaching review on the proposed
revision remains open, as does owner acceptance.
