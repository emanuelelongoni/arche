# Which eigenvectors survive a change of field? · M031 · #194

[Try the clock](../study/quarter-turn.html) before reading this guide.
It contains answers. All [41 atoms](../atoms/quarter-turn/) are drafts.

## Reading the route

* Starting cold, write down a candidate direction. Both entries must survive
  the two slot equations. A zero first entry is a useful test of an attempted
  cancellation. After one hint you still have to decide which entries can be
  zero. Compare a different method yourself.
* With eigenvectors familiar, select **I know eigenvectors**. The ground field
  and nonzero requirement remain visible. Neither entry assumes a lesson
  about groups or an earlier performance on the mixer.
* [Exercise 4.9](../study/quarter-turn.html#nine) is also a direct entry.
  It retains the full challenge before hints, the worked proof, the
  separately disclosed printed answer and the additional question.
  Opening that last question reveals the pair. Trying it after seeing
  the pair is practice with help.
* [The report](../study/quarter-turn.html#report) is a new task with a
  repeated object. Its first polynomial calculation can be attempted
  before any solutions are open. Compare changing axes on the
  [rational desks](../study/coordinates.html#desks) with keeping the axes
  and allowing complex coordinates. Open the link in the page and close
  the extra tab to resume the same report. Notes last only in the open
  document. Reloading can lose them. This reader assigns no mastery.

The four entry records with no earlier atom required are explicit
assumptions. [Fields](../atoms/quarter-turn/lin.turn.fields.yaml) supplies
complex arithmetic and real order at the first hint pair.
[The determinant](../atoms/quarter-turn/lin.turn.det.yaml) supplies the
two-by-two convention before exercise 9. Use
[similarity](../atoms/quarter-turn/lin.turn.similarity.yaml) with the
ordinary inverse laws in its second hint, and
[polynomial substitution](../atoms/quarter-turn/lin.turn.minimal.yaml)
with the least-degree uniqueness criterion at the displacement question
and the report. An unfamiliar response needs mathematical reading.

## Edition and ownership

Steven Roman, *Abstract Algebra, Volume 1, Linear Algebra* 2.2.0.
The six public maps use the commissioned L fingerprint. The writer
checked the nine heading positions against that copy, including the
rows of the displayed matrices. The coordinates below give physical PDF,
printed folio and vertical position in points.

| Occurrence | PDF / print / y | Use and boundary |
| --- | --- | --- |
| [M030, (2.70)](../sources/L.p125-128.similarity.json) | 127 / 115 / 457.8 | Earlier definition only. The order of conjugation matters. |
| [Eigenpair](../sources/L.p171-174.line.json) | 171 / 161 / 488.1 | Parts 1, 2 and 4. The suppressed opening folio is inferred from 162 on the next page. |
| [Matrix extension](../sources/L.p175-178.turn.json) | 176 / 166 / 364.9 | Keep the entries fixed. The following example there uses a different matrix. |
| [Determinant convention and Example 4.11](../sources/L.p175-178.turn.json) | 178 / 168 / 72.9 and 534.9 | With columns the top right is +1. Roman supplies the polynomial and spectra. Solving for every complex arrow, splitting one into parts and testing the report are Archē additions. |
| [Multiplicity](../sources/L.p183-186.multiplicity.json) | 183 / 173 / 316.9 | Part 2 only. The two copies concern the characteristic polynomial. |
| [Exercise 4.9 and selected answer](../sources/L.x4.9.json) | 199 / 189 / 197.7 and 466 / 466 / 588.4 | One task. Roman gives the shear then the identity. We reverse the list, expand both checks, verify the repeated eigenvalue and ask a further question. Preserve this answer in M033/L.p463-466. |
| [M033, least polynomial](../sources/L.p281-284.minimal.json) | 284 / 278 / 438.4 | Definition only. The general existence and module arguments stay open. |

The [M029 mixer](../atoms/coordinates/lin.coords.basis.yaml) explains
how to read span. The [M030 comparison](../atoms/linear-maps/lin.maps.directions.yaml)
evaluates one map in two bases over one field. Here the original real
matrix is embedded entrywise and tested over a larger field. No basis
existence argument is required. [M033's shift](../atoms/involution/lin.involution.shift.yaml)
uses characteristic two. Its involution correspondence is no premise
of our real calculation. Keep exercise 7.23 apart from Theorem 7.23
and from exercise 4.9.

The [group factorisation](../atoms/linear/grp.linear.eg-quarter-turn-as-three-transvections.yaml)
prints the clockwise matrix. The [group order example](../atoms/foundations/grp.foundations.eg-quarter-turn-and-shear.yaml)
prints the opposite signs for its rotation and the same shear used
here. Their conclusions concern products and powers. No such conclusion
is imported. The archived crosswalk and pending reference and target
ledgers yielded no matching proof target. The original catalogue identities
stay in place.

## Reconstruct the certificates

Open [QuarterTurn.lean](../../lean/Arche/Lessons/Linear/QuarterTurn.lean)
in namespace `Arche.QuarterTurn`. A column is a function on two indices.
The first entry has index 0. The predicate under each quantifier is
the definition of an eigenpair, including nonzero input. All matrix
identities use actual multiplication, `charpoly` and `minpoly`.
`minpoly.unique` is used only after establishing monicity, substitution
and the lower degree bound.

| Consumer | Named route in Lean |
| --- | --- |
| [The same tick](../atoms/quarter-turn/lin.turn.preserve.proof.yaml) | `tick` evaluates the matrix. `extendTick` compares the two orders on every real input. |
| [Every complex arrow](../atoms/quarter-turn/lin.turn.families.proof.yaml) | `slots` excludes zero before cancellation and substitutes in reverse. `factor` uses i² = −1. `allComplex` retains both directions and both coordinates. `multiple` scales the normalised arrow. |
| [Spectra](../atoms/quarter-turn/lin.turn.spectrum.proof.yaml) | `noReal` uses real order. `both` supplies both normalised witnesses. `fieldSpectra` gives the empty real spectrum and the exact complex membership test. |
| [Real plane](../atoms/quarter-turn/lin.turn.plane.proof.yaml) | `compareParts` applies real and imaginary projections to the i-equation. `planeAgain` identifies east and north, computes their images and writes every real column and its image as combinations. `arrows` assembles the [solution](../atoms/quarter-turn/x.lin.turn.arrows.solution.yaml). |
| [Exercise 9](../atoms/quarter-turn/lin.turn.answer.proof.yaml) | `move` computes the shear. `triangular` handles the arbitrary entry in hint 1. `sameDet`, `conjugate` and `nine` give the determinant and obstruction. The [solution](../atoms/quarter-turn/x.lin.turn.nine.solution.yaml) shares this route. |
| [The repeated root](../atoms/quarter-turn/lin.turn.repeated.proof.yaml) | `repeated` supplies a nonzero vector fixed by both and checks each root multiplicity at 1. |
| [Identity](../atoms/quarter-turn/lin.turn.identity.proof.yaml) and [shear](../atoms/quarter-turn/lin.turn.shear-min.proof.yaml) | `identityMin` uses `positive` to exclude degree zero. `displacement` and `squareZero` follow N twice. `upperRight` excludes all monic linear candidates in `quadraticMin`. `shearMin` applies that test. `shortest` compares [all four polynomials](../atoms/quarter-turn/x.lin.turn.shortest.solution.yaml). |
| [Clock determinant](../atoms/quarter-turn/lin.turn.characteristic.proof.yaml) and [least equation](../atoms/quarter-turn/lin.turn.least.proof.yaml) | `clockDet` expands the two products. `extendDet` compares the coefficient embedding. `twice` uses every input before `clockMin` repeats the lower bound. These formulas work over any field. The spectral conclusion uses the specific fields. |
| [Failed inference](../atoms/quarter-turn/lin.turn.transfer.witness.yaml) and [return](../atoms/quarter-turn/x.lin.turn.report.solution.yaml) | `falseReport` exhibits i as a root after extension and rules out any original real eigenpair. `fieldReport` also supplies both polynomial identities over both fields and the full root test with arrows. |
| [Independent eigenvectors](../atoms/quarter-turn/lin.turn.independent.proof.yaml) | Added for #287 outside the study page. `eigenvectors_independent` in [IndependentEigenvectors](../../lean/Arche/Lessons/Linear/IndependentEigenvectors.lean) takes a dependent subfamily of least size, applies the operator and subtracts a multiple of the relation. It covers the empty family and a single vector. |

## Relay for the continuing assignment

The contribution uses **M031/L.p175-178/turn/columns** and
**M031/L.x4.9/pair/conjugation**. The first includes the first-slot proof,
the plane and the field report. The second includes the selected answer
and the additional displacement exercise. They await independent review.
All eight four-page surveys remain open under M031 with suffix
`/survey/source`. The table names examples of residual work. It does
not disposition unlisted claims, figures, omitted steps or informal tasks.

| Physical PDF key | Remaining demand |
| --- | --- |
| L.p171-174 | Complete the definition, Figure 4.1, the subspace argument, 4.1, Examples 4.2–3 and the similarity diagram and theorem. Check the continuation on 175. |
| L.p175-178 | Finish the prior example and 4.5, inspect the dimension in the example on 176, distinguish matrix and operator extension, prove item 2 of 4.6, that the sum of the eigenspaces is direct ([item 1](../atoms/quarter-turn/lin.turn.independent.yaml) is drafted), and the general characteristic polynomial results 4.9–10. Finish 4.12 on 179. |
| L.p179-182 | Retain the 4.12 backlink. Treat 4.13–15, similarity invariance, the spectrum over extensions, restrictions, reductions and 4.18–19, following the calculation onto 183. |
| L.p183-186 | Finish 4.19 with a backlink. Cover geometric multiplicity, the bound in 4.20, trace and determinant, both directions under scrutiny in spectral mapping, and Examples 4.27–28. |
| L.p187-190 | Prove 4.29, track the closure hypothesis, commuting families, 4.32–33 and diagonalisation through 4.37 and its continuation on 191. |
| L.p191-194 | Keep the 4.37 backlink. Cover spectral mapping in the diagonal case, the matrix test and examples, including the actual three-dimensional Example 4.47. Start the spectral resolution argument. |
| L.p195-198 | Finish the resolution with a backlink, cover 4.48–53 and functional calculus, preserving the omitted verification. Reconcile exercise starts L.x4.1–5. |
| L.p199-201 | Keep L.x4.6–8 and L.x4.10–28 open, including all parts of 21 across pages, the trace problems, the disk argument and the sketch. Link 9 to this contribution. |

Of the 28 numbered starts, only **L.x4.9** is mapped here. The other
27 retain every part and any matching answer. On the M033 side, compare
the remaining odd labels 1–7 on PDF 466, 11–19 on 467 with the continuation
of 19 on 468, 21–25 on 468 and 27 on 469. Inspect the figure numbering
and the mathematical correspondence before assigning any answer.

**Next independent task** · `M031/L.x4.14/square/inverse`, physical 199,
printed 189, y = 372.4. Keep both parts. Starting from a real operator
squaring to minus the identity, rule out every real eigenvalue and
construct the inverse for each real shift. Check both products and
nonvanishing of the denominator without adding finite dimensionality.
The column proof above treats one matrix only. A second independent
start is `M031/L.x4.8/nonreal/real-spectrum` at y = 185.7 on the same
page. Exhibit a nonreal matrix and check the whole spectrum. Check
claims and existing successors before assigning either.

## Reproduce

From the repository root with PyYAML, jsonschema, pytest, Playwright and
its Chromium installed, run the following. Add `--copy "$PDF"` to a
source query for a local copy of the exact edition. The study page and
the public reports do not require one.

```sh
node --test tests/quarter-turn.test.cjs
python3 tools/source.py L.p175-178.turn
python3 tools/source.py lin.turn.families
python3 tools/source.py L.x4.9.answer
python3 tools/work.py coverage --edition L --passage L.p175-178 --unit L.p175-178
python3 tools/work.py coverage --edition L --passage L.p199-201 --unit L.x4.9
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/quarter_turn.lean
```

Writer run at `fd1b8326`, integrating `3e003341`, on Lean 4.37.0-rc1
with the matching pinned cache copied into this checkout. The aggregate
and both TauCeti targets passed, followed by the
[public import](../../tests/quarter_turn.lean). All seventeen axiom
reports list only `propext`, `Classical.choice` and `Quot.sound`.
The [clock](../../commission/coverage/L.p175-178.turn.json) and
[exercise](../../commission/coverage/L.x4.9.json) fingerprints cover the
ten proof atoms. The public test also checks solutions, witness and joins.
There is no separate finite replay. Independent mathematical, source and
assembled teaching readings and owner acceptance remain open.

## Response to the independent reading of `8ab32b6a`

The report now obtains the roots by applying `factor` to the quadratic
computed by `clockDet`. It uses `both` for the two columns. The general
root correspondence in Theorem 4.10 remains open. The complex column
proof uses cancellation, i² = −1 and the zero product rule. Real order
enters `noReal`.

Opening the selected answer first now identifies the two machines and
names the disclosure with the calculations. The browser test takes that
route with scripts enabled and disabled at 320 pixels. The fingerprint
for `lin.turn.families.proof` was refreshed after correcting its
prerequisite reason. The target, Lean module, public import and pins
match the recorded run at `fd1b8326` byte for byte. No new build is
claimed. The repair awaits a fresh independent reading.
