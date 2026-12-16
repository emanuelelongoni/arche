# Can one meter carry the signal? · M036 · #199

Try [the cable](../study/singular.html#meter) before reading on.
This guide contains solutions.

## Reading the declarations

In [Singular.lean](../../lean/Arche/Lessons/Linear/Singular.lean),
namespace `Arche.Singular`, use indices from zero. The study page numbers
positions from one. The real dot product is written `⬝ᵥ`. Read `inputSign`
for the deduction from the top row, then `readFirst` and `outputSign`
for the matching sign in the other room.

## Where to start

* [The cable](../study/singular.html#meter) assumes ordinary real arithmetic.
  Set one control to one and the others to zero before asking for help.
  The first hint keeps the common arrow open and links to the M032 rail
  problem. Close that tab to finish the same attempt. The second offers
  an unnormalised arrow. **I know dot products** skips the reminder.
  Ask which length each factor of five paid for.
* [Two sets of axes](../study/singular.html#bases) starts afresh with both
  rows and the shape and order of all three matrices. Try changing just
  the two silent input axes. Read the solution to test an arbitrary
  proposal and then explain the difference between changing one leading
  sign and changing both. This repeats the cable's object. Seeing that
  calculation gives help with this exercise.
* [Whole clicks](../study/singular.html#grid) uses the same rows with a
  linked pair of controls. There is no assumption of a linear reading
  function in the failed test. Compare an unfamiliar repair by checking
  its values, integrality and length. Return to the original controls
  to identify the step at which dividing by five was allowed.

The three tasks are original. Start directly at any question or open a
solution without opening the hints. Each disclosure is separate. Notes
are private to the open document, editable and ungraded. There is no
saved history or claim about mastery. With scripts disabled, native
disclosures still work and browser Find may open an answer.

## Interpretation and correspondence

All [38 atoms](../atoms/singular/) are drafts. The only matrix classified
is the real map from three coordinates to two with rows (9,12,0) and
(−12,−16,0). The [public import test](../../tests/singular.lean) checks
the tensor and images, the two full drawings, the arbitrary ordered
criterion, the integral failure and both repairs. Its import of Arche
also brings in the earlier linear algebra proofs.

| Consumer | Route and scope |
| --- | --- |
| [Common reading](../atoms/singular/lin.singular.response.proof.yaml) | `split` factors both rows. `units`, `reading` and `amplify` account for both lengths. `signal` retains both expressions, both unit tests and positivity. |
| [Rank and kernel](../atoms/singular/lin.singular.line.proof.yaml) | `hit` sends the first unit arrow. `oneLine` exhibits a preimage of every multiple, and proves both implications of the silence test. Rank one means precisely this whole image line with nonzero direction. |
| [Tensor](../atoms/singular/lin.singular.tensor.proof.yaml) and [meter solution](../atoms/singular/x.lin.singular.meter.solution.yaml) | `meter` is an actual linear functional. `recover` evaluates its simple tensor with the output 25u under Mathlib’s `dualTensorHom_apply`. `link` assembles these checks for arbitrary input and proposed output. We quote the evaluation rule and make no claim of a general isomorphism. |
| [Sufficiency](../atoms/singular/lin.singular.choices.proof.yaml) | `Frame` records both inverse identities. Use the orthonormal matrix criterion as given. `entry` leaves one term, `outer` matches all six entries and `complete` admits any completion for either matched sign. |
| [Changed columns](../atoms/singular/lin.singular.fixed.witness.yaml) | `frames` tests the four square arrays by row and column products. `alternatives` applies `complete` twice, comparing the third coordinate of the second input and the first coordinate of the second output. |
| [Necessity](../atoms/singular/lin.singular.classify.proof.yaml) and [basis solution](../atoms/singular/x.lin.singular.bases.solution.yaml) | `diagonal` changes coordinates. `separated` factors each entry. `silent` uses equal cross products, order and nonnegativity. `unitFirst` and `lengths` justify both comparisons. `forced` handles both signs. `drawings` gives the two witnesses and the full equivalence for arbitrary real frames and candidate values. |
| [Restriction](../atoms/singular/lin.singular.integer.proof.yaml) | `restrict` evaluates the original real matrix at every linked integer input. `grid` checks the module laws directly. `integer` includes the formula, addition and scaling. |
| [Failure](../atoms/singular/lin.singular.normalise.witness.yaml) | `twoSquares` needs only one click to force two nonzero integer entries. `obstruction` rules out a fixed unit integer pair for every integer-valued function on the dial. |
| [Repairs](../atoms/singular/lin.singular.repairs.proof.yaml) and [workshop solution](../atoms/singular/x.lin.singular.grid.solution.yaml) | `repairs` checks the two responses, keeping the reading 5n integral before casting it to the reals. `workshop` assembles all parts. |

### Boundaries with earlier work

Use [M030's linear functional](../atoms/linear-maps/lin.maps.functional.yaml)
and [the algebraic dual](../atoms/cat-bidual/cat.bidual.dual.yaml).
A covector evaluates a vector. No evaluation into a bidual, pullback
functor or general identification of a space with its dual is required.
The tensor convention puts the covector first. The reader can attempt
the concrete cable problem without that notation.

[M030's basis comparison](../atoms/linear-maps/lin.maps.directions.yaml)
concerns two input expansions. Here both rooms change basis. The
[coordinate convention](../atoms/linear-maps/lin.maps.coordinates.yaml)
and [finite product](../atoms/pivots/lin.pivot.product.yaml) apply.
Use [M032's real pair](../atoms/rail/lin.rail.real.yaml), extended by
one summand for triples. The real dot product is symmetric. The optional
[rail detour](../study/rail.html#line) also treats complex inner products.
No complex adjoint or closest-point result enters this computation.
M034's eigenbasis concerns endomorphisms. The two sets of axes here
belong to different spaces.

The [transvection proof](../atoms/linear/grp.linear.transvection-properties.proof-adapted-basis.yaml)
uses a related vector and functional, with a square-zero condition on an
endomorphism. That condition is outside this rectangular problem.
The [series examples](../atoms/series/grp.series.eg-modules.yaml) concern
subgroups and simplicity. Neither the live targets nor the archived
crosswalk and unresolved ledgers supplied an exact SVD target. No
inherited IDs or active neighbouring claims were reassigned.

## Sources and continuation

Steven Roman, *Abstract Algebra*, volume 1, *Linear Algebra* 2.2.0.
The three source files carry the edition fingerprint. The writer checked
the five locations against the supplied copy. Coordinates in the last
column are points from the top of the PDF page.

| Occurrence | PDF / print | y |
| --- | --- | ---: |
| [Change of bases](../sources/L.p417-420.singular.json), matrix discussion after Theorem 13.7(4) | 417 / 415 | 331.3 |
| Theorem 13.8, ordered diagonal, left and right columns and following remark | 418 / 416 | 72.9 |
| [Tensor product and pairing](../sources/L.p425-428.tensor.json), before Theorem 14.12 | 425 / 424 | 465.3 |
| Elementary tensor notation after the proof | 426 / 425 | 195.3 |
| [Module of tuples](../sources/L.p429-432.grid.json), Example 15.1(2) | 432 / 431, folio inferred from 433 | 608.5 |

Roman writes the output and input matrices as V and U respectively in
Theorem 13.8. Here use Q and P, with real transpose. Keep the zero among
the two singular values. The proof by cross products and the cable,
the evaluation on the dual and the integer constraint are Archē additions.
The general proof by spectral theory and Roman’s worked matrix remain
separate. No numbered exercise or printed solution is claimed here.

The bounded keys are **M036/L.p417-420/singular/one-meter**,
**M036/L.p425-428/tensor/evaluate** and
**M036/L.p429-432/grid/one-click**. They mark only the named applications.
Keep all seven **M036/L.p…/survey/source** units open. The following
table names work still to do, including continuations over boundaries.
Retain all other occurrences, figures, omitted steps and subparts.

| Physical key | Continuing work |
| --- | --- |
| L.p413-416 | Polar decomposition and its hypotheses, uniqueness, singular values, Figure 13.1 and Theorem 13.7 onto 417. Check definiteness in the presence of a kernel and the ordering and indexing in part 4. |
| L.p417-420 | Keep the 13.7 backlink. Treat general matrix existence, reconcile the input/output labels with 13.8, finish Example 13.9, and check the shape of the rectangular pseudoinverse in 13.10. Preserve L.x13.1–6, including the rest of 6 on 421. |
| L.p421-424 | Follow 13.6 back to 420. Preserve L.x13.7–8, checking the extra zero multiplicities in rectangular block examples. Reconstruct the chapter 14 motivation, examples, Theorem 14.7 and Figure 14.1. |
| L.p425-428 | Basis construction, Theorem 14.12, four universality uses with Figures 14.2–4, 14.17–18, elementary tensors and testing vanishing across 428–429. |
| L.p429-432 | Follow that test back to 428. Complete 14.20–21 including the quotient argument and Figure 14.5. Preserve L.x14.1–8 and all hints. Recover the module conventions and examples continuing onto 433. |
| L.p433-436 | Keep the Example 15.1 backlink. Submodule tests, generation, independence and torsion, bases, examples and the endomorphism-ring construction continuing onto 437–438. |
| L.p437-438 | Finish that construction, check sidedness, preserve the summary of possible failures and L.x15.1–7. |

All 23 starts remain under **M036/L.x…/survey/source**, with their
original physical positions in [starts.csv](../../commission/starts.csv).
Coordinate with M033 on selected solutions for 13.1,3,5,7 on 482–483,
14.1,3,5,7 on 483–484 and 15.7 on 484. Confirm exact correspondence,
including the pseudoinverse request in 13.5, before supplying any
verdict. The present grid problem does not solve 15.4.

Next independent task **M036/L.x14.1/scalars/bilinearity**, PDF 431,
print 430, y = 377.7. Preserve the two pairs in ℝ³, prove the exact
tensor equality by moving scalars through each slot, compare the selected
answer across 483–484 and give a fresh transfer with one altered factor.
Another start is **M036/L.x15.4/bases/divisibility**, PDF 438, print 437,
y = 406.2. Classify both independent subsets and bases in the integer
module, checking the empty-set convention. Check live claims and any
successor before assigning either.

## Reproduce

From the repository root with PyYAML, jsonschema, pytest and the
[offline Playwright setup](../study/README.md#reproduce-the-checks),
run the following. The source commands also accept `--copy "$PDF"`
when the exact edition is available locally.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/singular.test.cjs
python3 tools/source.py L.p417-420.singular
python3 tools/source.py lin.singular.tensor.proof
python3 tools/source.py L.p429-432.grid
python3 tools/work.py coverage --edition L --passage L.p417-420
python3 tools/work.py coverage --edition L --passage L.p425-428
python3 tools/work.py coverage --edition L --passage L.p429-432
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests/test_singular.py
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/singular.lean
```

Writer run at `ad41eb6f` on integration `f3b71e6d`, Lean 4.37.0-rc1.
The project and both TauCeti targets built with a private copy of
the matching pinned cache. The public import passed and all thirteen
axiom reports listed only `propext`, `Classical.choice` and `Quot.sound`.
The [cable](../../commission/coverage/L.p417-420.singular.json),
[tensor](../../commission/coverage/L.p425-428.tensor.json) and
[grid](../../commission/coverage/L.p429-432.grid.json) records fingerprint
the seven statement proofs. Solutions and witnesses are checked in the
public import too. Subsequent source locations, prose and prerequisite
edits include the read capabilities on the image statement and arbitrary
completion proof. The Lean module, public import and pins are unchanged.
There was no separate finite replay. Independent mathematical, source
and assembled teaching review and owner acceptance remain open.
