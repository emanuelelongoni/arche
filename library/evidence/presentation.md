# Where can you walk?

M053 · [#216](https://github.com/emanuelelongoni/arche/issues/216)
under [#170](https://github.com/emanuelelongoni/arche/issues/170) ·
[Walk](../study/presentation.html#walk) · [Gear](../study/presentation.html#gear) ·
[Blueprint](../clusters/presentation.json) · [Drafts](../atoms/presentation/).

## Ways in

Start at the walk with signed integer arithmetic and remainders.
Keep the question of reaching (8,12) open. A vertical move simplifies
one axis. The other move still changes both entries. This gives
the change of output basis a job. Compare the two proposed destinations
only after finding a label that works everywhere. Someone who already
knows quotient groups can skip the longer explanation and keep the
column convention, both directions of the colour test and the
first isomorphism theorem.

The [mixing desk](../study/coordinates.html#desks) practises recovering
inputs over a field. Close it to resume the walk. What if recovery
requires a fraction? Try the pen problem directly. It needs rational
arithmetic and dimension two for the full rational plane. The second
problem shares the remainder calculation with the first. Its new
demand is to test the change of scalars. No previous attempt is assumed.
Keep notes in the open tab or on paper. There is no automatic grading
or durable history. Native disclosures work without scripts, though
browser Find can then reveal an answer.

## Locate the argument

[The public map](../sources/A.p368-371.presentation.json) uses the matched
corrected reprint. Read coordinates as physical PDF page, printed page,
then top of the initial span in points. The opening key is
`M053/A.p368-371/presentation/two-shears`.

* `A.p340-343` · VI §2.2, Definition 2.4 at 342 / 319 / 361.6.
  The computation at 343 / 320 / 91.3 leads to Proposition 2.5
  at 325.1. Our S converts new inputs to old, our T old outputs to new.
  These play the roles of the right and left multipliers respectively.
* `A.p364-367` · VI §4.2, Definition 4.7 and the cokernel reading
  at 365 / 342 / 467.7 and 535.4. Use only a presentation by a map
  between integer planes. VI §4.3 starts at 367 / 344 / 570.9.
* `A.p368-371` · VI §4.3 after Lemma 4.12 at 368 / 345 / 396.9.
  Apply the equivalence implication with explicit maps on classes.
  Take only two shear operations from Proposition 4.13 at
  369 / 346 / 91.2 and the equivalence argument at 216.9.
  The walk and the pen are original. Neither replaces the printed
  three by two example at 363.3 or uses unit deletion.

## Existing work

The live atoms for M029 `999a5178`, M030 `3ff5bfaa` and M087
`9ea451a2` matched the respective clusters at `d0db9dd1`.

* [M029](../atoms/coordinates/lin.coords.basis.yaml) and
  [M030](../atoms/linear-maps/lin.maps.directions.yaml) discuss coordinates
  over a field. Use the field conventions for the rational test only.
  Over ℤ use [integer bases](../atoms/abelian/grp.abelian.free-abelian-group.yaml),
  [M050 linear maps](../atoms/balance/mod.balance.linear.yaml) and
  [M087 integer multiples](../atoms/board-factors/grp.factors.integers.yaml).
  M050 labels a quotient **inside a kernel**. Here we quotient the
  whole target. A composition series and the simplicity test are
  unnecessary.
* [The group convention](../atoms/abelian/grp.abelian.relation-matrix.yaml)
  takes row combinations. Our matrix is asymmetric. Transpose it
  before using that convention. [The diagonal theorem](../atoms/abelian/grp.abelian.quotient-from-the-diagonal.yaml)
  handles rectangular matrices and free parts. Our two remainders
  only treat diagonal entries 2,n with n positive.
  [The existing worked pair](../atoms/abelian/grp.abelian.eg-two-relations-c2-x-c10.yaml)
  has rows (2,4),(6,2). Its answer C₂ × C₁₀ also occurs in the pen
  problem, with a different presentation. [Invariant factors](../atoms/abelian/grp.abelian.invariant-factors.yaml)
  supplies the divisor chain convention in part 2. No general
  classification, uniqueness or Smith algorithm is inferred.
* The archived crosswalk, live group IDs and pending ledgers gave
  no matching claim for these walks or the doubling witness. Leave
  all inherited proof targets and statuses in place.

## Continuing keys

I matched all 135 `A.xVI.<section>.<number>` entries in
[the ledger](../../commission/starts.csv) against the edition by
exercise number, page and top coordinate. The seven section counts
are 20, 19, 20, 17, 17, 22 and 20. The other 25 numbered headings
in that scan were subsection titles. Retain all starts and all 20
four-page blocks from `A.p328-331` to `A.p404-407` under
`M053/<unit>/survey/source`. These readings are partial.

1. Next take `M053/A.xVI.4.16/cokernel/direct-sum` at
   372 / 349 / 362.6. Construct the comparison on quotient classes
   for both maps and prove that the two directions are inverse.
   The proof of Lemma 4.12 on PDF 368 refers the reader to this
   exercise. Preserve that dependence in the lemma's proof.
2. `M053/A.p368-371/example-4.14/delete-unit` should recover the
   question on 368 and the worked reduction on 369. Check the
   unit deletion argument separately and keep the free summand.
3. `M053/A.xVI.4.11/presentations/abelianisation` at
   371 / 348 / 361.4 needs the comparison with II §8.2.
   Coordinate with M086. `M053/A.xVI.2.19/abelian/diagonalise`
   at 350 / 327 / 91.2 calls for the full finitely generated
   result by Proposition 2.11. Reconcile this with the abelian
   catalogue and M080 before sharing any proof.

## Certificate route

Read the [source](../../lean/Arche/Lessons/Presentation.lean)
and the [public tests](../../tests/presentation.lean) in namespace
`Arche.Presentation`. Every matrix acts on pairs. A column is the
image of the corresponding unit pair. We use `ZMod n` additively
for Cₙ. The inherited results are the quotient rules, the
[linear map conventions](../atoms/balance/mod.balance.linear.yaml),
the [first isomorphism theorem](../atoms/homomorphisms/grp.homs.first-isomorphism.yaml)
in its integer linear form, [integer linearity](../atoms/board-factors/grp.factors.linear.yaml)
of additive isomorphisms, [residue arithmetic](../atoms/foundations/grp.foundations.eg-residues-under-addition.yaml)
and the dimension of the rational plane. No inherited argument is
reclassified by this work.

| Consumer | Steps to inspect |
| --- | --- |
| [Reversible changes](../atoms/presentation/mod.present.transport.proof.yaml) | `transport` takes any A between integer planes, automorphisms S and T and a named D = TAS. Use surjectivity of S for the first image identity, then composition for the second. `Submodule.Quotient.equiv` descends the map and its inverse. Both actions on representatives are in the conclusion. |
| [Two remainders](../atoms/presentation/mod.present.diagonal.proof.yaml) | `step n` acts by the diagonal entries 2,n. `liftLabels` takes two integer representatives. `zeroLabels` turns both zero tests into divisibility and exhibits the input pair in either direction. `diagonal` applies the linear first isomorphism theorem, records the class formula and uses positivity for the finite count. |
| [Both bases](../atoms/presentation/mod.present.reduce.proof.yaml) | `reduce` evaluates both columns and the vertical combination. The inverse laws are fields of the linear equivalences S and T. New basis vectors are unit inputs through S and the inverse of T. `counts` checks AS and `points` checks TAS on all inputs. These computations also supply the second hint. |
| [Old labels and the group](../atoms/presentation/mod.present.colours.proof.yaml) | `colours` feeds the reduction to `transport`, composes with the residue isomorphism at 6 and proves the difference criterion in both directions. `transpose` checks equality of the two row combinations with A on all signed input pairs. The isomorphism, size and inequalities give exactly the invariant factor convention. |
| [Walk](../atoms/presentation/x.mod.present.walk.solution.yaml) | `walk` includes the reduction, both class descriptions, label checks at both points and an actual input for the first point. Use equality with the zero label to exclude all inputs for the second. |
| [Rank witness](../atoms/presentation/mod.present.rank.witness.yaml) | `step` and `rational` read the same two integer columns over ℤ and ℚ respectively. `rankWitness` checks doubling on the right, supplies both rational preimages for `fullRank`, uses `diagonal` at 10 and 20 and derives a contradiction from preservation of cardinality by an additive isomorphism. |
| [Gear](../atoms/presentation/x.mod.present.gear.solution.yaml) | `gear` retains the full witness. It checks the old click, excludes an integer preimage in the new gear, solves the equation over ℚ and checks halving against doubling in both directions. |

## Reproduce

Use the [browser setup](../study/README.md#reproduce-the-checks).
The source command also accepts `--copy "$PDF"` for a local copy.

```sh
python3 tools/source.py mod.present.transport
python3 tools/work.py coverage --edition A --passage A.p368-371
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_presentation.py
NODE_PATH="$PWD/build/study/node_modules" node --test tests/presentation.test.cjs
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/presentation.lean
```

## Author checks

On the inputs at `1cfcdae5`, the pinned Lake build completed
18,569 jobs with an isolated copy of the matching cache.
Lean 4.37.0-rc1, Mathlib `6ebcce37` and TauCeti `1ecb9b50` match
the project pins. The public import passed, including types and
the named proof dependencies. All 13 theorems use only axioms
from the permitted set of `propext`, `Classical.choice` and
`Quot.sound`. The [coverage record](../../commission/coverage/A.p368-371.presentation.json)
indexes the four proofs. The same importer includes both solutions
and the witness. All arithmetic checks are inside Lean. There is
no separate finite replay or minimality claim.

The graph and anchor checks passed. The catalogue reports 21 draft
atoms, four exact proof targets, 21 explicit prerequisite lists and
three reasoned links. Playwright 1.65.2 passed all six checks in
offline Chromium at 320 pixels with and without scripts, including
the two direct entries and keyboard visits while retaining notes.
These are author checks. Independent mathematical and teaching
review of this revision, integration and owner acceptance remain open.
