# One mark that lasts

[M069 · #232](https://github.com/emanuelelongoni/arche/issues/232)
and the M062 exercise [B.x3.10](../sources/B.x3.10.json)
share one problem. Try the [intact challenge](../study/baire.html#book)
before reading this guide. It contains solutions.

## Which argument belongs to whom?

The supplied *Topology* by Bradley, Bryson and Terilla begins at the
preface. In chapter 3 the opening paragraph of §3.1 (PDF and printed
page 55, y = 514.7) gives the density convention. Read its clause
on the closure of a dense set. The beginning of that paragraph also
locates M067’s earlier use of closure. At PDF and printed page 72
(y = 188.4), exercise 10 asks for the dense intersection theorem
for complete metric spaces. It is the one question between the
separation exercise and the function sequence exercise. The similarly
numbered theorem about filters and definition about posets are unrelated.

The source prescribes no route, radii, starting set or closure
construction. Its question has no subparts. No supplied solution is
paired with it. Archē supplies both the direct proof and the practice.
The test by nonempty open sets is precisely the book’s requirement
that the intersection have closure X. An argument that always starts
in the whole space would set a weaker goal. Starting in **an arbitrary
nonempty open W** keeps the result at the requested strength. On
the empty space no test is required.

The [source map](../sources/B.x3.10.json) records the edition hash,
the start in B.p071-074 and the two separate origins. The physical
page and y coordinate of the heading agree with the M062 exercise
register. The source copy was checked locally against that hash.
The rest of the chapter survey remains open.

## Blueprint and reuse

Enter at any question. The optional reminders require only sets,
real arithmetic and sequences. The questions specify their own
setting, and no note, example or calculation from an earlier visit
is assumed. The first hint poses a local test. The next asks for
a construction or names a result. The practice solutions repeat
the shared one-point argument, so an attempt after seeing either
one is a transfer with that help. Notes are editable in the open
tab only, with no grading, storage or certification of mastery.

* M062, #225, owns [Exercise 3.5](../study/filter-net.html#challenge)
  and its net and filter equivalence. A tail is relevant here, but
  no conversion between nets and filters is required. The optional
  two-point detour asks which sets contain a whole tail.
* M066, #229, supplies `top.base.metric`, `top.base.dense`,
  `top.base.scale` and the checked positivity of the reciprocal.
  The [fixed-centre problem](../study/countable-base.html#local)
  uses arbitrarily small radii too. In Baire we can change centre.
  No countable base or separability assumption is needed.
* M067, #230, supplies `top.sep.closed-set` and
  `top.sep.singletons`. Its [shrinking test](../study/separation.html#shrink)
  also uses closure as the least closed superset, recorded in
  `top.family.compact`. Here we also require a quantitative bound on centre distances.
* M068, #231, supplies the [choice principle](../atoms/top-tube/top.tube.choice.yaml).
  We fix a response to each admissible pair of stage and current
  open, then recurse. Countable choice on an already fixed list of
  sets is not the stated justification. No minimal choice claim,
  compactness, tube lemma or product theorem is used.
* For a reader arriving from [sets](../study/cancellation.html#sets),
  the live question is which feature of the list removes each
  possible rational. Only surjectivity is used. Return to the
  [rational attempt](../study/baire.html#rational). No prior colour
  test or category-theoretic result is assumed.

The four preceding local topic branches are ancestors of the checked
integration base. Searching the live catalogue, source maps, historical
crosswalk and pending references found no Baire proof or existing
B.x3.10 solution to supersede. The original source ownership remains
M062. The new family uses `top.baire.*` for mathematical records and
`x.top.baire.*` for problems and solutions. No exercise is counted
twice. The frozen graph is unchanged.

## Inspect the proof

The [module](../../lean/Arche/Lessons/Baire.lean) uses namespace
`Arche.Baire`. The [public import test](../../tests/baire.lean)
expands the bound, the initial and later inclusions, and the limit
obligations. Each proof below targets the statement of the same ID
without the final `.proof`.

| Record | Declaration and steps |
| --- | --- |
| [fit](../atoms/top-baire/top.baire.fit.proof.yaml) | `fit` takes U nonempty open and G dense open. Find x in both, find δ by openness and use precisely min(δ/2, 1/(n+1)). The closure is contained in the closed ball by minimality. That ball still fits by the strict margin. |
| [build](../atoms/top-baire/top.baire.build.proof.yaml) | `Move` carries positivity. `Plan` carries the cap and both inclusions. In `build`, `move` uses `fit`, `act` fixes the choices, `start` certifies W and G₀, and `later` certifies the step in the recursion. |
| [tail](../atoms/top-baire/top.baire.tail.proof.yaml) | `tail` descends the chain by induction and uses membership of the last centre in its ball. |
| [cauchy](../atoms/top-baire/top.baire.cauchy.proof.yaml) | `cauchy` selects one stage with reciprocal below ε/2. The triangle inequality through its centre bounds two arbitrary late terms. |
| [keep](../atoms/top-baire/top.baire.keep.proof.yaml) | `keep` takes a candidate limit in X. For each n trap a whole tail, use the closed closure, recover W and recover every Gₙ. No completeness assumption enters this lemma. |
| [nested](../atoms/top-baire/top.baire.nested.proof.yaml) | `sequence` fixes W and invokes `build`, `cauchy`, completion of that sequence and `keep`. `nested` handles empty indices and reindexes any nonempty countable family by a surjection. X and the indices have independent universes. |
| [book solution](../atoms/top-baire/x.top.baire.book.solution.yaml) | `book` returns the very same proof to the closure formulation in §3.1. No general Baire instance supplies the result. |
| [puncture](../atoms/top-baire/top.baire.puncture.proof.yaml) | `puncture` uses a closed singleton, keeps an undeleted point or moves right within an interval. The same proof works in either line, formally in any dense linear order without endpoints with its order topology. |
| [rational witness](../atoms/top-baire/top.baire.lost.witness.yaml) and [solution](../atoms/top-baire/x.top.baire.rational.solution.yaml) | `anyList` works for every surjection to ℚ. `lost` selects one by countability. `erased` rules out each candidate, then testing the whole space gives failure of density. `build` and `cauchy` still work. `avoid` proves exclusion from turn n on. `noLimit` applies `keep` to any proposed rational limit for any such plan. Thus the construction itself witnesses incompleteness. |
| [strip solution](../atoms/top-baire/x.top.baire.strip.solution.yaml) | `strip` uses `puncture` and `nested` on ℝ and tests the intersection on the specified interval. It produces membership and avoidance of every entry, including repeats. |

The prompts and six hint records retain their own prerequisites.
The responses to the first two book hints are the centre and the
two containments of `fit`. The variations draw on `puncture`, `avoid`
and `strip`. We quote the metric and order topology facts used in
the statements and elementary steps. In particular use
`dense_iff_inter_open`, `dense_iff_closure_eq`, `Metric.isOpen_iff`,
`Metric.isClosed_closedBall`, `IsClosed.mem_of_tendsto`,
`exists_nat_one_div_lt`, `Metric.cauchySeq_iff`,
`cauchySeq_tendsto_of_complete`, `exists_surjective_nat`,
`Function.Surjective.iInter_comp`, the countability of ℚ and
completeness of ℝ. Nothing in this solution identifies a general
metric ball’s closure with the closed ball.

## Continuing work

M069/B.x3.10/baire/nested is the opening proof and practice only.
The eight named investigations below remain open. The first is a
candidate for a fresh independent assignment. Check the current claim
ledger, integration tip, dependent proofs and review reports before
taking any key.

| Stable demand | First remaining task |
| --- | --- |
| M069/M069.q01/baire/local | Use M067’s compact-closure shrinking in a locally compact Hausdorff space. Replace the metric tail bound by a finite-intersection argument inside the first compact closure. |
| M069/M069.q02/functions/complete | Prove completeness for a specified uniform metric on a space of continuous functions and apply Baire in that space. |
| M069/M069.q03/closure/sequences | Give a point in the closure missed by every sequence, checking the earlier M062 examples and the scope of first countability. |
| M069/M069.q04/subnets/cofinal | Compare conventions for subnets and cofinality against the exact indexing laws in B 3.5. |
| M069/M069.q05/filters/maximal | Prove the extension step by transfinite induction with its choice hypotheses, coordinating with M068.q05. |
| M069/M069.q06/ultrafilters/operations | Define the unit and multiplication and verify their laws on proper ultrafilters. |
| M069/M069.q07/compact/limits | Construct an ultrafilter algebra from unique limits on a compact Hausdorff space. |
| M069/M069.q08/compact/reconstruct | Recover the topology and separation and compactness conditions in the converse direction. |

## Reproduce the checks

From the repository root, with the [browser prerequisites](../study/README.md#reproduce-the-checks)
installed, use the public source record and open the lesson directly.
An optional local `--copy "$PDF"` checks the supplied edition against
the recorded digest.

```sh
python3 tools/source.py B.x3.10
python3 tools/source.py x.top.baire.book
python3 tools/work.py coverage --edition B --passage B.p071-074 --unit B.x3.10
NODE_PATH="$PWD/build/study/node_modules" node --test tests/baire.test.cjs
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_baire.py
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/atom-declarations.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/baire.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

The browser checks enter each exercise directly at 320 pixels with
and without scripts. They use the keyboard to visit the sets lesson
and the proof guide with an unfinished answer. The script-enabled
challenge also checks that Find cannot give the construction away.
Native disclosures work offline without scripts, but browser search
can reveal their contents.

Independent review remains open. A fresh reader should reconstruct
the argument from the prompt, test an empty family, challenge the
passage to closures and inspect the quantifier over rational lists.
A separate reading should enter the strip first and check the pacing,
the two hints and the return to the book. All atoms remain draft.
No independent verdict or owner acceptance is recorded here.

## Local check record

At `8101104b` the project and both TauCeti targets built with the
pinned cache on Lean 4.37.0-rc1, Mathlib `6ebcce37` and TauCeti
`1ecb9b50`. The public importer passed, as did the generated atom
declarations. The fifteen axiom reports list only `propext`,
`Quot.sound` and, except for `erased`, `Classical.choice`.
The original existential witness has a separate universal form for
the exercise with an arbitrary supplied list. No finite replay was
used. The seven proof imports in the
[coverage record](../../commission/coverage/B.x3.10.json)
fingerprint statement, proof, module, test and project pins.
These hashes exclude the prose and transitive dependencies.

The nine browser tests passed on the reading with the explicit
return from sets. The atom validator reports 38 draft atoms with
seven exact proof targets. Frozen graph and anchor checks passed.
The focused Python run also included the filter-net, separation
and tube tests, with 21 passes in total. These are author checks.

## Prerequisite repairs after review

Review of the opening slice identified two places where a reader
could arrive without the definition in use. After integrating
`d0db9dd1`, the listing rule now requires `cat.cancel.functions`
and spells out why repeats are allowed. The nonempty listing agrees
with the countability fact in `cat.exponentials.sizes`. The empty
intersection remains a separate case in the Baire argument.

The two second hints define closed sets by their open complements
before introducing closure, in X for the book and in ℚ for the
rational line. Both hints, the plan and the density convention now
require `top.sep.closed-set` at the point of use.

All 13 browser tests passed, including opening either second hint
directly with scripts on and off. The four focused Python files
passed 23 tests. The catalogue, frozen graph and anchor checks passed.
Each of the seven import records still matches its statement, proof,
Lean module, import test and project pins at `8101104b` byte for byte.
The repair reuses that earlier Lean run. No new build or independent
reading of the changed revision is claimed here.
