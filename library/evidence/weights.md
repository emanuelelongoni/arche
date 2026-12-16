# Which switches matter nearby?

[M073 · #236](https://github.com/emanuelelongoni/arche/issues/236)
opens [the inquiry about a subordinate partition of unity](../../commission/inquiries.csv#L62).
The key is `M073/M073.q05/normalise/local-sum`.
This guide contains answers. [Read offline](../study/weights.html) ·
[Cluster](../clusters/top-weights.json) · [Drafts](../atoms/top-weights/) ·
[Lean](../../lean/Arche/Lessons/Weights.lean) · [Import checks](../../tests/weights.lean)

## Four entries

1. [The switchboard](../study/weights.html#lamps) asks whether reading
   one lamp at a time justifies adding them. Try pulling back a range of
   values. The first hint suggests two pieces for one lamp. The second
   offers a particular range for the whole panel. Stop when you can
   distinguish what happens at ★ from what can happen near ★.
2. [One list](../study/weights.html#weights) can be read directly.
   The first hint suggests a finite list for all nearby inputs and the
   second suggests rescaling. Check the signed sum before imposing a sign.
3. [Two instruments](../study/weights.html#line) asks what the boundary
   of a territory costs. The first hint suggests closed containers and
   the second gives away the scaling operation. Try to fit the left
   score into the smaller territory before opening the solution.
4. [The cover](../study/weights.html#cores) works backwards from
   territories without functions. The first hint suggests shrinking.
   The second specifies the two closed sets. Check which index set
   survives and name the extra results needed with just paracompactness
   and Hausdorff separation.

Bring finite sets, real arithmetic and inequalities. The open-set
reminder can be hidden. Each question includes its own setting and
offers two optional hints, a worked solution and a return to the
attempt. There is no grading or permanent storage. Keep the tab open.
The track, the cover and the sum use the same normalisation argument,
so one solution can help with another. Browser Find may reveal closed
answers with scripting disabled.

## Sources and boundaries

The original source for each draft is the inclusive line range in
[the reading](../study/weights.html). The four tasks and solutions are
at lines 46–95, 96–164, 165–228 and 229–297. The optional group
return is at lines 299–305. These are Archē investigations under
[#170](https://github.com/emanuelelongoni/arche/issues/170), with no
printed exercise or new claim of book coverage. The assignment is
[listed here](../../commission/assignments.csv#L62). Search of the
catalogue, source maps, historical crosswalk, pending references and
local integration history found no prior proof of this sum rule or
partition construction.

* Bradley, Bryson and Terilla, *Topology*, supplied copy beginning at
  the preface, §2.3.1 Definition 2.5, printed and PDF p. 48 at y = 305.7,
  supplies the open-cover convention. Use the closure convention of
  §3.1, opening paragraph, printed and PDF p. 55 at y = 514.7.
  These locations are [B.p047-050.cover and B.p055-058.closure](../sources/B.p047-050.separation.json).
  The supplied copy matches SHA-256
  `3194751bec834fa34561225a0e73612e5c44e01cc2327376a4fc210449477997`.
  [M067](separation.md) supplies closed complements, normality and
  shrinking around an already given closed set. Take just the forward
  direction of [the equivalence](../atoms/top-separation/top.sep.normal.proof.yaml).
* Use [M071’s separator](../atoms/top-dyadic/top.dyadic.separator.proof.yaml)
  on the closed complement of the smaller open first, the core second.
  The labels matter. A function zero on the core would give no
  positive lower bound there. The proof
  imports the actual dyadic construction. No singleton axiom is added.
* [M072](infinity.md) already constructs the one-point extension of
  discrete ℕ. In its [lamp exercise](../study/infinity.html#lamps)
  take the numbered settings as old points and ★ as ∞. Use only
  [the rule for opens](../atoms/top-infinity/top.infinity.discrete.proof.yaml).
  M072 identifies that model with the panel in [M070](windows.md).
  The hub plays no role in the present example. Here lamps are
  real-valued functions on the space of settings.
* In [the group detour](../study/orbit-counting.html) look only at the
  finite index set G in the [question](../atoms/actions/grp.actions.orbit-counting.yaml).
  Return to the neighbourhood in the sum proof and ask when one list
  can be fixed. This is a question about indexing. No group theorem
  enters the topology proof. The separate [M064 function-space
  reading](family.md) tests continuity of evaluation for a pointwise
  topology, a different claim.

## Proof map

All declarations are in `Arche.Weights`. X, the original index set I
and the refining index set J may live in independent universes. No
countability, inhabitedness, metric or separation hypothesis enters
the sum rule. `region` denotes the **closed** support. The nonzero
indices used by `∑ᶠ` at a point form a different set. The proofs
always supply a finite bound on those indices, or evaluate the sum
directly with all terms zero. The convention for `∑ᶠ` on infinite
support is never used to assign a value to a divergent series.

| Reading and draft | Steps checked in the [module](../../lean/Arche/Lessons/Weights.lean) |
| --- | --- |
| [Switchboard witness](../atoms/top-weights/top.weights.point.witness.yaml) and [answer](../atoms/top-weights/x.top.weights.lamps.solution.yaml) | `lamp` is the indicator at an old point. `pieces` uses M072’s `discreteOpens` twice, then `oneLamp` restricts to constant values and closes the singleton. `atNumber` and `atPole` identify every active index and compute each sum. `jump` takes the inverse image below ½. `crowd` takes an arbitrary neighbourhood of the pole, passes to an open inside it and exhibits infinitely many indices. At a number `atNumber` uses the singleton neighbourhood. `failure` assembles the counterexample. |
| [One list](../atoms/top-weights/top.weights.list.proof.yaml) and [sum](../atoms/top-weights/top.weights.sum.proof.yaml) | `finiteList` selects V and a finite set before quantifying over y. Support inclusion catches every nonzero term. `sumRule` first tests at x, then fixes the finite sum and uses agreement throughout V to transfer continuity. |
| [Positive total](../atoms/top-weights/top.weights.positive.proof.yaml) and [normalisation](../atoms/top-weights/top.weights.normalise.proof.yaml) | `positive` uses the particular positive index at x, `sameRegion` compares the nonzero sets before closing and `allShares` pulls the denominator out of the finite sum. `normalise` uses `sumRule` for continuity. `Partition` records all five tests. Inclusion in arbitrary assigned sets suffices, in particular in open territories. The [answer](../atoms/top-weights/x.top.weights.sum.solution.yaml) uses the same signed and nonnegative arguments. |
| [Edge witness](../atoms/top-weights/top.weights.edge.witness.yaml) | `shortEdge` checks continuity of the left score, openness of x < 1 and equality with its nonzero set. The closed support contains the excluded point 1. This change is tested separately from the original cover. |
| [Track](../atoms/top-weights/top.weights.blend.proof.yaml) and [answer](../atoms/top-weights/x.top.weights.line.solution.yaml) | False labels the left score, true the right. `onTrack` and `margins` check coverage and closed containers. `scoreCont`, `scoreNN` and `scoreLit` check the inputs to `normalise`. `pairTotal` and `commonFactor` connect the two-term formula to `share`. `track` checks vanishing off each territory and continuity of the blend. `leftOnly`, `rightOnly` and `equalHalves` give both exterior values and the exact middle value. [Incompatibility](../atoms/top-weights/top.weights.disagree.proof.yaml) uses `disagree` at zero even for arbitrary functions. |
| [Buffer](../atoms/top-weights/top.weights.buffer.proof.yaml), [family](../atoms/top-weights/top.weights.cores.proof.yaml) and [answer](../atoms/top-weights/x.top.weights.cores.solution.yaml) | `protectEdge` calls `Arche.Separation.recover` then `Arche.Dial.separate` and enlarges the nonzero set to its closure. `fromCores` chooses the family, restricts local finiteness by inclusion, uses the closed cover to obtain a positive score, then applies `normalise`. [Choosing labels](../atoms/top-weights/top.weights.labels.proof.yaml) uses `labels` separately. The family stays indexed by J, even when two labels coincide. |

Imported elementary laws are identified in the [local continuity](../atoms/top-weights/top.weights.local-law.yaml),
[fixed sum](../atoms/top-weights/top.weights.sum-law.yaml),
[finite arithmetic](../atoms/top-weights/top.weights.sums.yaml),
[real order](../atoms/top-weights/top.weights.real-order.yaml),
[open rays](../atoms/top-dyadic/top.dyadic.rays.yaml) and
[real operations](../atoms/top-family/top.family.line.yaml) records.
The last argument also uses [indexed choice](../atoms/top-tube/top.tube.choice.yaml).
These are given tools. No proof of a paracompactness theorem is assumed
in the derivation from the closed cover.

## Continuing assignment

Preserve all [seven keys](../../commission/inquiries.csv#L58-L64) under
[#236](https://github.com/emanuelelongoni/arche/issues/236). The next
independent task is to review this proposed revision, including the
boundary witness, the hidden hints and both M067 and M071 joins.
For the next mathematical task start with q01, after checking live
assignments for overlap.

| Key | Remaining work |
| --- | --- |
| M073/M073.q01/closed-union/local-list | Keep a neighbourhood meeting only finitely many closed sets, remove those sets near a point outside the union, then test point finiteness on the switchboard. Develop refinement calculus. |
| M073/M073.q02/metric/refinement | Construct a locally finite open refinement of every metric open cover. Justify choices and control which levels meet a neighbourhood. |
| M073/M073.q03/normal/separation | Derive normality from paracompactness and Hausdorff separation and connect to M067’s closed-set test. |
| M073/M073.q04/shrinking/closed-cover | Produce a closed shrinking of a locally finite open cover under the required separation assumptions. Check coverage at each point. |
| M073/M073.q05/normalise/local-sum | Here the scores or the closed cores are given. Review the present result. Continue under M073/M073.q05/existence/refinement using q03 and q04, and regroup over original labels with full support control. |
| M073/M073.q06/local-data/pasting | The track blends incompatible constants. Treat general local maps separately, with the hypotheses justifying extension by zero and a comparison with exact pasting on overlaps. |
| M073/M073.q07/compact/refinement | Compare the finite subcover requirement with locally finite refinement. Supply both the implication and a strict example. |

## Reproduce

Use the [offline browser setup](../study/README.md#reproduce-the-checks).
Run from the root, with the pinned Lake environment and dependencies
available. No private copy of B is needed.

```sh
python3 tools/source.py B.p047-050.separation
python3 tools/source.py B.p094-097.infinity
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_weights.py tests/test_infinity.py tests/test_dyadic.py tests/test_separation.py
export NODE_PATH="$PWD/build/study/node_modules"
node --test tests/weights.test.cjs
ARCHE_EVIDENCE_READING=weights node --test tests/evidence-notes.test.cjs
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/weights-atoms.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/weights.lean
lake env lean --stdin < ../build/weights-atoms.lean
```

## Author checks

On `3f67d395` including integration `16ae995c`, both source lookups,
the graph and anchor checks, catalogue report and 19 focused Python
tests passed. The cluster has 43 drafts with prerequisite records,
nine matched proof targets, four problems with solutions and two
refuted claims with witnesses. No candidate under test is a gate.

All 16 offline browser tests passed at a width of 320 pixels. The
focused evidence check additionally visited the eight evidence links
by keyboard with all four notes present, once with scripts and once
without. In each mode five visits downloaded local files. The
unrelated ring fixture was skipped by the reading filter.

The local build reused a private copy of the pinned dependency
cache, with Lean 4.37.0-rc1, Mathlib `6ebcce37` and TauCeti
`1ecb9b509`. The project and both TauCeti targets built, the import
examples passed and all 1,007 generated catalogue checks passed,
including 17 names from this module. Of 21 axiom reports, `labels`
used only `Classical.choice`. The other 20 listed `propext`,
`Classical.choice` and `Quot.sound`. In a disposable import of
the lesson, weakening strict positivity to nonnegativity and changing
the blend at zero from 14 to 20 each produced a type mismatch.

These are structural, browser and formal checks by the author.
No finite replay was used.

## Corrections after independent review

The review of `62b1d5f9` found errors in the reusable drafts.
Revision `635085c2` includes integration `a09c001b` and makes these
distinctions explicit.

* The [blend](../atoms/top-weights/top.weights.blend.yaml) specifies
  p = a / (a + b) and q = b / (a + b). Check the common divisor
  against `commonFactor` before using `equalHalves` at zero.
* In the switchboard solution, `pieces` concerns numbered settings.
  The singleton {★} fails the open-set test in `jump`.
* In `positive`, `scoreLit` and `fromCores`, fix the point before
  choosing an index. The cover question names Hausdorff separation
  for its final part. The separator uses the entire complement of W.

Both source lookups, the graph and anchor checks, the catalogue report,
20 focused Python tests and 16 offline lesson tests passed. Keyboard
visits to all eight evidence links preserved all four notes with and
without scripts. The new prerequisite test failed on the missing share
link before the repair.

The lesson, Lean module and import test are unchanged. The build above
belongs to the earlier revision. No Lean build or finite replay was run
for this correction. The revised drafts still need independent rereading.
Integration testing across the programme, owner acceptance and observed
learner outcomes remain open.
