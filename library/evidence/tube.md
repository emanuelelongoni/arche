# How far can you turn the dial?

[M068 · #231](https://github.com/emanuelelongoni/arche/issues/231) ·
[Start with the question](../study/tube.html) ·
[Blueprint](../clusters/top-tube.json) ·
[Lean](../../lean/Arche/Lessons/Tube.lean) ·
[Import test](../../tests/tube.lean)

**Includes solutions.** Drafts for
`M068/M068.q01/compactness/finite-intersection`,
`M068/M068.q08/projection/compact-factor` and
`M068/M068.q06/product/coordinate-choice`.
The last is a conditional step in the filter proof.

## Read and return

- [Two heaters](../study/tube.html#rail). Start with strict inequalities.
  Try the union of the dial ranges at both ends. Try again with the
  intersection. Give the open-cover argument with just one rectangle
  at a time in the coverage check. Empty K still requires z ∈ W.
- [Where could the cover miss?](../study/tube.html#miss) Start with
  complements. The empty selection forces even the empty family to
  meet K to pass the hypothesis. Try the test on the first columns
  and keep the labels. Compare what is preserved when the proof changes.
- [Exercise 2.17](../study/tube.html#shadow). Make your own attempt
  before the second hint supplies the tube result. The ordinary real
  line works in both slots for the requested failure. Return via the
  swapped complement to a setting safe at every height with no room to
  move. A reader who found another space can compare both requirements
  without discarding the example.
- [Assemble a tuple](../study/tube.html#tuple). Start with a filter
  already in hand. Individual limits are hypotheses. Try labelling
  the settings before deciding how many coordinates one particular
  neighbourhood will test. Return to the rail and underline the place
  where the simultaneous selection can be avoided.

Select the short introduction to skip the reminder about opens. In the
optional [sensor detour](../study/family.html#transpose), open “Take a log
to a family”. The open is now the preimage of acceptable readings. The
setting and the compact set are the same inputs to the tube statement.
Close that tab to resume the original question. No function-space
prerequisite enters the four tasks. The reading is offline. Notes are
editable until reload, with no automatic judgement or persistent history.
With scripts disabled the native disclosures work but browser Find can
reveal closed material.

## Source and reuse

The [passage map](../sources/B.p047-050.tube.json) and
[exercise](../sources/B.x2.17.json) use the supplied Bradley, Bryson
and Terilla edition in [the register](../../commission/editions.json).
The digest matched the private copy. Physical and printed pagination
agree at all the selected occurrences. The first map belongs to
M061. Page 69 belongs to M062. No new numbered start is added.

| Location | Disposition |
| --- | --- |
| M061, p. 49, Definition 2.6, Theorem 2.16 and the proof request | Take K = X for the source claim. Archē supplies both directions for ambient closed sets meeting K, including the empty test. |
| M061, p. 51, Tube Lemma and proof | M064 already records the [statement](../atoms/top-family/top.family.tube.yaml) at `B.p051-054.tube`. Attach the proof to that target. The text indexes rectangles by points. This adaptation indexes **all** suitable pairs, so the first-column cover needs no point-indexed selector. The book’s triangle example remains separate. |
| M061, p. 54, Exercise 2.17 | Both demands form one prompt and one solution, resolving the opening work at [the earlier handoff](sine-curve.md) key `B.x2.17/projection/closed`. No printed answer is paired. The hyperbola and the return to the rail are Archē’s. |
| M061, p. 50, Tychonoff’s Theorem 1 and M062, p. 69, §3.4.2, proof of Tychonoff | Isolate the passage from projected limits to one product limit. The book uses an ultrafilter. Here an arbitrary given filter with the stated limit property suffices. Keep the preceding existence steps and the later discussion of Zorn separate. |

At integration through `c1370001` the live records, migration crosswalk
and pending citations supplied no second proof target for this tube or
solution of the exercise. [M067’s separation proof](../atoms/top-separation/top.sep.compact.proof.yaml)
also retains matching opens, but separates a point from a compact set
in a Hausdorff space and selects a pair per point. The present tube
argument uses a product basis and no separation axiom.
[M064’s later proof](../atoms/top-family/top.family.split.proof.yaml)
applies this statement at `widen`. That certificate still uses Mathlib’s
tube result. [M062](../atoms/top-nets/top.net.limits.yaml) supplies the
open test for convergence. No passage survey, archived status or
frozen graph node is changed.

## Inspect the steps

Each declaration below is under `Arche.Tube`. The
[public import check](../../tests/tube.lean) states the contracts
independently, including the failed cases. Proof import records
count proofs only. Witnesses, solutions and the comparison can be
inspected through the same module and test.

| Record | Type and route |
| --- | --- |
| [Heaters](../atoms/top-tube/x.top.tube.rail.solution.yaml) | `rail` checks the union is open, zero belongs to the open dial interval, every real position works on that interval, and 3/2 passes at 1 but fails at 0. No optimal-width claim. |
| [Finite tube](../atoms/top-tube/top.tube.widen.proof.yaml) | `Row` keeps both opens, the marked point and safety. `listRows` uses `isOpen_prod_iff` once at the given point. `widen` uses `IsCompact.elim_finite_subcover` on first columns. `joinRows` checks union, finite intersection and safety with one label. `noPairs` computes the empty operations. There is no condition on X or Z beyond the two topologies. |
| [Two directions](../atoms/top-tube/top.tube.fip.proof.yaml) | `intersectionCriterion` complements the closed sets and uses a finite subcover. `finiteFailures` supplies the converse by complementing opens and recovering a missed point. `isCompact_of_finite_subcover` translates back to Mathlib’s filter definition. `emptyTest` covers the empty subset. The criterion quantifies over label types in the universe of X. |
| [Comparison](../atoms/top-tube/top.tube.compare.yaml) | `byIntersections` accepts a labelled cover in that universe. It invokes `finiteFailures` directly and feeds the surviving labels to the very same `joinRows`. No identification of two particular selections is needed. |
| [Projection](../atoms/top-tube/top.tube.projection.proof.yaml) | `projection` takes compactness of the entire second space. Pull back the complement under the continuous swap, apply `widen`, exclude every point of the resulting open and invoke the local open test. |
| [Hyperbola](../atoms/top-tube/top.tube.unrestricted.witness.yaml) | `closedCurve` uses closed inverse images and real multiplication. `shadow` gives the exact image by reciprocal height and exclusion of zero. `nearZero` finds a positive point. `failure` combines these and deduces noncompactness by `projection`. |
| [Return](../atoms/top-tube/top.tube.puncture.witness.yaml) | `noTube` puts all heights in the swapped open complement at zero and constructs the excluded pair (1/t, t) in every proposed tube. |
| [Choice](../atoms/top-tube/top.tube.assemble.proof.yaml) | `Passes` is the coordinate open test. `assemble` makes the simultaneous selection by `Classical.axiomOfChoice`. For a given tuple `finiteTests` takes a basic neighbourhood via `isOpen_pi_iff`, intersects finitely many restrictions and enlarges. No nonempty-index, uniqueness or separation premise. |

**Foundations.** The mathematical cover argument takes the finite
subcover property as given. Quantifying over all suitable pairs avoids
a choice function indexed by the points of K. The proof of the
intersection criterion uses classical contradiction. In the proposed
extension the only explicit simultaneous selection occurs at line 2
after assuming individual coordinate limits. No comparison of the
strength of choice principles is proved. Lean’s axiom reports for
the nine inspected declarations include `propext`, `Classical.choice`
and `Quot.sound`, including for `widen`. They concern the full dependency
closure of these Lean proofs. They cannot establish a result about
provability in ZF.

## Reproduce

Use the [study setup](../study/README.md) and run from the project root.
The source command optionally accepts a local copy with `--copy "$PDF"`.

```sh
python3 tools/source.py B.x2.17
python3 tools/source.py top.tube.widen.proof
python3 tools/work.py coverage --edition B --passage B.p047-050 --unit B.p047-050
python3 tools/work.py coverage --edition B --passage B.p051-054 --unit B.x2.17
NODE_PATH="$PWD/build/study/node_modules" node --test tests/tube.test.cjs tests/family.test.cjs
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_tube.py
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/atom-declarations.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/tube.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

The local check used the pinned cache and Lean 4.37.0-rc1, Mathlib
`6ebcce37` and TauCeti `1ecb9b50`. The project and both TauCeti
targets built. The first import test quantified over an independent
universe for the cover labels and failed. The revised test now states
the same universe as the criterion. No proof input changed.
The import check passed at `57f3736d`. A later edit clarifies which
complement is open in the projection proof. Its Lean source and the
import tests are unchanged. The coverage digests fingerprint the target statement, proof record,
module, import test, manifest, Lake file and toolchain. They exclude
changes to other dependencies and prose. Check those separately.

At `028d820d` standalone readers gained the ordinary product basis
at the tube statement, the arbitrary product basis at the tuple
statement and the compactness goal at the tuple solution. Only the
two statement changes affect import fingerprints. Their proofs,
Lean modules, test and pins match the checked inputs byte for byte.
All six M064 import records remain unchanged. The refreshed records
reuse the import check above. No new Lean run, computational sampling
or independent verdict is claimed.

## Relay for #231

Keep all nine investigation keys open. A fresh reader should reconstruct
the two complement directions and the change of quantifiers, try the
empty family and challenge the missing height. A separate assembled read
should enter the exercise directly and test the optional detour. The
opening proof and the reading still need independent review and owner
acceptance. The next independent mathematical slice is q01 below.

| Stable demand | Next work |
| --- | --- |
| M068/M068.q01/compactness/filters | Starting from the relative criterion proved here, establish the proper-filter cluster-point criterion and compare the net version with B 3.5. |
| M068/M068.q02/image/hausdorff | Transport a finite cover along a continuous map and use M067 compact-closed separation to prove the closed-image result under the exact hypotheses. |
| M068/M068.q03/countable/sequences | Compare the two compactness conditions and supply distinguishing examples with their ambient assumptions. |
| M068/M068.q04/metric/completion | Prove the metric characterisation by total boundedness and completeness, then test each omission. |
| M068/M068.q05/extension/ultrafilters | Construct a maximal proper filter above a given one under a stated principle and locate its use in compactness tests. |
| M068/M068.q06/product/ultrafilters | Supply the compactness criterion and establish the projected existence hypotheses for the ultrafilter in B §3.4.2. Reuse the tuple step here. Audit the earlier extension principle separately. |
| M068/M068.q07/product/subbasis | Give the independent subbasis proof and compare assumptions and decisive inferences. |
| M068/M068.q08/proper/base-change | Go beyond the compact-factor implication. Fix a proper-map convention and prove the relevant characterisation, recording extra separation assumptions and the converse problem. |
| M068/M068.q09/algebra/intersections | Use finite satisfiability in an algebraic example and identify the compactness input. |

Before claiming work, recheck the integration branch, existing
assignments and review state. Preserve the surrounding chapter surveys
with M061 and M062. No second exercise or full Tychonoff proof is
counted here.
