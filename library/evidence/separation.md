# Can both alarms ring?

[M067 · #230](https://github.com/emanuelelongoni/arche/issues/230) ·
[Try the alarms](../study/separation.html) ·
[Blueprint](../clusters/top-separation.json) ·
[Source map](../sources/B.p047-050.separation.json) ·
[Lean](../../lean/Arche/Lessons/Separation.lean) ·
[Import test](../../tests/separation.lean)

**Includes solutions.** Opening demands
`M067/M067.q03/regularity/shrink` and
`M067/M067.q04/normality/closed-neighbourhoods`.
The original sensor return also supplies the open case quoted in M064.

## Five ways in

1. [Two alarms](../study/separation.html#alarms). Start with sets and wiring
   or skip the wiring. A proposed T₁ witness must work in the requested
   direction. A Hausdorff witness must also rule out a third reading that
   makes both alarms ring. Defeat a proposed implication by checking the
   premise on the whole example and exhibiting a failed conclusion.
2. [A closed region](../study/separation.html#shrink). Start from opens,
   closed complements and the least closed superset. Try a complement,
   then check it is open. If a reader brings a different rule, test both
   directions at the stated quantifiers. No T₁ convention is hidden in
   regularity or normality. In the last part only, the second hint permits
   using closed singletons without doing the alarm exercise.
3. [A compact set](../study/separation.html#compact). Fix a reading,
   choose pairs by classical choice and use the finite subcover property.
   The first hint asks which column covers. The second keeps the partners.
   Check the empty family and deduce closedness. A direct citation of
   closedness leaves the two disjoint open sets to be constructed.
4. [Two teams](../study/separation.html#zones). Keep the first team
   entirely in each left open. The one-point result is provided in
   the first hint. Compactness of the space is used only upon changing
   the task from compact to closed regions. No inference from mere
   regularity to normality is taught.
5. [A sensor](../study/separation.html#sensor). Start with one compact
   neighbourhood, which may extend beyond the safe positions.
   [Go to the safe rectangle](../study/family.html#rectangle) for the
   reason to keep the closure compact. In that lesson the prescribed
   open is the inverse image of the acceptable readings. Keep the
   separation tab open, close the rectangle tab and finish the proof.
   The problem here requires no knowledge of function spaces.

The preview uses editable, ungraded notes in the tab until reload.
Script-free disclosures work by keyboard. Browser Find may reveal
answers without scripts. No persistent history or readiness assessment
is implied.

## Source and reuse

The [map](../sources/B.p047-050.separation.json) belongs to the source
block M061, B.p047-050. The investigation, its two-reading example,
questions, finite rescue, transfer and teaching order belong to M067.
The B edition digest matches the [register](../../commission/editions.json).
The map retains physical page, printed page, section, label, order and
within-page heading height for each selected occurrence. The print
number 21 on PDF 22 is inferred from the next printed page 22. In the
other cited blocks print and PDF agree. The map adds no numbered start
and claims no complete passage survey.

| Source in Bradley, Bryson and Terilla | Use in this investigation |
| --- | --- |
| M060, PDF 22, Example 1.1 | Take the cofinite topology. The failure on ℕ is our own argument. |
| M061, 47, Definition 2.4 and M062, 57, Definition 3.2 and following paragraph | Read the two points in all three tests as distinct. The map preserves this convention explicitly. The printed wording does not spell it out at those definitions. |
| M061, 48–49, Definition 2.5 and Theorem 2.17 | Apply the cover definition to subsets using ambient opens. Quote closed cuts of compact sets, including the compact-space case of 2.17. The source proof of 2.17 remains with M061. |
| M061, 49, Theorem 2.18 and proof | Keep x outside K throughout, including after the proof restarts with a proper subset. Retain the selection, finite intersection and union. Explain the common index and empty case. |
| M061, 49, Corollary 2.18.1 | The omitted proof is supplied by the open-complement test. |
| M061, 52, Theorem 2.19 | The book refers to local compactness and 2.18. Supply the details for an open input with open output. [The statement](../atoms/top-family/top.family.shrink.yaml) remains in [the M064 map](../sources/B.p102-105.family.json). The arbitrary-neighbourhood formulation remains with M061. |
| M062, 55, §3.1 | Use the least closed superset to trap the closure in each closed container. |

At integration through `593cb959`, no live proof in the catalogue or
predecessor in the group migration crosswalk supplied these arguments.
The older course graph contains no active topology course here. No
frozen node, assignment, target status or ledger was changed.

* **M063** supplies [the topology axioms](../atoms/top-limits/top.limits.continuity.yaml).
  M067 supplies the [closed-set convention](../atoms/top-separation/top.sep.closed-set.yaml)
  at the point of use. The indiscrete
  pair in M063 serves a different purpose. Here exactly one
  singleton is open in the two-reading example.
* **M066** asks for a [base](../atoms/top-base/top.base.lists.yaml)
  supplying a smaller open at a point. Here the closure must fit as
  well. No countability, metric or previously chosen list is used.
* **M064** supplies [compactness and closure](../atoms/top-family/top.family.compact.yaml)
  and the [open set test](../atoms/top-family/top.family.background.yaml).
  `top.sep.sensor.proof` proves the existing `top.family.shrink`. The
  rectangle still invokes that result as a quotation. Its formal use of
  a compact closure for a single subbasic test remains
  [Arche.MapFamily.rectangle](../../lean/Arche/Lessons/Family.lean).
  The [sensor solution](../atoms/top-separation/x.top.sep.sensor.solution.yaml)
  ends at regularity. Only the optional application discusses the
  compact-open test. The rectangle declaration and the later evaluation
  argument are unchanged.

## Inspect the arguments

All names in this table are under `Arche.Separation`. The five solution
records reuse the same arguments as the linked proofs and witnesses.
The notes below identify every part when a solution links its final
step directly. Elementary finite sets and compact closed cuts are
explicitly quoted background.

| Drafts | Steps to inspect |
| --- | --- |
| [Alarms](../atoms/top-separation/x.top.sep.alarms.solution.yaml) | `Detect` orders the two points. `OneWay` and `BothWays` quantify over distinct pairs. `silence` uses each disjoint open to silence the other reading. `forget` keeps the first orientation. |
| [Two readings](../atoms/top-separation/top.sep.orient.witness.yaml) | `oneWay` checks the topology axioms, `readings` enumerates exactly three opens. `twoReadings` checks T₀ and excludes the 0-only test with false representing 0. |
| [Cofinite](../atoms/top-separation/top.sep.cofinite.witness.yaml) | `missOne` uses singleton complements. `overlap` finds a natural number outside both finite missed sets for any nonempty opens. `cofiniteFailure` tests 0 and 1 in that same topology. |
| [Finite rescue](../atoms/top-separation/top.sep.finite.proof.yaml) | `closedPoint` tests openness at each exterior point. `keep` takes the intersection indexed by the other points. `finiteRescue` supplies two singleton opens. |
| [Closed regions](../atoms/top-separation/x.top.sep.shrink.solution.yaml) | `pay` complements the closure. `container` and `recover` trap it inside the prescribed open. `regionCriterion` works at any fixed A, restricted to closed A for normality. `pointCriterion` specialises to a singleton with no closedness premise. `normalToRegular` and `regularToT2` use `closedPoint` in different positions. |
| [One compact set](../atoms/top-separation/x.top.sep.cover.solution.yaml) | `pointCompact` uses Hausdorffness for each pair. `cutDown` chooses both columns then applies `IsCompact.elim_finite_subcover` on the right. `combine` checks openness, both inclusions and disjointness for exactly those rows. `noRows` checks the empty conventions. `closedCompact` uses the obtained opens. |
| [Two teams](../atoms/top-separation/x.top.sep.zones.solution.yaml) | `twoTeams` swaps the opens from `pointCompact` to apply `cutDown` a second time. `zones` now uses ambient compactness and recovers shrinking through `regionCriterion`. |
| [Sensor](../atoms/top-separation/x.top.sep.sensor.solution.yaml) | `sensor` uses `WeaklyLocallyCompactSpace` to choose C and an open N inside C. Use `IsCompact.diff` on C ∖ O. Hausdorffness enters through both `pointCompact` and `closedCompact`. Trap the closure of N ∩ U in C and outside W. Use `IsCompact.of_isClosed_subset`. `sensorProtection` applies `pay`. |

## Reproduce

Use the [study setup](../study/README.md) from a clean checkout.
The book is optional. For a private copy append `--copy "$PDF"` to
the first source command.

```sh
python3 tools/source.py B.p047-050.finite-cover
python3 tools/source.py top.sep.sensor.proof
python3 tools/work.py coverage --edition B --passage B.p047-050
NODE_PATH="$PWD/build/study/node_modules" node --test tests/separation.test.cjs tests/family.test.cjs
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/atom-declarations.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/separation.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

The [import records](../../commission/coverage/B.p047-050.separation.json)
fingerprint the proof and its statement, certificate, import test,
manifest, Lake configuration and toolchain. A statement owned by another
passage is resolved by its unique live ID for this check alone. The target
is never added to the proof passage’s inventory. The digest does not
track all indirect mathematical dependencies, other prose or source
judgements. Recheck those when reviewing the revision. The additional
witnesses and solutions are covered in the dedicated test and the table,
outside the report’s proof import count.

### Prerequisite correction

At `26e17bbc` the optional compact-open detour appeared as a requirement
of the solution. Several uses of closed complements pointed only to the
open-set axioms. The corrected records separate the detour and attach
the complement convention directly. The reader now supplies it at direct
entries, including after skipping the wiring. The import digests changed
for the affected records. Their Lean sources, pinned environment and
import checks are byte-identical to the run recorded at `c47695b0`.
No new Lean run or independent verdict is implied by the metadata change.

## Relay for #230

All eight inquiry surveys and owner decisions remain open. Check existing
claims and reuse the opening arguments before commissioning more work.
The next independent slice is q01.

| Stable demand | Remaining work |
| --- | --- |
| M067/M067.q01/reflection/indistinguishable | Identify points with the same opens. Give the quotient topology and prove the factorisation for maps into T₀ spaces. |
| M067/M067.q02/hausdorff/diagonal | Prove both directions using product rectangles. Compare B Theorem 2.14 and M063 products. |
| M067/M067.q03/regularity/review | Independently reconstruct the singleton, cofinite and closure arguments, including the empty cases. Reconcile T₃ conventions before the M066 metrisation use. |
| M067/M067.q04/normality/closed-bases | The two-open and shrinking criteria are supplied. Reformulate using closed neighbourhoods with explicit open witnesses and compare the hypotheses for normality and regularity. |
| M067/M067.q05/normality/failure | Construct a counterexample and certify the failure for the exact closed pair, including any weaker separation properties claimed. |
| M067/M067.q06/closed-maps/bijection | Use the compact-closed result in B Corollary 2.18.2. Prove continuity of the inverse and isolate the roles of compactness and Hausdorffness. |
| M067/M067.q07/completion/cauchy | Construct the metric completion on Cauchy classes and prove completeness and density. |
| M067/M067.q08/uniform/change | Separate a uniform property from a topological one by explicit metrics and a checked comparison. |
