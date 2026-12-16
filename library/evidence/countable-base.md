# Can you send just one number?

[M066 · #229](https://github.com/emanuelelongoni/arche/issues/229) · [Study](../study/countable-base.html) · [Cluster](../clusters/top-base.json) · [Lean](../../lean/Arche/Lessons/CountableBase.lean) · [Import checks](../../tests/countable_base.lean)

Opening demand `M066/M066.q05/separability/marked-balls`. The two
implications answer the same request. The reverse one also works in
every topological space. The following notes include solutions.

## Ways in

* [The map](../study/countable-base.html#maps) starts from points, subsets,
  natural numbers and elementary real inequalities. Keep the introduction
  for a picture of a ball or skip it and work directly with B(x,r).
  The first hint fixes x, the second estimates the two legs of a triangle.
  A candidate has to contain the caller and lie wholly in U. Merely
  producing a ball in each open might lose the caller. In reverse check
  which simultaneous choices are actually made. Compare a different
  family of radii by checking countability and an arbitrarily small
  positive member, then rerun the two inequalities.
* [One point](../study/countable-base.html#local) starts with the two
  quantifier orders. Use the first hint on any base and the second on
  a discrete space. For the last implication of the failure use the
  [choice direction](../atoms/top-base/top.base.choose.proof.yaml).
  No metric is needed until testing if the counterexample survives
  the restriction to metric spaces.
* [The signal](../study/countable-base.html#signals) starts from
  functions on the natural numbers. The prefix base and metric are
  given. First try letting the choice of card depend on n. The second
  hint suggests disagreeing at one beat or padding with off. For a
  direct entry, the solution supplies the diagonal and the singleton
  argument. For the second countability step use the marked-ball result.
  The [Count task](../study/evaluation.html#boundary) asks a different
  question about existence of a single code for each whole signal.
  Leave the original tab open, follow *Try finite requests*, then close
  the detour. The [moving sensor](../study/family.html#diagonal) link
  compares fixed input tests. Its continuity problem uses
  [pointwise topology](../atoms/top-family/top.family.product.yaml)
  on continuous real functions. No continuity of evaluation is inferred
  from density or from a claim about individual coordinates.

Each entry works offline. Notes last until reload. No reader history,
grading or readiness assessment is inferred. Native disclosures work
without scripts, though browser Find can expose a closed solution.
With scripts enabled the reader removes closed content from Find.

## Origin and overlap

The map, the two challenges and the practice with signals are original.
The M066 investigation adds no printed exercise starts or completed book
units. The catalogue and migration ledgers on the starting integration
revision `f58c1a6a` have no live target for this equivalence. Reuse
[the definition of topology](../atoms/top-limits/top.limits.continuity.yaml),
[counting pairs and listing](../atoms/cat-exponentials/cat.exponentials.sizes.yaml)
and the [diagonal](../atoms/cat-exponentials/cat.exponentials.count.witness.yaml).
No inherited group, frozen graph or book assignment changes.

The supplied Bradley, Bryson and Terilla, *Topology*, is B in
[the edition register](../../commission/editions.json). The copy checked
has SHA-256 `3194751bec834fa34561225a0e73612e5c44e01cc2327376a4fc210449477997`.
PDF pages count from one. The y coordinates below are the tops of
text blocks in points. These are inputs to the original investigation.
The chapter surveys remain with their respective assignments.

| Passage | PDF / print | Exact use |
| --- | --- | --- |
| M059, B.p001-004, §0.1 Example 0.1 and Definition 0.2 | 4 / 2, y 127.3 and 297.7 | Use the discrete topology and the refinement test for a base in a given topology. The book first starts with a family on a bare set. |
| M059, B.p001-004 into B.p005-008, §0.1 Example 0.2 | 4–5 / 2–3, y 440.4 | Metric axioms, ball and metric topology. |
| M062, B.p059-062, §3.2 Definition 3.3 and Example 3.8 | 59 / 59, y 141.3 and 244.4 | First and second countability and the reciprocal family. We require each local entry to contain x. The book’s test allows extra entries. Pruning keeps the witness at x. Our proof supplies the small radius step. |
| [M020, Smith 3.4a](../sources/S.p164-167.cards.json), §18.3(b) Example (7) and §19.5(a) | 169 / 151 and 179–180 / 161–162 | Use the existing Archē two-signal argument for the Count obstruction. Apply it to ordinary evaluation, without assuming the signal set countable except in the contradiction. |

## Which proof was checked?

Use namespace `Arche.CountableBase`. The actual countable sets and
families are quantified directly, in arbitrary universes. `LocalList`
records countability, openness and membership for each entry, and
refinement inside every open about the point. Mathlib supplies
`dense_iff_inter_open` and the open refinement characterisation
of `IsTopologicalBasis`.

| Draft | Route |
| --- | --- |
| [Local balls](../atoms/top-base/top.base.reciprocal.proof.yaml) | `positive` checks the radii. `fixedCentre` uses `Metric.isOpen_iff`, the quoted Archimedean fact `exists_nat_one_div_lt` and `ball_subset_ball`. |
| [Marked balls](../atoms/top-base/top.base.construct.proof.yaml) | `prepare` takes the range on D × ℕ and checks openness. `moveCentre` first chooses a reciprocal below ε/2, then uses density at x. Symmetry gives caller membership and `dist_triangle` proves containment via the mark. `makeBase` obtains ε from U and combines the tests. |
| [Selection](../atoms/top-base/top.base.choose.proof.yaml) | `kept` drops empty entries. `select` uses classical choice on this countable domain. `markRange` accepts a supplied selector, counts its image and refines U at any of its points. `makeMarks` combines them in any topology. |
| [Map solution](../atoms/top-base/x.top.base.maps.solution.yaml) and [empty space](../atoms/top-base/top.base.empty.yaml) | `maps` uses both constructions. `noCallers` checks no marks, no pairs, the empty base, no surviving entries in any family and empty range for every selector. The selection theorem also applies to the empty family without a default point. |
| [Local solution](../atoms/top-base/x.top.base.local.solution.yaml) | `prune` keeps exactly the entries through x. `singletonTest` gives one local open, forces every dense set to equal the whole space and invokes `makeMarks` to exclude a countable base. `unitDistance` checks both endpoint cases in the triangle inequality and produces the precise metric inducing the discrete topology with the stated open balls. |
| [Exact requests](../atoms/top-base/top.base.many.proof.yaml) | `tooMany` uses `Arche.Evaluation.noListing` with each signal as its own code. `exactRequests` installs the discrete topology on these signals locally and applies `singletonTest`. |
| [Finite requests](../atoms/top-base/top.base.cards.proof.yaml) and [signal solution](../atoms/top-base/x.top.base.signals.solution.yaml) | `Word` pairs n with a function from Fin n to Bool. `request` checks every copied and padded beat. `padWords` applies the quoted countability of finite words and `PiNat.isTopologicalBasis_cylinders` to hit an arbitrary nonempty open. `missing` tests the always-on signal at the word length. `supply` collects both conclusions. `prefixBase` installs `PiNat.metricSpace` for the product of discrete factors and applies `makeBase`. `signalAnswer` retains both topologies distinctly. |

The simultaneous selection in the reverse direction needs only
countable choice. The forward proof picks witnesses for one open and
point at a time. This describes the mathematical use of choice. Lean
uses the ordinary classical Mathlib background and makes no independence
or constructive metatheoretic claim. The imported size, basis,
Archimedean and prefix facts are quoted. The solutions concern arbitrary
spaces or infinite signals. There is no finite replay.

## Reproduce

From the repository root, use the [study setup](../study/README.md)
and the pinned Lake environment. A private book is unnecessary.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/countable-base.test.cjs tests/evaluation.test.cjs tests/family.test.cjs
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/atom-declarations.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/countable_base.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

The [tests](../../tests/countable-base.test.cjs) use a 320-pixel
offline viewport, keyboard activation, both script modes and returns
to the original notes. Lean checks the declaration types and named
dependencies and rejects axioms outside `propext`, `Classical.choice`
and `Quot.sound`. This cannot establish that the prose accurately
explains the declarations. Independent mathematical, source and
assembled teaching review and owner acceptance remain open.

## Writing checks

The writing pass integrated through `dc410ee7` with the project module
at `85bc56ec`. It reused an isolated clone of the pinned dependency
cache with Lean 4.37.0-rc1, Mathlib `6ebcce37` and TauCeti `1ecb9b50`.
The project and both TauCeti targets built, and the generated catalogue
imports and the dedicated import test passed. The latter also checks
that a bare topology cannot supply the metric construction. This checks
an invocation, without claiming that no other route could work.
The catalogue reported 33 draft atoms, eight proofs with exact targets
and 32 records with named prerequisites. The reciprocal scale is
explicitly taken as real arithmetic background. The frozen graph,
anchor check, 191 Python tests and all 212 browser tests passed.
These are writer checks.

## Relay for the eight investigations

Each row gives the next bounded demand. The current slice leaves all
eight open. Check existing work and claims on #229 before continuing.

| Stable demand | Disposition |
| --- | --- |
| M066/M066.q01/refinement/subbasis | Next independent slice. Derive the open refinement test and construct a base from finite intersections including the empty intersection. Test a family that misses a point. The current lesson uses the basis test. |
| M066/M066.q02/refinement/embedding | Recover the subspace base and test an embedding by pulling back a base. |
| M066/M066.q03/same-set/nonmetric | Supply a genuinely nonmetrisable topology on a set with a metrisable alternative. Both signal topologies here are metrisable. |
| M066/M066.q04/closure/sequence | Start from countable local lists, make a decreasing list and select points witnessing closure. Compare B §3.2 Theorem 3.6. |
| M066/M066.q05/lindelof/refine | Use a countable base to choose a countable subcover. Check the reverse implication under metric hypotheses and test the boundary outside them. The present opening supplies the separability comparison. |
| M066/M066.q06/product/metric | Construct a general countable product metric and check compatibility. Prove the quoted prefix example, then return to the lamp. |
| M066/M066.q07/urysohn/separators | Track the separation axioms, build countably many functions and prove the resulting map is an embedding. |
| M066/M066.q08/boundary/local | Find and prove a metrisability obstruction that persists despite first countability. The discrete failure here concerns only second countability. |
