# The pen, the wall and the fold

[M061 · #224](https://github.com/emanuelelongoni/arche/issues/224) ·
[Reading](../study/sine-curve.html) · [Chapter map](../sources/B.p039-042.trace.json) ·
[Exercise](../sources/B.x2.1.json) · [Cluster](../clusters/top-trace.json) ·
[Certificate](../../lean/Arche/Lessons/SineCurve.lean) · [Import checks](../../tests/sine_curve.lean)

**Contains answers.** The opening questions belong to
`M061/B.x2.1/connected/colours`,
`M061/B.p039-042/image/paths` and
`M061/B.p043-046/sine/crossing`. The passage map starts with Definition 2.1
and records later occurrences with backlinks. One numbered task and three
original tasks. Keep the two versions of the curve distinct.

## How to enter

* [Colours](../study/sine-curve.html#colour) gives the whole numbered challenge.
  Choose either start. The short one hides the introduction to inverse images.
  The two hints shift from spotting a failed test to recovering its open sets.
  Test a domain with no points before trusting a definition of “constant”.
* [Journey](../study/sine-curve.html#journey) supplies the discrete test, the
  interval fact, path endpoints and the subspace convention again. Try
  choosing the source of each composite before naming the maps.
* [Wall](../study/sine-curve.html#wall) states the equations and gives the
  permitted analysis facts in a separate panel. An independent reader
  can stop after identifying the closure. The later hints select a time and
  narrow the interval, without requiring the earlier answer to stay open.
  The crossing repeats the exact-height construction. Try a time schedule
  that returns to the wall infinitely often. The last zero argument needs
  no count or ordering of the earlier visits.
* [Fold](../study/sine-curve.html#fold) gives the map, the allowed facts and
  both directions of the task. Restricting to a connected output does not
  produce a connected fibre. Return to step 3 of the crossing. At positive
  horizontal coordinates the graph equation fixes the height. The fold
  instead admits different inputs with exactly the same reading.

All notes are voluntary and last only in the open page. No activity
certifies a capability. A link to an earlier problem may be followed without
assuming an attempt there. The links into adjacent readings open separate
tabs. The page uses native details, text equivalents and a schematic SVG.
Its visible gap omits oscillations, so the picture supplies no numerical
evidence. With scripting, browser Find also leaves hidden solutions alone.
With scripts disabled the native browser may reveal text through Find.

## Which passage supplies what?

Physical pages are one-based in the supplied B edition. The opener has no
printed number and the next page is numbered 40. The two maps carry the
edition hash and heading positions in points. Compare their printed summaries
with the separately identified Archē additions.

| Page | Use |
| --- | --- |
| 39, 53 | Definition 2.1 and Exercise 2.1. Preserve both directions. The no-point convention is explicit here. |
| 40 | Definition 2.2 and the following description give the path convention. Use only the connected half of Theorem 2.1. Its nonconstant composite argument is expressed pointwise for a map on a subspace, which can be the entire domain. |
| 41–42 | Quote Theorem 2.3 only for a pair of connected sets sharing a point. Use the interval direction of 2.4. Keep continuity explicit in the colouring argument of 2.5. The reading puts 2.5 before the image argument. |
| 46 | Example 2.2 and Figure 2.1 use **all** positive x. The authors state the conclusions. We supply the arguments and an independently drawn close-up. The cutoff at 1 and the compactness comparison are ours. |
| 48, 50–51 | Quote Theorem 2.15, compact intervals and a rectangle from the reverse argument in Corollary 2.18.3, and attainment for a **nonempty** compact set of real numbers in 2.18.4. The proof of the general corollary remains open. |

At integration `154d300e` the local catalogue, pending references and
migration crosswalk have no existing `top.trace` targets. The inherited
graph remains frozen. Keep the following live work distinct.

* [M059](sierpinski.md) and [M067](separation.md) use the space with a single
  open singleton. The optional return uses `top.sierpinski.test` with that
  key. In the discrete target of 2.1 both singletons are open.
  [M060](two-maps.md) tests a composite with two fixed readers. Here the
  target topology is given and the colouring is arbitrary.
* [M063](topology.md) supplies `top.limits.continuity`, the subspace
  criterion and the coordinate criterion. Both colour composites use
  [continuity of composition](../atoms/top-exponential/top.exponential.composite.yaml).
  The journey hint about the subspace target belongs to the image proof.
  The pen hints draw on the angles, image, clock and box tools at the
  respective proof steps. These tools do not gate the initial attempt.
  [M064](family.md) supplies
  `top.family.compact` and `top.family.line`. M066 supplies
  `top.base.metric`. We quote the sequence criterion in the metric plane
  only. This use leaves general sequential closure with M066 and M069.
* [M067](separation.md) already maps B.p047-050. Reuse
  `top.sep.silence` to get T₁ from the Hausdorff property in
  `top.family.line`, then `top.sep.singletons` for {0}. The zero set
  uses the quoted closed inverse image rule `IsClosed.preimage`.
  Use `top.sep.cut` for both compact cuts. M061 keeps the original proof of Theorem 2.17 open.
  Local connectedness in Example 2.3 and path components remain outside
  the new proof. Check M070 before developing them.

## Check the mathematical route

The [draft directory](../atoms/top-trace/) uses prefix `top.trace.` and
suffix `.proof` for arguments. The problems use `x.top.trace.` and the
solutions add `.solution`. Within `Arche.SineCurve`, 0 is false and 1 is
true in discrete Bool. Lean's `IsPreconnected` allows empty subsets,
`IsConnected` adds nonemptiness. The definition of a path uses
`unitInterval`. For the general implication we demand a path for each
pair without an extra inhabitant. To refute `IsPathConnected` on either
specific nonempty set we exhibit two members with no `JoinedIn` path.
Continuous paths in an ambient plane whose values lie in the subset
are the subspace convention of `top.limits.quoted-subspace`.

| Atoms or task | Declarations and decisive steps |
| --- | --- |
| test, colour | `twoColours` uses the two values at a disagreeing pair as an open cover by fibres. Conversely assign true to the first open and false to its complement, identify the latter with the second open and use the open-fibre criterion for continuity. Empty and full inverse images are automatic. `emptyTest` checks vacuity. |
| forward, image, journey | `byPaths` compares times 0 and 1 on the composite. `imageTest` picks both preimages before restricting the codomain. It passes to the subtype topology in both directions. No target extension or nonemptiness assumption. |
| curve, aim | `trace` uses (0, 1], `curve` adds the segment. In `nearWall` choose a natural number above the rearranged threshold, invert the positive angle and use sine periodicity. The cutoff is arbitrary. |
| bounds, close | `inBox` checks both pieces. `closeTrace` traps all limits in the closed rectangle and splits at zero. At a positive abscissa use a sequence, continuity there and uniqueness. In reverse aim below min(ε, 1) and use maximum distance. |
| whole, compact | `curveConnected` uses `imageTest` on (0, 1], supplies an endpoint and pulls both ambient opens back to the trace by the neighbourhood test. `curveCompact` separately cuts the compact rectangle by the closed set. |
| full, included | `full` uses (0, ∞). `included` and `carry` drop the upper bound without changing any point or time. |
| last | `lastZero` takes the closed fibre in a compact time interval, uses the initial zero and excludes time 1. Its statement has no sine, sign or monotonicity premise. |
| obstruction | `obstruction` starts with **F**. Use `lastZero`, choose a strip around the height there, then a later b whose entire closed time interval stays inside. Positivity at b uses the last zero and nonnegativity in F. For each requested height use `nearWall`, then `intermediate_value_Icc`, then the positive graph equation. Heights ±1 force opposite strict signs on the centre. |
| converse.witness, wall | `endpoints` checks both members. `noCrossing` transports a proposed path to F. `continuum` joins connectedness, compactness and failure of path connectedness. The earlier closure equality has its own check. |
| extension, escape, printed | `printedConnected` applies `imageTest` on the entire positive interval, uses overlap at x = 1 and proves the union equality. `escapes` projects, takes a greatest coordinate m and tests m + 1. Only the first two conjuncts of `printed` are the book claim. |
| reverse.witness, descend, fold | `fold` has the continuous map, connected domain, exact image and its connectedness, connected singleton and exact disconnected inverse image. Test the latter by two open rays. `sameReport` evaluates both signs before any proposed colouring. |

The pinned Mathlib repository has an unbounded example in
`Counterexamples/TopologistsSineCurve.lean` by Daniele Bolla and David
Loeffler. We consulted it for comparison. No counterexample module is
imported. Our cutoff argument chooses a winding directly for each
requested accuracy. The height strip uses two strict inequalities
and the last zero is supplied by a separate compact-time theorem.

## Replay

Follow the Playwright setup in the [preview guide](../study/README.md).
The source reports need no private files. On an available copy add
`--copy "$PDF"` locally to resolve the positions.

```sh
python3 tools/source.py B.x2.1
python3 tools/source.py B.p039-042.trace
python3 tools/source.py top.trace.obstruction.proof
python3 tools/work.py coverage --edition B --passage B.p039-042 --unit B.p039-042
python3 tools/work.py coverage --edition B --passage B.p043-046 --unit B.p043-046
python3 tools/work.py coverage --edition B --passage B.p051-054 --unit B.x2.1
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/sine-curve.test.cjs tests/sierpinski.test.cjs tests/two-maps.test.cjs tests/separation.test.cjs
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
lake env lean ../tests/sine_curve.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

The formal inputs passed `lake build Arche` and the direct import test
including both TauCeti modules with a local copy of the pinned cache.
Lean 4.37.0-rc1, Mathlib `6ebcce37`, TauCeti `1ecb9b50`. All 20 axiom
reports contain only `propext`, `Classical.choice` and `Quot.sound`.
There is no finite calculation standing in for these assertions.
The generated catalogue declarations also passed with the exported Lake
path. Four negative imports gave type mismatches. We tried to transfer
compactness from K to F, to rule out paths in F using only the result for K,
to conclude nonemptiness from the pairwise path condition, and to replace
the right endpoint by an open cutoff in the definition of K.
The [chapter](../../commission/coverage/B.p039-042.trace.json) and
[exercise](../../commission/coverage/B.x2.1.json) records hash 15
proof and statement pairs with their formal inputs. The two witnesses
have independent types in the test. Automated checks leave proof
correspondence, independent mathematical and reading review on the
resulting revision and owner acceptance open.

The [browser tests](../../tests/sine-curve.test.cjs) cover direct entries,
keyboard operation, narrow layout, later disclosure, offline notes and
the neighbouring reading. The [catalogue tests](../../tests/test_sine_curve.py)
check the consumers of compactness, the subspace and closed singleton
requirements, and the optional status of the lamp return.

## Relay for #224

Read these suffixes after `M061/`. The four passage surveys are partial.
Reconcile all 24 starts in B.p051-054. The independent solution of
B.x2.1 remains a draft, as do B.x2.3 and B.x2.17. The other 21 are open. Check live claims and the
continuing assignment under #170 before opening any successor.

| Key | Remaining passage work |
| --- | --- |
| B.p039-042/components/union | Retain the epigraph and introduction, components and the path product (2.1). Supply the path image case, corollaries, quotient fibre theorem and diagram, both common-point arguments, Example 2.1, interval classification and supremum argument, homotopy invariance and the start of 2.7. Check the commentary about covers against 2.3. |
| B.p043-046/components/functor | Carry 2.7 through its geometric proof. Check both proofs of 2.8 and the diagrams. In defining π₀ on maps inspect which form of connectedness is needed. Finish operations, products, the rational coproduct puzzle, 2.10–11 with B.x2.6–7, local definitions, 2.12 and Examples 2.3–4. Keep the Figure 2.1 backlink. |
| B.p047-050/compact/closed | Finish the comb and Figure 2.2. Reconcile M067 before handling the Hausdorff quotient, diagonal and examples. Retain the compactness survey, finite intersection criterion, Theorems 2.15–18, corollaries, topology comparisons and constructions through the Heine–Borel proof continuing on 51. Compare the deferred product proof with M062 and M068. |
| B.p051-054/local/product | Keep the prior-page backlink. Establish the extrema result with a nonempty hypothesis. Resolve examples, tube lemma, local conventions, shrinking in 2.19, 2.20 and later constructions against M064, M067 and M072. |

**Next independent task** `M061/B.x2.2/local/fibres`. Preserve the whole
question at PDF 53, y 117.6. Test arbitrary codomains and the empty
domain. Give a complete proof or witness with the precise local
hypothesis. Compare B.x2.1 without assuming the codomain is discrete.

| Exercise key | PDF · y | Demand |
| --- | --- | --- |
| B.x2.1/connected/colours | 53 · 99.7 | Review both directions and the empty case here. |
| B.x2.2/local/fibres | 53 · 117.6 | Next task above. |
| B.x2.3/countable/metric | 53 · 157.5 | Disconnection and contrasting countable example. |
| B.x2.4/arithmetic/golomb | 53 · 186.4 | Check conventions for progressions and prove connectedness. |
| B.x2.5/components/product | 53 · 254.1 | Compare path components and arbitrary products, including choice. |
| B.x2.6/components/coproduct | 53 · 283.0 | All implications of 2.10. |
| B.x2.7/representable/empty | 53 · 301.0 | Reconcile the empty space before the coproduct criterion in 2.11. |
| B.x2.8/rationals/local | 53 · 318.9 | Local compactness failure in the subspace topology. |
| B.x2.9/local/product | 53 · 336.8 | Retain both local compactness and Hausdorff conclusions. |
| B.x2.10/bounded/functions | 53 · 354.8 | Interpret continuity and address both directions by proof or example. |
| B.x2.11/local/failures | 53 · 394.6 | Three construction failures with the product scope explicit. |
| B.x2.12/covers/radius | 53 · 423.5 | Uniform ball radius with the correct order of quantifiers. |
| B.x2.13/arithmetic/local | 53 · 463.4 | Return to the integer topology of Example 1.5. |
| B.x2.14/isometry/onto | 53 · 492.2 | Prove surjectivity and inverse continuity. |
| B.x2.15/compact/pair | 53 · 521.1 | Preserve (a), (b) and the request for sufficient conditions. |
| B.x2.16/ball/sequences | 54 · 73.8 | Compare the infinite-dimensional ball with finite-dimensional compactness. |
| B.x2.17/projection/closed | 54 · 102.7 | Prove closedness and give a failure. |
| B.x2.18/hausdorff/operations | 54 · 131.6 | Product theorem and quotient example. |
| B.x2.19/functions/product | 54 · 160.5 | Specify topology on domain and map space and prove the exact closure criterion. |
| B.x2.20/graph/closed | 54 · 200.3 | Both implications and necessity of compactness. |
| B.x2.21/closed/fibres | 54 · 240.2 | Separate two fibres then descend to the quotient. |
| B.x2.22/bijection/hausdorff | 54 · 269.2 | Test weakening homeomorphism to continuous bijection. |
| B.x2.23/diagonal/sequence | 54 · 298.0 | Compare both directions with 2.14 and M067. |
| B.x2.24/interval/extremes | 54 · 354.8 | Preserve (a) and (b). Check equality before imposing strict comparisons. |
