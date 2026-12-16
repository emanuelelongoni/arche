# Which sets can the readers detect?

[M060 · #223](https://github.com/emanuelelongoni/arche/issues/223) ·
[Try the cards](../study/two-maps.html) · [Cluster](../clusters/top-choice.json) ·
[Chapter 1](../sources/B.p030-033.arrows.json) · [Lean](../../lean/Arche/Lessons/TwoMaps.lean) ·
[Import checks](../../tests/two_maps.lean)

**Includes solutions.** Opening demand `M060/B.p030-033/arrows/subbasis`.
Keep the backlink from `M060/B.p034-037/directions/summary` with it.

## Read and return

Try [the copy machine](../study/two-maps.html#cards) before looking at
the formulas. The extra demand is to detect the absence of a stamp.
For a first reading use sets, membership, functions and composition.
The longer entry introduces inverse images by gathering cards. Both
entries give the lamp space, open-set axioms and continuity test.

* [Two maps](../study/two-maps.html#maps) rebinds X, A, B and Z.
  No earlier machine or example is assumed. The generating rules are
  given in the question. Hint 1 asks what continuity forces. Hint 2
  introduces safety for the inverse image under the chosen h. The hard
  direction uses all three closure rules, including arbitrary unions.
* [Entrances](../study/two-maps.html#entrances) can be tried independently.
  The first hint requires only continuity. The second offers the
  construction and asks the reader to check the topology axioms.
  There is no joint surjectivity condition.
* [Change a wire](../study/two-maps.html#wire) restates both spaces and
  functions. Try the four possible subsets before looking up the general
  tests. Check a flash first, then reverse direction. Both arrow tests
  are used in the solution. A previous attempt at the first puzzle is
  optional. Try [the matching and gluing squares](../study/topology.html)
  in a new tab, then return to the exact prediction.

All four tasks have two hints and a worked comparison. Keep a different
solution for review. The page has no automated assessment and keeps notes
only until reload. Without scripts native disclosures work but browser
Find may open them. The file names and fragments above give the entry
points within this revision.

## Source and reuse

In the supplied copy of Bradley, Bryson and Terilla, *Topology*, the
[public map](../sources/B.p030-033.arrows.json) uses the B digest in
the [edition register](../../commission/editions.json). The y offsets
in points start at the top of each physical page.

| PDF / print | y | Use |
| --- | ---: | --- |
| 32 / 31 | 72.5 | §1.4.1, the coarsest topology for projections |
| 32 / 31 | 250.9 | §1.4.2, Theorem 1.3, map into a product |
| 34 / 33 | 72.5 | §1.5.1, the finest topology for inclusions |
| 34 / 33 | 206.0 | §1.5.2, Theorem 1.4, map out of a coproduct |
| 34–35 / 33–34 | 462.1 | The summary after Example 1.20 pairs the constructions and points towards chapter 4 |

The printed claims concern arbitrary families of projections or
inclusions. Only [the source comparison](../atoms/top-choice/top.choice.context.yaml)
is assigned to those occurrences. The arbitrary pair of functions,
subbasis proof, experiment, wrong proposal and repair are original.
Leave the identification with the published bases, uniqueness, the
full families and especially B.x1.8 open. The lamp uses the {1}
convention of Example 1.9 through the existing records below.

At integration `afd1b907` the live records, migration crosswalk and
pending references had no exact match for this pair of constructions.

* M059, [the survey](../study/sierpinski.html), reconstructs opens using
  **all** continuous binary functions. Our machine test fixes two
  functions before choosing a topology. Both readings can use the
  [same two-point space](../atoms/top-separation/top.sep.example.yaml)
  from M067, including its list of opens. No separation axiom is used.
* M063 supplies [the conventions](../atoms/top-limits/top.limits.continuity.yaml).
  Its [pullback trial](../atoms/top-limits/top.limits.pullback.finest.witness.yaml)
  tests a matching-pair record from an indiscrete space. Here the source
  has three opens, and no matching condition. The [pushout test](../atoms/top-limits/top.limits.pushout.test.yaml)
  asks for the other direction. The [source dispute](topology.md)
  remains local to PDF 81 and 83, compared with 86. Chapter 1 gives
  the correct pairing. We do not change the inherited product,
  subspace, coproduct or quotient assumptions of that reading.
* M066.q01 and B.x0.1 still need the basis of finite intersections,
  including the empty intersection and its refinement application.
  The present induction works directly with generated opens.
  In M064 the [quoted background](../atoms/top-family/top.family.background.yaml)
  includes a general subbasis criterion. Our reverse implication uses the
  reusable safety lemma, with the two families supplying its premise.
  It requires neither a map-space topology nor compactness.


## Check the routes

All new [atoms](../atoms/top-choice/) are drafts. Prefix each name below
with `top.choice.`. For each statement the argument has suffix `.proof`.
The four problems and exact solutions use `x.top.choice.` with the names
`cards`, `maps`, `entrances`, `wire` and solution suffix `.solution`.
The [claim](https://github.com/emanuelelongoni/arche/issues/223#issuecomment-7757795452)
and open PR check found no competing owner for this pair.

The [module](../../lean/Arche/Lessons/TwoMaps.lean) is in
`Arche.TwoMaps`. The middle type X is bare. A, B and Z carry independent
topologies and can live in different universes. No size, inhabitedness,
separation or factorisation assumptions. Lean orders topologies by
reverse inclusion of opens. Its ⊥ is discrete and ⊤ indiscrete.
`least` and `greatest` spell the inclusions out on each subset.
`Bool` has 0 = false and 1 = true, and S denotes
`Arche.Separation.oneWay`. Use the explicit topologies in
`Continuous[domain, target]` to tell lamp and card apart.

| Demand | Compare prose against the named declarations |
| --- | --- |
| cards · finest.witness | `wrongChoice` admits both readers with all subsets open and checks inclusion of every competing open. Its two reports are the identity and `alwaysOff`. The latter pulls back to ∅ or the whole space by testing membership of 0. Check the discrete blank singleton, its exact inverse image and `noBlank` before rejecting the machine. |
| cards · copy | `copyTest` requires the flash singleton for every competing first reader. Use `flash`, identity and `alwaysOff`. The first report is definitionally h and the second constant. This direct proof needs no general construction. |
| maps · initial, least | `demands` takes the disjunction of the two existential descriptions. `initial` uses `generateFrom`. In `least` put each inverse image into the corresponding family. For arbitrary competitors use `le_generateFrom_iff_subset_isOpen`, the closure rule of the generated topology, and split membership into the two demands. |
| maps · map-in | `mapIn` pulls back twice for each report. Conversely use the two report hypotheses on their respective generators, with equality of successive and composite inverse images by definition. `safeOpen` gives the induction on `GenerateOpen`, taking the whole set, twofold intersection and an arbitrary union via `preimage_sUnion`. This is the subbasis argument itself. |
| entrances · final, greatest | `finalSpace` checks the axioms in both domains. For each union it takes the union over the same family. `greatest` reads each component of the test, then uses both continuity assumptions on an arbitrary competing open. |
| entrances · map-out | `mapOut` uses successive inverse images. In reverse it builds the conjunction on the inverse image of each D from the two composite hypotheses. |
| wire · swapped-readers | `flashSets` computes the two inverse images. `readerSpace` exhibits both singleton generators, then exhausts the subsets by `fourSets`, testing membership of 0 and 1. `newReaders` rewrites the topology in `mapIn`. |
| wire · swapped-entrances | `entranceSpace` rejects the two singletons separately via the first and second entrance. It checks ∅ and the whole set directly and uses `fourSets` to exhaust the alternatives. `newEntrances` rewrites the topology in `mapOut`. |
| wire · revisit | `caught` reuses the second inverse image in `flashSets`, keeps the identity report continuous and contradicts `noBlank` for the other. |

### Replay

Use the [study setup](../study/README.md) for Playwright. The source
report works without a PDF. Add `--copy "$PDF"` locally to compare
the exact edition and get the five locations.

```sh
python3 tools/source.py B.p030-033.arrows
python3 tools/source.py top.choice.finest.witness
python3 tools/work.py coverage --edition B --passage B.p030-033 --unit B.p030-033
python3 tools/work.py coverage --edition B --passage B.p034-037 --unit B.p034-037
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/two-maps.test.cjs tests/topology.test.cjs tests/sierpinski.test.cjs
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
lake env lean ../tests/two_maps.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

The formal inputs at `f9dec93e` passed the project build, the two
TauCeti imports, the [type checks](../../tests/two_maps.lean) and
the generated catalogue checks using a local copy of the pinned cache.
Lean 4.37.0-rc1, Mathlib `6ebcce37`, TauCeti `1ecb9b50`.
The axiom reports contain only `propext`, `Quot.sound` and in some
declarations `Classical.choice`. The witness and the four-subset
exhaustion are proved in Lean. No separate computation is claimed.
On a temporary copy of the import test, asking for only the first
report, only the second journey and an indiscrete reader topology
instead of discrete produced three type mismatches.

The [coverage record](../../commission/coverage/B.p030-033.arrows.json)
hashes eight exact proof/statement pairs, the module, public test
and pins. The witness is checked by the import test and tracked as a
witness separately from the eight proof atoms. Import fingerprints
do not assess prose correspondence, later changes to other modules,
or teaching. Independent mathematical and assembled reading reviews
at the resulting revision, then owner acceptance, remain open.

## Relay for #223

The five passage surveys and fifteen numbered starts remain open as
whole units. Keep the two existing contributions in B.p022-025 and
B.p030-033 separate. The continuation on B.p034-037 only carries
a backlink for this reading. Count the four original tasks once.
Use the following suffixes after `M060/`.

| Passage key | Remaining demand |
| --- | --- |
| B.p022-025/points/terminal | Reconcile the chapter plan, Examples 1.1–8 on cofinite, empty and singleton, order, arithmetic, spectra, finite and sequence norms with M059, M067 and the spectrum reading. Preserve M059’s Example 1.9 and partial 1.2. Finish points in 1.10, the two directions of probes, paths, distance and continuous bijections in 1.11–13, then the four-construction plan. |
| B.p026-029/subspace/identity | Definition 1.1, the one-map intersection construction, Definition 1.2 and Example 1.14, both parts of Theorem 1.1 including the two identity directions. Inspect the wording about individual intervals versus unions in 1.15. Retain the quotient relation, Definition 1.3 and first characterisation. |
| B.p030-033/product/basis | Account for the caution about extrema, Theorem 1.2 and its diagram, factoring through a quotient, Examples 1.16–18 with the surface diagrams and projective comparison. For §1.4 retain Definition 1.4, finite support, intersection argument, basis equivalence, Theorem 1.3 and both diagrams and the separate-continuity failure of 1.19. Then Definition 1.5 and §1.5.1. The source pairing here leaves these arguments open. |
| B.p034-037/coproduct/identity | Continue §1.5.1. Reconstruct the general test, diagram and uniqueness in Theorem 1.4, Example 1.20, the four-way comparison and chapter 4 pointer. In §1.6 check homotopy classes, composition, the functor and invariants, the codomain notation in 1.21 and the fixed-endpoint path discussion. Reconcile exercise starts 1–11 separately. |
| B.p038-038/exercises/diagrams | Finish exercise 11 across the page boundary. Preserve the diagrams in 12–13, Definition 1.6 inside 14, and all parts through 15. |

Next independent task **M060/B.x1.8/product/identity**. Preserve both
demands in order. Use the actual arbitrary product with its finite-support
basis. Identify it with the projection-generated topology and prove the
map-in criterion. Recover the topology from the test in both directions
using identities between competing topologies. Keep the empty index set
and empty factors in view. Reconcile the binary case with M063 and
notify M066 before assigning another basis proof.

Offsets follow the [start register](../../commission/starts.csv).
The two physical pages 37 and 38 are printed pages 36 and 37.

| Exercise key | PDF · y | Open demand |
| --- | --- | --- |
| B.x1.1/orders/three | 37 · 99.7 | All labelled three-point topologies and their inclusion diagram. |
| B.x1.2/euclidean/product | 37 · 128.6 | Identify the metric and finite product opens in both directions. |
| B.x1.3/zariski/sketch | 37 · 157.5 | Verify the topology. Keep both basic spectrum sketches and the harder integer polynomial case. |
| B.x1.4/path/four | 37 · 186.4 | Retain the seven listed opens, endpoints, proposed path and continuity check. |
| B.x1.5/norms/finite | 37 · 232.3 | Homeomorphism for two norms over either base field. |
| B.x1.6/sequences/infinity | 37 · 261.2 | Distinguish the bounded sequences from each finite-p space. Compare M066. |
| B.x1.7/functions/norms | 37 · 279.2 | Compare the supremum and integral topologies with a witness. |
| B.x1.8/product/identity | 37 · 345.2 | Full projection test and uniqueness as above. |
| B.x1.9/subspaces/product | 37 · 385.0 | Compare both orders, preserving the universal-properties-only instruction for a positive result. |
| B.x1.10/quotient/identity | 37 · 501.6 | Theorem 1.2, including characterisation and the role of surjectivity. |
| B.x1.11/quotients/product | 37–38 · 519.5 | Compare both orders, track the product surjectivity assumption and preserve the requested method or counterexample. |
| B.x1.12/kernel/coequaliser | 38 · 117.6 | Rebuild the relation, projections and quotient universal property in Top. |
| B.x1.13/image/equaliser | 38 · 252.6 | Inspect the generated relation, the empty-image case for the constant arrow and the equaliser claim. |
| B.x1.14/images/quotient | 38 · 346.5 | Keep Definition 1.6, both contrasting continuous surjections and the quotient consequence for either hypothesis. |
| B.x1.15/disc/sphere | 38 · 476.0 | Collapse exactly the boundary and prove the resulting map a homeomorphism. |
