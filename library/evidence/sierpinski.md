# What survived the survey?

[M059 · #222](https://github.com/emanuelelongoni/arche/issues/222) ·
[Try the file](../study/sierpinski.html) · [Cluster](../clusters/top-sierpinski.json) ·
[Lean](../../lean/Arche/Lessons/Sierpinski.lean) · [Import checks](../../tests/sierpinski.lean)

**Includes solutions.** Start at `M059/B.p005-008/continuity/binary`.
The corresponding printed example belongs to
`M060/B.p022-025/opens/characteristic`. One set of proofs serves both.

## Choose a question

1. [The file](../study/sierpinski.html#file) asks what can be recovered
   when a survey loses its open sets. One route introduces inverse images
   by marking columns. The short route keeps the notation. Both assume
   sets, membership and equality of functions by their values. Before
   deciding whether a proposal works, try to reconstruct a row with
   no entries. A rule producing a distinct row for each constant label
   needs another look.
2. [The second key](../study/sierpinski.html#switch) starts with its
   own spaces. If someone suggests complementing the ones, compare the
   resulting set site by site with the zeroes. A failed proposal should
   exhibit a continuous row, then the subset it gets wrong. For the
   same obstruction in a different question visit
   [the two alarms](../study/separation.html#alarms). Keep this tab open.
3. [A change of sites](../study/sierpinski.html#move) puts the contractor
   before the survey in the composite. Each open U in the second space
   gets its own test. If the proposed proof picks a single row once and
   for all, check where the quantifier over U went. The failed-open
   task asks for a particular row.
4. [A column](../study/sierpinski.html#column) uses the pointwise test
   from [the sensor lesson](../study/family.html#diagonal). Only this
   optional task needs the topology on the space of rows. The site x
   stays fixed, the setting z varies and the open lives in Z. No claim
   of continuity with both inputs moving is made. Close the sensor tab
   to try the same column again.

Each question has two hints, an editable attempt and a complete
comparison. The notes last in that tab until reload. No automated verdict,
persistent history or credit. Without scripts, the native disclosures
work but browser Find may open an answer.

## Read the source in order

The [chapter 0 map](../sources/B.p005-008.inverse-images.json) records
the groundwork. The [chapter 1 map](../sources/B.p022-025.sierpinski.json)
records the actual classifier. The supplied copy of Bradley, Bryson and
Terilla, *Topology*, begins with the preface. Its digest matches B in
the [edition register](../../commission/editions.json). The maps give
section, label, order, inclusive pages and heading offset in points.
The number of each chapter opener is inferred from its next page.

| PDF / print | What is carried forward |
| --- | --- |
| 3–4 / 1–2, Definition 0.1 and following paragraph | The open-set axioms and closed complements. |
| 5 / 3, Definition 0.3 and 7 / 5, Top in Example 0.3 | Continuity by inverse images and the notation Top(X, S) for the actual maps. |
| 9–10 / 7–8, maxim before Definition 0.6 | The motivation for recovering a feature of X from maps. No invocation of Yoneda. |
| 10 / 8, second half of Definition 0.6 | Precomposition. In the new problem first copy functions on sets, then test whether the copies are continuous. |
| 22 / 21, Example 1.2 | Specialise the empty source to the survey key. |
| 24 / 23, Example 1.9 | The singleton {1} is open. The authors write a characteristic function and recover the original open from it. Supply the preimage computations and pointwise inverse checks. |
| 24 / 23, Example 1.10 | The opening sentence looks back at recovery. Its question about points stays with M060. |

The file, the second key, the failure, the change of sites and the column
are Archē tasks. They add no numbered exercise starts. At integration
through `a49a7234` the live catalogue, migration crosswalk and pending
references had no competing classifier. The existing
[topology and continuity convention](../atoms/top-limits/top.limits.continuity.yaml)
and [functions convention](../atoms/cat-products/cat.products.arrows.yaml)
are used only for the indicated parts. No category course is assumed.

* M067 supplies the [same two sites](../atoms/top-separation/top.sep.example.yaml)
  and [closed complements](../atoms/top-separation/top.sep.closed-set.yaml).
  Its [one-way detection failure](../atoms/top-separation/top.sep.orient.witness.yaml)
  and the failed decoder use the very same missing open. The former
  is an optional connection. Neither T₀ nor T₁ is required.
* M064 supplies the [pointwise topology](../atoms/top-family/top.family.product.yaml)
  and [fixed-site criterion](../atoms/top-family/top.family.test.yaml).
  Its compact-open theorem is a different test. Here no compactness
  or separation is required.

## Compare the proofs

All new IDs are drafts under [top-sierpinski](../atoms/top-sierpinski/).
Read each row below as `top.sierpinski.<name>` with proof suffix
`.proof` unless a witness is indicated. The four exact problem and
solution pairs have prefix `x.top.sierpinski`, names `file`, `change`,
`move`, `column` and solution suffix `.solution`.

The [module](../../lean/Arche/Lessons/Sierpinski.lean) uses
`Arche.Sierpinski`. Its `Bool` means 0 = false and 1 = true. Topologies
are explicit. The parameter b is the entry whose singleton is open.
For true the topology is M067's `Arche.Separation.oneWay` and
`opens` invokes its `readings`. For false, `reversed` requires each
open containing 1 to contain 0, and `opens` checks the list by cases.
Classical membership decides the branch of `write` for an arbitrary
subset. The equivalence uses subtypes of actual functions and subsets.

| Target or witness | Prose steps and public Lean declarations |
| --- | --- |
| test, zero | Require the selected singleton by continuity, then exhaust all three opens with `continuous_def`. Use `test true` and `test false` respectively. |
| record | `readWrite` computes the fibre by membership. `record` then uses openness. Both are needed for the stated conclusion. |
| classify | Read by `test`, write by `record`, recover the patch by `readWrite` and the row by `writeRead` on its two possible values. `classify true` gives the equivalence and both entry rules. |
| restore | `restore true` gives literal family equality on X. Include every open via its characteristic row and exclude extraneous subsets by continuity. |
| empty | `noSites true` constructs the empty function, proves it qualifies and proves uniqueness on each side by empty elimination. Includes the fibre and ∅ = X. |
| wrong | `wrongFibre` identifies the complement of the ones by cases, then uses `test false` and the closed-set convention. |
| switch.witness | `wrongKey` computes both inverse images of Boolean negation, checks continuity from the old to the new key and refutes openness of the reported singleton. |
| repair | Apply `test`, `classify` and `noSites` with false. Both operations now use 0. |
| audit | `audit` pulls back twice by definition and then chooses the characteristic row for each open. `copyOnes` reads its composite by `readWrite`. |
| catch | `catchRow` pairs eligibility of the selected row with failure of its copy on the prescribed open. |
| columns | `columns` uses `Arche.MapFamily.pointTest`, then `test true` on each column. |

### Replay

Use the [study setup](../study/README.md) in a checkout. The source
commands work publicly. Add `--copy "$PDF"` locally for byte-checked
page locations.

```sh
python3 tools/source.py B.p005-008.inverse-images
python3 tools/source.py B.p022-025.sierpinski
python3 tools/source.py top.sierpinski.switch.witness
python3 tools/work.py coverage --edition B --passage B.p005-008
python3 tools/work.py coverage --edition B --passage B.p022-025
NODE_PATH="$PWD/build/study/node_modules" node --test tests/sierpinski.test.cjs tests/separation.test.cjs tests/family.test.cjs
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
lake env lean ../tests/sierpinski.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

An additional import test at `0a8a3ab4` asked `record` for both
continuity and the exact fibre. The original declaration returned
only continuity, although `readWrite` separately supplied the fibre.
The revised declaration exposes both conclusions together. The test
also checks the inverse laws before any topology is imposed.

At `a34ebaab` the project and both TauCeti modules built, and the
[public import check](../../tests/sierpinski.lean) and generated catalogue
imports passed. Lean 4.37.0-rc1, Mathlib `6ebcce37`, TauCeti
`1ecb9b50`. Each axiom report lists only `propext`, `Classical.choice`
and `Quot.sound`. The two-site example is proved in Lean. No separate
finite replay is claimed. The [chapter 0](../../commission/coverage/B.p005-008.inverse-images.json)
and [chapter 1](../../commission/coverage/B.p022-025.sierpinski.json)
import records cover the eleven proofs,
their statements, the module, public test and pins. They cannot assess
changes to other dependencies or the teaching. Independent mathematical
review, an assembled reading and owner acceptance remain open.

## Relay for #222

All six passage surveys and six numbered starts remain open as whole
units. Preserve the two occurrence maps above. The next bounded task is
`M059/B.x0.2/continuity/basis`. Keep the intact problem, establish
the inverse-image union argument and compare its basis hypothesis with
the complete three-open check here. Consult M066 for bases and M060
for initial topologies before writing.

| Stable demand under M059 | Open work |
| --- | --- |
| B.p001-004/basis/refinement | Reconcile the preface and introduction, the topology comparisons, Definition 0.2 and metric balls continuing on PDF 5 with M066. |
| B.p005-008/category/axioms | Finish the metric examples and continuity laws, the category and size conventions, examples and split arrows continuing on PDF 9. |
| B.p009-012/maps/iso | Check Examples 0.4–5, both tests of Theorem 0.1, size discussion, functors and examples continuing on PDF 13. |
| B.p013-016/yoneda/identity | Account for fullness and faithfulness, naturality, both variances of Yoneda, the Set example and the functions discussion continuing on PDF 17. |
| B.p017-020/sets/universal | Finish cancellation, the empty set and singleton, products, coproducts, exponentiation, adjunction and posets. |
| B.p021-021/exercises/labels | Retain all six headings and reconcile their subparts, diagrams, hints and the discrepancy in 5. |

All exercise starts are on PDF 21, printed 19. Offsets below follow
the [starts register](../../commission/starts.csv).

| Stable demand under M059 | y | Open work |
| --- | ---: | --- |
| B.x0.1/subbasis/generate | 99.7 | Construct the coarsest topology and prove the finite-intersection basis assertion. |
| B.x0.2/continuity/basis | 139.6 | Both directions for an arbitrary basis on the target. |
| B.x0.3/morphisms/examples | 168.5 | Parts a–e on split maps, a nonsplit epi, two inverses, a Top counterexample and mutual monomorphisms. |
| B.x0.4/universal/algebra | 287.3 | Initial and terminal objects, products and coproducts in each of Grp and Vect over k. |
| B.x0.5/isomorphism/direction | 316.2 | The request for the other part of Theorem 0.1 repeats the postcomposition formula proved on PDF 10–11. Preserve the printed task, check that formula and address the omitted precomposition direction separately. |
| B.x0.6/yoneda/evaluation | 345.1 | Carry the identity hint through a complete natural correspondence. |

At the chapter boundary retain `M060/B.p022-025/points/terminal`
for Example 1.10 and the remaining demands of Example 1.2. Neither
this opening nor the source map settles that passage survey.
