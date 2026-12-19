# What if nobody used the green?

[M026 · #189](https://github.com/emanuelelongoni/arche/issues/189)
· [Read and try](../study/yoneda.html)
· [Blueprint](../clusters/cat-yoneda.json)
· [Drafts](../atoms/cat-yoneda/)
· [Certificates](../../lean/Arche/Lessons/Category/Yoneda.lean)
· [Public import](../../tests/yoneda.lean)

Opening key `M026/S.p369-372/identity/covariant`. This guide contains answers.

## Five ways in

1. [Two tiles](../study/yoneda.html). Bring sets and function composition.
   Try a target that includes one unused colour. If the poster changes,
   compare the two paths starting at the same painting. Ask which rule
   could survive all changes. The failure alone leaves this question open.
2. [One question](../study/yoneda.html#one). The long entry builds
   the square. A reader who knows functors can take the shorter entry.
   Either route gives the input direction and the naturality equation.
   The optional [lamp](../study/forget.html#marks) uses group notation
   and postcomposition on singleton marks. Return at the question about
   one input. No group argument is required here.
3. [Smith’s question](../study/yoneda.html#point). Try representing
   the identity on Set. The two directions are written out, so one can
   try a domain before knowing Yoneda. The solution uses the construction
   in the one-question argument. A reader who needs that step can visit
   it and return to the same domain.
4. [All domains](../study/yoneda.html#represent). Keep the first
   solution closed to try both directions unaided. This extension asks
   explicitly for the covariant bijection. Choose the decoder as the
   natural transformation. Check that the encoder recovers even the
   identity and the constant at the answer.
5. [Return](../study/yoneda.html#return). The receipt stands on its own.
   Even allowing unseen colours leaves exactly two possible rules. A
   reader who used Yoneda on the decoder is revisiting the same evaluation
   formula. The extra work is recognising it, proving exhaustion and
   predicting one output under a new condition.

A note survives a same-page return or a detour in another tab. Reloading
can discard it. Edit and compare solutions yourself, including repairs
described in different words. There is no grading or stored learning
history here. With scripts enabled the closed hints and solutions are
outside browser Find. Without scripts they use native disclosures and
Find may open a match.

## Reuse and scope

The live catalogue, older crosswalk, pending ledgers and local topic
branches had no existing draft of this covariant core argument or
palette problem on the integration line. The frozen graph supplies no
live prerequisite. The opening claim uses `cat.yoneda.*` and
`x.cat.yoneda.*`. No inherited IDs or pins change.

* [M024](../atoms/cat-forget/cat.forget.post.yaml) gives postcomposition
  in Set, exactly right for the palette and encoder. For a general
  locally small C, [hom](../atoms/cat-yoneda/cat.yoneda.hom.yaml)
  uses identities and associativity of arrows. The [functor laws](../atoms/cat-forget/cat.forget.functor.yaml)
  are shared. [M014](../atoms/cat-size/cat.size.small.yaml) uses two
  particular levels. The core argument allows independent object and
  arrow levels.
* [M025](../atoms/cat-bidual/cat.bidual.transformation.yaml) fixes
  the family before varying the arrow. Use that definition and the
  [component condition](../atoms/cat-bidual/cat.bidual.iso.yaml).
  Compared the work at `b1b33e33` and incorporated its revised integration
  at `a425eeb3`. Neither linearity nor the finite-dimensional inverse
  argument is needed. The encoder and decoder squares here are each
  checked directly. The [representation convention](../atoms/cat-yoneda/cat.yoneda.representation.yaml)
  supplies both natural transformations and both inverse equations.
  In particular the necessity argument receives a natural decoder.
* [Singleton as terminal](../atoms/cat-products/cat.products.singleton.yaml)
  concerns maps **into** the singleton. Here they go **out**.
  [Evaluation at one](../atoms/homomorphisms/grp.homs.evaluate-at-one.yaml)
  uses integer powers and homomorphisms. A common word does not justify
  identifying those maps with natural transformations. Universal elements
  and comparisons with M096 remain to be assembled.

## Inspect the proof

In `Arche.Yoneda`, Lean writes f ≫ g for g ∘ f. The object level u
and arrow level v are independent. H A is `coyoneda.obj (op A)` and
F lands in Type v, the level of the hom-sets. The equivalence relates
the possibly larger type of transformations to F(A). It keeps A and F
fixed. Smith calls the covariant case a representation, corresponding
to Mathlib’s corepresentation. The natural isomorphism displayed in
the lesson points from the identity to H S.

| Consumer | Named steps and Lean scope |
| --- | --- |
| [Hom](../atoms/cat-yoneda/cat.yoneda.hom.proof.yaml) and [prepending](../atoms/cat-yoneda/cat.yoneda.prepend.proof.yaml) | `post` fixes A and uses the identity and composition laws on g. `prepend` prepends f ∶ B → A and checks the square by associativity. `pre` evaluates at any g and removes the identity after f. |
| [Build](../atoms/cat-yoneda/cat.yoneda.build.proof.yaml) | `read` names the proposed evaluation. `natural` applies the composition law on e. `build` compares the two paths on all inputs. |
| [Read](../atoms/cat-yoneda/cat.yoneda.read.proof.yaml) and [recover](../atoms/cat-yoneda/cat.yoneda.recover.proof.yaml) | `readBuilt` uses F on the identity. `chase` puts id at the top left of the given square for g and removes the identity before g. `buildRead` compares at all objects and inputs. |
| [Bijection](../atoms/cat-yoneda/cat.yoneda.core.proof.yaml) and [one question](../atoms/cat-yoneda/x.cat.yoneda.input.solution.yaml) | `core` packages those inverse equations. `tau` then compares this equivalence with TauCeti’s `Functor.CorepresentableBy.natTransEquiv` on H A. `restricted` specialises the chase at H B and identifies a unique f by its identity value. The [restricted proof](../atoms/cat-yoneda/cat.yoneda.restricted.proof.yaml) uses this later route. |
| [Palette](../atoms/cat-yoneda/x.cat.yoneda.palette.solution.yaml) and [witness](../atoms/cat-yoneda/cat.yoneda.adequate.witness.yaml) | Work at Type 0. False and true in Bool label R and B. `pick` tests surjectivity classically. `palette` checks the range at every painting. The identity painting hits both colours. `addGreen` includes them into Option Bool as some false and some true, missing none. One path gives some true, the other some false, refuting the universal equation. |
| [One domain](../atoms/cat-yoneda/x.cat.yoneda.point.solution.yaml) and [singleton](../atoms/cat-yoneda/cat.yoneda.singleton.proof.yaml) | At any level, `constant` checks the encoder square by evaluation. `represent` builds the decoder via the inverse of `core`, then checks both composites. The second uses b = a. `point` supplies PUnit. |
| [Bijections without naturality](../atoms/cat-yoneda/cat.yoneda.pointwise.witness.yaml) (#361) | `Arche.Lessons.Category.PointwiseBijections.pointwise` in [PointwiseBijections.lean](../../lean/Arche/Lessons/Category/PointwiseBijections.lean), at any level. Two codes are exchanged at one set. Every component keeps a two-sided inverse and the square from the singleton into that set fails. The step table is in the atom’s scope. |
| [Necessary condition](../atoms/cat-yoneda/cat.yoneda.forced.proof.yaml) and [all domains](../atoms/cat-yoneda/x.cat.yoneda.all.solution.yaml) | `evaluate` specialises the identity chase in Set. `forced` obtains a from the inverse transformation, compares two functions at S, undoes the decoder and evaluates the resulting equality at b. `represents` combines the implications. |
| [Repairs](../atoms/cat-yoneda/cat.yoneda.repairs.proof.yaml) and [return](../atoms/cat-yoneda/x.cat.yoneda.return.solution.yaml) | `classify` takes an arbitrary raw rule, bundles the change equation and uses evaluation. Conversely `poster` supplies naturality for each fixed tile. `gallery` separates the two rules by the inverse equivalence, exhausts the two possible identity readings and predicts the receipt under inclusion. |

## Continuing assignment

Peter Smith, *Introducing Category Theory*, third edition 3.4a.
The three linked source maps contain 17 printed positions in points from
the page top, on one-based physical pages. The eight allocation surveys
remain open under [#189](https://github.com/emanuelelongoni/arche/issues/189).
Prefix each next key with `M026/`. The middle column gives printed pages.

| Allocation | Print | Disposition and next demand |
| --- | --- | --- |
| [S.p357-360](../sources/S.p357-360.pre.json) | 339–342 | Hom reminder, Theorem 178, 179(2), statement of 180. `S.p357-360/prepend/composite` checks 179(1),(3). Keep the historical introduction, the isomorphism note, distinctness and the direct proof of 180 through 361. |
| S.p361-364 | 343–346 | The preceding map continues to the uniqueness argument and locates the covariant part of 182. `S.p361-364/dual/postcompose` takes all four parts of 181. Keep the size note, both directions in 182, the two embeddings, 183–186, their history and the opening Cayley comparison. |
| S.p365-368 | 347–350 | `S.p365-368/cayley/one-object` connects the action argument with Cayley’s theorem. Retain the preorder comparison, exponential law with the omitted naturality, interpretative discussion and the two-step programme for the full lemma. |
| [S.p369-372](../sources/S.p369-372.core.json) | 351–354 | Covariant 187, including its candidate and both chases in the order of §39.2(c). `S.p369-372/dual/identity` proves the contravariant exercise. Retain the separate surjectivity and injectivity presentation, notes on naming and variance, motivation for formal naturality and the start of 188. |
| [S.p373-376](../sources/S.p373-376.q01.json) | 355–358 | Definition 140, covariant clause, and §40.2(a) through 194, with added decoder and necessity. `S.p373-376/natural/object` closes 188. Keep 189–190 with dual exercises and size remarks, the dual definition, 191–193, the limits motivation and singleton interpretation. |
| S.p377-380 | 359–362 | `S.p377-380/forget/monoid` tries both proposed monoids and proves 195. Retain the omitted proofs in 196, finite group obstruction, both powerset variances, 197–198 and the product functor exercise starting 199. |
| S.p381-384 | 363–366 | `S.p381-384/product/identity` finishes the product calculation. Keep 200 and its companion questions, Definitions 141–142, both variances in universal elements, 201–202 and the start of the comma correspondence. |
| S.p385-387 | 367–369 | `S.p385-387/elements/comma` supplies the comparison in 203. Keep 204–208, initial versus terminal conventions, cone notation and size, the omitted naturality, exponential uniqueness and the closing question about explanation. |

Next independent writing unit `M026/S.p369-372/dual/identity`.
Use the reversed hom-variable and check the square at an arrow into A.
Track the earlier dual exercise separately. Check claims and prior
results before opening a successor. Independent mathematical, source
and assembled readings of this revision are pending, as is owner
acceptance. All records remain drafts.

## Reproduce

Use the [study preview setup](../study/README.md) for Playwright.
From the repository root run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/yoneda.test.cjs
python3 tools/source.py cat.yoneda.core.proof
python3 tools/source.py S.p373-376.q01
python3 tools/work.py coverage --edition S --passage S.p369-372 --unit S.p369-372
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_yoneda.py
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/yoneda-imports.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/yoneda.lean
lake env lean --stdin < ../build/yoneda-imports.lean
```

Writer checks used an isolated copy of the pinned Lake cache with
Lean 4.37.0-rc1, Mathlib `6ebcce37335b` and TauCeti `1ecb9b509a56`.
The project and both TauCeti targets built, the public import passed and
the generated declaration list passed. Across 17 axiom inspections only
`propext`, `Quot.sound` and `Classical.choice` appeared. The witness is
a Lean proof. There was no separate finite replay.

The proof records fingerprint the ten proof imports at `23143ace`.
Final prerequisite edits before that commit left the Lean inputs and
generated declaration list unchanged. Both graph and anchor checks
passed. The catalogue reports 38 draft atoms with explicit prerequisites,
ten proofs with exact targets and three reasoned links. All three source
records matched the supplied copy.

Review of `13df7848` found that the definition left naturality of the
decoder implicit and two script-disabled tests used the browser default.
The repair gives both maps explicitly and checks the actual scripting
mode on each page. All four focused Python tests and eleven offline
browser tests passed after repair, including all five direct entries
with and without scripts and keyboard access to evidence. All ten import
fingerprints remain current. The earlier Lean checks apply to unchanged
inputs. The full Python suite is left to integration.
