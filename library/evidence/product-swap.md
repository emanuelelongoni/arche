# Which wire goes where?

M017 · [Try the questions](../study/product-swap.html) · [Earlier dial](../study/pair-codes.html#prediction) · [Cluster](../clusters/cat-products.json) · [Issue 272](https://github.com/emanuelelongoni/arche/issues/272)

## What the two proofs share

Keep the chosen projections. A change of their order changes the request.
The two proofs agree on the forward map because they impose the same two
equations at Q. In the first proof below the comparison theorem supplies
reversibility. In the second the reader proves both identities directly.

Smith, *Introducing Category Theory*, third edition 3.4a. Physical pages
include the cover. The three public records give the digest and heading
positions from the top of the page, in points.

| Occurrence in reading order | Disposition |
| --- | --- |
| [§12.4(b), 40](../sources/S.p120-123.order.json), PDF 123 (printed 105), 558.5 | Reverse the two legs of the original cone. Theorem 39 now applies to two products in the same order. Take the inverse to display the direction Q to P in 40. |
| [§14.1, 47](../sources/S.p132-135.q01.json), PDF 132 (114), 343.6 | Reuse the intact challenge in #180. Repeating it here is another encounter with the same task. Dropping each hypothesis separately is new practice. |
| [§14.1, 48](../sources/S.p132-135.q02.json), PDF 132 (114), 395.7 | Present this alongside 47 before any help. Keep the category with binary products in the question. Only the two chosen products enter the proof. |
| §14.2(a), 47 and 48, PDF 133 (115), 120.4 and 274.6 | The first picture is the two equations with one common source. For the second, f and g take the place of the two pairing labels. The new drawing puts X on the left throughout. Expand the second composite that Smith leaves to symmetry. |

The desk, printer, cue seven, adapter comparison and two one-lamp failures
are original. The earlier reading supplies the dial table. No claim concerns
equality of the product objects themselves or arbitrary isomorphisms ignoring
the projections.

## Reading and prerequisites

The [entry](../study/product-swap.html#rules) offers composition, identities,
function equality and the binary test. It assumes ordinary equality,
ordered pairs and reading a small table. A reader who knows products may
enter [47](../study/product-swap.html#readings) or
[48](../study/product-swap.html#swap) directly. Each gives its own labels.
At 47 the hints ask for the relevant product clause and then for one
request. The one-cue suggestion uses functions. At 48 the first hint uses
targets, the second uses pairing and composition. Neither proof needs the
other proof open. Only the optional comparison imports
[39](../atoms/cat-products/cat.products.comparison.proof-equations.yaml).

At [rehearsal](../study/product-swap.html#cues), ℕ includes zero. Both
hints require only functions and reading coordinates. At
[the dial](../study/product-swap.html#dial), the first hint uses the
printed order and the second asks how to read an inverse through both
projections. The solution uses the original products and the result of
48. Compare a wrong target with a wrong yet well-typed connection.
Close a detour or proof tab to return to the same fields. Notes last
until reload. No reader history, mastery or independence is inferred.

## Draft arguments and Lean

[ProductSwap](../../lean/Arche/Lessons/Category/ProductSwap.lean) imports
[PairCodes](../../lean/Arche/Lessons/Category/PairCodes.lean).
Read u ≫ p as p ∘ u. Object and arrow universes vary independently.
In the concrete examples functions are arrows of small types, off is
false, on is true and Unit represents the script with one cue.

| Consumer | Steps to inspect |
| --- | --- |
| [47](../atoms/cat-products/cat.products.readings.yaml) and [answer](../atoms/cat-products/cat.products.readings.solution.yaml) | `PairCodes.sameReadings` chooses the composites of u and uses both hypotheses to test v against that same request. The product test at S identifies the two. `projections_jointly_monic`, in [JointlyMonic.lean](../../lean/Arche/Lessons/Category/JointlyMonic.lean), says that the pair of projections is jointly monic, and that neither reading of the dial is monic alone. |
| [First test alone](../atoms/cat-products/cat.products.left-alone.yaml), [witness](../atoms/cat-products/cat.products.left-alone.witness.yaml), [second alone](../atoms/cat-products/cat.products.right-alone.yaml), [witness](../atoms/cat-products/cat.products.right-alone.witness.yaml) | `leftAlone` and `rightAlone` use `PairCodes.dial` for the genuine product. The common composite is constant off by evaluation. Apply equality at () to separate North from East or West. |
| [48](../atoms/cat-products/cat.products.swap.yaml) and [answer](../atoms/cat-products/cat.products.swap.solution.yaml) using the [local theorem](../atoms/cat-products/cat.products.crossed.yaml) and [proof](../atoms/cat-products/cat.products.crossed.proof.yaml) | `triangles` asks Q for p₂, p₁ and P for q₂, q₁. The four edges are fy, fx, gx, gy. In homeP use gx then fx and gy then fy. In homeQ use fy then gy and fx then gx. Each application of `PairCodes.stay` uses identity laws and uniqueness. The final isomorphism retains all four triangles and both composites. |
| 48 again, [quoting 47](../atoms/cat-products/cat.products.crossed.proof-joint.yaml) | `SwapByReadings.swap` in [SwapByReadings](../../lean/Arche/Lessons/Category/SwapByReadings.lean) has the type of `triangles`. Existence at Q and P gives f and g. The readings of f ≫ g and 𝟙 P go to `PairCodes.sameReadings` for P, those of g ≫ f and 𝟙 Q to the same theorem for Q. `PairCodes.stay` is not used. |
| [40](../atoms/cat-products/cat.products.order.yaml), [argument](../atoms/cat-products/cat.products.order.proof.yaml), [comparison](../atoms/cat-products/cat.products.order.agreement.yaml) | In `reverseCone`, reversed exchanges both instructions and both equations for a rival. `PairCodes.comparison` supplies the compatible arrow, then h.symm reverses it. `agree` uses only the receiving property at Q and the four equations for h and f. |
| [Printer](../atoms/cat-products/cat.products.rehearsal.yaml) and [solution](../atoms/cat-products/cat.products.rehearsal.solution.yaml) | The [import test](../../tests/product_swap.lean) requires rejection of the Bool versus ℕ equality for any proposed F. Theorem `rehearsal` constructs F and G, evaluates all four projections and the lit cue numbered seven, then checks the two identities on arbitrary pairs. |
| [Desks](../atoms/cat-products/cat.products.desks.yaml) and [solution](../atoms/cat-products/cat.products.desks.solution.yaml) | `desks` quotes `PairCodes.theatre` for the same-order rule, then applies `triangles` to `switches` and `dial`. The two uniqueness clauses identify lookup with exchanged arguments and the reversed pair. Compare both messages. Equality of adapters would force East to equal West. |

The [group argument](../atoms/products/grp.products.product-commutative-associative.proof-by-universal-property.yaml)
reverses requests in part 1 for a specific group product. Its homomorphisms
and relabelling claims remain distinct. The archived parent and pending
citations supply no live premise. The step at 47 also occurs in the
[internal group reading](../study/internal-groups.html), where the product
family has more structure.

## Reproduce the checks

Use the [study setup](../study/README.md) and [shared pins](two-point-action.md).
Run from the root with a local Playwright installation.

```sh
export NODE_PATH="$PWD/build/study/node_modules"
node --test --test-concurrency=1 tests/product-swap.test.cjs tests/pair-codes.test.cjs
ARCHE_EVIDENCE_READING=product-swap node --test tests/evidence-notes.test.cjs
python3 tools/source.py S.p132-135.q02.answer
python3 tools/source.py cat.products.left-alone
python3 tools/source.py cat.products.order.proof
python3 tools/work.py coverage --edition S --passage S.p132-135 --unit S.p132-135
python3 -m pytest -q tests/test_coverage.py tests/test_programme.py
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
mkdir -p build/dot_sage
DOT_SAGE="$PWD/build/dot_sage" timeout 60 sage -python library/evidence/replays/cat.products.swap.sage.py
python3 tools/validate_atoms.py --lean-checks > build/atom-declarations.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean --stdin < ../tests/product_swap.lean
lake env lean --stdin < ../tests/pair_codes.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

The [finite replay](replays/cat.products.swap.sage.json) checks two
singleton comparisons and both round trips on four messages and four
stops for each convention. The general claims are separate Lean proofs.
The import test checks the actual types and selected proof dependencies
alongside TauCeti action and Yoneda imports. The direct swap and agreement
use no axioms. The concrete witnesses and printer use propext and Quot.sound.
The earlier comparison and desks additionally report Classical.choice.

## Continuation

`M017/S.p132-135/swap/triangles` contributes the two challenges, the
comparison in §12.4(b) and the original tests above as drafts. Independent
mathematical and assembled reading review on the proposed revision remain
open. Owner acceptance is unassessed. The next suggested claim under
[#180](https://github.com/emanuelelongoni/arche/issues/180) is
`M017/S.p132-135/terminal/both-orders`. Preserve the intact 49, the
contrast with 50 and the projection question in 51 before the first
proof. Start by deriving existence in both orders from terminality alone
and recover the two isomorphisms. Keep 50, both sides of 51, 52 and its
answer on 136, and 53 onward open. Since #494 and #495 Theorems 49 to 58 are
covered in [`cat-terminal`](../clusters/cat-terminal.json) and
[`cat-pairing`](../clusters/cat-pairing.json). The
[earlier handoff](pair-codes.md) retains the other survey obligations,
including the alternative argument for 39.
