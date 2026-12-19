# Can squaring save a line?

[Swap question](../study/swap-field.html#question) · [Trace challenge](../study/swap-field.html#practice) · [Involution return](../study/swap-field.html#return) · [Cluster](../clusters/swap-field.json) · [Proof source](../../lean/Arche/Lessons/SwapField.lean) · [Public check](../../tests/swap_field.lean)

Archē’s [M074 opening, #237](https://github.com/emanuelelongoni/arche/issues/237)
asks what separability can tell us about finding a stable complement.
An elementary way to remember which property we are testing is to
put two questions side by side. What happens when we apply a proposed
projection **twice**? What happens when we swap the order of projection
and squaring? The two trace proposals answer those questions differently.

## Reading route

Assume arithmetic in a field, vector spaces, bases and linear maps.
All coefficients here are in 𝔽₂, even when the vectors are field
elements. The guided reading counts lines and gives the second-coordinate
decomposition. The shorter reading states the same input without
assuming an earlier visit. The first hint only asks for possible images.
The second supplies the power identity used on the two moving elements.
A reader lacking minimal polynomials can stop before the last paragraph
of the solution. That paragraph has its own test. It plays no role in
the calculation of the three lines.

The [practice](../atoms/swap-field/x.lin.swap.trace.yaml) quotes the
finite-field trace formula in degree two and can be entered directly.
For ω + ω², follow the link to the [swap solution](../study/swap-field.html#swap-proof).
Open it, read *Look for a moving pair* and use *Go to the trace test*.
Your attempt stays in the box. The first hint asks for one test vector.
The second asks for the cube and the order of the operations.
 The optional [averaging detour](../study/orbit-trace.html)
starts with four counters. Try the opening prediction before changing
the arithmetic to compare traces of linear operators. Close that tab
and resume the field calculation. The link back opens
[Roman’s question](../study/swap-field.html#return) before the
[numerator test](../atoms/swap-field/x.lin.swap.return.yaml).
Notes last in the open page only. Nothing here grades an arbitrary proof.
With scripts disabled, native disclosures still work and browser Find
can open answers.

## What came from where

| Input | Use and boundary |
| --- | --- |
| [Original witness](../atoms/extensions/grp.extensions.false-maschke-in-any-characteristic.witness.yaml), archived extension lesson 10 lines 419–427 at `376511c9` | Reuse the same action and three lines. No import of the minimality or positivity remarks. [Exercise 8](../atoms/extensions/x.grp.extensions.representations-and-maschke.08.solution.yaml), lines 662–692, supplies its projection, conjugate and sum. G.extensions.016 and G.extensions.051 remain with M089 (#251). |
| [Roman IV, 2.0.0, PDF 205, p. 212](../sources/F.p204-207.four.json) | The opening of *Finite Fields as Splitting Fields* immediately before 11.3 gives the common polynomial and derivative argument. Here take q = 4, then pass to all minimal polynomials. M047 retains the general passage. [Theorem 11.13](../sources/F.p208-211.frobenius.json) supplies the broader Frobenius context. |
| [Roman I, 2.2.0, exercise 7.23](../sources/L.x7.23.json) | PDF 304, p. 298, y = 633.3. Selected solution on PDF 475, p. 475, y = 271.1. The answer uses the same displayed rule and divides by two for the inverse. The source record separates that answer from our failure of surjectivity. [The intact task](../atoms/swap-field/x.lin.swap.involution.yaml) now has a [worked solution](involution.md) in M033. |
| New comparison | The ordered basis, the square, the two proposed maps and the return via the numerator form an original Archē investigation. The field trace comes from the finite-field formula in Mathlib. The original operator-trace and averaging records have different hypotheses and conclusions. No existing witness, pending citation or group assignment changes ownership. |

Both edition digests match the commissioned copies. The source maps
retain the public locators and allow private copy checks with
`tools/source.py`. The two meetings with the same swap are related
practice. They give no evidence of independent mastery.

## Proof map

The [Lean module](../../lean/Arche/Lessons/SwapField.lean) uses
`Arche.SwapField`. We take one specified model `GaloisField 2 2`,
with cardinality and degree from `GaloisField.card` and
`GaloisField.finrank`. The element `ω` is one fixed choice from
`outside`. We assume the usual existence of finite fields and never
invoke the normal basis theorem. `F` is the actual algebra automorphism
from `FiniteField.frobeniusAlgEquivOfAlgebraic`. The C₂ actions
are specified by identity and generator, with the relations
`swap` and `back`. The return does not require the category of actions.

| Argument | Checked steps |
| --- | --- |
| [Three lines](../atoms/swap-field/lin.swap.lines.proof.yaml) | `bit`, `oneVector`, `three` and `swap` give the line count and fixed criterion. `split` supplies the sum. `lines` tests the intersection by the second coordinate. A complementary submodule must supply a nonzero vector when decomposing (1,0). In the two axis cases add its swap to contradict disjointness. The diagonal case already contradicts it. |
| [Change of basis](../atoms/swap-field/lin.swap.basis.proof.yaml) | `fourth` specialises `FiniteField.pow_card`. `roots`, `moves`, `back`, `pairSum` and `table` give the four images. `bijection` uses that no nonzero vector goes to zero and the two finite cardinalities agree. `Φ` is a linear equivalence, the ordered-basis assertion in coordinate form. `squares` identifies F. `square` uses additivity of squaring and both scalar cases before testing fixed points by injectivity. |
| [Transfer](../atoms/swap-field/lin.swap.complement.proof.yaml) | `fieldLines` identifies both images as actual subsets. `transport` uses `Submodule.isCompl_map` forward and `Submodule.orderIsoMapComap` backwards. The square transports stability for every proposed complement. |
| [Separability](../atoms/swap-field/lin.swap.separable.proof.yaml) | `derivativeOne` computes the derivative. `separate` gives the coprimality certificate and uses `fourth`, `minpoly.dvd` and `Polynomial.Separable.of_dvd` on each element. |
| [Trace practice](../atoms/swap-field/x.lin.swap.trace.solution.yaml) | `T` embeds `Algebra.trace` back into K. `traceFormula` uses `FiniteField.algebraMap_trace_eq_sum_pow`. `plain` checks both composites, the second application and the two test values. `P` precomposes with linear multiplication. `weighted` checks the fixed outputs, idempotence and both moving inputs using cancellation in `cube`. |
| [Involution witness](../atoms/swap-field/lin.swap.recipe.witness.yaml) and [return](../atoms/swap-field/x.lin.swap.return.solution.yaml) | `collapse` at any linear map, including P, applies characteristic two to twice its value and to the sign. `recipe` states the witness for the linear operator `F`. It gives the dimension 2, the square by `squares` and `back`, 2Q − I = I for every linear Q by `collapse`, and excludes F by evaluating at ω with `moves`. `conjugates` computes the second-coordinate projection sum. `numerator` identifies this sum under Φ and tests its kernel. `imageKernel` gives both subspaces and `plain` gives the nonzero value and square-zero identity. |

## Continuing work

| Key after M074/ | Next demand |
| --- | --- |
| M074.q01/swap/trace | Opening route here. Next classify all weights c for which z ↦ T(cz) is a projection. Test commutation separately and prove exhaustion. |
| M074.q02/cyclic/average | Prove the cyclic averaging argument with invertible order and compare kernels across characteristics. |
| M074.q03/modular/regular | Move beyond this single obstruction to the regular representation in defining characteristic. |
| M074.q04/jordan/chain | Start with the numerator and build a Jordan chain. Compare with the original coordinates. |
| M074.q05/normal-basis/regular | Generalise the two-element orbit to a normal basis and identify the regular action. |
| M074.q06/invariants/cone | Present the fixed subspace as a limit and prove the factorisation law. |
| M074.q07/action/functor | Compare linear actions as functors with the existing set-action construction. |

The weight classification is independently claimable after checking current
assignments. For [M033, #196](https://github.com/emanuelelongoni/arche/issues/196)
the [separate reading](../study/involution.html) reuses the exercise and
recipe IDs. It treats the selected answer, injectivity, both inverse laws
when 2 is invertible, the line obstruction and the general square-zero
replacement. The [proof guide](involution.md) tracks the new draft claims.
Missing this particular involution proves failure of this recipe only.

## Replay

From the repository root with the [preview dependencies](../study/README.md)
and pinned Lake environment run

```sh
python3 tools/source.py L.x7.23.answer
python3 tools/source.py lin.swap.recipe.witness
python3 tools/source.py F.p204-207.four
python3 tools/work.py coverage --edition L --unit L.x7.23
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test tests/swap-field.test.cjs
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/swap_field.lean
```

Lean v4.37.0-rc1, cached pinned dependencies. The import checks types,
named steps and absence of axioms outside `propext`, `Classical.choice`
and `Quot.sound`. The finite checks here run inside Lean. There is no
separate computer algebra replay. All new records are drafts.
Independent mathematical and teaching readings and owner acceptance remain open.
