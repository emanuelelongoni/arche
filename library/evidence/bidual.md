# Who chose the unit?

[M025 · #188](https://github.com/emanuelelongoni/arche/issues/188)
· [Study the question](../study/bidual.html)
· [Cluster](../clusters/cat-bidual.json)
· [Draft atoms](../atoms/cat-bidual/)
· [Lean](../../lean/Arche/Lessons/Category/Bidual.lean)
· [Import test](../../tests/bidual.lean)

Opening key `M025/S.p305-308/evaluation/two-matchings`. This guide contains answers.

## What changes during the lesson?

1. [Two workshops](../study/bidual.html#unit). Start with addition
   and scaling on the real line. The long route explains a coordinate.
   The short one assumes the dual vector. Keep both inputs fixed.
   If a reader gets 1/2, ask which of the two arguments was rescaled.
   The second hint supplies the finite dual basis and extension facts.
   [M030](basis-extension.md) teaches the coefficient and extension
   arguments. Prescribing images again in new coordinates can change
   the map. This differs from recomputing a fixed map on a new basis.
2. [The square](../study/bidual.html#square). Read from here without
   either calculation. Precomposition uses right-to-left notation.
   Start by comparing scalar readings for arbitrary spaces. Stop there
   or use the second hint, which supplies the finite dual basis and
   unique extension results for building the inverse. The
   [marked diagram in M024](../study/forget.html#marks) offers a
   detour through composition and endpoints, with groups only on that
   route. Its postcomposition arrow preserves direction immediately.
   A pullback reverses direction once.
3. [One star](../study/bidual.html#single). The supplied dual basis
   theorem keeps V* in the finite-dimensional category for both
   choices of arrows. Hold apart three tests.
   The input categories differ in the first. The three-edge equation
   in Smith §33.3(c) is well typed and impossible for the zero
   endomorphism of the real line. That argument quantifies over
   every proposed component. Restricting the input to invertible arrows
   removes that counterexample. Compare the inclusion with inverse
   pullback. The last calculation tests only the prescribed component.
   A reader who tried the workshops has met that component already.
4. [A projection](../study/bidual.html#rail). Enter with real inner
   products. Take the sliding law as given or derive it from two
   orthogonal residuals in [M032](../study/rail.html#adjoint).
   Only recognition of the pulled-back ruler needs the law.
   No representation theorem for linear functionals is assumed.
   Return to the first question and locate the initial choice.

Each entry gives its own variables, task and two hints. The hints
in the problem records specify what each uses. The worked comparisons
allow other approaches. This is an offline reading with editable
notes until reload, without grading or a persistent study history.
Evidence and detours open separately. Keep the original tab open.

## Check the mathematical steps

In [Arche.Bidual](../../lean/Arche/Lessons/Category/Bidual.lean),
`Dual K V` means the algebraic linear maps to K. Composition
`g.comp f` is f then g, written f ≫ g for categorical arrows.
Universe-polymorphic linear maps need no dimension assumption for
the square. For the categorical equivalence, fix a field F in Type u
and use `FGModuleCat.{u} F`, with carriers in Type u. The object type
is in Type (u + 1). The functor category may use the larger level.
This is a fixed ambient convention. No category of all categories
or comparison of universes is claimed.

| Draft and named step | Declaration and scope |
| --- | --- |
| [Finite dual basis](../atoms/cat-bidual/cat.bidual.finite.yaml) and [reverse matching](../atoms/cat-bidual/cat.bidual.matching.proof.yaml) | `finiteBasis` quotes Mathlib’s `Basis.dualBasis` and its values. `Basis.toDual` is the linear extension forward. `reverse` uses `Basis.constr` backwards. `roundTrips` applies [BasisExtension.agree](../../lean/Arche/Lessons/Linear/BasisExtension.lean) on each basis. `matching` packages these inverse laws. |
| [Workshop witness](../atoms/cat-bidual/cat.bidual.independent.witness.yaml) and [solution](../atoms/cat-bidual/cat.bidual.unit.solution.yaml) | `oneBasis` is the singleton basis. `twoBasis` maps it by the linear equivalence `twice`. `countTwice` pulls out the two scales. `workshops` proves both basis values, the readings 1 and 1/4 at the fixed pair and inequality of the two equivalences. |
| [Variance](../atoms/cat-bidual/cat.bidual.variance.proof.yaml) | `LinearMap.dualMap` is linear precomposition. `singleId` and `singleComp` test a functional on all vectors. `doubleId` and `doubleComp` apply the laws twice. `double` restricts the resulting assignment to finite dimensions. |
| [Linearity](../atoms/cat-bidual/cat.bidual.linear.proof.yaml), [square](../atoms/cat-bidual/cat.bidual.square.proof.yaml) and [family](../atoms/cat-bidual/cat.bidual.family.yaml) | `readAt` uses pointwise operations first and the functional’s laws next. It is definitionally `Dual.eval`. `readings` computes across, then down-first in two steps. `square` uses extensionality twice. These are the unbundled natural transformation laws at arbitrary dimension. |
| [Two matches](../atoms/cat-bidual/cat.bidual.invertible.proof.yaml) | `twoMatches` reduces the map comparison to a basis vector, then tests its image on the dual basis. Both values are the same Kronecker symbol. `reversible` takes `Module.finBasis` and transfers bijectivity from the composite. Even the empty basis is allowed. No assertion about surjectivity in infinite dimension. |
| [Natural inverse](../atoms/cat-bidual/cat.bidual.natural.proof.yaml), [journey](../atoms/cat-bidual/cat.bidual.journey.proof.yaml) and [solution](../atoms/cat-bidual/cat.bidual.challenge.solution.yaml) | `component` upgrades this very evaluation map. In `natural`, Mathlib’s `NatIso.ofComponents` obtains inverse naturality by composing with both inverse sides. `journey` is an actual equivalence with outward identity and returning double dual. Both composites reduce to the double dual. Its triangle uses the component’s hom-inverse equation. |
| [Any natural isomorphism](../atoms/cat-bidual/cat.bidual.undo.proof.yaml) (#360) | `Arche.Lessons.Category.UndoNatural.undo_natural` in [UndoNatural.lean](../../lean/Arche/Lessons/Category/UndoNatural.lean), for arbitrary functors. The inverse square is calculated there, without `NatIso.ofComponents`. The step table is in the atom’s scope. |
| [Detour](../atoms/cat-bidual/cat.bidual.split.proof.yaml) and [witness](../atoms/cat-bidual/cat.bidual.detour.witness.yaml) | `forced` composes with the inverse at the source, without assuming f invertible. `zeroDetour` rules out any component satisfying even the required equation for the zero arrow on ℝ, by applying the forced left inverse at 1. |
| [Forward action](../atoms/cat-bidual/cat.bidual.forward.proof.yaml), [doubling](../atoms/cat-bidual/cat.bidual.doubling.witness.yaml) and [solution](../atoms/cat-bidual/cat.bidual.single.solution.yaml) | `forwardId` and `forward` prove the covariant laws on linear equivalences. `doubling` computes 4 and 1 at the pair (1,2), then separates the maps. The earlier variance error is a type diagnosis. No theorem quantifies over an ill-typed square. |
| [Slide](../atoms/cat-bidual/cat.bidual.slide.proof.yaml) and [solution](../atoms/cat-bidual/cat.bidual.rail.solution.yaml) | `ruler y x` uses `inner ℝ y x` to implement the printed first-slot convention. `projection` takes the sliding identity, identifies the functional, uses `square` independently and then specialises. `fromRail` derives the input identity by [Rail.adjoint](../../lean/Arche/Lessons/Linear/Rail.lean). |

The public catalogue, migration crosswalk, pending ledgers and local
integration branches yield a related
[finite abelian double dual](../atoms/abelian/grp.abelian.double-dual.yaml).
Its characters take values in the multiplicative group of nonzero complex
numbers. Neither its cyclic-factor proof nor its separation-and-count proof
is the vector-space argument here. Also distinguish
[Set evaluation](evaluation.md), [opposite arrows](../atoms/cat-square/cat.square.opposite.yaml)
and the [M030 dual vector](../atoms/linear-maps/lin.maps.dual.yaml).
No inherited IDs, pending work or statuses change.

## Source and handoff

Peter Smith, *Introducing Category Theory*, third edition 3.4a.
Each source map has the edition fingerprint, first physical page
and height in points, printed interval and within-section labels.
Smith writes DD where the lesson uses D. His finite real example
motivates the general field argument. The two-matchings check
fills in invertibility, the real zero arrow makes the lost left
inverse concrete, and the equivalence is an original use of Definition
127. The finite dual basis theorem is quoted. A proof teaching that
theorem itself remains separate. These are four Archē questions.

All 14 baseline surveys remain open, including the remaining diagrams,
questions, notes and omitted arguments. Each row gives the physical
key and printed interval. Prefix the next demand in that row with
`M025/<unit>/`. Continue under [#188](https://github.com/emanuelelongoni/arche/issues/188).
No assignment closure or successor issue is implied.

| Unit and printed pages | Opening use and next demands |
| --- | --- |
| [S.p301-304](../sources/S.p301-304.iso.json) · 283–286 | Definition 122, covariant case. `square/products` Reconstruct the motivating diagrams, contravariant case, product exchange and Theorem 154 through faithfulness. Part (3) of that theorem, covariant, is [the inverse of a natural isomorphism](../atoms/cat-bidual/cat.bidual.undo.yaml) (#360). |
| [S.p305-308](../sources/S.p305-308.bidual.json) · 287–290 | §33.3(a–f) on the two duals, including footnote 2. `transport/contravariant` Finish fullness and essential surjectivity and answer the preceding challenge for contravariant functors. Keep the historical motivation, the representation remark and the start of the opposite-group example. |
| S.p309-312 · 291–294 | `opposite/inversion` Finish the opposite group and compare the earlier mirror route. Retain the remaining examples including powersets, both exponential variables, subobjects and the beginning of scaling. |
| S.p313-316 · 295–298 | `scaling/multiplicity` Complete the scaling example for arrows between different spaces. Keep Theorem 155 and its cone proof, then the idempotent and permutation-order contrasts. |
| [S.p317-320](../sources/S.p317-320.natural.json) · 299–302 | Definitions 123–124, §33.6(b)(3), Theorem 158 in one instance. `natural/third-variable` Recover the remaining examples, the exponential challenge, Theorem 156, the thesis discussion, vertical composition and the general “only if” of Theorem 158. Its “if” is [cat.bidual.undo](../atoms/cat-bidual/cat.bidual.undo.yaml) (#360). |
| S.p321-324 · 303–306 | `collapse/terminal` Work the toy transformations, further examples including determinants, the second thesis and the centre obstruction. Carry horizontal composition forward. |
| S.p325-328 · 307–310 | `horizontal/two-orders` Prove the two expressions agree in Theorem 159. Keep interchange, cones and cocones, Theorem 160 and the comparison of definitions. |
| S.p329-332 · 311–314 | `strict/inverses` Treat Definitions 125–126, Theorem 161, concrete examples, partial maps, Theorem 162 and the opening pointed-set functor. |
| [S.p333-336](../sources/S.p333-336.equivalence.json) · 315–318 | Definition 127. `pointed/pseudo-inverse` Finish both partial-map functors. Also compare matrices with finite spaces, check the equivalence relation and track choice in Theorem 163 through 337. |
| S.p337-340 · 319–322 | `skeleton/inclusion` Finish 163, its applications, invariance, skeletons and counterexamples through Theorems 164–170 and Definitions 128–129. |
| [S.p341-344](../sources/S.p341-344.universe.json) · 323–326 | §36.3 fixed arena. `size/russell` Distinguish the constructions in Definitions 130–132, Theorems 171–172 and the discussion of separation and larger universes. |
| [S.p345-348](../sources/S.p345-348.functors.json) · 327–330 | Definition 133 and the opposite convention. `arrow/square` Treat the four examples and Theorem 173, including the size caveat on 349. |
| S.p349-352 · 331–334 | `limits/pointwise` Build the equaliser, verify the pointwise argument in Theorem 174, then address presheaves, Definition 134 and Theorem 175 with its omitted proofs. |
| S.p353-356 · 335–338 | `diagonal/limit` Treat Definitions 135–139 and Theorems 176–177, including the closing evaluation functor. That functor evaluates at an object of a category. |

Next independent slice `M025/S.p305-308/transport/contravariant`.
Use the opposite category to transport the full and faithful tests
of [M024](forget.md), keeping directions and fixed endpoints explicit.
Check the issue frontier before claiming the slice.

## Reproduce the checks

Use the [study preview setup](../study/README.md) for Playwright.
From the repository root run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/bidual.test.cjs
python3 tools/source.py S.p305-308.bidual
python3 tools/source.py cat.bidual.square.proof
python3 tools/work.py coverage --edition S --passage S.p305-308 --unit S.p305-308
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_bidual.py
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/bidual-imports.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/bidual.lean
lake env lean --stdin < ../build/bidual-imports.lean
```

Writer checks at `9f772f06` used an isolated copy of the pinned Lake
cache, Lean 4.37.0-rc1, Mathlib `6ebcce37335b` and TauCeti
`1ecb9b509a56`. The project and both TauCeti targets built, the
public import tests and generated catalogue import passed, and the
graph and anchor checks passed. The import test printed the same
three axioms for all fifteen inspected declarations, `propext`,
`Classical.choice` and `Quot.sound`. No separate numerical replay
was used.

The three passage reports track ten proof imports. Eight retain the
fingerprints at `a1a2f3b7`. After review, `22bbdff0` makes the left
inverse equation and both directions of the equivalence explicit.
The reports refresh the `split` and `journey` fingerprints against
those statements. The single-dual exercise now supplies the finite
dual basis fact at direct entry, and the second square hint records
both theorems it supplies. Neither theorem gates the unaided question.

The M025 module, imported M030 and M032 modules, Lean test, manifest,
Lake configuration and toolchain are byte-identical to the build
at `9f772f06`. The two refreshed records reuse that check. No fresh
Lean build was run for these reading changes or the later integration
imports. Graph, anchor and catalogue checks passed. The catalogue
reports 46 draft atoms, 10 proofs with exact targets, 46 records with
stated prerequisites and four reasoned links. The quoted finite dual
basis result has a declaration and no separate taught proof. Six
source maps matched the supplied copy, with 16 printed positions.
All seven focused Python tests and six offline browser tests passed,
including keyboard access to evidence, narrow screens and direct entries
without scripts. The full Python suite is left to integration. The
revised mathematics and assembled reading await independent recheck.
Owner acceptance remains open.
