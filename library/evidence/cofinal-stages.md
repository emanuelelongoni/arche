# Which sheets would you keep?

[Read the question](../study/cofinal-stages.html) · [Cluster](../clusters/cat-cofinal.json) · [Lean source](../../lean/Arche/Lessons/Category/CofinalStages.lean) · [Import checks](../../tests/cofinal_stages.lean)

## Route and dependencies

The opening [problem](../atoms/cat-cofinal/cat.cofinal.sheets.yaml) is original
to [M076, #238](https://github.com/emanuelelongoni/arche/issues/238).
The reader needs arithmetic with positive integers, powers and divisors.
The first hint asks for one source of information. The second uses
[prime divisibility](../atoms/finite-fields/fld.finite.quoted-divides-power.yaml)
and the factors in a factorial. The two conclusions have independent
arguments. Readers may open either the concrete answer or the abstract
argument first. Neither uses a previous attempt.

The longer introduction to [arrows](../atoms/cat-products/cat.products.arrows.yaml)
reads composition on ordinary functions. Both entries specify the order,
the diagram and the cocone equations. The comparison hint asks what to do
when the first upper bound is missing. Compare [subposets](../atoms/order/grp.order.poset.yaml)
and [exercise 1(a,g)](../atoms/order/x.grp.order.poset.01.yaml).
Those questions test the orders themselves. Here the divisibility order
excludes zero and the coordinate order supplies a new test of extension.
The grid's first hint uses coordinatewise maxima. Its second hint uses
an extra step in just one coordinate. A different retained bound works
whenever both choices reach it.

For the detour open [M047](../study/finite-towers.html) in a new tab.
Close it and use *Resume my grid argument*. Neither page presumes a
completed field exercise. The optional application assumes finite fields
and the inclusion test in one fixed closure. The independent reading of
the original question needs no field theory. Notes stay in the open page.
The route uses native disclosures. Without scripts, browser Find can
open closed answers. Readiness is unassessed and no interaction earns
credit.

## Source boundaries

Smith, *Introducing Category Theory*, third edition 3.4a, §20.6(a),
Definitions 83 and 84, PDF 190, printed p. 172, supplies the [two definitions](../sources/S.p190-193.cocone.json).
Use the equations to track the direction of the mediator. In this reading
the test cocone factors through the universal one. Both occurrences
remain attached to M021, S.p190-193. The rest of §20.6 is in [Chapter 20](../index/S/chapter-20.md).
Roman IV, *Field and Galois Theory* 2.0.0, [11.19](../sources/F.x11.19.json),
PDF 215, printed p. 222, is the return question. M047 retains the prompt,
answer, repair, [factorial exhaustion](../atoms/finite-fields/fld.finite.factorials.proof.yaml)
and [missing generator](../atoms/finite-fields/fld.finite.directed-exhaustion.witness.yaml).
Both edition digests and the four heading positions were checked in
the supplied copies.

The sheet experiment, general proof, duplication, grid and field application
are Archē contributions. No inherited citation or migration target was
resolved. The factorial argument uses the larger **index** to obtain a
common multiple of two factorials. It never infers an inclusion from
ordinary growth of degrees. The field application concerns set maps.
[#218](https://github.com/emanuelelongoni/arche/issues/218) handles
compatible reductions in the opposite direction. [#258](https://github.com/emanuelelongoni/arche/issues/258)
handles the automorphism and topological comparison. Neither is assumed
here or discharged by this proof.

## What to check in Lean

All new declarations are in `Arche.CofinalStages`. The stage universe,
object universe and arrow universe vary independently. `Diagram` writes
a poset diagram as object and arrow data with the two functor laws.
A `Family D S X` consists of a leg for every stage in S and the equations
for **all** inherited comparisons. Taking S to be the whole index set
gives the full cocone. Lean's `f ≫ g` reads as g ∘ f. A common upper bound
need not be least. `Universal` tests all objects and cocones in the same
category, without a prior assumption that a colimit exists.

| Consumer | Certificate and use of hypotheses |
| --- | --- |
| [Unique extension](../atoms/cat-cofinal/cat.cofinal.extension.proof.yaml) | `extension` chooses an upper stage for each input. `retainedBound` uses directedness and then cofinality. `through` substitutes a retained equation, reassociates and uses the path law. `independent` compares the two paths. In `reconstruct`, read the chosen formula at any other retained bound, use a single choice for both ends of a comparison, check identities, then force all competing legs. Directedness includes nonemptiness by convention. Only its bounding clause is needed in the construction. |
| [Colimit](../atoms/cat-cofinal/cat.cofinal.restriction.proof.yaml) | `post` gives the cocone obtained by composing with f. `factorsIff` detects equality by unique extension. `colimitTest` extends the test family in one direction and restricts it in the other, transporting both existence and uniqueness of f. |
| [Factorials](../atoms/cat-cofinal/cat.cofinal.factorials.proof.yaml) | `Degree` has positive values and order defined by divisibility. `factorialExtension` specialises `reconstruct` with `Nat.dvd_factorial` at d and `factorialMeets` using `Nat.factorial_dvd_factorial` at the maximum index. |
| [Two completions](../atoms/cat-cofinal/cat.cofinal.growth.witness.yaml) | `sheets` copies by transitivity, so the two diagram laws hold by definition. `colour` gives a full compatible family. False is blue. `firstSheets` lists the boxes on sheet 6 by bounding a divisor by 6 and testing the finite range. It also checks the two opening lists. `twoCompletions` compares `redThree` with `blue` at the specified label and uses `miss` on all retained stages. In `lostColour` the product bounds the ambient pair, the larger exponent bounds the retained pair and induction proves unboundedness. [The intact answer](../atoms/cat-cofinal/cat.cofinal.sheets.solution.yaml) combines the failure and the factorial result in `sheetsAnswer`. |
| [Two copies](../atoms/cat-cofinal/cat.cofinal.reach.witness.yaml) | `collapse` is the functor from the discrete two-object category to the discrete singleton. For the constant singleton diagram a cocone equation along an index arrow is equality of the two colour functions. `duplicate` checks reachability, these equations and failure to descend by evaluating at the sole point. |
| [Grid](../atoms/cat-cofinal/cat.cofinal.grid.solution.yaml) | `grid` uses both maxima, moves once when the coordinates agree, invokes extension and checks both failed comparisons and the missing maximum. It applies `through` twice at (6, 5). |
| [Fields](../atoms/cat-cofinal/cat.cofinal.fields.proof.yaml) | `fields` applies [inclusionTest](../../lean/Arche/Lessons/FiniteTowers.lean) from divisibility to inclusion. `fieldReturn` uses the factorial construction for functions into any set in the universe of the closure. It uses the converse inclusion test and `miss` for the cubic. |

## Continuing assignment

This is the opening part of `M076/M076.q02/cocones/retained-upper-bound`.
The [inquiry inventory](../../commission/inquiries.csv) retains eight units.
Only q02 has this proposed partial disposition. None has a completion verdict.

| Key after M076/ | Demand remaining |
| --- | --- |
| M076.q01/probes/change-target | Vary the test objects for a universal property. Compare the [product probes](../study/one-probe.html) before claiming a fresh result. |
| M076.q02/initial-final/reverse | Give both definitions with their variances. Test initial and final on the two endpoint inclusions into a single arrow. Follow with the dual cone argument for a coinitial inclusion. |
| M076.q03/comma/connected | State the size and category assumptions, prove the appropriate nonempty connected comma-category test and revisit the two independent copies. |
| M076.q04/set/representatives | Construct a filtered colimit of sets from representatives and prove the equality test, including the parallel-arrow condition. |
| M076.q05/finite-limits/equalise | Locate the finite choices in the comparison with products and equalisers and test an infinite limit. |
| M076.q06/rings/cones | Build compatible families with componentwise operations and the ring universal property. Reconcile #218 before choosing examples. |
| M076.q07/completion/coefficients | Prove the comparison for a power-series ring and the chosen adic system, with both inverse maps. |
| M076.q08/exactness/lift | Give an inverse system of exact sequences, an explicit compatible image family and a proof that compatible lifts fail. |

Next independent writing task under #238 is **M076/M076.q02/initial-final/reverse**.
The endpoint example needs no general comma criterion. Ask which end determines
every cocone and which determines every cone. Check a fresh three-stage example.
Keep [M093](https://github.com/emanuelelongoni/arche/issues/265) open for
the assembled saved return. No new issue, allocation change or review is implied.

## Replay

From the repository root with the [preview dependencies](../study/README.md)
installed, run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/cofinal-stages.test.cjs
python3 tools/source.py S.p190-193.cocone
python3 tools/source.py cat.cofinal.colimit
python3 tools/source.py F.x11.19
python3 tools/work.py coverage --edition S --unit S.p190-193 --passage S.p190-193
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/cofinal_stages.lean
```

Append `--copy "$PDF"` to a source lookup to check the matching private
edition. No copy is needed to read the public route.

The pinned v4.37.0-rc1 build used a local copy of matching cached
dependencies. The import reported `Classical.choice` and `Quot.sound`
for `extension` and `colimitTest`. The chosen upper stages in the
general construction use choice. `factorialExtension` and `duplicate`
reported `propext` and `Quot.sound`. The opening lists, both completions,
grid, colour witness, intact solution and field return used all three. No separate computational
replay was used. The atoms are draft. Independent mathematics and
teaching reviews and owner acceptance remain open.
