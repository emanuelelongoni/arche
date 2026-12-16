# Can you send a root round a corner?

M045/F.p147-150/cube/roots · #208 under #170 · Roman IV 2.0.0 · drafts

[Start with the real field](../study/cube-routes.html#missing) ·
[Try the permutation test](../study/cube-routes.html#moves) ·
[Read the series](../study/cube-routes.html#series) ·
[Exchange two roots](../study/cube-routes.html#exchange)

This guide gives away the answers. The [study page](../study/cube-routes.html)
works from the checkout. Attempt a question before opening the two hints
or its solution. You can follow a local reference, close the other tab
and resume the same notes. They last only in this page. No attempt is
saved or graded. Use a current browser with CSS `:has` to see one question
at a time. Older browsers show all four in order.

## Why this order?

Two different jobs are easy to confuse. The first is to produce a number
whose cube is two. The second is to move that number without breaking any
arithmetic in a specified field. The moment a second answer can be divided
by the first, the missing root of unity becomes something we can recover.
We turn that calculation round at the end. Once you know what can happen
to two roots, the same ratio tells you what has to happen to ζ.

The [source map](../sources/F.p147-150.cube.json) uses the supplied PDF
digest. The page pairs below give physical PDF then printed page. The
running heads can be misleading. Read from the chapter headings.
All four questions, the choice of radicand and the argument by counting
on three labels are our own. None is a supplied exercise or answer.

* On 139/143 and 140/144 read Theorem 6.1 and the primitive root definition
  at n = 3. Count multiplicative order, not a primitive element for an
  extension. On 144/148 use only the minimal polynomial and degree at
  three from 6.8 and 6.9. On 145/149 use 6.10(1) with nonzero radicand.
* On 147/151 the optional binomial section begins at 627.4 pt.
  Equation (6.14) on 148/152 supplies the order of the second tower.
  The succeeding warning, the two image rules and the composition
  calculation motivate the turn and swap test. We count permutations
  instead of using Roman’s matrices. Theorem 6.15 on 149/153 is
  the general comparison. The full affine representation stays open.
* On 156/161 and 157/162 keep the two definitions apart. A radical
  extension itself ends a radical tower. For solvability by radicals
  containment suffices. Theorem 7.6 starts at 158/163 and continues
  onto 159/164. Here only one reversed tower is computed. Theorem 7.24
  on 165/170 is a target for later work. No implication of the general
  equivalence is inferred from this example.
* Theorem 8.1 on 175/180 enters as a quoted input in the identification
  of the splitting field inside ℂ. The root list itself only needs the
  primitive root calculation and division. Keep Roman’s separate proof
  using a real polynomial, a splitting field over ℝ and a Sylow subgroup
  for a later lesson.

## What to bring, and which way to return

The [inventory](../clusters/cube-routes.json) lists the four intact tasks.
The [drafts](../atoms/cube-routes/) name their inputs, including the
separate hints, statements and arguments. These are mathematical uses.
They make no assertion about what a particular reader knows.

1. For `x.fld.cube.missing` bring field operations, the inclusions
   ℚ ⊆ ℝ ⊆ ℂ and least generated fields. The task panel defines normal
   closure. The first hint asks for division, the second introduces
   order three. The solution uses M043’s
   [cubic calculation](../atoms/root-choices/fld.choices.cube-test.yaml)
   for the minimum and odd-power injectivity. On that
   [detour](../study/root-choices.html#cube) E is the real field.
   Here it is K. Return to the still unaccounted-for roots.
2. For `x.fld.cube.moves` take the three labels as data. The first
   hint needs only agreement on generators. The second uses
   [M042’s tower law](../study/tower-basis.html#relay) and the finite
   Galois count. Compare the distinct tasks of bounding a group by
   permutations and realising every permutation. M043’s unique extension
   to a simple field alone does not grant the latter. The target E here
   has two displayed generators. M044 quotes the full order-eight
   cyclotomic action for its own example. This proof needs only the
   minimal polynomial degree for a primitive cube root.
3. For `x.fld.cube.chain` take the two facts in the panel as given
   or derive them in the previous question. The first hint tests one
   ratio. The second quotes the degree–index equality. Compare
   [M044’s pointwise fixer](../study/fixing.html#diamond) and close
   the detour to resume the series. Use `fld.fixing.generator`,
   `fld.fixing.recovery` and `fld.fixing.degree-index` with this E and M.
   For practice with quotients see [the permutation chain](../study/factors.html#chain).
   Use `grp.permutations.symmetric-group` with labels 0,1,2 instead of
   1,2,3. We use `grp.cosets.normality-at-index-two`, the order formula
   of `grp.cosets.lagrange`, the cyclicity clause of
   `grp.cosets.prime-order-cyclic`, `grp.foundations.cyclic-is-abelian`
   and the extension implication in `grp.solvable.closure-properties`.
   Compare the [old S₃ witness](../atoms/solvable/grp.solvable.false-extension-of-abelian-is-abelian.witness.yaml).
   We give an actual field action and make no least-order claim.
4. For `x.fld.cube.exchange` start with the labels and a new permutation.
   Only the first hint suggests using surjectivity. The second asks
   about reciprocals and generators. Compare the result with what
   can be done inside K. No solvability theorem gates this question.

## Inspect the mathematics

[Lean source](../../lean/Arche/Lessons/CubeRoutes.lean) ·
[public import and step checks](../../tests/cube_routes.lean) ·
[off-line tests](../../tests/cube-routes.test.cjs) ·
[public provenance tests](../../tests/test_cube_routes.py)

In `Arche.CubeRoutes`, K and E are genuine intermediate fields of ℂ over
ℚ. E is generated by the full complex root set of the earlier
`Arche.RootChoices.cubic`. The assertions about normal closure use its
universal property in ℂ, with the quantifier over every normal intermediate
field containing K. The element `A` is a inside E and `Z` is ζ inside E.
Likewise `point i` is `x i` in E. Only after placing the elements there
do we speak of their images under G = Aut(E/ℚ). A composition στ applies
τ first. An automorphism of K in `onlyIdentity` has domain and codomain K.

| Target or use | Route and declaration |
| --- | --- |
| Root equations and exhaustion | `realImage` transports `RootChoices.cubeValue`. `primitive` quotes the complex exponential fact. `roots` cancels a and applies `IsPrimitiveRoot.eq_pow_of_pow_eq_one` to u/a. `otherRoots` uses `RootChoices.oneReal` to exclude every other label from ℝ. |
| Two generators and failure at K | `z_mem` divides the first two roots. `recover` proves both field inclusions. `realOnly` places K in the image of ℝ. `missing` excludes ζ by odd-power injectivity, and gives strict inclusion. |
| Closure | `minimum` transports `RootChoices.cubeMinimum`. `least` uses normality at the generator and `splits_iff_mem`. The instances `split`, `finite`, `galois` use the split polynomial in ℂ and the given separability. `firstTrip` proves failure of normality for K as well. `radicalTrip` includes both cube equations and generation describing the two radical adjunctions. |
| Real automorphism | `onlyIdentity` keeps the image real and applies `adjoin_algHom_ext` after recovering a. |
| Root permutations | `atRoot` transports the root test into E. `image`, `label_spec`, `distinct` construct the permutation. `action` proves both group laws. `act` and `compose` evaluate at every root. `faithful` tests all the generators. |
| Count and realise | `degrees` transports the cubic minimum and uses irreducibility of the third cyclotomic polynomial. `countMaps` uses both tower divisibilities, the Galois count and the faithful bound of 3!. `allSix` proves bijectivity and the action rule. `bothActions` joins the home and splitting field results. |
| Fix ζ | `step` reduces exponents by the exact order. `translations` uses `Arche.Fixing.generator` and recovers ζ by cancelling the common nonzero root image. `middle` recovers the fixed field, index, order and normality. |
| Read the factors | `series` takes the order of the quotient from the index. Both groups are cyclic by primality and hence commutative. `Group.isSolvable_of_subgroup_quotient` carries the extension step for Lean’s derived-series formulation. `seriesTrip` records both endpoint fixers too. |
| Check the nonabelian witness | `lift_spec` realises each permutation. `turnAndSwap` uses the shift test and the adjacent-root ratio, then compares both products on label zero. `nonabelian` includes cyclicity of both groups and names both actual permutations. |
| Try a new swap | `practice` lifts the exchange of 0 and 1, cancels after applying the map to x₁ = ζx₀, excludes fixation, checks the square by faithfulness and proves uniqueness on the three labels. |

The tests check the full types, selected proof dependencies and axioms.
These checks cannot establish whether the exposition teaches each step well.
No independent verdict or owner acceptance is implied.

## Continuing Roman IV

The [assignment](../../commission/assignments.csv) covers PDF 139–175.
The [starts](../../commission/starts.csv) give 15 questions in Chapter 6
and 17 in Chapter 7. All 32 numbered starts require their own intact
tasks, parts, printed answer checks, independent solutions and review.
A borrowed input or a backlink leaves a passage open. Keep the following
ten units in play even if #208 closes.

| Unit | Next work, including overlaps |
| --- | --- |
| F.p139-142 | Prove 6.1–6.5, recover the primitive generators and Figure 6.1, the cyclotomic action and the distinction between two senses of primitive. Retain M045/F.p139-142/units/eight from M044. |
| F.p143-146 | Reconstruct the factor product and Example 6.7, prove 6.8 and the rational irreducibility argument of 6.9. Check 6.10 and root extension conventions, then both directions in the cyclic case beginning at 6.11. |
| F.p147-150 | Partial. Finish the cyclic converse and 6.13 including degree divisibility and lifting. Give the general binomial computation of 6.14–6.16, its matrices, exact surjectivity conditions and a failure. Recover finite-field preliminaries 6.17 and start F.x6.1–6.6. |
| F.p151-154 | Continue 6.6. Preserve F.x6.7–6.15, including finite-field hypotheses, root sums, substitutions, identities and all subparts. Follow 6.15 across the page break. |
| F.p155-158 | Finish 6.15. Rebuild 7.1–7.4, formula versus radical containment and the tower maps through (7.5) and 7.6. Check the step about a single expressible generator in 7.2(3) against the containment definition. |
| F.p159-162 | Continue 7.6. Check intersection, subgroup, quotient, inverse-image and refinement arguments through 7.18. Reconcile the reference to unquotients with 7.9 and compare with M087. |
| F.p163-166 | Give the two directions of 7.19–7.24, then the scope and applications in 7.25–7.27. Do F.x7.1–7.4 and compare the quintic challenge with M081. |
| F.p167-170 | Finish 7.4 and preserve F.x7.5–7.13, the real radical obstruction and the permutation arguments with all the stated restrictions. |
| F.p171-174 | Finish the prime-degree discussion, including F.x7.14–7.17. Separate historical claims and prove or trace each input listed at the start of Chapter 8. |
| F.p175 | Reconstruct 8.1. Supply the omitted conjugate-polynomial reduction and trace both relevant subgroup and fixed-field degree steps. |

The next bounded exercise is **M045/F.x7.1/refinement/prime-types**
on 166/171. The heading is at 482.6 pt, the answer at 506.9 pt.
Track the base of each successive power in the proof, allow trivial
steps and exhibit a decreasing measure. Splitting a type need not
split the field degree. Check that last distinction with a worked
example before teaching it.

The next passage is **M045/F.p147-150/binomial/affine**. Compare the
degree count with the matrix bound over a base already containing a
primitive cube root of unity. The reason to change base is to see a
smaller image even though the same three roots are visible. First
prove the general homomorphism, then realise the restricted example
and verify the missing permutations. Keep **M045/F.p163-166/solvability/two-directions**
for the full characteristic-zero theorem. A proof of one implication
or a reference to a theorem name is insufficient for the other.
Check the current claims and map before filing any successors.

## Reproduce

Use the [study setup](../study/README.md) for Chromium and Playwright.
The public checks below need no private copy. To check a private locator,
add `--copy "$PDF"` to the first source lookup with the supplied edition.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/cube-routes.test.cjs tests/evidence-notes.test.cjs
python3 tools/source.py F.p147-150.cube
python3 tools/source.py fld.cube.translations
python3 tools/work.py coverage --edition F --passage F.p147-150 --unit F.p147-150
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_cube_routes.py
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/cube-catalogue.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/cube_routes.lean
lake env lean --stdin < ../build/cube-catalogue.lean
```

Writer checks use Lean 4.37.0-rc1, Mathlib `6ebcce37335b` and
TauCeti `1ecb9b509a56`. A private clone of the pinned dependency
cache is used for the build. No separate Sage or GAP replay is needed
for the exact computations in Lean. The study checks use local files
with networking disabled, both with and without scripts. No publication,
independent review, observed learning outcome or owner acceptance is
recorded here.

### Writer checkpoint

At `736af093`, including integration `d0db9dd1`, the project and both
TauCeti targets built. The public Lean test and all 18 distinct catalogue
declarations for this route passed. The first public test encountered an
ambiguous unqualified name for the roots. Qualifying that reference allowed
the dependency checks to run. The five printed axiom reports show only
`propext`, `Classical.choice` and `Quot.sound`. The
[public import records](../../commission/coverage/F.p147-150.cube.json)
bind all twelve proofs to the checked files. Solution and witness
declarations are checked separately in the public test.

The graph, anchor consistency and atom checks passed. The cluster has 56
drafts, 12 proof targets, 56 explicit prerequisite lists and three reasoned
links. All 16 printed locations resolved against the supplied edition.
The four new tasks bring the field edition report to 26 parts, with 24
draft, one disputed and one missing. Ten of 61 passage ranges are partial.
The printed exercise count is unchanged.

All 51 browser checks for this page, root choices, fixing, factors and
tower basis passed, including the 16 cubic checks. The public edition test
initially expected the earlier part and passage totals. After updating
those two totals, all 79 Python checks in the cubic, root choices, fixing,
atom sources, coverage and source suites passed. Full-suite integration
and an independent reading of this mathematical revision remain open.

### Writer recheck after review

At `c7e1f44f`, including integration `092714a5`, the label convention
is ζ = exp(2πi/3) at each entry that uses it. Choosing its conjugate
would exchange labels 1 and 2. The new
[agreement rule](../atoms/cube-routes/fld.cube.agreement.yaml) quotes
`IntermediateField.adjoin_algHom_ext` for any set of complex generators.
The public test checks that type, the order of H in `series`, and the
uniqueness clause in `practice`. A rival map need only agree on the
three images. Its effect on ζ and its square are consequences.

The project and both TauCeti targets built. The public Lean test and
18 distinct catalogue declarations passed, with only the same three
axioms in the five reports. All twelve proof records now refer to
the new revision. The graph, anchor consistency and atom checks passed.
The cluster now has 57 drafts and 57 explicit prerequisite lists.

The same six Python suites passed 80 checks. Chromium passed the 16
cubic checks and four focused checks from the shared evidence suite
with its lesson list restricted to this route. With scripts enabled
and disabled, the four attempts and both hints for each exercise
survived 16 keyboard visits per mode, including repeated links.
The command above runs the full shared suite. Full integration and
independent review of these repairs remain open.
