# How far can a compass reach?

M054/A.p448-451/orders/real and M054/A.xVII.3.5/coordinates/eliminate · #217 under #170 · draft

[Two orders](../study/straightedge.html#double) ·
[Exercise VII.3.5](../study/straightedge.html#ink) ·
[Build from a tower](../study/straightedge.html#build) ·
[Test a degree](../study/straightedge.html#return)

The reading works offline. This guide contains answers. The first
question needs ordinary lengths and coordinates. Try it without algebra
and write down which move you would allow. Then unlock the argument
about arbitrary drawings. If you already use finite extension degrees,
enter the workshop or take the new order directly. After any detour,
close the new tab to resume the same work. Attempts live in the current
document until reload and receive no automatic assessment.

## What is the new mathematical work?

[Inventory](../clusters/straightedge.json) · [drafts](../atoms/straightedge/) ·
[passage record](../sources/A.p448-451.orders.json) ·
[marked exercise](../sources/A.xVII.3.5.json)

Aluffi, *Algebra, Chapter 0*, supplied corrected reprint, VII. Page pairs
below are physical PDF and print. The maps preserve the digest, intervals,
heading heights in points, occurrences and reverse lookups. The tiler,
the post at x = 1, the organisation around readiness and the final
quartic problem are our own. The exercise refers to an earlier consumer.
The three conclusions supply that consumer, so the proof of the tower
criterion is never a prerequisite for the exercise.

| Where | Use here |
| --- | --- |
| 414–415 / 391–392 | Proposition 1.10 and Corollary 1.11. Use multiplication on successive inclusions and divisibility at a subfield. |
| 440 / 417, 444–445 / 421–422 | Legal operations in §3.1, real part of Definition 3.1, real assertion of Lemma 3.3. Our division construction derives a projection in place of assuming parallels. |
| 445–447 / 422–424 | Theorem 3.4. At 446 / 423 use VII.3.5 for the three field calculations. One square completion treats both signs of a line crossing. Subtract the circles and check the degenerate case. Use the diameter on 447 / 424 in the reverse direction. |
| 448–449 / 425–426 | Real restriction of Corollary 3.6 and the application to cubes. The complex corollary has further inputs. |
| 450 / 427 | Exercise 3.5, all three bullets, ends before 3.6. A distinct pair determines the join. The squared-distance identity for the circle even allows radius zero. The commission heading at 509.9 pt identifies the exercise. |

The archive, crosswalk and pending targets have no existing straightedge
or quadratic-tower proof. The following cross-cluster uses matter.

* [M042, the relay](../study/tower-basis.html#relay) supplies
  `fld.tower.degree` and `fld.tower.obstruction`. Its
  `fld.tower.quadratic` has rational base in ℂ. Here the step can be
  over any real subfield. A degree count in a finite field alone could
  never settle the drawing problem.
* [M043, the real cubic](../study/root-choices.html#cube) supplies
  `fld.choices.cube-test`, `fld.choices.real-facts`, `fld.choices.binomial`
  and `fld.choices.powers`. The real root and polynomial agree literally.
  Only the minimal polynomial, uniqueness and degree enter the order.
  We need no embedding count or assumption of normality.
  [M045](../study/cube-routes.html#missing) gives a different task on
  this same number. Its first radical step allows a cube root.
  `fld.cube.radical` is a comparison, never a prerequisite.
* The quartic uses `ring.content.transfer` for the integer-to-rational
  step. [M052](../study/reduction.html#three) proves a different
  sufficient test, `ring.reduction.test`. Here the polynomial is monic
  of positive degree four and 2 is an Eisenstein prime.
  A comparison of sufficient tests gives no conclusion about reduction at
  every prime. Keep M052/A.p310-313/all-primes/VII-example open.
  The topology input `top.loops.interval` supplies intermediate values.
  The auxiliary cubic is different from the one in M043.

## What a direct reader needs

The actual dependencies are on each draft, including the eight hints,
the exercise parts and all answers. The following explains the joins.

1. `x.fld.draw.double` starts with marks and edge measurements. The first
   hint needs only the two measurements. The second introduces the need
   for a field. In the answer bring the ordinary real square root facts,
   including irrationality of √2, and the quoted field facts in
   `fld.draw.bounds`. For the last step use prime-power divisibility.
   The first detour supplies the tower law. Close it and decide how to
   count the steps. The ink detour supplies the calculations before
   substitution. Return to the still unaccounted-for intersections.
2. `x.fld.draw.ink` uses subfield arithmetic and the usual coordinate
   equations. The hints separate writing a line without dividing from
   eliminating two variables. The signed differences work for a vertical
   line and the nonparallel condition is first used for division.
   The three part IDs retain their own worked calculations.
3. `x.fld.draw.build` asks for a real construction. No free perpendicular,
   transferable opening or marked straightedge is assumed. The first hint
   suggests two circles, the second introduces intercepts and the diameter.
   The last paragraph of the solution uses the minimal polynomial bound
   over the preceding field, with no rationality assumption on its coefficients.
4. `x.fld.draw.return` supplies the exact criterion and its necessary
   consequence. The proposed converse appears in the question and its witness.
   The witness points back via `refutes`. Neither requires the failed proposal.
   The first hint adds intermediate values and Eisenstein.
   The second uses a monic quadratic over the field before the new mark.
   The answer uses the integral root theorem, the cubic no-root test,
   and primitivity. In a correct reply look for the argument that A
   and B vanish separately. Inferring that from a single numerical
   equality alone would leave the key gap. Revisit the box maker to
   compare a visible forbidden degree with a hidden one.

## Reconstruct the certificate

[Lean source](../../lean/Arche/Lessons/Straightedge.lean) ·
[public imports and named steps](../../tests/straightedge.lean) ·
[reader tests](../../tests/straightedge.test.cjs) ·
[source tests](../../tests/test_straightedge.py)

In `Arche.Straightedge`, `Marked` is the inductive closure of O and P
under the actual operations. A derivation uses finitely many earlier
marks. Lines use any nonzero normal, circles have both square coefficients
one. The centre of the circle with coefficients (a,b,c) is (−a/2,−b/2).
Two common-point circles must have distinct triples and the two lines in
a crossing must have nonzero determinant. For a circle the centre and
point on it may coincide. At radius zero retain the existing mark, as in
the zero cases of reflection and transfer. The membership conclusions
describe possible exact marks. These are existence proofs, without a
bound on the number of moves or an algorithm for recognising input reals.

| Claims under `fld.draw` | Checked steps |
| --- | --- |
| `join`, `swing`, `cross` | Same names, assembled by `ink`. `normalise` rescales any admissible line through the marked pair to the difference normal. `scale` transports incidence. |
| `step`, `square`, `cut`, `circles` | `quadratic` uses minimal degree on both sides. `squareTrick` completes the square. `slope` substitutes and `cut` handles a zero y coefficient. `cancelCircles` checks that the difference has a nonzero normal. |
| `forward` | `Ready x` asks for each tower endpoint F to admit a tower endpoint E with F ⊆ E and x ∈ E. Only the fields need be nested. `pair` uses F ⊆ K ⊆ E. `ready` packages field closure and `readySquare` checks freshness before adjoining. `geometry` inducts on all seven constructors. `forward` places both coordinates together starting from ℚ. |
| `size`, `required`, `order` | `towerSize` applies `TowerBasis.degrees`, `required` uses actual field inclusion and `TowerBasis.obstruction`. `impossible` imports `RootChoices.oneReal` and the real finrank in `threeTargets`. |
| `tile`, two orders | `tile` constructs the centre, circle and upper crossing, checks the numerical equation and transfers the height. `squareOrder` computes the degree via irrationality. `twoOrders` includes the cubic equation, irreducibility, minimum, degree and universal obstruction. |
| `arithmetic` | `reflect`, `bisect`, `half`, `subtract`, `upright`, `post`, `transfer`, `project`, `divide`, `times`, `squareMark`. In Lean total division at zero returns zero. The workshop uses division only at nonzero denominators. |
| `reverse`, `criterion` | `Tower.step` accepts any intermediate real field of finrank two over its predecessor. `quadraticTerms` extracts both coefficients for every new element. `reverse` uses `squareTrick` in the actual field of marks. `criterion` proves both directions and `workshop` assembles arithmetic with the tower conclusion. |
| `quartic`, `resolvent`, `block`, `shortcut.witness` | `quarticDegree` uses Eisenstein and primitive transfer. `noSmallRoot` and `forbidCubic` use the sign intervals. `extractCubic` derives the linear remainder, forces both coefficients to vanish and eliminates c. `noQuartic` inducts over every tower. `counterexample` uses intermediate values and supplies the actual interval, equation, degree four and failed conclusion. |

## Continuing assignment

The opening covers parts of four source blocks plus the intact VII.3.5.
Keep **all 25** surveys under `M054/<passage>/survey/source` for
[PDF 408–505](../../commission/editions.json). The following table
gives physical starts of the four-page units. The last ends on 505.

| Starts | Remaining demands |
| --- | --- |
| 408, 412, 416, 420 | Field conventions, simple extensions, bases, finite versus algebraic, proofs of the tower inputs and all §1 tasks. Preserve the transition into closure. |
| 424, 428, 432, 436 | Algebraic closure, both forms of the Nullstellensatz, affine varieties and coordinate rings, including the correspondence continuing onto 440. |
| 440 | Complete §2 and reconstruct the geometric preliminaries, historical commentary and permissible moves, including midpoint and copying arguments for arbitrary points. |
| 444 | Complete Lemmas 3.2 and 3.3 including complex numbers and the author's parallel construction. Recover the exact sequential proof of Theorem 3.4 alongside the readiness proof. Check the three-degree angle expression. |
| 448 | Complete Example 3.5 and the complex Corollary 3.6, trisection, circle squaring, regular polygons and the Fermat prime discussion. Follow the remaining §3 tasks and the next section's introduction. |
| 452, 456, 460 | Splitting and normality, separability, embedding counts, §4 exercises and the finite-field opening. Compare the scope of M043. |
| 464, 468, 472, 476 | Finite fields, cyclotomics, simple extensions, all §5 tasks and the transition to the correspondence. Reuse the [M094 map](../sources/A.p468-471.cyclotomic.json) and VII.5.12–14 and 5.16 records, preserving their gaps. |
| 480, 484, 488 | Finish the Galois correspondence and both fundamental theorem treatments, examples and §6 tasks. Preserve the transition to applications. |
| 492, 496, 500, 504 | Complete the fundamental theorem of algebra, polygons, symmetric functions, radicals, polynomial groups and abelian realisations with §7 tasks. Compare M045 at the splitting-field step. |

Keep `M054/<exercise>/survey/source` for all 149
[numbered starts](../../commission/starts.csv). The seven sections
have 30, 21, 15, 22, 23, 19 and 19 respectively. Reconcile
`A.xVII.3.5` against its three solutions and independent review.
Of the other 148, retain the four overlapping M094 records and their
remaining parts, including the fifth-bullet conclusion in 5.14 and
the primitive-divisor exceptions in 5.16. The other 144 need their
own intact tasks, subparts, references, solutions and reviews. Keep
the [Witt continuation keys](witt.md) and the existing
[programme frontier](../../commission/programme.md).

Next bounded exercise **M054/A.xVII.3.1/midpoint/arbitrary** on
450 / 427. Recover the exact general instructions for arbitrary
endpoints, distinguish coincident points, and compare with the
axis-only `bisect`. Keep both angle bisectors of two nonparallel lines
in the same intact task. Then take **M054/A.xVII.3.2/subtract/real**
and **M054/A.xVII.3.3/product/explicit** with their own prompts.
Next passage **M054/A.p448-451/complex/coordinates** needs the complex
extension by i, degree accounting and full corollary. Keep
**M054/A.xVII.3.6/pentagon/explicit** separate. Check claims and
existing maps before opening or extending an issue under #217.

## Reproduce

Use the [study setup](../study/README.md) for Chromium and Playwright.
The original PDF is optional. Add `--copy "$PDF"` to a source lookup to
resolve the private heading for this digest.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/straightedge.test.cjs tests/evidence-notes.test.cjs
python3 tools/source.py A.xVII.3.5
python3 tools/source.py fld.draw.criterion
python3 tools/work.py coverage --edition A --passage A.p448-451 --unit A.xVII.3.5
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_straightedge.py
mkdir -p build
python3 tools/validate_atoms.py --lean-checks > build/straightedge-catalogue.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/straightedge.lean
lake env lean --stdin < ../build/straightedge-catalogue.lean
```

Writer checks use Lean 4.37.0-rc1, Mathlib `6ebcce37335b`,
TauCeti `1ecb9b509a56` and a private clone of pinned dependencies.
No finite simulation is used for these arguments. The proof import
checks cover the named statements and selected steps. The solution
and witness checks are in the same import. Structural and formal
checks leave correspondence review, an independent mathematical
and pedagogical reading, and owner acceptance open.
