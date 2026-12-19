# Can a blank change the order?

[M065 · #228](https://github.com/emanuelelongoni/arche/issues/228)
under [#170](https://github.com/emanuelelongoni/arche/issues/170).
[Reading](../study/interchange.html) · [Cluster](../clusters/top-interchange.json) ·
[34 drafts](../atoms/top-interchange/) · [Source record](../sources/B.x6.4.json) ·
[Lean](../../lean/Arche/Lessons/Interchange.lean) · [Public import](../../tests/interchange.lean).

Opening key `M065/B.x6.4/commutativity/two-clocks`. This guide contains answers.

## What to try

* [The book question](../study/interchange.html#loops) asks for a particular
  method. Keep the question intact before taking a hint. The first hint
  quotes the change of dimension. The second asks which equations need a
  deformation. The loop reminder defines a based loop, a homotopy class
  and the sphere model. In the shorter reading we retain both the
  basepoint and the operation convention. Use continuous maps on products
  and the idea of transferring a group operation along a bijection.
  For the topology proof, read the quoted interval facts below.
* [The tiles](../study/interchange.html#tiles) require only substitution into
  binary operations. No group or topology experience is needed. A first
  hint asks what should survive a join, and the second suggests how to
  alter the vertical order alone. Try to make the columns agree twice.
  A reader who started here can take the same two fillings into the book
  problem. The book solution supplies both again for direct entry.
* [The switches](../study/interchange.html#switches) require composition of
  two permutations. Try the test on one light before following the
  second hint about where the blanks belong. A correct alternative
  counterexample must keep both unit laws for each operation. To settle
  the two questions separately check failure of equality and of
  commutativity. If visiting [the two buttons](../study/word-counts.html#lists),
  stay with the order of instructions. No knowledge of presentations
  or abelianisation is assumed for the switch problem.
* Notes and disclosures last in the open tab until reload. Follow a
  detour or evidence link in a new tab or download and return to the
  original attempt. Compare solutions by hand. There is no automatic
  marking or persistent history. Native disclosures also work without
  scripts, though browser Find may open them in that mode.

## Scope of the proofs

Namespace `Arche.Interchange`. For H read left first, for V top first.
For a group product travel rightmost first. The three exercise solutions
use the same proofs as the corresponding claims.

| Draft and step | Declaration and scope |
| --- | --- |
| [Two blanks](../atoms/top-interchange/top.interchange.laws.proof.yaml) | `diagonals` uses the square with rows x,e and e,y for `agree`, then e,y and x,e for `cross`. Equality of functions and both commutativity equations follow. Neither associativity nor inverses are premises. |
| [Switch test](../atoms/top-interchange/top.interchange.missing.witness.yaml) | `switches` proves all four unit equations for arbitrary permutations of three lights. The two products send 0 to 1 and 2. That inequality witnesses both orders and failed interchange on the first diagonal. The closed computations use Lean's kernel. No enumeration or minimality claim. |
| [Descent](../atoms/top-interchange/top.interchange.descent.proof.yaml) | `Square` is a path in the loop space with both ends the stationary loop. `turn`, `turn_apply`, `turn_constant`, `turn_twice` check the four edges, coordinate swap and involution. `turnFamily` sends (u,s,t) to (u,t,s), preserving the deformation time. `descend` uses two homotopies at common time and composes the swap and join. `H`, `T`, `V` and `representative` check the actual quotient operations. |
| [Unit](../atoms/top-interchange/top.interchange.unit.proof.yaml) | `pause` uses both path unit homotopies on classes. `units` conjugates the identities using the fixed blank and `twice`. No strict identity for parametrised joins is used. |
| [Interchange](../atoms/top-interchange/top.interchange.cuts.proof.yaml) | `quadrants` evaluates both transposed joins at s,t, splitting each half test with equality on the first side. `onClasses` takes four representatives and projects the pointwise equality. |
| [Double loops](../atoms/top-interchange/top.interchange.double.proof.yaml) | `squares` instantiates `diagonals` using precisely those unit and interchange equations. `doubleLoops` reads xy as H(y,x) in the fundamental group of the loop space. |
| [All higher dimensions](../atoms/top-interchange/top.interchange.higher.proof.yaml) | `Based`, `iter` and `Higher` encode any based space in any universe and the group π₁(Ω(ΩᵐX),k) for m ≥ 0. `higher` applies `doubleLoops` there without a further input. |
| [Sphere classes](../atoms/top-interchange/top.interchange.sphere.proof.yaml) | `unitSphere`, `pole`, `BasedMaps`, `sphereSetoid` and `SphereClasses` give actual unit spheres in finite real coordinate spaces and the quotient by homotopy fixing the first coordinate vector's image. For n = m + 2, `sphere` applies F⁻¹ to the equality in `higher`. |

**Quoted inputs.** [The path facts](../atoms/top-interchange/top.interchange.paths.yaml)
use the interval case of [the exponential law](../atoms/top-exponential/top.exponential.trips.yaml)
on fixed-end subspaces. See `Path.continuous_uncurry_iff`,
`Path.trans_apply`, `Path.Homotopy.hcomp`,
`Path.Homotopy.reflTrans` and `Path.Homotopy.transRefl` in the pinned
Mathlib. These handle joint continuity, concatenation and pauses.
`Path.Homotopic.Quotient.trans` descends the horizontal join by the same
homotopy rule, and `FundamentalGroup.mul_def` fixes the order.

[The shift](../atoms/top-interchange/top.interchange.shift.yaml) is a
genuine condition on the **sphere** result. The book obtains the group
law by its iterated identification with a fundamental group. We take
that identification F as data in the interval model of loops.
The declaration assumes no commutativity or homomorphism. It proves
the equation for exactly the operation F⁻¹(F(x)F(y)). The construction
of F, including the passage from based circle maps to endpoint-fixed
interval loops in families, remains separate. No consequence about
an independently specified multiplication is claimed.

## Sources and reuse

In the supplied Bradley, Bryson and Terilla edition print is one ahead
of physical PDF numbering at these locations. The public map gives
the edition digest, sequence and positions in points from the top.

* §6.3, PDF 120–121, print 121–122. Based homotopies, marked spheres
  and the family of homotopy sets.
* §6.5, PDF 126, print 127. Theorem 6.4, its iteration and Corollary
  6.4.1 supply the change of dimension and transported group.
  The next paragraph promises the commutativity result.
* §6.6.2, PDF 135, print 136. Theorem 6.6 at y 458.8 gives the target.
  The referral at y 480.1 precedes four pictures of a disc. Two
  labelled regions shrink, pass each other and expand. This is a hint.
  The square with two independent clocks is an Archē reconstruction.
* Chapter 6, exercise 4, PDF 144, print 145, y 229.2. The exercise
  asks for the Eckmann–Hilton method. It has no supplied answer.
  Distinguish it from Theorem 6.4 and from §6.4 on smash products.
  The two practice problems are original.

The current catalogue, migration crosswalk and pending ledgers have
no earlier Eckmann–Hilton target. [The M078 path conventions](../atoms/top-loops/top.loops.paths.yaml)
already use the same order of products and the based path quotient.
The wedge, van Kampen and M081 covering actions play no role here.
[Transport](../atoms/foundations/grp.foundations.transport-of-structure.yaml)
is used with the inverse of F. [The existing switch example](../atoms/word-counts/grp.tally.same.witness.yaml)
tests a commutator on the positions 1,2,3. We compare two multiplication
orders on 0,1,2. [Internal groups](../atoms/cat-internal/cat.internal.group.yaml)
require different structure and equations. No historical ID is replaced.

## Bounded handoff

The assignment keeps all ten passage units and five exercise starts.
Read the passage rows as open surveys even where individual occurrences
already have successors. The opening consumes one draft exercise only.
Check current claims and the work ledger before taking any key.

| Key | Remaining demand |
| --- | --- |
| M065/B.p114-117/survey/source | Chapter opening, path and cylinder adjunction, deformation and homotopy equivalence including diagrams. |
| M065/B.p118-121/survey/source | Construct the path groupoid, its operations and functor, then pairs, pointed spaces and π₀. Reuse M078’s fixed-end convention and the three sphere occurrences here. |
| M065/B.p122-125/survey/source | Wedge, smash product, based adjunction and reduced suspension, including the sphere identification. |
| M065/B.p126-129/shift/adjunction | Prove the quoted shift including the interval-loop comparison and its iteration, then finish the lifting and cofibration discussion. |
| M065/B.p130-133/survey/source | Mapping path and cylinder, lifting constructions and examples. Coordinate with M081 on covering maps. |
| M065/B.p134-137/survey/source | Fibre comparison, circle, higher triviality, the disc hint and applications. Reuse this exercise for Theorem 6.6 and M078 for its winding input. A direct parametrised disc proof would be an alternative. |
| M065/B.p138-141/survey/source | Coordinate with M078 on both van Kampen statements, the disconnected overlap, examples and free product. See [the M078 relay](loops.md). |
| M065/B.p142-145/survey/source | Complete the presentations and algorithmic caveat, trace all exercises and begin the symbol glossary. |
| M065/B.p146-149/survey/source | Complete the symbol glossary and classify the bibliography after inspection. |
| M065/B.p150-153/survey/source | Check the index against locators. Record navigation-only matter separately. |
| M065/B.x6.1/cylinder/deformation | Draft solution in [the cylinder atoms](../atoms/top-homotopy/x.top.homotopy.cylinder.solution.yaml), with inverses, explicit homotopies and a Lean certificate. Obtain an independent mathematics reading. |
| M065/B.x6.2/circle/surjectivity | Use the strict closeness bound and prove surjectivity. |
| M065/B.x6.3/projective/wedge | Keep all three demands. Compute the plane group, compute the wedge group and settle the retraction question for the product. |
| M065/B.x6.4/commutativity/two-clocks | Draft solution here. The sphere transfer uses the stated shift. Obtain independent mathematics and teaching readings on the submitted revision. |
| M065/B.x6.5/cofibration/restriction | Reconcile the letters for the domain in the displayed function spaces, then prove the lifting property under the stated local hypotheses. |

## Reproduce

From the repository root with Playwright and Chromium available, run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/interchange.test.cjs
python3 tools/source.py B.x6.4
python3 tools/source.py top.interchange.sphere
python3 tools/source.py top.interchange.missing.witness
python3 tools/work.py coverage --edition B --passage B.p142-145
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_interchange.py
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/interchange.lean
```

All atoms remain draft. Writer checks, independent review and owner
acceptance are separate. No independent review or owner acceptance
is claimed here.

Writer checks used Lean 4.37.0-rc1, the pinned manifest and a private
copy of a matching cache. On `475b99af` the incremental Lake build
completed 18,579 jobs including both TauCeti targets. The public import
passed. The ten axiom reports use only `Quot.sound`, `propext` and
`Classical.choice`. The [seven proof import records](../../commission/coverage/B.x6.4.json)
fingerprint statements, arguments, imports, Lean sources and pins.
The test also checks the switch witness and the hypotheses of the
sphere transfer. There was no separate Sage or GAP replay.

The matching supplied copy resolved all ten printed locations. The
catalogue row is `| top-interchange | 34 | 7 | 7 | 0 | 34 | 2 |`.
The graph and anchor checks passed, as did the three scoped Python
tests and five offline Chromium tests. Source coverage reports the
exercise mapped and its passage partial. A fresh allocation journal
without the private edition can still show missing source access.

## Repairs after review of a90ecbbe

The descent proof now applies [the product criterion](../atoms/top-limits/top.limits.quoted-product.yaml)
before the family criterion at both the edge and deformation steps.
In `turn` and `turnFamily` the coordinate projections give continuity
of the swapped evaluations. In the two diagonal fillings, x and y can
each equal e, including when the constant class is the only one.
The first tile hint now allows this as well.

The descent and double-loop fingerprints were refreshed against the
revised prose. Both statement files, the Lean source, the public import
and the pins are byte-identical to their inputs at `475b99af`.
The original Lean run is retained. No fresh Lean run or independent
approval of the repairs is claimed.
