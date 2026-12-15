# Recovering a linear map · M030 · #193

Open [Can three readings agree?](../study/basis-extension.html) offline.
This guide contains solutions.

* Start with **Try the survey**. Write down both ways to make the diagonal
  walk, then try the hints one at a time. The recorded six fails the
  additivity test. Repair the reading and check the same displacement in
  two coordinate systems. Return to your original prediction.
* Choose **I know coordinates** for a fresh start at the extension question.
  Assume field arithmetic, finite sums and the vector space laws. The
  support of each expansion is finite. The basis need not be finite.
  Try the direct sum before opening its proof and return to the same
  extension argument. No prior survey calculation is assumed.
* [Start at the functional](../study/basis-extension.html#functional).
  Check both cases of support membership. Choose **Open the extension
  question** to work through the rule, or **Open the hillside survey**
  to try the full question. Both links work on a first visit. Use the
  browser’s Back command to return to the coefficient problem.

These are draft readings for comparison with your own work. The page
neither grades nor saves attempts. In a scriptless browser, Find may
open closed answers.

## Proof and source map

The [cluster](../clusters/linear-maps.json) covers maps on supplied bases.
Each proof below has its own statement, dependencies and named steps.
The [Lean module](../../lean/Arche/Lessons/Linear/BasisExtension.lean)
uses namespace `Arche.BasisExtension`. The [public import test](../../tests/basis_extension.lean)
checks full types and selected direct dependencies. It cannot certify the
match to the prose by itself.

| Study demand | Draft argument and Lean declaration |
| --- | --- |
| Test the extra instruction | [Witness](../atoms/linear-maps/lin.maps.false-spanning.witness.yaml) · `obstruction` proves the spanning formula, the relation and the impossible readings in ℚ². No assertion about minimal lists. |
| Repair and change directions | [Solution](../atoms/linear-maps/x.lin.maps.survey.solution.yaml) · `survey` constructs the rule, checks both laws, forces equality for any competitor and solves for both coordinate pairs by equivalences. The last walk is a specialisation. |
| Give arbitrary readings | [Existence](../atoms/linear-maps/lin.maps.existence.proof.yaml) · `existsExtension` pads supports in `pad`, distributes both weights in `mix`, then evaluates at each basis vector. |
| Compare competitors | [Agreement](../atoms/linear-maps/lin.maps.agreement.proof.yaml) · `agree` expands the same input under both maps. [Unique extension](../atoms/linear-maps/lin.maps.extension.proof.yaml) · `uniqueExtension` assembles existence and agreement. |
| Preserve the map | [Two bases](../atoms/linear-maps/lin.maps.directions.proof.yaml) · `sameMap` uses each basis to extend the actual readings, then identifies the two results with the given map. |
| Combine subspaces | [Concatenation](../atoms/linear-maps/lin.maps.concatenate.proof.yaml) · `concatenate` proves spanning, splits a finite zero relation by the tags and uses disjointness and both independence hypotheses. |
| Extend two restrictions | [Gluing](../atoms/linear-maps/lin.maps.glue.proof.yaml) · `glue` extends on the tagged basis. `onU` and `onW` use agreement on the respective source bases. The sum formula and uniqueness for all competing restrictions follow. |
| Recognise the coefficient | [Solution](../atoms/linear-maps/x.lin.maps.coefficient.solution.yaml) · `coefficient` uses the delta assignment, compares on the basis and handles both support cases. |

### What is assumed

[Coordinates](../atoms/linear-maps/lin.maps.coordinates.yaml) are quoted
from the supplied basis. In Mathlib, `Module.Basis.repr` is a linear
equivalence to finitely supported coefficients. We use its addition and
scaling laws, `repr_self` and `linearCombination_repr`. The inclusion
of a subspace is injective, so independence survives inclusion
(`LinearIndependent.map'`). The span of the included family is obtained
by mapping the original span (`Submodule.map_span`). These are background
results. The argument for extension never calls `Basis.constr`.

The [existing basis definition](../atoms/linear/grp.linear.vector-space-basis.yaml)
uses a subset. We index its distinct members. The final coordinate
property in [basis existence](../atoms/order/grp.order.basis-exists.yaml)
is relevant, while the Zorn argument and extension of an independent
set to a basis are outside this task. Roman I Theorem 1.71 (physical
75, printed 63) excludes a basis of the zero space. Archē and the Lean
statements here allow the empty family. Reconcile this convention with
M029 before sharing an existence statement. The [group matrix proof](../atoms/linear/grp.linear.regular-action-on-bases.proof-matrix-with-given-columns.yaml)
uses agreement but also needs invertibility, so it remains separate.
The live IDs, crosswalk and pending targets were checked for these overlaps.

### Return to trace · #264

Use [the concatenation statement](../atoms/linear-maps/lin.maps.concatenate.yaml)
at [Step 4 of the averaging proof](../atoms/extensions/grp.extensions.fixed-space-dimension.proof-trace-of-the-averaging-projection.yaml).
Supply Step 3's complement with U the fixed subspace and W the kernel.
Supply a basis for each, in this order. The result gives a basis on
`I ⊕ J` with both inclusion equations in the ambient space. For ordered
finite lists, enumerate the left block then the right. Either may be empty.

This step needs a common field and two complementary subspaces. It needs
neither finite dimension nor a characteristic restriction. Use finite
bases for the later matrix trace and check the projection action separately.
M083 retains the orbit-sum basis, construction of the average, trace
comparison and the distinct scalar questions about division and recovering
an integer. Leave the elementary count available without these prerequisites.

## Source boundaries and continuation

The four maps refer to Roman I, *Linear Algebra* 2.2.0. PDF positions
are one-based. The first folios of chapters 2 and 3 are inferred from the
following numbered pages. Each source record includes an exact fingerprint
and the starting height of each printed occurrence. All explanations and
exercises here are original.

| Stable demand | Disposition |
| --- | --- |
| M030/L.p093-096/extension/finite-sums | [2.4](../sources/L.p093-096.extension.json) · both clauses and the construction at PDF 96–97, printed 84–85. The next block links back to the same result. |
| M030/L.p105-108/direct/two-bases | [2.33](../sources/L.p105-108.direct.json) · alternative proof of the binary case with given bases and uniqueness. Roman's finite-family proof directly on decompositions remains open. |
| M030/L.p113-116/directions/two-bases | [Coordinate comparison](../sources/L.p113-116.directions.json) · original rational survey and a general comparison. The operator in Example 2.45 and its omitted computations remain open. |
| M030/L.p145-148/dual/coordinate | [Chapter 3](../sources/L.p145-148.dual.json) · functional definition and coefficient extraction. Check the subsequent projection identification separately, including the codomain. |

Keep all 20 passage surveys open. The following next demands retain
the listed unit IDs under M030. They include the surrounding examples,
questions, diagrams, proof gaps and links into exercises.

| Unit | Next demand |
| --- | --- |
| L.p093-096 | Illustrations of linearity and composition before 2.4, including every diagram. |
| L.p097-100 | Compare the repeated values in 2.5 and polynomial prescription in 2.6. Continue through 2.7–2.13 and check coefficient wording in 2.8. |
| L.p101-104 | Isomorphism and representation examples, matrix rank and the start of rank–nullity. |
| L.p105-108 | Finish rank–nullity and product inequalities. Reconstruct the direct proof of 2.33 and start 2.34. |
| L.p109-112 | Finish 2.34, then matrix transformations and the representation in 2.38. |
| L.p113-116 | Ordered bases, coordinate matrices, 2.43–45 and the change-of-coordinates diagram. |
| L.p117-120 | Directions, inverses and columns in 2.48, 2.52 and 2.57. |
| L.p121-124 | Composition, derivative example and 2.64 with both basis changes. |
| L.p125-128 | Matrix equivalence versus similarity, including 2.67–72. |
| L.p129-132 | Permuting blocks, 2.75 and change of basis as an operator. |
| L.p133-136 | Compare 2.82 and 2.85, reconstruct the summary and start invariant subspaces. |
| L.p137-140 | Invariant decompositions and projections, especially 2.94 and its converse. |
| L.p141-144 | Resolution of the identity in 2.97 through its last line. Reconcile all chapter 2 starts here. |
| L.p145-148 | Last chapter 2 starts, then 3.1–5, including 3.4(1)'s omitted argument, coefficient duality in reverse and independence. |
| L.p149-152 | Dual dimensions, double dual and annihilators. |
| L.p153-156 | Dual maps, transpose and quotient motivation. |
| L.p157-160 | Congruence, quotient operations, dimension and representatives. |
| L.p161-164 | Representatives, examples, natural projection and correspondence. |
| L.p165-168 | Reconstruct correspondence and all three isomorphism theorems, including the deferred checks. |
| L.p169-170 | Reconcile the remaining chapter 3 exercises and forward uses. |

All 65 numbered starts, L.x2.1–41 and L.x3.1–24, retain their original
IDs and need every part and any supplied answer reconciled with M033.
The two practice tasks consume none of them. A next independent task is
**M030/L.x2.1/proper-subspace/isomorphism**, physical page 142.
Exhibit a space and a proper subspace isomorphic to it. Verify both
properness and the full isomorphism, then compare the dimension
hypotheses of any proposed obstruction. For a chapter 3 continuation
try **M030/L.x3.1/congruence/equivalence** on page 168.

## Replay

From the repository root, with the [preview dependencies](../study/README.md)
installed, run

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test tests/basis-extension.test.cjs
python3 tools/source.py L.p093-096.extension
python3 tools/source.py lin.maps.concatenate.proof
python3 tools/work.py coverage --edition L --sources L --passage L.p105-108 --unit L.p105-108
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/basis_extension.lean
```

With a local copy, add `--copy "$PDF"` to a source lookup to check the
fingerprint. The published lesson works without it. The Lean environment
is pinned at 4.37.0-rc1. The proof checks allow only `propext`,
`Classical.choice` and `Quot.sound`. No separate numerical replay is
claimed. Independent mathematical and teaching readings of the exact
revision, then owner acceptance, remain open.
