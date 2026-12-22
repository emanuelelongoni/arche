# Can we multiply the pieces separately?

The HTML reading described in this note has been retired. It remains in git history.

Try 2.25 ·
Try three places ·
[Whole task](../atoms/ring-splitting/x.ring.split.roman.yaml) ·
[Exercise record](../sources/R.x2.25.json) ·
[Blueprint](../clusters/ring-splitting.json) ·
[Lean source](../../lean/Arche/Lessons/Rings/Splitting.lean) ·
[Public import](../../tests/ring_splitting.lean)

## What was requested?

Steven Roman, *Ring Theory*, volume 3, 2.0.0. The stable copy digest is
in each public map. The locators are physical PDF pages, then printed
pages, with y in points from the top. The public route needs no copy.

* [PDF 12–13, pp. 1–2](../sources/R.p009-012.ring.json) and
  [PDF 13, p. 2](../sources/R.p013-016.zero.json) give the ring laws and
  default identity convention. PDF 26, p. 15, “Subrings”, and PDF 42,
  p. 31, the paragraph after (2.1), require a shared identity for a
  subring. An identity on a summand is internal to that summand.
* [PDF 43, p. 32, y = 265.0](../sources/R.p042-045.ideals.json),
  Definition 1–3 and the notation immediately following it, distinguish
  left, right and two-sided ideals. Read the non-strict symbol in 25 as
  permitting both zero and the whole ring. Example 2.2 includes both.
* [PDF 69, p. 58, y = 470.4](../sources/R.x2.25.json), black heading
  25. The first demand includes two nonzero generators. Only the reverse
  explicitly asks the given generators to sum to 1. The supplied
  construction produces this stronger property in the first direction.
* [PDF 69, p. 58, y = 595.9](../atoms/ring-splitting/ring.split.answer.yaml),
  unnumbered blue paragraph before 26. It splits 1 and kills both
  cross products. To infer xf = 0 for x in I one needs xf in both
  ideals. The same intersection argument used for ef supplies that step.
  The proof does not establish nonvanishing. Even the direct sum of
  zero and the integers defeats that demand. Either allow zero generators
  or require both ideals nonzero.
* The reverse verifies sum and intersection. That resolves an additive
  reading of the displayed ⊕. If both summands are meant to be ideals as at
  the start, there is a further demand. With the printed hypotheses the
  right absorption step can fail. The exact test for this pair is
  centrality of e. No assertion about which reading Roman intended is
  necessary. The product map and the converse test for multiplication
  are Archē extensions.

The text search for later uses found a reference to **Theorem** 2.25
about maximal ideals and fields. It is a different result. No explicit
later use by exercise number or further indexed use of “idempotent”
turned up. Check implicit uses when reading the remaining passages.

## Entry and return

Assume elementary ring arithmetic including additive inverses and
distribution. The ideal reminder is optional. No group, matrix or
linear operator theory is needed for either direct sum calculation.
Hint 1 uses the identity and absorption. Hint 2 needs the two products
involving e in the intersection calculation. Hint 3 invites testing zero
and a matrix. The solution gives the row convention there. The small
counterexample uses ordinary integer arithmetic.

The direct entry on triples requires the same ring laws. Its solution
invokes the product proof in the first disclosure. Only the return needs
two-by-two multiplication. Follow the
earlier matrix problem
in another tab, do the first two products and close that tab. Resume the
same note. Compare QN with the product of the recorded pairs. Readers
who have done the earlier calculation can test the right absorption of
RQ directly. No prior activity is presumed or credited. The attempt is
ungraded and kept only in the open page. With scripting disabled, native
disclosures work but browser Find may open closed ones.

* **M037** supplies the exact matrix definitions P, N and Q and the
  [ordered products](../atoms/zero-divisors/ring.divisors.reverse.witness.yaml).
  The [row and QP calculation](../atoms/zero-divisors/ring.divisors.matrix.solution.yaml)
  is also reused. Only these products and the row rule enter. No
  zero-divisor predicate is an input. The new targets concern absorption
  and preservation of multiplication.
* **M033** studies [idempotent operators](involution.md) and a
  correspondence with involutions. The current selectors are elements of
  an arbitrary unital ring. No linearity, field, division by two or
  involution conversion enters. The equality e² = e alone does not
  provide the centrality test. Compare the matrix witness.
* **M077** retains the spectrum, the converse involving nilpotents and
  the example modulo fifteen. Its commutative specialisation may reuse
  the actual product and both projection formulas here. This exercise
  supplies no clopen classification or calculation modulo fifteen.

## Proof map

All declarations below are in `Arche.RingSplitting` except the named
[earlier calculations](../../lean/Arche/Lessons/Rings/ZeroDivisors.lean).
Lean's `Ideal R` is a left ideal. `IsTwoSided` adds right absorption.
`Split` records only the sum and common-element tests. `Pair` records
the two squares, both mixed products and the sum. Nonzero conditions,
when wanted, are explicit. `Identity` gives both identity actions, with
membership supplied by the decomposition or `generator`.

| Argument | Route and scope |
| --- | --- |
| [Split one](../atoms/ring-splitting/ring.split.outward.proof.yaml) | `splitOne` chooses the parts of 1. `mixed` checks both orders. `recover` computes the square, identities, image and centrality on the selected elements. `exchange` gives the other direction. `partZero` and `nonzeroParts` identify the missing condition. |
| [Integer witness](../atoms/ring-splitting/ring.split.nonzero.witness.yaml) and [endpoints](../atoms/ring-splitting/ring.split.endpoints.proof.yaml) | `zeroWitness` rules out the actual existential demand without adding a sum condition. `endpoints` checks both ordered pairs and uses `ZeroDivisors.collapse` on 1 = 0. |
| [Direct sum](../atoms/ring-splitting/ring.split.additive.proof.yaml) and [inverse maps](../atoms/ring-splitting/ring.split.coordinates.proof.yaml) | `part` uses r on the left. `negative` checks the sign separately. `additive` uses `rejoin` and `readFirst` on the two representations. `coordinates` verifies the two returns and the addition law. Nonzero hypotheses are unused. |
| [Matrix](../atoms/ring-splitting/ring.split.two-sided.witness.yaml) and [lost entry](../atoms/ring-splitting/ring.split.separate.witness.yaml) | `diagonals` and `products` use `ZeroDivisors.newWitness`, `forward` and `backward` and compute the other products. `escape` tests Q in RQ using the intersection. `lostEntry` compares the product of pairs with the first entry of the image of QN. `matrixFailure` retains nonzero inputs, the pair conditions, the additive split and both failures. |
| [Two-sided test](../atoms/ring-splitting/ring.split.criterion.proof.yaml) | `criterion` runs `recover` on this very pair. `otherCentral` expands the difference, `absorb` moves the selector past the new factor. |
| [Product](../atoms/ring-splitting/ring.split.product.proof.yaml) | `complement` computes each product. `multiply` extends the additive equivalence via `movement`. `ringProduct` gives both identity actions, maps and the image of 1. `factorRing` installs the internal identity on the inherited nonunital ring operations. No unital inclusion of a proper ideal is assumed. |
| [Exercise 2.25](../atoms/ring-splitting/x.ring.split.roman.solution.yaml) | `roman_exercise`, in [SplittingExercise.lean](../../lean/Arche/Lessons/Rings/SplittingExercise.lean), states all the conclusions of the solution in one type and assembles them from the rows above and below. For central e it keeps from `ringProduct` both internal identity laws, the inverse and the image of 1. |
| [Separate multiplication](../atoms/ring-splitting/ring.split.test.proof.yaml) | `separateIff` projects each product equation, applies `rightFromOther` once for each side and uses `criterion`. Sufficiency uses `multiply`. |
| [Transfer](../atoms/ring-splitting/x.ring.split.triples.solution.yaml) | `triples` forces the multiplier at 1 before the two order checks, applies `ringProduct` and handles the singleton. The return uses `ZeroDivisors.projectRow` and `matrixFailure`. |

## The complement of an ideal (#717)

Original to Archē, for the inquiry "splitting".
[The statement](../atoms/ring-splitting/ring.split.complement-unique.yaml) says
that a two-sided complement of a two-sided ideal I is the annihilator of I, on
either side, and is therefore unique.
[Its proof](../atoms/ring-splitting/ring.split.complement-unique.proof.yaml)
multiplies by the two pieces of 1.
[The comparison](../atoms/ring-splitting/ring.split.complement-unique.comparison.yaml)
sets it beside the group V₄. GPT-6.3 Astra wrote
its Lean certificate, `lean/Arche/Lessons/Rings/ComplementUnique.lean`, called
by the writer through the Codex plugin. The comparison has none.

## Reproduce

```sh
python3 tools/source.py R.x2.25.answer
python3 tools/source.py ring.split.two-sided.witness
python3 tools/work.py coverage --edition R --unit R.x2.25 --part intact
python3 tools/work.py inventory --all
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/ring_splitting.lean
```

With a copy, add `--copy "$PDF"` to either source lookup. The public
import tests statement types, named dependencies and the axiom boundary
of `propext`, `Classical.choice` and `Quot.sound`. The finite calculations
are proved in Lean. There is no separate Sage replay or minimality claim.
Author checks and a scoped import cannot establish that the prose follows
the proof. Independent mathematical, source and teaching review and owner
acceptance remain open. All atoms are draft.

## Relay for M038 · #201

`M038/R.x2.25/splitting/identity` addresses one numbered start, including
both directions and the supplied paragraph. No part of 25 is deferred to
a different exercise. The two stronger readings remain disputed.
This covers no complete passage survey. Retain all eight keys below with
`M038/<unit>/survey/source` and all 32 remaining exercise starts with
`M038/R.x2.<n>/intact/source`. Check the answers and unlabelled continuations
alongside each start. The boundaries below give starting points for inspection.

| Unit | Remaining demands |
| --- | --- |
| R.p042-045 | Motivation by kernels, definition context around the existing map, examples, units, ideal lattice and sum. |
| R.p046-049 | Continue sums, generation, principal ideals and products of ideals. |
| R.p050-053 | Quotients, coprime ideals and the pairwise tests. Theorem 2.23(1), that the product of two coprime ideals is their intersection, is drafted, with a Lean certificate, in [its proof](../atoms/ring-crt/ring.crt.product.proof.yaml). Theorem 2.22, part 2 of Theorem 2.23 and Theorem 2.24 remain. |
| R.p054-057 | Maximal ideals, separation, examples and local rings. |
| R.p058-061 | Prime ideals, spectrum, existence and nilradical. Coordinate with M077. |
| R.p062-065 | Jacobson radical, associates and R.x2.1–11, including the continuation of 11. |
| R.p066-069 | Finish 11, then R.x2.12–24 and the start of 26. Retain the exercise map of 25. |
| R.p070-072 | Finish the two inclusions in 26 and handle R.x2.27–33. For 33 compare Roman's nonzero convention with M037 before attempting the claim. |

**Next independent task** `M038/R.x2.24/product-ideals/projections`,
PDF 69, p. 58, y = 305.0. Keep both inclusions. Given separate projected
coordinates, account for how to recover a pair in the original ideal,
then verify the converse on a product of two ideals. Check the precise
role of the two ring identities. A distinct available task is
`M038/R.x2.1/subrings/no-unit`, PDF 63, p. 52, y = 320.9.
Read its answer against the changed convention on subrings.
