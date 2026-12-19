# Which factors survive reduction?

M052 · [#215](https://github.com/emanuelelongoni/arche/issues/215) ·
[Three originals](../study/reduction.html#three) ·
[Choose a prime](../study/reduction.html#repair) ·
[Draft blueprint](../clusters/ring-reduction.json)

The reader may start at either task. The first asks for a general
sufficient test. The second asks for one polynomial exhibiting three
different behaviours. It reuses the binary calculation, so a second
success with that calculation is practice with a familiar example.
Keep the tab open to retain notes. The disclosures work offline
without scripts, though browser Find can then open an answer.

## Boundaries

The quadratic criterion is a quoted prerequisite. A.xV.5.5 asks for
the full proof including cubics. Neither task settles whether every
irreducible integer polynomial has a good prime.

## Reading plan

Use ordinary polynomial and residue arithmetic, divisibility and
positive gcds. In the first task, skip the definitions if the constant
unit test and degree addition are familiar. Otherwise try the
[line in two rings](../study/content.html#line) and come back to
ask whether the factor you can undo has changed. Only the integer
unit convention is needed here.

1. **Recognise a possible shortcut.** Reduce three lists of
   coefficients. A single calculation now serves all three.
   [Hint 1](../atoms/ring-reduction/ring.reduction.three-hint1.yaml)
   suggests where to look for differences between the originals.
   [Hint 2](../atoms/ring-reduction/ring.reduction.three-hint2.yaml)
   nominates a divisor and asks about both degrees. Neither the
   proof of Gauss’s lemma nor passage to ℚ is required.
2. **Find a condition for each failure.** Inspect the two nonunit
   factors that become 1. In one case the original has content 3.
   In the other, content 1 still allows a top term to disappear.
   The proof now has a concrete job. Keep both degrees positive
   without knowing either factor.
3. **Design a new example.** [Hint 1](../atoms/ring-reduction/ring.reduction.repair-hint1.yaml)
   starts with divisibility. [Hint 2](../atoms/ring-reduction/ring.reduction.repair-hint2.yaml)
   fixes two coefficients. This task accepts other successful
   choices for comparison. Check the three conditions in order and
   insist on a genuine split at 5. A direct entrant can quote the
   two results without assuming a previous calculation. Return to
   the three originals and decide where a root check is worth trying.

## Attribution and reuse

Locations give the physical PDF page, printed page and the top of
the initial text span in points. The edition fingerprint matched.
Use [the first map](../sources/A.p302-305.binary.json) for the root
and binary example, and [the second](../sources/A.p310-313.reduction.json)
for the argument and cubic. Both intact problems are Archē originals.

| Aluffi V | Reading |
| --- | --- |
| Definition 4.3 at 291 / 268, 449.8 and Lemma 4.5 at 292 / 269, 280.6 | Take the UFD gcd formulation over the integers. Reserve the general comparison of primitive and very primitive for A.p290-293. |
| §5.1 at 304 / 281, 91.2 | Use only the field instance of the definition of a root. |
| Proposition 5.3 at 305 / 282, 294.7, referral at 328.9 | Quote the quadratic case. The printed arrow runs from the obligation to prove the proposition to Exercise 5.5. |
| Example 5.4 at 305 / 282, 347.6 | Both evaluations and irreducibility. Stop before forming the four-element field by quotient. |
| §5.3 at 310 / 287, 391.7, 448.4 and 498.4 | Coefficient change, Proposition 5.15 and its contrapositive proof. We supply the argument for the individual degrees. |
| Same page, 548.5 and 612.5 | The cubic is the author’s example. Our fixed-prime converse witness is a different question from the warning pointing to VII Example 5.3. |

The branch comparison included [M040](content.md) at `deb38ffb`
and [M051](swap-classes.md) at `b5623f64`. Their relevant atom sets
agree with the integrated baseline `2b3b5a07`.

* M040 supplies `ring.content.criteria`, `polynomials`, `units`,
  `maps`, `domain` and `gcd` in that namespace. Reuse
  [M039’s prime field map](../atoms/forced-maps/ring.forced.reduction.yaml).
  The Gauss argument of M040 detects a whole zero polynomial.
  Here we track degrees of nonzero factors. Preserve M040’s
  R.p171-174 reduction and Eisenstein comparison for its own reading.
* The M051 conjugation calculation does not supply polynomial
  prerequisites. The Chapter V assignment already contains
  [A.xV.2.13](../sources/A.xV.2.13.json) in the [Witt chain](witt.md).
  Its exponent question stays separate. Evaluating a cyclotomic
  polynomial at 4 in `ring.witt.false-equal.witness` uses the same
  expression in a different ring.
* M041 evaluates countably many indeterminates to detect an ideal.
  M074 starts with a given quadratic extension. Neither supplies
  this field root test. The live catalogue, archived crosswalk and
  pending citation and technique ledgers gave no replacement for
  the test, witnesses or practice. No group target is reassigned.

## Certificate route

Read the [source](../../lean/Arche/Lessons/Rings/Reduction.lean)
in namespace `Arche.Reduction` beside the
[public imports](../../tests/reduction.lean). Here `res p` maps integer
coefficients to `ZMod p`. A positive prime is a natural number with
a proof of primality. `degree` uses bottom for the zero polynomial.
In the degree sum we pass to natural numbers only after proving the
factors nonzero. `IsPrimitive` tests divisibility by constants.
`C` in Lean embeds a coefficient. The reader’s A, B and C are
`original`, `scaled` and `cubic` respectively.

| Consumer | Certificate |
| --- | --- |
| [Parity before factoring](../atoms/ring-reduction/x.ring.reduction.three.solution.yaml) | `parityImages` reduces the three displayed inputs directly. It maps each sum, power and scalar, taking 2 to 0 and 3 to 1. This calculation uses neither integer split. `threeCheck` begins with these equalities and `binaryCheck`, then calls the two witnesses before `firstCheck` supplies the integer verdict. |
| [Two evaluations](../atoms/ring-reduction/ring.reduction.binary.proof.yaml) | `binaryCheck` computes both values, exhausts the two possible inputs and invokes the no-root direction of the quoted criterion for a polynomial of degree two. |
| [Top term](../atoms/ring-reduction/ring.reduction.top.proof.yaml) | `topTerm` evaluates the coefficient at the old degree. With equality it is the image’s leading coefficient. In reverse it gives the lower bound matching the general upper bound. Use [integer divisibility](../atoms/ring-content/ring.content.criteria.yaml) and only the final assertion of [the residue zero test](../atoms/ring-content/ring.content.prime-divisor.yaml) to translate vanishing into divisibility. |
| [Contrapositive](../atoms/ring-reduction/ring.reduction.test.proof.yaml) | `testPrime` handles a unit by mapping its inverse, then takes an arbitrary nonunit split. `primitiveFactor` converts each putative degree zero factor to a constant divisor. `keepBoth` maps the split, checks all four nonzero factors, applies degree addition twice and forces both individual equalities from the two upper bounds. Positive degrees then contradict the unit factor required by irreducibility. |
| [Integer verdict](../atoms/ring-reduction/ring.reduction.success.proof.yaml) | `primitiveAtOne` tests coefficient zero, the constant term. `basic` supplies the degree and parity reduction. `firstCheck` uses `topTerm`, `binaryCheck` and `testPrime`. |
| [Scalar](../atoms/ring-reduction/ring.reduction.content.witness.yaml) and [line](../atoms/ring-reduction/ring.reduction.degree.witness.yaml) | `contentTrap` checks the split, scales the gcd and reduces the scalar to 1. `degreeTrap` checks primitivity separately, multiplies out, reduces the linear factor to 1 and compares 3 with 2. Each supplies a split into two nonunits and the precise antecedent. These factor calculations explain the loss of each nonunit after the opening parity check. |
| [Construction](../atoms/ring-reduction/x.ring.reduction.repair.solution.yaml) and [converse](../atoms/ring-reduction/ring.reduction.converse.witness.yaml) | `design` checks content, degree and leading coefficient. `loseAtThree` gives the line. `proveAtTwo` repeats the binary argument using the same theorem. `splitAtFive` checks the root, expands and tests the two factors. `converseTrap` extracts the fixed-prime failure. `repairCheck` joins all three calculations on the same polynomial. |

## Continuing keys

The 127 entries in [the starting ledger](../../commission/starts.csv)
for A.xV matched the edition by printed label, physical page and y.
Exclude 19 numbered subsection titles from the exercise-heading scan.
No numbered exercise is discharged here.

* `M052/A.p302-305/binary/two-inputs` and
  `M052/A.p310-313/reduction/degree-sum` cover only the uses above.
* Next `M052/A.xV.5.5/small-degree/linear-factor` at 312 / 289,
  627.9 should prove both directions of Proposition 5.3 for degrees
  two and three over a field. Supply the linear-factor equivalence
  used on PDF 304 and retain the marked text dependency. The current
  binary computation quotes that criterion.
* `M052/A.xV.5.18/cubic/odd-values` at 313 / 290, 499.9 asks for
  rational irreducibility. The hypotheses allow content other than
  one. Account for the primitive part before using the present test
  and reconcile [Roman’s comparison](../atoms/ring-content/ring.content.transfer.yaml).
* Keep `M052/A.xV.2.13/quotations/witt` aligned with M094.q02.
  Both equivalences via remainders remain open. Check the existing
  map before any claim. Keep the stronger warning at PDF 310 under
  `M052/A.p310-313/all-primes/VII-example` with M054.

All 16 passage surveys on physical PDF 266–327 remain under
`M052/<passage>/survey/source`. Preserve the 127 exercise surveys
under `M052/A.xV.<section>.<number>/survey/source`, respectively
17, 25, 15, 25, 24 and 21 starts. Follow each argument past the block
boundary and record the backlink.

| Block | Open survey demands |
| --- | --- |
| A.p266-269 | Chain conditions, basis theorem, associates and divisibility. Compare M041. |
| A.p270-273 | Definition 1.6 and Lemma 1.7, that a nonzero prime element of a domain is irreducible, are drafted in [`ring.factors.prime-is-irreducible`](../atoms/ring-factors/ring.factors.prime-is-irreducible.yaml) (#336, [map](../sources/A.p270-273.prime-irreducible.json)). Lemma 1.5 with its converse, the four descriptions of irreducible elements, existence of factors and V.1.1–15 remain. |
| A.p274-277 | V.1.16–17, unique factorisation, gcds and the PID argument. |
| A.p278-281 | Finish the PID comparison, Euclidean algorithm and V.2.1–5. |
| A.p282-285 | V.2.6–25, including 2.13, then the order principles and Zorn. |
| A.p286-289 | Well ordering, maximal ideals and V.3.1–10. |
| A.p290-293 | V.3.11–15, primitive conventions, Gauss and the content formula. |
| A.p294-297 | Localisation, inheritance and passage to the fraction field. The relation on pairs is drafted, with a Lean certificate, in [its proof](../atoms/forced-maps/ring.forced.pairs.proof.yaml). |
| A.p298-301 | Corollary 4.17, applications and V.4.1–13. |
| A.p302-305 | V.4.14–25, roots and multiplicity, the diagram, proof of the small-degree criterion and remaining example, rational roots. |
| A.p306-309 | Finish rational roots, adjoining roots, algebraic closure, fundamental theorem and real factors. |
| A.p310-313 | Finish real factors, V.5.14, full warning, V.5.16 with the use of 5.11, and V.5.1–23. Proposition 5.17, Eisenstein’s criterion, is drafted in [`ring.reduction.eisenstein`](../atoms/ring-reduction/ring.reduction.eisenstein.yaml) (#337, [map](../sources/A.p310-313.eisenstein.json)). Its examples, 5.18 and the cyclotomic application in 5.19 with Claim 5.20 remain. |
| A.p314-317 | V.5.24, Chinese remaindering and Gaussian integers. |
| A.p318-321 | Gaussian valuation and units, splitting and sums of squares. |
| A.p322-325 | Finish Fermat’s theorem and V.6.1–20. |
| A.p326-327 | V.6.21 including every part, then record the blank page. |

## Reproduce

Use the [local preview dependencies](../study/README.md#reproduce-the-checks)
and pinned Lake environment. Run from the repository root. Add
`--copy "$PDF"` to either source command to check a local copy.

```sh
python3 tools/source.py ring.reduction.binary.proof
python3 tools/source.py ring.reduction.test.proof
python3 tools/work.py coverage --edition A --passage A.p302-305
python3 tools/work.py coverage --edition A --passage A.p310-313
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_reduction.py tests/test_content.py tests/test_swap_classes.py
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/reduction.test.cjs tests/content.test.cjs tests/swap-classes.test.cjs
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/reduction.lean
```

## Author checks

On `09fc9b7a` the build used an isolated copy of the matching cache,
Lean 4.37.0-rc1, Mathlib `6ebcce37` and TauCeti `1ecb9b50`. The
18,565-job build and public import test passed. The test checks the
statements, critical intermediate dependencies and permitted axiom
footprint of the 18 theorems. Only `propext`, `Classical.choice` and
`Quot.sound` are permitted. See [the binary entry](../../commission/coverage/A.p302-305.binary.json)
and [the three other imports](../../commission/coverage/A.p310-313.reduction.json).
The checks include the witnesses and solutions even though the
coverage index counts only proof atoms. The finite computations are
internal to Lean. No separate Sage or GAP replay or minimality claim.

The graph and anchor checks passed. The catalogue reports 24 drafts,
four proof targets, 24 explicit prerequisite lists and one reasoned
link. All 15 focused Python tests and 25 offline Chromium checks
passed across M040, M051 and M052. The five Python and seven browser
checks here include both cold entries, staged help, a short route,
the detour and inspecting evidence by keyboard with notes intact at
320 pixels. Playwright 1.65.2 exercised both script settings.

Review of the earlier draft identified the missing direct parity
calculation and missing divisibility prerequisites. The revised import
checks all three images before the witnesses and requires the direct
map operations. The catalogue test also checks the two prerequisite
links. These are writer checks. Independent rereading of the repaired
revision and owner acceptance remain open.
