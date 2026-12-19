# A line in two rings

M040 · [#203](https://github.com/emanuelelongoni/arche/issues/203) ·
[Try the line](../study/content.html#line) · [Try the product](../study/content.html#product) ·
[Draft catalogue](../clusters/ring-content.json)

## Reading plan

Use ordinary integer divisibility, gcd arithmetic and multiplication of
polynomials. A line here means a polynomial of degree one. The opening
question asks what counts as a genuine split. It distinguishes finding
one split into nonunits from having to exclude every such split.
The second task asks what could go wrong with the middle coefficient
before the reader expands.

* **Line.** Begin with the definitions or skip them. The optional facts
  state the degree, unit and unique factorisation results we will quote.
  Each ring has its own test. The answer uses the degree argument for
  both rational lines. It quotes the primitive comparison only for
  2X + 3. The other line supplies the witness against a missing hypothesis.
  The two [opening hints](../atoms/ring-content/ring.content.line-hint1.yaml)
  [separate the tasks](../atoms/ring-content/ring.content.line-hint2.yaml)
  of finding a split and checking all splits.
* **Product.** Direct entry repeats the content convention and supplies
  both lines. It assumes neither fractions nor a previous factorisation.
  The [first hint](../atoms/ring-content/ring.content.product-hint1.yaml)
  locates the contents. The [second](../atoms/ring-content/ring.content.product-hint2.yaml)
  recalls the primitive product assertion. The optional proof within
  the solution assumes the integer prime divisor theorem and reduction
  modulo a prime. It uses only the domain part of polynomial inheritance.
  Returning to the line revisits the unit test. The two encounters
  share a calculation and do not provide independent evidence of mastery.
* **Detour.** M039 introduces the inclusion into the fraction field.
  Only the arithmetic of that inclusion matters here. Close the other
  tab to return to the same draft. The preview keeps notes in the tab.
  Native disclosures work offline. Browser Find may expose folded
  material with scripts disabled.

## Printed locations

Steven Roman, *Ring Theory*, volume III, 2.0.0. The edition digest
matched the supplied PDF. Locations give physical PDF page / printed
page, then y in points from the top of the physical page. Both tasks are
new. Roman’s nearby line at 158 / 148, y 328.8 has different coefficients.

| Passage | Scope |
| --- | --- |
| [Factor tests](../sources/R.p089-092.criteria.json) · 90 / 80, 361.7 | Definition in chapter 4, kept with M039. Take a nonzero domain and exclude zero and units from both classes. |
| [Unique factorisation](../sources/R.p119-122.factorisations.json) · 120 / 110, 276.0 and 122 / 112, 551.3 | Read uniqueness for nonzero nonunits up to order and associates. Use Theorem 5.6 (1) to (3) for the coincidence of prime and irreducible. |
| [Coefficients](../sources/R.p151-154.polynomials.json) · 151 / 141, 549.3 through 152 / 142 | Degree on nonzero polynomials, degree addition at 162.7, units at 240.5 and induced maps at 283.2. Use “reduction” for the coefficient map to residues. Quote Theorem 6.2 (1)–(2) at 581.8. |
| [Content](../sources/R.p151-154.polynomials.json) · 153 / 143, 276.5 | Select the positive integer gcd. The general definition allows associates. |
| [Primitive products](../sources/R.p155-158.gauss.json) · 156 / 146, 608.7 through 157 / 147, 74.2 | Theorem 6.8, final assertion and first part of the proof. The integer case is [drafted](../atoms/ring-content/ring.content.gauss.yaml) for the lesson. The case of an arbitrary unique factorisation domain is drafted in [`ring.content.gauss-ufd`](../atoms/ring-content/ring.content.gauss-ufd.yaml) (#316), with `gauss_ufd` in [PrimitiveProducts](../../lean/Arche/Lessons/Rings/PrimitiveProducts.lean). |
| [Comparison](../sources/R.p155-158.gauss.json) · 158 / 148, 649.9 through 159 / 149 | Theorem 6.13, second equivalence, used under primitivity. Ordinary irreducibility over the integers distinguishes a nonunit constant from a unit. |

### Two supplied answers to keep separate

The black and blue headings were checked in the page images. These
are alignment findings and local tests of printed steps. Neither
exercise is an input to the lesson or counted as solved.

* **R.x6.2** begins at 175 / 165, y 254.9. The two applications are
  both labelled b. The blue **1** at y 417.3 continues on 176 / 166,
  calling the last application c. It discusses completing the square
  and the two quadratics modulo 15. The preceding exercise on
  factorisations of fractions already has its own blue 1 starting
  at 174 / 164, y 550.1. Check the last application against the
  no-solution verdict on 176, y 194.1. For 3X² + X + 1 the required
  denominator 6 is a nonunit since 6·5 = 6·0 with 5 ≠ 0 modulo 15.
  Also 2² = 4 there, and 2 itself solves the equation. See
  `quadraticSlip`. Preserve the full conditions question and both
  applications for a complete solution.
* **R.x6.17** begins at 179 / 169, y 120.2. The blue **16** at y 172.8
  compares the two root sets of the quartics, using the notation of
  17. The preceding 16 has its own blue answer at 178 / 168, y 561.3,
  finishing at the top of 179. In the later blue list, the displayed
  fourth root of 2 cannot solve X⁴ + 2 = 0. Substitution gives 2 + 2
  in characteristic zero. See `quarticSlip`. This refutes the proposed
  root list. The splitting-field equality needs a separate argument.

## Reconciliation

At the integrated baseline the live catalogue, migration crosswalk and
pending ledgers had no match for these integer polynomial arguments.
No competing M040 implementation was identified.

* [M037](zero-divisors.md) provides the ring convention with identity
  and the nonzero factors in the domain test. An identity and an
  invertible element have different jobs here.
* [M038](ring-splitting.md) concerns ideals and products of rings.
  [M077](ring-spectrum.md) tests prime ideals. The element test here
  requires neither the ideal criterion nor a spectrum.
* [M039](forced-maps.md) supplies the domain, ring maps, rational
  inclusion and prime reductions. Reduction appears only in the
  optional proof. No quotient construction or extension theorem is
  required to compare the two lines.
* [M043](root-choices.md) concerns roots and extension maps. The
  splitting-field question above remains with M040. No field extension
  theorem about roots is needed for either line.

## Certificate route

Read the [source](../../lean/Arche/Lessons/Rings/Content.lean) under
`Arche.RingContent` beside the [import test](../../tests/content.lean).
Here `C` embeds a constant, `X` stays formal and `liftQ` maps each
integer to its rational image. The integer polynomials `f`, `g`,
`k` and `h` are respectively 6X + 9, 2X + 3, 6X + 4 and 3X + 2.
In degree addition the two factors are explicitly nonzero. We use
`natDegree` there and never assign a degree to zero in the lesson.

| Reader’s argument | Lean route |
| --- | --- |
| [Content](../atoms/ring-content/ring.content.extract.proof.yaml) | `primitivePart` uses `C_dvd_iff_dvd_coeff` at 1 and 0, subtracts, then tests divisibility of 1. `extractThree` checks the split and uses `content_C_mul` with positive scalar. |
| [Degree one](../atoms/ring-content/ring.content.linear.proof.yaml) | `linear` excludes zero and a unit, considers arbitrary factors, then uses `natDegree_mul`. The two nonnegative degrees sum to one. `constantUnit` turns either degree zero factor into the constant term and inverts it. |
| [Failed implication](../atoms/ring-content/ring.content.naive.witness.yaml) | `overIntegers` tests 3 and both positive degrees, exhibits the split and applies `Prime.irreducible`. `overRationals` maps the split, exhibits the inverse and applies `linear` and `Irreducible.prime`. `failedTransfer` projects positive degree, rational irreducibility and integer failure. |
| [Line](../atoms/ring-content/x.ring.content.line.solution.yaml) | `companion` applies `linear` again, then the quoted `Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast` backwards. `lineCheck` gathers both rows and the unit change. Prime conversion uses Mathlib’s decomposition instances. |
| [Gauss](../atoms/ring-content/ring.content.gauss.proof.yaml) | `vanishes` checks both directions using coefficient divisibility and the zero test for reduction. `gauss` chooses a prime divisor of the absolute value of a nonunit, reduces the product via `Polynomial.map_mul`, then pulls either zero factor back to a forbidden common divisor. |
| [Product](../atoms/ring-content/x.ring.content.product.solution.yaml) | `otherPart` repeats the difference with the coefficients reversed. `shortcut` regroups the factors, applies `gauss` and scales. `expand` checks both cross terms and the quadratic, `checkGcd` takes the Euclidean remainders and `productCheck` gathers the checks. |
| Editorial tests | `quadraticSlip` uses cancellation by a hypothetical unit and evaluates the two residue equations. `quarticSlip` substitutes the stated fourth power in any field of characteristic zero. |

The import test checks types, dependencies of named steps and axioms.
It permits only `propext`, `Classical.choice` and `Quot.sound`.
Finite arithmetic above is internal to Lean. No separate computational
replay or independent verdict is claimed.

## Reproduce

From the repository root with the [preview dependencies](../study/README.md)
and pinned Lake environment. Add `--copy "$PDF"` to any source command
to check the edition locally.

```sh
python3 tools/source.py ring.content.criteria
python3 tools/source.py ring.content.ufd
python3 tools/source.py ring.content.units
python3 tools/source.py ring.content.gauss.proof
python3 tools/work.py coverage --edition R --passage R.p155-158
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/content.test.cjs tests/forced-maps.test.cjs
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/content.lean
python3 ../tools/validate_atoms.py --lean-checks > .lake/content-atoms.lean
lake env lean .lake/content-atoms.lean
```

Author checks only. The [import index](../../commission/coverage/R.p155-158.gauss.json)
names the tested revision for three proof atoms. The same test explicitly
includes both solutions, the witness and the editorial checks. All drafts
await independent mathematical and assembled route readings and owner
acceptance.

## Relay for M040

Keep all 16 passage surveys on physical PDF 119–182 under
`M040/<passage>/survey/source` and all 44 black exercise starts under
`M040/R.x<chapter>.<number>/survey/source`. This opening supplies
`M040/R.p155-158/transfer/line` and
`M040/R.p155-158/gauss/reduction`, using the narrower chapter 5 and 6
readings above. It consumes no numbered exercise. Preserve both printed
labels in each answer pairing. Extend each read past a block boundary
where necessary and retain the backlink.

| Block | Open demands |
| --- | --- |
| R.p119-122 | Survey the forms of uniqueness, zero exponents, the quadratic example and Theorems 5.3–5.6. Compare the proof left for 5.4 with R.x5.4. |
| R.p123-126 | Chains in principal ideal domains, their unique factorisation, changes of norm and quadratic examples. The definition of a Euclidean norm and pair is drafted in `ring.euclid.norm` (#315). |
| R.p127-130 | Norm changes, the Euclidean algorithm, universal side divisors and examples. Theorem 5.14, that an element of least norm generates the ideal, is drafted in `ring.euclid.generator` (#315). |
| R.p131-134 | Check the uniqueness criteria for quotients and remainders and their hypotheses. |
| R.p135-138 | Separate principal ideals from Euclidean division and follow the almost Euclidean argument. |
| R.p139-142 | Finish the preceding comparison, then check Gaussian primes, Wilson’s theorem and sums of squares. |
| R.p143-146 | Theorem 5.44 and R.x5.1–13. Check the transition from ordinary primes to Gaussian factors. |
| R.p147-150 | R.x5.14–17, including the competing norm conventions. Track the definitions and plan of chapter 6. |
| R.p151-154 | Complete the degree and unit proofs and induced maps. Reconcile all five inheritance questions and start fractional content and exponent arithmetic. |
| R.p155-158 | Finish the fractional conventions and 6.7. Of 6.8, the assertion that a product of primitive polynomials is primitive is drafted over any unique factorisation domain in [`ring.content.gauss-ufd`](../atoms/ring-content/ring.content.gauss-ufd.yaml) (#316). The formula c(fg) = c(f)c(g) over the field of fractions remains. Supply the content shifting argument and both readings of 6.11. Distinguish degreewise reducibility and finish 6.13 on PDF 159. |
| R.p159-162 | Return to 6.13. Prove inheritance in 6.14, restricted division, root bounds, group applications and equality as functions. |
| R.p163-166 | Gcd under field extension, coprime polynomials and the construction of a root by quotient. |
| R.p167-170 | Splitting fields and examples, including 6.35. Check multiplicities and the derivative. |
| R.p171-174 | Separability, reduction and Eisenstein. R.x6.1 and the answer continuing on 175. |
| R.p175-178 | Return to R.x6.1. R.x6.2–16, including the two applications in 2. Continue 16 on 179. |
| R.p179-182 | Return to R.x6.16. R.x6.17–27, including the quartics, root counting, multiple roots and reciprocals. Follow the last answer to the end. |

**Next claim** `M040/R.x6.2/quadratic/units` at 175 / 165, y 254.9.
Recover all solutions of both congruences, justify the exact conditions
for the formula and preserve the failed printed step. Independently,
`M040/R.x6.17/quartics/fields` at 179 / 169, y 120.2 should recover the
correct roots and prove both field inclusions with an explicit choice
of ambient field. Keep both tasks with #203 pending assignment. Recheck
current claims and source identity before writing.
