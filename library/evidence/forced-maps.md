# How much is a half worth?

M039 [#202](https://github.com/emanuelelongoni/arche/issues/202) ·
[Try the clock](../study/forced-maps.html) · [Draft catalogue](../clusters/forced-maps.json) ·
[Lean](../../lean/Arche/Lessons/Rings/ForcedMaps.lean) · [Public import](../../tests/forced_maps.lean)

This guide gives away the answers. Read the study page first.

## Where to start

* [The half](../study/forced-maps.html#half) needs remainders and elementary
  fractions. The first hint calls only for three multiplications. The next
  asks for the image of a product. Keep the two failures distinct. A bad
  spelling of a half loses uniqueness. A third has no possible image.
* [The class test](../study/forced-maps.html#classes) needs ring arithmetic
  and a little set language. The guided reading supplies the ideal,
  equality of classes and representative operations. The short reading
  retains the difference convention. The hints use the zero class and
  subtraction, then surjectivity. Readers who need help with composition
  can visit [the set comparison](../study/set-quotients.html#comparison)
  and return by closing that tab. A single-valued function on classes
  still owes the ring laws. No previous attempt is presumed.
* [The fraction test](../study/forced-maps.html#fractions) starts afresh
  with a domain, an inclusion j and a field. It needs ordinary fraction
  arithmetic. The first hint uses an inverse, the next uses the product
  with the denominator and the equality of cross products. A reader who
  knows quotient rings can skip straight here.
* [A different prime](../study/forced-maps.html#return) gives every part
  before the first hint. Use the two tests or derive them. Only the two
  quotient questions use the [generator criterion](../atoms/forced-maps/ring.forced.generator.yaml).
  The fraction counterexample needs only [reduction](../atoms/forced-maps/ring.forced.reduction.yaml)
  of 1 and p in the prime field. Hints separate the two
  demands, then call for one integer cross product. Return to the half
  and decide which failure can be repaired by rewriting the fraction.
  This variation on the first calculation gives no independent
  evidence of mastery. A different valid proof can be compared manually.

The four `x.ring.forced` tasks have suffixes `half`, `classes`, `fractions`
and `prime`. Each has its own `.solution`. Keep the page open to retain
the editable text. There is no marking, history service or readiness
claim. Native disclosures work offline without scripts. Browser Find may
expose a closed answer then. The shared script keeps folded answers out
of Find when enabled.

## What was taken from the book?

Steven Roman, *Ring Theory*, volume III, 2.0.0. The private copy matched
all four edition fingerprints. Positions are physical PDF page / printed
page, with y in points from the top of the physical page. The source
maps distinguish Roman’s statements from Archē’s questions, added
arguments and proposed correction.

| Place | Reading and boundary |
| --- | --- |
| [Maps](../sources/R.p073-076.maps.json), 73 / 63, y 316.6 and 74 / 64, y 340.9 and 464.5 | Preserve 1. The kernel is the preimage of zero. Quote Theorem 3.2, the surjective ring projection. Allow noncommutative rings, two-sided ideals and the singleton. |
| [Theorem 3.3(1)](../sources/R.p073-076.maps.json), 75 / 65, y 140.1 and 357.0 | Roman takes the whole kernel. We ask about smaller ideals, justify independence before computing the sum, product and unit, and isolate uniqueness. For the full kernel we obtain an injection with the same range. Constructing the separate equivalence to the range remains open. |
| [Kernel display](../atoms/forced-maps/ring.forced.fibre.yaml), 75 / 65, y 573.7 | The page image shows 1 in both fibre tests. The [identity on ℤ](../atoms/forced-maps/ring.forced.fibre.witness.yaml) disproves both as tests for the kernel. Substitute 0 twice. The embedding uses precisely this corrected zero fibre. The wider downstream audit remains open. |
| [Domain recap](../sources/R.p089-092.domains.json), 89 / 79, y 310.8 | Retain the explicit nonzero ring condition in chapter 1, 24 / 13, y 554.1. It is absent from the recap. The field definition occurs at y 651.1 on 24. We use Theorem 1.38 at 25 / 14, y 348.2 only for the prime-to-field direction. M037 owns these earlier pages. |
| [Representatives](../sources/R.p105-108.names.json), 107 / 97, y 389.6 and 108 / 98, y 73.9 and 339.1 | Take the field construction and its embedding as given. Use the nonzero denominator, cross product criterion and representative operations. We prove independence for the new map. The construction of the underlying field has separate obligations. |
| [Embedding](../sources/R.p109-112.maps.json), 109 / 99, y 209.3 and 553.3 through 110 / 100 | Figure 4.2 and Theorem 4.36(2) assume an inclusion. Follow the proposed division rule, both operations and the zero test. We start with an arbitrary unital map, determine when it works and prove uniqueness. Example 4.37(1) at y 222.3 on 110 identifies the rational case. The modular obstruction is original practice. |

## Other routes

The live targets, historical crosswalk and pending ledgers at `afd1b907`
had no exact ring-map proof of these results. Compare the following.

* [M037](zero-divisors.md) supplies the ring convention, the nonzero
  factors in the zero-divisor test, additive difference rules and the
  injectivity test. [M038](ring-splitting.md) supplies the two-sided ideal.
  A Mathlib `Ideal` alone would only impose left absorption.
  The existing [field convention](../atoms/wedderburn/ring.witt.field.yaml)
  agrees with the definition at Roman III PDF 24.
* [M019](forks.md) closes pairs from two arrows to form classes.
  [M048](set-quotients.md) checks a set triangle by naming classes.
  Here the given ideal fixes the identifications. The ring law checks
  are additional. Neither the coequaliser theorem nor initiality gates
  the elementary argument. Compare the separate
  [group kernel proof](../atoms/homomorphisms/grp.homs.injective-iff-trivial-kernel.proof-kernel-test.yaml)
  for the use of differences.
* [M055](../atoms/residues/ring.residues.quotient.yaml) uses commutative
  residue maps along divisibility. [M077](ring-spectrum.md) uses kernels
  of the projections from residues modulo 15 into two fixed prime fields.
  Here the source is ℤ and p is arbitrary. No primality test for ideals,
  topology or classification of ring factors is used. A map out of a
  localisation at one element would be a different demand.
* M049’s [word descent](mirror.md) tests a group relation. Preserving
  a relation is a useful comparison. It gives no ring structure on a
  class function.

## Certificate route

Read the declarations under `Arche.ForcedMaps`. Universe levels are
arbitrary for the rings and fields. Ring maps are unital. Classical
choice selects representatives only after proving independence.
The public test checks the indicated types, named dependencies and
the axiom list, permitting only `propext`, `Classical.choice` and
`Quot.sound`. These checks support a separate reading of the route.

| Argument | Named steps |
| --- | --- |
| [Clock](../atoms/forced-maps/x.ring.forced.half.solution.yaml) | `marks` and `clock` check the walk, the three values, equality in ℚ, all possible answers to each congruence and the product contradiction via `map_mul`. These are Lean computations. No separate Sage replay or least-prime claim. |
| [Descent](../atoms/forced-maps/ring.forced.descent.proof.yaml) | `lost` needs any factor. `sameClass` uses `Ideal.Quotient.eq` and subtraction. `nameClass` chooses names via `mk_surjective`. `classLaws` checks both operations and both constants. `everyClass` uses surjectivity again for uniqueness. `descent` assembles both directions. |
| [Full kernel](../atoms/forced-maps/ring.forced.image.proof.yaml) | `kernelCase` specialises descent. `eq_zero_iff_mem` and `RingHom.mem_ker` give the zero fibre. `byDifference` proves injectivity. Both range inclusions use representatives. `printedFibre` tests 1 and 0 for the actual factor of the identity on ℤ. |
| [Denominators](../atoms/forced-maps/ring.forced.denominators.proof.yaml) | `denominators` maps the inverse product. `denominatorTest` compares with zero and applies `byDifference` for the converse. That auxiliary works for a commutative source even without the domain assumption. |
| [Extension](../atoms/forced-maps/ring.forced.extension.proof.yaml) | `forced` multiplies by the denominator in K. `sameFraction` reflects cross products using the embedding and requires just the two denominator images. `names` uses the quoted `IsFractionRing.div_surjective`. `nameFraction` chooses names. `fractionLaws` uses `div_add_div`, `div_mul_div_comm`, nonvanishing of the product and the rule over 1. `everyFraction` forces every output. `extensionTest` assembles both directions. |
| [Embedding](../atoms/forced-maps/ring.forced.embedding.proof.yaml) | `embedding` rules out a vanishing denominator in `div_eq_zero_iff`, uses injectivity on the numerator and applies `byDifference` to H. No result about arbitrary field homomorphisms replaces this proof. |
| [Prime task](../atoms/forced-maps/x.ring.forced.prime.solution.yaml) | `twoQuotients` uses `Ideal.span_singleton_le_iff_mem` and the two generator calculations. `reducePrime` and [the witness](../atoms/forced-maps/ring.forced.unit.witness.yaml) `lostPrime` test the actual integer cast, unit, collision and impossibility for every prime. `goodNames` uses `sameFraction` locally and reflects the second cross product from ℚ to ℤ, giving b = ap. It checks both names of 1. Division by a zero residue is disallowed throughout, independently of Lean’s total division. |

## Reproduce

From the repository root with the [study dependencies](../study/README.md)
and the pinned Lake environment run the following. Add
`--copy "$PDF"` to any source command to check a local copy.

```sh
python3 tools/source.py ring.forced.fibre.witness
python3 tools/source.py R.p089-092.domains
python3 tools/source.py R.p105-108.names
python3 tools/source.py R.p109-112.maps
python3 tools/work.py coverage --edition R --passage R.p073-076
python3 tools/work.py coverage --edition R --passage R.p109-112
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/forced-maps.test.cjs tests/set-quotients.test.cjs
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/forced_maps.lean
```

Author checks only. All atoms remain draft. Independent mathematical,
source and assembled route readings and owner acceptance remain open.

## Relay for M039

Preserve the 12 passage blocks and 39 exercise starts on physical pages
73–118. The demonstrations attach to `M039/R.p073-076/descent/classes`
and `M039/R.p109-112/extension/denominators`. They consume no numbered
exercise. Each block below keeps its `M039/<block>/survey/source` claim
and every exercise its own `M039/R.x<chapter>.<number>/survey/source`
until a complete disposition is recorded. Recheck prompts, supplied
answers, subparts and cross-page endings independently.

| Block | Remaining work |
| --- | --- |
| R.p073-076 | Complete the homomorphism properties, products, kernel and projection proofs, explicit image equivalence and other isomorphism theorems. Trace the corrected kernel through correspondence. |
| R.p077-080 | Finish correspondence in both directions. Check quotient criteria with M077. The remainder map of Theorem 3.9 is drafted, with a Lean certificate, for two ideals: [kernel](../atoms/ring-crt/ring.crt.kernel.proof.yaml), [preimage and inverse](../atoms/ring-crt/ring.crt.preimage.proof.yaml), and [a counterexample](../atoms/ring-crt/ring.crt.false-product-any-ring.witness.yaml) to the quotient by the product in a noncommutative ring. More than two ideals, the converse and Corollary 3.12 remain. |
| R.p081-084 | Check the polynomial and interpolation applications. Retain R.x3.1–7. |
| R.p085-088 | R.x3.8–20 including quotient arithmetic, 18 for more than two ideals, the two isomorphism proofs, interpolation and the chain condition. Inspect both absorption directions in 9. |
| R.p089-092 | Audit the nonzero convention at cancellation. Check examples of primes, irreducibles and quadratic domains. |
| R.p093-096 | Divisibility, ideal containment, common multiples and examples. |
| R.p097-100 | Finish examples and hypotheses for gcd and lcm rules and Euler’s lemma. |
| R.p101-104 | Check existence and divisibility comparisons, order on common divisors and the GCD domain criterion. |
| R.p105-108 | Finish PID material. The relation on pairs is drafted, with a Lean certificate, in [its proof](../atoms/forced-maps/ring.forced.pairs.proof.yaml). Supply well-defined operations, field laws and inclusion for the fraction construction. |
| R.p109-112 | Complete the remaining fraction examples and R.x4.1–11. The restricted-name test here leaves the local ring exercise open. |
| R.p113-116 | R.x4.12–18 including the two factors, subrings, and localisation with zero divisors. Continue the answer to 18 on the next page. |
| R.p117-118 | Finish R.x4.18 and assess R.x4.19 and its answer. |

**Next claim** `M039/R.x3.6/units/two-products`, PDF 84 / 74, y 374.4.
Preserve the request for inverse compatibility. Check both products
in a possibly noncommutative target and compare the supplied argument.
Independently, `M039/R.x4.11/local/outside-prime`, PDF 112 / 102,
y 378.7, should explain the local ring and its ideal using the exact
permitted denominators. Coordinate with M077 before the general
localisation argument R.x4.18. Keep these tasks with #202 until further
assignment, checking live claims and the integration tip before writing.
