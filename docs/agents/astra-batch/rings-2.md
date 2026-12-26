# Rings, second lane (issue 1597): hints for the Astra batch

The readings below are on pull request 1695 into `claude/inquiry-uniform-fibres`, not merged, written by Opus 5.6. Nobody else has read them. Open claims are in `library/developments/<id>/mathematics.yaml`, open drills in `library/drills/<id>.yaml`.

## dev.ring.factoring.one-edge.a-tilted-line

Look first at:

- The boxes state the atoms ring.factoring.weights and one-edge only for the exponent of a prime in the rational numbers.
- Publication years of Eisenstein (1850) and Schönemann (1846) come from memory.
- The solution of x.ring.factoring.exponential has a formula that is cut on a phone (an atom, not changed here).

Hints for the proofs:

- Claim m1: Certificates of ring.factoring.one-edge exist in lean/Arche/Lessons/Next/N1Factoring; specialise the valuation to p = 2.
- Claim m2: Case m = 1 of one-edge, or Mathlib's Polynomial.irreducible_of_eisenstein_criterion with Gauss's lemma.
- Claim m3: ring.factoring.weights with padicValRat.
- Claim m4: Step 2 and 3 of ring.factoring.one-edge.proof give n | mk.
- Claim m5: X^6+4: m4 with p = 2 leaves degrees 0, 3, 6; a real cubic has a root.
- Claim m6: Polynomial.cyclotomic_prime, cyclotomic.irreducible; taylor equivalence for the shift.
- Claim m7: Part (c) of ring.factoring.one-edge.

Once certified, two questions for `library/placement/rings.yaml`, polynomials/slopes: proved-by-two, degrees-left.

## dev.ring.circle.ideals.three-points

Look first at:

- The atom ring.circle.ideals is adapted in two boxes on the same page.
- Zeros of functions in T are complex numbers u other than 0, angles stand for points of the circle.

Hints for the proofs:

- All claims: Certificates of ring.circle.ideals, ring.circle.zeros and ring.circle.primes exist in lean/Arche/Lessons/Next/N1Circle; lean/Arche/Drills/Items/OddNumber.lean has the lists of zeros of f and g.
- Claim m6: sin^2 + (1 - cos)^2 = 2(1 - cos). For the derivative write z = x sin + y (1 - cos).

Once certified, two questions for `library/placement/rings.yaml`, unique-factorisation/what-stands-for-missing-divisor: ideal-of-two, single-generator.

## dev.ring.euclid.nineteen-principal.double-the-quotient

Look first at:

- Both boxes add or drop the condition s(a) <= s(ab); compare them with the atoms ring.euclid.norm and ring.euclid.almost.
- The claim that 0.39^2 < 3/19 and the bound 0.48.

Hints for the proofs:

- All claims: Certificates of ring.euclid.nineteen, nineteen-obstruction, nineteen-principal and almost-iff-principal exist; reuse the ring defined there.
- Claim m3: Take a nonunit of smallest value; it divides 2, 1 or 3 and one of theta, theta - 1, theta + 1; compare norms 4, 9 with 5, 5, 7.
- Claim m6: In a principal ideal domain irreducible is prime; p divides neither factor since its multiples have both coordinates divisible by p.

Once certified, two questions for `library/placement/rings.yaml`, unique-factorisation/how-division-with-remainder-make: which-condition-is-enough, true-about-the-ring.

## dev.ring.roots.resultant.nobody-finds-them

Look first at:

- The resultant is the determinant for bases in falling order; compare the displayed matrix.
- The sentence that nobody can tell the roots apart: only for equations with coefficients in K.

Hints for the proofs:

- All claims: Certificates of ring.roots.resultant and ring.factoring.meeting-primes exist.
- Claim m3: EuclideanDomain/IsCoprime over K; minimal polynomial of a common root.
- Claim m4: Matrix.det by decide or norm_num; the combination is a ring identity.
- Claim m6: Reduce X^2 to 2; then A = B a, and the norm of A - B X modulo X^2 - 2.

Once certified, two questions for `library/placement/rings.yaml`, polynomials/when-two-polynomials-share-root: in-a-larger-field, how-many-common-roots.

## dev.ring.multiple.remove.nobody-looked

Look first at:

- The box ring.multiple.remove assumes f not 0; compare it with the atom.
- The claim that no equally fast method is known for squares dividing whole numbers is from memory.

Hints for the proofs:

- All claims: Certificates of ring.multiple.remove, coprime, double and ring.factoring.zero-derivative exist.
- Claim m2: Multiplicity with Polynomial.derivative_mul; degree of the derivative in characteristic 0.
- Claim m4: Finite fields are perfect: Polynomial.expand and frobenius surjective.
- Claim m6: Irreducible.separable for perfect fields; for X^2 - t compare degrees in t.
- Claim m7: Intermediate value theorem and Real.cos_three_mul.

Once certified, two questions for `library/placement/rings.yaml`, polynomials/how-repeated-factors-removed: what-remains, what-disappears.

## dev.ring.factoring.x-itself.two-sheets

Look first at:

- Irreducible means here: not a product of two nonunits; X itself is no unit because 1 is not 0.

Hints for the proofs:

- All claims: Certificates of ring.factoring.x-itself and ring.poly.involution exist.
- Claim m2: Compare coefficients 0 and 1; if ab' = 1 then b = 0, so X divides g.
- Claim m5: ZMod.chineseRemainder and coprimality of e and e - 1.
- Claim m6: Idempotents of C(S) are indicator functions of clopen sets; isPreconnected_iff_ordConnected for subsets of the reals.

Once certified, two questions for `library/placement/rings.yaml`, polynomials/x-itself: x-irreducible-modulo, statements-modulo-four.

## dev.ring.gcd.prime-criterion.worst-exception

Look first at:

- The converse half of Kaplansky's criterion is shown in the text with units allowed in S.
- In the figure the product ss' lies in both larger ideals and not in M.

Hints for the proofs:

- All claims: Mathlib: IsPrincipalIdealRing.of_prime, Ideal.exists_le_prime_disjoint, UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime; nilpotent_iff_mem_prime.

Once certified, two questions for `library/placement/rings.yaml`, unique-factorisation/enough-to-look-at-prime-ideals: survives-union, prime-elements-in-primes.

## dev.ring.poly.grid.put-in-numbers

Look first at:

- That no fast method without chance is known (polynomial identity testing) is from memory.

Hints for the proofs:

- All claims: Mathlib: MvPolynomial.schwartz_zippel_totalDegree, MvPolynomial.funext, funext_set. Certificates of the atoms exist.
- Claim m5: Map both polynomials with MvPolynomial.funext over Z, then eval₂.
- Claim m6: Coefficient of the monomial prod x_(i,pi(i)) in Matrix.det_apply is the sign of pi.

Once certified, two questions for `library/placement/rings.yaml`, polynomials/which-values-determine-polynomial: enough-zeros, what-the-test-shows.

## dev.ring.circle.cut.one-point-removed

Look first at:

- The text proves (a) to (b), links (b) to (c), and quotes that a denominator without zero on the circle does not help.
- The bound 0.538 and the bound 0.38 for |y|.

Hints for the proofs:

- All claims: Certificates of ring.circle.cut and ring.factors.five-half exist; reuse the lists of zeros of dev.ring.circle.ideals.three-points.
- Claim m2: IsLocalization.map_comap and Ideal.eq_top_of_isUnit_mem.
- Claim m5: Smallest norm in I; the covering statement is nlinarith after rounding both coordinates.

Once certified, two questions for `library/placement/rings.yaml`, unique-factorisation/what-denominators-repair: helpful-denominators, split-with-the-half.

## dev.ring.factors.carlitz.black-beads

Look first at:

- Quoted without proof on the page: ideals in the rings named factor uniquely, the classes form a group, every class of the numbers a + b sqrt(-14) contains a prime ideal, the class numbers 2 for sqrt(-5) and 4 for sqrt(-14).
- The count of factorisations when a zero is multiple.

Hints for the proofs:

- All claims: Certificates of ring.circle.lengths and ring.factors.carlitz exist.
- Claim m4: 3 = P P', norm 3 and 9 are no norms of elements outside Z; 5 + 2w has norm 81 and is not divisible by 3.
- Claim m5: Pigeonhole on partial sums; then count prime ideals.

Once certified, two questions for `library/placement/rings.yaml`, unique-factorisation/how-many-factors: is-it-irreducible, what-norms-say.

## dev.ring.circle.sphere.one-minus-height

Look first at:

- That degrees add on the sphere is only sketched; the full proof is in ring.circle.sphere.proof.
- The box ring.factors.nagata states the atom for the powers of one prime element.

Hints for the proofs:

- All claims: Certificates of ring.factors.nagata and ring.circle.sphere exist.
- Claim m6: Same degree argument as for the sphere, with x^2 + y^2 - z^2 irreducible over the reals.

Once certified, two questions for `library/placement/rings.yaml`, unique-factorisation/circle-and-sphere: use-the-theorem, more-coefficients.

## dev.ring.factoring.capelli.minus-four

Look first at:

- The induction is given in words; the conditions pass to the larger field also for primes r other than q.
- The footnote with (-4)^q for odd q.

Hints for the proofs:

- All claims: Certificates of ring.factoring.capelli exist; Mathlib has X_pow_sub_C_irreducible_iff_of_prime_pow and related lemmas for odd exponents, and Algebra.norm.
- Claim m7: Eisenstein at 2, then linear independence of powers below the degree of the minimal polynomial.

Once certified, two questions for `library/placement/rings.yaml`, polynomials/power-minus-number: factors-over-q, root-is-a-square.

## dev.ring.factoring.count.five-equations

Look first at:

- The degrees in the theorem on X^n - 1 are quoted from the atom, only the number is proved on the page.
- The numbers of candidates for degree 50 is an estimate.

Hints for the proofs:

- All claims: Certificates of ring.factoring.count and ring.factoring.roots-of-unity exist.
- Claim m1: decide over ZMod 2, or no divisor of degree 1 and 2.
- Claim m6: decide for the permutation of ZMod 51; then ring.factoring.roots-of-unity.

Once certified, two questions for `library/placement/rings.yaml`, polynomials/count-without-finding: factors-from-solutions, count-the-cycles.

## Claims in the assignments

- `library/inquiries/unique-factorisation.yaml`, search-for-two: for w^2 = -n the ring Z[w] has unique factorisation only for n = 1 and n = 2 (n >= 1). Hint: 2 is irreducible and not prime for n >= 3; it divides w^2 or (1+w)(1-w).
- `library/inquiries/polynomials.yaml`, your-own-method: of X^4+X+1, X^5-5X+5, X^4-10X^2+1, X^6+4X^3+8, X^8+X^4+1 the first three are irreducible over Q and the last two factor.
- `library/inquiries/polynomials.yaml`, how-many-stay-whole: 2, 1, 2, 3, 6, 9 irreducible polynomials over F_2 of degree 1 to 6, and 3, 3, 8, 18 monic ones over F_3 of degree 1 to 4 (counted by a program).

## Merged with certificates

The prose of the seventeen merged readings of this lane (pull requests 1603, 1608, 1613, 1628, 1642, 1668) was read by Opus 5.6 subagents only, and the last corrections by nobody. `dev.ring.factoring.degree-patterns.two-witnesses` says without certificate that no single prime shows that X^4 + 8X + 12 is irreducible over Q (its discriminant is 576^2).
