# Polynomial congruences and interpolation

Original drafts for the six Roman chapter 3 units in the interpolation ticket. The certificates in lean/Arche/Lessons/Rings/Interpolation.lean use namespace Arche.Interpolation.

- polynomialCRT constructs each selector by a Bézout identity for the complementary product. It checks divisibility of the weighted sum minus each desired remainder, then uses coprimality to combine divisibilities for differences. The companion shift gives the converse. Even a zero modulus uses the divisibility convention.
- value uses the linear factor theorem on the polynomial minus the prescribed value.
- interpolate reduces a simultaneous solution modulo the node product, then compares the degree of a difference with the degree required of a nonzero multiple. With positive n the natural degree bound includes zero. The companion minimal records the lower bound on all other solutions.
- lagrange checks every denominator, both basis evaluation cases, the degree bound and the weighted sum at every node. Uniqueness follows from interpolate.
- firstExample and exercise compute the three denominator products, verify the expanded polynomial identity for the weighted sum, and evaluate the result at all three points over the reals. The second calculation clears denominators before expanding.
- exerciseClass uses the three linear factors to describe every solution and excludes a second solution of degree at most two by the degree of the product.
