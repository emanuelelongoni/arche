# Polynomial gcds and coefficient fields

The generator of the pair ideal gives a Bézout identity. Over a larger field the same equation shows that every new common divisor divides the original monic gcd. This is the reason coefficient extension does not alter the gcd.

MonicGCD handles the generator, its normalisation, the zero convention and the two divisibilities under a field map. CommonPolynomial treats the smallest field, positive-degree factors and the bounded relation. CoefficientDescent removes leading terms one at a time, covers both exercises including their zero-input failures, and compares real with complex factors.

The polynomial principal ideal theorem is an input. The real quadratic calculation uses the degree-two root criterion. The existing roots-of-unity proof and its Lean declaration are unchanged.

The worked example in ring.poly.successive uses a rational quartic and cubic. MonicGCD.successive checks each division, the two nonzero remainder bounds, the substitution for both multipliers and the monic gcd. MonicGCD.canonical starts from the generator of the pair ideal and identifies its normalisation with the library gcd only after proving the universal property.
