# Factorisation and algebraic closure

These original arguments supply the remark following (5.5) on physical PDF page 122 and the comparison of the descriptions on pages 151 and 167–168 of Roman, Ring Theory (2022). Neither argument is printed there.

- The pair starting at ring.factors.rational-gcd uses the substitutions already defined in RationalExponents.lean. A polynomial Bézout identity in a single variable still tests divisors that introduce new exponents.
- The pair starting at ring.splitting.all-polynomials uses the least splitting intermediate field in SplittingFamilies.lean. The reverse implication uses the standard subfield and transitivity facts on algebraic elements.
