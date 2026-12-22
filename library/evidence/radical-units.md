# The unit test and mutual divisors

Original statement and argument drafts for the eight units on radicals and strong association in the R chapter 2 index. The Lean source is RadicalUnits.lean in Arche/Lessons/Rings. The namespace is Arche.RadicalUnits.

- mem_radical unfolds the intersection. unitTest uses the maximal ideal theorem for nonunits and the decomposition of the identity obtained by adjoining a missing element.
- nilUnits uses primality of each maximal ideal and the test. strictExample tests the variable of rational power series by constant coefficients and excludes nilpotence by reading coefficient n of the nth power of the variable.
- liftUnit corrects a lifted inverse by the unit test with multiplier −1. liftProof applies the test in both rings. corresponding instead sends each maximal ideal through the surjection and uses its preimage.
- mutualDivisors uses the unit and its inverse. domainStrong treats the zero pair separately and then cancels. factorUnit extracts a factor after the test with multiplier 1. multiplier includes the resulting relation. strongOfDivisors distinguishes a vanishing defect from a nonzero zero divisor.
- failure uses the trivial square-zero extension of the integers by the additive residues modulo five. Opposite scalar multiplication here is ordinary integer multiplication on residues. Two explicit products establish divisibility, and a unit would have to project to an integer unit.

The inherited prime element proof retains its existing certificate. The revision distinguishes the use of properness from the later cancellation and links the domain argument.
