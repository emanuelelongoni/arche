# Integer divisibility

The R index maps #418 to PDF 30 and 199–200. The quotient and complementary factors require nonzero denominators. The list argument keeps the strict remainder bound and treats the empty list as an all-zero list. The parameter formula extends the example on PDF 200 by eliminating the original coefficients.

Run `lake env lean Arche/Lessons/Rings/IntegerDivisibility.lean` inside lean. The declarations on the new proof and witness atoms state their scope. The existing three-integer witness retains its original declaration in CoprimeLists.lean.

The positive-factor test on PDF 30 uses the list criterion for two entries directly. The argument avoids assuming unique factorisation in the integers. The example `ring.divisibility.six-fifteen` illustrates the restriction on the complementary factor there, with `examplePair` checking both the successful and excluded cases.
