# Local rings

Original work for #432, edition R, PDF pages 56–57 and 66–67. Run from the Lean project.

    lake env lean Arche/Lessons/Rings/LocalCriteria.lean

The namespace Arche.LocalCriteria defines locality by existence and uniqueness of a maximal ideal. The nonunit ideal is represented by membership equivalence at every element. Ideal.exists_le_maximal extends a proper ideal. The enlargement by a principal ideal uses Ideal.isMaximal_iff followed by Ideal.mem_span_singleton_sup to decompose the identity.

The field and prime-power examples use the field unit test and the general ZMod.isUnit_iff_coprime criterion, followed by reduction to the prime divisor. The germ ring is the subring of real germs represented by functions continuous on a neighbourhood of zero. The inverse is continuous there after shrinking by eventual nonvanishing. The rational subring uses arbitrary odd-denominator representations. The power-series construction uses PowerSeries.coeff_invOfUnit. Splitting the coefficient convolution into its first term and the remaining sum proves the inverse equation.
