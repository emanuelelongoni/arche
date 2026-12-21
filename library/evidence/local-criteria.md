# Local rings

Original work for #432, edition R, PDF pages 56–57 and 66–67. Run from the Lean project.

    lake env lean Arche/Lessons/Rings/LocalCriteria.lean

The namespace Arche.LocalCriteria defines locality by existence and uniqueness of a maximal ideal. The nonunit ideal is represented by membership equivalence at every element. The maximal extension and decomposition steps use Ideal.exists_le_maximal and Ideal.IsMaximal.exists_inv. The latter constructs an equation with a member of the ideal and a multiple of the outside element.

The field and prime-power examples use the field unit test and ZMod.isUnit_natCast_iff_not_dvd_pow. The germ ring is the subring of real germs represented by functions continuous on a neighbourhood of zero. The inverse is continuous there after shrinking by eventual nonvanishing. The rational subring uses arbitrary odd-denominator representations. The power-series inverse uses PowerSeries.coeff_invOfUnit and PowerSeries.mul_invOfUnit.
