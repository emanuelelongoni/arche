import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

open Complex

namespace Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces1.Lattice

noncomputable section

def square := UpperHalfPlane.I.periodPair

theorem rotate (z : ℂ) (_hz : z ∉ square.lattice) :
    square.weierstrassP (I*z) = -square.weierstrassP z := by
  let i : ℂˣ := Units.mk0 I I_ne_zero
  have h : (i • square).lattice = square.lattice :=
    UpperHalfPlane.lattice_I_smul_periodPair_I
  have he := square.weierstrassP_smul i z
  rw [PeriodPair.weierstrassP_eq_of_lattice_eq h] at he
  change square.weierstrassP (I*z) = square.weierstrassP z / I^2 at he
  simpa [pow_two, Complex.I_mul_I, div_neg] using he

end

end Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces1.Lattice
