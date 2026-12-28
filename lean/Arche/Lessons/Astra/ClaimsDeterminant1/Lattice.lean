import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDeterminant1.Lattice

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The columns are the allowed steps. A dot's kind is its class modulo
the image of the integer matrix. -/
theorem certificate (A : Matrix ι ι ℤ) (ha : A.det ≠ 0) :
    (∀ x y : ι → ℤ,
      (Submodule.Quotient.mk x : (ι → ℤ) ⧸ LinearMap.range A.mulVecLin) =
        Submodule.Quotient.mk y ↔
        ∃ c : ι → ℤ, ∑ j, c j • A.col j = x - y) ∧
    Nat.card ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) = A.det.natAbs := by
  constructor
  · intro x y
    rw [Submodule.Quotient.eq]
    have e (c : ι → ℤ) : A.mulVecLin c = ∑ j, c j • A.col j := by
      funext i
      simp [mulVec, dotProduct, Finset.sum_apply, col, mul_comm]
    simp only [LinearMap.mem_range, e]
  · have inj : Function.Injective A.mulVecLin := mulVec_injective_of_det_ne_zero ha
    rw [← Matrix.det_mulVecLin A]
    exact (Submodule.natAbs_det_equiv (LinearMap.range A.mulVecLin)
      (LinearEquiv.ofInjective A.mulVecLin inj)).symm

end Arche.Lessons.Astra.ClaimsDeterminant1.Lattice
