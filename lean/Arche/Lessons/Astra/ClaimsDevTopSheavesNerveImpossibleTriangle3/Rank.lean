import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle3.Rank

open Module

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem rank_nullity [Module.Finite ℤ A] (f : A →ₗ[ℤ] B) :
    finrank ℤ (LinearMap.range f) + finrank ℤ (LinearMap.ker f) = finrank ℤ A := by
  rw [← f.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank]

/-- Saturation rules out torsion in the quotient, so finite generation over ℤ
gives a basis with the predicted number of elements. -/
theorem quotient [Module.Finite ℤ B] (f : A →ₗ[ℤ] B)
    (sat : ∀ n : ℤ, n ≠ 0 → ∀ b : B, n • b ∈ LinearMap.range f → b ∈ LinearMap.range f) :
    Nonempty ((B ⧸ LinearMap.range f) ≃ₗ[ℤ]
      (Fin (finrank ℤ B - finrank ℤ (LinearMap.range f)) → ℤ)) := by
  have : Module.IsTorsionFree ℤ (B ⧸ LinearMap.range f) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro n x hx
    refine or_iff_not_imp_left.mpr fun hn => ?_
    obtain ⟨b, rfl⟩ := (LinearMap.range f).mkQ_surjective x
    rw [← map_smul] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (sat n hn b ((Submodule.Quotient.mk_eq_zero _).mp hx))
  rw [← (LinearMap.range f).finrank_quotient_add_finrank, Nat.add_sub_cancel]
  exact ⟨(Module.finBasis ℤ (B ⧸ LinearMap.range f)).equivFun⟩

end Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle3.Rank
