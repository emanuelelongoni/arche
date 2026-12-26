import Arche.Lessons.Astra.LevelsAboveTreatises.LinearKept

namespace Arche.Lessons.Astra.LevelsAboveTreatises.LinearOwn

open Matrix LinearKept LinearRods
noncomputable section

theorem factors : M^3 - 9*M^2 + 20*M - 12 = (M-1)*(M-2)*(M-6) := by
  conv_lhs => rhs; rw [← mul_one (12:Table)]
  noncomm_ring

lemma scalar (n : ℕ) : (n : Table) = (n:ℝ) • (1:Table) := by
  simp [Nat.cast_smul_eq_nsmul]

theorem own : M^3 - 9*M^2 + 20*M - 12 = 0 := by
  rw [factors, show (2:Table) = (2:ℝ) • (1:Table) by simpa using scalar 2,
    show (6:Table) = (6:ℝ) • (1:Table) by simpa using scalar 6]
  apply Matrix.mulVec_injective
  funext p
  obtain ⟨a,b,c,rfl⟩ := span p
  simp only [mulVec_add, mulVec_smul, ← mulVec_mulVec, sub_mulVec, smul_mulVec,
    one_mulVec, kept.1, kept.2.1, kept.2.2, mulVec_sub, zero_mulVec]
  module

theorem inverse : M⁻¹ = (1/12:ℝ) • (M^2 - 9*M + 20) := by
  have prod : M * (M^2 - 9*M + 20) = 12 := by
    calc
      _ = M^3 - 9*M^2 + 20*M := by noncomm_ring
      _ = 12 := sub_eq_zero.mp own
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, prod, show (12:Table) = (12:ℝ) • (1:Table) by simpa using scalar 12,
    smul_smul]
  norm_num

end
end Arche.Lessons.Astra.LevelsAboveTreatises.LinearOwn
