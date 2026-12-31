import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn1.Rational
open MeasureTheory Set Real Filter Topology
noncomputable section

open TensorProduct
open scoped nonZeroDivisors

theorem torsion {M : Type*} [AddCommGroup M] (m : M) :
    (1:ℚ) ⊗ₜ[ℤ] m = 0 ↔ ∃ k : ℤ, k ≠ 0 ∧ k • m = 0 := by
  rw [show (1:ℚ) ⊗ₜ[ℤ] m = TensorProduct.mk ℤ ℚ M 1 m from rfl,
    IsLocalizedModule.eq_zero_iff ℤ⁰]
  simp [Submonoid.smul_def, Subtype.exists, mem_nonZeroDivisors_iff_ne_zero]

theorem certificate :
    (∃ e : ℚ ⊗[ℤ] ℚ ≃ₗ[ℚ] ℚ, ∀ q x : ℚ, e (q ⊗ₜ[ℤ] x) = q*x) ∧
    ∀ n : ℕ, 0 < n → ∀ z : ℚ ⊗[ℤ] ZMod n, z = 0 := by
  refine ⟨⟨IsLocalization.moduleLid ℤ⁰ ℚ ℚ, fun q x => rfl⟩, ?_⟩
  intro n hn z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [hx,hy,add_zero]
  | tmul q x =>
    have hz : (1:ℚ) ⊗ₜ[ℤ] x = 0 :=
      (torsion x).mpr ⟨n, by positivity, by simp [zsmul_eq_mul]⟩
    simpa only [smul_tmul',smul_eq_mul,mul_one,smul_zero] using congrArg (q • ·) hz

end
end Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn1.Rational
