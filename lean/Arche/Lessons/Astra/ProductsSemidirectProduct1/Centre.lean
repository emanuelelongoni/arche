import Mathlib.GroupTheory.SemidirectProduct

namespace Arche.Lessons.Astra.ProductsSemidirectProduct1.Centre

open SemidirectProduct Subgroup

variable {N H : Type*} [Group N] [Group H]

theorem certificate (φ : H →* MulAut N) (x : N ⋊[φ] H) :
    (x ∈ center (N ⋊[φ] H) ↔ x.right ∈ center H ∧
      (∀ k, φ k x.left = x.left) ∧
      ∀ m, φ x.right m = x.left⁻¹ * m * x.left) ∧
    ((∀ a b : N, a * b = b * a) →
      ((∀ m, φ x.right m = x.left⁻¹ * m * x.left) ↔ φ x.right = 1)) := by
  have leftTest (m : N) : Commute (inl m) x ↔
      φ x.right m = x.left⁻¹ * m * x.left := by
    rw [Commute, SemiconjBy, SemidirectProduct.ext_iff]
    simp only [mul_left, mul_right, left_inl, right_inl, map_one,
      MulAut.one_apply, one_mul, mul_one, and_true]
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm]
  have rightTest (k : H) : Commute (inr k) x ↔
      φ k x.left = x.left ∧ k * x.right = x.right * k := by
    rw [Commute, SemiconjBy, SemidirectProduct.ext_iff]
    simp
  refine ⟨⟨fun h => ?_, ?_⟩, fun comm => ?_⟩
  · have r (k : H) := (rightTest k).mp (mem_center_iff.mp h _)
    exact ⟨mem_center_iff.mpr fun k => (r k).2, fun k => (r k).1,
      fun m => (leftTest m).mp (mem_center_iff.mp h _)⟩
  · rintro ⟨hc, fixed, act⟩
    apply mem_center_iff.mpr
    intro y
    have l := (leftTest y.left).mpr (act _)
    have r := (rightTest y.right).mpr ⟨fixed _, mem_center_iff.mp hc _⟩
    rw [← inl_left_mul_inr_right y]
    exact (l.mul_left r).eq
  · have trivial (m : N) : x.left⁻¹ * m * x.left = m := by
      rw [comm _ m, mul_assoc, inv_mul_cancel, mul_one]
    simp only [trivial]
    exact ⟨fun h => MulEquiv.ext h, fun h m => by rw [h]; rfl⟩

end Arche.Lessons.Astra.ProductsSemidirectProduct1.Centre
