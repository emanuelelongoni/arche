import Arche.Lessons.CertFour.LinEuclidean.Shared

namespace Arche.Lessons.CertFour.LinEuclidean.RightAngle
open Shared

/-- The squared distance is a dot product; expand it by bilinearity and symmetry. -/
theorem expand (x y : Plane) : dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y := by
  have h : dist x y ^ 2 = inner ℝ (x - y) (x - y) := by
    rw [dist_eq_norm, real_inner_self_eq_norm_sq]
  rw [h, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm x y,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

theorem perp_iff {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    inner ℝ a b = 0 ↔ dist a b = √2 := by
  have h := expand a b
  rw [ha, hb] at h
  have h2 : dist a b = √2 ↔ dist a b ^ 2 = 2 := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) dist_nonneg, eq_comm]
  rw [h2, h]
  constructor <;> intro h <;> linarith

/-- Isometries fixing `0` keep lengths. -/
theorem norm_image {s : Plane → Plane} (hs : s ∈ O2) (a : Plane) : ‖s a‖ = ‖a‖ := by
  have := hs.1 a 0
  rwa [hs.2, dist_zero_right, dist_zero_right] at this

/-- grp.linear.right-angle-by-distance.proof-expand-the-squared-distance -/
theorem rightAngle :
    (∀ x y : Plane, dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y) ∧
    (∀ a b : Plane, ‖a‖ = 1 → ‖b‖ = 1 → (inner ℝ a b = 0 ↔ dist a b = √2)) ∧
    (∀ s ∈ O2, ∀ a b : Plane, ‖a‖ = 1 → ‖b‖ = 1 → inner ℝ a b = 0 →
      ‖s a‖ = 1 ∧ ‖s b‖ = 1 ∧ inner ℝ (s a) (s b) = 0) := by
  refine ⟨expand, fun a b ha hb => perp_iff ha hb, fun s hs a b ha hb hab => ?_⟩
  have h1 : ‖s a‖ = 1 := (norm_image hs a).trans ha
  have h2 : ‖s b‖ = 1 := (norm_image hs b).trans hb
  refine ⟨h1, h2, (perp_iff h1 h2).2 ?_⟩
  rw [hs.1 a b]
  exact (perp_iff ha hb).1 hab

end Arche.Lessons.CertFour.LinEuclidean.RightAngle
