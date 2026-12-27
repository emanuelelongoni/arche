import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopBaseConstructCountableLists1.Balls
open Metric

/-- Realize the Euclidean plane as the complex numbers. -/
lemma outward (x a : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ a = x + dist x a • u := by
  by_cases h : a = x
  · exact ⟨1, by simp, by simp [h]⟩
  have hn : ‖a-x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  refine ⟨‖a-x‖⁻¹ • (a-x), ?_, ?_⟩
  · rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  · rw [dist_comm, dist_eq_norm, smul_inv_smul₀ hn]
    abel

lemma necessary (x a : ℂ) (r e : ℝ) (hr : 0 < r) (h : ball a r ⊆ ball x e) :
    dist x a + r ≤ e := by
  have t : dist x a < e := by rw [dist_comm]; exact mem_ball.mp (h (mem_ball_self hr))
  obtain ⟨u,hu,ha⟩ := outward x a
  by_contra! bad
  have m : x + e • u ∈ ball a r := by
    rw [mem_ball, dist_eq_norm, show x + e • u - a = (e - dist x a) • u by
      rw [sub_smul]; conv_lhs => rhs; rw [ha]
      abel]
    rw [norm_smul_of_nonneg (by linarith), hu, mul_one]
    linarith
  have b := mem_ball.mp (h m)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg (by linarith [dist_nonneg (x := x) (y := a)]), hu, mul_one] at b
  exact lt_irrefl _ b

theorem certificate :
    (∀ {X : Type*} [MetricSpace X] (x a : X) (t r e : ℝ), dist x a = t → 0 < r → 0 < e →
      (t < r → x ∈ ball a r) ∧ (t + r ≤ e → ball a r ⊆ ball x e) ∧
      (t < r → 2*r ≤ e → x ∈ ball a r ∧ ball a r ⊆ ball x e)) ∧
    (∀ (x a : ℂ) (t r e : ℝ), dist x a = t → 0 < r → 0 < e →
      (ball a r ⊆ ball x e → t + r ≤ e) ∧ (ball a e ⊆ ball x e → a = x)) := by
  constructor
  · intro X _ x a t r e ht _ _
    have sub : t + r ≤ e → ball a r ⊆ ball x e := by
      intro h
      exact ball_subset_ball' (by rw [dist_comm, ht, add_comm]; exact h)
    exact ⟨fun h => mem_ball.mpr (ht ▸ h), sub,
      fun h h' => ⟨mem_ball.mpr (ht ▸ h), sub (by linarith)⟩⟩
  · intro x a t r e ht hr he
    subst t
    refine ⟨necessary x a r e hr, fun h => ?_⟩
    exact (dist_eq_zero.mp (le_antisymm (by linarith [necessary x a e e he h] : dist x a ≤ 0) dist_nonneg)).symm
end Arche.Lessons.Astra.ClaimsDevTopBaseConstructCountableLists1.Balls
