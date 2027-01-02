import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay1.Jump

/-- The extension by zero jumps at the origin, independently of the values
chosen for the weight and the product on [1, ∞). -/
theorem certificate (χ f : ℝ → ℝ)
    (hχ : ∀ x, 0 < x → x < 1 → χ x = x)
    (_hχ₀ : ∀ x, x ≤ 0 → χ x = 0)
    (hf : ∀ x, 0 < x → x < 1 → f x = χ x / x)
    (hf₀ : ∀ x, x ≤ 0 → f x = 0) : ¬ ContinuousAt f 0 := by
  intro hc
  obtain ⟨δ, hδ, close⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  obtain ⟨x, hx, hsmall⟩ := exists_between (lt_min zero_lt_one hδ)
  obtain ⟨hx1, hxδ⟩ := lt_min_iff.mp hsmall
  have he : f x = 1 := by rw [hf x hx hx1, hχ x hx hx1, div_self hx.ne']
  have h := close (x := x) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hx])
  norm_num [he, hf₀ 0 le_rfl, Real.dist_eq] at h

end Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay1.Jump
