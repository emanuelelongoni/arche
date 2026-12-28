import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne1.Scale

open Real

theorem certificate :
    (∀ f : ℝ → ℝ → ℝ → ℝ,
      (∀ d v ρ : ℝ, 0 < d → 0 < v → 0 < ρ → 0 < f d v ρ) →
      (∀ d v ρ l t m : ℝ, 0 < d → 0 < v → 0 < ρ → 0 < l → 0 < t → 0 < m →
        f (l*d) (l*t⁻¹*v) (m*l⁻¹^3*ρ) = m*l*t⁻¹^2*f d v ρ) →
      0 < f 1 1 1 ∧ ∀ d v ρ : ℝ, 0 < d → 0 < v → 0 < ρ → f d v ρ = f 1 1 1 * ρ*d^2*v^2) ∧
    ∀ k m g : ℝ, 0 < k → 0 < m → 0 < g →
      (∀ v : ℝ, (0 < v ∧ k*v^2 = m*g) ↔ v = √(m*g/k)) ∧
      √(4*m*g/k) = 2*√(m*g/k) := by
  constructor
  · intro f pos scale
    refine ⟨pos _ _ _ one_pos one_pos one_pos, fun d v ρ hd hv hρ => ?_⟩
    have e := scale 1 1 1 d (d/v) (ρ*d^3) one_pos one_pos one_pos hd (by positivity) (by positivity)
    rw [mul_one,show d*(d/v)⁻¹*1 = v by field_simp,
      show ρ*d^3*d⁻¹^3*1 = ρ by field_simp] at e
    rw [e]
    field_simp
  · intro k m g hk hm hg
    constructor
    · intro v
      constructor
      · rintro ⟨hv,he⟩
        rw [← he,mul_div_cancel_left₀ _ hk.ne',sqrt_sq hv.le]
      · rintro rfl
        exact ⟨by positivity,by rw [sq_sqrt (by positivity),mul_div_cancel₀ _ hk.ne']⟩
    · rw [show 4*m*g/k = 2^2*(m*g/k) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]

end Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne1.Scale
