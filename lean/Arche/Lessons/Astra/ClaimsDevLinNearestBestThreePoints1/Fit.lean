import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNearestBestThreePoints1.Fit

def loss (x a b c d : ℝ) := (a - c - d*x)^2 + (b - c - d*x)^2

/-- All optimal fits attain the same residual. The sum of squares of the
coefficients has a unique minimizer on this affine line. -/
theorem certificate (x a b : ℝ) :
    let m := (a+b)/2
    let u := m/(1+x^2)
    let v := m*x/(1+x^2)
    (∀ c d : ℝ, (∀ s t, loss x a b c d ≤ loss x a b s t) ↔ c + d*x = m) ∧
    IsLeast {y | ∃ c d, loss x a b c d = y} ((a-b)^2/2) ∧
    u + v*x = m ∧
    ∀ c d : ℝ, c + d*x = m →
      u^2 + v^2 ≤ c^2 + d^2 ∧ (u^2 + v^2 = c^2 + d^2 ↔ c = u ∧ d = v) := by
  intro m u v
  have splitLoss (c d : ℝ) :
      loss x a b c d = (a-b)^2/2 + 2*(c + d*x - m)^2 := by
    unfold loss m
    ring
  have base : loss x a b m 0 = (a-b)^2/2 := by simp [splitLoss]
  have bound (c d : ℝ) : (a-b)^2/2 ≤ loss x a b c d := by
    rw [splitLoss]
    exact le_add_of_nonneg_right (by positivity)
  have den : 1 + x^2 ≠ 0 := by positivity
  have fit : u + v*x = m := by unfold u v; field_simp
  refine ⟨fun c d => ⟨?_, ?_⟩, ⟨⟨m, 0, base⟩, ?_⟩, fit, ?_⟩
  · intro h
    specialize h m 0
    rw [base, splitLoss] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (c+d*x-m)]))
  · intro h s t
    rw [splitLoss, h, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact bound s t
  · rintro _ ⟨c, d, rfl⟩
    exact bound c d
  · intro c d h
    have orth : v = u*x := by unfold u v; ring
    have eq : c^2 + d^2 = u^2 + v^2 + ((c-u)^2 + (d-v)^2) := by
      linear_combination 2*u*h - 2*u*fit + 2*(d-v)*orth
    constructor
    · rw [eq]
      exact le_add_of_nonneg_right (by positivity)
    · constructor
      · intro same
        have both : (c-u)^2 + (d-v)^2 = 0 := by linarith
        exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (d-v)])),
          sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (c-u)]))⟩
      · rintro ⟨rfl, rfl⟩
        rfl

end Arche.Lessons.Astra.ClaimsDevLinNearestBestThreePoints1.Fit
