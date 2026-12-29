import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Fit

def loss (m q : ℝ) := (q-1)^2 + (m+q-3)^2 + (2*m+q-4)^2

theorem certificate (m q : ℝ) :
    loss (3/2) (7/6) = 1/6 ∧ 1/6 ≤ loss m q ∧
    ((∀ u v, loss m q ≤ loss u v) ↔ m = 3/2 ∧ q = 7/6) := by
  have split (a b : ℝ) :
      loss a b = 1/6 + 2 * (a-3/2)^2 + 3 * (a+b-8/3)^2 := by unfold loss; ring
  have ge (a b : ℝ) : 1/6 ≤ loss a b := by
    rw [split]
    nlinarith [sq_nonneg (a-3/2), sq_nonneg (a+b-8/3)]
  have he : loss (3/2) (7/6) = 1/6 := by norm_num [loss]
  refine ⟨he, ge _ _, ?_⟩
  constructor
  · intro h
    have e := (h (3/2) (7/6)).trans he.le
    rw [split] at e
    have hm : (m-3/2)^2 = 0 := by
      nlinarith [sq_nonneg (m-3/2), sq_nonneg (m+q-8/3)]
    have hq : (m+q-8/3)^2 = 0 := by
      nlinarith [sq_nonneg (m+q-8/3)]
    rw [sq_eq_zero_iff, sub_eq_zero] at hm hq
    exact ⟨hm, by linarith⟩
  · rintro ⟨rfl,rfl⟩ u v
    exact he.le.trans (ge u v)

end Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Fit
