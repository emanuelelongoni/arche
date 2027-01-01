import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevPhysObserversFreeFallBelowDecks1.Remainder

noncomputable def D (s : ℝ → ℝ) (t h : ℝ) := s (t + h) - s t - h * deriv s t

theorem certificate (c b : ℝ) :
    (∀ t h : ℝ, D (fun x => c * x^2) t h = c * h^2) ∧
    (∀ t h : ℝ, D (fun x => c * x^2 + b * x) t h = c * h^2) ∧
    (∀ t h : ℝ, D (fun x => c * x^3) t h = c * (3 * t * h^2 + h^3)) ∧
    (0 < c → ∀ h : ℝ, 0 < h → StrictMono (fun t => D (fun x => c * x^3) t h)) := by
  have cubic (t h : ℝ) : D (fun x => c * x^3) t h = c * (3 * t * h^2 + h^3) := by
    rw [D, ((hasDerivAt_pow 3 t).const_mul c).deriv]
    norm_num
    ring
  refine ⟨?_, ?_, cubic, ?_⟩
  · intro t h
    rw [D, ((hasDerivAt_pow 2 t).const_mul c).deriv]
    norm_num
    ring
  · intro t h
    rw [D, (((hasDerivAt_pow 2 t).const_mul c).fun_add ((hasDerivAt_id' t).const_mul b)).deriv]
    norm_num
    ring
  · intro hc h hh t u htu
    simp only [cubic]
    exact mul_lt_mul_of_pos_left (add_lt_add_left
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left htu (by norm_num : (0:ℝ) < 3))
        (sq_pos_of_pos hh)) _) hc

end Arche.Lessons.Astra.ClaimsDevPhysObserversFreeFallBelowDecks1.Remainder
