import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Tails
open Real

theorem natural (θ : ℝ) (hp : 0 < θ) (hu : θ < 1) :
    let η := log (1-θ)
    η < 0 ∧ -log θ = -log (1-exp η) ∧
    HasSum (fun x : ℕ => exp (x * η)) θ⁻¹ ∧
    (∀ x : ℕ, (1-θ)^x * θ = exp (x * η + log θ)) ∧
    (∀ t A : ℝ, (∀ x : ℕ, (1-θ)^x * θ = exp (x * t - A)) →
      t = η ∧ A = -log θ) := by
  dsimp only
  have h : 0 < 1-θ := by linarith
  have e := exp_log h
  refine ⟨log_neg h (by linarith), by rw [e,sub_sub_cancel], ?_, ?_, ?_⟩
  · simp_rw [exp_natCast_mul,e]
    simpa only [sub_sub_cancel] using hasSum_geometric_of_lt_one h.le (show 1-θ < 1 by linarith)
  · intro x
    rw [exp_add,exp_natCast_mul,e,exp_log hp]
  · intro t A eq
    have z := eq 0
    have o := eq 1
    simp only [Nat.cast_zero,zero_mul,zero_sub,pow_zero,one_mul] at z
    simp only [Nat.cast_one,one_mul,pow_one,exp_sub,div_eq_mul_inv,← exp_neg,← z] at o
    have a := congrArg log z
    rw [log_exp] at a
    have b := congrArg log (mul_right_cancel₀ hp.ne' o)
    rw [log_exp] at b
    exact ⟨b.symm,by linarith⟩

end Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Tails
