import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock2.Knob

open MeasureTheory Real

private lemma moment (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ in Ioi 0, x^n * exp (-(t*x))) = n.factorial / t^(n+1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (by positivity) ht
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast] at h
  simp only [Real.rpow_natCast] at h
  rw [h, div_pow, one_pow, one_div, mul_comm, div_eq_mul_inv]

theorem certificate :
    (∀ n : ℕ, ∀ t : ℝ, 0 < t →
      (∫ x : ℝ in Ioi 0, x^n * exp (-(t*x))) = n.factorial / t^(n+1)) ∧
    (∫ x : ℝ in Ioi 0, x^3 * exp (-x)) = 6 ∧
    (∫ x : ℝ in Ioi 0, x^2 * exp (-x/2)) = 16 ∧
    (1/8 : ℝ) * (∫ x : ℝ in Ioi 0, x^2 * exp (-x/2)) = 2 ∧
    (∫ x : ℝ in Ioi 0, x^4 * exp (-x)) = 24 := by
  have h := moment 2 (1/2) (by norm_num)
  simp_rw [show ∀ x : ℝ, -(1/2*x) = -x/2 from fun x => by ring] at h
  norm_num [Nat.factorial] at h
  exact ⟨moment, by simpa [Nat.factorial] using moment 3 1 one_pos,
    h, by rw [h]; norm_num, by simpa [Nat.factorial] using moment 4 1 one_pos⟩

end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock2.Knob
