import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises2.Prices

open MeasureTheory Real Set
noncomputable section

def price (p : ℝ) (f : ℝ → ℝ) := ∫ t in Ioi (0:ℝ), exp (-(p*t))*f t

lemma basic {p : ℝ} (hp : 0 < p) :
    (∫ t in Ioi (0:ℝ), exp (-(p*t))) = 1/p := by
  simpa using integral_rpow_mul_exp_neg_mul_Ioi (a := 1) zero_lt_one hp

lemma linear {p : ℝ} (hp : 0 < p) :
    (∫ t in Ioi (0:ℝ), t*exp (-(p*t))) = 1/p^2 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hp
  rw [show (2:ℝ)-1 = 1 by norm_num, show (2:ℝ) = (↑(2:ℕ) : ℝ) by norm_num] at h
  simpa [Real.Gamma_nat_eq_factorial, div_pow] using h

lemma shift {p b : ℝ} (h : 0 < p+b) :
    price p (fun t => exp (-(b*t))) = 1/(p+b) := by
  unfold price
  simp_rw [← Real.exp_add, show ∀ t, -(p*t) + -(b*t) = -((p+b)*t) from fun t => by ring]
  exact basic h

theorem price_list :
    price (1/10) (fun _ => 2) = 20 ∧ price (1/10) (fun t => t) = 100 ∧
    price (1/10) (fun t => exp (-t/10)) = 5 := by
  have hp : (0:ℝ) < 1/10 := by norm_num
  refine ⟨?_,?_,?_⟩
  · rw [price, integral_mul_const, basic hp]
    norm_num
  · unfold price
    simp_rw [mul_comm (exp _) _]
    rw [linear hp]
    norm_num
  · simp_rw [show ∀ t : ℝ, -t/10 = -(1/10*t) from fun t => by ring]
    rw [shift (by norm_num)]
    norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises2.Prices
