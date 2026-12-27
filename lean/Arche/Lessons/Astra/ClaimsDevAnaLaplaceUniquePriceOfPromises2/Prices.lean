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

lemma combo {p : ℝ} (hp : 0 < p) (c : ℝ) :
    price p (fun t => 1+c*exp (-t)) = 1/p+c*(1/(p+1)) := by
  have h : 0 < p+1 := by positivity
  have ia := Integrable.of_integral_ne_zero (show (∫ t in Ioi (0:ℝ), exp (-(p*t))) ≠ 0 by
    rw [basic hp]; positivity)
  have ib := Integrable.of_integral_ne_zero (show (∫ t in Ioi (0:ℝ), exp (-((p+1)*t))) ≠ 0 by
    rw [basic h]; positivity)
  unfold price
  simp_rw [mul_add, mul_one, mul_left_comm (exp _) c, ← Real.exp_add,
    show ∀ t : ℝ, -(p*t) + -t = -((p+1)*t) from fun t => by ring]
  rw [integral_add ia (ib.const_mul c), integral_const_mul, basic hp, basic h]

def options (p : ℝ) : Prop :=
  price p (fun t => 1-exp (-t)) = 1/(p*(p+1)) ∧
  price p (fun t => exp (-t)) = 1/(p+1) ∧
  price p (fun t => 1+exp (-t)) = 1/p+1/(p+1) ∧
  price p (fun t => t*exp (-t)) = 1/(p+1)^2

theorem whose_price :
    (∀ p : ℝ, 0 < p → options p) ∧
    (price 2 (fun t => exp (-t)) ≠ 1/(2*(2+1)) ∧
     price 2 (fun t => 1+exp (-t)) ≠ 1/(2*(2+1)) ∧
     price 2 (fun t => t*exp (-t)) ≠ 1/(2*(2+1))) := by
  have all (p : ℝ) (hp : 0 < p) : options p := by
    refine ⟨?_,?_,?_,?_⟩
    · have h := combo hp (-1)
      simp only [neg_one_mul, ← sub_eq_add_neg] at h
      rw [h]
      field_simp
      ring
    · simpa using shift (p := p) (b := 1) (by positivity)
    · simpa using combo hp 1
    · unfold price
      simp_rw [mul_left_comm (exp _) _ (exp _), ← exp_add,
        show ∀ t : ℝ, -(p*t) + -t = -((p+1)*t) from fun t => by ring]
      exact linear (by positivity)
  obtain ⟨_,a,b,c⟩ := all 2 (by norm_num)
  exact ⟨all,by rw [a,b,c]; norm_num⟩

theorem solution {x : ℝ → ℝ} (h0 : x 0 = 4)
    (h : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt x (1-x t) (Ici 0) t) :
    (∀ p, 0 < p → price p x = (4+1/p)/(p+1)) ∧
    price 1 x = 5/2 ∧ price 2 x = 3/2 ∧ price 3 x = 13/12 := by
  let F := fun t => exp t * (x t - 1)
  have d (t) (ht : t ∈ Ici (0:ℝ)) : HasDerivWithinAt F 0 (Ici 0) t := by
    convert! (hasDerivAt_exp t).hasDerivWithinAt.mul ((h t ht).sub_const 1) using 1
    ring
  have eq (t) (ht : t ∈ Ioi (0:ℝ)) : x t = 1+3*exp (-t) := by
    have e := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le d
      (C := 0) (by simp) (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show t ∈ Ici 0 from (show 0 < t from ht).le)
    have f0 : F 0 = 3 := by norm_num [F,h0]
    simp [f0, Real.norm_eq_abs,sub_eq_zero] at e
    change exp t * (x t - 1) = 3 at e
    rw [exp_neg]
    field_simp
    linarith
  have formula (p : ℝ) (hp : 0 < p) : price p x = (4+1/p)/(p+1) := by
    calc
      _ = price p (fun t => 1+3*exp (-t)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simp only [eq t ht]
      _ = _ := by rw [combo hp]; field_simp; ring
  exact ⟨formula, by rw [formula 1 (by norm_num), formula 2 (by norm_num),
    formula 3 (by norm_num)]; norm_num⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises2.Prices
