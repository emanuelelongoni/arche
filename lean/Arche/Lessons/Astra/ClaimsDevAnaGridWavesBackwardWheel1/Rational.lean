import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Rational
open Complex AddCircle
open scoped Real
noncomputable section

def f (x : ℝ) : ℂ := 1 / (5 - 4 * (Real.cos x : ℂ))
def c (j : ℤ) : ℂ := (1/2:ℂ)^j.natAbs / 3

private lemma frac (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hab : a*b = 1/4) :
    (1-a)⁻¹ + (1-b)⁻¹ - 1 = 3 / (5 - 4 * (a+b)) := by
  have ha' : 1-a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at ha)
  have hb' : 1-b ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hb)
  rw [show 5 - 4 * (a+b) = 4*(1-a)*(1-b) by linear_combination -4 * hab]
  field_simp
  linear_combination -4 * hab

private lemma expansion (x : ℝ) :
    HasSum (fun j : ℤ => cexp (j * ((x:ℂ)*I)) * c j) (f x) := by
  let a := cexp ((x:ℂ)*I) / 2
  let b := cexp (-((x:ℂ)*I)) / 2
  have ha : ‖a‖ < 1 := by norm_num [a, norm_exp]
  have hb : ‖b‖ < 1 := by norm_num [b, norm_exp]
  have hab : a*b = 1/4 := by
    unfold a b
    rw [div_mul_div_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    norm_num
  have add : a+b = (Real.cos x : ℂ) := by
    rw [ofReal_cos, Complex.cos]
    unfold a b
    rw [← add_div]
    <;> simp [neg_mul]
  let s (j : ℤ) := cexp (j * ((x:ℂ)*I)) * (1/2:ℂ)^j.natAbs
  have hp : HasSum (fun n : ℕ => s n) (1-a)⁻¹ := by
    refine (hasSum_geometric_of_norm_lt_one ha).congr_fun fun n => ?_
    simp [s, a, Complex.exp_natCast_mul, mul_pow, div_eq_mul_inv]
  have hn : HasSum (fun n : ℕ => s (-n)) (1-b)⁻¹ := by
    refine (hasSum_geometric_of_norm_lt_one hb).congr_fun fun n => ?_
    simp only [s, b, Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast,
      neg_mul, ← mul_neg, Complex.exp_natCast_mul, mul_pow, div_eq_mul_inv, one_mul]
  have h := HasSum.of_nat_of_neg (f := s) hp hn
  rw [show s 0 = 1 by simp [s], frac a b ha hb hab, add] at h
  convert h.div_const 3 using 1
  · funext j
    simp [s, c, mul_div_assoc]
  · unfold f
    ring

private lemma coeff :
    AddCircle.fourierCoeffOn (by positivity : 0 < 2*π) f = c := by
  let T := 2*π - 0
  let _ : Fact (0 < T) := ⟨by unfold T; rw [sub_zero]; positivity⟩
  change AddCircle.fourierCoeff (liftIoc T 0 f) = c
  apply AddCircle.fourierCoeff_eq_of_hasSum
  intro t
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Set.Ioc 0 (0+T), (x : AddCircle T) = t := by
    exact ⟨(equivIoc T 0 t).val, (equivIoc T 0 t).property, by simp⟩
  rw [liftIoc_coe_apply hx]
  refine (expansion x).congr_fun fun j => ?_
  rw [AddCircle.fourier_coe_apply, smul_eq_mul]
  congr 2
  unfold T
  push_cast
  have hn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

theorem certificate :
    (∀ j : ℤ, AddCircle.fourierCoeffOn (by positivity : 0 < 2*π) f j = (1/2:ℂ)^j.natAbs / 3) ∧
    (4/3:ℝ) * (1/2)^21 ≤ 1/10^6 ∧ ¬ (4/3:ℝ) * (1/2)^20 ≤ 1/10^6 := by
  rw [coeff]
  exact ⟨fun _ => rfl, by norm_num, by norm_num⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Rational
