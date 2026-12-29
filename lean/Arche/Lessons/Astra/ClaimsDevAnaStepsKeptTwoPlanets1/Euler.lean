import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets1.Euler

open MeasureTheory Complex
noncomputable section

def factor (h : ℝ) : ℂ := 1 - h * I
def step (h : ℝ) := Algebra.lmul ℝ ℂ (factor h)

lemma coordinates (h : ℝ) (z : ℂ) :
    (step h z).re = z.re + h*z.im ∧ (step h z).im = z.im - h*z.re := by
  change (factor h * z).re = _ ∧ (factor h * z).im = _
  simp [factor]
  ring

lemma iterate (h : ℝ) (n : ℕ) (z : ℂ) : (step h)^[n] z = factor h ^ n * z :=
  congrFun (mul_left_iterate (factor h) n) z

lemma det (h : ℝ) : LinearMap.det (step h) = 1+h^2 := by
  rw [step,← Algebra.norm_apply, Algebra.norm_complex_apply]
  simp [factor,normSq_apply]
  ring

lemma size (h : ℝ) : ‖factor h‖ ^ 2 = 1+h^2 := by
  rw [← normSq_eq_norm_sq,← Algebra.norm_complex_apply,Algebra.norm_apply]
  exact det h

private lemma iterNorm (h : ℝ) (n : ℕ) (z : ℂ) : ‖(step h)^[n] z‖ = ‖factor h‖ ^ n * ‖z‖ := by
  rw [iterate,norm_mul,norm_pow]

private lemma consequence (n : ℕ) (hnum : (10 : ℝ)^13 < 1.01^n) :
    (10 : ℝ)^13 < 1.01^n ∧
    ∃ c : ℝ, 10^13 < c ∧ ∀ z : ℂ, ‖(step (1/10))^[2*n+1] z‖ = c * ‖z‖ := by
  refine ⟨hnum, ‖factor (1/10)‖ ^ (2*n+1), ?_, iterNorm (1/10) _⟩
  have hs := size (1/10)
  rw [show (1:ℝ) + (1/10)^2 = 1.01 by norm_num] at hs
  have h : 1 ≤ ‖factor (1/10)‖ := by nlinarith [norm_nonneg (factor (1/10))]
  calc
    _ < (1.01 : ℝ)^n := hnum
    _ = ‖factor (1/10)‖ ^ (2*n) := by rw [pow_mul,hs]
    _ ≤ _ := pow_le_pow_right₀ h (Nat.le_succ _)

theorem m1 : (10 : ℝ)^13 < 1.01^3141 ∧
    ∃ c : ℝ, 10^13 < c ∧ ∀ z : ℂ, ‖(step (1/10))^[6283] z‖ = c * ‖z‖ := by
  apply consequence 3141
  calc
    _ < (2.7 : ℝ)^31 := by norm_num
    _ ≤ ((1.01 : ℝ)^100)^31 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)

theorem m4 (h : ℝ) :
    (∀ z, (step h z).re = z.re + h*z.im ∧ (step h z).im = z.im - h*z.re) ∧
    LinearMap.det (step h) = 1+h^2 ∧
    (h ≠ 0 → ∀ s : Set ℂ, Bornology.IsBounded s → 0 < volume s → step h '' s ≠ s) := by
  refine ⟨coordinates h,det h,?_⟩
  intro hn s hb hp eq
  have hvol := volume.addHaar_image_linearMap (step h) s
  rw [eq,det,abs_of_pos (by positivity)] at hvol
  have hp' := ENNReal.toReal_pos hp.ne' (hb.measure_lt_top (μ := volume)).ne
  apply_fun ENNReal.toReal at hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hvol
  nlinarith [mul_pos (sq_pos_of_ne_zero hn) hp']

theorem m7 :
    (∀ (h : ℝ) (z : ℂ), step (-h) (step h z) = (1+h^2 : ℝ) • z) ∧
    (∀ (h : ℝ) (n : ℕ) (z : ℂ),
      (step (-h))^[n] ((step h)^[n] z) = ((1+h^2 : ℝ)^n) • z) ∧
    1.105 < (1 + (10:ℝ)^(-4:ℤ))^1000 ∧ (1 + (10:ℝ)^(-4:ℤ))^1000 < 1.1052 := by
  have prod (h : ℝ) : factor (-h) * factor h = ↑(1+h^2 : ℝ) := by
    apply Complex.ext <;> simp [factor,sq]
  refine ⟨fun h z => ?_,fun h n z => ?_,?_⟩
  · change factor (-h) * (factor h * z) = _
    rw [← mul_assoc,prod,Complex.real_smul]
  · rw [iterate,iterate,← mul_assoc,← mul_pow,prod,Complex.real_smul,Complex.ofReal_pow]
  · rw [show 1000 = 100 * 10 by decide,pow_mul]
    constructor
    · calc
        _ < (1.010049 : ℝ)^10 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    · calc
        _ ≤ (1.01005 : ℝ)^10 := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ < _ := by norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets1.Euler
