import Mathlib

open scoped FourierTransform

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost2.Bell

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def bell {n : ℕ} (x : E n) : ℝ := Real.exp (-Real.pi*‖x‖^2)
def lift {n : ℕ} (x : E n) : ℂ := bell x

private theorem fixed {n : ℕ} : 𝓕 (@lift n) = lift := by
  funext x
  have he : (@lift n) = fun v => Complex.exp (-(Real.pi : ℂ)*‖v‖^2) := by
    funext v
    unfold lift bell
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  conv_lhs => rw [he, fourier_gaussian_innerProductSpace (by simpa using Real.pi_pos)]
  rw [he]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_self hp, Complex.one_cpow, one_mul]
  congr 1
  field_simp [hp]

private theorem bound {n : ℕ} (x : E n) :
    bell x ≤ (2 : ℝ)^(n+1)*(n+1).factorial/(1+‖x‖)^(n+1) := by
  let t := ‖x‖
  let m := n+1
  change Real.exp (-Real.pi*t^2) ≤ (2 : ℝ)^m*m.factorial/(1+t)^m
  have ht : 0 ≤ t := norm_nonneg _
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hden : 0 < (1+t)^m := pow_pos (by linarith) _
  apply (le_div_iff₀ hden).mpr
  rw [show -Real.pi*t^2 = -(Real.pi*t^2) by ring, Real.exp_neg, inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  by_cases hs : t ≤ 1
  · have h₁ : (1+t)^m ≤ (2 : ℝ)^m := pow_le_pow_left₀ (by linarith) (by linarith) _
    have h₂ : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    have h₃ : 1 ≤ Real.exp (Real.pi*t^2) := Real.one_le_exp (by positivity)
    calc
      (1+t)^m ≤ (2 : ℝ)^m := h₁
      _ ≤ (2 : ℝ)^m * m.factorial * Real.exp (Real.pi*t^2) := by
        calc
          (2 : ℝ)^m ≤ (2 : ℝ)^m * m.factorial := le_mul_of_one_le_right (by positivity) h₂
          _ ≤ _ := le_mul_of_one_le_right (by positivity) h₃
  · have h₁ : 1+t ≤ 2*(Real.pi*t^2) := by
      have hh : 1 ≤ t := le_of_lt (lt_of_not_ge hs)
      have hp : 1 ≤ Real.pi := (le_of_lt (by linarith [Real.pi_gt_three] : 1 < Real.pi))
      have h₂ : t ≤ t^2 := by nlinarith
      have h₃ : t^2 ≤ Real.pi*t^2 := le_mul_of_one_le_left (sq_nonneg t) hp
      linarith
    have h₂ := pow_le_pow_left₀ (show 0 ≤ 1+t by linarith) h₁ m
    rw [mul_pow] at h₂
    have h₃ := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (Real.pi*t^2) (by positivity) m)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (2 : ℝ)^m)
    nlinarith

theorem the_bell {n : ℕ} [NeZero n] (r : ℝ) (hr : 0 < r) :
    Continuous (@bell n) ∧ 𝓕 (@lift n) = lift ∧
    (∀ y : E n, (𝓕 lift y).im = 0 ∧ 0 ≤ (𝓕 lift y).re) ∧
    0 < (𝓕 (@lift n) 0).re ∧
    (∃ C : ℝ, ∀ x : E n, |bell x| ≤ C/(1+‖x‖)^(n+1) ∧
      ‖𝓕 lift x‖ ≤ C/(1+‖x‖)^(n+1)) ∧
    ∃ x : E n, r ≤ ‖x‖ ∧ 0 < bell x := by
  refine ⟨by unfold bell; fun_prop, fixed, ?_, ?_, ⟨(2 : ℝ)^(n+1)*(n+1).factorial, ?_⟩, ?_⟩
  · intro y
    rw [fixed]
    exact ⟨Complex.ofReal_im _, by rw [lift, Complex.ofReal_re]; exact (Real.exp_pos _).le⟩
  · rw [fixed]
    simp [lift, bell]
  · intro x
    rw [fixed]
    change |bell x| ≤ _ ∧ ‖(bell x : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ bell x from (Real.exp_pos _).le)]
    exact ⟨bound x, bound x⟩
  · let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    refine ⟨PiLp.single 2 i r, ?_, Real.exp_pos _⟩
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hr]

end

end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost2.Bell
