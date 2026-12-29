import Mathlib

open Real intervalIntegral
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays1.Best

def error (f : ℝ → ℝ) : ℝ := (∫ x in (-1:ℝ)..1, (x^4 - f x)^2) / 2

lemma expand {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    error (fun x => a + b*g x) = 1/9 + a^2 - 2*a/5 +
      a*b * (∫ x in (-1:ℝ)..1, g x) +
      b^2/2 * (∫ x in (-1:ℝ)..1, g x ^ 2) -
      b * (∫ x in (-1:ℝ)..1, x^4 * g x) := by
  have e : (fun x : ℝ => (x^4 - (a + b*g x))^2) = fun x =>
      x^8 + a^2 + (-2*a)*x^4 + (2*a*b)*g x + b^2*g x^2 + (-2*b)*(x^4 * g x) := by
    funext; ring
  unfold error
  rw [e]
  repeat rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [integral_const_mul,integral_const,smul_eq_mul,integral_pow]
  norm_num
  ring

lemma quadratic (a b : ℝ) :
    error (fun x => a + b*x^2) = error (fun x => -3/35 + 6/7*x^2) +
      (a + 3/35 + (b-6/7)/3)^2 + 4/45*(b-6/7)^2 := by
  have h := expand (g := fun x => x^2) (by fun_prop)
  rw [h,h]
  simp only [show ∀ x : ℝ, x^4*x^2 = x^6 by intro x; ring,
    show ∀ x : ℝ, (x^2)^2 = x^4 by intro x; ring,integral_pow]
  norm_num
  ring

def wave (x : ℝ) := cos (π*x)
def coeff : ℝ := ∫ x in (-1:ℝ)..1, x^4 * wave x

lemma wave_mean : (∫ x in (-1:ℝ)..1, wave x) = 0 := by
  unfold wave
  rw [integral_comp_mul_left cos pi_ne_zero,integral_cos]
  simp

lemma wave_square : (∫ x in (-1:ℝ)..1, wave x ^ 2) = 1 := by
  unfold wave
  rw [integral_comp_mul_left (fun x => cos x ^ 2) pi_ne_zero,integral_cos_sq]
  simp

lemma cosine (a b : ℝ) :
    error (fun x => a + b*wave x) = error (fun x => 1/5 + coeff*wave x) +
      (a-1/5)^2 + (b-coeff)^2/2 := by
  have h := expand (g := wave) (by unfold wave; fun_prop)
  rw [h,h,wave_mean,wave_square]
  unfold coeff
  ring

lemma constant (a : ℝ) :
    error (fun _ => a) = error (fun _ => 1/5) + (a-1/5)^2 := by
  have h := cosine a 0
  have k := cosine (1/5) 0
  simp only [zero_mul,add_zero] at h k
  rw [h,k]
  ring

theorem best :
    (∀ a : ℝ, (∀ c : ℝ, error (fun _ => a) ≤ error (fun _ => c)) ↔ a = 1/5) ∧
    (∀ a b : ℝ, (∀ c d : ℝ, error (fun x => a + b*x^2) ≤ error (fun x => c + d*x^2)) ↔
      a = -3/35 ∧ b = 6/7) ∧
    (∃ B : ℝ, ∀ a b : ℝ,
      (∀ c d : ℝ, error (fun x => a + b*cos (π*x)) ≤ error (fun x => c + d*cos (π*x))) ↔
      a = 1/5 ∧ b = B) := by
  refine ⟨fun a => ?_,fun a b => ?_,coeff,fun a b => ?_⟩
  · constructor
    · intro h
      by_contra ne
      linarith [constant a,h (1/5),sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · rintro rfl c
      rw [constant c]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · constructor
    · intro h
      have e := h (-3/35) (6/7)
      rw [quadratic a b] at e
      have hb : b = 6/7 := by
        by_contra ne
        linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne),sq_nonneg (a+3/35+(b-6/7)/3)]
      refine ⟨?_,hb⟩
      subst b
      by_contra ne
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · rintro ⟨rfl,rfl⟩ c d
      rw [quadratic c d]
      exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (by positivity))
  · change (∀ c d : ℝ, error (fun x => a+b*wave x) ≤ error (fun x => c+d*wave x)) ↔ _
    constructor
    · intro h
      have e := h (1/5) coeff
      rw [cosine a b] at e
      constructor
      · by_contra ne
        linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne),sq_nonneg (b-coeff)]
      · by_contra ne
        linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne),sq_nonneg (a-1/5)]
    · rintro ⟨rfl,rfl⟩ c d
      rw [cosine c d]
      exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (by positivity))

end Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays1.Best
