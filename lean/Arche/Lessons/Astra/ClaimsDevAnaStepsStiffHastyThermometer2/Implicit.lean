import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer2.Implicit
open Real

theorem byHand :
    (∀ x : ℝ, x = 1000 + 1 * (-9*x) ↔ x = 100) ∧
    (∀ x y : ℝ, x = 1000 + 1 * (-9*x) →
      (y = x + 1 * (-9*y) ↔ y = 10)) ∧
    (∀ x : ℝ, x = 9 + 1 * (-2 * (x - (2+1))) ↔ x = 5) := by
  refine ⟨?_,?_,?_⟩ <;> intros <;> constructor <;> intro <;> linarith

def pulls (f : ℝ → ℝ) := ∀ x w, (f x - f w) * (x - w) ≤ 0

lemma test (f : ℝ → ℝ) : pulls f ↔ Antitone f := by
  constructor
  · intro h x y le
    rcases le.eq_or_lt with e|lt
    · rw [e]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (h y x) (sub_pos.mpr lt))
  · intro h x y
    rcases le_total x y with le|le
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h le)) (sub_nonpos.mpr le)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h le)) (sub_nonneg.mpr le)

theorem choices :
    pulls (fun y => -y^3) ∧ ¬ pulls (fun y => y) ∧
    pulls (fun y => -5*y + sin y) ∧ ¬ pulls (fun y => -y + 2*sin y) := by
  refine ⟨(test _).mpr ?_, ?_, (test _).mpr ?_, ?_⟩
  · apply antitone_of_deriv_nonpos (by fun_prop)
    intro x
    erw [(((hasDerivAt_id' x).pow 3).neg).deriv]
    norm_num
    nlinarith [sq_nonneg x]
  · intro h
    have := h 1 0
    norm_num at this
  · apply antitone_of_deriv_nonpos (by fun_prop)
    intro x
    erw [(((hasDerivAt_id' x).const_mul (-5)).add (hasDerivAt_sin x)).deriv]
    linarith [cos_le_one x]
  · intro h
    have he := (test _).mp h (show (0:ℝ) ≤ π/6 by positivity)
    rw [sin_pi_div_six, sin_zero] at he
    linarith [pi_lt_four]

theorem factors :
    (1000:ℝ) + 1 * (-6*1000) = -5000 ∧
    (∀ x : ℝ, x = 1000 + 1 * (-6*x) ↔ x = 1000/7) ∧
    (∀ x : ℝ, x = 1000 + 1/2 * (-6*1000 - 6*x) ↔ x = -500) ∧
    2.45 < 1000 * exp (-6) ∧ 1000 * exp (-6) < 2.55 := by
  refine ⟨by norm_num, fun x => by constructor <;> intro <;> linarith,
    fun x => by constructor <;> intro <;> linarith, ?_⟩
  have hh : exp 6 = (exp 1)^6 := by simp
  rw [exp_neg, hh, ← div_eq_mul_inv, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283) exp_one_gt_d9.le 6
  have u := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 6
  constructor <;> linarith
end Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer2.Implicit
