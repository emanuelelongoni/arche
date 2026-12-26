import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf2.Balance

open Real

def best (ρ h : ℝ) : Prop := ∀ t : ℝ, 0 < t → h + ρ/h ≤ t + ρ/t

lemma parts {ρ h : ℝ} (hr : 0 < ρ) (hh : 0 < h) :
    h + ρ/h = (√h - √(ρ/h))^2 + 2*√ρ ∧ (best ρ h ↔ h = √ρ) := by
  have prod : √h * √(ρ/h) = √ρ := by
    rw [← Real.sqrt_mul hh.le, mul_div_cancel₀ _ hh.ne']
  have sq : (√ρ)^2 = ρ := Real.sq_sqrt hr.le
  have diff (x : ℝ) (hx : 0 < x) : x + ρ/x - 2*√ρ = (x - √ρ)^2 / x := by
    field_simp
    nlinarith
  have hp := Real.sqrt_pos.mpr hr
  have exactB : √ρ + ρ/√ρ = 2*√ρ := by
    have d := diff _ hp
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div] at d
    linarith
  refine ⟨?_, ?_⟩
  · rw [sub_sq, Real.sq_sqrt hh.le, Real.sq_sqrt (by positivity), mul_assoc, prod]
    ring
  constructor
  · intro hm
    have a := (hm _ hp).trans exactB.le
    have b : (h - √ρ)^2 / h ≤ 0 := by rw [← diff _ hh]; linarith
    rw [div_le_iff₀ hh, zero_mul] at b
    have z := b
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _)))
  · rintro rfl x hx
    rw [exactB, ← sub_nonneg, diff _ hx]
    positivity

theorem equal_parts (h : ℝ) (hh : 0 < h) :
    (∀ ρ : ℝ, 0 < ρ → h + ρ/h = (√h - √(ρ/h))^2 + 2*√ρ ∧ (best ρ h ↔ h = √ρ)) ∧
    (best (1/10^4) h ↔ 1/h = 100) ∧ (best (1/10^6) h ↔ 1/h = 1000) ∧
    (best (1/2500) h ↔ 1/h = 50) := by
  refine ⟨fun _ hr => parts hr hh, ?_, ?_, ?_⟩
  all_goals
    rw [(parts (by positivity) hh).2, div_eq_iff hh.ne', ← sq_eq_sq₀ hh.le (by positivity),
      Real.sq_sqrt (by positivity)]
    constructor <;> intro he <;> nlinarith

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf2.Balance
