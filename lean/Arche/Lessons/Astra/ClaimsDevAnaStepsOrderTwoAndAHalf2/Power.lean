import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf2.Power

def data (a b k p : ℝ) : Prop :=
  ∃ h C : ℝ, 0 < h ∧ C * h ^ p = a ∧ C * (h/k) ^ p = b

lemma recover {a b k : ℝ} (p : ℝ) (n : ℕ) (hk : 1 < k) (hb : 0 < b)
    (h : a = b * k^n) : data a b k p ↔ p = n := by
  have hp : 0 < k := by linarith
  constructor
  · rintro ⟨t, C, ht, e, f⟩
    rw [Real.div_rpow ht.le hp.le, ← mul_div_assoc, e, div_eq_iff (by positivity)] at f
    rw [h] at f
    have eq := mul_left_cancel₀ hb.ne' f.symm
    rw [← Real.rpow_right_inj hp hk.ne', Real.rpow_natCast]
    exact eq
  · rintro rfl
    refine ⟨k, b, hp, ?_, ?_⟩
    · rw [Real.rpow_natCast, h]
    · simp [hp.ne']

theorem read_off_order (p : ℝ) :
    (data 0.08 0.01 2 p ↔ p = 3) ∧ (data 0.08 0.02 2 p ↔ p = 2) ∧
    (data 0.3 0.1 3 p ↔ p = 1) ∧ (data 0.81 0.01 3 p ↔ p = 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using recover (a := 0.08) (b := 0.01) (k := 2) p 3 (by norm_num) (by norm_num) (by norm_num)
  · simpa using recover (a := 0.08) (b := 0.02) (k := 2) p 2 (by norm_num) (by norm_num) (by norm_num)
  · simpa using recover (a := 0.3) (b := 0.1) (k := 3) p 1 (by norm_num) (by norm_num) (by norm_num)
  · simpa using recover (a := 0.81) (b := 0.01) (k := 3) p 4 (by norm_num) (by norm_num) (by norm_num)

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf2.Power
