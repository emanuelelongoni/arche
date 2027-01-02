import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain1.Tickets

def chance (n : ℕ) : ℝ := (Nat.choose 30 4 : ℝ) / Nat.choose n 4

theorem certificate :
    (∀ n ≥ 30, (1 : ℝ) / 20 < chance n ↔ n ≤ 61) ∧
    0.05245 < chance 61 ∧ chance 61 < 0.05255 ∧
    0.04905 < chance 62 ∧ chance 62 < 0.04915 := by
  have a : Nat.choose 30 4 = 27405 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
  have b : Nat.choose 61 4 = 521855 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
  have c : Nat.choose 62 4 = 557845 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
  have anti {m n : ℕ} (hm : 30 ≤ m) (h : m ≤ n) : chance n ≤ chance m := by
    have pos : 0 < (Nat.choose m 4 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 4 ≤ m)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) pos
      (by exact_mod_cast Nat.choose_le_choose 4 h)
  refine ⟨fun n hn => ⟨fun e => ?_, fun h => ?_⟩, ?_⟩
  · by_contra! h
    have near := e.trans_le (anti (by decide : 30 ≤ 62) h)
    norm_num [chance,a,c] at near
  · exact lt_of_lt_of_le (by norm_num [chance,a,b]) (anti hn h)
  · norm_num [chance,a,b,c]

end Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain1.Tickets
