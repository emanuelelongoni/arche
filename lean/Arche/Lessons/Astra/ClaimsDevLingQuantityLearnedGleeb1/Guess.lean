import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb1.Guess

open Fintype

abbrev Sheet (n : ℕ) := Fin n → Bool
abbrev GroupSheets := Fin 20 → Sheet 5

/-- Each coordinate records whether the response was correct. -/
def perfect (n : ℕ) : Sheet n := fun _ => true

theorem certificate :
    (∀ n : ℕ, (card {s : Sheet n // s = perfect n} : ℚ) / card (Sheet n) = 1 / 2^n) ∧
    (∀ n : ℕ, (1 : ℚ) / 2^n < 1/100 ↔ 7 ≤ n) ∧
    (card {s : GroupSheets // ∃ i, s i = perfect 5} : ℚ) / card GroupSheets =
      1 - (31/32)^20 ∧
    (0.47 : ℚ) < 1 - (31/32)^20 ∧ (1 : ℚ) - (31/32)^20 < 0.48 := by
  have single (n : ℕ) : card {s : Sheet n // s = perfect n} = 1 := by simp
  have sheets (n : ℕ) : card (Sheet n) = 2^n := by simp [Sheet, card_fun]
  refine ⟨fun n => ?_, fun n => ?_, ?_, by norm_num, by norm_num⟩
  · rw [single, sheets]
    push_cast
    rfl
  · rw [one_div_lt_one_div (by positivity) (by norm_num)]
    constructor
    · intro h
      by_contra! hn
      have h' : (2 : ℚ)^n ≤ 2^6 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at h'
      linarith
    · intro hn
      exact lt_of_lt_of_le (by norm_num : (100 : ℚ) < 2^7)
        (pow_le_pow_right₀ (by norm_num) hn)
  · have bad : card {s : Sheet 5 // ¬ s = perfect 5} = 31 := by
      rw [card_subtype_compl (fun s => s = perfect 5), sheets, single]
    have allbad : card {s : GroupSheets // ∀ i, ¬ s i = perfect 5} = 31^20 := by
      rw [card_congr (Equiv.subtypePiEquivPi (β := fun _ : Fin 20 => Sheet 5)
        (p := fun _ s => ¬ s = perfect 5)), card_fun, bad, card_fin]
    have total : card GroupSheets = 32^20 := by
      unfold GroupSheets
      rw [card_fun, sheets, card_fin]
    have good : card {s : GroupSheets // ∃ i, s i = perfect 5} = 32^20 - 31^20 := by
      simpa only [not_forall, not_not, total, allbad] using
        card_subtype_compl (fun s : GroupSheets => ∀ i, ¬ s i = perfect 5)
    rw [good, total]
    norm_num

end Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb1.Guess
