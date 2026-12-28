import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb1.Guess

open Fintype

abbrev Sheet (n : ℕ) := Fin n → Bool

/-- Each coordinate records whether the response was correct. -/
def perfect (n : ℕ) : Sheet n := fun _ => true

/-- Uniform count on independent rows. -/
lemma anyPerfect (n m : ℕ) :
    Nat.card {s : Fin m → Sheet n // ∃ i, s i = perfect n} = (2^n)^m - (2^n-1)^m := by
  classical
  have sheets : card (Sheet n) = 2^n := by simp [Sheet]
  have bad : card {s : Sheet n // ¬ s = perfect n} = 2^n - 1 := by
    rw [card_subtype_compl (fun s => s = perfect n), sheets]
    simp
  have allbad : card {s : Fin m → Sheet n // ∀ i, ¬ s i = perfect n} = (2^n-1)^m := by
    rw [card_congr (Equiv.subtypePiEquivPi (β := fun _ : Fin m => Sheet n)
      (p := fun _ s => ¬ s = perfect n)), card_fun, bad, card_fin]
  rw [Nat.card_eq_fintype_card]
  simpa only [not_forall, not_not, card_fun, card_fin, sheets, allbad] using
    card_subtype_compl (fun s : Fin m → Sheet n => ∀ i, ¬ s i = perfect n)

lemma total (n m : ℕ) : Nat.card (Fin m → Sheet n) = (2^n)^m := by
  simp [Nat.card_eq_fintype_card, Sheet]

theorem certificate :
    (∀ n : ℕ, (Nat.card {s : Sheet n // s = perfect n} : ℚ) / Nat.card (Sheet n) = 1 / 2^n) ∧
    (∀ n : ℕ, (1 : ℚ) / 2^n < 1/100 ↔ 7 ≤ n) ∧
    (Nat.card {s : Fin 20 → Sheet 5 // ∃ i, s i = perfect 5} : ℚ) / Nat.card (Fin 20 → Sheet 5) =
      1 - (31/32)^20 ∧
    (0.47 : ℚ) < 1 - (31/32)^20 ∧ (1 : ℚ) - (31/32)^20 < 0.48 := by
  refine ⟨fun n => ?_, fun n => ?_, ?_, by norm_num, by norm_num⟩
  · simp [Nat.card_eq_fintype_card, Sheet]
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
  · rw [anyPerfect, total]
    norm_num

end Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb1.Guess
