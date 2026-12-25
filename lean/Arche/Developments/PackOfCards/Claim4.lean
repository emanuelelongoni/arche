import Arche.Developments.PackOfCards.Basic

set_option autoImplicit false

open Real Filter
open scoped Topology Nat

namespace Arche.Developments.PackOfCards.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.series.stirling.pack-of-cards`, stated in the section
"Equally many heads".

A row of `2n` throws is a map from the `2n` places to `Bool`; `true` stands for heads.
-/

/-- The rows of `2n` throws with exactly `n` heads. -/
def good (n : ℕ) : Finset (Fin (2 * n) → Bool) :=
  {r | (Finset.univ.filter fun i => r i = true).card = n}

lemma card_good (n : ℕ) : (good n).card = (2 * n).choose n := by
  have h : (good n).card = ((Finset.univ : Finset (Fin (2 * n))).powersetCard n).card := by
    apply Finset.card_nbij' (fun r => Finset.univ.filter fun i => r i = true)
      (fun t i => decide (i ∈ t))
    · intro r hr
      simpa [good, Finset.mem_powersetCard] using hr
    · intro t ht
      simpa [good, Finset.mem_powersetCard] using ht
    · intro r _
      funext i
      simp
    · intro t _
      ext i
      simp
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The claim `m4`. -/
theorem certificate :
    -- the limit, for any `C > 0`
    (∀ C : ℝ, 0 < C →
      Tendsto (fun n : ℕ => (n ! : ℝ) / (√n * ((n : ℝ) / exp 1) ^ n)) atTop (𝓝 C) →
      Tendsto (fun n : ℕ => √n * (((2 * n)! : ℝ) / ((n ! : ℝ) * (n ! : ℝ) * 4 ^ n)))
        atTop (𝓝 (√2 / C))) ∧
    -- the rows of throws, and those with `n` heads; these have also `n` tails
    (∀ n : ℕ, Fintype.card (Fin (2 * n) → Bool) = 4 ^ n) ∧
    (∀ n : ℕ, n ! * n ! ∣ (2 * n)! ∧ (good n).card = (2 * n)! / (n ! * n !)) ∧
    (∀ (n : ℕ) (r : Fin (2 * n) → Bool), r ∈ good n ↔
      (Finset.univ.filter fun i => r i = true).card =
        (Finset.univ.filter fun i => r i = false).card) ∧
    -- so the chance
    (∀ n : ℕ, ((good n).card : ℝ) / Fintype.card (Fin (2 * n) → Bool) =
      ((2 * n)! : ℝ) / ((n ! : ℝ) * (n ! : ℝ) * 4 ^ n)) ∧
    -- twenty throws
    ((0.176 : ℝ) < ((2 * 10)! : ℝ) / ((10 ! : ℝ) * (10 ! : ℝ) * 4 ^ 10) ∧
      ((2 * 10)! : ℝ) / ((10 ! : ℝ) * (10 ! : ℝ) * 4 ^ 10) < 0.177) := by
  have rows : ∀ n : ℕ, Fintype.card (Fin (2 * n) → Bool) = 4 ^ n := by
    intro n
    simp [pow_mul]
  have key : ∀ n : ℕ, (good n).card * (n ! * n !) = (2 * n)! := by
    intro n
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    rw [card_good, ← mul_assoc, this]
  refine ⟨chance_limit, rows, fun n => ⟨⟨(good n).card, ?_⟩, ?_⟩, fun n r => ?_, fun n => ?_, ?_⟩
  · exact (key n).symm.trans (mul_comm _ _)
  · exact (Nat.div_eq_of_eq_mul_left (by positivity) (key n).symm).symm
  · have t := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
      (fun i => r i = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at t
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · have : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [rows, ← key]
    push_cast
    field_simp
  · norm_num [Nat.factorial]

end Arche.Developments.PackOfCards.Claim4
