import Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Dust

namespace Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick3.Count

open Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Dust

/-- Each cut replaces one stick by two. The two children and the removed
interval together account for exactly the length of their parent. -/
theorem counts (n : ℕ) :
    Fintype.card (Word n) = 2^n ∧
    (∑ k ∈ Finset.range n, Fintype.card (Word k)) = 2^n - 1 ∧
    (∑ _w : Word n, len (1/2) n) +
      (∑ k ∈ Finset.range n, ∑ _w : Word k, cut (1/2) (k+1)) = 1 := by
  have card (k : ℕ) : Fintype.card (Word k) = 2^k := by
    simp [Word]
  refine ⟨card n, ?_, ?_⟩
  · simp only [card]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have : 0 < (2 : ℕ)^n := by positivity
      omega
  · simp only [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    induction n with
    | zero => norm_num [len]
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      rw [split_len n] at ih
      linarith

end Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick3.Count
