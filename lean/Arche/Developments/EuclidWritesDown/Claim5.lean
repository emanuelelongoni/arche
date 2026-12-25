import Arche.Lessons.First.W8Digits.Matrix

set_option autoImplicit false

namespace Arche.Developments.EuclidWritesDown.Claim5

/-!
Certificate for the claim `m5` of `dev.nt.digits.euclid.what-euclid-writes-down`.

For digits `s 0, s 1, …` the numbers of the box are `p_k = P s (k + 1)` and `q_k = Q s (k + 1)`, so
that `P s 0 = p₋₁ = 1` and `Q s 0 = q₋₁ = 0`. `value a₀ [a₁, …, aₙ]` is `[a₀; a₁, …, aₙ]`.
-/

open Arche.Lessons.ContinuedFractions.EverySequence (P Q)
open Arche.Lessons.First.W8Digits.Finite (value cf)
open Arche.Lessons.First.W8Digits.Matrix (prod product transpose_prod)

/-- The claim `m5`. The digits are any integers. -/
theorem certificate :
    -- if t 0, …, t n are the digits s n, …, s 0, then the two numerators p_n are equal, and the q_n
    -- of the reversed digits is the p_{n-1} of the original ones
    (∀ (n : ℕ) (s t : ℕ → ℤ), (∀ j ≤ n, t j = s (n - j)) →
      P t (n + 1) = P s (n + 1) ∧ Q t (n + 1) = P s n) ∧
    -- the examples
    (value 7 [3, 2] = 51 / 7 ∧ value 1 [2, 4] = 13 / 9 ∧ value 4 [2, 1] = 13 / 3) ∧
    -- the numerator p_2 for three digits a, b, c
    (∀ (s : ℕ → ℤ) (a b c : ℤ), s 0 = a → s 1 = b → s 2 = c → P s 3 = a * b * c + a + c) := by
  refine ⟨fun n s t h => ?_, by norm_num [value, cf], fun s a b c ha hb hc => ?_⟩
  · have T := transpose_prod s t (n + 1) 0 fun j hj => by
      rw [h j (by omega)]
      congr 1
      omega
    rw [product, product] at T
    have h0 := congrFun (congrFun T 0) 0
    have h1 := congrFun (congrFun T 1) 0
    simp only [Matrix.transpose_apply] at h0 h1
    exact ⟨h0.symm, h1.symm⟩
  · simp only [P, zero_add, Nat.reduceAdd, ha, hb, hc]
    ring

end Arche.Developments.EuclidWritesDown.Claim5
