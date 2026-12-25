import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TheHeadStart.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.series.rearrangement.the-head-start`, stated in the
section "The head start". The terms have the numbers `1, 2, 3, …`.
-/

open Finset

/-- The terms `1, -1/2, 1/3, -1/4, …`. -/
noncomputable def old (n : ℕ) : ℝ := (-1) ^ (n + 1) * (1 / n)

/-- The partial sum of `1 - 1/2 + 1/3 - …` with `n` terms. -/
noncomputable def S (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, old k

/-- The terms `1, 1/3, -1/2, 1/5, 1/7, -1/4, …`: always two positive ones, then a negative one. -/
noncomputable def friend (n : ℕ) : ℝ :=
  if n % 3 = 1 then 1 / (4 * ((n / 3 : ℕ) : ℝ) + 1)
  else if n % 3 = 2 then 1 / (4 * ((n / 3 : ℕ) : ℝ) + 3)
  else -(1 / (2 * ((n / 3 : ℕ) : ℝ)))

/-- The partial sum of the new order with `n` terms. -/
noncomputable def F (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, friend k

/-- The number that the term at the place `n` of the new order has in the old one:
`1, 3, 2, 5, 7, 4, …`. -/
def order (n : ℕ) : ℕ :=
  if n % 3 = 1 then 4 * (n / 3) + 1 else if n % 3 = 2 then 4 * (n / 3) + 3 else 2 * (n / 3)

theorem friend_one (k : ℕ) : friend (3 * k + 1) = 1 / (4 * (k : ℝ) + 1) := by
  rw [friend, ite_eq_left (by omega), show (3 * k + 1) / 3 = k by omega]

theorem friend_two (k : ℕ) : friend (3 * k + 2) = 1 / (4 * (k : ℝ) + 3) := by
  rw [friend, ite_eq_right (by omega), ite_eq_left (by omega), show (3 * k + 2) / 3 = k by omega]

theorem friend_three (k : ℕ) : friend (3 * k + 3) = -(1 / (2 * (k : ℝ) + 2)) := by
  rw [friend, ite_eq_right (by omega), ite_eq_right (by omega),
    show (3 * k + 3) / 3 = k + 1 by omega]
  push_cast
  ring_nf

theorem old_odd (k : ℕ) : old (2 * k + 1) = 1 / (2 * (k : ℝ) + 1) := by
  rw [old, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
  norm_num

theorem old_even (k : ℕ) : old (2 * k + 2) = -(1 / (2 * (k : ℝ) + 2)) := by
  rw [old, show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, pow_succ, pow_mul]
  norm_num

/-- After `2n` terms of the old order: `n` positive and `n` negative ones. -/
theorem S_two (n : ℕ) : S (2 * n) =
    ∑ i ∈ range n, 1 / (2 * (i : ℝ) + 1) - ∑ i ∈ range n, 1 / (2 * (i : ℝ) + 2) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S] at ih ⊢
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega), ih, old_odd, old_even, sum_range_succ, sum_range_succ]
    ring

/-- After `3n` terms of the new order: `2n` positive and the same `n` negative ones. -/
theorem F_three (n : ℕ) : F (3 * n) =
    ∑ i ∈ range (2 * n), 1 / (2 * (i : ℝ) + 1) - ∑ i ∈ range n, 1 / (2 * (i : ℝ) + 2) := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    rw [F] at ih ⊢
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih, friend_one, friend_two,
      friend_three, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ _ (2 * n + 1),
      sum_range_succ _ (2 * n), sum_range_succ _ n]
    push_cast
    rw [show 2 * (2 * (n : ℝ)) + 1 = 4 * n + 1 by ring,
      show 2 * (2 * (n : ℝ) + 1) + 1 = 4 * n + 3 by ring]
    ring

/-- The claim `m2`. -/
theorem certificate :
    -- the new order: in every round two positive terms and a negative one
    (∀ k : ℕ, friend (3 * k + 1) = 1 / (4 * (k : ℝ) + 1) ∧
      friend (3 * k + 2) = 1 / (4 * (k : ℝ) + 3) ∧
      friend (3 * k + 3) = -(1 / (2 * (k : ℝ) + 2))) ∧
    -- it contains every term of the old one exactly once
    (Set.BijOn order (Set.Ici 1) (Set.Ici 1) ∧ ∀ n, friend n = old (order n)) ∧
    -- the head start is `1/(2n+1) + 1/(2n+3) + ⋯ + 1/(4n-1)`, with `n` terms
    (∀ n : ℕ, F (3 * n) - S (2 * n) = ∑ i ∈ range n, 1 / (2 * (n : ℝ) + 2 * i + 1)) ∧
    -- (the last denominator)
    (∀ n : ℕ, 1 ≤ n → 2 * (n : ℝ) + 2 * ((n - 1 : ℕ) : ℝ) + 1 = 4 * n - 1) ∧
    -- each of them is larger than `1/(4n)` and at most `1/(2n+1)`
    (∀ n : ℕ, ∀ i ∈ range n, 1 / (4 * (n : ℝ)) < 1 / (2 * (n : ℝ) + 2 * i + 1) ∧
      1 / (2 * (n : ℝ) + 2 * i + 1) ≤ 1 / (2 * (n : ℝ) + 1)) ∧
    -- so together they are worth more than `1/4` and less than `1/2`
    (∀ n : ℕ, 1 ≤ n → 1 / 4 < F (3 * n) - S (2 * n) ∧ F (3 * n) - S (2 * n) < 1 / 2) := by
  have ahead : ∀ n : ℕ, F (3 * n) - S (2 * n) = ∑ i ∈ range n, 1 / (2 * (n : ℝ) + 2 * i + 1) := by
    intro n
    rw [F_three, S_two, two_mul n, sum_range_add]
    push_cast
    simp only [mul_add]
    ring
  have each : ∀ n : ℕ, ∀ i ∈ range n, 1 / (4 * (n : ℝ)) < 1 / (2 * (n : ℝ) + 2 * i + 1) ∧
      1 / (2 * (n : ℝ) + 2 * i + 1) ≤ 1 / (2 * (n : ℝ) + 1) := by
    intro n i hi
    have h : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hi
    have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    exact ⟨one_div_lt_one_div_of_lt (by linarith) (by linarith),
      one_div_le_one_div_of_le (by linarith) (by linarith)⟩
  refine ⟨fun k => ⟨friend_one k, friend_two k, friend_three k⟩, ⟨⟨?_, ?_, ?_⟩, fun n => ?_⟩,
    ahead, fun n hn => ?_, each, fun n hn => ?_⟩
  · intro n hn
    rw [Set.mem_Ici] at *
    unfold order
    split_ifs <;> omega
  · intro m _ n _ h
    unfold order at h
    split_ifs at h <;> omega
  · intro m hm
    rw [Set.mem_Ici] at hm
    refine ⟨if m % 2 = 0 then 3 * (m / 2) else if m % 4 = 1 then 3 * (m / 4) + 1
      else 3 * (m / 4) + 2, ?_, ?_⟩
    · rw [Set.mem_Ici]; split_ifs <;> omega
    · unfold order; split_ifs <;> omega
  · obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k + 1 ∨ n = 3 * k + 2 ∨ n = 3 * k :=
      ⟨n / 3, by omega⟩
    · rw [friend_one, order, ite_eq_left (by omega), show (3 * k + 1) / 3 = k by omega,
        show 4 * k + 1 = 2 * (2 * k) + 1 by ring, old_odd]
      push_cast
      ring_nf
    · rw [friend_two, order, ite_eq_right (by omega), ite_eq_left (by omega),
        show (3 * k + 2) / 3 = k by omega, show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, old_odd]
      push_cast
      ring_nf
    · cases k with
      | zero => simp [friend, order, old]
      | succ k =>
        rw [show 3 * (k + 1) = 3 * k + 3 by ring, friend_three, order, ite_eq_right (by omega),
          ite_eq_right (by omega), show 2 * ((3 * k + 3) / 3) = 2 * k + 2 by omega, old_even]
  · rw [Nat.cast_sub hn]
    push_cast
    ring
  · have pos : (0 : ℝ) < n := by exact_mod_cast hn
    have ne : (range n).Nonempty := nonempty_range_iff.2 (by omega)
    rw [ahead]
    constructor
    · have := sum_lt_sum_of_nonempty ne fun i hi => (each n i hi).1
      rw [sum_const, card_range, nsmul_eq_mul] at this
      refine lt_of_eq_of_lt ?_ this
      field_simp
    · have := sum_le_sum fun i hi => (each n i hi).2
      rw [sum_const, card_range, nsmul_eq_mul] at this
      refine lt_of_le_of_lt this ?_
      rw [mul_one_div, div_lt_div_iff₀ (by linarith) two_pos]
      linarith

end Arche.Developments.TheHeadStart.Claim2
