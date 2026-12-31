import Arche.Lessons.Series.Harmonic

set_option autoImplicit false

namespace Arche.Developments.OverTheEdge.Claim9

open Finset

/-!
Certificate for the claim `m9` of `dev.ana.series.blocks.over-the-edge`, the problem "The ant on the
rope". All lengths are in centimetres, and the first minute is minute 1. The walk is calculated by the
same rule even after the ant has arrived. So `part n` may be larger than 1, and the ant arrives in the
first minute with `1 ≤ part n`.
-/

/-- The length of the rope during minute `n`. -/
def rope (n : ℕ) : ℝ := 100000 * n

/-- The place of the ant, measured from its end of the rope, after its walk in minute `n`. In minute
1 it starts at 0 and walks 1. After its walk in minute `n + 1` the rope is stretched by the factor
`(n + 2)/(n + 1)` and carries the ant along; then the ant walks 1 in minute `n + 2`. (The value at 0
has no meaning.) -/
noncomputable def ant : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => ant (n + 1) * (((n : ℝ) + 2) / ((n : ℝ) + 1)) + 1

/-- The part of the rope that lies behind the ant after its walk in minute `n`, as long as the ant has
not passed the end. -/
noncomputable def part (n : ℕ) : ℝ := ant n / rope n

/-- `H_n = 1 + 1/2 + ... + 1/n`. -/
noncomputable def H (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, 1 / (i : ℝ)

theorem H_succ (n : ℕ) : H (n + 1) = H n + 1 / ((n : ℝ) + 1) := by
  unfold H
  rw [sum_Icc_succ_top (by omega)]
  push_cast
  rfl

theorem H_mono : Monotone H := monotone_nat_of_le_succ fun n => by
  rw [H_succ]
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The first `2^k` terms, from the certificate of the atom. -/
theorem H_lower (k : ℕ) : 1 + (k : ℝ) / 2 ≤ H (2 ^ k) := by
  have eq (n : ℕ) : Arche.Lessons.Series.Harmonic.H n = H n := by
    unfold Arche.Lessons.Series.Harmonic.H
    induction n with
    | zero => simp [H]
    | succ n ih => rw [sum_range_succ, ih, H_succ, Arche.Lessons.Series.Harmonic.term]
  exact eq _ ▸ Arche.Lessons.Series.Harmonic.blocks.1 k

/-- A block of `m` terms after the first `n` is worth at most `m/(n + 1)`. -/
theorem H_block (n m : ℕ) : H (n + m) ≤ H n + m / ((n : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, H_succ]
    have : 1 / (((n + m : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [m.cast_nonneg (α := ℝ)])
    push_cast at this ⊢
    rw [add_div]
    linarith

/-- The first `2^k - 1` terms form `k` blocks that are worth at most 1 each. -/
theorem H_upper (k : ℕ) : H (2 ^ k - 1) ≤ k := by
  induction k with
  | zero => simp [H]
  | succ k ih =>
    have pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h := H_block (2 ^ k - 1) (2 ^ k)
    have e : 2 ^ (k + 1) - 1 = 2 ^ k - 1 + 2 ^ k := by rw [pow_succ]; omega
    have d : ((2 ^ k : ℕ) : ℝ) / (((2 ^ k - 1 : ℕ) : ℝ) + 1) = 1 := by
      rw [Nat.cast_sub pos, Nat.cast_one, sub_add_cancel]
      exact div_self (by positivity)
    rw [e, Nat.cast_succ]
    linarith

/-- For whole `j ≥ 1`: the first `n` with `H_n ≥ j + 1` exists, is greater than `2^j` and is at most
`2^e` for every `e ≥ 2j`. -/
theorem first (j e : ℕ) (hj : 1 ≤ j) (he : 2 * j ≤ e) :
    ∃ n, IsLeast {n | 1 ≤ n ∧ ((j + 1 : ℕ) : ℝ) ≤ H n} n ∧ 2 ^ j < n ∧ n ≤ 2 ^ e := by
  have mem : 2 ^ (2 * j) ∈ {n | 1 ≤ n ∧ ((j + 1 : ℕ) : ℝ) ≤ H n} := by
    refine ⟨Nat.one_le_two_pow, ?_⟩
    have := H_lower (2 * j)
    push_cast at this ⊢
    linarith
  classical
  have ex : ∃ n, 1 ≤ n ∧ ((j + 1 : ℕ) : ℝ) ≤ H n := ⟨_, mem⟩
  refine ⟨Nat.find ex, ⟨Nat.find_spec ex, fun n hn => Nat.find_min' ex hn⟩, ?_,
    (Nat.find_min' ex mem).trans (Nat.pow_le_pow_right (by norm_num) he)⟩
  by_contra hc
  have small : H (2 ^ j) < j + 1 := by
    have pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have two : (2 : ℝ) ≤ 2 ^ j := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := H_succ (2 ^ j - 1)
    rw [Nat.sub_add_cancel pos, Nat.cast_sub pos, Nat.cast_one, sub_add_cancel] at h
    have t : 1 / ((2 ^ j : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      push_cast
      linarith
    linarith [H_upper j]
  have := (Nat.find_spec ex).2.trans (H_mono (not_lt.1 hc))
  push_cast at this
  linarith

/-- Stretching does not change the part behind the ant, and in minute `n` the ant walks the part
`1/(100000 n)`. -/
theorem part_eq (n : ℕ) (hn : 1 ≤ n) : part n = H n / 100000 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [part, ant, rope, H]
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [H_succ, add_div, ← ih]
    unfold part rope
    rw [ant]
    push_cast
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    have : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    have : (m : ℝ) + 2 ≠ 0 := by positivity
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
    field_simp

/-- The claim `m9`. -/
theorem certificate :
    -- the rope has 1 kilometre in the first minute, and the factor is that of the stretching
    (rope 1 = 100000 ∧
      ∀ n : ℕ, 1 ≤ n → rope (n + 1) = rope n * (((n : ℝ) + 1) / n) ∧
        rope (n + 1) = rope n + 100000) ∧
    -- the ant: 1 centimetre in minute 1, then again and again stretching and 1 centimetre more
    (ant 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n → ant (n + 1) = ant n * (((n : ℝ) + 1) / n) + 1) ∧
    -- the part behind the ant after its walk in minute `n`
    (∀ n : ℕ, 1 ≤ n → ant n / rope n = H n / 100000) ∧
    -- there is a first minute in which the ant arrives, and it lies between the two bounds
    ∃ n : ℕ, IsLeast {n | 1 ≤ n ∧ 1 ≤ ant n / rope n} n ∧ 2 ^ 99999 < n ∧ n ≤ 2 ^ 200000 := by
  refine ⟨⟨by norm_num [rope], fun n hn => ?_⟩, ⟨by rw [ant], fun n hn => ?_⟩, part_eq, ?_⟩
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    unfold rope
    push_cast
    constructor
    · field_simp
    · ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [ant]
    push_cast
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
  · obtain ⟨n, hn, lo, hi⟩ := first 99999 200000 (by norm_num) (by norm_num)
    have same : {n | 1 ≤ n ∧ 1 ≤ ant n / rope n} = {n | 1 ≤ n ∧ ((99999 + 1 : ℕ) : ℝ) ≤ H n} := by
      ext k
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun hk => ?_
      have := part_eq k hk
      unfold part at this
      rw [this, le_div_iff₀ (by norm_num), one_mul]
      norm_num
    refine ⟨n, same ▸ hn, lo, hi⟩

end Arche.Developments.OverTheEdge.Claim9
