import Mathlib.Algebra.Ring.GeomSum
import Arche.Lessons.First.W8Digits.System

/-! # The digits of a `g`-adic integer -/

namespace Arche.Lessons.First.W8Digits.Expansion

open Arche.Lessons.First.W8Digits.System Finset

variable {g : ℕ}

/-- `a` is a sequence in `{0, …, g - 1}`. -/
def Digits (g : ℕ) (a : ℕ → ℤ) : Prop := ∀ k, 0 ≤ a k ∧ a k < g

/-- `x = … a₂ a₁ a₀`: the `a k` are digits, and `rₙ = a₀ + a₁ g + ⋯ + aₙ₋₁ g ^ (n - 1)`. -/
def IsExpansion (x : Adic g) (a : ℕ → ℤ) : Prop :=
  Digits g a ∧ ∀ n, rem x n = ∑ i ∈ range n, a i * (g : ℤ) ^ i

theorem IsExpansion.succ {x : Adic g} {a : ℕ → ℤ} (h : IsExpansion x a) (n : ℕ) :
    rem x (n + 1) - rem x n = a n * (g : ℤ) ^ n := by
  rw [h.2, h.2, sum_range_succ]
  ring

variable [g.AtLeastTwo]

/-- Step 1. Every `g`-adic integer has exactly one sequence of digits. -/
theorem step1 (x : Adic g) : ∃! a : ℕ → ℤ, IsExpansion x a := by
  have h : ∀ n, ∃ a : ℤ, rem x (n + 1) - rem x n = a * (g : ℤ) ^ n := fun n => by
    obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp (rem_succ x n).symm
    exact ⟨a, by rw [ha, mul_comm]⟩
  choose a ha using h
  refine ⟨a, ⟨fun n => ?_, fun n => ?_⟩, fun b hb => funext fun n => ?_⟩
  · -- `-g ^ n < a n * g ^ n < g ^ (n + 1)`
    have p := pos_pow (g := g) n
    have low : (-1) * (g : ℤ) ^ n < a n * (g : ℤ) ^ n := by
      linarith [ha n, rem_nonneg x (n + 1), rem_lt x n]
    have high : a n * (g : ℤ) ^ n < g * (g : ℤ) ^ n := by
      have := rem_lt x (n + 1)
      rw [pow_succ'] at this
      linarith [ha n, rem_nonneg x n]
    have := lt_of_mul_lt_mul_right low p.le
    exact ⟨by omega, lt_of_mul_lt_mul_right high p.le⟩
  · induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ← ih, ← ha n]; ring
  · exact mul_right_cancel₀ (pos_pow n).ne' ((hb.succ n).symm.trans (ha n))

theorem sum_digits_nonneg {a : ℕ → ℤ} (h : Digits g a) (n : ℕ) :
    0 ≤ ∑ i ∈ range n, a i * (g : ℤ) ^ i :=
  sum_nonneg fun i _ => mul_nonneg (h i).1 (pos_pow i).le

/-- `a₀ + a₁ g + ⋯ ≤ (g - 1) (1 + g + ⋯ + g ^ (n - 1)) = g ^ n - 1`. -/
theorem sum_digits_lt {a : ℕ → ℤ} (h : Digits g a) (n : ℕ) :
    ∑ i ∈ range n, a i * (g : ℤ) ^ i < (g : ℤ) ^ n := by
  have : ∑ i ∈ range n, a i * (g : ℤ) ^ i ≤ (∑ i ∈ range n, (g : ℤ) ^ i) * (g - 1) := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by have := (h i).2; omega) (pos_pow i).le
  rw [geom_sum_mul] at this
  omega

/-- Step 2. Every sequence of digits belongs to exactly one `g`-adic integer. -/
theorem step2 {a : ℕ → ℤ} (h : Digits g a) : ∃! x : Adic g, IsExpansion x a := by
  let r : ℕ → ℤ := fun n => ∑ i ∈ range n, a i * (g : ℤ) ^ i
  have fit : ∀ n, r (n + 1) ≡ r n [ZMOD (g : ℤ) ^ n] := fun n =>
    (Int.modEq_iff_dvd.mpr ⟨a n, by simp only [r]; rw [sum_range_succ]; ring⟩).symm
  have hr : ∀ n, rem (mk r fit) n = r n := fun n =>
    rem_mk (r := r) (sum_digits_nonneg h n) (sum_digits_lt h n)
  exact ⟨mk r fit, ⟨h, hr⟩, fun y hy => ext_rem fun n => (hy.2 n).trans (hr n).symm⟩

/-- If the remainders from place `N` on are those of `c`, then `x = c`. -/
theorem eq_int {x : Adic g} {c : ℤ} (N : ℕ) (h : ∀ n ≥ N, rem x n ≡ c [ZMOD (g : ℤ) ^ n]) :
    x = c := ext_cls fun n => cls_of_le (le_max_left n N) <| by
  rw [← cast_rem, map_intCast]
  exact cast_eq_iff.mpr (h _ (le_max_right n N))

/-- Some power of `g` is greater than `c`, and so are all later ones. -/
theorem large (g : ℕ) [g.AtLeastTwo] (c : ℤ) : ∃ N, ∀ n ≥ N, c < (g : ℤ) ^ n := by
  have h2 := two_le (g := g)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt c (by omega : (1 : ℤ) < g)
  exact ⟨N, fun n hn => hN.trans_le (pow_le_pow_right₀ (by omega) hn)⟩

/-- Step 3. The digits are `0` from some place on exactly if `x` is an integer `c ≥ 0`. -/
theorem step3 {x : Adic g} {a : ℕ → ℤ} (h : IsExpansion x a) :
    (∃ c : ℤ, 0 ≤ c ∧ x = c) ↔ ∃ N, ∀ k ≥ N, a k = 0 := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨N, hN⟩ := large g c
    have r : ∀ n ≥ N, rem (c : Adic g) n = c := fun n hn => rem_eq (map_intCast _ _) hc (hN n hn)
    refine ⟨N, fun n hn => ?_⟩
    have := h.succ n
    rw [r n hn, r (n + 1) (by omega), sub_self] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (pos_pow n).ne'
  · rintro ⟨N, hN⟩
    refine ⟨rem x N, rem_nonneg x N, eq_int N fun n hn => ?_⟩
    have : rem x n = rem x N := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => have := h.succ n; rw [hN n hn, zero_mul] at this; omega
    rw [this]

/-- Step 4. The digits are `g - 1` from some place on exactly if `x` is a negative integer. -/
theorem step4 {x : Adic g} {a : ℕ → ℤ} (h : IsExpansion x a) :
    (∃ c : ℤ, c < 0 ∧ x = c) ↔ ∃ N, ∀ k ≥ N, a k = g - 1 := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨d, rfl⟩ : ∃ d, c = -d := ⟨-c, by ring⟩
    obtain ⟨N, hN⟩ := large g d
    have r : ∀ n ≥ N, rem ((-d : ℤ) : Adic g) n = (g : ℤ) ^ n - d := fun n hn =>
      rem_eq ((map_intCast _ _).trans (cast_eq_iff.mpr (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)))
        (by have := hN n hn; omega) (by omega)
    refine ⟨N, fun n hn => mul_right_cancel₀ (pos_pow (g := g) n).ne' ?_⟩
    rw [← h.succ n, r n hn, r (n + 1) (by omega)]
    ring
  · rintro ⟨N, hN⟩
    refine ⟨rem x N - (g : ℤ) ^ N, by have := rem_lt x N; omega, eq_int N fun n hn => ?_⟩
    have : rem x n = rem x N + (g : ℤ) ^ n - (g : ℤ) ^ N := by
      induction n, hn using Nat.le_induction with
      | base => ring
      | succ n hn ih =>
        have := h.succ n
        rw [hN n hn] at this
        rw [pow_succ]
        linarith
    rw [this]
    exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩

/-- Certifies `nt.digits.expansion.proof`: parts (a), (b), (c) of `nt.digits.expansion`, for every
base `g ≥ 2`. -/
theorem expansion (g : ℕ) [g.AtLeastTwo] :
    ((∀ x : Adic g, ∃! a : ℕ → ℤ, IsExpansion x a) ∧
      ∀ a : ℕ → ℤ, Digits g a → ∃! x : Adic g, IsExpansion x a) ∧
    (∀ (x : Adic g) (a : ℕ → ℤ), IsExpansion x a →
      ((∃ c : ℤ, 0 ≤ c ∧ x = c) ↔ ∃ N, ∀ k ≥ N, a k = 0)) ∧
    (∀ (x : Adic g) (a : ℕ → ℤ), IsExpansion x a →
      ((∃ c : ℤ, c < 0 ∧ x = c) ↔ ∃ N, ∀ k ≥ N, a k = g - 1)) :=
  ⟨⟨step1, fun _ => step2⟩, fun _ _ => step3, fun _ _ => step4⟩

/-- The example of the statement: `-1 = … 999` in base ten. -/
theorem minus_one : IsExpansion (-1 : Adic 10) fun _ => 9 := by
  refine ⟨fun _ => by norm_num, fun n => ?_⟩
  have s : ∑ i ∈ range n, (9 : ℤ) * ((10 : ℕ) : ℤ) ^ i = ((10 : ℕ) : ℤ) ^ n - 1 := by
    rw [← mul_sum, ← geom_sum_mul]
    push_cast
    ring
  rw [s]
  have p := pos_pow (g := 10) n
  refine rem_eq ?_ (by omega) (by omega)
  rw [map_neg, map_one, show (-1 : ZMod (10 ^ n)) = ((-1 : ℤ) : ZMod (10 ^ n)) by simp]
  exact cast_eq_iff.mpr (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)

end Arche.Lessons.First.W8Digits.Expansion
