import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Finite.Basic
import Arche.Lessons.First.W8Digits.Expansion

/-! # The same block of digits to the left and to the right

A block of `k` digits is written `b (k - 1) … b 1 b 0`, so its value is `B = ∑ b j * 10 ^ j`.
Repeated to the left it gives the digit `b (i % k)` at the place `i`. Repeated to the right after
the point it gives the digit `b (k - 1 - i % k)` at the place `i + 1`. -/

namespace Arche.Lessons.First.W8Digits.LeftAndRight

open Arche.Lessons.First.W8Digits.System Arche.Lessons.First.W8Digits.Expansion Finset Filter

/-- The value of a block of `k` digits. -/
def value (b : ℕ → ℤ) (k : ℕ) : ℤ := ∑ j ∈ range k, b j * 10 ^ j

/-- The digits to the right: `c` are digits, not nines from some place on, and the series
`∑ c i / 10 ^ (i + 1)` has the sum `s`. -/
def IsDecimal (s : ℝ) (c : ℕ → ℤ) : Prop :=
  (∀ i, 0 ≤ c i ∧ c i < 10) ∧ HasSum (fun i => (c i : ℝ) / 10 ^ (i + 1)) s ∧
    ¬ ∃ N, ∀ i ≥ N, c i = 9

/-- Step 1. There are `k ≥ 1` and `B` with `d B = 10 ^ k - 1` and `0 < B < 10 ^ k`; one can take
`k = φ(d)`. -/
theorem step1 {d : ℕ} (hd : 2 ≤ d) (h : d.Coprime 10) :
    ∃ k ≥ 1, ∃ B : ℕ, d * B = 10 ^ k - 1 ∧ 0 < B ∧ B < 10 ^ k := by
  have e : 10 ^ d.totient ≡ 1 [MOD d] := Nat.ModEq.pow_totient h.symm
  have hk : 1 ≤ d.totient := Nat.totient_pos.mpr (by omega)
  have big : 10 ^ 1 ≤ 10 ^ d.totient := Nat.pow_le_pow_right (by norm_num) hk
  obtain ⟨B, hB⟩ := (Nat.modEq_iff_dvd' (by omega)).mp e.symm
  refine ⟨d.totient, hk, B, hB.symm, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos B with rfl | h
    · omega
    · exact h
  · have : 1 * B ≤ d * B := Nat.mul_le_mul_right B (by omega)
    omega

/-- `B < 10 ^ k` is written with exactly `k` decimal digits, with zeros in front if necessary. -/
theorem block (B : ℕ) : ∃ b : ℕ → ℤ, (∀ j, 0 ≤ b j ∧ b j < 10) ∧
    ∀ k, value b k = ((B % 10 ^ k : ℕ) : ℤ) := by
  refine ⟨fun j => ((B / 10 ^ j % 10 : ℕ) : ℤ), fun j => by dsimp only; omega, fun k => ?_⟩
  rw [value]
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ]
    push_cast
    ring

variable {b : ℕ → ℤ} {k : ℕ}

theorem place (j : ℕ) {i : ℕ} (hi : i < k) : (j * k + i) % k = i := by
  rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hi]

/-- The first `j` blocks to the right are the first `j` terms of the geometric series. -/
theorem right_blocks (j : ℕ) :
    ∑ i ∈ range (j * k), (b (k - 1 - i % k) : ℝ) / 10 ^ (i + 1) =
      ∑ m ∈ range j, (value b k : ℝ) / 10 ^ k * (1 / 10 ^ k) ^ m := by
  have one : ∑ i ∈ range k, (b (k - 1 - i) : ℝ) / 10 ^ (i + 1) = (value b k : ℝ) / 10 ^ k := by
    rw [value, ← sum_range_reflect]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [show k - 1 - (k - 1 - i) = i by omega]
    rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add]
    congr 2
    omega
  induction j with
  | zero => simp
  | succ j ih =>
    rw [add_mul, one_mul, sum_range_add, sum_range_succ, ih, ← one, sum_mul]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [place j (mem_range.mp hi), one_div, inv_pow, ← pow_mul, ← div_eq_mul_inv,
      div_div, ← pow_add]
    congr 2
    ring

/-- Step 2. Repeated to the right, the block gives `1 / d`. -/
theorem step2 {d : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hb : ∀ j, 0 ≤ b j ∧ b j < 10)
    (h : d * value b k = 10 ^ k - 1) : IsDecimal (1 / d) fun i => b (k - 1 - i % k) := by
  have big : (10 : ℝ) ≤ 10 ^ k := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hk
  refine ⟨fun i => hb _, ?_, ?_⟩
  · have nonneg : ∀ i, 0 ≤ (b (k - 1 - i % k) : ℝ) / 10 ^ (i + 1) := fun i =>
      div_nonneg (by exact_mod_cast (hb _).1) (by positivity)
    -- the series of the digits converges
    have s : Summable fun i => (b (k - 1 - i % k) : ℝ) / 10 ^ (i + 1) := by
      refine Summable.of_nonneg_of_le nonneg (fun i => ?_)
        (summable_geometric_of_lt_one (r := (1 : ℝ) / 10) (by norm_num) (by norm_num))
      have : (b (k - 1 - i % k) : ℝ) ≤ 10 := by exact_mod_cast (hb _).2.le
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 10) i]
    -- the geometric series `B / 10 ^ k + B / 10 ^ (2 k) + ⋯ = B / (10 ^ k - 1) = 1 / d`
    have g := (hasSum_geometric_of_lt_one (r := 1 / (10 : ℝ) ^ k) (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith)).mul_left ((value b k : ℝ) / 10 ^ k)
    have hR : (d : ℝ) * value b k = 10 ^ k - 1 := by exact_mod_cast h
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have val : (value b k : ℝ) / 10 ^ k * (1 - 1 / 10 ^ k)⁻¹ = 1 / d := by
      have h1 : (10 : ℝ) ^ k - 1 ≠ 0 := by linarith
      have h2 : (10 : ℝ) ^ k ≠ 0 := by positivity
      have h3 : (1 : ℝ) - 1 / 10 ^ k = (10 ^ k - 1) / 10 ^ k := by field_simp
      rw [h3, inv_div, div_mul_div_cancel₀ h2, div_eq_div_iff h1 hd0]
      linarith
    rw [val] at g
    have sub : Tendsto (fun j => j * k) atTop atTop := tendsto_id.atTop_mul_const' (by omega)
    have t := s.hasSum.tendsto_sum_nat.comp sub
    have := tendsto_nhds_unique (t.congr fun j => right_blocks j) g.tendsto_sum_nat
    exact this ▸ s.hasSum
  · -- the block does not consist of nines only, because `B < 10 ^ k - 1`
    rintro ⟨N, hN⟩
    have nine : ∀ j < k, b j = 9 := fun j hj => by
      have := hN (N * k + (k - 1 - j)) (by nlinarith)
      simp only [place N (by omega : k - 1 - j < k)] at this
      rwa [show k - 1 - (k - 1 - j) = j by omega] at this
    have all : value b k = 10 ^ k - 1 := by
      rw [value, sum_congr rfl fun j hj => by rw [nine j (mem_range.mp hj)], ← mul_sum,
        ← geom_sum_mul]
      ring
    have : (10 : ℤ) ≤ 10 ^ k := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 10) hk
    rw [all] at h
    have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith

/-- The remainder of `y` modulo `10 ^ (j k)` consists of `j` blocks. -/
theorem left_blocks {y : Adic 10} (hy : IsExpansion y fun i => b (i % k)) (j : ℕ) :
    rem y (j * k) = value b k * ∑ m ∈ range j, (10 ^ k) ^ m := by
  rw [hy.2]
  push_cast
  induction j with
  | zero => simp
  | succ j ih =>
    rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ, mul_add, value, sum_mul _ _ (_ ^ j)]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [place j (mem_range.mp hi), pow_add, ← pow_mul, mul_comm j k]
    ring

/-- Step 3. Repeated to the left, the block gives a number `y` with `d y = -1`. -/
theorem step3 {d : ℕ} (hk : 1 ≤ k) (h : d * value b k = 10 ^ k - 1) {y : Adic 10}
    (hy : IsExpansion y fun i => b (i % k)) : (d : Adic 10) * y = -1 := by
  -- `d y ≡ 10 ^ (j k) - 1 ≡ -1` modulo `10 ^ (j k)`
  have blocks : ∀ j, cls (j * k) ((d : Adic 10) * y) = cls (j * k) (-1) := fun j => by
    have e : d * rem y (j * k) = 10 ^ (j * k) - 1 := by
      rw [left_blocks hy, ← mul_assoc, h, mul_comm, geom_sum_mul, ← pow_mul, mul_comm k j]
    have c : ((d * rem y (j * k) : ℤ) : ZMod (10 ^ (j * k))) = ((-1 : ℤ) : ZMod (10 ^ (j * k))) :=
      cast_eq_iff.mpr (by rw [e]; exact Int.modEq_iff_dvd.mpr ⟨-1, by push_cast; ring⟩)
    push_cast at c
    rw [cast_rem] at c
    rw [map_mul, map_natCast, c, map_neg, map_one]
  exact ext_cls fun n => cls_of_le (Nat.le_mul_of_pos_right n hk) (blocks n)

/-- The block `142857`, from the right. -/
def seventh : ℕ → ℤ := fun j => [7, 5, 8, 2, 4, 1].getD j 0

/-- Step 4. For `d = 7` one can take `k = 6` and `B = 142857`. -/
theorem step4 : value seventh 6 = 142857 ∧ (7 : ℤ) * 142857 = 999999 := by decide

/-- Certifies `x.nt.digits.left-and-right.solution`. (a) There is exactly one number
`x = …142857 142857`, and `7 x = -1`; the first conjunct is the expansion of `1/7` in the problem.
(b) For `d ≥ 2` coprime to `10` there is a block that gives `1 / d` to the right and a number `y`
with `d y = -1` to the left. -/
theorem left_and_right :
    (IsDecimal (1 / 7) (fun i => seventh (5 - i % 6)) ∧
      (∃! x : Adic 10, IsExpansion x fun i => seventh (i % 6)) ∧
      ∀ x : Adic 10, IsExpansion x (fun i => seventh (i % 6)) → 7 * x = -1) ∧
    ∀ d : ℕ, 2 ≤ d → d.Coprime 10 → ∃ k ≥ 1, ∃ b : ℕ → ℤ, (∀ j, 0 ≤ b j ∧ b j < 10) ∧
      IsDecimal (1 / d) (fun i => b (k - 1 - i % k)) ∧
      ∃ y : Adic 10, IsExpansion y (fun i => b (i % k)) ∧ (d : Adic 10) * y = -1 := by
  constructor
  · have v : ((7 : ℕ) : ℤ) * value seventh 6 = 10 ^ 6 - 1 := by rw [step4.1]; norm_num
    have dig : ∀ j, 0 ≤ seventh j ∧ seventh j < 10 := by
      intro j
      rcases lt_or_ge j 6 with h | h
      · interval_cases j <;> decide
      · rw [show seventh j = 0 from List.getD_eq_getElem?_getD.trans (by
          rw [List.getElem?_eq_none (by simpa using h)]; rfl)]
        norm_num
    refine ⟨by simpa using step2 (d := 7) (by norm_num) (by norm_num) dig v,
      Expansion.step2 fun i => dig _, fun x hx => by simpa using step3 (d := 7) (by norm_num) v hx⟩
  · intro d hd hc
    obtain ⟨k, hk, B, hB, -, lt⟩ := step1 hd hc
    obtain ⟨b, hb, val⟩ := block B
    have v : (d : ℤ) * value b k = 10 ^ k - 1 := by
      rw [val, Nat.mod_eq_of_lt lt]
      have : d * B + 1 = 10 ^ k := by have := Nat.one_le_pow k 10 (by norm_num); omega
      have : (d : ℤ) * B + 1 = 10 ^ k := by exact_mod_cast this
      linarith
    obtain ⟨y, hy, -⟩ := Expansion.step2 (g := 10) (a := fun i => b (i % k)) fun i => hb _
    exact ⟨k, hk, b, hb, step2 hd hk hb v, y, hy, step3 hk v hy⟩

end Arche.Lessons.First.W8Digits.LeftAndRight
