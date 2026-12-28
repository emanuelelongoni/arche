import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace Arche.Developments.WhoPays.Claim1

open Filter Topology

/-!
Certificate for the claim `m1` of `dev.nt.places.approximation.who-pays`, stated in the opening, in
the pause on the three wishes, in the note on small fractions and in "A world for each size".

`padicNorm p x` is the size of the fraction `x` at the prime `p`, and `|x|` is the usual size.
-/

/-- 5 is a prime number. -/
local instance fact_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- 41 is a prime number. -/
local instance fact_41 : Fact (Nat.Prime 41) := ⟨by norm_num⟩

/-- If the integers `a` and `b` are not divisible by `p`, then `p ^ v * (a / b)` has the size
`p ^ (-v)` at `p`. -/
theorem size (p : ℕ) [Fact p.Prime] (v a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    padicNorm p ((p : ℚ) ^ v * (a / b)) = (p : ℚ) ^ (-v) := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [padicNorm.mul, padicNorm.div, (padicNorm.int_eq_one_iff a).2 ha,
    (padicNorm.int_eq_one_iff b).2 hb, padicNorm.eq_zpow_of_ne_zero (zpow_ne_zero _ hp),
    padicValRat.zpow, padicValRat.self (Fact.out : p.Prime).one_lt]
  simp

/-- The fraction `16 ^ n / (16 ^ n + 5 ^ n)`. -/
def x (n : ℕ) : ℚ := 16 ^ n / (16 ^ n + 5 ^ n)

/-- The distance of `x n` from 1. -/
theorem one_sub_x (n : ℕ) : 1 - x n = 5 ^ n / (16 ^ n + 5 ^ n) := by
  have : (16 : ℚ) ^ n + 5 ^ n ≠ 0 := by positivity
  unfold x
  field_simp
  ring

/-- For `n ≥ 1` the number `16 ^ n + 5 ^ n` is odd. -/
theorem not_two_dvd {n : ℕ} (hn : 1 ≤ n) : ¬ ((2 : ℕ) : ℤ) ∣ 16 ^ n + 5 ^ n := by
  intro h
  have h1 : ((2 : ℕ) : ℤ) ∣ 16 ^ n := dvd_pow (by norm_num) (by omega)
  have h2 := (Nat.prime_iff_prime_int.1 Nat.prime_two).dvd_of_dvd_pow ((dvd_add_right h1).1 h)
  norm_num at h2

/-- For `n ≥ 1` the number `16 ^ n + 5 ^ n` is not divisible by 5. -/
theorem not_five_dvd {n : ℕ} (hn : 1 ≤ n) : ¬ ((5 : ℕ) : ℤ) ∣ 16 ^ n + 5 ^ n := by
  intro h
  have h1 : ((5 : ℕ) : ℤ) ∣ 5 ^ n := dvd_pow (by norm_num) (by omega)
  have h2 := (Nat.prime_iff_prime_int.1 Nat.prime_five).dvd_of_dvd_pow ((dvd_add_left h1).1 h)
  norm_num at h2

/-- The size of `x n` at 2. -/
theorem size_two {n : ℕ} (hn : 1 ≤ n) : padicNorm 2 (x n) = 2 ^ (-(4 * n : ℤ)) := by
  have h := size 2 (4 * n) 1 (16 ^ n + 5 ^ n) (by norm_num) (not_two_dvd hn)
  have h2 : ((2 : ℕ) : ℚ) = 2 := by norm_num
  rw [h2] at h
  rw [← h]
  congr 1
  have : (2 : ℚ) ^ (4 * n : ℤ) = 16 ^ n := by
    rw [zpow_mul, zpow_natCast]
    norm_num
  rw [this]
  unfold x
  push_cast
  ring

/-- The size of `1 - x n` at 5. -/
theorem size_five {n : ℕ} (hn : 1 ≤ n) : padicNorm 5 (1 - x n) = 5 ^ (-(n : ℤ)) := by
  have h := size 5 n 1 (16 ^ n + 5 ^ n) (by norm_num) (not_five_dvd hn)
  have h5 : ((5 : ℕ) : ℚ) = 5 := by norm_num
  rw [h5] at h
  rw [← h, one_sub_x]
  congr 1
  push_cast
  rw [zpow_natCast]
  ring

/-- The usual size of `1 - x n`. -/
theorem size_usual (n : ℕ) : |1 - x n| < (5 / 16) ^ n := by
  rw [one_sub_x, abs_of_pos (by positivity), div_pow]
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (lt_add_of_pos_right _ (by positivity))

/-- The size of `2 ^ n / (1 + 2 ^ n)` at 2 is `(1 / 2) ^ n` for `n ≥ 1`. -/
theorem size_geometric {n : ℕ} (hn : 1 ≤ n) :
    padicNorm 2 ((2 : ℚ) ^ n / (1 + 2 ^ n)) = (1 / 2) ^ n := by
  have hd : ¬ ((2 : ℕ) : ℤ) ∣ 1 + 2 ^ n := by
    intro h
    have h1 : ((2 : ℕ) : ℤ) ∣ 2 ^ n := dvd_pow (by norm_num) (by omega)
    have h2 := (dvd_add_left h1).1 h
    norm_num at h2
  have h := size 2 n 1 (1 + 2 ^ n) (by norm_num) hd
  rw [Nat.cast_two] at h
  rw [one_div, inv_pow, ← zpow_natCast (2 : ℚ) n, ← zpow_neg, ← h]
  congr 1
  push_cast
  rw [zpow_natCast]
  ring

/-- The claim `m1`. -/
theorem certificate :
    -- the sizes of 1024/1025 and of its distance from 1
    (padicNorm 2 (1024 / 1025) = 1 / 1024 ∧ padicNorm 5 (1024 / 1025) = 25 ∧
      padicNorm 41 (1024 / 1025) = 41 ∧
      |(1 : ℚ) - 1024 / 1025| = 1 / 1025 ∧ padicNorm 5 (1 - 1024 / 1025) = 25) ∧
    -- the fractions `16 ^ n / (16 ^ n + 5 ^ n)`
    (∀ n : ℕ, 1 ≤ n →
      padicNorm 2 ((16 : ℚ) ^ n / (16 ^ n + 5 ^ n)) = 2 ^ (-(4 * n : ℤ)) ∧
      padicNorm 5 (1 - (16 : ℚ) ^ n / (16 ^ n + 5 ^ n)) = 5 ^ (-(n : ℤ)) ∧
      |1 - (16 : ℚ) ^ n / (16 ^ n + 5 ^ n)| < (5 / 16) ^ n) ∧
    |1 - (16 : ℚ) ^ 6 / (16 ^ 6 + 5 ^ 6)| < 1 / 1000 ∧
    -- the fraction 32768/32793
    (padicNorm 2 (32768 / 32793) = 2 ^ (-15 : ℤ) ∧ (1 : ℚ) - 32768 / 32793 = 25 / 32793 ∧
      (25 : ℚ) / 32793 < 1 / 1000 ∧ padicNorm 5 (1 - 32768 / 32793) = 1 / 25) ∧
    -- `2 ^ n / (1 + 2 ^ n)` converges to 1 in the usual sense and to 0 in the sense of 2
    Tendsto (fun n : ℕ => (2 : ℚ) ^ n / (1 + 2 ^ n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => padicNorm 2 ((2 : ℚ) ^ n / (1 + 2 ^ n) - 0)) atTop (𝓝 0) := by
  have half : Tendsto (fun n : ℕ => (1 / 2 : ℚ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun n hn =>
    ⟨size_two hn, size_five hn, size_usual n⟩, ?_, ⟨?_, by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
  · have h := size 2 10 1 1025 (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  · have h := size 5 (-2) 1024 41 (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  · have h := size 41 (-1) 1024 25 (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  · rw [abs_of_pos] <;> norm_num
  · have h := size 5 (-2) 1 41 (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  · rw [abs_of_pos] <;> norm_num
  · have h := size 2 15 1 32793 (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  · have h := size 5 2 1 32793 (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  · have h : Tendsto (fun n : ℕ => 1 / (1 + (1 / 2 : ℚ) ^ n)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add half) (by norm_num)
    rw [add_zero, div_one] at h
    refine h.congr fun n => ?_
    rw [one_div_pow]
    field_simp
    ring
  · refine half.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [sub_zero, size_geometric hn]

end Arche.Developments.WhoPays.Claim1
