import Arche.Lessons.Next.N14Orbits.Shared
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

/-! A computer doubles one tenth (lane n14). -/

namespace Arche.Lessons.Next.N14Orbits.EgTenth

open Shared

/-- Doubling modulo `1`, on the numbers from `0` to `1`: double, and take away the whole part. -/
noncomputable def D (t : ℝ) : ℝ := Int.fract (2 * t)

/-- The numbers of ordinary floating point arithmetic: `k · 2^e` with at most `53` binary digits in
`k` and an exponent between `-1074` and `971`. -/
def Stored (t : ℝ) : Prop :=
  ∃ k e : ℤ, |k| < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971 ∧ t = k * (2 : ℝ) ^ e

/-- The number in the place of `1/10`. -/
noncomputable def y : ℝ := 3602879701896397 / 2 ^ 55

theorem D_iterate {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (n : ℕ) : D^[n] t = Int.fract (2 ^ n * t) := by
  induction n with
  | zero => simpa using (Int.fract_eq_self.mpr ⟨h0, h1⟩).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, D, Int.fract_eq_fract]
    refine ⟨-(2 * ⌊2 ^ n * t⌋), ?_⟩
    have := Int.self_sub_floor (2 ^ n * t)
    rw [← this]
    push_cast
    ring

/-! ### The true orbit -/

theorem D_low {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1 / 2) : D t = 2 * t :=
  Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

theorem D_high {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t < 1) : D t = 2 * t - 1 := by
  rw [D, Int.fract_eq_iff]
  exact ⟨by linarith, by linarith, 1, by push_cast; ring⟩

theorem tenth_steps : D (1 / 10) = 1 / 5 ∧ D (1 / 5) = 2 / 5 ∧ D (2 / 5) = 4 / 5 ∧
    D (4 / 5) = 3 / 5 ∧ D (3 / 5) = 1 / 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [D_low] <;> norm_num
  · rw [D_low] <;> norm_num
  · rw [D_low] <;> norm_num
  · rw [D_high] <;> norm_num
  · rw [D_high] <;> norm_num

/-- The four values of the cycle. -/
noncomputable def val : ℕ → ℝ
  | 0 => 1 / 5
  | 1 => 2 / 5
  | 2 => 4 / 5
  | _ => 3 / 5

theorem tenth_orbit (n : ℕ) : D^[n + 1] (1 / 10) = val (n % 4) := by
  obtain ⟨a, b, c, d, e⟩ := tenth_steps
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases this with h | h | h | h
    · rw [h, show (n + 1) % 4 = 1 by omega]; exact b
    · rw [h, show (n + 1) % 4 = 2 by omega]; exact c
    · rw [h, show (n + 1) % 4 = 3 by omega]; exact d
    · rw [h, show (n + 1) % 4 = 0 by omega]; exact e

theorem val_inj {i j : ℕ} (hi : i < 4) (hj : j < 4) (h : val i = val j) : i = j := by
  interval_cases i <;> interval_cases j <;> first | rfl | (norm_num [val] at h)

theorem val_ne {i : ℕ} (hi : i < 4) : (1 / 10 : ℝ) ≠ val i := by
  interval_cases i <;> norm_num [val]

/-- The true orbit has a tail of length `1` and a cycle of length `4`. -/
theorem tenth_tail_cycle : TailCycle D (1 / 10) 1 4 := by
  refine ⟨by norm_num, fun i j ij => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rcases i with _ | i
  · constructor
    · intro h
      rw [tenth_orbit] at h
      exact absurd h (val_ne (Nat.mod_lt _ (by norm_num)))
    · intro h
      omega
  · rw [tenth_orbit, tenth_orbit]
    constructor
    · intro h
      have := val_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) h
      omega
    · intro h
      rw [show i % 4 = j % 4 by omega]

/-! ### The stored number -/

/-- The error at the start: `y` is too large by `1/(5 · 2^55)`. -/
theorem error : 1 / 10 - y = -(1 / (5 * 2 ^ 55)) := by norm_num [y]

theorem y_stored : Stored y := by
  refine ⟨3602879701896397, -55, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [y, zpow_neg]
  norm_num

/-- Among the multiples of `2^(-56)` the number `y` is the only nearest one to `1/10`. -/
theorem nearest_multiple (k : ℤ) (ne : (k : ℝ) / 2 ^ 56 ≠ y) :
    |1 / 10 - y| < |1 / 10 - (k : ℝ) / 2 ^ 56| := by
  have k' : k ≤ 7205759403792793 ∨ 7205759403792795 ≤ k := by
    by_contra h
    have : k = 7205759403792794 := by omega
    apply ne
    rw [this, y]
    norm_num
  rw [error, abs_neg, abs_of_pos (by positivity)]
  rcases k' with h | h
  · have h' : (k : ℝ) ≤ 7205759403792793 := by exact_mod_cast h
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    have : (k : ℝ) / 2 ^ 56 ≤ 7205759403792793 / 2 ^ 56 := by gcongr
    refine lt_of_lt_of_le ?_ (sub_le_sub_left this _)
    norm_num
  · have h' : (7205759403792795 : ℝ) ≤ k := by exact_mod_cast h
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    have : (7205759403792795 : ℝ) / 2 ^ 56 ≤ k / 2 ^ 56 := by gcongr
    refine lt_of_lt_of_le ?_ (neg_le_neg (sub_le_sub_left this _))
    norm_num

/-- `y` is the only stored number nearest to `1/10`. -/
theorem nearest_stored {z : ℝ} (hz : Stored z) (ne : z ≠ y) : |1 / 10 - y| < |1 / 10 - z| := by
  obtain ⟨k, e, hk, -, -, rfl⟩ := hz
  rcases le_or_gt (-56) e with h | h
  · -- a multiple of `2^(-56)`
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ e + 56)
    have eq : (k : ℝ) * 2 ^ e = ((k * 2 ^ a : ℤ) : ℝ) / 2 ^ 56 := by
      rw [show e = (a : ℤ) - 56 by omega, zpow_sub₀ two_ne_zero, zpow_natCast]
      push_cast
      rw [mul_div_assoc]
      norm_cast
    rw [eq] at ne ⊢
    exact nearest_multiple _ ne
  · -- a number less than `1/16`
    have small : (2 : ℝ) ^ e ≤ 2 ^ (-57 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
    have hk' : (k : ℝ) ≤ 2 ^ 53 := by exact_mod_cast (le_abs_self k).trans hk.le
    have : (k : ℝ) * 2 ^ e ≤ 1 / 16 := by
      calc (k : ℝ) * 2 ^ e ≤ 2 ^ 53 * 2 ^ e := by gcongr
        _ ≤ 2 ^ 53 * 2 ^ (-57 : ℤ) := by gcongr
        _ = 1 / 16 := by rw [zpow_neg]; norm_num
    rw [error, abs_neg, abs_of_pos (by positivity)]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    refine lt_of_lt_of_le ?_ (sub_le_sub_left this _)
    norm_num

theorem y_range : 0 ≤ y ∧ y < 1 := by constructor <;> norm_num [y]

theorem y_end (n : ℕ) (h : 55 ≤ n) : D^[n] y = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [D_iterate y_range.1 y_range.2]
  have : (2 : ℝ) ^ (55 + m) * y = ((2 ^ m * 3602879701896397 : ℤ) : ℝ) := by
    rw [y, pow_add]
    push_cast
    field_simp
  rw [this, Int.fract_intCast]

/-- Before the time `55` the orbit of `y` is not at `0`, because the numerator is odd. -/
theorem y_before (n : ℕ) (h : n < 55) : D^[n] y ≠ 0 := by
  rw [D_iterate y_range.1 y_range.2]
  intro z
  rw [Int.fract_eq_iff] at z
  obtain ⟨-, -, k, hk⟩ := z
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h
  have p : (2 : ℝ) ^ n ≠ 0 := by positivity
  have e : (3602879701896397 : ℝ) = k * 2 ^ (m + 1) := by
    rw [sub_zero, y, hm, add_assoc, pow_add] at hk
    field_simp at hk
    linarith
  have e' : (3602879701896397 : ℤ) = k * 2 ^ (m + 1) := by exact_mod_cast e
  rw [pow_succ, ← mul_assoc] at e'
  omega

/-- The orbit of `y` has a tail of length `55` and then stays at one point. -/
theorem y_tail_cycle : TailCycle D y 55 1 := by
  refine ⟨le_rfl, fun i j ij => ⟨fun h => ⟨?_, one_dvd _⟩, fun h => ?_⟩⟩
  · by_contra lt
    have := congrArg D^[55 - j] h
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      y_end (55 - j + j) (by omega)] at this
    exact y_before _ (by omega) this
  · rw [y_end i h.1, y_end j (by omega)]

/-- Doubling and taking away `1` are carried out without error: the result can be stored again. -/
theorem exact_step {t : ℝ} (ht : Stored t) (h0 : 0 ≤ t) (h1 : t < 1) :
    Stored (2 * t) ∧ Stored (D t) := by
  rcases h0.eq_or_lt with rfl | pos
  · have : Stored 0 := ⟨0, 0, by norm_num, by norm_num, by norm_num, by simp⟩
    simpa [D] using this
  obtain ⟨k, e, hk, l, -, rfl⟩ := ht
  have p : (0 : ℝ) < 2 ^ e := by positivity
  have k0 : 0 < k := by
    have : (0 : ℝ) < k := pos_of_mul_pos_left pos p.le
    exact_mod_cast this
  have e0 : e < 0 := by
    by_contra h
    have a : (1 : ℝ) ≤ 2 ^ e := one_le_zpow₀ one_le_two (not_lt.mp h)
    have b : (1 : ℝ) ≤ k := by exact_mod_cast k0
    nlinarith
  have twice : 2 * ((k : ℝ) * 2 ^ e) = k * 2 ^ (e + 1) := by
    rw [zpow_add_one₀ two_ne_zero]; ring
  have S : Stored (2 * ((k : ℝ) * 2 ^ e)) := ⟨k, e + 1, hk, by omega, by omega, twice⟩
  refine ⟨S, ?_⟩
  rcases lt_or_ge ((k : ℝ) * 2 ^ e) (1 / 2) with h | h
  · rwa [D_low h0 h]
  · rw [D_high h h1]
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(e + 1))
    have inv : (2 : ℝ) ^ a * 2 ^ (e + 1) = 1 := by
      rw [show e + 1 = -(a : ℤ) by omega, zpow_neg, zpow_natCast]
      exact mul_inv_cancel₀ (by positivity)
    have q : (0 : ℝ) < 2 ^ (e + 1) := by positivity
    have le : (2 : ℤ) ^ a ≤ k := by
      have : (2 : ℝ) ^ a ≤ k := by
        refine le_of_mul_le_mul_right ?_ q
        rw [inv, ← twice]
        linarith
      exact_mod_cast this
    have a0 : (0 : ℤ) < 2 ^ a := by positivity
    refine ⟨k - 2 ^ a, e + 1, ?_, by omega, by omega, ?_⟩
    · rw [abs_of_nonneg (by omega)]
      rw [abs_of_pos k0] at hk
      omega
    · push_cast
      rw [sub_mul, inv, twice]

/-- Whatever stored number one starts with, the orbit is at `0` from some time on. -/
theorem stored_end {t : ℝ} (ht : Stored t) (h0 : 0 ≤ t) (h1 : t < 1) :
    ∃ N : ℕ, ∀ n ≥ N, D^[n] t = 0 := by
  obtain ⟨k, e, -, -, -, he⟩ := ht
  refine ⟨(-e).toNat, fun n hn => ?_⟩
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (n : ℤ) + e)
  rw [D_iterate h0 h1]
  have : (2 : ℝ) ^ n * t = ((k * 2 ^ a : ℤ) : ℝ) := by
    rw [he, mul_left_comm, ← zpow_natCast, ← zpow_add₀ two_ne_zero, ha]
    push_cast
    rfl
  rw [this, Int.fract_intCast]

/-- The error doubles in every step: at each time `n ≤ 55` the two orbits have, modulo `1`, the
distance `2^n |1/10 - y|`. -/
theorem error_doubles (n : ℕ) (h : n ≤ 55) :
    |D^[n] (1 / 10) - D^[n] y - round (D^[n] (1 / 10) - D^[n] y)| = 2 ^ n * |1 / 10 - y| := by
  rw [D_iterate (by norm_num) (by norm_num), D_iterate y_range.1 y_range.2]
  set s : ℝ := 2 ^ n * (1 / 10 - y) with hs
  have e : Int.fract ((2 : ℝ) ^ n * (1 / 10)) - Int.fract (2 ^ n * y) =
      s + ((⌊(2 : ℝ) ^ n * y⌋ - ⌊(2 : ℝ) ^ n * (1 / 10)⌋ : ℤ) : ℝ) := by
    rw [← Int.self_sub_floor, ← Int.self_sub_floor, hs]
    push_cast
    ring
  have b : (2 : ℝ) ^ n ≤ 2 ^ 55 := pow_le_pow_right₀ one_le_two h
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have small : -(1 / 5) ≤ s ∧ s ≤ 0 := by
    rw [hs, error]
    norm_num at b
    constructor <;> linarith
  have r : round s = 0 := round_eq_zero_iff.mpr ⟨by linarith [small.1], by linarith [small.2]⟩
  rw [e, round_add_intCast, r, zero_add, add_sub_cancel_right, hs, abs_mul, abs_of_pos p]

/-- `top.orbits.eg-tenth`: the true orbit of `1/10`, the stored number `y` and its orbit. -/
theorem eg_tenth :
    -- the true orbit
    (D (1 / 10) = 1 / 5 ∧ D (1 / 5) = 2 / 5 ∧ D (2 / 5) = 4 / 5 ∧ D (4 / 5) = 3 / 5 ∧
      D (3 / 5) = 1 / 5) ∧
    TailCycle D (1 / 10) 1 4 ∧
    -- the number in the place of `1/10`
    y = 3602879701896397 / 2 ^ 55 ∧ Odd 3602879701896397 ∧ Stored y ∧
    (∀ z, Stored z → z ≠ y → |1 / 10 - y| < |1 / 10 - z|) ∧
    (∀ k : ℤ, 2 ^ 52 ≤ k → k < 2 ^ 53 → |1 / 10 - y| ≤ |1 / 10 - (k : ℝ) / 2 ^ 56|) ∧
    -- the steps are exact
    (∀ t, Stored t → 0 ≤ t → t < 1 → Stored (2 * t) ∧ Stored (D t)) ∧
    -- the computed orbit
    TailCycle D y 55 1 ∧ (∀ n < 55, D^[n] y ≠ 0) ∧ (∀ n ≥ 55, D^[n] y = 0) ∧
    -- the error
    |1 / 10 - y| < 1 / 10 ^ 17 ∧
    (∀ n ≤ 55, |D^[n] (1 / 10) - D^[n] y - round (D^[n] (1 / 10) - D^[n] y)| =
      2 ^ n * |1 / 10 - y|) ∧
    -- every stored start ends at `0`
    (∀ t, Stored t → 0 ≤ t → t < 1 → ∃ N : ℕ, ∀ n ≥ N, D^[n] t = 0) := by
  refine ⟨tenth_steps, tenth_tail_cycle, rfl, by decide, y_stored, fun z => nearest_stored,
    fun k _ _ => ?_, fun t => exact_step, y_tail_cycle, y_before, y_end, ?_, error_doubles,
    fun t => stored_end⟩
  · by_cases h : (k : ℝ) / 2 ^ 56 = y
    · rw [h]
    · exact (nearest_multiple k h).le
  · rw [error, abs_neg, abs_of_pos (by positivity)]
    norm_num

end Arche.Lessons.Next.N14Orbits.EgTenth
