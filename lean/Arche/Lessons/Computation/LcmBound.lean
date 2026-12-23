import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic

/-!
Certificate for `nt.computation.lcm`: the least common multiple of `1, …, B` is at least
`2 ^ (B - 2)`, by the integral of `x ^ m * (1 - x) ^ m` over `[0, 1]`.
-/

namespace Arche.Lessons.Computation.LcmBound

open Finset intervalIntegral

/-- The least common multiple of `1, 2, …, B`. -/
def d (B : ℕ) : ℕ := (Icc 1 B).lcm id

lemma dvd_d {B v : ℕ} (h1 : 1 ≤ v) (h2 : v ≤ B) : v ∣ d B :=
  Finset.dvd_lcm (f := id) (mem_Icc.2 ⟨h1, h2⟩)

lemma d_dvd {B N : ℕ} (h : ∀ v, 1 ≤ v → v ≤ B → v ∣ N) : d B ∣ N :=
  Finset.lcm_dvd fun v hv => h v (mem_Icc.1 hv).1 (mem_Icc.1 hv).2

lemma d_pos (B : ℕ) : 0 < d B := by
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨v, hv, h0⟩ := Finset.lcm_eq_zero_iff.1 h
  have := (mem_Icc.1 hv).1
  simp only [id] at h0
  omega

/-- The integral of the proof. -/
noncomputable def I (m : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ m * (1 - x) ^ m

/-- Step 1, the expansion of the integral by the binomial theorem. -/
lemma expansion (m : ℕ) :
    I m = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (m.choose i) * (1 / ((m + i + 1 : ℕ) : ℝ)) := by
  have poly : ∀ x : ℝ, x ^ m * (1 - x) ^ m =
      ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (m.choose i) * x ^ (m + i) := by
    intro x
    rw [show (1 - x) = -x + 1 by ring, add_pow, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [neg_pow, one_pow, pow_add]
    ring
  rw [I, integral_congr fun x _ => poly x, integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_pow]
    simp
  · intro i _
    exact (by fun_prop : Continuous fun x : ℝ =>
      (-1 : ℝ) ^ i * (m.choose i) * x ^ (m + i)).intervalIntegrable _ _

/-- Step 1. The number `d * I` is an integer. -/
theorem step_one (m : ℕ) : ∃ c : ℤ, (d (2 * m + 1) : ℝ) * I m = c := by
  have quotient : ∀ i ∈ range (m + 1), ∃ c : ℤ, (d (2 * m + 1) : ℝ) *
      ((-1 : ℝ) ^ i * (m.choose i) * (1 / ((m + i + 1 : ℕ) : ℝ))) = c := by
    intro i hi
    rw [mem_range] at hi
    obtain ⟨w, hw⟩ := dvd_d (B := 2 * m + 1) (v := m + i + 1) (by omega) (by omega)
    refine ⟨(-1) ^ i * (m.choose i) * w, ?_⟩
    have ne : ((m + i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hw, Nat.cast_mul]
    field_simp
    push_cast
    ring
  choose! c hc using quotient
  refine ⟨∑ i ∈ range (m + 1), c i, ?_⟩
  rw [expansion, mul_sum, Int.cast_sum]
  exact sum_congr rfl hc

/-- Step 2. The integral is positive and at most `4 ^ (-m)`. -/
theorem step_two (m : ℕ) : 0 < I m ∧ I m ≤ (1 / 4) ^ m := by
  have int : IntervalIntegrable (fun x : ℝ => x ^ m * (1 - x) ^ m) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => x ^ m * (1 - x) ^ m).intervalIntegrable _ _
  constructor
  · refine intervalIntegral_pos_of_pos_on int (fun x hx => ?_) one_pos
    exact mul_pos (pow_pos hx.1 m) (pow_pos (sub_pos.2 hx.2) m)
  · have bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ m * (1 - x) ^ m ≤ (1 / 4) ^ m := by
      intro x hx
      rw [← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg hx.1 (sub_nonneg.2 hx.2)) ?_ m
      have square : x * (1 - x) = 1 / 4 - (x - 1 / 2) ^ 2 := by ring
      rw [square]
      linarith [sq_nonneg (x - 1 / 2)]
    have := integral_mono_on zero_le_one int (intervalIntegrable_const (c := (1 / 4 : ℝ) ^ m)) bound
    simpa [I] using this

/-- Step 3. The bound for odd `B = 2 m + 1`. -/
theorem step_three (m : ℕ) : 4 ^ m ≤ d (2 * m + 1) := by
  obtain ⟨c, hc⟩ := step_one m
  obtain ⟨pos, small⟩ := step_two m
  have dpos : (0 : ℝ) < d (2 * m + 1) := by exact_mod_cast d_pos _
  have cpos : (0 : ℝ) < c := hc ▸ mul_pos dpos pos
  have one_le : (1 : ℝ) ≤ c := by exact_mod_cast (by exact_mod_cast cpos : (0 : ℤ) < c)
  have h : (1 : ℝ) ≤ d (2 * m + 1) * (1 / 4) ^ m :=
    (one_le.trans_eq hc.symm).trans (mul_le_mul_of_nonneg_left small dpos.le)
  rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)] at h
  exact_mod_cast h

/-- `nt.computation.lcm.proof`, the case of an odd `B`. -/
theorem lcm_odd {B : ℕ} (hB : Odd B) : 2 ^ (B - 1) ≤ d B := by
  obtain ⟨m, rfl⟩ := hB
  have h := step_three m
  rwa [show 2 * m + 1 - 1 = 2 * m by omega, pow_mul]

/-- Step 4. The bound for even `B`: `d B` is a multiple of `d (B - 1)`. -/
theorem step_four {B : ℕ} (h1 : 1 ≤ B) (hB : Even B) : 2 ^ (B - 2) ≤ d B := by
  have odd : Odd (B - 1) := by
    obtain ⟨m, rfl⟩ := hB
    exact ⟨m - 1, by omega⟩
  have multiple : d (B - 1) ∣ d B := d_dvd fun v hv hv' => dvd_d hv (by omega)
  have h := lcm_odd odd
  rw [show B - 1 - 1 = B - 2 by omega] at h
  exact h.trans (Nat.le_of_dvd (d_pos B) multiple)

/-- `nt.computation.lcm.proof`, with a natural exponent (for `B = 1` this reads `1 ≤ 1`). -/
theorem lcm_nat {B : ℕ} (hB : 1 ≤ B) : 2 ^ (B - 2) ≤ d B := by
  rcases Nat.even_or_odd B with h | h
  · exact step_four hB h
  · exact (Nat.pow_le_pow_right two_pos (by omega)).trans (lcm_odd h)

/-- `nt.computation.lcm.proof`. Both bounds for the least common multiple of `1, …, B`; the exponent
`B - 2` is an integer, which is `-1` for `B = 1`. -/
theorem lcm_bound (B : ℕ) (hB : 1 ≤ B) :
    (2 : ℝ) ^ ((B : ℤ) - 2) ≤ ((Icc 1 B).lcm id : ℕ) ∧
      (Odd B → 2 ^ (B - 1) ≤ (Icc 1 B).lcm id) := by
  refine ⟨?_, lcm_odd⟩
  have h : ((2 : ℝ) ^ (B - 2) : ℝ) ≤ (d B : ℕ) := by exact_mod_cast lcm_nat hB
  refine le_trans ?_ h
  rw [← zpow_natCast]
  exact zpow_le_zpow_right₀ one_le_two (by omega)

/-- The example `B = 7` of the statement. -/
example : (Icc 1 7).lcm id = 420 := by decide

end Arche.Lessons.Computation.LcmBound
