import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Auxiliary facts for `nt.dedekind-zeta.finite-sums.proof`: the series of step 1 and the
rearrangements of step 3. -/

namespace Arche.Lessons.DedekindZeta.SharedFiniteSums
open Finset Filter
open scoped Topology
noncomputable section

section Fourier
open Complex

/-- Step 1, the series `∑ zⁿ/n` on the unit circle: Dirichlet's test, then Abel's theorem. -/
lemma log_series {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (hre : 0 < (1 - z).re) :
    Tendsto (fun N => ∑ n ∈ range N, z ^ n / n) atTop (𝓝 (-log (1 - z))) := by
  have ne : 1 - z ≠ 0 := sub_ne_zero.mpr h1.symm
  -- the sums `z + ⋯ + zⁿ` are bounded
  have bound (N : ℕ) : ‖∑ n ∈ range N, z ^ (n + 1)‖ ≤ 2 / ‖1 - z‖ := by
    have e : ∑ n ∈ range N, z ^ (n + 1) = z * (1 - z ^ N) / (1 - z) := by
      rw [eq_div_iff ne]
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, add_mul, ih]; ring
    rw [e, norm_div, norm_mul, hz, one_mul]
    gcongr
    calc ‖1 - z ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ N‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz]; norm_num
  have cau := (antitone_iff_forall_lt.mpr fun a b h => by
      have : (a : ℝ) < b := by exact_mod_cast h
      exact one_div_le_one_div_of_le (by positivity) (by linarith) :
      Antitone fun n : ℕ => 1 / ((n : ℝ) + 1)).cauchySeq_series_mul_of_tendsto_zero_of_bounded
    tendsto_one_div_add_atTop_nhds_zero_nat bound
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete cau
  have hl' : Tendsto (fun N => ∑ n ∈ range N, z ^ n / n) atTop (𝓝 l) := by
    refine (tendsto_add_atTop_iff_nat 1).mp (hl.congr fun N => ?_)
    rw [sum_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero]
    refine sum_congr rfl fun n _ => ?_
    rw [real_smul]; push_cast; ring
  -- Abel's theorem
  have abel := tendsto_map'_iff.mp (tendsto_tsum_powerSeries_nhdsWithin_lt hl')
  have slit : 1 - z ∈ slitPlane := .inl hre
  have right : Tendsto (fun r : ℝ => -log (1 - r * z)) (𝓝[<] 1) (𝓝 (-log (1 - z))) := by
    have c : ContinuousAt (fun r : ℝ => -log (1 - r * z)) 1 := by
      refine (ContinuousAt.clog (by fun_prop) (by simpa using slit)).neg
    have := c.tendsto
    simp only [ofReal_one, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have : l = -log (1 - z) := by
    refine tendsto_nhds_unique abel (right.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have lt : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, hz, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr.1]; exact hr.2
    rw [← (hasSum_taylorSeries_neg_log lt).tsum_eq]
    refine tsum_congr fun n => ?_
    simp only [mul_pow]; ring
  rwa [this] at hl'

/-- Step 1. -/
lemma sin_series {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    Tendsto (fun N => ∑ n ∈ range N, Real.sin (2 * Real.pi * (n + 1) * x) / (n + 1)) atTop
      (𝓝 (Real.pi * (1 / 2 - x))) := by
  have pi := Real.pi_pos
  have hs : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  let z : ℂ := exp ((2 * Real.pi * x : ℝ) * I)
  have key : 1 - z = ((2 * Real.sin (Real.pi * x) : ℝ) : ℂ) *
      (cos ((Real.pi * x - Real.pi / 2 : ℝ) : ℂ) + sin ((Real.pi * x - Real.pi / 2 : ℝ) : ℂ) * I) := by
    have c : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul, Real.cos_sq']; ring
    have s : Real.sin (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
    simp only [z]
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin, c, s,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    push_cast; ring
  have re : 0 < (1 - z).re := by
    rw [key, ← ofReal_cos, ← ofReal_sin, Real.cos_sub_pi_div_two]
    simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
    ring_nf; positivity
  have h := log_series (z := z) (norm_exp_ofReal_mul_I _) (by
    intro h; rw [h] at re; simp at re) re
  have h' := ((tendsto_add_atTop_iff_nat 1).mpr h)
  have him := (continuous_im.tendsto _).comp h'
  have val : (-log (1 - z)).im = Real.pi * (1 / 2 - x) := by
    rw [neg_im, log_im, key, arg_mul_cos_add_sin_mul_I (by positivity)
      ⟨by nlinarith, by nlinarith⟩]
    ring
  rw [val] at him
  refine him.congr fun N => ?_
  rw [Function.comp_apply, sum_range_succ', Nat.cast_zero, div_zero, add_zero, im_sum]
  refine sum_congr rfl fun n _ => ?_
  have : z ^ (n + 1) = exp ((2 * Real.pi * (n + 1) * x : ℝ) * I) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [this, show ((n + 1 : ℕ) : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im,
    exp_ofReal_mul_I_im]

end Fourier

section Rearrange
/-! Step 3: the rearrangements of `S = ∑ a χ(a)`, for a function `c` on the positive integers. -/
variable {m : ℕ}

/-- The numbers `1 ≤ a < m/2`. -/
def H (m : ℕ) : Finset ℕ := (Icc 1 (m - 1)).filter fun a => 2 * a < m

lemma mem_H {a : ℕ} : a ∈ H m ↔ 1 ≤ a ∧ 2 * a < m := by
  rw [H, mem_filter, mem_Icc]; omega

/-- The pairs `a, m - a`. -/
lemma pairs (f : ℕ → ℤ) (mid : ∀ a, 2 * a = m → f a = 0) :
    ∑ a ∈ Icc 1 (m - 1), f a = ∑ a ∈ H m, (f a + f (m - a)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not _ (fun a => 2 * a < m)]
  congr 1
  rw [← sum_filter_add_sum_filter_not _ (fun a => 2 * a = m)]
  rw [sum_eq_zero (fun a ha => mid a (mem_filter.mp ha).2), zero_add]
  refine sum_nbij' (fun a => m - a) (fun a => m - a) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_filter, mem_Icc, mem_H]
  · omega
  · omega
  · omega
  · omega
  · intro a ha; congr 1; omega

/-- For odd `m` the numbers `2a` and `m - 2a`. -/
lemma pairs_odd (f : ℕ → ℤ) (hm : m % 2 = 1) :
    ∑ a ∈ Icc 1 (m - 1), f a = ∑ a ∈ H m, (f (2 * a) + f (m - 2 * a)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not _ (fun a => a % 2 = 0)]
  congr 1
  · refine sum_nbij' (fun a => a / 2) (fun a => 2 * a) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [mem_filter, mem_Icc, mem_H]
    · omega
    · omega
    · omega
    · omega
    · intro a ha; congr 1; omega
  · refine sum_nbij' (fun a => (m - a) / 2) (fun a => m - 2 * a) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [mem_filter, mem_Icc, mem_H]
    · omega
    · omega
    · omega
    · omega
    · intro a ha; congr 1; omega

/-- For even `m` the numbers `a` and `a + m/2`. -/
lemma pairs_even (f : ℕ → ℤ) (hm : m % 2 = 0) (mid : f (m / 2) = 0) :
    ∑ a ∈ Icc 1 (m - 1), f a = ∑ a ∈ H m, (f a + f (a + m / 2)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not _ (fun a => 2 * a < m)]
  congr 1
  rw [← sum_filter_add_sum_filter_not _ (fun a => a = m / 2)]
  rw [sum_eq_zero (fun a ha => by rw [(mem_filter.mp ha).2, mid]), zero_add]
  refine sum_nbij' (fun a => a - m / 2) (fun a => a + m / 2) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_filter, mem_Icc, mem_H]
  · omega
  · omega
  · omega
  · omega
  · intro a ha; congr 1; omega

variable {c : ℕ → ℤ} (mul : ∀ a b, 0 < a → 0 < b → c (a * b) = c a * c b)
  (neg : ∀ a, 0 < a → a < m → c (m - a) = -c a)
include neg

/-- `S = 2B - mA`. -/
lemma sum_eq : ∑ a ∈ Icc 1 (m - 1), (a : ℤ) * c a =
    2 * ∑ a ∈ H m, (a : ℤ) * c a - m * ∑ a ∈ H m, c a := by
  rw [pairs, mul_sum, mul_sum, ← sum_sub_distrib]
  · refine sum_congr rfl fun a ha => ?_
    rw [mem_H] at ha
    rw [neg a (by omega) (by omega), Nat.cast_sub (by omega)]
    ring
  · intro a ha
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp
    · have := neg a h (by omega)
      rw [show m - a = a by omega] at this
      rw [show c a = 0 by omega, mul_zero]

include mul in
/-- Step 3 for odd `m`. -/
lemma odd_case (hm : m % 2 = 1) (c2 : c 2 ^ 2 = 1) :
    (2 - c 2) * ∑ a ∈ Icc 1 (m - 1), (a : ℤ) * c a = -(m * ∑ a ∈ H m, c a) := by
  have h1 := sum_eq neg
  have h2 : ∑ a ∈ Icc 1 (m - 1), (a : ℤ) * c a =
      c 2 * (4 * ∑ a ∈ H m, (a : ℤ) * c a - m * ∑ a ∈ H m, c a) := by
    rw [pairs_odd _ hm, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_H] at ha
    rw [neg (2 * a) (by omega) (by omega), mul 2 a (by omega) (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have h3 : c 2 * ∑ a ∈ Icc 1 (m - 1), (a : ℤ) * c a =
      4 * ∑ a ∈ H m, (a : ℤ) * c a - m * ∑ a ∈ H m, c a := by
    rw [h2]; linear_combination (4 * ∑ a ∈ H m, (a : ℤ) * c a - m * ∑ a ∈ H m, c a) * c2
  linear_combination 2 * h1 - h3

omit neg in
/-- Step 3 for even `m`. -/
lemma even_case (hm : m % 2 = 0) (mid : c (m / 2) = 0)
    (shift : ∀ a ∈ H m, c (a + m / 2) = -c a) :
    2 * ∑ a ∈ Icc 1 (m - 1), (a : ℤ) * c a = -(m * ∑ a ∈ H m, c a) := by
  rw [pairs_even _ hm (by rw [mid, mul_zero]), mul_sum, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [shift a ha]
  have : (m : ℤ) = 2 * (m / 2 : ℕ) := by omega
  rw [this]; push_cast; ring
end Rearrange

end
end Arche.Lessons.DedekindZeta.SharedFiniteSums
