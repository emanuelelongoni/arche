import Arche.Lessons.Next.N14Fixed.Multiplier
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Cos
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import Mathlib.Tactic

/-! Pressing the cosine key again and again. -/

namespace Arche.Lessons.Next.N14Fixed.CosineKey

open Filter Topology Real Set Arche.Lessons.Next.N14Fixed.Multiplier

/-- Step 1: after two presses the number lies in `[0, 1]`. -/
theorem two_presses (x : ℝ) : cos (cos x) ∈ Icc (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) < π / 2 := by linarith [pi_gt_three]
  exact ⟨(cos_pos_of_mem_Ioo ⟨by linarith [neg_one_le_cos x], by linarith [cos_le_one x]⟩).le,
    cos_le_one _⟩

theorem sin_one_lt : sin 1 < 1 := by
  have h := sin_lt_sin_of_lt_of_le_pi_div_two (x := 1) (by linarith [pi_gt_three]) le_rfl
    (by linarith [pi_gt_three])
  rwa [sin_pi_div_two] at h

theorem sin_one_nonneg : 0 ≤ sin 1 :=
  sin_nonneg_of_nonneg_of_le_pi zero_le_one (by linarith [pi_gt_three])

/-- Step 2, for `x < y`: the mean value theorem. -/
theorem shrink_lt {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x < y) :
    |cos x - cos y| ≤ sin 1 * |x - y| := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope cos (fun t => -sin t) hxy
    continuous_cos.continuousOn fun t _ => hasDerivAt_cos t
  have h0 : 0 ≤ ξ := hx.1.trans hξ.1.le
  have h1 : ξ ≤ 1 := hξ.2.le.trans hy.2
  -- the sine increases on `[0, 1]`
  have hs : sin ξ ≤ sin 1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three])
    (by linarith [pi_gt_three]) h1
  have hs0 : 0 ≤ sin ξ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_gt_three])
  rw [eq_div_iff (sub_pos.2 hxy).ne'] at h
  have : cos x - cos y = -sin ξ * (x - y) := by linarith
  rw [this, abs_mul, abs_neg, abs_of_nonneg hs0]
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

/-- Step 2: on `[0, 1]` the cosine shrinks distances by the factor `sin 1`. -/
theorem shrink {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |cos x - cos y| ≤ sin 1 * |x - y| := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact shrink_lt hx hy h
  · simp
  · rw [abs_sub_comm, abs_sub_comm x]; exact shrink_lt hy hx h

/-- Step 3: by Step 1 every fixed point lies in `[0, 1]`. -/
theorem fixed_mem {p : ℝ} (hp : cos p = p) : p ∈ Icc (0 : ℝ) 1 := by
  have := two_presses p
  rwa [hp, hp] at this

/-- Step 3: there is exactly one fixed point. -/
theorem fixed_unique : ∃! p : ℝ, cos p = p := by
  -- `x - cos x` is negative at `0` and positive at `1`
  have h1 : cos 1 < 1 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_gt_three]) one_pos
    rwa [cos_zero] at h
  obtain ⟨p, -, hp⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (f := fun x => x - cos x) (by fun_prop) (show (0 : ℝ) ∈ Icc (0 - cos 0) (1 - cos 1) from
      ⟨by simp, by linarith⟩)
  have hp : cos p = p := by simp only at hp; linarith
  refine ⟨p, hp, fun p' hp' => ?_⟩
  have h := shrink (fixed_mem hp') (fixed_mem hp)
  rw [hp, hp'] at h
  have h0 : |p' - p| = 0 := by nlinarith [abs_nonneg (p' - p), sin_one_lt]
  linarith [abs_eq_zero.1 h0]

/-- Step 4: from a point of `[0, 1]` the error is multiplied by at most `s` at each press. -/
theorem error_le {p : ℝ} (hp : cos p = p) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    cos^[n] y ∈ Icc (0 : ℝ) 1 ∧ |cos^[n] y - p| ≤ sin 1 ^ n * |y - p| := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 : (1 : ℝ) < π / 2 := by linarith [pi_gt_three]
    refine ⟨⟨(cos_pos_of_mem_Ioo ⟨by linarith [ih.1.1], by linarith [ih.1.2]⟩).le,
      cos_le_one _⟩, ?_⟩
    have h := shrink ih.1 (fixed_mem hp)
    rw [hp] at h
    calc _ ≤ _ := h
      _ ≤ sin 1 * (sin 1 ^ n * |y - p|) := mul_le_mul_of_nonneg_left ih.2 sin_one_nonneg
      _ = _ := by ring

/-- Step 4: every orbit converges to `p`. -/
theorem converges {p : ℝ} (hp : cos p = p) (x : ℝ) :
    Tendsto (fun n : ℕ => cos^[n] x) atTop (𝓝 p) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  simp only [Function.iterate_add_apply]
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => sin 1 ^ n * |cos^[2] x - p|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one sin_one_nonneg sin_one_lt).mul_const
      |cos^[2] x - p|
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact (error_le hp (two_presses x) n).2) h0

/-- The value of the fixed point: `0.739 < p < 0.7391`. -/
theorem p_value {p : ℝ} (hp : cos p = p) : 0.739 < p ∧ p < 0.7391 := by
  have hm := fixed_mem hp
  have h1 : (0.739 : ℝ) < cos 0.739 := by dyadic_interval [prec := 30]
  have h2 : cos 0.7391 < (0.7391 : ℝ) := by dyadic_interval [prec := 30]
  constructor
  · by_contra h
    have := cos_le_cos_of_nonneg_of_le_pi hm.1 (by linarith [pi_gt_three]) (not_lt.1 h)
    linarith [not_lt.1 h]
  · by_contra h
    have := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three, hm.2])
      (not_lt.1 h)
    linarith [not_lt.1 h]

/-- The size of the multiplier: `0.6735 < sin p < 0.6737`. -/
theorem sin_value {p : ℝ} (hp : cos p = p) : 0.6735 < sin p ∧ sin p < 0.6737 := by
  obtain ⟨h1, h2⟩ := p_value hp
  have h3 : (0.6735 : ℝ) < sin 0.739 := by dyadic_interval [prec := 30]
  have h4 : sin 0.7391 < (0.6737 : ℝ) := by dyadic_interval [prec := 30]
  have hpi := pi_gt_three
  exact ⟨h3.trans_le (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1.le),
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h2.le).trans_lt h4⟩

/-- Step 5: the quotient of successive errors tends to `-sin p`, by the theorem on the
multiplier, part (c). -/
theorem quotient {p : ℝ} (hp : cos p = p) {x : ℝ} (hne : ∀ n : ℕ, cos^[n] x ≠ p) :
    Tendsto (fun n : ℕ => (cos^[n + 1] x - p) / (cos^[n] x - p)) atTop (𝓝 (-sin p)) := by
  obtain ⟨h1, h2⟩ := sin_value hp
  exact (multiplier hp (hasDerivAt_cos p)).2.2 (by rw [abs_neg, abs_lt]; constructor <;> linarith)
    x (converges hp x) hne

/-- Step 5: `k` presses multiply the error by about `(-sin p) ^ k`. -/
theorem quotient_pow {p : ℝ} (hp : cos p = p) {x : ℝ} (hne : ∀ n : ℕ, cos^[n] x ≠ p) (k : ℕ) :
    Tendsto (fun n : ℕ => (cos^[n + k] x - p) / (cos^[n] x - p)) atTop (𝓝 ((-sin p) ^ k)) := by
  induction k with
  | zero =>
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr fun n => ?_
    exact (div_self (sub_ne_zero.2 (hne n))).symm
  | succ k ih =>
    rw [pow_succ']
    refine (((quotient hp hne).comp (tendsto_add_atTop_nat k)).mul ih).congr fun n => ?_
    exact div_mul_div_cancel₀ (sub_ne_zero.2 (hne (n + k)))

/-- Step 5: in the long run the signs of the errors alternate. -/
theorem alternate {p : ℝ} (hp : cos p = p) {x : ℝ} (hne : ∀ n : ℕ, cos^[n] x ≠ p) :
    ∀ᶠ n : ℕ in atTop, (cos^[n + 1] x - p) * (cos^[n] x - p) < 0 := by
  have hneg : -sin p < 0 := by linarith [(sin_value hp).1]
  filter_upwards [(quotient hp hne).eventually (gt_mem_nhds hneg)] with n hn
  rcases div_neg_iff.1 hn with h | h
  · exact mul_neg_of_pos_of_neg h.1 h.2
  · exact mul_neg_of_neg_of_pos h.1 h.2

/-- Step 5: the number of presses for one more digit is about `5.8`. -/
theorem presses {p : ℝ} (hp : cos p = p) :
    sin p ^ (log 10 / -log (sin p)) = 1 / 10 ∧ |log 10 / -log (sin p) - 5.8| < 0.05 := by
  obtain ⟨h1, h2⟩ := sin_value hp
  have h0 : 0 < sin p := by linarith
  have hl : (0.3949 : ℝ) < -log (sin p) := by
    have h : (0.3949 : ℝ) < -log 0.6737 := by dyadic_interval [prec := 30]
    linarith [log_lt_log h0 h2]
  have hu : -log (sin p) < 0.3953 := by
    have h : -log 0.6735 < (0.3953 : ℝ) := by dyadic_interval [prec := 30]
    linarith [log_lt_log (by norm_num) h1]
  have ht : (2.3025 : ℝ) < log 10 ∧ log 10 < 2.3026 := by
    constructor <;> dyadic_interval [prec := 30]
  constructor
  · rw [rpow_def_of_pos h0, show log (sin p) * (log 10 / -log (sin p)) = -log 10 by
      have : log (sin p) ≠ 0 := by linarith
      field_simp, exp_neg, exp_log (by norm_num), one_div]
  · have hpos : 0 < -log (sin p) := by linarith
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
    constructor <;> nlinarith [ht.1, ht.2]

/-- **x.top.fixed.cosine-key.solution**. (a) There is exactly one fixed point. (b) Every start
leads to it. (c) If no number on the way is `p`, the quotient of successive errors tends to
`-sin p ≈ -0.674`, in the long run the errors alternate in sign, `k` presses multiply the error by
about `(-sin p) ^ k`, and `(sin p) ^ k` is one tenth for a real `k ≈ 5.8`. -/
theorem cosine_key :
    (∃! p : ℝ, cos p = p) ∧
    ∀ p : ℝ, cos p = p →
      (∀ x : ℝ, Tendsto (fun n : ℕ => cos^[n] x) atTop (𝓝 p)) ∧
      |p - 0.739| < 0.0005 ∧ |-sin p - (-0.674)| < 0.0005 ∧
      (∀ x : ℝ, (∀ n : ℕ, cos^[n] x ≠ p) →
        Tendsto (fun n : ℕ => (cos^[n + 1] x - p) / (cos^[n] x - p)) atTop (𝓝 (-sin p)) ∧
        (∀ᶠ n : ℕ in atTop, (cos^[n + 1] x - p) * (cos^[n] x - p) < 0) ∧
        ∀ k : ℕ, Tendsto (fun n : ℕ => (cos^[n + k] x - p) / (cos^[n] x - p)) atTop
          (𝓝 ((-sin p) ^ k))) ∧
      sin p ^ (log 10 / -log (sin p)) = 1 / 10 ∧ |log 10 / -log (sin p) - 5.8| < 0.05 := by
  refine ⟨fixed_unique, fun p hp => ⟨converges hp, ?_, ?_, fun x hne =>
    ⟨quotient hp hne, alternate hp hne, quotient_pow hp hne⟩, presses hp⟩⟩
  · obtain ⟨h1, h2⟩ := p_value hp
    rw [abs_lt]; constructor <;> linarith
  · obtain ⟨h1, h2⟩ := sin_value hp
    rw [abs_lt]; constructor <;> linarith

end Arche.Lessons.Next.N14Fixed.CosineKey
