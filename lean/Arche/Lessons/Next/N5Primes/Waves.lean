import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic
import Arche.Lessons.Next.N5Primes.OnlyLimit

/-! A function that grows like a count of primes and never settles down. -/

noncomputable section
namespace Arche.Lessons.Next.N5Primes.Waves
open Real Filter Topology Set MeasureTheory

/-- `F(x) = x (1 + sin (ln x) / 10)`. -/
def F (x : ℝ) : ℝ := x * (1 + 1 / 10 * sin (log x))

/-- Step 1: the derivative. -/
lemma derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt F (1 + 1 / 10 * sin (log x) + 1 / 10 * cos (log x)) x := by
  have := (hasDerivAt_id x).mul ((((hasDerivAt_log hx.ne').sin).const_mul (1 / 10)).const_add 1)
  refine this.congr_deriv ?_
  simp only [id]
  field_simp

/-- Step 1. -/
lemma increasing : StrictMonoOn F (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (fun x hx => (derivative (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(derivative (zero_lt_one.trans hx)).deriv]
  linarith [neg_one_le_sin (log x), neg_one_le_cos (log x)]

lemma integrand_continuous {x : ℝ} (hx : 1 ≤ x) :
    ContinuousOn (fun t => F t / t ^ 2) (uIcc 1 x) := by
  intro t ht
  rw [uIcc_of_le hx] at ht
  have t0 : 0 < t := zero_lt_one.trans_le ht.1
  exact ((derivative t0).continuousAt.div (by fun_prop) (by positivity)).continuousWithinAt

/-- Step 2: the integral. -/
lemma integral {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1:ℝ)..x, F t / t ^ 2 = log x + 1 / 10 * (1 - cos (log x)) := by
  have d (t : ℝ) (ht : t ∈ uIcc 1 x) :
      HasDerivAt (fun t => log t + 1 / 10 * -cos (log t)) (F t / t ^ 2) t := by
    rw [uIcc_of_le hx] at ht
    have t0 : 0 < t := zero_lt_one.trans_le ht.1
    have l := hasDerivAt_log t0.ne'
    convert l.add ((l.cos.neg).const_mul (1 / 10)) using 1
    unfold F
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (integrand_continuous hx).intervalIntegrable]
  simp
  ring

/-- Step 2: the bound. -/
lemma bounded {x : ℝ} (hx : 1 ≤ x) : |(∫ t in (1:ℝ)..x, F t / t ^ 2) - log x| ≤ 1 / 5 := by
  rw [integral hx, add_sub_cancel_left, abs_le]
  constructor <;> linarith [neg_one_le_cos (log x), cos_le_one (log x)]

/-- Step 3: the two values. -/
lemma values (k : ℕ) : F (exp (2 * π * k + π / 2)) / exp (2 * π * k + π / 2) = 1.1 ∧
    F (exp (2 * π * k + 3 * π / 2)) / exp (2 * π * k + 3 * π / 2) = 0.9 := by
  have s1 : sin (2 * π * k + π / 2) = 1 := by
    rw [show 2 * π * k + π / 2 = π / 2 + k * (2 * π) by ring, sin_add_nat_mul_two_pi, sin_pi_div_two]
  have s2 : sin (2 * π * k + 3 * π / 2) = -1 := by
    rw [show 2 * π * k + 3 * π / 2 = (π / 2 + π) + k * (2 * π) by ring, sin_add_nat_mul_two_pi,
      sin_add_pi, sin_pi_div_two]
  constructor
  · rw [F, mul_div_cancel_left₀ _ (exp_pos _).ne', log_exp, s1]; norm_num
  · rw [F, mul_div_cancel_left₀ _ (exp_pos _).ne', log_exp, s2]; norm_num

/-- Step 3. -/
lemma noLimit : ¬ ∃ L : ℝ, Tendsto (fun x => F x / x) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have grow (c : ℝ) : Tendsto (fun k : ℕ => exp (2 * π * k + c)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ c
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)))
  have h1 := hL.comp (grow (π / 2))
  have h2 := hL.comp (grow (3 * π / 2))
  have e1 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => (values k).1.symm)
  have e2 := tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun k => (values k).2.symm)
  norm_num [e1] at e2

/-- Step 4: since `F' ≤ 1.2`, the function `F` grows by at most `1.2` from `m` to `m + 1`. -/
lemma growth {m t : ℝ} (hm : 1 ≤ m) (h1 : m ≤ t) (h2 : t ≤ m + 1) :
    0 ≤ F t - F m ∧ F t - F m ≤ 1.2 := by
  have t1 : 1 ≤ t := hm.trans h1
  refine ⟨sub_nonneg.mpr (increasing.monotoneOn hm t1 h1), ?_⟩
  have d (x : ℝ) (hx : x ∈ interior (Ici (1:ℝ))) := derivative (x := x) (by
    rw [interior_Ici] at hx; exact zero_lt_one.trans hx)
  have h := (convex_Ici (1:ℝ)).image_sub_le_mul_sub_of_deriv_le (f := F) (C := 1.2)
    (fun x hx => (derivative (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt)
    (fun x hx => (d x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(d x hx).deriv]
      norm_num
      linarith [sin_le_one (log x), cos_le_one (log x)]) m hm t t1 h1
  norm_num at h ⊢
  linarith

/-- `∫ 1/t²` from `m` to `m + 1`. -/
lemma square {m : ℝ} (hm : 1 ≤ m) : ∫ t in m..m + 1, 1 / t ^ 2 = 1 / (m * (m + 1)) := by
  have pos {t : ℝ} (ht : t ∈ uIcc m (m + 1)) : 0 < t := by
    rw [uIcc_of_le (by linarith)] at ht; linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -t⁻¹)]
  · field_simp; ring
  · intro t ht
    refine (hasDerivAt_inv (pos ht).ne').neg.congr_deriv ?_
    rw [neg_neg, one_div]
  · refine ContinuousOn.intervalIntegrable fun t ht => ?_
    have := pos ht
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))

lemma integrable {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable (fun t => F t / t ^ 2) volume a b := by
  refine ((integrand_continuous (ha.trans hb)).mono ?_).intervalIntegrable
  rw [uIcc_of_le hb, uIcc_of_le (ha.trans hb)]
  exact Icc_subset_Icc_left ha

/-- Step 4: one term of the sum against one piece of the integral. -/
lemma piece {m : ℝ} (hm : 1 ≤ m) :
    F m / (m * (m + 1)) ≤ ∫ t in m..m + 1, F t / t ^ 2 ∧
    ∫ t in m..m + 1, F t / t ^ 2 ≤ F m / (m * (m + 1)) + 1.2 / (m * (m + 1)) := by
  have le : m ≤ m + 1 := by linarith
  have int (c : ℝ) : IntervalIntegrable (fun t : ℝ => c * (1 / t ^ 2)) volume m (m + 1) := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [uIcc_of_le le] at ht
    have : 0 < t := by linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have value (c : ℝ) : ∫ t in m..m + 1, c * (1 / t ^ 2) = c / (m * (m + 1)) := by
    rw [intervalIntegral.integral_const_mul, square hm, mul_one_div]
  constructor
  · rw [← value]
    refine intervalIntegral.integral_mono_on le (int _) (integrable hm le) fun t ht => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith [(growth hm ht.1 ht.2).1]) (by positivity)
  · rw [← add_div, ← value]
    refine intervalIntegral.integral_mono_on le (integrable hm le) (int _) fun t ht => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith [(growth hm ht.1 ht.2).2]) (by positivity)

/-- Step 4: all errors together are at most `1.2`. -/
lemma errors (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, F m / (m * (m + 1)) ≤ ∫ t in (1:ℝ)..n + 1, F t / t ^ 2 ∧
    ∫ t in (1:ℝ)..n + 1, F t / t ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 n, F m / (m * (m + 1)) + 1.2 * (1 - 1 / ((n:ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have n1 : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    obtain ⟨p, q⟩ := piece n1
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    rw [← intervalIntegral.integral_add_adjacent_intervals (integrable le_rfl n1)
      (integrable n1 (by linarith : (n:ℝ) + 1 ≤ n + 1 + 1))]
    have e : 1.2 / (((n:ℝ) + 1) * (n + 1 + 1)) = 1.2 * (1 / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1 + 1)) := by
      field_simp; ring
    constructor <;> linarith [ih.1, ih.2]

/-- Step 4: the weighted sum of `F` is `ln n` up to a bounded error. -/
lemma weighted (n : ℕ) (hn : 1 ≤ n) :
    |∑ m ∈ Finset.Icc 1 n, F m / (m * (m + 1)) - log n| ≤ 1.2 := by
  have n0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨lo, up⟩ := errors n
  rw [integral (by linarith : (1:ℝ) ≤ n + 1)] at lo up
  have g := (ArithmeticFunctions.HarmonicSum.growth (by linarith : (0:ℝ) < n)).2
  have g1 : 1 / (n:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact n0
  have mono : log n ≤ log ((n:ℝ) + 1) := log_le_log (by linarith) (by linarith)
  have pos : 0 ≤ ((n:ℝ) + 1)⁻¹ := by positivity
  have c1 := neg_one_le_cos (log ((n:ℝ) + 1))
  have c2 := cos_le_one (log ((n:ℝ) + 1))
  norm_num at up ⊢
  rw [abs_le]
  constructor <;> linarith

open OnlyLimit (theta) in
/-- Step 4: Mertens' theorem says the same of the primes. -/
lemma primes_weighted (n : ℕ) (hn : 1 ≤ n) :
    |∑ m ∈ Finset.Icc 1 n, theta m / (m * (m + 1)) - log n| ≤ 4 + log 4 := by
  have m := abs_le.mp (OnlyLimit.mertens n hn)
  rw [OnlyLimit.parts n hn] at m
  have e : theta n = Chebyshev.theta n := by
    simp only [OnlyLimit.theta, OnlyLimit.primes, Chebyshev.theta]
    exact Finset.sum_congr (by ext p; simp [Nat.succ_le_iff]) fun _ _ => rfl
  have t0 : 0 ≤ theta n := OnlyLimit.theta_nonneg _
  have t1 : theta n ≤ log 4 * n := e ▸ Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have l0 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have u : theta n / ((n:ℝ) + 1) ≤ log 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have v : 0 ≤ theta n / ((n:ℝ) + 1) := by positivity
  rw [abs_le]
  constructor <;> linarith [m.1, m.2]

/-- `ϑ` increases. -/
lemma theta_mono : Monotone OnlyLimit.theta := fun x y h =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_le_floor h)))
    fun p hp _ => log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)

/-- x.nt.spread.waves.solution. Part (d) is the last three clauses: the weighted sum of `F` is `ln n`
up to a bounded error; the function `ϑ` of the primes increases and has the same property; and
these two properties of a function do not imply that its quotient by `x` has a limit. -/
theorem waves :
    StrictMonoOn F (Ici 1) ∧
    (∀ x : ℝ, 1 ≤ x → |(∫ t in (1:ℝ)..x, F t / t ^ 2) - log x| ≤ 1 / 5) ∧
    (¬ ∃ L : ℝ, Tendsto (fun x => F x / x) atTop (𝓝 L)) ∧
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |∑ m ∈ Finset.Icc 1 n, F m / (m * (m + 1)) - log n| ≤ C) ∧
    (MonotoneOn OnlyLimit.theta (Ici 1) ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |∑ m ∈ Finset.Icc 1 n, OnlyLimit.theta m / (m * (m + 1)) - log n| ≤ C) ∧
    ¬ ∀ G : ℝ → ℝ, MonotoneOn G (Ici 1) →
      (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |∑ m ∈ Finset.Icc 1 n, G m / (m * (m + 1)) - log n| ≤ C) →
      ∃ L : ℝ, Tendsto (fun x => G x / x) atTop (𝓝 L) :=
  ⟨increasing, fun _ => bounded, noLimit, ⟨_, weighted⟩,
    ⟨theta_mono.monotoneOn _, _, primes_weighted⟩, fun all =>
      noLimit (all F increasing.monotoneOn ⟨_, weighted⟩)⟩

end Arche.Lessons.Next.N5Primes.Waves
