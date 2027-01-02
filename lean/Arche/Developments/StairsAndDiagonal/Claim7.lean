import Arche.Developments.StairsAndDiagonal.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option autoImplicit false

open Set Filter Topology MeasureTheory

namespace Arche.Developments.StairsAndDiagonal.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.exchange.derivative.stairs-and-diagonal`: parts 1 and 2
of the problem "The length of a limit". The length `L f` is the integral of `√(1 + f'(x)²)` over
`[0, 1]`, see `Basic.lean`.
-/

/-- The slope of `√(1 + u²)`. -/
theorem sqrt_slope (u : ℝ) : HasDerivAt (fun u : ℝ => √(1 + u ^ 2)) (u / √(1 + u ^ 2)) u := by
  have h := (((hasDerivAt_id' u).pow 2).const_add 1).sqrt (by positivity : 1 + u ^ 2 ≠ 0)
  refine h.congr_deriv ?_
  norm_num
  rw [mul_div_mul_left _ _ two_ne_zero]

/-- This slope lies between `-1` and `1`. -/
theorem sqrt_slope_le (u : ℝ) : |u / √(1 + u ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_one_of_le₀ (Real.abs_le_sqrt (by linarith)) (Real.sqrt_nonneg _)

/-- So `√(1 + u²)` changes by at most `r` if `u` changes by `r`. -/
theorem sqrt_change (u v : ℝ) : |√(1 + u ^ 2) - √(1 + v ^ 2)| ≤ |u - v| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := 1)
    (fun x _ => (sqrt_slope x).hasDerivWithinAt) (fun x _ => sqrt_slope_le x)
    (mem_univ v) (mem_univ u)
  simpa only [one_mul, Real.norm_eq_abs] using this

/-- Part 1. If the slopes converge uniformly, the lengths converge. -/
theorem lengths {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n, HasContinuousSlope (f n))
    (hg : HasContinuousSlope g)
    (h : TendstoUniformlyOn (fun n => slope (f n)) (slope g) atTop (Icc 0 1)) :
    Tendsto (fun n => L (f n)) atTop (𝓝 (L g)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (half_pos hε)] with n hn
  have key : |L (f n) - L g| ≤ ε / 2 * |1 - 0| := by
    rw [L, L, ← intervalIntegral.integral_sub (integrable (hf n).speed le_rfl zero_le_one le_rfl)
      (integrable hg.speed le_rfl zero_le_one le_rfl), ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have := hn x (Ioc_subset_Icc_self hx)
    rw [dist_comm, Real.dist_eq] at this
    exact (sqrt_change _ _).trans this.le
  rw [Real.dist_eq]
  norm_num at key
  linarith

/-- The curves of part 2. -/
noncomputable def wave (n : ℕ) (x : ℝ) : ℝ := x + 1 / n * Real.sin ((n : ℝ) ^ 2 * x)

theorem wave_hasDerivAt {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (wave n) (1 + n * Real.cos ((n : ℝ) ^ 2 * x)) x := by
  have ne : (n : ℝ) ≠ 0 := by positivity
  have h := (hasDerivAt_id' x).add
    ((((hasDerivAt_id' x).const_mul ((n : ℝ) ^ 2)).sin).const_mul (1 / (n : ℝ)))
  refine h.congr_deriv ?_
  field_simp

theorem wave_slope {n : ℕ} (hn : 1 ≤ n) :
    ∀ x ∈ Icc (0 : ℝ) 1, slope (wave n) x = 1 + n * Real.cos ((n : ℝ) ^ 2 * x) :=
  slope_eq fun x _ => (wave_hasDerivAt hn x).hasDerivWithinAt

theorem wave_smooth {n : ℕ} (hn : 1 ≤ n) : HasContinuousSlope (wave n) :=
  hasContinuousSlope_of (fun x _ => (wave_hasDerivAt hn x).hasDerivWithinAt)
    (by fun_prop : Continuous fun x : ℝ => 1 + n * Real.cos ((n : ℝ) ^ 2 * x)).continuousOn

/-- The integral of `|cos (n² x)|` does not become small: compare with `cos²`. -/
theorem cos_integral {n : ℕ} (hn : 1 ≤ n) :
    1 / 4 ≤ ∫ x in (0 : ℝ)..1, |Real.cos ((n : ℝ) ^ 2 * x)| := by
  have one : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
  have ne : (n : ℝ) ^ 2 ≠ 0 := by positivity
  have d (x : ℝ) : HasDerivAt
      (fun x : ℝ => x / 2 + Real.sin (2 * ((n : ℝ) ^ 2 * x)) / (4 * (n : ℝ) ^ 2))
      (Real.cos ((n : ℝ) ^ 2 * x) ^ 2) x := by
    have h := ((hasDerivAt_id' x).div_const 2).add
      ((((hasDerivAt_id' x).const_mul ((n : ℝ) ^ 2)).const_mul 2).sin.div_const (4 * (n : ℝ) ^ 2))
    refine h.congr_deriv ?_
    rw [Real.cos_two_mul]
    field_simp
    ring
  have i : ∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) ^ 2 * x) ^ 2
      = 1 / 2 + Real.sin (2 * (n : ℝ) ^ 2) / (4 * (n : ℝ) ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      ((by fun_prop : Continuous fun x : ℝ => Real.cos ((n : ℝ) ^ 2 * x) ^ 2).intervalIntegrable
        _ _)]
    simp
  have s : -(1 / 4) ≤ Real.sin (2 * (n : ℝ) ^ 2) / (4 * (n : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.neg_one_le_sin (2 * (n : ℝ) ^ 2)]
  have m : ∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) ^ 2 * x) ^ 2
      ≤ ∫ x in (0 : ℝ)..1, |Real.cos ((n : ℝ) ^ 2 * x)| := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun x : ℝ => Real.cos ((n : ℝ) ^ 2 * x) ^ 2).intervalIntegrable
        _ _)
      ((by fun_prop : Continuous fun x : ℝ => |Real.cos ((n : ℝ) ^ 2 * x)|).intervalIntegrable
        _ _) fun x _ => ?_
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.cos ((n : ℝ) ^ 2 * x)), Real.abs_cos_le_one ((n : ℝ) ^ 2 * x)]
  linarith

/-- The two estimates of the text for the length of a wave. -/
theorem wave_long {n : ℕ} (hn : 1 ≤ n) :
    (∫ x in (0 : ℝ)..1, |slope (wave n) x|) ≤ L (wave n) ∧
    n * (∫ x in (0 : ℝ)..1, |Real.cos ((n : ℝ) ^ 2 * x)|) - 1
      ≤ ∫ x in (0 : ℝ)..1, |slope (wave n) x| := by
  have c := (wave_smooth hn).2.abs
  constructor
  · refine intervalIntegral.integral_mono_on zero_le_one (integrable c le_rfl zero_le_one le_rfl)
      (integrable (wave_smooth hn).speed le_rfl zero_le_one le_rfl) fun x _ => ?_
    exact Real.abs_le_sqrt (by linarith)
  · have ic : IntervalIntegrable (fun x : ℝ => n * |Real.cos ((n : ℝ) ^ 2 * x)|) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ => n * |Real.cos ((n : ℝ) ^ 2 * x)|).intervalIntegrable
        _ _
    have e : n * (∫ x in (0 : ℝ)..1, |Real.cos ((n : ℝ) ^ 2 * x)|) - 1
        = ∫ x in (0 : ℝ)..1, (n * |Real.cos ((n : ℝ) ^ 2 * x)| - 1) := by
      rw [intervalIntegral.integral_sub ic intervalIntegrable_const,
        intervalIntegral.integral_const_mul]
      simp
    rw [e]
    refine intervalIntegral.integral_mono_on zero_le_one (ic.sub intervalIntegrable_const)
      (integrable c le_rfl zero_le_one le_rfl) fun x hx => ?_
    rw [wave_slope hn x hx]
    have h := abs_sub_abs_le_abs_sub (n * Real.cos ((n : ℝ) ^ 2 * x)) (-1)
    rw [abs_mul, Nat.abs_cast, abs_neg, abs_one, sub_neg_eq_add, add_comm _ (1 : ℝ)] at h
    exact h

/-- Over one half turn the integral of `|cos|` is 2, wherever one begins. -/
theorem abs_cos_turn (a : ℝ) : ∫ u in a..a + Real.pi, |Real.cos u| = 2 := by
  have per : Function.Periodic (fun u => |Real.cos u|) Real.pi := fun u => by
    simp [Real.cos_add_pi]
  rw [per.intervalIntegral_add_eq a (-(Real.pi / 2)),
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring]
  have e : ∫ u in -(Real.pi / 2)..Real.pi / 2, |Real.cos u|
      = ∫ u in -(Real.pi / 2)..Real.pi / 2, Real.cos u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hu
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hu)
  rw [e, integral_cos, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- Over `m` half turns it is `2m`. -/
theorem abs_cos_turns (a : ℝ) (m : ℕ) : ∫ u in a..a + m * Real.pi, |Real.cos u| = 2 * m := by
  have int (p q : ℝ) : IntervalIntegrable (fun u => |Real.cos u|) volume p q :=
    Real.continuous_cos.abs.intervalIntegrable p q
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals (int a (a + m * Real.pi)) (int _ _), ih,
      show a + ((m + 1 : ℕ) : ℝ) * Real.pi = a + m * Real.pi + Real.pi by push_cast; ring,
      abs_cos_turn]
    push_cast
    ring

/-- The average of `|cos|` over an interval of the length `y` differs from `2/π` by at most
`2/y`. -/
theorem abs_cos_average (a : ℝ) {y : ℝ} (hy : 0 < y) :
    |1 / y * (∫ u in a..a + y, |Real.cos u|) - 2 / Real.pi| ≤ 2 / y := by
  have int (p q : ℝ) : IntervalIntegrable (fun u => |Real.cos u|) volume p q :=
    Real.continuous_cos.abs.intervalIntegrable p q
  have pi0 := Real.pi_pos
  set m := ⌊y / Real.pi⌋₊
  have h1 : (m : ℝ) * Real.pi ≤ y := (le_div_iff₀ pi0).1 (Nat.floor_le (by positivity))
  have h2 : y < ((m + 1 : ℕ) : ℝ) * Real.pi := by
    have := Nat.lt_floor_add_one (y / Real.pi)
    rw [div_lt_iff₀ pi0] at this
    exact_mod_cast this
  have grow {p q : ℝ} (h : p ≤ q) :
      ∫ u in a..a + p, |Real.cos u| ≤ ∫ u in a..a + q, |Real.cos u| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (int a (a + p)) (int (a + p) (a + q))]
    have := intervalIntegral.integral_nonneg (μ := volume) (by linarith : a + p ≤ a + q)
      fun u _ => abs_nonneg (Real.cos u)
    linarith
  have l := grow h1
  have r := grow h2.le
  rw [abs_cos_turns] at l r
  have l' : (m : ℝ) ≤ y / Real.pi := (le_div_iff₀ pi0).2 h1
  have r' : y / Real.pi < (m : ℝ) + 1 := by
    rw [div_lt_iff₀ pi0]; exact_mod_cast h2
  push_cast at r
  rw [show 1 / y * (∫ u in a..a + y, |Real.cos u|) - 2 / Real.pi
      = ((∫ u in a..a + y, |Real.cos u|) - 2 * (y / Real.pi)) / y by field_simp,
    abs_div, abs_of_pos hy]
  gcongr
  rw [abs_le]
  constructor <;> linarith

/-- So the integral of `|cos (n² x)|` over `[0, 1]` goes to `2/π`. -/
theorem cos_integral_limit :
    Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..1, |Real.cos ((n : ℝ) ^ 2 * x)|) atTop
      (𝓝 (2 / Real.pi)) := by
  have sq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (sq.const_div_atTop 2)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h := abs_cos_average 0 pos
  have e := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun u => |Real.cos u|) pos.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at e
  rw [zero_add, one_div, ← e] at h
  exact h

/-- The claim `m7`. -/
theorem certificate :
    -- the hint: `√(1 + u²)` has a slope between `-1` and `1`, so it changes by at most `|u - v|`
    (∀ u : ℝ, HasDerivAt (fun u : ℝ => √(1 + u ^ 2)) (u / √(1 + u ^ 2)) u ∧
      |u / √(1 + u ^ 2)| ≤ 1) ∧
    (∀ u v : ℝ, |√(1 + u ^ 2) - √(1 + v ^ 2)| ≤ |u - v|) ∧
    -- 1. if the slopes converge uniformly, the lengths converge
    (∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ), (∀ n, HasContinuousSlope (f n)) → HasContinuousSlope g →
      TendstoUniformlyOn (fun n => slope (f n)) (slope g) atTop (Icc 0 1) →
      Tendsto (fun n => L (f n)) atTop (𝓝 (L g))) ∧
    -- 2. the waves have continuous slopes and converge uniformly to `x`
    (∀ n : ℕ, 1 ≤ n → HasContinuousSlope (wave n) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, slope (wave n) x = 1 + n * Real.cos ((n : ℝ) ^ 2 * x)) ∧
    TendstoUniformly wave (fun x => x) atTop ∧
    -- the estimates of the text, and a bound that grows
    (∀ n : ℕ, 1 ≤ n → (∫ x in (0 : ℝ)..1, |slope (wave n) x|) ≤ L (wave n) ∧
      n * (∫ x in (0 : ℝ)..1, |Real.cos ((n : ℝ) ^ 2 * x)|) - 1
        ≤ (∫ x in (0 : ℝ)..1, |slope (wave n) x|) ∧
      (n : ℝ) / 4 - 1 ≤ L (wave n)) ∧
    -- the average of `|cos|` over long intervals is close to `2/π`
    (∀ a y : ℝ, 0 < y →
      |1 / y * (∫ u in a..a + y, |Real.cos u|) - 2 / Real.pi| ≤ 2 / y) ∧
    Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..1, |Real.cos ((n : ℝ) ^ 2 * x)|) atTop
      (𝓝 (2 / Real.pi)) ∧
    -- so the lengths go to infinity, and the limit has the length `√2`
    Tendsto (fun n => L (wave n)) atTop atTop ∧ L (fun x => x) = √2 := by
  have long {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) / 4 - 1 ≤ L (wave n) := by
    have h1 := wave_long hn
    have h2 := mul_le_mul_of_nonneg_left (cos_integral hn) (n.cast_nonneg (α := ℝ))
    linarith [h1.1, h1.2]
  refine ⟨fun u => ⟨sqrt_slope u, sqrt_slope_le u⟩, sqrt_change, fun f g => lengths,
    fun n hn => ⟨wave_smooth hn, wave_slope hn⟩, ?_,
    fun n hn => ⟨(wave_long hn).1, (wave_long hn).2, long hn⟩,
    fun a y hy => abs_cos_average a hy, cos_integral_limit, ?_, ?_⟩
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hε)]
      with n hn x
    rw [dist_comm, Real.dist_eq, wave, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans_lt hn
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1)
      (tendsto_natCast_atTop_atTop.atTop_div_const (show (0 : ℝ) < 4 by norm_num)))
    filter_upwards [eventually_ge_atTop 1] with n hn
    linarith [long hn]
  · have e : L (fun x => x) = ∫ _ in (0 : ℝ)..1, √2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      simp only [slope_eq (fun x _ => (hasDerivAt_id' x).hasDerivWithinAt) x hx]
      norm_num
    rw [e]
    simp

end Arche.Developments.StairsAndDiagonal.Claim7
