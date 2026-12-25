import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! Certificates for the claims on the page of `ana.deriv.derivative`. -/

set_option autoImplicit false

open Filter Topology Set

namespace Arche.Drills.Claims.DerivativeOfAFunction

/-- The derivative in the words of the page: `f (x + h) = f x + c * h + r h` with `r h / h → 0`,
where `h ≠ 0` and `x + h` lies in the set `I` on which `f` is considered. -/
def IsDerivative (I : Set ℝ) (f : ℝ → ℝ) (c x : ℝ) : Prop :=
  ∃ r : ℝ → ℝ, (∀ h, x + h ∈ I → f (x + h) = f x + c * h + r h) ∧
    Tendsto (fun h => r h / h) (𝓝[{h | h ≠ 0 ∧ x + h ∈ I}] 0) (𝓝 0)

/-- The definition of the page is that of Mathlib, on every set `I`, ends of intervals included. -/
theorem isDerivative_iff (I : Set ℝ) (f : ℝ → ℝ) (c x : ℝ) :
    IsDerivative I f c x ↔ HasDerivWithinAt f c I x := by
  have e : 𝓝[I \ {x}] x = map (fun h => x + h) (𝓝[{h | h ≠ 0 ∧ x + h ∈ I}] 0) := by
    have := (Homeomorph.addLeft x).isEmbedding.map_nhdsWithin_eq {h | h ≠ 0 ∧ x + h ∈ I} 0
    simp only [Homeomorph.coe_addLeft, add_zero] at this
    rw [this]
    congr 1
    ext y
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨y - x, ⟨sub_ne_zero.2 h2, by simpa using h1⟩, by ring⟩
    · rintro ⟨h, ⟨h1, h2⟩, rfl⟩
      exact ⟨h2, by simpa using h1⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, e, tendsto_map'_iff, ← tendsto_sub_nhds_zero_iff]
  have q : ∀ r : ℝ → ℝ, (∀ h, x + h ∈ I → f (x + h) = f x + c * h + r h) →
      ((fun h => r h / h) =ᶠ[𝓝[{h | h ≠ 0 ∧ x + h ∈ I}] 0]
        fun h => (slope f x ∘ fun h => x + h) h - c) := by
    intro r hr
    filter_upwards [self_mem_nhdsWithin] with h hh
    have h0 : h ≠ 0 := hh.1
    simp only [Function.comp, slope_def_field, hr h hh.2, add_sub_cancel_left]
    rw [show f x + c * h + r h - f x = c * h + r h by ring, add_div, mul_div_cancel_right₀ _ h0]
    ring
  constructor
  · rintro ⟨r, hr, ht⟩
    exact ht.congr' (q r hr)
  · intro ht
    have hr : ∀ h, x + h ∈ I → f (x + h) = f x + c * h + (f (x + h) - f x - c * h) :=
      fun h _ => by ring
    exact ⟨_, hr, ht.congr' (q _ hr).symm⟩

/-- At a point inside an interval this is the usual derivative. -/
theorem isDerivative_iff_hasDerivAt {a b x : ℝ} (hx : x ∈ Ioo a b) (f : ℝ → ℝ) (c : ℝ) :
    IsDerivative (Ioo a b) f c x ↔ HasDerivAt f c x := by
  rw [isDerivative_iff]
  exact ⟨fun h => h.hasDerivAt (Ioo_mem_nhds hx.1 hx.2), fun h => h.hasDerivWithinAt⟩

/-- What holds for all small `h ≠ 0`, written with a `δ`. Only `h` with `x + h` in the interval
matter. -/
theorem small_iff {a b x : ℝ} (hx : x ∈ Ioo a b) (P : ℝ → Prop) :
    (∀ᶠ h in 𝓝[≠] (0 : ℝ), P h) ↔
      ∃ δ > 0, ∀ h, |h| < δ → x + h ∈ Ioo a b → h ≠ 0 → P h := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  simp only [Real.dist_eq, sub_zero, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨δ, hδ, H⟩
    exact ⟨δ, hδ, fun h h1 _ h2 => H h1 h2⟩
  · rintro ⟨δ, hδ, H⟩
    refine ⟨min δ (min (x - a) (b - x)), by simp [hδ, hx.1, hx.2], fun h h1 h2 => ?_⟩
    simp only [lt_min_iff] at h1
    have := abs_lt.1 h1.2.1
    have := abs_lt.1 h1.2.2
    exact H h h1.1 ⟨by linarith, by linarith⟩ h2

theorem quotient_iff (f : ℝ → ℝ) (c x : ℝ) :
    HasDerivAt f c x ↔ Tendsto (fun h => (f (x + h) - f x) / h) (𝓝[≠] 0) (𝓝 c) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul, div_eq_inv_mul]

/-- `ana.deriv.derivative#table`. The area of the ring is its area in the plane, and a trapezium of
width `h` with parallel sides `p` and `q` has the area `(p + q) / 2 * h`. -/
theorem table :
    (∀ x : ℝ, HasDerivAt (fun x : ℝ => 5 * x ^ 2) (10 * x) x) ∧
    (∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x) ∧
    (∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.pi * x ^ 2) (2 * Real.pi * x) x) ∧
    (∀ x : ℝ, HasDerivAt (fun x : ℝ => 4 / 3 * Real.pi * x ^ 3) (4 * Real.pi * x ^ 2) x) ∧
    HasDerivAt Real.sin 1 0 ∧
    (¬ ∃ c, HasDerivAt (fun x : ℝ => |x|) c 0) ∧
    (∀ h : ℝ, h < 0 → (|h| - |0|) / h = -1) ∧
    (∀ h : ℝ, 0 < h → (|h| - |0|) / h = 1) ∧
    (∀ r h : ℝ, Real.pi * (r + h) ^ 2 =
      Real.pi * r ^ 2 + 2 * Real.pi * r * h + Real.pi * h ^ 2) ∧
    Tendsto (fun h : ℝ => Real.pi * h ^ 2 / h) (𝓝[≠] 0) (𝓝 0) ∧
    (∀ r h : ℝ, 0 ≤ r → 0 ≤ h →
      MeasureTheory.volume {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ r + h} =
        ENNReal.ofReal ((2 * Real.pi * r + 2 * Real.pi * (r + h)) / 2 * h)) := by
  have sq : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := fun x => by
    simpa using hasDerivAt_pow 2 x
  refine ⟨fun x => ?_, sq, fun x => ?_, fun x => ?_, ?_, ?_, fun h hh => ?_, fun h hh => ?_,
    fun r h => by ring, ?_, fun r h hr hh => ?_⟩
  · convert (sq x).const_mul 5 using 1; ring
  · convert (sq x).const_mul Real.pi using 1; ring
  · convert (hasDerivAt_pow 3 x).const_mul (4 / 3 * Real.pi) using 1; norm_num; ring
  · simpa using Real.hasDerivAt_sin 0
  · rintro ⟨c, hc⟩
    exact not_differentiableAt_abs_zero hc.differentiableAt
  · rw [abs_of_neg hh, abs_zero, sub_zero, neg_div, div_self hh.ne]
  · rw [abs_of_pos hh, abs_zero, sub_zero, div_self hh.ne']
  · have : Tendsto (fun h : ℝ => Real.pi * h) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using (continuous_const_mul Real.pi).tendsto (0 : ℝ))
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have : h ≠ 0 := hh
    field_simp
  · have e : {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ r + h} = Metric.closedBall 0 (r + h) \ Metric.ball 0 r := by
      ext z; simp [and_comm]
    have p : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t ^ 2 * (NNReal.pi : ENNReal) =
        ENNReal.ofReal (t ^ 2 * Real.pi) := fun t ht => by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ht]
      congr 1
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [e, MeasureTheory.measure_sdiff
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)))
      measurableSet_ball.nullMeasurableSet MeasureTheory.measure_ball_lt_top.ne,
      Complex.volume_closedBall, Complex.volume_ball, p _ (by linarith), p _ hr,
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    ring

/-- `ana.deriv.derivative#move`. The product rule is proved on every set `I` (for `I` the whole line,
or for `x` inside `I`, this is the usual derivative). -/
theorem move :
    (∀ (I : Set ℝ) (f g : ℝ → ℝ) (f' g' x : ℝ), IsDerivative I f f' x → IsDerivative I g g' x →
      IsDerivative I (fun t => f t * g t) (f' * g x + f x * g') x) ∧
    (∀ x : ℝ, 0 < x → HasDerivAt (fun t => √t) (1 / (2 * √x)) x) ∧
    1 / (2 * √(100 : ℝ)) = 1 / 20 ∧
    (10.04987 < √(101 : ℝ) ∧ √(101 : ℝ) < 10.04988) ∧
    (∀ (f : ℝ → ℝ) (a b x c : ℝ), x ∈ Ioo a b → (∀ y ∈ Ioo a b, f x ≤ f y) →
      IsDerivative (Ioo a b) f c x → c = 0) ∧
    (∀ (f : ℝ → ℝ) (a b x c : ℝ), x ∈ Ioo a b → IsDerivative (Ioo a b) f c x → 0 < c →
      ∃ δ > 0, Ioo (x - δ) (x + δ) ⊆ Ioo a b ∧
        (∀ z, x - δ < z → z < x → f z < f x) ∧ ∀ z, x < z → z < x + δ → f x < f z) := by
  refine ⟨fun I f g f' g' x hf hg => ?_, fun x hx => Real.hasDerivAt_sqrt hx.ne', ?_,
    ⟨?_, ?_⟩, fun f a b x c hx hm hf => ?_, fun f a b x c hx hf hc => ?_⟩
  · rw [isDerivative_iff] at *
    exact hf.mul hg
  · rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [isDerivative_iff_hasDerivAt hx] at hf
    have : IsLocalMin f x := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hm y hy
    exact this.hasDerivAt_eq_zero hf
  · rw [isDerivative_iff_hasDerivAt hx, quotient_iff] at hf
    obtain ⟨δ, hδ, H⟩ := (small_iff hx _).1 (hf.eventually (lt_mem_nhds hc))
    refine ⟨min δ (min (x - a) (b - x)), by simp [hδ, hx.1, hx.2], ?_, fun z h1 h2 => ?_,
      fun z h1 h2 => ?_⟩
    · rintro z ⟨h1, h2⟩
      have l1 := min_le_right δ (min (x - a) (b - x))
      have l2 := min_le_left (x - a) (b - x)
      have l3 := min_le_right (x - a) (b - x)
      exact ⟨by linarith, by linarith⟩
    all_goals
      have l0 := min_le_left δ (min (x - a) (b - x))
      have l1 := min_le_right δ (min (x - a) (b - x))
      have l2 := min_le_left (x - a) (b - x)
      have l3 := min_le_right (x - a) (b - x)
      have := H (z - x) (abs_lt.2 ⟨by linarith, by linarith⟩) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (sub_ne_zero.2 (by first | exact h2.ne | exact h1.ne'))
      rw [add_sub_cancel] at this
    · rw [lt_div_iff_of_neg (sub_neg.2 h2)] at this
      linarith
    · rw [lt_div_iff₀ (sub_pos.2 h1)] at this
      linarith

/-- `ana.deriv.derivative#best`: the three descriptions of the derivative. Only the values of `f` on
the open interval from `a` to `b` are used. -/
theorem best (f : ℝ → ℝ) (a b x c : ℝ) (hx : x ∈ Ioo a b) :
    List.TFAE [
      IsDerivative (Ioo a b) f c x,
      ∀ m, m ≠ c → ∃ δ > 0, ∀ h, |h| < δ → x + h ∈ Ioo a b →
        |f (x + h) - f x - c * h| ≤ |f (x + h) - f x - m * h|,
      (∀ m, c < m → ∃ δ > 0,
        (∀ h, 0 < h → h < δ → x + h ∈ Ioo a b → f (x + h) < f x + m * h) ∧
        ∀ h, -δ < h → h < 0 → x + h ∈ Ioo a b → f x + m * h < f (x + h)) ∧
      ∀ m, m < c → ∃ δ > 0,
        (∀ h, 0 < h → h < δ → x + h ∈ Ioo a b → f x + m * h < f (x + h)) ∧
        ∀ h, -δ < h → h < 0 → x + h ∈ Ioo a b → f (x + h) < f x + m * h] := by
  rw [isDerivative_iff_hasDerivAt hx, quotient_iff]
  have key : ∀ m h : ℝ, h ≠ 0 → f (x + h) - f x - m * h = ((f (x + h) - f x) / h - m) * h :=
    fun m h h0 => by field_simp
  tfae_have 1 → 2 := by
    intro H m hm
    have h1 : Tendsto (fun h => |(f (x + h) - f x) / h - c|) (𝓝[≠] 0) (𝓝 |c - c|) :=
      (H.sub_const c).abs
    have h2 : Tendsto (fun h => |(f (x + h) - f x) / h - m|) (𝓝[≠] 0) (𝓝 |c - m|) :=
      (H.sub_const m).abs
    obtain ⟨δ, hδ, D⟩ := (small_iff hx _).1
      (h1.eventually_lt h2 (by simpa [sub_eq_zero] using hm.symm))
    refine ⟨δ, hδ, fun h h3 h4 => ?_⟩
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    · rw [key c h h0, key m h h0, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (D h h3 h4 h0).le (abs_nonneg h)
  tfae_have 2 → 1 := by
    intro H
    have near : ∀ m, m ≠ c → ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        |(f (x + h) - f x) / h - c| ≤ |(f (x + h) - f x) / h - m| := by
      intro m hm
      obtain ⟨δ, hδ, D⟩ := H m hm
      refine (small_iff hx _).2 ⟨δ, hδ, fun h h1 h2 h0 => ?_⟩
      have := D h h1 h2
      rw [key c h h0, key m h h0, abs_mul, abs_mul] at this
      exact le_of_mul_le_mul_right this (abs_pos.2 h0)
    refine tendsto_order.2 ⟨fun m hm => ?_, fun m hm => ?_⟩
    · filter_upwards [near m hm.ne] with h hh
      have := sq_le_sq.2 hh
      nlinarith
    · filter_upwards [near m hm.ne'] with h hh
      have := sq_le_sq.2 hh
      nlinarith
  tfae_have 1 → 3 := by
    intro H
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · obtain ⟨δ, hδ, D⟩ := (small_iff hx _).1 (H.eventually (gt_mem_nhds hm))
      refine ⟨δ, hδ, fun h h1 h2 h3 => ?_, fun h h1 h2 h3 => ?_⟩
      · have := D h (abs_lt.2 ⟨by linarith, h2⟩) h3 h1.ne'
        rw [div_lt_iff₀ h1] at this
        linarith
      · have := D h (abs_lt.2 ⟨h1, by linarith⟩) h3 h2.ne
        rw [div_lt_iff_of_neg h2] at this
        linarith
    · obtain ⟨δ, hδ, D⟩ := (small_iff hx _).1 (H.eventually (lt_mem_nhds hm))
      refine ⟨δ, hδ, fun h h1 h2 h3 => ?_, fun h h1 h2 h3 => ?_⟩
      · have := D h (abs_lt.2 ⟨by linarith, h2⟩) h3 h1.ne'
        rw [lt_div_iff₀ h1] at this
        linarith
      · have := D h (abs_lt.2 ⟨h1, by linarith⟩) h3 h2.ne
        rw [lt_div_iff_of_neg h2] at this
        linarith
  tfae_have 3 → 1 := by
    rintro ⟨H1, H2⟩
    refine tendsto_order.2 ⟨fun m hm => ?_, fun m hm => ?_⟩
    · obtain ⟨δ, hδ, D1, D2⟩ := H2 m hm
      refine (small_iff hx _).2 ⟨δ, hδ, fun h h1 h2 h0 => ?_⟩
      have h1 := abs_lt.1 h1
      rcases lt_or_gt_of_ne h0 with h0 | h0
      · rw [lt_div_iff_of_neg h0]
        linarith [D2 h h1.1 h0 h2]
      · rw [lt_div_iff₀ h0]
        linarith [D1 h h0 h1.2 h2]
    · obtain ⟨δ, hδ, D1, D2⟩ := H1 m hm
      refine (small_iff hx _).2 ⟨δ, hδ, fun h h1 h2 h0 => ?_⟩
      have h1 := abs_lt.1 h1
      rcases lt_or_gt_of_ne h0 with h0 | h0
      · rw [div_lt_iff_of_neg h0]
        linarith [D2 h h1.1 h0 h2]
      · rw [div_lt_iff₀ h0]
        linarith [D1 h h0 h1.2 h2]
  tfae_finish

/-- `ana.deriv.derivative#rivals`: what one gets when the words of the definition are changed. -/
theorem rivals :
    (∀ (f : ℝ → ℝ) (x : ℝ), ContinuousAt f x → ∀ c : ℝ,
      Tendsto (fun h => f (x + h) - f x - c * h) (𝓝 0) (𝓝 0)) ∧
    HasDerivAt (fun x : ℝ => x * √|x|) 0 0 ∧
    (¬ ∃ K : ℝ, ∃ δ > 0, ∀ h : ℝ, |h| < δ → |h * √(|h|)| ≤ K * h ^ 2) ∧
    (HasDerivAt (fun x : ℝ => x ^ 3) 3 1 ∧ ∀ x : ℝ, (1 : ℝ) ^ 3 + 3 * (x - 1) = 3 * x - 2) ∧
    (∀ x : ℝ, x ^ 3 = 3 * x - 2 ↔ x = 1 ∨ x = -2) ∧
    (∀ a : ℝ, ∃! p : ℝ × ℝ, p.1 = a ∧ p.2 = p.1 ^ 2) ∧
    (∀ f : ℝ → ℝ, f 0 = 0 → (∀ x, x ≠ 0 → f x = x * Real.sin (Real.pi / x)) →
      (∀ n : ℕ, 1 ≤ n → f (1 / n) / (1 / n) = 0) ∧
      (∀ δ > 0, ∃ h, 0 < h ∧ h < δ ∧ f h / h = 1) ∧
      ¬ ∃ c, HasDerivAt f c 0) := by
  refine ⟨fun f x hf c => ?_, ?_, ?_, ⟨?_, fun x => by ring⟩, fun x => ?_, fun a => ?_,
    fun f f0 hf => ?_⟩
  · have h1 : Tendsto (fun h => f (x + h)) (𝓝 0) (𝓝 (f x)) := by
      refine Tendsto.comp hf ?_
      simpa using (continuous_const_add x).tendsto (0 : ℝ)
    have h2 : Tendsto (fun h : ℝ => c * h) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul c).tendsto (0 : ℝ)
    simpa using (h1.sub_const (f x)).sub h2
  · rw [quotient_iff]
    have : Tendsto (fun h : ℝ => √|h|) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa [Function.comp_def] using (Real.continuous_sqrt.comp continuous_abs).tendsto (0 : ℝ))
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have : h ≠ 0 := hh
    simp [this]
  · rintro ⟨K, δ, hδ, H⟩
    -- take `h = t²` with `t` small
    obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t < min 1 (min δ (1 / (|K| + 1))) :=
      exists_between (by positivity)
    simp only [lt_min_iff] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    have h4 : t ^ 2 < δ := by nlinarith
    have := H (t ^ 2) (by rwa [abs_of_pos (by positivity)])
    rw [abs_of_pos (show (0 : ℝ) < t ^ 2 by positivity), Real.sqrt_sq ht0.le,
      abs_of_pos (by positivity)] at this
    rw [lt_div_iff₀ (by positivity)] at h3
    have h5 : t ^ 3 * 1 ≤ t ^ 3 * (K * t) := by nlinarith
    have h6 := le_of_mul_le_mul_left h5 (by positivity)
    nlinarith [le_abs_self K]
  · simpa using hasDerivAt_pow 3 (1 : ℝ)
  · constructor
    · intro h
      have : (x - 1) ^ 2 * (x + 2) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · left; linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h]
      · right; linarith
    · rintro (rfl | rfl) <;> norm_num
  · refine ⟨(a, a ^ 2), ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨p, q⟩ ⟨h1, h2⟩
    simp only at h1 h2
    rw [h2, h1]
  · have A : ∀ n : ℕ, 1 ≤ n → f (1 / n) / (1 / n) = 0 := by
      intro n hn
      have : (n : ℝ) ≠ 0 := by positivity
      rw [hf _ (by positivity), mul_div_cancel_left₀ _ (by positivity), div_div_eq_mul_div,
        div_one, mul_comm Real.pi, Real.sin_nat_mul_pi]
    have B : ∀ δ > 0, ∃ h, 0 < h ∧ h < δ ∧ f h / h = 1 := by
      intro δ hδ
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
      have hd : (0 : ℝ) < 2 * n + 1 / 2 := by positivity
      refine ⟨1 / (2 * n + 1 / 2), by positivity, ?_, ?_⟩
      · rw [div_lt_comm₀ hd hδ]
        linarith [show (0 : ℝ) ≤ n by positivity]
      · rw [hf _ (by positivity), mul_div_cancel_left₀ _ (by positivity), div_div_eq_mul_div,
          div_one, show Real.pi * (2 * n + 1 / 2) = Real.pi / 2 + n * (2 * Real.pi) by ring,
          Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    refine ⟨A, B, ?_⟩
    rintro ⟨c, hc⟩
    rw [quotient_iff] at hc
    simp only [zero_add, f0, sub_zero] at hc
    have hs : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, |h| < δ → h ≠ 0 → |f h / h - c| < ε := by
      intro ε hε
      obtain ⟨δ, hδ, D⟩ := Metric.tendsto_nhdsWithin_nhds.1 hc ε hε
      exact ⟨δ, hδ, fun h h1 h0 => by simpa [Real.dist_eq] using D h0 (by simpa using h1)⟩
    obtain ⟨δ, hδ, D⟩ := hs (1 / 2) (by norm_num)
    obtain ⟨h, h0, h1, h2⟩ := B δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have d1 := D h (by rwa [abs_of_pos h0]) h0.ne'
    have hp : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    have d2 := D (1 / ((n + 1 : ℕ) : ℝ)) (by rw [abs_of_pos hp]; push_cast; exact hn) hp.ne'
    rw [h2] at d1
    rw [A (n + 1) (by omega)] at d2
    rw [abs_lt] at d1 d2
    linarith [d1.2, d2.1]

/-- `ana.deriv.derivative#neighbours`. The polynomials may have their coefficients in any
commutative ring `R` that acts on the ring `S` with the element `ε`, in particular in `S` itself. -/
theorem neighbours :
    (∀ (f : ℝ → ℝ) (c x : ℝ), HasDerivAt f c x ↔
      ∃ q : ℝ → ℝ, ContinuousAt q 0 ∧ (∀ h, f (x + h) = f x + q h * h) ∧ q 0 = c) ∧
    (∀ a b x : ℝ, HasDerivAt (fun x => a * x + b) a x) ∧
    (∀ (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (ε : S), ε ^ 2 = 0 →
      ∀ (f : Polynomial R) (x : S), Polynomial.aeval (x + ε) f =
        Polynomial.aeval x f + Polynomial.aeval x (Polynomial.derivative f) * ε) ∧
    (∀ (f : ℝ → ℝ) (c x : ℝ), HasDerivAt f c x →
      Tendsto (fun h => (f (x + h) - f (x - h)) / (2 * h)) (𝓝[≠] 0) (𝓝 c)) ∧
    (∀ h : ℝ, h ≠ 0 → (|0 + h| - |0 - h|) / (2 * h) = 0) ∧
    (∀ (I : Set ℝ) (f : ℝ → ℝ) (c x : ℝ), IsDerivative I f c x → ContinuousWithinAt f I x) ∧
    (∀ (f : ℝ → ℝ) (c x : ℝ), HasDerivAt f c x → ContinuousAt f x) ∧
    (∀ u v : ℝ → ℝ, Differentiable ℝ u → Differentiable ℝ v →
      Differentiable ℝ (fun t => u t + v t) ∧ Differentiable ℝ (fun t => u t * v t) ∧
      (∀ x, deriv (fun t => u t + v t) x = deriv u x + deriv v x) ∧
      ∀ x, deriv (fun t => u t * v t) x = u x * deriv v x + v x * deriv u x) := by
  refine ⟨fun f c x => ?_, fun a b x => ?_, fun R S _ _ _ ε hε f x => ?_, fun f c x hf => ?_,
    fun h _ => by simp, fun I f c x hf => ((isDerivative_iff _ _ _ _).1 hf).continuousWithinAt,
    fun f c x hf => hf.continuousAt, fun u v hu hv => ⟨hu.fun_add hv, hu.fun_mul hv,
      fun x => deriv_fun_add (hu x) (hv x), fun x => ?_⟩⟩
  · rw [quotient_iff]
    constructor
    · intro H
      refine ⟨Function.update (fun h => (f (x + h) - f x) / h) 0 c, continuousAt_update_same.2 H,
        fun h => ?_, by simp⟩
      rcases eq_or_ne h 0 with rfl | h0
      · simp
      · rw [Function.update_of_ne h0]
        field_simp
        ring
    · rintro ⟨q, hq, H, rfl⟩
      refine (hq.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have : h ≠ 0 := hh
      rw [H h]
      field_simp
      ring
  · simpa using ((hasDerivAt_id x).const_mul a).add_const b
  · exact Polynomial.aeval_add_of_sq_eq_zero f x ε hε
  · rw [quotient_iff] at hf
    have neg : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (continuous_neg (G := ℝ)).tendsto 0), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with h hh
      simpa using hh
    have := (hf.add (hf.comp neg)).div_const 2
    rw [add_self_div_two] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have : h ≠ 0 := hh
    simp only [Function.comp, ← sub_eq_add_neg]
    field_simp
    ring
  · rw [deriv_fun_mul (hu x) (hv x)]
    ring

/-- `ana.deriv.derivative#problems`. The rule for `1 / f` is proved on every set `I`. -/
theorem problems :
    (∀ f : ℝ → ℝ, (∀ x y, |f y - f x| ≤ (y - x) ^ 2) →
      (∀ x, HasDerivAt f 0 x) ∧ ∃ k, ∀ x, f x = k) ∧
    (∀ (I : Set ℝ) (f : ℝ → ℝ) (c x : ℝ), IsDerivative I f c x → f x ≠ 0 →
      IsDerivative I (fun t => 1 / f t) (-c / f x ^ 2) x) := by
  refine ⟨fun f hf => ?_, fun I f c x hf h0 => ?_⟩
  · have d : ∀ x, HasDerivAt f 0 x := by
      intro x
      rw [quotient_iff]
      refine squeeze_zero_norm (a := fun h => |h|) (fun h => ?_)
        (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_abs (G := ℝ)).tendsto 0))
      have := hf x (x + h)
      rw [add_sub_cancel_left, ← sq_abs] at this
      rw [Real.norm_eq_abs, abs_div]
      exact div_le_of_le_mul₀ (abs_nonneg _) (abs_nonneg _) (by rwa [← sq])
    exact ⟨d, f 0, fun x => is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
      (fun x => (d x).deriv) x 0⟩
  · rw [isDerivative_iff] at *
    simpa only [one_div] using hf.fun_inv h0

end Arche.Drills.Claims.DerivativeOfAFunction
