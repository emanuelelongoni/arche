import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.IntegrableExpMul
import Arche.Lessons.LargeDeviations.Legendre

/-!
# The rate function of a random variable
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal
open Arche.Lessons.LargeDeviations.Legendre

namespace Arche.Lessons.LargeDeviations.RateFunction

/-! ### The transform of a convex function that touches the line `t ↦ t m` at `0` -/

section Tangent

variable {f : ℝ → EReal} {m : ℝ}

/-- The idea of the proof: the function lies over its tangent at `0`. -/
lemma tangent_zero (hbot : ∀ t, f t ≠ ⊥) (hconv : IsConvex f) (h0 : f 0 = 0)
    (hnear : ∀ᶠ t in 𝓝 0, f t ≠ ⊤) (hd : HasDerivAt (fun t ↦ (f t).toReal) m 0) (t : ℝ) :
    ((t * m : ℝ) : EReal) ≤ f t := by
  have := tangent hbot hconv hnear hd t
  rw [h0] at this
  convert this using 2
  simp [mul_comm]

lemma transform_nonneg (h0 : f 0 = 0) (x : ℝ) : 0 ≤ transform f x := by
  have := le_transform f x 0
  rw [h0] at this
  simpa using this

/-- The terms with `t = s` and `t = -s` show that the sublevel sets are bounded. -/
lemma transform_compact (hbot : ∀ t, f t ≠ ⊥) (hnear : ∀ᶠ t in 𝓝 0, f t ≠ ⊤) (c : ℝ) :
    IsCompact {x | transform f x ≤ c} := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have h1 : f (ε / 2) ≠ ⊤ := hball (by simp [abs_of_pos hε, hε])
  have h2 : f (-(ε / 2)) ≠ ⊤ := hball (by simp [abs_of_pos hε, hε])
  obtain ⟨u, hu⟩ := (top_or_real (hbot _)).resolve_left h1
  obtain ⟨v, hv⟩ := (top_or_real (hbot _)).resolve_left h2
  have hs : 0 < ε / 2 := by positivity
  refine (isCompact_closedBall (0 : ℝ) ((c + max u v) / (ε / 2))).of_isClosed_subset
    (transform_lsc f c) fun x hx ↦ ?_
  have hx := (transform_le_iff f x c).1 hx
  have hx1 := hx (ε / 2)
  have hx2 := hx (-(ε / 2))
  rw [hu, EReal.coe_le_coe_iff] at hx1
  rw [hv, EReal.coe_le_coe_iff] at hx2
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, le_div_iff₀ hs]
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [le_max_left u v]
  · linarith [le_max_right u v]

/-- The transform vanishes exactly at the slope `m`. If `x ≠ m`, then `t x - f t` has the value `0`
and a derivative different from `0` at `t = 0`, so it has a positive value. -/
lemma transform_eq_zero_iff (hbot : ∀ t, f t ≠ ⊥) (hconv : IsConvex f) (h0 : f 0 = 0)
    (hnear : ∀ᶠ t in 𝓝 0, f t ≠ ⊤) (hd : HasDerivAt (fun t ↦ (f t).toReal) m 0) (x : ℝ) :
    transform f x = 0 ↔ x = m := by
  constructor
  · intro hx
    have h1 := (transform_le_iff f x 0).1 (by rw [hx]; simp)
    have hg : HasDerivAt (fun t ↦ t * x - (f t).toReal) (x - m) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).fun_sub hd
    have hmax : IsLocalMax (fun t ↦ t * x - (f t).toReal) 0 := by
      filter_upwards [hnear] with t ht
      have := h1 t
      rw [← EReal.coe_toReal ht (hbot t), EReal.coe_le_coe_iff] at this
      simp only [h0, EReal.toReal_zero]
      linarith
    have := hmax.hasDerivAt_eq_zero hg
    linarith
  · rintro rfl
    refine le_antisymm ?_ (transform_nonneg h0 x)
    have := (transform_le_iff f x 0).2 fun t ↦ by
      simpa using tangent_zero hbot hconv h0 hnear hd t
    simpa using this

/-- To the right of `m` negative `t` can be left out of the supremum. -/
lemma transform_right (hbot : ∀ t, f t ≠ ⊥) (hconv : IsConvex f) (h0 : f 0 = 0)
    (hnear : ∀ᶠ t in 𝓝 0, f t ≠ ⊤) (hd : HasDerivAt (fun t ↦ (f t).toReal) m 0) {x : ℝ}
    (hx : m ≤ x) : transform f x = ⨆ (t : ℝ) (_ : 0 ≤ t), ((t * x : ℝ) : EReal) - f t := by
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup₂_le fun t _ ↦ le_transform f x t)
  rcases le_or_gt 0 t with ht | ht
  · exact le_iSup₂ (f := fun (t : ℝ) (_ : 0 ≤ t) ↦ ((t * x : ℝ) : EReal) - f t) t ht
  · refine le_trans ?_
      (le_iSup₂ (f := fun (t : ℝ) (_ : 0 ≤ t) ↦ ((t * x : ℝ) : EReal) - f t) 0 le_rfl)
    rw [h0]
    have h1 : ((t * x : ℝ) : EReal) - f t ≤ ((0 : ℝ) : EReal) := by
      rw [sub_le_coe_iff]
      refine le_trans ?_ (tangent_zero hbot hconv h0 hnear hd t)
      rw [EReal.coe_le_coe_iff]
      nlinarith
    simpa using h1

lemma transform_left (hbot : ∀ t, f t ≠ ⊥) (hconv : IsConvex f) (h0 : f 0 = 0)
    (hnear : ∀ᶠ t in 𝓝 0, f t ≠ ⊤) (hd : HasDerivAt (fun t ↦ (f t).toReal) m 0) {x : ℝ}
    (hx : x ≤ m) : transform f x = ⨆ (t : ℝ) (_ : t ≤ 0), ((t * x : ℝ) : EReal) - f t := by
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup₂_le fun t _ ↦ le_transform f x t)
  rcases le_or_gt t 0 with ht | ht
  · exact le_iSup₂ (f := fun (t : ℝ) (_ : t ≤ 0) ↦ ((t * x : ℝ) : EReal) - f t) t ht
  · refine le_trans ?_
      (le_iSup₂ (f := fun (t : ℝ) (_ : t ≤ 0) ↦ ((t * x : ℝ) : EReal) - f t) 0 le_rfl)
    rw [h0]
    have h1 : ((t * x : ℝ) : EReal) - f t ≤ ((0 : ℝ) : EReal) := by
      rw [sub_le_coe_iff]
      refine le_trans ?_ (tangent_zero hbot hconv h0 hnear hd t)
      rw [EReal.coe_le_coe_iff]
      nlinarith
    simpa using h1

end Tangent

/-! ### The logarithm of the exponential moments -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `Λ(t) = ln E(exp (t X))`, with the value `∞` if the expectation is infinite. -/
noncomputable def logMoment (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) : EReal :=
  ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P)

/-- The rate function of `X`: the Legendre transform of `Λ`. -/
noncomputable def rate (X : Ω → ℝ) (P : Measure Ω) : ℝ → EReal := transform (logMoment X P)

variable {X : Ω → ℝ} {P : Measure Ω}

lemma logMoment_le_iff (t c : ℝ) : logMoment X P t ≤ c ↔
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P ≤ ENNReal.ofReal (Real.exp c) := by
  rw [logMoment, ← EReal.exp_coe, ← ENNReal.log_le_log_iff, EReal.log_exp]

lemma logMoment_zero [IsProbabilityMeasure P] : logMoment X P 0 = 0 := by simp [logMoment]

lemma logMoment_ne_bot [IsProbabilityMeasure P] (hX : AEMeasurable X P) (t : ℝ) :
    logMoment X P t ≠ ⊥ := by
  rw [logMoment, Ne, ENNReal.log_eq_bot_iff, lintegral_eq_zero_iff' (by fun_prop)]
  intro h
  have : ∀ᵐ _ ∂P, False := h.mono fun ω hω ↦ by
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hω
    exact (Real.exp_pos _).not_ge hω
  exact IsProbabilityMeasure.ne_zero P (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 this))

/-- `Λ(t)` is finite exactly if `exp (t X)` is integrable. -/
lemma logMoment_ne_top_iff (hX : AEMeasurable X P) (t : ℝ) :
    logMoment X P t ≠ ⊤ ↔ Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
  rw [Integrable, and_iff_right (by fun_prop),
    hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), lt_top_iff_ne_top,
    logMoment, Ne, ENNReal.log_eq_top_iff]

/-- Where `Λ` is finite it is the logarithm of a real expectation. -/
lemma logMoment_eq_log [IsProbabilityMeasure P] {t : ℝ}
    (ht : Integrable (fun ω ↦ Real.exp (t * X ω)) P) :
    logMoment X P t = Real.log (∫ ω, Real.exp (t * X ω) ∂P) := by
  rw [logMoment, ← ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ENNReal.log_ofReal_of_pos (integral_exp_pos ht)]

/-- Step 1, convexity. The weighted mean of the exponentials has an expectation of at most `1`. -/
lemma logMoment_convex [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    IsConvex (logMoment X P) := by
  rw [isConvex_iff (logMoment_ne_bot hX)]
  intro s t l a b h0 h1 ha hb
  rw [logMoment_le_iff] at ha hb ⊢
  have h1' : 0 < 1 - l := sub_pos.2 h1
  have key : ∀ ω, ENNReal.ofReal (Real.exp (((1 - l) * s + l * t) * X ω))
      ≤ ENNReal.ofReal (Real.exp ((1 - l) * a + l * b)) *
        (ENNReal.ofReal ((1 - l) * Real.exp (-a)) * ENNReal.ofReal (Real.exp (s * X ω)) +
          ENNReal.ofReal (l * Real.exp (-b)) * ENNReal.ofReal (Real.exp (t * X ω))) := by
    intro ω
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hc := convexOn_exp.2 (mem_univ (s * X ω - a)) (mem_univ (t * X ω - b)) h1'.le h0.le
      (by ring)
    simp only [smul_eq_mul] at hc
    calc Real.exp (((1 - l) * s + l * t) * X ω)
        = Real.exp ((1 - l) * a + l * b)
          * Real.exp ((1 - l) * (s * X ω - a) + l * (t * X ω - b)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((1 - l) * a + l * b)
          * ((1 - l) * Real.exp (s * X ω - a) + l * Real.exp (t * X ω - b)) := by gcongr
      _ = _ := by 
          simp only [sub_eq_add_neg (_ * X ω), Real.exp_add (_ * X ω)]; ring
  have hone : ∀ (p q : ℝ), 0 ≤ p → ENNReal.ofReal (p * Real.exp (-q)) * ENNReal.ofReal (Real.exp q)
      = ENNReal.ofReal p := by
    intro p q hp
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]; simp
  refine (lintegral_mono key).trans ?_
  rw [lintegral_const_mul'' _ (by fun_prop), lintegral_add_left' (by fun_prop),
    lintegral_const_mul'' _ (by fun_prop), lintegral_const_mul'' _ (by fun_prop)]
  calc _ ≤ ENNReal.ofReal (Real.exp ((1 - l) * a + l * b)) *
        (ENNReal.ofReal ((1 - l) * Real.exp (-a)) * ENNReal.ofReal (Real.exp a) +
          ENNReal.ofReal (l * Real.exp (-b)) * ENNReal.ofReal (Real.exp b)) := by gcongr
    _ = _ := by
      rw [hone _ _ h1'.le, hone _ _ h0.le, ← ENNReal.ofReal_add h1'.le h0.le]; simp

/-- Step 1, lower semicontinuity, by Fatou's lemma. -/
lemma logMoment_lsc (hX : AEMeasurable X P) : IsLsc (logMoment X P) := by
  intro c
  refine IsSeqClosed.isClosed fun u t hu hlim ↦ ?_
  have hu' : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (u k * X ω)) ∂P ≤ ENNReal.ofReal (Real.exp c) :=
    fun k ↦ (logMoment_le_iff _ _).1 (hu k)
  refine (logMoment_le_iff _ _).2 ?_
  have hpt : ∀ ω, liminf (fun k ↦ ENNReal.ofReal (Real.exp (u k * X ω))) atTop
      = ENNReal.ofReal (Real.exp (t * X ω)) := fun ω ↦
    (((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp
      (hlim.mul_const (X ω))).liminf_eq
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P
      = ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal (Real.exp (u k * X ω))) atTop ∂P := by simp_rw [hpt]
    _ ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (Real.exp (u k * X ω)) ∂P) atTop :=
        lintegral_liminf_le' fun k ↦ by fun_prop
    _ ≤ ENNReal.ofReal (Real.exp c) := liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨k, hk⟩ := hb.exists
        exact hk.trans (hu' k)

/-- Step 1, the majorant of the difference quotients. -/
lemma quotient_bound {x t h η : ℝ} (hη : 0 < η) (hh : |h| ≤ η) (hh0 : h ≠ 0) :
    |h⁻¹ * (Real.exp ((t + h) * x) - Real.exp (t * x))|
      ≤ η⁻¹ * (Real.exp ((t + 2 * η) * x) + Real.exp ((t - 2 * η) * x)) := by
  -- `|exp y - 1| ≤ |y| exp |y|`, the mean value theorem for the exponential function
  have hmv : ∀ y : ℝ, |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
    intro y
    rw [abs_le]
    constructor
    · have h1 := Real.add_one_le_exp y
      have h2 := Real.one_le_exp (abs_nonneg y)
      nlinarith [abs_nonneg y, neg_abs_le y]
    · have h1 := Real.add_one_le_exp (-y)
      have h2 : Real.exp y - 1 ≤ y * Real.exp y := by
        have : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos y]
      refine h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self y) (Real.exp_pos y).le).trans ?_)
      gcongr
      exact le_abs_self y
  have h1 : Real.exp ((t + h) * x) - Real.exp (t * x)
      = Real.exp (t * x) * (Real.exp (h * x) - 1) := by rw [mul_sub, ← Real.exp_add]; ring_nf
  have hpos : 0 < |h| := abs_pos.2 hh0
  have hηx : η * |x| ≤ Real.exp (η * |x|) := (by linarith : _ ≤ η * |x| + 1).trans
    (Real.add_one_le_exp _)
  calc |h⁻¹ * (Real.exp ((t + h) * x) - Real.exp (t * x))|
      = |h|⁻¹ * (Real.exp (t * x) * |Real.exp (h * x) - 1|) := by
        rw [h1, abs_mul, abs_mul, abs_inv, abs_of_pos (Real.exp_pos _)]
    _ ≤ |h|⁻¹ * (Real.exp (t * x) * (|h * x| * Real.exp |h * x|)) := by
        gcongr; exact hmv _
    _ = |x| * Real.exp (t * x + |h| * |x|) := by
        rw [abs_mul, Real.exp_add]; field_simp
    _ ≤ |x| * Real.exp (t * x + η * |x|) := by gcongr
    _ = η⁻¹ * ((η * |x|) * Real.exp (t * x + η * |x|)) := by field_simp
    _ ≤ η⁻¹ * (Real.exp (η * |x|) * Real.exp (t * x + η * |x|)) := by gcongr
    _ = η⁻¹ * Real.exp (t * x + 2 * η * |x|) := by rw [← Real.exp_add]; ring_nf
    _ ≤ η⁻¹ * (Real.exp ((t + 2 * η) * x) + Real.exp ((t - 2 * η) * x)) := by
        gcongr
        rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · have : t * x + 2 * η * x = (t + 2 * η) * x := by ring
          rw [this]; linarith [Real.exp_pos ((t - 2 * η) * x)]
        · have : t * x + 2 * η * -x = (t - 2 * η) * x := by ring
          rw [this]; linarith [Real.exp_pos ((t + 2 * η) * x)]

/-- Step 1, the derivative of the exponential moment, by dominated convergence. -/
lemma moment_hasDerivAt (hX : AEMeasurable X P) {t : ℝ}
    (ht : t ∈ interior {t | logMoment X P t < ⊤}) :
    Integrable (fun ω ↦ X ω * Real.exp (t * X ω)) P ∧
    HasDerivAt (fun t ↦ ∫ ω, Real.exp (t * X ω) ∂P) (∫ ω, X ω * Real.exp (t * X ω) ∂P) t := by
  have hint : ∀ u, u ∈ {t | logMoment X P t < ⊤} → Integrable (fun ω ↦ Real.exp (u * X ω)) P :=
    fun u hu ↦ (logMoment_ne_top_iff hX u).1 (ne_of_lt hu)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ht)
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, 2 * η < ε := ⟨ε / 4, by positivity, by linarith⟩
  have hin : ∀ h, |h| ≤ 2 * η → Integrable (fun ω ↦ Real.exp ((t + h) * X ω)) P := fun h hh ↦
    hint _ (hball (by rw [Metric.mem_ball, Real.dist_eq]; simpa using hh.trans_lt hηε))
  have hp := hin (2 * η) (by rw [abs_of_pos (by positivity)])
  have hm : Integrable (fun ω ↦ Real.exp ((t - 2 * η) * X ω)) P :=
    hin (-(2 * η)) (by rw [abs_neg, abs_of_pos (by positivity)])
  have h0 : Integrable (fun ω ↦ Real.exp (t * X ω)) P := by simpa using hin 0 (by simp; positivity)
  have hbd : Integrable (fun ω ↦ η⁻¹ *
      (Real.exp ((t + 2 * η) * X ω) + Real.exp ((t - 2 * η) * X ω))) P :=
    (hp.add hm).const_mul _
  -- the pointwise limit of the difference quotients
  have hlim : ∀ ω, Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.exp ((t + h) * X ω) - Real.exp (t * X ω)))
      (𝓝[≠] 0) (𝓝 (X ω * Real.exp (t * X ω))) := by
    intro ω
    have : HasDerivAt (fun u ↦ Real.exp (u * X ω)) (X ω * Real.exp (t * X ω)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).mul_const (X ω)).exp
    simpa [smul_eq_mul] using this.tendsto_slope_zero
  have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ η ∧ h ≠ 0 := by
    refine (eventually_nhdsWithin_of_eventually_nhds ?_).and self_mem_nhdsWithin
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hη] with h hh
    simpa using hh
  refine ⟨?_, ?_⟩
  · refine hbd.mono' (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
    refine le_of_tendsto (hlim ω).norm ?_
    filter_upwards [hev] with h hh using quotient_bound hη hh.1 hh.2
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hdom := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := 𝓝[≠] (0 : ℝ))
      (F := fun h ω ↦ h⁻¹ * (Real.exp ((t + h) * X ω) - Real.exp (t * X ω)))
      (f := fun ω ↦ X ω * Real.exp (t * X ω)) _
      (Eventually.of_forall fun h ↦ by fun_prop)
      (by filter_upwards [hev] with h hh using ae_of_all _ fun ω ↦ quotient_bound hη hh.1 hh.2)
      hbd (ae_of_all _ hlim)
    refine hdom.congr' ?_
    filter_upwards [hev] with h hh
    rw [integral_const_mul, integral_sub (hin h (hh.1.trans (by linarith))) h0, smul_eq_mul]

/-- Step 1, the derivative of `Λ`. -/
lemma logMoment_hasDerivAt [IsProbabilityMeasure P] (hX : AEMeasurable X P) {t : ℝ}
    (ht : t ∈ interior {t | logMoment X P t < ⊤}) :
    HasDerivAt (fun t ↦ (logMoment X P t).toReal)
      ((∫ ω, X ω * Real.exp (t * X ω) ∂P) / ∫ ω, Real.exp (t * X ω) ∂P) t := by
  have h0 := (logMoment_ne_top_iff hX t).1 (ne_of_lt (interior_subset ht))
  refine ((moment_hasDerivAt hX ht).2.log (integral_exp_pos h0).ne').congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.1 ht] with u hu
  rw [logMoment_eq_log ((logMoment_ne_top_iff hX u).1 (ne_of_lt hu)), EReal.toReal_coe]

/-- The consequences of Step 1 at the point `0`: the mean exists and is the slope there. -/
lemma mean_facts [IsProbabilityMeasure P] (hX : AEMeasurable X P) {τ : ℝ} (hτ : 0 < τ)
    (hfin : ∀ t, |t| < τ → logMoment X P t < ⊤) :
    Integrable X P ∧ (∀ᶠ t in 𝓝 0, logMoment X P t ≠ ⊤) ∧
      HasDerivAt (fun t ↦ (logMoment X P t).toReal) (∫ ω, X ω ∂P) 0 := by
  have hmem : {t | logMoment X P t < ⊤} ∈ 𝓝 (0 : ℝ) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 hτ) fun t ht ↦ hfin t (by simpa using ht)
  have hin := mem_interior_iff_mem_nhds.2 hmem
  refine ⟨by simpa using (moment_hasDerivAt hX hin).1, ?_, ?_⟩
  · filter_upwards [hmem] with t ht using ne_of_lt ht
  · simpa using logMoment_hasDerivAt hX hin

/-- Step 4. Chernoff's inequality for one exponent. -/
lemma chernoff_right (hX : AEMeasurable X P) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((t * x : ℝ) : EReal) - logMoment X P t ≤ -ENNReal.log (P {ω | x ≤ X ω}) := by
  have h1 : ENNReal.ofReal (Real.exp (t * x)) * P {ω | x ≤ X ω}
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P := by
    refine le_trans ?_ (mul_meas_ge_le_lintegral₀ (by fun_prop) (ENNReal.ofReal (Real.exp (t * x))))
    gcongr with ω
    intro hω
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω ht))
  have h2 := ENNReal.log_le_log h1
  rw [ENNReal.log_mul_add, ← EReal.exp_coe, EReal.log_exp] at h2
  rw [EReal.le_neg]
  refine (?_ : _ ≤ logMoment X P t - ((t * x : ℝ) : EReal)).trans ?_
  · rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
      add_comm]
    exact h2
  · rw [EReal.neg_sub (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
      sub_eq_add_neg, add_comm]

lemma logMoment_neg (t : ℝ) : logMoment (fun ω ↦ -X ω) P t = logMoment X P (-t) := by
  simp [logMoment]

lemma chernoff_left (hX : AEMeasurable X P) (x : ℝ) {t : ℝ} (ht : t ≤ 0) :
    ((t * x : ℝ) : EReal) - logMoment X P t ≤ -ENNReal.log (P {ω | X ω ≤ x}) := by
  have := chernoff_right (P := P) hX.neg (-x) (neg_nonneg.2 ht)
  simpa [logMoment, Pi.neg_def] using this

/-- prob.deviations.rate.proof. Let `X` be a real random variable whose exponential moments are
finite near `0`, `Λ = logMoment X P`, `m = E(X)` and `I = rate X P`. Then `X` is integrable, and the
parts (a) to (d) of the atom hold. -/
theorem rateFunction [IsProbabilityMeasure P] (hX : AEMeasurable X P) {τ : ℝ} (hτ : 0 < τ)
    (hfin : ∀ t, |t| < τ → logMoment X P t < ⊤) :
    Integrable X P ∧
    -- (a)
    ((∀ t, logMoment X P t ≠ ⊥) ∧ IsConvex (logMoment X P) ∧ IsLsc (logMoment X P) ∧
      logMoment X P 0 = 0 ∧ OrdConnected {t | logMoment X P t < ⊤} ∧
      (∀ t ∈ interior {t | logMoment X P t < ⊤},
        Integrable (fun ω ↦ X ω * Real.exp (t * X ω)) P ∧
        HasDerivAt (fun t ↦ (logMoment X P t).toReal)
          ((∫ ω, X ω * Real.exp (t * X ω) ∂P) / ∫ ω, Real.exp (t * X ω) ∂P) t) ∧
      HasDerivAt (fun t ↦ (logMoment X P t).toReal) (∫ ω, X ω ∂P) 0) ∧
    -- (b)
    (IsConvex (rate X P) ∧ (∀ x, 0 ≤ rate X P x) ∧ (∀ c : ℝ, IsCompact {x | rate X P x ≤ c}) ∧
      (∀ x, rate X P x = 0 ↔ x = ∫ ω, X ω ∂P) ∧
      ∀ t, logMoment X P t = ⨆ x : ℝ, ((t * x : ℝ) : EReal) - rate X P x) ∧
    -- (c)
    ((∀ x, ∫ ω, X ω ∂P ≤ x →
        rate X P x = ⨆ (t : ℝ) (_ : 0 ≤ t), ((t * x : ℝ) : EReal) - logMoment X P t) ∧
      ∀ x, x ≤ ∫ ω, X ω ∂P →
        rate X P x = ⨆ (t : ℝ) (_ : t ≤ 0), ((t * x : ℝ) : EReal) - logMoment X P t) ∧
    -- (d)
    (∀ x, ∫ ω, X ω ∂P ≤ x → P {ω | x ≤ X ω} ≤ EReal.exp (-rate X P x)) ∧
    ∀ x, x ≤ ∫ ω, X ω ∂P → P {ω | X ω ≤ x} ≤ EReal.exp (-rate X P x) := by
  have hbot := logMoment_ne_bot (P := P) hX
  have hconv := logMoment_convex (P := P) hX
  have hlsc := logMoment_lsc (P := P) hX
  have h0 := logMoment_zero (X := X) (P := P)
  obtain ⟨hint, hnear, hd⟩ := mean_facts hX hτ hfin
  have hp : ∃ p, logMoment X P p ≠ ⊤ := ⟨0, by rw [h0]; simp⟩
  have hL := legendre _ hbot hp hconv hlsc
  have hr := fun x hx ↦ transform_right (x := x) hbot hconv h0 hnear hd hx
  have hl := fun x hx ↦ transform_left (x := x) hbot hconv h0 hnear hd hx
  refine ⟨hint, ⟨hbot, hconv, hlsc, h0, ⟨fun a ha b hb t ht ↦ ?_⟩, fun t ht ↦
    ⟨(moment_hasDerivAt hX ht).1, logMoment_hasDerivAt hX ht⟩, hd⟩,
    ⟨hL.1.2.1, transform_nonneg h0, transform_compact hbot hnear,
      transform_eq_zero_iff hbot hconv h0 hnear hd, fun t ↦ ?_⟩, ⟨hr, hl⟩, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · refine lt_top_iff_ne_top.2 ((logMoment_ne_top_iff hX t).2 ?_)
    exact ProbabilityTheory.integrable_exp_mul_of_le_of_le
      ((logMoment_ne_top_iff hX a).1 (ne_of_lt ha)) ((logMoment_ne_top_iff hX b).1 (ne_of_lt hb))
      ht.1 ht.2
  · conv_lhs => rw [← hL.2.1]
    simp only [transform, rate, mul_comm]
  · rw [← ENNReal.log_le_log_iff, EReal.log_exp, EReal.le_neg, rate, hr x hx]
    exact iSup₂_le fun t ht ↦ chernoff_right hX x ht
  · rw [← ENNReal.log_le_log_iff, EReal.log_exp, EReal.le_neg, rate, hl x hx]
    exact iSup₂_le fun t ht ↦ chernoff_left hX x ht

end Arche.Lessons.LargeDeviations.RateFunction
