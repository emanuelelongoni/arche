import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.HasLaw
import Arche.Lessons.LargeDeviations.Cramer

/-!
# Long and short waiting times
-/

open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped ENNReal
open Arche.Lessons.LargeDeviations.Legendre Arche.Lessons.LargeDeviations.RateFunction
  Arche.Lessons.LargeDeviations.Cramer

namespace Arche.Lessons.LargeDeviations.Waiting

/-- The law with the density `exp (-x)` for `x > 0`. -/
noncomputable def waitingLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (Real.exp (-x))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}

/-! ### Step 1: the rate function -/

omit [IsProbabilityMeasure P] in
/-- `E(exp (t X)) = 1 / (1 - t)` for `t < 1`. -/
lemma logMoment_lt (hX : HasLaw X waitingLaw P) {t : ℝ} (ht : t < 1) :
    logMoment X P t = ((-Real.log (1 - t) : ℝ) : EReal) := by
  have h1 : 0 < 1 - t := by linarith
  have e : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P = ENNReal.ofReal (1 - t)⁻¹ := by
    rw [← lintegral_map' (f := fun y ↦ ENNReal.ofReal (Real.exp (t * y))) (by fun_prop)
      hX.aemeasurable, hX.map_eq, waitingLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (by fun_prop)]
    have e1 : ∀ y : ℝ, ((fun x ↦ ENNReal.ofReal (Real.exp (-x))) *
        fun y ↦ ENNReal.ofReal (Real.exp (t * y))) y
        = ENNReal.ofReal (Real.exp ((t - 1) * y)) := fun y ↦ by
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
    rw [lintegral_congr e1, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (by linarith) 0) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      integral_exp_mul_Ioi (by linarith)]
    congr 1
    rw [mul_zero, Real.exp_zero, ← neg_sub 1 t, div_neg, neg_div, neg_neg, one_div]
  rw [logMoment, e, ENNReal.log_ofReal_of_pos (by positivity), Real.log_inv]

omit [IsProbabilityMeasure P] in
/-- `E(exp (t X)) = ∞` for `t ≥ 1`. -/
lemma logMoment_ge (hX : HasLaw X waitingLaw P) {t : ℝ} (ht : 1 ≤ t) : logMoment X P t = ⊤ := by
  rw [logMoment, ENNReal.log_eq_top_iff,
    ← lintegral_map' (f := fun y ↦ ENNReal.ofReal (Real.exp (t * y))) (by fun_prop)
      hX.aemeasurable, hX.map_eq, waitingLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (by fun_prop), ← top_le_iff]
  calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Ioi (0 : ℝ), 1 := by simp
    _ ≤ _ := setLIntegral_mono (by fun_prop) fun y (hy : 0 < y) ↦ by
        rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ENNReal.one_le_ofReal, Real.one_le_exp_iff]
        nlinarith

/-- For `x > 0` the function `t x + ln (1 - t)` on `t < 1` is largest at `t = 1 - 1 / x`. -/
lemma max_at {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : t < 1) :
    t * x + Real.log (1 - t) ≤ x - 1 - Real.log x := by
  let g : ℝ → ℝ := fun t ↦ t * x + Real.log (1 - t)
  have hx' : 0 < 1 / x := by positivity
  set t₀ := 1 - 1 / x with ht₀
  have hval : g t₀ = x - 1 - Real.log x := by
    change t₀ * x + Real.log (1 - t₀) = _
    rw [ht₀, sub_sub_cancel, one_div, Real.log_inv]; field_simp; ring
  have hg : ∀ t < 1, HasDerivAt g (x - 1 / (1 - t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    refine HasDerivAt.congr_deriv (((hasDerivAt_id t).mul_const x).fun_add
      (h1.log (by linarith))) ?_
    ring
  have hcont : ContinuousOn g (Iio 1) := fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  -- the derivative decreases and vanishes at `t₀`
  have hdec : ∀ s t : ℝ, s ≤ t → t < 1 → x - 1 / (1 - t) ≤ x - 1 / (1 - s) := fun s t hst ht ↦ by
    have := one_div_le_one_div_of_le (by linarith : 0 < 1 - t) (by linarith : 1 - t ≤ 1 - s)
    linarith
  have hzero : x - 1 / (1 - t₀) = 0 := by rw [ht₀]; simp
  have ht₀1 : t₀ < 1 := by linarith
  change g t ≤ _
  rw [← hval]
  rcases le_total t t₀ with h | h
  · have hsub : Iic t₀ ⊆ Iio 1 := fun s hs ↦ lt_of_le_of_lt hs ht₀1
    refine monotoneOn_of_deriv_nonneg (convex_Iic t₀) (hcont.mono hsub)
      (fun s hs ↦ (hg s (hsub (interior_subset hs))).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_) h self_mem_Iic h
    have hs' := interior_subset hs
    rw [(hg s (hsub hs')).deriv, ← hzero]
    exact hdec s t₀ hs' ht₀1
  · refine antitoneOn_of_deriv_nonpos (convex_Ico t₀ 1) (hcont.mono fun s hs ↦ hs.2)
      (fun s hs ↦ (hg s (interior_subset hs).2).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_) ⟨le_rfl, ht₀1⟩ ⟨h, ht⟩ h
    have hs' := interior_subset hs
    rw [(hg s hs'.2).deriv, ← hzero]
    exact hdec t₀ s hs'.1 hs'.2

omit [IsProbabilityMeasure P] in
/-- Step 1. The rate function is `x - 1 - ln x` for `x > 0`. -/
lemma rate_eq (hX : HasLaw X waitingLaw P) {x : ℝ} (hx : 0 < x) :
    rate X P x = ((x - 1 - Real.log x : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun t ↦ ?_) ?_
  · rcases lt_or_ge t 1 with ht | ht
    · rw [logMoment_lt hX ht, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [max_at hx ht]
    · rw [logMoment_ge hX ht]; simp
  · have hx' : 0 < 1 / x := by positivity
    refine le_trans (le_of_eq ?_) (le_transform (logMoment X P) x (1 - 1 / x))
    rw [logMoment_lt hX (by linarith), ← EReal.coe_sub]
    congr 1
    rw [sub_sub_cancel, one_div, Real.log_inv]; field_simp

/-! ### The mean and the variance -/

omit [IsProbabilityMeasure P] in
lemma integral_pow (hX : HasLaw X waitingLaw P) (k : ℕ) : ∫ ω, X ω ^ k ∂P = k.factorial := by
  rw [← integral_map (f := fun y : ℝ ↦ y ^ k) hX.aemeasurable (by fun_prop), hX.map_eq, waitingLaw,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp),
    ← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

omit [IsProbabilityMeasure P] in
lemma mean_eq (hX : HasLaw X waitingLaw P) : ∫ ω, X ω ∂P = 1 := by simpa using integral_pow hX 1

lemma variance_eq_one (hX : HasLaw X waitingLaw P) : Var[X; P] = 1 := by
  have h2 := integral_pow hX 2
  have hint : Integrable (fun ω ↦ X ω ^ 2) P := by
    by_contra h
    rw [integral_undef h] at h2
    norm_num [Nat.factorial] at h2
  have hmem : MemLp X 2 P :=
    (memLp_two_iff_integrable_sq hX.aemeasurable.aestronglyMeasurable).2 hint
  have h3 : ∫ ω, (X ^ 2) ω ∂P = 2 := by simpa [Nat.factorial] using h2
  rw [variance_eq_sub hmem, h3, mean_eq hX]; norm_num

/-! ### Step 2: the limits -/

omit [IsProbabilityMeasure P] in
/-- An open interval inside `(0, ∞)` has a positive probability. -/
lemma interval_pos (hX : HasLaw X waitingLaw P) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < P {ω | X ω ∈ Ioo a b} := by
  have h1 : P {ω | X ω ∈ Ioo a b} = waitingLaw (Ioo a b) := by
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioo]; rfl
  rw [h1, pos_iff_ne_zero]
  intro h
  have hac : volume.restrict (Ioi (0 : ℝ)) ≪ waitingLaw :=
    withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun x ↦ by
      simpa using Real.exp_pos (-x))
  have h2 := hac h
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha)),
    Real.volume_Ioo] at h2
  simp only [ENNReal.ofReal_eq_zero] at h2
  linarith

/-! ### Step 3: the comparison -/

/-- `g(u) = u² / 2 - u + ln (1 + u)` increases from `g(0) = 0`. -/
lemma rate_right_lt {u : ℝ} (hu : 0 < u) : u - Real.log (1 + u) < u ^ 2 / 2 := by
  have hg : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - u + Real.log (1 + u)) (u ^ 2 / (1 + u)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 u := by simpa using (hasDerivAt_id u).const_add 1
    have hne : 1 + u ≠ 0 := by positivity
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id u).pow 2).div_const 2).fun_sub
      (hasDerivAt_id u)).fun_add (h1.log hne)) ?_
    simp only [id]
    field_simp
    ring
  have hmono : StrictMonoOn (fun u : ℝ ↦ u ^ 2 / 2 - u + Real.log (1 + u)) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hu' : 0 < u := hu
    rw [(hg u hu'.le).deriv]
    positivity
  have := hmono self_mem_Ici (show (0 : ℝ) ≤ u from hu.le) hu
  norm_num at this
  linarith

/-- `h(u) = -u - ln (1 - u) - u² / 2` increases from `h(0) = 0`. -/
lemma rate_left_gt {u : ℝ} (hu : 0 < u) (hu1 : u < 1) : u ^ 2 / 2 < -u - Real.log (1 - u) := by
  have hg : ∀ u : ℝ, u < 1 →
      HasDerivAt (fun u : ℝ ↦ -u - Real.log (1 - u) - u ^ 2 / 2) (u ^ 2 / (1 - u)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
    have hne : 1 - u ≠ 0 := by linarith
    refine HasDerivAt.congr_deriv (((hasDerivAt_id u).fun_neg.fun_sub (h1.log hne)).fun_sub
      (((hasDerivAt_id u).pow 2).div_const 2)) ?_
    simp only [id]
    field_simp
    ring
  have hmono : StrictMonoOn (fun u : ℝ ↦ -u - Real.log (1 - u) - u ^ 2 / 2) (Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      (fun u hu ↦ (hg u hu.2).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ico] at hu
    rw [(hg u hu.2).deriv]
    exact div_pos (pow_pos hu.1 2) (by linarith [hu.2])
  have := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu.le, hu1⟩ hu
  norm_num at this
  linarith

/-- x.prob.deviations.waiting.solution. For independent waiting times `Xs 0, Xs 1, …` with the
density `exp (-x)` on `x > 0`, and `0 < u < 1`: the mean and the variance are `1`; the rate
function; (a) the two limits; (b) the event `M_n ≥ 1 + u` is more likely for large `n`, and the logarithm of
the quotient has the positive rate `I(1 - u) - I(1 + u)`; (c) the comparison of the rates with
`u² / 2`. -/
theorem waiting {Xs : ℕ → Ω → ℝ} (hind : iIndepFun Xs P) (hlaw : ∀ i, HasLaw (Xs i) waitingLaw P)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (∀ i, ∫ ω, Xs i ω ∂P = 1 ∧ Var[Xs i; P] = 1) ∧
    (∀ x : ℝ, 0 < x → rate (Xs 0) P x = ((x - 1 - Real.log x : ℝ) : EReal)) ∧
    -- (a)
    (Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) *
        ENNReal.log (P {ω | 1 + u ≤ avg Xs n ω})) atTop
        (𝓝 ((-(u - Real.log (1 + u)) : ℝ) : EReal)) ∧
      Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) *
        ENNReal.log (P {ω | avg Xs n ω ≤ 1 - u})) atTop
        (𝓝 ((-(-u - Real.log (1 - u)) : ℝ) : EReal))) ∧
    -- (b)
    ((∀ᶠ n in atTop, P {ω | avg Xs n ω ≤ 1 - u} < P {ω | 1 + u ≤ avg Xs n ω}) ∧
      Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) *
        ENNReal.log (P {ω | 1 + u ≤ avg Xs n ω} / P {ω | avg Xs n ω ≤ 1 - u})) atTop
        (𝓝 (((-u - Real.log (1 - u)) - (u - Real.log (1 + u)) : ℝ) : EReal)) ∧
      0 < (-u - Real.log (1 - u)) - (u - Real.log (1 + u))) ∧
    -- (c)
    u - Real.log (1 + u) < u ^ 2 / 2 ∧ u ^ 2 / 2 < -u - Real.log (1 - u) := by
  have hid : ∀ i, IdentDistrib (Xs i) (Xs 0) P P := fun i ↦ (hlaw i).identDistrib (hlaw 0)
  have hfin : ∀ t : ℝ, |t| < 1 → logMoment (Xs 0) P t < ⊤ := fun t ht ↦ by
    rw [logMoment_lt (hlaw 0) (lt_of_abs_lt ht)]; exact EReal.coe_lt_top _
  have hm := mean_eq (hlaw 0)
  have hr := fun (x : ℝ) (hx : 0 < x) ↦ rate_eq (hlaw 0) hx
  have h1 := ((cramer (P := P) hind hid one_pos hfin).2.2 (1 + u) (by rw [hm]; linarith)
    ((interval_pos (hlaw 0) (a := 1 + u) (b := 2 + u) (by linarith) (by linarith)).trans_le
      (measure_mono fun ω hω ↦ hω.1))).1
  have h2 := cramer_left (P := P) hind hid one_pos hfin (x := 1 - u) (by rw [hm]; linarith)
    ((interval_pos (hlaw 0) (a := 0) (b := 1 - u) le_rfl (by linarith)).trans_le
      (measure_mono fun ω hω ↦ hω.2))
  rw [hr _ (by linarith), ← EReal.coe_neg, add_sub_cancel_left] at h1
  rw [hr _ (by linarith), ← EReal.coe_neg, show 1 - u - 1 = -u by ring] at h2
  have hc1 := rate_right_lt hu0
  have hc2 := rate_left_gt hu0 hu1
  refine ⟨fun i ↦ ⟨mean_eq (hlaw i), variance_eq_one (hlaw i)⟩, hr, ⟨h1, h2⟩, ⟨?_, ?_, by linarith⟩,
    hc1, hc2⟩
  · have ha := h1.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.2 (neg_lt_neg hc1)))
    have hb := h2.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.2 (neg_lt_neg hc2)))
    filter_upwards [ha, hb] with n hna hnb
    by_contra! hle
    have h3 : (((1 : ℝ) / n : ℝ) : EReal) * ENNReal.log (P {ω | 1 + u ≤ avg Xs n ω})
        ≤ (((1 : ℝ) / n : ℝ) : EReal) * ENNReal.log (P {ω | avg Xs n ω ≤ 1 - u}) :=
      mul_le_mul_of_nonneg_left (ENNReal.log_le_log hle) (by
        exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / n))
    exact absurd (hna.trans_le (h3.trans hnb.le)) (lt_irrefl _)
  · have h3 := (EReal.continuousAt_add_coe_coe _ _).tendsto.comp
      (h1.prodMk_nhds ((continuous_neg.tendsto _).comp h2))
    change Tendsto _ atTop (𝓝 (((-(u - Real.log (1 + u)) : ℝ) : EReal)
      + ((- -(-u - Real.log (1 - u)) : ℝ) : EReal))) at h3
    rw [← EReal.coe_add] at h3
    convert h3 using 2
    · rw [div_eq_mul_inv (P _), ENNReal.log_mul_add, ENNReal.log_inv,
        EReal.left_distrib_of_nonneg_of_ne_top
          (by exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / _)) (EReal.coe_ne_top _), mul_neg]
      rfl
    · congr 1; ring

end Arche.Lessons.LargeDeviations.Waiting
