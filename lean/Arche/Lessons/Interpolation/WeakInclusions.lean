import Arche.Lessons.Interpolation.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace Arche.Lessons.Interpolation.WeakInclusions
open Defs

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
variable {μ : Measure X} {f g : X → E} {p q : ℝ}

lemma eLpNorm_eq (hp : 0 < p) (f : X → E) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]

/-! ### Step 1 -/

/-- Step 1: `t^p d_f(t) ≤ ∫_{|f|>t} |f|^p ≤ ‖f‖_p^p`. -/
lemma weak_le_norm (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    weakSize p f μ ≤ eLpNorm f (ENNReal.ofReal p) μ := by
  refine iSup₂_le fun t ht => ?_
  rw [eLpNorm_eq hp f hf]
  have hS : NullMeasurableSet {x | t < ‖f x‖} μ :=
    nullMeasurableSet_lt aemeasurable_const hf.norm.aemeasurable
  have key : ENNReal.ofReal t ^ p * distribution f μ t ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    calc _ = ∫⁻ _ in {x | t < ‖f x‖}, ENNReal.ofReal t ^ p ∂μ := by
          rw [setLIntegral_const]; rfl
      _ ≤ ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ p ∂μ := by
          refine lintegral_mono_ae ((ae_restrict_mem₀ hS).mono fun x hx => ?_)
          rw [← ofReal_norm]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_of_lt hx)) hp.le
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h := ENNReal.rpow_le_rpow key (show 0 ≤ 1 / p by positivity)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h

/-! ### Step 2 -/

/-- The calculus in Step 2: for a decreasing `h` with the primitive `Φ`, the integral of
`p (t h(t))^(p-1) h(t)` up to `T` is at most `∫ p Φ^(p-1) Φ' = Φ(T)^p`. -/
lemma decreasing_area (hp : 1 ≤ p) {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) (ha : AntitoneOn h (Ioi 0))
    (hm : Measurable h) {T : ℝ} (hT : 0 < T) (hi : IntervalIntegrable h volume 0 T) :
    ∫⁻ t in Ioc 0 T, ENNReal.ofReal (p * (t * h t) ^ (p - 1) * h t) ≤
      ENNReal.ofReal ((∫ t in (0 : ℝ)..T, h t) ^ p) := by
  set Φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h s with hΦ
  have hsub : ∀ t ∈ Icc 0 T, IntervalIntegrable h volume 0 t := fun t ht =>
    hi.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
  -- the area under the decreasing function
  have harea : ∀ t ∈ Ioc 0 T, t * h t ≤ Φ t := by
    intro t ht
    have h1 : ∫ _ in (0 : ℝ)..t, h t ≤ Φ t := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le intervalIntegrable_const
        (hsub t ⟨ht.1.le, ht.2⟩) fun s hs => ha hs.1 ht.1 hs.2.le
    simpa using h1
  have hcont : ContinuousOn Φ (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rwa [uIcc_of_le hT.le] at this
  have hcontp : ContinuousOn (fun t => Φ t ^ (p - 1)) (Icc 0 T) :=
    hcont.rpow_const fun _ _ => Or.inr (by linarith)
  have hint : IntervalIntegrable (fun t => h t * p * Φ t ^ (p - 1)) volume 0 T :=
    (hi.mul_const p).mul_continuousOn (by rwa [uIcc_of_le hT.le])
  -- `Φ` has the derivative `h` where `h` is continuous
  have hcount : {t ∈ Ioi (0 : ℝ) | ¬ ContinuousWithinAt h (Ioi 0) t}.Countable :=
    ha.countable_not_continuousWithinAt
  have hftc : ∫ t in (0 : ℝ)..T, h t * p * Φ t ^ (p - 1) = Φ T ^ p - Φ 0 ^ p := by
    refine integral_eq_of_hasDerivAt_off_countable (fun t => Φ t ^ p) _ hcount
      ?_ ?_ hint
    · rw [uIcc_of_le hT.le]; exact hcont.rpow_const fun _ _ => Or.inr (by linarith)
    · intro t ht
      rw [min_eq_left hT.le, max_eq_right hT.le] at ht
      have hc : ContinuousAt h t := by
        have : ContinuousWithinAt h (Ioi 0) t := by
          by_contra hc; exact ht.2 ⟨ht.1.1, hc⟩
        exact this.continuousAt (Ioi_mem_nhds ht.1.1)
      exact (intervalIntegral.integral_hasDerivAt_right (hsub t ⟨ht.1.1.le, ht.1.2.le⟩)
        hm.stronglyMeasurable.stronglyMeasurableAtFilter hc).rpow_const (Or.inr hp)
  have hΦ0 : Φ 0 ^ p = 0 := by simp [hΦ, Real.zero_rpow (by linarith : p ≠ 0)]
  rw [hΦ0, sub_zero] at hftc
  have hΦn : ∀ t ∈ Ioc 0 T, 0 ≤ Φ t := fun t ht =>
    (mul_nonneg ht.1.le (h0 t)).trans (harea t ht)
  calc _ ≤ ∫⁻ t in Ioc 0 T, ENNReal.ofReal (h t * p * Φ t ^ (p - 1)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
        have : (t * h t) ^ (p - 1) ≤ Φ t ^ (p - 1) :=
          Real.rpow_le_rpow (mul_nonneg ht.1.le (h0 t)) (harea t ht) (by linarith)
        calc _ = h t * p * (t * h t) ^ (p - 1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left this (mul_nonneg (h0 t) (by linarith))
    _ = ENNReal.ofReal (Φ T ^ p) := by
        rw [← hftc, intervalIntegral.integral_of_le hT.le, ofReal_integral_eq_lintegral_ofReal]
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hint
        · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
          exact mul_nonneg (mul_nonneg (h0 t) (by linarith)) (Real.rpow_nonneg (hΦn t ht) _)

/-- Step 2: `‖f‖_p ≤ ‖f‖_{p,1}`. -/
lemma norm_le_lorentz (hp : 1 ≤ p) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ lorentzSize p f μ := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne (lorentzSize p f μ) ∞ with hL | hL
  · rw [hL]; exact le_top
  have hd : ∀ t, 0 < t → distribution f μ t ^ (1 / p) ≠ ∞ := fun t ht =>
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (distribution_lt_top hp0 hL ht).ne
  set h : ℝ → ℝ := fun t => (distribution f μ t ^ (1 / p)).toReal with hh
  have h0 : ∀ t, 0 ≤ h t := fun t => ENNReal.toReal_nonneg
  have hm : Measurable h := (measurable_root p f μ).ennreal_toReal
  have hof : ∀ t, 0 < t → ENNReal.ofReal (h t) = distribution f μ t ^ (1 / p) := fun t ht =>
    ENNReal.ofReal_toReal (hd t ht)
  have ha : AntitoneOn h (Ioi 0) := fun s hs t _ hst =>
    ENNReal.toReal_mono (hd s hs)
      (ENNReal.rpow_le_rpow (distribution_antitone hst) (by positivity))
  have hup : ∀ T : ℝ, ∫⁻ t in Ioc 0 T, ENNReal.ofReal (h t) ≤ lorentzSize p f μ := fun T => by
    rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht => hof t ht.1]
    exact lintegral_mono_set Ioc_subset_Ioi_self
  have hi : ∀ T : ℝ, 0 < T → IntervalIntegrable h volume 0 T := fun T hT => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact (hup T).trans_lt hL.lt_top
  have hΦ : ∀ T : ℝ, 0 < T → ENNReal.ofReal (∫ t in (0 : ℝ)..T, h t) ≤ lorentzSize p f μ := by
    intro T hT
    rw [intervalIntegral.integral_of_le hT.le, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hi T hT)) (ae_of_all _ h0)]
    exact hup T
  -- the integrand `p t^(p-1) d_f(t)` is `p (t d_f(t)^(1/p))^(p-1) d_f(t)^(1/p)`
  have hrew : ∀ t, 0 < t → ENNReal.ofReal (p * t ^ (p - 1)) * distribution f μ t =
      ENNReal.ofReal (p * (t * h t) ^ (p - 1) * h t) := by
    intro t ht
    have : distribution f μ t = ENNReal.ofReal (h t ^ p) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (h0 t) hp0.le, hof t ht, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [this, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow ht.le (h0 t)]
    have h2 : h t ^ p = h t ^ (p - 1) * h t := by
      rcases (h0 t).eq_or_lt with h3 | h3
      · rw [← h3, Real.zero_rpow hp0.ne', mul_zero]
      · rw [Real.rpow_sub_one h3.ne']; field_simp
    rw [h2]; ring
  have hmain : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ lorentzSize p f μ ^ p := by
    rw [lintegral_rpow_layers hf hp0, setLIntegral_congr_fun measurableSet_Ioi
      fun t (ht : t ∈ Ioi (0 : ℝ)) => hrew t ht]
    have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 ((n : ℝ) + 1) := by
      ext t
      simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_ge t
        exact ⟨n, ht, by linarith⟩
      · rintro ⟨_, ht, _⟩; exact ht
    rw [hU, setLIntegral_iUnion_of_directed]
    · refine iSup_le fun n => (decreasing_area hp h0 ha hm (by positivity)
        (hi _ (by positivity))).trans ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (intervalIntegral.integral_nonneg (by positivity)
        fun t _ => h0 t) hp0.le]
      exact ENNReal.rpow_le_rpow (hΦ _ (by positivity)) hp0.le
    · refine Monotone.directed_le fun m n hmn => Ioc_subset_Ioc_right ?_
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
  rw [eLpNorm_eq hp0 f hf]
  calc _ ≤ (lorentzSize p f μ ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hmain (by positivity)
    _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-! ### Step 3 -/

/-- Step 3 for a measurable function: test on `{|f| > t} ∩ X_n`, then let `n → ∞`. -/
lemma weak_le_test' [SigmaFinite μ] (hp : 1 < p) (hf : StronglyMeasurable f) :
    weakSize p f μ ≤ testSize p f μ := by
  have hp0 : 0 < p := by linarith
  refine iSup₂_le fun t ht => ?_
  have hS : MeasurableSet {x | t < ‖f x‖} := measurableSet_lt measurable_const hf.norm.measurable
  -- the test on a subset of finite measure
  have key : ∀ A : Set X, MeasurableSet A → A ⊆ {x | t < ‖f x‖} → μ A < ∞ →
      ENNReal.ofReal t * μ A ^ (1 / p) ≤ testSize p f μ := by
    intro A hA hAS hfin
    rcases eq_or_ne (μ A) 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]; exact zero_le
    have h1 : ENNReal.ofReal t * μ A ≤ testSize p f μ * μ A ^ (1 - 1 / p) := by
      calc _ = ∫⁻ _ in A, ENNReal.ofReal t ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in A, ‖f x‖ₑ ∂μ := by
            refine setLIntegral_mono' hA fun x hx => ?_
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_of_lt (hAS hx))
        _ ≤ _ := setLIntegral_le_testSize hA hfin
    calc ENNReal.ofReal t * μ A ^ (1 / p)
        = ENNReal.ofReal t * μ A * μ A ^ (-(1 - 1 / p)) := by
          rw [mul_assoc]; congr 1
          nth_rewrite 2 [← ENNReal.rpow_one (μ A)]
          rw [← ENNReal.rpow_add _ _ h0 hfin.ne]; congr 1; ring
      _ ≤ testSize p f μ * μ A ^ (1 - 1 / p) * μ A ^ (-(1 - 1 / p)) := by gcongr
      _ = _ := by rw [mul_assoc, ← ENNReal.rpow_add _ _ h0 hfin.ne]; simp
  -- exhaustion by sets of finite measure
  have hlim : Tendsto (fun n => μ ({x | t < ‖f x‖} ∩ spanningSets μ n)) atTop
      (𝓝 (distribution f μ t)) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ)
      (s := fun n => {x | t < ‖f x‖} ∩ spanningSets μ n)
      fun m n hmn => inter_subset_inter_right _ (monotone_spanningSets μ hmn)
    rwa [← inter_iUnion, iUnion_spanningSets, inter_univ] at h
  have hlim' : Tendsto (fun n => ENNReal.ofReal t * μ ({x | t < ‖f x‖} ∩ spanningSets μ n) ^ (1 / p))
      atTop (𝓝 (ENNReal.ofReal t * distribution f μ t ^ (1 / p))) :=
    ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const.tendsto _).comp hlim)
      (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto' hlim' fun n => key _ (hS.inter (measurableSet_spanningSets μ n))
    inter_subset_left ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n))

/-- Step 3: `[f]_{p,∞} ≤ |||f|||_{p,∞}`. -/
lemma weak_le_test [SigmaFinite μ] (hp : 1 < p) (hf : AEStronglyMeasurable f μ) :
    weakSize p f μ ≤ testSize p f μ := by
  rw [weakSize_congr (by linarith) hf.ae_eq_mk, testSize_congr hf.ae_eq_mk]
  exact weak_le_test' hp hf.stronglyMeasurable_mk

/-! ### Step 4 -/

/-- If `[f]_{p,∞} = 0`, then `f = 0` almost everywhere. -/
lemma ae_zero_of_weak (hp : 0 < p) (h : weakSize p f μ = 0) : f =ᵐ[μ] 0 := by
  have hd : ∀ t : ℝ, 0 < t → μ {x | t < ‖f x‖} = 0 := by
    intro t ht
    have h1 : ENNReal.ofReal t * distribution f μ t ^ (1 / p) = 0 :=
      le_antisymm (h ▸ le_weakSize ht) zero_le
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (ENNReal.ofReal_eq_zero.mp h2) (not_le.mpr ht)
    · exact (ENNReal.rpow_eq_zero_iff_of_pos (by positivity)).mp h2
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, ¬ (1 / ((n : ℝ) + 1) < ‖f x‖) :=
    ae_all_iff.mpr fun n => by
      rw [ae_iff]; simpa using hd (1 / ((n : ℝ) + 1)) (by positivity)
  refine hall.mono fun x hx => ?_
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hne)
  exact hx n hn

/-- The integral in Step 4: `∫_0^∞ min(m, (a/t)^p) dt ≤ s m + a^p s^(1-p)/(p-1) = p' a m^(1-1/p)`
with `s = a m^(-1/p)`. -/
lemma min_integral (hp : 1 < p) {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    ∫⁻ t in Ioi (0 : ℝ), min (ENNReal.ofReal m) (ENNReal.ofReal (a ^ p * t ^ (-p))) ≤
      ENNReal.ofReal (p / (p - 1) * a * m ^ (1 - 1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set s := a * m ^ (-(1 / p)) with hs
  have hs0 : 0 < s := by positivity
  have hsplit : Ioi (0 : ℝ) = Ioc 0 s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs0.le).symm
  have h1 : ∫⁻ t in Ioc 0 s, min (ENNReal.ofReal m) (ENNReal.ofReal (a ^ p * t ^ (-p))) ≤
      ENNReal.ofReal (s * m) := by
    calc _ ≤ ∫⁻ _ in Ioc 0 s, ENNReal.ofReal m := lintegral_mono fun _ => min_le_left _ _
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
                    ENNReal.ofReal_mul hs0.le]
  have h2 : ∫⁻ t in Ioi s, min (ENNReal.ofReal m) (ENNReal.ofReal (a ^ p * t ^ (-p))) ≤
      ENNReal.ofReal (a ^ p * (s ^ (1 - p) / (p - 1))) := by
    calc _ ≤ ∫⁻ t in Ioi s, ENNReal.ofReal (a ^ p * t ^ (-p)) :=
          lintegral_mono fun _ => min_le_right _ _
      _ = ENNReal.ofReal (∫ t in Ioi s, a ^ p * t ^ (-p)) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (integrableOn_Ioi_rpow_of_lt (by linarith) hs0).const_mul _
          · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
            have : 0 < t := hs0.trans ht
            show 0 ≤ a ^ p * t ^ (-p)
            positivity
      _ = _ := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hs0]
          congr 2
          rw [show -p + 1 = -(p - 1) by ring, neg_div_neg_eq, show -(p - 1) = 1 - p by ring]
  rw [hsplit, lintegral_union measurableSet_Ioi (by
    rw [Set.disjoint_left]; exact fun x hx hx' => not_lt.mpr hx.2 hx')]
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e1 : s * m = a * m ^ (1 - 1 / p) := by
    rw [hs, mul_assoc]; congr 1
    nth_rewrite 2 [← Real.rpow_one m]
    rw [← Real.rpow_add hm]; congr 1; ring
  have e2 : a ^ p * s ^ (1 - p) = a * m ^ (1 - 1 / p) := by
    rw [hs, Real.mul_rpow ha.le (by positivity), ← mul_assoc, ← Real.rpow_add ha,
      ← Real.rpow_mul hm.le]
    have : -(1 / p) * (1 - p) = 1 - 1 / p := by field_simp; ring
    rw [this]; simp
  rw [← mul_div_assoc, e1, e2]
  field_simp; ring

/-- Step 4: `|||f|||_{p,∞} ≤ p' [f]_{p,∞}`. -/
lemma test_le_weak (hp : 1 < p) (hf : AEStronglyMeasurable f μ) :
    testSize p f μ ≤ ENNReal.ofReal (p / (p - 1)) * weakSize p f μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rcases eq_or_ne (weakSize p f μ) 0 with h0 | h0
  · have hz := ae_zero_of_weak hp0 h0
    refine testSize_le fun A _ _ _ => ?_
    rw [lintegral_congr_ae (g := fun _ => 0) ((ae_restrict_of_ae hz).mono fun x hx => by simp [hx])]
    simp
  rcases eq_or_ne (weakSize p f μ) ∞ with h1 | h1
  · rw [h1, ENNReal.mul_top (by simp; positivity)]; exact le_top
  refine testSize_le fun A hA hA0 hAf => ?_
  set a := (weakSize p f μ).toReal with ha
  set m := (μ A).toReal with hm
  have ha0 : 0 < a := ENNReal.toReal_pos h0 h1
  have hm0 : 0 < m := ENNReal.toReal_pos hA0.ne' hAf.ne
  have hae : weakSize p f μ = ENNReal.ofReal a := (ENNReal.ofReal_toReal h1).symm
  have hme : μ A = ENNReal.ofReal m := (ENNReal.ofReal_toReal hAf.ne).symm
  -- the bound of the distribution function by `a^p t^(-p)`
  have hd : ∀ t : ℝ, 0 < t → distribution f μ t ≤ ENNReal.ofReal (a ^ p * t ^ (-p)) := by
    intro t ht
    have h2 : distribution f μ t ^ (1 / p) ≤ ENNReal.ofReal (a / t) := by
      rw [ENNReal.ofReal_div_of_pos ht, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ht))
        (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← hae]
      exact le_weakSize ht
    have h3 := ENNReal.rpow_le_rpow h2 hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at h3
    rwa [Real.rpow_neg ht.le, ← div_eq_mul_inv, ← Real.div_rpow ha0.le ht.le]
  calc ∫⁻ x in A, ‖f x‖ₑ ∂μ = ∫⁻ t in Ioi (0 : ℝ), (μ.restrict A) {x | t < ‖f x‖} :=
        setLIntegral_layers hf A
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), min (ENNReal.ofReal m) (ENNReal.ofReal (a ^ p * t ^ (-p))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => le_min ?_ ?_
        · rw [← hme]
          exact (measure_mono (subset_univ _)).trans (by rw [Measure.restrict_apply_univ])
        · exact (Measure.restrict_apply_le _ _).trans (hd t ht)
    _ ≤ _ := min_integral hp ha0 hm0
    _ = _ := by
        rw [hae, hme, ENNReal.ofReal_rpow_of_pos hm0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

/-- The size that tests on sets satisfies the triangle inequality. -/
lemma testSize_add (hf : AEStronglyMeasurable f μ) :
    testSize p (f + g) μ ≤ testSize p f μ + testSize p g μ := by
  refine testSize_le fun A hA _ h1 => ?_
  calc ∫⁻ x in A, ‖(f + g) x‖ₑ ∂μ ≤ ∫⁻ x in A, (‖f x‖ₑ + ‖g x‖ₑ) ∂μ :=
        lintegral_mono fun x => eNorm_add_le _ _
    _ = ∫⁻ x in A, ‖f x‖ₑ ∂μ + ∫⁻ x in A, ‖g x‖ₑ ∂μ :=
        lintegral_add_left' hf.restrict.eNorm _
    _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (setLIntegral_le_testSize hA h1) (setLIntegral_le_testSize hA h1)

lemma testSize_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) :
    testSize p (c • f) μ = ‖c‖ₑ * testSize p f μ := by
  unfold testSize
  simp only [ENNReal.mul_iSup]
  refine iSup_congr fun A => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => ?_
  simp only [Pi.smul_apply, eNorm_smul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top, mul_left_comm]

/-- **ana.interpolation.weak-inclusions.proof** -/
theorem weakInclusions {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (μ : Measure X) (hp : 1 ≤ p) :
    -- (a), where each term may be `∞`
    (∀ f : X → E, AEStronglyMeasurable f μ →
      weakSize p f μ ≤ eLpNorm f (ENNReal.ofReal p) μ ∧
      eLpNorm f (ENNReal.ofReal p) μ ≤ lorentzSize p f μ) ∧
    -- (b)
    (∀ [SigmaFinite μ] (q : ℝ), 1 < p → 1 / p + 1 / q = 1 →
      (∀ f : X → E, AEStronglyMeasurable f μ →
        testSize p f μ = (⨆ (A : Set X) (_ : MeasurableSet A) (_ : 0 < μ A) (_ : μ A < ∞),
          μ A ^ (-(1 / q)) * ∫⁻ x in A, ‖f x‖ₑ ∂μ) ∧
        weakSize p f μ ≤ testSize p f μ ∧
        testSize p f μ ≤ ENNReal.ofReal q * weakSize p f μ ∧
        -- it is a norm on the functions with `[f]_{p,∞} < ∞`
        (testSize p f μ < ∞ ↔ weakSize p f μ < ∞) ∧
        (testSize p f μ = 0 ↔ f =ᵐ[μ] 0) ∧
        (∀ c : 𝕜, testSize p (c • f) μ = ‖c‖ₑ * testSize p f μ) ∧
        ∀ g : X → E, testSize p (f + g) μ ≤ testSize p f μ + testSize p g μ)) ∧
    -- the case `μ(X) = 0`
    (μ univ = 0 → ∀ f : X → E, testSize p f μ = 0 ∧ weakSize p f μ = 0) := by
  have hp0 : 0 < p := by linarith
  refine ⟨fun f hf => ⟨weak_le_norm hp0 hf, norm_le_lorentz hp hf⟩, ?_, ?_⟩
  · intro _ q hp1 hpq f hf
    have hq : p / (p - 1) = q := by
      have hq0 : q ≠ 0 := by
        rintro rfl
        rw [div_zero, add_zero, div_eq_one_iff_eq hp0.ne'] at hpq
        linarith
      have : p - 1 ≠ 0 := by linarith
      field_simp at hpq ⊢; linarith
    have hq' : 1 - 1 / p = 1 / q := by linarith
    have h3 := weak_le_test hp1 hf
    have h4 := test_le_weak hp1 hf
    rw [hq] at h4
    refine ⟨by unfold testSize; rw [hq'], h3, h4, ⟨fun h => h3.trans_lt h, fun h =>
      h4.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩, ⟨fun h => ?_, fun h => ?_⟩,
      testSize_smul, fun g => testSize_add hf⟩
    · exact ae_zero_of_weak hp0 (le_antisymm (h ▸ h3) zero_le)
    · rw [weakSize_congr hp0 h, weakSize_zero hp0, mul_zero] at h4
      exact le_antisymm h4 zero_le
  · intro h f
    have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp h
    have hz : f =ᵐ[μ] 0 := by rw [hμ]; exact ae_zero ▸ Filter.eventually_bot
    refine ⟨?_, by rw [weakSize_congr hp0 hz, weakSize_zero hp0]⟩
    exact le_antisymm (iSup_le fun A => iSup_le fun _ => iSup_le fun h0 => by simp [hμ] at h0)
      zero_le

/-! ### The examples of the definition `ana.interpolation.weak-spaces` -/

/-- For a measurable set all sizes of the indicator are `μ(A)^(1/p)`. -/
theorem indicator_sizes (hp : 1 ≤ p) {A : Set X} (hA : MeasurableSet A) :
    lorentzSize p (A.indicator fun _ => (1 : ℂ)) μ = μ A ^ (1 / p) ∧
    weakSize p (A.indicator fun _ => (1 : ℂ)) μ = μ A ^ (1 / p) ∧
    eLpNorm (A.indicator fun _ => (1 : ℂ)) (ENNReal.ofReal p) μ = μ A ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hm : AEStronglyMeasurable (A.indicator fun _ => (1 : ℂ)) μ :=
    (stronglyMeasurable_const.indicator hA).aestronglyMeasurable
  have h1 : lorentzSize p (A.indicator fun _ => (1 : ℂ)) μ ≤ μ A ^ (1 / p) := by
    simpa using lorentzSize_le_of_bound (μ := μ) (f := A.indicator fun _ => (1 : ℂ)) (A := A)
      (c := 1) hp0 fun x => by by_cases h : x ∈ A <;> simp [h]
  have h2 : μ A ^ (1 / p) ≤ weakSize p (A.indicator fun _ => (1 : ℂ)) μ := by
    have hl : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) * μ A ^ (1 / p)) atTop
        (𝓝 (ENNReal.ofReal 1 * μ A ^ (1 / p))) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inl (by simp))
      refine ENNReal.tendsto_ofReal ?_
      have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      simpa using this.const_sub 1
    rw [ENNReal.ofReal_one, one_mul] at hl
    refine le_of_tendsto' hl fun n => ?_
    have hn : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine le_trans ?_ (le_weakSize (t := 1 - 1 / ((n : ℝ) + 2)) (by linarith))
    gcongr
    refine measure_mono fun x hx => ?_
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [mem_ofPred_eq, indicator_of_mem hx, norm_one]; linarith
  have h3 := weak_le_norm hp0 hm
  have h4 := norm_le_lorentz hp hm
  exact ⟨le_antisymm h1 (h2.trans (h3.trans h4)), le_antisymm (h3.trans (h4.trans h1)) h2,
    le_antisymm (h4.trans h1) (h2.trans h3)⟩

/-- On `ℝ^n`, `n ≥ 1`, the function `|x|^(-n/p)` has `d_f(t) = v_n t^(-p)` and
`[f]_{p,∞} = v_n^(1/p)`, and `∫ |f|^p = ∞`. -/
theorem power_example (hp : 1 ≤ p) {n : ℕ} (hn : 0 < n) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ‖x‖ ^ (-(n : ℝ) / p)
    let v := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (∀ t : ℝ, 0 < t → distribution f volume t = v * ENNReal.ofReal (t ^ (-p))) ∧
    weakSize p f volume = v ^ (1 / p) ∧ ∫⁻ x, ‖f x‖ₑ ^ p = ∞ := by
  intro f v
  have hp0 : 0 < p := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hd : ∀ t : ℝ, 0 < t → distribution f volume t = v * ENNReal.ofReal (t ^ (-p)) := by
    intro t ht
    have hset : {x | t < ‖f x‖} = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (t ^ (-p / n)) \ {0} := by
      ext x
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, f]
      rw [Real.norm_of_nonneg (by positivity)]
      rcases eq_or_ne x 0 with rfl | hx
      · have : -(n : ℝ) / p ≠ 0 := by
          rw [neg_div]; exact neg_ne_zero.mpr (by positivity)
        simp [Real.zero_rpow this, ht.le]
      · have hx' := norm_pos_iff.mpr hx
        simp only [hx, not_false_eq_true, and_true]
        have e : (t ^ (-p / n)) ^ (-(n : ℝ) / p) = t := by
          rw [← Real.rpow_mul ht.le]
          have : -p / n * (-(n : ℝ) / p) = 1 := by field_simp
          rw [this, Real.rpow_one]
        nth_rewrite 1 [← e]
        have hneg : -(n : ℝ) / p < 0 := by rw [neg_div]; exact neg_lt_zero.mpr (by positivity)
        exact Real.rpow_lt_rpow_iff_of_neg (by positivity) hx' hneg
    rw [distribution, hset, measure_sdiff_null (by simp), Measure.addHaar_ball_of_pos _ _
      (by positivity), mul_comm]
    congr 2
    rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1; field_simp
  refine ⟨hd, ?_, ?_⟩
  · have hone : ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t * distribution f volume t ^ (1 / p) = v ^ (1 / p) := by
      intro t ht
      rw [hd t ht, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul ht.le,
        show -p * (1 / p) = -1 by field_simp, mul_left_comm, ← ENNReal.ofReal_mul ht.le,
        Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']
      simp
    refine le_antisymm (iSup₂_le fun t ht => (hone t ht).le) ?_
    rw [← hone 1 one_pos]; exact le_weakSize one_pos
  · have hm : AEStronglyMeasurable f volume :=
      (measurable_norm.pow_const _).aestronglyMeasurable
    rw [lintegral_rpow_layers hm hp0]
    have hv : v ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
    have h1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * distribution f volume t =
        ∫⁻ t in Ioi (0 : ℝ), (v * ENNReal.ofReal p) * ENNReal.ofReal (t ^ (-1 : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      beta_reduce
      rw [hd t ht, mul_left_comm, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
        mul_assoc, ← Real.rpow_add ht, ENNReal.ofReal_mul hp0.le]
      congr 4; ring
    have h2 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-1 : ℝ)) = ∞ := by
      by_contra hc
      refine not_integrableOn_Ioi_rpow (-1) ⟨by fun_prop, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono
        fun t ht => Real.rpow_nonneg (le_of_lt ht) _)]
      exact lt_top_iff_ne_top.mpr hc
    rw [h1, lintegral_const_mul _ (by fun_prop), h2, ENNReal.mul_top]
    exact mul_ne_zero hv (by simpa using hp0)

end Arche.Lessons.Interpolation.WeakInclusions
