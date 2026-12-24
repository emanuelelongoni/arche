import Arche.Lessons.HardySpaces.Kernel

/-! # The radial limits of a Poisson integral: step 2 of `ana.hardy.poisson.proof` -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal Real

namespace Arche.Lessons.HardySpaces.Radial
noncomputable section

/-- The kernel `K_r(t) = P(r, e^{it})`. -/
def K (r t : ℝ) : ℝ := (1 - r ^ 2) / (1 - 2 * r * Real.cos t + r ^ 2)

variable {r : ℝ}

lemma den (hr : r ∈ Ico (0 : ℝ) 1) (t : ℝ) : 0 < 1 - 2 * r * Real.cos t + r ^ 2 := by
  nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr (Real.cos_le_one t)), sq_pos_of_pos (sub_pos.mpr hr.2)]

lemma P_exp (r t : ℝ) : P r (Circle.exp t) = K r t := by
  have h : ‖(Circle.exp t : ℂ) - r‖ ^ 2 = 1 - 2 * r * Real.cos t + r ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [Circle.coe_exp, sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ofReal_re,
      ofReal_im]
    linear_combination Real.sin_sq_add_cos_sq t
  rw [P, h, K]
  simp

lemma K_pos (hr : r ∈ Ico (0 : ℝ) 1) (t : ℝ) : 0 < K r t :=
  div_pos (by nlinarith [hr.1, hr.2]) (den hr t)

lemma K_even (r t : ℝ) : K r (-t) = K r t := by simp [K]

/-- The derivative of `K_r`. -/
def K' (r t : ℝ) : ℝ := -((1 - r ^ 2) * (2 * r * Real.sin t)) / (1 - 2 * r * Real.cos t + r ^ 2) ^ 2

lemma K_deriv (hr : r ∈ Ico (0 : ℝ) 1) (t : ℝ) : HasDerivAt (K r) (K' r t) t := by
  have h : HasDerivAt (fun t => 1 - 2 * r * Real.cos t + r ^ 2) (2 * r * Real.sin t) t := by
    have := (((Real.hasDerivAt_cos t).const_mul (2 * r)).const_sub 1).add_const (r ^ 2)
    convert this using 1; ring
  have q := (hasDerivAt_const t (1 - r ^ 2)).div h (den hr t).ne'
  have e : (0 * (1 - 2 * r * Real.cos t + r ^ 2) - (1 - r ^ 2) * (2 * r * Real.sin t)) /
      (1 - 2 * r * Real.cos t + r ^ 2) ^ 2 = K' r t := by unfold K'; ring
  rw [e] at q
  exact q

lemma K'_cont (hr : r ∈ Ico (0 : ℝ) 1) : Continuous (K' r) := by
  have a : Continuous fun t => -((1 - r ^ 2) * (2 * r * Real.sin t)) := by fun_prop
  have b : Continuous fun t => (1 - 2 * r * Real.cos t + r ^ 2) ^ 2 := by fun_prop
  exact a.div b fun t => pow_ne_zero 2 (den hr t).ne'

lemma K_smooth (hr : r ∈ Ico (0 : ℝ) 1) : ContDiff ℝ 1 (K r) :=
  ContDiff.div contDiff_const (by fun_prop) fun t => (den hr t).ne'

lemma K'_nonpos (hr : r ∈ Ico (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc 0 π) : K' r t ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ?_) (sq_nonneg _)
  have := Real.sin_nonneg_of_mem_Icc ht
  have := hr.1
  have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  positivity

lemma K_anti (hr : r ∈ Ico (0 : ℝ) 1) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ π) :
    K r t ≤ K r s := by
  have c := Real.cos_le_cos_of_nonneg_of_le_pi hs ht h
  refine div_le_div_of_nonneg_left (by nlinarith [hr.1, hr.2]) (den hr s) ?_
  nlinarith [mul_le_mul_of_nonneg_left c hr.1]

/-- An integral over the circle as an integral over `[-π, π]`. -/
lemma sym_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Circle → E) :
    ∫ ζ, g ζ ∂m = (2 * π)⁻¹ • ∫ t in -π..π, g (Circle.exp t) := by
  have per : Function.Periodic (fun t => g (Circle.exp t)) (2 * π) := fun t =>
    congrArg g (Circle.periodic_exp t)
  have := per.intervalIntegral_add_eq 0 (-π)
  rw [integral_m]
  rw [zero_add, show -π + 2 * π = π by ring] at this
  rw [this]

lemma fold {F : ℝ → ℝ} (hF : IntervalIntegrable F volume (-π) π) :
    ∫ t in -π..π, F t = ∫ t in (0 : ℝ)..π, (F t + F (-t)) ∧
      IntervalIntegrable (fun t => F t + F (-t)) volume 0 π := by
  have pp := Real.pi_pos
  have h1 : IntervalIntegrable F volume (-π) 0 := hF.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right pp.le)
  have h2 : IntervalIntegrable F volume 0 π := hF.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left (by linarith))
  have h3 : IntervalIntegrable (fun t => F (-t)) volume 0 π := by
    have := (IntervalIntegrable.iff_comp_neg (f := F) (a := -π) (b := 0)).mp h1
    simpa using this.symm
  refine ⟨?_, h2.add h3⟩
  rw [intervalIntegral.integral_add h2 h3, intervalIntegral.integral_comp_neg, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals h1 h2]

lemma K_cont (hr : r ∈ Ico (0 : ℝ) 1) : Continuous (K r) := (K_smooth hr).continuous

lemma real_mem (hr : r ∈ Ico (0 : ℝ) 1) : (r : ℂ) ∈ D := by
  simpa using rmem hr (z := 1) (by simp)

lemma K_total (hr : r ∈ Ico (0 : ℝ) 1) : ∫ t in (0 : ℝ)..π, K r t = π := by
  have h := Kernel.total (real_mem hr)
  rw [sym_int] at h
  simp only [P_exp] at h
  rw [(fold ((K_cont hr).intervalIntegrable _ _)).1] at h
  simp only [K_even, ← two_mul, intervalIntegral.integral_const_mul, smul_eq_mul] at h
  have := Real.pi_pos
  field_simp at h
  linarith

/-- Integration by parts. -/
lemma parts (hr : r ∈ Ico (0 : ℝ) 1) {φ : ℝ → ℝ} {δ η : ℝ} (d0 : 0 ≤ δ) (dp : δ ≤ π)
    (hφ : IntervalIntegrable φ volume 0 δ)
    (G : ∀ s ∈ Icc 0 δ, ∫ t in (0 : ℝ)..s, φ t ≤ η * s) :
    ∫ t in (0 : ℝ)..δ, K r t * φ t ≤ η * ∫ t in (0 : ℝ)..δ, K r t := by
  have acK : AbsolutelyContinuousOnInterval (K r) 0 δ :=
    (K_smooth hr).contDiffOn.absolutelyContinuousOnInterval
  have acG := hφ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have cG : ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, φ t) (uIcc 0 δ) := acG.continuousOn
  have B := acK.integral_mul_deriv_eq_deriv_mul acG
  have e1 : ∫ t in (0 : ℝ)..δ, K r t * φ t
      = ∫ x in (0 : ℝ)..δ, K r x * deriv (fun s => ∫ t in (0 : ℝ)..s, φ t) x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hφ.ae_hasDerivAt_integral] with x hx hm
    rw [(hx (uIoc_subset_uIcc hm) 0 left_mem_uIcc).deriv]
  have B2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := δ)
    (fun x _ => K_deriv hr x) (fun x _ => hasDerivAt_id x)
    ((K'_cont hr).intervalIntegrable _ _) (intervalIntegrable_const)
  simp only [id, mul_one, mul_zero, sub_zero, (fun x => (K_deriv hr x).deriv : ∀ x, _ = _),
    intervalIntegral.integral_same] at B B2
  rw [e1, B, B2, mul_sub, ← intervalIntegral.integral_const_mul η]
  have m1 : K r δ * ∫ t in (0 : ℝ)..δ, φ t ≤ η * (K r δ * δ) := by
    have := mul_le_mul_of_nonneg_left (G δ ⟨d0, le_rfl⟩) (K_pos hr δ).le
    linarith
  have m2 : ∫ x in (0 : ℝ)..δ, η * (K' r x * x) ≤ ∫ x in (0 : ℝ)..δ, K' r x * ∫ t in (0 : ℝ)..x, φ t := by
    refine intervalIntegral.integral_mono_on d0 ?_ ?_ fun x hx => ?_
    · exact (((K'_cont hr).mul continuous_id).const_mul η).intervalIntegrable _ _
    · exact ((K'_cont hr).continuousOn.mul cG).intervalIntegrable
    · have := mul_le_mul_of_nonpos_left (G x hx) (K'_nonpos hr ⟨hx.1, hx.2.trans dp⟩)
      linarith
  linarith

/-- The estimate of step 2. -/
lemma core {φ : ℝ → ℝ} (pos : ∀ t, 0 ≤ φ t) (hφ : IntervalIntegrable φ volume 0 π)
    (G : ∀ η > 0, ∃ δ ∈ Ioc 0 π, ∀ s ∈ Icc 0 δ, ∫ t in (0 : ℝ)..s, φ t ≤ η * s) :
    Tendsto (fun r => ∫ t in (0 : ℝ)..π, K r t * φ t) (𝓝[<] 1) (𝓝 0) := by
  have pp := Real.pi_pos
  rw [tendsto_order]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact hc.trans_le (intervalIntegral.integral_nonneg pp.le fun t _ =>
      mul_nonneg (K_pos hr t).le (pos t))
  obtain ⟨δ, hδ, G⟩ := G (c / (2 * π)) (by positivity)
  have t0 : Tendsto (fun r => K r δ * ∫ t in (0 : ℝ)..π, φ t) (𝓝[<] 1) (𝓝 0) := by
    have c1 : Real.cos δ < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδ.2 hδ.1
    have a : ContinuousAt (fun r : ℝ => 1 - r ^ 2) 1 := by fun_prop
    have b : ContinuousAt (fun r : ℝ => 1 - 2 * r * Real.cos δ + r ^ 2) 1 := by fun_prop
    have : ContinuousAt (fun r => K r δ * ∫ t in (0 : ℝ)..π, φ t) 1 :=
      (a.div b (by nlinarith)).mul continuousAt_const
    have h := this.tendsto
    simp only [K, one_pow, sub_self, zero_div, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [Ico_mem_nhdsLT zero_lt_one, t0.eventually (gt_mem_nhds (half_pos hc))] with r hr small
  have i := fun a b (h : uIcc a b ⊆ uIcc 0 π) =>
    (hφ.mono_set h).continuousOn_mul (K_cont hr).continuousOn
  have s1 : uIcc 0 δ ⊆ uIcc 0 π := by
    rw [uIcc_of_le hδ.1.le, uIcc_of_le pp.le]; exact Icc_subset_Icc_right hδ.2
  have s2 : uIcc δ π ⊆ uIcc 0 π := by
    rw [uIcc_of_le hδ.2, uIcc_of_le pp.le]; exact Icc_subset_Icc_left hδ.1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 δ s1) (i δ π s2)]
  have a1 : ∫ t in (0 : ℝ)..δ, K r t * φ t ≤ c / 2 := by
    refine (parts hr hδ.1.le hδ.2 (hφ.mono_set s1) G).trans ?_
    have : ∫ t in (0 : ℝ)..δ, K r t ≤ π := by
      rw [← K_total hr, ← intervalIntegral.integral_add_adjacent_intervals
        ((K_cont hr).intervalIntegrable 0 δ) ((K_cont hr).intervalIntegrable δ π)]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hδ.2 fun t _ => (K_pos hr t).le)
    calc c / (2 * π) * ∫ t in (0 : ℝ)..δ, K r t ≤ c / (2 * π) * π := by gcongr
      _ = c / 2 := by field_simp
  have a2 : ∫ t in δ..π, K r t * φ t ≤ K r δ * ∫ t in (0 : ℝ)..π, φ t := by
    calc ∫ t in δ..π, K r t * φ t ≤ ∫ t in δ..π, K r δ * φ t :=
          intervalIntegral.integral_mono_on hδ.2 (i δ π s2) ((hφ.mono_set s2).const_mul _) fun t ht =>
            mul_le_mul_of_nonneg_right (K_anti hr hδ.1.le ht.1 ht.2) (pos t)
      _ = K r δ * ∫ t in δ..π, φ t := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (K_pos hr δ).le
          rw [← intervalIntegral.integral_add_adjacent_intervals (hφ.mono_set s1) (hφ.mono_set s2)]
          exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hδ.1.le fun t _ => pos t)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma rad_mem (hr : r ∈ Ico (0 : ℝ) 1) (ζ : Circle) : (r : ℂ) * ζ ∈ D := rcirc hr ζ

/-- Rotation to the point `1`. -/
lemma rotate (g : Circle → E) (r : ℝ) (ζ : Circle) :
    PI g (r * ζ) = ∫ ξ, P r ξ • g (ζ * ξ) ∂m := by
  rw [PI, ← integral_rot _ ζ]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have : P (r * ζ) (ζ * ξ) = P r ξ := by
    have : ‖((ζ * ξ : Circle) : ℂ) - r * ζ‖ = ‖(ξ : ℂ) - r‖ := by
      rw [Circle.coe_mul, show (ζ : ℂ) * ξ - r * ζ = ζ * (ξ - r) by ring, norm_mul, Circle.norm_coe,
        one_mul]
    rw [P, P, this, norm_mul, Circle.norm_coe, mul_one]
  simp only [this]

omit [NormedSpace ℝ E] in
lemma exp_int {g : Circle → E} (hg : Integrable g m) (a b : ℝ) :
    IntervalIntegrable (fun t => g (Circle.exp t)) volume a b := by
  have per : Function.Periodic (fun t => g (Circle.exp t)) (2 * π) := fun t =>
    congrArg g (Circle.periodic_exp t)
  refine per.intervalIntegrable₀ Real.two_pi_pos.ne' ?_ a b
  have h1 : Integrable (g ∘ Series.e) Series.μ := (mpCircle.integrable_comp_emb emb).mpr hg
  have h2 : Integrable (g ∘ Series.e) (volume : Measure (AddCircle (2 * π))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact h1.smul_measure ENNReal.ofReal_ne_top
  rw [intervalIntegrable_iff, uIoc_of_le Real.two_pi_pos.le]
  have := (AddCircle.measurePreserving_mk (2 * π) 0).integrable_comp_of_integrable h2
  rw [zero_add] at this
  exact this

lemma ae_circle {Q : Circle → Prop} (h : ∀ᵐ t : ℝ, Q (Circle.exp t)) : ∀ᵐ ζ ∂m, Q ζ := by
  have h1 := (ae_restrict_iff_subtype (measurableSet_Ioc (a := (0 : ℝ)) (b := 0 + 2 * π))
    (p := fun t => Q (Circle.exp t))).mp (ae_restrict_of_ae h)
  have h2 := (AddCircle.measurePreserving_equivIoc (2 * π) (a := 0)).quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ x ∂Series.μ, Q (Series.e x) := by
    have : ∀ᵐ x ∂(volume : Measure (AddCircle (2 * π))), Q (Series.e x) := by
      filter_upwards [h2] with x hx
      have e : ((AddCircle.measurableEquivIoc (2 * π) 0 x : ℝ) : AddCircle (2 * π)) = x :=
        (AddCircle.equivIoc (2 * π) 0).symm_apply_apply x
      rw [← e]; exact hx
    rw [AddCircle.volume_eq_smul_haarAddCircle] at this
    exact (Measure.ae_ennreal_smul_measure_iff (by simp [Real.pi_pos])).mp this
  exact (emb.ae_map_iff).mpr h3

/-- A Lebesgue point of `g` in the notation of step 2. -/
def Point (g : Circle → E) (ζ : Circle) : Prop :=
  ∀ η > 0, ∃ δ ∈ Ioc 0 π, ∀ s ∈ Icc 0 δ,
    ∫ t in -s..s, ‖g (ζ * Circle.exp t) - g ζ‖ ≤ η * s

omit [NormedSpace ℝ E] in
lemma ae_point {g : Circle → E} (hg : Integrable g m) : ∀ᵐ ζ ∂m, Point g ζ := by
  refine ae_circle ?_
  have loc : LocallyIntegrable (fun t => g (Circle.exp t)) volume := by
    rw [locallyIntegrable_iff]
    intro k hk
    obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
    rw [Real.closedBall_eq_Icc] at hR
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (a := 0 - |R|) (b := 0 + |R|)
      (by linarith [abs_nonneg R])).mp (exp_int hg _ _)).mono_set
        (hR.trans (Icc_subset_Icc (by linarith [le_abs_self R]) (by linarith [le_abs_self R])))
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume loc 1] with t ht η hη
  have T := ht (l := 𝓝[>] (0 : ℝ)) (fun _ => t) id tendsto_id
    (eventually_mem_nhdsWithin.mono fun s hs => mem_closedBall_self (by
      rw [one_mul]; exact (le_of_lt hs : (0 : ℝ) ≤ s)))
  obtain ⟨δ, hδ, sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp
    (T.eventually (gt_mem_nhds (by positivity : 0 < η / 2)))
  refine ⟨min (δ / 2) π, ⟨lt_min (half_pos hδ) Real.pi_pos, min_le_right _ _⟩, fun s hs => ?_⟩
  rcases hs.1.eq_or_lt with rfl | s0
  · simp
  have small := sub ⟨s0, (hs.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)⟩
  simp only [mem_ofPred_eq, id] at small
  rw [setAverage_eq, Real.closedBall_eq_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, inv_mul_lt_iff₀ (by linarith)] at small
  have e : ∫ x in -s..s, ‖g (Circle.exp t * Circle.exp x) - g (Circle.exp t)‖
      = ∫ y in t - s..t + s, ‖g (Circle.exp y) - g (Circle.exp t)‖ := by
    have := intervalIntegral.integral_comp_add_left (a := -s) (b := s)
      (fun y => ‖g (Circle.exp y) - g (Circle.exp t)‖) t
    simp only [Circle.exp_add] at this
    rw [this, ← sub_eq_add_neg]
  rw [e]
  linarith

omit [NormedSpace ℝ E] in
lemma osc_int {g : Circle → E} (hg : Integrable g m) (ζ : Circle) (a b : ℝ) :
    IntervalIntegrable (fun t => ‖g (ζ * Circle.exp t) - g ζ‖) volume a b :=
  ((exp_int (hg.comp_mul_left ζ) a b).sub intervalIntegrable_const).norm

/-- `|P[g](r ζ) - g(ζ)|` is at most the mean of `K_r |g - g(ζ)|`. -/
lemma bound [CompleteSpace E] {g : Circle → E} (hg : Integrable g m) (ζ : Circle)
    (hr : r ∈ Ico (0 : ℝ) 1) : ‖dil (PI g) r ζ - g ζ‖ ≤ (2 * π)⁻¹ * ∫ t in (0 : ℝ)..π,
      K r t * (‖g (ζ * Circle.exp t) - g ζ‖ + ‖g (ζ * Circle.exp (-t)) - g ζ‖) := by
  let ψ : ℝ → ℝ := fun t => ‖g (ζ * Circle.exp t) - g ζ‖
  have gi : Integrable (fun ξ => g (ζ * ξ)) m := hg.comp_mul_left ζ
  have hD := real_mem hr
  have e1 : dil (PI g) r ζ - g ζ = ∫ ξ, P r ξ • (g (ζ * ξ) - g ζ) ∂m := by
    have : ∫ ξ, P r ξ • g ζ ∂m = g ζ := by
      rw [integral_smul_const, Kernel.total hD, one_smul]
    simp only [smul_sub]
    rw [integral_sub (Kernel.smul_int gi hD) (Kernel.smul_int (integrable_const _) hD), this, dil,
      rotate]
  rw [e1]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [sym_int]
  have e2 : ∀ t, ‖P r (Circle.exp t) • (g (ζ * Circle.exp t) - g ζ)‖ = K r t * ψ t := fun t => by
    rw [P_exp, norm_smul, Real.norm_of_nonneg (K_pos hr t).le]
  simp only [e2]
  rw [(fold ((osc_int hg ζ _ _).continuousOn_mul (K_cont hr).continuousOn)).1, smul_eq_mul]
  simp only [K_even, mul_add]

/-- Step 2, at one point. -/
lemma at_point [CompleteSpace E] {g : Circle → E} (hg : Integrable g m) {ζ : Circle}
    (h : Point g ζ) : Rad (PI g) ζ (g ζ) := by
  let ψ : ℝ → ℝ := fun t => ‖g (ζ * Circle.exp t) - g ζ‖
  have ψi : ∀ a b, IntervalIntegrable ψ volume a b := osc_int hg ζ
  have C := core (φ := fun t => ψ t + ψ (-t)) (fun t => by positivity) (fold (ψi (-π) π)).2 fun η hη => by
    obtain ⟨δ, hδ, H⟩ := h η hη
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have i3 : IntervalIntegrable (fun t => ψ (-t)) volume 0 s := by
      have := (IntervalIntegrable.iff_comp_neg (f := ψ) (a := -s) (b := 0)).mp (ψi _ _)
      simpa using this.symm
    have := H s hs
    rw [← intervalIntegral.integral_add_adjacent_intervals (ψi (-s) 0) (ψi 0 s)] at this
    rw [intervalIntegral.integral_add (ψi 0 s) i3, intervalIntegral.integral_comp_neg, neg_zero]
    linarith
  rw [Rad, tendsto_iff_norm_sub_tendsto_zero]
  have C2 := C.const_mul (2 * π)⁻¹
  rw [mul_zero] at C2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ C2
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr using bound hg ζ hr

/-- Step 2 of `ana.hardy.poisson.proof`. -/
lemma boundary [CompleteSpace E] {g : Circle → E} (hg : Integrable g m) : IsBdry (PI g) g :=
  (ae_point hg).mono fun _ h => at_point hg h

end
end Arche.Lessons.HardySpaces.Radial
