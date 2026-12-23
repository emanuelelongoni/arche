import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Tilted
import Arche.Lessons.LargeDeviations.Principle
import Arche.Lessons.LargeDeviations.RateFunction

/-!
# The theorem of Gärtner and Ellis on the line

The variables `Z_n` may live on different spaces, so the proof works with their laws `μ n`.
-/

open Filter MeasureTheory Set Topology ExpGrowth
open scoped ENNReal
open Arche.Lessons.LargeDeviations.Legendre Arche.Lessons.LargeDeviations.Principle
  Arche.Lessons.LargeDeviations.RateFunction

namespace Arche.Lessons.LargeDeviations.Gaertner

/-- `Λ_n(t) = (1 / n) ln E(exp (n t Z))`. -/
noncomputable def scaled {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℝ) (P : Measure Ω) (n : ℕ)
    (t : ℝ) : EReal :=
  (((1 : ℝ) / n : ℝ) : EReal) *
    ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (n * t * Z ω)) ∂P)

section Laws

lemma scaled_le_iff {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ} {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) (t c : ℝ) :
    scaled Z P n t ≤ c ↔ logMoment Z P (n * t) ≤ ((n * c : ℝ) : EReal) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < 1 / n := by positivity
  change (((1 : ℝ) / n : ℝ) : EReal) * logMoment Z P (n * t) ≤ c ↔ _
  induction logMoment Z P (n * t) with
  | bot => rw [EReal.coe_mul_bot_of_pos h1]; simp
  | top => rw [EReal.coe_mul_top_of_pos h1]; simp [-EReal.coe_mul]
  | coe v =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, one_div, inv_mul_le_iff₀ hn']

variable {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)] {Λ : ℝ → ℝ}

/-- The hypothesis of the theorem, for the laws. -/
def Lim (μ : ℕ → Measure ℝ) (Λ : ℝ → ℝ) : Prop :=
  ∀ t, Tendsto (fun n ↦ scaled id (μ n) n t) atTop (𝓝 (Λ t : EReal))

/-! ### Step 1: the limit function and the rate -/

omit [∀ n, IsProbabilityMeasure (μ n)] in
lemma Lim.eventually_le (hL : Lim μ Λ) (t : ℝ) {c : ℝ} (hc : Λ t < c) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ logMoment id (μ n) (n * t) ≤ ((n * c : ℝ) : EReal) := by
  filter_upwards [(hL t).eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.2 hc)),
    eventually_gt_atTop 0] with n h hn
  exact ⟨hn, (scaled_le_iff hn t c).1 h.le⟩

/-- Each `Λ_n` is convex, and the inequality of convexity passes to the limit. -/
lemma Lim.convex (hL : Lim μ Λ) : IsConvex fun t ↦ (Λ t : EReal) := by
  rw [isConvex_iff fun t ↦ EReal.coe_ne_bot _]
  intro s t l a b h0 h1 ha hb
  rw [EReal.coe_le_coe_iff] at ha hb ⊢
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [← EReal.coe_le_coe_iff]
  refine le_of_tendsto (hL _) ?_
  filter_upwards [hL.eventually_le s (c := a + ε) (by linarith),
    hL.eventually_le t (c := b + ε) (by linarith)] with n hs ht
  rw [scaled_le_iff hs.1]
  have := (isConvex_iff (logMoment_ne_bot (P := μ n) aemeasurable_id)).1
    (logMoment_convex aemeasurable_id) _ _ l _ _ h0 h1 hs.2 ht.2
  convert this using 2 <;> ring

lemma Lim.zero (hL : Lim μ Λ) : Λ 0 = 0 := by
  have h1 : Tendsto (fun n ↦ scaled id (μ n) n 0) atTop (𝓝 ((0 : ℝ) : EReal)) := by
    simp [scaled]
  exact EReal.coe_eq_coe_iff.1 (tendsto_nhds_unique (hL 0) h1)

/-- The properties of the rate in Step 1. -/
lemma step1 (hL : Lim μ Λ) {m : ℝ} (hd : HasDerivAt Λ m 0) :
    IsConvex (transform fun t ↦ (Λ t : EReal)) ∧
    IsGoodRateFunction (transform fun t ↦ (Λ t : EReal)) ∧
    (∀ x, transform (fun t ↦ (Λ t : EReal)) x = 0 ↔ x = m) ∧
    (∀ x, m ≤ x → transform (fun t ↦ (Λ t : EReal)) x
      = ⨆ (t : ℝ) (_ : 0 ≤ t), ((t * x : ℝ) : EReal) - Λ t) ∧
    ∀ x, x ≤ m → transform (fun t ↦ (Λ t : EReal)) x
      = ⨆ (t : ℝ) (_ : t ≤ 0), ((t * x : ℝ) : EReal) - Λ t := by
  have hbot : ∀ t, (Λ t : EReal) ≠ ⊥ := fun t ↦ EReal.coe_ne_bot _
  have h0 : ((Λ 0 : ℝ) : EReal) = 0 := by rw [hL.zero]; rfl
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), (Λ t : EReal) ≠ ⊤ :=
    Eventually.of_forall fun t ↦ EReal.coe_ne_top _
  have hc := transform_compact hbot hnear
  exact ⟨transform_convex hbot ⟨0, EReal.coe_ne_top _⟩,
    ⟨⟨transform_nonneg h0, fun c _ ↦ transform_lsc _ c⟩, fun c _ ↦ hc c⟩,
    transform_eq_zero_iff hbot hL.convex h0 hnear hd,
    fun x hx ↦ transform_right hbot hL.convex h0 hnear hd hx,
    fun x hx ↦ transform_left hbot hL.convex h0 hnear hd hx⟩

/-! ### Step 2: the upper bound -/

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Chernoff's bound with one exponent `t`, for a set `A` on which it holds for every law. -/
lemma growth_le (hL : Lim μ Λ) {A : Set ℝ} {x t : ℝ}
    (hA : ∀ n : ℕ, ((n * t * x : ℝ) : EReal) - logMoment id (μ n) (n * t)
      ≤ -ENNReal.log (μ n A)) :
    expGrowthSup (fun n ↦ μ n A) ≤ ((-(t * x - Λ t) : ℝ) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_
  rw [EReal.coe_lt_coe_iff] at hc
  refine Eventually.expGrowthSup_le ?_
  filter_upwards [hL.eventually_le t (c := c + t * x) (by linarith)] with n hn
  rw [← ENNReal.log_le_log_iff, EReal.log_exp]
  have h1 : ((n * t * x - n * (c + t * x) : ℝ) : EReal) ≤ -ENNReal.log (μ n A) := by
    refine le_trans ?_ (hA n)
    rw [EReal.coe_sub]
    exact EReal.sub_le_sub le_rfl hn.2
  rw [EReal.le_neg, ← EReal.coe_neg] at h1
  refine h1.trans (le_of_eq ?_)
  change _ = ((c : ℝ) : EReal) * ((n : ℝ) : EReal)
  rw [← EReal.coe_mul]
  congr 1
  ring

/-- Step 2. The condition (U). -/
lemma step2 (hL : Lim μ Λ) {m : ℝ} (hd : HasDerivAt Λ m 0) {F : Set ℝ} (hF : IsClosed F) :
    expGrowthSup (fun n ↦ μ n F) ≤ -⨅ x ∈ F, transform (fun t ↦ (Λ t : EReal)) x := by
  obtain ⟨-, -, hzero, hright, hleft⟩ := step1 hL hd
  refine upper_of_halfLines μ ((hzero m).2 rfl) (fun x hx ↦ ?_) (fun x hx ↦ ?_) hF
  · rw [EReal.le_neg, hright x hx]
    refine iSup₂_le fun t ht ↦ ?_
    rw [EReal.le_neg, ← EReal.coe_sub, ← EReal.coe_neg]
    exact growth_le hL fun n ↦ chernoff_right (P := μ n) aemeasurable_id x (by positivity)
  · rw [EReal.le_neg, hleft x hx]
    refine iSup₂_le fun t ht ↦ ?_
    rw [EReal.le_neg, ← EReal.coe_sub, ← EReal.coe_neg]
    exact growth_le hL fun n ↦ chernoff_left (P := μ n) aemeasurable_id x
      (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg ht)

/-! ### Step 3: concentration -/

/-- The rate has a positive lower bound on a closed set that does not contain `m`. -/
lemma exists_pos_le {I : ℝ → EReal} (hI : IsGoodRateFunction I) {F : Set ℝ} (hF : IsClosed F)
    (hpos : ∀ x ∈ F, I x ≠ 0) : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ F, (a : EReal) ≤ I x := by
  have hbot : ∀ x, I x ≠ ⊥ := fun x h ↦ by simpa [h] using hI.nonneg x
  rcases (F ∩ {x | I x ≤ (1 : ℝ)}).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    by_contra! hlt
    exact (h ▸ (⟨hx, hlt.le⟩ : x ∈ F ∩ {x | I x ≤ (1 : ℝ)}) : x ∈ (∅ : Set ℝ))
  · have hlsc : LowerSemicontinuous I :=
      IsLsc.lowerSemicontinuous hbot hI.toIsRateFunction.isClosed_le
    obtain ⟨z, hz, hmin⟩ := (hlsc.lowerSemicontinuousOn _).exists_isMinOn h
      ((hI.compact 1 zero_le_one).inter_left hF)
    have hz0 : 0 < I z := lt_of_le_of_ne (hI.nonneg z) (hpos z hz.1).symm
    have hz1 : I z ≤ (1 : ℝ) := hz.2
    obtain ⟨v, hv⟩ := (top_or_real (hbot z)).resolve_left
      (ne_top_of_le_ne_top (EReal.coe_ne_top _) hz1)
    refine ⟨v, by rw [hv] at hz0; exact_mod_cast hz0, fun x hx ↦ ?_⟩
    rw [← hv]
    rcases le_or_gt (I x) ((1 : ℝ) : EReal) with h' | h'
    · exact hmin ⟨hx, h'⟩
    · exact hz1.trans h'.le

/-- Step 3. `P(|Z_n - m| < ε) → 1`. -/
lemma step3 (hL : Lim μ Λ) {m : ℝ} (hd : HasDerivAt Λ m 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ n {y | |y - m| < ε}) atTop (𝓝 1) := by
  obtain ⟨-, hgood, hzero, -, -⟩ := step1 hL hd
  have hF : IsClosed {y : ℝ | ε ≤ |y - m|} := isClosed_le continuous_const (by fun_prop)
  obtain ⟨a, ha, haF⟩ := exists_pos_le hgood hF fun x (hx : ε ≤ |x - m|) h0 ↦ by
    rw [(hzero x).1 h0, sub_self, abs_zero] at hx
    exact absurd hx (not_le.2 hε)
  have h1 : expGrowthSup (fun n ↦ μ n {y : ℝ | ε ≤ |y - m|}) < ((-(a / 2) : ℝ) : EReal) := by
    refine (step2 hL hd hF).trans_lt ?_
    rw [EReal.coe_neg, EReal.neg_lt_neg_iff]
    exact (EReal.coe_lt_coe_iff.2 (half_lt_self ha)).trans_le (le_iInf₂ haF)
  have h2 : Tendsto (fun n ↦ μ n {y : ℝ | ε ≤ |y - m|}) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(a / 2) * n))) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n : ℕ ↦ -(a / 2) * (n : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
      simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp h4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun n ↦ zero_le) ?_
    filter_upwards [eventually_le_exp h1] with n hn
    refine hn.trans (le_of_eq ?_)
    rw [← EReal.exp_coe, EReal.coe_mul]
    rfl
  have h3 : ∀ n, μ n {y | |y - m| < ε} = 1 - μ n {y : ℝ | ε ≤ |y - m|} := fun n ↦ by
    rw [← prob_compl_eq_one_sub hF.measurableSet]
    congr 1
    ext y
    change |y - m| < ε ↔ ¬ ε ≤ |y - m|
    exact not_le.symm
  simp_rw [h3]
  simpa using ENNReal.Tendsto.sub tendsto_const_nhds h2 (Or.inl ENNReal.one_ne_top)

/-! ### Step 4: the lower bound at a slope -/

open Classical in
/-- The changed laws: the density `exp (n t z - n Λ_n(t))` with respect to `μ n`, for those `n` for
which `Λ_n(t)` is finite. -/
noncomputable def changed (μ : ℕ → Measure ℝ) (t : ℝ) (n : ℕ) : Measure ℝ :=
  if Integrable (fun y ↦ Real.exp (n * t * y)) (μ n) then (μ n).tilted (n * t * ·)
  else Measure.dirac 0

instance (t : ℝ) (n : ℕ) : IsProbabilityMeasure (changed μ t n) := by
  unfold changed
  split_ifs with h
  · exact isProbabilityMeasure_tilted h
  · infer_instance

omit [∀ n, IsProbabilityMeasure (μ n)] in
lemma Lim.eventually_integrable (hL : Lim μ Λ) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ Integrable (fun y ↦ Real.exp (n * t * y)) (μ n) := by
  filter_upwards [hL.eventually_le t (c := Λ t + 1) (by linarith)] with n hn
  exact ⟨hn.1, (logMoment_ne_top_iff (X := id) aemeasurable_id _).1
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) hn.2)⟩

/-- Where `Λ_n(t)` is finite it is `(1 / n) ln Z` with a real expectation `Z`. -/
lemma scaled_eq {n : ℕ} {t : ℝ} (h : Integrable (fun y ↦ Real.exp (n * t * y)) (μ n)) :
    scaled id (μ n) n t
      = ((1 / n * Real.log (∫ y, Real.exp (n * t * y) ∂(μ n)) : ℝ) : EReal) := by
  rw [EReal.coe_mul]
  exact congrArg (fun a : EReal ↦ (((1 : ℝ) / n : ℝ) : EReal) * a) (logMoment_eq_log (X := id) h)

/-- `(1 / n) ln E(exp (n s Z̃_n)) = Λ_n(t + s) - Λ_n(t) → Λ(t + s) - Λ(t)`. -/
lemma changed_lim (hL : Lim μ Λ) (t : ℝ) :
    Lim (changed μ t) fun s ↦ Λ (t + s) - Λ t := by
  intro s
  have hlim : Tendsto (fun n ↦ scaled id (μ n) n (t + s) + -scaled id (μ n) n t) atTop
      (𝓝 ((Λ (t + s) - Λ t : ℝ) : EReal)) := by
    have h1 := (EReal.continuousAt_add_coe_coe (Λ (t + s)) (-Λ t)).tendsto.comp
      ((hL (t + s)).prodMk_nhds ((continuous_neg.tendsto _).comp (hL t)))
    rw [sub_eq_add_neg, EReal.coe_add]
    exact h1
  refine hlim.congr' ?_
  filter_upwards [hL.eventually_integrable t] with n hn
  obtain ⟨hn0, hint⟩ := hn
  have hZ := integral_exp_pos hint
  have hn' : (0 : ℝ) ≤ 1 / n := by positivity
  have e : ∫⁻ y, ENNReal.ofReal (Real.exp (n * s * id y)) ∂(changed μ t n)
      = (∫⁻ y, ENNReal.ofReal (Real.exp (n * (t + s) * id y)) ∂(μ n))
        * (ENNReal.ofReal (∫ y, Real.exp (n * t * y) ∂(μ n)))⁻¹ := by
    rw [changed, ite_eq_left hint, lintegral_tilted, ← lintegral_mul_const'' _ (by fun_prop)]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_inv_of_pos hZ, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [id, show (n : ℝ) * (t + s) * y = n * t * y + n * s * y by ring, Real.exp_add]
    ring
  rw [scaled_eq hint, scaled, scaled, e, ENNReal.log_mul_add, ENNReal.log_inv,
    ENNReal.log_ofReal_of_pos hZ, EReal.left_distrib_of_nonneg_of_ne_top
      (by exact_mod_cast hn') (EReal.coe_ne_top _), mul_neg, ← EReal.coe_mul]

/-- Step 4. The lower bound at the slope `y = Λ'(t)`. -/
lemma step4 (hL : Lim μ Λ) {t y : ℝ} (hd : HasDerivAt Λ y t) {G : Set ℝ} (hG : IsOpen G)
    (hy : y ∈ G) :
    -transform (fun t ↦ (Λ t : EReal)) y ≤ expGrowthInf fun n ↦ μ n G := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG y hy
  -- the value of the rate at a slope, part (c) of the theorem on the transform
  have hval : transform (fun t ↦ (Λ t : EReal)) y = ((t * y - Λ t : ℝ) : EReal) := by
    rw [Legendre.step5 (fun t ↦ EReal.coe_ne_bot _) hL.convex
      (Eventually.of_forall fun t ↦ EReal.coe_ne_top _) hd, EReal.coe_sub]
  rw [hval, ← EReal.coe_neg]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun c hc ↦ ?_
  rw [EReal.coe_lt_coe_iff] at hc
  set gap := -(t * y - Λ t) - c with hgap
  have hgap0 : 0 < gap := by linarith
  obtain ⟨ε, hε, hεδ, hεc⟩ : ∃ ε > 0, ε ≤ δ ∧ |t| * ε ≤ gap / 2 := by
    refine ⟨min δ (gap / 2 / (|t| + 1)), lt_min hδ (by positivity), min_le_left _ _, ?_⟩
    have h1 : (|t| + 1) * min δ (gap / 2 / (|t| + 1)) ≤ gap / 2 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
      field_simp
    have h2 : 0 ≤ min δ (gap / 2 / (|t| + 1)) := le_min hδ.le (by positivity)
    nlinarith
  -- Step 3 for the changed laws
  have hd' : HasDerivAt (fun s ↦ Λ (t + s) - Λ t) y 0 := by
    have h1 : HasDerivAt Λ y (t + 0) := by rwa [add_zero]
    simpa using (h1.comp_const_add t 0).sub_const (Λ t)
  have hconc := step3 (changed_lim hL t) hd' hε
  have hhalf : ∀ᶠ n in atTop, (1 / 2 : ℝ≥0∞) ≤ changed μ t n {z | |z - y| < ε} := by
    filter_upwards [hconc.eventually (lt_mem_nhds ENNReal.one_half_lt_one)] with n hn using by
      simpa using hn.le
  have hZlow := (hL t).eventually (lt_mem_nhds
    (EReal.coe_lt_coe_iff.2 (by linarith : Λ t - gap / 2 < Λ t)))
  have hbound : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ≥0∞) * EReal.exp ((c : EReal) * n) ≤ μ n G := by
    filter_upwards [hhalf, hZlow, hL.eventually_integrable t] with n h1 h2 h3
    obtain ⟨hn0, hint⟩ := h3
    have hn : (0 : ℝ) < n := by exact_mod_cast hn0
    set Z := ∫ y, Real.exp (n * t * y) ∂(μ n) with hZ
    have hZ0 : 0 < Z := integral_exp_pos hint
    rw [scaled_eq hint, EReal.coe_lt_coe_iff, one_div, lt_inv_mul_iff₀ hn] at h2
    -- the density is at most `exp (n (t y + |t| ε) - ln Z)` on the event
    have h4 : changed μ t n {z | |z - y| < ε}
        ≤ ENNReal.ofReal (Real.exp (n * (t * y + |t| * ε) - Real.log Z))
          * μ n {z | |z - y| < ε} := by
      rw [changed, ite_eq_left hint, tilted_apply, ← setLIntegral_const]
      refine setLIntegral_mono (by fun_prop) fun z (hz : |z - y| < ε) ↦ ?_
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_sub, Real.exp_log hZ0]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hZ0.le
      have h5 : t * (z - y) ≤ |t| * ε := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hz.le (abs_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left h5 hn.le]
    have e : EReal.exp ((c : EReal) * n) = ENNReal.ofReal (Real.exp (c * n)) := by
      rw [← EReal.exp_coe]; congr 1
    calc (1 / 2 : ℝ≥0∞) * EReal.exp ((c : EReal) * n)
        ≤ (ENNReal.ofReal (Real.exp (n * (t * y + |t| * ε) - Real.log Z))
            * μ n {z | |z - y| < ε}) * ENNReal.ofReal (Real.exp (c * n)) := by
          rw [e]; gcongr; exact h1.trans h4
      _ = ENNReal.ofReal (Real.exp (n * (t * y + |t| * ε) - Real.log Z + c * n))
            * μ n {z | |z - y| < ε} := by
          rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
      _ ≤ 1 * μ n {z | |z - y| < ε} := by
          gcongr
          rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
          have h6 : (n : ℝ) * (t * y + |t| * ε + c) ≤ n * (Λ t - gap / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hn.le
          nlinarith
      _ ≤ μ n G := by
          rw [one_mul]
          exact measure_mono fun z (hz : |z - y| < ε) ↦
            hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hz.trans_le hεδ)
  calc (c : EReal) = expGrowthInf fun n ↦ EReal.exp ((c : EReal) * n) := expGrowthInf_exp.symm
    _ ≤ _ := expGrowthInf_of_eventually_ge (by simp) hbound

/-! ### Step 5: the lower bound for open sets -/

/-- If all slopes are at most `b < y`, the rate at `y` is infinite, by the mean value theorem. -/
lemma rate_top_right (h0 : Λ 0 = 0) (hdiff : Differentiable ℝ Λ) {b y : ℝ}
    (hb : ∀ t, deriv Λ t ≤ b) (hby : b < y) : transform (fun t ↦ (Λ t : EReal)) y = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro c
  set t := (|c| + 1) / (y - b) with ht
  have hyb : 0 < y - b := by linarith
  have ht0 : 0 < t := by positivity
  obtain ⟨ξ, -, hξ⟩ := exists_deriv_eq_slope Λ ht0 hdiff.continuous.continuousOn
    hdiff.differentiableOn
  rw [h0, sub_zero, sub_zero, eq_div_iff ht0.ne'] at hξ
  have h1 : Λ t ≤ b * t := by rw [← hξ]; exact mul_le_mul_of_nonneg_right (hb ξ) ht0.le
  have h2 : t * (y - b) = |c| + 1 := by rw [ht]; field_simp
  refine lt_of_lt_of_le ?_ (le_transform (fun t ↦ (Λ t : EReal)) y t)
  rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]
  linarith [le_abs_self c]

lemma rate_top_left (h0 : Λ 0 = 0) (hdiff : Differentiable ℝ Λ) {b y : ℝ}
    (hb : ∀ t, b ≤ deriv Λ t) (hby : y < b) : transform (fun t ↦ (Λ t : EReal)) y = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro c
  set t := (|c| + 1) / (b - y) with ht
  have hyb : 0 < b - y := by linarith
  have ht0 : 0 < t := by positivity
  obtain ⟨ξ, -, hξ⟩ := exists_deriv_eq_slope Λ (neg_neg_of_pos ht0) hdiff.continuous.continuousOn
    hdiff.differentiableOn
  rw [h0, zero_sub, zero_sub, neg_neg, eq_div_iff ht0.ne'] at hξ
  have h1 : Λ (-t) ≤ -(b * t) := by linarith [mul_le_mul_of_nonneg_right (hb ξ) ht0.le]
  have h2 : t * (b - y) = |c| + 1 := by rw [ht]; field_simp
  refine lt_of_lt_of_le ?_ (le_transform (fun t ↦ (Λ t : EReal)) y (-t))
  rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]
  linarith [le_abs_self c]

/-- Step 5. The condition (L) at a point `y`. -/
lemma step5 (hL : Lim μ Λ) (hdiff : Differentiable ℝ Λ) {G : Set ℝ} (hG : IsOpen G) {y : ℝ}
    (hy : y ∈ G) : -transform (fun t ↦ (Λ t : EReal)) y ≤ expGrowthInf fun n ↦ μ n G := by
  set I := transform fun t ↦ (Λ t : EReal) with hI
  have h0 := hL.zero
  obtain ⟨hconv, hgood, -, -, -⟩ := step1 hL (hdiff 0).hasDerivAt
  have hbotI : ∀ z, I z ≠ ⊥ := fun z h ↦ by
    have h1 : 0 ≤ I z := hgood.nonneg z
    simp [h] at h1
  by_cases hytop : I y = ⊤
  · rw [hytop]; simp
  -- the slopes form an interval
  set J : Set ℝ := range (deriv Λ) with hJ
  have hJc : OrdConnected J := by
    have := (ordConnected_univ (α := ℝ)).image_deriv fun t _ ↦ hdiff t
    rwa [image_univ] at this
  have hlow : ∀ w ∈ J, w ∈ G → -I w ≤ expGrowthInf fun n ↦ μ n G := by
    rintro _ ⟨t, rfl⟩ hw
    exact step4 hL (hdiff t).hasDerivAt hG hw
  have hfin : ∀ w ∈ J, I w ≠ ⊤ := by
    rintro _ ⟨t, rfl⟩
    rw [hI, Legendre.step5 (fun t ↦ EReal.coe_ne_bot _) hL.convex
      (Eventually.of_forall fun t ↦ EReal.coe_ne_top _) (hdiff t).hasDerivAt, ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  by_cases hyJ : y ∈ J
  · exact hlow y hyJ hy
  -- the way from `y` to a slope `z` inside the interval of slopes
  have hway : ∀ z ∈ J, (∀ l ∈ Ioo (0 : ℝ) 1, (1 - l) * y + l * z ∈ J) →
      -I y ≤ expGrowthInf fun n ↦ μ n G := by
    intro z hz hseg
    refine neg_le_of_segment hbotI hconv hytop (hfin z hz) ?_
    have hcont : Tendsto (fun l : ℝ ↦ (1 - l) * y + l * z) (𝓝[>] 0) (𝓝 y) := by
      have h1 : Continuous fun l : ℝ ↦ (1 - l) * y + l * z := by fun_prop
      have h2 := h1.tendsto 0
      simp only [sub_zero, one_mul, zero_mul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    filter_upwards [hcont.eventually (hG.mem_nhds hy), Ioo_mem_nhdsGT (zero_lt_one' ℝ)]
      with l hlG hl using hlow _ (hseg l hl) hlG
  have hz0 : deriv Λ 0 ∈ J := mem_range_self 0
  set z := deriv Λ 0 with hz
  rcases lt_or_gt_of_ne (fun h ↦ hyJ (h ▸ hz0) : y ≠ z) with hyz | hyz
  · -- `y` is at most every slope
    have hle : ∀ w ∈ J, y ≤ w := fun w hw ↦ by
      by_contra! hlt
      exact hyJ (hJc.out hw hz0 ⟨hlt.le, hyz.le⟩)
    have hbdd : BddBelow J := ⟨y, hle⟩
    have hyb : y = sInf J := by
      refine le_antisymm (le_csInf ⟨z, hz0⟩ hle) ?_
      by_contra! hlt
      exact hytop (rate_top_left h0 hdiff (fun t ↦ csInf_le hbdd (mem_range_self t)) hlt)
    refine hway z hz0 fun l hl ↦ ?_
    have h1 : sInf J < (1 - l) * y + l * z := by
      rw [← hyb]; nlinarith [mul_pos hl.1 (sub_pos.2 hyz)]
    obtain ⟨w, hw, hwl⟩ := exists_lt_of_csInf_lt ⟨z, hz0⟩ h1
    exact hJc.out hw hz0 ⟨hwl.le, by nlinarith [mul_pos (sub_pos.2 hl.2) (sub_pos.2 hyz)]⟩
  · -- `y` is at least every slope
    have hle : ∀ w ∈ J, w ≤ y := fun w hw ↦ by
      by_contra! hlt
      exact hyJ (hJc.out hz0 hw ⟨hyz.le, hlt.le⟩)
    have hbdd : BddAbove J := ⟨y, hle⟩
    have hyb : y = sSup J := by
      refine le_antisymm ?_ (csSup_le ⟨z, hz0⟩ hle)
      by_contra! hlt
      exact hytop (rate_top_right h0 hdiff (fun t ↦ le_csSup hbdd (mem_range_self t)) hlt)
    refine hway z hz0 fun l hl ↦ ?_
    have h1 : (1 - l) * y + l * z < sSup J := by
      rw [← hyb]; nlinarith [mul_pos hl.1 (sub_pos.2 hyz)]
    obtain ⟨w, hw, hwl⟩ := exists_lt_of_lt_csSup ⟨z, hz0⟩ h1
    exact hJc.out hz0 hw ⟨by nlinarith [mul_pos (sub_pos.2 hl.2) (sub_pos.2 hyz)], hwl.le⟩

end Laws

/-- prob.deviations.gaertner.proof. Let `Z n` be a real random variable on a probability space
`(Ω n, P n)`, let `Λ_n(t) = (1 / n) ln E(exp (n t Z_n))` converge to a real number `Λ t` for every
real `t`, and let `Λ` be differentiable. Then the laws satisfy the large deviation principle with
the good rate function `I(x) = sup_t (t x - Λ(t))`, and `I(x) = 0` holds only for `x = Λ'(0)`. -/
theorem gaertner {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (Z : ∀ n, Ω n → ℝ) (hZ : ∀ n, AEMeasurable (Z n) (P n))
    (Λ : ℝ → ℝ) (hlim : ∀ t, Tendsto (fun n ↦ scaled (Z n) (P n) n t) atTop (𝓝 (Λ t : EReal)))
    (hdiff : Differentiable ℝ Λ) :
    LDP (fun n ↦ (P n).map (Z n)) (transform fun t ↦ (Λ t : EReal)) ∧
    IsGoodRateFunction (transform fun t ↦ (Λ t : EReal)) ∧
    ∀ x, transform (fun t ↦ (Λ t : EReal)) x = 0 ↔ x = deriv Λ 0 := by
  have hL : Lim (fun n ↦ (P n).map (Z n)) Λ := fun t ↦ by
    refine (hlim t).congr fun n ↦ ?_
    rw [scaled, scaled, lintegral_map' (by fun_prop) (hZ n)]
    rfl
  have hd := (hdiff 0).hasDerivAt
  obtain ⟨-, hgood, hzero, -, -⟩ := step1 hL hd
  exact ⟨⟨hgood.toIsRateFunction, fun F hF ↦ step2 hL hd hF,
    fun G hG ↦ lower_of_points fun y hy ↦ step5 hL hdiff hG hy⟩, hgood, hzero⟩

end Arche.Lessons.LargeDeviations.Gaertner
