import Arche.Lessons.Distributions.FalseProduct
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared
open Arche.Lessons.Distributions.PrincipalValue
namespace Arche.Lessons.Distributions.FalsePointwise

lemma locInt_real {f : ℝ → ℝ} (hf : Continuous f) :
    LocInt (⊤ : Opens ℝ) fun x => (f x : ℂ) :=
  locInt_of_continuousOn (Complex.continuous_ofReal.comp hf).continuousOn

/-- A continuous function `ℝ → ℝ` as a distribution. -/
noncomputable def toD (f : ℝ → ℝ) (hf : Continuous f) : DistrR := ofFun _ (locInt_real hf)

lemma toD_apply (f : ℝ → ℝ) (hf : Continuous f) (φ : TestR) : toD f hf φ = ∫ x, (f x : ℂ) * φ x :=
  ofFun_eq _ _ φ

/-! ### The wandering peak -/

/-- The peak of the height `a` over the interval `(0, 2/a)`. -/
noncomputable def peak (a x : ℝ) : ℝ :=
  if 0 < x ∧ x < 2 / a then a - a ^ 2 * |x - 1 / a| else 0

lemma peak_eq {a : ℝ} (ha : 0 < a) (x : ℝ) : peak a x = max 0 (a - a ^ 2 * |x - 1 / a|) := by
  have e : a - a ^ 2 * |x - 1 / a| = a * (1 - |a * x - 1|) := by
    have : a * x - 1 = a * (x - 1 / a) := by field_simp
    rw [this, abs_mul, abs_of_pos ha]; ring
  rw [peak, e]
  split_ifs with h
  · refine (max_eq_right (mul_nonneg ha.le (sub_nonneg.2 (abs_le.2 ⟨?_, ?_⟩)))).symm
    · nlinarith [mul_pos ha h.1]
    · linarith [(lt_div_iff₀' ha).1 h.2]
  · refine (max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.2 ?_))).symm
    rw [le_abs]
    rcases not_and_or.1 h with h | h
    · right; nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.1 h)]
    · left; linarith [(div_le_iff₀' ha).1 (not_lt.1 h)]

lemma peak_cont {a : ℝ} (ha : 0 < a) : Continuous (peak a) := by
  rw [show peak a = fun x => max 0 (a - a ^ 2 * |x - 1 / a|) from funext (peak_eq ha)]
  fun_prop

lemma peak_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ peak a x := by
  rw [peak_eq ha]; exact le_max_left _ _

lemma peak_off {a x : ℝ} (h : x ∉ Ioc 0 (2 / a)) : peak a x = 0 := by
  rw [peak, ite_eq_right fun H => h ⟨H.1, H.2.le⟩]

/-- The integral of the peak is `1`. -/
lemma integral_peak {a : ℝ} (ha : 0 < a) : ∫ x in Ioc 0 (2 / a), peak a x = 1 := by
  have h1 : (0 : ℝ) ≤ 1 / a := by positivity
  have h2 : 1 / a ≤ 2 / a := by gcongr; norm_num
  rw [← intervalIntegral.integral_of_le (h1.trans h2),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / a)
      ((peak_cont ha).intervalIntegrable _ _) ((peak_cont ha).intervalIntegrable _ _)]
  have e1 : ∫ x in (0 : ℝ)..1 / a, peak a x = ∫ x in (0 : ℝ)..1 / a, a ^ 2 * x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h1] at hx
    have h3 : a * x ≤ 1 := by simpa [mul_comm] using (le_div_iff₀ ha).1 hx.2
    have e : a - a ^ 2 * -(x - 1 / a) = a ^ 2 * x := by field_simp; ring
    rw [peak_eq ha, abs_of_nonpos (by linarith [hx.2]), e]
    exact max_eq_right (mul_nonneg (by positivity) hx.1)
  have e2 : ∫ x in (1 / a)..(2 / a), peak a x = ∫ x in (1 / a)..(2 / a), (2 * a - a ^ 2 * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h2] at hx
    have h3 : x * a ≤ 2 := (le_div_iff₀ ha).1 hx.2
    have e : a - a ^ 2 * (x - 1 / a) = 2 * a - a ^ 2 * x := by field_simp; ring
    rw [peak_eq ha, abs_of_nonneg (by linarith [hx.1]), e]
    exact max_eq_right (by nlinarith)
  rw [e1, e2, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_sub (f := fun _ => 2 * a) (g := fun x => a ^ 2 * x) (by simp)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- `∫ f_j u` lies between the smallest and the largest value of `u` on `[0, 2/j]`. -/
lemma between {a : ℝ} (ha : 0 < a) {u : ℝ → ℝ} (hu : Continuous u) {m M : ℝ}
    (h : ∀ x ∈ Icc 0 (2 / a), m ≤ u x ∧ u x ≤ M) :
    m ≤ ∫ x, peak a x * u x ∧ ∫ x, peak a x * u x ≤ M := by
  have e : ∫ x, peak a x * u x = ∫ x in Ioc 0 (2 / a), peak a x * u x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [peak_off hx, zero_mul]).symm
  have int {v : ℝ → ℝ} (hv : Continuous v) : IntegrableOn (fun x => peak a x * v x) (Ioc 0 (2 / a)) :=
    (((peak_cont ha).mul hv).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have c (k : ℝ) : ∫ x in Ioc 0 (2 / a), peak a x * k = k := by
    rw [integral_mul_const, integral_peak ha, one_mul]
  rw [e]
  constructor
  · rw [← c m]
    exact setIntegral_mono_on (int continuous_const) (int hu) measurableSet_Ioc fun x hx =>
      mul_le_mul_of_nonneg_left (h x (Ioc_subset_Icc_self hx)).1 (peak_nonneg ha x)
  · conv_rhs => rw [← c M]
    exact setIntegral_mono_on (int hu) (int continuous_const) measurableSet_Ioc fun x hx =>
      mul_le_mul_of_nonneg_left (h x (Ioc_subset_Icc_self hx)).2 (peak_nonneg ha x)

lemma tendsto_width : Tendsto (fun j : ℕ => 2 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  simpa only [mul_one_div, mul_zero] using this

lemma tendsto_real {u : ℝ → ℝ} (hu : Continuous u) :
    Tendsto (fun j : ℕ => ∫ x, peak (j + 1) x * u x) atTop (𝓝 (u 0)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hu.continuousAt (η / 2) (half_pos hη)
  filter_upwards [tendsto_width.eventually (gt_mem_nhds hδ)] with j hj
  have hb := between (a := (j : ℝ) + 1) (by positivity) hu (m := u 0 - η / 2) (M := u 0 + η / 2)
    fun x hx => by
      have := h (x := x) (by
        rw [Real.dist_0_eq_abs, abs_of_nonneg hx.1]; exact hx.2.trans_lt hj)
      rw [Real.dist_eq, abs_lt] at this
      constructor <;> linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- `f_j(x) → 0` at each point. -/
lemma peak_pointwise (x : ℝ) : Tendsto (fun j : ℕ => peak (j + 1) x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  rcases le_or_gt x 0 with h | h
  · exact .of_forall fun j => (peak_off fun H => absurd H.1 (not_lt.2 h)).symm
  · filter_upwards [tendsto_width.eventually (gt_mem_nhds h)] with j hj
    exact (peak_off fun H => absurd H.2 (not_le.2 hj)).symm

/-- `f_j → δ` as distributions. -/
theorem peak_delta : Conv atTop (fun j : ℕ => toD (peak (j + 1)) (peak_cont (by positivity)))
    (delta 0) := by
  intro φ
  have hc := φ.smooth.continuous
  have e (j : ℕ) : toD (peak (j + 1)) (peak_cont (by positivity)) φ =
      ((∫ x, peak (j + 1) x * (φ x).re : ℝ) : ℂ) +
        ((∫ x, peak (j + 1) x * (φ x).im : ℝ) : ℂ) * Complex.I := by
    have hi := integrable_mul (locInt_real (peak_cont (a := (j : ℝ) + 1) (by positivity))) φ
    rw [toD_apply, ← integral_re_add_im hi]
    simp
  simp_rw [e]
  have l1 := (Complex.continuous_ofReal.tendsto _).comp (tendsto_real (Complex.continuous_re.comp hc))
  have l2 := (Complex.continuous_ofReal.tendsto _).comp (tendsto_real (Complex.continuous_im.comp hc))
  have := l1.add (l2.mul_const Complex.I)
  simpa [Complex.re_add_im] using this

/-! ### Fast waves -/

/-- `cos(jx) → 0` as distributions, by partial integration. -/
theorem waves : Conv atTop (fun j : ℕ => toD (fun x => Real.cos (j * x)) (by fun_prop)) 0 := by
  intro φ
  have hφ' := integrable (dT 0 φ)
  rw [Distr.zero_apply]
  have bound (j : ℕ) (hj : 0 < j) : ‖toD (fun x => Real.cos (j * x)) (by fun_prop) φ‖ ≤
      1 / j * ∫ x, ‖dT 0 φ x‖ := by
    have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
    have d (x : ℝ) : HasDerivAt (fun x : ℝ => ((Real.sin (j * x) / j : ℝ) : ℂ))
        ((Real.cos (j * x) : ℝ) : ℂ) x := by
      have h1 : HasDerivAt (fun x : ℝ => (j : ℝ) * x) j x := by
        simpa using (hasDerivAt_id x).const_mul (j : ℝ)
      have h2 := (h1.sin.div_const (j : ℝ)).ofReal_comp
      rwa [mul_div_cancel_right₀ _ hj'.ne'] at h2
    have hs : Continuous fun x : ℝ => Real.sin (j * x) / j := by fun_prop
    have hcos : Continuous fun x : ℝ => Real.cos (j * x) := by fun_prop
    have p := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => d x) (fun x _ => hasDeriv φ x)
      (integrable_mul (locInt_real hs) (dT 0 φ)) (integrable_mul (locInt_real hcos) φ)
      (integrable_mul (locInt_real hs) φ)
    rw [toD_apply, eq_neg_iff_add_eq_zero.1 p |> eq_neg_of_add_eq_zero_right, norm_neg,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hφ'.norm.const_mul _) (.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hj'.le]
    gcongr
    exact Real.abs_sin_le_one _
  have lim := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (∫ x, ‖dT 0 φ x‖)
  rw [zero_mul] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_gt_atTop 0] with j hj using bound j hj

/-- At no point `cos(jx) → 0`: this would imply `cos(2jx) = 2 cos²(jx) - 1 → -1`. -/
theorem waves_pointwise (x : ℝ) : ¬Tendsto (fun j : ℕ => Real.cos (j * x)) atTop (𝓝 0) := by
  intro h
  have h1 : Tendsto (fun j : ℕ => Real.cos ((2 * j : ℕ) * x)) atTop (𝓝 0) :=
    h.comp (tendsto_id.const_mul_atTop' two_pos)
  have h2 : Tendsto (fun j : ℕ => 2 * Real.cos (j * x) ^ 2 - 1) atTop (𝓝 (-1)) := by
    simpa using ((h.pow 2).const_mul 2).sub_const 1
  have e (j : ℕ) : Real.cos ((2 * j : ℕ) * x) = 2 * Real.cos (j * x) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; push_cast; ring_nf
  simp_rw [e] at h1
  have := tendsto_nhds_unique h1 h2
  norm_num at this

/-! ### What is true -/

/-- If `f_j → f` at each point of `U` and all `|f_j|` are bounded by one function that is integrable
over compact sets, then `f` is integrable over compact sets and `f_j → f` as distributions. -/
theorem dominated {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E]
    [MeasureSpace E] [BorelSpace E] {U : Opens E} (f : ℕ → E → ℂ) (g : E → ℂ) (b : E → ℝ)
    (hf : ∀ j, LocInt U (f j)) (hb : ∀ K, IsCompact K → K ⊆ (U : Set E) → IntegrableOn b K)
    (hfb : ∀ j, ∀ x ∈ U, ‖f j x‖ ≤ b x) (h : ∀ x ∈ U, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    ∃ hg : LocInt U g, Conv atTop (fun j => ofFun (f j) (hf j)) (ofFun g hg) := by
  have hg : LocInt U g := fun K hK hU => by
    refine (hb K hK hU).mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (hf j K hK hU).aestronglyMeasurable) ?_) ?_
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using h x (hU hx)
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact le_of_tendsto (h x (hU hx)).norm (.of_forall fun j => hfb j x (hU hx))
  refine ⟨hg, fun φ => ?_⟩
  have hz : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  simp only [ofFun_eq, ← integral_eq _ φ hz]
  have hK := φ.compact
  refine tendsto_integral_of_dominated_convergence (fun x => b x * ‖φ x‖)
    (fun j => (integrable_mul (hf j) φ).aestronglyMeasurable.restrict) ?_ (fun j => ?_) ?_
  · exact (hb _ hK φ.support).mul_continuousOn φ.smooth.continuous.norm.continuousOn hK
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hfb j x (φ.support hx)) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (h x (φ.support hx)).mul_const _

/-- `ana.distributions.false-pointwise.witness`. The peaks `f_j`, here numbered from `j = 1` as
`peak (j + 1)`, converge to `0` at each point, but to `δ ≠ 0` as distributions. The waves `cos(jx)`
converge to `0` as distributions, but at no point. So both halves of the claim are false. -/
theorem falsePointwise :
    ((∀ x, Tendsto (fun j : ℕ => peak (j + 1) x) atTop (𝓝 0)) ∧
      Conv atTop (fun j : ℕ => toD (peak (j + 1)) (peak_cont (by positivity))) (delta 0) ∧
      (delta 0 : DistrR) ≠ 0) ∧
    (Conv atTop (fun j : ℕ => toD (fun x => Real.cos (j * x)) (by fun_prop)) 0 ∧
      ∀ x : ℝ, ¬Tendsto (fun j : ℕ => Real.cos (j * x)) atTop (𝓝 0)) ∧
    (¬∀ (f : ℕ → ℝ → ℝ) (hf : ∀ j, Continuous (f j)),
      (∀ x, Tendsto (fun j => f j x) atTop (𝓝 0)) → Conv atTop (fun j => toD (f j) (hf j)) 0) ∧
    ¬∀ (f : ℕ → ℝ → ℝ) (hf : ∀ j, Continuous (f j)),
      Conv atTop (fun j => toD (f j) (hf j)) 0 → ∀ x, Tendsto (fun j => f j x) atTop (𝓝 0) := by
  refine ⟨⟨peak_pointwise, peak_delta, FalseProduct.delta_ne_zero⟩, ⟨waves, waves_pointwise⟩,
    fun H => ?_, fun H => ?_⟩
  · have h0 := H (fun j => peak (j + 1)) (fun j => peak_cont (by positivity)) peak_pointwise
    exact FalseProduct.delta_ne_zero (Distr.ext fun φ => tendsto_nhds_unique (peak_delta φ) (h0 φ))
  · exact waves_pointwise 0 (H _ (fun j => by fun_prop) waves 0)

end Arche.Lessons.Distributions.FalsePointwise
