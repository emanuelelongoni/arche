import Arche.Lessons.Distributions.Shared
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared
namespace Arche.Lessons.Distributions.PrincipalValue

/-- The test functions on `ℝ`. -/
abbrev TestR : Type := Test (⊤ : Opens ℝ)
/-- The distributions on `ℝ`. -/
abbrev DistrR : Type := Distr (⊤ : Opens ℝ)

lemma integrable (φ : TestR) : Integrable φ :=
  φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact

lemma dT_line (φ : TestR) (x : ℝ) : dT 0 φ x = deriv φ x := by rw [dT_coe, pd_line]

lemma hasDeriv (φ : TestR) (x : ℝ) : HasDerivAt φ (dT 0 φ x) x := by
  rw [dT_line]; exact (φ.smooth.differentiable (by simp) x).hasDerivAt

/-- `|φ(x) - φ(-x)| ≤ 2 |x| ‖φ‖₁`. -/
lemma diff_le (φ : TestR) (x : ℝ) : ‖φ x - φ (-x)‖ ≤ 2 * cnorm 1 φ * |x| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (C := cnorm 1 φ)
    (fun y _ => (hasDeriv φ y).hasDerivWithinAt)
    (fun y _ => W_le φ (w := [0]) le_rfl y) (mem_univ (-x)) (mem_univ x)
  refine this.trans (le_of_eq ?_)
  rw [sub_neg_eq_add, ← two_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]; ring

/-- The bounded function `(φ(x) - φ(-x))/x`. -/
noncomputable def q (φ : TestR) (x : ℝ) : ℂ := (φ x - φ (-x)) / x

lemma q_le (φ : TestR) (x : ℝ) : ‖q φ x‖ ≤ 2 * cnorm 1 φ := by
  have h0 := cnorm_nonneg 1 φ
  rcases eq_or_ne x 0 with rfl | hx
  · simpa [q] using h0
  · rw [q, norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.2 hx)]
    exact diff_le φ x

lemma q_zero {φ : TestR} {R : ℝ} (h : ∀ x, R ≤ |x| → φ x = 0) {x : ℝ} (hx : R ≤ |x|) :
    q φ x = 0 := by
  rw [q, h x hx, h (-x) (by rwa [abs_neg])]; simp

lemma exists_radius {K : Set ℝ} (hK : IsCompact K) : ∃ R, 0 < R ∧ ∀ x ∈ K, |x| < R := by
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  exact ⟨|C| + 1, by positivity, fun x hx => (hC x hx).trans_lt (by linarith [le_abs_self C])⟩

lemma q_integrable (φ : TestR) : Integrable (q φ) := by
  obtain ⟨R, hR, h⟩ := exists_radius φ.compact
  have hz (x : ℝ) (hx : R ≤ |x|) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun H => absurd (h x H) (not_lt.2 hx)
  have hm : AEStronglyMeasurable (q φ) := by
    have h1 := φ.smooth.continuous
    exact ((h1.sub (h1.comp continuous_neg)).measurable.div
      Complex.measurable_ofReal).aestronglyMeasurable
  have h1 : IntegrableOn (q φ) (Icc (-R) R) :=
    Measure.integrableOn_of_bounded (M := 2 * cnorm 1 φ) isCompact_Icc.measure_lt_top.ne hm
      (.of_forall fun x => q_le φ x)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  by_contra H
  exact hx (q_zero hz (by by_contra! h2; exact H (abs_le.1 h2.le)))

/-- The integral over `|x| > ε` as an integral over `x > ε`. -/
lemma fold {F : ℝ → ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hF : IntegrableOn F {x | ε < |x|}) :
    ∫ x in {x | ε < |x|}, F x = ∫ x in Ioi ε, (F x + F (-x)) := by
  have e : {x : ℝ | ε < |x|} = Ioi ε ∪ Iio (-ε) := by
    ext x; simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Ioi, mem_Iio, lt_neg]
  rw [e] at hF ⊢
  have h1 : IntegrableOn F (Ioi ε) := hF.mono_set subset_union_left
  have h2 : IntegrableOn F (Iic (-ε)) :=
    (hF.mono_set subset_union_right).congr_set_ae Iio_ae_eq_Iic.symm
  have h3 : IntegrableOn (fun x => F (-x)) (Ioi ε) := by
    have := (hF.mono_set subset_union_right : IntegrableOn F (Iio (-ε))).comp_neg
    simpa using this
  rw [setIntegral_union (disjoint_left.2 fun x (h1 : ε < x) (h2 : x < -ε) => by linarith)
    measurableSet_Iio h1 (hF.mono_set subset_union_right), integral_add h1 h3,
    integral_comp_neg_Ioi, setIntegral_congr_set Iio_ae_eq_Iic]

/-- For an integrable `F` the integrals over `|x| > ε` converge to the whole integral. -/
lemma tendsto_cut {F : ℝ → ℂ} (hF : Integrable F) :
    Tendsto (fun ε => ∫ x in {x | ε < |x|}, F x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, F x)) := by
  have hm (ε : ℝ) : MeasurableSet {x : ℝ | ε < |x|} := measurableSet_lt measurable_const
    continuous_abs.measurable
  simp_rw [← integral_indicator (hm _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖)
    (.of_forall fun ε => hF.aestronglyMeasurable.indicator (hm ε))
    (.of_forall fun ε => .of_forall fun x => norm_indicator_le_norm_self _ _) hF.norm ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 hx)] with ε hε
  exact (indicator_of_mem (show x ∈ {x : ℝ | ε < |x|} from hε.2) F).symm

lemma div_integrable (φ : TestR) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x => φ x / x) {x | ε < |x|} := by
  have hm : MeasurableSet {x : ℝ | ε < |x|} := measurableSet_lt measurable_const
    continuous_abs.measurable
  refine Integrable.mono' ((integrable φ).norm.const_mul ε⁻¹).integrableOn
    (φ.smooth.continuous.measurable.div Complex.measurable_ofReal).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  have hx' : ε < |x| := hx
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hx'.le) (norm_nonneg _)

/-- `∫_{|x|>ε} φ(x)/x dx = ∫_ε^∞ (φ(x) - φ(-x))/x dx`. -/
lemma even_part (φ : TestR) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in {x : ℝ | ε < |x|}, φ x / x = ∫ x in Ioi ε, q φ x := by
  rw [fold hε.le (div_integrable φ hε)]
  congr 1; ext x
  rw [q]; push_cast; rw [div_neg, ← sub_eq_add_neg, sub_div]

/-- The integrals over `|x| > ε` have the limit `∫_0^∞ (φ(x) - φ(-x))/x dx`. -/
theorem tendsto_pv (φ : TestR) : Tendsto (fun ε => ∫ x in {x : ℝ | ε < |x|}, φ x / x)
    (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Ioi 0, q φ x)) := by
  rw [← integral_indicator measurableSet_Ioi]
  refine (tendsto_cut ((q_integrable φ).indicator measurableSet_Ioi)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  rw [even_part φ hε, setIntegral_indicator measurableSet_Ioi]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi]
  exact ⟨fun ⟨h1, h2⟩ => by rwa [abs_of_pos h2] at h1,
    fun h => ⟨h.trans_le (le_abs_self x), hε.trans h⟩⟩

/-- The distribution `pv 1/x`. If `φ` is `0` for `|x| ≥ R`, then `|pv 1/x (φ)| ≤ 2 R ‖φ‖₁`. -/
noncomputable def pv : DistrR :=
  ⟨{ toFun := fun φ => ∫ x in Ioi 0, q φ x
     map_add' := fun φ ψ => by
      rw [← integral_add (q_integrable φ).integrableOn (q_integrable ψ).integrableOn]
      congr 1; ext x; simp only [q, Test.add_apply]; ring
     map_smul' := fun c φ => by
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1; ext x; simp only [q, Test.smul_apply]; ring }, fun K hK _ => by
    obtain ⟨R, hR, h⟩ := exists_radius hK
    refine ⟨1, 2 * R, fun φ hφ => ?_⟩
    change ‖∫ x in Ioi 0, q φ x‖ ≤ _
    have hz (x : ℝ) (hx : R ≤ |x|) : φ x = 0 := hφ x fun H => absurd (h x H) (not_lt.2 hx)
    have e : ∫ x in Ioi 0, q φ x = ∫ x in Ioc 0 R, q φ x := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 R) measurableSet_Ioi
        Ioc_subset_Ioi_self fun x hx => q_zero hz ?_
      have h1 : 0 < x := hx.1
      rw [abs_of_pos h1]
      by_contra! H
      exact hx.2 ⟨h1, H.le⟩
    rw [e]
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun x _ => q_le φ x).trans
      (le_of_eq ?_)
    simp [hR.le]; ring⟩

lemma pv_apply (φ : TestR) : pv φ = ∫ x in Ioi 0, q φ x := rfl

/-! ### The logarithm -/

/-- The function `log|x|` is integrable over each bounded interval. -/
lemma log_locInt : LocInt (⊤ : Opens ℝ) fun x => (Real.log |x| : ℂ) := by
  intro K hK _
  obtain ⟨R, hR, h⟩ := exists_radius hK
  have h1 : IntegrableOn Real.log (Icc (-R) R) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact intervalIntegral.intervalIntegrable_log'
  simp only [Real.log_abs]
  exact (h1.mono_set fun x hx => abs_le.1 (h x hx).le).ofReal

/-- The test function `φ(-x)`. -/
noncomputable def refl (φ : TestR) : TestR :=
  ⟨fun x => φ (-x), φ.smooth.comp contDiff_neg,
    φ.compact.comp_homeomorph (Homeomorph.neg ℝ), fun _ _ => trivial⟩

lemma refl_apply (φ : TestR) (x : ℝ) : refl φ x = φ (-x) := rfl

lemma dT_refl (φ : TestR) (x : ℝ) : dT 0 (refl φ) x = -dT 0 φ (-x) := by
  have h := HasDerivAt.scomp x (hasDeriv φ (-x)) (hasDerivAt_neg x)
  exact (hasDeriv (refl φ) x).unique (by simpa using! h)

/-- Partial integration on `(ε, ∞)`. -/
lemma parts (g : TestR) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in Ioi ε, (Real.log |x| : ℂ) * dT 0 g x =
      -(Real.log ε * g ε) - ∫ x in Ioi ε, g x / x := by
  have i1 : IntegrableOn (fun x => (Real.log |x| : ℂ) * dT 0 g x) (Ioi ε) :=
    (integrable_mul log_locInt (dT 0 g)).integrableOn
  have i2 : IntegrableOn (fun x => g x / x) (Ioi ε) :=
    (div_integrable g hε).mono_set fun x (hx : ε < x) => hx.trans_le (le_abs_self x)
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => (Real.log x : ℂ) * g x)
      (g x / x + (Real.log |x| : ℂ) * dT 0 g x) x := by
    convert ((Real.hasDerivAt_log hx.ne').ofReal_comp).mul (hasDeriv g x) using 1
    rw [Real.log_abs]; push_cast; ring
  have lim : Tendsto (fun x => (Real.log x : ℂ) * g x) atTop (𝓝 0) := by
    obtain ⟨R, _, h⟩ := exists_radius g.compact
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with x hx
    rw [image_eq_zero_of_notMem_tsupport (f := g) fun H =>
      absurd (h x H) (not_lt.2 (hx.trans (le_abs_self x))), mul_zero]
  have := integral_Ioi_of_hasDerivAt_of_tendsto (d ε hε).continuousAt.continuousWithinAt
    (fun x (hx : ε < x) => d x (hε.trans hx)) (i2.add i1) lim
  rw [integral_add i2 i1] at this
  linear_combination this

/-- Step 1. `pv 1/x` is the derivative of the function `log|x|`. -/
theorem deriv_log : dD 0 (ofFun _ log_locInt) = pv := by
  ext φ
  rw [dD_apply, ofFun_eq]
  have hi := integrable_mul log_locInt (dT 0 φ)
  -- `-∫_{|x|>ε} log|x| φ'(x) dx = (φ(ε) - φ(-ε)) log ε + ∫_{|x|>ε} φ(x)/x dx`.
  have e {ε : ℝ} (hε : 0 < ε) : -∫ x in {x : ℝ | ε < |x|}, (Real.log |x| : ℂ) * dT 0 φ x =
      (φ ε - φ (-ε)) * Real.log ε + ∫ x in {x : ℝ | ε < |x|}, φ x / x := by
    rw [fold hε.le hi.integrableOn, even_part φ hε]
    have h1 : (fun x : ℝ => (Real.log |x| : ℂ) * dT 0 φ x + (Real.log |-x| : ℂ) * dT 0 φ (-x)) =
        fun x => (Real.log |x| : ℂ) * dT 0 (φ - refl φ) x := by
      ext x; rw [map_sub, Test.sub_apply, dT_refl, abs_neg]; ring
    rw [h1, parts _ hε]
    simp only [Test.sub_apply, refl_apply, q]
    ring
  have l1 := (tendsto_cut hi).neg
  have l0 : Tendsto (fun ε : ℝ => (φ ε - φ (-ε)) * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
    have h' : Tendsto (fun x : ℝ => Real.log x * x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero one_pos
    have h := h'.abs.const_mul (2 * cnorm 1 φ)
    rw [abs_zero, mul_zero] at h
    refine squeeze_zero_norm (fun ε => ?_) h
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc _ ≤ 2 * cnorm 1 φ * |ε| * |Real.log ε| :=
          mul_le_mul_of_nonneg_right (diff_le φ ε) (abs_nonneg _)
      _ = _ := by ring
  have l2 := l0.add (tendsto_pv φ)
  rw [zero_add] at l2
  refine tendsto_nhds_unique (l1.congr' ?_) l2
  filter_upwards [self_mem_nhdsWithin] with ε hε using e hε

lemma id_smooth : ContDiffOn ℝ ∞ (fun x : ℝ => (x : ℂ)) (⊤ : Opens ℝ) :=
  Complex.ofRealCLM.contDiff.contDiffOn

lemma one_locInt : LocInt (⊤ : Opens ℝ) fun _ => 1 := locInt_of_continuousOn continuousOn_const

/-- Step 1. `x · pv 1/x = 1`. -/
theorem x_mul_pv : mD (fun x : ℝ => (x : ℂ)) id_smooth pv = ofFun (fun _ => 1) one_locInt := by
  ext φ
  rw [mD_apply, ofFun_eq]
  refine tendsto_nhds_unique (tendsto_pv (mT _ id_smooth φ)) ?_
  simp only [one_mul]
  refine (tendsto_cut (integrable φ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine setIntegral_congr_fun (measurableSet_lt measurable_const continuous_abs.measurable)
    fun x hx => ?_
  have hx' : ε < |x| := hx
  have : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (abs_pos.1 ((show (0 : ℝ) < ε from hε).trans hx'))
  simp only [mT_apply]
  field_simp

end Arche.Lessons.Distributions.PrincipalValue
