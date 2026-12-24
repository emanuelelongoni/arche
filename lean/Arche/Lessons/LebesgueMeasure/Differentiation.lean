import Mathlib
import Arche.Lessons.LebesgueMeasure.Maximal

open MeasureTheory Measure Metric Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.LebesgueMeasure.Differentiation
open Arche.Lessons.LebesgueMeasure.Maximal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E) [μ.IsAddHaarMeasure]

def osc (f : E → F) (x : E) (r : ℝ) :=
  ⨍⁻ y in ball x r, ‖f y - f x‖ₑ ∂μ

def upper (f : E → F) (x : E) := limsup (osc μ f x) (𝓝[>] 0)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma nz (x : E) {r : ℝ} (hr : 0 < r) : NeZero (μ.restrict (ball x r)) := by
  constructor
  intro h
  have he := congrArg (fun ν : Measure E => ν univ) h
  simp [(measure_ball_pos μ x hr).ne'] at he

omit [NormedSpace ℝ F] in
lemma small {g : E → F} (hg : Continuous g) (x : E) :
    Tendsto (osc μ g x) (𝓝[>] 0) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have ht : Tendsto (fun y => ‖g y - g x‖ₑ) (𝓝 x) (𝓝 0) := by
    simpa using ((hg.tendsto x).sub (tendsto_const_nhds (x := g x))).eNorm
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.mp (ht.eventually (gt_mem_nhds hε))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr hrd
  have := nz μ x hr
  have := isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ := μ) (x := x) (r := r)).ne
  calc
    osc μ g x r ≤ ⨍⁻ _ in ball x r, ε ∂μ := by
      apply laverage_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact (h y (ball_subset_ball (le_of_lt hrd) hy)).le
    _ = ε := laverage_const _ _

variable {f : E → F}

lemma approximate (hf : ∀ x r, IntegrableOn f (ball x r) μ) (R : ℝ)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ h : E → F, Integrable h μ ∧ (∫⁻ y, ‖h y‖ₑ ∂μ) ≤ ε ∧
      ∀ x ∈ ball (0 : E) R,
        upper μ f x ≤ maximal μ (μ.withDensity fun y => ‖h y‖ₑ) x + ‖h x‖ₑ := by
  obtain ⟨g, hg, gi⟩ := (hf 0 R).exists_boundedContinuous_lintegral_sub_le he
  let h := (ball (0 : E) R).indicator (fun y => f y - g y)
  have hi : Integrable h μ := (integrable_indicator_iff measurableSet_ball).mpr
    ((hf 0 R).sub gi)
  refine ⟨h, hi, ?_, ?_⟩
  · simpa [h, eNorm_indicator_eq_indicator_eNorm, lintegral_indicator measurableSet_ball] using hg
  intro x hx
  let M := maximal μ (μ.withDensity fun y => ‖h y‖ₑ) x
  have comp : ∀ᶠ r in 𝓝[>] (0:ℝ), osc μ f x r ≤ osc μ g x r + (M + ‖h x‖ₑ) := by
    obtain ⟨δ, hd, sub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r hr hrd
    change 0 < r at hr
    let ν := μ.restrict (ball x r)
    have : NeZero ν := nz μ x hr
    have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have bound : (⨍⁻ y, ‖h y‖ₑ ∂ν) ≤ M := by
      rw [laverage_eq, show ν univ = μ (ball x r) by simp [ν]]
      apply le_iSup_of_le r
      apply le_iSup_of_le hr
      rw [withDensity_apply _ measurableSet_ball]
    calc
      _ ≤ ⨍⁻ y, ‖g y - g x‖ₑ + (‖h y‖ₑ + ‖h x‖ₑ) ∂ν := by
        apply laverage_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        have hy' := sub (ball_subset_ball (le_of_lt hrd) hy)
        have eq : f y - f x = (g y - g x) + (h y - h x) := by
          simp only [h, indicator_of_mem hx, indicator_of_mem hy']
          abel
        exact eq ▸ (eNorm_add_le _ _).trans (add_le_add le_rfl eNorm_sub_le)
      _ = osc μ g x r + ((⨍⁻ y, ‖h y‖ₑ ∂ν) + ‖h x‖ₑ) := by
        unfold osc
        conv_rhs => rhs; rhs; rw [← laverage_const ν ‖h x‖ₑ]
        simp only [laverage_eq', ν]
        rw [lintegral_add_left (f := fun y => ‖g y - g x‖ₑ) ((g.continuous.sub continuous_const).eNorm.measurable :
          Measurable fun y => ‖g y - g x‖ₑ), lintegral_add_right _ measurable_const]
      _ ≤ _ := add_le_add le_rfl (add_le_add bound le_rfl)
  let c := fun _ : ℝ => M + ‖h x‖ₑ
  exact (limsup_le_limsup (v := osc μ g x + c) comp).trans_eq
    ((ENNReal.limsup_add_of_left_tendsto_zero (small μ g.continuous x) c).trans (limsup_const _))

lemma exceptional (hf : ∀ x r, IntegrableOn f (ball x r) μ) (R : ℝ)
    {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞) :
    μ {x | x ∈ ball (0 : E) R ∧ t + t < upper μ f x} = 0 := by
  let C := factor E + 1
  have hc : C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  have lim : Tendsto (fun ε : ℝ≥0∞ => C * (ε / t)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((ENNReal.continuous_const_mul hc).comp
      (ENNReal.continuous_div_const t ht)).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨h, hi, hε, hb⟩ := approximate μ hf R (ne_of_gt he)
  let ν := μ.withDensity fun y => ‖h y‖ₑ
  have sub : {x | x ∈ ball (0 : E) R ∧ t + t < upper μ f x} ⊆
      {x | t < maximal μ ν x} ∪ {x | t ≤ ‖h x‖ₑ} := by
    rintro x ⟨hx, hx'⟩
    exact or_iff_not_imp_left.mpr fun hn => le_of_not_gt fun hlt =>
      hx'.not_ge ((hb x hx).trans (add_le_add (le_of_not_gt hn) hlt.le))
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  have he' : ν univ ≤ ε := by simpa [ν, withDensity_apply] using hε
  dsimp only [C]
  rw [add_mul, one_mul]
  exact add_le_add ((weak μ ν ht ht').trans
    (mul_le_mul_right (ENNReal.div_le_div_right he' t) _))
    ((meas_ge_le_lintegral_div hi.aestronglyMeasurable.eNorm ht ht').trans
      (ENNReal.div_le_div_right hε t))

lemma ae_zero (hf : ∀ x r, IntegrableOn f (ball x r) μ) :
    ∀ᵐ x ∂μ, upper μ f x = 0 := by
  have each (m : ℕ) : ∀ᵐ x ∂μ, 0 < m → x ∈ ball (0 : E) m →
      upper μ f x ≤ (m : ℝ≥0∞)⁻¹ + (m : ℝ≥0∞)⁻¹ := by
    by_cases hm : 0 < m
    · have h := exceptional μ hf m (t := (m : ℝ≥0∞)⁻¹)
        (by simp) (by simp [hm.ne'])
      rw [ae_iff]
      exact measure_mono_null (by simp [hm]) h
    simp [hm]
  filter_upwards [ae_all_iff.mpr each] with x hx
  have lim := ENNReal.tendsto_inv_nat_nhds_zero.add ENNReal.tendsto_inv_nat_nhds_zero
  rw [zero_add] at lim
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (dist x 0))]
    with m hm hxm using hx m hm hxm

variable [CompleteSpace F]

/-- ana.lebesgue.differentiation.proof. Both limits, in particular for complex f. -/
theorem differentiation (hf : ∀ x r, IntegrableOn f (ball x r) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in ball x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r => ⨍ y in ball x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [ae_zero μ hf] with x hx
  have lim : Tendsto (osc μ f x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le bot_le hx.le
  have realLim : Tendsto (fun r => ⨍ y in ball x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have H := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
    rw [ENNReal.toReal_zero] at H
    refine H.congr fun r => ?_
    have : IsFiniteMeasure (μ.restrict (ball x r)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    simp only [Function.comp_apply, osc]
    rw [toReal_laverage (f := fun y => ‖f y - f x‖ₑ) ((hf x r).aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm
      (Eventually.of_forall fun _ => eNorm_ne_top)]
    simp
  refine ⟨realLim, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ realLim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have := nz μ x hr
  have : IsFiniteMeasure (μ.restrict (ball x r)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have eq := average_sub (hf x r) (integrable_const (f x))
  rw [average_const] at eq
  rw [← eq, average_eq', average_eq']
  exact norm_integral_le_integral_norm _

/-- ana.lebesgue.differentiation.proof. The indicator limit gives one
inside the Borel set and zero outside it. -/
theorem density {S : Set E} (hs : MeasurableSet S) :
    ∀ᵐ x ∂μ, Tendsto (fun r => μ.real (S ∩ ball x r) / μ.real (ball x r))
      (𝓝[>] 0) (𝓝 (S.indicator (fun _ => (1 : ℝ)) x)) := by
  have h (x : E) (r : ℝ) : IntegrableOn (S.indicator (fun _ => (1 : ℝ))) (ball x r) μ :=
    (integrableOn_const measure_ball_lt_top.ne).indicator hs
  filter_upwards [differentiation μ h] with x hx
  refine hx.2.congr fun r => ?_
  rw [setAverage_eq, setIntegral_indicator hs, setIntegral_const, inter_comm,
    smul_eq_mul, smul_eq_mul, mul_one, div_eq_inv_mul]



end Arche.Lessons.LebesgueMeasure.Differentiation
